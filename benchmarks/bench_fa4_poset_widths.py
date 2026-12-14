"""Parametric closing-gap PDE SVD, nonlinear width, and quantized poset routing benchmark (FA-4).

Part A: Genuine 2D sparse elliptic cavity (`64 x 64`, 4,096 DOFs) with an internal
vertical baffle at x = 0.5 whose aperture gap opens/closes (`gap` crossing 0) and
forcing varies smoothly, generating M = 160 PDE snapshots across K = 2 topology strata
and comparing global SVD vs poset-stratified chart-lifted SVD Kolmogorov decay.

Part B: Reuse verified Wave-2/Wave-3 FA-4 modules (`verify_wave_2`, `verify_wave_3`) for
Assouad 16-ary tree decoder (L-FA4-007), multi-gap covering blowup (L-FA4-008),
Cohen-DeVore-Petrova stable (L_E, L_D) floor (L-FA4-009), and B-bit quantized poset
routing vs linear-subspace & unrouted quantization (L-FA4-010, L-FA4-012, L-FA4-013).
"""
from __future__ import annotations

import argparse
import json
import os
import sys
import time
from pathlib import Path

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("MKL_NUM_THREADS", "1")

import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as spla

from bench_common import (
    FA_LEAN_ROOT,
    rss_mib,
    timed_traced_call,
    write_and_record_benchmark,
)

_VENV_SITE = Path(sys.prefix) / "lib"
if _VENV_SITE.is_dir() and str(_VENV_SITE) not in sys.path:
    sys.path.append(str(_VENV_SITE))

_FA4_WITNESS_DIR = FA_LEAN_ROOT / "witnesses" / "FA4"
if str(_FA4_WITNESS_DIR) not in sys.path:
    sys.path.insert(0, str(_FA4_WITNESS_DIR))

from verify_wave_2 import (  # noqa: E402
    verify_assouad_tree_decoder,
    verify_covering_number_blowup,
    verify_stable_encoder_decoder_floor,
)
from verify_wave_3 import (  # noqa: E402
    verify_linear_subspace_quantization,
    verify_smooth_chart_poset_quantization,
    verify_unrouted_vs_routed_floor,
)


def _push_ref_to_phys(u_ref_vec: np.ndarray, nx: int, x_baffle: float) -> np.ndarray:
    """Push a reference-sheet field onto the fixed nx x nx physical sensor grid without smearing across x_baffle."""
    mid = nx // 2
    weight = 1.0 / nx
    u_ref_grid = (u_ref_vec / weight).reshape(nx, nx)
    x_phys_sens = (np.arange(nx, dtype=np.float64) + 0.5) / nx
    x_centers_ref = np.concatenate([
        ((np.arange(mid) + 0.5) / mid) * x_baffle,
        x_baffle + ((np.arange(mid) + 0.5) / mid) * (1.0 - x_baffle),
    ])
    u_phys_grid = np.empty_like(u_ref_grid)
    left_mask = x_phys_sens < x_baffle
    for j in range(nx):
        u_phys_grid[j, left_mask] = np.interp(x_phys_sens[left_mask], x_centers_ref[:mid], u_ref_grid[j, :mid])
        u_phys_grid[j, ~left_mask] = np.interp(x_phys_sens[~left_mask], x_centers_ref[mid:], u_ref_grid[j, mid:])
    return u_phys_grid.ravel() * weight


def _solve_stratum_cavity_2d(
    nx: int,
    x_baffle: float,
    wavenumber: float,
    aperture_open: bool,
) -> tuple[np.ndarray, np.ndarray]:
    """Solve 2D Helmholtz/diffusion cavity on [0,1]^2 in reference sheet coordinates and map to physical mesh.

    Two chambers [0, x_baffle]x[0,1] and [x_baffle, 1]x[0,1] are separated by a baffle at x = x_baffle.
    In Stratum 0 (aperture_open=False), the chambers are disconnected (u = +1 left source, u = 0 right),
    yielding a jump [u] != 0 across x = x_baffle. In Stratum 1 (aperture_open=True), fluid couples
    smoothly across the upper half y in [0.5, 1] with source modulated by `wavenumber`.
    Solving on a fixed 2-chart reference grid (avoiding staircase artifacts as x_baffle varies) and
    evaluating on a fixed physical sensor grid yields both the physical snapshots (Eulerian manifold)
    and the chart-lifted reference snapshots.
    """
    hx_hat = 0.5 / (nx // 2)
    hy = 1.0 / nx
    n_x, n_y = nx, nx
    n_tot = n_x * n_y
    mid = n_x // 2

    # Jacobian scaling along x in left chamber (scale_L = 2*x_baffle) and right (scale_R = 2*(1-x_baffle))
    s_l = 2.0 * x_baffle
    s_r = 2.0 * (1.0 - x_baffle)

    rows, cols, vals = [], [], []
    rhs = np.zeros(n_tot, dtype=np.float64)

    for j in range(n_y):
        y = (j + 0.5) * hy
        for i in range(n_x):
            idx = j * n_x + i
            in_left = i < mid
            sx = s_l if in_left else s_r
            x_phys = ((i + 0.5) / mid) * x_baffle if in_left else x_baffle + ((i - mid + 0.5) / mid) * (1.0 - x_baffle)
            kx = 1.0 / ((sx * hx_hat) ** 2)
            ky = 1.0 / (hy * hy)
            diag = 2.0 * ky + 4.0 - 0.15 * (wavenumber**2)
            # Keep shifted reaction coercive/well-posed in each chart
            diag = max(diag, 2.0 * ky + 1.5)

            if i == 0:
                diag += kx
                rhs[idx] += kx * 1.0  # left boundary u = 1
            else:
                cross_baffle = (i == mid) and (not aperture_open or y < 0.5)
                if not cross_baffle:
                    k_nb = kx if i != mid else 2.0 / ((s_l + s_r) * (hx_hat**2))
                    diag += k_nb
                    rows.append(idx)
                    cols.append(j * n_x + (i - 1))
                    vals.append(-k_nb)

            if i == n_x - 1:
                diag += kx  # right boundary u = 0
            else:
                cross_baffle = (i == mid - 1) and (not aperture_open or y < 0.5)
                if not cross_baffle:
                    k_nb = kx if i != mid - 1 else 2.0 / ((s_l + s_r) * (hx_hat**2))
                    diag += k_nb
                    rows.append(idx)
                    cols.append(j * n_x + (i + 1))
                    vals.append(-k_nb)

            if j > 0:
                rows.append(idx)
                cols.append((j - 1) * n_x + i)
                vals.append(-ky)
            else:
                diag -= ky  # Neumann zero flux bottom

            if j < n_y - 1:
                rows.append(idx)
                cols.append((j + 1) * n_x + i)
                vals.append(-ky)
            else:
                diag -= ky  # Neumann zero flux top

            src_amp = 0.8 * np.sin(wavenumber * x_phys) * np.cos(np.pi * y)
            rhs[idx] += src_amp if in_left else (0.4 * src_amp if aperture_open else 0.0)
            rows.append(idx)
            cols.append(idx)
            vals.append(diag)

    A = sp.csr_matrix((vals, (rows, cols)), shape=(n_tot, n_tot))
    u_ref = spla.spsolve(A.tocsc(), rhs)
    weight = 1.0 / nx
    u_ref_weighted = u_ref * weight
    u_phys_weighted = _push_ref_to_phys(u_ref_weighted, nx, x_baffle)
    return u_phys_weighted, u_ref_weighted


def run_pde_closing_gap_svd_part_a(nx: int = 64, n_snaps_per_stratum: int = 80) -> dict:
    """Part A: Real 2D moving-baffle + gap-closing PDE SVD (global physical vs poset-chart-lifted in same physical L^2 norm)."""
    xb_grid = np.linspace(0.22, 0.78, n_snaps_per_stratum)
    k_grid = np.linspace(1.0, 4.0, n_snaps_per_stratum)
    x_phys_sens = (np.arange(nx, dtype=float) + 0.5) / nx
    distinct_cell_cuts = len({int(np.sum(x_phys_sens < float(xb))) for xb in xb_grid})

    def _assemble_snaps():
        phys_0, ref_0 = [], []
        phys_1, ref_1 = [], []
        for xb, kv in zip(xb_grid, k_grid):
            up0, ur0 = _solve_stratum_cavity_2d(nx, float(xb), float(kv), aperture_open=False)
            up1, ur1 = _solve_stratum_cavity_2d(nx, float(xb), float(kv), aperture_open=True)
            phys_0.append(up0)
            ref_0.append(ur0)
            phys_1.append(up1)
            ref_1.append(ur1)
        return np.column_stack(phys_0), np.column_stack(phys_1), np.column_stack(ref_0), np.column_stack(ref_1)

    (P0, P1, R0, R1), t_snaps, _ = timed_traced_call(_assemble_snaps)
    S_glob = np.hstack([P0, P1])

    u_g, sv_g, vt_g = np.linalg.svd(S_glob, full_matrices=False)
    u_0, sv_0, vt_0 = np.linalg.svd(R0, full_matrices=False)
    u_1, sv_1, vt_1 = np.linalg.svd(R1, full_matrices=False)

    frob_glob = float(np.linalg.norm(S_glob, "fro"))
    col_norms_glob = np.linalg.norm(S_glob, axis=0)

    # Compare total truncation rank n = 2..24 in the SAME physical L^2([0,1]^2) norm & SAME snapshot aggregations
    ranks = [2, 4, 6, 8, 12, 16, 20, 24]
    ladder = []
    for n in ranks:
        n_half = max(1, n // 2)
        s_rec_g = u_g[:, :n] @ (sv_g[:n, None] * vt_g[:n, :])
        err_g_mat = S_glob - s_rec_g
        glob_rms = float(np.linalg.norm(err_g_mat, "fro") / max(frob_glob, 1e-30))
        glob_max = float(np.max(np.linalg.norm(err_g_mat, axis=0) / np.maximum(col_norms_glob, 1e-30)))

        r0_rec = u_0[:, :n_half] @ (sv_0[:n_half, None] * vt_0[:n_half, :])
        r1_rec = u_1[:, :n_half] @ (sv_1[:n_half, None] * vt_1[:n_half, :])
        p0_rec = np.column_stack([_push_ref_to_phys(r0_rec[:, idx], nx, float(xb)) for idx, xb in enumerate(xb_grid)])
        p1_rec = np.column_stack([_push_ref_to_phys(r1_rec[:, idx], nx, float(xb)) for idx, xb in enumerate(xb_grid)])
        s_rec_c = np.hstack([p0_rec, p1_rec])
        err_c_mat = S_glob - s_rec_c
        chart_rms = float(np.linalg.norm(err_c_mat, "fro") / max(frob_glob, 1e-30))
        chart_max = float(np.max(np.linalg.norm(err_c_mat, axis=0) / np.maximum(col_norms_glob, 1e-30)))

        ratio_rms = round(glob_rms / max(chart_rms, 1e-16), 2)
        ratio_max = round(glob_max / max(chart_max, 1e-16), 2)
        ladder.append({
            "rank_n": n,
            "chart_rank_each": n_half,
            "global_svd_rel_err": float(f"{glob_rms:.6e}"),
            "poset_chart_rel_err": float(f"{chart_rms:.6e}"),
            "ratio_global_over_chart": ratio_rms,
            "global_svd_max_err": float(f"{glob_max:.6e}"),
            "poset_chart_max_err": float(f"{chart_max:.6e}"),
            "ratio_max_global_over_chart": ratio_max,
        })
        print(
            f"[FA-4 PDE SVD] rank n={n:2d} | RMS: Glob={glob_rms:.4e} Chart={chart_rms:.4e} ({ratio_rms}x) | "
            f"Max: Glob={glob_max:.4e} Chart={chart_max:.4e} ({ratio_max}x)"
        )

    ranks_arr = np.array(ranks, dtype=float)
    errs_rms_arr = np.array([r["global_svd_rel_err"] for r in ladder], dtype=float)
    errs_max_arr = np.array([r["global_svd_max_err"] for r in ladder], dtype=float)
    global_svd_ols_slope = float(np.polyfit(np.log(ranks_arr), np.log(errs_rms_arr), 1)[0])
    global_svd_max_ols_slope = float(np.polyfit(np.log(ranks_arr), np.log(errs_max_arr), 1)[0])

    return {
        "grid_nx": nx,
        "pde_dofs": nx * nx,
        "snapshots_total": int(S_glob.shape[1]),
        "distinct_cell_cuts": distinct_cell_cuts,
        "global_svd_ols_log_slope": round(global_svd_ols_slope, 4),
        "global_svd_max_ols_log_slope": round(global_svd_max_ols_slope, 4),
        "K_charts": 2,
        "snapshot_sec": round(t_snaps, 4),
        "ladder": ladder,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="FA-4 Kolmogorov poset width and quantized routing benchmark.")
    parser.add_argument("--dry-run", action="store_true", help="Run benchmark without recording to sci-ledger.")
    args = parser.parse_args()

    t0 = time.perf_counter()
    part_a = run_pde_closing_gap_svd_part_a()
    tree_res = verify_assouad_tree_decoder(nx=8192)
    cover_res = verify_covering_number_blowup(nx=480)
    floor_res = verify_stable_encoder_decoder_floor(nx=2048)
    quant_smooth = verify_smooth_chart_poset_quantization(nx=512)
    quant_linear = verify_linear_subspace_quantization(nx=512)
    quant_unrouted = verify_unrouted_vs_routed_floor(nx=2048)
    total_wall_sec = time.perf_counter() - t0
    max_rss_mib = rss_mib()

    rank8 = [r for r in part_a["ladder"] if r["rank_n"] == 8][0]
    rank16 = [r for r in part_a["ladder"] if r["rank_n"] == 16][0]
    rank24 = [r for r in part_a["ladder"] if r["rank_n"] == 24][0]
    max_tree = tree_res["per_depth"][-1]
    multigap_last = cover_res["multi_gap_p4_n2_blowup"][-1]
    unrouted_last = quant_unrouted["rows"][-1]

    summary = {
        "total_wall_sec": round(total_wall_sec, 3),
        "peak_rss_mib": round(max_rss_mib, 2),
        "pde_dofs": part_a["pde_dofs"],
        "pde_snapshots": part_a["snapshots_total"],
        "global_svd_ols_log_slope": part_a["global_svd_ols_log_slope"],
        "global_svd_max_ols_log_slope": part_a["global_svd_max_ols_log_slope"],
        "rank8_global_svd_err": rank8["global_svd_rel_err"],
        "rank8_poset_chart_err": rank8["poset_chart_rel_err"],
        "rank8_global_svd_max_err": rank8["global_svd_max_err"],
        "rank8_poset_chart_max_err": rank8["poset_chart_max_err"],
        "rank16_global_svd_err": rank16["global_svd_rel_err"],
        "rank16_poset_chart_err": rank16["poset_chart_rel_err"],
        "rank24_global_svd_err": rank24["global_svd_rel_err"],
        "rank24_poset_chart_err": rank24["poset_chart_rel_err"],
        "rank24_global_svd_max_err": rank24["global_svd_max_err"],
        "rank24_poset_chart_max_err": rank24["poset_chart_max_err"],
        "assouad_tree_lip_bound": tree_res["lean_lipschitz_bound"],
        "assouad_tree_emp_lip_k3": max_tree["empirical_lipschitz_max"],
        "assouad_tree_err_k3": max_tree["max_continuous_approx_err"],
        "multigap_p4_n2_min_L_m5": multigap_last["min_L_at_k_opt_R1"],
        "stable_floor_tight_ratio": floor_res["rows"][-1]["ratio_emp_to_floor"],
        "quant_smooth_fitted_slope": quant_smooth["fitted_log_slope"],
        "quant_smooth_exact_slope": quant_smooth["theoretical_log_slope"],
        "quant_linear_sqrt_slope": quant_linear["fitted_slope_vs_sqrt_B_pay"],
        "unrouted_quant_floor_b14": unrouted_last["unrouted_quantized_err"],
        "unrouted_k4_stratum_err_b14": unrouted_last["unrouted_k4_stratum_err"],
        "routed_k4_stratum_err_b14": unrouted_last["routed_k4_stratum_err"],
        "routed_k4_log_slope": quant_unrouted["routed_k4_fitted_log_slope"],
    }

    payload = {
        "benchmark": "FA-4 Closing-Gap PDE SVD, Stable Nonlinear Widths, and Quantized Poset Routing",
        "summary": summary,
        "part_a_pde_closing_gap_svd": part_a,
        "part_b_nonlinear_widths": {
            "assouad_tree_decoder": tree_res,
            "covering_number_blowup": cover_res,
            "stable_encoder_decoder_floor": floor_res,
        },
        "part_c_quantized_poset_routing": {
            "smooth_chart_routing": quant_smooth,
            "linear_subspace_quantization": quant_linear,
            "unrouted_vs_routed_floor": quant_unrouted,
        },
    }

    result_path = FA_LEAN_ROOT / "benchmarks" / "results" / "fa4_poset_widths_results.json"
    result_path.parent.mkdir(parents=True, exist_ok=True)
    if args.dry_run:
        result_path.write_text(json.dumps(payload, indent=2), encoding="utf-8")
        print(f"\n[FA-4 DRY-RUN] wall={total_wall_sec:.2f}s peak_rss={max_rss_mib:.1f} MiB")
        return

    rec = write_and_record_benchmark(
        result_path=result_path,
        payload=payload,
        study_id="fa4-kolmogorov-poset-widths",
        case_id="closing_gap_svd_nonlinear_and_quantized_routing",
        script_path=Path(__file__).resolve(),
        params={
            "pde_nx": part_a["grid_nx"],
            "pde_snapshots": part_a["snapshots_total"],
            "svd_ranks": [2, 4, 6, 8, 12, 16, 20, 24],
            "quant_budgets": [4, 6, 8, 10, 12, 14, 16, 18],
        },
        metrics=summary,
        notes=(
            "2D sparse closing-gap PDE snapshot SVD (global vs poset-chart), Assouad 16-ary tree, "
            "Cohen-DeVore-Petrova stable floor, and B-bit quantized poset routing benchmark."
        ),
    )
    payload["sci_ledger"] = rec
    result_path.write_text(json.dumps(payload, indent=2), encoding="utf-8")
    print(
        f"\n[FA-4 SUMMARY] wall={total_wall_sec:.2f}s peak_rss={max_rss_mib:.1f} MiB "
        f"run_key={rec['short_key']} is_dirty={rec['is_dirty']}"
    )


if __name__ == "__main__":
    main()
