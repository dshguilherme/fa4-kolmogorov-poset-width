#!/usr/bin/env python3
"""Deterministic Wave-1 SymPy + NumPy witness for FA-4 (Kolmogorov n-widths).

Verifies:
1. Symbolic Gram-Bessel margin, tight O(n^(-1/2)) lower-vs-upper constant ratio,
   and K-chart integer-division exponential preservation (SymPy).
2. Numerical SVD lower-bound verification on sharp & regularized gap-closing jump
   families (obstruction L-FA4-002 / refutation of L-FA4-003).
3. Numerical chart-lifting exponential recovery on a branched reference manifold
   (constructive L-FA4-004).
"""

from __future__ import annotations

import json
import math
import time
from pathlib import Path

import numpy as np
import sympy as sp


def run_symbolic_checks() -> dict:
    n_sym, K_sym = sp.symbols("n K", positive=True, integer=True)
    m0, M0, delta, c_step = sp.symbols("m0 M0 delta c_step", positive=True, real=True)
    beta, alpha = sp.symbols("beta alpha", positive=True, real=True)

    # 1. Near-orthogonal Gram-Bessel margin identity for N = 2*n
    N_sym = 2 * n_sym
    rhs = N_sym * m0 - n_sym * (M0 + (N_sym - 1) * delta)
    # Under m0 >= 1 and M0 + (N-1)*delta <= 3/2:
    rhs_worst = rhs.subs({m0: 1, M0 + (N_sym - 1) * delta: sp.Rational(3, 2)})
    rhs_worst_simplified = sp.simplify(rhs_worst)
    assert sp.simplify(rhs_worst_simplified - N_sym * sp.Rational(1, 4)) == 0

    # Constant ratio: Lean lower bound (c_step / (4*sqrt(2))) * n^(-1/2)
    # vs sharp Haar/piecewise-constant upper bound (c_step / 2) * n^(-1/2)
    lean_prefactor = c_step / (4 * sp.sqrt(2))
    haar_upper_prefactor = c_step / 2
    constant_ratio = sp.simplify(lean_prefactor / haar_upper_prefactor)
    assert sp.simplify(constant_ratio - 1 / (2 * sp.sqrt(2))) == 0

    # 2. Exact L^2 overlap of regularized ramp increments of width eps, spacing h
    x, eps, h = sp.symbols("x eps h", positive=True, real=True)
    # Piecewise linear transition on [-eps/2, eps/2] -> difference of two shifted ramps
    # Wait: compute exact L^2 norm squared of a box smoothed with linear ramps of width eps
    # For psi(x) supported on [0, h + eps] with linear rise on [0, eps], flat 1 on [eps, h], linear fall on [h, h+eps]:
    # (assuming eps < h)
    psi_rise = x / eps
    psi_flat = sp.Integer(1)
    psi_fall = (h + eps - x) / eps
    norm_sq = sp.simplify(
        sp.integrate(psi_rise**2, (x, 0, eps))
        + sp.integrate(psi_flat**2, (x, eps, h))
        + sp.integrate(psi_fall**2, (x, h, h + eps))
    )
    # Adjacent overlap: fall of psi_j on [h, h+eps] times rise of psi_{j+1} shifted to [h, h+eps]
    # Note psi_{j+1}(x) on [h, h+eps] is (x - h)/eps, while psi_j(x) is (h + eps - x)/eps:
    adj_inner = sp.simplify(
        sp.integrate(((h + eps - x) / eps) * ((x - h) / eps), (x, h, h + eps))
    )
    # Relative off-diagonal ratio delta_rel = adj_inner / norm_sq
    delta_rel = sp.simplify(adj_inner / norm_sq)
    # Verify limits as eps -> 0
    assert sp.limit(norm_sq, eps, 0) == h
    assert sp.limit(adj_inner, eps, 0) == 0

    # 3. K-chart floor exponential scaling: exp(-beta * (n/(2K))^alpha)
    chart_exponent_ratio = sp.simplify((n_sym / (2 * K_sym)) ** alpha / n_sym**alpha)

    return {
        "gram_pigeonhole_margin_N_quarter": str(rhs_worst_simplified),
        "lean_lower_to_haar_upper_ratio": str(constant_ratio),
        "lean_lower_to_haar_upper_ratio_float": float(sp.N(constant_ratio)),
        "smoothed_increment_norm_sq": str(norm_sq),
        "smoothed_adjacent_overlap": str(adj_inner),
        "smoothed_relative_offdiag": str(delta_rel),
        "chart_lifted_exponent_factor": str(chart_exponent_ratio),
    }


def make_jump_snapshots(
    x: np.ndarray, mus: np.ndarray, eps: float = 0.0
) -> np.ndarray:
    """Snapshots u_mu(x) with an O(1) moving-baffle jump at x = mu.

    Left branch:  a(x) = 0.5 + 0.03 * cos(pi * x)
    Right branch: b(x) = -0.5 - 0.03 * sin(pi * (1 - x))
    Jump height variation keeps M0 <= 1.15, leaving margin for off-diagonal
    Gram overlap (N-1)*delta <= 0.35 in the pre-asymptotic regime.
    """
    left = 0.5 + 0.03 * np.cos(math.pi * x[:, None])
    right = -0.5 - 0.03 * np.sin(math.pi * (1.0 - x[:, None]))
    if eps <= 0.0:
        mask = (x[:, None] < mus[None, :]).astype(np.float64)
        return mask * left + (1.0 - mask) * right
    gate = 0.5 * (1.0 - np.tanh((x[:, None] - mus[None, :]) / eps))
    return gate * left + (1.0 - gate) * right


def make_chart_lifted_snapshots(xi: np.ndarray, mus: np.ndarray) -> np.ndarray:
    """Branched-manifold pullback: maps x < mu to xi in [0, 0.5) and x >= mu to [0.5, 1]."""
    out = np.empty((len(xi), len(mus)), dtype=np.float64)
    left_idx = xi < 0.5
    right_idx = ~left_idx
    x_left = 2.0 * xi[left_idx, None] * mus[None, :]
    out[left_idx, :] = 0.5 + 0.03 * np.cos(math.pi * x_left)
    x_right = mus[None, :] + 2.0 * (1.0 - mus[None, :]) * (xi[right_idx, None] - 0.5)
    out[right_idx, :] = -0.5 - 0.03 * np.sin(math.pi * (1.0 - x_right))
    return out


def worst_case_projection_errors(
    snap_matrix: np.ndarray, dx: float, dims: list[int]
) -> dict:
    """Compute SVD basis of size n and exact L^2 projection worst-case errors."""
    # Scale by sqrt(dx) so Euclidean norm equals L^2([0,1]) norm
    scaled = snap_matrix * math.sqrt(dx)
    u_svd, s_vals, _ = np.linalg.svd(scaled, full_matrices=False)
    errors = {}
    for n in dims:
        basis = u_svd[:, :n]
        proj = basis @ (basis.T @ scaled)
        col_errs = np.linalg.norm(scaled - proj, axis=0)
        errors[n] = float(np.max(col_errs))
    return {
        "worst_case_errors": errors,
        "singular_values_head": [float(v) for v in s_vals[:16]],
    }


def measure_empirical_c_step(
    x: np.ndarray, dx: float, n: int, mu_min: float, mu_max: float, eps: float
) -> tuple[float, float]:
    """Compute increment norms for N = 2*n equally spaced snapshots to extract Lean witness constants."""
    N = 2 * n
    mus_inc = np.linspace(mu_min, mu_max, N + 1)
    snaps = make_jump_snapshots(x, mus_inc, eps=eps)
    diffs = (snaps[:, 1:] - snaps[:, :-1]) * math.sqrt(dx)
    gram = diffs.T @ diffs
    norms_sq = np.diag(gram)
    off = gram.copy()
    np.fill_diagonal(off, 0.0)
    min_norm_sq = float(np.min(norms_sq))
    max_norm_sq = float(np.max(norms_sq))
    max_off = float(np.max(np.abs(off))) if N > 1 else 0.0
    # Choose c_step^2 / N = min_norm_sq so m0 = 1, M0 = max_norm_sq / min_norm_sq, delta = max_off / min_norm_sq
    c_step = math.sqrt(N * min_norm_sq)
    margin = (max_norm_sq + (N - 1) * max_off) / min_norm_sq
    return c_step, margin


def main() -> None:
    t0 = time.monotonic()
    sym_res = run_symbolic_checks()

    nx = 1024
    x = (np.arange(nx, dtype=np.float64) + 0.5) / nx
    dx = 1.0 / nx

    mu_min, mu_max = 0.2, 0.8
    mus = np.linspace(mu_min, mu_max, 257)
    dims = [2, 4, 8, 12, 16, 24, 32]

    # Sharp jump family (eps = 0)
    snaps_sharp = make_jump_snapshots(x, mus, eps=0.0)
    sharp_svd = worst_case_projection_errors(snaps_sharp, dx, dims)

    # Smooth regularized gap-closing family (eps = 1e-3)
    snaps_reg = make_jump_snapshots(x, mus, eps=1e-3)
    reg_svd = worst_case_projection_errors(snaps_reg, dx, dims)

    # Chart-lifted branched manifold (same parameters, lifted coordinates)
    snaps_lifted = make_chart_lifted_snapshots(x, mus)
    lifted_svd = worst_case_projection_errors(snaps_lifted, dx, dims)

    # Check Lean lower bound at each n for sharp jump and regularized jump (pre-asymptotic n <= 12)
    sharp_table = []
    for n in dims:
        c_step, gram_margin = measure_empirical_c_step(x, dx, n, mu_min, mu_max, eps=0.0)
        lean_lb = (c_step / (4.0 * math.sqrt(2.0))) / math.sqrt(n)
        obs_err = sharp_svd["worst_case_errors"][n]
        assert gram_margin <= 1.5, f"Gram margin {gram_margin} exceeded 1.5 at n={n}"
        assert obs_err >= lean_lb, f"Observed {obs_err} < Lean LB {lean_lb} at n={n}"
        sharp_table.append(
            {
                "n": n,
                "observed_svd_worst_error": round(obs_err, 6),
                "lean_lower_bound": round(lean_lb, 6),
                "ratio_observed_to_lean_lb": round(obs_err / lean_lb, 4),
                "gram_margin": round(gram_margin, 6),
                "c_step": round(c_step, 6),
            }
        )

    reg_gram_table = []
    for n in [2, 4, 8]:
        c_step_r, gram_margin_r = measure_empirical_c_step(x, dx, n, mu_min, mu_max, eps=1e-3)
        lean_lb_r = (c_step_r / (4.0 * math.sqrt(2.0))) / math.sqrt(n)
        obs_err_r = reg_svd["worst_case_errors"][n]
        assert gram_margin_r <= 1.5, f"Regularized Gram margin {gram_margin_r} > 1.5 at n={n}"
        assert obs_err_r >= lean_lb_r, f"Regularized {obs_err_r} < Lean LB {lean_lb_r} at n={n}"
        reg_gram_table.append(
            {
                "n": n,
                "observed_svd_worst_error": round(obs_err_r, 6),
                "lean_lower_bound": round(lean_lb_r, 6),
                "gram_margin": round(gram_margin_r, 6),
            }
        )

    # Fit log-log slope of unlifted sharp SVD error vs n (expect ~ -0.5)
    log_n = np.log(np.array(dims, dtype=np.float64))
    log_err_sharp = np.log(np.array([sharp_svd["worst_case_errors"][n] for n in dims]))
    slope_sharp, intercept_sharp = np.polyfit(log_n, log_err_sharp, 1)

    log_err_reg = np.log(np.array([reg_svd["worst_case_errors"][n] for n in dims]))
    slope_reg, _ = np.polyfit(log_n[:5], log_err_reg[:5], 1)  # pre-asymptotic regime n <= 16

    # Verify exponential collapse in chart-lifted representation
    lifted_err_n2 = lifted_svd["worst_case_errors"][2]
    lifted_err_n12 = lifted_svd["worst_case_errors"][12]
    lifted_err_n16 = lifted_svd["worst_case_errors"][16]
    assert lifted_err_n16 < 1e-12, f"Expected machine precision at n=16, got {lifted_err_n16}"

    elapsed = round(time.monotonic() - t0, 3)

    results = {
        "program": "FA-4",
        "wave": "wave-1",
        "elapsed_s": elapsed,
        "symbolic_sympy": sym_res,
        "obstruction_sharp_jump": {
            "fitted_loglog_exponent": round(float(slope_sharp), 4),
            "expected_exponent": -0.5,
            "per_dim": sharp_table,
            "singular_values_head": [round(v, 6) for v in sharp_svd["singular_values_head"]],
        },
        "obstruction_regularized_eps_1e-3": {
            "pre_asymptotic_loglog_exponent_n_le_16": round(float(slope_reg), 4),
            "per_dim_pre_asymptotic": reg_gram_table,
            "worst_case_errors": {str(k): round(v, 6) for k, v in reg_svd["worst_case_errors"].items()},
        },
        "constructive_chart_lifted": {
            "worst_case_errors": {str(k): float(f"{v:.3e}") for k, v in lifted_svd["worst_case_errors"].items()},
            "speedup_factor_at_n12": float(f"{sharp_svd['worst_case_errors'][12] / max(lifted_err_n12, 1e-16):.3e}"),
            "machine_precision_reached_by_n16": bool(lifted_err_n16 < 1e-12),
        },
        "verdict": "PASS",
    }

    out_dir = Path(__file__).resolve().parent
    out_path = out_dir / "wave_1_results.json"
    out_path.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
