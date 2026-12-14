#!/usr/bin/env python3
"""Deterministic Wave-2 SymPy + NumPy witness for FA-4 (Nonlinear & Stable Widths).

Verifies:
1. Symbolic Assouad tree Lipschitz bound (704/3 * C_jump), covering-number exponent,
   and Cohen-DeVore-Petrova quadratic error floor c_jump^2 / (8 * L_D * L_E).
2. Explicit 16-ary Assouad tree decoder D_K : [0, 1]^3 -> L^2([0, 1]) (n = 3)
   achieving K-uniform O(1) Lipschitz constant and O(4^(-K)) error on the 1D
   moving-baffle jump family (counterexample refuting naive L-FA4-005).
3. Multi-gap covering-number blowup for L-Lipschitz decoders with n < p
   (L-FA4-008) and stable (L_E, L_D) encoder-decoder error floor across n >= 1
   (L-FA4-009, refuting L-FA4-006).
"""

from __future__ import annotations

import json
import math
import time
from pathlib import Path

import numpy as np
import sympy as sp


def run_symbolic_checks() -> dict:
    c_jump, l_d, l_e, h = sp.symbols("c_jump L_D L_E h", positive=True, real=True)
    # 1. Exact Assouad tree Lipschitz sum: 64 + 8 * 16 * sum_{j=0}^infty (1/4)^j
    geom_sum = sp.summation(sp.Rational(1, 4) ** sp.Symbol("j"), (sp.Symbol("j"), 0, sp.oo))
    tree_lip_factor = sp.simplify(64 + 8 * 16 * geom_sum)
    assert tree_lip_factor == sp.Rational(704, 3)

    # 2. Stable (L_E, L_D) quadratic optimization for error floor:
    # 2 * eps >= max_h (c_jump * sqrt(h) - L_D * L_E * h)
    obj = c_jump * sp.sqrt(h) - l_d * l_e * h
    h_star = sp.solve(sp.diff(obj, h), h)[0]
    max_gap = sp.simplify(obj.subs(h, h_star))
    eps_floor = sp.simplify(max_gap / 2)
    assert sp.simplify(h_star - (c_jump / (2 * l_d * l_e)) ** 2) == 0
    assert sp.simplify(eps_floor - c_jump**2 / (8 * l_d * l_e)) == 0

    # 3. Multi-gap covering-number scaling: p gaps, m states/gap, M = m^p, k = floor(m^(p/n)) - 1
    m_sym, p_sym, n_sym, r_sym = sp.symbols("m p n R", positive=True, real=True)
    s_sep_sym = c_jump / sp.sqrt(p_sym * m_sym)
    k_opt_asym = m_sym ** (p_sym / n_sym)
    lr_lower = sp.simplify(k_opt_asym * s_sep_sym / (4 * sp.sqrt(n_sym)))

    return {
        "tree_decoder_lipschitz_factor": str(tree_lip_factor),
        "tree_decoder_lipschitz_factor_float": float(sp.N(tree_lip_factor)),
        "stable_optimal_step_h_star": str(h_star),
        "stable_error_floor_eps": str(eps_floor),
        "multigap_lr_asymptotic_lower_bound": str(lr_lower),
    }


def digit_coords_array(digits: np.ndarray) -> np.ndarray:
    """Map base-16 digits (0..15) injectively to {0, 1, 2}^3."""
    c0 = digits % 3
    c1 = (digits // 3) % 3
    c2 = (digits // 9) % 3
    return np.stack([c0, c1, c2], axis=-1).astype(np.float64)


def build_tree_levels(K: int, x: np.ndarray, dx: float) -> list[dict]:
    """Precompute box lower corners and L^2 jump increments for levels k = 1..K."""
    levels = []
    # Level 0 has single node w = 0, box_lo = [0, 0, 0], snapshot u(0)
    prev_lo = np.zeros((1, 3), dtype=np.float64)
    # u_mu(x) = +1 on x < mu, -1 on x >= mu (L^2 norm = 1, ||u_mu - u_nu|| = 2*sqrt(|mu-nu|))
    prev_u = np.where(x[None, :] < 0.0, 1.0, -1.0) * math.sqrt(dx)

    for k in range(1, K + 1):
        n_nodes = 16**k
        w = np.arange(n_nodes, dtype=np.int64)
        parents = w // 16
        digits = w % 16
        coords = digit_coords_array(digits)
        scale_prev = 0.25 ** (k - 1)
        lo = prev_lo[parents] + ((1.0 / 16.0) + (5.0 / 16.0) * coords) * scale_prev
        mus = w.astype(np.float64) / float(n_nodes)
        u_cur = np.where(x[None, :] < mus[:, None], 1.0, -1.0) * math.sqrt(dx)
        deltas = u_cur - prev_u[parents]
        levels.append(
            {
                "k": k,
                "lo": lo,
                "side": 0.25**k,
                "scale": 16.0 * (4.0**k),
                "deltas": deltas,
            }
        )
        prev_lo = lo
        prev_u = u_cur
    return levels


def eval_tree_decoder(levels: list[dict], nx: int, dx: float, z: np.ndarray) -> np.ndarray:
    """Evaluate explicit treeDecoder D_K(z) at points z of shape (B, 3)."""
    B = z.shape[0]
    u0 = -np.ones(nx, dtype=np.float64) * math.sqrt(dx)
    out = np.broadcast_to(u0[None, :], (B, nx)).copy()
    for lvl in levels:
        lo = lvl["lo"]  # (N_k, 3)
        hi = lo + lvl["side"]
        # box_dist shape: (B, N_k)
        d_low = lo[None, :, :] - z[:, None, :]
        d_high = z[:, None, :] - hi[None, :, :]
        box_dist = np.max(np.maximum(0.0, np.maximum(d_low, d_high)), axis=2)
        bumps = np.maximum(0.0, 1.0 - lvl["scale"] * box_dist)
        out += bumps @ lvl["deltas"]
    return out


def verify_assouad_tree_decoder(nx: int = 8192) -> dict:
    """Verify L-FA4-007 (and counterexample to L-FA4-005) on 1D jump family."""
    x = (np.arange(nx, dtype=np.float64) + 0.5) / nx
    dx = 1.0 / nx
    c_jump = 2.0
    lean_lip_bound = (704.0 / 3.0) * c_jump
    rng = np.random.default_rng(42)

    # Off-grid irrational-stride golden-ratio Weyl evaluation points (avoiding dyadic tree nodes)
    phi = (math.sqrt(5.0) - 1.0) / 2.0
    mus_test = np.sort((np.arange(1, 513, dtype=np.float64) * phi) % 1.0)
    u_test = np.where(x[None, :] < mus_test[:, None], 1.0, -1.0) * math.sqrt(dx)

    per_depth = []
    for K in [1, 2, 3]:
        levels = build_tree_levels(K, x, dx)
        last = levels[-1]
        n_nodes = 16**K

        # 1. Grid approximation error over continuous mu in [0, 1]
        w_idx = np.minimum(n_nodes - 1, np.floor(mus_test * n_nodes).astype(np.int64))
        z_codes = last["lo"][w_idx] + 0.5 * last["side"]
        decoded = eval_tree_decoder(levels, nx, dx, z_codes)
        max_approx_err = float(np.max(np.linalg.norm(u_test - decoded, axis=1)))
        lean_err_bound = c_jump * (0.25**K)
        assert max_approx_err <= lean_err_bound + 1e-12

        # 2. Exact grid reconstruction check on sample nodes
        sample_w = np.linspace(0, n_nodes - 1, min(64, n_nodes), dtype=np.int64)
        z_grid = last["lo"][sample_w] + 0.5 * last["side"]
        u_grid = np.where(x[None, :] < (sample_w / n_nodes)[:, None], 1.0, -1.0) * math.sqrt(dx)
        grid_err = float(np.max(np.linalg.norm(u_grid - eval_tree_decoder(levels, nx, dx, z_grid), axis=1)))
        assert grid_err < 1e-13

        # 3. Empirical Lipschitz constant over unified multi-scale pairs probing all collar depths
        n_pairs = 4000
        z1 = rng.uniform(0.0, 1.0, size=(n_pairs, 3))
        # Fixed multi-scale probe distribution across every depth K so all depths probe down to scale 4^-4 = 1/256
        step_scales = 0.25 ** rng.integers(1, 5, size=(n_pairs, 1))
        z2 = np.clip(z1 + rng.uniform(-1.0, 1.0, size=(n_pairs, 3)) * step_scales, 0.0, 1.0)
        d_inf = np.max(np.abs(z1 - z2), axis=1)
        keep = d_inf > 1e-12
        z1, z2, d_inf = z1[keep], z2[keep], d_inf[keep]
        dec1 = eval_tree_decoder(levels, nx, dx, z1)
        dec2 = eval_tree_decoder(levels, nx, dx, z2)
        lip_ratios = np.linalg.norm(dec1 - dec2, axis=1) / d_inf
        emp_lip = float(np.max(lip_ratios))
        assert emp_lip <= lean_lip_bound + 1e-9

        per_depth.append(
            {
                "K": K,
                "grid_nodes": n_nodes,
                "max_continuous_approx_err": round(max_approx_err, 6),
                "lean_approx_err_bound": round(lean_err_bound, 6),
                "exact_grid_err": float(f"{grid_err:.3e}"),
                "empirical_lipschitz_max": round(emp_lip, 4),
                "lean_lipschitz_bound": round(lean_lip_bound, 4),
            }
        )

    return {
        "grid_nx": nx,
        "n_offgrid_eval": int(len(mus_test)),
        "latent_dim_n": 3,
        "c_jump": c_jump,
        "lean_lipschitz_bound": round(lean_lip_bound, 4),
        "per_depth": per_depth,
    }


def verify_covering_number_blowup(nx: int = 480) -> dict:
    """Verify L-FA4-008: 1D n=1 blowup and p=4, n=2 multi-gap covering blowup."""
    x = (np.arange(nx, dtype=np.float64) + 0.5) / nx
    dx = 1.0 / nx

    # Part A: n = 1 on 1D moving-jump family (k = 4, 8, 16, 32, 64)
    one_dim_rows = []
    for k in [4, 8, 16, 32, 64]:
        M = k + 1
        mus = np.linspace(0.0, 1.0, M)
        snaps = np.where(x[None, :] < mus[:, None], 1.0, -1.0) * math.sqrt(dx)
        diffs = snaps[:, None, :] - snaps[None, :, :]
        dists = np.linalg.norm(diffs, axis=2)
        np.fill_diagonal(dists, np.inf)
        s_sep = float(np.min(dists))
        # At eps = s_sep / 4, R = 1, Lean gives L >= k * s_sep / 4
        eps = s_sep / 4.0
        l_lb = k * s_sep / 4.0
        one_dim_rows.append(
            {
                "k": k,
                "M": M,
                "s_sep": round(s_sep, 6),
                "target_eps": round(eps, 6),
                "min_L_for_R1": round(l_lb, 6),
                "product_L_times_eps": round(l_lb * eps, 6),
            }
        )

    # Part B: Multi-gap family with p = 4 independent moving baffles, n = 2 latent dim
    p = 4
    n = 2
    multi_rows = []
    for m in [2, 3, 4, 5]:
        M = m**p
        # Build all m^p grid combinations on p disjoint sub-intervals of length 1/p
        grid_1d = (np.arange(m, dtype=np.float64) + 0.5) / m
        combos = np.array(np.meshgrid(*([grid_1d] * p), indexing="ij")).reshape(p, -1).T  # (M, p)
        snaps = np.empty((M, nx), dtype=np.float64)
        for j in range(p):
            a = j / p
            b = (j + 1) / p
            in_seg = (x >= a) & (x < b) if j < p - 1 else (x >= a) & (x <= b)
            x_seg = x[in_seg]
            mu_seg = a + combos[:, j : j + 1] * (b - a)
            snaps[:, in_seg] = np.where(x_seg[None, :] < mu_seg, 1.0, -1.0) * math.sqrt(dx)
        diffs = snaps[:, None, :] - snaps[None, :, :]
        dists = np.linalg.norm(diffs, axis=2)
        np.fill_diagonal(dists, np.inf)
        s_sep = float(np.min(dists))
        # Lean multi_gap_covering_blowup with k = m (m^n < m^p):
        l_lb_lean_m = (m * s_sep) / (4.0 * math.sqrt(n))
        # Sharpest pigeonhole k = floor((M - 1)^(1/n)):
        k_opt = int(math.floor((M - 1) ** (1.0 / n)))
        assert k_opt**n < M
        l_lb_opt = (k_opt * s_sep) / (4.0 * math.sqrt(n))
        eps = s_sep / 4.0
        multi_rows.append(
            {
                "m": m,
                "M": M,
                "s_sep": round(s_sep, 6),
                "target_eps": round(eps, 6),
                "k_opt": k_opt,
                "min_L_at_k_m_R1": round(l_lb_lean_m, 6),
                "min_L_at_k_opt_R1": round(l_lb_opt, 6),
            }
        )

    assert multi_rows[-1]["min_L_at_k_opt_R1"] > multi_rows[0]["min_L_at_k_opt_R1"] * 3.0

    return {
        "one_dim_n1_blowup": one_dim_rows,
        "multi_gap_p4_n2_blowup": multi_rows,
    }


def verify_stable_encoder_decoder_floor(nx: int = 2048) -> dict:
    """Verify L-FA4-009: bounded-(L_E, L_D) pair hits O(1) error floor c_jump^2 / (8*L_D*L_E)."""
    x = (np.arange(nx, dtype=np.float64) + 0.5) / nx
    dx = 1.0 / nx
    mus = np.linspace(0.0, 1.0, 1025)
    u_true = np.where(x[None, :] < mus[:, None], 1.0, -1.0) * math.sqrt(dx)
    c_jump = 2.0

    # Test smooth 1-Lipschitz encoder E(mu) = (mu, 0, ..., 0) in R^8 and genuinely globally
    # L_D-Lipschitz boxcar-mollified decoder D(z)(x) = clip(2*(z - x)/delta, -1, 1) with delta = 4/L_D^2
    # (exact continuum ||d_z D(z)||_{L2} = 2/sqrt(delta) = L_D; error = sqrt(delta/3) = 2/(sqrt(3)*L_D)).
    rows = []
    for l_d in [2.0, 4.0, 8.0, 16.0]:
        l_e = 1.0
        delta = 4.0 / (l_d * l_d)
        u_dec = np.clip(2.0 * (mus[:, None] - x[None, :]) / delta, -1.0, 1.0) * math.sqrt(dx)
        step_norms = np.linalg.norm(np.diff(u_dec, axis=0), axis=1)
        d_mus = np.diff(mus)
        max_emp_lip = float(np.max(step_norms / d_mus))
        assert max_emp_lip <= l_d * 1.005, f"Surrogate violated L_D={l_d}: emp_lip={max_emp_lip}"
        emp_eps = float(np.max(np.linalg.norm(u_true - u_dec, axis=1)))
        lean_floor = (c_jump**2) / (8.0 * l_d * l_e)
        assert emp_eps >= lean_floor - 1e-6
        rows.append(
            {
                "L_E": l_e,
                "L_D": l_d,
                "empirical_lipschitz": round(max_emp_lip, 4),
                "empirical_uniform_error": round(emp_eps, 6),
                "lean_floor_c2_over_8LDLE": round(lean_floor, 6),
                "ratio_emp_to_floor": round(emp_eps / lean_floor, 4),
            }
        )

    return {
        "c_jump": c_jump,
        "rows": rows,
    }


def main() -> None:
    t0 = time.monotonic()
    sym_res = run_symbolic_checks()
    tree_res = verify_assouad_tree_decoder()
    cov_res = verify_covering_number_blowup()
    stable_res = verify_stable_encoder_decoder_floor()
    elapsed = round(time.monotonic() - t0, 3)

    results = {
        "program": "FA-4",
        "wave": "wave-2",
        "elapsed_s": elapsed,
        "symbolic_sympy": sym_res,
        "assouad_tree_decoder_bypass": tree_res,
        "covering_number_blowup": cov_res,
        "stable_encoder_decoder_floor": stable_res,
        "verdict": "PASS",
    }

    out_path = Path(__file__).resolve().parent / "wave_2_results.json"
    out_path.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
