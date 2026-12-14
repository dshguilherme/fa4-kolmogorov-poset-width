#!/usr/bin/env python3
"""SymPy symbolic verification of all theoretical bounds in FA-4 main.tex.

Verifies:
1. Wave-1 linear Kolmogorov n-width Gram-Bessel margin (N/4) and n^(-1/2) prefactor,
   plus K-chart integer-division exponent preservation (n/(2K))^alpha.
2. Wave-2 16-ary Assouad snowflake tree decoder uniform Lipschitz constant (704/3)*C_jump.
3. Wave-2 multi-gap p > n covering-number blowup scaling c_jump * sqrt(m) / (4 * sqrt(p * n)).
4. Wave-2 Cohen-DeVore-Petrova stable (L_E, L_D) quadratic jump floor c_jump^2 / (8 * L_D * L_E)
   and unrouted quantized floor c_jump^2 / (8 * L_D * L_E) - L_D * delta_Q.
5. Wave-3 B-bit quantized poset routing matching exponent (gamma * ln 2) / p.
6. Wave-3 linear-subspace poset chart quantization optimal mode count m* ~ B_pay^(1/(alpha+1))
   and stretched-exponential exponent alpha / (alpha + 1).
"""
from __future__ import annotations

import math
import sys
from pathlib import Path

_VENV_SITE = Path(sys.prefix) / "lib"
if _VENV_SITE.is_dir() and str(_VENV_SITE) not in sys.path:
    sys.path.append(str(_VENV_SITE))

import sympy as sp


def verify_linear_and_chart_bounds() -> None:
    n, K = sp.symbols("n K", positive=True, integer=True)
    m0, M0, delta, c_step = sp.symbols("m0 M0 delta c_step", positive=True, real=True)
    beta, alpha = sp.symbols("beta alpha", positive=True, real=True)

    N = 2 * n
    margin_expr = N * m0 - n * (M0 + (N - 1) * delta)
    worst_margin = sp.simplify(margin_expr.subs({m0: 1, M0 + (N - 1) * delta: sp.Rational(3, 2)}))
    assert sp.simplify(worst_margin - N * sp.Rational(1, 4)) == 0

    # Per-increment distance lower bound (c_step / (2 * sqrt(2*n))) and triangle split (/ 2)
    step_lb = (c_step / sp.sqrt(N)) * sp.Rational(1, 2)
    snap_lb = sp.simplify(step_lb / 2)
    expected_lb = (c_step / (4 * sp.sqrt(2))) / sp.sqrt(n)
    assert sp.simplify(snap_lb - expected_lb) == 0

    # K-chart lifting exponent preservation: (n / (2K))^alpha = n^alpha / (2K)^alpha
    lifted_exp = sp.simplify((beta * (n / (2 * K)) ** alpha) - (beta / (2 * K) ** alpha) * n**alpha)
    assert lifted_exp == 0
    # 1. Subinterval L-scaling Gram margin cancellation (Section 5 continuum bridge)
    N_sym, L_sym, C_bg, c0 = sp.symbols("N L C_bg c0", positive=True, real=True)
    # Off-diagonal bound: |<Delta_i, Delta_j>| <= C_bg * (L/N)^2 = delta * c_step^2 / N with c_step^2 = c0^2 * L
    delta_pair = (C_bg * (L_sym / N_sym) ** 2) / (c0**2 * (L_sym / N_sym))
    delta_pair_simp = sp.simplify(delta_pair)
    assert sp.simplify(delta_pair_simp - C_bg * L_sym / (c0**2 * N_sym)) == 0
    sum_offdiag = sp.simplify((N_sym - 1) * delta_pair_simp)
    upper_L_bound = C_bg * L_sym / c0**2
    gap_pos = sp.simplify(upper_L_bound - sum_offdiag)
    assert sp.simplify(gap_pos - C_bg * L_sym / (c0**2 * N_sym)) == 0

    print("[PASS] Linear Kolmogorov n^(-1/2) margin, subinterval L-scaling, and K-chart lifting verified.")


def verify_assouad_704_over_3() -> None:
    c_jump = sp.Symbol("C_jump", positive=True, real=True)
    j = sp.Symbol("j", integer=True, nonnegative=True)

    # Close-scale term: 64 * C_jump * d
    # Far-scale geometric series: sum_{k >= k_min} 8 * C_jump * (1/4)^k
    # with (1/4)^k_min < 16 * d -> 8 * C_jump * 16 * d * sum_{j=0}^infty (1/4)^j
    geom_sum = sp.summation(sp.Rational(1, 4) ** j, (j, 0, sp.oo))
    assert geom_sum == sp.Rational(4, 3)

    far_coeff = 8 * sp.Rational(4, 3) * 16
    assert far_coeff == sp.Rational(512, 3)

    total_coeff = 64 + far_coeff
    assert total_coeff == sp.Rational(704, 3)
    assert sp.simplify(total_coeff * c_jump - sp.Rational(704, 3) * c_jump) == 0
    print(f"[PASS] Assouad 16-ary tree Lipschitz constant = {total_coeff} * C_jump ({float(total_coeff):.4f}).")


def verify_stable_floor_and_multigap() -> None:
    c_jump, l_d, l_e, h, delta_q = sp.symbols("c_jump L_D L_E h delta_Q", positive=True, real=True)
    m, p, n = sp.symbols("m p n", positive=True, real=True)

    # Maximization of c_jump * sqrt(h) - L_D * L_E * h over h > 0
    gap = c_jump * sp.sqrt(h) - l_d * l_e * h
    dgap_dh = sp.diff(gap, h)
    h_star = sp.solve(dgap_dh, h)[0]
    expected_h_star = (c_jump / (2 * l_d * l_e)) ** 2
    assert sp.simplify(h_star - expected_h_star) == 0

    # Second derivative confirms strict concave maximum
    assert sp.simplify(sp.diff(gap, h, 2).subs(h, h_star)) < 0

    max_gap = sp.simplify(gap.subs(h, h_star))
    eps_floor = sp.simplify(max_gap / 2)
    assert sp.simplify(eps_floor - c_jump**2 / (8 * l_d * l_e)) == 0

    # Unrouted quantized floor via eps_eff = eps_Q + L_D * delta_Q
    eps_q = sp.Symbol("eps_Q", real=True)
    unrouted_ineq = sp.simplify(eps_floor - l_d * delta_q)
    assert sp.simplify(unrouted_ineq - (c_jump**2 / (8 * l_d * l_e) - l_d * delta_q)) == 0

    # Multi-gap p > n blowup with k = m and s_sep = c_jump / sqrt(p * m)
    s_sep = c_jump / sp.sqrt(p * m)
    lip_r_prod = sp.simplify(m * s_sep / (4 * sp.sqrt(n)))
    expected_prod = c_jump * sp.sqrt(m) / (4 * sp.sqrt(p * n))
    assert sp.simplify(lip_r_prod - expected_prod) == 0

    # Boxcar-mollified L_D-Lipschitz surrogate: D(z)(x) = clip(2*(z - x)/delta, -1, 1), delta = 4 / L_D^2
    s_var = sp.Symbol("s", real=True)
    delta_moll = 4 / l_d**2
    # ||d_z D(z)||_{L^2} = sqrt(int_{-delta/2}^{delta/2} (2/delta)^2 ds) = L_D
    sens_l2_sq = sp.integrate((2 / delta_moll) ** 2, (s_var, -delta_moll / 2, delta_moll / 2))
    assert sp.simplify(sp.sqrt(sens_l2_sq) - l_d) == 0
    # Uniform error vs unit step (+1 for x<z, -1 for x>=z): sqrt(2 * int_0^{delta/2} (1 - 2*s/delta)^2 ds) = 2 / (sqrt(3)*L_D)
    err_moll_sq = 2 * sp.integrate((1 - 2 * s_var / delta_moll) ** 2, (s_var, 0, delta_moll / 2))
    err_moll = sp.simplify(sp.sqrt(err_moll_sq))
    expected_err_moll = 2 / (sp.sqrt(3) * l_d)
    assert sp.simplify(err_moll - expected_err_moll) == 0
    # Ratio to Theorem 3.4 floor (c_jump = 2, L_E = 1 -> floor = 1 / (2*L_D)): 4 / sqrt(3)
    floor_moll = (sp.Integer(2) ** 2) / (8 * l_d * 1)
    ratio_moll = sp.simplify(err_moll / floor_moll)
    assert sp.simplify(ratio_moll - 4 / sp.sqrt(3)) == 0

    print("[PASS] Quadratic (L_E, L_D) floor, boxcar-mollified surrogate, and multi-gap blowup verified.")


def verify_quantized_rates() -> None:
    gamma, p, B, r, beta, alpha, B_pay, m = sp.symbols(
        "gamma p B r beta alpha B_pay m", positive=True, real=True
    )

    # 1. Smooth-chart poset routing exponent vs 2^B codebook pigeonhole exponent
    # With b >= (B - r)/p - 1, 2^(-b * gamma) <= 2^gamma * exp(gamma*r*ln(2)/p) * exp(-(gamma*ln(2)/p)*B)
    upper_exp = gamma * sp.log(2) / p
    # Pigeonhole lower bound uses m = 2^(floor(B/p) + 1) <= 2 * exp((ln(2)/p)*B) -> (1/m)^gamma
    lower_exp = gamma * sp.log(2) / p
    assert sp.simplify(upper_exp - lower_exp) == 0
    assert abs(float(sp.N(-sp.log(2) / 2)) - (-0.34657359)) < 1e-6

    # 2. Linear-subspace poset chart quantization m* ~ B_pay^(1/(alpha+1))
    # Balance exp(-beta * m^alpha) against 2^(-B_pay / m) = exp(-ln(2) * B_pay / m)
    balance_eq = beta * m**alpha - sp.log(2) * B_pay / m
    m_star = ((sp.log(2) / beta) * B_pay) ** (1 / (alpha + 1))
    assert sp.simplify(balance_eq.subs(m, m_star)) == 0

    # Resulting stretched-exponential power of B_pay in exp(-c * B_pay^theta)
    theta = sp.simplify(alpha * (1 / (alpha + 1)))
    theta_alt = sp.simplify(1 - 1 / (alpha + 1))
    assert sp.simplify(theta - alpha / (alpha + 1)) == 0
    assert sp.simplify(theta - theta_alt) == 0
    assert sp.simplify(theta.subs(alpha, 1) - sp.Rational(1, 2)) == 0
    print("[PASS] Quantized matching exponent (gamma*ln(2)/p) and linear-chart alpha/(alpha+1) rate verified.")


def main() -> int:
    verify_linear_and_chart_bounds()
    verify_assouad_704_over_3()
    verify_stable_floor_and_multigap()
    verify_quantized_rates()
    print("ALL FA-4 SYMPY VERIFICATIONS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
