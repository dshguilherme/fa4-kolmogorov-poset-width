#!/usr/bin/env python3
"""Deterministic asset generator for FA-4 (Kolmogorov Poset Widths & Quantized Routing).

Reads:
  - fa-lean/benchmarks/results/fa4_poset_widths_results.json
  - facts/lean_traceability.toml

Generates:
  - generated/macros.tex
  - generated/traceability_table.tex
  - figs/fig_topology_and_assouad.pdf
  - figs/fig_pde_svd_and_nonlinear.pdf
  - figs/fig_quantized_rate_distortion.pdf
  - graphical_abstract.png & graphical_abstract.pdf
"""
from __future__ import annotations

import json
import math
import tomllib
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.patches as patches
from matplotlib.gridspec import GridSpec
from mpl_toolkits.axes_grid1.inset_locator import inset_axes
import numpy as np
from PIL import Image

PAPER_DIR = Path(__file__).resolve().parent
_LOCAL_RESULTS_JSON = PAPER_DIR.parent / "benchmarks" / "results" / "fa4_poset_widths_results.json"
_STUDIO_RESULTS_JSON = (Path(__file__).resolve().parents[1] / "benchmarks/results/fa4_poset_widths_results.json")
RESULTS_JSON = _LOCAL_RESULTS_JSON if _LOCAL_RESULTS_JSON.is_file() else _STUDIO_RESULTS_JSON
TRACE_TOML = PAPER_DIR / "facts" / "lean_traceability.toml"
GEN_DIR = PAPER_DIR / "generated"
FIGS_DIR = PAPER_DIR / "figs"

# Okabe-Ito colorblind-safe palette
OI_BLUE = "#0072B2"
OI_VERM = "#D55E00"
OI_GREEN = "#009E73"
OI_PURPLE = "#CC79A7"
OI_ORANGE = "#E69F00"
OI_SKY = "#56B4E9"
OI_DARK = "#222222"
OI_GRAY = "#666666"
OI_LIGHT = "#F5F7FA"

plt.rcParams.update({
    "font.family": "sans-serif",
    "font.sans-serif": ["DejaVu Sans", "Liberation Sans", "Arial"],
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.titleweight": "bold",
    "axes.labelsize": 9.5,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "legend.fontsize": 8.0,
    "axes.spines.top": False,
    "axes.spines.right": False,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
    "savefig.bbox": "tight",
})


def fmt_sci_tex(val: float, sig: int = 3) -> str:
    """Format floating-point numbers cleanly in LaTeX math mode without bare 1e- strings."""
    if val == 0.0:
        return "0"
    abs_v = abs(val)
    if 1e-3 <= abs_v < 1e4:
        return f"{val:.4g}"
    exp = int(math.floor(math.log10(abs_v)))
    mant = val / (10.0**exp)
    if round(mant, sig - 1) >= 10.0:
        mant /= 10.0
        exp += 1
    fmt_str = f"{{:.{sig - 1}f}}"
    return f"{fmt_str.format(mant)}\\times 10^{{{exp}}}"


def fmt_fixed(val: float, decimals: int = 4) -> str:
    return f"{val:.{decimals}f}"


def fmt_int_comma(val: int) -> str:
    return f"{val:,}".replace(",", "{,}")


def tex_escape(s: str) -> str:
    return (
        s.replace("\\", "\\textbackslash{}")
        .replace("_", "\\_")
        .replace("%", "\\%")
        .replace("&", "\\&")
        .replace("#", "\\#")
    )


def write_macros(data: dict) -> None:
    GEN_DIR.mkdir(parents=True, exist_ok=True)
    sl = data.get("sci_ledger", {"short_key": "standalone-dry-run", "git_commit": "standalone", "is_dirty": False})
    assert sl.get("short_key"), "Missing sci_ledger.short_key"

    summary = data["summary"]
    part_a = data["part_a_pde_closing_gap_svd"]
    ladder = {row["rank_n"]: row for row in part_a["ladder"]}
    part_b = data["part_b_nonlinear_widths"]
    tree = part_b["assouad_tree_decoder"]
    tree_k = {row["K"]: row for row in tree["per_depth"]}
    cov_1d = {row["k"]: row for row in part_b["covering_number_blowup"]["one_dim_n1_blowup"]}
    cov_mg = {row["m"]: row for row in part_b["covering_number_blowup"]["multi_gap_p4_n2_blowup"]}
    floor_rows = {int(row["L_D"]): row for row in part_b["stable_encoder_decoder_floor"]["rows"]}

    part_c = data["part_c_quantized_poset_routing"]
    smooth = part_c["smooth_chart_routing"]
    smooth_b = {row["B_bits"]: row for row in smooth["rows"]}
    lin = part_c["linear_subspace_quantization"]
    lin_b = {row["B_total"]: row for row in lin["rows"]}
    unr = part_c["unrouted_vs_routed_floor"]
    unr_b = {row["B_bits"]: row for row in unr["rows"]}

    repo_state = "clean" if not sl.get("is_dirty") else "active-workspace"
    macros = [
        "% Machine-generated from fa4_poset_widths_results.json (do not edit manually)",
        f"\\providecommand{{\\valRunKey}}{{{sl['short_key']}}}",
        f"\\providecommand{{\\valGitCommitShort}}{{{sl['git_commit'][:7]}}}",
        f"\\providecommand{{\\valRunRepoState}}{{{repo_state}}}",
        f"\\providecommand{{\\valTotalWallSec}}{{{fmt_fixed(summary['total_wall_sec'], 3)}}}",
        f"\\providecommand{{\\valPeakRssMib}}{{{fmt_fixed(summary['peak_rss_mib'], 2)}}}",
        f"\\providecommand{{\\valPdeGridNx}}{{{part_a['grid_nx']}}}",
        f"\\providecommand{{\\valPdeDofs}}{{{fmt_int_comma(part_a['pde_dofs'])}}}",
        f"\\providecommand{{\\valPdeSnaps}}{{{part_a['snapshots_total']}}}",
        f"\\providecommand{{\\valPdeSnapsPerStratum}}{{{part_a['snapshots_total'] // part_a['K_charts']}}}",
        f"\\providecommand{{\\valPdeKCharts}}{{{part_a['K_charts']}}}",
        f"\\providecommand{{\\valPdeSnapSec}}{{{fmt_fixed(part_a['snapshot_sec'], 2)}}}",
        f"\\providecommand{{\\valPdeGlobSlope}}{{{fmt_fixed(part_a['global_svd_ols_log_slope'], 4)}}}",
        f"\\providecommand{{\\valPdeGlobMaxSlope}}{{{fmt_fixed(part_a['global_svd_max_ols_log_slope'], 4)}}}",
        f"\\providecommand{{\\valPdeDistinctCuts}}{{{part_a['distinct_cell_cuts']}}}",
    ]

    for rank_n, name in [
        (2, "Two"), (4, "Four"), (6, "Six"), (8, "Eight"),
        (12, "Twelve"), (16, "Sixteen"), (20, "Twenty"), (24, "TwentyFour"),
    ]:
        row = ladder[rank_n]
        macros.append(f"\\providecommand{{\\valRank{name}Glob}}{{{fmt_sci_tex(row['global_svd_rel_err'])}}}")
        macros.append(f"\\providecommand{{\\valRank{name}Chart}}{{{fmt_sci_tex(row['poset_chart_rel_err'])}}}")
        ratio = row["ratio_global_over_chart"]
        ratio_str = fmt_sci_tex(ratio) if ratio >= 1e4 else f"{ratio:.2f}"
        macros.append(f"\\providecommand{{\\valRank{name}Ratio}}{{{ratio_str}}}")
        macros.append(f"\\providecommand{{\\valRank{name}GlobMax}}{{{fmt_sci_tex(row['global_svd_max_err'])}}}")
        macros.append(f"\\providecommand{{\\valRank{name}ChartMax}}{{{fmt_sci_tex(row['poset_chart_max_err'])}}}")
        ratio_m = row["ratio_max_global_over_chart"]
        ratio_m_str = fmt_sci_tex(ratio_m) if ratio_m >= 1e4 else f"{ratio_m:.2f}"
        macros.append(f"\\providecommand{{\\valRank{name}RatioMax}}{{{ratio_m_str}}}")

    macros.extend([
        f"\\providecommand{{\\valAssouadGridNx}}{{{fmt_int_comma(tree['grid_nx'])}}}",
        f"\\providecommand{{\\valAssouadOffgridN}}{{{tree['n_offgrid_eval']}}}",
        f"\\providecommand{{\\valAssouadBound}}{{{fmt_fixed(tree['lean_lipschitz_bound'], 2)}}}",
        f"\\providecommand{{\\valAssouadEmpKOne}}{{{fmt_fixed(tree_k[1]['empirical_lipschitz_max'], 2)}}}",
        f"\\providecommand{{\\valAssouadEmpKTwo}}{{{fmt_fixed(tree_k[2]['empirical_lipschitz_max'], 2)}}}",
        f"\\providecommand{{\\valAssouadEmpKThree}}{{{fmt_fixed(tree_k[3]['empirical_lipschitz_max'], 2)}}}",
        f"\\providecommand{{\\valAssouadErrKOne}}{{{fmt_fixed(tree_k[1]['max_continuous_approx_err'], 3)}}}",
        f"\\providecommand{{\\valAssouadErrKTwo}}{{{fmt_fixed(tree_k[2]['max_continuous_approx_err'], 3)}}}",
        f"\\providecommand{{\\valAssouadErrKThree}}{{{fmt_fixed(tree_k[3]['max_continuous_approx_err'], 5)}}}",
        f"\\providecommand{{\\valAssouadBoundKThree}}{{{fmt_fixed(tree_k[3]['lean_approx_err_bound'], 5)}}}",
        f"\\providecommand{{\\valAssouadNodesKThree}}{{{fmt_int_comma(tree_k[3]['grid_nodes'])}}}",
        f"\\providecommand{{\\valOneDimProd}}{{{fmt_fixed(cov_1d[64]['product_L_times_eps'], 2)}}}",
        f"\\providecommand{{\\valOneDimMinLSixtyFour}}{{{fmt_fixed(cov_1d[64]['min_L_for_R1'], 2)}}}",
        f"\\providecommand{{\\valMultiGapMinLmTwo}}{{{fmt_fixed(cov_mg[2]['min_L_at_k_opt_R1'], 4)}}}",
        f"\\providecommand{{\\valMultiGapMinLmFive}}{{{fmt_fixed(cov_mg[5]['min_L_at_k_opt_R1'], 4)}}}",
        f"\\providecommand{{\\valMultiGapKOptFive}}{{{cov_mg[5]['k_opt']}}}",
        f"\\providecommand{{\\valMultiGapMFive}}{{{cov_mg[5]['M']}}}",
        f"\\providecommand{{\\valStableFloorRatio}}{{{fmt_fixed(summary['stable_floor_tight_ratio'], 4)}}}",
        f"\\providecommand{{\\valStableFloorLDTwo}}{{{fmt_fixed(floor_rows[2]['lean_floor_c2_over_8LDLE'], 4)}}}",
        f"\\providecommand{{\\valStableEmpLDTwo}}{{{fmt_fixed(floor_rows[2]['empirical_uniform_error'], 4)}}}",
        f"\\providecommand{{\\valStableFloorLDSixteen}}{{{fmt_fixed(floor_rows[16]['lean_floor_c2_over_8LDLE'], 5)}}}",
        f"\\providecommand{{\\valStableEmpLDSixteen}}{{{fmt_fixed(floor_rows[16]['empirical_uniform_error'], 5)}}}",
        f"\\providecommand{{\\valQuantSmoothFitted}}{{{fmt_fixed(smooth['fitted_log_slope'], 4)}}}",
        f"\\providecommand{{\\valQuantSmoothExact}}{{{fmt_fixed(smooth['theoretical_log_slope'], 4)}}}",
        f"\\providecommand{{\\valQuantSmoothErrFour}}{{{fmt_fixed(smooth_b[4]['empirical_max_err'], 4)}}}",
        f"\\providecommand{{\\valQuantSmoothErrFourteen}}{{{fmt_sci_tex(smooth_b[14]['empirical_max_err'])}}}",
        f"\\providecommand{{\\valQuantSmoothErrEighteen}}{{{fmt_sci_tex(smooth_b[18]['empirical_max_err'])}}}",
        f"\\providecommand{{\\valQuantLinearSqrtSlope}}{{{fmt_fixed(lin['fitted_slope_vs_sqrt_B_pay'], 4)}}}",
        f"\\providecommand{{\\valQuantLinearRho}}{{{fmt_fixed(lin['rho'], 2)}}}",
        f"\\providecommand{{\\valQuantLinearBeta}}{{{fmt_fixed(lin['beta'], 4)}}}",
        f"\\providecommand{{\\valQuantLinearErrFive}}{{{fmt_fixed(lin_b[5]['empirical_max_err'], 4)}}}",
        f"\\providecommand{{\\valQuantLinearErrHundredOne}}{{{fmt_sci_tex(lin_b[101]['empirical_max_err'])}}}",
        f"\\providecommand{{\\valUnroutedQuantFloor}}{{{fmt_fixed(unr_b[14]['unrouted_quantized_err'], 4)}}}",
        f"\\providecommand{{\\valUnroutedLeanBound}}{{{fmt_fixed(unr_b[14]['lean_unrouted_floor_bound'], 4)}}}",
        f"\\providecommand{{\\valUnroutedAsympFloor}}{{{fmt_fixed(unr['asymptotic_O1_floor'], 5)}}}",
        f"\\providecommand{{\\valUnroutedKFourFloor}}{{{fmt_fixed(unr_b[14]['unrouted_k4_stratum_err'], 4)}}}",
        f"\\providecommand{{\\valUnroutedKFourAsymp}}{{{fmt_fixed(unr['k4_unrouted_asymp_floor'], 4)}}}",
        f"\\providecommand{{\\valUnroutedKFourLip}}{{{fmt_fixed(unr['k4_unrouted_empirical_lip'], 2)}}}",
        f"\\providecommand{{\\valRoutedQuantErr}}{{{fmt_sci_tex(unr_b[14]['routed_k4_stratum_err'])}}}",
        f"\\providecommand{{\\valRoutedKFourErrFour}}{{{fmt_fixed(unr_b[4]['routed_k4_stratum_err'], 4)}}}",
        f"\\providecommand{{\\valRoutedKFourSlope}}{{{fmt_fixed(unr['routed_k4_fitted_log_slope'], 4)}}}",
        f"\\providecommand{{\\valRoutedKFourExactSlope}}{{{fmt_fixed(unr['routed_k4_exact_log_slope'], 4)}}}",
    ])

    (GEN_DIR / "macros.tex").write_text("\n".join(macros) + "\n", encoding="utf-8")


def tex_escape_code(s: str) -> str:
    return (
        s.replace("\\", "\\textbackslash{}")
        .replace("_", "\\_\\allowbreak{}")
        .replace("%", "\\%")
        .replace("&", "\\&")
        .replace("#", "\\#")
    )


def write_traceability_table() -> None:
    GEN_DIR.mkdir(parents=True, exist_ok=True)
    trace = tomllib.loads(TRACE_TOML.read_text(encoding="utf-8"))
    lemmas = trace["lemmas"]

    lines = [
        "% Machine-generated from facts/lean_traceability.toml (do not edit manually)",
        "\\begin{table}[htbp]",
        "\\centering",
        "\\caption{Machine-verified Lean~4 traceability map for all thirteen propositions across the four \\texttt{FaMathlib.FA4} modules (zero \\texttt{sorry}, zero custom axioms).}",
        "\\label{tab:lean_traceability}",
        "\\scriptsize",
        "\\setlength{\\tabcolsep}{4pt}",
        "\\begin{tabular}{@{}lll>{\\raggedright\\arraybackslash}p{4.6cm}>{\\raggedright\\arraybackslash}p{5.5cm}@{}}",
        "\\toprule",
        "ID & Status & Paper Ref. & Bridge Structure & Lean Declaration(s) \\\\",
        "\\midrule",
    ]
    for lem in lemmas:
        lid = tex_escape(lem["id"])
        status = lem["status"].capitalize()
        lbl = lem["latex_label"]
        ref_cmd = "Obs." if lbl.startswith("obs:") else "Thm."
        paper_ref = f"{ref_cmd}~\\ref{{{lbl}}}"
        bridges = lem.get("bridge_structures", [])
        bridge_str = ", ".join(f"\\texttt{{{tex_escape_code(b.split('.')[-1])}}}" for b in bridges) if bridges else "---"
        decls = lem.get("verified_decls", [])
        if lem["status"] == "refuted":
            if lid == "L-FA4-003":
                decl_str = f"Refuted by \\texttt{{{tex_escape_code('gap_closing_jump_nwidth_lower_bound')}}}"
            elif lid == "L-FA4-005":
                decl_str = f"Refuted by \\texttt{{{tex_escape_code('treeDecoder_uniform_lipschitz')}}}"
            elif lid == "L-FA4-006":
                decl_str = (
                    f"Refuted by \\texttt{{{tex_escape_code('multi_gap_covering_blowup')}}}, "
                    f"\\texttt{{{tex_escape_code('stable_encoder_decoder_jump_floor')}}}"
                )
            elif lid == "L-FA4-011":
                decl_str = f"Refuted by \\texttt{{{tex_escape_code('quantized_poset_smooth_chart_exp_decay')}}}"
            else:
                decl_str = "---"
        else:
            short_decls = [f"\\texttt{{{tex_escape_code(d.split('.')[-1])}}}" for d in decls]
            decl_str = ", ".join(short_decls)
        lines.append(f"{lid} & {status} & {paper_ref} & {bridge_str} & {decl_str} \\\\")

    lines.extend([
        "\\bottomrule",
        "\\end{tabular}",
        "\\end{table}",
    ])
    (GEN_DIR / "traceability_table.tex").write_text("\n".join(lines) + "\n", encoding="utf-8")


def draw_fig_topology_and_assouad() -> None:
    FIGS_DIR.mkdir(parents=True, exist_ok=True)
    fig = plt.figure(figsize=(13.6, 5.6))
    gs = GridSpec(1, 2, figure=fig, width_ratios=[1.0, 1.04], wspace=0.14)

    # Panel (a): Variable-topology closing-gap stratification & hybrid router bits
    ax1 = fig.add_subplot(gs[0, 0])
    ax1.set_xlim(0, 10)
    ax1.set_ylim(0, 10)
    ax1.axis("off")
    ax1.set_title("(a) Closing-Gap Poset Stratification & Router Coding", loc="left", pad=8)

    # Top: Physical manifold jump
    ax1.add_patch(patches.FancyBboxPatch((0.15, 6.25), 3.70, 3.05, boxstyle="round,pad=0.10",
                                         facecolor="#EEF5FC", edgecolor=OI_BLUE, lw=1.4))
    ax1.text(2.00, 8.95, r"Stratum $c = 0$ (Closed Baffle)", ha="center", va="center",
             fontsize=8.3, fontweight="bold", color=OI_BLUE)
    ax1.add_patch(patches.Rectangle((0.50, 6.65), 1.32, 1.80, facecolor="#D2E6F7", edgecolor=OI_BLUE, lw=1.0))
    ax1.add_patch(patches.Rectangle((2.18, 6.65), 1.32, 1.80, facecolor="#F8EFEA", edgecolor=OI_GRAY, lw=1.0))
    ax1.plot([2.00, 2.00], [6.65, 8.45], color=OI_DARK, lw=2.8)
    ax1.text(1.16, 7.55, r"$u = +1$", ha="center", va="center", fontsize=8.2, color=OI_BLUE, fontweight="bold")
    ax1.text(2.84, 7.55, r"$u = 0$", ha="center", va="center", fontsize=8.2, color=OI_GRAY, fontweight="bold")
    ax1.text(2.00, 6.42, r"Disconnected jump at $x_b$", ha="center", va="center", fontsize=7.4, color=OI_DARK)

    ax1.add_patch(patches.FancyBboxPatch((6.10, 6.25), 3.75, 3.05, boxstyle="round,pad=0.10",
                                         facecolor="#EAF7F2", edgecolor=OI_GREEN, lw=1.4))
    ax1.text(7.975, 8.95, r"Stratum $c = 1$ (Open Aperture)", ha="center", va="center",
             fontsize=7.8, fontweight="bold", color=OI_GREEN)
    ax1.add_patch(patches.Rectangle((6.45, 6.65), 3.05, 1.80, facecolor="#D6F0E6", edgecolor=OI_GREEN, lw=1.0))
    ax1.plot([7.975, 7.975], [6.65, 7.55], color=OI_DARK, lw=2.8)
    ax1.annotate("", xy=(8.75, 8.00), xytext=(7.20, 8.00),
                 arrowprops=dict(arrowstyle="->", color=OI_GREEN, lw=1.8))
    ax1.text(7.975, 8.23, "Coupled flux", ha="center", va="center", fontsize=7.6, color=OI_GREEN, fontweight="bold")
    ax1.text(7.975, 6.42, "Smooth pullback on chart", ha="center", va="center", fontsize=7.4, color=OI_DARK)

    ax1.annotate("", xy=(5.96, 7.75), xytext=(4.00, 7.75),
                 arrowprops=dict(arrowstyle="<->", color=OI_VERM, lw=1.8))
    ax1.text(4.98, 8.28, "Gap closes\n" + r"$\|u_0 - u_1\| > 0$", ha="center", va="center",
             fontsize=7.3, color=OI_VERM, fontweight="bold")

    # Middle comparison boxes (well-spaced)
    ax1.add_patch(patches.FancyBboxPatch((0.15, 3.35), 4.60, 2.30, boxstyle="round,pad=0.10",
                                         facecolor="#FFF3EB", edgecolor=OI_VERM, lw=1.3))
    ax1.text(2.45, 5.25, "Global Linear Subspace (Unlifted)", ha="center", va="center",
             fontsize=8.2, fontweight="bold", color=OI_VERM)
    ax1.text(2.45, 4.25,
             "Near-orthogonal jump increments\n"
             + r"Gram margin $\leq 3/2 \Rightarrow d_n(\mathcal{M}) \geq c\,n^{-1/2}$" + "\n"
             + r"Unrouted $(L_E, L_D)$ hits $O(1)$ floor",
             ha="center", va="center", fontsize=7.4, color=OI_DARK, linespacing=1.4)

    ax1.add_patch(patches.FancyBboxPatch((5.20, 3.35), 4.65, 2.30, boxstyle="round,pad=0.10",
                                         facecolor="#EFFAF5", edgecolor=OI_GREEN, lw=1.3))
    ax1.text(7.525, 5.25, r"$K$-Chart Poset Lifting (Stratified)", ha="center", va="center",
             fontsize=8.2, fontweight="bold", color=OI_GREEN)
    ax1.text(7.525, 4.25,
             r"Allocate $\lfloor n/K \rfloor$ modes per chart:" + "\n"
             + r"$\varepsilon \leq C\exp(-(\beta/(2K)^\alpha)\,n^\alpha)$" + "\n"
             + "Restores stretched-exp. decay",
             ha="center", va="center", fontsize=7.4, color=OI_DARK, linespacing=1.4)

    # Bottom: B-bit hybrid bitstream
    ax1.add_patch(patches.FancyBboxPatch((0.15, 0.25), 9.70, 2.55, boxstyle="round,pad=0.10",
                                         facecolor=OI_LIGHT, edgecolor=OI_BLUE, lw=1.3))
    ax1.text(5.00, 2.46, r"$B$-Bit Hybrid Poset-Routed Codebook ($K \cdot 2^{p b} \leq 2^B$)",
             ha="center", va="center", fontsize=8.3, fontweight="bold", color=OI_BLUE)

    ax1.add_patch(patches.Rectangle((0.40, 0.98), 2.35, 1.05, facecolor=OI_VERM, edgecolor=OI_DARK, lw=1.0, alpha=0.90))
    ax1.text(1.575, 1.505, "Router Bits\n" + r"$r = \lceil \log_2 K \rceil$", ha="center", va="center",
             fontsize=7.6, color="white", fontweight="bold", linespacing=1.3)
    ax1.add_patch(patches.Rectangle((2.90, 0.98), 6.70, 1.05, facecolor=OI_BLUE, edgecolor=OI_DARK, lw=1.0, alpha=0.90))
    ax1.text(6.25, 1.505,
             r"Payload: $b = \lfloor(B - r)/p\rfloor$ bits/coord in $[-R, R]^p$" + "\n"
             + r"Sharp rate: $\mathcal{O}(\exp(-(\gamma\ln 2 / p)\,B))$ [vs. POD $\alpha/(\alpha+1)$]",
             ha="center", va="center", fontsize=7.4, color="white", fontweight="bold", linespacing=1.35)
    ax1.text(5.00, 0.56, r"Discrete chart index $c \in \{0,\dots,K-1\}$ decouples jumps before continuous decoding",
             ha="center", va="center", fontsize=7.3, color=OI_DARK)

    # Panel (b): 16-ary Assouad Snowflake Tree Decoder in R^3
    ax2 = fig.add_subplot(gs[0, 1])
    ax2.set_xlim(0, 10)
    ax2.set_ylim(0, 10)
    ax2.axis("off")
    ax2.set_title(r"(b) 16-ary Assouad Snowflake Tree Decoder in 3D ($\mathbf{R}^3$)", loc="left", pad=8)

    ax2.add_patch(patches.FancyBboxPatch((0.15, 4.95), 4.65, 4.35, boxstyle="round,pad=0.10",
                                         facecolor="#FBF9F5", edgecolor=OI_ORANGE, lw=1.3))
    ax2.text(2.475, 8.95, r"Separated Subcubes $Q(k,w) \subset [0,1]^3$", ha="center", va="center",
             fontsize=8.2, fontweight="bold", color="#9E6200")
    ax2.add_patch(patches.Rectangle((0.62, 5.45), 3.70, 3.05, facecolor="white", edgecolor=OI_DARK, lw=1.2))
    for gx in range(3):
        for gy in range(3):
            x0 = 0.84 + gx * 1.14
            y0 = 5.63 + gy * 0.95
            active = (gx + gy * 3) < 8
            col = OI_BLUE if active else "#DDDDDD"
            ax2.add_patch(patches.Rectangle((x0, y0), 0.78, 0.64, facecolor=col,
                                            edgecolor=OI_BLUE if active else OI_GRAY, lw=1.0,
                                            alpha=0.85 if active else 0.5))
    ax2.add_patch(patches.Rectangle((0.75, 5.55), 0.96, 0.80, facecolor="none", edgecolor=OI_VERM, lw=1.4, ls="--"))
    ax2.text(2.475, 5.18, r"Side $4^{-k}$, collar margin $\frac{1}{16}4^{-(k-1)}$", ha="center", va="center",
             fontsize=7.3, color=OI_DARK)

    ax2.add_patch(patches.FancyBboxPatch((5.15, 4.95), 4.70, 4.35, boxstyle="round,pad=0.10",
                                         facecolor="#F5F8FC", edgecolor=OI_BLUE, lw=1.3))
    ax2.text(7.50, 8.95, "Telescoping Dyadic Tree Sum", ha="center", va="center",
             fontsize=8.2, fontweight="bold", color=OI_BLUE)
    ax2.plot([7.50, 6.25], [8.28, 7.50], color=OI_GRAY, lw=1.4)
    ax2.plot([7.50, 7.50], [8.28, 7.50], color=OI_GRAY, lw=1.4)
    ax2.plot([7.50, 8.75], [8.28, 7.50], color=OI_BLUE, lw=2.0)
    ax2.plot([8.75, 8.20], [7.50, 6.68], color=OI_BLUE, lw=2.0)
    ax2.plot([8.75, 9.30], [7.50, 6.68], color=OI_GRAY, lw=1.3)
    for px, py, fc in [(7.50, 8.28, OI_DARK), (6.25, 7.50, OI_GRAY), (7.50, 7.50, OI_GRAY),
                       (8.75, 7.50, OI_BLUE), (8.20, 6.68, OI_VERM), (9.30, 6.68, OI_GRAY)]:
        ax2.scatter([px], [py], s=48, color=fc, zorder=5)
    ax2.text(7.50, 8.55, r"$k=0$: $u(0)$", ha="center", va="center", fontsize=7.4, color=OI_DARK)
    ax2.text(7.50, 5.92,
             r"$D_K(z) = u(0) + \sum_{k=1}^K \phi_{k,w}(z)\,\Delta u_{k,w}$",
             ha="center", va="center", fontsize=6.9, color=OI_DARK)
    ax2.text(7.50, 5.26,
             r"$\|\Delta u_{k,w}\| \leq 4 C_{\mathrm{jump}} 4^{-k}$, err $\leq C_{\mathrm{jump}} 4^{-K}$",
             ha="center", va="center", fontsize=6.9, color=OI_DARK)

    # Bottom comparison box
    ax2.add_patch(patches.FancyBboxPatch((0.15, 0.25), 9.70, 4.30, boxstyle="round,pad=0.10",
                                         facecolor=OI_LIGHT, edgecolor=OI_PURPLE, lw=1.3))
    ax2.text(5.00, 4.20, r"Decoder-Only Bypass vs. Bidirectional $(L_E, L_D)$ Stability Obstruction",
             ha="center", va="center", fontsize=8.3, fontweight="bold", color="#7A325C")

    ax2.add_patch(patches.FancyBboxPatch((0.38, 0.48), 4.42, 3.30, boxstyle="round,pad=0.08",
                                         facecolor="white", edgecolor=OI_BLUE, lw=1.1))
    ax2.text(2.59, 3.45, r"Decoder-Only Lipschitz ($D_K: \mathbf{R}^3 \to H$)", ha="center", va="center",
             fontsize=7.6, fontweight="bold", color=OI_BLUE)
    ax2.text(2.59, 1.92,
             r"Scale split for $\|z_1 - z_2\|_\infty = d$:" + "\n"
             + r"$\bullet$ Close levels (1 term): $\leq 64 C_{\mathrm{jump}} d$" + "\n"
             + r"$\bullet$ Far levels (tail $\frac{4}{3}$): $\leq \frac{512}{3} C_{\mathrm{jump}} d$" + "\n"
             + r"$\mathrm{Lip}(D_K) \leq \frac{704}{3} C_{\mathrm{jump}}$" + "\n"
             + r"(uniform in tree depth $K$)",
             ha="center", va="center", fontsize=7.2, color=OI_DARK, linespacing=1.38)

    ax2.add_patch(patches.FancyBboxPatch((5.20, 0.48), 4.42, 3.30, boxstyle="round,pad=0.08",
                                         facecolor="white", edgecolor=OI_VERM, lw=1.1))
    ax2.text(7.41, 3.45, r"Bidirectional $(L_E, L_D)$ Stability", ha="center", va="center",
             fontsize=7.9, fontweight="bold", color=OI_VERM)
    ax2.text(7.41, 1.92,
             r"When $E:[0,1]\to\mathbb{R}^n$ is $L_E$-Lip:" + "\n"
             + r"$2\varepsilon \geq \max_h (c_{\mathrm{jump}}\sqrt{h} - L_D L_E h)$" + "\n"
             + r"$\Rightarrow \varepsilon \geq c_{\mathrm{jump}}^2 / (8 L_D L_E)$ [$O(1)$ floor]" + "\n"
             + r"For $p > n$ moving gaps ($M=m^p$):" + "\n"
             + r"$L R \sqrt{n} \geq c_{\mathrm{jump}}\sqrt{m}/(4\sqrt{p}) \to \infty$",
             ha="center", va="center", fontsize=7.2, color=OI_DARK, linespacing=1.38)

    fig.savefig(FIGS_DIR / "fig_topology_and_assouad.pdf")
    plt.close(fig)


def draw_fig_pde_svd_and_nonlinear(data: dict) -> None:
    FIGS_DIR.mkdir(parents=True, exist_ok=True)
    part_a = data["part_a_pde_closing_gap_svd"]
    ladder = part_a["ladder"]
    ranks = np.array([r["rank_n"] for r in ladder], dtype=float)
    glob_err = np.array([r["global_svd_rel_err"] for r in ladder], dtype=float)
    chart_err = np.array([r["poset_chart_rel_err"] for r in ladder], dtype=float)
    glob_max = np.array([r["global_svd_max_err"] for r in ladder], dtype=float)
    chart_max = np.array([r["poset_chart_max_err"] for r in ladder], dtype=float)

    part_b = data["part_b_nonlinear_widths"]
    tree_rows = part_b["assouad_tree_decoder"]["per_depth"]
    tree_K = np.array([r["K"] for r in tree_rows], dtype=float)
    tree_lip = np.array([r["empirical_lipschitz_max"] for r in tree_rows], dtype=float)
    tree_bound = float(part_b["assouad_tree_decoder"]["lean_lipschitz_bound"])
    tree_err_bound = np.array([r["lean_approx_err_bound"] for r in tree_rows], dtype=float)

    mg_rows = part_b["covering_number_blowup"]["multi_gap_p4_n2_blowup"]
    mg_m = np.array([r["m"] for r in mg_rows], dtype=float)
    mg_L = np.array([r["min_L_at_k_opt_R1"] for r in mg_rows], dtype=float)

    floor_rows = part_b["stable_encoder_decoder_floor"]["rows"]
    fl_ld = np.array([r["L_D"] for r in floor_rows], dtype=float)
    fl_emp = np.array([r["empirical_uniform_error"] for r in floor_rows], dtype=float)
    fl_lean = np.array([r["lean_floor_c2_over_8LDLE"] for r in floor_rows], dtype=float)

    fig = plt.figure(figsize=(12.4, 8.6))
    gs = GridSpec(2, 2, figure=fig, hspace=0.36, wspace=0.28)

    # Panel (a): 2D Closing-Gap PDE SVD (RMS and Worst-Case Snapshot Max in physical L^2 norm)
    ax1 = fig.add_subplot(gs[0, 0])
    ax1.semilogy(ranks, glob_err, "o-", color=OI_VERM, lw=2.1, ms=6.0, label="Global physical SVD (RMS)")
    ax1.semilogy(ranks, glob_max, "o--", color=OI_ORANGE, lw=1.4, ms=4.8, alpha=0.9, label="Global physical SVD (Max)")
    ax1.semilogy(ranks, chart_err, "s-", color=OI_BLUE, lw=2.1, ms=6.0, label=r"Poset-chart lifted SVD ($K = 2$, RMS)")
    ax1.semilogy(ranks, chart_max, "s--", color=OI_SKY, lw=1.4, ms=4.8, alpha=0.95, label=r"Poset-chart lifted SVD ($K = 2$, Max)")

    # n^(-1/2) reference slope anchored at n=4
    ref_curve = glob_err[1] * np.sqrt(ranks[1] / ranks)
    ax1.semilogy(ranks, ref_curve, ":", color=OI_GRAY, lw=1.4,
                 label=rf"$O(n^{{-1/2}})$ ref. (OLS slope {part_a['global_svd_ols_log_slope']:.4f})")

    last_row = ladder[-1]
    rank8_row = next(r for r in ladder if r["rank_n"] == 8)
    ax1.annotate(
        rf"$n = 24$: ${fmt_sci_tex(last_row['ratio_global_over_chart'])}\times$ RMS drop" + "\n"
        + rf"(${fmt_sci_tex(last_row['global_svd_rel_err'])}$ vs. ${fmt_sci_tex(last_row['poset_chart_rel_err'])}$)",
        xy=(24, chart_err[-1]),
        xytext=(10.5, 4.5e-5),
        fontsize=8.0,
        fontweight="bold",
        color=OI_BLUE,
        bbox=dict(boxstyle="round,pad=0.3", fc="#EEF5FC", ec=OI_BLUE, lw=0.9),
        arrowprops=dict(arrowstyle="->", color=OI_BLUE, lw=1.3),
    )
    ax1.annotate(
        rf"$n = 8$: ${rank8_row['ratio_global_over_chart']:.2f}\times$",
        xy=(8, chart_err[3]),
        xytext=(3.2, 2.2e-5),
        fontsize=7.8,
        color=OI_DARK,
        arrowprops=dict(arrowstyle="->", color=OI_GRAY, lw=1.0),
    )

    ax1.set_title(
        f"(a) 2D Closing-Gap PDE SVD ({part_a['pde_dofs']:,} DOFs, {part_a['snapshots_total']} Snapshots)",
        loc="left",
        pad=8,
    )
    ax1.set_xlabel(r"Total linear basis dimension $n$")
    ax1.set_ylabel(r"Relative physical $L^2$ error")
    ax1.set_xticks(ranks)
    ax1.set_ylim(2e-10, 1.2)
    ax1.grid(True, which="major", ls=":", alpha=0.5)
    ax1.legend(loc="lower left", fontsize=7.0, frameon=True, framealpha=0.95)

    # Panel (b): 16-ary Assouad Snowflake Tree Decoder
    ax2 = fig.add_subplot(gs[0, 1])
    x_pos = np.arange(len(tree_K))
    max_emp_lip = float(np.max(tree_lip))
    bars = ax2.bar(x_pos - 0.16, tree_lip, width=0.32, color=OI_BLUE, edgecolor=OI_DARK, lw=0.8,
                   label=rf"Assouad empirical Lip. ($\leq {max_emp_lip:.2f}$)")
    ax2.axhline(tree_bound, color=OI_VERM, ls="--", lw=1.7,
                label=rf"Lean bound $\frac{{704}}{{3}}C_{{\mathrm{{jump}}}} = {tree_bound:.1f}$")
    ax2.set_title(r"(b) Assouad Tree Uniform Lipschitz & Error", loc="left", pad=8)
    ax2.set_xticks(x_pos)
    ax2.set_xticklabels([f"$K={int(k)}$\n({16**int(k):,} nodes)" for k in tree_K])
    ax2.set_ylabel("Empirical Lipschitz slope", color=OI_BLUE)
    ax2.set_ylim(0, 740)
    ax2.grid(True, axis="y", ls=":", alpha=0.45)
    for b, val in zip(bars, tree_lip):
        ax2.text(b.get_x() + b.get_width() / 2, val + 14, f"{val:.1f}",
                 ha="center", va="bottom", fontsize=7.8, color=OI_BLUE, fontweight="bold")

    ax2_r = ax2.twinx()
    ax2_r.spines["top"].set_visible(False)
    ax2_r.semilogy(x_pos + 0.16, tree_err_bound, "D-", color=OI_GREEN, lw=1.9, ms=5.8,
                   label=r"Error bound $C_{\mathrm{jump}} 4^{-K}$")
    ax2_r.set_ylabel(r"Approximation bound $C_{\mathrm{jump}} 4^{-K}$", color=OI_GREEN)
    ax2_r.set_ylim(8e-3, 3.2)
    h1, l1 = ax2.get_legend_handles_labels()
    h2, l2 = ax2_r.get_legend_handles_labels()
    ax2.legend(h1 + h2, l1 + l2, loc="upper right", fontsize=7.4, frameon=True, framealpha=0.95, ncol=1)

    # Panel (c): Bidirectional (L_E, L_D) Stability Floor vs Boxcar-Mollified Surrogate
    ax3 = fig.add_subplot(gs[1, 0])
    ax3.loglog(fl_ld, fl_emp, "o-", color=OI_PURPLE, lw=2.2, ms=6.5,
               label=r"Boxcar-mollified $(1, L_D)$ surrogate ($2/(\sqrt{3}L_D)$)")
    ax3.loglog(fl_ld, fl_lean, "s--", color=OI_DARK, lw=1.7, ms=5.5,
               label=r"Lean floor $c_{\mathrm{jump}}^2/(8 L_D L_E)$")
    fl_ratio_last = float(floor_rows[-1]["ratio_emp_to_floor"])
    ax3.annotate(
        rf"Uniform ratio ${fl_ratio_last:.4f}\times$ ($\approx 4/\sqrt{{3}}$)" + "\n"
        + rf"$L_D = 16$: $\varepsilon = {fl_emp[-1]:.5f}$ vs. floor ${fl_lean[-1]:.5f}$",
        xy=(16, fl_emp[-1]), xytext=(4.8, 0.23),
        fontsize=7.9, fontweight="bold", color=OI_PURPLE,
        bbox=dict(boxstyle="round,pad=0.3", fc="#FAF3F7", ec=OI_PURPLE, lw=0.9),
        arrowprops=dict(arrowstyle="->", color=OI_PURPLE, lw=1.2),
    )
    ax3.set_title(r"(c) Bidirectional $(L_E = 1, L_D)$ Stability Floor", loc="left", pad=8)
    ax3.set_xlabel(r"Decoder Lipschitz constant $L_D$")
    ax3.set_ylabel(r"Uniform $L^2$ jump error $\varepsilon$")
    ax3.set_xticks(fl_ld)
    ax3.set_xticklabels([f"{int(v)}" for v in fl_ld])
    ax3.set_ylim(0.018, 1.5)
    ax3.grid(True, which="both", ls=":", alpha=0.45)
    ax3.legend(loc="upper right", fontsize=7.8, frameon=True, framealpha=0.95)

    # Panel (d): Multi-Gap Covering-Number Lipschitz Blowup (p = 4, n = 2)
    ax4 = fig.add_subplot(gs[1, 1])
    ax4.plot(mg_m, mg_L, "^-", color=OI_ORANGE, lw=2.2, ms=7.0,
             label=r"Minimum $L_D$ at $k_{\mathrm{opt}}$ ($p=4, n=2, R=1$)")
    ref_mg = mg_L[0] * np.sqrt(mg_m / mg_m[0])
    ax4.plot(mg_m, ref_mg, "--", color=OI_GRAY, lw=1.4,
             label=r"Algebraic $\sqrt{m}$ scaling")
    for xm, ym in zip(mg_m, mg_L):
        ax4.text(xm, ym + 0.08, f"{ym:.3f}", ha="center", va="bottom",
                 fontsize=8.0, fontweight="bold", color="#9E6200")
    ax4.annotate(
        rf"$m = 5$ ($M = 625$, $k_{{\mathrm{{opt}}}} = 24$):" + "\n"
        + rf"$L_D \geq {mg_L[-1]:.4f}$ (diverges as $m \to \infty$)",
        xy=(mg_m[-1], mg_L[-1]), xytext=(2.15, 1.48),
        fontsize=8.0, fontweight="bold", color="#9E6200",
        bbox=dict(boxstyle="round,pad=0.3", fc="#FFF8EB", ec=OI_ORANGE, lw=0.9),
        arrowprops=dict(arrowstyle="->", color=OI_ORANGE, lw=1.2),
    )
    ax4.set_title(r"(d) Multi-Gap Covering Blowup ($p = 4 > n = 2$)", loc="left", pad=8)
    ax4.set_xlabel(r"Discrete states per gap $m$ ($M = m^4$ snapshots)")
    ax4.set_ylabel(r"Minimum decoder Lipschitz $L_D$ ($R = 1$)")
    ax4.set_xticks(mg_m)
    ax4.set_xticklabels([f"$m={int(m)}$\n($M={int(m)**4}$)" for m in mg_m])
    ax4.set_xlim(1.7, 5.3)
    ax4.set_ylim(0.0, 2.35)
    ax4.grid(True, which="major", ls=":", alpha=0.45)
    ax4.legend(loc="lower right", fontsize=7.8, frameon=True, framealpha=0.95)

    fig.savefig(FIGS_DIR / "fig_pde_svd_and_nonlinear.pdf")
    plt.close(fig)


def draw_fig_quantized_rate_distortion(data: dict) -> None:
    FIGS_DIR.mkdir(parents=True, exist_ok=True)
    part_c = data["part_c_quantized_poset_routing"]
    smooth = part_c["smooth_chart_routing"]
    s_rows = smooth["rows"]
    B_sm = np.array([r["B_bits"] for r in s_rows], dtype=float)
    err_sm = np.array([r["empirical_max_err"] for r in s_rows], dtype=float)
    ub_sm = np.array([r["lean_upper_bound"] for r in s_rows], dtype=float)
    lb_sm = np.array([r["lean_lower_bound"] for r in s_rows], dtype=float)

    lin = part_c["linear_subspace_quantization"]
    l_rows = lin["rows"]
    B_lin = np.array([r["B_total"] for r in l_rows], dtype=float)
    sqrtB_lin = np.array([r["sqrt_B_pay"] for r in l_rows], dtype=float)
    err_lin = np.array([r["empirical_max_err"] for r in l_rows], dtype=float)
    ub_lin = np.array([r["lean_bound"] for r in l_rows], dtype=float)

    unr = part_c["unrouted_vs_routed_floor"]
    u_rows = unr["rows"]
    B_unr = np.array([r["B_bits"] for r in u_rows], dtype=float)
    err_unr = np.array([r["unrouted_quantized_err"] for r in u_rows], dtype=float)
    lb_unr = np.array([r["lean_unrouted_floor_bound"] for r in u_rows], dtype=float)
    err_unr_k4 = np.array([r["unrouted_k4_stratum_err"] for r in u_rows], dtype=float)
    err_routed_k4 = np.array([r["routed_k4_stratum_err"] for r in u_rows], dtype=float)
    ref_routed_k4 = np.array([r["routed_k4_ref_2_pow_minus_B"] for r in u_rows], dtype=float)
    asymp_floor = float(unr["asymptotic_O1_floor"])

    fig = plt.figure(figsize=(12.2, 4.9))
    gs = GridSpec(1, 2, figure=fig, width_ratios=[1.1, 1.0], wspace=0.24)

    # Panel (a): Smooth-chart poset routing vs 2^B lower bound & linear-subspace quantization
    ax1 = fig.add_subplot(gs[0, 0])
    ax1.semilogy(B_sm, ub_sm, "--", color=OI_SKY, lw=1.5, label="Smooth-chart Lean upper bound")
    ax1.semilogy(B_sm, err_sm, "o-", color=OI_BLUE, lw=2.2, ms=6.0,
                 label=f"Smooth poset routing (slope {smooth['fitted_log_slope']:.4f})")
    ax1.semilogy(B_sm, lb_sm, ":", color=OI_DARK, lw=1.8,
                 label=rf"$2^B$ pigeonhole LB (slope {smooth['theoretical_log_slope']:.4f})")

    # Linear subspace subset up to B=17 on main axis, full range in inset
    mask_main = B_lin <= 18
    ax1.semilogy(B_lin[mask_main], err_lin[mask_main], "^-", color=OI_VERM, lw=2.0, ms=6.0,
                 label=r"Linear-chart POD quantization ($\alpha = 1$)")

    ax1.set_title("(a) Smooth Poset Routing vs. Linear-Chart Quantization", loc="left", pad=8)
    ax1.set_xlabel(r"Total bit budget $B$ (router + payload)")
    ax1.set_ylabel("Worst-case quantized error")
    ax1.set_xlim(3, 27)
    ax1.set_ylim(2e-5, 3.2)
    ax1.grid(True, which="major", ls=":", alpha=0.5)
    ax1.legend(loc="lower left", fontsize=7.5, frameon=True, framealpha=0.95)

    # Inset showing stretched-exponential log(err) vs sqrt(B_pay) over B_pay = 4..100
    ax_ins = inset_axes(ax1, width="38%", height="37%", loc="upper right", borderpad=1.0)
    ax_ins.semilogy(sqrtB_lin, err_lin, "^-", color=OI_VERM, lw=1.6, ms=4.5, label="Empirical")
    ax_ins.semilogy(sqrtB_lin, ub_lin, "--", color=OI_ORANGE, lw=1.2, label="Lean bound")
    ax_ins.set_title(f"Linear POD: slope {lin['fitted_slope_vs_sqrt_B_pay']:.4f}", fontsize=7.6, pad=3)
    ax_ins.set_xlabel(r"$\sqrt{B_{\mathrm{pay}}}$", fontsize=7.5, labelpad=1)
    ax_ins.tick_params(labelsize=7.0)
    ax_ins.grid(True, ls=":", alpha=0.4)

    # Panel (b): Unrouted O(1) floor vs simulated K=4 poset routing (same 2,048-cell grid)
    ax2 = fig.add_subplot(gs[0, 1])
    ax2.semilogy(B_unr, err_unr_k4, "^-", color=OI_ORANGE, lw=2.0, ms=6.2,
                 label=r"Unrouted $(1, 16)$ on $K=4$ 4-stratum")
    ax2.semilogy(B_unr, err_unr, "o-", color=OI_VERM, lw=2.0, ms=6.0,
                 label=r"Unrouted $(1, 16)$ on 1D moving-baffle")
    pos_mask = lb_unr > 0
    ax2.semilogy(B_unr[pos_mask], lb_unr[pos_mask], "s--", color=OI_PURPLE, lw=1.5, ms=4.8,
                 label=r"Lean unrouted floor $c_{\mathrm{jump}}^2/(8 L_D L_E) - L_D \delta_Q$")
    ax2.axhline(asymp_floor, color=OI_DARK, ls=":", lw=1.4,
                label=rf"1D asymptotic $\mathcal{{O}}(1)$ floor $= {asymp_floor:.5f}$")
    ax2.semilogy(B_unr, err_routed_k4, "D-", color=OI_GREEN, lw=2.2, ms=6.0,
                 label=rf"Simulated $K=4$ poset-routed (slope {unr['routed_k4_fitted_log_slope']:.4f})")
    ax2.semilogy(B_unr, 1.8 * ref_routed_k4, "--", color=OI_GRAY, lw=1.4,
                 label=r"Analytical $2^{-B}$ slope ref. ($\mathcal{O}(2^{-B})$)")

    ax2.annotate(
        rf"$B = 14$ ($2{{,}}048$ cells):" + "\n"
        + rf"Unrouted stalls: {err_unr_k4[-1]:.4f} ($K=4$), {err_unr[-1]:.4f} (1D)" + "\n"
        + rf"Simulated routed: ${fmt_sci_tex(err_routed_k4[-1])}$",
        xy=(14, err_routed_k4[-1]),
        xytext=(4.3, 4.5e-5),
        fontsize=7.6,
        fontweight="bold",
        color=OI_GREEN,
        bbox=dict(boxstyle="round,pad=0.3", fc="#EFFAF5", ec=OI_GREEN, lw=0.9),
        arrowprops=dict(arrowstyle="->", color=OI_GREEN, lw=1.3),
    )

    ax2.set_title("(b) Unrouted Quantization Floors vs. Simulated Poset Routing", loc="left", pad=8)
    ax2.set_xlabel(r"Total bit budget $B$")
    ax2.set_ylabel(r"Worst-case $L^2$ error ($2{,}048$ cells)")
    ax2.set_xticks(B_unr)
    ax2.set_ylim(1.2e-5, 22.0)
    ax2.grid(True, which="major", ls=":", alpha=0.5)
    ax2.legend(loc="upper right", fontsize=6.9, frameon=True, framealpha=0.95)

    fig.savefig(FIGS_DIR / "fig_quantized_rate_distortion.pdf")
    plt.close(fig)


def draw_graphical_abstract(data: dict) -> None:
    """Distinct 3-column architectural triptych at >= 1328 x 531 px (300 dpi) with NO 'Graphical Abstract' text."""
    # 15.0 x 6.0 inches @ 300 dpi => 4500 x 1800 px (5:2 aspect ratio)
    fig = plt.figure(figsize=(15.0, 6.0), dpi=300)
    ax = fig.add_axes([0.01, 0.01, 0.98, 0.98])
    ax.set_xlim(0, 15)
    ax.set_ylim(0, 6)
    ax.axis("off")

    # Background subtle header band
    ax.add_patch(patches.FancyBboxPatch((0.15, 5.15), 14.7, 0.70, boxstyle="round,pad=0.08",
                                        facecolor=OI_DARK, edgecolor="none"))
    ax.text(7.5, 5.50,
            "Approximation Widths, Stability Floors, and Quantized Poset Routing Across Topology Transitions",
            ha="center", va="center", fontsize=12.5, fontweight="bold", color="white")

    # Column 1: Linear Barrier & Poset Lifting
    ax.add_patch(patches.FancyBboxPatch((0.15, 0.25), 4.65, 4.65, boxstyle="round,pad=0.12",
                                        facecolor="#F4F8FC", edgecolor=OI_BLUE, lw=1.8))
    ax.text(2.475, 4.58, "1. Linear Width Wall vs. Poset Lifting",
            ha="center", va="center", fontsize=10.5, fontweight="bold", color=OI_BLUE)

    # Mini schematic of baffle closing
    ax.add_patch(patches.Rectangle((0.45, 3.05), 1.85, 1.15, facecolor="#D2E6F7", edgecolor=OI_BLUE, lw=1.1))
    ax.plot([1.375, 1.375], [3.05, 4.20], color=OI_DARK, lw=2.6)
    ax.text(0.92, 3.62, "u=1", ha="center", va="center", fontsize=8.5, fontweight="bold", color=OI_BLUE)
    ax.text(1.84, 3.62, "u=0", ha="center", va="center", fontsize=8.5, fontweight="bold", color=OI_GRAY)

    ax.add_patch(patches.Rectangle((2.65, 3.05), 1.85, 1.15, facecolor="#D6F0E6", edgecolor=OI_GREEN, lw=1.1))
    ax.plot([3.575, 3.575], [3.05, 3.60], color=OI_DARK, lw=2.6)
    ax.annotate("", xy=(4.1, 3.90), xytext=(3.05, 3.90),
                arrowprops=dict(arrowstyle="->", color=OI_GREEN, lw=1.8))
    ax.text(2.475, 2.75, "Gap closure => L2 jump across strata", ha="center", va="center",
            fontsize=8.5, color=OI_DARK, fontweight="bold")

    part_a = data["part_a_pde_closing_gap_svd"]
    last_pde = part_a["ladder"][-1]
    pde_slope = part_a["global_svd_ols_log_slope"]
    tree_b = data["part_b_nonlinear_widths"]["assouad_tree_decoder"]
    max_emp_lip = max(r["empirical_lipschitz_max"] for r in tree_b["per_depth"])
    tree_bound = float(tree_b["lean_lipschitz_bound"])
    floor_ratio = float(data["summary"]["stable_floor_tight_ratio"])
    smooth = data["part_c_quantized_poset_routing"]["smooth_chart_routing"]
    lin = data["part_c_quantized_poset_routing"]["linear_subspace_quantization"]
    unr_b14 = float(data["summary"]["unrouted_quant_floor_b14"])

    # Results pills in Col 1
    ax.add_patch(patches.FancyBboxPatch((0.40, 1.55), 4.15, 0.92, boxstyle="round,pad=0.08",
                                        facecolor="#FFF3EB", edgecolor=OI_VERM, lw=1.2))
    ax.text(2.475, 2.01,
            r"Global Linear Subspace: $d_n \geq c\,n^{-1/2}$" + "\n"
            + rf"2D PDE SVD: ${fmt_sci_tex(last_pde['global_svd_rel_err'])}$ ($n = 24$, slope ${pde_slope:.3f}$)",
            ha="center", va="center", fontsize=8.3, color=OI_VERM, fontweight="bold", linespacing=1.35)

    ax.add_patch(patches.FancyBboxPatch((0.40, 0.45), 4.15, 0.92, boxstyle="round,pad=0.08",
                                        facecolor="#EFFAF5", edgecolor=OI_GREEN, lw=1.2))
    ax.text(2.475, 0.91,
            r"$K$-Chart Lifting: $\exp(-(\beta/(2K)^\alpha) n^\alpha)$" + "\n"
            + rf"2D PDE SVD hits ${fmt_sci_tex(last_pde['poset_chart_rel_err'])}$ (${fmt_sci_tex(last_pde['ratio_global_over_chart'])}\times$ drop)",
            ha="center", va="center", fontsize=8.2, color=OI_GREEN, fontweight="bold", linespacing=1.35)

    # Column 2: Nonlinear Assouad Bypass vs Stable (L_E, L_D) Floor
    ax.add_patch(patches.FancyBboxPatch((5.15, 0.25), 4.70, 4.65, boxstyle="round,pad=0.12",
                                        facecolor="#FBF8FA", edgecolor=OI_PURPLE, lw=1.8))
    ax.text(7.50, 4.58, "2. Nonlinear Stability Dichotomy",
            ha="center", va="center", fontsize=10.5, fontweight="bold", color="#7A325C")

    # Decoder-only box
    ax.add_patch(patches.FancyBboxPatch((5.40, 2.85), 4.20, 1.40, boxstyle="round,pad=0.08",
                                        facecolor="white", edgecolor=OI_BLUE, lw=1.2))
    ax.text(7.50, 3.92, r"Unconstrained Encoder: 16-ary Assouad Tree ($\mathbb{R}^3$)",
            ha="center", va="center", fontsize=8.6, fontweight="bold", color=OI_BLUE)
    ax.text(7.50, 3.30,
            rf"Uniform $\mathrm{{Lip}}(D_K) \leq \frac{{704}}{{3}} C_{{\mathrm{{jump}}}}$ (emp. $\leq {max_emp_lip:.2f} < {tree_bound:.1f}$)" + "\n"
            + r"Exponential error $\leq C_{\mathrm{jump}} 4^{-K}$  [decoder-only bypass]",
            ha="center", va="center", fontsize=8.0, color=OI_DARK, linespacing=1.35)

    # Bidirectional stability box
    ax.add_patch(patches.FancyBboxPatch((5.40, 0.45), 4.20, 2.15, boxstyle="round,pad=0.08",
                                        facecolor="#FFF5F0", edgecolor=OI_VERM, lw=1.2))
    ax.text(7.50, 2.28, "Bidirectional Stability Restores Obstructions",
            ha="center", va="center", fontsize=8.8, fontweight="bold", color=OI_VERM)
    ax.text(7.50, 1.35,
            r"1. Stable $(L_E, L_D)$ pair on 1D $1/2$-" + "Hölder jump:\n"
            + rf"    $\varepsilon \geq c_{{\mathrm{{jump}}}}^2 / (8 L_D L_E)$   [$O(1)$ floor, mollifier ${floor_ratio:.2f}\times$]" + "\n"
            + r"2. Multi-gap $p > n$ transitions ($M = m^p$):" + "\n"
            + r"    $L R \sqrt{n} \geq c_{\mathrm{jump}} \sqrt{m}/(4 \sqrt{p}) \to \infty$",
            ha="center", va="center", fontsize=7.9, color=OI_DARK, linespacing=1.35)

    # Column 3: Quantized Poset Routing
    ax.add_patch(patches.FancyBboxPatch((10.20, 0.25), 4.65, 4.65, boxstyle="round,pad=0.12",
                                        facecolor="#F4FAF7", edgecolor=OI_GREEN, lw=1.8))
    ax.text(12.525, 4.58, r"3. Sharp $B$-Bit Poset Rate-Distortion",
            ha="center", va="center", fontsize=10.5, fontweight="bold", color=OI_GREEN)

    # Router + payload schematic
    ax.add_patch(patches.Rectangle((10.48, 3.35), 1.35, 0.85, facecolor=OI_VERM, edgecolor=OI_DARK, lw=1.0))
    ax.text(11.155, 3.775, r"$r = \lceil \log_2 K \rceil$" + "\nRouter Bits", ha="center", va="center",
            fontsize=8.1, color="white", fontweight="bold")
    ax.add_patch(patches.Rectangle((11.93, 3.35), 2.64, 0.85, facecolor=OI_BLUE, edgecolor=OI_DARK, lw=1.0))
    ax.text(13.25, 3.775, r"Payload $(B - r)/p$" + "\nSmooth Chart Coords", ha="center", va="center",
            fontsize=8.1, color="white", fontweight="bold")

    # Rate hierarchy pills
    ax.add_patch(patches.FancyBboxPatch((10.45, 2.02), 4.15, 1.05, boxstyle="round,pad=0.08",
                                        facecolor="white", edgecolor=OI_GREEN, lw=1.2))
    ax.text(12.525, 2.545,
            "Smooth-Chart Poset Routing (Sharp):\n"
            + r"$\exp(-(\gamma \ln 2 / p)\,B)$  [matches $2^B$ LB]" + "\n"
            + rf"Measured slope ${smooth['fitted_log_slope']:.4f}$ vs. ${smooth['theoretical_log_slope']:.4f}$",
            ha="center", va="center", fontsize=8.1, color=OI_GREEN, fontweight="bold", linespacing=1.3)

    ax.add_patch(patches.FancyBboxPatch((10.45, 1.15), 4.15, 0.72, boxstyle="round,pad=0.08",
                                        facecolor="white", edgecolor=OI_ORANGE, lw=1.1))
    ax.text(12.525, 1.51,
            "Linear-Chart POD Quantization:\n"
            + rf"$\exp(-c\,(B - r)^{{\alpha/(\alpha+1)}})$  [slope ${lin['fitted_slope_vs_sqrt_B_pay']:.4f}$]",
            ha="center", va="center", fontsize=8.0, color="#9E6200", fontweight="bold", linespacing=1.3)

    ax.add_patch(patches.FancyBboxPatch((10.45, 0.45), 4.15, 0.56, boxstyle="round,pad=0.08",
                                        facecolor="#FFF3EB", edgecolor=OI_VERM, lw=1.1))
    ax.text(12.525, 0.73, rf"Unrouted $(L_E, L_D)$ Quantized: Stalls at ${unr_b14:.4f}$",
            ha="center", va="center", fontsize=8.1, color=OI_VERM, fontweight="bold")

    # Arrows connecting columns
    ax.annotate("", xy=(5.12, 2.6), xytext=(4.83, 2.6),
                arrowprops=dict(arrowstyle="->", color=OI_DARK, lw=2.0))
    ax.annotate("", xy=(10.17, 2.6), xytext=(9.88, 2.6),
                arrowprops=dict(arrowstyle="->", color=OI_DARK, lw=2.0))

    png_path = PAPER_DIR / "graphical_abstract.png"
    pdf_path = PAPER_DIR / "graphical_abstract.pdf"
    fig.savefig(png_path, dpi=300, bbox_inches="tight", pad_inches=0.08)
    fig.savefig(pdf_path, bbox_inches="tight", pad_inches=0.08)
    plt.close(fig)

    with Image.open(png_path) as im:
        w, h = im.size
        assert w >= 1328 and h >= 531, f"Graphical abstract too small: {w}x{h}"
        print(f"Verified graphical_abstract.png dimensions: {w} x {h} px (300 dpi)")


def main() -> None:
    data = json.loads(RESULTS_JSON.read_text(encoding="utf-8"))
    write_macros(data)
    write_traceability_table()
    draw_fig_topology_and_assouad()
    draw_fig_pde_svd_and_nonlinear(data)
    draw_fig_quantized_rate_distortion(data)
    draw_graphical_abstract(data)
    print("All FA-4 paper assets generated successfully.")


if __name__ == "__main__":
    main()
