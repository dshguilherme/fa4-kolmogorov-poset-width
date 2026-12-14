# FA-4 Reproducibility Package: Kolmogorov n-Widths, Assouad Snowflake Decoders, and Quantized Poset Routing

> **Verified v2.0.0 Archive:** Zenodo DOI [`10.5281/zenodo.25173331`](https://doi.org/10.5281/zenodo.25173331) (Concept DOI [`10.5281/zenodo.25138466`](https://doi.org/10.5281/zenodo.25138466), updated 2026-12-13).


Standalone verification and benchmark archive accompanying:
*Kolmogorov n-Widths, Assouad Snowflake Decoders, and Sharp Quantized Poset Routing Across Variable-Topology Manifolds* (Guilherme Henrique da Silva and Arcanjo Lenzi).

## Contents

- `lean/FaMathlib/FA4/`: Zero-`sorry`, zero-custom-axiom Lean 4 formalizations (`KolmogorovWidth.lean`, `ChartLifting.lean`, `NonlinearWidth.lean`, `QuantizedPoset.lean`) plus `Lib/OperatorBounds.lean` and `lakefile.toml` (Lean `v4.35.0`).
- `witnesses/FA4/`: Deterministic SymPy + NumPy verification witnesses (`verify_wave_1.py`, `verify_wave_2.py`, `verify_wave_3.py`) and recorded wave JSON outputs.
- `benchmarks/`: Main 2D closing-gap PDE SVD + nonlinear width + quantized poset-routing benchmark (`bench_fa4_poset_widths.py`, standalone `bench_common.py`, and recorded `results/fa4_poset_widths_results.json`).
- `paper/`: Asset generator (`build_paper_assets.py`), SymPy manuscript verifier (`audit_arma/verify_manuscript_sympy.py`), and fact ledgers (`facts/*.toml`).

## Standalone Execution

```bash
# 1. SymPy symbolic theorem verification
python3 paper/audit_arma/verify_manuscript_sympy.py

# 2. Deterministic Wave 1-3 witnesses
python3 witnesses/FA4/verify_wave_1.py
python3 witnesses/FA4/verify_wave_2.py
python3 witnesses/FA4/verify_wave_3.py

# 3. Full CPU benchmark suite (dry-run writes benchmarks/results/fa4_poset_widths_results.json)
OMP_NUM_THREADS=4 OPENBLAS_NUM_THREADS=4 python3 benchmarks/bench_fa4_poset_widths.py --dry-run

# 4. Regenerate paper macros, traceability table, and vector figures
python3 paper/build_paper_assets.py
```

Requires Python >= 3.11 with `numpy`, `scipy`, `sympy`, `matplotlib`, and `pillow`.
