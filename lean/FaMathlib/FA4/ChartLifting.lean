import FaMathlib.FA4.KolmogorovWidth
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace FaMathlib.FA4

open scoped BigOperators

/-- Continuum-bridge structure for a poset-stratified solution manifold `M ⊆ H`
    covered by `K` fixed-topology charts, each admitting stretched-exponential
    Kolmogorov approximation after lifting to its branched chart coordinates. -/
structure PosetChartLiftedManifold (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (M : Set H) (K : ℕ) where
  hK : 1 ≤ K
  chart : Fin K → Set H
  cover : M ⊆ ⋃ c : Fin K, chart c
  C : ℝ
  hC : 0 ≤ C
  beta : ℝ
  hbeta : 0 < beta
  alpha : ℝ
  halpha : 0 < alpha
  stratumApprox : ∀ (c : Fin K) (m : ℕ),
    ∃ V : Submodule ℝ H, FiniteDimensional ℝ V ∧
      Module.finrank ℝ V ≤ m ∧
      ∀ u ∈ chart c, ∃ v ∈ V, ‖u - v‖ ≤ C * Real.exp (-beta * (m : ℝ) ^ alpha)

/-- Integer division floor lower bound: for `1 ≤ K ≤ n`, `(n : ℝ) / (2 * K) ≤ ((n / K : ℕ) : ℝ)`. -/
theorem nat_div_ge_half_real {n K : ℕ} (hK : 1 ≤ K) (hn : K ≤ n) :
    (n : ℝ) / (2 * (K : ℝ)) ≤ ((n / K : ℕ) : ℝ) := by
  have hK_pos : 0 < K := lt_of_lt_of_le Nat.zero_lt_one hK
  have hq_ge1 : 1 ≤ n / K := (Nat.le_div_iff_mul_le hK_pos).mpr (by simpa using hn)
  have hrem_lt : n % K < K := Nat.mod_lt n hK_pos
  have hdiv_eq : K * (n / K) + n % K = n := Nat.div_add_mod n K
  have hnat_le : n ≤ 2 * K * (n / K) := by
    have hK_le : K ≤ K * (n / K) := Nat.le_mul_of_pos_right K (lt_of_lt_of_le Nat.zero_lt_one hq_ge1)
    have h2mul : 2 * K * (n / K) = K * (n / K) + K * (n / K) := by ring
    omega
  have hreal_le : (n : ℝ) ≤ 2 * (K : ℝ) * ((n / K : ℕ) : ℝ) := by
    exact_mod_cast hnat_le
  have h2K_pos : (0 : ℝ) < 2 * (K : ℝ) := by
    have : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
    linarith
  exact (div_le_iff₀ h2K_pos).mpr (by linarith)

/-- Constructive poset-chart lifting theorem (`L-FA4-004`):
    given total linear-basis budget `n ≥ K` across `K` fixed-topology charts, allocating
    `m = n / K` degrees of freedom per chart yields a piecewise-linear chart family
    `V : Fin K → Submodule ℝ H` whose total dimension sum is at most `n` and whose
    best-in-chart approximation error preserves stretched-exponential decay
    `C * exp (-(beta / (2 * K)^alpha) * n^alpha)`. -/
theorem chart_lifted_exponential_decay {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {M : Set H} {K : ℕ}
    (L : PosetChartLiftedManifold H M K) {n : ℕ} (hn : K ≤ n) :
    ∃ V : Fin K → Submodule ℝ H,
      (∑ c : Fin K, Module.finrank ℝ (V c)) ≤ n ∧
      ∀ u ∈ M, ∃ c : Fin K, ∃ v ∈ V c,
        ‖u - v‖ ≤ L.C * Real.exp (-(L.beta / (2 * (K : ℝ)) ^ L.alpha) * (n : ℝ) ^ L.alpha) := by
  classical
  let m : ℕ := n / K
  let chooseV : ∀ c : Fin K, { V : Submodule ℝ H //
      Module.finrank ℝ V ≤ m ∧
      ∀ u ∈ L.chart c, ∃ v ∈ V, ‖u - v‖ ≤ L.C * Real.exp (-L.beta * (m : ℝ) ^ L.alpha) } :=
    fun c =>
      ⟨Classical.choose (L.stratumApprox c m),
        (Classical.choose_spec (L.stratumApprox c m)).2⟩
  let V : Fin K → Submodule ℝ H := fun c => (chooseV c).1
  refine ⟨V, ?_, ?_⟩
  · calc
      ∑ c : Fin K, Module.finrank ℝ (V c)
          ≤ ∑ _c : Fin K, m := Finset.sum_le_sum (fun c _ => (chooseV c).2.1)
      _ = K * m := by rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]
      _ ≤ n := Nat.mul_div_le n K
  · intro u hu
    have hu_union : u ∈ ⋃ c : Fin K, L.chart c := L.cover hu
    rcases Set.mem_iUnion.mp hu_union with ⟨c, hc⟩
    obtain ⟨v, hv_mem, hv_err⟩ := (chooseV c).2.2 u hc
    refine ⟨c, v, hv_mem, ?_⟩
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one L.hK)
    have h2K_pos : (0 : ℝ) < 2 * (K : ℝ) := by linarith
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hfloor : (n : ℝ) / (2 * (K : ℝ)) ≤ (m : ℝ) := nat_div_ge_half_real L.hK hn
    have hrpow : ((n : ℝ) / (2 * (K : ℝ))) ^ L.alpha ≤ (m : ℝ) ^ L.alpha := by
      refine Real.rpow_le_rpow ?_ hfloor (le_of_lt L.halpha)
      exact div_nonneg hn_nonneg (le_of_lt h2K_pos)
    have hdiv_rpow : ((n : ℝ) / (2 * (K : ℝ))) ^ L.alpha =
        (n : ℝ) ^ L.alpha / (2 * (K : ℝ)) ^ L.alpha :=
      Real.div_rpow hn_nonneg (le_of_lt h2K_pos) L.alpha
    have hexp_arg :
        -(L.beta / (2 * (K : ℝ)) ^ L.alpha) * (n : ℝ) ^ L.alpha ≥ -L.beta * (m : ℝ) ^ L.alpha := by
      have h1 : (n : ℝ) ^ L.alpha / (2 * (K : ℝ)) ^ L.alpha ≤ (m : ℝ) ^ L.alpha := by
        simpa [hdiv_rpow] using hrpow
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt L.hbeta)
      have hrew : L.beta * ((n : ℝ) ^ L.alpha / (2 * (K : ℝ)) ^ L.alpha) =
          (L.beta / (2 * (K : ℝ)) ^ L.alpha) * (n : ℝ) ^ L.alpha := by ring
      linarith
    have hexp_le :
        Real.exp (-L.beta * (m : ℝ) ^ L.alpha) ≤
          Real.exp (-(L.beta / (2 * (K : ℝ)) ^ L.alpha) * (n : ℝ) ^ L.alpha) :=
      Real.exp_le_exp.mpr hexp_arg
    exact le_trans hv_err (mul_le_mul_of_nonneg_left hexp_le L.hC)

end FaMathlib.FA4
