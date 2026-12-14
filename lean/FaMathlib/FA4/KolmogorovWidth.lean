import FaMathlib.Lib.OperatorBounds
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace FaMathlib.FA4

open scoped RealInnerProductSpace BigOperators

/-- Continuum-bridge parameters for variable-topology parametric PDE manifolds (no axioms). -/
structure ParametricSolutionManifold where
  stratumCount : ℕ
  lipschitzBound : ℝ
  lipschitzNonneg : 0 ≤ lipschitzBound

/-- If `u` is orthogonal to every element of a subspace `V` (for instance a projected residual)
    and `‖u‖ ≥ 1`, then its best approximation error from any `v ∈ V` is at least `1`. -/
theorem orthogonal_residual_lower_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H]
    (V : Submodule ℝ H) {u : H}
    (hu_unit : 1 ≤ ‖u‖)
    (hu_orth : ∀ v ∈ V, ⟪u, v⟫ = 0) :
    ∀ v ∈ V, 1 ≤ ‖u - v‖ := by
  intro v hv
  have hnorm_sq : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    have hsub := norm_sub_sq_real u v
    rw [hu_orth v hv] at hsub
    linarith
  have h1 : (1 : ℝ) ^ 2 ≤ ‖u - v‖ ^ 2 := by
    have hu_sq : (1 : ℝ) ^ 2 ≤ ‖u‖ ^ 2 := by nlinarith
    have hv_sq : 0 ≤ ‖v‖ ^ 2 := sq_nonneg _
    linarith
  have hnonneg : 0 ≤ ‖u - v‖ := norm_nonneg _
  nlinarith

/-- Near-orthogonal Bessel inequality (Gershgorin-type upper bound on squared projections):
    for any family `e : Fin N → H` with `‖e j‖^2 ≤ M0` and off-diagonal Gram bound
    `|⟪e i, e j⟫| ≤ delta` (`i ≠ j`), every `w : H` satisfies
    `∑ j, ⟪e j, w⟫^2 ≤ (M0 + ((N - 1 : ℕ) : ℝ) * delta) * ‖w‖^2`. -/
theorem near_orthogonal_bessel_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {N : ℕ} (e : Fin N → H) {M0 delta : ℝ}
    (hM0_nonneg : 0 ≤ M0)
    (hdelta_nonneg : 0 ≤ delta)
    (hupper : ∀ j : Fin N, ‖e j‖ ^ 2 ≤ M0)
    (hoff : ∀ i j : Fin N, i ≠ j → |⟪e i, e j⟫| ≤ delta)
    (w : H) :
    ∑ j : Fin N, ⟪e j, w⟫ ^ 2 ≤ (M0 + ((N - 1 : ℕ) : ℝ) * delta) * ‖w‖ ^ 2 := by
  classical
  let c : Fin N → ℝ := fun j => ⟪e j, w⟫
  let S : ℝ := ∑ j : Fin N, c j ^ 2
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg (fun j _ => sq_nonneg (c j))
  have hmargin_nonneg : 0 ≤ M0 + ((N - 1 : ℕ) : ℝ) * delta := by positivity
  by_cases hS0 : S = 0
  · change S ≤ (M0 + ((N - 1 : ℕ) : ℝ) * delta) * ‖w‖ ^ 2
    rw [hS0]
    exact mul_nonneg hmargin_nonneg (sq_nonneg ‖w‖)
  · have hS_pos : 0 < S := lt_of_le_of_ne hS_nonneg (Ne.symm hS0)
    let z : H := ∑ j : Fin N, c j • e j
    have hzw : ⟪z, w⟫ = S := by
      simp [z, S, c, sum_inner, real_inner_smul_left, sq]
    have hCS : S ^ 2 ≤ ‖z‖ ^ 2 * ‖w‖ ^ 2 := by
      have h1 : |⟪z, w⟫| ≤ ‖z‖ * ‖w‖ := abs_real_inner_le_norm z w
      rw [hzw, abs_of_nonneg hS_nonneg] at h1
      nlinarith
    have hzz_expand : ‖z‖ ^ 2 = ∑ i : Fin N, ∑ j : Fin N, c i * c j * ⟪e i, e j⟫ := by
      rw [← real_inner_self_eq_norm_sq z]
      simp only [z, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      rw [real_inner_comm (e j) (e i)]
      ring
    have hzz_bound : ‖z‖ ^ 2 ≤ (M0 + ((N - 1 : ℕ) : ℝ) * delta) * S := by
      rw [hzz_expand]
      have hsplit : ∀ i : Fin N,
          (∑ j : Fin N, c i * c j * ⟪e i, e j⟫) =
            c i ^ 2 * ‖e i‖ ^ 2 +
              ∑ j ∈ Finset.univ.erase i, c i * c j * ⟪e i, e j⟫ := by
        intro i
        rw [← Finset.add_sum_erase Finset.univ (fun j => c i * c j * ⟪e i, e j⟫) (Finset.mem_univ i)]
        rw [real_inner_self_eq_norm_sq]
        ring
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib]
      have hdiag : (∑ i : Fin N, c i ^ 2 * ‖e i‖ ^ 2) ≤ M0 * S := by
        calc
          ∑ i : Fin N, c i ^ 2 * ‖e i‖ ^ 2 ≤ ∑ i : Fin N, c i ^ 2 * M0 := by
            refine Finset.sum_le_sum (fun i _ => ?_)
            exact mul_le_mul_of_nonneg_left (hupper i) (sq_nonneg (c i))
          _ = M0 * S := by rw [← Finset.sum_mul, mul_comm]
      have hoff_term : ∀ i j : Fin N, i ≠ j →
          c i * c j * ⟪e i, e j⟫ ≤ (delta / 2) * (c i ^ 2 + c j ^ 2) := by
        intro i j hij
        have h1 : c i * c j * ⟪e i, e j⟫ ≤ |c i * c j * ⟪e i, e j⟫| := le_abs_self _
        have h2 : |c i * c j * ⟪e i, e j⟫| = |c i| * |c j| * |⟪e i, e j⟫| := by
          simp [abs_mul]
        have h3 : |c i| * |c j| * |⟪e i, e j⟫| ≤ (|c i| * |c j|) * delta := by
          exact mul_le_mul_of_nonneg_left (hoff i j hij) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        have h4 : 2 * (|c i| * |c j|) ≤ c i ^ 2 + c j ^ 2 := by
          have := two_mul_le_add_sq |c i| |c j|
          simpa [mul_assoc, sq_abs] using this
        have h5 : (|c i| * |c j|) * delta ≤ (delta / 2) * (c i ^ 2 + c j ^ 2) := by
          nlinarith
        exact le_trans h1 (le_trans (le_of_eq h2) (le_trans h3 h5))
      have hoff_sum :
          (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, c i * c j * ⟪e i, e j⟫) ≤
            ((N - 1 : ℕ) : ℝ) * delta * S := by
        calc
          (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, c i * c j * ⟪e i, e j⟫)
              ≤ ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, (delta / 2) * (c i ^ 2 + c j ^ 2) := by
                refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j hj => ?_))
                exact hoff_term i j (Finset.ne_of_mem_erase hj).symm
          _ = ∑ i : Fin N, (delta / 2) *
                (((Finset.univ.erase i).card : ℝ) * c i ^ 2 +
                  ∑ j ∈ Finset.univ.erase i, c j ^ 2) := by
                refine Finset.sum_congr rfl (fun i _ => ?_)
                rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          _ = ∑ i : Fin N, (delta / 2) *
                (((N - 1 : ℕ) : ℝ) * c i ^ 2 + (S - c i ^ 2)) := by
                refine Finset.sum_congr rfl (fun i _ => ?_)
                have hcard : (Finset.univ.erase i).card = N - 1 := by
                  simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
                have hsub : ∑ j ∈ Finset.univ.erase i, c j ^ 2 = S - c i ^ 2 := by
                  have := Finset.add_sum_erase Finset.univ (fun j => c j ^ 2) (Finset.mem_univ i)
                  linarith
                rw [hcard, hsub]
          _ = (delta / 2) * (((N - 1 : ℕ) : ℝ) * S + ((N : ℝ) * S - S)) := by
                rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
                  Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          _ = ((N - 1 : ℕ) : ℝ) * delta * S := by
                cases N with
                | zero => simp [S]
                | succ m =>
                  simp only [Nat.succ_sub_one, Nat.cast_succ]
                  ring
      linarith
    have hS_sq : S ^ 2 ≤ (M0 + ((N - 1 : ℕ) : ℝ) * delta) * S * ‖w‖ ^ 2 := by
      calc
        S ^ 2 ≤ ‖z‖ ^ 2 * ‖w‖ ^ 2 := hCS
        _ ≤ ((M0 + ((N - 1 : ℕ) : ℝ) * delta) * S) * ‖w‖ ^ 2 := by
          exact mul_le_mul_of_nonneg_right hzz_bound (sq_nonneg ‖w‖)
        _ = (M0 + ((N - 1 : ℕ) : ℝ) * delta) * S * ‖w‖ ^ 2 := by ring
    have hS_mul : S * S ≤ ((M0 + ((N - 1 : ℕ) : ℝ) * delta) * ‖w‖ ^ 2) * S := by
      nlinarith
    exact le_of_mul_le_mul_right hS_mul hS_pos

/-- Finite-dimensional orthogonal-projection sum lower bound for near-orthogonal families:
    for any `V : Submodule ℝ H` with `Module.finrank ℝ V ≤ n` and any family `e : Fin N → H`
    with `m0 ≤ ‖e j‖^2 ≤ M0` and `|⟪e i, e j⟫| ≤ delta` (`i ≠ j`), there exists an exact
    projection `p : Fin N → H` into `V` (whose error bounds every `v ∈ V` from below)
    satisfying `N * m0 - n * (M0 + ((N - 1 : ℕ) : ℝ) * delta) ≤ ∑ j, ‖e j - p j‖^2`. -/
theorem near_orthogonal_subspace_pigeonhole {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {N n : ℕ} (hN : 0 < N) (e : Fin N → H)
    {m0 M0 delta c : ℝ}
    (hM0_nonneg : 0 ≤ M0)
    (hdelta_nonneg : 0 ≤ delta)
    (hc_nonneg : 0 ≤ c)
    (hlower : ∀ j : Fin N, m0 ≤ ‖e j‖ ^ 2)
    (hupper : ∀ j : Fin N, ‖e j‖ ^ 2 ≤ M0)
    (hoff : ∀ i j : Fin N, i ≠ j → |⟪e i, e j⟫| ≤ delta)
    (hgap : (N : ℝ) * c ^ 2 ≤ (N : ℝ) * m0 - (n : ℝ) * (M0 + ((N - 1 : ℕ) : ℝ) * delta))
    (V : Submodule ℝ H) [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V ≤ n) :
    ∃ j : Fin N, ∀ v ∈ V, c ≤ ‖e j - v‖ := by
  classical
  let k : ℕ := Module.finrank ℝ V
  let b : OrthonormalBasis (Fin k) ℝ V := stdOrthonormalBasis ℝ V
  let w : Fin k → H := fun r => (b r : H)
  let p : Fin N → H := fun j => ∑ r : Fin k, ⟪e j, w r⟫ • w r
  have hp_mem : ∀ j : Fin N, p j ∈ V := by
    intro j
    exact V.sum_mem (fun r _ => V.smul_mem _ (b r).2)
  have hw_orth : ∀ r s : Fin k, ⟪w r, w s⟫ = if r = s then 1 else 0 := by
    intro r s
    have horth := b.orthonormal
    by_cases hrs : r = s
    · subst hrs
      simp only [↓reduceIte]
      have hnorm : ‖w r‖ = 1 := horth.1 r
      rw [real_inner_self_eq_norm_sq, hnorm, one_pow]
    · simp only [hrs, ↓reduceIte]
      exact horth.2 hrs
  have hres_orth_basis : ∀ j : Fin N, ∀ r : Fin k, ⟪e j - p j, w r⟫ = 0 := by
    intro j r
    rw [inner_sub_left, sum_inner]
    have hsum : (∑ s : Fin k, ⟪⟪e j, w s⟫ • w s, w r⟫) = ⟪e j, w r⟫ := by
      calc
        ∑ s : Fin k, ⟪⟪e j, w s⟫ • w s, w r⟫
            = ∑ s : Fin k, ⟪e j, w s⟫ * ⟪w s, w r⟫ := by
              refine Finset.sum_congr rfl (fun s _ => ?_)
              rw [real_inner_smul_left]
        _ = ∑ s : Fin k, ⟪e j, w s⟫ * (if s = r then (1 : ℝ) else 0) := by
              refine Finset.sum_congr rfl (fun s _ => by rw [hw_orth s r])
        _ = ⟪e j, w r⟫ := by
              simp [Finset.sum_ite_eq']
    rw [hsum, sub_self]
  have hres_orth_V : ∀ j : Fin N, ∀ v ∈ V, ⟪e j - p j, v⟫ = 0 := by
    intro j v hv
    let vV : V := ⟨v, hv⟩
    have hv_repr : (∑ r : Fin k, ⟪b r, vV⟫ • w r) = v := by
      have h0 : ∑ r : Fin k, ⟪b r, vV⟫ • b r = vV := b.sum_repr' vV
      have h1 := congrArg (Subtype.val : V → H) h0
      simpa [w, vV] using h1
    rw [← hv_repr, inner_sum]
    refine Finset.sum_eq_zero (fun r _ => ?_)
    rw [real_inner_smul_right, hres_orth_basis j r, mul_zero]
  have hp_norm_sq : ∀ j : Fin N, ‖p j‖ ^ 2 = ∑ r : Fin k, ⟪e j, w r⟫ ^ 2 := by
    intro j
    rw [← real_inner_self_eq_norm_sq (p j)]
    simp only [p, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    calc
      ∑ r : Fin k, ∑ s : Fin k, ⟪e j, w r⟫ * (⟪e j, w s⟫ * ⟪w s, w r⟫)
          = ∑ r : Fin k, ∑ s : Fin k, ⟪e j, w r⟫ * (⟪e j, w s⟫ * (if s = r then (1 : ℝ) else 0)) := by
            refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => ?_))
            rw [hw_orth s r]
      _ = ∑ r : Fin k, ⟪e j, w r⟫ ^ 2 := by
            refine Finset.sum_congr rfl (fun r _ => ?_)
            simp [sq]
  have hres_norm_sq : ∀ j : Fin N, ‖e j - p j‖ ^ 2 = ‖e j‖ ^ 2 - ∑ r : Fin k, ⟪e j, w r⟫ ^ 2 := by
    intro j
    have hsplit : e j = (e j - p j) + p j := by abel
    have hpyth : ‖e j‖ ^ 2 = ‖e j - p j‖ ^ 2 + ‖p j‖ ^ 2 := by
      conv_lhs => rw [hsplit]
      rw [norm_add_sq_real, hres_orth_V j (p j) (hp_mem j)]
      ring
    rw [hp_norm_sq j] at hpyth
    linarith
  have hproj_sum_bound :
      (∑ j : Fin N, ∑ r : Fin k, ⟪e j, w r⟫ ^ 2) ≤
        (n : ℝ) * (M0 + ((N - 1 : ℕ) : ℝ) * delta) := by
    rw [Finset.sum_comm]
    have hr_bound : ∀ r : Fin k,
        (∑ j : Fin N, ⟪e j, w r⟫ ^ 2) ≤ M0 + ((N - 1 : ℕ) : ℝ) * delta := by
      intro r
      have hnorm1 : ‖w r‖ = 1 := b.orthonormal.1 r
      have hbess := near_orthogonal_bessel_bound e hM0_nonneg hdelta_nonneg hupper hoff (w r)
      simpa [hnorm1] using hbess
    have hsum_k :
        (∑ r : Fin k, ∑ j : Fin N, ⟪e j, w r⟫ ^ 2) ≤
          (k : ℝ) * (M0 + ((N - 1 : ℕ) : ℝ) * delta) := by
      calc
        ∑ r : Fin k, ∑ j : Fin N, ⟪e j, w r⟫ ^ 2
            ≤ ∑ _r : Fin k, (M0 + ((N - 1 : ℕ) : ℝ) * delta) :=
              Finset.sum_le_sum (fun r _ => hr_bound r)
        _ = (k : ℝ) * (M0 + ((N - 1 : ℕ) : ℝ) * delta) := by
              rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hk_le_n : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hdim
    have hmargin_nonneg : 0 ≤ M0 + ((N - 1 : ℕ) : ℝ) * delta := by positivity
    exact le_trans hsum_k (mul_le_mul_of_nonneg_right hk_le_n hmargin_nonneg)
  have htotal_res_bound :
      (N : ℝ) * c ^ 2 ≤ ∑ j : Fin N, ‖e j - p j‖ ^ 2 := by
    have hsum_e : (N : ℝ) * m0 ≤ ∑ j : Fin N, ‖e j‖ ^ 2 := by
      calc
        (N : ℝ) * m0 = ∑ _j : Fin N, m0 := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        _ ≤ ∑ j : Fin N, ‖e j‖ ^ 2 := Finset.sum_le_sum (fun j _ => hlower j)
    have hsum_res :
        (∑ j : Fin N, ‖e j - p j‖ ^ 2) =
          (∑ j : Fin N, ‖e j‖ ^ 2) - ∑ j : Fin N, ∑ r : Fin k, ⟪e j, w r⟫ ^ 2 := by
      simp_rw [hres_norm_sq, Finset.sum_sub_distrib]
    linarith
  have hexists_j : ∃ j : Fin N, c ^ 2 ≤ ‖e j - p j‖ ^ 2 := by
    by_contra hnone
    push Not at hnone
    have hstrict : (∑ j : Fin N, ‖e j - p j‖ ^ 2) < ∑ _j : Fin N, c ^ 2 := by
      refine Finset.sum_lt_sum (fun j _ => le_of_lt (hnone j)) ?_
      refine ⟨⟨0, hN⟩, Finset.mem_univ _, hnone ⟨0, hN⟩⟩
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hstrict
    linarith
  rcases hexists_j with ⟨j, hj⟩
  refine ⟨j, fun v hv => ?_⟩
  have hpyth_v : ‖e j - v‖ ^ 2 = ‖e j - p j‖ ^ 2 + ‖p j - v‖ ^ 2 := by
    have hdecomp : e j - v = (e j - p j) + (p j - v) := by abel
    rw [hdecomp, norm_add_sq_real, hres_orth_V j (p j - v) (V.sub_mem (hp_mem j) hv)]
    ring
  have hc_sq : c ^ 2 ≤ ‖e j - v‖ ^ 2 := by
    have hpv : 0 ≤ ‖p j - v‖ ^ 2 := sq_nonneg _
    linarith
  have hnonneg : 0 ≤ ‖e j - v‖ := norm_nonneg _
  nlinarith

/-- Continuum-bridge witness for a gap-closing jump family inside a real inner-product space `H`:
    `N + 1` snapshots whose consecutive increments have energy `≥ m0 * cStep^2 / N` and `≤ M0 * cStep^2 / N`
    with off-diagonal Gram overlap bounded by `delta * cStep^2 / N`. -/
structure GapClosingJumpWitness (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) where
  snapshots : Fin (N + 1) → H
  cStep : ℝ
  hcStep : 0 < cStep
  m0 : ℝ
  hm0 : 1 ≤ m0
  M0 : ℝ
  delta : ℝ
  hdelta_nonneg : 0 ≤ delta
  gramMargin : M0 + ((N - 1 : ℕ) : ℝ) * delta ≤ 3 / 2
  normLower : ∀ j : Fin N,
    m0 * (cStep ^ 2 / N) ≤ ‖snapshots j.succ - snapshots j.castSucc‖ ^ 2
  normUpper : ∀ j : Fin N,
    ‖snapshots j.succ - snapshots j.castSucc‖ ^ 2 ≤ M0 * (cStep ^ 2 / N)
  offDiagBound : ∀ i j : Fin N, i ≠ j →
    |⟪snapshots i.succ - snapshots i.castSucc,
      snapshots j.succ - snapshots j.castSucc⟫| ≤ delta * (cStep ^ 2 / N)

/-- Algebraic Kolmogorov `n`-width lower bound (`L-FA4-002`):
    for any `n ≥ 1`, any `GapClosingJumpWitness H (2 * n)`, and any finite-dimensional linear
    subspace `V` with `dim V ≤ n`, at least one snapshot on the manifold suffers approximation
    error `≥ (W.cStep / (4 * √2)) * n^(-1/2)` from every `v ∈ V`. -/
theorem gap_closing_jump_nwidth_lower_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n : ℕ} (hn : 1 ≤ n)
    (W : GapClosingJumpWitness H (2 * n))
    (V : Submodule ℝ H) [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V ≤ n) :
    ∃ k : Fin (2 * n + 1), ∀ v ∈ V,
      (W.cStep / (4 * Real.sqrt 2)) * (Real.sqrt n)⁻¹ ≤ ‖W.snapshots k - v‖ := by
  let N : ℕ := 2 * n
  have hN_pos : 0 < N := by omega
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hn_real_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let α : ℝ := Real.sqrt N / W.cStep
  have hα_pos : 0 < α := div_pos (Real.sqrt_pos.mpr hN_real_pos) W.hcStep
  let d : Fin N → H := fun j => W.snapshots j.succ - W.snapshots j.castSucc
  let e : Fin N → H := fun j => α • d j
  have hα_sq : α ^ 2 * (W.cStep ^ 2 / (N : ℝ)) = 1 := by
    have hsqrt_sq : (Real.sqrt N) ^ 2 = (N : ℝ) := Real.sq_sqrt (le_of_lt hN_real_pos)
    have hc_ne : W.cStep ≠ 0 := ne_of_gt W.hcStep
    have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_real_pos
    calc
      α ^ 2 * (W.cStep ^ 2 / (N : ℝ))
          = ((Real.sqrt N) ^ 2 / W.cStep ^ 2) * (W.cStep ^ 2 / (N : ℝ)) := by
            simp [α, div_pow]
      _ = ((N : ℝ) / W.cStep ^ 2) * (W.cStep ^ 2 / (N : ℝ)) := by rw [hsqrt_sq]
      _ = 1 := by field_simp
  have hnorm_e : ∀ j : Fin N, ‖e j‖ ^ 2 = α ^ 2 * ‖d j‖ ^ 2 := by
    intro j
    rw [norm_smul, Real.norm_of_nonneg (le_of_lt hα_pos), mul_pow]
  have hM0_nonneg : 0 ≤ W.M0 := by
    have h0 := W.normUpper ⟨0, hN_pos⟩
    have hd0 : 0 ≤ ‖d ⟨0, hN_pos⟩‖ ^ 2 := sq_nonneg _
    have hscale : 0 < W.cStep ^ 2 / (N : ℝ) := div_pos (sq_pos_of_pos W.hcStep) hN_real_pos
    have hm_le : W.m0 * (W.cStep ^ 2 / (N : ℝ)) ≤ W.M0 * (W.cStep ^ 2 / (N : ℝ)) :=
      le_trans (W.normLower ⟨0, hN_pos⟩) h0
    have hm_pos : 0 < W.m0 * (W.cStep ^ 2 / (N : ℝ)) := by
      have : 0 < W.m0 := by linarith [W.hm0]
      exact mul_pos this hscale
    nlinarith
  have he_lower : ∀ j : Fin N, W.m0 ≤ ‖e j‖ ^ 2 := by
    intro j
    rw [hnorm_e j]
    have := mul_le_mul_of_nonneg_left (W.normLower j) (sq_nonneg α)
    calc
      W.m0 = W.m0 * (α ^ 2 * (W.cStep ^ 2 / (N : ℝ))) := by rw [hα_sq, mul_one]
      _ = α ^ 2 * (W.m0 * (W.cStep ^ 2 / (N : ℝ))) := by ring
      _ ≤ α ^ 2 * ‖d j‖ ^ 2 := this
  have he_upper : ∀ j : Fin N, ‖e j‖ ^ 2 ≤ W.M0 := by
    intro j
    rw [hnorm_e j]
    have := mul_le_mul_of_nonneg_left (W.normUpper j) (sq_nonneg α)
    calc
      α ^ 2 * ‖d j‖ ^ 2 ≤ α ^ 2 * (W.M0 * (W.cStep ^ 2 / (N : ℝ))) := this
      _ = W.M0 * (α ^ 2 * (W.cStep ^ 2 / (N : ℝ))) := by ring
      _ = W.M0 := by rw [hα_sq, mul_one]
  have he_off : ∀ i j : Fin N, i ≠ j → |⟪e i, e j⟫| ≤ W.delta := by
    intro i j hij
    have hinner : |⟪e i, e j⟫| = α ^ 2 * |⟪d i, d j⟫| := by
      simp only [e, real_inner_smul_left, real_inner_smul_right, abs_mul, abs_of_pos hα_pos]
      ring
    rw [hinner]
    have := mul_le_mul_of_nonneg_left (W.offDiagBound i j hij) (sq_nonneg α)
    calc
      α ^ 2 * |⟪d i, d j⟫| ≤ α ^ 2 * (W.delta * (W.cStep ^ 2 / (N : ℝ))) := this
      _ = W.delta * (α ^ 2 * (W.cStep ^ 2 / (N : ℝ))) := by ring
      _ = W.delta := by rw [hα_sq, mul_one]
  have hgap :
      (N : ℝ) * (1 / 2 : ℝ) ^ 2 ≤
        (N : ℝ) * W.m0 - (n : ℝ) * (W.M0 + ((N - 1 : ℕ) : ℝ) * W.delta) := by
    have hN_cast : (N : ℝ) = 2 * (n : ℝ) := by simp [N, Nat.cast_mul]
    rw [hN_cast]
    have h1 : (n : ℝ) * 1 ≤ (n : ℝ) * W.m0 :=
      mul_le_mul_of_nonneg_left W.hm0 (le_of_lt hn_real_pos)
    have h2 : (n : ℝ) * (W.M0 + ((N - 1 : ℕ) : ℝ) * W.delta) ≤ (n : ℝ) * (3 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_left W.gramMargin (le_of_lt hn_real_pos)
    linarith
  obtain ⟨j, hj⟩ := near_orthogonal_subspace_pigeonhole hN_pos e hM0_nonneg W.hdelta_nonneg
    (by norm_num) he_lower he_upper he_off hgap V hdim
  have hd_dist : ∀ w ∈ V, W.cStep / (2 * Real.sqrt N) ≤ ‖d j - w‖ := by
    intro w hw
    have hscaled : (1 / 2 : ℝ) ≤ ‖e j - α • w‖ := hj (α • w) (V.smul_mem α hw)
    have hrew : e j - α • w = α • (d j - w) := by
      simp [e, smul_sub]
    rw [hrew, norm_smul, Real.norm_of_nonneg (le_of_lt hα_pos)] at hscaled
    have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_real_pos
    have htarget : W.cStep / (2 * Real.sqrt N) = (1 / 2 : ℝ) / α := by
      simp [α]
      field_simp
    rw [htarget]
    exact (div_le_iff₀' hα_pos).mpr (by simpa [mul_comm] using hscaled)
  have hrate_eq : W.cStep / (4 * Real.sqrt N) = (W.cStep / (4 * Real.sqrt 2)) * (Real.sqrt n)⁻¹ := by
    have hsqrtN : Real.sqrt N = Real.sqrt 2 * Real.sqrt n := by
      have : (N : ℝ) = 2 * (n : ℝ) := by simp [N, Nat.cast_mul]
      rw [this, Real.sqrt_mul (by norm_num)]
    rw [hsqrtN]
    field_simp
  by_contra hboth
  push Not at hboth
  obtain ⟨v1, hv1_mem, hv1_lt⟩ := hboth j.succ
  obtain ⟨v0, hv0_mem, hv0_lt⟩ := hboth j.castSucc
  have hsub_mem : v1 - v0 ∈ V := V.sub_mem hv1_mem hv0_mem
  have hd_ge := hd_dist (v1 - v0) hsub_mem
  have htri : ‖d j - (v1 - v0)‖ ≤ ‖W.snapshots j.succ - v1‖ + ‖W.snapshots j.castSucc - v0‖ := by
    have heq : d j - (v1 - v0) = (W.snapshots j.succ - v1) - (W.snapshots j.castSucc - v0) := by
      simp [d]
      abel
    rw [heq]
    exact norm_sub_le (W.snapshots j.succ - v1) (W.snapshots j.castSucc - v0)
  have hsum_lt : ‖W.snapshots j.succ - v1‖ + ‖W.snapshots j.castSucc - v0‖ < W.cStep / (2 * Real.sqrt N) := by
    rw [← hrate_eq] at hv1_lt hv0_lt
    have hhalf : W.cStep / (4 * Real.sqrt N) + W.cStep / (4 * Real.sqrt N) = W.cStep / (2 * Real.sqrt N) := by
      ring
    linarith
  linarith

end FaMathlib.FA4
