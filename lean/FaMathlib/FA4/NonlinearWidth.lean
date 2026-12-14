import FaMathlib.FA4.KolmogorovWidth
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace FaMathlib.FA4

open scoped RealInnerProductSpace BigOperators

/-!
# Nonlinear Lipschitz-Decoder & Stable Width Barriers (`FA-4` Wave-2)

Establishes the sharp Cohen–DeVore–Petrova dichotomy across topology-changing
gap-closing manifolds:
1. **Covering-number / cube-pigeonhole barrier** (`covering_number_decoder_barrier`):
   any `L`-Lipschitz decoder `EuclideanSpace ℝ (Fin n) → H` with codes in `[-R, R]^n`
   reconstructing an `M`-element `sSep`-separated family within error `eps` obeys
   `sSep ≤ 2 * eps + 2 * L * R * √n / k` whenever `k^n < M` (`k ≥ 1`).
2. **Stable `(L_E, L_D)` encoder–decoder barrier** (`stable_encoder_decoder_jump_floor`):
   when both the parameter encoder `E : [0, 1] → ℝ^n` (`L_E`-Lipschitz) and global
   decoder `D : ℝ^n → H` (`L_D`-Lipschitz) are Lipschitz, even a `1`-parameter
   `1/2`-Hölder jump family enforces an `n`-independent `O(1)` error floor
   `cJump^2 ≤ 8 * L_D * L_E * eps`.
3. **Unconstrained-encoder `16`-ary Assouad tree bypass** (`treeDecoder_uniform_lipschitz`,
   `treeDecoder_approx_error`): when encoder regularity is omitted on the `1`-parameter
   jump family, an explicit `16`-ary snowflake tree decoder in `ℝ^3` (`n = 3`)
   achieves uniform Lipschitz constant `(704 / 3) * C_jump` independent of depth `K`
   with exponential accuracy `C_jump * 4^(-K)`.
-/

/-- Continuum-bridge hypothesis for an `L`-Lipschitz global decoder `EuclideanSpace ℝ (Fin n) → H`
    approximating an `M`-element `sSep`-separated snapshot family from codes in `[-R, R]^n`. -/
structure LipschitzDecoderPackingProblem (H : Type*) [NormedAddCommGroup H]
    (n M : ℕ) where
  decoder : EuclideanSpace ℝ (Fin n) → H
  L : ℝ
  hL : 0 ≤ L
  lipschitz : ∀ z₁ z₂ : EuclideanSpace ℝ (Fin n),
    ‖decoder z₁ - decoder z₂‖ ≤ L * ‖z₁ - z₂‖
  R : ℝ
  hR : 0 ≤ R
  codes : Fin M → EuclideanSpace ℝ (Fin n)
  codes_bounded : ∀ (j : Fin M) (r : Fin n), |codes j r| ≤ R
  snapshots : Fin M → H
  sSep : ℝ
  hsSep : 0 ≤ sSep
  separated : ∀ i j : Fin M, i ≠ j → sSep ≤ ‖snapshots i - snapshots j‖
  eps : ℝ
  heps : 0 ≤ eps
  reconstruct : ∀ j : Fin M, ‖snapshots j - decoder (codes j)‖ ≤ eps

/-- Coordinate magnitude in `EuclideanSpace ℝ (Fin n)` is bounded by the Euclidean norm. -/
theorem euclidean_coord_abs_le_norm {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) (r : Fin n) :
    |z r| ≤ ‖z‖ := by
  have hsq : |z r| ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hmem : r ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ r
    have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ ‖z i‖ ^ 2 := fun i _ => sq_nonneg _
    have hle := Finset.single_le_sum hnonneg hmem
    simpa [Real.norm_eq_abs, sq_abs] using hle
  have habs : 0 ≤ |z r| := abs_nonneg _
  have hnorm : 0 ≤ ‖z‖ := norm_nonneg _
  nlinarith

/-- Box-covering pigeonhole lemma in `EuclideanSpace ℝ (Fin n)`:
    for any `k ≥ 1` with `k^n < M` and any `M` codes inside `[-R, R]^n`, two distinct
    indices share a grid cube and therefore satisfy `‖codes i - codes j‖ ≤ 2 * R * √n / k`. -/
theorem cube_pigeonhole_in_euclidean {n M k : ℕ} (hk : 1 ≤ k) (hcard : k ^ n < M)
    {R : ℝ} (hR : 0 ≤ R) (codes : Fin M → EuclideanSpace ℝ (Fin n))
    (hc : ∀ (j : Fin M) (r : Fin n), |codes j r| ≤ R) :
    ∃ i j : Fin M, i ≠ j ∧ ‖codes i - codes j‖ ≤ 2 * R * Real.sqrt n / (k : ℝ) := by
  classical
  have hk_pos : 0 < k := lt_of_lt_of_le Nat.zero_lt_one hk
  have hk_real_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  by_cases hR0 : R = 0
  · have hM_gt_one : 1 < M := by
      have hk_pow : 1 ≤ k ^ n := Nat.one_le_pow n k hk_pos
      omega
    let i0 : Fin M := ⟨0, lt_trans Nat.zero_lt_one hM_gt_one⟩
    let j1 : Fin M := ⟨1, hM_gt_one⟩
    refine ⟨i0, j1, ?_, ?_⟩
    · intro h
      have hv := congrArg Fin.val h
      simp [i0, j1] at hv
    · have hzero : codes i0 - codes j1 = 0 := by
        ext r
        have hi : |codes i0 r| ≤ 0 := by simpa [hR0] using hc i0 r
        have hj : |codes j1 r| ≤ 0 := by simpa [hR0] using hc j1 r
        have hi0 : codes i0 r = 0 := abs_nonpos_iff.mp hi
        have hj0 : codes j1 r = 0 := abs_nonpos_iff.mp hj
        simp [hi0, hj0]
      simp [hzero, hR0]
  · have hR_pos : 0 < R := lt_of_le_of_ne hR (Ne.symm hR0)
    have h2R_pos : 0 < 2 * R := by linarith
    let coordVal : ℝ → ℝ := fun x => (x + R) / (2 * R) * (k : ℝ)
    let bucket : Fin M → (Fin n → Fin k) := fun j r =>
      ⟨min (k - 1) (Nat.floor (coordVal (codes j r))),
        lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt hk_pos Nat.one_pos)⟩
    have hlt_card : Fintype.card (Fin n → Fin k) < Fintype.card (Fin M) := by
      simpa [Fintype.card_fun, Fintype.card_fin] using hcard
    obtain ⟨i, j, hij, hbeq⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket hlt_card
    refine ⟨i, j, hij, ?_⟩
    have hcoord_bounds : ∀ (m : Fin M) (r : Fin n),
        0 ≤ coordVal (codes m r) ∧ coordVal (codes m r) ≤ (k : ℝ) := by
      intro m r
      have habs := abs_le.mp (hc m r)
      have hnum_nonneg : 0 ≤ codes m r + R := by linarith
      have hnum_le : codes m r + R ≤ 2 * R := by linarith
      constructor
      · exact mul_nonneg (div_nonneg hnum_nonneg (le_of_lt h2R_pos)) (le_of_lt hk_real_pos)
      · have hdiv_le : (codes m r + R) / (2 * R) ≤ 1 := (div_le_one h2R_pos).mpr hnum_le
        simpa using mul_le_mul_of_nonneg_right hdiv_le (le_of_lt hk_real_pos)
    have hcoord_diff : ∀ r : Fin n, |codes i r - codes j r| ≤ 2 * R / (k : ℝ) := by
      intro r
      have hbin_eq : min (k - 1) (Nat.floor (coordVal (codes i r))) =
          min (k - 1) (Nat.floor (coordVal (codes j r))) := by
        have := congrFun hbeq r
        exact Fin.val_eq_of_eq this
      have hti := hcoord_bounds i r
      have htj := hcoord_bounds j r
      have hfl_diff : |coordVal (codes i r) - coordVal (codes j r)| ≤ 1 := by
        by_cases hlt : Nat.floor (coordVal (codes i r)) < k - 1
        · have hmin_i : min (k - 1) (Nat.floor (coordVal (codes i r))) =
              Nat.floor (coordVal (codes i r)) := min_eq_right (le_of_lt hlt)
          rw [hmin_i] at hbin_eq
          have hfloor_eq : Nat.floor (coordVal (codes i r)) = Nat.floor (coordVal (codes j r)) := by
            by_cases hle : k - 1 ≤ Nat.floor (coordVal (codes j r))
            · have : min (k - 1) (Nat.floor (coordVal (codes j r))) = k - 1 := min_eq_left hle
              omega
            · have hltj : Nat.floor (coordVal (codes j r)) < k - 1 := Nat.lt_of_not_ge hle
              have : min (k - 1) (Nat.floor (coordVal (codes j r))) =
                  Nat.floor (coordVal (codes j r)) := min_eq_right (le_of_lt hltj)
              omega
          let b : ℕ := Nat.floor (coordVal (codes i r))
          have hi_lo : (b : ℝ) ≤ coordVal (codes i r) := Nat.floor_le hti.1
          have hi_hi : coordVal (codes i r) < (b : ℝ) + 1 := Nat.lt_floor_add_one _
          have hj_lo : (b : ℝ) ≤ coordVal (codes j r) := by
            dsimp only [b]
            rw [hfloor_eq]
            exact Nat.floor_le htj.1
          have hj_hi : coordVal (codes j r) < (b : ℝ) + 1 := by
            dsimp only [b]
            rw [hfloor_eq]
            exact Nat.lt_floor_add_one _
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        · have hge_i : k - 1 ≤ Nat.floor (coordVal (codes i r)) := Nat.le_of_not_lt hlt
          have hmin_i : min (k - 1) (Nat.floor (coordVal (codes i r))) = k - 1 := min_eq_left hge_i
          rw [hmin_i] at hbin_eq
          have hge_j : k - 1 ≤ Nat.floor (coordVal (codes j r)) := by
            by_contra hltj
            have hltj' : Nat.floor (coordVal (codes j r)) < k - 1 := Nat.lt_of_not_ge hltj
            have hmin_j : min (k - 1) (Nat.floor (coordVal (codes j r))) =
                Nat.floor (coordVal (codes j r)) := min_eq_right (le_of_lt hltj')
            omega
          have hkm1_le_i : ((k - 1 : ℕ) : ℝ) ≤ coordVal (codes i r) :=
            le_trans (Nat.cast_le.mpr hge_i) (Nat.floor_le hti.1)
          have hkm1_le_j : ((k - 1 : ℕ) : ℝ) ≤ coordVal (codes j r) :=
            le_trans (Nat.cast_le.mpr hge_j) (Nat.floor_le htj.1)
          have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
            rw [Nat.cast_sub hk, Nat.cast_one]
          rw [hk_cast] at hkm1_le_i hkm1_le_j
          exact abs_le.mpr ⟨by linarith [hti.2, htj.2], by linarith [hti.2, htj.2]⟩
      have hcoord_eq : coordVal (codes i r) - coordVal (codes j r) =
          (codes i r - codes j r) * ((k : ℝ) / (2 * R)) := by
        simp only [coordVal]
        ring
      rw [hcoord_eq, abs_mul] at hfl_diff
      have hpos_fac : 0 < (k : ℝ) / (2 * R) := div_pos hk_real_pos h2R_pos
      rw [abs_of_pos hpos_fac] at hfl_diff
      have hdiv := (le_div_iff₀ hpos_fac).mpr hfl_diff
      have hrew : (1 : ℝ) / ((k : ℝ) / (2 * R)) = 2 * R / (k : ℝ) := by field_simp
      linarith [hdiv, hrew]
    have hnorm_sq : ‖codes i - codes j‖ ^ 2 ≤ (n : ℝ) * (2 * R / (k : ℝ)) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      calc
        ∑ r : Fin n, ‖(codes i - codes j) r‖ ^ 2
            = ∑ r : Fin n, |codes i r - codes j r| ^ 2 := by
              refine Finset.sum_congr rfl (fun r _ => ?_)
              simp [Real.norm_eq_abs]
        _ ≤ ∑ _r : Fin n, (2 * R / (k : ℝ)) ^ 2 := by
              refine Finset.sum_le_sum (fun r _ => ?_)
              exact sq_le_sq' (by linarith [abs_nonneg (codes i r - codes j r), hcoord_diff r])
                (hcoord_diff r)
        _ = (n : ℝ) * (2 * R / (k : ℝ)) ^ 2 := by
              rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hsqrt_le : ‖codes i - codes j‖ ≤ Real.sqrt ((n : ℝ) * (2 * R / (k : ℝ)) ^ 2) := by
      have h1 := Real.sqrt_le_sqrt hnorm_sq
      simpa [Real.sqrt_sq (norm_nonneg _)] using h1
    have h2Rk_nonneg : 0 ≤ 2 * R / (k : ℝ) := div_nonneg (by linarith) (le_of_lt hk_real_pos)
    have hsqrt_eq : Real.sqrt ((n : ℝ) * (2 * R / (k : ℝ)) ^ 2) =
        2 * R * Real.sqrt n / (k : ℝ) := by
      rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq h2Rk_nonneg]
      ring
    linarith

/-- Covering-number / cube-pigeonhole barrier for `L`-Lipschitz decoders (`L-FA4-008`):
    whenever `1 ≤ k` and `k^n < M`, reconstructing an `M`-element `sSep`-separated family
    within `eps` from codes in `[-R, R]^n` enforces `sSep ≤ 2 * eps + 2 * L * R * √n / k`. -/
theorem covering_number_decoder_barrier {H : Type*} [NormedAddCommGroup H]
    {n M k : ℕ} (hk : 1 ≤ k) (hcard : k ^ n < M)
    (P : LipschitzDecoderPackingProblem H n M) :
    P.sSep ≤ 2 * P.eps + 2 * P.L * P.R * Real.sqrt n / (k : ℝ) := by
  obtain ⟨i, j, hij, hcode_dist⟩ :=
    cube_pigeonhole_in_euclidean hk hcard P.hR P.codes P.codes_bounded
  have hsep : P.sSep ≤ ‖P.snapshots i - P.snapshots j‖ := P.separated i j hij
  have htri : ‖P.snapshots i - P.snapshots j‖ ≤
      ‖P.snapshots i - P.decoder (P.codes i)‖ +
        ‖P.decoder (P.codes i) - P.decoder (P.codes j)‖ +
        ‖P.decoder (P.codes j) - P.snapshots j‖ := by
    have hdecomp : P.snapshots i - P.snapshots j =
        (P.snapshots i - P.decoder (P.codes i)) +
          ((P.decoder (P.codes i) - P.decoder (P.codes j)) +
            (P.decoder (P.codes j) - P.snapshots j)) := by abel
    calc
      ‖P.snapshots i - P.snapshots j‖
          ≤ ‖P.snapshots i - P.decoder (P.codes i)‖ +
              ‖(P.decoder (P.codes i) - P.decoder (P.codes j)) +
                (P.decoder (P.codes j) - P.snapshots j)‖ := by
            rw [hdecomp]
            exact norm_add_le _ _
      _ ≤ ‖P.snapshots i - P.decoder (P.codes i)‖ +
            (‖P.decoder (P.codes i) - P.decoder (P.codes j)‖ +
              ‖P.decoder (P.codes j) - P.snapshots j‖) := by
            gcongr
            exact norm_add_le _ _
      _ = _ := by ring
  have hi : ‖P.snapshots i - P.decoder (P.codes i)‖ ≤ P.eps := P.reconstruct i
  have hj : ‖P.decoder (P.codes j) - P.snapshots j‖ ≤ P.eps := by
    rw [norm_sub_rev]
    exact P.reconstruct j
  have hdec : ‖P.decoder (P.codes i) - P.decoder (P.codes j)‖ ≤
      P.L * (2 * P.R * Real.sqrt n / (k : ℝ)) := by
    have h1 := P.lipschitz (P.codes i) (P.codes j)
    have h2 := mul_le_mul_of_nonneg_left hcode_dist P.hL
    exact le_trans h1 h2
  have hmul_rew : P.L * (2 * P.R * Real.sqrt n / (k : ℝ)) =
      2 * P.L * P.R * Real.sqrt n / (k : ℝ) := by ring
  linarith

/-- Sharp Lipschitz blowup corollary: when reconstruction error satisfies `eps ≤ sSep / 4`,
    any `k ≥ 1` with `k^n < M` forces `k * sSep ≤ 4 * L * R * √n`. -/
theorem covering_number_lipschitz_blowup {H : Type*} [NormedAddCommGroup H]
    {n M k : ℕ} (hk : 1 ≤ k) (hcard : k ^ n < M)
    (P : LipschitzDecoderPackingProblem H n M)
    (heps_quarter : P.eps ≤ P.sSep / 4) :
    (k : ℝ) * P.sSep ≤ 4 * P.L * P.R * Real.sqrt n := by
  have hbar := covering_number_decoder_barrier hk hcard P
  have hk_real_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hk)
  have hhalf : P.sSep / 2 ≤ 2 * P.L * P.R * Real.sqrt n / (k : ℝ) := by linarith
  have hmul : (k : ℝ) * (P.sSep / 2) ≤ 2 * P.L * P.R * Real.sqrt n := by
    have h1 := mul_le_mul_of_nonneg_left hhalf (le_of_lt hk_real_pos)
    have h2 : (k : ℝ) * (2 * P.L * P.R * Real.sqrt n / (k : ℝ)) =
        2 * P.L * P.R * Real.sqrt n := by field_simp
    linarith
  linarith

/-- Multi-gap covering blowup (`p` independent gap-closing transitions, `m ≥ 2` states per gap):
    taking `k = m` when `n < p` (`m^n < m^p`) with separation `sSep = cJump / √(p * m)`
    forces `cJump * √m / √p ≤ 4 * L * R * √n`, diverging algebraically as `m → ∞`. -/
theorem multi_gap_covering_blowup {H : Type*} [NormedAddCommGroup H]
    {n p m : ℕ} (hp : 1 ≤ p) (hnp : n < p) (hm : 2 ≤ m)
    {cJump : ℝ} (_hcJump : 0 ≤ cJump)
    (P : LipschitzDecoderPackingProblem H n (m ^ p))
    (hsSep_eq : P.sSep = cJump / Real.sqrt ((p : ℝ) * (m : ℝ)))
    (heps_quarter : P.eps ≤ P.sSep / 4) :
    cJump * Real.sqrt m / Real.sqrt p ≤ 4 * P.L * P.R * Real.sqrt n := by
  have hm_pos : 1 ≤ m := by omega
  have hcard : m ^ n < m ^ p := Nat.pow_lt_pow_right hm hnp
  have hblow := covering_number_lipschitz_blowup hm_pos hcard P heps_quarter
  rw [hsSep_eq] at hblow
  have hm_real_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_real_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_m_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_real_pos
  have hsqrt_p_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_real_pos
  have hrew : (m : ℝ) * (cJump / Real.sqrt ((p : ℝ) * (m : ℝ))) =
      cJump * Real.sqrt m / Real.sqrt p := by
    rw [Real.sqrt_mul (le_of_lt hp_real_pos)]
    have hmsq : (m : ℝ) = Real.sqrt m * Real.sqrt m := (Real.mul_self_sqrt (le_of_lt hm_real_pos)).symm
    calc
      (m : ℝ) * (cJump / (Real.sqrt p * Real.sqrt m))
          = (Real.sqrt m * Real.sqrt m) * (cJump / (Real.sqrt p * Real.sqrt m)) := by
            nth_rw 1 [hmsq]
      _ = cJump * Real.sqrt m / Real.sqrt p := by field_simp
  linarith

/-- Continuum-bridge structure for a stable `(L_E, L_D)` encoder–decoder pair on `[0, 1]`:
    both the parameter encoder `E : [0, 1] → ℝ^n` (`L_E`-Lipschitz in parameter) and global
    decoder `D : ℝ^n → H` (`L_D`-Lipschitz) have controlled Lipschitz constants. -/
structure StableEncoderDecoderPair (H : Type*) [NormedAddCommGroup H] (n : ℕ) where
  encoder : ℝ → EuclideanSpace ℝ (Fin n)
  decoder : EuclideanSpace ℝ (Fin n) → H
  LE : ℝ
  hLE : 0 ≤ LE
  LD : ℝ
  hLD : 0 ≤ LD
  encLip : ∀ μ ν : ℝ, μ ∈ Set.Icc (0 : ℝ) 1 → ν ∈ Set.Icc (0 : ℝ) 1 →
    ‖encoder μ - encoder ν‖ ≤ LE * |μ - ν|
  decLip : ∀ z₁ z₂ : EuclideanSpace ℝ (Fin n),
    ‖decoder z₁ - decoder z₂‖ ≤ LD * ‖z₁ - z₂‖

/-- Cohen–DeVore–Petrova stable `(L_E, L_D)` encoder–decoder barrier (`L-FA4-009`):
    for every `n : ℕ`, reconstructing a `1/2`-Hölder jump family on `[0, 1]` within uniform
    error `eps` forces `cJump^2 ≤ 8 * LD * LE * eps` whenever `cJump ≤ 2 * LD * LE`,
    and `cJump ≤ 2 * eps + LD * LE` otherwise. In particular, uniformly bounded-Lipschitz
    global `(E, D)` pairs hit an `n`-independent `O(1)` error floor. -/
theorem stable_encoder_decoder_jump_floor {H : Type*} [NormedAddCommGroup H] {n : ℕ}
    (P : StableEncoderDecoderPair H n) (u : ℝ → H)
    {cJump eps : ℝ} (hcJump : 0 < cJump)
    (hJump : ∀ μ ν : ℝ, μ ∈ Set.Icc (0 : ℝ) 1 → ν ∈ Set.Icc (0 : ℝ) 1 →
      cJump * Real.sqrt |μ - ν| ≤ ‖u μ - u ν‖)
    (hApprox : ∀ μ : ℝ, μ ∈ Set.Icc (0 : ℝ) 1 →
      ‖u μ - P.decoder (P.encoder μ)‖ ≤ eps) :
    (cJump ≤ 2 * P.LD * P.LE → cJump ^ 2 ≤ 8 * P.LD * P.LE * eps) ∧
    (2 * P.LD * P.LE < cJump → cJump ≤ 2 * eps + P.LD * P.LE) := by
  have hstep : ∀ μ ν : ℝ, μ ∈ Set.Icc (0 : ℝ) 1 → ν ∈ Set.Icc (0 : ℝ) 1 →
      cJump * Real.sqrt |μ - ν| ≤ 2 * eps + P.LD * P.LE * |μ - ν| := by
    intro μ ν hμ hν
    have hJ := hJump μ ν hμ hν
    have htri : ‖u μ - u ν‖ ≤
        ‖u μ - P.decoder (P.encoder μ)‖ +
          ‖P.decoder (P.encoder μ) - P.decoder (P.encoder ν)‖ +
          ‖P.decoder (P.encoder ν) - u ν‖ := by
      have hdecomp : u μ - u ν =
          (u μ - P.decoder (P.encoder μ)) +
            ((P.decoder (P.encoder μ) - P.decoder (P.encoder ν)) +
              (P.decoder (P.encoder ν) - u ν)) := by abel
      calc
        ‖u μ - u ν‖
            ≤ ‖u μ - P.decoder (P.encoder μ)‖ +
                ‖(P.decoder (P.encoder μ) - P.decoder (P.encoder ν)) +
                  (P.decoder (P.encoder ν) - u ν)‖ := by
              rw [hdecomp]
              exact norm_add_le _ _
        _ ≤ ‖u μ - P.decoder (P.encoder μ)‖ +
              (‖P.decoder (P.encoder μ) - P.decoder (P.encoder ν)‖ +
                ‖P.decoder (P.encoder ν) - u ν‖) := by
              gcongr
              exact norm_add_le _ _
        _ = _ := by ring
    have hAμ := hApprox μ hμ
    have hAν : ‖P.decoder (P.encoder ν) - u ν‖ ≤ eps := by
      rw [norm_sub_rev]
      exact hApprox ν hν
    have hcomp : ‖P.decoder (P.encoder μ) - P.decoder (P.encoder ν)‖ ≤
        P.LD * P.LE * |μ - ν| := by
      have h1 := P.decLip (P.encoder μ) (P.encoder ν)
      have h2 := mul_le_mul_of_nonneg_left (P.encLip μ ν hμ hν) P.hLD
      linarith
    linarith
  constructor
  · intro hreg
    have hprod_pos : 0 < 2 * P.LD * P.LE := by linarith
    let s : ℝ := cJump / (2 * P.LD * P.LE)
    let μ0 : ℝ := 0
    let ν0 : ℝ := s ^ 2
    have hs_nonneg : 0 ≤ s := div_nonneg (le_of_lt hcJump) (le_of_lt hprod_pos)
    have hs_le_one : s ≤ 1 := (div_le_one hprod_pos).mpr hreg
    have hν0_mem : ν0 ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨sq_nonneg s, ?_⟩
      nlinarith
    have hμ0_mem : μ0 ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hbase := hstep μ0 ν0 hμ0_mem hν0_mem
    have habs_eq : |μ0 - ν0| = s ^ 2 := by
      simp only [μ0, ν0, zero_sub, abs_neg, abs_of_nonneg (sq_nonneg s)]
    rw [habs_eq, Real.sqrt_sq hs_nonneg] at hbase
    have hL_mul : P.LD * P.LE * s ^ 2 = cJump * s / 2 := by
      simp only [s]
      have hne : 2 * P.LD * P.LE ≠ 0 := ne_of_gt hprod_pos
      field_simp
    have hdiff : cJump * s / 2 ≤ 2 * eps := by linarith
    have hrew : cJump * s / 2 = cJump ^ 2 / (4 * P.LD * P.LE) := by
      simp only [s]
      have hne : 2 * P.LD * P.LE ≠ 0 := ne_of_gt hprod_pos
      field_simp
      ring
    rw [hrew] at hdiff
    have h4prod_pos : 0 < 4 * P.LD * P.LE := by linarith
    have hmul := (div_le_iff₀ h4prod_pos).mp hdiff
    linarith
  · intro hsmall
    have hbase := hstep 0 1 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    have habs : |(0 : ℝ) - 1| = 1 := by norm_num
    rw [habs, Real.sqrt_one, mul_one] at hbase
    linarith

/-! ### Section 3: Explicit `16`-ary Assouad Snowflake Tree Decoder in `ℝ^3` (`L-FA4-007`) -/

/-- Injection of base-`16` digits `{0, ..., 15}` into `{0, 1, 2}^3`. -/
def digitCoord (d : ℕ) (i : Fin 3) : ℕ :=
  match i with
  | ⟨0, _⟩ => d % 3
  | ⟨1, _⟩ => (d / 3) % 3
  | ⟨2, _⟩ => (d / 9) % 3

theorem digitCoord_lt_three (d : ℕ) (i : Fin 3) : digitCoord d i < 3 := by
  fin_cases i <;> simp [digitCoord] <;> omega

theorem digitCoord_inj {d₁ d₂ : ℕ} (hd₁ : d₁ < 16) (hd₂ : d₂ < 16)
    (heq : ∀ i : Fin 3, digitCoord d₁ i = digitCoord d₂ i) : d₁ = d₂ := by
  have h0 := heq 0
  have h1 := heq 1
  have h2 := heq 2
  simp [digitCoord] at h0 h1 h2
  omega

/-- Lower-left corner of the level-`k` subcube indexed by `w` inside `[0, 1]^3`,
    with side length `4^(-k)` and margin/gap `1/16 * 4^(-(k-1))`. -/
noncomputable def boxLo : ℕ → ℕ → Fin 3 → ℝ
  | 0, _, _ => 0
  | k + 1, w, i =>
      boxLo k (w / 16) i +
        ((1 / 16 : ℝ) + (5 / 16 : ℝ) * ((digitCoord (w % 16) i : ℕ) : ℝ)) * (1 / 4 : ℝ) ^ k

theorem boxLo_child_margin (k w : ℕ) (i : Fin 3) :
    boxLo k (w / 16) i + (1 / 16 : ℝ) * (1 / 4 : ℝ) ^ k ≤ boxLo (k + 1) w i ∧
    boxLo (k + 1) w i + (1 / 4 : ℝ) ^ (k + 1) + (1 / 16 : ℝ) * (1 / 4 : ℝ) ^ k ≤
      boxLo k (w / 16) i + (1 / 4 : ℝ) ^ k := by
  have hd_lt : digitCoord (w % 16) i < 3 := digitCoord_lt_three (w % 16) i
  have hd_nonneg : (0 : ℝ) ≤ (digitCoord (w % 16) i : ℝ) := Nat.cast_nonneg _
  have hd_le : (digitCoord (w % 16) i : ℝ) ≤ 2 := by
    have : digitCoord (w % 16) i ≤ 2 := by omega
    exact_mod_cast this
  have hpow_nonneg : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ k := by positivity
  have hpow_succ : (1 / 4 : ℝ) ^ (k + 1) = (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k := by ring
  simp only [boxLo]
  constructor
  · nlinarith
  · rw [hpow_succ]
    nlinarith

theorem boxLo_ancestor_subset (k₁ d w : ℕ) (i : Fin 3) :
    boxLo k₁ (w / 16 ^ d) i ≤ boxLo (k₁ + d) w i ∧
    boxLo (k₁ + d) w i + (1 / 4 : ℝ) ^ (k₁ + d) ≤
      boxLo k₁ (w / 16 ^ d) i + (1 / 4 : ℝ) ^ k₁ := by
  induction d generalizing w with
  | zero =>
    simp
  | succ d ih =>
    have hdiv : (w / 16) / 16 ^ d = w / 16 ^ (d + 1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ']
    have hstep := ih (w / 16)
    have hchild := boxLo_child_margin (k₁ + d) w i
    have hpow_nonneg : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ (k₁ + d) := by positivity
    have hadd : k₁ + (d + 1) = (k₁ + d) + 1 := by ring
    rw [hadd]
    rw [hdiv] at hstep
    constructor <;> linarith

theorem boxLo_ancestor_margin {k₁ k₂ : ℕ} (hk : k₁ < k₂) (w : ℕ) (i : Fin 3) :
    boxLo k₁ (w / 16 ^ (k₂ - k₁)) i + (1 / 16 : ℝ) * (1 / 4 : ℝ) ^ k₁ ≤ boxLo k₂ w i ∧
    boxLo k₂ w i + (1 / 4 : ℝ) ^ k₂ + (1 / 16 : ℝ) * (1 / 4 : ℝ) ^ k₁ ≤
      boxLo k₁ (w / 16 ^ (k₂ - k₁)) i + (1 / 4 : ℝ) ^ k₁ := by
  let d : ℕ := k₂ - (k₁ + 1)
  have hk2_eq : k₂ = (k₁ + 1) + d := by omega
  have hsub := boxLo_ancestor_subset (k₁ + 1) d w i
  have hdiv : (w / 16 ^ d) / 16 = w / 16 ^ (k₂ - k₁) := by
    rw [Nat.div_div_eq_div_mul]
    have hexp : 16 ^ d * 16 = 16 ^ (k₂ - k₁) := by
      have : k₂ - k₁ = d + 1 := by omega
      rw [this, pow_succ]
    rw [hexp]
  have hchild := boxLo_child_margin k₁ (w / 16 ^ d) i
  rw [hdiv] at hchild
  rw [← hk2_eq] at hsub
  constructor <;> linarith

theorem boxLo_in_unit_cube (k w : ℕ) (i : Fin 3) :
    0 ≤ boxLo k w i ∧ boxLo k w i + (1 / 4 : ℝ) ^ k ≤ 1 := by
  have h := boxLo_ancestor_subset 0 k w i
  simp only [boxLo, pow_zero, zero_add] at h
  exact h

/-- Any two distinct level-`k` subcubes (`k ≥ 1`, `w₁, w₂ < 16^k`) are separated in at least
    one coordinate by `(1 / 16) * (1 / 4)^(k - 1)`. -/
theorem box_separation : ∀ {k w₁ w₂ : ℕ}, 1 ≤ k → w₁ < 16 ^ k → w₂ < 16 ^ k → w₁ ≠ w₂ →
    ∃ i : Fin 3,
      boxLo k w₁ i + (1 / 4 : ℝ) ^ k + (1 / 16 : ℝ) * (1 / 4 : ℝ) ^ (k - 1) ≤ boxLo k w₂ i ∨
      boxLo k w₂ i + (1 / 4 : ℝ) ^ k + (1 / 16 : ℝ) * (1 / 4 : ℝ) ^ (k - 1) ≤ boxLo k w₁ i
  | 0, _, _, hk, _, _, _ => by omega
  | k + 1, w₁, w₂, _, hw₁, hw₂, hne => by
    by_cases hpar : w₁ / 16 = w₂ / 16
    · have hmod_ne : w₁ % 16 ≠ w₂ % 16 := by omega
      have hnot_all : ¬ (∀ i : Fin 3, digitCoord (w₁ % 16) i = digitCoord (w₂ % 16) i) := by
        intro heq
        exact hmod_ne (digitCoord_inj (Nat.mod_lt w₁ (by omega)) (Nat.mod_lt w₂ (by omega)) heq)
      push Not at hnot_all
      obtain ⟨i, hi_ne⟩ := hnot_all
      refine ⟨i, ?_⟩
      simp only [Nat.add_sub_cancel, boxLo, hpar]
      have hpow_nonneg : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ k := by positivity
      have hpow_succ : (1 / 4 : ℝ) ^ (k + 1) = (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k := by ring
      rw [hpow_succ]
      rcases Nat.lt_trichotomy (digitCoord (w₁ % 16) i) (digitCoord (w₂ % 16) i) with hlt | heq | hgt
      · left
        have hstep : (digitCoord (w₁ % 16) i : ℝ) + 1 ≤ (digitCoord (w₂ % 16) i : ℝ) := by
          exact_mod_cast hlt
        nlinarith
      · exact False.elim (hi_ne heq)
      · right
        have hstep : (digitCoord (w₂ % 16) i : ℝ) + 1 ≤ (digitCoord (w₁ % 16) i : ℝ) := by
          exact_mod_cast hgt
        nlinarith
    · have hk_ge1 : 1 ≤ k := by
        by_contra hk0
        have hk_eq : k = 0 := by omega
        subst hk_eq
        simp at hw₁ hw₂
        omega
      have hw₁_par : w₁ / 16 < 16 ^ k := by
        have : 16 ^ (k + 1) = 16 ^ k * 16 := pow_succ _ _
        omega
      have hw₂_par : w₂ / 16 < 16 ^ k := by
        have : 16 ^ (k + 1) = 16 ^ k * 16 := pow_succ _ _
        omega
      obtain ⟨i, hi⟩ := box_separation hk_ge1 hw₁_par hw₂_par hpar
      refine ⟨i, ?_⟩
      have hm₁ := boxLo_child_margin k w₁ i
      have hm₂ := boxLo_child_margin k w₂ i
      have hpow_nonneg : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ (k - 1) := by positivity
      have hpowk_nonneg : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ k := by positivity
      have hpow_le : (1 / 4 : ℝ) ^ k ≤ (1 / 4 : ℝ) ^ (k - 1) := by
        have hk_eq : k = (k - 1) + 1 := by omega
        conv_lhs => rw [hk_eq, pow_succ]
        nlinarith
      simp only [Nat.add_sub_cancel]
      rcases hi with h12 | h21
      · left
        linarith
      · right
        linarith

/-- `ℓ^∞` norm on `Fin 3 → ℝ`. -/
noncomputable def infNorm3 (v : Fin 3 → ℝ) : ℝ :=
  Finset.sup' Finset.univ ⟨0, Finset.mem_univ 0⟩ (fun i => |v i|)

theorem abs_le_infNorm3 (v : Fin 3 → ℝ) (i : Fin 3) : |v i| ≤ infNorm3 v :=
  Finset.le_sup' (fun j => |v j|) (Finset.mem_univ i)

theorem infNorm3_nonneg (v : Fin 3 → ℝ) : 0 ≤ infNorm3 v :=
  le_trans (abs_nonneg (v 0)) (abs_le_infNorm3 v 0)

theorem infNorm3_neg_symm (z₁ z₂ : Fin 3 → ℝ) : infNorm3 (z₂ - z₁) = infNorm3 (z₁ - z₂) := by
  apply le_antisymm
  · apply Finset.sup'_le; intro i _
    have h : |(z₂ - z₁) i| = |(z₁ - z₂) i| := by simp [abs_sub_comm]
    rw [h]; exact abs_le_infNorm3 (z₁ - z₂) i
  · apply Finset.sup'_le; intro i _
    have h : |(z₁ - z₂) i| = |(z₂ - z₁) i| := by simp [abs_sub_comm]
    rw [h]; exact abs_le_infNorm3 (z₂ - z₁) i

theorem infNorm3_le_euclidean (v₁ v₂ : EuclideanSpace ℝ (Fin 3)) :
    infNorm3 (fun i => v₁ i - v₂ i) ≤ ‖v₁ - v₂‖ := by
  apply Finset.sup'_le
  intro i _
  simpa using euclidean_coord_abs_le_norm (v₁ - v₂) i

/-- `ℓ^∞` distance from `z : Fin 3 → ℝ` to the box `Q(k, w)`. -/
noncomputable def boxDist (k w : ℕ) (z : Fin 3 → ℝ) : ℝ :=
  Finset.sup' Finset.univ ⟨0, Finset.mem_univ 0⟩
    (fun i => max (boxLo k w i - z i) (max (z i - (boxLo k w i + (1 / 4 : ℝ) ^ k)) 0))

theorem boxDist_nonneg (k w : ℕ) (z : Fin 3 → ℝ) : 0 ≤ boxDist k w z := by
  have h0 := Finset.le_sup'
    (fun i => max (boxLo k w i - z i) (max (z i - (boxLo k w i + (1 / 4 : ℝ) ^ k)) 0))
    (Finset.mem_univ (0 : Fin 3))
  exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) h0)

theorem boxDist_eq_zero_of_mem {k w : ℕ} {z : Fin 3 → ℝ}
    (hz : ∀ i : Fin 3, boxLo k w i ≤ z i ∧ z i ≤ boxLo k w i + (1 / 4 : ℝ) ^ k) :
    boxDist k w z = 0 := by
  apply le_antisymm _ (boxDist_nonneg k w z)
  apply Finset.sup'_le
  intro i _
  have hzi := hz i
  exact max_le (by linarith) (max_le (by linarith) le_rfl)

theorem mem_of_boxDist_lt {k w : ℕ} {z : Fin 3 → ℝ} {r : ℝ}
    (h : boxDist k w z < r) (i : Fin 3) :
    boxLo k w i - r < z i ∧ z i < boxLo k w i + (1 / 4 : ℝ) ^ k + r := by
  have hi : max (boxLo k w i - z i) (max (z i - (boxLo k w i + (1 / 4 : ℝ) ^ k)) 0) < r :=
    lt_of_le_of_lt
      (Finset.le_sup' (fun j => max (boxLo k w j - z j)
        (max (z j - (boxLo k w j + (1 / 4 : ℝ) ^ k)) 0)) (Finset.mem_univ i)) h
  have h1 : boxLo k w i - z i < r := lt_of_le_of_lt (le_max_left _ _) hi
  have h2 : z i - (boxLo k w i + (1 / 4 : ℝ) ^ k) < r :=
    lt_of_le_of_lt (le_max_left _ _) (lt_of_le_of_lt (le_max_right _ _) hi)
  constructor <;> linarith

theorem boxDist_lipschitz (k w : ℕ) (z₁ z₂ : Fin 3 → ℝ) :
    |boxDist k w z₁ - boxDist k w z₂| ≤ infNorm3 (z₁ - z₂) := by
  have honeside : ∀ a b : Fin 3 → ℝ, boxDist k w a ≤ boxDist k w b + infNorm3 (a - b) := by
    intro a b
    apply Finset.sup'_le
    intro i _
    have hdiff : |a i - b i| ≤ infNorm3 (a - b) := abs_le_infNorm3 (a - b) i
    have habs := abs_le.mp hdiff
    have hb : max (boxLo k w i - b i) (max (b i - (boxLo k w i + (1 / 4 : ℝ) ^ k)) 0) ≤
        boxDist k w b :=
      Finset.le_sup' (fun j => max (boxLo k w j - b j)
        (max (b j - (boxLo k w j + (1 / 4 : ℝ) ^ k)) 0)) (Finset.mem_univ i)
    have hb1 : boxLo k w i - b i ≤ boxDist k w b := le_trans (le_max_left _ _) hb
    have hb2 : b i - (boxLo k w i + (1 / 4 : ℝ) ^ k) ≤ boxDist k w b :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hb)
    have hb3 : 0 ≤ boxDist k w b := boxDist_nonneg k w b
    have hd_nonneg : 0 ≤ infNorm3 (a - b) := infNorm3_nonneg (a - b)
    exact max_le (by linarith) (max_le (by linarith) (by linarith))
  have h1 := honeside z₁ z₂
  have h2 := honeside z₂ z₁
  rw [infNorm3_neg_symm] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Collar tent bump supported within `1/64 * 4^(-(k-1))` around `Q(k, w)`. -/
noncomputable def bump (k w : ℕ) (z : Fin 3 → ℝ) : ℝ :=
  max 0 (1 - 16 * (4 : ℝ) ^ k * boxDist k w z)

theorem bump_nonneg (k w : ℕ) (z : Fin 3 → ℝ) : 0 ≤ bump k w z :=
  le_max_left _ _

theorem bump_le_one (k w : ℕ) (z : Fin 3 → ℝ) : bump k w z ≤ 1 := by
  have hd := boxDist_nonneg k w z
  have hpow : (0 : ℝ) ≤ 16 * (4 : ℝ) ^ k := by positivity
  exact max_le zero_le_one (by nlinarith)

theorem bump_eq_one_of_mem {k w : ℕ} {z : Fin 3 → ℝ}
    (hz : ∀ i : Fin 3, boxLo k w i ≤ z i ∧ z i ≤ boxLo k w i + (1 / 4 : ℝ) ^ k) :
    bump k w z = 1 := by
  simp [bump, boxDist_eq_zero_of_mem hz]

theorem bump_lipschitz (k w : ℕ) (z₁ z₂ : Fin 3 → ℝ) :
    |bump k w z₁ - bump k w z₂| ≤ 16 * (4 : ℝ) ^ k * infNorm3 (z₁ - z₂) := by
  have hpow : (0 : ℝ) ≤ 16 * (4 : ℝ) ^ k := by positivity
  have hmax_lip : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := by
    intro a b
    have habs := abs_le.mp (le_rfl : |a - b| ≤ |a - b|)
    exact abs_le.mpr
      ⟨by linarith [le_max_left (0 : ℝ) b, le_max_right (0 : ℝ) b,
                    le_max_left (0 : ℝ) a, le_max_right (0 : ℝ) a,
                    max_le (by linarith [le_max_left (0 : ℝ) a, habs.1] : 0 ≤ max 0 a + |a - b|)
                           (by linarith [le_max_right (0 : ℝ) a, habs.1] : b ≤ max 0 a + |a - b|)],
       by linarith [max_le (by linarith [le_max_left (0 : ℝ) b] : 0 ≤ max 0 b + |a - b|)
                           (by linarith [le_max_right (0 : ℝ) b, habs.2] : a ≤ max 0 b + |a - b|)]⟩
  have h1 := hmax_lip (1 - 16 * (4 : ℝ) ^ k * boxDist k w z₁)
                      (1 - 16 * (4 : ℝ) ^ k * boxDist k w z₂)
  have hrew : (1 - 16 * (4 : ℝ) ^ k * boxDist k w z₁) -
              (1 - 16 * (4 : ℝ) ^ k * boxDist k w z₂) =
              -(16 * (4 : ℝ) ^ k * (boxDist k w z₁ - boxDist k w z₂)) := by ring
  rw [hrew, abs_neg, abs_mul, abs_of_nonneg hpow] at h1
  exact le_trans h1 (mul_le_mul_of_nonneg_left (boxDist_lipschitz k w z₁ z₂) hpow)

theorem boxDist_lt_of_bump_ne_zero {k w : ℕ} {z : Fin 3 → ℝ} (hk : 1 ≤ k)
    (hb : bump k w z ≠ 0) :
    boxDist k w z < (1 / 64 : ℝ) * (1 / 4 : ℝ) ^ (k - 1) := by
  have hpos : 0 < bump k w z := lt_of_le_of_ne (bump_nonneg k w z) (Ne.symm hb)
  simp only [bump] at hpos
  have hlt : 0 < 1 - 16 * (4 : ℝ) ^ k * boxDist k w z := by
    by_contra hle
    have hmax : max (0 : ℝ) (1 - 16 * (4 : ℝ) ^ k * boxDist k w z) = 0 :=
      max_eq_left (not_lt.mp hle)
    linarith
  have hpow_pos : (0 : ℝ) < 16 * (4 : ℝ) ^ k := by positivity
  have h1 : boxDist k w z < 1 / (16 * (4 : ℝ) ^ k) := (lt_div_iff₀' hpow_pos).mpr (by linarith)
  have hpow_eq : 1 / (16 * (4 : ℝ) ^ k) = (1 / 64 : ℝ) * (1 / 4 : ℝ) ^ (k - 1) := by
    have hk_eq : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk_eq, pow_succ]
    rw [one_div_pow]
    ring
  linarith

theorem bump_eq_zero_of_boxDist_ge {k w : ℕ} {z : Fin 3 → ℝ} (hk : 1 ≤ k)
    (hd : (1 / 64 : ℝ) * (1 / 4 : ℝ) ^ (k - 1) ≤ boxDist k w z) :
    bump k w z = 0 := by
  by_contra hne
  have hlt := boxDist_lt_of_bump_ne_zero hk hne
  linarith

theorem bump_ne_zero_unique {k w₁ w₂ : ℕ} {z : Fin 3 → ℝ}
    (hk : 1 ≤ k) (hw₁ : w₁ < 16 ^ k) (hw₂ : w₂ < 16 ^ k) (hne : w₁ ≠ w₂)
    (hb₁ : bump k w₁ z ≠ 0) :
    bump k w₂ z = 0 := by
  by_contra hb₂
  have hd₁ := boxDist_lt_of_bump_ne_zero hk hb₁
  have hd₂ := boxDist_lt_of_bump_ne_zero hk hb₂
  obtain ⟨i, hi⟩ := box_separation hk hw₁ hw₂ hne
  have hz₁ := mem_of_boxDist_lt hd₁ i
  have hz₂ := mem_of_boxDist_lt hd₂ i
  have hpow_pos : (0 : ℝ) < (1 / 4 : ℝ) ^ (k - 1) := by positivity
  rcases hi with h12 | h21 <;> linarith

theorem bump_ne_zero_close_unique {k w₁ w₂ : ℕ} {z₁ z₂ : Fin 3 → ℝ}
    (hk : 1 ≤ k) (hw₁ : w₁ < 16 ^ k) (hw₂ : w₂ < 16 ^ k) (hne : w₁ ≠ w₂)
    (hclose : infNorm3 (z₁ - z₂) ≤ (1 / 16 : ℝ) * (1 / 4 : ℝ) ^ k)
    (hb₁ : bump k w₁ z₁ ≠ 0) :
    bump k w₂ z₂ = 0 := by
  by_contra hb₂
  have hd₁ := boxDist_lt_of_bump_ne_zero hk hb₁
  have hd₂ := boxDist_lt_of_bump_ne_zero hk hb₂
  obtain ⟨i, hi⟩ := box_separation hk hw₁ hw₂ hne
  have hz₁ := mem_of_boxDist_lt hd₁ i
  have hz₂ := mem_of_boxDist_lt hd₂ i
  have hdiff := abs_le.mp (abs_le_infNorm3 (z₁ - z₂) i)
  simp only [Pi.sub_apply] at hdiff
  have hpow_pos : (0 : ℝ) < (1 / 4 : ℝ) ^ (k - 1) := by positivity
  have hpow_eq : (1 / 16 : ℝ) * (1 / 4 : ℝ) ^ k = (1 / 64 : ℝ) * (1 / 4 : ℝ) ^ (k - 1) := by
    have hk_eq : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk_eq, pow_succ]
    ring
  rw [hpow_eq] at hclose
  rcases hi with h12 | h21 <;> linarith

theorem bump_ne_zero_ancestor_mem {k₁ k₂ w : ℕ} {z₁ z₂ : Fin 3 → ℝ}
    (hk : k₁ < k₂)
    (hclose : infNorm3 (z₁ - z₂) ≤ (1 / 16 : ℝ) * (1 / 4 : ℝ) ^ k₂)
    (hb : bump k₂ w z₁ ≠ 0) :
    bump k₁ (w / 16 ^ (k₂ - k₁)) z₁ = 1 ∧ bump k₁ (w / 16 ^ (k₂ - k₁)) z₂ = 1 := by
  have hk₂ : 1 ≤ k₂ := by omega
  have hd := boxDist_lt_of_bump_ne_zero hk₂ hb
  have hpow_le : (1 / 4 : ℝ) ^ (k₂ - 1) ≤ (1 / 4 : ℝ) ^ k₁ := by
    have hle : k₁ ≤ k₂ - 1 := by omega
    have hpow_nonneg : (0 : ℝ) ≤ (1 / 4 : ℝ) := by norm_num
    exact pow_le_pow_of_le_one hpow_nonneg (by norm_num) hle
  have hpow_k1_pos : (0 : ℝ) < (1 / 4 : ℝ) ^ k₁ := by positivity
  have hpow_sub_le : (1 / 64 : ℝ) * (1 / 4 : ℝ) ^ (k₂ - 1) ≤ (1 / 64 : ℝ) * (1 / 4 : ℝ) ^ k₁ := by
    linarith
  have hpow_eq : (1 / 16 : ℝ) * (1 / 4 : ℝ) ^ k₂ ≤ (1 / 64 : ℝ) * (1 / 4 : ℝ) ^ k₁ := by
    have hk2_eq : k₂ = (k₂ - 1) + 1 := by omega
    rw [hk2_eq, pow_succ]
    nlinarith
  have hmem₁ : ∀ i : Fin 3,
      boxLo k₁ (w / 16 ^ (k₂ - k₁)) i ≤ z₁ i ∧
      z₁ i ≤ boxLo k₁ (w / 16 ^ (k₂ - k₁)) i + (1 / 4 : ℝ) ^ k₁ := by
    intro i
    have hzi := mem_of_boxDist_lt hd i
    have hanc := boxLo_ancestor_margin hk w i
    constructor <;> linarith
  have hmem₂ : ∀ i : Fin 3,
      boxLo k₁ (w / 16 ^ (k₂ - k₁)) i ≤ z₂ i ∧
      z₂ i ≤ boxLo k₁ (w / 16 ^ (k₂ - k₁)) i + (1 / 4 : ℝ) ^ k₁ := by
    intro i
    have hzi := mem_of_boxDist_lt hd i
    have hanc := boxLo_ancestor_margin hk w i
    have hdiff := abs_le.mp (abs_le_infNorm3 (z₁ - z₂) i)
    simp only [Pi.sub_apply] at hdiff
    constructor <;> linarith
  exact ⟨bump_eq_one_of_mem hmem₁, bump_eq_one_of_mem hmem₂⟩

/-- Level-`k` contribution of the explicit `16`-ary Assouad tree decoder. -/
noncomputable def treeLevelTerm {H : Type*} [NormedAddCommGroup H] [Module ℝ H]
    (u : ℝ → H) (k : ℕ) (z : Fin 3 → ℝ) : H :=
  ∑ w : Fin (16 ^ k),
    bump k w.val z •
      (u ((w.val : ℝ) / (16 ^ k : ℝ)) - u (((w.val / 16 : ℕ) : ℝ) / (16 ^ (k - 1) : ℝ)))

/-- Explicit finite-sum `16`-ary Assouad tree decoder `ℝ^3 → H` of depth `K`. -/
noncomputable def treeDecoder {H : Type*} [NormedAddCommGroup H] [Module ℝ H]
    (u : ℝ → H) (K : ℕ) (z : Fin 3 → ℝ) : H :=
  u 0 + ∑ k ∈ Finset.Icc 1 K, treeLevelTerm u k z

/-- Center of the level-`K` subcube `Q(K, w)` inside `[0, 1]^3`. -/
noncomputable def treeGridCode (K w : ℕ) : Fin 3 → ℝ :=
  fun i => boxLo K w i + (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ K

theorem treeGridCode_in_unit_cube (K w : ℕ) (i : Fin 3) :
    0 ≤ treeGridCode K w i ∧ treeGridCode K w i ≤ 1 := by
  have h := boxLo_in_unit_cube K w i
  have hpow : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ K := by positivity
  simp only [treeGridCode]
  constructor <;> linarith

/-- Exact grid reconstruction (`L-FA4-007`): at the code `treeGridCode K w` (`w < 16^K`),
    the level sum telescopes cleanly and returns `u (w / 16^K)` with zero error. -/
theorem treeDecoder_exact_on_grid {H : Type*} [NormedAddCommGroup H] [Module ℝ H]
    (u : ℝ → H) (K : ℕ) {w : ℕ} (hw : w < 16 ^ K) :
    treeDecoder u K (treeGridCode K w) = u ((w : ℝ) / (16 ^ K : ℝ)) := by
  let f : ℕ → H := fun k => u (((w / 16 ^ (K - k) : ℕ) : ℝ) / (16 ^ k : ℝ))
  have hlevel : ∀ k ∈ Finset.Icc 1 K,
      treeLevelTerm u k (treeGridCode K w) = f k - f (k - 1) := by
    intro k hk_mem
    have hk_ge1 : 1 ≤ k := (Finset.mem_Icc.mp hk_mem).1
    have hk_leK : k ≤ K := (Finset.mem_Icc.mp hk_mem).2
    let anc : ℕ := w / 16 ^ (K - k)
    have hanc_lt : anc < 16 ^ k := by
      have hpow : 16 ^ K = 16 ^ k * 16 ^ (K - k) := by
        rw [← pow_add, Nat.add_sub_of_le hk_leK]
      rw [hpow] at hw
      exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by simpa [mul_comm] using hw)
    have hmem : ∀ i : Fin 3,
        boxLo k anc i ≤ treeGridCode K w i ∧
        treeGridCode K w i ≤ boxLo k anc i + (1 / 4 : ℝ) ^ k := by
      intro i
      have hsub := boxLo_ancestor_subset k (K - k) w i
      have hadd_eq : k + (K - k) = K := Nat.add_sub_of_le hk_leK
      rw [hadd_eq] at hsub
      have hpow : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ K := by positivity
      simp only [treeGridCode]
      constructor <;> linarith [hsub.1, hsub.2]
    have hbump_one : bump k anc (treeGridCode K w) = 1 := bump_eq_one_of_mem hmem
    have hanc_div : anc / 16 = w / 16 ^ (K - (k - 1)) := by
      simp only [anc]
      rw [Nat.div_div_eq_div_mul]
      have hexp : 16 ^ (K - k) * 16 = 16 ^ (K - (k - 1)) := by
        have : K - (k - 1) = (K - k) + 1 := by omega
        rw [this, pow_succ]
      rw [hexp]
    let ancFin : Fin (16 ^ k) := ⟨anc, hanc_lt⟩
    simp only [treeLevelTerm]
    rw [Finset.sum_eq_single ancFin]
    · simp only [ancFin, hbump_one, one_smul, f, anc, hanc_div]
    · intro b _ hb_ne
      have hval_ne : b.val ≠ anc := fun h => hb_ne (Fin.ext h)
      have hb_zero : bump k b.val (treeGridCode K w) = 0 :=
        bump_ne_zero_unique hk_ge1 hanc_lt b.isLt hval_ne.symm (by simp [hbump_one])
      simp [hb_zero]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ ancFin))
  have hsum_telescope : ∀ M : ℕ, M ≤ K →
      (∑ k ∈ Finset.Icc 1 M, (f k - f (k - 1))) = f M - f 0 := by
    intro M hMK
    induction M with
    | zero =>
      simp
    | succ M ih =>
      have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
        ext x
        simp [Finset.mem_Icc]
        omega
      have hnot_mem : M + 1 ∉ Finset.Icc 1 M := by simp
      rw [hIcc, Finset.sum_insert hnot_mem, ih (Nat.le_of_succ_le hMK)]
      simp only [Nat.add_sub_cancel]
      abel
  have hsum_eq : (∑ k ∈ Finset.Icc 1 K, treeLevelTerm u k (treeGridCode K w)) = f K - f 0 := by
    rw [Finset.sum_congr rfl hlevel]
    exact hsum_telescope K le_rfl
  have hf0 : f 0 = u 0 := by
    simp only [f, Nat.sub_zero, pow_zero, div_one]
    have hdiv0 : w / 16 ^ K = 0 := Nat.div_eq_of_lt hw
    simp [hdiv0]
  have hfK : f K = u ((w : ℝ) / (16 ^ K : ℝ)) := by
    simp [f]
  simp only [treeDecoder, hsum_eq, hf0, hfK]
  abel

/-- Uniform Lipschitz constant `(704 / 3) * C_jump` independent of tree depth `K` (`L-FA4-007`):
    on any `1/2`-Hölder family `‖u μ - u ν‖ ≤ C_jump * √|μ - ν|` over `[0, 1]`,
    `treeDecoder u K` is `((704 / 3) * C_jump)`-Lipschitz globally on `ℝ^3` for all `K`. -/
theorem treeDecoder_uniform_lipschitz {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (u : ℝ → H) {CJump : ℝ} (hC : 0 ≤ CJump)
    (hHolder : ∀ μ ν : ℝ, μ ∈ Set.Icc (0 : ℝ) 1 → ν ∈ Set.Icc (0 : ℝ) 1 →
      ‖u μ - u ν‖ ≤ CJump * Real.sqrt |μ - ν|)
    (K : ℕ) (z₁ z₂ : Fin 3 → ℝ) :
    ‖treeDecoder u K z₁ - treeDecoder u K z₂‖ ≤
      (704 / 3 : ℝ) * CJump * infNorm3 (z₁ - z₂) := by
  classical
  let d : ℝ := infNorm3 (z₁ - z₂)
  have hd_nonneg : 0 ≤ d := infNorm3_nonneg (z₁ - z₂)
  have hdelta_bound : ∀ (k : ℕ) (w : Fin (16 ^ k)), 1 ≤ k →
      ‖u ((w.val : ℝ) / (16 ^ k : ℝ)) - u (((w.val / 16 : ℕ) : ℝ) / (16 ^ (k - 1) : ℝ))‖ ≤
        4 * CJump * (1 / 4 : ℝ) ^ k := by
    intro k w hk
    have hpow_pos : (0 : ℝ) < (16 ^ k : ℝ) := by positivity
    have hpow_m1_pos : (0 : ℝ) < (16 ^ (k - 1) : ℝ) := by positivity
    have hμ₁_mem : ((w.val : ℝ) / (16 ^ k : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨by positivity, ?_⟩
      have hw_le : (w.val : ℝ) ≤ (16 ^ k : ℝ) := by
        exact_mod_cast le_of_lt w.isLt
      exact (div_le_one hpow_pos).mpr hw_le
    have hμ₀_mem : (((w.val / 16 : ℕ) : ℝ) / (16 ^ (k - 1) : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨by positivity, ?_⟩
      have hdiv_lt : w.val / 16 < 16 ^ (k - 1) := by
        have hexp : 16 ^ k = 16 ^ (k - 1) * 16 := by
          have hk_eq : k = (k - 1) + 1 := by omega
          conv_lhs => rw [hk_eq, pow_succ]
        refine (Nat.div_lt_iff_lt_mul (by omega)).mpr ?_
        rw [← hexp]
        exact w.isLt
      have hle : ((w.val / 16 : ℕ) : ℝ) ≤ (16 ^ (k - 1) : ℝ) := by
        exact_mod_cast le_of_lt hdiv_lt
      exact (div_le_one hpow_m1_pos).mpr hle
    have hH := hHolder _ _ hμ₁_mem hμ₀_mem
    have hdiff_le : |(w.val : ℝ) / (16 ^ k : ℝ) - ((w.val / 16 : ℕ) : ℝ) / (16 ^ (k - 1) : ℝ)| ≤
        1 / (16 ^ (k - 1) : ℝ) := by
      have hnat_eq : w.val = 16 * (w.val / 16) + w.val % 16 := (Nat.div_add_mod w.val 16).symm
      have hreal_eq : (w.val : ℝ) = 16 * ((w.val / 16 : ℕ) : ℝ) + ((w.val % 16 : ℕ) : ℝ) := by
        exact_mod_cast hnat_eq
      have hpow_nat : 16 ^ k = 16 * 16 ^ (k - 1) := by
        have hk_eq : k = (k - 1) + 1 := by omega
        conv_lhs => rw [hk_eq, pow_succ']
      have hpow_eq : (16 ^ k : ℝ) = 16 * (16 ^ (k - 1) : ℝ) := by
        exact_mod_cast hpow_nat
      have hsub_eq : (w.val : ℝ) / (16 ^ k : ℝ) - ((w.val / 16 : ℕ) : ℝ) / (16 ^ (k - 1) : ℝ) =
          ((w.val % 16 : ℕ) : ℝ) / (16 ^ k : ℝ) := by
        rw [hreal_eq, hpow_eq]
        field_simp
        ring
      rw [hsub_eq, abs_of_nonneg (by positivity)]
      have hmod_le : ((w.val % 16 : ℕ) : ℝ) ≤ 16 := by
        exact_mod_cast le_of_lt (Nat.mod_lt w.val (by omega))
      rw [hpow_eq]
      have hdiv1 : ((w.val % 16 : ℕ) : ℝ) / (16 * (16 ^ (k - 1) : ℝ)) ≤
          16 / (16 * (16 ^ (k - 1) : ℝ)) :=
        div_le_div_of_nonneg_right hmod_le (by positivity)
      have hdiv2 : (16 : ℝ) / (16 * (16 ^ (k - 1) : ℝ)) = 1 / (16 ^ (k - 1) : ℝ) := by
        field_simp
      linarith
    have hsqrt_le : Real.sqrt |(w.val : ℝ) / (16 ^ k : ℝ) - ((w.val / 16 : ℕ) : ℝ) / (16 ^ (k - 1) : ℝ)| ≤
        4 * (1 / 4 : ℝ) ^ k := by
      have h1 := Real.sqrt_le_sqrt hdiff_le
      have h16_eq : (16 ^ (k - 1) : ℝ) = (4 : ℝ) ^ (2 * (k - 1)) := by
        have hnat : 16 ^ (k - 1) = 4 ^ (2 * (k - 1)) := by
          have : (16 : ℕ) = 4 ^ 2 := by norm_num
          rw [this, ← pow_mul]
        exact_mod_cast hnat
      have hsq_eq : 1 / (16 ^ (k - 1) : ℝ) = ((1 / 4 : ℝ) ^ (k - 1)) ^ 2 := by
        rw [h16_eq, one_div_pow, div_pow, one_pow, ← pow_mul, mul_comm (k - 1) 2]
      rw [hsq_eq, Real.sqrt_sq (by positivity)] at h1
      have hpow_rew : (1 / 4 : ℝ) ^ (k - 1) = 4 * (1 / 4 : ℝ) ^ k := by
        have hk_eq : k = (k - 1) + 1 := by omega
        conv_rhs => rw [hk_eq, pow_succ]
        ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsqrt_le hC
    linarith
  have hlevel_norm : ∀ (k : ℕ) (z : Fin 3 → ℝ), 1 ≤ k →
      ‖treeLevelTerm u k z‖ ≤ 4 * CJump * (1 / 4 : ℝ) ^ k := by
    intro k z hk
    by_cases hex : ∃ w : Fin (16 ^ k), bump k w.val z ≠ 0
    · obtain ⟨w₀, hw₀⟩ := hex
      have hsingle : treeLevelTerm u k z =
          bump k w₀.val z •
            (u ((w₀.val : ℝ) / (16 ^ k : ℝ)) - u (((w₀.val / 16 : ℕ) : ℝ) / (16 ^ (k - 1) : ℝ))) := by
        simp only [treeLevelTerm]
        rw [Finset.sum_eq_single w₀]
        · intro b _ hb_ne
          have hval_ne : b.val ≠ w₀.val := fun h => hb_ne (Fin.ext h)
          have hb0 : bump k b.val z = 0 :=
            bump_ne_zero_unique hk w₀.isLt b.isLt hval_ne.symm hw₀
          simp [hb0]
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ w₀))
      rw [hsingle, norm_smul, Real.norm_of_nonneg (bump_nonneg k w₀.val z)]
      have hb_le : bump k w₀.val z ≤ 1 := bump_le_one k w₀.val z
      have hdb := hdelta_bound k w₀ hk
      have hdb_nonneg : 0 ≤ ‖u ((w₀.val : ℝ) / (16 ^ k : ℝ)) -
          u (((w₀.val / 16 : ℕ) : ℝ) / (16 ^ (k - 1) : ℝ))‖ := norm_nonneg _
      calc
        bump k w₀.val z * ‖u ((w₀.val : ℝ) / (16 ^ k : ℝ)) -
            u (((w₀.val / 16 : ℕ) : ℝ) / (16 ^ (k - 1) : ℝ))‖
            ≤ 1 * (4 * CJump * (1 / 4 : ℝ) ^ k) :=
          mul_le_mul hb_le hdb hdb_nonneg zero_le_one
        _ = 4 * CJump * (1 / 4 : ℝ) ^ k := one_mul _
    · push Not at hex
      have hzero : treeLevelTerm u k z = 0 := by
        simp only [treeLevelTerm]
        exact Finset.sum_eq_zero (fun w _ => by simp [hex w])
      rw [hzero, norm_zero]
      positivity
  have hlevel_far : ∀ k : ℕ, 1 ≤ k →
      ‖treeLevelTerm u k z₁ - treeLevelTerm u k z₂‖ ≤ 8 * CJump * (1 / 4 : ℝ) ^ k := by
    intro k hk
    calc
      ‖treeLevelTerm u k z₁ - treeLevelTerm u k z₂‖
          ≤ ‖treeLevelTerm u k z₁‖ + ‖treeLevelTerm u k z₂‖ := norm_sub_le _ _
      _ ≤ 4 * CJump * (1 / 4 : ℝ) ^ k + 4 * CJump * (1 / 4 : ℝ) ^ k :=
          add_le_add (hlevel_norm k z₁ hk) (hlevel_norm k z₂ hk)
      _ = 8 * CJump * (1 / 4 : ℝ) ^ k := by ring
  have hlevel_close : ∀ k : ℕ, 1 ≤ k → d ≤ (1 / 16 : ℝ) * (1 / 4 : ℝ) ^ k →
      ‖treeLevelTerm u k z₁ - treeLevelTerm u k z₂‖ ≤ 64 * CJump * d := by
    intro k hk hclose
    by_cases hex₁ : ∃ w₁ : Fin (16 ^ k), bump k w₁.val z₁ ≠ 0
    · obtain ⟨w₁, hw₁⟩ := hex₁
      have hsum₁ : treeLevelTerm u k z₁ =
          bump k w₁.val z₁ •
            (u ((w₁.val : ℝ) / (16 ^ k : ℝ)) - u (((w₁.val / 16 : ℕ) : ℝ) / (16 ^ (k - 1) : ℝ))) := by
        simp only [treeLevelTerm]
        rw [Finset.sum_eq_single w₁]
        · intro b _ hb_ne
          have hval_ne : b.val ≠ w₁.val := fun h => hb_ne (Fin.ext h)
          simp [bump_ne_zero_unique hk w₁.isLt b.isLt hval_ne.symm hw₁]
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ w₁))
      have hsum₂ : treeLevelTerm u k z₂ =
          bump k w₁.val z₂ •
            (u ((w₁.val : ℝ) / (16 ^ k : ℝ)) - u (((w₁.val / 16 : ℕ) : ℝ) / (16 ^ (k - 1) : ℝ))) := by
        simp only [treeLevelTerm]
        rw [Finset.sum_eq_single w₁]
        · intro b _ hb_ne
          have hval_ne : b.val ≠ w₁.val := fun h => hb_ne (Fin.ext h)
          simp [bump_ne_zero_close_unique hk w₁.isLt b.isLt hval_ne.symm hclose hw₁]
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ w₁))
      rw [hsum₁, hsum₂, ← sub_smul, norm_smul, Real.norm_eq_abs]
      have hblip := bump_lipschitz k w₁.val z₁ z₂
      have hdb := hdelta_bound k w₁ hk
      have hpow_pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
      calc
        |bump k w₁.val z₁ - bump k w₁.val z₂| *
            ‖u ((w₁.val : ℝ) / (16 ^ k : ℝ)) - u (((w₁.val / 16 : ℕ) : ℝ) / (16 ^ (k - 1) : ℝ))‖
            ≤ (16 * (4 : ℝ) ^ k * d) * (4 * CJump * (1 / 4 : ℝ) ^ k) :=
          mul_le_mul hblip hdb (norm_nonneg _) (by positivity)
        _ = 64 * CJump * d * ((4 : ℝ) ^ k * (1 / 4 : ℝ) ^ k) := by ring
        _ = 64 * CJump * d := by
          rw [← mul_pow]
          norm_num
    · push Not at hex₁
      have hsum₁ : treeLevelTerm u k z₁ = 0 := by
        simp only [treeLevelTerm]
        exact Finset.sum_eq_zero (fun w _ => by simp [hex₁ w])
      by_cases hex₂ : ∃ w₂ : Fin (16 ^ k), bump k w₂.val z₂ ≠ 0
      · obtain ⟨w₂, hw₂⟩ := hex₂
        have hsum₂ : treeLevelTerm u k z₂ =
            bump k w₂.val z₂ •
              (u ((w₂.val : ℝ) / (16 ^ k : ℝ)) - u (((w₂.val / 16 : ℕ) : ℝ) / (16 ^ (k - 1) : ℝ))) := by
          simp only [treeLevelTerm]
          rw [Finset.sum_eq_single w₂]
          · intro b _ hb_ne
            have hval_ne : b.val ≠ w₂.val := fun h => hb_ne (Fin.ext h)
            simp [bump_ne_zero_unique hk w₂.isLt b.isLt hval_ne.symm hw₂]
          · intro hnot
            exact False.elim (hnot (Finset.mem_univ w₂))
        have hsym_inf : infNorm3 (z₂ - z₁) = d := infNorm3_neg_symm z₁ z₂
        have hblip : |bump k w₂.val z₁ - bump k w₂.val z₂| ≤ 16 * (4 : ℝ) ^ k * d :=
          bump_lipschitz k w₂.val z₁ z₂
        rw [hex₁ w₂, zero_sub, abs_neg, abs_of_nonneg (bump_nonneg k w₂.val z₂)] at hblip
        rw [hsum₁, hsum₂, zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg (bump_nonneg k w₂.val z₂)]
        have hdb := hdelta_bound k w₂ hk
        calc
          bump k w₂.val z₂ *
              ‖u ((w₂.val : ℝ) / (16 ^ k : ℝ)) - u (((w₂.val / 16 : ℕ) : ℝ) / (16 ^ (k - 1) : ℝ))‖
              ≤ (16 * (4 : ℝ) ^ k * d) * (4 * CJump * (1 / 4 : ℝ) ^ k) :=
            mul_le_mul hblip hdb (norm_nonneg _) (by positivity)
          _ = 64 * CJump * d * ((4 : ℝ) ^ k * (1 / 4 : ℝ) ^ k) := by ring
          _ = 64 * CJump * d := by
            rw [← mul_pow]
            norm_num
      · push Not at hex₂
        have hsum₂ : treeLevelTerm u k z₂ = 0 := by
          simp only [treeLevelTerm]
          exact Finset.sum_eq_zero (fun w _ => by simp [hex₂ w])
        rw [hsum₁, hsum₂, sub_self, norm_zero]
        positivity
  have hdec_diff : treeDecoder u K z₁ - treeDecoder u K z₂ =
      ∑ k ∈ Finset.Icc 1 K, (treeLevelTerm u k z₁ - treeLevelTerm u k z₂) := by
    have hsub_u : treeDecoder u K z₁ - treeDecoder u K z₂ =
        (∑ k ∈ Finset.Icc 1 K, treeLevelTerm u k z₁) -
        (∑ k ∈ Finset.Icc 1 K, treeLevelTerm u k z₂) := by
      simp only [treeDecoder]
      abel
    rw [hsub_u, ← Finset.sum_sub_distrib]
  rw [hdec_diff]
  let A : Finset ℕ := (Finset.Icc 1 K).filter (fun k => d ≤ (1 / 16 : ℝ) * (1 / 4 : ℝ) ^ k)
  let B : Finset ℕ := (Finset.Icc 1 K).filter (fun k => ¬ d ≤ (1 / 16 : ℝ) * (1 / 4 : ℝ) ^ k)
  have hsplit : (∑ k ∈ Finset.Icc 1 K, (treeLevelTerm u k z₁ - treeLevelTerm u k z₂)) =
      (∑ k ∈ A, (treeLevelTerm u k z₁ - treeLevelTerm u k z₂)) +
      (∑ k ∈ B, (treeLevelTerm u k z₁ - treeLevelTerm u k z₂)) := by
    symm
    exact Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 K)
      (fun k => d ≤ (1 / 16 : ℝ) * (1 / 4 : ℝ) ^ k)
      (fun k => treeLevelTerm u k z₁ - treeLevelTerm u k z₂)
  rw [hsplit]
  have hA_bound : ‖∑ k ∈ A, (treeLevelTerm u k z₁ - treeLevelTerm u k z₂)‖ ≤ 64 * CJump * d := by
    have hanc_eq : ∀ k₁ k₂ : ℕ, k₁ ∈ A → k₂ ∈ A → k₁ < k₂ →
        treeLevelTerm u k₂ z₁ - treeLevelTerm u k₂ z₂ ≠ 0 →
        treeLevelTerm u k₁ z₁ - treeLevelTerm u k₁ z₂ = 0 := by
      intro k₁ k₂ hk₁ hk₂ hlt hne₂
      have hk₁_ge1 : 1 ≤ k₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk₁).1).1
      have hk₂_close : d ≤ (1 / 16 : ℝ) * (1 / 4 : ℝ) ^ k₂ := (Finset.mem_filter.mp hk₂).2
      have hex_active : ∃ w₂ : Fin (16 ^ k₂), bump k₂ w₂.val z₁ ≠ 0 ∨ bump k₂ w₂.val z₂ ≠ 0 := by
        by_contra hnone
        push Not at hnone
        have hz₁ : treeLevelTerm u k₂ z₁ = 0 :=
          Finset.sum_eq_zero (fun w _ => by simp [(hnone w).1])
        have hz₂ : treeLevelTerm u k₂ z₂ = 0 :=
          Finset.sum_eq_zero (fun w _ => by simp [(hnone w).2])
        exact hne₂ (by simp [hz₁, hz₂])
      have hsym_inf : infNorm3 (z₂ - z₁) = d := infNorm3_neg_symm z₁ z₂
      have hanc_pair : ∃ anc : Fin (16 ^ k₁), bump k₁ anc.val z₁ = 1 ∧ bump k₁ anc.val z₂ = 1 := by
        rcases hex_active with ⟨w₂, hw₂ | hw₂⟩
        · have hmem := bump_ne_zero_ancestor_mem hlt hk₂_close hw₂
          have hanc_lt : w₂.val / 16 ^ (k₂ - k₁) < 16 ^ k₁ := by
            have hpow : 16 ^ k₂ = 16 ^ k₁ * 16 ^ (k₂ - k₁) := by
              rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
            refine (Nat.div_lt_iff_lt_mul (by positivity)).mpr ?_
            rw [← hpow]
            exact w₂.isLt
          exact ⟨⟨w₂.val / 16 ^ (k₂ - k₁), hanc_lt⟩, hmem.1, hmem.2⟩
        · have hk₂_close' : infNorm3 (z₂ - z₁) ≤ (1 / 16 : ℝ) * (1 / 4 : ℝ) ^ k₂ := by
            rw [hsym_inf]; exact hk₂_close
          have hmem := bump_ne_zero_ancestor_mem hlt hk₂_close' hw₂
          have hanc_lt : w₂.val / 16 ^ (k₂ - k₁) < 16 ^ k₁ := by
            have hpow : 16 ^ k₂ = 16 ^ k₁ * 16 ^ (k₂ - k₁) := by
              rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
            refine (Nat.div_lt_iff_lt_mul (by positivity)).mpr ?_
            rw [← hpow]
            exact w₂.isLt
          exact ⟨⟨w₂.val / 16 ^ (k₂ - k₁), hanc_lt⟩, hmem.2, hmem.1⟩
      obtain ⟨anc, ha₁, ha₂⟩ := hanc_pair
      have hterm₁ : treeLevelTerm u k₁ z₁ =
          u ((anc.val : ℝ) / (16 ^ k₁ : ℝ)) - u (((anc.val / 16 : ℕ) : ℝ) / (16 ^ (k₁ - 1) : ℝ)) := by
        simp only [treeLevelTerm]
        rw [Finset.sum_eq_single anc]
        · simp [ha₁]
        · intro b _ hb_ne
          have hval_ne : b.val ≠ anc.val := fun h => hb_ne (Fin.ext h)
          have hb0 : bump k₁ b.val z₁ = 0 :=
            bump_ne_zero_unique hk₁_ge1 anc.isLt b.isLt hval_ne.symm (by rw [ha₁]; exact one_ne_zero)
          simp [hb0]
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ anc))
      have hterm₂ : treeLevelTerm u k₁ z₂ =
          u ((anc.val : ℝ) / (16 ^ k₁ : ℝ)) - u (((anc.val / 16 : ℕ) : ℝ) / (16 ^ (k₁ - 1) : ℝ)) := by
        simp only [treeLevelTerm]
        rw [Finset.sum_eq_single anc]
        · simp [ha₂]
        · intro b _ hb_ne
          have hval_ne : b.val ≠ anc.val := fun h => hb_ne (Fin.ext h)
          have hb0 : bump k₁ b.val z₂ = 0 :=
            bump_ne_zero_unique hk₁_ge1 anc.isLt b.isLt hval_ne.symm (by rw [ha₂]; exact one_ne_zero)
          simp [hb0]
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ anc))
      rw [hterm₁, hterm₂, sub_self]
    by_cases hAne : (A.filter (fun k => treeLevelTerm u k z₁ - treeLevelTerm u k z₂ ≠ 0)).Nonempty
    · let kMax : ℕ := (A.filter (fun k => treeLevelTerm u k z₁ - treeLevelTerm u k z₂ ≠ 0)).max' hAne
      have hkMax_mem : kMax ∈ A := by
        dsimp only [kMax]
        exact (Finset.mem_filter.mp (Finset.max'_mem _ hAne)).1
      have hkMax_ne : treeLevelTerm u kMax z₁ - treeLevelTerm u kMax z₂ ≠ 0 := by
        dsimp only [kMax]
        exact (Finset.mem_filter.mp (Finset.max'_mem _ hAne)).2
      have hsum_single : (∑ k ∈ A, (treeLevelTerm u k z₁ - treeLevelTerm u k z₂)) =
          treeLevelTerm u kMax z₁ - treeLevelTerm u kMax z₂ := by
        rw [Finset.sum_eq_single kMax]
        · intro k hkA hkne
          by_cases hzero : treeLevelTerm u k z₁ - treeLevelTerm u k z₂ = 0
          · exact hzero
          · have hk_filt : k ∈ A.filter (fun m => treeLevelTerm u m z₁ - treeLevelTerm u m z₂ ≠ 0) := by
              simp only [Finset.mem_filter]
              exact ⟨hkA, hzero⟩
            have hle : k ≤ kMax := Finset.le_max' _ k hk_filt
            have hlt : k < kMax := lt_of_le_of_ne hle hkne
            exact hanc_eq k kMax hkA hkMax_mem hlt hkMax_ne
        · intro hnot
          exact False.elim (hnot hkMax_mem)
      rw [hsum_single]
      have hkMax_ge1 : 1 ≤ kMax := (Finset.mem_Icc.mp (Finset.mem_filter.mp hkMax_mem).1).1
      have hkMax_close : d ≤ (1 / 16 : ℝ) * (1 / 4 : ℝ) ^ kMax := (Finset.mem_filter.mp hkMax_mem).2
      exact hlevel_close kMax hkMax_ge1 hkMax_close
    · rw [Finset.not_nonempty_iff_eq_empty] at hAne
      have hzero : (∑ k ∈ A, (treeLevelTerm u k z₁ - treeLevelTerm u k z₂)) = 0 := by
        refine Finset.sum_eq_zero (fun k hkA => ?_)
        by_contra hne
        have : k ∈ A.filter (fun m => treeLevelTerm u m z₁ - treeLevelTerm u m z₂ ≠ 0) := by
          simp only [Finset.mem_filter]
          exact ⟨hkA, hne⟩
        rw [hAne] at this
        simp at this
      rw [hzero, norm_zero]
      positivity
  have hB_bound : ‖∑ k ∈ B, (treeLevelTerm u k z₁ - treeLevelTerm u k z₂)‖ ≤
      (512 / 3 : ℝ) * CJump * d := by
    by_cases hBne : B.Nonempty
    · let kMin : ℕ := B.min' hBne
      have hkMin_mem : kMin ∈ B := Finset.min'_mem B hBne
      have hkMin_far : (1 / 16 : ℝ) * (1 / 4 : ℝ) ^ kMin < d :=
        lt_of_not_ge (Finset.mem_filter.mp hkMin_mem).2
      have hgeom : ∀ M : ℕ, (∑ k ∈ Finset.Icc kMin M, (1 / 4 : ℝ) ^ k) ≤
          (4 / 3 : ℝ) * (1 / 4 : ℝ) ^ kMin := by
        intro M
        by_cases hkM : kMin ≤ M
        · have hsub : ∑ k ∈ Finset.Icc kMin M, ((3 / 4 : ℝ) * (1 / 4 : ℝ) ^ k) =
              (1 / 4 : ℝ) ^ kMin - (1 / 4 : ℝ) ^ (M + 1) := by
            have hterm : ∀ k : ℕ, (3 / 4 : ℝ) * (1 / 4 : ℝ) ^ k =
                (1 / 4 : ℝ) ^ k - (1 / 4 : ℝ) ^ (k + 1) := by
              intro k; rw [pow_succ]; ring
            simp_rw [hterm]
            have hlen : ∃ s : ℕ, M = kMin + s := ⟨M - kMin, by omega⟩
            obtain ⟨s, rfl⟩ := hlen
            clear hkM
            induction s with
            | zero => simp
            | succ s ih =>
              have hIcc : Finset.Icc kMin (kMin + (s + 1)) =
                  insert (kMin + (s + 1)) (Finset.Icc kMin (kMin + s)) := by
                ext x; simp [Finset.mem_Icc]; omega
              have hnot : kMin + (s + 1) ∉ Finset.Icc kMin (kMin + s) := by
                simp [Finset.mem_Icc]
              rw [hIcc, Finset.sum_insert hnot, ih]
              ring
          have hle1 : (3 / 4 : ℝ) * (∑ k ∈ Finset.Icc kMin M, (1 / 4 : ℝ) ^ k) ≤
              (1 / 4 : ℝ) ^ kMin := by
            rw [Finset.mul_sum, hsub]
            have : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ (M + 1) := by positivity
            linarith
          linarith
        · have hEmpty : Finset.Icc kMin M = ∅ := by
            ext x; simp [Finset.mem_Icc]; omega
          rw [hEmpty, Finset.sum_empty]
          positivity
      have hB_sub : B ⊆ Finset.Icc kMin K := by
        intro k hkB
        have hk_leK : k ≤ K := (Finset.mem_Icc.mp (Finset.mem_filter.mp hkB).1).2
        have hk_geMin : kMin ≤ k := Finset.min'_le B k hkB
        exact Finset.mem_Icc.mpr ⟨hk_geMin, hk_leK⟩
      calc
        ‖∑ k ∈ B, (treeLevelTerm u k z₁ - treeLevelTerm u k z₂)‖
            ≤ ∑ k ∈ B, ‖treeLevelTerm u k z₁ - treeLevelTerm u k z₂‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ B, 8 * CJump * (1 / 4 : ℝ) ^ k := by
            refine Finset.sum_le_sum (fun k hkB => ?_)
            exact hlevel_far k (Finset.mem_Icc.mp (Finset.mem_filter.mp hkB).1).1
        _ ≤ ∑ k ∈ Finset.Icc kMin K, 8 * CJump * (1 / 4 : ℝ) ^ k :=
            Finset.sum_le_sum_of_subset_of_nonneg hB_sub (fun k _ _ => by positivity)
        _ = 8 * CJump * (∑ k ∈ Finset.Icc kMin K, (1 / 4 : ℝ) ^ k) := by
            rw [Finset.mul_sum]
        _ ≤ 8 * CJump * ((4 / 3 : ℝ) * (1 / 4 : ℝ) ^ kMin) :=
            mul_le_mul_of_nonneg_left (hgeom K) (by positivity)
        _ ≤ 8 * CJump * ((4 / 3 : ℝ) * (16 * d)) := by
            have h4 : (1 / 4 : ℝ) ^ kMin ≤ 16 * d := by linarith
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 (by norm_num)) (by positivity)
        _ = (512 / 3 : ℝ) * CJump * d := by ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hBne
      rw [hBne, Finset.sum_empty, norm_zero]
      positivity
  calc
    ‖(∑ k ∈ A, (treeLevelTerm u k z₁ - treeLevelTerm u k z₂)) +
        (∑ k ∈ B, (treeLevelTerm u k z₁ - treeLevelTerm u k z₂))‖
        ≤ ‖∑ k ∈ A, (treeLevelTerm u k z₁ - treeLevelTerm u k z₂)‖ +
          ‖∑ k ∈ B, (treeLevelTerm u k z₁ - treeLevelTerm u k z₂)‖ := norm_add_le _ _
    _ ≤ 64 * CJump * d + (512 / 3 : ℝ) * CJump * d := add_le_add hA_bound hB_bound
    _ = (704 / 3 : ℝ) * CJump * d := by ring

/-- Exponential approximation error `C_jump * 4^(-K)` on `[0, 1]` via the explicit
    `((704 / 3) * C_jump)`-Lipschitz `treeDecoder` in `[0, 1]^3` (`L-FA4-007`). -/
theorem treeDecoder_approx_error {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (u : ℝ → H) {CJump : ℝ} (hC : 0 ≤ CJump)
    (hHolder : ∀ μ ν : ℝ, μ ∈ Set.Icc (0 : ℝ) 1 → ν ∈ Set.Icc (0 : ℝ) 1 →
      ‖u μ - u ν‖ ≤ CJump * Real.sqrt |μ - ν|)
    (K : ℕ) {μ : ℝ} (hμ : μ ∈ Set.Icc (0 : ℝ) 1) :
    ∃ z : Fin 3 → ℝ, (∀ i : Fin 3, 0 ≤ z i ∧ z i ≤ 1) ∧
      ‖u μ - treeDecoder u K z‖ ≤ CJump * (1 / 4 : ℝ) ^ K := by
  have h16_pos : 0 < 16 ^ K := by positivity
  have h16_real_pos : (0 : ℝ) < (16 ^ K : ℝ) := by positivity
  let w : ℕ := min (16 ^ K - 1) (Nat.floor (μ * (16 ^ K : ℝ)))
  have hw_lt : w < 16 ^ K := lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt h16_pos Nat.one_pos)
  refine ⟨treeGridCode K w, fun i => treeGridCode_in_unit_cube K w i, ?_⟩
  rw [treeDecoder_exact_on_grid u K hw_lt]
  have hw_mem : ((w : ℝ) / (16 ^ K : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    have hw_le : (w : ℝ) ≤ (16 ^ K : ℝ) := by exact_mod_cast le_of_lt hw_lt
    exact (div_le_one h16_real_pos).mpr hw_le
  have hH := hHolder μ ((w : ℝ) / (16 ^ K : ℝ)) hμ hw_mem
  have hdiff_le : |μ - (w : ℝ) / (16 ^ K : ℝ)| ≤ 1 / (16 ^ K : ℝ) := by
    have hmul_nonneg : 0 ≤ μ * (16 ^ K : ℝ) := mul_nonneg hμ.1 (le_of_lt h16_real_pos)
    have hmul_le : μ * (16 ^ K : ℝ) ≤ (16 ^ K : ℝ) := by
      have := mul_le_mul_of_nonneg_right hμ.2 (le_of_lt h16_real_pos)
      simpa using this
    by_cases hlt : Nat.floor (μ * (16 ^ K : ℝ)) ≤ 16 ^ K - 1
    · have hw_eq : w = Nat.floor (μ * (16 ^ K : ℝ)) := min_eq_right hlt
      rw [hw_eq]
      have hfl_lo : ((Nat.floor (μ * (16 ^ K : ℝ)) : ℕ) : ℝ) ≤ μ * (16 ^ K : ℝ) :=
        Nat.floor_le hmul_nonneg
      have hfl_hi : μ * (16 ^ K : ℝ) < ((Nat.floor (μ * (16 ^ K : ℝ)) : ℕ) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hdiv_abs : |μ * (16 ^ K : ℝ) - ((Nat.floor (μ * (16 ^ K : ℝ)) : ℕ) : ℝ)| ≤ 1 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      have hrew : μ - ((Nat.floor (μ * (16 ^ K : ℝ)) : ℕ) : ℝ) / (16 ^ K : ℝ) =
          (μ * (16 ^ K : ℝ) - ((Nat.floor (μ * (16 ^ K : ℝ)) : ℕ) : ℝ)) / (16 ^ K : ℝ) := by
        field_simp
      rw [hrew, abs_div, abs_of_pos h16_real_pos]
      exact div_le_div_of_nonneg_right hdiv_abs (le_of_lt h16_real_pos)
    · have hge : 16 ^ K ≤ Nat.floor (μ * (16 ^ K : ℝ)) := by omega
      have hw_eq : w = 16 ^ K - 1 := min_eq_left (by omega)
      have hfl_le : ((Nat.floor (μ * (16 ^ K : ℝ)) : ℕ) : ℝ) ≤ μ * (16 ^ K : ℝ) :=
        Nat.floor_le hmul_nonneg
      have hge_real : (16 ^ K : ℝ) ≤ ((Nat.floor (μ * (16 ^ K : ℝ)) : ℕ) : ℝ) := by
        exact_mod_cast hge
      have hμ_eq_one : μ = 1 := by
        have hmul_eq : μ * (16 ^ K : ℝ) = (16 ^ K : ℝ) := le_antisymm hmul_le (le_trans hge_real hfl_le)
        exact (mul_eq_right₀ (ne_of_gt h16_real_pos)).mp hmul_eq
      rw [hw_eq, hμ_eq_one]
      have hcast_sub : ((16 ^ K - 1 : ℕ) : ℝ) = (16 ^ K : ℝ) - 1 := by
        rw [Nat.cast_sub (Nat.succ_le_of_lt h16_pos)]
        push_cast
        rfl
      rw [hcast_sub]
      have hrew : 1 - ((16 ^ K : ℝ) - 1) / (16 ^ K : ℝ) = 1 / (16 ^ K : ℝ) := by
        field_simp
        ring
      rw [hrew, abs_of_nonneg (by positivity)]
  have hsqrt_le : Real.sqrt |μ - (w : ℝ) / (16 ^ K : ℝ)| ≤ (1 / 4 : ℝ) ^ K := by
    have h1 := Real.sqrt_le_sqrt hdiff_le
    have h16_eq : (16 ^ K : ℝ) = (4 : ℝ) ^ (2 * K) := by
      have hnat : 16 ^ K = 4 ^ (2 * K) := by
        have : (16 : ℕ) = 4 ^ 2 := by norm_num
        rw [this, ← pow_mul]
      exact_mod_cast hnat
    have hsq_eq : 1 / (16 ^ K : ℝ) = ((1 / 4 : ℝ) ^ K) ^ 2 := by
      rw [h16_eq, one_div_pow, div_pow, one_pow, ← pow_mul, mul_comm K 2]
    rw [hsq_eq, Real.sqrt_sq (by positivity)] at h1
    exact h1
  exact le_trans hH (mul_le_mul_of_nonneg_left hsqrt_le hC)

end FaMathlib.FA4
