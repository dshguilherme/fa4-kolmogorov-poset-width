import FaMathlib.FA4.ChartLifting
import FaMathlib.FA4.NonlinearWidth
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace FaMathlib.FA4

open scoped RealInnerProductSpace BigOperators

/-!
# Quantized Poset-Routed Approximation (`FA-4` Wave-3)

Resolves the `L-FA4-010` / `L-FA4-011` quantization frontier by proving:
1. **Smooth-chart poset-routed `B`-bit quantization (`L-FA4-010`):**
   using `r = Nat.clog 2 K` finite router bits and `b = (B - r) / p` bits per chart
   coordinate across `p` local chart coordinates, a `K`-chart poset-routed encoder-decoder
   achieves pure exponential error `C_eff * exp (-(gamma * log 2 / p) * B)` across
   topology-changing gap closures, with total codebook cardinality `≤ 2^B`.
2. **Linear-subspace poset chart quantization (`L-FA4-012`):**
   coupling `PosetChartLiftedManifold` (`L-FA4-004`) with `b`-bit scalar quantization of
   `m` orthonormal chart coordinates (`r + m * b ≤ B`) yields
   `L.C * exp (-L.beta * m^L.alpha) + R * sqrt m / 2^b`, and balancing `m` vs `b` gives
   explicit non-asymptotic stretched-exponential decay `O(exp (-c_eff * (B - r)^(alpha/(alpha+1))))`
   (`O(exp (-c_eff * sqrt (B - r)))` for `alpha = 1`).
3. **Matching `2^B`-codebook lower bound & unrouted quantization floor (`L-FA4-013`):**
   any `B`-bit encoder-decoder on a `p`-parameter `gamma`-Hölder separated family obeys
   `(cSep / 2^(1 + gamma)) * exp (-(gamma * log 2 / p) * B) ≤ eps` (matching the
   poset-routed exponent `(gamma * log 2) / p`), while faithful `deltaQ`-quantization
   of an unrouted global `(LE, LD)`-Lipschitz encoder-decoder across a `1/2`-Hölder jump
   still suffers the `O(1)` floor `cJump^2 / (8 * LD * LE) - LD * deltaQ`.
-/

/-- Finite router-bit count `⌈log₂ K⌉` required to index `K` poset charts. -/
def routerBits (K : ℕ) : ℕ := Nat.clog 2 K

theorem le_two_pow_routerBits (K : ℕ) : K ≤ 2 ^ routerBits K :=
  Nat.le_pow_clog (by decide : 1 < 2) K

/-- Total codebook cardinality `K * (2^b)^p` with `b = (B - routerBits K) / p` fits inside `2^B`. -/
theorem router_plus_payload_codebook_le (K p B : ℕ) (hB : routerBits K ≤ B) :
    K * (2 ^ ((B - routerBits K) / p)) ^ p ≤ 2 ^ B := by
  have hK : K ≤ 2 ^ routerBits K := le_two_pow_routerBits K
  have hdiv : ((B - routerBits K) / p) * p ≤ B - routerBits K :=
    Nat.div_mul_le_self (B - routerBits K) p
  have hsum : routerBits K + ((B - routerBits K) / p) * p ≤ B := by omega
  calc
    K * (2 ^ ((B - routerBits K) / p)) ^ p
        ≤ 2 ^ routerBits K * 2 ^ (((B - routerBits K) / p) * p) := by
          rw [← Nat.pow_mul]
          exact Nat.mul_le_mul_right _ hK
    _ = 2 ^ (routerBits K + ((B - routerBits K) / p) * p) := by rw [← Nat.pow_add]
    _ ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) hsum

/-- Quantized `b`-bit bin index for a scalar coordinate in `[-R, R]`. -/
noncomputable def quantizeBin (R : ℝ) (b : ℕ) (x : ℝ) : Fin (2 ^ b) :=
  if _hR : R ≤ 0 then
    ⟨0, pow_pos (by decide) b⟩
  else
    let u : ℝ := (x + R) / (2 * R) * ((2 ^ b : ℕ) : ℝ)
    ⟨min (2 ^ b - 1) (Nat.floor u),
      lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt (pow_pos (by decide) b) Nat.one_pos)⟩

/-- Midpoint reconstruction of a `b`-bit bin index in `[-R, R]`. -/
noncomputable def dequantizeBin (R : ℝ) (b : ℕ) (q : Fin (2 ^ b)) : ℝ :=
  if _hR : R ≤ 0 then
    0
  else
    -R + ((q.val : ℝ) + 1 / 2) * (2 * R / ((2 ^ b : ℕ) : ℝ))

/-- Scalar `b`-bit uniform midpoint quantizer on `[-R, R]`. -/
noncomputable def quantizeScalar (R : ℝ) (b : ℕ) (x : ℝ) : ℝ :=
  dequantizeBin R b (quantizeBin R b x)

theorem quantizeScalar_error {R : ℝ} (hR : 0 ≤ R) (b : ℕ) {x : ℝ} (hx : |x| ≤ R) :
    |x - quantizeScalar R b x| ≤ R / ((2 ^ b : ℕ) : ℝ) := by
  by_cases hR0 : R ≤ 0
  · have hReq0 : R = 0 := le_antisymm hR0 hR
    have hx0 : x = 0 := abs_nonpos_iff.mp (by simpa [hReq0] using hx)
    rw [hReq0]
    simp [quantizeScalar, dequantizeBin, hR0, hx0]
  · have hR_pos : 0 < R := lt_of_not_ge hR0
    have hpow_pos : 0 < (2 ^ b : ℕ) := pow_pos (by decide) b
    let N : ℝ := ((2 ^ b : ℕ) : ℝ)
    have hN_pos : 0 < N := Nat.cast_pos.mpr hpow_pos
    have hN_ne : N ≠ 0 := ne_of_gt hN_pos
    have h2R_pos : 0 < 2 * R := by linarith
    let u : ℝ := (x + R) / (2 * R) * N
    let k : ℕ := min (2 ^ b - 1) (Nat.floor u)
    have hx_bounds : -R ≤ x ∧ x ≤ R := abs_le.mp hx
    have hu_nonneg : 0 ≤ u := by
      dsimp [u]
      exact mul_nonneg (div_nonneg (by linarith) (le_of_lt h2R_pos)) (le_of_lt hN_pos)
    have hu_le_N : u ≤ N := by
      dsimp [u]
      have hdiv_le : (x + R) / (2 * R) ≤ 1 := (div_le_one h2R_pos).mpr (by linarith)
      simpa using mul_le_mul_of_nonneg_right hdiv_le (le_of_lt hN_pos)
    have hk_le_u : (k : ℝ) ≤ u := by
      have hk_le_fl : k ≤ Nat.floor u := min_le_right _ _
      exact le_trans (Nat.cast_le.mpr hk_le_fl) (Nat.floor_le hu_nonneg)
    have hu_le_k1 : u ≤ (k : ℝ) + 1 := by
      by_cases hfl : Nat.floor u < 2 ^ b - 1
      · have hk_eq : k = Nat.floor u := min_eq_right (le_of_lt hfl)
        rw [hk_eq]
        exact le_of_lt (Nat.lt_floor_add_one u)
      · have hk_eq : k = 2 ^ b - 1 := min_eq_left (not_lt.mp hfl)
        have hcast : ((2 ^ b - 1 : ℕ) : ℝ) + 1 = N := by
          have h1 : 1 ≤ 2 ^ b := hpow_pos
          rw [Nat.cast_sub h1]
          simp [N]
        rw [hk_eq, hcast]
        exact hu_le_N
    have hmid : |u - ((k : ℝ) + 1 / 2)| ≤ 1 / 2 := by
      rw [abs_le]
      constructor <;> linarith
    have hdiff_eq :
        x - quantizeScalar R b x = (u - ((k : ℝ) + 1 / 2)) * (2 * R / N) := by
      have hq_val : (quantizeBin R b x).val = k := by
        simp [quantizeBin, hR0, k, u, N]
      simp only [quantizeScalar, dequantizeBin, hR0, ↓reduceDIte, hq_val]
      dsimp [u, N]
      have hR_ne : R ≠ 0 := ne_of_gt hR_pos
      field_simp
      ring
    have hscale_nonneg : 0 ≤ 2 * R / N := div_nonneg (le_of_lt h2R_pos) (le_of_lt hN_pos)
    rw [hdiff_eq, abs_mul, abs_of_nonneg hscale_nonneg]
    calc
      |u - ((k : ℝ) + 1 / 2)| * (2 * R / N)
          ≤ (1 / 2) * (2 * R / N) := mul_le_mul_of_nonneg_right hmid hscale_nonneg
      _ = R / N := by ring

/-- Coordinate-wise `b`-bit codebook encoding in `EuclideanSpace ℝ (Fin p)`. -/
noncomputable def quantizeVecBins (R : ℝ) (b : ℕ) {p : ℕ} (z : EuclideanSpace ℝ (Fin p)) :
    Fin p → Fin (2 ^ b) :=
  fun i => quantizeBin R b (z i)

/-- Coordinate-wise `b`-bit codebook decoding in `EuclideanSpace ℝ (Fin p)`. -/
noncomputable def dequantizeVec (R : ℝ) (b : ℕ) {p : ℕ} (q : Fin p → Fin (2 ^ b)) :
    EuclideanSpace ℝ (Fin p) :=
  (WithLp.equiv 2 (Fin p → ℝ)).symm (fun i => dequantizeBin R b (q i))

/-- Coordinate-wise `b`-bit uniform midpoint quantizer on `[-R, R]^p`. -/
noncomputable def quantizeVec (R : ℝ) (b : ℕ) {p : ℕ} (z : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin p) :=
  dequantizeVec R b (quantizeVecBins R b z)

theorem quantizeVec_error {R : ℝ} (hR : 0 ≤ R) (b : ℕ) {p : ℕ}
    (z : EuclideanSpace ℝ (Fin p)) (hz : ∀ i : Fin p, |z i| ≤ R) :
    ‖z - quantizeVec R b z‖ ≤ R * Real.sqrt p / ((2 ^ b : ℕ) : ℝ) := by
  have hpow_pos : (0 : ℝ) < ((2 ^ b : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos (by decide) b)
  have hstep_nonneg : 0 ≤ R / ((2 ^ b : ℕ) : ℝ) := div_nonneg hR (le_of_lt hpow_pos)
  have hsq_coord : ∀ i : Fin p,
      ‖z i - (quantizeVec R b z) i‖ ^ 2 ≤ (R / ((2 ^ b : ℕ) : ℝ)) ^ 2 := by
    intro i
    have hcoord : (quantizeVec R b z) i = quantizeScalar R b (z i) := rfl
    rw [hcoord, Real.norm_eq_abs, sq_abs]
    have herr := quantizeScalar_error hR b (hz i)
    have h1 : |z i - quantizeScalar R b (z i)| ^ 2 ≤ (R / ((2 ^ b : ℕ) : ℝ)) ^ 2 := by
      nlinarith [abs_nonneg (z i - quantizeScalar R b (z i))]
    simpa [sq_abs] using h1
  have hnorm_sq : ‖z - quantizeVec R b z‖ ^ 2 ≤ (R * Real.sqrt p / ((2 ^ b : ℕ) : ℝ)) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc
      ∑ i : Fin p, ‖z i - (quantizeVec R b z) i‖ ^ 2
          ≤ ∑ _i : Fin p, (R / ((2 ^ b : ℕ) : ℝ)) ^ 2 :=
            Finset.sum_le_sum (fun i _ => hsq_coord i)
      _ = (p : ℝ) * (R / ((2 ^ b : ℕ) : ℝ)) ^ 2 := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      _ = (R * Real.sqrt p / ((2 ^ b : ℕ) : ℝ)) ^ 2 := by
            have hp_sq : (Real.sqrt p) ^ 2 = (p : ℝ) := Real.sq_sqrt (Nat.cast_nonneg p)
            calc
              (p : ℝ) * (R / ((2 ^ b : ℕ) : ℝ)) ^ 2
                  = (Real.sqrt p) ^ 2 * (R / ((2 ^ b : ℕ) : ℝ)) ^ 2 := by rw [hp_sq]
              _ = (R * Real.sqrt p / ((2 ^ b : ℕ) : ℝ)) ^ 2 := by ring
  have hrhs_nonneg : 0 ≤ R * Real.sqrt p / ((2 ^ b : ℕ) : ℝ) := by positivity
  have hnorm_nonneg : 0 ≤ ‖z - quantizeVec R b z‖ := norm_nonneg _
  nlinarith

/-- Exponential bit-budget conversion: `2^(-((B - r) / p)) ≤ 2 * exp((r / p) * log 2) * exp(-(log 2 / p) * B)`. -/
theorem inv_two_pow_div_le {p r B : ℕ} (hp : 1 ≤ p) (hrB : r ≤ B) :
    (1 : ℝ) / ((2 ^ ((B - r) / p) : ℕ) : ℝ) ≤
      2 * Real.exp (((r : ℝ) / (p : ℝ)) * Real.log 2) *
        Real.exp (-(Real.log 2 / (p : ℝ)) * (B : ℝ)) := by
  let b : ℕ := (B - r) / p
  have hp_pos : 0 < p := lt_of_lt_of_le Nat.zero_lt_one hp
  have hp_real_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdiv_mod : p * b + (B - r) % p = B - r := Nat.div_add_mod (B - r) p
  have hrem_lt : (B - r) % p < p := Nat.mod_lt (B - r) hp_pos
  have hnat_le : B - r ≤ p * (b + 1) := by nlinarith
  have hreal_le : (B : ℝ) - (r : ℝ) ≤ (p : ℝ) * ((b : ℝ) + 1) := by
    have h1 : ((B - r : ℕ) : ℝ) ≤ ((p * (b + 1) : ℕ) : ℝ) := Nat.cast_le.mpr hnat_le
    rw [Nat.cast_sub hrB] at h1
    push_cast at h1
    exact h1
  have hdiv_le : (B : ℝ) / (p : ℝ) - (r : ℝ) / (p : ℝ) ≤ (b : ℝ) + 1 := by
    have h2 := div_le_div_of_nonneg_right hreal_le (le_of_lt hp_real_pos)
    have hne : (p : ℝ) ≠ 0 := ne_of_gt hp_real_pos
    calc
      (B : ℝ) / (p : ℝ) - (r : ℝ) / (p : ℝ)
          = ((B : ℝ) - (r : ℝ)) / (p : ℝ) := by ring
      _ ≤ (p : ℝ) * ((b : ℝ) + 1) / (p : ℝ) := h2
      _ = (b : ℝ) + 1 := by field_simp
  have hexp_arg :
      -(b : ℝ) * Real.log 2 ≤
        Real.log 2 + ((r : ℝ) / (p : ℝ)) * Real.log 2 + -(Real.log 2 / (p : ℝ)) * (B : ℝ) := by
    have hneg : -(b : ℝ) ≤ 1 + (r : ℝ) / (p : ℝ) - (B : ℝ) / (p : ℝ) := by linarith
    have hmul := mul_le_mul_of_nonneg_right hneg (le_of_lt hlog2_pos)
    have hrew : (1 + (r : ℝ) / (p : ℝ) - (B : ℝ) / (p : ℝ)) * Real.log 2 =
        Real.log 2 + ((r : ℝ) / (p : ℝ)) * Real.log 2 + -(Real.log 2 / (p : ℝ)) * (B : ℝ) := by ring
    linarith
  have hpow_eq : ((2 ^ b : ℕ) : ℝ) = Real.exp ((b : ℝ) * Real.log 2) := by
    have h2 : (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
    calc
      ((2 ^ b : ℕ) : ℝ) = (2 : ℝ) ^ b := by norm_cast
      _ = (Real.exp (Real.log 2)) ^ b := by nth_rw 1 [h2]
      _ = Real.exp ((b : ℝ) * Real.log 2) := by
            rw [← Real.exp_nat_mul]
  rw [hpow_eq, one_div, ← Real.exp_neg]
  calc
    Real.exp (-((b : ℝ) * Real.log 2))
        = Real.exp (-(b : ℝ) * Real.log 2) := by ring_nf
    _ ≤ Real.exp (Real.log 2 + ((r : ℝ) / (p : ℝ)) * Real.log 2 +
          -(Real.log 2 / (p : ℝ)) * (B : ℝ)) := Real.exp_le_exp.mpr hexp_arg
    _ = Real.exp (Real.log 2) * Real.exp (((r : ℝ) / (p : ℝ)) * Real.log 2) *
          Real.exp (-(Real.log 2 / (p : ℝ)) * (B : ℝ)) := by
            rw [Real.exp_add, Real.exp_add]
    _ = 2 * Real.exp (((r : ℝ) / (p : ℝ)) * Real.log 2) *
          Real.exp (-(Real.log 2 / (p : ℝ)) * (B : ℝ)) := by
            rw [Real.exp_log (by norm_num)]

/-- Continuum-bridge structure for a `K`-chart poset-routed quantized manifold in `p`
    local chart coordinates: each chart `c : Fin K` carries a bounded smooth encoder
    `chartEncoder c : Param → [-R, R]^p` and a `gamma`-Hölder chart decoder `chartDecoder c`.
    The solution map `u : Param → H` may jump discontinuously across chart boundaries. -/
structure PosetQuantizedChartSystem (Param : Type*) (H : Type*) [NormedAddCommGroup H]
    (M : Set Param) (K p : ℕ) where
  hK : 1 ≤ K
  hp : 1 ≤ p
  u : Param → H
  chart : Fin K → Set Param
  cover : M ⊆ ⋃ c : Fin K, chart c
  R : ℝ
  hR : 0 ≤ R
  chartEncoder : Fin K → Param → EuclideanSpace ℝ (Fin p)
  encoderBounded : ∀ (c : Fin K) (μ : Param), μ ∈ chart c → ∀ i : Fin p, |chartEncoder c μ i| ≤ R
  chartDecoder : Fin K → EuclideanSpace ℝ (Fin p) → H
  LD : ℝ
  hLD : 0 ≤ LD
  gamma : ℝ
  hgamma : 0 < gamma
  decoderHolder : ∀ (c : Fin K) (z₁ z₂ : EuclideanSpace ℝ (Fin p)),
    ‖chartDecoder c z₁ - chartDecoder c z₂‖ ≤ LD * ‖z₁ - z₂‖ ^ gamma
  exactOnChart : ∀ (c : Fin K) (μ : Param), μ ∈ chart c →
    chartDecoder c (chartEncoder c μ) = u μ

/-- Poset router selecting an active chart `c : Fin K` containing `μ ∈ M`. -/
noncomputable def posetChartRouter {Param H : Type*} [NormedAddCommGroup H]
    {M : Set Param} {K p : ℕ} (S : PosetQuantizedChartSystem Param H M K p)
    (μ : Param) : Fin K := by
  classical
  exact if hμ : μ ∈ M then Classical.choose (Set.mem_iUnion.mp (S.cover hμ))
    else ⟨0, lt_of_lt_of_le Nat.zero_lt_one S.hK⟩

theorem posetChartRouter_mem {Param H : Type*} [NormedAddCommGroup H]
    {M : Set Param} {K p : ℕ} (S : PosetQuantizedChartSystem Param H M K p)
    {μ : Param} (hμ : μ ∈ M) :
    μ ∈ S.chart (posetChartRouter S μ) := by
  classical
  have hspec := Classical.choose_spec (Set.mem_iUnion.mp (S.cover hμ))
  simpa [posetChartRouter, hμ] using hspec

/-- Discrete `B`-bit poset-routed encoder returning chart index `Fin K` plus `p` quantized
    coordinates of `b = (B - routerBits K) / p` bits each. -/
noncomputable def posetQuantizedEncode {Param H : Type*} [NormedAddCommGroup H]
    {M : Set Param} {K p : ℕ} (S : PosetQuantizedChartSystem Param H M K p)
    (B : ℕ) (μ : Param) :
    Fin K × (Fin p → Fin (2 ^ ((B - routerBits K) / p))) :=
  let c := posetChartRouter S μ
  (c, quantizeVecBins S.R ((B - routerBits K) / p) (S.chartEncoder c μ))

/-- Poset-routed decoder mapping `(c, q)` back into `H` via `S.chartDecoder c`. -/
noncomputable def posetQuantizedDecode {Param H : Type*} [NormedAddCommGroup H]
    {M : Set Param} {K p : ℕ} (S : PosetQuantizedChartSystem Param H M K p)
    (B : ℕ) (code : Fin K × (Fin p → Fin (2 ^ ((B - routerBits K) / p)))) : H :=
  S.chartDecoder code.1 (dequantizeVec S.R ((B - routerBits K) / p) code.2)

/-- The poset-routed codebook has cardinality at most `2^B` whenever `routerBits K ≤ B`. -/
theorem poset_quantized_codebook_card (K p B : ℕ) (hB : routerBits K ≤ B) :
    Fintype.card (Fin K × (Fin p → Fin (2 ^ ((B - routerBits K) / p)))) ≤ 2 ^ B := by
  simpa [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] using
    router_plus_payload_codebook_le K p B hB

/-- Constructive `B`-bit poset-routed exponential convergence (`L-FA4-010`):
    using `routerBits K = ⌈log₂ K⌉` discrete router bits and `b = (B - routerBits K) / p`
    payload bits per coordinate on `p`-dimensional `gamma`-Hölder charts, the quantized
    encoder-decoder achieves `O(exp (-(gamma * log 2 / p) * B))` error across
    topology-changing gap closures for all `B ≥ routerBits K`. -/
theorem quantized_poset_smooth_chart_exp_decay {Param H : Type*} [NormedAddCommGroup H]
    {M : Set Param} {K p : ℕ} (S : PosetQuantizedChartSystem Param H M K p)
    {B : ℕ} (hB : routerBits K ≤ B) :
    ∀ μ ∈ M,
      ‖S.u μ - posetQuantizedDecode S B (posetQuantizedEncode S B μ)‖ ≤
        S.LD * (2 * S.R * Real.sqrt p *
          Real.exp (((routerBits K : ℝ) / (p : ℝ)) * Real.log 2)) ^ S.gamma *
          Real.exp (-(S.gamma * Real.log 2 / (p : ℝ)) * (B : ℝ)) := by
  intro μ hμ
  let c := posetChartRouter S μ
  let b : ℕ := (B - routerBits K) / p
  have hmem : μ ∈ S.chart c := posetChartRouter_mem S hμ
  have hdec_eq : posetQuantizedDecode S B (posetQuantizedEncode S B μ) =
      S.chartDecoder c (quantizeVec S.R b (S.chartEncoder c μ)) := rfl
  rw [hdec_eq, ← S.exactOnChart c μ hmem]
  have hhold := S.decoderHolder c (S.chartEncoder c μ) (quantizeVec S.R b (S.chartEncoder c μ))
  have hvec := quantizeVec_error S.hR b (S.chartEncoder c μ) (S.encoderBounded c μ hmem)
  have hpow := inv_two_pow_div_le S.hp hB
  let A : ℝ := 2 * S.R * Real.sqrt p * Real.exp (((routerBits K : ℝ) / (p : ℝ)) * Real.log 2)
  have hA_nonneg : 0 ≤ A := by
    dsimp [A]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) S.hR) (Real.sqrt_nonneg _))
      (le_of_lt (Real.exp_pos _))
  have hE_pos : 0 < Real.exp (-(Real.log 2 / (p : ℝ)) * (B : ℝ)) := Real.exp_pos _
  have hnorm_le :
      ‖S.chartEncoder c μ - quantizeVec S.R b (S.chartEncoder c μ)‖ ≤
        A * Real.exp (-(Real.log 2 / (p : ℝ)) * (B : ℝ)) := by
    have hmul :
        S.R * Real.sqrt p / ((2 ^ b : ℕ) : ℝ) ≤
          (S.R * Real.sqrt p) *
            (2 * Real.exp (((routerBits K : ℝ) / (p : ℝ)) * Real.log 2) *
              Real.exp (-(Real.log 2 / (p : ℝ)) * (B : ℝ))) := by
      have hsr : 0 ≤ S.R * Real.sqrt p := mul_nonneg S.hR (Real.sqrt_nonneg _)
      have h1 := mul_le_mul_of_nonneg_left hpow hsr
      simpa [div_eq_mul_inv, one_div] using h1
    have hrew :
        (S.R * Real.sqrt p) *
            (2 * Real.exp (((routerBits K : ℝ) / (p : ℝ)) * Real.log 2) *
              Real.exp (-(Real.log 2 / (p : ℝ)) * (B : ℝ))) =
          A * Real.exp (-(Real.log 2 / (p : ℝ)) * (B : ℝ)) := by
      dsimp [A]
      ring
    exact le_trans hvec (le_trans hmul (le_of_eq hrew))
  have hrpow_le :
      ‖S.chartEncoder c μ - quantizeVec S.R b (S.chartEncoder c μ)‖ ^ S.gamma ≤
        (A * Real.exp (-(Real.log 2 / (p : ℝ)) * (B : ℝ))) ^ S.gamma :=
    Real.rpow_le_rpow (norm_nonneg _) hnorm_le (le_of_lt S.hgamma)
  have hmul_rpow :
      (A * Real.exp (-(Real.log 2 / (p : ℝ)) * (B : ℝ))) ^ S.gamma =
        A ^ S.gamma * Real.exp (-(S.gamma * Real.log 2 / (p : ℝ)) * (B : ℝ)) := by
    rw [Real.mul_rpow hA_nonneg (le_of_lt hE_pos)]
    have hexp_rpow :
        (Real.exp (-(Real.log 2 / (p : ℝ)) * (B : ℝ))) ^ S.gamma =
          Real.exp (-(S.gamma * Real.log 2 / (p : ℝ)) * (B : ℝ)) := by
      rw [Real.rpow_def_of_pos hE_pos, Real.log_exp]
      congr 1
      ring
    rw [hexp_rpow]
  calc
    ‖S.chartDecoder c (S.chartEncoder c μ) -
        S.chartDecoder c (quantizeVec S.R b (S.chartEncoder c μ))‖
        ≤ S.LD * ‖S.chartEncoder c μ - quantizeVec S.R b (S.chartEncoder c μ)‖ ^ S.gamma := hhold
    _ ≤ S.LD * (A * Real.exp (-(Real.log 2 / (p : ℝ)) * (B : ℝ))) ^ S.gamma :=
          mul_le_mul_of_nonneg_left hrpow_le S.hLD
    _ = S.LD * A ^ S.gamma * Real.exp (-(S.gamma * Real.log 2 / (p : ℝ)) * (B : ℝ)) := by
          rw [hmul_rpow]
          ring

/-- Specialization of `quantized_poset_smooth_chart_exp_decay` to Lipschitz charts (`gamma = 1`),
    giving rate `exp (-(log 2 / p) * B)`. -/
theorem quantized_poset_lipschitz_chart_exp_decay {Param H : Type*} [NormedAddCommGroup H]
    {M : Set Param} {K p : ℕ} (S : PosetQuantizedChartSystem Param H M K p)
    (hgamma1 : S.gamma = 1) {B : ℕ} (hB : routerBits K ≤ B) :
    ∀ μ ∈ M,
      ‖S.u μ - posetQuantizedDecode S B (posetQuantizedEncode S B μ)‖ ≤
        (S.LD * (2 * S.R * Real.sqrt p *
          Real.exp (((routerBits K : ℝ) / (p : ℝ)) * Real.log 2))) *
          Real.exp (-(Real.log 2 / (p : ℝ)) * (B : ℝ)) := by
  intro μ hμ
  have h := quantized_poset_smooth_chart_exp_decay S hB μ hμ
  simpa [hgamma1] using h

/-! ## Linear-Subspace Poset Chart Quantization (`L-FA4-012`) -/

/-- Coupling `PosetChartLiftedManifold` (`L-FA4-004`) with `b`-bit scalar quantization of
    orthonormal chart coordinates (`m` modes per chart, total bits `routerBits K + m * b`):
    every `u ∈ M` admits a chart `c : Fin K`, a subspace `V` with `finrank V ≤ m`, and
    a quantized reconstruction in `V` encoded by `(c, Fin m → Fin (2^b))` with error
    `≤ L.C * exp (-L.beta * m^L.alpha) + R * sqrt m / 2^b`. -/
theorem quantized_linear_chart_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {M : Set H} {K : ℕ}
    (L : PosetChartLiftedManifold H M K) {R : ℝ} (hR : 0 ≤ R)
    (hBall : ∀ u ∈ M, ‖u‖ ≤ R) (m b : ℕ) :
    ∃ (V : Fin K → Submodule ℝ H)
      (frame : Fin K → Fin m → H)
      (qEnc : H → Fin K × (Fin m → Fin (2 ^ b))),
      (∀ c, Module.finrank ℝ (V c) ≤ m) ∧
      (∀ c i, frame c i ∈ V c) ∧
      (∀ u ∈ M,
        let code := qEnc u
        ‖u - ∑ i : Fin m, dequantizeBin R b (code.2 i) • frame code.1 i‖ ≤
          L.C * Real.exp (-L.beta * (m : ℝ) ^ L.alpha) +
            R * Real.sqrt m / ((2 ^ b : ℕ) : ℝ)) := by
  classical
  let chooseSub : ∀ c : Fin K, { V : Submodule ℝ H //
      FiniteDimensional ℝ V ∧
      Module.finrank ℝ V ≤ m ∧
      ∀ u ∈ L.chart c, ∃ v ∈ V, ‖u - v‖ ≤ L.C * Real.exp (-L.beta * (m : ℝ) ^ L.alpha) } :=
    fun c =>
      ⟨Classical.choose (L.stratumApprox c m), Classical.choose_spec (L.stratumApprox c m)⟩
  let V : Fin K → Submodule ℝ H := fun c => (chooseSub c).1
  have hFD : ∀ c : Fin K, FiniteDimensional ℝ (V c) := fun c => (chooseSub c).2.1
  have hdim : ∀ c : Fin K, Module.finrank ℝ (V c) ≤ m := fun c => (chooseSub c).2.2.1
  let d : Fin K → ℕ := fun c => Module.finrank ℝ (V c)
  let onb : ∀ c : Fin K, OrthonormalBasis (Fin (d c)) ℝ (V c) := fun c => by
    haveI := hFD c
    exact stdOrthonormalBasis ℝ (V c)
  let frame : Fin K → Fin m → H := fun c i =>
    if h : i.val < d c then ((onb c ⟨i.val, h⟩ : V c) : H) else 0
  let router : H → Fin K := fun u =>
    if hu : u ∈ M then Classical.choose (Set.mem_iUnion.mp (L.cover hu))
    else ⟨0, lt_of_lt_of_le Nat.zero_lt_one L.hK⟩
  let qEnc : H → Fin K × (Fin m → Fin (2 ^ b)) := fun u =>
    let c := router u
    (c, fun i => quantizeBin R b ⟪u, frame c i⟫)
  refine ⟨V, frame, qEnc, hdim, ?_, ?_⟩
  · intro c i
    dsimp [frame]
    split_ifs with h
    · exact (onb c ⟨i.val, h⟩).2
    · exact (V c).zero_mem
  · intro u hu
    let c := router u
    have hc_mem : u ∈ L.chart c := by
      have hspec := Classical.choose_spec (Set.mem_iUnion.mp (L.cover hu))
      simpa [c, router, hu] using hspec
    obtain ⟨vAny, hvAny_mem, hvAny_err⟩ := (chooseSub c).2.2.2 u hc_mem
    let w : Fin (d c) → H := fun r => ((onb c r : V c) : H)
    have hw_orth : ∀ r s : Fin (d c), ⟪w r, w s⟫ = if r = s then 1 else 0 := by
      intro r s
      have horth := (onb c).orthonormal
      by_cases hrs : r = s
      · subst hrs
        simp only [↓reduceIte]
        have hnorm : ‖w r‖ = 1 := horth.1 r
        rw [real_inner_self_eq_norm_sq, hnorm, one_pow]
      · simp only [hrs, ↓reduceIte]
        exact horth.2 hrs
    let pV : H := ∑ r : Fin (d c), ⟪u, w r⟫ • w r
    have hpV_mem : pV ∈ V c := (V c).sum_mem (fun r _ => (V c).smul_mem _ (onb c r).2)
    have hres_orth_basis : ∀ r : Fin (d c), ⟪u - pV, w r⟫ = 0 := by
      intro r
      rw [inner_sub_left, sum_inner]
      have hsum : (∑ s : Fin (d c), ⟪⟪u, w s⟫ • w s, w r⟫) = ⟪u, w r⟫ := by
        calc
          ∑ s : Fin (d c), ⟪⟪u, w s⟫ • w s, w r⟫
              = ∑ s : Fin (d c), ⟪u, w s⟫ * ⟪w s, w r⟫ := by
                refine Finset.sum_congr rfl (fun s _ => ?_)
                rw [real_inner_smul_left]
          _ = ∑ s : Fin (d c), ⟪u, w s⟫ * (if s = r then (1 : ℝ) else 0) := by
                refine Finset.sum_congr rfl (fun s _ => by rw [hw_orth s r])
          _ = ⟪u, w r⟫ := by simp [Finset.sum_ite_eq']
      rw [hsum, sub_self]
    have hres_orth_V : ∀ v ∈ V c, ⟪u - pV, v⟫ = 0 := by
      intro v hv
      let vV : V c := ⟨v, hv⟩
      have hv_repr : (∑ r : Fin (d c), ⟪onb c r, vV⟫ • w r) = v := by
        have h0 : ∑ r : Fin (d c), ⟪onb c r, vV⟫ • onb c r = vV := (onb c).sum_repr' vV
        have h1 := congrArg (Subtype.val : V c → H) h0
        simpa [w, vV] using h1
      rw [← hv_repr, inner_sum]
      refine Finset.sum_eq_zero (fun r _ => ?_)
      rw [real_inner_smul_right, hres_orth_basis r, mul_zero]
    have hproj_le : ‖u - pV‖ ≤ ‖u - vAny‖ := by
      have hsq : ‖u - vAny‖ ^ 2 = ‖u - pV‖ ^ 2 + ‖pV - vAny‖ ^ 2 := by
        have hdecomp : u - vAny = (u - pV) + (pV - vAny) := by abel
        rw [hdecomp, norm_add_sq_real, hres_orth_V (pV - vAny) ((V c).sub_mem hpV_mem hvAny_mem)]
        ring
      have h1 : ‖u - pV‖ ^ 2 ≤ ‖u - vAny‖ ^ 2 := by
        have := sq_nonneg ‖pV - vAny‖
        linarith
      have hna : 0 ≤ ‖u - pV‖ := norm_nonneg _
      have hnb : 0 ≤ ‖u - vAny‖ := norm_nonneg _
      nlinarith
    have htrunc : ‖u - pV‖ ≤ L.C * Real.exp (-L.beta * (m : ℝ) ^ L.alpha) :=
      le_trans hproj_le hvAny_err
    have hsum_eq :
        (∑ i : Fin m, dequantizeBin R b ((qEnc u).2 i) • frame c i) =
          ∑ r : Fin (d c), quantizeScalar R b ⟪u, w r⟫ • w r := by
      have hsplit_sum :
          (∑ i : Fin m, dequantizeBin R b ((qEnc u).2 i) • frame c i) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < d c),
              dequantizeBin R b ((qEnc u).2 i) • frame c i := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) ?_
        intro i _ hi_not
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi_not
        have hframe0 : frame c i = 0 := by
          dsimp [frame]
          simp [not_lt.mpr hi_not]
        simp [hframe0]
      rw [hsplit_sum]
      refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
      · intro r _
        exact Finset.mem_univ _
      · intro i₁ _ i₂ _ h
        rw [Fin.ext_iff] at h ⊢
        exact h
      · intro r _
        have hr_lt : r.val < m := lt_of_lt_of_le r.2 (hdim c)
        refine ⟨⟨r.val, hr_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩, ?_⟩
        ext
        rfl
      · intro i hi
        have hi_lt : i.val < d c := (Finset.mem_filter.mp hi).2
        have hframe_eq : frame c i = w ⟨i.val, hi_lt⟩ := by
          dsimp [frame, w]
          simp [hi_lt]
        have hcode_eq : dequantizeBin R b ((qEnc u).2 i) =
            quantizeScalar R b ⟪u, w ⟨i.val, hi_lt⟩⟫ := by
          dsimp [qEnc, quantizeScalar]
          rw [hframe_eq]
        rw [hframe_eq, hcode_eq]
    let vQ : H := ∑ i : Fin m, dequantizeBin R b ((qEnc u).2 i) • frame c i
    have hvQ_eq : vQ = ∑ r : Fin (d c), quantizeScalar R b ⟪u, w r⟫ • w r := hsum_eq
    have hcoeff_bd : ∀ r : Fin (d c), |⟪u, w r⟫| ≤ R := by
      intro r
      have hcs := abs_real_inner_le_norm u (w r)
      have hw1 : ‖w r‖ = 1 := (onb c).orthonormal.1 r
      have huR : ‖u‖ ≤ R := hBall u hu
      simpa [hw1] using le_trans hcs (mul_le_mul_of_nonneg_right huR (by norm_num))
    have hq_norm_sq : ‖pV - vQ‖ ^ 2 ≤ (R * Real.sqrt m / ((2 ^ b : ℕ) : ℝ)) ^ 2 := by
      have hdiff_repr : pV - vQ =
          ∑ r : Fin (d c), (⟪u, w r⟫ - quantizeScalar R b ⟪u, w r⟫) • w r := by
        rw [hvQ_eq]
        dsimp [pV]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        rw [sub_smul]
      rw [hdiff_repr, ← real_inner_self_eq_norm_sq]
      simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
      have hparseval :
          (∑ r : Fin (d c), ∑ s : Fin (d c),
              (⟪u, w r⟫ - quantizeScalar R b ⟪u, w r⟫) *
                ((⟪u, w s⟫ - quantizeScalar R b ⟪u, w s⟫) * ⟪w s, w r⟫)) =
            ∑ r : Fin (d c), (⟪u, w r⟫ - quantizeScalar R b ⟪u, w r⟫) ^ 2 := by
        refine Finset.sum_congr rfl (fun r _ => ?_)
        calc
          ∑ s : Fin (d c),
              (⟪u, w r⟫ - quantizeScalar R b ⟪u, w r⟫) *
                ((⟪u, w s⟫ - quantizeScalar R b ⟪u, w s⟫) * ⟪w s, w r⟫)
              = ∑ s : Fin (d c),
                  (⟪u, w r⟫ - quantizeScalar R b ⟪u, w r⟫) *
                    ((⟪u, w s⟫ - quantizeScalar R b ⟪u, w s⟫) * (if s = r then (1 : ℝ) else 0)) := by
                  refine Finset.sum_congr rfl (fun s _ => by rw [hw_orth s r])
          _ = (⟪u, w r⟫ - quantizeScalar R b ⟪u, w r⟫) ^ 2 := by
                simp [sq, Finset.sum_ite_eq']
      rw [hparseval]
      have hpow_pos : (0 : ℝ) < ((2 ^ b : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos (by decide) b)
      have hstep_nonneg : 0 ≤ R / ((2 ^ b : ℕ) : ℝ) := div_nonneg hR (le_of_lt hpow_pos)
      calc
        ∑ r : Fin (d c), (⟪u, w r⟫ - quantizeScalar R b ⟪u, w r⟫) ^ 2
            ≤ ∑ _r : Fin (d c), (R / ((2 ^ b : ℕ) : ℝ)) ^ 2 := by
              refine Finset.sum_le_sum (fun r _ => ?_)
              have herr := quantizeScalar_error hR b (hcoeff_bd r)
              have habs : |⟪u, w r⟫ - quantizeScalar R b ⟪u, w r⟫| ^ 2 ≤
                  (R / ((2 ^ b : ℕ) : ℝ)) ^ 2 := by
                nlinarith [abs_nonneg (⟪u, w r⟫ - quantizeScalar R b ⟪u, w r⟫)]
              simpa [sq_abs] using habs
        _ = ((d c : ℕ) : ℝ) * (R / ((2 ^ b : ℕ) : ℝ)) ^ 2 := by
              rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        _ ≤ (m : ℝ) * (R / ((2 ^ b : ℕ) : ℝ)) ^ 2 := by
              exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hdim c)) (sq_nonneg _)
        _ = (R * Real.sqrt m / ((2 ^ b : ℕ) : ℝ)) ^ 2 := by
              have hm_sq : (Real.sqrt m) ^ 2 = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg m)
              calc
                (m : ℝ) * (R / ((2 ^ b : ℕ) : ℝ)) ^ 2
                    = (Real.sqrt m) ^ 2 * (R / ((2 ^ b : ℕ) : ℝ)) ^ 2 := by rw [hm_sq]
                _ = (R * Real.sqrt m / ((2 ^ b : ℕ) : ℝ)) ^ 2 := by ring
    have hquant : ‖pV - vQ‖ ≤ R * Real.sqrt m / ((2 ^ b : ℕ) : ℝ) := by
      have hrhs_nonneg : 0 ≤ R * Real.sqrt m / ((2 ^ b : ℕ) : ℝ) := by positivity
      have hlhs_nonneg : 0 ≤ ‖pV - vQ‖ := norm_nonneg _
      nlinarith
    have htri : ‖u - vQ‖ ≤ ‖u - pV‖ + ‖pV - vQ‖ := by
      have hdecomp : u - vQ = (u - pV) + (pV - vQ) := by abel
      rw [hdecomp]
      exact norm_add_le _ _
    change ‖u - vQ‖ ≤ _
    exact le_trans htri (add_le_add htrunc hquant)

/-- Stretched-exponential bit-rate convergence for quantized linear-subspace poset lifting
    (`L-FA4-012`): for any `PosetChartLiftedManifold H M K` (`L-FA4-004`) inside the `R`-ball,
    allocating `m = Nat.floor ((B - routerBits K)^(1 / (L.alpha + 1)))` modes and
    `b = (B - routerBits K) / m` bits per mode satisfies `routerBits K + m * b ≤ B` and yields
    non-asymptotic stretched-exponential error `C_eff * exp (-c_eff * (B - routerBits K)^(L.alpha/(L.alpha+1)))`
    for every `B ≥ routerBits K + 1`. -/
theorem quantized_linear_chart_stretched_exp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {M : Set H} {K : ℕ}
    (L : PosetChartLiftedManifold H M K) {R : ℝ} (hR : 0 ≤ R)
    (hBall : ∀ u ∈ M, ‖u‖ ≤ R) :
    ∃ (C_eff c_eff : ℝ), 0 ≤ C_eff ∧ 0 < c_eff ∧
      ∀ B : ℕ, routerBits K + 1 ≤ B →
        ∃ (m b : ℕ),
          routerBits K + m * b ≤ B ∧
          K * (2 ^ b) ^ m ≤ 2 ^ B ∧
          ∃ (V : Fin K → Submodule ℝ H)
            (frame : Fin K → Fin m → H)
            (qEnc : H → Fin K × (Fin m → Fin (2 ^ b))),
            (∀ c, Module.finrank ℝ (V c) ≤ m) ∧
            (∀ c i, frame c i ∈ V c) ∧
            (∀ u ∈ M,
              let code := qEnc u
              ‖u - ∑ i : Fin m, dequantizeBin R b (code.2 i) • frame code.1 i‖ ≤
                C_eff * Real.exp (-c_eff * ((B - routerBits K : ℕ) : ℝ) ^ (L.alpha / (L.alpha + 1)))) := by
  let kPow : ℕ := Nat.ceil (1 / L.alpha) + 1
  have hkPow_pos : 0 < kPow := Nat.succ_pos _
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c1 : ℝ := L.beta / (2 : ℝ) ^ L.alpha
  let c2 : ℝ := Real.log 2 / 2
  let c_eff : ℝ := min c1 c2
  let C_eff : ℝ := L.C + 2 * R * ((2 * (kPow : ℝ)) / Real.log 2) ^ kPow
  have hc1_pos : 0 < c1 := div_pos L.hbeta (Real.rpow_pos_of_pos (by norm_num) L.alpha)
  have hc2_pos : 0 < c2 := div_pos hlog2_pos (by norm_num)
  have hc_eff_pos : 0 < c_eff := lt_min hc1_pos hc2_pos
  have hC_eff_nonneg : 0 ≤ C_eff := by
    dsimp [C_eff]
    have hk_nonneg : 0 ≤ ((2 * (kPow : ℝ)) / Real.log 2) ^ kPow := by positivity
    nlinarith [L.hC]
  refine ⟨C_eff, c_eff, hC_eff_nonneg, hc_eff_pos, ?_⟩
  intro B hB
  let Bpay : ℕ := B - routerBits K
  have hBpay_pos : 1 ≤ Bpay := by omega
  have hBpay_real_ge1 : (1 : ℝ) ≤ (Bpay : ℝ) := by exact_mod_cast hBpay_pos
  have hBpay_real_pos : (0 : ℝ) < (Bpay : ℝ) := by linarith
  have halpha1_pos : 0 < L.alpha + 1 := by linarith [L.halpha]
  have hexp1_pos : 0 < 1 / (L.alpha + 1) := div_pos zero_lt_one halpha1_pos
  have hexp1_le1 : 1 / (L.alpha + 1) ≤ 1 := by
    rw [div_le_one halpha1_pos]
    linarith [L.halpha]
  let t : ℝ := (Bpay : ℝ) ^ (1 / (L.alpha + 1))
  have ht_ge1 : 1 ≤ t := Real.one_le_rpow hBpay_real_ge1 (le_of_lt hexp1_pos)
  have ht_le_Bpay : t ≤ (Bpay : ℝ) := by
    calc
      t = (Bpay : ℝ) ^ (1 / (L.alpha + 1)) := rfl
      _ ≤ (Bpay : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hBpay_real_ge1 hexp1_le1
      _ = (Bpay : ℝ) := Real.rpow_one _
  let m : ℕ := Nat.floor t
  let b : ℕ := Bpay / m
  have hm_ge1 : 1 ≤ m := Nat.floor_pos.mpr ht_ge1
  have hm_pos : 0 < m := hm_ge1
  have hm_real_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hm_le_t : (m : ℝ) ≤ t := Nat.floor_le (by linarith)
  have hm_le_Bpay : m ≤ Bpay := by
    have : (m : ℝ) ≤ (Bpay : ℝ) := le_trans hm_le_t ht_le_Bpay
    exact Nat.cast_le.mp this
  have hbits_le : routerBits K + m * b ≤ B := by
    have hmul : m * b ≤ Bpay := Nat.mul_div_le Bpay m
    omega
  have hcard_le : K * (2 ^ b) ^ m ≤ 2 ^ B := by
    have hK : K ≤ 2 ^ routerBits K := le_two_pow_routerBits K
    calc
      K * (2 ^ b) ^ m ≤ 2 ^ routerBits K * 2 ^ (b * m) := by
        rw [← Nat.pow_mul]
        exact Nat.mul_le_mul_right _ hK
      _ = 2 ^ (routerBits K + m * b) := by
        rw [← Nat.pow_add, mul_comm b m]
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) hbits_le
  refine ⟨m, b, hbits_le, hcard_le, ?_⟩
  obtain ⟨V, frame, qEnc, hdim, hframe, hbound⟩ := quantized_linear_chart_bound L hR hBall m b
  refine ⟨V, frame, qEnc, hdim, hframe, ?_⟩
  intro u hu
  have hu_err := hbound u hu
  let Z : ℝ := (Bpay : ℝ) ^ (L.alpha / (L.alpha + 1))
  have hZ_ge1 : 1 ≤ Z := by
    have hpow_nonneg : 0 ≤ L.alpha / (L.alpha + 1) := div_nonneg (le_of_lt L.halpha) (le_of_lt halpha1_pos)
    exact Real.one_le_rpow hBpay_real_ge1 hpow_nonneg
  have hZ_pos : 0 < Z := by linarith
  have ht_le_2m : t ≤ 2 * (m : ℝ) := by
    have hlt : t < (m : ℝ) + 1 := Nat.lt_floor_add_one t
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge1
    linarith
  have hm_ge_half_t : t / 2 ≤ (m : ℝ) := by linarith
  have hm_alpha : (t / 2) ^ L.alpha ≤ (m : ℝ) ^ L.alpha :=
    Real.rpow_le_rpow (by linarith) hm_ge_half_t (le_of_lt L.halpha)
  have ht_alpha : t ^ L.alpha = Z := by
    dsimp [t, Z]
    rw [← Real.rpow_mul (le_of_lt hBpay_real_pos)]
    congr 1
    ring
  have hdiv_alpha : (t / 2) ^ L.alpha = Z / (2 : ℝ) ^ L.alpha := by
    rw [Real.div_rpow (by linarith) (by norm_num) L.alpha, ht_alpha]
  have htrunc_le : L.C * Real.exp (-L.beta * (m : ℝ) ^ L.alpha) ≤ L.C * Real.exp (-c_eff * Z) := by
    have harg1 : -L.beta * (m : ℝ) ^ L.alpha ≤ -c1 * Z := by
      have h1 : Z / (2 : ℝ) ^ L.alpha ≤ (m : ℝ) ^ L.alpha := by
        simpa [hdiv_alpha] using hm_alpha
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt L.hbeta)
      have hrew : L.beta * (Z / (2 : ℝ) ^ L.alpha) = c1 * Z := by
        dsimp [c1]
        ring
      linarith
    have harg2 : -c1 * Z ≤ -c_eff * Z := by
      have hc : c_eff ≤ c1 := min_le_left _ _
      nlinarith
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (le_trans harg1 harg2)) L.hC
  have hBpay_lt : Bpay ≤ m * (b + 1) := by
    have hmod : Bpay % m < m := Nat.mod_lt Bpay hm_pos
    have hdiv : m * b + Bpay % m = Bpay := Nat.div_add_mod Bpay m
    nlinarith
  have hZ_le_b1 : Z ≤ (b : ℝ) + 1 := by
    have hB_le : (Bpay : ℝ) ≤ (m : ℝ) * ((b : ℝ) + 1) := by exact_mod_cast hBpay_lt
    have hdiv_m : (Bpay : ℝ) / (m : ℝ) ≤ (b : ℝ) + 1 := (div_le_iff₀ hm_real_pos).mpr (by linarith)
    have hB_div_t : Z = (Bpay : ℝ) / t := by
      have hpow_sub : (Bpay : ℝ) ^ (1 - 1 / (L.alpha + 1)) = (Bpay : ℝ) ^ (1 : ℝ) / (Bpay : ℝ) ^ (1 / (L.alpha + 1)) :=
        Real.rpow_sub hBpay_real_pos 1 (1 / (L.alpha + 1))
      have hexp_eq : 1 - 1 / (L.alpha + 1) = L.alpha / (L.alpha + 1) := by
        have hne : L.alpha + 1 ≠ 0 := ne_of_gt halpha1_pos
        field_simp
        ring
      dsimp [Z, t]
      rw [← hexp_eq, hpow_sub, Real.rpow_one]
    have ht_div_le : (Bpay : ℝ) / t ≤ (Bpay : ℝ) / (m : ℝ) :=
      div_le_div_of_nonneg_left (le_of_lt hBpay_real_pos) hm_real_pos hm_le_t
    linarith
  have hinv_pow_le : (1 : ℝ) / ((2 ^ b : ℕ) : ℝ) ≤ 2 * Real.exp (-Real.log 2 * Z) := by
    have hpow_eq : ((2 ^ b : ℕ) : ℝ) = Real.exp ((b : ℝ) * Real.log 2) := by
      have h2 : (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      calc
        ((2 ^ b : ℕ) : ℝ) = (2 : ℝ) ^ b := by norm_cast
        _ = (Real.exp (Real.log 2)) ^ b := by nth_rw 1 [h2]
        _ = Real.exp ((b : ℝ) * Real.log 2) := by
              rw [← Real.exp_nat_mul]
    rw [hpow_eq, one_div, ← Real.exp_neg]
    have harg : -((b : ℝ) * Real.log 2) ≤ Real.log 2 + (-Real.log 2 * Z) := by
      have h1 : -(b : ℝ) ≤ 1 - Z := by linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hlog2_pos)
      linarith
    calc
      Real.exp (-((b : ℝ) * Real.log 2))
          ≤ Real.exp (Real.log 2 + (-Real.log 2 * Z)) := Real.exp_le_exp.mpr harg
      _ = Real.exp (Real.log 2) * Real.exp (-Real.log 2 * Z) := Real.exp_add _ _
      _ = 2 * Real.exp (-Real.log 2 * Z) := by rw [Real.exp_log (by norm_num)]
  have hsqrt_le_Zk : Real.sqrt m ≤ Z ^ kPow := by
    have hsqrt_le_m : Real.sqrt m ≤ (m : ℝ) := by
      have hm_sq : (Real.sqrt m) ^ 2 = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg m)
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge1
      have h0 : 0 ≤ Real.sqrt m := Real.sqrt_nonneg _
      nlinarith
    have ht_eq_Zrpow : t = Z ^ (1 / L.alpha) := by
      dsimp [t, Z]
      rw [← Real.rpow_mul (le_of_lt hBpay_real_pos)]
      congr 1
      have hne : L.alpha ≠ 0 := ne_of_gt L.halpha
      field_simp
    have hk_ge : 1 / L.alpha ≤ (kPow : ℝ) := by
      have hc := Nat.le_ceil (1 / L.alpha)
      have : (Nat.ceil (1 / L.alpha) : ℝ) ≤ (kPow : ℝ) := by
        dsimp [kPow]
        exact_mod_cast Nat.le_succ _
      linarith
    have hZrpow_le : Z ^ (1 / L.alpha) ≤ Z ^ (kPow : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hZ_ge1 hk_ge
    calc
      Real.sqrt m ≤ (m : ℝ) := hsqrt_le_m
      _ ≤ t := hm_le_t
      _ = Z ^ (1 / L.alpha) := ht_eq_Zrpow
      _ ≤ Z ^ (kPow : ℝ) := hZrpow_le
      _ = Z ^ kPow := Real.rpow_natCast Z kPow
  have hZk_exp :
      Z ^ kPow ≤ ((2 * (kPow : ℝ)) / Real.log 2) ^ kPow * Real.exp ((Real.log 2 / 2) * Z) := by
    let a : ℝ := Real.log 2 / (2 * (kPow : ℝ))
    have hk_real_pos : (0 : ℝ) < (kPow : ℝ) := Nat.cast_pos.mpr hkPow_pos
    have ha_pos : 0 < a := div_pos hlog2_pos (by linarith)
    have hlin : a * Z ≤ Real.exp (a * Z) := by
      have := Real.add_one_le_exp (a * Z)
      linarith
    have hZ_le_exp : Z ≤ ((2 * (kPow : ℝ)) / Real.log 2) * Real.exp (a * Z) := by
      have hinv : a⁻¹ = (2 * (kPow : ℝ)) / Real.log 2 := by
        dsimp [a]
        field_simp
      calc
        Z = a⁻¹ * (a * Z) := by
            have ha_ne : a ≠ 0 := ne_of_gt ha_pos
            field_simp
        _ ≤ a⁻¹ * Real.exp (a * Z) := mul_le_mul_of_nonneg_left hlin (le_of_lt (inv_pos.mpr ha_pos))
        _ = ((2 * (kPow : ℝ)) / Real.log 2) * Real.exp (a * Z) := by rw [hinv]
    have hpow := pow_le_pow_left₀ (le_of_lt hZ_pos) hZ_le_exp kPow
    have hexp_pow : (Real.exp (a * Z)) ^ kPow = Real.exp ((Real.log 2 / 2) * Z) := by
      rw [← Real.exp_nat_mul]
      congr 1
      dsimp [a]
      have hk_ne : (kPow : ℝ) ≠ 0 := ne_of_gt hk_real_pos
      field_simp
    simpa [mul_pow, hexp_pow] using hpow
  have hquant_le :
      R * Real.sqrt m / ((2 ^ b : ℕ) : ℝ) ≤
        (2 * R * ((2 * (kPow : ℝ)) / Real.log 2) ^ kPow) * Real.exp (-c_eff * Z) := by
    have hprod1 :
        R * Real.sqrt m / ((2 ^ b : ℕ) : ℝ) ≤
          R * Real.sqrt m * (2 * Real.exp (-Real.log 2 * Z)) := by
      have h1 := mul_le_mul_of_nonneg_left hinv_pow_le (mul_nonneg hR (Real.sqrt_nonneg (m : ℝ)))
      simpa [div_eq_mul_inv, one_div] using h1
    have hprod2 :
        R * Real.sqrt m * (2 * Real.exp (-Real.log 2 * Z)) ≤
          R * (((2 * (kPow : ℝ)) / Real.log 2) ^ kPow * Real.exp ((Real.log 2 / 2) * Z)) *
            (2 * Real.exp (-Real.log 2 * Z)) := by
      have hsqrt_exp := le_trans hsqrt_le_Zk hZk_exp
      have hfac_nonneg : 0 ≤ 2 * Real.exp (-Real.log 2 * Z) := by positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_exp hR) hfac_nonneg
    have hrew :
        R * (((2 * (kPow : ℝ)) / Real.log 2) ^ kPow * Real.exp ((Real.log 2 / 2) * Z)) *
            (2 * Real.exp (-Real.log 2 * Z)) =
          (2 * R * ((2 * (kPow : ℝ)) / Real.log 2) ^ kPow) * Real.exp (-c2 * Z) := by
      have hexp_comb : Real.exp ((Real.log 2 / 2) * Z) * Real.exp (-Real.log 2 * Z) =
          Real.exp (-c2 * Z) := by
        rw [← Real.exp_add]
        congr 1
        dsimp [c2]
        ring
      calc
        R * (((2 * (kPow : ℝ)) / Real.log 2) ^ kPow * Real.exp ((Real.log 2 / 2) * Z)) *
            (2 * Real.exp (-Real.log 2 * Z))
            = (2 * R * ((2 * (kPow : ℝ)) / Real.log 2) ^ kPow) *
                (Real.exp ((Real.log 2 / 2) * Z) * Real.exp (-Real.log 2 * Z)) := by ring
        _ = (2 * R * ((2 * (kPow : ℝ)) / Real.log 2) ^ kPow) * Real.exp (-c2 * Z) := by
            rw [hexp_comb]
    have hceff_le :
        (2 * R * ((2 * (kPow : ℝ)) / Real.log 2) ^ kPow) * Real.exp (-c2 * Z) ≤
          (2 * R * ((2 * (kPow : ℝ)) / Real.log 2) ^ kPow) * Real.exp (-c_eff * Z) := by
      have hc : c_eff ≤ c2 := min_le_right _ _
      have hcoef : 0 ≤ 2 * R * ((2 * (kPow : ℝ)) / Real.log 2) ^ kPow := by positivity
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hcoef
    exact le_trans hprod1 (le_trans hprod2 (le_trans (le_of_eq hrew) hceff_le))
  have hsum_final :
      L.C * Real.exp (-L.beta * (m : ℝ) ^ L.alpha) + R * Real.sqrt m / ((2 ^ b : ℕ) : ℝ) ≤
        C_eff * Real.exp (-c_eff * Z) := by
    have := add_le_add htrunc_le hquant_le
    simpa [C_eff, add_mul] using this
  exact le_trans hu_err hsum_final

/-! ## Matching `2^B`-Codebook Lower Bound & Unrouted Quantization Floor (`L-FA4-013`) -/

/-- Matching information-theoretic `2^B`-codebook pigeonhole lower bound (`L-FA4-013` part 1):
    for any `p ≥ 1`, any `B : ℕ`, and any `B`-bit encoder-decoder pair `(enc, dec)` approximating
    a `p`-parameter `gamma`-Hölder separated family `u : (Fin p → ℝ) → H` within `eps` on `[0, 1]^p`,
    the worst-case error obeys `(cSep / 2^(1 + gamma)) * exp (-(gamma * log 2 / p) * B) ≤ eps`,
    matching the poset-routed upper-bound exponent `(gamma * log 2) / p`. -/
theorem quantized_codebook_pigeonhole_lower_bound {H : Type*} [NormedAddCommGroup H]
    {p B : ℕ} (hp : 1 ≤ p)
    (u : (Fin p → ℝ) → H)
    (enc : (Fin p → ℝ) → Fin (2 ^ B))
    (dec : Fin (2 ^ B) → H)
    {cSep gamma eps : ℝ} (hcSep : 0 < cSep) (hgamma : 0 < gamma)
    (hSep : ∀ μ₁ μ₂ : (Fin p → ℝ),
      (∀ i : Fin p, μ₁ i ∈ Set.Icc (0 : ℝ) 1) →
      (∀ i : Fin p, μ₂ i ∈ Set.Icc (0 : ℝ) 1) →
      ∀ i0 : Fin p, μ₁ i0 ≠ μ₂ i0 →
      cSep * |μ₁ i0 - μ₂ i0| ^ gamma ≤ ‖u μ₁ - u μ₂‖)
    (hApprox : ∀ μ : (Fin p → ℝ),
      (∀ i : Fin p, μ i ∈ Set.Icc (0 : ℝ) 1) →
      ‖u μ - dec (enc μ)‖ ≤ eps) :
    (cSep / (2 : ℝ) ^ (1 + gamma)) * Real.exp (-(gamma * Real.log 2 / (p : ℝ)) * (B : ℝ)) ≤ eps := by
  classical
  have hp_pos : 0 < p := lt_of_lt_of_le Nat.zero_lt_one hp
  have hp_real_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let q : ℕ := B / p + 1
  let m : ℕ := 2 ^ q
  have hm_pos : 0 < m := pow_pos (by decide) q
  have hm_real_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hB_lt_pq : B < p * q := by
    have hdiv : p * (B / p) + B % p = B := Nat.div_add_mod B p
    have hrem : B % p < p := Nat.mod_lt B hp_pos
    dsimp [q]
    nlinarith
  have hcard_lt : Fintype.card (Fin (2 ^ B)) < Fintype.card (Fin p → Fin m) := by
    simp only [Fintype.card_fin, Fintype.card_fun]
    calc
      2 ^ B < 2 ^ (p * q) := Nat.pow_lt_pow_right (by decide) hB_lt_pq
      _ = (2 ^ q) ^ p := by rw [← Nat.pow_mul, mul_comm q p]
      _ = m ^ p := rfl
  let grid : (Fin p → Fin m) → (Fin p → ℝ) := fun g i => ((g i).val : ℝ) / (m : ℝ)
  have hgrid_mem : ∀ (g : Fin p → Fin m) (i : Fin p), grid g i ∈ Set.Icc (0 : ℝ) 1 := by
    intro g i
    have hlt : ((g i).val : ℝ) < (m : ℝ) := Nat.cast_lt.mpr (g i).2
    refine ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt hm_real_pos), ?_⟩
    exact (div_le_one hm_real_pos).mpr (le_of_lt hlt)
  obtain ⟨g₁, g₂, hne, hcode_eq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun g => enc (grid g)) hcard_lt
  have hex_coord : ∃ i0 : Fin p, g₁ i0 ≠ g₂ i0 := Function.ne_iff.mp hne
  rcases hex_coord with ⟨i0, hi0⟩
  have hval_ne : (g₁ i0).val ≠ (g₂ i0).val := fun h => hi0 (Fin.ext h)
  have hdiff_ge1 : (1 : ℝ) ≤ |((g₁ i0).val : ℝ) - ((g₂ i0).val : ℝ)| := by
    have hcases : (g₁ i0).val + 1 ≤ (g₂ i0).val ∨ (g₂ i0).val + 1 ≤ (g₁ i0).val := by omega
    rcases hcases with h | h
    · have hreal : ((g₁ i0).val : ℝ) + 1 ≤ ((g₂ i0).val : ℝ) := by exact_mod_cast h
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have hreal : ((g₂ i0).val : ℝ) + 1 ≤ ((g₁ i0).val : ℝ) := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]
      linarith
  have hgrid_diff : (1 : ℝ) / (m : ℝ) ≤ |grid g₁ i0 - grid g₂ i0| := by
    have heq : |grid g₁ i0 - grid g₂ i0| =
        |((g₁ i0).val : ℝ) - ((g₂ i0).val : ℝ)| / (m : ℝ) := by
      dsimp [grid]
      rw [← sub_div, abs_div, abs_of_pos hm_real_pos]
    rw [heq]
    exact div_le_div_of_nonneg_right hdiff_ge1 (le_of_lt hm_real_pos)
  have hgrid_ne : grid g₁ i0 ≠ grid g₂ i0 := by
    intro heq
    have hpos : (0 : ℝ) < (1 : ℝ) / (m : ℝ) := div_pos zero_lt_one hm_real_pos
    have : (1 : ℝ) / (m : ℝ) ≤ 0 := by
      simpa [heq] using hgrid_diff
    linarith
  have hsep_pair := hSep (grid g₁) (grid g₂) (hgrid_mem g₁) (hgrid_mem g₂) i0 hgrid_ne
  have htri : ‖u (grid g₁) - u (grid g₂)‖ ≤ 2 * eps := by
    have h1 := hApprox (grid g₁) (hgrid_mem g₁)
    have h2 := hApprox (grid g₂) (hgrid_mem g₂)
    have h2' : ‖dec (enc (grid g₂)) - u (grid g₂)‖ ≤ eps := by
      rw [norm_sub_rev]
      exact h2
    have hdecomp : u (grid g₁) - u (grid g₂) =
        (u (grid g₁) - dec (enc (grid g₁))) + (dec (enc (grid g₂)) - u (grid g₂)) := by
      rw [hcode_eq]
      abel
    calc
      ‖u (grid g₁) - u (grid g₂)‖
          ≤ ‖u (grid g₁) - dec (enc (grid g₁))‖ + ‖dec (enc (grid g₂)) - u (grid g₂)‖ := by
            rw [hdecomp]
            exact norm_add_le _ _
      _ ≤ eps + eps := add_le_add h1 h2'
      _ = 2 * eps := by ring
  have hm_upper : (m : ℝ) ≤ 2 * Real.exp ((Real.log 2 / (p : ℝ)) * (B : ℝ)) := by
    have hq_le : (q : ℝ) ≤ (B : ℝ) / (p : ℝ) + 1 := by
      have h1 : (B / p : ℕ) * p ≤ B := Nat.div_mul_le_self B p
      have h2 : ((B / p : ℕ) : ℝ) * (p : ℝ) ≤ (B : ℝ) := by exact_mod_cast h1
      have h3 : ((B / p : ℕ) : ℝ) ≤ (B : ℝ) / (p : ℝ) := (le_div_iff₀ hp_real_pos).mpr h2
      dsimp [q]
      push_cast
      linarith
    have hm_exp : (m : ℝ) = Real.exp ((q : ℝ) * Real.log 2) := by
      have h2 : (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      calc
        (m : ℝ) = (2 : ℝ) ^ q := by
          dsimp [m]
          norm_cast
        _ = (Real.exp (Real.log 2)) ^ q := by nth_rw 1 [h2]
        _ = Real.exp ((q : ℝ) * Real.log 2) := by
              rw [← Real.exp_nat_mul]
    rw [hm_exp]
    have harg : (q : ℝ) * Real.log 2 ≤ Real.log 2 + (Real.log 2 / (p : ℝ)) * (B : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hq_le (le_of_lt hlog2_pos)
      have hrew : ((B : ℝ) / (p : ℝ) + 1) * Real.log 2 =
          Real.log 2 + (Real.log 2 / (p : ℝ)) * (B : ℝ) := by ring
      linarith
    calc
      Real.exp ((q : ℝ) * Real.log 2)
          ≤ Real.exp (Real.log 2 + (Real.log 2 / (p : ℝ)) * (B : ℝ)) := Real.exp_le_exp.mpr harg
      _ = Real.exp (Real.log 2) * Real.exp ((Real.log 2 / (p : ℝ)) * (B : ℝ)) := Real.exp_add _ _
      _ = 2 * Real.exp ((Real.log 2 / (p : ℝ)) * (B : ℝ)) := by rw [Real.exp_log (by norm_num)]
  have hinv_m :
      (1 / 2 : ℝ) * Real.exp (-(Real.log 2 / (p : ℝ)) * (B : ℝ)) ≤ (1 : ℝ) / (m : ℝ) := by
    have hexp_pos : 0 < Real.exp ((Real.log 2 / (p : ℝ)) * (B : ℝ)) := Real.exp_pos _
    have hrecip :
        (1 : ℝ) / (2 * Real.exp ((Real.log 2 / (p : ℝ)) * (B : ℝ))) ≤ (1 : ℝ) / (m : ℝ) :=
      one_div_le_one_div_of_le hm_real_pos hm_upper
    have hrew :
        (1 : ℝ) / (2 * Real.exp ((Real.log 2 / (p : ℝ)) * (B : ℝ))) =
          (1 / 2 : ℝ) * Real.exp (-(Real.log 2 / (p : ℝ)) * (B : ℝ)) := by
      rw [one_div, mul_inv, ← Real.exp_neg, ← one_div (2 : ℝ)]
      have hexp_arg : -(Real.log 2 / (p : ℝ) * (B : ℝ)) = -(Real.log 2 / (p : ℝ)) * (B : ℝ) := by ring
      rw [hexp_arg]
    linarith
  have hrpow_lower :
      ((1 / 2 : ℝ) * Real.exp (-(Real.log 2 / (p : ℝ)) * (B : ℝ))) ^ gamma ≤
        |grid g₁ i0 - grid g₂ i0| ^ gamma := by
    have h1 := le_trans hinv_m hgrid_diff
    exact Real.rpow_le_rpow (by positivity) h1 (le_of_lt hgamma)
  have hrpow_rew :
      ((1 / 2 : ℝ) * Real.exp (-(Real.log 2 / (p : ℝ)) * (B : ℝ))) ^ gamma =
        (2 : ℝ) ^ (-gamma) * Real.exp (-(gamma * Real.log 2 / (p : ℝ)) * (B : ℝ)) := by
    have hE_pos : 0 < Real.exp (-(Real.log 2 / (p : ℝ)) * (B : ℝ)) := Real.exp_pos _
    rw [Real.mul_rpow (by norm_num) (le_of_lt hE_pos)]
    have hhalf : (1 / 2 : ℝ) ^ gamma = (2 : ℝ) ^ (-gamma) := by
      rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
    have hexp :
        (Real.exp (-(Real.log 2 / (p : ℝ)) * (B : ℝ))) ^ gamma =
          Real.exp (-(gamma * Real.log 2 / (p : ℝ)) * (B : ℝ)) := by
      rw [Real.rpow_def_of_pos hE_pos, Real.log_exp]
      congr 1
      ring
    rw [hhalf, hexp]
  have h2eps :
      cSep * ((2 : ℝ) ^ (-gamma) * Real.exp (-(gamma * Real.log 2 / (p : ℝ)) * (B : ℝ))) ≤ 2 * eps := by
    calc
      cSep * ((2 : ℝ) ^ (-gamma) * Real.exp (-(gamma * Real.log 2 / (p : ℝ)) * (B : ℝ)))
          = cSep * ((1 / 2 : ℝ) * Real.exp (-(Real.log 2 / (p : ℝ)) * (B : ℝ))) ^ gamma := by
            rw [hrpow_rew]
      _ ≤ cSep * |grid g₁ i0 - grid g₂ i0| ^ gamma :=
            mul_le_mul_of_nonneg_left hrpow_lower (le_of_lt hcSep)
      _ ≤ ‖u (grid g₁) - u (grid g₂)‖ := hsep_pair
      _ ≤ 2 * eps := htri
  have hdiv2 :
      (cSep / (2 : ℝ) ^ (1 + gamma)) * Real.exp (-(gamma * Real.log 2 / (p : ℝ)) * (B : ℝ)) =
        (cSep * ((2 : ℝ) ^ (-gamma) * Real.exp (-(gamma * Real.log 2 / (p : ℝ)) * (B : ℝ)))) / 2 := by
    have h2pow : (2 : ℝ) ^ (1 + gamma) = 2 * (2 : ℝ) ^ gamma := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one]
    have hneg : (2 : ℝ) ^ (-gamma) = ((2 : ℝ) ^ gamma)⁻¹ := Real.rpow_neg (by norm_num) gamma
    rw [h2pow, hneg]
    ring
  rw [hdiv2]
  linarith

/-- Unrouted quantized stability floor (`L-FA4-013` part 2):
    applying any faithful `deltaQ`-quantizer (`‖Q z - z‖ ≤ deltaQ`) to a global unrouted
    `(LE, LD)`-Lipschitz encoder-decoder pair `P` on a `1/2`-Hölder jump family still
    enforces the `O(1)` floor `cJump^2 / (8 * LD * LE) - LD * deltaQ ≤ epsQ` whenever
    `cJump ≤ 2 * LD * LE`. Discrete poset router bits are therefore necessary to break
    the `O(1)` quantization floor. -/
theorem quantized_stable_unrouted_jump_floor {H : Type*} [NormedAddCommGroup H] {n : ℕ}
    (P : StableEncoderDecoderPair H n) (u : ℝ → H)
    (Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {cJump deltaQ epsQ : ℝ} (hcJump : 0 < cJump) (_hdeltaQ : 0 ≤ deltaQ)
    (hQ : ∀ z : EuclideanSpace ℝ (Fin n), ‖Q z - z‖ ≤ deltaQ)
    (hJump : ∀ μ ν : ℝ, μ ∈ Set.Icc (0 : ℝ) 1 → ν ∈ Set.Icc (0 : ℝ) 1 →
      cJump * Real.sqrt |μ - ν| ≤ ‖u μ - u ν‖)
    (hApproxQ : ∀ μ : ℝ, μ ∈ Set.Icc (0 : ℝ) 1 →
      ‖u μ - P.decoder (Q (P.encoder μ))‖ ≤ epsQ) :
    (cJump ≤ 2 * P.LD * P.LE → cJump ^ 2 ≤ 8 * P.LD * P.LE * (epsQ + P.LD * deltaQ)) ∧
    (2 * P.LD * P.LE < cJump → cJump ≤ 2 * (epsQ + P.LD * deltaQ) + P.LD * P.LE) := by
  have hApprox : ∀ μ : ℝ, μ ∈ Set.Icc (0 : ℝ) 1 →
      ‖u μ - P.decoder (P.encoder μ)‖ ≤ epsQ + P.LD * deltaQ := by
    intro μ hμ
    have htri : ‖u μ - P.decoder (P.encoder μ)‖ ≤
        ‖u μ - P.decoder (Q (P.encoder μ))‖ +
          ‖P.decoder (Q (P.encoder μ)) - P.decoder (P.encoder μ)‖ := by
      have hdecomp : u μ - P.decoder (P.encoder μ) =
          (u μ - P.decoder (Q (P.encoder μ))) +
            (P.decoder (Q (P.encoder μ)) - P.decoder (P.encoder μ)) := by abel
      rw [hdecomp]
      exact norm_add_le _ _
    have hdec : ‖P.decoder (Q (P.encoder μ)) - P.decoder (P.encoder μ)‖ ≤ P.LD * deltaQ :=
      le_trans (P.decLip (Q (P.encoder μ)) (P.encoder μ))
        (mul_le_mul_of_nonneg_left (hQ (P.encoder μ)) P.hLD)
    exact le_trans htri (add_le_add (hApproxQ μ hμ) hdec)
  exact stable_encoder_decoder_jump_floor P u hcJump hJump hApprox

end FaMathlib.FA4
