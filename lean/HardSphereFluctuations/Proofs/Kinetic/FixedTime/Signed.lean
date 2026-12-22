-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Setting

@[expose] public section

/-!
# Integrals against signed measures and the speed cutoff

`signedIntegral` is bounded by the integral against the total variation. If scaled signed measures converge against
bounded continuous functions and have a uniform velocity moment, then they are small on a sequence of functions with
polynomial velocity growth that tends to zero at each point (`eventually_abs_signedIntegral_le`).
-/

namespace HardSphereFluctuations.Proofs.Kinetic.FixedTimeAux

open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open MeasureTheory Set Filter

/-! ### Signed integrals -/

section Signed

variable {α : Type*} [MeasurableSpace α]

lemma posPart_le_totalVariation (c : SignedMeasure α) :
    c.toJordanDecomposition.posPart ≤ c.totalVariation := Measure.le_add_right le_rfl

lemma negPart_le_totalVariation (c : SignedMeasure α) :
    c.toJordanDecomposition.negPart ≤ c.totalVariation := Measure.le_add_left le_rfl

lemma enorm_signedIntegral_le (c : SignedMeasure α) (g : α → ℝ) :
    ‖signedIntegral c g‖ₑ ≤ ∫⁻ a, ‖g a‖ₑ ∂c.totalVariation := by
  unfold signedIntegral SignedMeasure.totalVariation
  rw [lintegral_add_measure]
  exact enorm_sub_le.trans
    (add_le_add (enorm_integral_le_lintegral_enorm _) (enorm_integral_le_lintegral_enorm _))

lemma signedIntegral_add {c : SignedMeasure α} {g h : α → ℝ} (hg : Integrable g c.totalVariation)
    (hh : Integrable h c.totalVariation) :
    signedIntegral c (fun a => g a + h a) = signedIntegral c g + signedIntegral c h := by
  unfold signedIntegral
  rw [integral_add (hg.mono_measure (posPart_le_totalVariation c)) (hh.mono_measure (posPart_le_totalVariation c)),
    integral_add (hg.mono_measure (negPart_le_totalVariation c)) (hh.mono_measure (negPart_le_totalVariation c))]
  ring

/-- Dominated convergence for a uniformly bounded sequence. -/
lemma tendsto_signedIntegral_zero (c : SignedMeasure α) {F : ℕ → α → ℝ} (hF : ∀ n, Measurable (F n)) {M : ℝ}
    (hM : ∀ n a, |F n a| ≤ M) (h0 : ∀ a, Tendsto (fun n => F n a) atTop (𝓝 0)) :
    Tendsto (fun n => signedIntegral c (F n)) atTop (𝓝 0) := by
  have key : ∀ m : Measure α, IsFiniteMeasure m → Tendsto (fun n => ∫ a, F n a ∂m) atTop (𝓝 0) := by
    intro m _
    have h := tendsto_integral_of_dominated_convergence (μ := m) (F := F) (f := fun _ => (0 : ℝ)) (fun _ => M)
      (fun n => (hF n).aestronglyMeasurable) (integrable_const M)
      (fun n => Eventually.of_forall fun a => by simpa using hM n a) (Eventually.of_forall h0)
    simpa using h
  have h := (key c.toJordanDecomposition.posPart inferInstance).sub
    (key c.toJordanDecomposition.negPart inferInstance)
  simpa [signedIntegral] using h

end Signed

/-! ### Euclidean speed -/

lemma norm3_nonneg (v : Vec3) : 0 ≤ norm3 v := Real.sqrt_nonneg _

lemma norm3_sq (v : Vec3) : norm3 v ^ 2 = normSq3 v := Real.sq_sqrt (normSq3_nonneg' v)

lemma continuous_norm3 : Continuous norm3 := Real.continuous_sqrt.comp continuous_normSq3

lemma norm3_zero : norm3 0 = 0 := by simp [norm3, normSq3, dot3]

/-! ### The cutoff in the speed -/

/-- A continuous function of the speed with values in `[0, 1]`, equal to `1` for `|v| ≤ R` and to `0` for
`|v| ≥ 2 R`. -/
noncomputable def speedCut (R : ℝ) (v : Vec3) : ℝ := max 0 (min 1 (2 - norm3 v / R))

lemma continuous_speedCut (R : ℝ) : Continuous (speedCut R) :=
  continuous_const.max (continuous_const.min (continuous_const.sub (continuous_norm3.div_const R)))

lemma speedCut_nonneg (R : ℝ) (v : Vec3) : 0 ≤ speedCut R v := le_max_left _ _

lemma speedCut_le_one (R : ℝ) (v : Vec3) : speedCut R v ≤ 1 := max_le zero_le_one (min_le_left _ _)

lemma speedCut_eq_one {R : ℝ} (hR : 0 < R) {v : Vec3} (hv : norm3 v ≤ R) : speedCut R v = 1 := by
  have h : norm3 v / R ≤ 1 := (div_le_one hR).2 hv
  unfold speedCut
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

lemma speedCut_eq_zero {R : ℝ} (hR : 0 < R) {v : Vec3} (hv : 2 * R ≤ norm3 v) : speedCut R v = 0 := by
  have h : 2 ≤ norm3 v / R := (le_div_iff₀ hR).2 hv
  unfold speedCut
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

lemma speedCut_mul_le {R : ℝ} (hR : 0 < R) (d : ℕ) (v : Vec3) :
    speedCut R v * (1 + norm3 v) ^ d ≤ (1 + 2 * R) ^ d := by
  have h0 := norm3_nonneg v
  rcases le_total (2 * R) (norm3 v) with h | h
  · rw [speedCut_eq_zero hR h, zero_mul]; positivity
  · calc speedCut R v * (1 + norm3 v) ^ d ≤ 1 * (1 + norm3 v) ^ d := by
          gcongr; exact speedCut_le_one R v
      _ ≤ (1 + 2 * R) ^ d := by rw [one_mul]; gcongr

/-! ### Weights and cutoffs of a tuple of phase points -/

/-- The records of `r` particles at one time. -/
abbrev Tuple (r : ℕ) := Fin r → Fin 1 → Phase

/-- The weight `∏_i (1 + |v_i|)^d`. -/
noncomputable def tupleWeight {r : ℕ} (d : ℕ) (q : Tuple r) : ℝ := ∏ i, (1 + norm3 (q i 0).2) ^ d

/-- The cutoff `∏_i χ_R(v_i)`. -/
noncomputable def tupleCut {r : ℕ} (R : ℝ) (q : Tuple r) : ℝ := ∏ i, speedCut R (q i 0).2

variable {r : ℕ}

lemma continuous_tupleWeight (d : ℕ) : Continuous (tupleWeight (r := r) d) := by
  unfold tupleWeight
  refine continuous_finsetProd _ fun i _ => ?_
  exact (continuous_const.add (continuous_norm3.comp
    (continuous_snd.comp ((continuous_apply 0).comp (continuous_apply i))))).pow d

lemma continuous_tupleCut (R : ℝ) : Continuous (tupleCut (r := r) R) := by
  unfold tupleCut
  refine continuous_finsetProd _ fun i _ => ?_
  exact (continuous_speedCut R).comp (continuous_snd.comp ((continuous_apply 0).comp (continuous_apply i)))

lemma one_le_tupleWeight (d : ℕ) (q : Tuple r) : 1 ≤ tupleWeight d q := by
  unfold tupleWeight
  refine Finset.prod_induction _ (fun x => (1 : ℝ) ≤ x) (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb)
    le_rfl fun i _ => one_le_pow₀ ?_
  linarith [norm3_nonneg (q i 0).2]

lemma tupleWeight_nonneg (d : ℕ) (q : Tuple r) : 0 ≤ tupleWeight d q :=
  zero_le_one.trans (one_le_tupleWeight d q)

lemma tupleWeight_succ (d : ℕ) (q : Tuple r) : tupleWeight (d + 1) q = tupleWeight d q * tupleWeight 1 q := by
  unfold tupleWeight
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [pow_succ, pow_one]

lemma le_tupleWeight_one (q : Tuple r) (i : Fin r) : 1 + norm3 (q i 0).2 ≤ tupleWeight 1 q := by
  classical
  unfold tupleWeight
  have hone : ∀ j, (1 : ℝ) ≤ (1 + norm3 (q j 0).2) ^ 1 := fun j => by
    rw [pow_one]; linarith [norm3_nonneg (q j 0).2]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), pow_one]
  refine le_mul_of_one_le_right (by linarith [norm3_nonneg (q i 0).2]) ?_
  exact Finset.prod_induction _ (fun x => (1 : ℝ) ≤ x) (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb)
    le_rfl fun j _ => hone j

lemma tupleCut_nonneg (R : ℝ) (q : Tuple r) : 0 ≤ tupleCut R q :=
  Finset.prod_nonneg fun _ _ => speedCut_nonneg R _

lemma tupleCut_le_one (R : ℝ) (q : Tuple r) : tupleCut R q ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => speedCut_nonneg R _) fun _ _ => speedCut_le_one R _

lemma one_sub_tupleCut_le {R : ℝ} (hR : 0 < R) (q : Tuple r) : 1 - tupleCut R q ≤ R⁻¹ * tupleWeight 1 q := by
  by_cases h : ∀ i, norm3 (q i 0).2 ≤ R
  · have : tupleCut R q = 1 := Finset.prod_eq_one fun i _ => speedCut_eq_one hR (h i)
    rw [this, sub_self]
    exact mul_nonneg (inv_nonneg.2 hR.le) (tupleWeight_nonneg 1 q)
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have h1 : R ≤ tupleWeight 1 q := by linarith [le_tupleWeight_one q i]
    calc 1 - tupleCut R q ≤ 1 := by linarith [tupleCut_nonneg R q]
      _ = R⁻¹ * R := (inv_mul_cancel₀ hR.ne').symm
      _ ≤ R⁻¹ * tupleWeight 1 q := by gcongr

lemma tupleCut_mul_weight_le {R : ℝ} (hR : 0 < R) (d : ℕ) (q : Tuple r) :
    tupleCut R q * tupleWeight d q ≤ ((1 + 2 * R) ^ d) ^ r := by
  unfold tupleCut tupleWeight
  rw [← Finset.prod_mul_distrib]
  calc ∏ i, speedCut R (q i 0).2 * (1 + norm3 (q i 0).2) ^ d ≤ ∏ _i : Fin r, (1 + 2 * R) ^ d := by
        refine Finset.prod_le_prod₀ (fun i _ => ?_) fun i _ => speedCut_mul_le hR d _
        exact mul_nonneg (speedCut_nonneg R _) (pow_nonneg (by linarith [norm3_nonneg (q i 0).2]) d)
    _ = ((1 + 2 * R) ^ d) ^ r := by simp

/-! ### The limit for functions of polynomial growth -/

/-- The function with the cutoff, as a bounded continuous function. -/
noncomputable def cutTest {R : ℝ} (hR : 0 < R) {d : ℕ} {K : ℝ} (hK : 0 ≤ K) (F : Tuple r → ℝ) (hF : Continuous F)
    (hb : ∀ q, |F q| ≤ K * tupleWeight d q) : Tuple r →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun q => tupleCut R q * F q) ((continuous_tupleCut R).mul hF)
    (K * ((1 + 2 * R) ^ d) ^ r) fun q => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (tupleCut_nonneg R q)]
      calc tupleCut R q * |F q| ≤ tupleCut R q * (K * tupleWeight d q) :=
            mul_le_mul_of_nonneg_left (hb q) (tupleCut_nonneg R q)
        _ = K * (tupleCut R q * tupleWeight d q) := by ring
        _ ≤ K * ((1 + 2 * R) ^ d) ^ r := mul_le_mul_of_nonneg_left (tupleCut_mul_weight_le hR d q) hK

lemma cutTest_apply {R : ℝ} (hR : 0 < R) {d : ℕ} {K : ℝ} (hK : 0 ≤ K) (F : Tuple r → ℝ) (hF : Continuous F)
    (hb : ∀ q, |F q| ≤ K * tupleWeight d q) (q : Tuple r) : cutTest hR hK F hF hb q = tupleCut R q * F q := rfl

/-- The part of the integral that the cutoff removes. -/
lemma abs_signedIntegral_sub_cut_le {R : ℝ} (hR : 0 < R) {d : ℕ} {K : ℝ} (hK : 0 ≤ K) {F : Tuple r → ℝ}
    (hF : Continuous F) (hb : ∀ q, |F q| ≤ K * tupleWeight d q) {c : SignedMeasure (Tuple r)} {a C : ℝ}
    (ha : 0 < a) (hC : 0 ≤ C)
    (hW : ENNReal.ofReal a * ∫⁻ q, ENNReal.ofReal (tupleWeight (d + 1) q) ∂c.totalVariation ≤ ENNReal.ofReal C) :
    |a * signedIntegral c F - a * signedIntegral c (cutTest hR hK F hF hb)| ≤ K * R⁻¹ * C := by
  set G : Tuple r → ℝ := fun q => (1 - tupleCut R q) * F q with hG
  have hGc : Continuous G := (continuous_const.sub (continuous_tupleCut R)).mul hF
  have hGb : ∀ q, ‖G q‖ₑ ≤ ENNReal.ofReal (K * R⁻¹) * ENNReal.ofReal (tupleWeight (d + 1) q) := by
    intro q
    rw [← ENNReal.ofReal_mul (by positivity), Real.enorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : 0 ≤ 1 - tupleCut R q := by linarith [tupleCut_le_one R q]
    rw [hG, abs_mul, abs_of_nonneg h1, tupleWeight_succ]
    calc (1 - tupleCut R q) * |F q| ≤ (R⁻¹ * tupleWeight 1 q) * (K * tupleWeight d q) :=
          mul_le_mul (one_sub_tupleCut_le hR q) (hb q) (abs_nonneg _)
            (mul_nonneg (inv_nonneg.2 hR.le) (tupleWeight_nonneg 1 q))
      _ = K * R⁻¹ * (tupleWeight d q * tupleWeight 1 q) := by ring
  have hint : ∫⁻ q, ‖G q‖ₑ ∂c.totalVariation ≤
      ENNReal.ofReal (K * R⁻¹) * ∫⁻ q, ENNReal.ofReal (tupleWeight (d + 1) q) ∂c.totalVariation := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono hGb
  have hfin : ∫⁻ q, ENNReal.ofReal (tupleWeight (d + 1) q) ∂c.totalVariation < ∞ := by
    refine lt_top_iff_ne_top.2 fun htop => ?_
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 ha).ne'] at hW
    exact ENNReal.ofReal_ne_top (top_le_iff.1 hW)
  have hGi : Integrable G c.totalVariation :=
    ⟨hGc.aestronglyMeasurable, hint.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)⟩
  have hcut : Integrable (cutTest hR hK F hF hb) c.totalVariation :=
    BoundedContinuousFunction.integrable _ _
  have hsum : signedIntegral c F = signedIntegral c (cutTest hR hK F hF hb) + signedIntegral c G := by
    rw [← signedIntegral_add hcut hGi]
    congr 1
    funext q
    change F q = tupleCut R q * F q + (1 - tupleCut R q) * F q
    ring
  have hfinal : ENNReal.ofReal |a * signedIntegral c G| ≤ ENNReal.ofReal (K * R⁻¹ * C) := by
    rw [abs_mul, abs_of_pos ha, ENNReal.ofReal_mul ha.le, ← Real.enorm_eq_ofReal_abs,
      ENNReal.ofReal_mul (by positivity : 0 ≤ K * R⁻¹)]
    calc ENNReal.ofReal a * ‖signedIntegral c G‖ₑ
        ≤ ENNReal.ofReal a * (ENNReal.ofReal (K * R⁻¹) *
            ∫⁻ q, ENNReal.ofReal (tupleWeight (d + 1) q) ∂c.totalVariation) := by
          gcongr; exact (enorm_signedIntegral_le c G).trans hint
      _ = ENNReal.ofReal (K * R⁻¹) * (ENNReal.ofReal a *
            ∫⁻ q, ENNReal.ofReal (tupleWeight (d + 1) q) ∂c.totalVariation) := by ring
      _ ≤ ENNReal.ofReal (K * R⁻¹) * ENNReal.ofReal C := by gcongr
  rw [hsum, mul_add, add_sub_cancel_left]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hfinal

/-- Scaled signed measures `a_ε c_ε` that converge against bounded continuous functions and have a bounded velocity
moment of order `d + 1` are small, for `ε` small, on the late members of a sequence of functions of growth `d` that
tends to zero at each point. -/
theorem eventually_abs_signedIntegral_le {c : ℝ → SignedMeasure (Tuple r)} {a : ℝ → ℝ}
    {ν : SignedMeasure (Tuple r)}
    (hlim : ∀ g : Tuple r →ᵇ ℝ, Tendsto (fun ε => a ε * signedIntegral (c ε) g) (𝓝[>] 0) (𝓝 (signedIntegral ν g)))
    {C : ℝ} (hC : 0 ≤ C) {d : ℕ} (ha : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < a ε)
    (hW : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ENNReal.ofReal (a ε) *
      ∫⁻ q, ENNReal.ofReal (tupleWeight (d + 1) q) ∂(c ε).totalVariation ≤ ENNReal.ofReal C)
    {F : ℕ → Tuple r → ℝ} (hF : ∀ n, Continuous (F n)) {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ n q, |F n q| ≤ K * tupleWeight d q) (h0 : ∀ q, Tendsto (fun n => F n q) atTop (𝓝 0)) {δ : ℝ}
    (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ᶠ ε in 𝓝[>] (0 : ℝ), |a ε * signedIntegral (c ε) (F n)| ≤ δ := by
  set R : ℝ := 3 * (K * C) / δ + 1 with hRdef
  have hR : 0 < R := by positivity
  have hsmall : K * R⁻¹ * C ≤ δ / 3 := by
    have h1 : 3 * (K * C) ≤ δ * R := by
      rw [hRdef, mul_add, mul_div_cancel₀ _ hδ.ne']; linarith
    have h2 : K * R⁻¹ * C = K * C / R := by rw [div_eq_mul_inv]; ring
    rw [h2, div_le_iff₀ hR]; linarith
  have hν : Tendsto (fun n => signedIntegral ν (cutTest hR hK (F n) (hF n) (hb n))) atTop (𝓝 0) := by
    refine tendsto_signedIntegral_zero ν (fun n => (cutTest hR hK (F n) (hF n) (hb n)).continuous.measurable)
      (M := K * ((1 + 2 * R) ^ d) ^ r) (fun n q => ?_) fun q => ?_
    · exact BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (by positivity) _ |>.trans'
        ((cutTest hR hK (F n) (hF n) (hb n)).norm_coe_le_norm q)
    · simpa [cutTest_apply] using (h0 q).const_mul (tupleCut R q)
  filter_upwards [(tendsto_order.1 hν.abs).2 (δ / 3) (by simpa using by positivity)] with n hn
  have hl := hlim (cutTest hR hK (F n) (hF n) (hb n))
  have hl' := (tendsto_order.1 hl.abs).2 (δ / 3) hn
  filter_upwards [hl', ha, hW] with ε h1 h2 h3
  have h4 := abs_signedIntegral_sub_cut_le hR hK (hF n) (hb n) h2 hC h3
  have h5 := abs_sub_abs_le_abs_sub (a ε * signedIntegral (c ε) (F n))
    (a ε * signedIntegral (c ε) (cutTest hR hK (F n) (hF n) (hb n)))
  linarith

end HardSphereFluctuations.Proofs.Kinetic.FixedTimeAux
