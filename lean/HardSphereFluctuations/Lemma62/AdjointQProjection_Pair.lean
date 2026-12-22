-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.AdjointQProjection_Base
import Mathlib.Tactic

@[expose] public section

/-!
Weighted Young inequalities for the `V' × V` source pairings, orthogonality of the
ranges of `P` and `Q` on `H_M^1`, and `MemLp` of sheared curves.
-/

namespace HardSphereFluctuations.Lemma62.QProjection

open scoped BigOperators ENNReal Topology
open MeasureTheory Set Filter
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Spaces
open HardSphereFluctuations.Lemma62.Operators

/-! ### Weighted Young inequality -/

lemma young_real {W l a q θ : ℝ} (hW : 0 < W) (hl : 0 < l) (hθ : 0 < θ) :
    2 * (W * (a * q)) ≤ θ * (l * W * q ^ 2) + θ⁻¹ * (W / l * a ^ 2) := by
  have h : θ * (l * W * q ^ 2) + θ⁻¹ * (W / l * a ^ 2) - 2 * (W * (a * q)) =
      W / (θ * l) * (θ * l * q - a) ^ 2 := by field_simp; ring
  have h2 : 0 ≤ W / (θ * l) * (θ * l * q - a) ^ 2 := by positivity
  linarith

lemma young_HW {W : Vec3 → ℝ} (hW : Continuous W) (hpos : ∀ v, 0 < W v) {a q' : HW W}
    {q : HW (fun v => collisionFreq v * W v)} {a' : HW (fun v => W v / collisionFreq v)}
    (ha : (a' : Vec3 × Vec3 → ℝ) =ᵐ[phM] a) (hq : (q' : Vec3 × Vec3 → ℝ) =ᵐ[phM] q) {θ : ℝ}
    (hθ : 0 < θ) : 2 * inner ℝ a q' ≤ θ * ‖q‖ ^ 2 + θ⁻¹ * ‖a'‖ ^ 2 := by
  have hV : Continuous fun v => collisionFreq v * W v := continuous_collisionFreq.mul hW
  have hVp : ∀ v, 0 < collisionFreq v * W v := fun v => mul_pos (collisionFreq_pos v) (hpos v)
  have hD : Continuous fun v => W v / collisionFreq v :=
    hW.div continuous_collisionFreq fun v => (collisionFreq_pos v).ne'
  have hDp : ∀ v, 0 < W v / collisionFreq v := fun v => div_pos (hpos v) (collisionFreq_pos v)
  have i1 : Integrable (fun p : Vec3 × Vec3 =>
      W p.2 * ((a : Vec3 × Vec3 → ℝ) p * (q' : Vec3 × Vec3 → ℝ) p)) phM := by
    have h := L2.integrable_inner (𝕜 := ℝ) a q'
    rw [integrable_phW hW hpos] at h
    refine h.congr (ae_of_all _ fun p => ?_)
    simp [mul_comm]
  have i2 := (integrable_sq_rep hV hVp q).const_mul θ
  have i3 := (integrable_sq_rep hD hDp a').const_mul θ⁻¹
  rw [inner_HW hW hpos, norm_sq_HW hV hVp, norm_sq_HW hD hDp, ← integral_const_mul,
    ← integral_const_mul, ← integral_const_mul, ← integral_add i2 i3]
  refine integral_mono_ae (i1.const_mul 2) (i2.add i3) ?_
  filter_upwards [ha, hq] with p h1 h2
  rw [h2]
  simp only [h1]
  exact young_real (hpos p.2) (collisionFreq_pos p.2) hθ

lemma young_HM1 {a : HM1} {q : VM1}
    {a' : HW1Ambient (fun v => unitMaxwellian v / collisionFreq v)}
    (h0 : (comp0 _ a' : Vec3 × Vec3 → ℝ) =ᵐ[phM] comp0 _ a.1)
    (hj : ∀ j, (compG _ j a' : Vec3 × Vec3 → ℝ) =ᵐ[phM] compG _ j a.1) {θ : ℝ} (hθ : 0 < θ) :
    2 * inner ℝ a (ι_M q) ≤ θ * ‖q‖ ^ 2 + θ⁻¹ * ‖a'‖ ^ 2 := by
  have hc := continuous_unitMaxwellian
  have hp := unitMaxwellian_pos
  have k0 := young_HW hc hp h0 (ι_M_comp0 q) hθ
  have kj := fun j => young_HW hc hp (hj j) (ι_M_compG q j) hθ
  have e1 : inner ℝ a (ι_M q) = inner ℝ (comp0 _ a.1) (comp0 _ (ι_M q).1) +
      ∑ j : Fin 3, inner ℝ (compG _ j a.1) (compG _ j (ι_M q).1) := amb_inner a.1 (ι_M q).1
  have e2 : ‖q‖ ^ 2 = ‖comp0 _ q.1‖ ^ 2 + ∑ j : Fin 3, ‖compG _ j q.1‖ ^ 2 := amb_norm_sq q.1
  rw [e1, e2, amb_norm_sq a']
  simp only [Fin.sum_univ_three]
  linarith [k0, kj 0, kj 1, kj 2]

/-! ### Orthogonality of the ranges of `P` and `Q` -/

lemma P1L_Q1L (a : HM1) : P1L niceW_M (Q1L niceW_M a) = 0 := by
  refine Subtype.ext (amb_ext ?_ fun j => ?_)
  · rw [P1L_comp0, Q1L_comp0, PL_QL]
    exact (map_zero (comp0 unitMaxwellian)).symm
  · rw [P1L_compG, Q1L_compG, PL_QL]
    exact (map_zero (compG unitMaxwellian j)).symm

lemma inner_P1_Q1_range (a b : HM1) : inner ℝ (P1L niceW_M b) (Q1L niceW_M a) = 0 := by
  have h1 := P1L_Q1L a
  have h2 : P1L niceW_M (P1L niceW_M b) = P1L niceW_M b := by
    have h3 := P1L_add_Q1L niceW_M (P1L niceW_M b)
    have h4 := congrArg (P1L niceW_M) (P1L_add_Q1L niceW_M b)
    rwa [map_add, P1L_Q1L, add_zero] at h4
  have h5 : P1L niceW_M (P1L niceW_M b + Q1L niceW_M a) = P1L niceW_M b := by
    rw [map_add, h1, h2, add_zero]
  have h6 : Q1L niceW_M (P1L niceW_M b + Q1L niceW_M a) = Q1L niceW_M a := by
    have h7 := P1L_add_Q1L niceW_M (P1L niceW_M b + Q1L niceW_M a)
    rw [h5] at h7
    exact add_left_cancel h7
  have h8 := inner_P1_Q1 (P1L niceW_M b + Q1L niceW_M a)
  rwa [h5, h6] at h8

/-- `⟨Q a, y⟩ = ⟨Q a, Q y⟩` and the split `⟨a, y⟩ = ⟨P a, y⟩ + ⟨Q a, Q y⟩`. -/
lemma inner_split (a y : HM1) :
    inner ℝ a y = inner ℝ (P1L niceW_M a) y + inner ℝ (Q1L niceW_M a) (Q1L niceW_M y) := by
  have h1 : inner ℝ (Q1L niceW_M a) (P1L niceW_M y) = 0 := by
    rw [real_inner_comm]; exact inner_P1_Q1_range a y
  have h2 : inner ℝ (Q1L niceW_M a) y = inner ℝ (Q1L niceW_M a) (Q1L niceW_M y) := by
    conv_lhs => rw [← P1L_add_Q1L niceW_M y, inner_add_right, h1, zero_add]
  conv_lhs => rw [← P1L_add_Q1L niceW_M a, inner_add_left, h2]

lemma two_inner_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a y : E) :
    2 * inner ℝ a y ≤ ‖a‖ ^ 2 + ‖y‖ ^ 2 := by
  nlinarith [real_inner_le_norm a y, sq_nonneg (‖a‖ - ‖y‖)]

/-! ### Square integrability of sheared curves -/

lemma memLp_shL {W : Vec3 → ℝ} (hW : Continuous W) {μ : Measure ℝ} {c : ℝ → ℝ} (hc : Continuous c)
    {y : ℝ → HW W} (hy : MemLp y 2 μ) : MemLp (fun r => shL hW (c r) (y r)) 2 μ :=
  hy.of_le (shL_aesm hW hc hy.aestronglyMeasurable) (ae_of_all _ fun _ => (shL_norm hW _ _).le)

lemma memLp_sh1L {W : Vec3 → ℝ} (hW : Continuous W) {μ : Measure ℝ} {c : ℝ → ℝ} (hc : Continuous c)
    {y : ℝ → HW1 W hW} (hy : MemLp y 2 μ) : MemLp (fun r => sh1L hW (c r) (y r)) 2 μ :=
  hy.of_le (sh1L_aesm hW hc hy.aestronglyMeasurable) (ae_of_all _ fun _ => (sh1L_norm hW _ _).le)

lemma contOn_family {E : Type*} [TopologicalSpace E] {S : ℝ → E → E}
    (hS : Continuous fun q : ℝ × E => S q.1 q.2) {c : ℝ → ℝ} (hc : Continuous c) {y : ℝ → E}
    {s : Set ℝ} (hy : ContinuousOn y s) : ContinuousOn (fun r => S (c r) (y r)) s :=
  hS.comp_continuousOn (hc.continuousOn.prodMk hy)

lemma contOn_shL {W : Vec3 → ℝ} (hW : Continuous W) {c : ℝ → ℝ} (hc : Continuous c) {y : ℝ → HW W}
    {s : Set ℝ} (hy : ContinuousOn y s) : ContinuousOn (fun r => shL hW (c r) (y r)) s :=
  contOn_family (S := fun c y => shL hW c y) (shL_cont₂ hW) hc hy

/-- Square integrability of the functionals `⟨y r, ι ·⟩`. -/
lemma memLp_dual {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (ι : E →L[ℝ] H) {μ : Measure ℝ} {y : ℝ → H}
    (hy : MemLp y 2 μ) :
    MemLp (fun r => ((InnerProductSpace.toDual ℝ H (y r)).comp ι : StrongDual ℝ E)) 2 μ := by
  have hc : Continuous fun z : H => ((InnerProductSpace.toDual ℝ H z).comp ι : StrongDual ℝ E) :=
    (InnerProductSpace.toDual ℝ H).continuous.clm_comp continuous_const
  refine hy.of_le_mul (c := ‖ι‖) (hc.comp_aestronglyMeasurable hy.aestronglyMeasurable)
    (ae_of_all _ fun r => ?_)
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map, mul_comm]

lemma intOn_sq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {t : ℝ} {y : ℝ → E} (hy : MemLp y 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    (T : E →L[ℝ] F) : IntegrableOn (fun r => ‖T (y r)‖ ^ 2) (Set.Icc (0 : ℝ) t) volume := by
  have h := T.comp_memLp' hy
  exact (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h

lemma lpEmbed_ι0_norm (q : Vvarpi) :
    ‖ι0_varpi q‖ ≤ (Real.sqrt (Classical.choose collisionFreq_lower_bound))⁻¹ * ‖q‖ := by
  rw [← Real.sqrt_inv]
  unfold ι0_varpi
  exact lpEmbed_norm_le _ _ _ _ _ _ q

end HardSphereFluctuations.Lemma62.QProjection
