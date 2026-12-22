-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.FormToWeak.Pairings
import HardSphereFluctuations.Lemma62.AdjointQProjection_Dense
import HardSphereFluctuations.Lemma62.AdjointQProjection_Pair
import HardSphereFluctuations.Lemma62.AdjointOperators_PStar
import Mathlib.Tactic

@[expose] public section

/-!
# The equation in `H_M^1` as an equation of zero order

The tests `(1 - Δₓ) f` are dense, so the equation holds for all tests in `V_M`, in the translating frame.
-/

namespace HardSphereFluctuations.Lemma62.FunctionSolutions.FormToWeakAux

open scoped BigOperators ENNReal
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Spaces
open HardSphereFluctuations.Lemma62.Operators HardSphereFluctuations.Lemma62.EnergySpaces
open HardSphereFluctuations.Lemma62.QProjection HardSphereFluctuations.Lemma62.CompletedTools

variable {G κ t : ℝ} {γ : ℝ → Vec3 → Vec3 → ℝ}

/-- The right side of the zero-order equation in the translating frame. -/
noncomputable def rhsF (κ : ℝ) (hg : ∀ r, GB G (γ r)) (dM : ℝ → VM1) (P : ℝ → HM1) (S : ℝ → VMDual1)
    (r : ℝ) : StrongDual ℝ (VW unitMaxwellian) :=
  (srcF κ (c0 continuous_unitMaxwellian (P r)) (c0 continuous_unitMaxwellian_div_freq (S r)) -
    colF κ (hg r) (c0 continuous_freq_mul_unitMaxwellian (dM r))).comp
      (shL continuous_freq_mul_unitMaxwellian (-r / κ))

lemma rhsF_apply (hg : ∀ r, GB G (γ r)) (dM : ℝ → VM1) (P : ℝ → HM1) (S : ℝ → VMDual1)
    (r : ℝ) (w : VW unitMaxwellian) :
    rhsF κ hg dM P S r w =
      srcF κ (c0 continuous_unitMaxwellian (P r)) (c0 continuous_unitMaxwellian_div_freq (S r))
          (shL continuous_freq_mul_unitMaxwellian (-r / κ) w) -
        colF κ (hg r) (c0 continuous_freq_mul_unitMaxwellian (dM r))
          (shL continuous_freq_mul_unitMaxwellian (-r / κ) w) := rfl

/-- The dominating function of `rhsF` in time. -/
noncomputable def rhsB (G κ : ℝ) (dM : ℝ → VM1) (P : ℝ → HM1) (S : ℝ → VMDual1) (r : ℝ) : ℝ :=
  (‖jVM‖ * ‖P r‖ + κ⁻¹ * ‖S r‖) + ((κ ^ 2)⁻¹ * CL + κ⁻¹ * (Cb * G)) * ‖dM r‖

lemma srcF_c0_le (hκ : 0 < κ) (p : HM1) (m : VMDual1) (w : VW unitMaxwellian) :
    |srcF κ (c0 continuous_unitMaxwellian p) (c0 continuous_unitMaxwellian_div_freq m) w| ≤
      (‖jVM‖ * ‖p‖ + κ⁻¹ * ‖m‖) * ‖w‖ := by
  have k1 : 0 < κ⁻¹ := inv_pos.mpr hκ
  have h1 := mul_le_mul_of_nonneg_left (c0_norm_le continuous_unitMaxwellian p) (norm_nonneg jVM)
  have h2 := mul_le_mul_of_nonneg_left (c0_norm_le continuous_unitMaxwellian_div_freq m) k1.le
  exact (srcF_le hκ _ _ w).trans (mul_le_mul_of_nonneg_right (add_le_add h1 h2) (norm_nonneg w))

lemma colF_c0_le (hκ : 0 < κ) {g : Vec3 → Vec3 → ℝ} (hg : GB G g) (q : VM1) (w : VW unitMaxwellian) :
    |colF κ hg (c0 continuous_freq_mul_unitMaxwellian q) w| ≤
      ((κ ^ 2)⁻¹ * CL + κ⁻¹ * (Cb * G)) * ‖q‖ * ‖w‖ := by
  have hK : 0 ≤ (κ ^ 2)⁻¹ * CL + κ⁻¹ * (Cb * G) :=
    add_nonneg (mul_nonneg (by positivity) CL_nn)
      (mul_nonneg (inv_pos.mpr hκ).le (mul_nonneg Cb_nn hg.nn))
  exact (colF_le hκ hg _ w).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (c0_norm_le continuous_freq_mul_unitMaxwellian q) hK) (norm_nonneg w))

lemma rhsF_le (hκ : 0 < κ) (hg : ∀ r, GB G (γ r)) (dM : ℝ → VM1) (P : ℝ → HM1) (S : ℝ → VMDual1)
    (r : ℝ) (w : VW unitMaxwellian) :
    |rhsF κ hg dM P S r w| ≤ rhsB G κ dM P S r * ‖w‖ := by
  have h1 := srcF_c0_le hκ (P r) (S r) (shL continuous_freq_mul_unitMaxwellian (-r / κ) w)
  have h2 := colF_c0_le hκ (hg r) (dM r) (shL continuous_freq_mul_unitMaxwellian (-r / κ) w)
  rw [shL_norm] at h1 h2
  rw [rhsF_apply]
  refine (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq ?_)
  unfold rhsB
  ring

lemma rhsF_norm_le (hκ : 0 < κ) (hg : ∀ r, GB G (γ r)) (dM : ℝ → VM1) (P : ℝ → HM1)
    (S : ℝ → VMDual1) (r : ℝ) : ‖rhsF κ hg dM P S r‖ ≤ rhsB G κ dM P S r := by
  refine ContinuousLinearMap.opNorm_le_bound _ ?_ (rhsF_le hκ hg dM P S r)
  exact add_nonneg (add_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (mul_nonneg (inv_pos.mpr hκ).le (norm_nonneg _)))
    (mul_nonneg (add_nonneg (mul_nonneg (by positivity) CL_nn)
      (mul_nonneg (inv_pos.mpr hκ).le (mul_nonneg Cb_nn (hg r).nn))) (norm_nonneg _))

lemma rhsB_integrable {dM : ℝ → VM1} {P : ℝ → HM1} {S : ℝ → VMDual1} (hd : MemLp dM 2 (timeVol t))
    (hP : MemLp P 2 (timeVol t)) (hS : MemLp S 2 (timeVol t)) :
    IntegrableOn (rhsB G κ dM P S) (Set.Icc (0 : ℝ) t) :=
  (((hP.integrable one_le_two).norm.const_mul _).add ((hS.integrable one_le_two).norm.const_mul _)).add
    ((hd.integrable one_le_two).norm.const_mul _)

/-! ### Measurability in time -/

section general
variable {E E' F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure ℝ}

lemma aesm_bilin (D : E' →L[ℝ] F →L[ℝ] ℝ) (A : E →L[ℝ] E') {x : ℝ → E} {y : ℝ → F}
    (hx : AEStronglyMeasurable x μ) (hy : AEStronglyMeasurable y μ) :
    AEStronglyMeasurable (fun r => D (A (x r)) (y r)) μ := by
  have hc : Continuous fun q : E × F => D (A q.1) q.2 := by fun_prop
  exact hc.comp_aestronglyMeasurable (hx.prodMk hy)

lemma aesm_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (A : E →L[ℝ] H)
    (B : F →L[ℝ] H) {x : ℝ → E} {y : ℝ → F} (hx : AEStronglyMeasurable x μ)
    (hy : AEStronglyMeasurable y μ) : AEStronglyMeasurable (fun r => inner ℝ (A (x r)) (B (y r))) μ := by
  have hc : Continuous fun q : E × F => inner ℝ (A q.1) (B q.2) := by fun_prop
  exact hc.comp_aestronglyMeasurable (hx.prodMk hy)

end general

lemma aesm_srcF {μ : Measure ℝ} {P : ℝ → HM1} {S : ℝ → VMDual1} {y : ℝ → VW unitMaxwellian}
    (hP : AEStronglyMeasurable P μ) (hS : AEStronglyMeasurable S μ) (hy : AEStronglyMeasurable y μ) :
    AEStronglyMeasurable (fun r => srcF κ (c0 continuous_unitMaxwellian (P r))
      (c0 continuous_unitMaxwellian_div_freq (S r)) (y r)) μ := by
  have h1 := aesm_inner (c0 continuous_unitMaxwellian) jVM hP hy
  have h2 := aesm_bilin (dualPairHW unitMaxwellian continuous_unitMaxwellian unitMaxwellian_pos)
    (c0 continuous_unitMaxwellian_div_freq) hS hy
  exact h1.add (h2.const_mul κ⁻¹)

lemma aesm_colF {μ : Measure ℝ} (hg : ∀ r, GB G (γ r))
    (hm : Measurable fun q : ℝ × (Vec3 × Vec3) => γ q.1 q.2.1 q.2.2) {dM : ℝ → VM1}
    {y : ℝ → VW unitMaxwellian} (hd : AEStronglyMeasurable dM μ) (hy : AEStronglyMeasurable y μ) :
    AEStronglyMeasurable (fun r => colF κ (hg r) (c0 continuous_freq_mul_unitMaxwellian (dM r)) (y r))
      μ := by
  have hsc : SecondCountableTopology (VW unitMaxwellian) :=
    secondCountable_HW _ continuous_freq_mul_unitMaxwellian
  refine aesm_form (fun r => colF κ (hg r)) (fun u w => ?_)
    ((c0 continuous_freq_mul_unitMaxwellian).continuous.comp_aestronglyMeasurable hd) hy
  exact ((meas_lF collW_M continuous_const continuous_const).const_mul _).sub
    ((meas_pF collW_M hg hm continuous_const continuous_const).const_mul _)

lemma aesm_shear {μ : Measure ℝ} (w : VW unitMaxwellian) :
    AEStronglyMeasurable (fun r : ℝ => shL continuous_freq_mul_unitMaxwellian (-r / κ) w) μ :=
  ((shL_continuous continuous_freq_mul_unitMaxwellian w).comp
    (continuous_shearTime κ)).aestronglyMeasurable

section integrable
variable {dM : ℝ → VM1} {P : ℝ → HM1} {S : ℝ → VMDual1}

lemma intOn_srcF (hκ : 0 < κ) (hP : MemLp P 2 (timeVol t)) (hS : MemLp S 2 (timeVol t))
    (w : VW unitMaxwellian) :
    IntegrableOn (fun r => srcF κ (c0 continuous_unitMaxwellian (P r))
      (c0 continuous_unitMaxwellian_div_freq (S r))
      (shL continuous_freq_mul_unitMaxwellian (-r / κ) w)) (Set.Icc (0 : ℝ) t) := by
  refine Integrable.mono' ((((hP.integrable one_le_two).norm.const_mul ‖jVM‖).add
    ((hS.integrable one_le_two).norm.const_mul κ⁻¹)).mul_const ‖w‖)
    (aesm_srcF hP.aestronglyMeasurable hS.aestronglyMeasurable (aesm_shear w)) (ae_of_all _ fun r => ?_)
  have h := srcF_c0_le hκ (P r) (S r) (shL continuous_freq_mul_unitMaxwellian (-r / κ) w)
  rw [shL_norm] at h
  exact h

lemma intOn_colF (hκ : 0 < κ) (hg : ∀ r, GB G (γ r))
    (hm : Measurable fun q : ℝ × (Vec3 × Vec3) => γ q.1 q.2.1 q.2.2) (hd : MemLp dM 2 (timeVol t))
    (w : VW unitMaxwellian) :
    IntegrableOn (fun r => colF κ (hg r) (c0 continuous_freq_mul_unitMaxwellian (dM r))
      (shL continuous_freq_mul_unitMaxwellian (-r / κ) w)) (Set.Icc (0 : ℝ) t) := by
  refine Integrable.mono' (((hd.integrable one_le_two).norm.const_mul
    ((κ ^ 2)⁻¹ * CL + κ⁻¹ * (Cb * G))).mul_const ‖w‖)
    (aesm_colF hg hm hd.aestronglyMeasurable (aesm_shear w)) (ae_of_all _ fun r => ?_)
  have h := colF_c0_le hκ (hg r) (dM r) (shL continuous_freq_mul_unitMaxwellian (-r / κ) w)
  rw [shL_norm] at h
  exact h

lemma intOn_rhsF (hκ : 0 < κ) (hg : ∀ r, GB G (γ r))
    (hm : Measurable fun q : ℝ × (Vec3 × Vec3) => γ q.1 q.2.1 q.2.2) (hd : MemLp dM 2 (timeVol t))
    (hP : MemLp P 2 (timeVol t)) (hS : MemLp S 2 (timeVol t)) (w : VW unitMaxwellian) :
    IntegrableOn (fun r => rhsF κ hg dM P S r w) (Set.Icc (0 : ℝ) t) :=
  (intOn_srcF hκ hP hS w).sub (intOn_colF hκ hg hm hd w)

/-! ### The equation for all tests in `V_M` -/

/-- The left side of the equation in the translating frame: a value of the curve as a functional. -/
noncomputable def lhsF (κ : ℝ) (hM : ℝ → HM1) (τ : ℝ) : StrongDual ℝ (VW unitMaxwellian) :=
  (innerSL ℝ (shL continuous_unitMaxwellian (τ / κ) (c0 continuous_unitMaxwellian (hM τ)))).comp jVM

lemma lhsF_apply (hM : ℝ → HM1) (τ : ℝ) (w : VW unitMaxwellian) :
    lhsF κ hM τ w =
      inner ℝ (shL continuous_unitMaxwellian (τ / κ) (c0 continuous_unitMaxwellian (hM τ))) (jVM w) :=
  rfl

lemma lhsF_sE (hM : ℝ → HM1) (τ : ℝ) (f : SmoothCore) (hf : ContDiff ℝ 2 f.fn) :
    inner ℝ (sh1L continuous_unitMaxwellian (τ / κ) (hM τ))
        (ι_M (sE _ continuous_freq_mul_unitMaxwellian f)) =
      lhsF κ hM τ (eL continuous_freq_mul_unitMaxwellian f hf) := by
  rw [inner_ι_M_sE _ f hf, c0_sh, lhsF_apply]

lemma lhsF_continuousOn {hM : ℝ → HM1} {s : Set ℝ} (hc : ContinuousOn hM s) :
    ContinuousOn (lhsF κ hM) s := by
  have h1 : ContinuousOn (fun τ : ℝ => shL continuous_unitMaxwellian (τ / κ)
      (c0 continuous_unitMaxwellian (hM τ))) s :=
    contOn_shL continuous_unitMaxwellian (c := fun τ : ℝ => τ / κ) (continuous_id.div_const κ)
      ((c0 continuous_unitMaxwellian).continuous.comp_continuousOn hc)
  have h2 : Continuous fun a : HW unitMaxwellian =>
      ((innerSL ℝ a).comp jVM : StrongDual ℝ (VW unitMaxwellian)) :=
    (innerSL ℝ : HW unitMaxwellian →L⋆[ℝ] StrongDual ℝ (HW unitMaxwellian)).continuous.clm_comp
      continuous_const
  exact h2.comp_continuousOn h1

/-- The defect of the zero-order equation is a bounded functional of the test. -/
lemma exists_rhs_defect (hκ : 0 < κ) (hg : ∀ r, GB G (γ r))
    (hm : Measurable fun q : ℝ × (Vec3 × Vec3) => γ q.1 q.2.1 q.2.2) (hd : MemLp dM 2 (timeVol t))
    (hP : MemLp P 2 (timeVol t)) (hS : MemLp S 2 (timeVol t)) (hM : ℝ → HM1) {τ₁ τ₂ : ℝ} (h1 : 0 ≤ τ₁)
    (h2 : τ₂ ≤ t) :
    ∃ Λ : VW unitMaxwellian →L[ℝ] ℝ, ∀ w, Λ w = (lhsF κ hM τ₂ w - lhsF κ hM τ₁ w) -
      ∫ r in Set.Icc τ₁ τ₂, rhsF κ hg dM P S r w := by
  have hsub : Set.Icc τ₁ τ₂ ⊆ Set.Icc (0 : ℝ) t := Set.Icc_subset_Icc h1 h2
  obtain ⟨A, hA⟩ := exists_int_fn (S := Set.Icc τ₁ τ₂) (rhsF κ hg dM P S) (rhsB G κ dM P S)
    (fun w => (intOn_rhsF hκ hg hm hd hP hS w).mono_set hsub)
    ((rhsB_integrable hd hP hS).mono_set hsub) (ae_of_all _ fun r w => rhsF_le hκ hg dM P S r w)
  exact ⟨(lhsF κ hM τ₂ - lhsF κ hM τ₁) - A, fun w => by rw [← hA]; rfl⟩

/-- The equation in `H_M^1` holds as an equation of zero order for all tests in `V_M`. -/
lemma zero_order_equation (hκ : 0 < κ) (hg : ∀ r, GB G (γ r)) (hgj : ∀ r j, GB G (gradX (γ r) j))
    (hgC : ∀ r v, ContDiff ℝ 1 (fun x : Vec3 => γ r x v))
    (hm : Measurable fun q : ℝ × (Vec3 × Vec3) => γ q.1 q.2.1 q.2.2) (hd : MemLp dM 2 (timeVol t))
    (hP : MemLp P 2 (timeVol t)) (hS : MemLp S 2 (timeVol t)) {hM : ℝ → HM1} {τ₁ τ₂ : ℝ} (h1 : 0 ≤ τ₁)
    (h2 : τ₂ ≤ t)
    (hweak : ∀ w : VM1,
      inner ℝ (sh1L continuous_unitMaxwellian (τ₂ / κ) (hM τ₂)) (ι_M w) -
        inner ℝ (sh1L continuous_unitMaxwellian (τ₁ / κ) (hM τ₁)) (ι_M w) +
        ∫ r in Set.Icc τ₁ τ₂, form0 collW_M κ (hg r) (hgj r) (dM r)
          (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w) =
        ∫ r in Set.Icc τ₁ τ₂,
          (inner ℝ (P r) (sh1L continuous_unitMaxwellian (-r / κ) (ι_M w)) +
            κ⁻¹ * dualPairVM1 (S r) (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w)))
    (w : VW unitMaxwellian) :
    lhsF κ hM τ₂ w - lhsF κ hM τ₁ w = ∫ r in Set.Icc τ₁ τ₂, rhsF κ hg dM P S r w := by
  have hsub : Set.Icc τ₁ τ₂ ⊆ Set.Icc (0 : ℝ) t := Set.Icc_subset_Icc h1 h2
  obtain ⟨Λ, hΛ⟩ := exists_rhs_defect hκ hg hm hd hP hS hM h1 h2
  have hz : Λ = 0 := fn_zero_of_eL continuous_freq_mul_unitMaxwellian freqM_pos Λ fun f hf => by
    have h3 := hweak (sE _ continuous_freq_mul_unitMaxwellian f)
    rw [lhsF_sE hM τ₂ f hf, lhsF_sE hM τ₁ f hf] at h3
    simp only [form0_sh_sE κ (hg _) (hgj _) (hgC _) (dM _) _ f hf, src_sh_sE κ (P _) (S _) _ f hf] at h3
    set e : VW unitMaxwellian := eL continuous_freq_mul_unitMaxwellian f hf with he
    have h4 := integral_sub ((intOn_srcF hκ hP hS e).mono_set hsub)
      ((intOn_colF hκ hg hm hd e).mono_set hsub)
    have h5 := hΛ e
    simp only [rhsF_apply] at h5
    rw [h5, h4, ← h3]
    ring
  have h6 := hΛ w
  rw [hz] at h6
  exact sub_eq_zero.mp h6.symm

end integrable

end HardSphereFluctuations.Lemma62.FunctionSolutions.FormToWeakAux
