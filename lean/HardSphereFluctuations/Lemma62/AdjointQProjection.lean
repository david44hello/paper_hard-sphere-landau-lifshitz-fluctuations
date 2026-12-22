-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.AdjointCommon
public import HardSphereFluctuations.Lemma62.AdjointSpaces
public import HardSphereFluctuations.Lemma62.AdjointLionsTools
public import HardSphereFluctuations.Lemma62.AdjointEnergySpaces
public import HardSphereFluctuations.Lemma62.AdjointOperators
public import HardSphereFluctuations.Lemma62.AdjointOperators_Final
public import HardSphereFluctuations.Lemma62.AdjointQProjection_Base
import HardSphereFluctuations.Lemma62.AdjointQProjection_Core
import HardSphereFluctuations.Lemma62.AdjointQProjection_Rank
import HardSphereFluctuations.Lemma62.AdjointQProjection_IBP
import HardSphereFluctuations.Lemma62.AdjointQProjection_Dense
import HardSphereFluctuations.Lemma62.AdjointQProjection_Deriv
import HardSphereFluctuations.Lemma62.AdjointQProjection_Pair
import Mathlib.Tactic

@[expose] public section

/-!
The projected equation. For a weak solution `(uH, uV)` in `(V_ϖ^1, H_ϖ^1)` with source `R`, the pair
`Φ_τ Q Φ_{-τ} (c0 (uH τ))`, `Φ_τ Q Φ_{-τ} (c0 (uV τ))` solves a weak equation in `(V_ϖ, H_ϖ)` whose forcing comes from
`R` and the transport commutator, and the source terms satisfy the bounds needed for (6.8).
-/

namespace HardSphereFluctuations.Lemma62.QProjection

open scoped BigOperators
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Spaces
open HardSphereFluctuations.Lemma62.LionsTools HardSphereFluctuations.Lemma62.Operators
open HardSphereFluctuations.Lemma62.EnergySpaces

/-! ### 1. Embeddings into the dual spaces, and the forcings of a source `R` -/

lemma inv_collisionFreq_le (v : Vec3) :
    (collisionFreq v)⁻¹ ≤ (Classical.choose collisionFreq_lower_bound)⁻¹ := by
  have hc := Classical.choose_spec collisionFreq_lower_bound
  exact inv_anti₀ hc.1 (hc.2 v)

/-- Canonical continuous inclusion `H_M^1 →L[ℝ] (V_M')^1 = H^1_{M / λ}` (`M / λ ≤ c₁⁻¹ M`). -/
noncomputable def hm1ToVMDual1 : HM1 →L[ℝ] VMDual1 :=
  hw1Embed continuous_unitMaxwellian continuous_unitMaxwellian_div_freq
    unitMaxwellian_pos (fun v => div_pos (unitMaxwellian_pos v) (collisionFreq_pos v))
    (inv_nonneg.mpr (Classical.choose_spec collisionFreq_lower_bound).1.le)
    (fun v => by
      have hc := Classical.choose_spec collisionFreq_lower_bound
      rw [div_eq_mul_inv, mul_comm]
      exact mul_le_mul_of_nonneg_right (inv_collisionFreq_le v) (unitMaxwellian_pos v).le)

/-- Canonical continuous inclusion `H_ϖ →L[ℝ] V_ϖ' = L²_{ϖ / λ}` (`ϖ / λ ≤ c₁⁻¹ ϖ`). -/
noncomputable def hvarpiToVvarpiDual : Hvarpi →L[ℝ] VvarpiDual :=
  lpEmbed continuous_halfMaxwellian continuous_halfMaxwellian_div_freq
    halfMaxwellian_pos (fun v => div_pos (halfMaxwellian_pos v) (collisionFreq_pos v))
    (inv_nonneg.mpr (Classical.choose_spec collisionFreq_lower_bound).1.le)
    (fun v => by
      have hc := Classical.choose_spec collisionFreq_lower_bound
      rw [div_eq_mul_inv, mul_comm]
      exact mul_le_mul_of_nonneg_right (inv_collisionFreq_le v) (halfMaxwellian_pos v).le)

/-- The zero-order bilinear form on `V_ϖ` without `Q` in front of `B_g`:
`aFull κ hg c u w = κ⁻² lF (Φ_c u) (Φ_c w) - κ⁻¹ pF (Φ_c u) (Φ_c w)`. -/
noncomputable def aFull {G : ℝ} {g : Vec3 → Vec3 → ℝ} (κ : ℝ) (hg : GB G g) (c : ℝ) :
    Vvarpi →L[ℝ] Vvarpi →L[ℝ] ℝ :=
  ((κ ^ 2)⁻¹ • lF collW_h - κ⁻¹ • pF collW_h hg).bilinearComp
    (shL continuous_freq_mul_halfMaxwellian c)
    (shL continuous_freq_mul_halfMaxwellian c)

/-- The translating-frame forcing in `(V_ϖ^1)'` of a source `R : ℝ → Hvarpi1`:
`f_ϖ1_of_R κ R τ w = ⟨Φ_τ (R τ), ι_varpi w⟩_{H_ϖ^1}`. -/
noncomputable def f_ϖ1_of_R (κ : ℝ) (R : ℝ → Hvarpi1) (τ : ℝ) : StrongDual ℝ Vvarpi1 :=
  (InnerProductSpace.toDual ℝ Hvarpi1 (sh1L continuous_halfMaxwellian (τ / κ) (R τ))).comp ι_varpi

/-- The translating-frame zero-order forcing in `V_ϖ'` of `R`:
`f_ϖ0_of_R κ R τ w = ⟨Φ_τ (c0 (R τ)), ι0_varpi w⟩_{H_ϖ}`. -/
noncomputable def f_ϖ0_of_R (κ : ℝ) (R : ℝ → Hvarpi1) (τ : ℝ) : StrongDual ℝ Vvarpi :=
  (InnerProductSpace.toDual ℝ Hvarpi
    (shL continuous_halfMaxwellian (τ / κ) (c0 continuous_halfMaxwellian (R τ)))).comp ι0_varpi

/-- The projected solution `(qH, qV)` in the translating frame, defined from `(uH, uV)`. -/
noncomputable def qH_of_uH (κ : ℝ) (uH : ℝ → Hvarpi1) (τ : ℝ) : Hvarpi :=
  shL continuous_halfMaxwellian (τ / κ)
    (QL niceW_h (shL continuous_halfMaxwellian (-τ / κ) (c0 continuous_halfMaxwellian (uH τ))))

noncomputable def qV_of_uV (κ : ℝ) (uV : ℝ → Vvarpi1) (τ : ℝ) : Vvarpi :=
  shL continuous_freq_mul_halfMaxwellian (τ / κ)
    (QL niceW_freqh (shL continuous_freq_mul_halfMaxwellian (-τ / κ)
      (c0 continuous_freq_mul_halfMaxwellian (uV τ))))

/-- The translating-frame forcing in `V_ϖ'` of the projected equation, defined from `(uH, R)` and the transport
commutator `commL`:
`f_q_of_sol_R κ uH R τ w = κ⁻¹ ⟨Φ_τ (commL (Φ_{-τ} (j_M (uH τ)))), ι0_varpi w⟩_{H_ϖ} + ⟨Φ_τ (Q (c0 (R τ))), ι0_varpi w⟩_{H_ϖ}`. -/
noncomputable def f_q_of_sol_R (κ : ℝ) (uH R : ℝ → Hvarpi1) (τ : ℝ) : StrongDual ℝ Vvarpi :=
  κ⁻¹ • ((InnerProductSpace.toDual ℝ Hvarpi
    (shL continuous_halfMaxwellian (τ / κ)
      (commL (sh1L continuous_unitMaxwellian (-τ / κ) (j_varpi_to_M (uH τ)))))).comp ι0_varpi) +
  (InnerProductSpace.toDual ℝ Hvarpi
    (shL continuous_halfMaxwellian (τ / κ)
      (QL niceW_h (c0 continuous_halfMaxwellian (R τ))))).comp ι0_varpi

/-- The commutator constant `C_p2 = 2 * ‖commL‖ / √c₁`. -/
noncomputable def C_p2_exact : ℝ :=
  2 * ‖commL‖ / Real.sqrt (Classical.choose collisionFreq_lower_bound)

/-! #### Evaluation of the forms and forcings -/

private lemma aFull_apply {G : ℝ} {g : Vec3 → Vec3 → ℝ} (κ : ℝ) (hg : GB G g) (c : ℝ) (u w : Vvarpi) :
    aFull κ hg c u w =
      (κ ^ 2)⁻¹ * lF collW_h (shL continuous_freq_mul_halfMaxwellian c u)
        (shL continuous_freq_mul_halfMaxwellian c w) -
      κ⁻¹ * pF collW_h hg (shL continuous_freq_mul_halfMaxwellian c u)
        (shL continuous_freq_mul_halfMaxwellian c w) := by
  unfold aFull
  simp only [ContinuousLinearMap.bilinearComp_apply, _root_.sub_apply, _root_.smul_apply, smul_eq_mul]

private lemma f1_apply (κ : ℝ) (R : ℝ → Hvarpi1) (τ : ℝ) (w : Vvarpi1) :
    f_ϖ1_of_R κ R τ w =
      inner ℝ (sh1L continuous_halfMaxwellian (τ / κ) (R τ)) (ι_varpi w) := rfl

private lemma f0_apply (κ : ℝ) (R : ℝ → Hvarpi1) (τ : ℝ) (w : Vvarpi) :
    f_ϖ0_of_R κ R τ w =
      inner ℝ (shL continuous_halfMaxwellian (τ / κ) (c0 continuous_halfMaxwellian (R τ)))
        (ι0_varpi w) := rfl

private lemma fq_apply (κ : ℝ) (uH R : ℝ → Hvarpi1) (τ : ℝ) (w : Vvarpi) :
    f_q_of_sol_R κ uH R τ w =
      κ⁻¹ * inner ℝ (shL continuous_halfMaxwellian (τ / κ)
        (commL (sh1L continuous_unitMaxwellian (-τ / κ) (j_varpi_to_M (uH τ))))) (ι0_varpi w) +
      inner ℝ (shL continuous_halfMaxwellian (τ / κ)
        (QL niceW_h (c0 continuous_halfMaxwellian (R τ)))) (ι0_varpi w) := rfl

private lemma cont_div (κ : ℝ) : Continuous fun τ : ℝ => τ / κ := by fun_prop

/-! ### 2. Properties of `aFull` and `f_ϖ1_of_R`, `f_ϖ0_of_R` -/

/-- `f_ϖ1_of_R` and `f_ϖ0_of_R` lie in `L²([0, t])` whenever `R ∈ L²([0, t], H_ϖ^1)`. -/
theorem memLp_forcings_of_R
    (κ t : ℝ) (hκ : 0 < κ) (ht : 0 < t)
    (R : ℝ → Hvarpi1) (hR : MemLp R 2 (volume.restrict (Set.Icc (0 : ℝ) t))) :
    MemLp (f_ϖ1_of_R κ R) 2 (volume.restrict (Set.Icc (0 : ℝ) t)) ∧
    MemLp (f_ϖ0_of_R κ R) 2 (volume.restrict (Set.Icc (0 : ℝ) t)) := by
  have _ := hκ -- `0 < κ` and `0 < t` are not needed here
  have _ := ht
  constructor
  · have h1 := memLp_sh1L continuous_halfMaxwellian (cont_div κ) hR
    have h2 := memLp_dual (E := Vvarpi1) (H := Hvarpi1) ι_varpi h1
    exact h2
  · have h1 := memLp_shL continuous_halfMaxwellian (cont_div κ)
      ((c0 continuous_halfMaxwellian).comp_memLp' hR)
    have h2 := memLp_dual (E := Vvarpi) (H := Hvarpi) ι0_varpi h1
    exact h2

/-- `aFull` is time-measurable, bounded, and Gårding-coercive on `(V_ϖ, H_ϖ)` for `0 < κ ≤ κ₀`. -/
theorem aFull_measurable_bounded_garding
    {G κ t : ℝ} (hG : 0 ≤ G) (hκ : 0 < κ)
    (hκ0 : κ ≤ (1 + 4 * (7 * (Cb * G)) + 4 * (Cb * G * Cs) + 3 * (7 * (Cb * G) * (1 + Cp)) / bM)⁻¹)
    (ht : 0 < t) (g : ℝ → Vec3 → Vec3 → ℝ)
    (hgc : Continuous (fun p : ℝ × Vec3 × Vec3 => g p.1 p.2.1 p.2.2))
    (hgb : ∀ s ∈ Set.Icc (0 : ℝ) t, ∀ x v : Vec3, (1 + norm3 v) ^ 4 * |g s x v| ≤ G) :
    let hG0 : ∀ τ, GB G (g (clampT t (t - τ))) := fun τ =>
      gb_of_continuous hgc (clampT t (t - τ)) (hgb (clampT t (t - τ)) (clampT_mem ht (t - τ)))
    ∃ M α ω : ℝ, 0 ≤ M ∧ 0 < α ∧
      (∀ u w : Vvarpi, Measurable (fun τ => aFull κ (hG0 τ) (-τ / κ) u w)) ∧
      (∀ τ ∈ Set.Icc (0 : ℝ) t, ∀ u w : Vvarpi, |aFull κ (hG0 τ) (-τ / κ) u w| ≤ M * ‖u‖ * ‖w‖) ∧
      (∀ τ ∈ Set.Icc (0 : ℝ) t, ∀ u : Vvarpi,
        α * ‖u‖ ^ 2 ≤ aFull κ (hG0 τ) (-τ / κ) u u + ω * ‖ι0_varpi u‖ ^ 2) := by
  intro hG0
  have hCb := Cb_nn
  have hCp := Cp_nn
  have hCs := Cs_nn
  have hCL := CL_nn
  have hCh := Ch_pos
  have k1 : 0 < κ⁻¹ := inv_pos.mpr hκ
  have k2 : 0 < (κ ^ 2)⁻¹ := by positivity
  obtain ⟨s1, _, _⟩ := small_kappa (X₁ := 7 * (Cb * G)) (X₃ := Cb * G * Cs)
    (D := 7 * (Cb * G) * (1 + Cp)) (by positivity) (by positivity) (by positivity) bM_pos hκ hκ0
  have s2 : κ⁻¹ * (Cb * G) ≤ (κ ^ 2)⁻¹ * (1 / 4) := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ k1.le) s1
    nlinarith [mul_nonneg hCb hG]
  have hcV := continuous_freq_mul_halfMaxwellian
  refine ⟨(κ ^ 2)⁻¹ * CL + κ⁻¹ * (Cb * G), (κ ^ 2)⁻¹ * (1 / 4), (κ ^ 2)⁻¹ * Ch, by positivity,
    by positivity, fun u w => ?_, fun τ _ u w => ?_, fun τ _ u => ?_⟩
  · have hs : ∀ u : Vvarpi, Continuous fun τ : ℝ => shL hcV (-τ / κ) u := fun u =>
      (shL_continuous hcV u).comp (continuous_shearTime κ)
    simp only [aFull_apply]
    exact ((meas_lF collW_h (hs u) (hs w)).const_mul _).sub
      ((meas_pF collW_h hG0 (measurable_clamped t hgc) (hs u) (hs w)).const_mul _)
  · have h1 := lF_le collW_h (shL hcV (-τ / κ) u) (shL hcV (-τ / κ) w)
    have h2 := pF_le collW_h (hG0 τ) (shL hcV (-τ / κ) u) (shL hcV (-τ / κ) w)
    rw [shL_norm, shL_norm] at h1 h2
    rw [aFull_apply]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos k1, abs_of_pos k2]
    have m1 := mul_le_mul_of_nonneg_left h1 k2.le
    have m2 := mul_le_mul_of_nonneg_left h2 k1.le
    linarith
  · have h1 := Ch_spec (shL hcV (-τ / κ) u)
    have h2 := (abs_le.mp (pF_le collW_h (hG0 τ) (shL hcV (-τ / κ) u) (shL hcV (-τ / κ) u))).2
    have h3 := int_M_le (q := shL hcV (-τ / κ) u) (q' := ι0_varpi (shL hcV (-τ / κ) u)) (ι0_coe _)
    rw [ι0_sh, shL_norm] at h3
    rw [shL_norm] at h1 h2
    rw [aFull_apply]
    have m1 := mul_le_mul_of_nonneg_left (h1.trans' (sub_le_sub_left
      (mul_le_mul_of_nonneg_left h3 hCh.le) _)) k2.le
    have m2 := mul_le_mul_of_nonneg_left h2 k1.le
    have m3 := mul_le_mul_of_nonneg_right s2 (sq_nonneg ‖u‖)
    linarith

/-! ### 3. The projected weak equation -/

/-- The Sobolev form tested with `f` is `aFull` tested with `(1 - Δ_x) f`. -/
private lemma aW_sE_eq {G : ℝ} {g : Vec3 → Vec3 → ℝ} (κ : ℝ) (hg : GB G g)
    (hgj : ∀ j, GB G (gradX g j)) (hgC : ∀ v, ContDiff ℝ 1 (fun x : Vec3 => g x v)) (c : ℝ)
    (u : Vvarpi1) (f : SmoothCore) (hf : ContDiff ℝ 2 f.fn) :
    aFull κ hg c (c0 continuous_freq_mul_halfMaxwellian u)
      (eL continuous_freq_mul_halfMaxwellian f hf) =
    aW collW_h κ hg hgj c u (sE _ continuous_freq_mul_halfMaxwellian f) := by
  have h := form0_sE_eq collW_h κ hg hgj hgC (sh1L continuous_freq_mul_halfMaxwellian c u)
    (coreShift c f) (coreShift_c2 c f hf)
  rw [aFull_apply, eL_shift, aW_apply, sh1L_sE]
  exact h.symm

/-- The full form tested with `w - Φ_c P* Φ_{-c} w` is the projected form of `Φ_c Q Φ_{-c} u`. -/
private lemma aFull_psi {G : ℝ} {g : Vec3 → Vec3 → ℝ} (κ : ℝ) (hg : GB G g) (r : ℝ)
    (uV : ℝ → Vvarpi1) (w : Vvarpi) :
    aFull κ hg (-r / κ) (c0 continuous_freq_mul_halfMaxwellian (uV r)) (psiC w (r / κ)) =
      aP κ hg (-r / κ) (qV_of_uV κ uV r) w := by
  have hcV := continuous_freq_mul_halfMaxwellian
  have e1 : shL hcV (-r / κ) (qV_of_uV κ uV r) =
      QL niceW_freqh (shL hcV (-r / κ) (c0 hcV (uV r))) := by
    unfold qV_of_uV
    rw [neg_div, shL_neg_cancel]
  rw [aFull_apply, aP_apply, e1, neg_div, sh_psiC]
  exact form_Q κ hg _ _

private lemma qH_pair (κ : ℝ) (uH : ℝ → Hvarpi1) (r : ℝ) (w : Vvarpi) :
    inner ℝ (c0 continuous_halfMaxwellian (uH r)) (ι0_varpi (psiC w (r / κ))) =
      inner ℝ (qH_of_uH κ uH r) (ι0_varpi w) := by
  unfold qH_of_uH
  rw [neg_div, adj_shQ]

private lemma f0_psi (κ : ℝ) (R : ℝ → Hvarpi1) (r : ℝ) (w : Vvarpi) :
    f_ϖ0_of_R κ R r (psiC w (r / κ)) =
      inner ℝ (shL continuous_halfMaxwellian (r / κ)
        (QL niceW_h (c0 continuous_halfMaxwellian (R r)))) (ι0_varpi w) := by
  rw [f0_apply, ← adj_shQ, shL_neg_cancel]

/-! #### Regularity of the forcing and of the projected traces -/

private lemma fq_memLp {κ t : ℝ} {uH R : ℝ → Hvarpi1}
    (hR : MemLp R 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    (huH : MemLp uH 2 (volume.restrict (Set.Icc (0 : ℝ) t))) :
    MemLp (f_q_of_sol_R κ uH R) 2 (volume.restrict (Set.Icc (0 : ℝ) t)) := by
  have hc := continuous_halfMaxwellian
  have h1 := memLp_shL hc (cont_div κ) (commL.comp_memLp'
    (memLp_sh1L continuous_unitMaxwellian (continuous_shearTime κ) (j_varpi_to_M.comp_memLp' huH)))
  have h2 := memLp_shL hc (cont_div κ) ((QL niceW_h).comp_memLp' ((c0 hc).comp_memLp' hR))
  have h3 := (memLp_dual (E := Vvarpi) (H := Hvarpi) ι0_varpi h1).const_smul κ⁻¹
  exact h3.add (memLp_dual (E := Vvarpi) (H := Hvarpi) ι0_varpi h2)

private lemma qV_memLp {κ t : ℝ} {uV : ℝ → Vvarpi1}
    (huV : MemLp uV 2 (volume.restrict (Set.Icc (0 : ℝ) t))) :
    MemLp (qV_of_uV κ uV) 2 (volume.restrict (Set.Icc (0 : ℝ) t)) := by
  have hcV := continuous_freq_mul_halfMaxwellian
  have h1 := memLp_shL hcV (continuous_shearTime κ) ((c0 hcV).comp_memLp' huV)
  exact memLp_shL hcV (cont_div κ) ((QL niceW_freqh).comp_memLp' h1)

private lemma qH_contOn {κ t : ℝ} {uH : ℝ → Hvarpi1} (huH : ContinuousOn uH (Set.Icc (0 : ℝ) t)) :
    ContinuousOn (qH_of_uH κ uH) (Set.Icc (0 : ℝ) t) := by
  have hc := continuous_halfMaxwellian
  have h1 := contOn_shL hc (continuous_shearTime κ) ((c0 hc).continuous.comp_continuousOn huH)
  exact contOn_shL hc (cont_div κ) ((QL niceW_h).continuous.comp_continuousOn h1)

private lemma qH_zero (κ : ℝ) {uH : ℝ → Hvarpi1} {u₀ : Hvarpi1} (hu0 : uH 0 = u₀) :
    qH_of_uH κ uH 0 = QL niceW_h (c0 continuous_halfMaxwellian u₀) := by
  unfold qH_of_uH
  rw [neg_zero, zero_div, shL_zero, shL_zero, hu0]

private lemma ι0_qV (κ : ℝ) {uH : ℝ → Hvarpi1} {uV : ℝ → Vvarpi1} {τ : ℝ}
    (h : ι_varpi (uV τ) = uH τ) : ι0_varpi (qV_of_uV κ uV τ) = qH_of_uH κ uH τ := by
  unfold qV_of_uV qH_of_uH
  rw [ι0_sh, ι0_Q, ι0_sh, ι0_c0, h]

private lemma dPS_pair (u : Hvarpi1) (f : SmoothCore) (c : ℝ) :
    inner ℝ (c0 continuous_halfMaxwellian u) (ι0_varpi (dPS f c)) =
      -inner ℝ (shL continuous_halfMaxwellian c
        (commL (sh1L continuous_unitMaxwellian (-c) (j_varpi_to_M u))))
        (ι0_varpi (c0 continuous_freq_mul_halfMaxwellian
          (sE _ continuous_freq_mul_halfMaxwellian f))) := by
  have hc := continuous_halfMaxwellian
  have hcV := continuous_freq_mul_halfMaxwellian
  have h := comm_term (sh1L hc (-c) u) (coreShift (-c) f)
  have e1 : ∀ j : Fin 3, inner ℝ (c0 hc u) (ι0_varpi
      (shL hcV c (DS j (shL hcV (-c) (cG hcV j (sE _ hcV f)))))) =
      inner ℝ (c0 hc (sh1L hc (-c) u))
        (ι0_varpi (DS j (cG hcV j (sE _ hcV (coreShift (-c) f))))) := fun j => by
    rw [ι0_sh, c0_sh, shL_inner hc (-c), neg_neg, ← sh1L_sE, cG_sh]
  have e2 : c0 hcV (sE _ hcV (coreShift (-c) f)) = shL hcV (-c) (c0 hcV (sE _ hcV f)) := by
    rw [← sh1L_sE, c0_sh]
  unfold dPS
  rw [map_sum, inner_sum, Finset.sum_congr rfl fun j _ => e1 j, h, j_sh, e2, ι0_sh, shL_inner hc c]

/-! #### The test curve -/

private lemma psi_deriv (f : SmoothCore) (κ r : ℝ) :
    HasDerivAt (fun r : ℝ => psiC (c0 continuous_freq_mul_halfMaxwellian
      (sE _ continuous_freq_mul_halfMaxwellian f)) (r / κ)) (-(κ⁻¹ • dPS f (r / κ))) r := by
  have h3 : HasDerivAt (fun r : ℝ => r / κ) κ⁻¹ r := by
    simpa using (hasDerivAt_id r).div_const κ
  have h4 := (PS_deriv f (r / κ)).scomp r h3
  exact h4.const_sub _

private lemma psi_cont (f : SmoothCore) (κ : ℝ) :
    Continuous (fun r : ℝ => psiC (c0 continuous_freq_mul_halfMaxwellian
      (sE _ continuous_freq_mul_halfMaxwellian f)) (r / κ)) :=
  continuous_iff_continuousAt.mpr fun r => (psi_deriv f κ r).continuousAt

private lemma psi'_cont (f : SmoothCore) (κ : ℝ) :
    Continuous (fun r : ℝ => -(κ⁻¹ • dPS f (r / κ))) := by
  have h1 := (dPS_continuous f).comp (cont_div κ)
  exact (h1.const_smul κ⁻¹).neg

/-- The derivative of the test produces the commutator part of the projected forcing. -/
private lemma deriv_term (κ : ℝ) (uH R : ℝ → Hvarpi1) (f : SmoothCore) (r : ℝ) :
    inner ℝ (c0 continuous_halfMaxwellian (uH r)) (ι0_varpi (-(κ⁻¹ • dPS f (r / κ)))) =
      f_q_of_sol_R κ uH R r (c0 continuous_freq_mul_halfMaxwellian
        (sE _ continuous_freq_mul_halfMaxwellian f)) -
      f_ϖ0_of_R κ R r (psiC (c0 continuous_freq_mul_halfMaxwellian
        (sE _ continuous_freq_mul_halfMaxwellian f)) (r / κ)) := by
  have h := dPS_pair (uH r) f (r / κ)
  rw [f0_psi, fq_apply, add_sub_cancel_right, map_neg, map_smul, inner_neg_right,
    real_inner_smul_right, h, neg_div, mul_neg, neg_neg]

/-! #### The zero-order weak equation -/

private lemma pair_eL (u : Hvarpi1) (f : SmoothCore) (hf : ContDiff ℝ 2 f.fn) :
    inner ℝ (c0 continuous_halfMaxwellian u) (ι0_varpi (eL continuous_freq_mul_halfMaxwellian f hf)) =
      inner ℝ u (ι_varpi (sE _ continuous_freq_mul_halfMaxwellian f)) := by
  rw [ι0_eL, ι_varpi_sE, inner_sE_eq continuous_halfMaxwellian halfMaxwellian_pos]

private lemma f0_eL (κ : ℝ) (R : ℝ → Hvarpi1) (r : ℝ) (f : SmoothCore) (hf : ContDiff ℝ 2 f.fn) :
    f_ϖ0_of_R κ R r (eL continuous_freq_mul_halfMaxwellian f hf) =
      f_ϖ1_of_R κ R r (sE _ continuous_freq_mul_halfMaxwellian f) := by
  rw [f0_apply, f1_apply, ← c0_sh, pair_eL]

section weak

variable {G κ t : ℝ} {γ : ℝ → Vec3 → Vec3 → ℝ} (hG0 : ∀ r, GB G (γ r)) {R uH : ℝ → Hvarpi1}
  {uV : ℝ → Vvarpi1}
  (L_full : CitedLionsHilbertTriple Vvarpi Hvarpi ι0_varpi t
    (fun τ => aFull κ (hG0 τ) (-τ / κ)) (f_ϖ0_of_R κ R))

include L_full in
/-- The zero-order weak equation for `(c0 ∘ uH, c0 ∘ uV)`. -/
private lemma weak_zero (hGj : ∀ r j, GB G (gradX (γ r) j))
    (hgC : ∀ r v, ContDiff ℝ 1 (fun x : Vec3 => γ r x v))
    (huV : MemLp uV 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    (huWeak : ∀ w : Vvarpi1, ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
      inner ℝ (uH τ₂) (ι_varpi w) - inner ℝ (uH τ₁) (ι_varpi w) +
        ∫ r in Set.Icc τ₁ τ₂, aW collW_h κ (hG0 r) (hGj r) (-r / κ) (uV r) w =
        ∫ r in Set.Icc τ₁ τ₂, f_ϖ1_of_R κ R r w)
    (w : Vvarpi) (τ₁ τ₂ : ℝ) (h1 : 0 ≤ τ₁) (h12 : τ₁ ≤ τ₂) (h2 : τ₂ ≤ t) :
    inner ℝ (c0 continuous_halfMaxwellian (uH τ₂)) (ι0_varpi w) -
      inner ℝ (c0 continuous_halfMaxwellian (uH τ₁)) (ι0_varpi w) +
      ∫ r in Set.Icc τ₁ τ₂,
        aFull κ (hG0 r) (-r / κ) (c0 continuous_freq_mul_halfMaxwellian (uV r)) w =
      ∫ r in Set.Icc τ₁ τ₂, f_ϖ0_of_R κ R r w := by
  have hcV := continuous_freq_mul_halfMaxwellian
  have hsc : SecondCountableTopology Vvarpi := secondCountable_HW _ hcV
  have huV0 := (c0 hcV).comp_memLp' huV
  obtain ⟨Λ, hΛ⟩ := exists_defect ι0_varpi _ L_full.haMeas L_full.hM L_full.haBound
    L_full.hfMemLp huV0 (c0 continuous_halfMaxwellian (uH τ₁)) (c0 continuous_halfMaxwellian (uH τ₂))
    h1 h2
  have hz : Λ = 0 := fn_zero_of_eL hcV freqh_pos Λ fun f hf => by
    have h3 := huWeak (sE _ hcV f) τ₁ τ₂ h1 h12 h2
    rw [hΛ, pair_eL, pair_eL, sub_eq_zero]
    simp only [f0_eL]
    rw [← h3]
    refine congrArg₂ (· + ·) rfl (integral_congr_ae (ae_of_all _ fun r => ?_))
    exact aW_sE_eq κ (hG0 r) (hGj r) (hgC r) (-r / κ) (uV r) f hf
  have h4 := hΛ w
  rw [hz] at h4
  exact sub_eq_zero.mp h4.symm

include L_full in
/-- The projected weak equation tested on the smooth core. -/
private lemma weak_core (hR : MemLp R 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    (huV : MemLp uV 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    (huH : ContinuousOn uH (Set.Icc (0 : ℝ) t))
    (huHL : MemLp uH 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    (hW0 : ∀ w : Vvarpi, ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
      inner ℝ (c0 continuous_halfMaxwellian (uH τ₂)) (ι0_varpi w) -
        inner ℝ (c0 continuous_halfMaxwellian (uH τ₁)) (ι0_varpi w) +
        ∫ r in Set.Icc τ₁ τ₂,
          aFull κ (hG0 r) (-r / κ) (c0 continuous_freq_mul_halfMaxwellian (uV r)) w =
        ∫ r in Set.Icc τ₁ τ₂, f_ϖ0_of_R κ R r w)
    (f : SmoothCore) (w : Vvarpi) (hw : w = c0 continuous_freq_mul_halfMaxwellian
      (sE _ continuous_freq_mul_halfMaxwellian f))
    (τ₁ τ₂ : ℝ) (h1 : 0 ≤ τ₁) (h12 : τ₁ ≤ τ₂) (h2 : τ₂ ≤ t) :
    inner ℝ (qH_of_uH κ uH τ₂) (ι0_varpi w) - inner ℝ (qH_of_uH κ uH τ₁) (ι0_varpi w) +
      ∫ r in Set.Icc τ₁ τ₂, aP κ (hG0 r) (-r / κ) (qV_of_uV κ uV r) w =
      ∫ r in Set.Icc τ₁ τ₂, f_q_of_sol_R κ uH R r w := by
  have hcV := continuous_freq_mul_halfMaxwellian
  have hsc : SecondCountableTopology Vvarpi := secondCountable_HW _ hcV
  have huH0 := (c0 continuous_halfMaxwellian).continuous.comp_continuousOn huH
  have huV0 := (c0 hcV).comp_memLp' huV
  have hD : ∀ r, HasDerivAt (fun r : ℝ => psiC w (r / κ)) (-(κ⁻¹ • dPS f (r / κ))) r := fun r => by
    rw [hw]; exact psi_deriv f κ r
  have hψ : AEStronglyMeasurable (fun r : ℝ => psiC w (r / κ))
      (volume.restrict (Set.Icc (0 : ℝ) t)) := by
    rw [hw]; exact (psi_cont f κ).aestronglyMeasurable
  have e3 : ∀ r, inner ℝ (c0 continuous_halfMaxwellian (uH r)) (ι0_varpi (-(κ⁻¹ • dPS f (r / κ)))) =
      f_q_of_sol_R κ uH R r w - f_ϖ0_of_R κ R r (psiC w (r / κ)) := fun r => by
    rw [hw]; exact deriv_term κ uH R f r
  have hB := fun r : ℝ => psiC_norm w (r / κ)
  have hIF := intOn_dual L_full.hfMemLp hψ hB
  have hIA := intOn_form _ L_full.haMeas L_full.hM L_full.haBound huV0 hψ hB
  have key := citedLions_weak_sol_time_dependent_test L_full _ _ huV0 huH0 hW0 _ _
    (fun r _ => hD r) (psi'_cont f κ).continuousOn hIA hIF τ₁ τ₂ h1 h12 h2
  have hsub : Set.Icc τ₁ τ₂ ⊆ Set.Icc (0 : ℝ) t := Set.Icc_subset_Icc h1 h2
  have hIq := intOn_dual (fq_memLp (κ := κ) hR huHL) (w := fun _ => w) aestronglyMeasurable_const
    (fun _ => le_rfl)
  have e4 := integral_sub (hIq.mono_set hsub) (hIF.mono_set hsub)
  rw [← qH_pair, ← qH_pair]
  simp only [← aFull_psi]
  refine key.trans ?_
  simp only [Function.comp_apply, e3]
  rw [e4, sub_add_cancel]

end weak

/-- The projected weak equation. Let `(uH, uV)` be a `(V_ϖ^1, H_ϖ^1)` weak solution for the form `aW collW_h` and the
forcing `f_ϖ1_of_R κ R` with initial datum `u₀`. Assume Lions' theorem for `aFull` in the form of a
`CitedLionsHilbertTriple` (used in `citedLions_weak_sol_time_dependent_test`). Then the projected pair
`(qH_of_uH κ uH, qV_of_uV κ uV)` satisfies:
1. `MemLp (f_q_of_sol_R κ uH R) 2`,
2. `MemLp (qV_of_uV κ uV) 2`, `ContinuousOn (qH_of_uH κ uH) [0, t]`,
   `qH_of_uH κ uH 0 = QL niceW_h (c0 continuous_halfMaxwellian u₀)`,
   `ι0_varpi (qV_of_uV κ uV τ) = qH_of_uH κ uH τ` a.e.,
3. the weak equation with form `aP κ (hG0 r) (-r / κ)` and forcing `f_q_of_sol_R κ uH R`
   for all `w : Vvarpi` and all `0 ≤ τ₁ ≤ τ₂ ≤ t`. -/
theorem projected_Q_weak_eq_of_Hvarpi1_weak_sol
    {G κ t : ℝ} (hG : 0 ≤ G) (hκ : 0 < κ) (ht : 0 < t)
    (g : ℝ → Vec3 → Vec3 → ℝ)
    (hgc : Continuous (fun p : ℝ × Vec3 × Vec3 => g p.1 p.2.1 p.2.2))
    (hgcd : ∀ s v, ContDiff ℝ 1 (fun x : Vec3 => g s x v))
    (hgjc : ∀ j : Fin 3, Continuous (fun p : ℝ × Vec3 × Vec3 => gradX (g p.1) j p.2.1 p.2.2))
    (hgb : ∀ s ∈ Set.Icc (0 : ℝ) t, ∀ x v : Vec3, (1 + norm3 v) ^ 4 * |g s x v| ≤ G)
    (hgjb : ∀ s ∈ Set.Icc (0 : ℝ) t, ∀ j : Fin 3, ∀ x v : Vec3,
      (1 + norm3 v) ^ 4 * |gradX (g s) j x v| ≤ G)
    (u₀ : Hvarpi1) (R : ℝ → Hvarpi1)
    (hR : MemLp R 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    (L_full : CitedLionsHilbertTriple Vvarpi Hvarpi ι0_varpi t
      (fun τ => aFull κ
        (gb_of_continuous hgc (clampT t (t - τ)) (hgb (clampT t (t - τ)) (clampT_mem ht (t - τ))))
        (-τ / κ))
      (f_ϖ0_of_R κ R))
    (uH : ℝ → Hvarpi1) (uV : ℝ → Vvarpi1)
    (huV : MemLp uV 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    (huH : ContinuousOn uH (Set.Icc (0 : ℝ) t))
    (hu0 : uH 0 = u₀)
    (huCompat : ∀ᵐ τ ∂(volume.restrict (Set.Icc (0 : ℝ) t)), ι_varpi (uV τ) = uH τ)
    (huWeak : ∀ w : Vvarpi1, ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
      inner ℝ (uH τ₂) (ι_varpi w) - inner ℝ (uH τ₁) (ι_varpi w) +
        ∫ r in Set.Icc τ₁ τ₂,
          aW collW_h κ
            (gb_of_continuous hgc (clampT t (t - r)) (hgb (clampT t (t - r)) (clampT_mem ht (t - r))))
            (fun j => gb_of_continuous (g := fun s => gradX (g s) j) (hgjc j) (clampT t (t - r))
              (hgjb (clampT t (t - r)) (clampT_mem ht (t - r)) j))
            (-r / κ) (uV r) w =
        ∫ r in Set.Icc τ₁ τ₂, f_ϖ1_of_R κ R r w) :
    MemLp (f_q_of_sol_R κ uH R) 2 (volume.restrict (Set.Icc (0 : ℝ) t)) ∧
    MemLp (qV_of_uV κ uV) 2 (volume.restrict (Set.Icc (0 : ℝ) t)) ∧
    ContinuousOn (qH_of_uH κ uH) (Set.Icc (0 : ℝ) t) ∧
    qH_of_uH κ uH 0 = QL niceW_h (c0 continuous_halfMaxwellian u₀) ∧
    (∀ᵐ τ ∂(volume.restrict (Set.Icc (0 : ℝ) t)), ι0_varpi (qV_of_uV κ uV τ) = qH_of_uH κ uH τ) ∧
    (∀ w : Vvarpi, ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
      inner ℝ (qH_of_uH κ uH τ₂) (ι0_varpi w) - inner ℝ (qH_of_uH κ uH τ₁) (ι0_varpi w) +
        ∫ r in Set.Icc τ₁ τ₂,
          aP κ
            (gb_of_continuous hgc (clampT t (t - r)) (hgb (clampT t (t - r)) (clampT_mem ht (t - r))))
            (-r / κ) (qV_of_uV κ uV r) w =
        ∫ r in Set.Icc τ₁ τ₂, f_q_of_sol_R κ uH R r w) := by
  have _ := hG -- `0 ≤ G` also follows from the bounds
  have hcV := continuous_freq_mul_halfMaxwellian
  have hsc : SecondCountableTopology Vvarpi := secondCountable_HW _ hcV
  have hG0 : ∀ r, GB G (g (clampT t (t - r))) := fun r =>
    gb_of_continuous hgc (clampT t (t - r)) (hgb (clampT t (t - r)) (clampT_mem ht (t - r)))
  have hGj : ∀ r j, GB G (gradX (g (clampT t (t - r))) j) := fun r j =>
    gb_of_continuous (g := fun s => gradX (g s) j) (hgjc j) (clampT t (t - r))
      (hgjb (clampT t (t - r)) (clampT_mem ht (t - r)) j)
  have huHL : MemLp uH 2 (volume.restrict (Set.Icc (0 : ℝ) t)) :=
    (ι_varpi.comp_memLp' huV).ae_eq huCompat
  -- 1. the forcing, 2. the projected traces
  have hfq : MemLp (f_q_of_sol_R κ uH R) 2 (volume.restrict (Set.Icc (0 : ℝ) t)) :=
    fq_memLp hR huHL
  have hqV : MemLp (qV_of_uV κ uV) 2 (volume.restrict (Set.Icc (0 : ℝ) t)) := qV_memLp huV
  refine ⟨hfq, hqV, qH_contOn huH, qH_zero κ hu0, huCompat.mono fun τ hτ => ι0_qV κ hτ, ?_⟩
  -- 3a. the zero-order weak equation
  have hW0 := weak_zero hG0 L_full hGj (fun r => hgcd _) huV huWeak
  -- 3b. the projected weak equation on the smooth core
  have hWc := weak_core hG0 L_full hR huV huH huHL hW0
  -- 3c. density of the smooth core
  intro w τ₁ τ₂ h1 h12 h2
  have hCb := Cb_nn
  have hCs := Cs_nn
  have hCL := CL_nn
  obtain ⟨Λ, hΛ⟩ := exists_defect ι0_varpi (fun r => aP κ (hG0 r) (-r / κ))
    (M := (κ ^ 2)⁻¹ * CL + κ⁻¹ * (Cb * G * Cs))
    (fun u w => meas_form2 κ hG0 (measurable_clamped t hgc) u w) (by positivity)
    (fun τ _ u w => by rw [mul_assoc]; exact aP_le hκ (hG0 τ) (-τ / κ) u w)
    hfq hqV (qH_of_uH κ uH τ₁) (qH_of_uH κ uH τ₂) h1 h2
  have hz : Λ = 0 := fn_zero_of_core hcV Λ fun f _ => by
    rw [hΛ, sub_eq_zero]
    exact hWc f _ rfl τ₁ τ₂ h1 h12 h2
  have h4 := hΛ w
  rw [hz] at h4
  exact sub_eq_zero.mp h4.symm

/-! ### 4. Bounds for the source pairings -/

private lemma young_VM {a : HM1} {q : VM1} {θ : ℝ} (hθ : 0 < θ) :
    2 * inner ℝ a (ι_M q) ≤ θ * ‖q‖ ^ 2 + θ⁻¹ * ‖hm1ToVMDual1 a‖ ^ 2 := by
  refine young_HM1 (a' := (hm1ToVMDual1 a).1) ?_ (fun j => ?_) hθ
  · unfold hm1ToVMDual1
    exact hw1Embed_comp0 _ _ _ _ _ _ a
  · unfold hm1ToVMDual1
    exact hw1Embed_compG _ _ _ _ _ _ a j

private lemma young_Vϖ {b : Hvarpi} {q : Vvarpi} {θ : ℝ} (hθ : 0 < θ) :
    2 * inner ℝ b (ι0_varpi q) ≤ θ * ‖q‖ ^ 2 + θ⁻¹ * ‖hvarpiToVvarpiDual b‖ ^ 2 := by
  refine young_HW continuous_halfMaxwellian halfMaxwellian_pos ?_ (ι0_coe q) hθ
  unfold hvarpiToVvarpiDual
  exact lpEmbed_coe _ _ _ _ _ _ b

private lemma pair_M_abs {κ b_coer N : ℝ} (hκ : 0 < κ) (hb : 0 < b_coer) (a : HM1) (z : VM1)
    (hN : ‖ι_M z‖ = N) : 2 * inner ℝ a (ι_M z) ≤ N ^ 2 + ‖P1L niceW_M a‖ ^ 2 +
      (b_coer / (2 * κ ^ 2)) * ‖Q1L niceW_freqM z‖ ^ 2 +
      (2 * κ ^ 2 / b_coer) * ‖hm1ToVMDual1 (Q1L niceW_M a)‖ ^ 2 := by
  have hθ : 0 < b_coer / (2 * κ ^ 2) := by positivity
  have h1 := two_inner_le (P1L niceW_M a) (ι_M z)
  have h2 := young_VM (a := Q1L niceW_M a) (q := Q1L niceW_freqM z) hθ
  rw [inv_div, ι_M_Q] at h2
  rw [hN] at h1
  rw [inner_split a (ι_M z)]
  linarith

/-- The `H_M^1` pairing of the source with `ϖ u`. -/
private lemma pair_M {κ b_coer : ℝ} (hκ : 0 < κ) (hb : 0 < b_coer) (R : ℝ → Hvarpi1)
    {uH : ℝ → Hvarpi1} {uV : ℝ → Vvarpi1} {r : ℝ} (hr : ι_varpi (uV r) = uH r) :
    2 * f_ϖ1_of_R κ R r (mulV1 (jV_varpi_to_M (uV r))) ≤
      ‖j_varpi_to_M (uH r)‖ ^ 2 + ‖P1L niceW_M (j_varpi_to_M (R r))‖ ^ 2 +
        (b_coer / (2 * κ ^ 2)) *
          ‖Q1L niceW_freqM (sh1L continuous_freq_mul_unitMaxwellian (-r / κ)
            (jV_varpi_to_M (uV r)))‖ ^ 2 +
        (2 * κ ^ 2 / b_coer) * ‖hm1ToVMDual1 (Q1L niceW_M (j_varpi_to_M (R r)))‖ ^ 2 := by
  have e1 : f_ϖ1_of_R κ R r (mulV1 (jV_varpi_to_M (uV r))) = inner ℝ (j_varpi_to_M (R r))
      (ι_M (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) (jV_varpi_to_M (uV r)))) := by
    rw [f1_apply, inner_mulV1, j_sh, sh1L_inner, ι_M_sh, neg_div]
  have e2 : ‖ι_M (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) (jV_varpi_to_M (uV r)))‖ =
      ‖j_varpi_to_M (uH r)‖ := by
    rw [ι_M_sh, sh1L_norm, ι_M_jV, hr]
  rw [e1]
  exact pair_M_abs hκ hb _ _ e2

/-- The `H_ϖ` pairing of the projected forcing with `q`. -/
private lemma pair_ϖ {κ : ℝ} (hκ : 0 < κ) (uH R : ℝ → Hvarpi1) (r : ℝ) (q : Vvarpi) :
    2 * f_q_of_sol_R κ uH R r q ≤
      (C_p2_exact / κ) * Real.sqrt (‖q‖ ^ 2 * ‖j_varpi_to_M (uH r)‖ ^ 2) +
        (1 / (4 * κ ^ 2)) * ‖q‖ ^ 2 +
        4 * κ ^ 2 * ‖hvarpiToVvarpiDual (QL niceW_h (c0 continuous_halfMaxwellian (R r)))‖ ^ 2 := by
  have hc := continuous_halfMaxwellian
  rw [fq_apply]
  generalize j_varpi_to_M (uH r) = y
  generalize QL niceW_h (c0 continuous_halfMaxwellian (R r)) = b
  set s : ℝ := Real.sqrt (Classical.choose collisionFreq_lower_bound) with hs
  have hκi : 0 < κ⁻¹ := inv_pos.mpr hκ
  have h1 : inner ℝ (shL hc (r / κ) (commL (sh1L continuous_unitMaxwellian (-r / κ) y)))
      (ι0_varpi q) ≤ (‖commL‖ * ‖y‖) * (s⁻¹ * ‖q‖) := by
    refine (real_inner_le_norm _ _).trans ?_
    rw [shL_norm]
    have h2 := commL.le_opNorm (sh1L continuous_unitMaxwellian (-r / κ) y)
    rw [sh1L_norm] at h2
    exact mul_le_mul h2 (lpEmbed_ι0_norm q) (norm_nonneg _) (by positivity)
  have hθ : 0 < 1 / (4 * κ ^ 2) := by positivity
  have h3 := young_Vϖ (b := b) (q := shL continuous_freq_mul_halfMaxwellian (-(r / κ)) q) hθ
  rw [one_div, inv_inv, ← one_div, shL_norm, ι0_sh, ← shL_inner] at h3
  have e4 : Real.sqrt (‖q‖ ^ 2 * ‖y‖ ^ 2) = ‖q‖ * ‖y‖ := by
    rw [← mul_pow, Real.sqrt_sq (by positivity)]
  have e5 : C_p2_exact / κ * (‖q‖ * ‖y‖) = 2 * (κ⁻¹ * ((‖commL‖ * ‖y‖) * (s⁻¹ * ‖q‖))) := by
    unfold C_p2_exact
    rw [← hs]
    simp only [div_eq_mul_inv]
    ring
  have h5 := mul_le_mul_of_nonneg_left h1 hκi.le
  rw [e4, e5]
  linarith

/-- Bounds for the source pairings of a source `R : ℝ → Hvarpi1`: the `H_M^1` pairing, and the `H_ϖ` pairing of the
projected forcing with the constant `C_p2_exact = 2 * ‖commL‖ / √c₁`, in terms of the norms of `P R` and `Q R` in `HM1`,
`VMDual1` and `VvarpiDual`. -/
theorem physical_source_pairings_from_single_R
    (κ t b_coer : ℝ) (hκ : 0 < κ) (ht : 0 < t) (hb : 0 < b_coer)
    (R : ℝ → Hvarpi1) (hR : MemLp R 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    (uH : ℝ → Hvarpi1) (uV : ℝ → Vvarpi1)
    (huCompat : ∀ᵐ τ ∂(volume.restrict (Set.Icc (0 : ℝ) t)), ι_varpi (uV τ) = uH τ) :
    let srcPR : ℝ → ℝ := fun r => ‖P1L niceW_M (j_varpi_to_M (R r))‖ ^ 2
    let srcQR_VM : ℝ → ℝ := fun r => ‖hm1ToVMDual1 (Q1L niceW_M (j_varpi_to_M (R r)))‖ ^ 2
    let srcQR_Vvarpi : ℝ → ℝ := fun r =>
      ‖hvarpiToVvarpiDual (QL niceW_h (c0 continuous_halfMaxwellian (R r)))‖ ^ 2
    IntegrableOn srcPR (Set.Icc (0 : ℝ) t) ∧
    IntegrableOn srcQR_VM (Set.Icc (0 : ℝ) t) ∧
    IntegrableOn srcQR_Vvarpi (Set.Icc (0 : ℝ) t) ∧
    (∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) t)),
      2 * f_ϖ1_of_R κ R r (mulV1 (jV_varpi_to_M (uV r))) ≤
        ‖j_varpi_to_M (uH r)‖ ^ 2 + srcPR r +
          (b_coer / (2 * κ ^ 2)) *
            ‖Q1L niceW_freqM (sh1L continuous_freq_mul_unitMaxwellian (-r / κ)
              (jV_varpi_to_M (uV r)))‖ ^ 2 +
          (2 * κ ^ 2 / b_coer) * srcQR_VM r) ∧
    (∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) t)),
      2 * f_q_of_sol_R κ uH R r (qV_of_uV κ uV r) ≤
        (C_p2_exact / κ) * Real.sqrt (‖qV_of_uV κ uV r‖ ^ 2 * ‖j_varpi_to_M (uH r)‖ ^ 2) +
          (1 / (4 * κ ^ 2)) * ‖qV_of_uV κ uV r‖ ^ 2 + 4 * κ ^ 2 * srcQR_Vvarpi r) := by
  have _ := ht -- `0 < t` is not needed here
  intro srcPR srcQR_VM srcQR_Vvarpi
  have hc := continuous_halfMaxwellian
  refine ⟨intOn_sq hR ((P1L niceW_M).comp j_varpi_to_M),
    intOn_sq hR (hm1ToVMDual1.comp ((Q1L niceW_M).comp j_varpi_to_M)),
    intOn_sq hR (hvarpiToVvarpiDual.comp ((QL niceW_h).comp (c0 hc))),
    huCompat.mono fun r hr => pair_M hκ hb R hr,
    ae_of_all _ fun r => pair_ϖ hκ uH R r (qV_of_uV κ uV r)⟩

end HardSphereFluctuations.Lemma62.QProjection
