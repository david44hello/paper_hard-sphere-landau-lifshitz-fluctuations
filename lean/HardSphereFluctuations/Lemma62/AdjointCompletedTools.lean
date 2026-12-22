-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.AdjointCommon
public import HardSphereFluctuations.Lemma62.AdjointSpaces
public import HardSphereFluctuations.Lemma62.AdjointEnergySpaces
public import HardSphereFluctuations.Lemma62.AdjointOperators_Final
import Mathlib.Tactic

@[expose] public section

/-!
The duality pairings `(V_M')^1 × V_M^1 → ℝ` and `V_ϖ' × V_ϖ → ℝ`, the bounded projection `P : H_M^1 → V_M^1`,
and uniqueness for the two homogeneous weak equations in the energy class.
-/

namespace HardSphereFluctuations.Lemma62.CompletedTools

open scoped BigOperators ENNReal Topology
open MeasureTheory Set Filter
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Spaces
open HardSphereFluctuations.Lemma62.Operators HardSphereFluctuations.Lemma62.EnergySpaces

/-! ### 1. The `L²(W)` duality pairing between `HW (W / λ)` and `HW (λ W)` -/

section DualPair

private lemma cont_div_freq {W : Vec3 → ℝ} (hW : Continuous W) :
    Continuous (fun v : Vec3 => W v / collisionFreq v) :=
  hW.div continuous_collisionFreq (fun v => (collisionFreq_pos v).ne')

private lemma pos_div_freq {W : Vec3 → ℝ} (hWpos : ∀ v, 0 < W v) (v : Vec3) :
    0 < W v / collisionFreq v :=
  div_pos (hWpos v) (collisionFreq_pos v)

private lemma cont_mul_freq {W : Vec3 → ℝ} (hW : Continuous W) :
    Continuous (fun v : Vec3 => collisionFreq v * W v) :=
  continuous_collisionFreq.mul hW

private lemma pos_mul_freq {W : Vec3 → ℝ} (hWpos : ∀ v, 0 < W v) (v : Vec3) :
    0 < collisionFreq v * W v :=
  mul_pos (collisionFreq_pos v) (hWpos v)

lemma wcomp_invSqrtFreq (W : Vec3 → ℝ) (hW : Continuous W) (hWpos : ∀ v, 0 < W v) :
    WComp (fun v => W v / collisionFreq v) (phaseMeasureW W)
      (fun p => (Real.sqrt (collisionFreq p.2))⁻¹) id 1 where
  hρ := ((Real.continuous_sqrt.comp continuous_collisionFreq).comp continuous_snd).measurable.inv
  hΘ := ⟨measurable_id, by
    rw [Measure.map_id]
    exact (phaseMeasureW_ac W).trans (phM_ac (cont_div_freq hW) (pos_div_freq hWpos))⟩
  bound := fun f hf => by
    have hρm : Measurable (fun p : Vec3 × Vec3 =>
        ENNReal.ofReal (((Real.sqrt (collisionFreq p.2))⁻¹) ^ 2) * f p) :=
      ((((Real.continuous_sqrt.comp continuous_collisionFreq).comp
        continuous_snd).measurable.inv.pow_const 2).ennreal_ofReal).mul hf
    simp only [id_eq]
    rw [lintegral_phW hW _ hρm, lintegral_phW (cont_div_freq hW) _ hf, ENNReal.ofReal_one, one_mul]
    refine lintegral_mono fun p => ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (hWpos p.2).le]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) _
    rw [inv_pow, Real.sq_sqrt (collisionFreq_pos p.2).le, div_eq_mul_inv]

lemma wcomp_sqrtFreq (W : Vec3 → ℝ) (hW : Continuous W) (hWpos : ∀ v, 0 < W v) :
    WComp (fun v => collisionFreq v * W v) (phaseMeasureW W)
      (fun p => Real.sqrt (collisionFreq p.2)) id 1 where
  hρ := ((Real.continuous_sqrt.comp continuous_collisionFreq).comp continuous_snd).measurable
  hΘ := ⟨measurable_id, by
    rw [Measure.map_id]
    exact (phaseMeasureW_ac W).trans (phM_ac (cont_mul_freq hW) (pos_mul_freq hWpos))⟩
  bound := fun f hf => by
    have hρm : Measurable (fun p : Vec3 × Vec3 =>
        ENNReal.ofReal ((Real.sqrt (collisionFreq p.2)) ^ 2) * f p) :=
      ((((Real.continuous_sqrt.comp continuous_collisionFreq).comp
        continuous_snd).measurable.pow_const 2).ennreal_ofReal).mul hf
    simp only [id_eq]
    rw [lintegral_phW hW _ hρm, lintegral_phW (cont_mul_freq hW) _ hf, ENNReal.ofReal_one, one_mul]
    refine lintegral_mono fun p => ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (hWpos p.2).le]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) _
    rw [Real.sq_sqrt (collisionFreq_pos p.2).le, mul_comm]

/-- Isometric multiplier `ξ ↦ λ^{-1/2} ξ` from `HW (W / λ)` into `HW W`. -/
noncomputable def mulInvSqrtFreq (W : Vec3 → ℝ) (hW : Continuous W) (hWpos : ∀ v, 0 < W v) :
    HW (fun v => W v / collisionFreq v) →L[ℝ] HW W :=
  wcompL (wcomp_invSqrtFreq W hW hWpos)

/-- Isometric multiplier `v ↦ λ^{1/2} v` from `HW (λ W)` into `HW W`. -/
noncomputable def mulSqrtFreq (W : Vec3 → ℝ) (hW : Continuous W) (hWpos : ∀ v, 0 < W v) :
    HW (fun v => collisionFreq v * W v) →L[ℝ] HW W :=
  wcompL (wcomp_sqrtFreq W hW hWpos)

lemma mulInvSqrtFreq_norm_le (W : Vec3 → ℝ) (hW : Continuous W) (hWpos : ∀ v, 0 < W v)
    (ξ : HW (fun v => W v / collisionFreq v)) :
    ‖mulInvSqrtFreq W hW hWpos ξ‖ ≤ ‖ξ‖ := by
  unfold mulInvSqrtFreq
  simpa using wcompL_norm_le (wcomp_invSqrtFreq W hW hWpos) ξ

lemma mulSqrtFreq_norm_le (W : Vec3 → ℝ) (hW : Continuous W) (hWpos : ∀ v, 0 < W v)
    (v : HW (fun v => collisionFreq v * W v)) :
    ‖mulSqrtFreq W hW hWpos v‖ ≤ ‖v‖ := by
  unfold mulSqrtFreq
  simpa using wcompL_norm_le (wcomp_sqrtFreq W hW hWpos) v

lemma mulInvSqrtFreq_coe (W : Vec3 → ℝ) (hW : Continuous W) (hWpos : ∀ v, 0 < W v)
    (ξ : HW (fun v => W v / collisionFreq v)) :
    (mulInvSqrtFreq W hW hWpos ξ : Vec3 × Vec3 → ℝ) =ᵐ[phM]
      fun p => (Real.sqrt (collisionFreq p.2))⁻¹ * (ξ : Vec3 × Vec3 → ℝ) p :=
  ae_of_phW hW hWpos (wcompL_coe (wcomp_invSqrtFreq W hW hWpos) ξ)

lemma mulSqrtFreq_coe (W : Vec3 → ℝ) (hW : Continuous W) (hWpos : ∀ v, 0 < W v)
    (v : HW (fun v => collisionFreq v * W v)) :
    (mulSqrtFreq W hW hWpos v : Vec3 × Vec3 → ℝ) =ᵐ[phM]
      fun p => Real.sqrt (collisionFreq p.2) * (v : Vec3 × Vec3 → ℝ) p :=
  ae_of_phW hW hWpos (wcompL_coe (wcomp_sqrtFreq W hW hWpos) v)

/-- The `L²(W)` duality pairing `HW (W / λ) →L[ℝ] HW (λ W) →L[ℝ] ℝ`. -/
noncomputable def dualPairHW (W : Vec3 → ℝ) (hW : Continuous W) (hWpos : ∀ v, 0 < W v) :
    HW (fun v => W v / collisionFreq v) →L[ℝ] HW (fun v => collisionFreq v * W v) →L[ℝ] ℝ :=
  (@innerSL ℝ ↥(HW W) _ _ _).bilinearComp (mulInvSqrtFreq W hW hWpos) (mulSqrtFreq W hW hWpos)

lemma dualPairHW_apply (W : Vec3 → ℝ) (hW : Continuous W) (hWpos : ∀ v, 0 < W v)
    (ξ : HW (fun v => W v / collisionFreq v)) (v : HW (fun v => collisionFreq v * W v)) :
    dualPairHW W hW hWpos ξ v =
      inner ℝ (mulInvSqrtFreq W hW hWpos ξ) (mulSqrtFreq W hW hWpos v) := rfl

lemma dualPairHW_le (W : Vec3 → ℝ) (hW : Continuous W) (hWpos : ∀ v, 0 < W v)
    (ξ : HW (fun v => W v / collisionFreq v)) (v : HW (fun v => collisionFreq v * W v)) :
    |dualPairHW W hW hWpos ξ v| ≤ ‖ξ‖ * ‖v‖ := by
  rw [dualPairHW_apply]
  calc |inner ℝ (mulInvSqrtFreq W hW hWpos ξ) (mulSqrtFreq W hW hWpos v)|
      ≤ ‖mulInvSqrtFreq W hW hWpos ξ‖ * ‖mulSqrtFreq W hW hWpos v‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖ξ‖ * ‖v‖ :=
        mul_le_mul (mulInvSqrtFreq_norm_le W hW hWpos ξ) (mulSqrtFreq_norm_le W hW hWpos v)
          (norm_nonneg _) (norm_nonneg _)

lemma dualPairHW_eq_inner (W : Vec3 → ℝ) (hW : Continuous W) (hWpos : ∀ v, 0 < W v)
    {u : HW W} {ξ : HW (fun v => W v / collisionFreq v)}
    {v : HW (fun v => collisionFreq v * W v)} {w : HW W}
    (hξ : (ξ : Vec3 × Vec3 → ℝ) =ᵐ[phM] (u : Vec3 × Vec3 → ℝ))
    (hw : (w : Vec3 × Vec3 → ℝ) =ᵐ[phM] (v : Vec3 × Vec3 → ℝ)) :
    dualPairHW W hW hWpos ξ v = inner ℝ u w := by
  rw [dualPairHW_apply, inner_HW hW hWpos, inner_HW hW hWpos]
  refine integral_congr_ae ?_
  filter_upwards [mulInvSqrtFreq_coe W hW hWpos ξ, mulSqrtFreq_coe W hW hWpos v, hξ, hw]
    with p h1 h2 h3 h4
  have hsq : Real.sqrt (collisionFreq p.2) ≠ 0 := (Real.sqrt_pos.mpr (collisionFreq_pos p.2)).ne'
  rw [h1, h2, h3, h4]
  field_simp [hsq]

end DualPair

/-- The `L²(ϖ)` duality pairing `V_ϖ' × V_ϖ → ℝ`. -/
noncomputable def dualPairVvarpi : VvarpiDual →L[ℝ] Vvarpi →L[ℝ] ℝ :=
  dualPairHW halfMaxwellian continuous_halfMaxwellian halfMaxwellian_pos

/-- The `H^1(M)` duality pairing `(V_M')^1 × V_M^1 → ℝ`. -/
noncomputable def dualPairVM1 : VMDual1 →L[ℝ] VM1 →L[ℝ] ℝ :=
  let pair0 := dualPairHW unitMaxwellian continuous_unitMaxwellian unitMaxwellian_pos
  pair0.bilinearComp (c0 continuous_unitMaxwellian_div_freq)
    (c0 continuous_freq_mul_unitMaxwellian) +
  ∑ j : Fin 3, pair0.bilinearComp (cG continuous_unitMaxwellian_div_freq j)
    (cG continuous_freq_mul_unitMaxwellian j)

lemma dualPairVvarpi_eq_inner (u : Hvarpi) (v : Vvarpi)
    {C : ℝ} (hC : 0 ≤ C) (hle : ∀ w, halfMaxwellian w / collisionFreq w ≤ C * halfMaxwellian w) :
    dualPairVvarpi
      (lpEmbed continuous_halfMaxwellian continuous_halfMaxwellian_div_freq
        halfMaxwellian_pos (fun w => div_pos (halfMaxwellian_pos w) (collisionFreq_pos w)) hC hle u)
      v = inner ℝ u (ι0_varpi v) :=
  dualPairHW_eq_inner halfMaxwellian continuous_halfMaxwellian halfMaxwellian_pos
    (lpEmbed_coe continuous_halfMaxwellian continuous_halfMaxwellian_div_freq
      halfMaxwellian_pos _ hC hle u)
    (ι0_coe v)

lemma dualPairVM1_eq_inner (u : HM1) (v : VM1)
    {C : ℝ} (hC : 0 ≤ C) (hle : ∀ w, unitMaxwellian w / collisionFreq w ≤ C * unitMaxwellian w) :
    dualPairVM1
      (hw1Embed continuous_unitMaxwellian continuous_unitMaxwellian_div_freq
        unitMaxwellian_pos (fun w => div_pos (unitMaxwellian_pos w) (collisionFreq_pos w)) hC hle u)
      v = inner ℝ u (ι_M v) := by
  unfold dualPairVM1
  simp only [_root_.add_apply, _root_.sum_apply, ContinuousLinearMap.bilinearComp_apply]
  change dualPairHW unitMaxwellian continuous_unitMaxwellian unitMaxwellian_pos _ _ +
      ∑ j : Fin 3, dualPairHW unitMaxwellian continuous_unitMaxwellian unitMaxwellian_pos _ _ =
    inner ℝ u.1 (ι_M v).1
  rw [amb_inner]
  congr 1
  · exact dualPairHW_eq_inner unitMaxwellian continuous_unitMaxwellian unitMaxwellian_pos
      (lpEmbed_coe continuous_unitMaxwellian continuous_unitMaxwellian_div_freq
        unitMaxwellian_pos (pos_div_freq unitMaxwellian_pos) hC hle (comp0 _ u.1))
      (ι_M_comp0 v)
  · refine Finset.sum_congr rfl fun j _ => ?_
    exact dualPairHW_eq_inner unitMaxwellian continuous_unitMaxwellian unitMaxwellian_pos
      (lpEmbed_coe continuous_unitMaxwellian continuous_unitMaxwellian_div_freq
        unitMaxwellian_pos (pos_div_freq unitMaxwellian_pos) hC hle (compG _ j u.1))
      (ι_M_compG v j)

lemma dualPairVvarpi_sh (c : ℝ) (ξ : VvarpiDual) (v : Vvarpi) :
    dualPairVvarpi (shL continuous_halfMaxwellian_div_freq c ξ)
      (shL continuous_freq_mul_halfMaxwellian c v) = dualPairVvarpi ξ v := by
  have h1 : mulInvSqrtFreq halfMaxwellian continuous_halfMaxwellian halfMaxwellian_pos
      (shL continuous_halfMaxwellian_div_freq c ξ) =
      shL continuous_halfMaxwellian c
        (mulInvSqrtFreq halfMaxwellian continuous_halfMaxwellian halfMaxwellian_pos ξ) := by
    refine HW_ext ?_
    filter_upwards [mulInvSqrtFreq_coe halfMaxwellian continuous_halfMaxwellian halfMaxwellian_pos _,
      ae_of_phW continuous_halfMaxwellian_div_freq (pos_div_freq halfMaxwellian_pos)
        (shL_coe continuous_halfMaxwellian_div_freq c ξ),
      ae_of_phW continuous_halfMaxwellian halfMaxwellian_pos (shL_coe continuous_halfMaxwellian c _),
      (mp_shF_phM c).quasiMeasurePreserving.ae
        (mulInvSqrtFreq_coe halfMaxwellian continuous_halfMaxwellian halfMaxwellian_pos ξ)]
      with p e1 e2 e3 e4
    rw [e1, e2, e3]; exact e4.symm
  have h2 : mulSqrtFreq halfMaxwellian continuous_halfMaxwellian halfMaxwellian_pos
      (shL continuous_freq_mul_halfMaxwellian c v) =
      shL continuous_halfMaxwellian c
        (mulSqrtFreq halfMaxwellian continuous_halfMaxwellian halfMaxwellian_pos v) := by
    refine HW_ext ?_
    filter_upwards [mulSqrtFreq_coe halfMaxwellian continuous_halfMaxwellian halfMaxwellian_pos _,
      ae_of_phW continuous_freq_mul_halfMaxwellian (pos_mul_freq halfMaxwellian_pos)
        (shL_coe continuous_freq_mul_halfMaxwellian c v),
      ae_of_phW continuous_halfMaxwellian halfMaxwellian_pos (shL_coe continuous_halfMaxwellian c _),
      (mp_shF_phM c).quasiMeasurePreserving.ae
        (mulSqrtFreq_coe halfMaxwellian continuous_halfMaxwellian halfMaxwellian_pos v)]
      with p e1 e2 e3 e4
    rw [e1, e2, e3]; exact e4.symm
  rw [dualPairVvarpi, dualPairHW_apply, dualPairHW_apply, h1, h2]
  exact (shE continuous_halfMaxwellian c).inner_map_map _ _

lemma dualPairVM1_sh (c : ℝ) (ξ : VMDual1) (v : VM1) :
    dualPairVM1 (sh1L continuous_unitMaxwellian_div_freq c ξ)
      (sh1L continuous_freq_mul_unitMaxwellian c v) = dualPairVM1 ξ v := by
  have h0 : ∀ (a : HW (fun v => unitMaxwellian v / collisionFreq v))
      (b : HW (fun v => collisionFreq v * unitMaxwellian v)),
      dualPairHW unitMaxwellian continuous_unitMaxwellian unitMaxwellian_pos
        (shL continuous_unitMaxwellian_div_freq c a)
        (shL continuous_freq_mul_unitMaxwellian c b) =
      dualPairHW unitMaxwellian continuous_unitMaxwellian unitMaxwellian_pos a b := fun a b => by
    have h1 : mulInvSqrtFreq unitMaxwellian continuous_unitMaxwellian unitMaxwellian_pos
        (shL continuous_unitMaxwellian_div_freq c a) =
        shL continuous_unitMaxwellian c
          (mulInvSqrtFreq unitMaxwellian continuous_unitMaxwellian unitMaxwellian_pos a) := by
      refine HW_ext ?_
      filter_upwards [mulInvSqrtFreq_coe unitMaxwellian continuous_unitMaxwellian unitMaxwellian_pos _,
        ae_of_phW continuous_unitMaxwellian_div_freq (pos_div_freq unitMaxwellian_pos)
          (shL_coe continuous_unitMaxwellian_div_freq c a),
        ae_of_phW continuous_unitMaxwellian unitMaxwellian_pos (shL_coe continuous_unitMaxwellian c _),
        (mp_shF_phM c).quasiMeasurePreserving.ae
          (mulInvSqrtFreq_coe unitMaxwellian continuous_unitMaxwellian unitMaxwellian_pos a)]
        with p e1 e2 e3 e4
      rw [e1, e2, e3]; exact e4.symm
    have h2 : mulSqrtFreq unitMaxwellian continuous_unitMaxwellian unitMaxwellian_pos
        (shL continuous_freq_mul_unitMaxwellian c b) =
        shL continuous_unitMaxwellian c
          (mulSqrtFreq unitMaxwellian continuous_unitMaxwellian unitMaxwellian_pos b) := by
      refine HW_ext ?_
      filter_upwards [mulSqrtFreq_coe unitMaxwellian continuous_unitMaxwellian unitMaxwellian_pos _,
        ae_of_phW continuous_freq_mul_unitMaxwellian (pos_mul_freq unitMaxwellian_pos)
          (shL_coe continuous_freq_mul_unitMaxwellian c b),
        ae_of_phW continuous_unitMaxwellian unitMaxwellian_pos (shL_coe continuous_unitMaxwellian c _),
        (mp_shF_phM c).quasiMeasurePreserving.ae
          (mulSqrtFreq_coe unitMaxwellian continuous_unitMaxwellian unitMaxwellian_pos b)]
        with p e1 e2 e3 e4
      rw [e1, e2, e3]; exact e4.symm
    rw [dualPairHW_apply, dualPairHW_apply, h1, h2]
    exact (shE continuous_unitMaxwellian c).inner_map_map _ _
  unfold dualPairVM1
  simp only [_root_.add_apply, _root_.sum_apply, ContinuousLinearMap.bilinearComp_apply,
    c0_sh, cG_sh, h0]

/-! ### 2. The bounded projection `P : H_M^1 →L[ℝ] V_M^1` and `Q`-invariance of `form0` -/

lemma ambL_PL_HM_to_VM_mem (f : SmoothCore) :
    ambL (PL niceW_M niceW_freqM) (smoothEmbed unitMaxwellian continuous_unitMaxwellian f) ∈
      HW1Submodule (fun v => collisionFreq v * unitMaxwellian v) continuous_freq_mul_unitMaxwellian := by
  have hc := continuous_freq_mul_unitMaxwellian
  have hp := freqM_pos
  refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto (b := atTop)
    (f := fun n : ℕ => smoothEmbed (fun v => collisionFreq v * unitMaxwellian v) hc (coreP n f))
    (amb_tendsto ?_ fun j => ?_)
    (Eventually.of_forall fun n => (sE (fun v => collisionFreq v * unitMaxwellian v) hc (coreP n f)).2)
  · refine tendsto_cut hc hp _ _ fun n => ?_
    rw [comp0_ambL, comp0_smoothEmbed, comp0_smoothEmbed]
    filter_upwards [ae_of_phW hc hp ((coreP n f).memLp_phaseMeasureW _ hc).coeFn_toLp,
      PL_coe_of niceW_M niceW_freqM (U := fun x v => f.fn (x, v))
        (ae_of_phW continuous_unitMaxwellian unitMaxwellian_pos
          (f.memLp_phaseMeasureW unitMaxwellian continuous_unitMaxwellian).coeFn_toLp)]
      with p e1 e2
    rw [e1, e2]; rfl
  · refine tendsto_cut hc hp _ _ fun n => ?_
    rw [compG_ambL, compG_smoothEmbed, compG_smoothEmbed]
    filter_upwards [ae_of_phW hc hp ((coreP n f).gradX_memLp_phaseMeasureW _ hc j).coeFn_toLp,
      PL_coe_of niceW_M niceW_freqM (U := gradX (fun x v => f.fn (x, v)) j)
        (ae_of_phW continuous_unitMaxwellian unitMaxwellian_pos
          (f.gradX_memLp_phaseMeasureW unitMaxwellian continuous_unitMaxwellian j).coeFn_toLp)]
      with p e1 e2
    rw [e1, e2, gradX_coreP]

/-- Bounded hydrodynamic projection `P : H_M^1 →L[ℝ] V_M^1`. -/
noncomputable def P1L_HM1_to_VM1 : HM1 →L[ℝ] VM1 :=
  hw1L (ambL (PL niceW_M niceW_freqM)) ambL_PL_HM_to_VM_mem

lemma ι_M_P1L_HM1_to_VM1 (u : HM1) : ι_M (P1L_HM1_to_VM1 u) = P1L niceW_M u := by
  refine Subtype.ext (amb_ext (HW_ext ?_) fun j => HW_ext ?_)
  · refine (ι_M_comp0 _).trans ?_
    change ((PL niceW_M niceW_freqM (comp0 _ u.1) : HW _) : Vec3 × Vec3 → ℝ) =ᵐ[phM]
      ((PL niceW_M niceW_M (comp0 _ u.1) : HW _) : Vec3 × Vec3 → ℝ)
    filter_upwards [PL_coe_of niceW_M niceW_freqM (u := comp0 _ u.1)
        (U := fun x v => (comp0 _ u.1 : Vec3 × Vec3 → ℝ) (x, v)) (ae_of_all _ fun _ => rfl),
      PL_coe_of niceW_M niceW_M (u := comp0 _ u.1)
        (U := fun x v => (comp0 _ u.1 : Vec3 × Vec3 → ℝ) (x, v)) (ae_of_all _ fun _ => rfl)]
      with p e1 e2
    rw [e1, e2]
  · refine (ι_M_compG _ j).trans ?_
    change ((PL niceW_M niceW_freqM (compG _ j u.1) : HW _) : Vec3 × Vec3 → ℝ) =ᵐ[phM]
      ((PL niceW_M niceW_M (compG _ j u.1) : HW _) : Vec3 × Vec3 → ℝ)
    filter_upwards [PL_coe_of niceW_M niceW_freqM (u := compG _ j u.1)
        (U := fun x v => (compG _ j u.1 : Vec3 × Vec3 → ℝ) (x, v)) (ae_of_all _ fun _ => rfl),
      PL_coe_of niceW_M niceW_M (u := compG _ j u.1)
        (U := fun x v => (compG _ j u.1 : Vec3 × Vec3 → ℝ) (x, v)) (ae_of_all _ fun _ => rfl)]
      with p e1 e2
    rw [e1, e2]

lemma Q1L_P1L_HM1_to_VM1 (u : HM1) : Q1L niceW_freqM (P1L_HM1_to_VM1 u) = 0 := by
  apply ι_M_injective
  rw [map_zero, ι_M_Q, ι_M_P1L_HM1_to_VM1]
  refine Subtype.ext (amb_ext ?_ fun j => ?_)
  · rw [Q1L_comp0, P1L_comp0, QL_apply]
    have hid : PL niceW_M niceW_M (PL niceW_M niceW_M (comp0 _ u.1)) =
        PL niceW_M niceW_M (comp0 _ u.1) := by
      have h0 := PL_QL niceW_M (comp0 _ u.1)
      rw [QL_apply, map_sub, sub_eq_zero] at h0
      exact h0.symm
    rw [hid, sub_self]; rfl
  · rw [Q1L_compG, P1L_compG, QL_apply]
    have hid : PL niceW_M niceW_M (PL niceW_M niceW_M (compG _ j u.1)) =
        PL niceW_M niceW_M (compG _ j u.1) := by
      have h0 := PL_QL niceW_M (compG _ j u.1)
      rw [QL_apply, map_sub, sub_eq_zero] at h0
      exact h0.symm
    rw [hid, sub_self]; rfl

/-- `Q`-invariance of `form0` in its first argument (`L P = 0` and `B_g P = 0`). -/
lemma form0_Q1L {W : Vec3 → ℝ} (hW : CollW W) {G : ℝ} {g : Vec3 → Vec3 → ℝ} (κ : ℝ)
    (hg : GB G g) (hgj : ∀ j, GB G (gradX g j))
    (u w : HW1 (fun v => collisionFreq v * W v) hW.nice.cont) :
    form0 hW κ hg hgj (Q1L hW.nice u) w = form0 hW κ hg hgj u w := by
  simp only [form0_apply, c0_apply, cG_apply, Q1L_comp0, Q1L_compG, lF_QL, pF_QL]

/-! ### 3. Uniqueness for the homogeneous equations in the energy class -/

private lemma memLp_sh1L_of_memLp {W : Vec3 → ℝ} (hW : Continuous W) {κ t : ℝ}
    {f : ℝ → HW1 W hW} (hf : MemLp f 2 (volume.restrict (Set.Icc (0 : ℝ) t))) :
    MemLp (fun r => sh1L hW (r / κ) (f r)) 2 (volume.restrict (Set.Icc (0 : ℝ) t)) := by
  have hSM : AEStronglyMeasurable (fun r => sh1L hW (r / κ) (f r))
      (volume.restrict (Set.Icc (0 : ℝ) t)) := by
    let g := hf.aestronglyMeasurable.mk f
    have hgSM : StronglyMeasurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk
    have hgAE := hf.aestronglyMeasurable.ae_eq_mk
    let sn := hgSM.approx
    have hMeas_sn : ∀ n : ℕ, StronglyMeasurable (fun r => sh1L hW (r / κ) (sn n r)) := fun n => by
      have hEq : (fun r => sh1L hW (r / κ) (sn n r)) =
          fun r => ∑ y ∈ (sn n).range,
            Set.indicator (sn n ⁻¹' {y}) (fun r => sh1L hW (r / κ) y) r := by
        funext r
        rw [Finset.sum_eq_single (sn n r)]
        · simp [Set.indicator]
        · intro y _ hy; simp [Set.indicator, Ne.symm hy]
        · intro hnot; exact absurd (SimpleFunc.mem_range_self _ _) hnot
      rw [hEq]
      refine Finset.stronglyMeasurable_fun_sum _ fun y _ => ?_
      have : SecondCountableTopologyEither ℝ (HW1 W hW) := ⟨Or.inl inferInstance⟩
      exact ((sh1L_continuous hW y).comp (continuous_id.div_const κ)).stronglyMeasurable.indicator
        ((sn n).measurableSet_fiber y)
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => (hMeas_sn n).aestronglyMeasurable) ?_
    filter_upwards [hgAE] with r hr
    rw [hr]
    exact (sh1L hW (r / κ)).continuous.continuousAt.tendsto.comp (hgSM.tendsto_approx r)
  refine hf.norm.mono' hSM (ae_of_all _ fun r => ?_)
  rw [sh1L_norm]

private lemma memLp_shL_of_memLp {W : Vec3 → ℝ} (hW : Continuous W) {κ t : ℝ}
    {f : ℝ → HW W} (hf : MemLp f 2 (volume.restrict (Set.Icc (0 : ℝ) t))) :
    MemLp (fun r => shL hW (r / κ) (f r)) 2 (volume.restrict (Set.Icc (0 : ℝ) t)) := by
  have hSM : AEStronglyMeasurable (fun r => shL hW (r / κ) (f r))
      (volume.restrict (Set.Icc (0 : ℝ) t)) := by
    let g := hf.aestronglyMeasurable.mk f
    have hgSM : StronglyMeasurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk
    have hgAE := hf.aestronglyMeasurable.ae_eq_mk
    let sn := hgSM.approx
    have hMeas_sn : ∀ n : ℕ, AEStronglyMeasurable (fun r => shL hW (r / κ) (sn n r))
        (volume.restrict (Set.Icc (0 : ℝ) t)) := fun n => by
      have hEq : (fun r => shL hW (r / κ) (sn n r)) =
          fun r => ∑ y ∈ (sn n).range,
            Set.indicator (sn n ⁻¹' {y}) (fun r => shL hW (r / κ) y) r := by
        funext r
        rw [Finset.sum_eq_single (sn n r)]
        · simp [Set.indicator]
        · intro y _ hy; simp [Set.indicator, Ne.symm hy]
        · intro hnot; exact absurd (SimpleFunc.mem_range_self _ _) hnot
      rw [hEq]
      refine Finset.aestronglyMeasurable_fun_sum _ fun y _ => ?_
      exact (((shL_continuous hW y).comp (continuous_id.div_const κ)).aestronglyMeasurable).indicator
        ((sn n).measurableSet_fiber y)
    refine aestronglyMeasurable_of_tendsto_ae atTop hMeas_sn ?_
    filter_upwards [hgAE] with r hr
    rw [hr]
    exact (shL hW (r / κ)).continuous.continuousAt.tendsto.comp (hgSM.tendsto_approx r)
  refine hf.norm.mono' hSM (ae_of_all _ fun r => ?_)
  rw [shL_norm]

private lemma continuousOn_sh1L {W : Vec3 → ℝ} (hW : Continuous W) {κ t : ℝ}
    {f : ℝ → HW1 W hW} (hf : ContinuousOn f (Set.Icc (0 : ℝ) t)) :
    ContinuousOn (fun r => sh1L hW (r / κ) (f r)) (Set.Icc (0 : ℝ) t) := by
  intro r₀ hr₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, H1⟩ := Metric.continuousWithinAt_iff.mp (hf r₀ hr₀) (ε / 2) (half_pos hε)
  have hc2 : ContinuousAt (fun r : ℝ => sh1L hW (r / κ) (f r₀)) r₀ :=
    ((sh1L_continuous hW (f r₀)).comp (continuous_id.div_const κ)).continuousAt
  obtain ⟨δ₂, hδ₂, H2⟩ := Metric.continuousAt_iff.mp hc2 (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun r hr hdist => ?_⟩
  have e1 := H1 hr (hdist.trans_le (min_le_left _ _))
  have e2 := H2 (hdist.trans_le (min_le_right _ _))
  rw [dist_eq_norm] at e1 e2 ⊢
  calc ‖sh1L hW (r / κ) (f r) - sh1L hW (r₀ / κ) (f r₀)‖
      = ‖sh1L hW (r / κ) (f r - f r₀) + (sh1L hW (r / κ) (f r₀) - sh1L hW (r₀ / κ) (f r₀))‖ := by
        rw [map_sub]; abel_nf
    _ ≤ ‖sh1L hW (r / κ) (f r - f r₀)‖ + ‖sh1L hW (r / κ) (f r₀) - sh1L hW (r₀ / κ) (f r₀)‖ :=
        norm_add_le _ _
    _ = ‖f r - f r₀‖ + ‖sh1L hW (r / κ) (f r₀) - sh1L hW (r₀ / κ) (f r₀)‖ := by rw [sh1L_norm]
    _ < ε / 2 + ε / 2 := add_lt_add e1 e2
    _ = ε := add_halves ε

private lemma continuousOn_shL {W : Vec3 → ℝ} (hW : Continuous W) {κ t : ℝ}
    {f : ℝ → HW W} (hf : ContinuousOn f (Set.Icc (0 : ℝ) t)) :
    ContinuousOn (fun r => shL hW (r / κ) (f r)) (Set.Icc (0 : ℝ) t) := by
  intro r₀ hr₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, H1⟩ := Metric.continuousWithinAt_iff.mp (hf r₀ hr₀) (ε / 2) (half_pos hε)
  have hc2 : ContinuousAt (fun r : ℝ => shL hW (r / κ) (f r₀)) r₀ :=
    ((shL_continuous hW (f r₀)).comp (continuous_id.div_const κ)).continuousAt
  obtain ⟨δ₂, hδ₂, H2⟩ := Metric.continuousAt_iff.mp hc2 (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun r hr hdist => ?_⟩
  have e1 := H1 hr (hdist.trans_le (min_le_left _ _))
  have e2 := H2 (hdist.trans_le (min_le_right _ _))
  rw [dist_eq_norm] at e1 e2 ⊢
  calc ‖shL hW (r / κ) (f r) - shL hW (r₀ / κ) (f r₀)‖
      = ‖shL hW (r / κ) (f r - f r₀) + (shL hW (r / κ) (f r₀) - shL hW (r₀ / κ) (f r₀))‖ := by
        rw [map_sub]; abel_nf
    _ ≤ ‖shL hW (r / κ) (f r - f r₀)‖ + ‖shL hW (r / κ) (f r₀) - shL hW (r₀ / κ) (f r₀)‖ :=
        norm_add_le _ _
    _ = ‖f r - f r₀‖ + ‖shL hW (r / κ) (f r₀) - shL hW (r₀ / κ) (f r₀)‖ := by rw [shL_norm]
    _ < ε / 2 + ε / 2 := add_lt_add e1 e2
    _ = ε := add_halves ε

private lemma aW_M_lift_eq {G κ : ℝ} {g : Vec3 → Vec3 → ℝ} (hg : GB G g)
    (hgj : ∀ j, GB G (gradX g j)) (r : ℝ) (a : HM1) (b w : VM1) (hb : Q1L niceW_freqM b = b) :
    aW collW_M κ hg hgj (-r / κ)
      (sh1L continuous_freq_mul_unitMaxwellian (r / κ) (P1L_HM1_to_VM1 a + b)) w =
      form0 collW_M κ hg hgj b (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w) := by
  rw [aW_apply, neg_div, sh1L_neg_cancel]
  have h1 := (form0_Q1L collW_M κ hg hgj (P1L_HM1_to_VM1 a + b)
    (sh1L continuous_freq_mul_unitMaxwellian (-(r / κ)) w)).symm
  have h2 : Q1L collW_M.nice (P1L_HM1_to_VM1 a + b) = b := by
    change Q1L niceW_freqM (P1L_HM1_to_VM1 a + b) = b
    rw [map_add, Q1L_P1L_HM1_to_VM1, zero_add, hb]
  rw [h2] at h1
  exact h1

private lemma uniqueness_M_part
    {G κ t : ℝ} {g : ℝ → Vec3 → Vec3 → ℝ}
    (hG0 : ∀ τ, GB G (g (clampT t (t - τ))))
    (hGj : ∀ τ j, GB G (gradX (g (clampT t (t - τ))) j))
    [CompleteSpace VM1] [TopologicalSpace.SeparableSpace VM1]
    [CompleteSpace HM1] [TopologicalSpace.SeparableSpace HM1]
    (LM0 : CitedLionsHilbertTriple VM1 HM1 ι_M t
      (fun τ => aW collW_M κ (hG0 τ) (hGj τ) (-τ / κ)) (fun _ => 0))
    (ΔhM : ℝ → HM1) (ΔdM : ℝ → VM1)
    (hContM : ContinuousOn ΔhM (Set.Icc (0 : ℝ) t))
    (hMemM : MemLp ΔdM 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    (hZeroM : ΔhM 0 = 0)
    (hGraphM : ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) t)), ι_M (ΔdM r) = Q1L niceW_M (ΔhM r))
    (hIdemM : ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) t)), Q1L niceW_freqM (ΔdM r) = ΔdM r)
    (hWeakM : ∀ w : VM1, ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
      inner ℝ (sh1L continuous_unitMaxwellian (τ₂ / κ) (ΔhM τ₂)) (ι_M w) -
        inner ℝ (sh1L continuous_unitMaxwellian (τ₁ / κ) (ΔhM τ₁)) (ι_M w) +
        ∫ r in Set.Icc τ₁ τ₂,
          form0 collW_M κ (hG0 r) (hGj r) (ΔdM r)
            (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w) = 0) :
    (∀ τ ∈ Set.Icc (0 : ℝ) t, ΔhM τ = 0) ∧
    (∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) t)), ΔdM r = 0) := by
  let vH : ℝ → HM1 := fun τ => sh1L continuous_unitMaxwellian (τ / κ) (ΔhM τ)
  let vV : ℝ → VM1 := fun r =>
    sh1L continuous_freq_mul_unitMaxwellian (r / κ) (P1L_HM1_to_VM1 (ΔhM r) + ΔdM r)
  have hContP : ContinuousOn (fun r => P1L_HM1_to_VM1 (ΔhM r)) (Set.Icc (0 : ℝ) t) :=
    P1L_HM1_to_VM1.continuous.comp_continuousOn hContM
  have hMemP : MemLp (fun r => P1L_HM1_to_VM1 (ΔhM r)) 2 (volume.restrict (Set.Icc (0 : ℝ) t)) := by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hContP
    refine MemLp.of_bound (hContP.aestronglyMeasurable measurableSet_Icc) (max B 0) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    exact (hB r hr).trans (le_max_left _ _)
  have hvV_mem : MemLp vV 2 (volume.restrict (Set.Icc (0 : ℝ) t)) :=
    memLp_sh1L_of_memLp continuous_freq_mul_unitMaxwellian (hMemP.add hMemM)
  have hvH_cont : ContinuousOn vH (Set.Icc (0 : ℝ) t) :=
    continuousOn_sh1L continuous_unitMaxwellian hContM
  have hvH0 : vH 0 = 0 := by simp [vH, hZeroM]
  have hvCompat : ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) t)), ι_M (vV r) = vH r := by
    filter_upwards [hGraphM] with r hr
    dsimp only [vV, vH]
    rw [ι_M_sh, map_add, ι_M_P1L_HM1_to_VM1, hr, P1L_add_Q1L]
  have hvWeak : ∀ w : VM1, ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
      inner ℝ (vH τ₂) (ι_M w) - inner ℝ (vH τ₁) (ι_M w) +
        ∫ r in Set.Icc τ₁ τ₂, aW collW_M κ (hG0 r) (hGj r) (-r / κ) (vV r) w =
        ∫ _r in Set.Icc τ₁ τ₂, (0 : StrongDual ℝ VM1) w := by
    intro w τ₁ τ₂ h1 h12 h2
    have hsub : Set.Icc τ₁ τ₂ ⊆ Set.Icc (0 : ℝ) t := Set.Icc_subset_Icc h1 h2
    have hIntEq : (∫ r in Set.Icc τ₁ τ₂, aW collW_M κ (hG0 r) (hGj r) (-r / κ) (vV r) w) =
        ∫ r in Set.Icc τ₁ τ₂, form0 collW_M κ (hG0 r) (hGj r) (ΔdM r)
          (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w) := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hIdemM] with r hr
      exact aW_M_lift_eq (hG0 r) (hGj r) r (ΔhM r) (ΔdM r) w hr
    rw [hIntEq]
    simpa using hWeakM w τ₁ τ₂ h1 h12 h2
  obtain ⟨uH0, _, _, _, _, _, _, _, hUniqM⟩ := LM0.exists_unique_weak_sol 0
  have hZeroSolM : ∀ τ ∈ Set.Icc (0 : ℝ) t, (0 : HM1) = uH0 τ :=
    hUniqM (fun _ => 0) (fun _ => 0) (memLp_const 0) continuousOn_const rfl
      (ae_of_all _ fun _ => map_zero _) (fun w τ₁ τ₂ _ _ _ => by simp)
  have hΔhM_eq0 : ∀ τ ∈ Set.Icc (0 : ℝ) t, ΔhM τ = 0 := fun τ hτ => by
    have hv0 : vH τ = 0 := (hUniqM vH vV hvV_mem hvH_cont hvH0 hvCompat hvWeak τ hτ).trans
      (hZeroSolM τ hτ).symm
    have hnorm : ‖ΔhM τ‖ = 0 := by
      rw [← sh1L_norm continuous_unitMaxwellian (τ / κ) (ΔhM τ)]
      change ‖vH τ‖ = 0
      rw [hv0, norm_zero]
    exact norm_eq_zero.mp hnorm
  have hΔdM_ae0 : ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) t)), ΔdM r = 0 := by
    filter_upwards [hGraphM, ae_restrict_mem measurableSet_Icc] with r hr hmem
    apply ι_M_injective
    rw [hr, hΔhM_eq0 r hmem, map_zero, map_zero]
  exact ⟨hΔhM_eq0, hΔdM_ae0⟩

private lemma uniqueness_q_part
    {G κ t : ℝ} {g : ℝ → Vec3 → Vec3 → ℝ}
    (hG0 : ∀ τ, GB G (g (clampT t (t - τ))))
    [TopologicalSpace.SeparableSpace Vvarpi] [TopologicalSpace.SeparableSpace Hvarpi]
    (L00 : CitedLionsHilbertTriple Vvarpi Hvarpi ι0_varpi t
      (fun τ => aP κ (hG0 τ) (-τ / κ)) (fun _ => 0))
    (Δhq : ℝ → Hvarpi) (Δdq : ℝ → Vvarpi)
    (hContq : ContinuousOn Δhq (Set.Icc (0 : ℝ) t))
    (hMemq : MemLp Δdq 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    (hZeroq : Δhq 0 = 0)
    (hGraphq : ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) t)), ι0_varpi (Δdq r) = Δhq r)
    (hWeakq0 : ∀ w : Vvarpi, ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
      inner ℝ (shL continuous_halfMaxwellian (τ₂ / κ) (Δhq τ₂)) (ι0_varpi w) -
        inner ℝ (shL continuous_halfMaxwellian (τ₁ / κ) (Δhq τ₁)) (ι0_varpi w) +
        ∫ r in Set.Icc τ₁ τ₂,
          form2 κ (hG0 r) (Δdq r) (shL continuous_freq_mul_halfMaxwellian (-r / κ) w) = 0) :
    (∀ τ ∈ Set.Icc (0 : ℝ) t, Δhq τ = 0) ∧
    (∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) t)), Δdq r = 0) := by
  let wH : ℝ → Hvarpi := fun τ => shL continuous_halfMaxwellian (τ / κ) (Δhq τ)
  let wV : ℝ → Vvarpi := fun r => shL continuous_freq_mul_halfMaxwellian (r / κ) (Δdq r)
  have hwV_mem : MemLp wV 2 (volume.restrict (Set.Icc (0 : ℝ) t)) :=
    memLp_shL_of_memLp continuous_freq_mul_halfMaxwellian hMemq
  have hwH_cont : ContinuousOn wH (Set.Icc (0 : ℝ) t) :=
    continuousOn_shL continuous_halfMaxwellian hContq
  have hwH0 : wH 0 = 0 := by simp [wH, hZeroq]
  have hwCompat : ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) t)), ι0_varpi (wV r) = wH r := by
    filter_upwards [hGraphq] with r hr
    dsimp only [wV, wH]
    rw [ι0_sh, hr]
  have hwWeak : ∀ w : Vvarpi, ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
      inner ℝ (wH τ₂) (ι0_varpi w) - inner ℝ (wH τ₁) (ι0_varpi w) +
        ∫ r in Set.Icc τ₁ τ₂, aP κ (hG0 r) (-r / κ) (wV r) w =
        ∫ _r in Set.Icc τ₁ τ₂, (0 : StrongDual ℝ Vvarpi) w := by
    intro w τ₁ τ₂ h1 h12 h2
    have hA : (∫ r in Set.Icc τ₁ τ₂, aP κ (hG0 r) (-r / κ) (wV r) w) =
        ∫ r in Set.Icc τ₁ τ₂,
          form2 κ (hG0 r) (Δdq r) (shL continuous_freq_mul_halfMaxwellian (-r / κ) w) := by
      refine setIntegral_congr_fun measurableSet_Icc fun r _ => ?_
      rw [aP_apply]
      dsimp only [wV]
      rw [neg_div, shL_neg_cancel]
    rw [hA]
    simpa using hWeakq0 w τ₁ τ₂ h1 h12 h2
  obtain ⟨qH0, _, _, _, _, _, _, _, hUniq0⟩ := L00.exists_unique_weak_sol 0
  have hZeroSol0 : ∀ τ ∈ Set.Icc (0 : ℝ) t, (0 : Hvarpi) = qH0 τ :=
    hUniq0 (fun _ => 0) (fun _ => 0) (memLp_const 0) continuousOn_const rfl
      (ae_of_all _ fun _ => map_zero _) (fun w τ₁ τ₂ _ _ _ => by simp)
  have hΔhq_eq0 : ∀ τ ∈ Set.Icc (0 : ℝ) t, Δhq τ = 0 := fun τ hτ => by
    have hw0 : wH τ = 0 := (hUniq0 wH wV hwV_mem hwH_cont hwH0 hwCompat hwWeak τ hτ).trans
      (hZeroSol0 τ hτ).symm
    have hnorm : ‖Δhq τ‖ = 0 := by
      rw [← shL_norm continuous_halfMaxwellian (τ / κ) (Δhq τ)]
      change ‖wH τ‖ = 0
      rw [hw0, norm_zero]
    exact norm_eq_zero.mp hnorm
  have hΔdq_ae0 : ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) t)), Δdq r = 0 := by
    filter_upwards [hGraphq, ae_restrict_mem measurableSet_Icc] with r hr hmem
    apply ι0_varpi_injective
    rw [hr, hΔhq_eq0 r hmem, map_zero]
  exact ⟨hΔhq_eq0, hΔdq_ae0⟩

/-- Uniqueness in the energy class. Let `(ΔhM, Δhq) ∈ C([0, t], HM1 × Hvarpi)` and
`(ΔdM, Δdq) ∈ L²([0, t], VM1 × Vvarpi)` start at `0`, satisfy the graph identities
`ι_M (ΔdM r) = Q1L (ΔhM r)`, `ι0_varpi (Δdq r) = Δhq r`, `Q1L (ΔdM r) = ΔdM r` a.e., and solve the two homogeneous
weak equations. Then `(ΔhM, Δhq) = 0` on `[0, t]` and `(ΔdM, Δdq) = 0` a.e. on `[0, t]`. -/
theorem full_class_energy_solution_uniqueness
    {G κ t δ : ℝ} {g : ℝ → Vec3 → Vec3 → ℝ}
    (hG0 : ∀ τ, GB G (g (clampT t (t - τ))))
    (hGj : ∀ τ j, GB G (gradX (g (clampT t (t - τ))) j))
    [CompleteSpace VM1] [TopologicalSpace.SeparableSpace VM1]
    [CompleteSpace HM1] [TopologicalSpace.SeparableSpace HM1]
    [TopologicalSpace.SeparableSpace Vvarpi] [TopologicalSpace.SeparableSpace Hvarpi]
    (LM0 : CitedLionsHilbertTriple VM1 HM1 ι_M t
      (fun τ => aW collW_M κ (hG0 τ) (hGj τ) (-τ / κ)) (fun _ => 0))
    (L00 : CitedLionsHilbertTriple Vvarpi Hvarpi ι0_varpi t
      (fun τ => aP κ (hG0 τ) (-τ / κ)) (fun _ => 0))
    (ΔhM : ℝ → HM1) (Δhq : ℝ → Hvarpi) (ΔdM : ℝ → VM1) (Δdq : ℝ → Vvarpi)
    (hContM : ContinuousOn ΔhM (Set.Icc (0 : ℝ) t))
    (hContq : ContinuousOn Δhq (Set.Icc (0 : ℝ) t))
    (hMemM : MemLp ΔdM 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    (hMemq : MemLp Δdq 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    (hZeroM : ΔhM 0 = 0) (hZeroq : Δhq 0 = 0)
    (hGraphM : ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) t)), ι_M (ΔdM r) = Q1L niceW_M (ΔhM r))
    (hGraphq : ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) t)), ι0_varpi (Δdq r) = Δhq r)
    (hIdemM : ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) t)), Q1L niceW_freqM (ΔdM r) = ΔdM r)
    (hWeakM : ∀ w : VM1, ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
      inner ℝ (sh1L continuous_unitMaxwellian (τ₂ / κ) (ΔhM τ₂)) (ι_M w) -
        inner ℝ (sh1L continuous_unitMaxwellian (τ₁ / κ) (ΔhM τ₁)) (ι_M w) +
        ∫ r in Set.Icc τ₁ τ₂,
          form0 collW_M κ (hG0 r) (hGj r) (ΔdM r)
            (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w) = 0)
    (hWeakq : ∀ w : Vvarpi, ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
      inner ℝ (shL continuous_halfMaxwellian (τ₂ / κ) (Δhq τ₂)) (ι0_varpi w) -
        inner ℝ (shL continuous_halfMaxwellian (τ₁ / κ) (Δhq τ₁)) (ι0_varpi w) +
        ∫ r in Set.Icc τ₁ τ₂,
          form2 κ (hG0 r) (Δdq r) (shL continuous_freq_mul_halfMaxwellian (-r / κ) w) =
        ∫ r in Set.Icc τ₁ τ₂,
          Real.sqrt δ * (κ⁻¹ *
            inner ℝ (commL (ΔhM r))
              (shL continuous_halfMaxwellian (-r / κ) (ι0_varpi w)))) :
    (∀ τ ∈ Set.Icc (0 : ℝ) t, ΔhM τ = 0 ∧ Δhq τ = 0) ∧
    (∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) t)), ΔdM r = 0 ∧ Δdq r = 0) := by
  obtain ⟨hΔhM_eq0, hΔdM_ae0⟩ :=
    uniqueness_M_part hG0 hGj LM0 ΔhM ΔdM hContM hMemM hZeroM hGraphM hIdemM hWeakM
  have hWeakq0 : ∀ w : Vvarpi, ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
      inner ℝ (shL continuous_halfMaxwellian (τ₂ / κ) (Δhq τ₂)) (ι0_varpi w) -
        inner ℝ (shL continuous_halfMaxwellian (τ₁ / κ) (Δhq τ₁)) (ι0_varpi w) +
        ∫ r in Set.Icc τ₁ τ₂,
          form2 κ (hG0 r) (Δdq r) (shL continuous_freq_mul_halfMaxwellian (-r / κ) w) = 0 := by
    intro w τ₁ τ₂ h1 h12 h2
    have hsub : Set.Icc τ₁ τ₂ ⊆ Set.Icc (0 : ℝ) t := Set.Icc_subset_Icc h1 h2
    have hRHS : (∫ r in Set.Icc τ₁ τ₂,
        Real.sqrt δ * (κ⁻¹ * inner ℝ (commL (ΔhM r))
          (shL continuous_halfMaxwellian (-r / κ) (ι0_varpi w)))) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun r hr => ?_
      rw [hΔhM_eq0 r (hsub hr), map_zero, inner_zero_left, mul_zero, mul_zero]
    exact (hWeakq w τ₁ τ₂ h1 h12 h2).trans hRHS
  obtain ⟨hΔhq_eq0, hΔdq_ae0⟩ :=
    uniqueness_q_part hG0 L00 Δhq Δdq hContq hMemq hZeroq hGraphq hWeakq0
  exact ⟨fun τ hτ => ⟨hΔhM_eq0 τ hτ, hΔhq_eq0 τ hτ⟩, hΔdM_ae0.and hΔdq_ae0⟩


end HardSphereFluctuations.Lemma62.CompletedTools
