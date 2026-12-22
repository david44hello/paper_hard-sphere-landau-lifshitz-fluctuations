-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.CurveSolutions
public import HardSphereFluctuations.Lemma62.AdjointQProjection_IBP
import Mathlib.Tactic

@[expose] public section

/-!
# The pairings of the equation in `H_M^1` as functionals on `V_M`

The source and the collision form define bounded functionals on `V_M = L²(λ M dx dv)`. On a class of
`M⁻¹ φ` their values are integrals against `φ`. Tested with `(1 - Δₓ) f` they are the pairings of the
Sobolev form with `f`.
-/

namespace HardSphereFluctuations.Lemma62.FunctionSolutions.FormToWeakAux

open scoped BigOperators ENNReal
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Spaces
open HardSphereFluctuations.Lemma62.Operators HardSphereFluctuations.Lemma62.EnergySpaces
open HardSphereFluctuations.Lemma62.QProjection HardSphereFluctuations.Lemma62.CompletedTools

/-- The weight of `V_M'` is positive. -/
lemma divM_pos (v : Vec3) : 0 < unitMaxwellian v / collisionFreq v :=
  div_pos (unitMaxwellian_pos v) (collisionFreq_pos v)

/-! ### The embedding of `V_M` into `H_M` -/

/-- The embedding of `V_M` into `H_M`. -/
noncomputable def jVM : VW unitMaxwellian →L[ℝ] HW unitMaxwellian :=
  lpEmbed continuous_freq_mul_unitMaxwellian continuous_unitMaxwellian freqM_pos unitMaxwellian_pos
    (inv_nonneg.mpr (Classical.choose_spec collisionFreq_lower_bound).1.le)
    (fun v => by
      have hc := Classical.choose_spec collisionFreq_lower_bound
      have h1 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hc.2 v) (unitMaxwellian_pos v).le) (inv_nonneg.mpr hc.1.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hc.1.ne', one_mul] at h1)

lemma jVM_coe (w : VW unitMaxwellian) : (jVM w : Vec3 × Vec3 → ℝ) =ᵐ[phM] w :=
  lpEmbed_coe continuous_freq_mul_unitMaxwellian continuous_unitMaxwellian freqM_pos
    unitMaxwellian_pos _ _ w

lemma jVM_sh (c : ℝ) (w : VW unitMaxwellian) :
    jVM (shL continuous_freq_mul_unitMaxwellian c w) = shL continuous_unitMaxwellian c (jVM w) :=
  lpEmbed_sh continuous_freq_mul_unitMaxwellian continuous_unitMaxwellian freqM_pos
    unitMaxwellian_pos _ _ c w

lemma jVM_c0 (w : VM1) : jVM (c0 continuous_freq_mul_unitMaxwellian w) =
    c0 continuous_unitMaxwellian (ι_M w) :=
  HW_ext ((jVM_coe _).trans (ι_M_comp0 w).symm)

lemma jVM_cG (j : Fin 3) (w : VM1) : jVM (cG continuous_freq_mul_unitMaxwellian j w) =
    cG continuous_unitMaxwellian j (ι_M w) :=
  HW_ext ((jVM_coe _).trans (ι_M_compG w j).symm)

lemma ι_M_sE (f : SmoothCore) : ι_M (sE _ continuous_freq_mul_unitMaxwellian f) =
    sE _ continuous_unitMaxwellian f := by
  unfold ι_M; exact hw1Embed_sE _ _ _ _ _ _ f

lemma jVM_eL (f : SmoothCore) (hf : ContDiff ℝ 2 f.fn) :
    jVM (eL continuous_freq_mul_unitMaxwellian f hf) = eL continuous_unitMaxwellian f hf := by
  unfold eL
  rw [jVM.map_sub, map_sum, jVM_c0, ι_M_sE]
  refine congrArg₂ (· - ·) rfl (Finset.sum_congr rfl fun j _ => ?_)
  rw [jVM_cG, ι_M_sE]

/-- The pairing in `H_M^1` with `f` is the pairing in `H_M` with `(1 - Δₓ) f`. -/
lemma inner_ι_M_sE (u : HM1) (f : SmoothCore) (hf : ContDiff ℝ 2 f.fn) :
    inner ℝ u (ι_M (sE _ continuous_freq_mul_unitMaxwellian f)) =
      inner ℝ (c0 continuous_unitMaxwellian u) (jVM (eL continuous_freq_mul_unitMaxwellian f hf)) := by
  rw [ι_M_sE, jVM_eL, inner_sE_eq continuous_unitMaxwellian unitMaxwellian_pos]

/-! ### Integrability of the pairings -/

lemma integrable_inner_HW {W : Vec3 → ℝ} (hW : Continuous W) (hpos : ∀ v, 0 < W v) (a b : HW W) :
    Integrable (fun p : Vec3 × Vec3 =>
      W p.2 * ((a : Vec3 × Vec3 → ℝ) p * (b : Vec3 × Vec3 → ℝ) p)) phM := by
  have h : Integrable (fun p => inner ℝ ((a : Vec3 × Vec3 → ℝ) p) ((b : Vec3 × Vec3 → ℝ) p))
      (phaseMeasureW W) := L2.integrable_inner a b
  refine ((integrable_phW hW hpos _).mp h).congr (ae_of_all _ fun p => ?_)
  exact congrArg (W p.2 * ·) (mul_comm _ _)

/-- The duality pairing of `V_M'` and `V_M` is an absolutely convergent integral. -/
lemma dualPairHW_integral (m : HW fun v => unitMaxwellian v / collisionFreq v)
    (w : VW unitMaxwellian) :
    Integrable (fun p : Vec3 × Vec3 =>
      unitMaxwellian p.2 * ((m : Vec3 × Vec3 → ℝ) p * (w : Vec3 × Vec3 → ℝ) p)) phM ∧
    dualPairHW unitMaxwellian continuous_unitMaxwellian unitMaxwellian_pos m w =
      ∫ p : Vec3 × Vec3, unitMaxwellian p.2 *
        ((m : Vec3 × Vec3 → ℝ) p * (w : Vec3 × Vec3 → ℝ) p) ∂phM := by
  have hc := continuous_unitMaxwellian
  have hp := unitMaxwellian_pos
  have h : (fun p : Vec3 × Vec3 => unitMaxwellian p.2 *
      ((mulInvSqrtFreq unitMaxwellian hc hp m : Vec3 × Vec3 → ℝ) p *
        (mulSqrtFreq unitMaxwellian hc hp w : Vec3 × Vec3 → ℝ) p)) =ᵐ[phM]
      fun p => unitMaxwellian p.2 * ((m : Vec3 × Vec3 → ℝ) p * (w : Vec3 × Vec3 → ℝ) p) := by
    filter_upwards [mulInvSqrtFreq_coe unitMaxwellian hc hp m, mulSqrtFreq_coe unitMaxwellian hc hp w]
      with p h1 h2
    have hs : Real.sqrt (collisionFreq p.2) ≠ 0 :=
      (Real.sqrt_pos.mpr (collisionFreq_pos p.2)).ne'
    rw [h1, h2]
    field_simp
  refine ⟨(integrable_inner_HW hc hp _ _).congr h, ?_⟩
  rw [dualPairHW_apply, inner_HW hc hp]
  exact integral_congr_ae h

/-! ### Integration by parts in the duality pairing -/

lemma dualPairHW_ibp (j : Fin 3) (ξ : VMDual1) (k : SmoothCore) :
    dualPairHW unitMaxwellian continuous_unitMaxwellian unitMaxwellian_pos
        (cG continuous_unitMaxwellian_div_freq j ξ)
        (c0 continuous_freq_mul_unitMaxwellian (sE _ continuous_freq_mul_unitMaxwellian k)) =
      -dualPairHW unitMaxwellian continuous_unitMaxwellian unitMaxwellian_pos
        (c0 continuous_unitMaxwellian_div_freq ξ)
        (cG continuous_freq_mul_unitMaxwellian j (sE _ continuous_freq_mul_unitMaxwellian k)) := by
  have hc := continuous_unitMaxwellian
  have hp := unitMaxwellian_pos
  have hV := continuous_freq_mul_unitMaxwellian
  have hD := continuous_unitMaxwellian_div_freq
  set D := dualPairHW unitMaxwellian hc hp with hDdef
  have key : (D.flip (c0 hV (sE _ hV k))).comp (cG hD j) =
      -(D.flip (cG hV j (sE _ hV k))).comp (c0 hD) := by
    refine hw1_clm_ext _ _ fun f => ?_
    change D (cG hD j (sE _ hD f)) (c0 hV (sE _ hV k)) = -D (c0 hD (sE _ hD f)) (cG hV j (sE _ hV k))
    have e1 : D (cG hD j (sE _ hD f)) (c0 hV (sE _ hV k)) =
        inner ℝ (cG hc j (sE _ hc f)) (c0 hc (sE _ hc k)) :=
      dualPairHW_eq_inner unitMaxwellian hc hp
        ((cG_sE hD divM_pos f j).trans (cG_sE hc hp f j).symm)
        ((c0_sE hc hp k).trans (c0_sE hV freqM_pos k).symm)
    have e2 : D (c0 hD (sE _ hD f)) (cG hV j (sE _ hV k)) =
        inner ℝ (c0 hc (sE _ hc f)) (cG hc j (sE _ hc k)) :=
      dualPairHW_eq_inner unitMaxwellian hc hp
        ((c0_sE hD divM_pos f).trans (c0_sE hc hp f).symm)
        ((cG_sE hc hp k j).trans (cG_sE hV freqM_pos k j).symm)
    rw [e1, e2, inner_ibp hc hp j (sE _ hc k) f, neg_neg]
  exact congrArg (fun T => T ξ) key

/-- The duality pairing of the Sobolev spaces with `f` is the zero-order pairing with `(1 - Δₓ) f`. -/
lemma dualPairVM1_sE (ξ : VMDual1) (f : SmoothCore) (hf : ContDiff ℝ 2 f.fn) :
    dualPairVM1 ξ (sE _ continuous_freq_mul_unitMaxwellian f) =
      dualPairHW unitMaxwellian continuous_unitMaxwellian unitMaxwellian_pos
        (c0 continuous_unitMaxwellian_div_freq ξ)
        (eL continuous_freq_mul_unitMaxwellian f hf) := by
  rw [map_eL continuous_freq_mul_unitMaxwellian
    (dualPairHW unitMaxwellian continuous_unitMaxwellian unitMaxwellian_pos
      (c0 continuous_unitMaxwellian_div_freq ξ)) f hf]
  unfold dualPairVM1
  simp only [_root_.add_apply, _root_.sum_apply, ContinuousLinearMap.bilinearComp_apply]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j _ => ?_)
  rw [cG_eq_c0 continuous_freq_mul_unitMaxwellian j f hf]
  exact dualPairHW_ibp j ξ (dj j f hf)

/-! ### The functionals of the source and of the collision form -/

/-- The source functional on `V_M`: the part `p` in `H_M` and the part `m` in `V_M'`. -/
noncomputable def srcF (κ : ℝ) (p : HW unitMaxwellian)
    (m : HW fun v => unitMaxwellian v / collisionFreq v) : VW unitMaxwellian →L[ℝ] ℝ :=
  (innerSL ℝ p).comp jVM +
    κ⁻¹ • dualPairHW unitMaxwellian continuous_unitMaxwellian unitMaxwellian_pos m

lemma srcF_apply (κ : ℝ) (p : HW unitMaxwellian)
    (m : HW fun v => unitMaxwellian v / collisionFreq v) (w : VW unitMaxwellian) :
    srcF κ p m w = inner ℝ p (jVM w) +
      κ⁻¹ * dualPairHW unitMaxwellian continuous_unitMaxwellian unitMaxwellian_pos m w := rfl

/-- The collision form of zero order on `V_M`. -/
noncomputable def colF {G : ℝ} {g : Vec3 → Vec3 → ℝ} (κ : ℝ) (hg : GB G g) :
    VW unitMaxwellian →L[ℝ] VW unitMaxwellian →L[ℝ] ℝ :=
  (κ ^ 2)⁻¹ • lF collW_M - κ⁻¹ • pF collW_M hg

lemma colF_apply {G : ℝ} {g : Vec3 → Vec3 → ℝ} (κ : ℝ) (hg : GB G g) (q w : VW unitMaxwellian) :
    colF κ hg q w = (κ ^ 2)⁻¹ * lF collW_M q w - κ⁻¹ * pF collW_M hg q w := rfl

lemma srcF_le {κ : ℝ} (hκ : 0 < κ) (p : HW unitMaxwellian)
    (m : HW fun v => unitMaxwellian v / collisionFreq v) (w : VW unitMaxwellian) :
    |srcF κ p m w| ≤ (‖jVM‖ * ‖p‖ + κ⁻¹ * ‖m‖) * ‖w‖ := by
  have k1 : 0 < κ⁻¹ := inv_pos.mpr hκ
  have h1 : |inner ℝ p (jVM w)| ≤ ‖p‖ * (‖jVM‖ * ‖w‖) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (jVM.le_opNorm w) (norm_nonneg _))
  have h2 := mul_le_mul_of_nonneg_left
    (dualPairHW_le unitMaxwellian continuous_unitMaxwellian unitMaxwellian_pos m w) k1.le
  rw [srcF_apply]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos k1]
  linarith

lemma colF_le {G : ℝ} {g : Vec3 → Vec3 → ℝ} {κ : ℝ} (hκ : 0 < κ) (hg : GB G g)
    (q w : VW unitMaxwellian) :
    |colF κ hg q w| ≤ ((κ ^ 2)⁻¹ * CL + κ⁻¹ * (Cb * G)) * ‖q‖ * ‖w‖ := by
  have k1 : 0 < κ⁻¹ := inv_pos.mpr hκ
  have k2 : 0 < (κ ^ 2)⁻¹ := by positivity
  have h1 := mul_le_mul_of_nonneg_left (lF_le collW_M q w) k2.le
  have h2 := mul_le_mul_of_nonneg_left (pF_le collW_M hg q w) k1.le
  rw [colF_apply]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos k1, abs_of_pos k2]
  linarith

/-- The Sobolev form tested with a shift of `f`. -/
lemma form0_sh_sE {G : ℝ} {g : Vec3 → Vec3 → ℝ} (κ : ℝ) (hg : GB G g) (hgj : ∀ j, GB G (gradX g j))
    (hgC : ∀ v, ContDiff ℝ 1 (fun x : Vec3 => g x v)) (u : VM1) (c : ℝ) (f : SmoothCore)
    (hf : ContDiff ℝ 2 f.fn) :
    form0 collW_M κ hg hgj u (sh1L continuous_freq_mul_unitMaxwellian c
        (sE _ continuous_freq_mul_unitMaxwellian f)) =
      colF κ hg (c0 continuous_freq_mul_unitMaxwellian u)
        (shL continuous_freq_mul_unitMaxwellian c (eL continuous_freq_mul_unitMaxwellian f hf)) := by
  rw [sh1L_sE, eL_shift]
  exact form0_sE_eq collW_M κ hg hgj hgC u (coreShift c f) (coreShift_c2 c f hf)

/-- The source of the Sobolev form tested with a shift of `f`. -/
lemma src_sh_sE (κ : ℝ) (P : HM1) (S : VMDual1) (c : ℝ) (f : SmoothCore)
    (hf : ContDiff ℝ 2 f.fn) :
    inner ℝ P (sh1L continuous_unitMaxwellian c (ι_M (sE _ continuous_freq_mul_unitMaxwellian f))) +
        κ⁻¹ * dualPairVM1 S (sh1L continuous_freq_mul_unitMaxwellian c
          (sE _ continuous_freq_mul_unitMaxwellian f)) =
      srcF κ (c0 continuous_unitMaxwellian P) (c0 continuous_unitMaxwellian_div_freq S)
        (shL continuous_freq_mul_unitMaxwellian c (eL continuous_freq_mul_unitMaxwellian f hf)) := by
  rw [← ι_M_sh, sh1L_sE, eL_shift, srcF_apply,
    inner_ι_M_sE P (coreShift c f) (coreShift_c2 c f hf),
    dualPairVM1_sE S (coreShift c f) (coreShift_c2 c f hf)]

/-! ### Values on the class of `M⁻¹ φ` -/

lemma cancelM (v : Vec3) (a b : ℝ) : unitMaxwellian v * (a * ((unitMaxwellian v)⁻¹ * b)) = a * b := by
  have h := (unitMaxwellian_pos v).ne'
  field_simp

/-- The pairing in `H_M` with the class of `M⁻¹ φ` is the integral against `φ`. -/
lemma inner_jVM_eq {a : HW unitMaxwellian} {A φ : Vec3 → Vec3 → ℝ} {w : VW unitMaxwellian}
    (ha : (a : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => A p.1 p.2)
    (hw : (w : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => (unitMaxwellian p.2)⁻¹ * φ p.1 p.2) :
    Integrable (fun p : Vec3 × Vec3 => A p.1 p.2 * φ p.1 p.2) phM ∧
      inner ℝ a (jVM w) = ∫ p : Vec3 × Vec3, A p.1 p.2 * φ p.1 p.2 ∂phM := by
  have hc := continuous_unitMaxwellian
  have hp := unitMaxwellian_pos
  have h : (fun p : Vec3 × Vec3 => unitMaxwellian p.2 *
      ((a : Vec3 × Vec3 → ℝ) p * (jVM w : Vec3 × Vec3 → ℝ) p)) =ᵐ[phM]
      fun p => A p.1 p.2 * φ p.1 p.2 := by
    filter_upwards [ha, hw, jVM_coe w] with p h1 h2 h3
    rw [h3, h1, h2, cancelM]
  refine ⟨(integrable_inner_HW hc hp _ _).congr h, ?_⟩
  rw [inner_HW hc hp]
  exact integral_congr_ae h

/-- The duality pairing with the class of `M⁻¹ φ` is the integral against `φ`. -/
lemma dualPairHW_eq {m : HW fun v => unitMaxwellian v / collisionFreq v} {A φ : Vec3 → Vec3 → ℝ}
    {w : VW unitMaxwellian} (hm : (m : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => A p.1 p.2)
    (hw : (w : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => (unitMaxwellian p.2)⁻¹ * φ p.1 p.2) :
    Integrable (fun p : Vec3 × Vec3 => A p.1 p.2 * φ p.1 p.2) phM ∧
      dualPairHW unitMaxwellian continuous_unitMaxwellian unitMaxwellian_pos m w =
        ∫ p : Vec3 × Vec3, A p.1 p.2 * φ p.1 p.2 ∂phM := by
  obtain ⟨h1, h2⟩ := dualPairHW_integral m w
  have h : (fun p : Vec3 × Vec3 => unitMaxwellian p.2 *
      ((m : Vec3 × Vec3 → ℝ) p * (w : Vec3 × Vec3 → ℝ) p)) =ᵐ[phM]
      fun p => A p.1 p.2 * φ p.1 p.2 := by
    filter_upwards [hm, hw] with p e1 e2
    rw [e1, e2, cancelM]
  exact ⟨h1.congr h, h2.trans (integral_congr_ae h)⟩

/-- The two source slots together give the integral of the full source `R` against `φ`. -/
lemma srcF_eq {κ : ℝ} (hκ : κ ≠ 0) {p : HW unitMaxwellian}
    {m : HW fun v => unitMaxwellian v / collisionFreq v} {R φ : Vec3 → Vec3 → ℝ}
    {w : VW unitMaxwellian}
    (hp : (p : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => projInvariantsXV R p.1 p.2)
    (hm : (m : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => κ * projOrthXV R p.1 p.2)
    (hw : (w : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => (unitMaxwellian p.2)⁻¹ * φ p.1 p.2) :
    srcF κ p m w = ∫ p : Vec3 × Vec3, R p.1 p.2 * φ p.1 p.2 ∂phM := by
  obtain ⟨i1, e1⟩ := inner_jVM_eq hp hw
  obtain ⟨i2, e2⟩ := dualPairHW_eq (A := fun x v => κ * projOrthXV R x v) hm hw
  rw [srcF_apply, e1, e2, ← integral_const_mul, ← integral_add i1 (i2.const_mul _)]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  change projInvariants (R p.1) p.2 * φ p.1 p.2 +
    κ⁻¹ * (κ * (R p.1 p.2 - projInvariants (R p.1) p.2) * φ p.1 p.2) = R p.1 p.2 * φ p.1 p.2
  field_simp
  ring

end HardSphereFluctuations.Lemma62.FunctionSolutions.FormToWeakAux
