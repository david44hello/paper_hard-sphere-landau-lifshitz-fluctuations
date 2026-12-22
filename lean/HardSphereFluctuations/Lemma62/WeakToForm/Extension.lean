-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.CurveSolutions
public import HardSphereFluctuations.Lemma62.WeakGradient
public import HardSphereFluctuations.Lemma62.AdjointQProjection_Base
public import HardSphereFluctuations.Lemma62.AdjointQProjection_Core
import HardSphereFluctuations.Lemma62.AdjointQProjection_IBP
import HardSphereFluctuations.Lemma62.AdjointQProjection_Dense
import HardSphereFluctuations.Lemma62.AdjointQProjection_Pair

@[expose] public section

/-!
# From the zero-order equation on smooth cores to the equation in `H_M^1`

The zero-order equation extends by density to all tests in `V_M`. The test `(1 - Δₓ) f` of the zero-order
equation is the test `f` of the Sobolev equation, and these `f` are total in `V_M^1`.
-/

namespace HardSphereFluctuations.Lemma62.FunctionSolutions.WeakToFormAux

open scoped BigOperators ENNReal
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Spaces
open HardSphereFluctuations.Lemma62.Operators HardSphereFluctuations.Lemma62.EnergySpaces
open HardSphereFluctuations.Lemma62.QProjection HardSphereFluctuations.Lemma62.CompletedTools

/-! ### Spaces and maps of order zero -/

/-- `V_M = L²(λ M dx dv)`. -/
noncomputable abbrev V0 := HW (fun v => collisionFreq v * unitMaxwellian v)

/-- `H_M = L²(M dx dv)`. -/
noncomputable abbrev H0 := HW unitMaxwellian

/-- `V_M' = L²(M / λ dx dv)`. -/
noncomputable abbrev D0 := HW (fun v => unitMaxwellian v / collisionFreq v)

theorem divM_pos (v : Vec3) : 0 < unitMaxwellian v / collisionFreq v :=
  div_pos (unitMaxwellian_pos v) (collisionFreq_pos v)

theorem M_le_freqM : ∃ C : ℝ, 0 ≤ C ∧ ∀ v, unitMaxwellian v ≤ C * (collisionFreq v * unitMaxwellian v) := by
  obtain ⟨c, hc, h⟩ := collisionFreq_lower_bound
  refine ⟨c⁻¹, (inv_pos.mpr hc).le, fun v => ?_⟩
  rw [inv_mul_eq_div, le_div_iff₀ hc]
  linarith [mul_le_mul_of_nonneg_right (h v) (unitMaxwellian_pos v).le]

/-- The embedding of `V_M` into `H_M`. -/
noncomputable def ιV : V0 →L[ℝ] H0 :=
  lpEmbed continuous_freq_mul_unitMaxwellian continuous_unitMaxwellian freqM_pos unitMaxwellian_pos
    (Classical.choose_spec M_le_freqM).1 (Classical.choose_spec M_le_freqM).2

theorem ιV_coe (u : V0) : (ιV u : Vec3 × Vec3 → ℝ) =ᵐ[phM] u := by
  unfold ιV
  exact lpEmbed_coe _ _ _ _ _ _ u

theorem ιV_c0 (u : VM1) : ιV (c0 continuous_freq_mul_unitMaxwellian u) =
    c0 continuous_unitMaxwellian (ι_M u) :=
  HW_ext ((ιV_coe _).trans (ι_M_comp0 u).symm)

theorem ιV_cG (j : Fin 3) (u : VM1) : ιV (cG continuous_freq_mul_unitMaxwellian j u) =
    cG continuous_unitMaxwellian j (ι_M u) :=
  HW_ext ((ιV_coe _).trans (ι_M_compG u j).symm)

theorem ι_M_sE (f : SmoothCore) : ι_M (sE _ continuous_freq_mul_unitMaxwellian f) =
    sE _ continuous_unitMaxwellian f := by
  unfold ι_M
  exact hw1Embed_sE _ _ _ _ _ _ f

theorem ιV_eL (f : SmoothCore) (hf : ContDiff ℝ 2 f.fn) :
    ιV (eL continuous_freq_mul_unitMaxwellian f hf) = eL continuous_unitMaxwellian f hf := by
  unfold eL
  rw [map_sub, map_sum, ιV_c0, ι_M_sE]
  refine congrArg₂ (· - ·) rfl (Finset.sum_congr rfl fun j _ => ?_)
  rw [ιV_cG, ι_M_sE]

theorem inner_ι_sE (y : HM1) (f : SmoothCore) (hf : ContDiff ℝ 2 f.fn) :
    inner ℝ y (ι_M (sE _ continuous_freq_mul_unitMaxwellian f)) =
      inner ℝ (c0 continuous_unitMaxwellian y) (ιV (eL continuous_freq_mul_unitMaxwellian f hf)) := by
  rw [ι_M_sE, ιV_eL, inner_sE_eq continuous_unitMaxwellian unitMaxwellian_pos]

/-! ### The pairing of `V_M'` and `V_M` -/

/-- The pairing of order zero. -/
noncomputable def pair0 : D0 →L[ℝ] V0 →L[ℝ] ℝ :=
  dualPairHW unitMaxwellian continuous_unitMaxwellian unitMaxwellian_pos

theorem pair0_eq (ξ : D0) (w : V0) : pair0 ξ w =
    ∫ p, unitMaxwellian p.2 * ((ξ : Vec3 × Vec3 → ℝ) p * (w : Vec3 × Vec3 → ℝ) p) ∂phM := by
  unfold pair0
  rw [dualPairHW_apply, inner_HW continuous_unitMaxwellian unitMaxwellian_pos]
  refine integral_congr_ae ?_
  filter_upwards [mulInvSqrtFreq_coe unitMaxwellian continuous_unitMaxwellian unitMaxwellian_pos ξ,
    mulSqrtFreq_coe unitMaxwellian continuous_unitMaxwellian unitMaxwellian_pos w] with p h1 h2
  have hs : Real.sqrt (collisionFreq p.2) ≠ 0 := (Real.sqrt_pos.mpr (collisionFreq_pos p.2)).ne'
  rw [h1, h2]
  field_simp

/-- The shear as a measurable equivalence. -/
noncomputable def shFe (c : ℝ) : (Vec3 × Vec3) ≃ᵐ (Vec3 × Vec3) where
  toFun p := (p.1 - c • p.2, p.2)
  invFun p := (p.1 + c • p.2, p.2)
  left_inv p := by simp
  right_inv p := by simp
  measurable_toFun := by
    change Measurable fun p : Vec3 × Vec3 => (p.1 - c • p.2, p.2)
    fun_prop
  measurable_invFun := by
    change Measurable fun p : Vec3 × Vec3 => (p.1 + c • p.2, p.2)
    fun_prop

theorem shFe_mp (c : ℝ) : MeasurePreserving (shFe c) phM phM := mp_shF_phM c

theorem pair0_sh (c : ℝ) (ξ : D0) (w : V0) :
    pair0 (shL continuous_unitMaxwellian_div_freq c ξ) (shL continuous_freq_mul_unitMaxwellian c w) =
      pair0 ξ w := by
  rw [pair0_eq, pair0_eq]
  have h := (shFe_mp c).integral_comp' fun p : Vec3 × Vec3 =>
    unitMaxwellian p.2 * ((ξ : Vec3 × Vec3 → ℝ) p * (w : Vec3 × Vec3 → ℝ) p)
  rw [← h]
  refine integral_congr_ae ?_
  filter_upwards [ae_of_phW continuous_unitMaxwellian_div_freq divM_pos
      (shL_coe continuous_unitMaxwellian_div_freq c ξ),
    ae_of_phW continuous_freq_mul_unitMaxwellian freqM_pos
      (shL_coe continuous_freq_mul_unitMaxwellian c w)] with p h1 h2
  rw [h1, h2]
  rfl

theorem dualPairVM1_apply (ξ : VMDual1) (w : VM1) : dualPairVM1 ξ w =
    pair0 (c0 continuous_unitMaxwellian_div_freq ξ) (c0 continuous_freq_mul_unitMaxwellian w) +
      ∑ j : Fin 3, pair0 (cG continuous_unitMaxwellian_div_freq j ξ)
        (cG continuous_freq_mul_unitMaxwellian j w) := by
  unfold dualPairVM1 pair0
  simp only [_root_.add_apply, _root_.sum_apply, ContinuousLinearMap.bilinearComp_apply]

theorem divM_le_M : ∃ C : ℝ, 0 ≤ C ∧ ∀ v, unitMaxwellian v / collisionFreq v ≤ C * unitMaxwellian v := by
  obtain ⟨c, hc, h⟩ := collisionFreq_lower_bound
  refine ⟨c⁻¹, (inv_pos.mpr hc).le, fun v => ?_⟩
  rw [div_eq_mul_inv, mul_comm]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hc (h v)) (unitMaxwellian_pos v).le

/-- `H_M^1` as a subspace of `(V_M')^1`. -/
noncomputable def toDual1 : HM1 →L[ℝ] VMDual1 :=
  hw1Embed continuous_unitMaxwellian continuous_unitMaxwellian_div_freq unitMaxwellian_pos divM_pos
    (Classical.choose_spec divM_le_M).1 (Classical.choose_spec divM_le_M).2

theorem toDual1_c0 (u : HM1) : (c0 continuous_unitMaxwellian_div_freq (toDual1 u) : Vec3 × Vec3 → ℝ)
    =ᵐ[phM] c0 continuous_unitMaxwellian u :=
  hw1Embed_comp0 continuous_unitMaxwellian continuous_unitMaxwellian_div_freq unitMaxwellian_pos
    divM_pos (Classical.choose_spec divM_le_M).1 (Classical.choose_spec divM_le_M).2 u

theorem toDual1_sE (k : SmoothCore) : toDual1 (sE _ continuous_unitMaxwellian k) =
    sE _ continuous_unitMaxwellian_div_freq k := by
  unfold toDual1
  exact hw1Embed_sE _ _ _ _ _ _ k

theorem toDual1_pair (u : HM1) (w : VM1) : dualPairVM1 (toDual1 u) w = inner ℝ u (ι_M w) := by
  unfold toDual1
  exact dualPairVM1_eq_inner u w _ _

theorem pair0_inner {ξ : D0} {u : H0} (h : (ξ : Vec3 × Vec3 → ℝ) =ᵐ[phM] u) (w : V0) :
    pair0 ξ w = inner ℝ u (ιV w) := by
  unfold pair0
  exact dualPairHW_eq_inner _ _ _ h (ιV_coe w)

/-- The Sobolev pairing with `f` is the pairing of order zero with `(1 - Δₓ) f`. -/
theorem dualPairVM1_sE (ξ : VMDual1) (f : SmoothCore) (hf : ContDiff ℝ 2 f.fn) :
    dualPairVM1 ξ (sE _ continuous_freq_mul_unitMaxwellian f) =
      pair0 (c0 continuous_unitMaxwellian_div_freq ξ) (eL continuous_freq_mul_unitMaxwellian f hf) := by
  have key : (ContinuousLinearMap.flip dualPairVM1) (sE _ continuous_freq_mul_unitMaxwellian f) =
      ((ContinuousLinearMap.flip pair0) (eL continuous_freq_mul_unitMaxwellian f hf)).comp
        (c0 continuous_unitMaxwellian_div_freq) := by
    refine hw1_clm_ext _ _ fun k => ?_
    change dualPairVM1 (sE _ continuous_unitMaxwellian_div_freq k) _ =
      pair0 (c0 continuous_unitMaxwellian_div_freq (sE _ continuous_unitMaxwellian_div_freq k)) _
    rw [← toDual1_sE, toDual1_pair, inner_ι_sE _ f hf]
    exact (pair0_inner (toDual1_c0 _) _).symm
  exact congrArg (fun T => T ξ) key

/-! ### The collision form -/

/-- The form `κ⁻² L - κ⁻¹ B_g` on `V_M`. -/
noncomputable def form00 (κ : ℝ) {G : ℝ} {g : Vec3 → Vec3 → ℝ} (hg : GB G g) : V0 →L[ℝ] V0 →L[ℝ] ℝ :=
  (κ ^ 2)⁻¹ • lF collW_M - κ⁻¹ • pF collW_M hg

theorem form00_apply (κ : ℝ) {G : ℝ} {g : Vec3 → Vec3 → ℝ} (hg : GB G g) (u w : V0) :
    form00 κ hg u w = (κ ^ 2)⁻¹ * lF collW_M u w - κ⁻¹ * pF collW_M hg u w := by
  unfold form00
  simp only [_root_.sub_apply, _root_.smul_apply, smul_eq_mul]

/-- The sheared form `κ⁻² L - κ⁻¹ B_g` on `V_M`. -/
noncomputable def a00 (κ : ℝ) {G : ℝ} {g : Vec3 → Vec3 → ℝ} (hg : GB G g) (c : ℝ) :
    V0 →L[ℝ] V0 →L[ℝ] ℝ :=
  (form00 κ hg).bilinearComp (shL continuous_freq_mul_unitMaxwellian c)
    (shL continuous_freq_mul_unitMaxwellian c)

theorem a00_apply (κ : ℝ) {G : ℝ} {g : Vec3 → Vec3 → ℝ} (hg : GB G g) (c : ℝ) (u w : V0) :
    a00 κ hg c u w = form00 κ hg (shL continuous_freq_mul_unitMaxwellian c u)
      (shL continuous_freq_mul_unitMaxwellian c w) := rfl

/-- A bound of the form. -/
noncomputable def B00 (κ G : ℝ) : ℝ := (κ ^ 2)⁻¹ * CL + κ⁻¹ * (Cb * G)

theorem B00_nonneg {κ G : ℝ} (hκ : 0 < κ) (hG : 0 ≤ G) : 0 ≤ B00 κ G := by
  have h1 := CL_nn
  have h2 := Cb_nn
  unfold B00
  positivity

theorem a00_le {κ : ℝ} (hκ : 0 < κ) {G : ℝ} {g : Vec3 → Vec3 → ℝ} (hg : GB G g) (c : ℝ) (u w : V0) :
    |a00 κ hg c u w| ≤ B00 κ G * ‖u‖ * ‖w‖ := by
  have k1 : 0 < κ⁻¹ := inv_pos.mpr hκ
  have k2 : 0 < (κ ^ 2)⁻¹ := by positivity
  have h1 := lF_le collW_M (shL continuous_freq_mul_unitMaxwellian c u)
    (shL continuous_freq_mul_unitMaxwellian c w)
  have h2 := pF_le collW_M hg (shL continuous_freq_mul_unitMaxwellian c u)
    (shL continuous_freq_mul_unitMaxwellian c w)
  rw [shL_norm, shL_norm] at h1 h2
  rw [a00_apply, form00_apply]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos k1, abs_of_pos k2]
  have m1 := mul_le_mul_of_nonneg_left h1 k2.le
  have m2 := mul_le_mul_of_nonneg_left h2 k1.le
  unfold B00
  linarith

theorem a00_measurable {G : ℝ} (κ : ℝ) {gτ : ℝ → Vec3 → Vec3 → ℝ} (hg : ∀ τ, GB G (gτ τ))
    (hm : Measurable fun q : ℝ × (Vec3 × Vec3) => gτ q.1 q.2.1 q.2.2) (u w : V0) :
    Measurable fun τ => a00 κ (hg τ) (-τ / κ) u w := by
  have hs : ∀ u : V0, Continuous fun τ : ℝ => shL continuous_freq_mul_unitMaxwellian (-τ / κ) u :=
    fun u => (shL_continuous _ u).comp (continuous_shearTime κ)
  simp only [a00_apply, form00_apply]
  exact ((meas_lF collW_M (hs u) (hs w)).const_mul _).sub
    ((meas_pF collW_M hg hm (hs u) (hs w)).const_mul _)

/-- The Sobolev form tested with `f` is the form of order zero tested with `(1 - Δₓ) f`. -/
theorem aW_sE (κ : ℝ) {G : ℝ} {g : Vec3 → Vec3 → ℝ} (hg : GB G g) (hgj : ∀ j, GB G (gradX g j))
    (hgC : ∀ v, ContDiff ℝ 1 (fun x : Vec3 => g x v)) (c : ℝ) (u : VM1) (f : SmoothCore)
    (hf : ContDiff ℝ 2 f.fn) :
    aW collW_M κ hg hgj c u (sE _ continuous_freq_mul_unitMaxwellian f) =
      a00 κ hg c (c0 continuous_freq_mul_unitMaxwellian u)
        (eL continuous_freq_mul_unitMaxwellian f hf) := by
  have h := form0_sE_eq collW_M κ hg hgj hgC (sh1L continuous_freq_mul_unitMaxwellian c u)
    (coreShift c f) (coreShift_c2 c f hf)
  rw [a00_apply, form00_apply, eL_shift, aW_apply, sh1L_sE]
  exact h

/-! ### Total sets of tests -/

/-- A functional on `V_M^1` that vanishes on the `C²` cores is zero. -/
theorem fn1_zero_of_c2 (Λ : VM1 →L[ℝ] ℝ)
    (h : ∀ f : SmoothCore, ContDiff ℝ 2 f.fn → Λ (sE _ continuous_freq_mul_unitMaxwellian f) = 0) :
    Λ = 0 := by
  have hc := continuous_freq_mul_unitMaxwellian
  have hcs : CompleteSpace VM1 := completeSpace_HW1 _ _
  set u : VM1 := (InnerProductSpace.toDual ℝ VM1).symm Λ with hu
  have hΛ : ∀ w, Λ w = inner ℝ u w := fun w => by
    rw [hu, InnerProductSpace.toDual_symm_apply]
  have h0 : innerSL ℝ (c0 hc u) = 0 := fn_zero_of_eL hc freqM_pos _ fun f hf => by
    have h1 := h f hf
    rw [hΛ, inner_sE_eq hc freqM_pos u f hf] at h1
    exact h1
  have h1 : c0 hc u = 0 := by
    have h2 := congrArg (fun T => T (c0 hc u)) h0
    exact inner_self_eq_zero.mp h2
  have h2 : u = 0 := hw1_ext_c0 hc freqM_pos (by rw [h1, map_zero])
  refine ContinuousLinearMap.ext fun w => ?_
  rw [hΛ, h2, inner_zero_left, _root_.zero_apply]

/-! ### The extension -/

theorem memLp_fun {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {μ : Measure ℝ} (T : E →L[ℝ] F →L[ℝ] ℝ) {y : ℝ → E} (hy : MemLp y 2 μ) :
    MemLp (fun r => (T (y r) : StrongDual ℝ F)) 2 μ := T.comp_memLp' hy

/-- A weak equation that holds on a total set of tests holds for all tests. -/
theorem weak_of_total {E H D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup D]
    [NormedSpace ℝ D] (ι : E →L[ℝ] H) (S : Set E)
    (hS : ∀ Λ : E →L[ℝ] ℝ, (∀ w ∈ S, Λ w = 0) → Λ = 0) {t M : ℝ} (a : ℝ → E →L[ℝ] E →L[ℝ] ℝ)
    (hm : ∀ u w, Measurable fun τ => a τ u w) (hM : 0 ≤ M)
    (hb : ∀ τ u w, |a τ u w| ≤ M * ‖u‖ * ‖w‖) (T : D →L[ℝ] E →L[ℝ] ℝ) {ξ : ℝ → D}
    (hξ : MemLp ξ 2 (timeVol t)) {u : ℝ → E} (hu : MemLp u 2 (timeVol t)) (y₁ y₂ : H) {τ₁ τ₂ : ℝ}
    (h1 : 0 ≤ τ₁) (h2 : τ₂ ≤ t)
    (h : ∀ w ∈ S, inner ℝ y₂ (ι w) - inner ℝ y₁ (ι w) + ∫ r in Set.Icc τ₁ τ₂, a r (u r) w =
      ∫ r in Set.Icc τ₁ τ₂, T (ξ r) w) (w : E) :
    inner ℝ y₂ (ι w) - inner ℝ y₁ (ι w) + ∫ r in Set.Icc τ₁ τ₂, a r (u r) w =
      ∫ r in Set.Icc τ₁ τ₂, T (ξ r) w := by
  obtain ⟨Λ, hΛ⟩ := exists_defect ι a hm hM (fun r _ => hb r) (memLp_fun T hξ) hu y₁ y₂ h1 h2
  have hz : Λ = 0 := hS Λ fun w hw => by
    rw [hΛ, sub_eq_zero]
    exact h w hw
  have h4 := hΛ w
  rw [hz] at h4
  exact sub_eq_zero.mp h4.symm

theorem secondCountable_VM1 : SecondCountableTopology VM1 := by
  have : SecondCountableTopology (HW1Ambient fun v => collisionFreq v * unitMaxwellian v) :=
    secondCountable_HW1Ambient _ continuous_freq_mul_unitMaxwellian
  infer_instance

/-- The classes of the `C²` cores in `V_M`. -/
def coreSet0 : Set V0 := {w | ∃ ψ : SmoothCore, ContDiff ℝ 2 ψ.fn ∧
  w = c0 continuous_freq_mul_unitMaxwellian (sE _ continuous_freq_mul_unitMaxwellian ψ)}

/-- The classes of the `C²` cores in `V_M^1`. -/
def coreSet1 : Set VM1 := {w | ∃ ψ : SmoothCore, ContDiff ℝ 2 ψ.fn ∧
  w = sE _ continuous_freq_mul_unitMaxwellian ψ}

theorem coreSet0_total (Λ : V0 →L[ℝ] ℝ) (h : ∀ w ∈ coreSet0, Λ w = 0) : Λ = 0 :=
  fn_zero_of_core continuous_freq_mul_unitMaxwellian Λ fun ψ hψ => h _ ⟨ψ, hψ, rfl⟩

theorem coreSet1_total (Λ : VM1 →L[ℝ] ℝ) (h : ∀ w ∈ coreSet1, Λ w = 0) : Λ = 0 :=
  fn1_zero_of_c2 Λ fun ψ hψ => h _ ⟨ψ, hψ, rfl⟩

section extension
variable {G κ t : ℝ} {γ : ℝ → Vec3 → Vec3 → ℝ} (hG0 : ∀ r, GB G (γ r))
  (hGj : ∀ r j, GB G (gradX (γ r) j))

theorem aW_measurable (hm : Measurable fun q : ℝ × (Vec3 × Vec3) => γ q.1 q.2.1 q.2.2)
    (hmj : ∀ j, Measurable fun q : ℝ × (Vec3 × Vec3) => gradX (γ q.1) j q.2.1 q.2.2) (u w : VM1) :
    Measurable fun τ => aW collW_M κ (hG0 τ) (hGj τ) (-τ / κ) u w := by
  simp only [aW_apply]
  exact meas_form0 collW_M κ hG0 hGj hm hmj u w

/-- The equation of order zero for all tests in `V_M`. -/
theorem zero_all (hκ : 0 < κ) (hm : Measurable fun q : ℝ × (Vec3 × Vec3) => γ q.1 q.2.1 q.2.2)
    {u : ℝ → V0} (hu : MemLp u 2 (timeVol t)) {ξ : ℝ → D0} (hξ : MemLp ξ 2 (timeVol t))
    (y₁ y₂ : H0) {τ₁ τ₂ : ℝ} (h1 : 0 ≤ τ₁) (h2 : τ₂ ≤ t)
    (hcore : ∀ ψ : SmoothCore, ContDiff ℝ 2 ψ.fn →
      inner ℝ y₂ (c0 continuous_unitMaxwellian (sE _ continuous_unitMaxwellian ψ)) -
        inner ℝ y₁ (c0 continuous_unitMaxwellian (sE _ continuous_unitMaxwellian ψ)) +
        ∫ r in Set.Icc τ₁ τ₂, a00 κ (hG0 r) (-r / κ) (u r)
          (c0 continuous_freq_mul_unitMaxwellian (sE _ continuous_freq_mul_unitMaxwellian ψ)) =
        ∫ r in Set.Icc τ₁ τ₂, pair0 (ξ r)
          (c0 continuous_freq_mul_unitMaxwellian (sE _ continuous_freq_mul_unitMaxwellian ψ))) (w : V0) :
    inner ℝ y₂ (ιV w) - inner ℝ y₁ (ιV w) + ∫ r in Set.Icc τ₁ τ₂, a00 κ (hG0 r) (-r / κ) (u r) w =
      ∫ r in Set.Icc τ₁ τ₂, pair0 (ξ r) w := by
  have hsc : SecondCountableTopology V0 := secondCountable_HW _ continuous_freq_mul_unitMaxwellian
  refine weak_of_total ιV coreSet0 coreSet0_total (fun r => a00 κ (hG0 r) (-r / κ))
    (a00_measurable κ hG0 hm) (B00_nonneg hκ (hG0 0).nn) (fun r => a00_le hκ (hG0 r) (-r / κ)) pair0
    hξ hu y₁ y₂ h1 h2 ?_ w
  rintro _ ⟨ψ, hψ, rfl⟩
  rw [ιV_c0, ι_M_sE]
  exact hcore ψ hψ

end extension

end HardSphereFluctuations.Lemma62.FunctionSolutions.WeakToFormAux
