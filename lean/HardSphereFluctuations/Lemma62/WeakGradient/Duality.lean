-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.EnergySolution
public import HardSphereFluctuations.Lemma62.AdjointQProjection_Dense
public import HardSphereFluctuations.Lemma62.AdjointQProjection_IBP
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Tactic

@[expose] public section

/-!
# Weak gradients as a closed linear condition on the graph space

A pair `z = (h, D)` in `HW1Ambient W` is a weak pair if `∫ h ∂_j f + ∫ D_j f = 0` for all `C¹` functions
`f` of compact support. Each condition is a continuous linear functional `defect f j` of `z`. The
functionals vanish on `HW1 W`, by integration by parts on the smooth core. Conversely, a weak pair that
is orthogonal to `HW1 W` satisfies `⟨h, (1 - Δₓ) f⟩ = 0` for all `C²` functions `f` of compact support,
so it is zero.
-/

namespace HardSphereFluctuations.Lemma62.FunctionSolutions.WeakGradientAux

open scoped BigOperators ENNReal ContDiff
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Spaces
open HardSphereFluctuations.Lemma62.Operators HardSphereFluctuations.Lemma62.QProjection

/-- The classical gradient component of a core function, as a function on phase space. -/
noncomputable def gC (f : SmoothCore) (j : Fin 3) (p : Vec3 × Vec3) : ℝ :=
  gradX (fun x v => f.fn (x, v)) j p.1 p.2

lemma gC_continuous (f : SmoothCore) (j : Fin 3) : Continuous (gC f j) := f.gradX_continuous j

lemma gC_compact (f : SmoothCore) (j : Fin 3) : HasCompactSupport (gC f j) :=
  f.gradX_hasCompactSupport j

/-! ### Tests with a weight in `v` -/

/-- The core function `b(v) f(x, v)`. -/
noncomputable def mulV (b : Vec3 → ℝ) (hb : ContDiff ℝ 1 b) (f : SmoothCore) : SmoothCore where
  fn := fun p => b p.2 * f.fn p
  contDiff := (hb.comp contDiff_snd).mul f.contDiff
  compactSupport := f.compactSupport.mul_left

lemma gC_mulV (b : Vec3 → ℝ) (hb : ContDiff ℝ 1 b) (f : SmoothCore) (j : Fin 3) (p : Vec3 × Vec3) :
    gC (mulV b hb f) j p = b p.2 * gC f j p := by
  unfold gC gradX
  change fderiv ℝ (fun y : Vec3 => b p.2 * f.fn (y, p.2)) p.1 _ = _
  rw [fderiv_const_mul (hasFDerivAt_core f p.1 p.2).differentiableAt]
  rfl

lemma int_mul {g F : Vec3 × Vec3 → ℝ} (hg : LocallyIntegrable g phM) (hF : Continuous F)
    (hs : HasCompactSupport F) : Integrable (fun p => g p * F p) phM :=
  hg.integrable_smul_right_of_hasCompactSupport hF hs

lemma weak_core {h : Vec3 → Vec3 → ℝ} {D : Fin 3 → Vec3 → Vec3 → ℝ} (hD : IsWeakGradX h D)
    (f : SmoothCore) (j : Fin 3) :
    ∫ p, Function.uncurry h p * gC f j p ∂phM = -∫ p, Function.uncurry (D j) p * f.fn p ∂phM :=
  hD.integral_eq (fun x v => f.fn (x, v)) ⟨f.contDiff, f.compactSupport⟩ j

/-- The integrand of the defect of a weak pair. -/
noncomputable def dens (h : Vec3 → Vec3 → ℝ) (D : Fin 3 → Vec3 → Vec3 → ℝ) (f : SmoothCore) (j : Fin 3)
    (p : Vec3 × Vec3) : ℝ :=
  Function.uncurry h p * gC f j p + Function.uncurry (D j) p * f.fn p

section weight
variable {h : Vec3 → Vec3 → ℝ} {D : Fin 3 → Vec3 → Vec3 → ℝ} (hD : IsWeakGradX h D)
  (f : SmoothCore) (j : Fin 3)

include hD in
lemma dens_split {b : Vec3 → ℝ} (hb : Continuous b) :
    Integrable (fun p : Vec3 × Vec3 => b p.2 * dens h D f j p) phM ∧
      ∫ p : Vec3 × Vec3, b p.2 * dens h D f j p ∂phM =
        (∫ p : Vec3 × Vec3, Function.uncurry h p * (b p.2 * gC f j p) ∂phM) +
          ∫ p : Vec3 × Vec3, Function.uncurry (D j) p * (b p.2 * f.fn p) ∂phM := by
  have hbc : Continuous fun p : Vec3 × Vec3 => b p.2 := hb.comp continuous_snd
  have i1 := int_mul hD.locallyIntegrable (hbc.mul (gC_continuous f j)) (gC_compact f j).mul_left
  have i2 := int_mul (hD.locallyIntegrable_grad j) (hbc.mul f.contDiff.continuous)
    f.compactSupport.mul_left
  have e : (fun p : Vec3 × Vec3 => b p.2 * dens h D f j p) = fun p =>
      Function.uncurry h p * (b p.2 * gC f j p) + Function.uncurry (D j) p * (b p.2 * f.fn p) := by
    funext p; unfold dens; ring
  rw [e]
  exact ⟨i1.add i2, integral_add i1 i2⟩

lemma dens_fubini {b : Vec3 → ℝ}
    (hi : Integrable (fun p : Vec3 × Vec3 => b p.2 * dens h D f j p) phM) :
    ∫ p : Vec3 × Vec3, b p.2 * dens h D f j p ∂phM = ∫ v, b v * ∫ x, dens h D f j (x, v) := by
  rw [integral_prod_symm _ hi]
  exact integral_congr_ae (ae_of_all _ fun v => integral_const_mul (b v) _)

include hD in
lemma dens_slice : ∀ᵐ v ∂(volume : Measure Vec3), ∫ x, dens h D f j (x, v) = 0 := by
  have h1 : Integrable (dens h D f j) phM := by
    simpa using (dens_split hD f j (b := fun _ => 1) continuous_const).1
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero h1.integral_prod_right.locallyIntegrable
    fun b hb _ => ?_
  have hb1 : ContDiff ℝ 1 b := hb.of_le (by exact_mod_cast le_top)
  obtain ⟨i, e⟩ := dens_split hD f j hb.continuous
  have h2 := weak_core hD (mulV b hb1 f) j
  simp only [gC_mulV] at h2
  change ∫ v, b v * ∫ x, dens h D f j (x, v) = 0
  rw [← dens_fubini f j i, e, h2]
  exact neg_add_cancel _

include hD in
/-- The weak gradient may be tested with `a(v) f(x, v)` for a continuous `a`. -/
lemma weak_core_weight {a : Vec3 → ℝ} (ha : Continuous a) :
    ∫ p : Vec3 × Vec3, Function.uncurry h p * (a p.2 * gC f j p) ∂phM =
      -∫ p : Vec3 × Vec3, Function.uncurry (D j) p * (a p.2 * f.fn p) ∂phM := by
  obtain ⟨i, e⟩ := dens_split hD f j ha
  rw [dens_fubini f j i] at e
  have h0 : ∫ v, a v * ∫ x, dens h D f j (x, v) = 0 :=
    integral_eq_zero_of_ae ((dens_slice hD f j).mono fun v hv => by
      change a v * _ = 0
      rw [hv, mul_zero])
  linarith

end weight

/-! ### Uniqueness -/

lemma weak_unique {h h' : Vec3 → Vec3 → ℝ} {D D' : Fin 3 → Vec3 → Vec3 → ℝ}
    (hh : Function.uncurry h =ᵐ[phM] Function.uncurry h') (hD : IsWeakGradX h D)
    (hD' : IsWeakGradX h' D') (j : Fin 3) :
    Function.uncurry (D j) =ᵐ[phM] Function.uncurry (D' j) := by
  refine ae_eq_of_integral_contDiff_smul_eq (hD.locallyIntegrable_grad j)
    (hD'.locallyIntegrable_grad j) fun g hg hgs => ?_
  set f : SmoothCore := ⟨g, hg.of_le (by exact_mod_cast le_top), hgs⟩ with hf
  have h1 := weak_core hD f j
  have h2 := weak_core hD' f j
  have h3 : ∫ p, Function.uncurry h p * gC f j p ∂phM = ∫ p, Function.uncurry h' p * gC f j p ∂phM :=
    integral_congr_ae (hh.mono fun p hp => congrArg (· * gC f j p) hp)
  have h4 : ∀ E : Vec3 × Vec3 → ℝ, ∫ p, g p • E p ∂phM = ∫ p, E p * f.fn p ∂phM := fun E =>
    integral_congr_ae (ae_of_all _ fun p => mul_comm _ _)
  rw [h4, h4]
  linarith

/-! ### The defect functionals -/

section defect
variable {W : Vec3 → ℝ} (hW : Continuous W) (hpos : ∀ v, 0 < W v)

include hW hpos in
lemma divW_memLp {g : Vec3 × Vec3 → ℝ} (hg : Continuous g) (hs : HasCompactSupport g) :
    MemLp (fun p : Vec3 × Vec3 => (W p.2)⁻¹ * g p) 2 (phaseMeasureW W) := by
  have : IsFiniteMeasureOnCompacts (phaseMeasureW W) := isFiniteMeasureOnCompacts_phaseMeasureW W hW
  have hc : Continuous fun p : Vec3 × Vec3 => (W p.2)⁻¹ * g p :=
    ((hW.comp continuous_snd).inv₀ fun p => (hpos p.2).ne').mul hg
  exact hc.memLp_of_hasCompactSupport hs.mul_left

/-- The class of `g / W`. -/
noncomputable def divW {g : Vec3 × Vec3 → ℝ} (hg : Continuous g) (hs : HasCompactSupport g) : HW W :=
  (divW_memLp hW hpos hg hs).toLp _

lemma inner_divW {g : Vec3 × Vec3 → ℝ} (hg : Continuous g) (hs : HasCompactSupport g) (u : HW W) :
    inner ℝ (divW hW hpos hg hs) u = ∫ p, (u : Vec3 × Vec3 → ℝ) p * g p ∂phM := by
  rw [inner_HW hW hpos]
  refine integral_congr_ae ?_
  filter_upwards [ae_of_phW hW hpos (divW_memLp hW hpos hg hs).coeFn_toLp] with p hp
  unfold divW
  rw [hp]
  have := (hpos p.2).ne'
  field_simp

/-- `z = (h, D) ↦ ∫ h ∂_j f + ∫ D_j f`. -/
noncomputable def defect (f : SmoothCore) (j : Fin 3) : HW1Ambient W →L[ℝ] ℝ :=
  (innerSL ℝ (divW hW hpos (gC_continuous f j) (gC_compact f j))).comp (comp0 W) +
    (innerSL ℝ (divW hW hpos f.contDiff.continuous f.compactSupport)).comp (compG W j)

lemma defect_apply (f : SmoothCore) (j : Fin 3) (z : HW1Ambient W) :
    defect hW hpos f j z = (∫ p, (comp0 W z : Vec3 × Vec3 → ℝ) p * gC f j p ∂phM) +
      ∫ p, (compG W j z : Vec3 × Vec3 → ℝ) p * f.fn p ∂phM :=
  congrArg₂ (· + ·) (inner_divW hW hpos _ _ _) (inner_divW hW hpos _ _ _)

/-- Integration by parts for two core functions. -/
lemma core_ibp (f g : SmoothCore) (j : Fin 3) :
    (∫ p, g.fn p * gC f j p ∂phM) + ∫ p, gC g j p * f.fn p ∂phM = 0 := by
  have i1 : Integrable (fun p => g.fn p * gC f j p) phM :=
    (g.contDiff.continuous.mul (gC_continuous f j)).integrable_of_hasCompactSupport
      (gC_compact f j).mul_left
  have i2 : Integrable (fun p => gC g j p * f.fn p) phM :=
    ((gC_continuous g j).mul f.contDiff.continuous).integrable_of_hasCompactSupport
      f.compactSupport.mul_left
  rw [← integral_add i1 i2]
  refine phM_zero (i1.add i2) fun v => ?_
  have h := ibp_x0 (slice_contDiff g v) (slice_contDiff f v) (slice_compact f v) (Pi.single j 1)
  rw [← h]
  exact integral_congr_ae (ae_of_all _ fun x => add_comm _ _)

lemma defect_sE (f g : SmoothCore) (j : Fin 3) : defect hW hpos f j (sE W hW g).1 = 0 := by
  rw [defect_apply, ← core_ibp f g j]
  refine congrArg₂ (· + ·) (integral_congr_ae ?_) (integral_congr_ae ?_)
  · exact (c0_sE hW hpos g).mono fun p hp => congrArg (· * gC f j p) hp
  · exact (cG_sE hW hpos g j).mono fun p hp => congrArg (· * f.fn p) hp

/-- The defects vanish on `HW1 W`. -/
lemma defect_hw1 (f : SmoothCore) (j : Fin 3) (u : HW1 W hW) : defect hW hpos f j u.1 = 0 := by
  have key : (defect hW hpos f j).comp (HW1Submodule W hW).subtypeL = 0 :=
    hw1_clm_ext _ _ fun g => defect_sE hW hpos f g j
  exact congrArg (fun T => T u) key

include hW hpos in
/-- Elements of `HW W` are locally integrable for `dx dv`. -/
lemma locInt_HW (u : HW W) : LocallyIntegrable (u : Vec3 × Vec3 → ℝ) phM := by
  have : IsFiniteMeasureOnCompacts (phaseMeasureW W) := isFiniteMeasureOnCompacts_phaseMeasureW W hW
  have h1 : LocallyIntegrable (u : Vec3 × Vec3 → ℝ) (phaseMeasureW W) :=
    (Lp.memLp u).locallyIntegrable (by norm_num)
  rw [locallyIntegrable_iff] at h1 ⊢
  intro K hK
  have h2 := (integrable_indicator_iff hK.measurableSet).mpr (h1 K hK)
  rw [integrable_phW hW hpos] at h2
  have h3 : (fun p : Vec3 × Vec3 => W p.2 * K.indicator (u : Vec3 × Vec3 → ℝ) p) =
      K.indicator fun p => W p.2 * (u : Vec3 × Vec3 → ℝ) p := by
    funext p
    by_cases hp : p ∈ K <;> simp [hp]
  rw [h3, integrable_indicator_iff hK.measurableSet] at h2
  have hc : Continuous fun p : Vec3 × Vec3 => (W p.2)⁻¹ :=
    (hW.comp continuous_snd).inv₀ fun p => (hpos p.2).ne'
  refine (IntegrableOn.continuousOn_mul hc.continuousOn h2 hK).congr (ae_of_all _ fun p => ?_)
  exact inv_mul_cancel_left₀ (hpos p.2).ne' _

/-- A pair without defect is a weak pair. -/
lemma weak_of_defect {z : HW1Ambient W} (hz : ∀ f j, defect hW hpos f j z = 0)
    {h : Vec3 → Vec3 → ℝ} (hh : (comp0 W z : Vec3 × Vec3 → ℝ) =ᵐ[phM] Function.uncurry h) :
    IsWeakGradX h fun j x v => (compG W j z : Vec3 × Vec3 → ℝ) (x, v) where
  measurable j := measurable_rep (compG W j z)
  locallyIntegrable := (locInt_HW hW hpos (comp0 W z)).congr hh
  locallyIntegrable_grad j := locInt_HW hW hpos (compG W j z)
  integral_eq φ hφ j := by
    have h1 := hz ⟨Function.uncurry φ, hφ.1, hφ.2⟩ j
    rw [defect_apply] at h1
    refine Eq.trans (integral_congr_ae ?_) (eq_neg_of_add_eq_zero_left h1)
    exact hh.symm.mono fun p hp => congrArg (· * gradX φ j p.1 p.2) hp

/-- A weak pair has no defect. -/
lemma defect_of_weak {z : HW1Ambient W} {h : Vec3 → Vec3 → ℝ} {D : Fin 3 → Vec3 → Vec3 → ℝ}
    (hD : IsWeakGradX h D) (h0 : (comp0 W z : Vec3 × Vec3 → ℝ) =ᵐ[phM] Function.uncurry h)
    (hj : ∀ j, (compG W j z : Vec3 × Vec3 → ℝ) =ᵐ[phM] Function.uncurry (D j))
    (f : SmoothCore) (j : Fin 3) : defect hW hpos f j z = 0 := by
  rw [defect_apply, integral_congr_ae (h0.mono fun p hp => congrArg (· * gC f j p) hp),
    integral_congr_ae ((hj j).mono fun p hp => congrArg (· * f.fn p) hp), weak_core hD f j]
  exact neg_add_cancel _

/-! ### A weak pair orthogonal to `HW1 W` is zero -/

section orth
variable {z : HW1Ambient W} (hz : ∀ f j, defect hW hpos f j z = 0)

include hpos hz in
lemma inner_grad (f : SmoothCore) (hf : ContDiff ℝ 2 f.fn) (j : Fin 3) :
    inner ℝ (compG W j z) (cG hW j (sE W hW f)) =
      -inner ℝ (comp0 W z) (cG hW j (sE W hW (dj j f hf))) := by
  have h1 := weak_core_weight (weak_of_defect hW hpos hz
    (h := fun x v => (comp0 W z : Vec3 × Vec3 → ℝ) (x, v)) (ae_of_all _ fun _ => rfl)) (dj j f hf) j hW
  have e1 : inner ℝ (compG W j z) (cG hW j (sE W hW f)) = ∫ p : Vec3 × Vec3,
      (compG W j z : Vec3 × Vec3 → ℝ) p * (W p.2 * (dj j f hf).fn p) ∂phM := by
    rw [inner_HW hW hpos]
    refine integral_congr_ae ((cG_sE hW hpos f j).mono fun p hp => ?_)
    change W p.2 * (_ * _) = _
    rw [hp]
    exact mul_left_comm _ _ _
  have e2 : inner ℝ (comp0 W z) (cG hW j (sE W hW (dj j f hf))) = ∫ p : Vec3 × Vec3,
      (comp0 W z : Vec3 × Vec3 → ℝ) p * (W p.2 * gC (dj j f hf) j p) ∂phM := by
    rw [inner_HW hW hpos]
    refine integral_congr_ae ((cG_sE hW hpos (dj j f hf) j).mono fun p hp => ?_)
    change W p.2 * (_ * _) = _
    rw [hp]
    exact mul_left_comm _ _ _
  rw [e1, e2]
  exact (neg_eq_iff_eq_neg.mpr h1).symm

include hpos hz in
lemma inner_eL_of_defect (f : SmoothCore) (hf : ContDiff ℝ 2 f.fn) :
    inner ℝ (comp0 W z) (eL hW f hf) = inner ℝ z (sE W hW f).1 := by
  rw [amb_inner]
  unfold eL
  rw [inner_sub_right, inner_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j _ => (inner_grad hW hpos hz f hf j).symm)

include hpos hz in
lemma eq_zero_of_orth (ho : ∀ f, inner ℝ z (sE W hW f).1 = 0) : z = 0 := by
  have h1 : innerSL ℝ (comp0 W z) = 0 := fn_zero_of_eL hW hpos _ fun f hf =>
    (inner_eL_of_defect hW hpos hz f hf).trans (ho f)
  have h0 : comp0 W z = 0 := by
    have h2 : inner ℝ (comp0 W z) (comp0 W z) = 0 := congrArg (fun T => T (comp0 W z)) h1
    exact inner_self_eq_zero.mp h2
  have hw := weak_of_defect hW hpos hz (h := fun x v => (comp0 W z : Vec3 × Vec3 → ℝ) (x, v))
    (ae_of_all _ fun _ => rfl)
  have hw0 := weak_of_defect hW hpos (z := 0) (fun f j => (defect hW hpos f j).map_zero)
    (h := fun x v => (comp0 W (0 : HW1Ambient W) : Vec3 × Vec3 → ℝ) (x, v)) (ae_of_all _ fun _ => rfl)
  have h00 : comp0 W z = comp0 W 0 := h0.trans (comp0 W).map_zero.symm
  refine amb_ext h00 fun j => HW_ext (weak_unique ?_ hw hw0 j)
  rw [h00]

end orth

/-- A weak pair lies in `HW1 W`. -/
lemma mem_hw1_of_defect {z : HW1Ambient W} (hz : ∀ f j, defect hW hpos f j z = 0) :
    z ∈ HW1Submodule W hW := by
  have := completeSpace_HW1 W hW
  obtain ⟨y, hy, w, hw, e⟩ := (HW1Submodule W hW).exists_add_mem_mem_orthogonal z
  have hw0 : w = 0 := by
    refine eq_zero_of_orth hW hpos (fun f j => ?_) fun f => ?_
    · have h1 := hz f j
      rw [e, (defect hW hpos f j).map_add, defect_hw1 hW hpos f j ⟨y, hy⟩, zero_add] at h1
      exact h1
    · exact Submodule.inner_left_of_mem_orthogonal (sE W hW f).2 hw
  rw [e, hw0, add_zero]
  exact hy

end defect

end HardSphereFluctuations.Lemma62.FunctionSolutions.WeakGradientAux
