-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.EnergySolution
public import HardSphereFluctuations.Lemma62.AdjointOperators_Final
public import HardSphereFluctuations.Lemma62.WeakGradient.Duality

@[expose] public section

/-!
# The weighted Sobolev spaces contain every function with a weak gradient

`HW1 W` is the closure of the graph `f ↦ (f, ∇ₓ f)` over the `C¹` functions of compact support. For a
positive continuous weight in `v` it consists of all functions with `f, ∇ₓ f ∈ L²(W dx dv)`, where `∇ₓ f`
is the weak gradient.
-/

namespace HardSphereFluctuations.Lemma62.FunctionSolutions

open scoped BigOperators ENNReal
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Spaces
open HardSphereFluctuations.Lemma62.Operators

variable {W : Vec3 → ℝ} (hW : Continuous W) (hpos : ∀ v, 0 < W v)

include hW hpos in
/-- The squared norm in `[0, ∞]` of a function in the class `u`. -/
theorem weightedSqNorm_eq (u : HW W) {h : Vec3 → Vec3 → ℝ}
    (hu : (u : Vec3 × Vec3 → ℝ) =ᵐ[phM] Function.uncurry h) :
    weightedSqNorm W h = ENNReal.ofReal (‖u‖ ^ 2) := by
  rw [norm_sq_HW hW hpos, ofReal_integral_eq_lintegral_ofReal (integrable_sq_rep hW hpos u)
    (ae_of_all _ fun p => mul_nonneg (hpos _).le (sq_nonneg _))]
  refine lintegral_congr_ae (hu.mono fun p hp => ?_)
  exact congrArg (fun z => ENNReal.ofReal (W p.2 * z ^ 2)) hp.symm

include hW hpos in
/-- A measurable function of finite weighted norm has a class in `HW W`. -/
theorem exists_hw_of_finite {h : Vec3 → Vec3 → ℝ} (hm : Measurable (Function.uncurry h))
    (hfin : weightedSqNorm W h < ⊤) :
    ∃ u : HW W, (u : Vec3 × Vec3 → ℝ) =ᵐ[phM] Function.uncurry h := by
  have hmem : MemLp (Function.uncurry h) 2 (phaseMeasureW W) := by
    refine (memLp_phW hW hpos hm).mpr ⟨?_, ?_⟩
    · exact ((measurable_weight hW).mul (hm.pow_const 2)).aestronglyMeasurable
    · rw [hasFiniteIntegral_iff_ofReal
        (ae_of_all _ fun p => mul_nonneg (hpos _).le (sq_nonneg _))]
      exact hfin
  exact ⟨hmem.toLp _, ae_of_phW hW hpos hmem.coeFn_toLp⟩

include hpos in
/-- Density of the `C¹` functions of compact support for the graph norm: a function with a weak
gradient of finite norm lies in `HW1 W`. -/
theorem exists_hw1_of_isWeakGradX {h : Vec3 → Vec3 → ℝ} {D : Fin 3 → Vec3 → Vec3 → ℝ}
    (hm : Measurable (Function.uncurry h)) (hD : IsWeakGradX h D) (hfin : weightedSqNorm W h < ⊤)
    (hfinD : ∀ j, weightedSqNorm W (D j) < ⊤) :
    ∃ u : HW1 W hW, (c0 hW u : Vec3 × Vec3 → ℝ) =ᵐ[phM] Function.uncurry h ∧
      ∀ j, (cG hW j u : Vec3 × Vec3 → ℝ) =ᵐ[phM] Function.uncurry (D j) := by
  obtain ⟨u, hu⟩ := exists_hw_of_finite hW hpos hm hfin
  choose w hw using fun j => exists_hw_of_finite hW hpos (hD.measurable j) (hfinD j)
  exact ⟨⟨WithLp.toLp 2 (u, WithLp.toLp 2 w), WeakGradientAux.mem_hw1_of_defect hW hpos
    (WeakGradientAux.defect_of_weak hW hpos hD hu hw)⟩, hu, hw⟩

include hpos in
/-- The gradient components of an element of `HW1 W` are the weak gradient of its function. -/
theorem isWeakGradX_of_hw1 (u : HW1 W hW) {h : Vec3 → Vec3 → ℝ}
    (hu : (c0 hW u : Vec3 × Vec3 → ℝ) =ᵐ[phM] Function.uncurry h) :
    IsWeakGradX h fun j x v => (cG hW j u : Vec3 × Vec3 → ℝ) (x, v) :=
  WeakGradientAux.weak_of_defect hW hpos
    (fun f j => WeakGradientAux.defect_hw1 hW hpos f j u) hu

/-- The weak gradient is unique up to null sets. -/
theorem isWeakGradX_unique {h h' : Vec3 → Vec3 → ℝ} {D D' : Fin 3 → Vec3 → Vec3 → ℝ}
    (hh : Function.uncurry h =ᵐ[phM] Function.uncurry h') (hD : IsWeakGradX h D)
    (hD' : IsWeakGradX h' D') (j : Fin 3) :
    Function.uncurry (D j) =ᵐ[phM] Function.uncurry (D' j) :=
  WeakGradientAux.weak_unique hh hD hD' j

include hpos in
/-- An element of `HW1 W` is determined by its function. -/
theorem hw1_ext_c0 {u u' : HW1 W hW}
    (h : (c0 hW u : Vec3 × Vec3 → ℝ) =ᵐ[phM] (c0 hW u' : Vec3 × Vec3 → ℝ)) : u = u' := by
  have h1 := isWeakGradX_of_hw1 hW hpos u (h := fun x v => (c0 hW u : Vec3 × Vec3 → ℝ) (x, v))
    (ae_of_all _ fun _ => rfl)
  have h2 := isWeakGradX_of_hw1 hW hpos u' (h := fun x v => (c0 hW u' : Vec3 × Vec3 → ℝ) (x, v))
    (ae_of_all _ fun _ => rfl)
  exact Subtype.ext (amb_ext (HW_ext h) fun j => HW_ext (isWeakGradX_unique
    (h := fun x v => (c0 hW u : Vec3 × Vec3 → ℝ) (x, v))
    (h' := fun x v => (c0 hW u' : Vec3 × Vec3 → ℝ) (x, v)) h h1 h2 j))

include hpos in
/-- The squared Sobolev norm in `[0, ∞]` of a function in the class `u`. -/
theorem weightedH1SqNorm_eq (u : HW1 W hW) {h : Vec3 → Vec3 → ℝ}
    (hu : (c0 hW u : Vec3 × Vec3 → ℝ) =ᵐ[phM] Function.uncurry h) :
    weightedH1SqNorm W h = ENNReal.ofReal (‖u‖ ^ 2) := by
  have hG := isWeakGradX_of_hw1 hW hpos u hu
  have hval : ∀ D, IsWeakGradX h D →
      weightedSqNorm W h + ∑ j : Fin 3, weightedSqNorm W (D j) = ENNReal.ofReal (‖u‖ ^ 2) := by
    intro D hD
    rw [hw1_norm_sq, ENNReal.ofReal_add (sq_nonneg _) (Finset.sum_nonneg fun j _ => sq_nonneg _),
      ENNReal.ofReal_sum_of_nonneg fun j _ => sq_nonneg _, weightedSqNorm_eq hW hpos (c0 hW u) hu]
    refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
    exact weightedSqNorm_eq hW hpos (cG hW j u)
      (isWeakGradX_unique (Filter.EventuallyEq.refl _ _) hG hD j)
  refine le_antisymm ((iInf₂_le _ hG).trans_eq (hval _ hG)) ?_
  exact le_iInf₂ fun D hD => (hval D hD).ge

include hpos in
/-- A measurable function of finite Sobolev norm has a class in `HW1 W`. -/
theorem exists_hw1_of_finite {h : Vec3 → Vec3 → ℝ} (hm : Measurable (Function.uncurry h))
    (hfin : weightedH1SqNorm W h < ⊤) :
    ∃ u : HW1 W hW, (c0 hW u : Vec3 × Vec3 → ℝ) =ᵐ[phM] Function.uncurry h := by
  obtain ⟨D, hD⟩ := iInf_lt_iff.mp hfin
  obtain ⟨hD, hlt⟩ := iInf_lt_iff.mp hD
  have h0 := (le_add_of_nonneg_right zero_le).trans_lt hlt
  have hj : ∀ j, weightedSqNorm W (D j) < ⊤ := fun j =>
    ((Finset.single_le_sum (f := fun j => weightedSqNorm W (D j)) (fun _ _ => zero_le)
      (Finset.mem_univ j)).trans (le_add_of_nonneg_left zero_le)).trans_lt hlt
  obtain ⟨u, hu, -⟩ := exists_hw1_of_isWeakGradX hW hpos hm hD h0 hj
  exact ⟨u, hu⟩

/-! ### Invariance under a change on a null set -/

theorem weightedSqNorm_congr {h h' : Vec3 → Vec3 → ℝ}
    (hh : Function.uncurry h =ᵐ[phM] Function.uncurry h') :
    weightedSqNorm W h = weightedSqNorm W h' := by
  refine lintegral_congr_ae (hh.mono fun p hp => ?_)
  exact congrArg (fun z => ENNReal.ofReal (W p.2 * z ^ 2)) hp

theorem isWeakGradX_congr {h h' : Vec3 → Vec3 → ℝ} {D : Fin 3 → Vec3 → Vec3 → ℝ}
    (hh : Function.uncurry h =ᵐ[phM] Function.uncurry h') (hD : IsWeakGradX h D) :
    IsWeakGradX h' D where
  measurable := hD.measurable
  locallyIntegrable := hD.locallyIntegrable.congr hh
  locallyIntegrable_grad := hD.locallyIntegrable_grad
  integral_eq φ hφ j := by
    rw [← hD.integral_eq φ hφ j]
    exact (integral_congr_ae (hh.mono fun p hp => congrArg (· * gradX φ j p.1 p.2) hp)).symm

theorem weightedH1SqNorm_congr {h h' : Vec3 → Vec3 → ℝ}
    (hh : Function.uncurry h =ᵐ[phM] Function.uncurry h') :
    weightedH1SqNorm W h = weightedH1SqNorm W h' := by
  unfold weightedH1SqNorm
  refine iInf_congr fun D => ?_
  rw [weightedSqNorm_congr hh]
  exact iInf_congr_Prop ⟨isWeakGradX_congr hh, isWeakGradX_congr hh.symm⟩ fun _ => rfl

/-- The projection depends only on the class of the function. -/
theorem projOrthXV_congr {h h' : Vec3 → Vec3 → ℝ}
    (hh : Function.uncurry h =ᵐ[phM] Function.uncurry h') :
    Function.uncurry (projOrthXV h) =ᵐ[phM] Function.uncurry (projOrthXV h') := by
  have h1 : ∀ᵐ x ∂(volume : Measure Vec3), ∀ᵐ v ∂(volume : Measure Vec3), h x v = h' x v :=
    Measure.ae_ae_of_ae_prod hh
  have h2 : ∀ᵐ p ∂phM, ∀ᵐ v ∂(volume : Measure Vec3), h p.1 v = h' p.1 v :=
    Measure.quasiMeasurePreserving_fst.ae h1
  filter_upwards [hh, h2] with p hp hx
  change h p.1 p.2 - projInvariants (h p.1) p.2 = h' p.1 p.2 - projInvariants (h' p.1) p.2
  have hi : ∀ a : Vec3 → ℝ, (∫ u, h p.1 u * a u) = ∫ u, h' p.1 u * a u := fun a =>
    integral_congr_ae (hx.mono fun u hu => congrArg (· * a u) hu)
  have hp' : h p.1 p.2 = h' p.1 p.2 := hp
  have h3 : ∀ a b : Vec3 → ℝ, (∫ u, h p.1 u * a u * b u) = ∫ u, h' p.1 u * a u * b u := fun a b =>
    integral_congr_ae (hx.mono fun u hu => congrArg (· * a u * b u) hu)
  unfold projInvariants
  rw [hp', hi unitMaxwellian, h3 invBasisE unitMaxwellian,
    Finset.sum_congr rfl fun i _ => congrArg (· * p.2 i) (h3 (fun u => u i) unitMaxwellian)]

theorem adjointEnergy_congr {δ : ℝ} {h h' : Vec3 → Vec3 → ℝ}
    (hh : Function.uncurry h =ᵐ[phM] Function.uncurry h') :
    adjointEnergy δ h = adjointEnergy δ h' := by
  unfold adjointEnergy
  rw [weightedH1SqNorm_congr hh, weightedSqNorm_congr (projOrthXV_congr hh)]

theorem weightedSqNorm_zero (W : Vec3 → ℝ) : weightedSqNorm W 0 = 0 := by
  simp [weightedSqNorm]

theorem weightedH1SqNorm_zero (W : Vec3 → ℝ) : weightedH1SqNorm W 0 = 0 := by
  have hD : IsWeakGradX 0 fun _ _ _ => 0 :=
    ⟨fun _ => measurable_const, locallyIntegrable_const 0, fun _ => locallyIntegrable_const 0,
      fun φ _ j => by simp⟩
  refine le_antisymm ((iInf₂_le _ hD).trans_eq ?_) zero_le
  have h0 : weightedSqNorm W (fun _ _ => 0) = 0 := weightedSqNorm_zero W
  simp [weightedSqNorm_zero, h0]

theorem projXV_zero : projOrthXV 0 = 0 ∧ projInvariantsXV 0 = 0 := by
  constructor <;> funext x v <;> simp [projOrthXV, projInvariantsXV, projOrth, projInvariants]

/-- The zero function has energy zero. -/
theorem adjointEnergy_zero (δ : ℝ) : adjointEnergy δ 0 = 0 := by
  unfold adjointEnergy
  rw [weightedH1SqNorm_zero, projXV_zero.1, weightedSqNorm_zero, mul_zero, add_zero]

/-- The zero source has cost zero. -/
theorem adjointSourceCost_zero (κ t : ℝ) : adjointSourceCost κ t 0 = 0 := by
  have h1 : ∀ s : ℝ, projInvariantsXV ((0 : ℝ → Vec3 → Vec3 → ℝ) s) = 0 := fun _ => projXV_zero.2
  have h2 : ∀ s : ℝ, projOrthXV ((0 : ℝ → Vec3 → Vec3 → ℝ) s) = 0 := fun _ => projXV_zero.1
  unfold adjointSourceCost
  simp only [h1, h2, weightedH1SqNorm_zero, weightedSqNorm_zero, lintegral_zero, add_zero, mul_zero]

end HardSphereFluctuations.Lemma62.FunctionSolutions
