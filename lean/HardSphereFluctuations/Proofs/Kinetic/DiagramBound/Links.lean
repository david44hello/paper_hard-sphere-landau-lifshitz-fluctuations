-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.DiagramBound.Components

@[expose] public section

/-!
# The integral over the initial links
-/

namespace HardSphereFluctuations.Proofs.Kinetic

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

variable {ι : Type*} [DecidableEq ι]

omit [DecidableEq ι] in
theorem measurable_linkProd {ls : List (WLink ι)} (hls : ∀ e ∈ ls, Measurable e.2.2) : Measurable (linkProd ls) := by
  unfold linkProd
  induction ls with
  | nil => exact measurable_const
  | cons e ls ih =>
    simp only [List.map_cons, List.prod_cons]
    refine Measurable.mul ((hls e List.mem_cons_self).comp ?_) (ih fun e' he' => hls e' (List.mem_cons_of_mem _ he'))
    fun_prop

variable [Fintype ι]

/-- Each link removes one free component. -/
theorem card_freeComps_linkComp (l₀ : ι) {ls : List (ι × ι)} {comp : ι → ι} (h : IsLinkForest l₀ ls comp) :
    (freeComps l₀ (linkComp l₀ ls comp)).card + ls.length = (freeComps l₀ comp).card := by
  induction ls generalizing comp with
  | nil => rfl
  | cons e ls ih =>
    rw [linkComp, List.length_cons, ← add_assoc, ih h.2, card_freeComps_mergeComp l₀ h.1]

/-- **The integral over the links.** Each link costs the integral of its weight. `B` bounds the integral over the remaining
components for all flights with the same velocities. -/
theorem compIntegral_links_le (l₀ : ι) {ls : List (WLink ι)} {comp : ι → ι}
    (hforest : IsLinkForest l₀ (ls.map fun e => (e.1, e.2.1)) comp) (hls : ∀ e ∈ ls, Measurable e.2.2) {J : ℝ≥0∞}
    (hJ : ∀ e ∈ ls, ∫⁻ y, e.2.2 y ≤ J) {Φ : (ι → Phase) → ℝ≥0∞} (hΦ : Measurable Φ) (v : ι → Vec3) {B : ℝ≥0∞}
    (hB : ∀ F' : ι → Phase, (∀ l, (F' l).2 = v l) → ∀ X₀,
      compIntegral l₀ (linkComp l₀ (ls.map fun e => (e.1, e.2.1)) comp) Φ F' X₀ ≤ B)
    (F : ι → Phase) (hF : ∀ l, (F l).2 = v l) (X₀ : ι → Vec3) :
    compIntegral l₀ comp (fun F' => linkProd ls F' * Φ F') F X₀ ≤ J ^ ls.length * B := by
  induction ls generalizing comp F with
  | nil =>
    simp only [linkProd, List.map_nil, List.prod_nil, one_mul, List.length_nil, pow_zero]
    exact hB F hF X₀
  | cons e ls ih =>
    obtain ⟨hne, hforest⟩ := hforest
    have hls' : ∀ e ∈ ls, Measurable e.2.2 := fun e' he' => hls e' (List.mem_cons_of_mem _ he')
    have he : Measurable e.2.2 := hls e List.mem_cons_self
    set comp' := mergeComp l₀ comp e.1 e.2.1 with hcomp'
    set k := removedComp l₀ comp e.1 e.2.1 with hk
    have hmeas : Measurable fun F' : ι → Phase => linkProd ls F' * Φ F' := (measurable_linkProd hls').mul hΦ
    have hmeas' : Measurable fun F' : ι → Phase => linkProd (e :: ls) F' * Φ F' := (measurable_linkProd hls).mul hΦ
    rw [compIntegral_mergeComp l₀ hne hmeas']
    have hstep : ∀ y : Vec3, compIntegral l₀ comp' (fun F' => linkProd (e :: ls) F' * Φ F') (shiftComp comp k y F) X₀ ≤
        e.2.2 ((shiftComp comp k y F e.1).1 - (shiftComp comp k y F e.2.1).1) * (J ^ ls.length * B) := by
      intro y
      calc compIntegral l₀ comp' (fun F' => linkProd (e :: ls) F' * Φ F') (shiftComp comp k y F) X₀
          ≤ compIntegral l₀ comp' (fun F' => e.2.2 ((shiftComp comp k y F e.1).1 - (shiftComp comp k y F e.2.1).1) *
              (linkProd ls F' * Φ F')) (shiftComp comp k y F) X₀ := by
            refine compIntegral_mono l₀ comp' _ (fun X => le_of_eq ?_) X₀
            have : comp' e.1 = comp' e.2.1 := mergeComp_eq l₀ comp e.1 e.2.1
            simp only [linkProd, List.map_cons, List.prod_cons, translateBy, this, add_sub_add_right_eq_sub, mul_assoc]
        _ = _ := compIntegral_const_mul l₀ comp' _ hmeas _ _
        _ ≤ _ := by
            gcongr
            refine ih hforest hls' (fun e' he' => hJ e' (List.mem_cons_of_mem _ he')) hB _ fun l => ?_
            simp only [shiftComp]
            split_ifs <;> exact hF l
    refine (lintegral_mono hstep).trans ?_
    have hd : ∫⁻ y : Vec3, e.2.2 ((shiftComp comp k y F e.1).1 - (shiftComp comp k y F e.2.1).1) = ∫⁻ y, e.2.2 y := by
      rcases removedComp_eq_or l₀ comp e.1 e.2.1 with h | h
      · have h1 : comp e.1 = k := h.symm
        have h2 : comp e.2.1 ≠ k := fun h' => hne (h1.trans h'.symm)
        simp only [shiftComp, h1, h2, ite_true, ite_false]
        rw [← lintegral_add_left_eq_self e.2.2 ((F e.1).1 - (F e.2.1).1)]
        refine lintegral_congr fun y => congrArg e.2.2 ?_
        abel
      · have h1 : comp e.2.1 = k := h.symm
        have h2 : comp e.1 ≠ k := fun h' => hne (h'.trans h1.symm)
        simp only [shiftComp, h1, h2, ite_true, ite_false]
        rw [← lintegral_sub_left_eq_self e.2.2 ((F e.1).1 - (F e.2.1).1)]
        refine lintegral_congr fun y => congrArg e.2.2 ?_
        abel
    have hm : Measurable fun y : Vec3 => e.2.2 ((shiftComp comp k y F e.1).1 - (shiftComp comp k y F e.2.1).1) := by
      refine he.comp ?_
      simp only [shiftComp]
      split_ifs <;> fun_prop
    rw [lintegral_mul_const _ hm, hd, List.length_cons, pow_succ', mul_assoc]
    gcongr
    exact hJ e List.mem_cons_self

end HardSphereFluctuations.Proofs.Kinetic
