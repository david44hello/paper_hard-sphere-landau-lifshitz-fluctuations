-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.Cutoff
import HardSphereFluctuations.Lemma62.H2_Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# A cutoff exists
-/

namespace HardSphereFluctuations.Proofs.Cutoff

open scoped ContDiff

/-- The function `σ((4 - |x|²) / 3)` with a smooth step `σ` from `0` on `(-∞, 0]` to `1` on `[1, ∞)`. -/
theorem exists_profile : ∃ ρ : Vec3 → ℝ, IsCutoffProfile ρ := by
  have hsq : ∀ x : Vec3, norm3 x ^ 2 = normSq3 x := Lemma62.H2.norm3_sq_eq
  have h0 : ∀ x : Vec3, 0 ≤ norm3 x := Lemma62.H2.norm3_nn
  refine ⟨fun x => Real.smoothTransition ((4 - normSq3 x) / 3), ?_, fun x => Real.smoothTransition.nonneg _,
    fun x => Real.smoothTransition.le_one _, fun x hx => Real.smoothTransition.one_of_one_le ?_,
    fun x hx => Real.smoothTransition.zero_of_nonpos ?_⟩
  · refine Real.smoothTransition.contDiff.comp ?_
    unfold normSq3 dot3
    fun_prop
  · nlinarith [hsq x, h0 x]
  · nlinarith [hsq x, h0 x]

end HardSphereFluctuations.Proofs.Cutoff
