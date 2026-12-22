-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Background.SobolevAlgebra
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp

@[expose] public section

/-!
# The strong solution of (4.2) as curves in `H^s(ℝ³)`
-/

namespace HardSphereFluctuations.Proofs.Background

open scoped BigOperators
open MeasureTheory Set

namespace FluidFieldsAux

/-- The linear form on `ℝ³` with the coefficients `c`. -/
noncomputable def gradForm (c : Fin 3 → ℝ) : Vec3 →L[ℝ] ℝ :=
  ∑ i : Fin 3, c i • (ContinuousLinearMap.proj i : Vec3 →L[ℝ] ℝ)

lemma gradForm_single (c : Fin 3 → ℝ) (j : Fin 3) : gradForm c (Pi.single j 1) = c j := by
  simp [gradForm, sum_apply, Pi.single_apply]

lemma gradScalar3D_eq {f : Vec3 → ℝ} {c : Fin 3 → ℝ} {x : Vec3} (h : HasFDerivAt f (gradForm c) x)
    (j : Fin 3) : gradScalar3D f x j = c j := by
  rw [gradScalar3D, h.fderiv, gradForm_single]

/-- Second partial derivatives commute, for a function with differentiable partial derivatives. -/
lemma partial_symm {f : Vec3 → ℝ} {g : Fin 3 → Vec3 → ℝ} {h : Fin 3 → Fin 3 → ℝ} {x : Vec3}
    (hf : ∀ y, HasFDerivAt f (gradForm fun i => g i y) y)
    (hg : ∀ j, HasFDerivAt (g j) (gradForm (h j)) x) (j k : Fin 3) : h j k = h k j := by
  have h2 : HasFDerivAt (fun y => gradForm fun i => g i y)
      (∑ i : Fin 3, (gradForm (h i)).smulRight (ContinuousLinearMap.proj i : Vec3 →L[ℝ] ℝ)) x := by
    exact HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      (hg i).smul_const (ContinuousLinearMap.proj i : Vec3 →L[ℝ] ℝ)
  have key := second_derivative_symmetric hf h2 (Pi.single k 1) (Pi.single j 1)
  simpa [sum_apply, gradForm_single, Pi.single_apply] using key

section Curves

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup K]
  [InnerProductSpace ℝ K]

/-- A bounded linear map with a gradient turns a `C¹` curve into a space-time `C¹` curve. -/
lemma isSpaceTimeC1_of_clm {A : SpaceAlgebra H} {T : ℝ} {V Vt : ℝ → K} (ι : K →L[ℝ] H)
    (dx : Fin 3 → K →L[ℝ] H) (hι : ∀ f, HasShiftGradient A (ι f) (fun i => dx i f))
    (hV : ∀ t ∈ Icc 0 T, HasDerivWithinAt V (Vt t) (Icc 0 T) t) (hVt : ContinuousOn Vt (Icc 0 T)) :
    IsSpaceTimeC1 A T (fun t => ι (V t)) (fun t => ι (Vt t)) (fun t i => dx i (V t)) where
  continuousOn_deriv := ι.continuous.comp_continuousOn hVt
  continuousOn_grad := continuousOn_pi.mpr fun i =>
    (dx i).continuous.comp_continuousOn fun t ht => (hV t ht).continuousWithinAt
  hasDeriv t ht := ι.hasFDerivAt.comp_hasDerivWithinAt t (hV t ht)
  hasGrad t _ := hι (V t)

/-- A `C¹` curve on `[0, T]` has a continuous derivative. -/
lemma exists_deriv_curve {T : ℝ} (hT : 0 < T) {V : ℝ → K} (hV : ContDiffOn ℝ 1 V (Icc 0 T)) :
    ∃ Vt : ℝ → K, (∀ t ∈ Icc 0 T, HasDerivWithinAt V (Vt t) (Icc 0 T) t) ∧ ContinuousOn Vt (Icc 0 T) :=
  ⟨derivWithin V (Icc 0 T), fun t ht => (hV.differentiableOn one_ne_zero t ht).hasDerivWithinAt,
    hV.continuousOn_derivWithin (uniqueDiffOn_Icc hT) le_rfl⟩

end Curves

end FluidFieldsAux

open FluidFieldsAux in
/-- A field that is a `C¹` curve in every `H^n` gives, in `H^s`, a space-time `C¹` curve whose gradient
components are again space-time `C¹` curves. -/
theorem sobolevCurve_fields {s : ℕ} (hs : 2 ≤ s) {A : SpaceAlgebra (Hs s)} (hA : IsPointwiseAlgebra A)
    {T : ℝ} (hT : 0 < T) {f : ℝ → Vec3 → ℝ} (hf : IsSobolevCurve T f) :
    ∃ (U Ut : ℝ → Hs s) (Ux : ℝ → Fin 3 → Hs s) (Uxt : Fin 3 → ℝ → Hs s)
      (Uxx : Fin 3 → ℝ → Fin 3 → Hs s),
      IsSpaceTimeC1 A T U Ut Ux ∧ (∀ j, IsSpaceTimeC1 A T (fun t => Ux t j) (Uxt j) (Uxx j)) ∧
      (∀ t ∈ Icc 0 T, ∀ j k, Uxx j t k = Uxx k t j) ∧
      ∀ t ∈ Icc 0 T, ∀ x : Vec3, (U t).eval x = f t x ∧
        HasDerivWithinAt (fun r => f r x) ((Ut t).eval x) (Icc 0 T) t ∧
        (∀ j, (Ux t j).eval x = gradScalar3D (f t) x j) ∧
        ∑ j : Fin 3, (Uxx j t j).eval x = laplacian3D (f t) x := by
  obtain ⟨_, E, _, hE, _⟩ := exists_evalCLM hs
  obtain ⟨ι₀, dx₀, hι₀, hdx₀, hgrad⟩ := exists_derivCLM hs
  obtain ⟨ι₁, dx₁, hι₁, hdx₁, _⟩ := exists_derivCLM (n := s + 1) (by omega)
  obtain ⟨V, hV, hVf⟩ := hf (s + 1 + 1)
  obtain ⟨Vt, hVt, hVtc⟩ := exists_deriv_curve hT hV
  have hd0 (g : Hs (s + 1 + 1)) (x : Vec3) :
      HasFDerivAt g.eval (gradForm fun i => (dx₁ i g).eval x) x := hdx₁ g x
  have hd1 (g : Hs (s + 1)) (x : Vec3) :
      HasFDerivAt g.eval (gradForm fun i => (dx₀ i g).eval x) x := hdx₀ g x
  -- the two ways to take one derivative agree
  have hswap (j : Fin 3) (g : Hs (s + 1 + 1)) : dx₀ j (ι₁ g) = ι₀ (dx₁ j g) := by
    refine eval_injective hs fun x => ?_
    have h1 := hd1 (ι₁ g) x
    rw [show (ι₁ g).eval = g.eval from funext (hι₁ g)] at h1
    rw [hι₀, ← gradScalar3D_eq h1 j, gradScalar3D_eq (hd0 g x) j]
  have hc1 := isSpaceTimeC1_of_clm (A := A) ι₀ dx₀ (hgrad A hA)
    (fun t ht => ι₁.hasFDerivAt.comp_hasDerivWithinAt t (hVt t ht)) (ι₁.continuous.comp_continuousOn hVtc)
  have hc2 (j : Fin 3) := isSpaceTimeC1_of_clm (A := A) ι₀ dx₀ (hgrad A hA)
    (fun t ht => (dx₁ j).hasFDerivAt.comp_hasDerivWithinAt t (hVt t ht))
    ((dx₁ j).continuous.comp_continuousOn hVtc)
  refine ⟨fun t => ι₀ (ι₁ (V t)), fun t => ι₀ (ι₁ (Vt t)), fun t j => dx₀ j (ι₁ (V t)),
    fun j t => ι₀ (dx₁ j (Vt t)), fun j t k => dx₀ k (dx₁ j (V t)), hc1,
    fun j => (hc2 j).congr fun t _ => hswap j (V t), fun t _ j k => ?_, fun t ht x => ?_⟩
  · exact eval_injective hs fun x => partial_symm (g := fun i => (dx₁ i (V t)).eval)
      (h := fun j k => (dx₀ k (dx₁ j (V t))).eval x) (hd0 (V t)) (fun j => hd1 (dx₁ j (V t)) x) j k
  · have hval (r : ℝ) (hr : r ∈ Icc 0 T) : (ι₀ (ι₁ (V r))).eval x = f r x := by
      rw [hι₀, hι₁, hVf r hr]
    have hfun : f t = (V t).eval := funext fun y => (hVf t ht y).symm
    have hgradf (y : Vec3) (j : Fin 3) : gradScalar3D (f t) y j = (dx₁ j (V t)).eval y := by
      rw [hfun]; exact gradScalar3D_eq (hd0 (V t) y) j
    refine ⟨hval t ht, ?_, fun j => ?_, ?_⟩
    · have h := (E x).hasFDerivAt.comp_hasDerivWithinAt t (hc1.hasDeriv t ht)
      rw [hE] at h
      exact h.congr (fun r hr => ((hE _ _).trans (hval r hr)).symm) ((hE _ _).trans (hval t ht)).symm
    · exact (congrArg (fun g => g.eval x) (hswap j (V t))).trans ((hι₀ _ x).trans (hgradf x j).symm)
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [funext fun z => hgradf z j]
      exact (gradScalar3D_eq (hd1 (dx₁ j (V t)) x) j).symm

/-- The strong solution as curves in `H^s(ℝ³)` that satisfy (4.2) in `H^s`. -/
theorem exists_fluidCurves {s : ℕ} (hs : 2 ≤ s) {A : SpaceAlgebra (Hs s)} (hA : IsPointwiseAlgebra A)
    {ν D T : ℝ} (hT : 0 < T) {u : ℝ → Vec3 → Vec3} {θ p : ℝ → Vec3 → ℝ}
    (h : IsStrongFluidSolution ν D T u θ p) :
    ∃ Φ : FluidCurves A ν D T, ∀ t ∈ Icc 0 T, ∀ x : Vec3,
      (∀ i : Fin 3, (Φ.U i t).eval x = u t x i) ∧ (Φ.Θ t).eval x = θ t x := by
  obtain ⟨_, E, _, hE, _⟩ := exists_evalCLM hs
  choose U Ut Ux Uxt Uxx h1 h2 h3 h4 using fun i => sobolevCurve_fields hs hA hT (h.sobolev_velocity i)
  obtain ⟨Θ, Θt, Θx, Θxt, Θxx, k1, k2, _, k4⟩ := sobolevCurve_fields hs hA hT h.sobolev_temperature
  obtain ⟨P, Pt, Px, _, _, q1, _, _, q4⟩ := sobolevCurve_fields hs hA hT h.sobolev_pressure
  refine ⟨{ U := U, Ut := Ut, Ux := Ux, Uxt := Uxt, Uxx := Uxx, Θ := Θ, Θt := Θt, Θx := Θx, Θxt := Θxt,
            Θxx := Θxx, P := P, Pt := Pt, Px := Px, c1_U := h1, c1_Ux := h2, c1_Θ := k1, c1_Θx := k2,
            c1_P := q1, hess_symm := fun t ht i j k => h3 i t ht j k
            div_free := fun t ht => eval_injective hs fun x => ?_
            momentum := fun t ht i => eval_injective hs fun x => ?_
            heat := fun t ht => eval_injective hs fun x => ?_ },
    fun t ht x => ⟨fun i => (h4 i t ht x).1, (k4 t ht x).1⟩⟩
  · rw [← hE, ← hE, map_sum, map_zero]
    simp only [hE]
    rw [← h.divergence_free t ht x]
    exact Finset.sum_congr rfl fun i _ => (h4 i t ht x).2.2.1 i
  · have hd := (uniqueDiffOn_Icc hT t ht).eq_deriv _ (h4 i t ht x).2.1 (h.momentum t ht x i)
    have hsum : ∑ j : Fin 3, (A.mul (U j t) (Ux i t j)).eval x =
        dot3 (u t x) (gradScalar3D (fun y => u t y i) x) :=
      Finset.sum_congr rfl fun j _ => by rw [hA.1, (h4 j t ht x).1, (h4 i t ht x).2.2.1 j]
    rw [← hE, ← hE, map_add, map_add, map_sum, map_smul, map_sum]
    simp only [hE]
    rw [hsum, (h4 i t ht x).2.2.2, (q4 t ht x).2.2.1 i, hd, smul_eq_mul]
    ring
  · have hd := (uniqueDiffOn_Icc hT t ht).eq_deriv _ (k4 t ht x).2.1 (h.heat t ht x)
    have hsum : ∑ j : Fin 3, (A.mul (U j t) (Θx t j)).eval x = dot3 (u t x) (gradScalar3D (θ t) x) :=
      Finset.sum_congr rfl fun j _ => by rw [hA.1, (h4 j t ht x).1, (k4 t ht x).2.2.1 j]
    rw [← hE, ← hE, map_add, map_sum, map_smul, map_sum]
    simp only [hE]
    rw [hsum, (k4 t ht x).2.2.2, hd, smul_eq_mul]
    ring

end HardSphereFluctuations.Proofs.Background
