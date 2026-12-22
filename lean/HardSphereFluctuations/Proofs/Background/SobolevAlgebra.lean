-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Background.Setting
public import HardSphereFluctuations.Proofs.Background.SobolevAlgebra.Product
public import HardSphereFluctuations.Proofs.Background.SobolevAlgebra.Shift
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

@[expose] public section

/-!
# The space `H^s(ℝ³)`: completeness, values, product, translations, derivatives
-/

namespace HardSphereFluctuations.Proofs.Background

open scoped BigOperators
open MeasureTheory Set

/-- The real-linear conjugation on `ℂ`. -/
noncomputable def conjR : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap

theorem isClosed_hermitianL2 : IsClosed (hermitianL2 : Set (Lp ℂ 2 (volume : Measure Vec3))) := by
  have hneg := Measure.measurePreserving_neg (volume : Measure Vec3)
  have hset : (hermitianL2 : Set (Lp ℂ 2 (volume : Measure Vec3))) =
      {φ | Lp.compMeasurePreserving (fun k : Vec3 => -k) hneg φ = conjR.compLpL 2 volume φ} := by
    ext φ
    have h1 := Lp.coeFn_compMeasurePreserving φ hneg
    have h2 := conjR.coeFn_compLpL (p := 2) (μ := (volume : Measure Vec3)) φ
    constructor
    · intro hφ
      refine Lp.ext ?_
      filter_upwards [h1, h2, hφ] with k e1 e2 e3
      rw [e1, e2]
      exact e3
    · intro hφ
      have h3 : (Lp.compMeasurePreserving (fun k : Vec3 => -k) hneg φ : Vec3 → ℂ) =ᵐ[volume]
          (conjR.compLpL 2 volume φ : Vec3 → ℂ) := by rw [show _ = _ from hφ]
      change ∀ᵐ k : Vec3, φ (-k) = starRingEnd ℂ (φ k)
      filter_upwards [h1, h2, h3] with k e1 e2 e3
      rw [e1, e2] at e3
      exact e3
  rw [hset]
  exact isClosed_eq (Lp.isometry_compMeasurePreserving hneg).continuous (conjR.compLpL 2 volume).continuous

instance (s : ℕ) : CompleteSpace (Hs s) :=
  isClosed_hermitianL2.completeSpace_coe

instance (s : ℕ) : SecondCountableTopology (Hs s) :=
  haveI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  haveI : SecondCountableTopology (Lp ℂ 2 (volume : Measure Vec3)) := Lp.SecondCountableTopology
  inferInstanceAs (SecondCountableTopology hermitianL2)

/-- For `s ≥ 2` the values are bounded linear functionals, with one bound for all points. -/
theorem exists_evalCLM {s : ℕ} (hs : 2 ≤ s) : ∃ (C : ℝ) (E : Vec3 → Hs s →L[ℝ] ℝ),
    0 ≤ C ∧ (∀ x f, E x f = f.eval x) ∧ ∀ x, ‖E x‖ ≤ C :=
  ⟨SobolevAlgebraAux.cF * SobolevAlgebraAux.wtNorm s, SobolevAlgebraAux.evalL hs,
    SobolevAlgebraAux.cF_mul_wtNorm_nonneg s, SobolevAlgebraAux.evalL_apply hs,
    SobolevAlgebraAux.norm_evalL_le hs⟩

/-- For `s ≥ 2` the values determine the element. -/
theorem eval_injective {s : ℕ} (hs : 2 ≤ s) {f g : Hs s} (h : ∀ x, f.eval x = g.eval x) : f = g :=
  SobolevAlgebraAux.eval_inj hs h

/-- The value is jointly continuous in the element and the point. -/
theorem continuous_eval {s : ℕ} (hs : 2 ≤ s) : Continuous (fun q : Hs s × Vec3 => q.1.eval q.2) :=
  SobolevAlgebraAux.continuous_eval_uncurry hs

namespace SobolevAlgebraAux

/-- The algebra `H^s(ℝ³)` with the pointwise product and the translations. -/
noncomputable def sobolevAlgebra {s : ℕ} (hs : 2 ≤ s) : SpaceAlgebra (Hs s) where
  mul := prodL hs
  mul_comm f g := eval_inj hs fun x => by rw [eval_prodL, eval_prodL, mul_comm]
  shift := shiftL s
  shift_zero f := eval_inj hs fun x => by rw [eval_shiftL, sub_zero]
  shift_add y z f := eval_inj hs fun x => by
    rw [eval_shiftL, eval_shiftL, eval_shiftL, sub_sub]
  shift_mul y f g := eval_inj hs fun x => by
    rw [eval_shiftL, eval_prodL, eval_prodL, eval_shiftL, eval_shiftL]
  continuous_shift := continuous_shiftL

lemma isPointwiseAlgebra_sobolevAlgebra {s : ℕ} (hs : 2 ≤ s) : IsPointwiseAlgebra (sobolevAlgebra hs) :=
  ⟨eval_prodL hs, eval_shiftL⟩

/-- The translations of every pointwise algebra are the translations by the symbol. -/
lemma shift_eq_shiftL {s : ℕ} (hs : 2 ≤ s) {A : SpaceAlgebra (Hs s)} (hA : IsPointwiseAlgebra A)
    (y : Vec3) (f : Hs s) : A.shift y f = shiftL s y f :=
  eval_inj hs fun x => by rw [hA.2, eval_shiftL]

end SobolevAlgebraAux

/-- For `s ≥ 2` the space `H^s(ℝ³)` is an algebra under the pointwise product, and the translations are
a strongly continuous group of isometries. -/
theorem exists_pointwiseAlgebra {s : ℕ} (hs : 2 ≤ s) :
    ∃ A : SpaceAlgebra (Hs s), IsPointwiseAlgebra A :=
  ⟨SobolevAlgebraAux.sobolevAlgebra hs, SobolevAlgebraAux.isPointwiseAlgebra_sobolevAlgebra hs⟩

/-- The inclusion `H^{n+1} → H^n` and the partial derivatives `H^{n+1} → H^n`. For `n ≥ 2` the values are
continuously differentiable and the derivatives are the partial derivatives of the values. They
are also the derivatives of the translates in the norm of `H^n`. -/
theorem exists_derivCLM {n : ℕ} (hn : 2 ≤ n) :
    ∃ (ι : Hs (n + 1) →L[ℝ] Hs n) (dx : Fin 3 → Hs (n + 1) →L[ℝ] Hs n),
      (∀ f x, (ι f).eval x = f.eval x) ∧
      (∀ f x, HasFDerivAt f.eval
        (∑ i : Fin 3, (dx i f).eval x • (ContinuousLinearMap.proj i : Vec3 →L[ℝ] ℝ)) x) ∧
      ∀ A : SpaceAlgebra (Hs n), IsPointwiseAlgebra A →
        ∀ f, HasShiftGradient A (ι f) (fun i => dx i f) := by
  refine ⟨SobolevAlgebraAux.inclL n, SobolevAlgebraAux.derivL n, SobolevAlgebraAux.eval_inclL,
    SobolevAlgebraAux.hasFDerivAt_eval hn, fun A hA f y => ?_⟩
  simp only [SobolevAlgebraAux.shift_eq_shiftL hn hA]
  exact SobolevAlgebraAux.hasDerivAt_shiftL f y

end HardSphereFluctuations.Proofs.Background
