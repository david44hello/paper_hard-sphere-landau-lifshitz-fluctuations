-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Background.SobolevAlgebra
public import HardSphereFluctuations.Proofs.Background.CollisionBounds
public import HardSphereFluctuations.Proofs.Background.Energy
public import HardSphereFluctuations.Proofs.Background.Classical.Collision
public import HardSphereFluctuations.Proofs.Background.Classical.Frame
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# From the mild solution to the classical solution of (4.1)
-/

namespace HardSphereFluctuations.Proofs.Background

open scoped BigOperators ZeroAtInfty
open MeasureTheory Set

/-- The density `F = M + κ √M g` of a path `g` in `Y`. -/
noncomputable def densityOf {s : ℕ} (κ : ℝ) (G : ℝ → VelY (Hs s)) (t : ℝ) (x v : Vec3) : ℝ :=
  unitMaxwellian v + κ * Real.sqrt (unitMaxwellian v) * (velFn (G t) v).eval x

/-- The collision integral of `F = M + κ √M g` in terms of `𝒦` and `Γ`:
`κ⁻² 𝒞(F, F) = κ √M (κ⁻² 𝒦 g + κ⁻¹ Γ(g, g) - κ⁻² λ g)`, with a convergent integral. -/
theorem collisionIntegral_density {s : ℕ} (hs : 2 ≤ s) {A : SpaceAlgebra (Hs s)} (hA : IsPointwiseAlgebra A)
    {κ : ℝ} (hκ : 0 < κ) (G : ℝ → VelY (Hs s)) (t : ℝ) (x v : Vec3) :
    Integrable (collisionIntegrand (densityOf κ G t x) v) ((volume : Measure Vec3).prod sphereMeasure3) ∧
      (κ ^ 2)⁻¹ * collisionIntegral (densityOf κ G t x) v =
        κ * Real.sqrt (unitMaxwellian v) * (collisionSource A κ (G t) v -
          ((κ ^ 2)⁻¹ * collisionFreq v) • velFn (G t) v).eval x := by
  obtain ⟨hc, C, hC⟩ := ClassicalAux.eval_velFn_bounds hs (G t) x
  obtain ⟨h1, h2⟩ := ClassicalAux.collisionIntegral_perturbed hc hC κ v
  refine ⟨h1, ?_⟩
  rw [ClassicalAux.eval_source hs, ClassicalAux.eval_kernelOp hs, ClassicalAux.eval_gammaOp hs hA]
  refine (congrArg ((κ ^ 2)⁻¹ * ·) h2).trans ?_
  have h0 := hκ.ne'
  simp only [ClassicalAux.sqM]
  field_simp
  ring

namespace ClassicalAux

/-- The factor `κ √M` keeps the joint continuity. -/
lemma continuousOn_sqrtM_mul (κ : ℝ) {T : ℝ} {f : ℝ × Vec3 × Vec3 → ℝ} (hf : ContinuousOn f (Icc 0 T ×ˢ univ)) :
    ContinuousOn (fun q : ℝ × Vec3 × Vec3 => κ * Real.sqrt (unitMaxwellian q.2.2) * f q) (Icc 0 T ×ˢ univ) := by
  have h : Continuous (fun q : ℝ × Vec3 × Vec3 => κ * Real.sqrt (unitMaxwellian q.2.2)) := by
    unfold unitMaxwellian normSq3 dot3
    fun_prop
  exact h.continuousOn.fun_mul hf

section Fields

variable {n : ℕ} {T : ℝ} {G : ℝ → VelY (Hs (n + 1))}

/-- The density is jointly continuous. -/
lemma continuousOn_densityOf (hn : 2 ≤ n) (κ : ℝ) (hG : ContinuousOn G (Icc 0 T)) :
    ContinuousOn (fun q : ℝ × Vec3 × Vec3 => densityOf κ G q.1 q.2.1 q.2.2) (Icc 0 T ×ˢ univ) := by
  have hM : Continuous (fun q : ℝ × Vec3 × Vec3 => unitMaxwellian q.2.2) := by
    unfold unitMaxwellian normSq3 dot3
    fun_prop
  have h := continuousOn_eval_joint (s := n + 1) (by omega) (f := fun t v => velFn (G t) v)
    (continuousOn_velFn_joint hG)
  unfold densityOf
  exact hM.continuousOn.fun_add (continuousOn_sqrtM_mul κ h)

/-- The space derivatives of the values are jointly continuous. -/
lemma continuousOn_grad (hn : 2 ≤ n) (hG : ContinuousOn G (Icc 0 T)) (L : Hs (n + 1) →L[ℝ] Hs n) :
    ContinuousOn (fun q : ℝ × Vec3 × Vec3 => (L (velFn (G q.1) q.2.2)).eval q.2.1) (Icc 0 T ×ˢ univ) :=
  continuousOn_eval_joint hn (f := fun t v => L (velFn (G t) v))
    (Continuous.comp_continuousOn' (g := L) (f := fun q : ℝ × Vec3 => velFn (G q.1) q.2) L.continuous
      (continuousOn_velFn_joint hG))

/-- The time derivative of the values is jointly continuous. -/
lemma continuousOn_time (hn : 2 ≤ n) (A : SpaceAlgebra (Hs (n + 1))) (κ : ℝ) (hG : ContinuousOn G (Icc 0 T))
    (dx : Fin 3 → Hs (n + 1) →L[ℝ] Hs n) :
    ContinuousOn (fun q : ℝ × Vec3 × Vec3 => (rhs A κ G q.1 q.2.2).eval q.2.1 -
      κ⁻¹ * ∑ i : Fin 3, q.2.2 i * (dx i (velFn (G q.1) q.2.2)).eval q.2.1) (Icc 0 T ×ˢ univ) := by
  have h1 := continuousOn_eval_joint (s := n + 1) (by omega) (f := fun t v => rhs A κ G t v)
    (continuousOn_rhs A κ hG)
  have h2 : ∀ i : Fin 3, ContinuousOn (fun q : ℝ × Vec3 × Vec3 =>
      q.2.2 i * (dx i (velFn (G q.1) q.2.2)).eval q.2.1) (Icc 0 T ×ˢ univ) := fun i => by
    have hv : Continuous (fun q : ℝ × Vec3 × Vec3 => q.2.2 i) := by fun_prop
    exact hv.continuousOn.fun_mul (continuousOn_grad hn hG (dx i))
  have h3 : ContinuousOn (fun q : ℝ × Vec3 × Vec3 =>
      ∑ i : Fin 3, q.2.2 i * (dx i (velFn (G q.1) q.2.2)).eval q.2.1) (Icc 0 T ×ˢ univ) :=
    continuousOn_finsetSum _ fun i _ => h2 i
  exact h1.fun_sub (continuousOn_const.fun_mul h3)

/-- The space derivative of the density at a fixed time. -/
lemma hasFDerivAt_densityOf {dx : Fin 3 → Hs (n + 1) →L[ℝ] Hs n}
    (hdx : ∀ f x, HasFDerivAt f.eval
      (∑ i : Fin 3, (dx i f).eval x • (ContinuousLinearMap.proj i : Vec3 →L[ℝ] ℝ)) x) (κ t : ℝ) (x v : Vec3) :
    HasFDerivAt (fun y => densityOf κ G t y v)
      (∑ i : Fin 3, (κ * Real.sqrt (unitMaxwellian v) * (dx i (velFn (G t) v)).eval x) •
        (ContinuousLinearMap.proj i : Vec3 →L[ℝ] ℝ)) x := by
  have h := ((hdx (velFn (G t) v) x).const_mul (κ * Real.sqrt (unitMaxwellian v))).const_add (unitMaxwellian v)
  refine h.congr_fderiv ?_
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => smul_smul _ _ _

end Fields

end ClassicalAux

/-- A mild solution in `H^{n+1}`, `n ≥ 2`, gives a classical solution of (4.1). -/
theorem classical_of_mild {n : ℕ} (hn : 2 ≤ n) {A : SpaceAlgebra (Hs (n + 1))} (hA : IsPointwiseAlgebra A)
    {κ T : ℝ} (hκ : 0 < κ) (hT : 0 < T) {G₀ : VelY (Hs (n + 1))} {G : ℝ → VelY (Hs (n + 1))}
    (h : IsMild A κ T G₀ G) : IsClassicalBoltzmannSolution κ T (densityOf κ G) := by
  obtain ⟨_, dx, _, hdx, _⟩ := exists_derivCLM hn
  have hcoll := collisionIntegral_density (s := n + 1) (by omega) hA hκ G
  refine ⟨ClassicalAux.continuousOn_densityOf hn κ h.continuousOn, fun t _ x v => (hcoll t x v).1,
    fun t x v => κ * Real.sqrt (unitMaxwellian v) * ((ClassicalAux.rhs A κ G t v).eval x -
      κ⁻¹ * ∑ i : Fin 3, v i * (dx i (velFn (G t) v)).eval x),
    fun t x v i => κ * Real.sqrt (unitMaxwellian v) * (dx i (velFn (G t) v)).eval x,
    ClassicalAux.continuousOn_sqrtM_mul κ (ClassicalAux.continuousOn_time hn A κ h.continuousOn dx),
    continuousOn_pi.mpr fun i =>
      ClassicalAux.continuousOn_sqrtM_mul κ (ClassicalAux.continuousOn_grad hn h.continuousOn (dx i)),
    fun t ht x v => ⟨?_, ClassicalAux.hasFDerivAt_densityOf hdx κ t x v, ?_⟩⟩
  · exact ((ClassicalAux.mild_time_deriv hn hA hκ hT h hdx ht x v).const_mul _).const_add _
  · rw [(hcoll t x v).2]
    simp only [ClassicalAux.rhs, dot3, Fin.sum_univ_three]
    ring

end HardSphereFluctuations.Proofs.Background
