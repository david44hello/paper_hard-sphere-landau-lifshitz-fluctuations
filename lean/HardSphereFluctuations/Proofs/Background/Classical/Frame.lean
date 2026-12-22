-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Background.SobolevAlgebra
public import HardSphereFluctuations.Proofs.Background.CollisionBounds
public import HardSphereFluctuations.Proofs.Background.Energy
public import HardSphereFluctuations.Proofs.Background.FluidFields
import HardSphereFluctuations.Lemma62.AdjointSpaces
import HardSphereFluctuations.Lemma62.H2_Basic
import HardSphereFluctuations.Proofs.Background.Positivity.Transport
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The derivatives of a mild solution at a point

In the translating frame a mild solution is a `C¹` curve in `H^{n+1}`. Its values are `C¹` in space, so the chain
rule along the line `r ↦ x - (r / κ) v` gives the time derivative at a fixed point `x`.
-/

namespace HardSphereFluctuations.Proofs.Background.ClassicalAux

open scoped BigOperators
open MeasureTheory Set HardSphereFluctuations.Lemma62
open HardSphereFluctuations.Lemma62.Spaces (continuous_collisionFreq)

/-! ### Joint continuity in time and velocity -/

section Joint

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

lemma continuous_weightM : Continuous weightM :=
  Real.continuous_sqrt.comp (continuous_const.add H2.continuous_normSq3)

/-- An element of `Y` is continuous in the velocity. -/
lemma continuous_velFn (F : VelY H) : Continuous (velFn F) :=
  ((continuous_weightM.pow 4).inv₀ fun w => (pow_pos (weightM_pos w) 4).ne').smul F.continuous

/-- The value at `v` is Lipschitz on `Y` with constant one. -/
lemma lipschitz_velFn (v : Vec3) : LipschitzWith 1 (fun F : VelY H => velFn F v) := by
  refine LipschitzWith.of_dist_le_mul fun F G => ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← velFn_sub]
  exact norm_velFn_le (F - G) v

/-- `(f, v) ↦ f(v)` is continuous on `Y × ℝ³`. -/
lemma continuous_velFn_uncurry : Continuous (fun q : VelY H × Vec3 => velFn q.1 q.2) :=
  continuous_prod_of_continuous_lipschitzWith (fun q : VelY H × Vec3 => velFn q.1 q.2) 1
    (fun F => continuous_velFn F) fun v => lipschitz_velFn v

lemma continuousOn_velFn_joint {T : ℝ} {F : ℝ → VelY H} (hF : ContinuousOn F (Icc 0 T)) :
    ContinuousOn (fun q : ℝ × Vec3 => velFn (F q.1) q.2) (Icc 0 T ×ˢ univ) :=
  Continuous.comp_continuousOn' (g := fun q : VelY H × Vec3 => velFn q.1 q.2)
    (f := fun q : ℝ × Vec3 => (F q.1, q.2)) continuous_velFn_uncurry
    ((ContinuousOn.comp (g := F) (f := fun q : ℝ × Vec3 => q.1) hF continuousOn_fst mapsTo_fst_prod).prodMk
      continuousOn_snd)

/-- The right side `κ⁻² 𝒦 g + κ⁻¹ Γ(g, g)` is jointly continuous in time and velocity. -/
lemma continuousOn_source [CompleteSpace H] (A : SpaceAlgebra H) (κ : ℝ) {T : ℝ} {G : ℝ → VelY H}
    (hG : ContinuousOn G (Icc 0 T)) :
    ContinuousOn (fun q : ℝ × Vec3 => collisionSource A κ (G q.1) q.2) (Icc 0 T ×ˢ univ) := by
  obtain ⟨K, hK, _⟩ := kernelOp_on_Y (H := H)
  obtain ⟨B, hB⟩ := gammaOp_on_Y A
  have h1 := continuousOn_velFn_joint (K.continuous.comp_continuousOn hG)
  have h2 := continuousOn_velFn_joint (F := fun r => B (G r) (G r))
    ((B.continuous.comp_continuousOn hG).clm_apply hG)
  have h3 : ContinuousOn (fun q : ℝ × Vec3 => collisionFreq q.2) (Icc 0 T ×ˢ univ) :=
    (continuous_collisionFreq.comp continuous_snd).continuousOn
  refine ((h1.const_smul (κ ^ 2)⁻¹).add ((h3.smul h2).const_smul κ⁻¹)).congr fun q _ => ?_
  change _ = (κ ^ 2)⁻¹ • velFn (K (G q.1)) q.2 + κ⁻¹ • (collisionFreq q.2 • velFn (B (G q.1) (G q.1)) q.2)
  rw [collisionSource, hK, hB]

/-- The right side of the transport equation, `κ⁻² 𝒦 g + κ⁻¹ Γ(g, g) - κ⁻² λ g`. -/
noncomputable def rhs (A : SpaceAlgebra H) (κ : ℝ) (G : ℝ → VelY H) (t : ℝ) (v : Vec3) : H :=
  collisionSource A κ (G t) v - ((κ ^ 2)⁻¹ * collisionFreq v) • velFn (G t) v

lemma continuousOn_rhs [CompleteSpace H] (A : SpaceAlgebra H) (κ : ℝ) {T : ℝ} {G : ℝ → VelY H}
    (hG : ContinuousOn G (Icc 0 T)) :
    ContinuousOn (fun q : ℝ × Vec3 => rhs A κ G q.1 q.2) (Icc 0 T ×ˢ univ) :=
  (continuousOn_source A κ hG).sub
    (((continuous_const.mul continuous_collisionFreq).comp continuous_snd).continuousOn.smul
      (continuousOn_velFn_joint hG))

/-- A mild solution is differentiable in the translating frame. -/
lemma mild_frame_deriv [CompleteSpace H] {A : SpaceAlgebra H} {κ T : ℝ} (hκ : 0 < κ) (hT : 0 < T)
    {G₀ : VelY H} {G : ℝ → VelY H} (h : IsMild A κ T G₀ G) (v : Vec3) :
    ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun r => A.shift ((-(r / κ)) • v) (velFn (G r) v))
      (A.shift ((-(t / κ)) • v) (rhs A κ G t v)) (Icc 0 T) t :=
  duhamel_frame_deriv A hκ hT h.continuousOn
    ((continuousOn_source A κ h.continuousOn).comp (f := fun r : ℝ => (r, v)) (by fun_prop)
      fun _ hr => ⟨hr, mem_univ _⟩) h.duhamel

end Joint

/-! ### Values in space -/

section Space

variable {n : ℕ}

/-- The values of a jointly continuous family are jointly continuous in all variables. -/
lemma continuousOn_eval_joint {s : ℕ} (hs : 2 ≤ s) {T : ℝ} {f : ℝ → Vec3 → Hs s}
    (hf : ContinuousOn (fun q : ℝ × Vec3 => f q.1 q.2) (Icc 0 T ×ˢ univ)) :
    ContinuousOn (fun q : ℝ × Vec3 × Vec3 => (f q.1 q.2.2).eval q.2.1) (Icc 0 T ×ˢ univ) := by
  have h1 : ContinuousOn (fun q : ℝ × Vec3 × Vec3 => f q.1 q.2.2) (Icc 0 T ×ˢ univ) :=
    ContinuousOn.comp (g := fun q : ℝ × Vec3 => f q.1 q.2) (f := fun q : ℝ × Vec3 × Vec3 => (q.1, q.2.2)) hf
      (by fun_prop) fun _ hq => mk_mem_prod (mem_prod.mp hq).1 (mem_univ _)
  exact Continuous.comp_continuousOn' (g := fun q : Hs s × Vec3 => q.1.eval q.2)
    (f := fun q : ℝ × Vec3 × Vec3 => (f q.1 q.2.2, q.2.1)) (continuous_eval hs)
    (h1.prodMk (continuous_fst.comp continuous_snd).continuousOn)

/-- The partial derivatives of a translate are the translates of the partial derivatives. -/
lemma eval_deriv_translate {dx : Fin 3 → Hs (n + 1) →L[ℝ] Hs n}
    (hdx : ∀ f x, HasFDerivAt f.eval
      (∑ i : Fin 3, (dx i f).eval x • (ContinuousLinearMap.proj i : Vec3 →L[ℝ] ℝ)) x)
    {f g : Hs (n + 1)} {c : Vec3} (hfg : ∀ y, f.eval y = g.eval (y + c)) (x : Vec3) (i : Fin 3) :
    (dx i f).eval x = (dx i g).eval (x + c) := by
  have h1 : HasFDerivAt f.eval (FluidFieldsAux.gradForm fun j => (dx j f).eval x) x := hdx f x
  have h2 : HasFDerivAt g.eval (FluidFieldsAux.gradForm fun j => (dx j g).eval (x + c)) (x + c) := hdx g (x + c)
  have h3 : HasFDerivAt f.eval (FluidFieldsAux.gradForm fun j => (dx j g).eval (x + c)) x := by
    rw [show f.eval = fun y => g.eval (y + c) from funext hfg]
    exact (hasFDerivAt_comp_add_right c).mpr h2
  exact (FluidFieldsAux.gradScalar3D_eq h1 i).symm.trans (FluidFieldsAux.gradScalar3D_eq h3 i)

/-- The time derivative of a mild solution at a fixed point of space:
`∂_t g(x) = (κ⁻² 𝒦 g + κ⁻¹ Γ(g, g) - κ⁻² λ g)(x) - κ⁻¹ v · ∇g(x)`. -/
theorem mild_time_deriv (hn : 2 ≤ n) {A : SpaceAlgebra (Hs (n + 1))} (hA : IsPointwiseAlgebra A)
    {κ T : ℝ} (hκ : 0 < κ) (hT : 0 < T) {G₀ : VelY (Hs (n + 1))} {G : ℝ → VelY (Hs (n + 1))}
    (h : IsMild A κ T G₀ G) {dx : Fin 3 → Hs (n + 1) →L[ℝ] Hs n}
    (hdx : ∀ f x, HasFDerivAt f.eval
      (∑ i : Fin 3, (dx i f).eval x • (ContinuousLinearMap.proj i : Vec3 →L[ℝ] ℝ)) x)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x v : Vec3) :
    HasDerivWithinAt (fun r => (velFn (G r) v).eval x)
      ((rhs A κ G t v).eval x - κ⁻¹ * ∑ i : Fin 3, v i * (dx i (velFn (G t) v)).eval x) (Icc 0 T) t := by
  obtain ⟨_, E, _, hE, _⟩ := exists_evalCLM (s := n + 1) (by omega)
  set w : ℝ → Hs (n + 1) := fun r => A.shift ((-(r / κ)) • v) (velFn (G r) v) with hw
  have hwd := mild_frame_deriv hκ hT h v
  have hwc : ContinuousOn w (Icc 0 T) := fun r hr => (hwd r hr).continuousWithinAt
  -- the values in the frame
  have hval : ∀ (r : ℝ) (y : Vec3), (w r).eval y = (velFn (G r) v).eval (y + (r / κ) • v) := fun r y => by
    rw [hw, hA.2, neg_smul, sub_neg_eq_add]
  have hback : ∀ r : ℝ, x + r • (-κ⁻¹) • v + (r / κ) • v = x := fun r => by
    rw [smul_smul, add_assoc, ← add_smul, show r * -κ⁻¹ + r / κ = 0 by ring, zero_smul, add_zero]
  -- joint continuity of the space derivative in the frame
  have hfx : ContinuousOn (fun q : ℝ × Vec3 =>
      ∑ i : Fin 3, (dx i (w q.1)).eval q.2 • (ContinuousLinearMap.proj i : Vec3 →L[ℝ] ℝ)) (Icc 0 T ×ˢ univ) := by
    refine continuousOn_finsetSum _ fun i _ => ContinuousOn.fun_smul ?_ continuousOn_const
    have h1 : ContinuousOn (fun q : ℝ × Vec3 => dx i (w q.1)) (Icc 0 T ×ˢ univ) :=
      ContinuousOn.comp (g := fun r => dx i (w r)) (f := fun q : ℝ × Vec3 => q.1)
        ((dx i).continuous.comp_continuousOn' hwc) continuousOn_fst mapsTo_fst_prod
    exact Continuous.comp_continuousOn' (g := fun q : Hs n × Vec3 => q.1.eval q.2)
      (f := fun q : ℝ × Vec3 => (dx i (w q.1), q.2)) (continuous_eval hn) (h1.prodMk continuousOn_snd)
  have hline := PositivityAux.hasDerivWithinAt_line (f := fun r y => (w r).eval y)
    (ft := fun r y => (A.shift ((-(r / κ)) • v) (rhs A κ G r v)).eval y)
    (fx := fun r y => ∑ i : Fin 3, (dx i (w r)).eval y • (ContinuousLinearMap.proj i : Vec3 →L[ℝ] ℝ))
    hfx (fun r hr y => by
      have h1 := (E y).hasFDerivAt.comp_hasDerivWithinAt r (hwd r hr)
      rw [hE] at h1
      exact h1.congr (fun q _ => (hE y _).symm) (hE y _).symm)
    (fun r _ y => hdx (w r) y) x ((-κ⁻¹) • v) ht
  have hd : (A.shift ((-(t / κ)) • v) (rhs A κ G t v)).eval (x + t • (-κ⁻¹) • v) +
      (∑ i : Fin 3, (dx i (w t)).eval (x + t • (-κ⁻¹) • v) •
        (ContinuousLinearMap.proj i : Vec3 →L[ℝ] ℝ)) ((-κ⁻¹) • v) =
      (rhs A κ G t v).eval x - κ⁻¹ * ∑ i : Fin 3, v i * (dx i (velFn (G t) v)).eval x := by
    simp only [eval_deriv_translate hdx (hval t), hA.2, neg_smul _ v, sub_neg_eq_add]
    simp only [← neg_smul, hback]
    simp only [Fin.sum_univ_three, add_apply, smul_apply, ContinuousLinearMap.proj_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  refine (hline.congr_deriv hd).congr (fun r _ => ?_) ?_
  · rw [hval, hback]
  · rw [hval, hback]

end Space

end HardSphereFluctuations.Proofs.Background.ClassicalAux
