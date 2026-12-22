-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.KineticField
public import HardSphereFluctuations.Lemma62.AdjointOperators_Coer
import Mathlib.Tactic

@[expose] public section

/-!
# The pairing of the collision operator with a test

For `F₀ = M + κ ϖ g₀` the collision operator splits into `κ B_{g₀} - L`. It does not change if a
collision invariant is subtracted from its argument.
-/

namespace HardSphereFluctuations.Lemma62.FunctionSolutions.MovingTestsAux

open scoped BigOperators ENNReal
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Spaces
open HardSphereFluctuations.Lemma62.Operators
open HardSphereFluctuations.Lemma62.H3 (CollT collM swapT exchT mp_swapT mp_exchT)

/-- The projection on the collision invariants does not contribute to the collision difference. -/
lemma pairDiff_projOrth (f : Vec3 → ℝ) (v w ω : Vec3) (hω : normSq3 ω = 1) :
    pairDiff (projOrth f) v w ω = pairDiff f v w ω := by
  have h := pairDiff_proj f v w ω hω
  unfold pairDiff at h ⊢
  unfold projOrth
  linarith

/-- The collision operator sees only the part without collision invariants. -/
lemma adjointCollision_projOrth (F h : Vec3 → Vec3 → ℝ) (x v : Vec3) :
    adjointCollision F (projOrthXV h) x v = adjointCollision F h x v := by
  unfold adjointCollision
  refine integral_congr_ae (ae_of_all _ fun w => integral_congr_ae (ae_of_all _ fun ω => ?_))
  have h1 := pairDiff_projOrth (h x) v w (WithLp.ofLp ω.1) (H3.sphere_normSq ω)
  exact congrArg (collisionKernelB v w (WithLp.ofLp ω.1) * F x w * ·) h1

/-- The integrand of the split collision operator. -/
lemma split_integrand {W : Vec3 → ℝ} {κ : ℝ} {g₀ F₀ Q ψ : Vec3 → Vec3 → ℝ}
    (hF : ∀ x v, F₀ x v = unitMaxwellian v + κ * halfMaxwellian v * g₀ x v) (p : Vec3 × Vec3)
    (w : Vec3) (ω : UnitSphere3) :
    κ * fW W g₀ Q ψ (p, (w, ω)) + fW W (fun _ => halfMaxwellian) Q ψ (p, (w, ω)) =
      W p.2 * (collisionKernelB p.2 w (WithLp.ofLp ω.1) * F₀ p.1 w *
        pairDiff (Q p.1) p.2 w (WithLp.ofLp ω.1)) * ψ p.1 p.2 := by
  change κ * (W p.2 * (collisionKernelB p.2 w (WithLp.ofLp ω.1) * halfMaxwellian w * g₀ p.1 w *
      pairDiff (Q p.1) p.2 w (WithLp.ofLp ω.1)) * ψ p.1 p.2) +
    W p.2 * (collisionKernelB p.2 w (WithLp.ofLp ω.1) * halfMaxwellian w * halfMaxwellian w *
      pairDiff (Q p.1) p.2 w (WithLp.ofLp ω.1)) * ψ p.1 p.2 = _
  rw [hF, ← halfMaxwellian_sq w]
  ring

/-- The pairing of the collision operator with a test, in terms of the two bounded forms. -/
lemma pairing_split {W : Vec3 → ℝ} (hW : CollW W) {G κ : ℝ} {g₀ F₀ : Vec3 → Vec3 → ℝ}
    (hg : GB G g₀) (hF : ∀ x v, F₀ x v = unitMaxwellian v + κ * halfMaxwellian v * g₀ x v)
    {Q ψ : Vec3 → Vec3 → ℝ} {q w : VW W} (hq : (q : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => Q p.1 p.2)
    (hw : (w : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => ψ p.1 p.2) :
    Integrable (fun p : Vec3 × Vec3 => W p.2 * adjointCollision F₀ Q p.1 p.2 * ψ p.1 p.2) phM ∧
      ∫ p : Vec3 × Vec3, W p.2 * adjointCollision F₀ Q p.1 p.2 * ψ p.1 p.2 ∂phM =
        κ * pF hW hg q w - lF hW q w := by
  have := H3.sphere_finite
  obtain ⟨h1, e1⟩ := pF_eq hW hg hq hw
  obtain ⟨h2, e2⟩ := pF_eq hW (Classical.choose_spec gb_half) hq hw
  have h3 : Integrable (fun t => κ * fW W g₀ Q ψ t + fW W (fun _ => halfMaxwellian) Q ψ t) collM :=
    (h1.const_mul κ).add h2
  have hae : (fun p : Vec3 × Vec3 => ∫ q, (κ * fW W g₀ Q ψ (p, q) +
      fW W (fun _ => halfMaxwellian) Q ψ (p, q)) ∂vsM) =ᵐ[phM]
      fun p => W p.2 * adjointCollision F₀ Q p.1 p.2 * ψ p.1 p.2 := by
    have h4 : ∀ᵐ p ∂phM, Integrable (fun q => κ * fW W g₀ Q ψ (p, q) +
      fW W (fun _ => halfMaxwellian) Q ψ (p, q)) vsM := h3.prod_right_ae
    filter_upwards [h4] with p hp
    rw [integral_prod _ hp]
    simp only [split_integrand hF, integral_mul_const, integral_const_mul]
    rfl
  have h5 : Integrable (fun p : Vec3 × Vec3 => ∫ q, (κ * fW W g₀ Q ψ (p, q) +
      fW W (fun _ => halfMaxwellian) Q ψ (p, q)) ∂vsM) phM := h3.integral_prod_left
  refine ⟨h5.congr hae, ?_⟩
  rw [← integral_congr_ae hae, lF_apply, e1, e2, sub_neg_eq_add, ← integral_const_mul,
    ← integral_add (h1.const_mul κ) h2]
  exact (integral_prod _ h3).symm

end HardSphereFluctuations.Lemma62.FunctionSolutions.MovingTestsAux
