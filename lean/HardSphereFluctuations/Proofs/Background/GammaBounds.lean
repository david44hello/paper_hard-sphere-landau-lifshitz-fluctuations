-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Background.Setting
import HardSphereFluctuations.Proofs.Background.GammaBounds.Weighted
import HardSphereFluctuations.Proofs.Background.GammaBounds.Form
import HardSphereFluctuations.Proofs.Background.GammaBounds.Orth

@[expose] public section

/-!
# The bilinear collision operator on `Y` and `X`: (4.6)
-/

namespace HardSphereFluctuations.Proofs.Background

open scoped BigOperators ZeroAtInfty
open MeasureTheory Set

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem gammaOp_integrable [CompleteSpace H] (A : SpaceAlgebra H) (F G : VelY H) (v : Vec3) :
    Integrable (fun p : Vec3 × UnitSphere3 =>
      (collisionKernelB v p.1 (WithLp.ofLp p.2.1) * Real.sqrt (unitMaxwellian p.1)) •
        A.mul (velFn F (postCollisionV v p.1 (WithLp.ofLp p.2.1)))
          (velFn G (postCollisionVStar v p.1 (WithLp.ofLp p.2.1))))
      ((volume : Measure Vec3).prod sphereMeasure3) ∧
    Integrable (fun p : Vec3 × UnitSphere3 =>
      (collisionKernelB v p.1 (WithLp.ofLp p.2.1) * Real.sqrt (unitMaxwellian p.1)) •
        A.mul (velFn F v) (velFn G p.1)) ((volume : Measure Vec3).prod sphereMeasure3) :=
  ⟨GammaBoundsAux.integrable_gainI A F G v, GammaBoundsAux.integrable_lossI A F G v⟩

lemma gammaOp_comm (A : SpaceAlgebra H) (f g : Vec3 → H) (v : Vec3) :
    gammaOp A f g v = gammaOp A g f v := by
  unfold gammaOp
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  dsimp only
  congr 1
  abel

/-- `λ⁻¹ Γ` is a bounded bilinear map on `Y`, the second line of (4.6). -/
theorem gammaOp_on_Y [CompleteSpace H] (A : SpaceAlgebra H) : ∃ B : VelY H →L[ℝ] VelY H →L[ℝ] VelY H,
    ∀ (F G : VelY H) (v : Vec3), gammaOp A (velFn F) (velFn G) v = collisionFreq v • velFn (B F G) v :=
  GammaBoundsAux.exists_gamma_bilinear A

/-- The first line of (4.6) in dual form. -/
theorem gammaOp_form_bound [CompleteSpace H] (A : SpaceAlgebra H) : ∃ C : ℝ, 0 ≤ C ∧ ∀ F G W : VelY H,
    |∫ v : Vec3, inner ℝ (velFn W v) (gammaOp A (velFn F) (velFn G) v)| ≤
      C * Real.sqrt (normXlSq (velFn W)) *
        (Real.sqrt (normXSq (velFn F)) * Real.sqrt (normXlSq (velFn G)) +
          Real.sqrt (normXSq (velFn G)) * Real.sqrt (normXlSq (velFn F))) :=
  GammaBoundsAux.exists_form_bound A

/-- `𝒬 Γ(f, g) = Γ(f, g)`: the collision integral has no component along the invariants. -/
theorem gammaOp_orth [CompleteSpace H] (A : SpaceAlgebra H) (F G : VelY H) (i : Fin 5) :
    ∫ v : Vec3, invMode i v • gammaOp A (velFn F) (velFn G) v = 0 :=
  GammaBoundsAux.integral_invMode_gammaOp A F G i

end HardSphereFluctuations.Proofs.Background
