-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Background.GammaBounds.Space

@[expose] public section

/-!
# The integrand of `Γ`: pointwise bounds, integrability, bilinearity
-/

namespace HardSphereFluctuations.Proofs.Background.GammaBoundsAux

open scoped BigOperators ZeroAtInfty
open MeasureTheory Set
open HardSphereFluctuations.Lemma62 (halfMaxwellian)
open HardSphereFluctuations.Lemma62.H3 (continuous_weightM continuous_halfMaxwellian halfMaxwellian_nn
  integrable_weightM_mul_halfMaxwellian)

attribute [local instance] HardSphereFluctuations.Lemma62.H3.sphere_finite

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-! ### Functions from `Y` -/

lemma continuous_velFn (F : VelY H) : Continuous (velFn F) :=
  ((continuous_weightM.pow 4).inv₀ fun v => (pow_pos (weightM_pos v) 4).ne').smul F.continuous

lemma norm_velFn (F : VelY H) (v : Vec3) : ‖velFn F v‖ = (weightM v ^ 4)⁻¹ * ‖F v‖ := by
  rw [velFn, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (pow_pos (weightM_pos v) 4).le)]

lemma norm_velFn_le_inv (F : VelY H) (v : Vec3) : ‖velFn F v‖ ≤ ‖F‖ * (weightM v ^ 4)⁻¹ := by
  rw [norm_velFn, mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_apply_le F v) (inv_nonneg.mpr (pow_pos (weightM_pos v) 4).le)

/-- In a gain term the weight at `v` is controlled by the weights at `v'` and `v_*'`. -/
lemma norm_gain_le (F G : VelY H) (v w : Vec3) (ω : UnitSphere3) :
    ‖velFn F (postCollisionV v w (om ω))‖ * ‖velFn G (postCollisionVStar v w (om ω))‖ ≤
      (weightM v ^ 4)⁻¹ *
        (‖F (postCollisionV v w (om ω))‖ * ‖G (postCollisionVStar v w (om ω))‖) := by
  rw [norm_velFn, norm_velFn]
  set v' := postCollisionV v w (om ω)
  set w' := postCollisionVStar v w (om ω)
  have h1 : (weightM v' ^ 4)⁻¹ * (weightM w' ^ 4)⁻¹ ≤ (weightM v ^ 4)⁻¹ := by
    rw [← mul_inv, ← mul_pow]
    exact inv_anti₀ (pow_pos (weightM_pos v) 4)
      (pow_le_pow_left₀ (weightM_pos v).le (weight_le_post v w ω) 4)
  calc _ = ((weightM v' ^ 4)⁻¹ * (weightM w' ^ 4)⁻¹) * (‖F v'‖ * ‖G w'‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity)

lemma norm_loss_le (F G : VelY H) (v w : Vec3) :
    ‖velFn F v‖ * ‖velFn G w‖ ≤ (weightM v ^ 4)⁻¹ * (‖F v‖ * ‖G w‖) := by
  rw [norm_velFn, norm_velFn]
  have h1 : (weightM w ^ 4)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_weightM w))
  have h2 : 0 ≤ (weightM v ^ 4)⁻¹ := inv_nonneg.mpr (pow_pos (weightM_pos v) 4).le
  calc _ = ((weightM v ^ 4)⁻¹ * (‖F v‖ * ‖G w‖)) * (weightM w ^ 4)⁻¹ := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) h1

/-! ### The kernel `B √M_*` -/

/-- The kernel `B(v, v_*, ω) √M(v_*)` of `Γ`. -/
noncomputable def qK (v : Vec3) (p : Vec3 × UnitSphere3) : ℝ :=
  collisionKernelB v p.1 (om p.2) * halfMaxwellian p.1

lemma qK_nonneg (v : Vec3) (p : Vec3 × UnitSphere3) : 0 ≤ qK v p :=
  mul_nonneg (kernelB_nonneg _ _ _) (halfMaxwellian_nn _)

lemma qK_le (v : Vec3) (p : Vec3 × UnitSphere3) :
    qK v p ≤ 4 * weightM v * (weightM p.1 * halfMaxwellian p.1) := by
  have h := (kernelB_le_absDot (v, p)).trans (absDot_le_mul (v, p))
  calc qK v p ≤ 4 * (weightM v * weightM p.1) * halfMaxwellian p.1 :=
        mul_le_mul_of_nonneg_right h (halfMaxwellian_nn _)
    _ = _ := by ring

lemma continuous_qK : Continuous (fun t : CollV => qK t.1 t.2) :=
  continuous_kernelV.mul (continuous_halfMaxwellian.comp (continuous_fst.comp continuous_snd))

/-! ### The gain and the loss integrand -/

/-- The gain integrand `B √M_* f' g_*'`. -/
noncomputable def gainI (A : SpaceAlgebra H) (f g : Vec3 → H) (v : Vec3) (p : Vec3 × UnitSphere3) : H :=
  qK v p • A.mul (f (postCollisionV v p.1 (om p.2))) (g (postCollisionVStar v p.1 (om p.2)))

/-- The loss integrand `B √M_* f g_*`. -/
noncomputable def lossI (A : SpaceAlgebra H) (f g : Vec3 → H) (v : Vec3) (p : Vec3 × UnitSphere3) : H :=
  qK v p • A.mul (f v) (g p.1)

/-- The integrand of `2 Γ(f, g)`. -/
noncomputable def gamI (A : SpaceAlgebra H) (f g : Vec3 → H) (v : Vec3) (p : Vec3 × UnitSphere3) : H :=
  gainI A f g v p + gainI A g f v p - lossI A f g v p - lossI A g f v p

lemma gammaOp_eq (A : SpaceAlgebra H) (f g : Vec3 → H) (v : Vec3) :
    gammaOp A f g v = (1 / 2 : ℝ) • ∫ p, gamI A f g v p ∂collP := by
  unfold gammaOp
  congr 1
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [gamI, gainI, lossI, ← smul_add, ← smul_sub]
  rfl

lemma norm_mul_le (A : SpaceAlgebra H) (x y : H) : ‖A.mul x y‖ ≤ ‖A.mul‖ * (‖x‖ * ‖y‖) := by
  rw [← mul_assoc]; exact A.mul.le_opNorm₂ x y

lemma continuous_gainI (A : SpaceAlgebra H) (F G : VelY H) :
    Continuous (fun t : CollV => gainI A (velFn F) (velFn G) t.1 t.2) :=
  continuous_qK.smul ((A.mul.continuous.comp ((continuous_velFn F).comp continuous_postV)).clm_apply
    ((continuous_velFn G).comp continuous_postVStar))

lemma continuous_lossI (A : SpaceAlgebra H) (F G : VelY H) :
    Continuous (fun t : CollV => lossI A (velFn F) (velFn G) t.1 t.2) :=
  continuous_qK.smul ((A.mul.continuous.comp ((continuous_velFn F).comp continuous_fst)).clm_apply
    ((continuous_velFn G).comp (continuous_fst.comp continuous_snd)))

lemma continuous_gamI (A : SpaceAlgebra H) (F G : VelY H) :
    Continuous (fun t : CollV => gamI A (velFn F) (velFn G) t.1 t.2) :=
  (((continuous_gainI A F G).add (continuous_gainI A G F)).sub (continuous_lossI A F G)).sub
    (continuous_lossI A G F)

lemma norm_qK_smul (A : SpaceAlgebra H) (v : Vec3) (p : Vec3 × UnitSphere3) (x y : H) :
    ‖qK v p • A.mul x y‖ ≤ qK v p * (‖A.mul‖ * (‖x‖ * ‖y‖)) := by
  rw [norm_smul, Real.norm_of_nonneg (qK_nonneg v p)]
  exact mul_le_mul_of_nonneg_left (norm_mul_le A x y) (qK_nonneg v p)

/-- A term `B √M_* x y` with `‖x‖ ‖y‖ ≤ m(v)⁻⁴ δ`. -/
lemma norm_term_le (A : SpaceAlgebra H) (v : Vec3) (p : Vec3 × UnitSphere3) (x y : H) {δ : ℝ}
    (hxy : ‖x‖ * ‖y‖ ≤ (weightM v ^ 4)⁻¹ * δ) :
    ‖qK v p • A.mul x y‖ ≤
      4 * ‖A.mul‖ * (weightM v * (weightM v ^ 4)⁻¹) * δ * (weightM p.1 * halfMaxwellian p.1) := by
  have h0 : 0 ≤ (weightM v ^ 4)⁻¹ * δ := (by positivity : (0 : ℝ) ≤ ‖x‖ * ‖y‖).trans hxy
  calc _ ≤ qK v p * (‖A.mul‖ * (‖x‖ * ‖y‖)) := norm_qK_smul A v p x y
    _ ≤ (4 * weightM v * (weightM p.1 * halfMaxwellian p.1)) *
        (‖A.mul‖ * ((weightM v ^ 4)⁻¹ * δ)) :=
        mul_le_mul (qK_le v p) (mul_le_mul_of_nonneg_left hxy (by positivity)) (by positivity)
          ((qK_nonneg v p).trans (qK_le v p))
    _ = _ := by ring

lemma norm_gainI_le (A : SpaceAlgebra H) (F G : VelY H) (v : Vec3) (p : Vec3 × UnitSphere3) :
    ‖gainI A (velFn F) (velFn G) v p‖ ≤ 4 * ‖A.mul‖ * (weightM v * (weightM v ^ 4)⁻¹) *
      (‖F‖ * ‖G‖) * (weightM p.1 * halfMaxwellian p.1) := by
  refine norm_term_le A v p _ _ ((norm_gain_le F G v p.1 p.2).trans ?_)
  exact mul_le_mul_of_nonneg_left (mul_le_mul (norm_apply_le F _) (norm_apply_le G _) (norm_nonneg _)
    (norm_nonneg _)) (inv_nonneg.mpr (pow_pos (weightM_pos v) 4).le)

lemma norm_lossI_le (A : SpaceAlgebra H) (F G : VelY H) (v : Vec3) (p : Vec3 × UnitSphere3) :
    ‖lossI A (velFn F) (velFn G) v p‖ ≤ 4 * ‖A.mul‖ * (weightM v * (weightM v ^ 4)⁻¹) *
      (‖F‖ * ‖G‖) * (weightM p.1 * halfMaxwellian p.1) := by
  refine norm_term_le A v p _ _ ((norm_loss_le F G v p.1).trans ?_)
  exact mul_le_mul_of_nonneg_left (mul_le_mul (norm_apply_le F _) (norm_apply_le G _) (norm_nonneg _)
    (norm_nonneg _)) (inv_nonneg.mpr (pow_pos (weightM_pos v) 4).le)

lemma continuous_mk_left (v : Vec3) : Continuous (fun p : Vec3 × UnitSphere3 => ((v, p) : CollV)) := by
  fun_prop

lemma integrable_gainI (A : SpaceAlgebra H) (F G : VelY H) (v : Vec3) :
    Integrable (gainI A (velFn F) (velFn G) v) collP :=
  integrable_collP ((continuous_gainI A F G).comp (continuous_mk_left v))
    (integrable_weightM_mul_halfMaxwellian.const_mul _) (norm_gainI_le A F G v)

lemma integrable_lossI (A : SpaceAlgebra H) (F G : VelY H) (v : Vec3) :
    Integrable (lossI A (velFn F) (velFn G) v) collP :=
  integrable_collP ((continuous_lossI A F G).comp (continuous_mk_left v))
    (integrable_weightM_mul_halfMaxwellian.const_mul _) (norm_lossI_le A F G v)

lemma integrable_gamI (A : SpaceAlgebra H) (F G : VelY H) (v : Vec3) :
    Integrable (gamI A (velFn F) (velFn G) v) collP :=
  (((integrable_gainI A F G v).add (integrable_gainI A G F v)).sub (integrable_lossI A F G v)).sub
    (integrable_lossI A G F v)

/-! ### Bilinearity -/

lemma gamI_add_left (A : SpaceAlgebra H) (F₁ F₂ G : VelY H) (v : Vec3) (p : Vec3 × UnitSphere3) :
    gamI A (velFn (F₁ + F₂)) (velFn G) v p =
      gamI A (velFn F₁) (velFn G) v p + gamI A (velFn F₂) (velFn G) v p := by
  simp only [gamI, gainI, lossI, velFn_add, map_add, add_apply, smul_add]
  abel

lemma gamI_smul_left (A : SpaceAlgebra H) (c : ℝ) (F G : VelY H) (v : Vec3) (p : Vec3 × UnitSphere3) :
    gamI A (velFn (c • F)) (velFn G) v p = c • gamI A (velFn F) (velFn G) v p := by
  simp only [gamI, gainI, lossI, velFn_smul, map_smul, smul_apply, smul_add, smul_sub,
    smul_comm c]

lemma gammaOp_add_left (A : SpaceAlgebra H) (F₁ F₂ G : VelY H) (v : Vec3) :
    gammaOp A (velFn (F₁ + F₂)) (velFn G) v =
      gammaOp A (velFn F₁) (velFn G) v + gammaOp A (velFn F₂) (velFn G) v := by
  simp only [gammaOp_eq, gamI_add_left]
  rw [integral_add (integrable_gamI A F₁ G v) (integrable_gamI A F₂ G v), smul_add]

lemma gammaOp_smul_left (A : SpaceAlgebra H) (c : ℝ) (F G : VelY H) (v : Vec3) :
    gammaOp A (velFn (c • F)) (velFn G) v = c • gammaOp A (velFn F) (velFn G) v := by
  simp only [gammaOp_eq, gamI_smul_left]
  rw [integral_smul, smul_comm]

lemma gammaOp_swap (A : SpaceAlgebra H) (f g : Vec3 → H) (v : Vec3) :
    gammaOp A f g v = gammaOp A g f v := by
  simp only [gammaOp_eq]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [gamI]
  abel

end HardSphereFluctuations.Proofs.Background.GammaBoundsAux
