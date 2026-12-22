-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Background.GammaBounds.Pointwise
public import HardSphereFluctuations.Lemma62.AdjointOperators_Coer
import HardSphereFluctuations.Lemma62.H2_Basic
import HardSphereFluctuations.Proofs.OperatorAndBackground

@[expose] public section

/-!
# `Γ(f, g)` is orthogonal to the collision invariants

The weak form of the collision integral. Two maps of the collision space keep the weight
`B √M √M_*`: `(v, v_*, ω) ↦ (v_*', v', ω)` and `(v, v_*, ω) ↦ (v_*, v, -ω)`.
-/

namespace HardSphereFluctuations.Proofs.Background.GammaBoundsAux

open scoped BigOperators ZeroAtInfty
open MeasureTheory Set
open HardSphereFluctuations.Lemma62 (halfMaxwellian)
open HardSphereFluctuations.Lemma62.H3 (halfMaxwellian_eq halfMaxwellian_nn continuous_halfMaxwellian
  sphere_normSq normSq3_nn integrable_weightM_mul_halfMaxwellian)
open HardSphereFluctuations.Lemma62.Operators (negS mp_negS)

attribute [local instance] HardSphereFluctuations.Lemma62.H3.sphere_finite

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-! ### Two symmetries of the weight -/

/-- The map `(v, v_*, ω) ↦ (v_*', v', ω)`. -/
def revV (t : CollV) : CollV := exchV (swapV t)

/-- The map `(v, v_*, ω) ↦ (v_*, v, -ω)`. -/
noncomputable def flipV (t : CollV) : CollV := (t.2.1, (t.1, negS t.2.2))

lemma mp_revV : MeasurePreserving revV collV collV := mp_exchV.comp mp_swapV

lemma mp_flipV : MeasurePreserving flipV collV collV :=
  ((MeasurePreserving.id (volume : Measure Vec3)).prod
    ((MeasurePreserving.id (volume : Measure Vec3)).prod mp_negS)).comp mp_exchV

/-- The weight `B √M √M_*`. -/
noncomputable def wK (t : CollV) : ℝ := halfMaxwellian t.1 * qK t.1 t.2

lemma om_negS (ω : UnitSphere3) (i : Fin 3) : om (negS ω) i = -om ω i := rfl

lemma dot_negS (u : Vec3) (ω : UnitSphere3) : dot3 u (om (negS ω)) = -dot3 u (om ω) := by
  simp only [dot3, om_negS, Fin.sum_univ_three]; ring

lemma half_post (v w : Vec3) (ω : UnitSphere3) :
    halfMaxwellian (postCollisionV v w (om ω)) * halfMaxwellian (postCollisionVStar v w (om ω)) =
      halfMaxwellian v * halfMaxwellian w := by
  have hexp : Real.exp (-(normSq3 (postCollisionV v w (om ω))) / 4) *
      Real.exp (-(normSq3 (postCollisionVStar v w (om ω))) / 4) =
      Real.exp (-(normSq3 v) / 4) * Real.exp (-(normSq3 w) / 4) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    linarith [normSq_post v w ω]
  simp only [halfMaxwellian_eq]
  linear_combination (Real.sqrt ((2 * Real.pi) ^ (-(3 : ℝ) / 2))) ^ 2 * hexp

lemma wK_revV (t : CollV) : wK (revV t) = wK t := by
  obtain ⟨v, w, ω⟩ := t
  change halfMaxwellian (postCollisionVStar v w (om ω)) *
      (max 0 (dot3 (sub3 (postCollisionVStar v w (om ω)) (postCollisionV v w (om ω))) (om ω)) *
        halfMaxwellian (postCollisionV v w (om ω))) =
    halfMaxwellian v * (max 0 (dot3 (sub3 v w) (om ω)) * halfMaxwellian w)
  rw [dot_exch, dot_post, neg_neg]
  linear_combination max 0 (dot3 (sub3 v w) (om ω)) * half_post v w ω

lemma wK_flipV (t : CollV) : wK (flipV t) = wK t := by
  obtain ⟨v, w, ω⟩ := t
  change halfMaxwellian w * (max 0 (dot3 (sub3 w v) (om (negS ω))) * halfMaxwellian v) =
    halfMaxwellian v * (max 0 (dot3 (sub3 v w) (om ω)) * halfMaxwellian w)
  rw [dot_negS, dot_exch, neg_neg]
  ring

lemma postV_flip (v w : Vec3) (ω : UnitSphere3) :
    postCollisionV w v (om (negS ω)) = postCollisionVStar v w (om ω) := by
  funext i
  simp only [postCollisionV, postCollisionVStar, dot_negS, om_negS]
  rw [dot_exch]
  ring

lemma postVStar_flip (v w : Vec3) (ω : UnitSphere3) :
    postCollisionVStar w v (om (negS ω)) = postCollisionV v w (om ω) := by
  funext i
  simp only [postCollisionV, postCollisionVStar, dot_negS, om_negS]
  rw [dot_exch]
  ring

/-! ### The symmetric product -/

/-- The product `f g_* + g f_*`, symmetric in `v` and `v_*`. -/
noncomputable def symP (A : SpaceAlgebra H) (f g : Vec3 → H) (t : CollV) : H :=
  A.mul (f t.1) (g t.2.1) + A.mul (g t.1) (f t.2.1)

lemma symP_exchV (A : SpaceAlgebra H) (f g : Vec3 → H) (t : CollV) :
    symP A f g (exchV t) = symP A f g t := by
  unfold symP exchV
  dsimp only
  rw [A.mul_comm (f t.2.1), A.mul_comm (g t.2.1), add_comm]

lemma symP_revV (A : SpaceAlgebra H) (f g : Vec3 → H) (t : CollV) :
    symP A f g (revV t) = symP A f g (swapV t) := symP_exchV A f g (swapV t)

lemma symP_flipV (A : SpaceAlgebra H) (f g : Vec3 → H) (t : CollV) :
    symP A f g (flipV t) = symP A f g t := symP_exchV A f g t

lemma symP_swapV_flipV (A : SpaceAlgebra H) (f g : Vec3 → H) (t : CollV) :
    symP A f g (swapV (flipV t)) = symP A f g (swapV t) := by
  rw [← symP_exchV A f g (swapV t)]
  obtain ⟨v, w, ω⟩ := t
  change A.mul (f (postCollisionV w v (om (negS ω)))) (g (postCollisionVStar w v (om (negS ω)))) +
      A.mul (g (postCollisionV w v (om (negS ω)))) (f (postCollisionVStar w v (om (negS ω)))) = _
  rw [postV_flip, postVStar_flip]
  rfl

lemma gamI_eq_symP (A : SpaceAlgebra H) (f g : Vec3 → H) (t : CollV) :
    gamI A f g t.1 t.2 = qK t.1 t.2 • (symP A f g (swapV t) - symP A f g t) := by
  simp only [gamI, gainI, lossI, symP, swapV, smul_sub, smul_add]
  abel

lemma continuous_symP (A : SpaceAlgebra H) (F G : VelY H) :
    Continuous (symP A (velFn F) (velFn G)) := by
  have h1 : Continuous (fun t : CollV => t.2.1) := continuous_fst.comp continuous_snd
  exact ((A.mul.continuous.comp ((continuous_velFn F).comp continuous_fst)).clm_apply
    ((continuous_velFn G).comp h1)).add
    ((A.mul.continuous.comp ((continuous_velFn G).comp continuous_fst)).clm_apply
      ((continuous_velFn F).comp h1))

/-! ### Collision invariants -/

lemma invBasis_eq_collisionInvariant (i : Fin 5) :
    ∃ (α d : ℝ) (b : Vec3), invBasis i = collisionInvariant α b d := by
  fin_cases i
  · refine ⟨1, 0, 0, funext fun v => ?_⟩
    change (1 : ℝ) = _
    simp [collisionInvariant, dot3]
  · refine ⟨0, 0, ![1, 0, 0], funext fun v => ?_⟩
    change v 0 = _
    simp [collisionInvariant, dot3, Fin.sum_univ_three]
  · refine ⟨0, 0, ![0, 1, 0], funext fun v => ?_⟩
    change v 1 = _
    simp [collisionInvariant, dot3, Fin.sum_univ_three]
  · refine ⟨0, 0, ![0, 0, 1], funext fun v => ?_⟩
    change v 2 = _
    simp [collisionInvariant, dot3, Fin.sum_univ_three]
  · refine ⟨Real.sqrt (2 / 3), Real.sqrt (2 / 3), 0, funext fun v => ?_⟩
    change Real.sqrt (2 / 3 : ℝ) * (energyMode v + 1) = _
    simp only [collisionInvariant, dot3, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
    ring

lemma invBasis_post (i : Fin 5) (v w : Vec3) (ω : UnitSphere3) :
    invBasis i (postCollisionVStar v w (om ω)) + invBasis i (postCollisionV v w (om ω)) =
      invBasis i v + invBasis i w := by
  obtain ⟨α, d, b, h⟩ := invBasis_eq_collisionInvariant i
  have h1 := (HardSphereFluctuations.Proofs.elastic_collision_invariants_proof v w (om ω)
    (sphere_normSq ω)).2.2.2.2 α d b
  rw [← h] at h1
  unfold pairDiff at h1
  linarith

lemma abs_invBasis_le_weight (i : Fin 5) (v : Vec3) : |invBasis i v| ≤ 3 * weightM v ^ 2 := by
  have h0 := normSq3_nn v
  have hsq : weightM v ^ 2 = 1 + normSq3 v := Real.sq_sqrt (by linarith)
  rw [hsq]
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  calc invBasis i v ^ 2 ≤ 9 * (1 + normSq3 v) ^ 2 := HardSphereFluctuations.Lemma62.H2.invBasis_sq_le i v
    _ = _ := by ring

/-! ### Integrability of the weak form -/

lemma sq_weight_factor_le_one (v : Vec3) : weightM v ^ 2 * (weightM v ^ 4)⁻¹ ≤ 1 := by
  rw [← div_eq_mul_inv, div_le_one (pow_pos (weightM_pos v) 4)]
  exact pow_le_pow_right₀ (one_le_weightM v) (by norm_num)

/-- The integrand of the weak form with the test function at `v`. -/
noncomputable def weakI (A : SpaceAlgebra H) (f g : Vec3 → H) (i : Fin 5) (t : CollV) : H :=
  (wK t * invBasis i t.1) • (symP A f g (swapV t) - symP A f g t)

lemma weakI_eq (A : SpaceAlgebra H) (f g : Vec3 → H) (i : Fin 5) (t : CollV) :
    weakI A f g i t = invMode i t.1 • gamI A f g t.1 t.2 := by
  rw [gamI_eq_symP, smul_smul, weakI]
  congr 1
  change halfMaxwellian t.1 * qK t.1 t.2 * invBasis i t.1 =
    halfMaxwellian t.1 * invBasis i t.1 * qK t.1 t.2
  ring

lemma continuous_wK : Continuous wK := (continuous_halfMaxwellian.comp continuous_fst).mul continuous_qK

lemma continuous_weakI (A : SpaceAlgebra H) (F G : VelY H) (i : Fin 5) :
    Continuous (weakI A (velFn F) (velFn G) i) :=
  (continuous_wK.mul ((HardSphereFluctuations.Lemma62.H2.continuous_invBasis i).comp continuous_fst)).smul
    (((continuous_symP A F G).comp continuous_swapV).sub (continuous_symP A F G))

/-- The product `f g_* + g f_*` times the weight and a sum of two invariants. -/
noncomputable def invI (A : SpaceAlgebra H) (f g : Vec3 → H) (i : Fin 5) (t : CollV) : H :=
  (wK t * (invBasis i t.1 + invBasis i t.2.1)) • symP A f g t

lemma continuous_invI (A : SpaceAlgebra H) (F G : VelY H) (i : Fin 5) :
    Continuous (invI A (velFn F) (velFn G) i) := by
  have hi := HardSphereFluctuations.Lemma62.H2.continuous_invBasis i
  exact (continuous_wK.mul ((hi.comp continuous_fst).add
    (hi.comp (continuous_fst.comp continuous_snd)))).smul (continuous_symP A F G)

lemma wK_nonneg (t : CollV) : 0 ≤ wK t := mul_nonneg (halfMaxwellian_nn _) (qK_nonneg _ _)

lemma wK_le (t : CollV) :
    wK t ≤ 4 * ((weightM t.1 * halfMaxwellian t.1) * (weightM t.2.1 * halfMaxwellian t.2.1)) := by
  calc wK t ≤ halfMaxwellian t.1 * (4 * weightM t.1 * (weightM t.2.1 * halfMaxwellian t.2.1)) :=
        mul_le_mul_of_nonneg_left (qK_le t.1 t.2) (halfMaxwellian_nn _)
    _ = _ := by ring

lemma norm_symP_le (A : SpaceAlgebra H) (F G : VelY H) (t : CollV) :
    ‖symP A (velFn F) (velFn G) t‖ ≤
      2 * (‖A.mul‖ * (‖F‖ * ‖G‖)) * ((weightM t.1 ^ 4)⁻¹ * (weightM t.2.1 ^ 4)⁻¹) := by
  have h : ∀ F G : VelY H, ‖A.mul (velFn F t.1) (velFn G t.2.1)‖ ≤
      ‖A.mul‖ * ((‖F‖ * (weightM t.1 ^ 4)⁻¹) * (‖G‖ * (weightM t.2.1 ^ 4)⁻¹)) := fun F G => by
    refine (norm_mul_le A _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact mul_le_mul (norm_velFn_le_inv F _) (norm_velFn_le_inv G _) (norm_nonneg _)
      ((norm_nonneg _).trans (norm_velFn_le_inv F _))
  refine (norm_add_le _ _).trans ((add_le_add (h F G) (h G F)).trans (le_of_eq ?_))
  ring

lemma norm_symP_swapV_le (A : SpaceAlgebra H) (F G : VelY H) (t : CollV) :
    ‖symP A (velFn F) (velFn G) (swapV t)‖ ≤
      2 * (‖A.mul‖ * (‖F‖ * ‖G‖)) * (weightM t.1 ^ 4)⁻¹ := by
  refine (norm_symP_le A F G (swapV t)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [← mul_inv, ← mul_pow]
  exact inv_anti₀ (pow_pos (weightM_pos t.1) 4)
    (pow_le_pow_left₀ (weightM_pos t.1).le (weight_le_post t.1 t.2.1 t.2.2) 4)

lemma integrable_weakI (A : SpaceAlgebra H) (F G : VelY H) (i : Fin 5) :
    Integrable (weakI A (velFn F) (velFn G) i) collV := by
  set K : ℝ := ‖A.mul‖ * (‖F‖ * ‖G‖)
  have hK : 0 ≤ K := by positivity
  refine integrable_collV (continuous_weakI A F G i)
    (integrable_weightM_mul_halfMaxwellian.const_mul (48 * K)) integrable_weightM_mul_halfMaxwellian
    fun t => ?_
  have h1 : ‖symP A (velFn F) (velFn G) (swapV t) - symP A (velFn F) (velFn G) t‖ ≤
      4 * K * (weightM t.1 ^ 4)⁻¹ := by
    have h2 := norm_symP_swapV_le A F G t
    have h3 := norm_symP_le A F G t
    have h4 : (weightM t.1 ^ 4)⁻¹ * (weightM t.2.1 ^ 4)⁻¹ ≤ (weightM t.1 ^ 4)⁻¹ :=
      mul_le_of_le_one_right (inv_nonneg.mpr (pow_pos (weightM_pos _) 4).le)
        (inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_weightM _)))
    have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2 * K by positivity)
    refine (norm_sub_le _ _).trans ?_
    linarith
  have hw := wK_nonneg t
  have hp1 : 0 ≤ weightM t.1 * halfMaxwellian t.1 := mul_nonneg (weightM_pos _).le (halfMaxwellian_nn _)
  have hp2 : 0 ≤ weightM t.2.1 * halfMaxwellian t.2.1 :=
    mul_nonneg (weightM_pos _).le (halfMaxwellian_nn _)
  have hm := weightM_pos t.1
  rw [weakI, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hw]
  calc wK t * |invBasis i t.1| * ‖symP A (velFn F) (velFn G) (swapV t) - symP A (velFn F) (velFn G) t‖
      ≤ (4 * ((weightM t.1 * halfMaxwellian t.1) * (weightM t.2.1 * halfMaxwellian t.2.1))) *
          (3 * weightM t.1 ^ 2) * (4 * K * (weightM t.1 ^ 4)⁻¹) := by
        gcongr
        · exact wK_le t
        · exact abs_invBasis_le_weight i t.1
    _ = 48 * K * (weightM t.1 * halfMaxwellian t.1) * (weightM t.2.1 * halfMaxwellian t.2.1) *
          (weightM t.1 ^ 2 * (weightM t.1 ^ 4)⁻¹) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (sq_weight_factor_le_one t.1)

lemma integrable_invI (A : SpaceAlgebra H) (F G : VelY H) (i : Fin 5) :
    Integrable (invI A (velFn F) (velFn G) i) collV := by
  set K : ℝ := ‖A.mul‖ * (‖F‖ * ‖G‖)
  have hK : 0 ≤ K := by positivity
  refine integrable_collV (continuous_invI A F G i)
    (integrable_weightM_mul_halfMaxwellian.const_mul (48 * K)) integrable_weightM_mul_halfMaxwellian
    fun t => ?_
  have h1 := norm_symP_le A F G t
  have hw := wK_nonneg t
  have hp1 : 0 ≤ weightM t.1 * halfMaxwellian t.1 := mul_nonneg (weightM_pos _).le (halfMaxwellian_nn _)
  have hp2 : 0 ≤ weightM t.2.1 * halfMaxwellian t.2.1 :=
    mul_nonneg (weightM_pos _).le (halfMaxwellian_nn _)
  have hm := weightM_pos t.1
  have hm' := weightM_pos t.2.1
  have h2 : |invBasis i t.1 + invBasis i t.2.1| ≤ 6 * (weightM t.1 ^ 2 * weightM t.2.1 ^ 2) := by
    refine (abs_add_le _ _).trans ?_
    have e1 := abs_invBasis_le_weight i t.1
    have e2 := abs_invBasis_le_weight i t.2.1
    have e3 : 1 ≤ weightM t.1 ^ 2 := one_le_pow₀ (one_le_weightM _)
    have e4 : 1 ≤ weightM t.2.1 ^ 2 := one_le_pow₀ (one_le_weightM _)
    nlinarith
  have hf1 := sq_weight_factor_le_one t.1
  have hf2 := sq_weight_factor_le_one t.2.1
  rw [invI, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hw]
  calc wK t * |invBasis i t.1 + invBasis i t.2.1| * ‖symP A (velFn F) (velFn G) t‖
      ≤ (4 * ((weightM t.1 * halfMaxwellian t.1) * (weightM t.2.1 * halfMaxwellian t.2.1))) *
          (6 * (weightM t.1 ^ 2 * weightM t.2.1 ^ 2)) *
          (2 * K * ((weightM t.1 ^ 4)⁻¹ * (weightM t.2.1 ^ 4)⁻¹)) := by
        gcongr
        exact wK_le t
    _ = 48 * K * (weightM t.1 * halfMaxwellian t.1) * (weightM t.2.1 * halfMaxwellian t.2.1) *
          ((weightM t.1 ^ 2 * (weightM t.1 ^ 4)⁻¹) * (weightM t.2.1 ^ 2 * (weightM t.2.1 ^ 4)⁻¹)) := by
        ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) 
          ((mul_le_of_le_one_left (by positivity) hf1).trans hf2)

/-! ### The weak form vanishes -/

lemma invI_revV (A : SpaceAlgebra H) (f g : Vec3 → H) (i : Fin 5) (t : CollV) :
    invI A f g i (revV t) = (wK t * (invBasis i t.1 + invBasis i t.2.1)) • symP A f g (swapV t) := by
  rw [invI, wK_revV, symP_revV, ← invBasis_post i t.1 t.2.1 t.2.2]
  rfl

lemma weakI_add_flipV (A : SpaceAlgebra H) (f g : Vec3 → H) (i : Fin 5) (t : CollV) :
    weakI A f g i t + weakI A f g i (flipV t) = invI A f g i (revV t) - invI A f g i t := by
  rw [invI_revV, weakI, weakI, invI, wK_flipV, symP_flipV, symP_swapV_flipV, ← add_smul, ← smul_sub]
  congr 1
  change wK t * invBasis i t.1 + wK t * invBasis i t.2.1 = _
  ring

lemma integral_weakI (A : SpaceAlgebra H) (F G : VelY H) (i : Fin 5) :
    ∫ t, weakI A (velFn F) (velFn G) i t ∂collV = 0 := by
  have hw := integrable_weakI A F G i
  have hi := integrable_invI A F G i
  have h1 := integral_transfer mp_flipV hw
  have h2 := integral_transfer mp_revV hi
  have h3 : ∫ t, (weakI A (velFn F) (velFn G) i t + weakI A (velFn F) (velFn G) i (flipV t)) ∂collV =
      ∫ t, (invI A (velFn F) (velFn G) i (revV t) - invI A (velFn F) (velFn G) i t) ∂collV :=
    integral_congr_ae (ae_of_all _ fun t => weakI_add_flipV A _ _ i t)
  rw [integral_add hw h1.1, integral_sub h2.1 hi, h1.2, h2.2, sub_self, ← two_smul ℝ] at h3
  exact (smul_eq_zero.mp h3).resolve_left two_ne_zero

/-- The collision integral has no component along the invariants. -/
lemma integral_invMode_gammaOp (A : SpaceAlgebra H) (F G : VelY H) (i : Fin 5) :
    ∫ v : Vec3, invMode i v • gammaOp A (velFn F) (velFn G) v = 0 := by
  have h1 : ∀ v : Vec3, invMode i v • gammaOp A (velFn F) (velFn G) v =
      (1 / 2 : ℝ) • ∫ p, weakI A (velFn F) (velFn G) i (v, p) ∂collP := fun v => by
    rw [gammaOp_eq, smul_comm, ← integral_smul]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun p => (weakI_eq A _ _ i (v, p)).symm)
  simp only [h1]
  rw [integral_smul, ← integral_prod _ (integrable_weakI A F G i), integral_weakI, smul_zero]

end HardSphereFluctuations.Proofs.Background.GammaBoundsAux
