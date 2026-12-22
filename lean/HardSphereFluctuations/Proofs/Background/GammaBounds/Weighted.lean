-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Background.GammaBounds.Pointwise
import HardSphereFluctuations.Lemma62.AdjointSpaces

@[expose] public section

/-!
# `λ⁻¹ Γ` as a bounded bilinear map on `Y`
-/

namespace HardSphereFluctuations.Proofs.Background.GammaBoundsAux

open scoped BigOperators ZeroAtInfty
open MeasureTheory Set
open HardSphereFluctuations.Lemma62 (halfMaxwellian)
open HardSphereFluctuations.Lemma62.H3 (continuous_weightM continuous_normSq3 continuous_halfMaxwellian
  halfMaxwellian_nn normSq3_nn integrable_weightM_mul_halfMaxwellian)

attribute [local instance] HardSphereFluctuations.Lemma62.H3.sphere_finite

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-! ### The bound of `Γ` at one velocity -/

/-- `∫ m_* √M_* dv_* dω`. -/
noncomputable def massJ : ℝ := ∫ p : Vec3 × UnitSphere3, weightM p.1 * halfMaxwellian p.1 ∂collP

lemma mw_nonneg (v : Vec3) : 0 ≤ weightM v * halfMaxwellian v :=
  mul_nonneg (weightM_pos v).le (halfMaxwellian_nn v)

lemma massJ_nonneg : 0 ≤ massJ := integral_nonneg fun p => mw_nonneg p.1

lemma integrable_massJ :
    Integrable (fun p : Vec3 × UnitSphere3 => weightM p.1 * halfMaxwellian p.1) collP :=
  integrable_collP ((continuous_weightM.mul continuous_halfMaxwellian).comp continuous_fst)
    integrable_weightM_mul_halfMaxwellian fun p => (Real.norm_of_nonneg (mw_nonneg p.1)).le

/-- The sum of the four products of norms in `Γ(f, g)`, for `F = m⁴ f` and `G = m⁴ g`. -/
noncomputable def pairSum (F G : VelY H) (v : Vec3) (p : Vec3 × UnitSphere3) : ℝ :=
  ‖F (postCollisionV v p.1 (om p.2))‖ * ‖G (postCollisionVStar v p.1 (om p.2))‖ +
    ‖G (postCollisionV v p.1 (om p.2))‖ * ‖F (postCollisionVStar v p.1 (om p.2))‖ +
    ‖F v‖ * ‖G p.1‖ + ‖G v‖ * ‖F p.1‖

lemma weight_factor_nonneg (v : Vec3) : 0 ≤ weightM v * (weightM v ^ 4)⁻¹ :=
  mul_nonneg (weightM_pos v).le (inv_nonneg.mpr (pow_pos (weightM_pos v) 4).le)

lemma weight_factor_le_one (v : Vec3) : weightM v * (weightM v ^ 4)⁻¹ ≤ 1 := by
  rw [← div_eq_mul_inv, div_le_one (pow_pos (weightM_pos v) 4)]
  exact le_self_pow₀ (one_le_weightM v) (by norm_num)

lemma norm_gamI_le (A : SpaceAlgebra H) (F G : VelY H) (v : Vec3) (p : Vec3 × UnitSphere3) {δ : ℝ}
    (hδ : pairSum F G v p ≤ δ) :
    ‖gamI A (velFn F) (velFn G) v p‖ ≤
      4 * ‖A.mul‖ * (weightM v * (weightM v ^ 4)⁻¹) * δ * (weightM p.1 * halfMaxwellian p.1) := by
  have h1 := norm_term_le A v p _ _ (norm_gain_le F G v p.1 p.2)
  have h2 := norm_term_le A v p _ _ (norm_gain_le G F v p.1 p.2)
  have h3 := norm_term_le A v p _ _ (norm_loss_le F G v p.1)
  have h4 := norm_term_le A v p _ _ (norm_loss_le G F v p.1)
  have hsum : ‖gamI A (velFn F) (velFn G) v p‖ ≤ ‖gainI A (velFn F) (velFn G) v p‖ +
      ‖gainI A (velFn G) (velFn F) v p‖ + ‖lossI A (velFn F) (velFn G) v p‖ +
      ‖lossI A (velFn G) (velFn F) v p‖ :=
    (norm_sub_le _ _).trans (add_le_add_left ((norm_sub_le _ _).trans
      (add_le_add_left (norm_add_le _ _) _)) _)
  have hK : 0 ≤ 4 * ‖A.mul‖ * (weightM v * (weightM v ^ 4)⁻¹) :=
    mul_nonneg (by positivity) (weight_factor_nonneg v)
  refine hsum.trans ((add_le_add (add_le_add (add_le_add h1 h2) h3) h4).trans ?_)
  calc _ = 4 * ‖A.mul‖ * (weightM v * (weightM v ^ 4)⁻¹) * pairSum F G v p *
        (weightM p.1 * halfMaxwellian p.1) := by unfold pairSum; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ hK) (mw_nonneg p.1)

lemma norm_gammaOp_le (A : SpaceAlgebra H) (F G : VelY H) (v : Vec3) {δ : ℝ}
    (hδ : ∀ p, pairSum F G v p ≤ δ) :
    ‖gammaOp A (velFn F) (velFn G) v‖ ≤
      2 * ‖A.mul‖ * massJ * (weightM v * (weightM v ^ 4)⁻¹) * δ := by
  have h := norm_integral_le_of_norm_le (integrable_massJ.const_mul _)
    (ae_of_all collP fun p => norm_gamI_le A F G v p (hδ p))
  rw [integral_const_mul] at h
  rw [gammaOp_eq, norm_smul, Real.norm_of_nonneg (by norm_num)]
  refine (mul_le_mul_of_nonneg_left h (by norm_num)).trans (le_of_eq ?_)
  unfold massJ
  ring

omit [InnerProductSpace ℝ H] in
lemma pairSum_le (F G : VelY H) (v : Vec3) (p : Vec3 × UnitSphere3) :
    pairSum F G v p ≤ 4 * (‖F‖ * ‖G‖) := by
  have h : ∀ (F G : VelY H) (x y : Vec3), ‖F x‖ * ‖G y‖ ≤ ‖F‖ * ‖G‖ := fun F G x y =>
    mul_le_mul (norm_apply_le F x) (norm_apply_le G y) (norm_nonneg _) (norm_nonneg _)
  have h1 := h F G (postCollisionV v p.1 (om p.2)) (postCollisionVStar v p.1 (om p.2))
  have h2 := h G F (postCollisionV v p.1 (om p.2)) (postCollisionVStar v p.1 (om p.2))
  have h3 := h F G v p.1
  have h4 := h G F v p.1
  have h5 : ‖G‖ * ‖F‖ = ‖F‖ * ‖G‖ := mul_comm _ _
  unfold pairSum
  linarith

/-! ### Continuity in the velocity -/

/-- A bound of the integrand of `Γ` that does not depend on `v`. -/
lemma norm_gamI_le_uniform (A : SpaceAlgebra H) (F G : VelY H) (v : Vec3) (p : Vec3 × UnitSphere3) :
    ‖gamI A (velFn F) (velFn G) v p‖ ≤
      16 * ‖A.mul‖ * (‖F‖ * ‖G‖) * (weightM p.1 * halfMaxwellian p.1) := by
  have h2 := mw_nonneg p.1
  calc _ ≤ 4 * ‖A.mul‖ * (weightM v * (weightM v ^ 4)⁻¹) * (4 * (‖F‖ * ‖G‖)) *
        (weightM p.1 * halfMaxwellian p.1) := norm_gamI_le A F G v p (pairSum_le F G v p)
    _ = 16 * ‖A.mul‖ * (‖F‖ * ‖G‖) * (weightM p.1 * halfMaxwellian p.1) *
        (weightM v * (weightM v ^ 4)⁻¹) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (weight_factor_le_one v)

lemma continuous_gamI_left (A : SpaceAlgebra H) (F G : VelY H) (p : Vec3 × UnitSphere3) :
    Continuous (fun v => gamI A (velFn F) (velFn G) v p) := by
  have hp : Continuous (fun v : Vec3 => ((v, p) : CollV)) := by fun_prop
  have h := (continuous_gamI A F G).comp hp
  simpa only [Function.comp_def] using h

lemma continuous_integral_gamI (A : SpaceAlgebra H) (F G : VelY H) :
    Continuous (fun v => ∫ p, gamI A (velFn F) (velFn G) v p ∂collP) :=
  continuous_of_dominated (fun v => (integrable_gamI A F G v).aestronglyMeasurable)
    (fun v => ae_of_all _ (norm_gamI_le_uniform A F G v)) (integrable_massJ.const_mul _)
    (ae_of_all _ (continuous_gamI_left A F G))

lemma continuous_gammaOp (A : SpaceAlgebra H) (F G : VelY H) :
    Continuous (gammaOp A (velFn F) (velFn G)) := by
  have hcont := continuous_integral_gamI A F G
  have h : gammaOp A (velFn F) (velFn G) =
      fun v => (1 / 2 : ℝ) • ∫ p, gamI A (velFn F) (velFn G) v p ∂collP :=
    funext fun v => gammaOp_eq A _ _ v
  rw [h]
  exact hcont.const_smul _

/-! ### Vanishing at infinity -/

omit [InnerProductSpace ℝ H] in
lemma exists_tail (F : VelY H) {ε : ℝ} (hε : 0 < ε) : ∃ R : ℝ, ∀ w, R ≤ normSq3 w → ‖F w‖ ≤ ε := by
  have h := NormedAddGroup.tendsto_nhds_zero.mp F.zero_at_infty ε hε
  obtain ⟨K, hK, hsub⟩ := Filter.mem_cocompact.mp h
  obtain ⟨R, hR⟩ := hK.bddAbove_image continuous_normSq3.continuousOn
  refine ⟨R + 1, fun w hw => ?_⟩
  have hwK : w ∈ Kᶜ := fun hmem => by
    have := hR (mem_image_of_mem _ hmem)
    linarith
  exact (hsub hwK).le

lemma eventually_normSq_ge (R : ℝ) : ∀ᶠ v : Vec3 in Filter.cocompact Vec3, R ≤ normSq3 v := by
  filter_upwards [(tendsto_norm_cocompact_atTop (E := Vec3)).eventually_ge_atTop (max R 1)] with v hv
  have h1 : 1 ≤ ‖v‖ := (le_max_right _ _).trans hv
  calc R ≤ ‖v‖ := (le_max_left _ _).trans hv
    _ ≤ ‖v‖ ^ 2 := le_self_pow₀ h1 (by norm_num)
    _ ≤ normSq3 v := sq_norm_le_normSq3 v

lemma mul_small {a b ε N : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hε : 0 ≤ ε) (ha : a ≤ N) (hb : b ≤ N)
    (h : a ≤ ε ∨ b ≤ ε) : a * b ≤ ε * N := by
  rcases h with h | h
  · exact mul_le_mul h hb hb0 hε
  · rw [mul_comm]; exact mul_le_mul h ha ha0 hε

omit [InnerProductSpace ℝ H] in
/-- For large `v` one velocity in each product of `Γ` is large. -/
lemma pairSum_tail (F G : VelY H) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ v, R ≤ normSq3 v → ∀ p, pairSum F G v p ≤ 4 * (ε * (‖F‖ + ‖G‖)) := by
  obtain ⟨R₁, h₁⟩ := exists_tail F hε
  obtain ⟨R₂, h₂⟩ := exists_tail G hε
  refine ⟨2 * max (max R₁ R₂) 0, fun v hv p => ?_⟩
  set R := max (max R₁ R₂) 0
  have hR0 : 0 ≤ R := le_max_right _ _
  have hF : ∀ w, R ≤ normSq3 w → ‖F w‖ ≤ ε := fun w hw =>
    h₁ w (((le_max_left _ _).trans (le_max_left _ _)).trans hw)
  have hG : ∀ w, R ≤ normSq3 w → ‖G w‖ ≤ ε := fun w hw =>
    h₂ w (((le_max_right _ _).trans (le_max_left _ _)).trans hw)
  have hNF : ∀ w, ‖F w‖ ≤ ‖F‖ + ‖G‖ := fun w =>
    (norm_apply_le F w).trans (le_add_of_nonneg_right (norm_nonneg _))
  have hNG : ∀ w, ‖G w‖ ≤ ‖F‖ + ‖G‖ := fun w =>
    (norm_apply_le G w).trans (le_add_of_nonneg_left (norm_nonneg _))
  have hv' : R ≤ normSq3 v := by linarith
  have hpost : R ≤ normSq3 (postCollisionV v p.1 (om p.2)) ∨
      R ≤ normSq3 (postCollisionVStar v p.1 (om p.2)) := by
    by_contra hcon
    push Not at hcon
    linarith [normSq_post v p.1 p.2, normSq3_nn p.1, hcon.1, hcon.2]
  have t1 := mul_small (norm_nonneg _) (norm_nonneg _) hε.le (hNF _) (hNG _)
    (hpost.imp (hF _) (hG _))
  have t2 := mul_small (norm_nonneg _) (norm_nonneg _) hε.le (hNG _) (hNF _)
    (hpost.imp (hG _) (hF _))
  have t3 := mul_small (norm_nonneg _) (norm_nonneg _) hε.le (hNF v) (hNG p.1) (Or.inl (hF v hv'))
  have t4 := mul_small (norm_nonneg _) (norm_nonneg _) hε.le (hNG v) (hNF p.1) (Or.inl (hG v hv'))
  unfold pairSum
  linarith

/-! ### The element `m⁴ λ⁻¹ Γ(f, g)` of `C₀` -/

/-- The function `m⁴ λ⁻¹ Γ(f, g)`. -/
noncomputable def gamW (A : SpaceAlgebra H) (F G : VelY H) (v : Vec3) : H :=
  (weightM v ^ 4 * (collisionFreq v)⁻¹) • gammaOp A (velFn F) (velFn G) v

lemma continuous_gamW (A : SpaceAlgebra H) (F G : VelY H) : Continuous (gamW A F G) :=
  ((continuous_weightM.pow 4).mul (HardSphereFluctuations.Lemma62.Spaces.continuous_collisionFreq.inv₀
    collisionFreq_ne_zero)).smul (continuous_gammaOp A F G)

lemma norm_gamW_le (A : SpaceAlgebra H) {c : ℝ} (hc : 0 < c)
    (hfr : ∀ v : Vec3, c * weightM v ≤ collisionFreq v) (F G : VelY H) (v : Vec3) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ p, pairSum F G v p ≤ δ) : ‖gamW A F G v‖ ≤ 2 * ‖A.mul‖ * massJ * c⁻¹ * δ := by
  have hm := weightM_pos v
  have hl := collisionFreq_pos v
  have hJ := massJ_nonneg
  have hratio : weightM v * (collisionFreq v)⁻¹ ≤ c⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ hl, inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
    exact hfr v
  rw [gamW, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc _ ≤ (weightM v ^ 4 * (collisionFreq v)⁻¹) *
        (2 * ‖A.mul‖ * massJ * (weightM v * (weightM v ^ 4)⁻¹) * δ) :=
        mul_le_mul_of_nonneg_left (norm_gammaOp_le A F G v hδ) (by positivity)
    _ = 2 * ‖A.mul‖ * massJ * (weightM v * (collisionFreq v)⁻¹) * δ := by
        field_simp
    _ ≤ _ := by gcongr

lemma tendsto_gamW (A : SpaceAlgebra H) (F G : VelY H) :
    Filter.Tendsto (gamW A F G) (Filter.cocompact Vec3) (nhds 0) := by
  obtain ⟨c, hc, hfr⟩ := collisionFreq_lower
  refine NormedAddGroup.tendsto_nhds_zero.mpr fun η hη => ?_
  have hJ := massJ_nonneg
  set K : ℝ := 2 * ‖A.mul‖ * massJ * c⁻¹ * (4 * (‖F‖ + ‖G‖)) with hK
  have hK0 : 0 ≤ K := by positivity
  obtain ⟨R, hR⟩ := pairSum_tail F G (ε := η / (K + 1)) (by positivity)
  filter_upwards [eventually_normSq_ge R] with v hv
  refine (norm_gamW_le A hc hfr F G v (by positivity) (hR v hv)).trans_lt ?_
  calc _ = K * (η / (K + 1)) := by rw [hK]; ring
    _ < (K + 1) * (η / (K + 1)) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
    _ = η := by field_simp

/-- The element of `Y` that stands for `λ⁻¹ Γ(f, g)`. -/
noncomputable def gamY (A : SpaceAlgebra H) (F G : VelY H) : VelY H :=
  VelY.mk (gamW A F G) (continuous_gamW A F G) (tendsto_gamW A F G)

lemma velFn_gamY (A : SpaceAlgebra H) (F G : VelY H) (v : Vec3) :
    velFn (gamY A F G) v = (collisionFreq v)⁻¹ • gammaOp A (velFn F) (velFn G) v := by
  rw [velFn, gamY, VelY.mk_apply, gamW, smul_smul, inv_mul_cancel_left₀ (pow_pos (weightM_pos v) 4).ne']

lemma gamY_add_left (A : SpaceAlgebra H) (F₁ F₂ G : VelY H) :
    gamY A (F₁ + F₂) G = gamY A F₁ G + gamY A F₂ G :=
  velFn_ext fun v => by rw [velFn_add]; simp only [velFn_gamY, gammaOp_add_left, smul_add]

lemma gamY_smul_left (A : SpaceAlgebra H) (c : ℝ) (F G : VelY H) :
    gamY A (c • F) G = c • gamY A F G :=
  velFn_ext fun v => by rw [velFn_smul]; simp only [velFn_gamY, gammaOp_smul_left, smul_comm c]

lemma gamY_comm (A : SpaceAlgebra H) (F G : VelY H) : gamY A F G = gamY A G F :=
  velFn_ext fun v => by simp only [velFn_gamY]; rw [gammaOp_swap]

lemma gamY_add_right (A : SpaceAlgebra H) (F G₁ G₂ : VelY H) :
    gamY A F (G₁ + G₂) = gamY A F G₁ + gamY A F G₂ := by
  rw [gamY_comm, gamY_add_left, gamY_comm A G₁, gamY_comm A G₂]

lemma gamY_smul_right (A : SpaceAlgebra H) (c : ℝ) (F G : VelY H) :
    gamY A F (c • G) = c • gamY A F G := by
  rw [gamY_comm, gamY_smul_left, gamY_comm A G]

lemma norm_gamY_le (A : SpaceAlgebra H) : ∃ C : ℝ, ∀ F G : VelY H, ‖gamY A F G‖ ≤ C * ‖F‖ * ‖G‖ := by
  obtain ⟨c, hc, hfr⟩ := collisionFreq_lower
  have hJ := massJ_nonneg
  refine ⟨2 * ‖A.mul‖ * massJ * c⁻¹ * 4, fun F G => (VelY.norm_le (by positivity)).mpr fun v => ?_⟩
  refine (norm_gamW_le A hc hfr F G v (by positivity) (pairSum_le F G v)).trans (le_of_eq ?_)
  ring

/-- `λ⁻¹ Γ` is a bounded bilinear map on `Y`. -/
lemma exists_gamma_bilinear (A : SpaceAlgebra H) : ∃ B : VelY H →L[ℝ] VelY H →L[ℝ] VelY H,
    ∀ (F G : VelY H) (v : Vec3),
      gammaOp A (velFn F) (velFn G) v = collisionFreq v • velFn (B F G) v := by
  obtain ⟨C, hC⟩ := norm_gamY_le A
  obtain ⟨L, hL⟩ : ∃ L : VelY H →ₗ[ℝ] VelY H →ₗ[ℝ] VelY H, ∀ F G, L F G = gamY A F G :=
    ⟨LinearMap.mk₂ ℝ (gamY A) (gamY_add_left A) (gamY_smul_left A) (gamY_add_right A)
      (gamY_smul_right A), fun _ _ => rfl⟩
  have hC' : ∀ F G, ‖L F G‖ ≤ C * ‖F‖ * ‖G‖ := fun F G => by rw [hL]; exact hC F G
  refine ⟨L.mkContinuous₂ C hC', fun F G v => ?_⟩
  rw [LinearMap.mkContinuous₂_apply, hL, velFn_gamY, smul_inv_smul₀ (collisionFreq_ne_zero v)]

end HardSphereFluctuations.Proofs.Background.GammaBoundsAux
