-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.AdjointOperators_Coll
import HardSphereFluctuations.Lemma62.H2
import HardSphereFluctuations.Lemma62.H2_Basic
import HardSphereFluctuations.Lemma62.H2_Proj
import HardSphereFluctuations.Proofs.OperatorAndBackground
import Mathlib.Tactic

@[expose] public section

/-!
Collision invariants are annihilated by the collision forms, `L` is orthogonal to
them in `L²(M)`, and the resulting coercivity of the forms of `L` on `V_M` and `V_ϖ`.
-/

namespace HardSphereFluctuations.Lemma62.Operators

open scoped BigOperators ENNReal Topology
open MeasureTheory Set Filter HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Spaces
open HardSphereFluctuations.Lemma62.H3 (CollT collM swapT exchT mp_swapT mp_exchT)

/-! ### Collision invariants -/

lemma proj_is_invariant (f : Vec3 → ℝ) :
    ∃ (α d : ℝ) (b : Vec3), projInvariants f = collisionInvariant α b d := by
  have h6 : Real.sqrt 6 ≠ 0 := by positivity
  refine ⟨cf f 0 + cf f 4 * (2 / Real.sqrt 6), cf f 4 * (2 / Real.sqrt 6),
    ![cf f 1, cf f 2, cf f 3], ?_⟩
  funext v
  rw [proj_eq_comb]
  have e0 : invBasis 0 v = 1 := rfl
  have e1 : invBasis 1 v = v 0 := rfl
  have e2 : invBasis 2 v = v 1 := rfl
  have e3 : invBasis 3 v = v 2 := rfl
  simp only [Fin.sum_univ_five, e0, e1, e2, e3, H2.invBasis_four]
  unfold invBasisE collisionInvariant energyMode
  simp only [dot3, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp
  ring

lemma pairDiff_proj (f : Vec3 → ℝ) (v w ω : Vec3) (hω : normSq3 ω = 1) :
    pairDiff (projInvariants f) v w ω = 0 := by
  obtain ⟨α, d, b, h⟩ := proj_is_invariant f
  rw [h]
  exact (Proofs.elastic_collision_invariants_proof v w ω hω).2.2.2.2 α d b

lemma pdT_proj (U : Vec3 → Vec3 → ℝ) (t : CollT) : pdT (projInvariantsXV U) t = 0 :=
  pairDiff_proj (U t.1.1) _ _ _ (om_sq t)

/-- Curried form of a phase-space function. -/
def cur (u : Vec3 × Vec3 → ℝ) (x v : Vec3) : ℝ := u (x, v)

lemma rep_self {W : Vec3 → ℝ} (u : HW W) : (u : Vec3 × Vec3 → ℝ) =ᵐ[phM]
    fun p => cur u p.1 p.2 := ae_of_all _ fun _ => rfl

lemma DL_PL {W : Vec3 → ℝ} (hW : CollW W) (u : VW W) : DL hW (PL hW.nice hW.nice u) = 0 := by
  refine Lp.ext ?_
  filter_upwards [DL_coe_of hW (PL_coe_of hW.nice hW.nice (rep_self u)), Lp.coeFn_zero ℝ 2 collM]
    with t h1 h2
  rw [h1, h2, pdT_proj, mul_zero]; rfl

lemma DL_QL {W : Vec3 → ℝ} (hW : CollW W) (u : VW W) : DL hW (QL hW.nice u) = DL hW u := by
  rw [QL_apply, map_sub, DL_PL, sub_zero]

lemma pF_QL {W : Vec3 → ℝ} (hW : CollW W) {G : ℝ} {g : Vec3 → Vec3 → ℝ} (hg : GB G g) (u w : VW W) :
    pF hW hg (QL hW.nice u) w = pF hW hg u w := by
  unfold pF; rw [innerB_apply, innerB_apply, DL_QL]

lemma lF_QL {W : Vec3 → ℝ} (hW : CollW W) (u w : VW W) :
    lF hW (QL hW.nice u) w = lF hW u w := by
  rw [lF_apply, lF_apply, pF_QL]

/-! ### Reflection of the collision parameter -/

/-- `ω ↦ -ω`. -/
noncomputable def negS (ω : UnitSphere3) : UnitSphere3 :=
  ⟨-ω.1, by simp [mem_sphere_zero_iff_norm.mp ω.2]⟩

open scoped Pointwise in
lemma mp_negS : MeasurePreserving negS sphereMeasure3 sphereMeasure3 := by
  have hmeas : Measurable negS := (measurable_neg.comp measurable_subtype_coe).subtype_mk
  refine ⟨hmeas, ?_⟩
  unfold sphereMeasure3
  ext s hs
  rw [Measure.map_apply hmeas hs,
    Measure.toSphere_apply' _ (hmeas hs), Measure.toSphere_apply' _ hs]
  congr 1
  have hpre : Set.Ioo (0 : ℝ) 1 • (Subtype.val '' (negS ⁻¹' s)) =
      Neg.neg ⁻¹' (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
    ext x
    simp only [Set.mem_smul, Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨r, hr, _, ⟨ω, hω, rfl⟩, rfl⟩
      exact ⟨r, hr, -ω.1, ⟨negS ω, hω, rfl⟩, by simp [smul_neg]⟩
    · rintro ⟨r, hr, y, ⟨ω, hω, rfl⟩, hrx⟩
      refine ⟨r, hr, -ω.1, ⟨negS ω, ?_, rfl⟩, ?_⟩
      · have : negS (negS ω) = ω := Subtype.ext (neg_neg ω.1)
        rwa [this]
      · rw [smul_neg, hrx, neg_neg]
  rw [hpre]
  exact Measure.measure_preimage_neg volume _

/-- `ω ↦ -ω` on the collision space. -/
noncomputable def negT (t : CollT) : CollT := (t.1, (t.2.1, negS t.2.2))

lemma mp_negT : MeasurePreserving negT collM collM := by
  have := H3.sphere_finite
  exact (MeasurePreserving.id phM).prod ((MeasurePreserving.id (volume : Measure Vec3)).prod mp_negS)

lemma om_negT (t : CollT) (i : Fin 3) : om (negT t) i = -(om t i) := rfl

/-- `M M_* B Δu`. -/
noncomputable def psiT (U : Vec3 → Vec3 → ℝ) (t : CollT) : ℝ :=
  unitMaxwellian t.1.2 * unitMaxwellian t.2.1 * Bk t * pdT U t

lemma psiT_exch (U : Vec3 → Vec3 → ℝ) (t : CollT) : psiT U (negT (exchT t)) = psiT U t := by
  have hB : Bk (negT (exchT t)) = Bk t := by
    change max 0 (dot3 (sub3 t.2.1 t.1.2) (om (negT (exchT t)))) = max 0 (dot3 (sub3 t.1.2 t.2.1) (om t))
    congr 1
    simp only [dot3, sub3, Fin.sum_univ_three]
    change (t.2.1 0 - t.1.2 0) * -(om t 0) + (t.2.1 1 - t.1.2 1) * -(om t 1) +
      (t.2.1 2 - t.1.2 2) * -(om t 2) = _
    ring
  have e1 : postCollisionV t.2.1 t.1.2 (om (negT (exchT t))) = postCollisionVStar t.1.2 t.2.1 (om t) := by
    funext i
    simp only [postCollisionV, postCollisionVStar, dot3, sub3, Fin.sum_univ_three]
    change t.2.1 i - ((t.2.1 0 - t.1.2 0) * -(om t 0) + (t.2.1 1 - t.1.2 1) * -(om t 1) +
      (t.2.1 2 - t.1.2 2) * -(om t 2)) * -(om t i) = _
    ring
  have e2 : postCollisionVStar t.2.1 t.1.2 (om (negT (exchT t))) = postCollisionV t.1.2 t.2.1 (om t) := by
    funext i
    simp only [postCollisionV, postCollisionVStar, dot3, sub3, Fin.sum_univ_three]
    change t.1.2 i + ((t.2.1 0 - t.1.2 0) * -(om t 0) + (t.2.1 1 - t.1.2 1) * -(om t 1) +
      (t.2.1 2 - t.1.2 2) * -(om t 2)) * -(om t i) = _
    ring
  have hP : pdT U (negT (exchT t)) = pdT U t := by
    change U t.1.1 (postCollisionV t.2.1 t.1.2 (om (negT (exchT t)))) +
      U t.1.1 (postCollisionVStar t.2.1 t.1.2 (om (negT (exchT t)))) - U t.1.1 t.2.1 - U t.1.1 t.1.2 =
      U t.1.1 (postCollisionV t.1.2 t.2.1 (om t)) +
      U t.1.1 (postCollisionVStar t.1.2 t.2.1 (om t)) - U t.1.1 t.1.2 - U t.1.1 t.2.1
    rw [e1, e2]; ring
  unfold psiT
  rw [hB, hP]
  change unitMaxwellian t.2.1 * unitMaxwellian t.1.2 * Bk t * pdT U t = _
  ring

lemma psiT_swap (U : Vec3 → Vec3 → ℝ) (t : CollT) : psiT U (negT (swapT t)) = -psiT U t := by
  obtain ⟨_, hen, hv, hs, _⟩ := Proofs.elastic_collision_invariants_proof t.1.2 t.2.1 (om t) (om_sq t)
  have hω : om t 0 * om t 0 + om t 1 * om t 1 + om t 2 * om t 2 = 1 := by
    simpa [normSq3, dot3, Fin.sum_univ_three] using om_sq t
  set v' := postCollisionV t.1.2 t.2.1 (om t) with hv'
  set w' := postCollisionVStar t.1.2 t.2.1 (om t) with hw'
  have hB : Bk (negT (swapT t)) = Bk t := by
    change max 0 (dot3 (sub3 v' w') (om (negT (swapT t)))) = max 0 (dot3 (sub3 t.1.2 t.2.1) (om t))
    congr 1
    simp only [hv', hw', postCollisionV, postCollisionVStar, dot3, sub3, Fin.sum_univ_three]
    change _ * -(om t 0) + _ * -(om t 1) + _ * -(om t 2) = _
    linear_combination 2 * ((t.1.2 0 - t.2.1 0) * om t 0 + (t.1.2 1 - t.2.1 1) * om t 1 +
      (t.1.2 2 - t.2.1 2) * om t 2) * hω
  have e1 : postCollisionV v' w' (om (negT (swapT t))) = t.1.2 := by
    rw [← hv]
    funext i
    simp only [postCollisionV, dot3, sub3, Fin.sum_univ_three]
    change v' i - ((v' 0 - w' 0) * -(om t 0) + (v' 1 - w' 1) * -(om t 1) +
      (v' 2 - w' 2) * -(om t 2)) * -(om t i) = _
    ring
  have e2 : postCollisionVStar v' w' (om (negT (swapT t))) = t.2.1 := by
    rw [← hs]
    funext i
    simp only [postCollisionVStar, dot3, sub3, Fin.sum_univ_three]
    change w' i + ((v' 0 - w' 0) * -(om t 0) + (v' 1 - w' 1) * -(om t 1) +
      (v' 2 - w' 2) * -(om t 2)) * -(om t i) = _
    ring
  have hP : pdT U (negT (swapT t)) = -pdT U t := by
    change U t.1.1 (postCollisionV v' w' (om (negT (swapT t)))) +
      U t.1.1 (postCollisionVStar v' w' (om (negT (swapT t)))) - U t.1.1 v' - U t.1.1 w' =
      -(U t.1.1 v' + U t.1.1 w' - U t.1.1 t.1.2 - U t.1.1 t.2.1)
    rw [e1, e2]; ring
  have hM : unitMaxwellian v' * unitMaxwellian w' = unitMaxwellian t.1.2 * unitMaxwellian t.2.1 :=
    M_mul_inv _ _ _ _ hen
  unfold psiT
  rw [hB, hP]
  change unitMaxwellian v' * unitMaxwellian w' * Bk t * -pdT U t = _
  rw [hM]; ring

lemma sum_four {A B C D : CollT → ℝ} (hA : Integrable A collM) (hB : Integrable B collM)
    (hC : Integrable C collM) (hD : Integrable D collM) (h : ∀ t, A t + B t + C t + D t = 0) :
    ∫ t, A t ∂collM + ∫ t, B t ∂collM + ∫ t, C t ∂collM + ∫ t, D t ∂collM = 0 := by
  have i2 : Integrable (fun t => A t + B t) collM := hA.add hB
  have i3 : Integrable (fun t => A t + B t + C t) collM := i2.add hC
  rw [← integral_add hA hB, ← integral_add i2 hC, ← integral_add i3 hD]
  exact integral_eq_zero_of_ae (ae_of_all _ h)

/-- Symmetrization: `∫ M M_* B Δu r = 0` for a fibrewise collision invariant `r`. -/
lemma psiT_orth (U R : Vec3 → Vec3 → ℝ) (hR : ∀ t, pdT R t = 0)
    (hI : Integrable (fun t : CollT => psiT U t * R t.1.1 t.1.2) collM) :
    ∫ t : CollT, psiT U t * R t.1.1 t.1.2 ∂collM = 0 := by
  have hσ1 : MeasurePreserving (fun t => negT (exchT t)) collM collM := mp_negT.comp mp_exchT
  have hσ2 : MeasurePreserving (fun t => negT (swapT t)) collM collM := mp_negT.comp mp_swapT
  have key : ∀ {σ : CollT → CollT} (_ : MeasurePreserving σ collM collM) {f : CollT → ℝ}
      (_ : Integrable f collM), Integrable (fun t => f (σ t)) collM ∧
        ∫ t, f (σ t) ∂collM = ∫ t, f t ∂collM := by
    intro σ hσ f hf
    refine ⟨hσ.integrable_comp_of_integrable hf, ?_⟩
    have h3 := integral_map (μ := collM) hσ.measurable.aemeasurable (f := f)
      (by rw [hσ.map_eq]; exact hf.aestronglyMeasurable)
    rw [hσ.map_eq] at h3
    exact h3.symm
  obtain ⟨i1, e1⟩ := key hσ1 hI
  obtain ⟨i2, e2⟩ := key hσ2 hI
  obtain ⟨i3, e3⟩ := key hσ2 i1
  set I := ∫ t : CollT, psiT U t * R t.1.1 t.1.2 ∂collM with hIdef
  have hsum := sum_four hI i1 i2 i3 fun t => by
    have h1 := hR t
    simp only [psiT_exch, psiT_swap]
    change psiT U t * R t.1.1 t.1.2 + psiT U t * R t.1.1 t.2.1 +
      -psiT U t * R t.1.1 (postCollisionV t.1.2 t.2.1 (om t)) +
      -psiT U t * R t.1.1 (postCollisionVStar t.1.2 t.2.1 (om t)) = 0
    unfold pdT pairDiff at h1
    linear_combination (-psiT U t) * h1
  rw [e1, e2, e3, e1] at hsum
  linarith

lemma lF_M_PL (u w : VW unitMaxwellian) :
    lF collW_M u (PL collW_M.nice collW_M.nice w) = 0 := by
  have hV := PL_coe_of collW_M.nice collW_M.nice (rep_self w)
  obtain ⟨h1, h2⟩ := pF_eq collW_M (Classical.choose_spec gb_half) (rep_self u) hV
  have e : fW unitMaxwellian (fun _ => halfMaxwellian) (cur u)
      (projInvariantsXV (cur w)) =
      fun t : CollT => psiT (cur u) t * projInvariantsXV (cur w) t.1.1 t.1.2 := by
    funext t
    unfold fW psiT
    rw [← halfMaxwellian_sq t.2.1]; ring
  rw [e] at h1 h2
  rw [lF_apply, h2, psiT_orth _ _ (pdT_proj _) h1, neg_zero]

/-! ### Coercivity -/

lemma phV_eq {W : Vec3 → ℝ} (hW : CollW W) (u : VW W) {U : Vec3 → Vec3 → ℝ}
    (hU : (u : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => U p.1 p.2) :
    Integrable (fun p : Vec3 × Vec3 => collisionFreq p.2 * W p.2 * U p.1 p.2 ^ 2) phM ∧
    ‖u‖ ^ 2 = ∫ p : Vec3 × Vec3, collisionFreq p.2 * W p.2 * U p.1 p.2 ^ 2 ∂phM := by
  have hae : (fun p : Vec3 × Vec3 => collisionFreq p.2 * W p.2 * (u : Vec3 × Vec3 → ℝ) p ^ 2) =ᵐ[phM]
      fun p => collisionFreq p.2 * W p.2 * U p.1 p.2 ^ 2 := by
    filter_upwards [hU] with p hp
    rw [hp]
  exact ⟨(integrable_sq_rep hW.nice.cont hW.nice.pos u).congr hae,
    (norm_sq_HW hW.nice.cont hW.nice.pos u).trans (integral_congr_ae hae)⟩

/-- Coercivity of the form of `L` on `V_M` modulo collision invariants. -/
lemma lF_M_coercive : ∃ b : ℝ, 0 < b ∧ ∀ u : VW unitMaxwellian,
    b * ‖QL collW_M.nice u‖ ^ 2 ≤ lF collW_M u u := by
  obtain ⟨b, hb, hco⟩ := H2.collision_operator_HM_coercive
  refine ⟨b, hb, fun u => ?_⟩
  set q := QL collW_M.nice u with hq
  have hsplit : lF collW_M u u = lF collW_M q q := by
    have e : u = q + PL collW_M.nice collW_M.nice u := by rw [hq, QL_apply, sub_add_cancel]
    calc lF collW_M u u = lF collW_M q u := (lF_QL collW_M u u).symm
      _ = lF collW_M q (q + PL collW_M.nice collW_M.nice u) := by rw [← e]
      _ = _ := by rw [map_add, lF_M_PL, add_zero]
  rw [hsplit]
  set U : Vec3 → Vec3 → ℝ := cur u with hU
  have hum : Measurable (Function.uncurry U) := measurable_rep u
  have hrep : (q : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => projOrthXV U p.1 p.2 :=
    QL_coe_of collW_M.nice (rep_self u)
  have hQm : Measurable (Function.uncurry (projOrthXV U)) :=
    hum.sub (H2.measurable_projInvariantsXV hum)
  obtain ⟨hI, hn⟩ := phV_eq collW_M q hrep
  obtain ⟨hLI, hL⟩ := lF_phase collW_M hrep hrep
  rw [hn, ← hL, integral_prod _ hI, integral_prod _ hLI, ← integral_const_mul]
  refine integral_mono_ae (hI.integral_prod_left.const_mul b) hLI.integral_prod_left ?_
  filter_upwards [hI.prod_right_ae, ae_fibre_basis collW_M.nice u] with x h1 h2
  exact hco (projOrthXV U x) (hQm.comp measurable_prodMk_left) h1 (proj_projOrth h2)

/-- Coercivity of the form of `L` on `V_ϖ` modulo `H_M`. -/
lemma lF_h_coercive : ∃ C : ℝ, 0 < C ∧ ∀ q : VW halfMaxwellian,
    1 / 2 * ‖q‖ ^ 2 - C * ∫ p, unitMaxwellian p.2 * (q : Vec3 × Vec3 → ℝ) p ^ 2 ∂phM ≤
      lF collW_h q q := by
  obtain ⟨C, hC, hco⟩ := H2.collision_operator_Hvarpi_coercive
  refine ⟨C, hC, fun q => ?_⟩
  have hrep := rep_self q
  have hqm : Measurable (q : Vec3 × Vec3 → ℝ) := measurable_rep q
  obtain ⟨hI, hn⟩ := phV_eq collW_h q hrep
  obtain ⟨hLI, hL⟩ := lF_phase collW_h hrep hrep
  have hIM : Integrable (fun p : Vec3 × Vec3 => unitMaxwellian p.2 * (q : Vec3 × Vec3 → ℝ) p ^ 2) phM := by
    obtain ⟨c₁, hc₁, hF⟩ := collisionFreq_lower_bound
    refine (hI.const_mul c₁⁻¹).mono' ((measurable_weight continuous_unitMaxwellian).mul
      (hqm.pow_const 2)).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    have hM := unitMaxwellian_pos p.2
    rw [Real.norm_of_nonneg (by positivity), inv_mul_eq_div, le_div_iff₀ hc₁]
    have h1 := mul_le_mul (hF p.2) (unitMaxwellian_le_halfMaxwellian p.2) hM.le (collisionFreq_pos _).le
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ((q : Vec3 × Vec3 → ℝ) p))
    calc _ = c₁ * unitMaxwellian p.2 * (q : Vec3 × Vec3 → ℝ) p ^ 2 := by ring
      _ ≤ _ := h2
  have i1 := hI.integral_prod_left
  have i2 := hIM.integral_prod_left
  rw [hn, ← hL, integral_prod _ hI, integral_prod _ hLI, integral_prod _ hIM, ← integral_const_mul,
    ← integral_const_mul, ← integral_sub (i1.const_mul _) (i2.const_mul _)]
  refine integral_mono_ae ((i1.const_mul _).sub (i2.const_mul _)) hLI.integral_prod_left ?_
  filter_upwards [hI.prod_right_ae] with x h1
  exact hco (cur q x) (hqm.comp measurable_prodMk_left) h1

end HardSphereFluctuations.Lemma62.Operators
