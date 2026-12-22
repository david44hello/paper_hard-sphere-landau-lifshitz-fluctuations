-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Background.Setting
public import HardSphereFluctuations.Lemma62.H3_Collision
import HardSphereFluctuations.Proofs.OperatorAndBackground
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

@[expose] public section

/-!
# The collision space `(v, (v_*, ω))`

The collision map and the particle exchange preserve `dv dv_* dω`. Bounds of the hard-sphere kernel by the
velocity weights, and integrability of continuous functions with a product bound.
-/

namespace HardSphereFluctuations.Proofs.Background.GammaBoundsAux

open scoped BigOperators ZeroAtInfty
open MeasureTheory Set
open HardSphereFluctuations.Lemma62 (halfMaxwellian)
open HardSphereFluctuations.Lemma62.H3 (CollT swapT continuous_swapT continuous_dotω mp_collisionSwap
  sphere_normSq normSq3_nn continuous_weightM continuous_halfMaxwellian halfMaxwellian_nn
  halfMaxwellian_le_one integrable_weightM_mul_halfMaxwellian)

attribute [local instance] HardSphereFluctuations.Lemma62.H3.sphere_finite

/-! ### The space, the measure and the maps -/

/-- Collision space with coordinates `(v, (v_*, ω))`. -/
abbrev CollV := Vec3 × (Vec3 × UnitSphere3)

/-- The measure `dv_* dω`. -/
noncomputable abbrev collP : Measure (Vec3 × UnitSphere3) := (volume : Measure Vec3).prod sphereMeasure3

/-- The measure `dv dv_* dω`. -/
noncomputable abbrev collV : Measure CollV := (volume : Measure Vec3).prod collP

/-- The vector in `ℝ³` of a point of the sphere. -/
abbrev om (ω : UnitSphere3) : Vec3 := WithLp.ofLp ω.1

/-- The collision map `(v, v_*) ↦ (v', v_*')`. -/
def swapV (t : CollV) : CollV :=
  (postCollisionV t.1 t.2.1 (om t.2.2), (postCollisionVStar t.1 t.2.1 (om t.2.2), t.2.2))

/-- The particle exchange `(v, v_*) ↦ (v_*, v)`. -/
def exchV (t : CollV) : CollV := (t.2.1, (t.1, t.2.2))

/-- The kernel `|(v - v_*) · ω|`. -/
noncomputable def absDot (t : CollV) : ℝ := |dot3 (sub3 t.1 t.2.1) (om t.2.2)|

lemma continuous_toT : Continuous (fun t : CollV => (((0, t.1), t.2) : CollT)) := by fun_prop

lemma continuous_postV :
    Continuous (fun t : CollV => postCollisionV t.1 t.2.1 (om t.2.2)) :=
  continuous_snd.comp (continuous_fst.comp (continuous_swapT.comp continuous_toT))

lemma continuous_postVStar :
    Continuous (fun t : CollV => postCollisionVStar t.1 t.2.1 (om t.2.2)) :=
  continuous_fst.comp (continuous_snd.comp (continuous_swapT.comp continuous_toT))

lemma continuous_dotV : Continuous (fun t : CollV => dot3 (sub3 t.1 t.2.1) (om t.2.2)) :=
  continuous_dotω.comp continuous_toT

lemma continuous_kernelV : Continuous (fun t : CollV => collisionKernelB t.1 t.2.1 (om t.2.2)) :=
  continuous_const.max continuous_dotV

lemma continuous_absDot : Continuous absDot := continuous_dotV.abs

lemma continuous_swapV : Continuous swapV :=
  continuous_postV.prodMk (continuous_postVStar.prodMk (continuous_snd.comp continuous_snd))

lemma mp_reorderV : MeasurePreserving
    (fun t : CollV => ((t.2.2, (t.1, t.2.1)) : UnitSphere3 × (Vec3 × Vec3))) collV
    (sphereMeasure3.prod ((volume : Measure Vec3).prod (volume : Measure Vec3))) := by
  have h2 := (measurePreserving_prodAssoc (volume : Measure Vec3) (volume : Measure Vec3)
    sphereMeasure3).symm MeasurableEquiv.prodAssoc
  have h3 := Measure.measurePreserving_swap
    (μ := (volume : Measure Vec3).prod (volume : Measure Vec3)) (ν := sphereMeasure3)
  exact h3.comp h2

lemma mp_reorderV_inv : MeasurePreserving
    (fun q : UnitSphere3 × (Vec3 × Vec3) => ((q.2.1, (q.2.2, q.1)) : CollV))
    (sphereMeasure3.prod ((volume : Measure Vec3).prod (volume : Measure Vec3))) collV := by
  have h2 := measurePreserving_prodAssoc (volume : Measure Vec3) (volume : Measure Vec3) sphereMeasure3
  have h3 := Measure.measurePreserving_swap
    (μ := sphereMeasure3) (ν := (volume : Measure Vec3).prod (volume : Measure Vec3))
  exact h2.comp h3

lemma mp_exchV : MeasurePreserving exchV collV collV := by
  have h1 := Measure.measurePreserving_swap (μ := (volume : Measure Vec3)) (ν := (volume : Measure Vec3))
  exact mp_reorderV_inv.comp (((MeasurePreserving.id sphereMeasure3).prod h1).comp mp_reorderV)

lemma mp_swapV : MeasurePreserving swapV collV collV := by
  have hmeas : Measurable (Function.uncurry fun (ω : UnitSphere3) (q : Vec3 × Vec3) =>
      collisionSwap (WithLp.ofLp ω.1) q) := by
    have hmap : Continuous (fun p : UnitSphere3 × (Vec3 × Vec3) =>
        ((p.2.1, (p.2.2, p.1)) : CollV)) := by fun_prop
    exact ((continuous_postV.comp hmap).prodMk (continuous_postVStar.comp hmap)).measurable
  have hskew : MeasurePreserving
      (fun p : UnitSphere3 × (Vec3 × Vec3) => (p.1, collisionSwap (WithLp.ofLp p.1.1) p.2))
      (sphereMeasure3.prod ((volume : Measure Vec3).prod (volume : Measure Vec3)))
      (sphereMeasure3.prod ((volume : Measure Vec3).prod (volume : Measure Vec3))) :=
    MeasurePreserving.skew_product (MeasurePreserving.id _) hmeas
      (ae_of_all _ fun ω => (mp_collisionSwap ω).map_eq)
  exact mp_reorderV_inv.comp (hskew.comp mp_reorderV)

/-- Integrals do not change under a measure-preserving map of the collision space. -/
lemma integral_transfer {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Θ : CollV → CollV}
    (hΘ : MeasurePreserving Θ collV collV) {φ : CollV → E} (hφ : Integrable φ collV) :
    Integrable (fun t => φ (Θ t)) collV ∧ ∫ t, φ (Θ t) ∂collV = ∫ t, φ t ∂collV := by
  refine ⟨(hΘ.integrable_comp hφ.aestronglyMeasurable).mpr hφ, ?_⟩
  have h := integral_map (μ := collV) hΘ.measurable.aemeasurable (f := φ)
    (by rw [hΘ.map_eq]; exact hφ.aestronglyMeasurable)
  rw [hΘ.map_eq] at h
  exact h.symm

/-! ### The kernel -/

lemma dot_post (v w : Vec3) (ω : UnitSphere3) :
    dot3 (sub3 (postCollisionV v w (om ω)) (postCollisionVStar v w (om ω))) (om ω) =
      -dot3 (sub3 v w) (om ω) := by
  have hω : om ω 0 * om ω 0 + om ω 1 * om ω 1 + om ω 2 * om ω 2 = 1 := by
    simpa [normSq3, dot3, Fin.sum_univ_three] using sphere_normSq ω
  simp only [postCollisionV, postCollisionVStar, dot3, sub3, Fin.sum_univ_three]
  linear_combination -2 * ((v 0 - w 0) * om ω 0 + (v 1 - w 1) * om ω 1 + (v 2 - w 2) * om ω 2) * hω

lemma dot_exch (v w ω : Vec3) : dot3 (sub3 w v) ω = -dot3 (sub3 v w) ω := by
  simp only [dot3, sub3, Fin.sum_univ_three]; ring

lemma absDot_nonneg (t : CollV) : 0 ≤ absDot t := abs_nonneg _

lemma absDot_swapV (t : CollV) : absDot (swapV t) = absDot t := by
  unfold absDot swapV
  dsimp only
  rw [dot_post, abs_neg]

lemma absDot_exchV (t : CollV) : absDot (exchV t) = absDot t := by
  unfold absDot exchV
  dsimp only
  rw [dot_exch, abs_neg]

lemma kernelB_nonneg (v w ω : Vec3) : 0 ≤ collisionKernelB v w ω := le_max_left _ _

lemma kernelB_le_absDot (t : CollV) : collisionKernelB t.1 t.2.1 (om t.2.2) ≤ absDot t :=
  max_le (abs_nonneg _) (le_abs_self _)

lemma absDot_le_add (t : CollV) : absDot t ≤ 2 * (weightM t.1 + weightM t.2.1) := by
  obtain ⟨v, w, ω⟩ := t
  have hω : om ω 0 * om ω 0 + om ω 1 * om ω 1 + om ω 2 * om ω 2 = 1 := by
    simpa [normSq3, dot3, Fin.sum_univ_three] using sphere_normSq ω
  have hv := one_le_weightM v
  have hw := one_le_weightM w
  have hsq1 : weightM v ^ 2 = 1 + normSq3 v := Real.sq_sqrt (by linarith [normSq3_nn v])
  have hsq2 : weightM w ^ 2 = 1 + normSq3 w := Real.sq_sqrt (by linarith [normSq3_nn w])
  have hcs : (dot3 (sub3 v w) (om ω)) ^ 2 ≤ normSq3 (sub3 v w) := by
    have h : (dot3 (sub3 v w) (om ω)) ^ 2 ≤
        normSq3 (sub3 v w) * (om ω 0 * om ω 0 + om ω 1 * om ω 1 + om ω 2 * om ω 2) := by
      simp only [normSq3, dot3, Fin.sum_univ_three]
      nlinarith [sq_nonneg (sub3 v w 0 * om ω 1 - sub3 v w 1 * om ω 0),
        sq_nonneg (sub3 v w 0 * om ω 2 - sub3 v w 2 * om ω 0),
        sq_nonneg (sub3 v w 1 * om ω 2 - sub3 v w 2 * om ω 1)]
    rwa [hω, mul_one] at h
  have hpar : normSq3 (sub3 v w) ≤ 2 * normSq3 v + 2 * normSq3 w := by
    simp only [normSq3, dot3, sub3, Fin.sum_univ_three]
    nlinarith [sq_nonneg (v 0 + w 0), sq_nonneg (v 1 + w 1), sq_nonneg (v 2 + w 2)]
  change |dot3 (sub3 v w) (om ω)| ≤ 2 * (weightM v + weightM w)
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  nlinarith [normSq3_nn v, normSq3_nn w, mul_nonneg (zero_le_one.trans hv) (zero_le_one.trans hw)]

lemma absDot_le_mul (t : CollV) : absDot t ≤ 4 * (weightM t.1 * weightM t.2.1) := by
  have h := absDot_le_add t
  nlinarith [one_le_weightM t.1, one_le_weightM t.2.1]

/-! ### Weights after a collision -/

lemma weight_le_post (v w : Vec3) (ω : UnitSphere3) :
    weightM v ≤ weightM (postCollisionV v w (om ω)) * weightM (postCollisionVStar v w (om ω)) :=
  (HardSphereFluctuations.Proofs.gaussian_comparison_weight_bounds_proof v w (om ω) (sphere_normSq ω) 1 one_pos).1

lemma normSq_post (v w : Vec3) (ω : UnitSphere3) :
    normSq3 (postCollisionV v w (om ω)) + normSq3 (postCollisionVStar v w (om ω)) =
      normSq3 v + normSq3 w :=
  (HardSphereFluctuations.Proofs.elastic_collision_invariants_proof v w (om ω) (sphere_normSq ω)).2.1

/-! ### Integrability -/

/-- The supremum norm of `ℝ³` is at most the Euclidean norm. -/
lemma sq_norm_le_normSq3 (v : Vec3) : ‖v‖ ^ 2 ≤ normSq3 v := by
  have h0 : ‖v‖ ≤ Real.sqrt (normSq3 v) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_
    rw [Real.norm_eq_abs]
    refine Real.abs_le_sqrt ?_
    have h1 : normSq3 v = v 0 * v 0 + v 1 * v 1 + v 2 * v 2 := by
      simp only [normSq3, dot3, Fin.sum_univ_three]
    rw [h1]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1), mul_self_nonneg (v 2)]
  calc ‖v‖ ^ 2 ≤ Real.sqrt (normSq3 v) ^ 2 := pow_le_pow_left₀ (norm_nonneg v) h0 2
    _ = normSq3 v := Real.sq_sqrt (normSq3_nn v)

/-- `m⁻⁴` is integrable on `ℝ³`. -/
lemma integrable_inv_weight : Integrable (fun v : Vec3 => (weightM v ^ 4)⁻¹) := by
  have hdim : (Module.finrank ℝ Vec3 : ℝ) < 4 := by simp; norm_num
  have h := (integrable_one_add_norm (μ := (volume : Measure Vec3)) hdim).const_mul 4
  refine h.mono' ((continuous_weightM.pow 4).inv₀ fun v => (pow_pos (weightM_pos v) 4).ne').aestronglyMeasurable
    (ae_of_all _ fun v => ?_)
  have hm := weightM_pos v
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg (by positivity),
    show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← div_eq_mul_inv, Nat.cast_ofNat,
    le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
  have hsq : weightM v ^ 2 = 1 + normSq3 v := Real.sq_sqrt (by linarith [normSq3_nn v])
  have hn := sq_norm_le_normSq3 v
  have h2 : (1 + ‖v‖) ^ 2 ≤ 2 * weightM v ^ 2 := by nlinarith [sq_nonneg (‖v‖ - 1)]
  calc (1 + ‖v‖) ^ 4 = ((1 + ‖v‖) ^ 2) ^ 2 := by ring
    _ ≤ (2 * weightM v ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
    _ = weightM v ^ 4 * 4 := by ring

/-- A continuous function on `(v_*, ω)` with an integrable bound in `v_*` is integrable. -/
lemma integrable_collP {E : Type*} [NormedAddCommGroup E] {φ : Vec3 × UnitSphere3 → E} (hφ : Continuous φ)
    {b : Vec3 → ℝ} (hb : Integrable b) (h : ∀ p, ‖φ p‖ ≤ b p.1) : Integrable φ collP := by
  have hD := hb.mul_prod (integrable_const (μ := sphereMeasure3) (1 : ℝ))
  exact hD.mono' hφ.aestronglyMeasurable (ae_of_all _ fun p => by simpa using h p)

/-- A continuous function on the collision space with an integrable product bound is integrable. -/
lemma integrable_collV {E : Type*} [NormedAddCommGroup E] {φ : CollV → E} (hφ : Continuous φ)
    {a b : Vec3 → ℝ} (ha : Integrable a) (hb : Integrable b) (h : ∀ t, ‖φ t‖ ≤ a t.1 * b t.2.1) :
    Integrable φ collV := by
  have hD := ha.mul_prod (hb.mul_prod (integrable_const (μ := sphereMeasure3) (1 : ℝ)))
  exact hD.mono' hφ.aestronglyMeasurable (ae_of_all _ fun t => by simpa using h t)

/-- The area of the unit sphere. -/
noncomputable def sphereArea : ℝ := sphereMeasure3.real univ

lemma sphereArea_nonneg : 0 ≤ sphereArea := measureReal_nonneg

lemma integral_collP_fst (b : Vec3 → ℝ) :
    ∫ p : Vec3 × UnitSphere3, b p.1 ∂collP = sphereArea * ∫ w : Vec3, b w := by
  have h := integral_prod_mul (μ := (volume : Measure Vec3)) (ν := sphereMeasure3) b (fun _ => (1 : ℝ))
  simp only [mul_one] at h
  rw [h, integral_const, smul_eq_mul, mul_one, mul_comm]
  rfl

lemma integral_collV_mul (a b : Vec3 → ℝ) :
    ∫ t : CollV, a t.1 * b t.2.1 ∂collV = sphereArea * ((∫ v : Vec3, a v) * ∫ w : Vec3, b w) := by
  have h := integral_prod_mul (μ := (volume : Measure Vec3)) (ν := collP) a (fun p => b p.1)
  rw [h, integral_collP_fst]
  ring

end HardSphereFluctuations.Proofs.Background.GammaBoundsAux
