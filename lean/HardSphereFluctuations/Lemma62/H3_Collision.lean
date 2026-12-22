-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.AdjointCommon
import HardSphereFluctuations.Proofs.OperatorAndBackground
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
Absolute phase-space bound for the collision form
`∫ ϖ (B_g u) w dv dx` (which also covers `L u = -B_ϖ u`), proved from the collision change of variables.
-/

namespace HardSphereFluctuations.Lemma62.H3

open scoped BigOperators
open MeasureTheory Set HardSphereFluctuations.Lemma62

/-! ### Elementary facts about the weights -/

lemma normSq3_nn (v : Vec3) : 0 ≤ normSq3 v := by
  simp only [normSq3, dot3, Fin.sum_univ_three]
  nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1), mul_self_nonneg (v 2)]

lemma continuous_normSq3 : Continuous (fun v : Vec3 => normSq3 v) := by
  unfold normSq3 dot3; fun_prop

lemma continuous_unitMaxwellian : Continuous unitMaxwellian :=
  continuous_const.mul (Real.continuous_exp.comp ((continuous_normSq3.neg).div_const 2))

lemma continuous_halfMaxwellian : Continuous halfMaxwellian :=
  Real.continuous_sqrt.comp continuous_unitMaxwellian

lemma continuous_weightM : Continuous weightM :=
  Real.continuous_sqrt.comp (continuous_const.add continuous_normSq3)

lemma one_le_weightM (v : Vec3) : 1 ≤ weightM v := by
  unfold weightM
  exact Real.one_le_sqrt.mpr (by linarith [normSq3_nn v])

lemma halfMaxwellian_nn (v : Vec3) : 0 ≤ halfMaxwellian v := Real.sqrt_nonneg _

lemma unitMaxwellian_nn (v : Vec3) : 0 ≤ unitMaxwellian v := by
  unfold unitMaxwellian; positivity

lemma maxwellian_const_le_one : (2 * Real.pi) ^ (-(3 : ℝ) / 2) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.two_le_pi]) (by norm_num)

lemma unitMaxwellian_le_one (v : Vec3) : unitMaxwellian v ≤ 1 := by
  unfold unitMaxwellian
  have h1 : Real.exp (-(normSq3 v) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [normSq3_nn v])
  exact (mul_le_of_le_one_left (Real.exp_pos _).le maxwellian_const_le_one).trans h1

lemma halfMaxwellian_le_one (v : Vec3) : halfMaxwellian v ≤ 1 :=
  Real.sqrt_le_one.mpr (unitMaxwellian_le_one v)

lemma halfMaxwellian_mul_self (v : Vec3) : halfMaxwellian v * halfMaxwellian v = unitMaxwellian v :=
  Real.mul_self_sqrt (unitMaxwellian_nn v)

lemma unitMaxwellian_le_halfMaxwellian (v : Vec3) : unitMaxwellian v ≤ halfMaxwellian v := by
  rw [← halfMaxwellian_mul_self]
  exact mul_le_of_le_one_left (halfMaxwellian_nn v) (halfMaxwellian_le_one v)

lemma halfMaxwellian_eq (v : Vec3) :
    halfMaxwellian v = Real.sqrt ((2 * Real.pi) ^ (-(3 : ℝ) / 2)) * Real.exp (-(normSq3 v) / 4) := by
  unfold halfMaxwellian unitMaxwellian
  rw [Real.sqrt_mul (by positivity), ← Real.exp_half]
  congr 2; ring

lemma weightM_mul_halfMaxwellian_le (v : Vec3) :
    weightM v * halfMaxwellian v ≤ 8 * Real.exp (-(normSq3 v) / 8) := by
  have hn := normSq3_nn v
  have h1 : weightM v ≤ 8 * Real.exp (normSq3 v / 8) := by
    have h2 : weightM v ≤ 1 + normSq3 v := by
      unfold weightM
      exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    have h3 := Real.add_one_le_exp (normSq3 v / 8)
    linarith
  have h4 : halfMaxwellian v ≤ Real.exp (-(normSq3 v) / 4) := by
    rw [halfMaxwellian_eq]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.sqrt_le_one.mpr maxwellian_const_le_one)
  calc weightM v * halfMaxwellian v
      ≤ (8 * Real.exp (normSq3 v / 8)) * Real.exp (-(normSq3 v) / 4) :=
        mul_le_mul h1 h4 (halfMaxwellian_nn v) (by positivity)
    _ = 8 * Real.exp (-(normSq3 v) / 8) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

lemma integrable_exp_normSq3_div_eight :
    Integrable (fun v : Vec3 => Real.exp (-(normSq3 v) / 8)) volume := by
  have h1d : Integrable (fun y : ℝ => Real.exp (-(1 / 8 : ℝ) * y ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by norm_num)
  have h3 : Integrable (fun v : Fin 3 → ℝ => ∏ i : Fin 3, Real.exp (-(1 / 8 : ℝ) * (v i) ^ 2)) volume :=
    Integrable.fintype_prod (fun _ => h1d)
  refine h3.congr (ae_of_all _ fun v => ?_)
  simp only [Fin.prod_univ_three, ← Real.exp_add, normSq3, dot3, Fin.sum_univ_three]
  congr 1; ring

lemma integrable_weightM_mul_halfMaxwellian :
    Integrable (fun v : Vec3 => weightM v * halfMaxwellian v) volume := by
  refine (integrable_exp_normSq3_div_eight.const_mul 8).mono'
    (continuous_weightM.mul continuous_halfMaxwellian).aestronglyMeasurable (ae_of_all _ fun v => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (by linarith [one_le_weightM v]) (halfMaxwellian_nn v))]
  exact weightM_mul_halfMaxwellian_le v

lemma sphere_normSq (ω : UnitSphere3) : normSq3 (WithLp.ofLp ω.1) = 1 := by
  have h1 : ‖ω.1‖ = 1 := by simp
  have h2 := EuclideanSpace.real_norm_sq_eq ω.1
  rw [h1] at h2
  simp only [normSq3, dot3, Fin.sum_univ_three] at h2 ⊢
  linarith

lemma sphere_finite : IsFiniteMeasure sphereMeasure3 := by
  refine ⟨?_⟩
  unfold sphereMeasure3
  rw [Measure.toSphere_apply_univ']
  exact ENNReal.mul_lt_top (by simp)
    (lt_of_le_of_lt (measure_mono Set.sdiff_subset) measure_ball_lt_top)

private instance : IsFiniteMeasure sphereMeasure3 := sphere_finite

private instance sfinite_velocity_sphere :
    SFinite ((volume : Measure Vec3).prod ((volume : Measure Vec3).prod sphereMeasure3)) :=
  Measure.prod.instSFinite

private instance sfinite_sphere_velocity :
    SFinite (sphereMeasure3.prod ((volume : Measure Vec3).prod (volume : Measure Vec3))) :=
  Measure.prod.instSFinite

/-! ### The collision space and its two measure-preserving involutions -/

/-- Collision space with coordinates `((x, v), (v_*, ω))`. -/
abbrev CollT := (Vec3 × Vec3) × (Vec3 × UnitSphere3)

/-- The measure `dx dv dv_* dσ(ω)` on the collision space. -/
noncomputable def collM : Measure CollT :=
  ((volume : Measure Vec3).prod (volume : Measure Vec3)).prod
    ((volume : Measure Vec3).prod sphereMeasure3)

/-- Symmetric majorant `|(v - v_*) · ω| ϖ(v) ϖ(v_*)` of the collision weight. -/
noncomputable def absKer (t : CollT) : ℝ :=
  |dot3 (sub3 t.1.2 t.2.1) (WithLp.ofLp t.2.2.1)| * (halfMaxwellian t.1.2 * halfMaxwellian t.2.1)

/-- Collision map `(v, v_*) ↦ (v', v_*')` on the collision space. -/
def swapT (t : CollT) : CollT :=
  ((t.1.1, postCollisionV t.1.2 t.2.1 (WithLp.ofLp t.2.2.1)),
    (postCollisionVStar t.1.2 t.2.1 (WithLp.ofLp t.2.2.1), t.2.2))

/-- Particle exchange `(v, v_*) ↦ (v_*, v)` on the collision space. -/
def exchT (t : CollT) : CollT := ((t.1.1, t.2.1), (t.1.2, t.2.2))

lemma absKer_nn (t : CollT) : 0 ≤ absKer t :=
  mul_nonneg (abs_nonneg _) (mul_nonneg (halfMaxwellian_nn _) (halfMaxwellian_nn _))

lemma absKer_exchT (t : CollT) : absKer (exchT t) = absKer t := by
  have h1 : dot3 (sub3 t.2.1 t.1.2) (WithLp.ofLp t.2.2.1) =
      -dot3 (sub3 t.1.2 t.2.1) (WithLp.ofLp t.2.2.1) := by
    simp only [dot3, sub3, Fin.sum_univ_three]; ring
  simp only [absKer, exchT]
  rw [h1, abs_neg, mul_comm (halfMaxwellian t.2.1)]

lemma absKer_swapT (t : CollT) : absKer (swapT t) = absKer t := by
  set ωv : Vec3 := WithLp.ofLp t.2.2.1 with hωv
  have hω : normSq3 ωv = 1 := sphere_normSq t.2.2
  have hω' : ωv 0 * ωv 0 + ωv 1 * ωv 1 + ωv 2 * ωv 2 = 1 := by
    simpa [normSq3, dot3, Fin.sum_univ_three] using hω
  have h1 : dot3 (sub3 (postCollisionV t.1.2 t.2.1 ωv) (postCollisionVStar t.1.2 t.2.1 ωv)) ωv =
      -dot3 (sub3 t.1.2 t.2.1) ωv := by
    simp only [postCollisionV, postCollisionVStar, dot3, sub3, Fin.sum_univ_three]
    linear_combination -2 * ((t.1.2 0 - t.2.1 0) * ωv 0 + (t.1.2 1 - t.2.1 1) * ωv 1 +
      (t.1.2 2 - t.2.1 2) * ωv 2) * hω'
  have h2 := (Proofs.elastic_collision_invariants_proof t.1.2 t.2.1 ωv hω).2.1
  have h3 : halfMaxwellian (postCollisionV t.1.2 t.2.1 ωv) *
      halfMaxwellian (postCollisionVStar t.1.2 t.2.1 ωv) =
      halfMaxwellian t.1.2 * halfMaxwellian t.2.1 := by
    have hexp : Real.exp (-(normSq3 (postCollisionV t.1.2 t.2.1 ωv)) / 4) *
        Real.exp (-(normSq3 (postCollisionVStar t.1.2 t.2.1 ωv)) / 4) =
        Real.exp (-(normSq3 t.1.2) / 4) * Real.exp (-(normSq3 t.2.1) / 4) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; linarith
    simp only [halfMaxwellian_eq]
    linear_combination (Real.sqrt ((2 * Real.pi) ^ (-(3 : ℝ) / 2))) ^ 2 * hexp
  change |dot3 (sub3 (postCollisionV t.1.2 t.2.1 ωv) (postCollisionVStar t.1.2 t.2.1 ωv)) ωv| *
    (halfMaxwellian (postCollisionV t.1.2 t.2.1 ωv) *
      halfMaxwellian (postCollisionVStar t.1.2 t.2.1 ωv)) =
    |dot3 (sub3 t.1.2 t.2.1) ωv| * (halfMaxwellian t.1.2 * halfMaxwellian t.2.1)
  rw [h1, abs_neg, h3]

/-- Reordering of the coordinates of the collision space. -/
lemma mp_reorder : MeasurePreserving
    (fun t : CollT => ((t.1.1, (t.2.2, (t.1.2, t.2.1))) : Vec3 × (UnitSphere3 × (Vec3 × Vec3)))) collM
    ((volume : Measure Vec3).prod
      (sphereMeasure3.prod ((volume : Measure Vec3).prod (volume : Measure Vec3)))) := by
  have h1 := measurePreserving_prodAssoc (volume : Measure Vec3) (volume : Measure Vec3)
    ((volume : Measure Vec3).prod sphereMeasure3)
  have h2 := (measurePreserving_prodAssoc (volume : Measure Vec3) (volume : Measure Vec3)
    sphereMeasure3).symm MeasurableEquiv.prodAssoc
  have h3 := Measure.measurePreserving_swap
    (μ := (volume : Measure Vec3).prod (volume : Measure Vec3)) (ν := sphereMeasure3)
  have h4 : MeasurePreserving
      (fun q : Vec3 × (Vec3 × UnitSphere3) => ((q.2.2, (q.1, q.2.1)) : UnitSphere3 × (Vec3 × Vec3)))
      ((volume : Measure Vec3).prod ((volume : Measure Vec3).prod sphereMeasure3))
      (sphereMeasure3.prod ((volume : Measure Vec3).prod (volume : Measure Vec3))) := h3.comp h2
  exact ((MeasurePreserving.id (volume : Measure Vec3)).prod h4).comp h1

lemma mp_reorder_inv : MeasurePreserving
    (fun s : Vec3 × (UnitSphere3 × (Vec3 × Vec3)) => (((s.1, s.2.2.1), (s.2.2.2, s.2.1)) : CollT))
    ((volume : Measure Vec3).prod
      (sphereMeasure3.prod ((volume : Measure Vec3).prod (volume : Measure Vec3)))) collM := by
  have h1 := (measurePreserving_prodAssoc (volume : Measure Vec3) (volume : Measure Vec3)
    ((volume : Measure Vec3).prod sphereMeasure3)).symm MeasurableEquiv.prodAssoc
  have h2 := measurePreserving_prodAssoc (volume : Measure Vec3) (volume : Measure Vec3) sphereMeasure3
  have h3 := Measure.measurePreserving_swap
    (μ := sphereMeasure3) (ν := (volume : Measure Vec3).prod (volume : Measure Vec3))
  have h4 : MeasurePreserving
      (fun q : UnitSphere3 × (Vec3 × Vec3) => ((q.2.1, (q.2.2, q.1)) : Vec3 × (Vec3 × UnitSphere3)))
      (sphereMeasure3.prod ((volume : Measure Vec3).prod (volume : Measure Vec3)))
      ((volume : Measure Vec3).prod ((volume : Measure Vec3).prod sphereMeasure3)) := h2.comp h3
  exact h1.comp ((MeasurePreserving.id (volume : Measure Vec3)).prod h4)

lemma mp_exchT : MeasurePreserving exchT collM collM := by
  have h1 := Measure.measurePreserving_swap (μ := (volume : Measure Vec3)) (ν := (volume : Measure Vec3))
  exact mp_reorder_inv.comp (((MeasurePreserving.id (volume : Measure Vec3)).prod
    ((MeasurePreserving.id sphereMeasure3).prod h1)).comp mp_reorder)

lemma mp_collisionSwap (ω : UnitSphere3) :
    MeasurePreserving (collisionSwap (WithLp.ofLp ω.1))
      ((volume : Measure Vec3).prod (volume : Measure Vec3))
      ((volume : Measure Vec3).prod (volume : Measure Vec3)) := by
  set ωv : Vec3 := WithLp.ofLp ω.1
  have hωsq : normSq3 ωv = 1 := sphere_normSq ω
  let e : (Vec3 × Vec3) →ₗ[ℝ] (Vec3 × Vec3) :=
    { toFun := collisionSwap ωv
      map_add' := fun p q => by
        ext i <;> simp [collisionSwap, postCollisionV, postCollisionVStar, dot3, sub3,
          Fin.sum_univ_three] <;> ring
      map_smul' := fun c p => by
        ext i <;> simp [collisionSwap, postCollisionV, postCollisionVStar, dot3, sub3,
          Fin.sum_univ_three] <;> ring }
  have hinvol : e.comp e = LinearMap.id := LinearMap.ext fun p => by
    have h := Proofs.elastic_collision_invariants_proof p.1 p.2 ωv hωsq
    exact Prod.ext h.2.2.1 h.2.2.2.1
  have hdet_sq : (LinearMap.det e) ^ 2 = 1 := by
    have hdet := congrArg LinearMap.det hinvol
    rw [LinearMap.det_comp, LinearMap.det_id] at hdet; nlinarith
  have habs_det : |LinearMap.det e| = 1 := by
    nlinarith [sq_abs (LinearMap.det e), abs_nonneg (LinearMap.det e), hdet_sq]
  have hdet_ne : LinearMap.det e ≠ 0 := by
    intro h0; rw [h0, abs_zero] at habs_det; norm_num at habs_det
  have hinv : Measure.IsAddLeftInvariant (volume : Measure (Vec3 × Vec3)) := by
    change Measure.IsAddLeftInvariant ((volume : Measure Vec3).prod (volume : Measure Vec3))
    infer_instance
  have : Measure.IsAddHaarMeasure (volume : Measure (Vec3 × Vec3)) := ⟨⟩
  have hme : Measurable (collisionSwap ωv) := e.continuous_of_finiteDimensional.measurable
  refine ⟨hme, ?_⟩
  ext s hs
  rw [Measure.map_apply hme hs]
  have hpre := Measure.addHaar_preimage_linearMap (volume : Measure (Vec3 × Vec3)) hdet_ne s
  rw [abs_inv, habs_det, inv_one, ENNReal.ofReal_one, one_mul] at hpre
  exact hpre

lemma continuous_dotω : Continuous (fun t : CollT =>
    dot3 (sub3 t.1.2 t.2.1) (WithLp.ofLp t.2.2.1)) := by
  have hω : Continuous (fun t : CollT => (WithLp.ofLp t.2.2.1 : Vec3)) :=
    (PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).comp
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
  unfold dot3 sub3
  exact continuous_finsetSum _ fun i _ =>
    (((continuous_apply i).comp (continuous_snd.comp continuous_fst)).sub
      ((continuous_apply i).comp (continuous_fst.comp continuous_snd))).mul
      ((continuous_apply i).comp hω)

lemma continuous_swapT : Continuous swapT := by
  have hω : Continuous (fun t : CollT => (WithLp.ofLp t.2.2.1 : Vec3)) :=
    (PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).comp
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
  refine ((continuous_fst.comp continuous_fst).prodMk ?_).prodMk
    (Continuous.prodMk ?_ (continuous_snd.comp continuous_snd))
  · exact continuous_pi fun i => ((continuous_apply i).comp (continuous_snd.comp continuous_fst)).sub
      (continuous_dotω.mul ((continuous_apply i).comp hω))
  · exact continuous_pi fun i => ((continuous_apply i).comp (continuous_fst.comp continuous_snd)).add
      (continuous_dotω.mul ((continuous_apply i).comp hω))

lemma mp_swapT : MeasurePreserving swapT collM collM := by
  have hmeas : Measurable (Function.uncurry fun (ω : UnitSphere3) (q : Vec3 × Vec3) =>
      collisionSwap (WithLp.ofLp ω.1) q) := by
    have hmap : Continuous (fun p : UnitSphere3 × (Vec3 × Vec3) =>
        (((0, p.2.1), (p.2.2, p.1)) : CollT)) := by fun_prop
    have h1 := continuous_swapT.comp hmap
    exact ((continuous_snd.comp (continuous_fst.comp h1)).prodMk
      (continuous_fst.comp (continuous_snd.comp h1))).measurable
  have hskew : MeasurePreserving
      (fun p : UnitSphere3 × (Vec3 × Vec3) => (p.1, collisionSwap (WithLp.ofLp p.1.1) p.2))
      (sphereMeasure3.prod ((volume : Measure Vec3).prod (volume : Measure Vec3)))
      (sphereMeasure3.prod ((volume : Measure Vec3).prod (volume : Measure Vec3))) :=
    MeasurePreserving.skew_product (MeasurePreserving.id _) hmeas
      (ae_of_all _ fun ω => (mp_collisionSwap ω).map_eq)
  exact mp_reorder_inv.comp (((MeasurePreserving.id (volume : Measure Vec3)).prod hskew).comp mp_reorder)

/-! ### Marginal bounds and the collision-form estimate -/

lemma continuous_absKer : Continuous absKer :=
  continuous_dotω.abs.mul ((continuous_halfMaxwellian.comp (continuous_snd.comp continuous_fst)).mul
    (continuous_halfMaxwellian.comp (continuous_fst.comp continuous_snd)))

lemma absKer_le (t : CollT) :
    absKer t ≤ 2 * (weightM t.1.2 * halfMaxwellian t.1.2) * (weightM t.2.1 * halfMaxwellian t.2.1) := by
  set v := t.1.2
  set vs := t.2.1
  set ωv : Vec3 := WithLp.ofLp t.2.2.1
  have hω' : ωv 0 * ωv 0 + ωv 1 * ωv 1 + ωv 2 * ωv 2 = 1 := by
    simpa [normSq3, dot3, Fin.sum_univ_three] using sphere_normSq t.2.2
  have h1 : |dot3 (sub3 v vs) ωv| ≤ 2 * (weightM v * weightM vs) := by
    have hv := one_le_weightM v
    have hvs := one_le_weightM vs
    have hsq1 : weightM v ^ 2 = 1 + normSq3 v := Real.sq_sqrt (by linarith [normSq3_nn v])
    have hsq2 : weightM vs ^ 2 = 1 + normSq3 vs := Real.sq_sqrt (by linarith [normSq3_nn vs])
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    have hcs : (dot3 (sub3 v vs) ωv) ^ 2 ≤ normSq3 (sub3 v vs) := by
      have h : (dot3 (sub3 v vs) ωv) ^ 2 ≤
          normSq3 (sub3 v vs) * (ωv 0 * ωv 0 + ωv 1 * ωv 1 + ωv 2 * ωv 2) := by
        simp only [normSq3, dot3, Fin.sum_univ_three]
        nlinarith [sq_nonneg (sub3 v vs 0 * ωv 1 - sub3 v vs 1 * ωv 0),
          sq_nonneg (sub3 v vs 0 * ωv 2 - sub3 v vs 2 * ωv 0),
          sq_nonneg (sub3 v vs 1 * ωv 2 - sub3 v vs 2 * ωv 1)]
      rwa [hω', mul_one] at h
    have hpar : normSq3 (sub3 v vs) ≤ 2 * normSq3 v + 2 * normSq3 vs := by
      simp only [normSq3, dot3, sub3, Fin.sum_univ_three]
      nlinarith [sq_nonneg (v 0 + vs 0), sq_nonneg (v 1 + vs 1), sq_nonneg (v 2 + vs 2)]
    have hexp : (2 * (weightM v * weightM vs)) ^ 2 = 4 * ((1 + normSq3 v) * (1 + normSq3 vs)) := by
      rw [← hsq1, ← hsq2]; ring
    rw [hexp]
    nlinarith [mul_nonneg (normSq3_nn v) (normSq3_nn vs), normSq3_nn v, normSq3_nn vs]
  calc absKer t ≤ 2 * (weightM v * weightM vs) * (halfMaxwellian v * halfMaxwellian vs) :=
        mul_le_mul_of_nonneg_right h1 (mul_nonneg (halfMaxwellian_nn _) (halfMaxwellian_nn _))
    _ = _ := by ring

/-- The constant in the marginal bound. -/
noncomputable def margK (c₁ : ℝ) : ℝ :=
  2 * c₁⁻¹ * ∫ q : Vec3 × UnitSphere3, weightM q.1 * halfMaxwellian q.1
    ∂((volume : Measure Vec3).prod sphereMeasure3)

lemma margK_nn {c₁ : ℝ} (hc₁ : 0 < c₁) : 0 ≤ margK c₁ :=
  mul_nonneg (by positivity) (integral_nonneg fun q =>
    mul_nonneg (by linarith [one_le_weightM q.1]) (halfMaxwellian_nn _))

/-- The `V_ϖ` integrability hypothesis on phase space. -/
def VInt (u : Vec3 → Vec3 → ℝ) : Prop :=
  Integrable (fun p : Vec3 × Vec3 => collisionFreq p.2 * halfMaxwellian p.2 * (u p.1 p.2) ^ 2)
    ((volume : Measure Vec3).prod (volume : Measure Vec3))

lemma weight_integrable {c₁ : ℝ} (hc₁ : 0 < c₁) (hfr : ∀ v, c₁ * weightM v ≤ collisionFreq v)
    {u : Vec3 → Vec3 → ℝ} (hu : Measurable (Function.uncurry u)) (hui : VInt u) :
    Integrable (fun p : Vec3 × Vec3 => weightM p.2 * halfMaxwellian p.2 * (u p.1 p.2) ^ 2)
      ((volume : Measure Vec3).prod (volume : Measure Vec3)) ∧
    ∫ p : Vec3 × Vec3, weightM p.2 * halfMaxwellian p.2 * (u p.1 p.2) ^ 2
      ∂((volume : Measure Vec3).prod (volume : Measure Vec3)) ≤
      c₁⁻¹ * phaseVNormSq halfMaxwellian u := by
  have hpt : ∀ p : Vec3 × Vec3, weightM p.2 * halfMaxwellian p.2 * (u p.1 p.2) ^ 2 ≤
      c₁⁻¹ * (collisionFreq p.2 * halfMaxwellian p.2 * (u p.1 p.2) ^ 2) := fun p => by
    have h1 : weightM p.2 ≤ c₁⁻¹ * collisionFreq p.2 := by
      rw [inv_mul_eq_div, le_div_iff₀ hc₁]; linarith [hfr p.2]
    calc weightM p.2 * halfMaxwellian p.2 * (u p.1 p.2) ^ 2
        = weightM p.2 * (halfMaxwellian p.2 * (u p.1 p.2) ^ 2) := by ring
      _ ≤ (c₁⁻¹ * collisionFreq p.2) * (halfMaxwellian p.2 * (u p.1 p.2) ^ 2) :=
          mul_le_mul_of_nonneg_right h1 (mul_nonneg (halfMaxwellian_nn _) (sq_nonneg _))
      _ = _ := by ring
  have hint : Integrable (fun p : Vec3 × Vec3 => weightM p.2 * halfMaxwellian p.2 * (u p.1 p.2) ^ 2)
      ((volume : Measure Vec3).prod (volume : Measure Vec3)) := by
    refine (hui.const_mul c₁⁻¹).mono' ?_ (ae_of_all _ fun p => ?_)
    · exact (((continuous_weightM.comp continuous_snd).mul
        (continuous_halfMaxwellian.comp continuous_snd)).measurable.mul
        (hu.pow_const 2)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by linarith [one_le_weightM p.2])
        (halfMaxwellian_nn _)) (sq_nonneg _))]
      exact hpt p
  refine ⟨hint, ?_⟩
  unfold phaseVNormSq
  rw [← integral_const_mul]
  exact integral_mono hint (hui.const_mul c₁⁻¹) hpt

lemma base_marginal {c₁ : ℝ} (hc₁ : 0 < c₁) (hfr : ∀ v, c₁ * weightM v ≤ collisionFreq v)
    {u : Vec3 → Vec3 → ℝ} (hu : Measurable (Function.uncurry u)) (hui : VInt u) :
    Integrable (fun t : CollT => absKer t * (u t.1.1 t.1.2) ^ 2) collM ∧
    ∫ t : CollT, absKer t * (u t.1.1 t.1.2) ^ 2 ∂collM ≤
      margK c₁ * phaseVNormSq halfMaxwellian u := by
  obtain ⟨hw1, hw2⟩ := weight_integrable hc₁ hfr hu hui
  have hJ : Integrable (fun q : Vec3 × UnitSphere3 => weightM q.1 * halfMaxwellian q.1)
      ((volume : Measure Vec3).prod sphereMeasure3) := by
    have h := integrable_weightM_mul_halfMaxwellian.mul_prod
      (integrable_const (μ := sphereMeasure3) (1 : ℝ))
    simpa using h
  have hD := (hw1.const_mul 2).mul_prod hJ
  have hpt : ∀ t : CollT, absKer t * (u t.1.1 t.1.2) ^ 2 ≤
      2 * (weightM t.1.2 * halfMaxwellian t.1.2 * (u t.1.1 t.1.2) ^ 2) *
        (weightM t.2.1 * halfMaxwellian t.2.1) := fun t => by
    calc absKer t * (u t.1.1 t.1.2) ^ 2 ≤ _ :=
          mul_le_mul_of_nonneg_right (absKer_le t) (sq_nonneg _)
      _ = _ := by ring
  have hint : Integrable (fun t : CollT => absKer t * (u t.1.1 t.1.2) ^ 2) collM := by
    refine Integrable.mono' hD ?_ (ae_of_all _ fun t => ?_)
    · exact (continuous_absKer.measurable.mul
        ((hu.comp measurable_fst).pow_const 2)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (absKer_nn t) (sq_nonneg _))]
      exact hpt t
  refine ⟨hint, (integral_mono hint hD hpt).trans ?_⟩
  have hprod := integral_prod_mul (μ := (volume : Measure Vec3).prod (volume : Measure Vec3))
    (ν := (volume : Measure Vec3).prod sphereMeasure3)
    (fun p : Vec3 × Vec3 => 2 * (weightM p.2 * halfMaxwellian p.2 * (u p.1 p.2) ^ 2))
    (fun q : Vec3 × UnitSphere3 => weightM q.1 * halfMaxwellian q.1)
  refine (le_of_eq hprod).trans ?_
  rw [integral_const_mul]
  have hJnn : 0 ≤ ∫ q : Vec3 × UnitSphere3, weightM q.1 * halfMaxwellian q.1
      ∂((volume : Measure Vec3).prod sphereMeasure3) := integral_nonneg fun q =>
    mul_nonneg (by linarith [one_le_weightM q.1]) (halfMaxwellian_nn _)
  calc _ ≤ 2 * (c₁⁻¹ * phaseVNormSq halfMaxwellian u) *
        ∫ q : Vec3 × UnitSphere3, weightM q.1 * halfMaxwellian q.1
          ∂((volume : Measure Vec3).prod sphereMeasure3) :=
        mul_le_mul_of_nonneg_right (by linarith) hJnn
    _ = _ := by unfold margK; ring

lemma transfer_marginal {Θ : CollT → CollT} (hΘ : MeasurePreserving Θ collM collM)
    (hker : ∀ t, absKer (Θ t) = absKer t) {b : ℝ} {f : CollT → ℝ}
    (hf : Integrable (fun t => absKer t * f t) collM ∧ ∫ t, absKer t * f t ∂collM ≤ b) :
    Integrable (fun t => absKer t * f (Θ t)) collM ∧ ∫ t, absKer t * f (Θ t) ∂collM ≤ b := by
  have h1 : (fun t => absKer t * f (Θ t)) = (fun t => absKer t * f t) ∘ Θ := by
    funext t; simp only [Function.comp_apply, hker]
  have h2 : ∫ t, absKer t * f (Θ t) ∂collM = ∫ t, absKer t * f t ∂collM := by
    have h3 := integral_map (μ := collM) hΘ.measurable.aemeasurable
      (f := fun t => absKer t * f t) (by rw [hΘ.map_eq]; exact hf.1.aestronglyMeasurable)
    rw [hΘ.map_eq] at h3
    rw [h3]; simp only [hker]
  refine ⟨?_, by rw [h2]; exact hf.2⟩
  rw [h1]
  exact (hΘ.integrable_comp hf.1.aestronglyMeasurable).mpr hf.1

/-- The integrand of the collision form on the collision space. -/
noncomputable def formF (g u w : Vec3 → Vec3 → ℝ) (t : CollT) : ℝ :=
  halfMaxwellian t.1.2 * (collisionKernelB t.1.2 t.2.1 (WithLp.ofLp t.2.2.1) *
    halfMaxwellian t.2.1 * g t.1.1 t.2.1 *
      pairDiff (u t.1.1) t.1.2 t.2.1 (WithLp.ofLp t.2.2.1)) * w t.1.1 t.1.2

lemma measurable_formF {g u w : Vec3 → Vec3 → ℝ} (hg : Measurable (Function.uncurry g))
    (hu : Measurable (Function.uncurry u)) (hw : Measurable (Function.uncurry w)) :
    Measurable (formF g u w) := by
  have hv : Measurable (fun t : CollT => halfMaxwellian t.1.2) :=
    (continuous_halfMaxwellian.comp (continuous_snd.comp continuous_fst)).measurable
  have hvs : Measurable (fun t : CollT => halfMaxwellian t.2.1) :=
    (continuous_halfMaxwellian.comp (continuous_fst.comp continuous_snd)).measurable
  have hB : Measurable (fun t : CollT => collisionKernelB t.1.2 t.2.1 (WithLp.ofLp t.2.2.1)) :=
    (continuous_const.max continuous_dotω).measurable
  have hg' : Measurable (fun t : CollT => g t.1.1 t.2.1) :=
    hg.comp (mp_exchT.measurable.fst)
  have hu1 : Measurable (fun t : CollT => u t.1.1 t.1.2) := hu.comp measurable_fst
  have hu2 : Measurable (fun t : CollT => u t.1.1 t.2.1) := hu.comp (mp_exchT.measurable.fst)
  have hu3 : Measurable (fun t : CollT =>
      u t.1.1 (postCollisionV t.1.2 t.2.1 (WithLp.ofLp t.2.2.1))) :=
    hu.comp (mp_swapT.measurable.fst)
  have hu4 : Measurable (fun t : CollT =>
      u t.1.1 (postCollisionVStar t.1.2 t.2.1 (WithLp.ofLp t.2.2.1))) :=
    hu.comp ((mp_exchT.measurable.comp mp_swapT.measurable).fst)
  exact (hv.mul (((hB.mul hvs).mul hg').mul (((hu3.add hu4).sub hu1).sub hu2))).mul
    (hw.comp measurable_fst)

/-- If `X ≤ a s + b / s` for all `s > 0` then `X ≤ 2 √a √b`. -/
lemma le_two_sqrt_of_forall {X a b : ℝ} (hX : 0 ≤ X) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ s : ℝ, 0 < s → X ≤ a * s + b * s⁻¹) : X ≤ 2 * (Real.sqrt a * Real.sqrt b) := by
  have hq : ∀ s : ℝ, 0 ≤ a * (s * s) + (-X) * s + b := fun s => by
    rcases lt_or_ge 0 s with hs | hs
    · have h1 := mul_le_mul_of_nonneg_right (h s hs) hs.le
      have h2 : (a * s + b * s⁻¹) * s = a * (s * s) + b := by field_simp
      linarith
    · nlinarith [mul_nonneg ha (mul_self_nonneg s), mul_nonneg hX (neg_nonneg.mpr hs)]
  have hd := discrim_le_zero hq
  unfold discrim at hd
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb]
  nlinarith

lemma formF_pointwise {G : ℝ} (hG : 0 ≤ G) {g u w : Vec3 → Vec3 → ℝ} (hgG : ∀ x v, |g x v| ≤ G)
    {s : ℝ} (hs : 0 < s) (t : CollT) :
    ‖formF g u w t‖ ≤ 2 * G * s * (absKer t * (u (swapT t).1.1 (swapT t).1.2) ^ 2 +
      absKer t * (u (exchT (swapT t)).1.1 (exchT (swapT t)).1.2) ^ 2 +
      absKer t * (u t.1.1 t.1.2) ^ 2 + absKer t * (u (exchT t).1.1 (exchT t).1.2) ^ 2) +
      G / 2 * s⁻¹ * (absKer t * (w t.1.1 t.1.2) ^ 2) := by
  set A := absKer t with hA
  have hA0 : 0 ≤ A := absKer_nn t
  set a1 := u (swapT t).1.1 (swapT t).1.2
  set a2 := u (exchT (swapT t)).1.1 (exchT (swapT t)).1.2
  set a3 := u t.1.1 t.1.2
  set a4 := u (exchT t).1.1 (exchT t).1.2
  set y := w t.1.1 t.1.2
  have hB : |collisionKernelB t.1.2 t.2.1 (WithLp.ofLp t.2.2.1)| ≤
      |dot3 (sub3 t.1.2 t.2.1) (WithLp.ofLp t.2.2.1)| := by
    unfold collisionKernelB
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le (abs_nonneg _) (le_abs_self _)
  have h1 : ‖formF g u w t‖ = |collisionKernelB t.1.2 t.2.1 (WithLp.ofLp t.2.2.1)| *
      (halfMaxwellian t.1.2 * halfMaxwellian t.2.1) * (|g t.1.1 t.2.1| * |a1 + a2 - a3 - a4| * |y|) := by
    have : formF g u w t = collisionKernelB t.1.2 t.2.1 (WithLp.ofLp t.2.2.1) *
      (halfMaxwellian t.1.2 * halfMaxwellian t.2.1) * (g t.1.1 t.2.1 * (a1 + a2 - a3 - a4) * y) := by
      change halfMaxwellian t.1.2 * (collisionKernelB t.1.2 t.2.1 (WithLp.ofLp t.2.2.1) *
        halfMaxwellian t.2.1 * g t.1.1 t.2.1 * (a1 + a2 - a3 - a4)) * y = _
      ring
    have hϖ := mul_nonneg (halfMaxwellian_nn t.1.2) (halfMaxwellian_nn t.2.1)
    rw [this, Real.norm_eq_abs, abs_mul, abs_mul _ (halfMaxwellian t.1.2 * halfMaxwellian t.2.1),
      abs_of_nonneg hϖ, abs_mul, abs_mul]
  have h2 : ‖formF g u w t‖ ≤ A * (G * |a1 + a2 - a3 - a4| * |y|) := by
    rw [h1]
    refine mul_le_mul ?_ ?_ (by positivity) hA0
    · exact mul_le_mul_of_nonneg_right hB
        (mul_nonneg (halfMaxwellian_nn _) (halfMaxwellian_nn _))
    · gcongr; exact hgG _ _
  have h3 : |a1 + a2 - a3 - a4| * |y| ≤
      2 * s * (a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2) + 1 / 2 * s⁻¹ * y ^ 2 := by
    have h4 : (a1 + a2 - a3 - a4) ^ 2 ≤ 4 * (a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2) := by
      nlinarith [sq_nonneg (a1 - a2), sq_nonneg (a1 + a3), sq_nonneg (a1 + a4), sq_nonneg (a2 + a3),
        sq_nonneg (a2 + a4), sq_nonneg (a3 - a4)]
    have h5 : |a1 + a2 - a3 - a4| * |y| ≤
        1 / 2 * s * (a1 + a2 - a3 - a4) ^ 2 + 1 / 2 * s⁻¹ * y ^ 2 := by
      rw [← sq_abs (a1 + a2 - a3 - a4), ← sq_abs y]
      set b1 := |a1 + a2 - a3 - a4|
      set b2 := |y|
      have h6 : 0 ≤ 1 / 2 * s⁻¹ * (s * b1 - b2) ^ 2 := by positivity
      have h7 : 1 / 2 * s⁻¹ * (s * b1 - b2) ^ 2 =
          1 / 2 * s * b1 ^ 2 + 1 / 2 * s⁻¹ * b2 ^ 2 - b1 * b2 := by field_simp; ring
      linarith
    nlinarith [mul_le_mul_of_nonneg_left h4 hs.le]
  calc ‖formF g u w t‖ ≤ A * (G * |a1 + a2 - a3 - a4| * |y|) := h2
    _ = A * G * (|a1 + a2 - a3 - a4| * |y|) := by ring
    _ ≤ A * G * (2 * s * (a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2) + 1 / 2 * s⁻¹ * y ^ 2) :=
        mul_le_mul_of_nonneg_left h3 (mul_nonneg hA0 hG)
    _ = _ := by ring

/-- Absolute bound for the collision form on the collision space. -/
lemma formF_bound {c₁ : ℝ} (hc₁ : 0 < c₁) (hfr : ∀ v, c₁ * weightM v ≤ collisionFreq v)
    {G : ℝ} (hG : 0 ≤ G) {g u w : Vec3 → Vec3 → ℝ} (hgG : ∀ x v, |g x v| ≤ G)
    (hg : Measurable (Function.uncurry g)) (hu : Measurable (Function.uncurry u))
    (hw : Measurable (Function.uncurry w)) (hui : VInt u) (hwi : VInt w) :
    Integrable (formF g u w) collM ∧
    ∫ t, ‖formF g u w t‖ ∂collM ≤ 4 * margK c₁ * G *
      Real.sqrt (phaseVNormSq halfMaxwellian u) * Real.sqrt (phaseVNormSq halfMaxwellian w) := by
  have m3 := base_marginal hc₁ hfr hu hui
  have m4 := transfer_marginal (f := fun t => (u t.1.1 t.1.2) ^ 2) mp_exchT absKer_exchT m3
  have m1 := transfer_marginal (f := fun t => (u t.1.1 t.1.2) ^ 2) mp_swapT absKer_swapT m3
  have m2 := transfer_marginal (f := fun t => (u (exchT t).1.1 (exchT t).1.2) ^ 2)
    mp_swapT absKer_swapT m4
  have mw := base_marginal hc₁ hfr hw hwi
  have hU : 0 ≤ phaseVNormSq halfMaxwellian u := integral_nonneg fun p => by
    have : 0 ≤ collisionFreq p.2 := by nlinarith [hfr p.2, one_le_weightM p.2]
    exact mul_nonneg (mul_nonneg this (halfMaxwellian_nn _)) (sq_nonneg _)
  have hW : 0 ≤ phaseVNormSq halfMaxwellian w := integral_nonneg fun p => by
    have : 0 ≤ collisionFreq p.2 := by nlinarith [hfr p.2, one_le_weightM p.2]
    exact mul_nonneg (mul_nonneg this (halfMaxwellian_nn _)) (sq_nonneg _)
  have hK := margK_nn hc₁
  set U := phaseVNormSq halfMaxwellian u
  set W := phaseVNormSq halfMaxwellian w
  have hsumI := ((m1.1.add m2.1).add m3.1).add m4.1
  have hint : Integrable (formF g u w) collM := by
    refine Integrable.mono' ((hsumI.const_mul (2 * G * 1)).add (mw.1.const_mul (G / 2 * (1 : ℝ)⁻¹)))
      (measurable_formF hg hu hw).aestronglyMeasurable (ae_of_all _ fun t => ?_)
    exact formF_pointwise hG hgG one_pos t
  refine ⟨hint, ?_⟩
  have hbd : ∀ s : ℝ, 0 < s → ∫ t, ‖formF g u w t‖ ∂collM ≤
      (8 * G * margK c₁ * U) * s + (G / 2 * margK c₁ * W) * s⁻¹ := fun s hs => by
    have hI := (hsumI.const_mul (2 * G * s)).add (mw.1.const_mul (G / 2 * s⁻¹))
    have h1 := integral_mono hint.norm hI (formF_pointwise hG hgG hs)
    refine h1.trans ?_
    rw [integral_add' (hsumI.const_mul (2 * G * s)) (mw.1.const_mul (G / 2 * s⁻¹)),
      integral_const_mul, integral_const_mul, integral_add' ((m1.1.add m2.1).add m3.1) m4.1,
      integral_add' (m1.1.add m2.1) m3.1, integral_add' m1.1 m2.1]
    have e1 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add m1.2 m2.2) m3.2) m4.2)
      (show 0 ≤ 2 * G * s by positivity)
    have e2 := mul_le_mul_of_nonneg_left mw.2 (show 0 ≤ G / 2 * s⁻¹ by positivity)
    calc _ ≤ _ := add_le_add e1 e2
      _ = _ := by ring
  have hfin := le_two_sqrt_of_forall (integral_nonneg fun t => norm_nonneg _)
    (by positivity) (by positivity) hbd
  refine hfin.trans (le_of_eq ?_)
  have hGK : 0 ≤ G * margK c₁ := mul_nonneg hG hK
  have e1 : 8 * G * margK c₁ * U = 8 * (G * margK c₁) * U := by ring
  have e2 : G / 2 * margK c₁ * W = 1 / 2 * (G * margK c₁) * W := by ring
  rw [← Real.sqrt_mul (by positivity), e1, e2,
    show 8 * (G * margK c₁) * U * (1 / 2 * (G * margK c₁) * W) =
      (2 * (G * margK c₁)) ^ 2 * (U * W) by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), Real.sqrt_mul hU]
  ring

/-- The collision form of `B_g` is integrable on phase space and bounded by the `V_ϖ` norms. -/
theorem perturb_form_bound {c₁ : ℝ} (hc₁ : 0 < c₁) (hfr : ∀ v, c₁ * weightM v ≤ collisionFreq v)
    {G : ℝ} (hG : 0 ≤ G) {g u w : Vec3 → Vec3 → ℝ} (hgG : ∀ x v, |g x v| ≤ G)
    (hg : Measurable (Function.uncurry g)) (hu : Measurable (Function.uncurry u))
    (hw : Measurable (Function.uncurry w)) (hui : VInt u) (hwi : VInt w) :
    Integrable (fun p : Vec3 × Vec3 => halfMaxwellian p.2 * adjointPerturbXV g u p.1 p.2 * w p.1 p.2)
      ((volume : Measure Vec3).prod (volume : Measure Vec3)) ∧
    |∫ p : Vec3 × Vec3, halfMaxwellian p.2 * adjointPerturbXV g u p.1 p.2 * w p.1 p.2
      ∂((volume : Measure Vec3).prod (volume : Measure Vec3))| ≤ 4 * margK c₁ * G *
      Real.sqrt (phaseVNormSq halfMaxwellian u) * Real.sqrt (phaseVNormSq halfMaxwellian w) := by
  obtain ⟨h1, h2⟩ := formF_bound hc₁ hfr hG hgG hg hu hw hui hwi
  have hae : (fun p : Vec3 × Vec3 => ∫ q, formF g u w (p, q) ∂((volume : Measure Vec3).prod sphereMeasure3))
      =ᵐ[(volume : Measure Vec3).prod (volume : Measure Vec3)]
      fun p => halfMaxwellian p.2 * adjointPerturbXV g u p.1 p.2 * w p.1 p.2 := by
    have h3 : ∀ᵐ p ∂((volume : Measure Vec3).prod (volume : Measure Vec3)),
        Integrable (fun q => formF g u w (p, q)) ((volume : Measure Vec3).prod sphereMeasure3) :=
      h1.prod_right_ae
    filter_upwards [h3] with p hp
    rw [integral_prod _ hp]
    simp only [formF, integral_mul_const, integral_const_mul]
    rfl
  have h4 : Integrable (fun p : Vec3 × Vec3 =>
      ∫ q, formF g u w (p, q) ∂((volume : Measure Vec3).prod sphereMeasure3))
      ((volume : Measure Vec3).prod (volume : Measure Vec3)) := h1.integral_prod_left
  refine ⟨h4.congr hae, ?_⟩
  rw [← integral_congr_ae hae]
  have h5 : ∫ p : Vec3 × Vec3, ∫ q, formF g u w (p, q) ∂((volume : Measure Vec3).prod sphereMeasure3)
      ∂((volume : Measure Vec3).prod (volume : Measure Vec3)) = ∫ t, formF g u w t ∂collM :=
    (integral_prod _ h1).symm
  rw [h5]
  exact (norm_integral_le_integral_norm _).trans h2

lemma linBoltz_eq_perturb (u : Vec3 → Vec3 → ℝ) (x v : Vec3) :
    linBoltzOpXV u x v = -adjointPerturbXV (fun _ => halfMaxwellian) u x v := by
  unfold linBoltzOpXV linBoltzOpVel adjointPerturbXV adjointPerturbVel
  simp only [← halfMaxwellian_mul_self, mul_assoc]

/-- The collision form of `L` is integrable on phase space and bounded by the `V_ϖ` norms. -/
theorem linBoltz_form_bound {c₁ : ℝ} (hc₁ : 0 < c₁) (hfr : ∀ v, c₁ * weightM v ≤ collisionFreq v)
    {u w : Vec3 → Vec3 → ℝ} (hu : Measurable (Function.uncurry u))
    (hw : Measurable (Function.uncurry w)) (hui : VInt u) (hwi : VInt w) :
    Integrable (fun p : Vec3 × Vec3 => halfMaxwellian p.2 * linBoltzOpXV u p.1 p.2 * w p.1 p.2)
      ((volume : Measure Vec3).prod (volume : Measure Vec3)) ∧
    |∫ p : Vec3 × Vec3, halfMaxwellian p.2 * linBoltzOpXV u p.1 p.2 * w p.1 p.2
      ∂((volume : Measure Vec3).prod (volume : Measure Vec3))| ≤ 4 * margK c₁ *
      Real.sqrt (phaseVNormSq halfMaxwellian u) * Real.sqrt (phaseVNormSq halfMaxwellian w) := by
  have h := perturb_form_bound hc₁ hfr zero_le_one (g := fun _ => halfMaxwellian) (u := u) (w := w)
    (fun _ v => by rw [abs_of_nonneg (halfMaxwellian_nn v)]; exact halfMaxwellian_le_one v)
    (continuous_halfMaxwellian.measurable.comp measurable_snd) hu hw hui hwi
  have he : (fun p : Vec3 × Vec3 => halfMaxwellian p.2 * linBoltzOpXV u p.1 p.2 * w p.1 p.2) =
      fun p => -(halfMaxwellian p.2 * adjointPerturbXV (fun _ => halfMaxwellian) u p.1 p.2 *
        w p.1 p.2) := by
    funext p; rw [linBoltz_eq_perturb]; ring
  rw [he]
  refine ⟨h.1.neg, ?_⟩
  rw [integral_neg, abs_neg]
  simpa using h.2

end HardSphereFluctuations.Lemma62.H3
