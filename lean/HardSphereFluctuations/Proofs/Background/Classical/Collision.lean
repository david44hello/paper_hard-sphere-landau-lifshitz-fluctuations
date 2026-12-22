-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Background.SobolevAlgebra
public import HardSphereFluctuations.Proofs.Background.CollisionBounds
import HardSphereFluctuations.Lemma62.H2_Basic
import HardSphereFluctuations.Lemma62.H2_LinBoltz
import HardSphereFluctuations.Proofs.Background.Positivity.Products
import HardSphereFluctuations.Proofs.CarlemanCollisionIdentity
import HardSphereFluctuations.Proofs.OperatorAndBackground
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The collision integral of a perturbed Maxwellian

For `F = M + κ √M φ` with a bounded continuous `φ` the collision integral converges, and it is
`κ √M (∫ k(v, w) φ(w) dw - λ φ) + κ² √M ∫ B √M_* (φ' φ_*' - φ φ_*)`. The values at a point of space commute with
the integrals of `𝒦` and `Γ`.
-/

namespace HardSphereFluctuations.Proofs.Background.ClassicalAux

open scoped BigOperators
open MeasureTheory Set HardSphereFluctuations.Lemma62

/-! ### The collision variables -/

/-- The kernel `B` as a function of `(v_*, ω)`. -/
noncomputable def kerB (v : Vec3) (p : Vec3 × UnitSphere3) : ℝ :=
  collisionKernelB v p.1 (WithLp.ofLp p.2.1)

/-- The velocity `v'` as a function of `(v_*, ω)`. -/
def postV (v : Vec3) (p : Vec3 × UnitSphere3) : Vec3 := postCollisionV v p.1 (WithLp.ofLp p.2.1)

/-- The velocity `v_*'` as a function of `(v_*, ω)`. -/
def postW (v : Vec3) (p : Vec3 × UnitSphere3) : Vec3 := postCollisionVStar v p.1 (WithLp.ofLp p.2.1)

/-- The function `√M`. -/
noncomputable def sqM (v : Vec3) : ℝ := Real.sqrt (unitMaxwellian v)

lemma kerB_nonneg (v : Vec3) (p : Vec3 × UnitSphere3) : 0 ≤ kerB v p := le_max_left _ _

lemma sqM_pos (v : Vec3) : 0 < sqM v := Real.sqrt_pos.mpr (H2.M_pos v)

lemma sqM_sq (v : Vec3) : sqM v ^ 2 = unitMaxwellian v := Real.sq_sqrt (H2.M_pos v).le

lemma sqM_le_one (v : Vec3) : sqM v ≤ 1 := Real.sqrt_le_one.mpr (H2.M_le_one v)

lemma continuous_sqM : Continuous sqM := Real.continuous_sqrt.comp H2.continuous_M

lemma continuous_kerB (v : Vec3) : Continuous (kerB v) :=
  continuous_const.max (H2.continuous_dot_omega v)

lemma continuous_postV (v : Vec3) : Continuous (postV v) := H2.continuous_postV v

lemma continuous_postW (v : Vec3) : Continuous (postW v) := H2.continuous_postVStar v

/-- Conservation of energy for the Maxwellian: `√M(v') √M(v_*') = √M(v) √M(v_*)`. -/
lemma sqM_post (v : Vec3) (p : Vec3 × UnitSphere3) :
    sqM (postV v p) * sqM (postW v p) = sqM v * sqM p.1 := by
  have hE := (HardSphereFluctuations.Proofs.elastic_collision_invariants_proof v p.1 (WithLp.ofLp p.2.1)
    (PositivityAux.sphere_normSq3 p.2)).2.1
  have key : ∀ y z : Vec3, unitMaxwellian y * unitMaxwellian z =
      ((2 * Real.pi) ^ (-(3 : ℝ) / 2)) ^ 2 * Real.exp (-(normSq3 y + normSq3 z) / 2) := fun y z => by
    unfold unitMaxwellian
    rw [show -(normSq3 y + normSq3 z) / 2 = -(normSq3 y) / 2 + -(normSq3 z) / 2 by ring, Real.exp_add]
    ring
  unfold sqM postV postW
  rw [← Real.sqrt_mul (H2.M_pos _).le, ← Real.sqrt_mul (H2.M_pos _).le, key, key, hE]

/-! ### Integrability -/

/-- `B √M_*` is integrable. -/
lemma integrable_kerB_sqM (v : Vec3) :
    Integrable (fun p : Vec3 × UnitSphere3 => kerB v p * sqM p.1)
      ((volume : Measure Vec3).prod sphereMeasure3) := by
  refine (PositivityAux.integrable_weight_exp_prod.const_mul (2 * weightM v)).mono'
    ((continuous_kerB v).mul (continuous_sqM.comp continuous_fst)).aestronglyMeasurable
    (ae_of_all _ fun p => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (kerB_nonneg v p) (sqM_pos _).le)]
  have h1 : kerB v p ≤ 2 * (weightM v * weightM p.1) :=
    PositivityAux.collisionKernelB_le v p.1 _ (PositivityAux.sphere_normSq3 p.2)
  have h2 : sqM p.1 ≤ Real.exp (-(1 / 10 * normSq3 p.1)) := PositivityAux.sqrtM_le (by norm_num) p.1
  have h3 : 0 ≤ weightM v * weightM p.1 := mul_nonneg (weightM_pos v).le (weightM_pos _).le
  calc kerB v p * sqM p.1 ≤ 2 * (weightM v * weightM p.1) * Real.exp (-(1 / 10 * normSq3 p.1)) :=
        mul_le_mul h1 h2 (sqM_pos _).le (by positivity)
    _ = _ := by ring

/-- `B √M_*` times a bounded continuous function is integrable. -/
lemma integrable_kerB_sqM_mul (v : Vec3) {f : Vec3 × UnitSphere3 → ℝ} (hf : Continuous f) {C : ℝ}
    (hC : ∀ p, |f p| ≤ C) :
    Integrable (fun p : Vec3 × UnitSphere3 => kerB v p * sqM p.1 * f p)
      ((volume : Measure Vec3).prod sphereMeasure3) :=
  (integrable_kerB_sqM v).mul_bdd (c := C) hf.aestronglyMeasurable (ae_of_all _ hC)

/-- `∫ B M_* dv_* dω = λ(v)`, with a convergent integral. -/
lemma integral_kerB_maxwellian (v : Vec3) :
    Integrable (fun p : Vec3 × UnitSphere3 => kerB v p * unitMaxwellian p.1)
      ((volume : Measure Vec3).prod sphereMeasure3) ∧
    (∫ p : Vec3 × UnitSphere3, kerB v p * unitMaxwellian p.1 ∂((volume : Measure Vec3).prod sphereMeasure3)) =
      collisionFreq v := by
  have hi : Integrable (fun p : Vec3 × UnitSphere3 => kerB v p * unitMaxwellian p.1)
      ((volume : Measure Vec3).prod sphereMeasure3) :=
    (integrable_kerB_sqM_mul v (f := fun p => sqM p.1) (continuous_sqM.comp continuous_fst) (C := 1)
      fun p => by rw [abs_of_pos (sqM_pos _)]; exact sqM_le_one _).congr
      (ae_of_all _ fun p => by simp only; rw [← sqM_sq]; ring)
  refine ⟨hi, ?_⟩
  rw [integral_prod _ hi, collisionFreq_eq_integral]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [kerB, collisionKernelB]
  rw [integral_mul_const]
  congr 1
  exact sphere_pos_dot_integral (sub3 v w)

section Scalar

variable {φ : Vec3 → ℝ} {C : ℝ} (hφ : Continuous φ) (hC : ∀ w, |φ w| ≤ C)

include hφ hC

lemma integrable_loss (v : Vec3) :
    Integrable (fun p : Vec3 × UnitSphere3 => kerB v p * unitMaxwellian p.1 * (φ p.1 / sqM p.1))
      ((volume : Measure Vec3).prod sphereMeasure3) := by
  refine (integrable_kerB_sqM_mul v (hφ.comp continuous_fst) fun p => hC p.1).congr (ae_of_all _ fun p => ?_)
  simp only [Function.comp_apply]
  rw [← sqM_sq]
  have h := (sqM_pos p.1).ne'
  field_simp

lemma integrable_gainV (v : Vec3) :
    Integrable (fun p : Vec3 × UnitSphere3 =>
      kerB v p * unitMaxwellian p.1 * (φ (postV v p) / sqM (postV v p)))
      ((volume : Measure Vec3).prod sphereMeasure3) := by
  have hc : Continuous (fun p : Vec3 × UnitSphere3 => φ (postV v p) * sqM (postW v p)) :=
    (hφ.comp (continuous_postV v)).mul (continuous_sqM.comp (continuous_postW v))
  refine ((integrable_kerB_sqM_mul v hc (C := C) fun p => ?_).const_mul (sqM v)⁻¹).congr
    (ae_of_all _ fun p => ?_)
  · rw [abs_mul, abs_of_pos (sqM_pos _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (sqM_le_one _)).trans (hC _)
  · simp only
    have h1 := (sqM_pos (postV v p)).ne'
    have h2 := (sqM_pos v).ne'
    rw [← sqM_sq p.1]
    field_simp
    linear_combination kerB v p * sqM p.1 * φ (postV v p) * sqM_post v p

lemma integrable_gainW (v : Vec3) :
    Integrable (fun p : Vec3 × UnitSphere3 =>
      kerB v p * unitMaxwellian p.1 * (φ (postW v p) / sqM (postW v p)))
      ((volume : Measure Vec3).prod sphereMeasure3) := by
  have hc : Continuous (fun p : Vec3 × UnitSphere3 => φ (postW v p) * sqM (postV v p)) :=
    (hφ.comp (continuous_postW v)).mul (continuous_sqM.comp (continuous_postV v))
  refine ((integrable_kerB_sqM_mul v hc (C := C) fun p => ?_).const_mul (sqM v)⁻¹).congr
    (ae_of_all _ fun p => ?_)
  · rw [abs_mul, abs_of_pos (sqM_pos _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (sqM_le_one _)).trans (hC _)
  · simp only
    have h1 := (sqM_pos (postW v p)).ne'
    have h2 := (sqM_pos v).ne'
    rw [← sqM_sq p.1]
    field_simp
    linear_combination kerB v p * sqM p.1 * φ (postW v p) * sqM_post v p

lemma integrable_quad (v : Vec3) :
    Integrable (fun p : Vec3 × UnitSphere3 =>
      kerB v p * sqM p.1 * (φ (postV v p) * φ (postW v p) - φ v * φ p.1))
      ((volume : Measure Vec3).prod sphereMeasure3) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC v)
  refine integrable_kerB_sqM_mul v (((hφ.comp (continuous_postV v)).mul (hφ.comp (continuous_postW v))).sub
    (continuous_const.mul (hφ.comp continuous_fst))) (C := C * C + C * C) fun p => ?_
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul (hC _) (hC _) (abs_nonneg _) hC0) (mul_le_mul (hC _) (hC _) (abs_nonneg _) hC0)

/-- The linear part in kernel form: `∫ k(v, w) φ(w) dw = √M ∫ B M_* (h' + h_*' - h_*)` for `φ = √M h`. -/
lemma kernel_eq_collision (v : Vec3) :
    (∫ w : Vec3, carlemanKernel 1 v w * φ w) =
      sqM v * ∫ p : Vec3 × UnitSphere3, kerB v p * unitMaxwellian p.1 *
        (φ (postV v p) / sqM (postV v p) + φ (postW v p) / sqM (postW v p) - φ p.1 / sqM p.1)
        ∂((volume : Measure Vec3).prod sphereMeasure3) := by
  have hfin : ∀ {f : Vec3 × UnitSphere3 → ℝ},
      Integrable f ((volume : Measure Vec3).prod sphereMeasure3) →
      (∫⁻ w : Vec3, ∫⁻ ω : UnitSphere3, ENNReal.ofReal |f (w, ω)| ∂sphereMeasure3 ∂volume) < ⊤ := fun {f} hf => by
    have h1 := hf.2
    unfold HasFiniteIntegral at h1
    rw [lintegral_prod _ hf.1.enorm] at h1
    simpa only [Real.enorm_eq_ofReal_abs] using h1
  have habs : ∀ (p : Vec3 × UnitSphere3) (y : ℝ), |kerB v p * unitMaxwellian p.1 * y| =
      kerB v p * unitMaxwellian p.1 * |y| := fun p y => by
    rw [abs_mul, abs_of_nonneg (mul_nonneg (kerB_nonneg v p) (H2.M_pos _).le)]
  have h1 := hfin (integrable_gainV hφ hC v)
  have h2 := hfin (integrable_loss hφ hC v)
  simp only [habs] at h1 h2
  have key := carleman_pointwise_identity_of_lintegral_lt_top 1 v (fun w => φ w / sqM w)
    (hφ.div continuous_sqM fun w => (sqM_pos w).ne').measurable h1 h2
  rw [show (unitMaxwellian v) ^ ((1 : ℝ) / 2) = sqM v from (Real.sqrt_eq_rpow _).symm] at key
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun w => ?_)) key
  simp only
  rw [show (unitMaxwellian w) ^ ((1 : ℝ) / 2) = sqM w from (Real.sqrt_eq_rpow _).symm,
    mul_div_cancel₀ _ (sqM_pos w).ne']

/-- The collision integral of `F = M + κ √M φ`. -/
theorem collisionIntegral_perturbed (κ : ℝ) (v : Vec3) :
    Integrable (collisionIntegrand (fun w => unitMaxwellian w + κ * sqM w * φ w) v)
      ((volume : Measure Vec3).prod sphereMeasure3) ∧
    collisionIntegral (fun w => unitMaxwellian w + κ * sqM w * φ w) v =
      κ * sqM v * ((∫ w : Vec3, carlemanKernel 1 v w * φ w) - collisionFreq v * φ v) +
        κ ^ 2 * sqM v * ∫ p : Vec3 × UnitSphere3,
          kerB v p * sqM p.1 * (φ (postV v p) * φ (postW v p) - φ v * φ p.1)
          ∂((volume : Measure Vec3).prod sphereMeasure3) := by
  have i1 : Integrable (fun p : Vec3 × UnitSphere3 => kerB v p * unitMaxwellian p.1 *
      (φ (postV v p) / sqM (postV v p) + φ (postW v p) / sqM (postW v p) - φ p.1 / sqM p.1))
      ((volume : Measure Vec3).prod sphereMeasure3) :=
    (((integrable_gainV hφ hC v).add (integrable_gainW hφ hC v)).sub (integrable_loss hφ hC v)).congr
      (ae_of_all _ fun p => by simp only [Pi.add_apply, Pi.sub_apply]; ring)
  obtain ⟨i2, h2⟩ := integral_kerB_maxwellian v
  have i3 := integrable_quad hφ hC v
  have e : ∀ p : Vec3 × UnitSphere3, collisionIntegrand (fun w => unitMaxwellian w + κ * sqM w * φ w) v p =
      κ * sqM v ^ 2 * (kerB v p * unitMaxwellian p.1 *
        (φ (postV v p) / sqM (postV v p) + φ (postW v p) / sqM (postW v p) - φ p.1 / sqM p.1)) -
      κ * sqM v * φ v * (kerB v p * unitMaxwellian p.1) +
      κ ^ 2 * sqM v * (kerB v p * sqM p.1 * (φ (postV v p) * φ (postW v p) - φ v * φ p.1)) := fun p => by
    change kerB v p * ((unitMaxwellian (postV v p) + κ * sqM (postV v p) * φ (postV v p)) *
      (unitMaxwellian (postW v p) + κ * sqM (postW v p) * φ (postW v p)) -
      (unitMaxwellian v + κ * sqM v * φ v) * (unitMaxwellian p.1 + κ * sqM p.1 * φ p.1)) = _
    simp only [← sqM_sq]
    have h := sqM_post v p
    have ha := (sqM_pos (postV v p)).ne'
    have hb := (sqM_pos (postW v p)).ne'
    have hd := (sqM_pos p.1).ne'
    generalize φ (postV v p) = f1 at *
    generalize φ (postW v p) = f2 at *
    generalize φ v = f3 at *
    generalize φ p.1 = f4 at *
    generalize sqM (postV v p) = a at *
    generalize sqM (postW v p) = b at *
    generalize sqM v = c at *
    generalize sqM p.1 = d at *
    generalize kerB v p = B at *
    have e1 : c ^ 2 * d ^ 2 * (f1 / a) = a * b ^ 2 * f1 := by
      rw [← mul_pow, ← h]; field_simp
    have e2 : c ^ 2 * d ^ 2 * (f2 / b) = a ^ 2 * b * f2 := by
      rw [← mul_pow, ← h]; field_simp
    have e3 : c ^ 2 * d ^ 2 * (f4 / d) = c ^ 2 * d * f4 := by field_simp
    linear_combination B * (a * b + c * d + κ ^ 2 * f1 * f2) * h - κ * B * e1 - κ * B * e2 + κ * B * e3
  refine ⟨(((i1.const_mul (κ * sqM v ^ 2)).sub (i2.const_mul (κ * sqM v * φ v))).add
    (i3.const_mul (κ ^ 2 * sqM v))).congr (ae_of_all _ fun p => (e p).symm), ?_⟩
  unfold collisionIntegral
  simp only [e]
  have j1 := i1.const_mul (κ * sqM v ^ 2)
  have j2 := i2.const_mul (κ * sqM v * φ v)
  refine (integral_add (j1.sub j2) (i3.const_mul (κ ^ 2 * sqM v))).trans ?_
  refine (congrArg (· + _) (integral_sub j1 j2)).trans ?_
  simp only [integral_const_mul]
  rw [h2, kernel_eq_collision hφ hC v]
  ring

end Scalar

/-! ### Values at a point of space -/

section Values

variable {s : ℕ}

/-- The values of `𝒦 f` are the scalar kernel integrals of the values of `f`. -/
lemma eval_kernelOp (hs : 2 ≤ s) (F : VelY (Hs s)) (v x : Vec3) :
    (kernelOp (velFn F) v).eval x = ∫ w : Vec3, carlemanKernel 1 v w * (velFn F w).eval x := by
  obtain ⟨_, E, _, hE, _⟩ := exists_evalCLM hs
  unfold kernelOp
  rw [← hE, ← (E x).integral_comp_comm (kernelOp_integrable F v)]
  simp only [map_smul]
  simp only [hE, smul_eq_mul]

/-- The values of `Γ(f, f)`. -/
lemma eval_gammaOp (hs : 2 ≤ s) {A : SpaceAlgebra (Hs s)} (hA : IsPointwiseAlgebra A) (F : VelY (Hs s))
    (v x : Vec3) :
    (gammaOp A (velFn F) (velFn F) v).eval x = ∫ p : Vec3 × UnitSphere3, kerB v p * sqM p.1 *
      ((velFn F (postV v p)).eval x * (velFn F (postW v p)).eval x -
        (velFn F v).eval x * (velFn F p.1).eval x) ∂((volume : Measure Vec3).prod sphereMeasure3) := by
  obtain ⟨_, E, _, hE, _⟩ := exists_evalCLM hs
  obtain ⟨h1, h2⟩ := gammaOp_integrable A F F v
  unfold gammaOp
  rw [← hE, map_smul, ← (E x).integral_comp_comm ((((h1.add h1).sub h2).sub h2).congr (ae_of_all _ fun p => by
    simp only [Pi.add_apply, Pi.sub_apply, smul_add, smul_sub])), smul_eq_mul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [map_smul, map_sub, map_add]
  simp only [hE, hA.1, smul_eq_mul]
  unfold kerB sqM postV postW
  ring

/-- The values of an element of `Y` are bounded and continuous in the velocity. -/
lemma eval_velFn_bounds (hs : 2 ≤ s) (F : VelY (Hs s)) (x : Vec3) :
    Continuous (fun w => (velFn F w).eval x) ∧ ∃ C : ℝ, ∀ w, |(velFn F w).eval x| ≤ C := by
  obtain ⟨C, E, hC0, hE, hC⟩ := exists_evalCLM hs
  have hm : Continuous weightM := Real.continuous_sqrt.comp (continuous_const.add H2.continuous_normSq3)
  have hc : Continuous (fun w => velFn F w) :=
    ((hm.pow 4).inv₀ fun w => (pow_pos (weightM_pos w) 4).ne').smul F.continuous
  refine ⟨?_, C * ‖F‖, fun w => ?_⟩
  · simp only [← hE]
    exact (E x).continuous.comp hc
  · rw [← hE, ← Real.norm_eq_abs]
    exact ((E x).le_opNorm _).trans (mul_le_mul (hC x) (norm_velFn_le F w) (norm_nonneg _) hC0)

/-- The values of the right side of the perturbation equation. -/
lemma eval_source (hs : 2 ≤ s) {A : SpaceAlgebra (Hs s)} (κ : ℝ) (F : VelY (Hs s)) (v x : Vec3) :
    (collisionSource A κ F v - ((κ ^ 2)⁻¹ * collisionFreq v) • velFn F v).eval x =
      (κ ^ 2)⁻¹ * (kernelOp (velFn F) v).eval x + κ⁻¹ * (gammaOp A (velFn F) (velFn F) v).eval x -
        (κ ^ 2)⁻¹ * collisionFreq v * (velFn F v).eval x := by
  obtain ⟨_, E, _, hE, _⟩ := exists_evalCLM hs
  unfold collisionSource
  simp only [← hE, map_sub, map_add, map_smul, smul_eq_mul]

end Values

end HardSphereFluctuations.Proofs.Background.ClassicalAux
