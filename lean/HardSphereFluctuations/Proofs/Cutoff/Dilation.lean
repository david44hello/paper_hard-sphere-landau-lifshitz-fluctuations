-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.Background
import HardSphereFluctuations.Proofs.Background.Positivity
import HardSphereFluctuations.Proofs.Background.FluidFields
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Positivity for an arbitrary Gaussian exponent

If `F` solves (4.1), so does `λ⁴ F(t, λ x, λ v)` for `λ > 0`. With `λ = 1 / (2 √γ)` a bound `C e^{-γ |v|²}` becomes a bound by a
multiple of `√M`, for which positivity is known.
-/

namespace HardSphereFluctuations.Proofs.Cutoff

open scoped BigOperators
open MeasureTheory Set

/-- The dilation of `v_*` scales the measure `dv_* dω` by `λ⁻³`. -/
lemma map_dilation {lam : ℝ} (hlam : 0 < lam) :
    Measure.map (fun p : Vec3 × UnitSphere3 => (lam • p.1, p.2)) ((volume : Measure Vec3).prod sphereMeasure3) =
      ENNReal.ofReal (lam ^ 3)⁻¹ • ((volume : Measure Vec3).prod sphereMeasure3) := by
  have : IsFiniteMeasure sphereMeasure3 := by unfold sphereMeasure3; infer_instance
  have h1 : Measure.map (fun w : Vec3 => lam • w) volume = ENNReal.ofReal (lam ^ 3)⁻¹ • (volume : Measure Vec3) := by
    have h := Measure.map_addHaar_smul (volume : Measure Vec3) hlam.ne'
    rw [abs_of_pos (by positivity)] at h
    simpa using h
  have h2 := Measure.map_prod_map (volume : Measure Vec3) sphereMeasure3
    (show Measurable (fun w : Vec3 => lam • w) from measurable_const_smul lam) measurable_id
  rw [Measure.map_id, h1, Measure.prod_smul_left] at h2
  exact h2.symm

lemma collisionIntegrand_dilation {lam : ℝ} (hlam : 0 < lam) (f : Vec3 → ℝ) (v : Vec3) (p : Vec3 × UnitSphere3) :
    collisionIntegrand (fun w => f (lam • w)) v p = lam⁻¹ * collisionIntegrand f (lam • v) (lam • p.1, p.2) := by
  have hd : ∀ ω : Vec3, dot3 (sub3 (lam • v) (lam • p.1)) ω = lam * dot3 (sub3 v p.1) ω := fun ω => by
    simp only [dot3, sub3, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]; ring
  have h1 : postCollisionV (lam • v) (lam • p.1) (WithLp.ofLp p.2.1) =
      lam • postCollisionV v p.1 (WithLp.ofLp p.2.1) := by
    funext i; simp only [postCollisionV, hd, Pi.smul_apply, smul_eq_mul]; ring
  have h2 : postCollisionVStar (lam • v) (lam • p.1) (WithLp.ofLp p.2.1) =
      lam • postCollisionVStar v p.1 (WithLp.ofLp p.2.1) := by
    funext i; simp only [postCollisionVStar, hd, Pi.smul_apply, smul_eq_mul]; ring
  have h3 : collisionKernelB (lam • v) (lam • p.1) (WithLp.ofLp p.2.1) =
      lam * collisionKernelB v p.1 (WithLp.ofLp p.2.1) := by
    unfold collisionKernelB
    rw [hd, mul_max_of_nonneg _ _ hlam.le, mul_zero]
  unfold collisionIntegrand
  simp only [h1, h2, h3]
  field_simp

/-- The collision integral of a dilation: `𝒞(F(λ ·), F(λ ·))(v) = λ⁻⁴ 𝒞(F, F)(λ v)`, with the same convergence. -/
theorem collision_dilation {lam : ℝ} (hlam : 0 < lam) (f : Vec3 → ℝ) (v : Vec3) :
    (Integrable (collisionIntegrand f (lam • v)) ((volume : Measure Vec3).prod sphereMeasure3) →
      Integrable (collisionIntegrand (fun w => f (lam • w)) v) ((volume : Measure Vec3).prod sphereMeasure3)) ∧
    collisionIntegral (fun w => f (lam • w)) v = (lam ^ 4)⁻¹ * collisionIntegral f (lam • v) := by
  have hΦ : MeasurableEmbedding (fun p : Vec3 × UnitSphere3 => (lam • p.1, p.2)) :=
    ((Homeomorph.smulOfNeZero lam hlam.ne').prodCongr (Homeomorph.refl UnitSphere3)).measurableEmbedding
  have hfun : collisionIntegrand (fun w => f (lam • w)) v =
      fun p => lam⁻¹ * collisionIntegrand f (lam • v) (lam • p.1, p.2) :=
    funext fun p => collisionIntegrand_dilation hlam f v p
  constructor
  · intro hi
    have h1 : Integrable (collisionIntegrand f (lam • v)) (Measure.map
        (fun p : Vec3 × UnitSphere3 => (lam • p.1, p.2)) ((volume : Measure Vec3).prod sphereMeasure3)) := by
      rw [map_dilation hlam]
      exact hi.smul_measure ENNReal.ofReal_ne_top
    rw [hfun]
    exact (hΦ.integrable_map_iff.mp h1).const_mul _
  · unfold collisionIntegral
    rw [hfun, integral_const_mul,
      ← hΦ.integral_map (μ := (volume : Measure Vec3).prod sphereMeasure3) (collisionIntegrand f (lam • v)),
      map_dilation hlam, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul, ← mul_assoc]
    congr 1
    field_simp

/-- The dilation `λ⁴ F(t, λ x, λ v)` of a classical solution is a classical solution. -/
theorem classical_dilation {κ T lam : ℝ} (hlam : 0 < lam) {F : ℝ → Vec3 → Vec3 → ℝ}
    (h : IsClassicalBoltzmannSolution κ T F) :
    IsClassicalBoltzmannSolution κ T (fun t x v => lam ^ 4 * F t (lam • x) (lam • v)) := by
  obtain ⟨Ft, Fx, hFt, hFx, heq⟩ := h.equation
  have hmap : Continuous (fun q : ℝ × Vec3 × Vec3 => (q.1, lam • q.2.1, lam • q.2.2)) := by fun_prop
  have hmaps : MapsTo (fun q : ℝ × Vec3 × Vec3 => (q.1, lam • q.2.1, lam • q.2.2)) (Icc 0 T ×ˢ univ)
      (Icc 0 T ×ˢ univ) := fun q hq => ⟨hq.1, mem_univ _⟩
  have hcoll : ∀ (g : Vec3 → ℝ) (c : ℝ) (v : Vec3), collisionIntegrand (fun u => c * g u) v =
      fun p => c ^ 2 * collisionIntegrand g v p := fun g c v => funext fun p => by
    unfold collisionIntegrand; ring
  refine ⟨continuousOn_const.mul (h.continuousOn.comp hmap.continuousOn hmaps), fun t ht x v => ?_,
    fun t x v => lam ^ 4 * Ft t (lam • x) (lam • v), fun t x v i => lam ^ 5 * Fx t (lam • x) (lam • v) i,
    continuousOn_const.mul (hFt.comp hmap.continuousOn hmaps),
    continuousOn_pi.mpr fun i => continuousOn_const.mul
      ((continuous_apply i).comp_continuousOn (hFx.comp hmap.continuousOn hmaps)),
    fun t ht x v => ⟨(heq t ht (lam • x) (lam • v)).1.const_mul _, ?_, ?_⟩⟩
  · refine (collision_dilation hlam (fun u => lam ^ 4 * F t (lam • x) u) v).1 ?_
    rw [hcoll]
    exact (h.integrable t ht (lam • x) (lam • v)).const_mul _
  · have h1 := (heq t ht (lam • x) (lam • v)).2.1
    have h2 : HasFDerivAt (fun y : Vec3 => lam • y) (lam • ContinuousLinearMap.id ℝ Vec3) x :=
      (hasFDerivAt_id x).const_smul lam
    refine ((HasFDerivAt.comp x (f := fun y : Vec3 => lam • y) h1 h2).const_mul (lam ^ 4)).congr_fderiv ?_
    ext e
    simp only [Fin.sum_univ_three, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.proj_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · have h1 := (heq t ht (lam • x) (lam • v)).2.2
    have h5 : collisionIntegral (fun w => lam ^ 4 * F t (lam • x) (lam • w)) v =
        (lam ^ 4)⁻¹ * collisionIntegral (fun u => lam ^ 4 * F t (lam • x) u) (lam • v) :=
      (collision_dilation hlam (fun u => lam ^ 4 * F t (lam • x) u) v).2
    have h2 : collisionIntegral (fun u => lam ^ 4 * F t (lam • x) u) (lam • v) =
        (lam ^ 4) ^ 2 * collisionIntegral (F t (lam • x)) (lam • v) := by
      unfold collisionIntegral
      rw [hcoll, integral_const_mul]
    have h3 : dot3 v (fun i => lam ^ 5 * Fx t (lam • x) (lam • v) i) =
        lam ^ 4 * dot3 (lam • v) (Fx t (lam • x) (lam • v)) := by
      simp only [dot3, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]; ring
    have h4 : (lam ^ 4)⁻¹ * (lam ^ 4) ^ 2 = lam ^ 4 := by field_simp
    simp only [h5, h2, h3]
    linear_combination lam ^ 4 * h1 - (κ ^ 2)⁻¹ * collisionIntegral (F t (lam • x)) (lam • v) * h4

/-- A classical solution with the bound `C e^{-γ |v|²}`, `γ > 0`, and nonnegative data stays nonnegative. -/
theorem classical_nonneg_of_gaussian {κ T C γ : ℝ} (hκ : 0 < κ) (hT : 0 < T) (hγ : 0 < γ)
    {F : ℝ → Vec3 → Vec3 → ℝ} (h : IsClassicalBoltzmannSolution κ T F)
    (hb : ∀ t ∈ Icc 0 T, ∀ x v : Vec3, |F t x v| ≤ C * Real.exp (-(γ * normSq3 v)))
    (h0 : ∀ x v : Vec3, 0 ≤ F 0 x v) : ∀ t ∈ Icc 0 T, ∀ x v : Vec3, 0 ≤ F t x v := by
  set lam : ℝ := 1 / (2 * Real.sqrt γ) with hlamdef
  have hsγ : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ
  have hlam : 0 < lam := by positivity
  have hlam2 : γ * lam ^ 2 = 1 / 4 := by
    rw [hlamdef, div_pow, mul_pow, Real.sq_sqrt hγ.le]; field_simp; norm_num
  set c : ℝ := Real.sqrt ((2 * Real.pi) ^ (-(3 : ℝ) / 2)) with hc
  have hc0 : 0 < c := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos (by positivity) _)
  have hM : ∀ v : Vec3, Real.sqrt (unitMaxwellian v) = c * Real.exp (-(normSq3 v / 4)) := fun v => by
    unfold unitMaxwellian
    rw [Real.sqrt_mul (Real.rpow_nonneg (by positivity) _), ← hc, ← Real.exp_half]
    congr 2; ring
  have hq : ∀ v : Vec3, normSq3 (lam • v) = lam ^ 2 * normSq3 v := fun v => by
    simp only [normSq3, dot3, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]; ring
  have key := Background.classical_nonneg hκ hT (classical_dilation hlam h) (C := lam ^ 4 * C * c⁻¹)
    (fun t ht x v => by
      have h1 := hb t ht (lam • x) (lam • v)
      rw [abs_mul, abs_of_pos (by positivity : 0 < lam ^ 4), hM]
      refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq ?_)
      rw [hq, show γ * (lam ^ 2 * normSq3 v) = normSq3 v / 4 by rw [← mul_assoc, hlam2]; ring]
      field_simp)
    fun x v => mul_nonneg (by positivity) (h0 _ _)
  intro t ht x v
  have h1 := key t ht (lam⁻¹ • x) (lam⁻¹ • v)
  simp only [smul_inv_smul₀ hlam.ne'] at h1
  exact (mul_nonneg_iff_of_pos_left (by positivity)).mp h1

end HardSphereFluctuations.Proofs.Cutoff
