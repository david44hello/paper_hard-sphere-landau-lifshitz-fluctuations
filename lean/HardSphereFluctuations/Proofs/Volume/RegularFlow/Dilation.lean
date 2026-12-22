-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.VolumeLimit
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

@[expose] public section

/-!
# The dilation in space and time of a classical solution

With `y = l x` and `τ = l t / κ` the function `f(τ, y, v) = (κ l)⁻¹ F(κ τ / l, y / l, v)` solves (4.1) with `κ = 1` if `F` solves (4.1):
all terms get the factor `(κ l)⁻²`. The integral over phase space gets the factor `(κ l)⁻¹ l³`.
-/

namespace HardSphereFluctuations.Proofs.Volume.RegularFlowAux

open scoped BigOperators
open MeasureTheory Set

variable {κ T l : ℝ}

lemma norm3_dilation {a : ℝ} (ha : 0 < a) (x : Vec3) : norm3 (a • x) = a * norm3 x := by
  have h1 : normSq3 (a • x) = a ^ 2 * normSq3 x := by
    simp only [normSq3, dot3, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]
    ring
  rw [norm3, h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha.le]
  rfl

/-! ### The mass -/

/-- The map `(y, v) ↦ (y / l, v)` scales the measure `dy dv` by `l³`. -/
lemma map_inv_dilation (hl : 0 < l) :
    Measure.map (fun z : Phase => ((l⁻¹ • z.1, z.2) : Phase)) volume = ENNReal.ofReal (l ^ 3) • volume := by
  have h1 : Measure.map (fun x : Vec3 => l⁻¹ • x) volume = ENNReal.ofReal (l ^ 3) • (volume : Measure Vec3) := by
    have h := Measure.map_addHaar_smul (volume : Measure Vec3) (inv_ne_zero hl.ne')
    rw [abs_of_pos (by positivity)] at h
    simpa using h
  have h2 := Measure.map_prod_map (volume : Measure Vec3) (volume : Measure Vec3)
    (show Measurable (fun x : Vec3 => l⁻¹ • x) from measurable_const_smul l⁻¹) measurable_id
  rw [Measure.map_id, h1, Measure.prod_smul_left] at h2
  exact h2.symm

/-- The mass of the rescaled datum. No integrability is needed. -/
theorem integral_scaledDatum (hl : 0 < l) (G : Vec3 → Vec3 → ℝ) :
    ∫ z : Phase, scaledDatum κ l G z.1 z.2 = (κ * l)⁻¹ * (l ^ 3 * cloudMass G) := by
  have hΦ : MeasurableEmbedding (fun z : Phase => ((l⁻¹ • z.1, z.2) : Phase)) :=
    ((Homeomorph.smulOfNeZero l⁻¹ (inv_ne_zero hl.ne')).prodCongr (Homeomorph.refl Vec3)).measurableEmbedding
  have h1 : ∫ z : Phase, G (l⁻¹ • z.1) z.2 = l ^ 3 * cloudMass G := by
    rw [cloudMass, ← hΦ.integral_map (μ := (volume : Measure Phase)) (fun z : Phase => G z.1 z.2),
      map_inv_dilation hl, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  unfold scaledDatum
  rw [integral_const_mul, h1]

/-! ### The equation -/

lemma scaled_time_mem (hκ : 0 < κ) (hl : 0 < l) {τ : ℝ} (hτ : τ ∈ Icc 0 (l * (T / κ))) : κ / l * τ ∈ Icc 0 T := by
  refine ⟨mul_nonneg (by positivity) hτ.1, (mul_le_mul_of_nonneg_left hτ.2 (by positivity)).trans (le_of_eq ?_)⟩
  field_simp

lemma collisionIntegrand_const_mul (c : ℝ) (g : Vec3 → ℝ) (v : Vec3) :
    collisionIntegrand (fun w => c * g w) v = fun p => c ^ 2 * collisionIntegrand g v p := by
  funext p
  unfold collisionIntegrand
  ring

lemma collisionIntegral_const_mul (c : ℝ) (g : Vec3 → ℝ) (v : Vec3) :
    collisionIntegral (fun w => c * g w) v = c ^ 2 * collisionIntegral g v := by
  unfold collisionIntegral
  rw [collisionIntegrand_const_mul, integral_const_mul]

variable {F : ℝ → Vec3 → Vec3 → ℝ}

/-- The time derivative of the rescaled function. -/
lemma hasDerivWithinAt_scaledFlow (hκ : 0 < κ) (hl : 0 < l) {τ : ℝ} (y v : Vec3) {D : ℝ}
    (h : HasDerivWithinAt (fun r => F r (l⁻¹ • y) v) D (Icc 0 T) (κ / l * τ)) :
    HasDerivWithinAt (fun r => scaledFlow κ l F r y v) ((κ * l)⁻¹ * (κ / l * D)) (Icc 0 (l * (T / κ))) τ := by
  have h1 : HasDerivWithinAt (fun r : ℝ => κ / l * r) (κ / l) (Icc 0 (l * (T / κ))) τ := by
    simpa using ((hasDerivAt_id τ).const_mul (κ / l)).hasDerivWithinAt
  have h2 := h.scomp τ h1 fun r hr => scaled_time_mem hκ hl hr
  exact h2.const_mul (κ * l)⁻¹

/-- The derivative in space of the rescaled function. -/
lemma hasFDerivAt_scaledFlow (l : ℝ) {τ : ℝ} (y v : Vec3) {D : Vec3}
    (h : HasFDerivAt (fun x => F (κ / l * τ) x v)
      (∑ i : Fin 3, D i • (ContinuousLinearMap.proj i : Vec3 →L[ℝ] ℝ)) (l⁻¹ • y)) :
    HasFDerivAt (fun x => scaledFlow κ l F τ x v)
      (∑ i : Fin 3, ((κ * l)⁻¹ * (l⁻¹ * D i)) • (ContinuousLinearMap.proj i : Vec3 →L[ℝ] ℝ)) y := by
  have h2 : HasFDerivAt (fun x : Vec3 => l⁻¹ • x) (l⁻¹ • ContinuousLinearMap.id ℝ Vec3) y :=
    (hasFDerivAt_id y).const_smul l⁻¹
  refine ((HasFDerivAt.comp y (f := fun x : Vec3 => l⁻¹ • x) h h2).const_mul (κ * l)⁻¹).congr_fderiv ?_
  ext e
  simp only [Fin.sum_univ_three, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.proj_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The rescaled function solves the equation with `κ = 1` on `[0, l T / κ]`. -/
theorem classical_scaledFlow (hκ : 0 < κ) (hl : 0 < l) (h : IsClassicalBoltzmannSolution κ T F) :
    IsClassicalBoltzmannSolution 1 (l * (T / κ)) (scaledFlow κ l F) := by
  obtain ⟨Ft, Fx, hFt, hFx, heq⟩ := h.equation
  have hmap : Continuous (fun q : ℝ × Vec3 × Vec3 => (κ / l * q.1, l⁻¹ • q.2.1, q.2.2)) := by fun_prop
  have hmaps : MapsTo (fun q : ℝ × Vec3 × Vec3 => (κ / l * q.1, l⁻¹ • q.2.1, q.2.2))
      (Icc 0 (l * (T / κ)) ×ˢ univ) (Icc 0 T ×ˢ univ) := fun q hq => ⟨scaled_time_mem hκ hl hq.1, mem_univ _⟩
  refine ⟨continuousOn_const.mul (h.continuousOn.comp hmap.continuousOn hmaps), fun τ hτ y v => ?_,
    fun τ y v => (κ * l)⁻¹ * (κ / l * Ft (κ / l * τ) (l⁻¹ • y) v),
    fun τ y v i => (κ * l)⁻¹ * (l⁻¹ * Fx (κ / l * τ) (l⁻¹ • y) v i),
    continuousOn_const.mul (continuousOn_const.mul (hFt.comp hmap.continuousOn hmaps)),
    continuousOn_pi.mpr fun i => continuousOn_const.mul (continuousOn_const.mul
      ((continuous_apply i).comp_continuousOn (hFx.comp hmap.continuousOn hmaps))),
    fun τ hτ y v => ⟨?_, ?_, ?_⟩⟩
  · unfold scaledFlow
    rw [collisionIntegrand_const_mul]
    exact (h.integrable _ (scaled_time_mem hκ hl hτ) _ v).const_mul _
  · exact hasDerivWithinAt_scaledFlow hκ hl y v (heq _ (scaled_time_mem hκ hl hτ) (l⁻¹ • y) v).1
  · exact hasFDerivAt_scaledFlow l y v (heq _ (scaled_time_mem hκ hl hτ) (l⁻¹ • y) v).2.1
  · have h1 := (heq _ (scaled_time_mem hκ hl hτ) (l⁻¹ • y) v).2.2
    have h2 : collisionIntegral (scaledFlow κ l F τ y) v =
        (κ * l)⁻¹ ^ 2 * collisionIntegral (F (κ / l * τ) (l⁻¹ • y)) v :=
      collisionIntegral_const_mul _ _ v
    have h3 : dot3 v (fun i => (κ * l)⁻¹ * (l⁻¹ * Fx (κ / l * τ) (l⁻¹ • y) v i)) =
        (l ^ 2)⁻¹ * (κ⁻¹ * dot3 v (Fx (κ / l * τ) (l⁻¹ • y) v)) := by
      simp only [dot3, Fin.sum_univ_three]
      field_simp
    have h4 : (κ * l)⁻¹ * (κ / l * Ft (κ / l * τ) (l⁻¹ • y) v) = (l ^ 2)⁻¹ * Ft (κ / l * τ) (l⁻¹ • y) v := by
      field_simp
    have h5 : (κ * l)⁻¹ ^ 2 = (l ^ 2)⁻¹ * (κ ^ 2)⁻¹ := by
      field_simp
    simp only [h2, h3, h4, h5, one_pow, inv_one, one_mul]
    rw [← mul_add, h1, mul_assoc]

end HardSphereFluctuations.Proofs.Volume.RegularFlowAux
