-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Cutoff.Basic
import HardSphereFluctuations.Lemma62.H2_Basic
import HardSphereFluctuations.Lemma62.H2_LinBoltz
import HardSphereFluctuations.Proofs.Background.Positivity.Products
import HardSphereFluctuations.Proofs.OperatorAndBackground
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The bilinear collision integral of functions with a Gaussian bound

By conservation of energy `𝒬(f, g)` is bounded by `C m(v) e^{-α |v|²}` for `|f|, |g| ≤ e^{-α |v|²}`, with one constant
for all `α ≥ 1/10`. On the continuous functions with a bound `B e^{-|v|²/10}` the integral converges and is bilinear.
-/

namespace HardSphereFluctuations.Proofs.Cutoff

open scoped BigOperators
open MeasureTheory Set HardSphereFluctuations.Lemma62
open HardSphereFluctuations.Proofs.Background

/-- The functions of the velocity on which `𝒬` is used: continuous with a bound `B e^{-|v|²/10}`. -/
def IsGauss (f : Vec3 → ℝ) : Prop := Continuous f ∧ ∃ B : ℝ, ∀ w, |f w| ≤ B * gauss (1 / 10) w

lemma const_nonneg_of_bound {f : Vec3 → ℝ} {B α : ℝ} (h : ∀ w, |f w| ≤ B * gauss α w) : 0 ≤ B :=
  (mul_nonneg_iff_of_pos_right (gauss_pos α 0)).mp ((abs_nonneg _).trans (h 0))

lemma continuous_pairIntegrand {f g : Vec3 → ℝ} (hf : Continuous f) (hg : Continuous g) (v : Vec3) :
    Continuous (pairIntegrand f g v) := by
  have hB : Continuous (fun p : Vec3 × UnitSphere3 => collisionKernelB v p.1 (WithLp.ofLp p.2.1)) :=
    continuous_const.max (H2.continuous_dot_omega v)
  exact hB.mul (((hf.comp (H2.continuous_postV v)).mul (hg.comp (H2.continuous_postVStar v))).sub
    (continuous_const.mul (hg.comp continuous_fst)))

/-- The pointwise bound of the integrand. -/
lemma abs_pairIntegrand_le {α B₁ B₂ : ℝ} (hα : 1 / 10 ≤ α) {f g : Vec3 → ℝ}
    (hf : ∀ w, |f w| ≤ B₁ * gauss α w) (hg : ∀ w, |g w| ≤ B₂ * gauss α w) (v : Vec3) (p : Vec3 × UnitSphere3) :
    |pairIntegrand f g v p| ≤
      4 * (B₁ * B₂) * (weightM v * gauss α v) * (weightM p.1 * Real.exp (-(1 / 10 * normSq3 p.1))) := by
  have hB₁ := const_nonneg_of_bound hf
  have hB₂ := const_nonneg_of_bound hg
  have hE := (HardSphereFluctuations.Proofs.elastic_collision_invariants_proof v p.1 (WithLp.ofLp p.2.1)
    (PositivityAux.sphere_normSq3 p.2)).2.1
  set y := postCollisionV v p.1 (WithLp.ofLp p.2.1)
  set z := postCollisionVStar v p.1 (WithLp.ofLp p.2.1)
  have hprod : ∀ a b : Vec3, normSq3 a + normSq3 b = normSq3 v + normSq3 p.1 →
      |f a * g b| ≤ B₁ * B₂ * (gauss α v * gauss (1 / 10) p.1) := fun a b hab => by
    rw [abs_mul]
    refine (mul_le_mul (hf a) (hg b) (abs_nonneg _) (mul_nonneg hB₁ (gauss_pos _ _).le)).trans ?_
    have h1 : gauss α a * gauss α b = gauss α v * gauss α p.1 := by
      unfold gauss
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      linear_combination (-α) * hab
    calc B₁ * gauss α a * (B₂ * gauss α b) = B₁ * B₂ * (gauss α v * gauss α p.1) := by rw [← h1]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (gauss_anti hα _) (gauss_pos _ _).le)
          (mul_nonneg hB₁ hB₂)
  have hK := PositivityAux.collisionKernelB_le v p.1 _ (PositivityAux.sphere_normSq3 p.2)
  have hK0 : 0 ≤ collisionKernelB v p.1 (WithLp.ofLp p.2.1) := le_max_left _ _
  have hsum : |f y * g z - f v * g p.1| ≤ 2 * (B₁ * B₂ * (gauss α v * gauss (1 / 10) p.1)) :=
    (abs_sub _ _).trans (by linarith [hprod y z hE, hprod v p.1 rfl])
  have hm : 0 ≤ weightM v * weightM p.1 := mul_nonneg (weightM_pos v).le (weightM_pos _).le
  unfold pairIntegrand
  rw [abs_mul, abs_of_nonneg hK0]
  refine (mul_le_mul hK hsum (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
  unfold gauss
  ring

/-- `|𝒬(f, g)(v)| ≤ C B₁ B₂ m(v) e^{-α |v|²}` for `|f| ≤ B₁ e^{-α |v|²}`, `|g| ≤ B₂ e^{-α |v|²}`, with one constant for all
`α ≥ 1/10`. -/
theorem pair_bound : ∃ Cc : ℝ, 0 ≤ Cc ∧ ∀ α : ℝ, 1 / 10 ≤ α → ∀ f g : Vec3 → ℝ, ∀ B₁ B₂ : ℝ,
    (∀ w, |f w| ≤ B₁ * gauss α w) → (∀ w, |g w| ≤ B₂ * gauss α w) → ∀ v : Vec3,
      |pairIntegral f g v| ≤ Cc * (B₁ * B₂) * (weightM v * gauss α v) := by
  set K : ℝ := ∫ p : Vec3 × UnitSphere3, weightM p.1 * Real.exp (-(1 / 10 * normSq3 p.1))
    ∂((volume : Measure Vec3).prod sphereMeasure3) with hK
  have hK0 : 0 ≤ K := integral_nonneg fun p => mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
  refine ⟨4 * K, by positivity, fun α hα f g B₁ B₂ hf hg v => ?_⟩
  have h := norm_integral_le_of_norm_le
    (PositivityAux.integrable_weight_exp_prod.const_mul (4 * (B₁ * B₂) * (weightM v * gauss α v)))
    (ae_of_all _ fun p => (Real.norm_eq_abs _).le.trans (abs_pairIntegrand_le hα hf hg v p))
  rw [integral_const_mul, ← hK, Real.norm_eq_abs] at h
  exact h.trans (le_of_eq (by ring))

namespace IsGauss

variable {f g h : Vec3 → ℝ}

lemma of_le {α B : ℝ} (hα : 1 / 10 ≤ α) (hc : Continuous f) (hb : ∀ w, |f w| ≤ B * gauss α w) : IsGauss f :=
  ⟨hc, B, fun w => (hb w).trans (mul_le_mul_of_nonneg_left (gauss_anti hα w) (const_nonneg_of_bound hb))⟩

lemma add (hf : IsGauss f) (hg : IsGauss g) : IsGauss (fun w => f w + g w) := by
  obtain ⟨B₁, h₁⟩ := hf.2
  obtain ⟨B₂, h₂⟩ := hg.2
  exact ⟨hf.1.add hg.1, B₁ + B₂, fun w => (abs_add_le _ _).trans (by linarith [h₁ w, h₂ w])⟩

lemma const_mul (c : ℝ) (hf : IsGauss f) : IsGauss (fun w => c * f w) := by
  obtain ⟨B, h⟩ := hf.2
  refine ⟨continuous_const.mul hf.1, |c| * B, fun w => ?_⟩
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h w) (abs_nonneg _)

lemma sub (hf : IsGauss f) (hg : IsGauss g) : IsGauss (fun w => f w - g w) := by
  obtain ⟨B₁, h₁⟩ := hf.2
  obtain ⟨B₂, h₂⟩ := hg.2
  exact ⟨hf.1.sub hg.1, B₁ + B₂, fun w => (abs_sub _ _).trans (by linarith [h₁ w, h₂ w])⟩

lemma integrable (hf : IsGauss f) (hg : IsGauss g) (v : Vec3) :
    Integrable (pairIntegrand f g v) ((volume : Measure Vec3).prod sphereMeasure3) := by
  obtain ⟨B₁, h₁⟩ := hf.2
  obtain ⟨B₂, h₂⟩ := hg.2
  exact (PositivityAux.integrable_weight_exp_prod.const_mul (4 * (B₁ * B₂) * (weightM v * gauss (1 / 10) v))).mono'
    (continuous_pairIntegrand hf.1 hg.1 v).aestronglyMeasurable
    (ae_of_all _ fun p => (Real.norm_eq_abs _).le.trans (abs_pairIntegrand_le le_rfl h₁ h₂ v p))

lemma pair_add_left (hf : IsGauss f) (hg : IsGauss g) (hh : IsGauss h) (v : Vec3) :
    pairIntegral (fun w => f w + g w) h v = pairIntegral f h v + pairIntegral g h v := by
  unfold pairIntegral
  rw [← integral_add (hf.integrable hh v) (hg.integrable hh v)]
  exact integral_congr_ae (ae_of_all _ fun p => by simp only [pairIntegrand]; ring)

lemma pair_add_right (hf : IsGauss f) (hg : IsGauss g) (hh : IsGauss h) (v : Vec3) :
    pairIntegral h (fun w => f w + g w) v = pairIntegral h f v + pairIntegral h g v := by
  unfold pairIntegral
  rw [← integral_add (hh.integrable hf v) (hh.integrable hg v)]
  exact integral_congr_ae (ae_of_all _ fun p => by simp only [pairIntegrand]; ring)

lemma pair_sub_left (hf : IsGauss f) (hg : IsGauss g) (hh : IsGauss h) (v : Vec3) :
    pairIntegral (fun w => f w - g w) h v = pairIntegral f h v - pairIntegral g h v := by
  unfold pairIntegral
  rw [← integral_sub (hf.integrable hh v) (hg.integrable hh v)]
  exact integral_congr_ae (ae_of_all _ fun p => by simp only [pairIntegrand]; ring)

lemma pair_sub_right (hf : IsGauss f) (hg : IsGauss g) (hh : IsGauss h) (v : Vec3) :
    pairIntegral h (fun w => f w - g w) v = pairIntegral h f v - pairIntegral h g v := by
  unfold pairIntegral
  rw [← integral_sub (hh.integrable hf v) (hh.integrable hg v)]
  exact integral_congr_ae (ae_of_all _ fun p => by simp only [pairIntegrand]; ring)

end IsGauss

/-- `𝒬(c f, d g) = c d 𝒬(f, g)`, without a hypothesis on convergence. -/
lemma pairIntegral_mul_mul (c d : ℝ) (f g : Vec3 → ℝ) (v : Vec3) :
    pairIntegral (fun w => c * f w) (fun w => d * g w) v = c * d * pairIntegral f g v := by
  unfold pairIntegral
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun p => by simp only [pairIntegrand]; ring)

/-- `𝒞(f + h, f + h) = 𝒞(f, f) + 𝒬(f, h) + 𝒬(h, f) + 𝒬(h, h)`. -/
lemma collisionIntegral_add {f h : Vec3 → ℝ} (hf : IsGauss f) (hh : IsGauss h) (v : Vec3) :
    collisionIntegral (fun w => f w + h w) v =
      collisionIntegral f v + (pairIntegral f h v + pairIntegral h f v + pairIntegral h h v) := by
  rw [collisionIntegral_eq, collisionIntegral_eq, hf.pair_add_left hh (hf.add hh), hf.pair_add_right hh hf,
    hf.pair_add_right hh hh]
  ring

/-- The Maxwellian is an equilibrium: `𝒞(M, M) = 0`. -/
lemma collisionIntegral_maxwellian (v : Vec3) : collisionIntegral unitMaxwellian v = 0 := by
  unfold collisionIntegral
  refine integral_eq_zero_of_ae (ae_of_all _ fun p => ?_)
  have hE := (HardSphereFluctuations.Proofs.elastic_collision_invariants_proof v p.1 (WithLp.ofLp p.2.1)
    (PositivityAux.sphere_normSq3 p.2)).2.1
  have key : ∀ y z : Vec3, unitMaxwellian y * unitMaxwellian z =
      ((2 * Real.pi) ^ (-(3 : ℝ) / 2)) ^ 2 * Real.exp (-(normSq3 y + normSq3 z) / 2) := fun y z => by
    unfold unitMaxwellian
    rw [show -(normSq3 y + normSq3 z) / 2 = -(normSq3 y) / 2 + -(normSq3 z) / 2 by ring, Real.exp_add]
    ring
  simp only [collisionIntegrand, key, hE, sub_self, mul_zero, Pi.zero_apply]

end HardSphereFluctuations.Proofs.Cutoff
