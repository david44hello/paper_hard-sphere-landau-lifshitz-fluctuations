-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.Background
import HardSphereFluctuations.Lemma62.H2_Basic
import HardSphereFluctuations.Lemma62.H2_LinBoltz
import HardSphereFluctuations.Proofs.Background.Positivity.Gronwall
import HardSphereFluctuations.Proofs.Background.Positivity.Products
import HardSphereFluctuations.Proofs.Background.Positivity.Transport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Positivity and uniqueness by the Gaussian weighted comparison

Only the scalar equation is used. A nonnegative quantity `n(t, x, v)` with `n(0) = 0` that satisfies the
linear inequality of `gaussian_gronwall` along the characteristics vanishes. It is applied to the negative part of
`F`, and to `|F₁ - F₂|`.
-/

namespace HardSphereFluctuations.Proofs.Background

open scoped BigOperators
open MeasureTheory Set

/-- The four products in `𝒞` of a function bounded by `e^{-α |v|²}` and a function bounded by `√M`. -/
noncomputable def gaussianCollisionIntegrand (α : ℝ) (v : Vec3) (p : Vec3 × UnitSphere3) : ℝ :=
  collisionKernelB v p.1 (WithLp.ofLp p.2.1) *
    (Real.exp (-(α * normSq3 (postCollisionV v p.1 (WithLp.ofLp p.2.1)))) *
        Real.sqrt (unitMaxwellian (postCollisionVStar v p.1 (WithLp.ofLp p.2.1))) +
      Real.exp (-(α * normSq3 (postCollisionVStar v p.1 (WithLp.ofLp p.2.1)))) *
        Real.sqrt (unitMaxwellian (postCollisionV v p.1 (WithLp.ofLp p.2.1))) +
      Real.exp (-(α * normSq3 v)) * Real.sqrt (unitMaxwellian p.1) +
      Real.exp (-(α * normSq3 p.1)) * Real.sqrt (unitMaxwellian v))

namespace PositivityAux

open HardSphereFluctuations.Lemma62

lemma gaussianCollisionIntegrand_nonneg (α : ℝ) (v : Vec3) (p : Vec3 × UnitSphere3) :
    0 ≤ gaussianCollisionIntegrand α v p :=
  mul_nonneg (le_max_left _ _) (by positivity)

lemma continuous_gaussianCollisionIntegrand (α : ℝ) (v : Vec3) : Continuous (gaussianCollisionIntegrand α v) := by
  have hB : Continuous (fun p : Vec3 × UnitSphere3 => collisionKernelB v p.1 (WithLp.ofLp p.2.1)) :=
    continuous_const.max (H2.continuous_dot_omega v)
  have hexp : Continuous (fun w : Vec3 => Real.exp (-(α * normSq3 w))) :=
    Real.continuous_exp.comp (continuous_const.mul H2.continuous_normSq3).neg
  have hsqrt : Continuous (fun w : Vec3 => Real.sqrt (unitMaxwellian w)) := H2.continuous_hM
  have h1 := H2.continuous_postV v
  have h2 := H2.continuous_postVStar v
  exact hB.mul ((((hexp.comp h1).mul (hsqrt.comp h2)).add ((hexp.comp h2).mul (hsqrt.comp h1))).add
    (continuous_const.mul (hsqrt.comp continuous_fst)) |>.add ((hexp.comp continuous_fst).mul continuous_const))

end PositivityAux

open PositivityAux

/-- By energy conservation these products integrate to at most `C m(v) e^{-α |v|²}`, uniformly for
`1/10 ≤ α ≤ 1/4`. At `α = 0` the gain integral diverges. -/
theorem gaussian_collision_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ α : ℝ, 1 / 10 ≤ α → α ≤ 1 / 4 → ∀ v : Vec3,
    Integrable (gaussianCollisionIntegrand α v) ((volume : Measure Vec3).prod sphereMeasure3) ∧
    (∫ p : Vec3 × UnitSphere3, gaussianCollisionIntegrand α v p
      ∂((volume : Measure Vec3).prod sphereMeasure3)) ≤ C * weightM v * Real.exp (-(α * normSq3 v)) := by
  set K : ℝ := ∫ p : Vec3 × UnitSphere3, weightM p.1 * Real.exp (-(1 / 10 * normSq3 p.1))
    ∂((volume : Measure Vec3).prod sphereMeasure3) with hK
  have hK0 : 0 ≤ K := integral_nonneg fun p => mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
  refine ⟨8 * K, by positivity, fun α hα hα' v => ?_⟩
  have hint := integrable_weight_exp_prod.const_mul (8 * weightM v * Real.exp (-(α * normSq3 v)))
  have hle : ∀ p : Vec3 × UnitSphere3, gaussianCollisionIntegrand α v p ≤
      8 * weightM v * Real.exp (-(α * normSq3 v)) * (weightM p.1 * Real.exp (-(1 / 10 * normSq3 p.1))) :=
    fun p => products_le hα hα' v p.1 _ (sphere_normSq3 p.2)
  have hg : Integrable (gaussianCollisionIntegrand α v) ((volume : Measure Vec3).prod sphereMeasure3) :=
    hint.mono' (continuous_gaussianCollisionIntegrand α v).aestronglyMeasurable (ae_of_all _ fun p => by
      rw [Real.norm_of_nonneg (gaussianCollisionIntegrand_nonneg α v p)]; exact hle p)
  refine ⟨hg, (integral_mono hg hint hle).trans (le_of_eq ?_)⟩
  rw [integral_const_mul, ← hK]
  ring

/-- Gronwall's lemma with the decreasing exponent `α(r) = 1/5 - β (r - a) ≥ 1/10`. The quantity `n ≥ 0` has the
bound `C₀ e^{-|v|²/4}` and vanishes at time `0`. By `hstep`, if `n` vanishes at time `a` and `n(r) ≤ B e^{-α(r) |v|²}` on `[a, t]`,
then `n(t) ≤ C₁ B ∫_a^t m(v) e^{-α(r) |v|²} dr`. Then `n = 0`. -/
theorem gaussian_gronwall {T C₀ C₁ : ℝ} (hT : 0 < T) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    {n : ℝ → Vec3 → Vec3 → ℝ} (hn : ∀ t ∈ Icc 0 T, ∀ x v, 0 ≤ n t x v)
    (hb : ∀ t ∈ Icc 0 T, ∀ x v, n t x v ≤ C₀ * Real.exp (-(normSq3 v / 4)))
    (h0 : ∀ x v, n 0 x v = 0)
    (hstep : ∀ a ∈ Icc 0 T, ∀ t ∈ Icc a T, (∀ x v, n a x v = 0) →
      ∀ (β : ℝ) (B : ℝ), 0 < β → β * (t - a) ≤ 1 / 10 → 0 ≤ B →
      (∀ r ∈ Icc a t, ∀ x v, n r x v ≤ B * Real.exp (-((1 / 5 - β * (r - a)) * normSq3 v))) →
      ∀ x v, n t x v ≤ C₁ * B * ∫ r in a..t, weightM v *
        Real.exp (-((1 / 5 - β * (r - a)) * normSq3 v))) :
    ∀ t ∈ Icc 0 T, ∀ x v, n t x v = 0 :=
  gronwall_all hC₀ hC₁ hn hb h0 hstep

namespace PositivityAux

lemma sqrtM_pos (v : Vec3) : 0 < Real.sqrt (unitMaxwellian v) := Lemma62.H2.hM_pos v

/-- The constant in a bound `|G| ≤ C √M` is nonnegative. -/
lemma const_nonneg {C : ℝ} {G : Vec3 → ℝ} (hG : ∀ v, |G v| ≤ C * Real.sqrt (unitMaxwellian v)) : 0 ≤ C :=
  (mul_nonneg_iff_of_pos_right (sqrtM_pos 0)).mp ((abs_nonneg _).trans (hG 0))

lemma mul_sqrtM_le {C : ℝ} (hC : 0 ≤ C) (v : Vec3) :
    C * Real.sqrt (unitMaxwellian v) ≤ C * Real.exp (-(normSq3 v / 4)) := by
  refine mul_le_mul_of_nonneg_left ((sqrtM_le le_rfl v).trans (le_of_eq ?_)) hC
  congr 1; ring

/-- Where `G ≤ 0`, the collision integral is bounded below by the negative part of `G`. -/
lemma neg_collisionIntegral_le {Cc : ℝ}
    (hcoll : ∀ α : ℝ, 1 / 10 ≤ α → α ≤ 1 / 4 → ∀ v : Vec3,
      Integrable (gaussianCollisionIntegrand α v) ((volume : Measure Vec3).prod sphereMeasure3) ∧
      (∫ p : Vec3 × UnitSphere3, gaussianCollisionIntegrand α v p
        ∂((volume : Measure Vec3).prod sphereMeasure3)) ≤ Cc * weightM v * Real.exp (-(α * normSq3 v)))
    {C B α : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B) (hα : 1 / 10 ≤ α) (hα' : α ≤ 1 / 4) {G : Vec3 → ℝ} {v : Vec3}
    (hi : Integrable (collisionIntegrand G v) ((volume : Measure Vec3).prod sphereMeasure3))
    (hG : ∀ w, |G w| ≤ C * Real.sqrt (unitMaxwellian w))
    (hn : ∀ w, max (-G w) 0 ≤ B * Real.exp (-(α * normSq3 w))) (hv : G v ≤ 0) :
    -collisionIntegral G v ≤ C * B * (Cc * weightM v * Real.exp (-(α * normSq3 v))) := by
  obtain ⟨hgi, hgb⟩ := hcoll α hα hα' v
  have hle : ∀ p, -collisionIntegrand G v p ≤ C * B * gaussianCollisionIntegrand α v p := fun p => by
    have h := neg_collision_le hC hB (Real.exp_pos _).le (Real.exp_pos _).le (Real.exp_pos _).le (Real.exp_pos _).le
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      (hG (postCollisionV v p.1 (WithLp.ofLp p.2.1))) (hG (postCollisionVStar v p.1 (WithLp.ofLp p.2.1))) (hG p.1)
      (hn _) (hn _) (hn v) hv (ed := Real.exp (-(α * normSq3 p.1))) (mc := Real.sqrt (unitMaxwellian v))
    have h' := mul_le_mul_of_nonneg_left h (le_max_left 0 (dot3 (sub3 v p.1) (WithLp.ofLp p.2.1)))
    unfold collisionIntegrand gaussianCollisionIntegrand collisionKernelB
    linarith
  calc -collisionIntegral G v = ∫ p, -collisionIntegrand G v p ∂((volume : Measure Vec3).prod sphereMeasure3) :=
        (integral_neg _).symm
    _ ≤ ∫ p, C * B * gaussianCollisionIntegrand α v p ∂((volume : Measure Vec3).prod sphereMeasure3) :=
        integral_mono hi.neg (hgi.const_mul _) hle
    _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left hgb (mul_nonneg hC hB)

/-- The difference of two collision integrals is bounded by the difference of the arguments. -/
lemma abs_collisionIntegral_sub_le {Cc : ℝ}
    (hcoll : ∀ α : ℝ, 1 / 10 ≤ α → α ≤ 1 / 4 → ∀ v : Vec3,
      Integrable (gaussianCollisionIntegrand α v) ((volume : Measure Vec3).prod sphereMeasure3) ∧
      (∫ p : Vec3 × UnitSphere3, gaussianCollisionIntegrand α v p
        ∂((volume : Measure Vec3).prod sphereMeasure3)) ≤ Cc * weightM v * Real.exp (-(α * normSq3 v)))
    {C B α : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B) (hα : 1 / 10 ≤ α) (hα' : α ≤ 1 / 4) {G₁ G₂ : Vec3 → ℝ} {v : Vec3}
    (hi₁ : Integrable (collisionIntegrand G₁ v) ((volume : Measure Vec3).prod sphereMeasure3))
    (hi₂ : Integrable (collisionIntegrand G₂ v) ((volume : Measure Vec3).prod sphereMeasure3))
    (hG₁ : ∀ w, |G₁ w| ≤ C * Real.sqrt (unitMaxwellian w))
    (hG₂ : ∀ w, |G₂ w| ≤ C * Real.sqrt (unitMaxwellian w))
    (hn : ∀ w, |G₁ w - G₂ w| ≤ B * Real.exp (-(α * normSq3 w))) :
    |collisionIntegral G₁ v - collisionIntegral G₂ v| ≤
      C * B * (Cc * weightM v * Real.exp (-(α * normSq3 v))) := by
  obtain ⟨hgi, hgb⟩ := hcoll α hα hα' v
  have hle : ∀ p, ‖collisionIntegrand G₁ v p - collisionIntegrand G₂ v p‖ ≤
      C * B * gaussianCollisionIntegrand α v p := fun p => by
    have hgain := abs_mul_sub_mul_le hC hB (Real.exp_pos _).le (Real.sqrt_nonneg _)
      (hG₁ (postCollisionVStar v p.1 (WithLp.ofLp p.2.1))) (hG₂ (postCollisionV v p.1 (WithLp.ofLp p.2.1)))
      (hn _) (hn _)
    have hloss := abs_mul_sub_mul_le hC hB (Real.exp_pos _).le (Real.sqrt_nonneg _) (hG₁ p.1) (hG₂ v) (hn _) (hn _)
    have hB0 : 0 ≤ collisionKernelB v p.1 (WithLp.ofLp p.2.1) := le_max_left _ _
    have h := (abs_sub _ _).trans (add_le_add hgain hloss)
    have h' := mul_le_mul_of_nonneg_left h hB0
    rw [← abs_of_nonneg hB0, ← abs_mul, abs_of_nonneg hB0] at h'
    rw [Real.norm_eq_abs]
    unfold collisionIntegrand gaussianCollisionIntegrand
    refine (le_of_eq (congrArg _ ?_)).trans (h'.trans (le_of_eq ?_)) <;> ring
  unfold collisionIntegral
  rw [← integral_sub hi₁ hi₂, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hgi.const_mul _) (ae_of_all _ hle)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hgb (mul_nonneg hC hB)

/-- The exponent stays in `[1/10, 1/4]` on a step. -/
lemma exponent_mem {a t r β : ℝ} (hβ : 0 < β) (hβt : β * (t - a) ≤ 1 / 10) (hr : r ∈ Icc a t) :
    1 / 10 ≤ 1 / 5 - β * (r - a) ∧ 1 / 5 - β * (r - a) ≤ 1 / 4 := by
  have h1 : 0 ≤ β * (r - a) := mul_nonneg hβ.le (by linarith [hr.1])
  have h2 : β * (r - a) ≤ β * (t - a) := mul_le_mul_of_nonneg_left (by linarith [hr.2]) hβ.le
  constructor <;> linarith

end PositivityAux

/-- A classical solution with a Gaussian bound and nonnegative data stays nonnegative. -/
theorem classical_nonneg {κ T C : ℝ} (hκ : 0 < κ) (hT : 0 < T) {F : ℝ → Vec3 → Vec3 → ℝ}
    (h : IsClassicalBoltzmannSolution κ T F)
    (hb : ∀ t ∈ Icc 0 T, ∀ x v : Vec3, |F t x v| ≤ C * Real.sqrt (unitMaxwellian v))
    (h0 : ∀ x v : Vec3, 0 ≤ F 0 x v) : ∀ t ∈ Icc 0 T, ∀ x v : Vec3, 0 ≤ F t x v := by
  have hC : 0 ≤ C := const_nonneg (hb 0 (left_mem_Icc.mpr hT.le) 0)
  obtain ⟨Cc, hCc, hcoll⟩ := gaussian_collision_bound
  have hκ2 : 0 ≤ (κ ^ 2)⁻¹ := by positivity
  have key := gaussian_gronwall (n := fun t x v => max (-F t x v) 0) (C₀ := C) (C₁ := (κ ^ 2)⁻¹ * C * Cc) hT hC
    (by positivity) (fun t _ x v => le_max_right _ _)
    (fun t ht x v => (max_le ((neg_le_abs _).trans (hb t ht x v))
      (mul_nonneg hC (Real.sqrt_nonneg _))).trans (mul_sqrtM_le hC v))
    (fun x v => max_eq_right (neg_nonpos.mpr (h0 x v))) ?_
  · intro t ht x v
    have := (le_max_left (-F t x v) 0).trans (key t ht x v).le
    linarith
  intro a ha t ht hna β B hβ hβt hB hr x v
  have hm := le_mul_integral_of_deriv_le (β := β) (K := (κ ^ 2)⁻¹ * C * Cc * B) ha ht (by positivity) v
    (ψ := fun r => -F r (x - t • κ⁻¹ • v + r • κ⁻¹ • v) v)
    (fun r hr => (hasDerivWithinAt_characteristic h (x - t • κ⁻¹ • v) v hr).neg)
    ((le_max_left _ _).trans (hna _ v).le) (fun r hrt hpos => by
      obtain ⟨hα, hα'⟩ := exponent_mem hβ hβt hrt
      have hrT : r ∈ Icc 0 T := ⟨ha.1.trans hrt.1, hrt.2.trans ht.2⟩
      have hneg := neg_collisionIntegral_le hcoll hC hB hα hα' (h.integrable r hrT _ v)
        (hb r hrT (x - t • κ⁻¹ • v + r • κ⁻¹ • v)) (hr r hrt _) (by linarith)
      have hneg' := mul_le_mul_of_nonneg_left hneg hκ2
      linarith)
  simp only [sub_add_cancel] at hm
  refine max_le hm (mul_nonneg (by positivity) (intervalIntegral.integral_nonneg ht.1 fun r _ => ?_))
  exact mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le

theorem background_unique_proof {κ T C : ℝ} (hκ : 0 < κ) (hT : 0 < T) {F₁ F₂ : ℝ → Vec3 → Vec3 → ℝ}
    (h₁ : IsClassicalBoltzmannSolution κ T F₁) (h₂ : IsClassicalBoltzmannSolution κ T F₂)
    (hb₁ : ∀ t ∈ Icc 0 T, ∀ x v : Vec3, |F₁ t x v| ≤ C * Real.sqrt (unitMaxwellian v))
    (hb₂ : ∀ t ∈ Icc 0 T, ∀ x v : Vec3, |F₂ t x v| ≤ C * Real.sqrt (unitMaxwellian v))
    (h0 : ∀ x v : Vec3, F₁ 0 x v = F₂ 0 x v) :
    ∀ t ∈ Icc 0 T, ∀ x v : Vec3, F₁ t x v = F₂ t x v := by
  have hC : 0 ≤ C := const_nonneg (hb₁ 0 (left_mem_Icc.mpr hT.le) 0)
  obtain ⟨Cc, hCc, hcoll⟩ := gaussian_collision_bound
  have hκ2 : 0 ≤ (κ ^ 2)⁻¹ := by positivity
  have key := gaussian_gronwall (n := fun t x v => |F₁ t x v - F₂ t x v|) (C₀ := 2 * C)
    (C₁ := (κ ^ 2)⁻¹ * C * Cc) hT (by positivity) (by positivity) (fun t _ x v => abs_nonneg _)
    (fun t ht x v => by
      have h1 := (hb₁ t ht x v).trans (mul_sqrtM_le hC v)
      have h2 := (hb₂ t ht x v).trans (mul_sqrtM_le hC v)
      linarith [abs_sub (F₁ t x v) (F₂ t x v)])
    (fun x v => by simp only [h0 x v, sub_self, abs_zero]) ?_
  · exact fun t ht x v => sub_eq_zero.mp (abs_eq_zero.mp (key t ht x v))
  intro a ha t ht hna β B hβ hβt hB hr x v
  set z : Vec3 := x - t • κ⁻¹ • v with hz
  have hd : ∀ r ∈ Icc 0 T, HasDerivWithinAt
      (fun r => F₁ r (z + r • κ⁻¹ • v) v - F₂ r (z + r • κ⁻¹ • v) v)
      ((κ ^ 2)⁻¹ * collisionIntegral (F₁ r (z + r • κ⁻¹ • v)) v -
        (κ ^ 2)⁻¹ * collisionIntegral (F₂ r (z + r • κ⁻¹ • v)) v) (Icc 0 T) r := fun r hr =>
    (hasDerivWithinAt_characteristic h₁ z v hr).sub (hasDerivWithinAt_characteristic h₂ z v hr)
  have hbd : ∀ r ∈ Icc a t, |(κ ^ 2)⁻¹ * collisionIntegral (F₁ r (z + r • κ⁻¹ • v)) v -
      (κ ^ 2)⁻¹ * collisionIntegral (F₂ r (z + r • κ⁻¹ • v)) v| ≤
      (κ ^ 2)⁻¹ * C * Cc * B * (weightM v * Real.exp (-((1 / 5 - β * (r - a)) * normSq3 v))) := fun r hrt => by
    obtain ⟨hα, hα'⟩ := exponent_mem hβ hβt hrt
    have hrT : r ∈ Icc 0 T := ⟨ha.1.trans hrt.1, hrt.2.trans ht.2⟩
    have h := abs_collisionIntegral_sub_le hcoll hC hB hα hα' (h₁.integrable r hrT _ v) (h₂.integrable r hrT _ v)
      (hb₁ r hrT (z + r • κ⁻¹ • v)) (hb₂ r hrT _) (hr r hrt _)
    rw [← mul_sub, abs_mul, abs_of_nonneg hκ2]
    refine (mul_le_mul_of_nonneg_left h hκ2).trans (le_of_eq ?_)
    ring
  have hza : F₁ a (z + a • κ⁻¹ • v) v - F₂ a (z + a • κ⁻¹ • v) v = 0 := abs_eq_zero.mp (hna _ v)
  have hK : 0 ≤ (κ ^ 2)⁻¹ * C * Cc * B := by positivity
  have hp := le_mul_integral_of_deriv_le (β := β) ha ht hK v hd hza.le
    fun r hrt _ => (le_abs_self _).trans (hbd r hrt)
  have hq := le_mul_integral_of_deriv_le (β := β) ha ht hK v (fun r hr => (hd r hr).neg)
    (by simp only [Pi.neg_apply, hza, neg_zero, le_refl]) fun r hrt _ => (neg_le_abs _).trans (hbd r hrt)
  simp only [Pi.neg_apply, hz, sub_add_cancel] at hp hq
  exact abs_le'.mpr ⟨hp, hq⟩

end HardSphereFluctuations.Proofs.Background
