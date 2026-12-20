-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.CoreSpaces
public import HardSphereFluctuations.Defs.PaperInterfaces
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace HardSphereFluctuations.Proofs

open scoped BigOperators
open MeasureTheory Set Filter Topology Real

/-! ### Part 1: Elastic collision invariants and involution (Section 3) -/

theorem elastic_collision_invariants_proof
    (v vStar ω : Vec3) (hω : normSq3 ω = 1) :
    add3 (postCollisionV v vStar ω) (postCollisionVStar v vStar ω) = add3 v vStar ∧
    normSq3 (postCollisionV v vStar ω) + normSq3 (postCollisionVStar v vStar ω) =
      normSq3 v + normSq3 vStar ∧
    postCollisionV (postCollisionV v vStar ω) (postCollisionVStar v vStar ω) ω = v ∧
    postCollisionVStar (postCollisionV v vStar ω) (postCollisionVStar v vStar ω) ω = vStar ∧
    ∀ α d : ℝ, ∀ b : Vec3,
      pairDiff (collisionInvariant α b d) v vStar ω = 0 := by
  have hMom : add3 (postCollisionV v vStar ω) (postCollisionVStar v vStar ω) = add3 v vStar := by
    funext i
    simp only [add3, postCollisionV, postCollisionVStar]
    ring
  have hEn : normSq3 (postCollisionV v vStar ω) + normSq3 (postCollisionVStar v vStar ω) =
      normSq3 v + normSq3 vStar := by
    set s : ℝ := dot3 (sub3 v vStar) ω
    have hExp :
        normSq3 (postCollisionV v vStar ω) + normSq3 (postCollisionVStar v vStar ω) -
          (normSq3 v + normSq3 vStar) = 2 * s ^ 2 * (normSq3 ω - 1) := by
      simp only [normSq3, dot3, postCollisionV, postCollisionVStar, sub3, s, Fin.sum_univ_three]
      ring
    rw [hω] at hExp
    linarith
  have hDotNeg :
      dot3 (sub3 (postCollisionV v vStar ω) (postCollisionVStar v vStar ω)) ω =
        -dot3 (sub3 v vStar) ω := by
    set s : ℝ := dot3 (sub3 v vStar) ω
    have hExp :
        dot3 (sub3 (postCollisionV v vStar ω) (postCollisionVStar v vStar ω)) ω + s =
          2 * s * (1 - normSq3 ω) := by
      simp only [normSq3, dot3, postCollisionV, postCollisionVStar, sub3, s, Fin.sum_univ_three]
      ring
    rw [hω] at hExp
    linarith
  have hInvL : postCollisionV (postCollisionV v vStar ω) (postCollisionVStar v vStar ω) ω = v := by
    funext i
    simp only [postCollisionV]
    rw [hDotNeg]
    ring
  have hInvR :
      postCollisionVStar (postCollisionV v vStar ω) (postCollisionVStar v vStar ω) ω = vStar := by
    funext i
    simp only [postCollisionVStar]
    rw [hDotNeg]
    ring
  refine ⟨hMom, hEn, hInvL, hInvR, ?_⟩
  intro α d b
  have hMomCoord : ∀ i : Fin 3,
      postCollisionV v vStar ω i + postCollisionVStar v vStar ω i = v i + vStar i := fun i =>
    congrFun hMom i
  simp only [pairDiff, collisionInvariant, energyMode, dot3, Fin.sum_univ_three]
  linear_combination
    b 0 * hMomCoord 0 + b 1 * hMomCoord 1 + b 2 * hMomCoord 2 + (d / 2) * hEn

/-! ### Part 2: Exact 1D and 3D unit-Maxwellian moments (Sections 3, 4, 6) -/

private lemma integral_exp_neg_sq_div_two :
    ∫ x : ℝ, Real.exp (-(x ^ 2) / 2) = Real.sqrt (2 * Real.pi) := by
  have h := integral_gaussian (1 / 2 : ℝ)
  have hrew : (fun x : ℝ => Real.exp (-(x ^ 2) / 2)) =
      fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
    ext x; congr 1; ring
  rw [hrew, h]
  congr 1; ring

private lemma integral_unitMaxwellian1D : ∫ x : ℝ, unitMaxwellian1D x = 1 := by
  unfold unitMaxwellian1D
  rw [integral_const_mul, integral_exp_neg_sq_div_two]
  have hneg : (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) := by ring
  rw [hneg, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
  exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne'

private lemma integrable_pow_exp_neg_sq_div_two (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k * Real.exp (-(x ^ 2) / 2)) := by
  have h0 : Integrable (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x ^ 2)) :=
    integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 2 by positivity)
  have h2k : Integrable (fun x : ℝ => x ^ (2 * k) * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) := by
    have h := integrable_rpow_mul_exp_neg_mul_sq (show (0 : ℝ) < 1 / 2 by positivity)
      (show (-1 : ℝ) < ((2 * k : ℕ) : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) (2 * k)])
    refine h.congr (.of_forall fun x => ?_)
    dsimp only
    rw [Real.rpow_natCast]
  have hdom : Integrable (fun x : ℝ => (1 + x ^ (2 * k)) * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) := by
    have := h0.add h2k
    refine this.congr (.of_forall fun x => ?_)
    simp only [Pi.add_apply]; ring
  refine hdom.mono' (by fun_prop) (.of_forall fun x => ?_)
  rw [norm_mul, norm_pow, Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_eq_abs]
  have hrexp : -(x ^ 2) / 2 = -(1 / 2 : ℝ) * x ^ 2 := by ring
  rw [hrexp]
  gcongr
  by_cases hx : |x| ≤ 1
  · have : |x| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg x) hx
    have h2 : 0 ≤ x ^ (2 * k) := by rw [pow_mul]; positivity
    linarith
  · have hxgt : 1 < |x| := lt_of_not_ge hx
    have hpow : |x| ^ k ≤ |x| ^ (2 * k) :=
      pow_le_pow_right₀ (le_of_lt hxgt) (by omega)
    have hsq : |x| ^ (2 * k) = x ^ (2 * k) := by
      rw [pow_mul, pow_mul, sq_abs]
    linarith

private lemma integrable_pow_unitMaxwellian1D (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k * unitMaxwellian1D x) := by
  have h := (integrable_pow_exp_neg_sq_div_two k).const_mul ((2 * Real.pi) ^ (-(1 : ℝ) / 2))
  refine h.congr (.of_forall fun x => ?_)
  dsimp only [unitMaxwellian1D]; ring

private lemma integral_odd_pow_exp_neg_sq_div_two (n : ℕ) :
    ∫ x : ℝ, x ^ (2 * n + 1) * Real.exp (-(x ^ 2) / 2) = 0 := by
  have hmp : MeasurePreserving (fun x : ℝ => -x) volume volume := Measure.measurePreserving_neg volume
  have h := hmp.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding
    (fun x : ℝ => x ^ (2 * n + 1) * Real.exp (-(x ^ 2) / 2))
  have hodd : (fun x : ℝ => (-x) ^ (2 * n + 1) * Real.exp (-((-x) ^ 2) / 2)) =
      fun x => -(x ^ (2 * n + 1) * Real.exp (-(x ^ 2) / 2)) := by
    ext x
    rw [Odd.neg_pow ⟨n, rfl⟩, neg_sq]
    ring
  change ∫ x : ℝ, (-x) ^ (2 * n + 1) * Real.exp (-((-x) ^ 2) / 2) = _ at h
  rw [hodd, integral_neg] at h
  linarith

private lemma integral_pow_add_two_exp_neg_sq_div_two (k : ℕ) :
    ∫ x : ℝ, x ^ (k + 2) * Real.exp (-(x ^ 2) / 2) =
      ((k : ℝ) + 1) * ∫ x : ℝ, x ^ k * Real.exp (-(x ^ 2) / 2) := by
  let F : ℝ → ℝ := fun x => -(x ^ (k + 1) * Real.exp (-(x ^ 2) / 2))
  have hderiv : ∀ x : ℝ, HasDerivAt F
      (x ^ (k + 2) * Real.exp (-(x ^ 2) / 2) - ((k : ℝ) + 1) * (x ^ k * Real.exp (-(x ^ 2) / 2))) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => t ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * x ^ k) x := by
      simpa using hasDerivAt_pow (k + 1) x
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-(t ^ 2) / 2))
        (Real.exp (-(x ^ 2) / 2) * (-x)) x := by
      have ha : HasDerivAt (fun t : ℝ => -(t ^ 2) / 2) (-x) x := by
        convert ((hasDerivAt_pow 2 x).neg).div_const 2 using 1; ring
      exact ha.exp
    convert (h1.mul h2).neg using 1
    push_cast
    ring
  have htop : Tendsto F atTop (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ => x ^ (k + 1) * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) atTop (𝓝 0) := by
      have hsq : Tendsto (fun x : ℝ => x ^ 2) atTop atTop :=
        tendsto_pow_atTop (by norm_num)
      have hlin : Tendsto (fun y : ℝ => y ^ (k + 1) * Real.exp (-(1 / 2 : ℝ) * y)) atTop (𝓝 0) := by
        have hp := tendsto_pow_mul_exp_neg_atTop_nhds_zero (k + 1)
        have hcomp := hp.comp (Tendsto.const_mul_atTop (show (0 : ℝ) < 1 / 2 by positivity) tendsto_id)
        have hrew : (fun y : ℝ => y ^ (k + 1) * Real.exp (-(1 / 2 : ℝ) * y)) =
            fun y => (2 : ℝ) ^ (k + 1) * (((1 / 2 : ℝ) * y) ^ (k + 1) * Real.exp (-((1 / 2 : ℝ) * y))) := by
          ext y
          have hmul : (2 : ℝ) ^ (k + 1) * ((1 / 2 : ℝ) * y) ^ (k + 1) = y ^ (k + 1) := by
            rw [← mul_pow]; congr 1; ring
          rw [← mul_assoc, hmul]
          congr 2; ring
        rw [hrew, show (0 : ℝ) = (2 : ℝ) ^ (k + 1) * 0 by ring]
        exact hcomp.const_mul ((2 : ℝ) ^ (k + 1))
      have hdom : ∀ᶠ x in atTop, ‖x ^ (k + 1) * Real.exp (-(1 / 2 : ℝ) * x ^ 2)‖ ≤
          (x ^ 2) ^ (k + 1) * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
        rw [Real.norm_of_nonneg (by positivity)]
        gcongr
        nlinarith
      exact squeeze_zero_norm' hdom (hlin.comp hsq)
    have hrew : F = fun x => -(x ^ (k + 1) * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) := by
      ext x; dsimp [F]
      have hexp : -(x ^ 2) / 2 = -(1 / 2 : ℝ) * x ^ 2 := by ring
      rw [hexp]
    rw [hrew]
    simpa using h0.neg
  have hbot : Tendsto F atBot (𝓝 0) := by
    have h1 := htop.comp tendsto_neg_atBot_atTop
    have hrew : ∀ x : ℝ, F x = (-1 : ℝ) ^ (k + 1) * F (-x) := by
      intro x
      dsimp [F]
      have hmul : (-1 : ℝ) ^ (k + 1) * (-x) ^ (k + 1) = x ^ (k + 1) := by
        rw [← mul_pow]; congr 1; ring
      rw [neg_sq, mul_neg, ← mul_assoc, hmul]
    have : F = fun x => (-1 : ℝ) ^ (k + 1) * F (-x) := funext hrew
    rw [this, show (0 : ℝ) = (-1 : ℝ) ^ (k + 1) * 0 by ring]
    exact h1.const_mul ((-1 : ℝ) ^ (k + 1))
  have hint : Integrable (fun x : ℝ =>
      x ^ (k + 2) * Real.exp (-(x ^ 2) / 2) - ((k : ℝ) + 1) * (x ^ k * Real.exp (-(x ^ 2) / 2))) :=
    (integrable_pow_exp_neg_sq_div_two (k + 2)).sub
      ((integrable_pow_exp_neg_sq_div_two k).const_mul ((k : ℝ) + 1))
  have h := integral_of_hasDerivAt_of_tendsto hderiv hint hbot htop
  rw [sub_self, integral_sub (integrable_pow_exp_neg_sq_div_two (k + 2))
    ((integrable_pow_exp_neg_sq_div_two k).const_mul ((k : ℝ) + 1)),
    integral_const_mul] at h
  linarith

private noncomputable def gMom1 (k : ℕ) : ℝ := ∫ x : ℝ, x ^ k * unitMaxwellian1D x

private lemma gMom1_zero : gMom1 0 = 1 := by
  unfold gMom1
  simpa only [pow_zero, one_mul] using integral_unitMaxwellian1D

private lemma gMom1_odd (n : ℕ) : gMom1 (2 * n + 1) = 0 := by
  unfold gMom1
  have hrew : (fun x : ℝ => x ^ (2 * n + 1) * unitMaxwellian1D x) =
      fun x => (2 * Real.pi) ^ (-(1 : ℝ) / 2) * (x ^ (2 * n + 1) * Real.exp (-(x ^ 2) / 2)) := by
    ext x; unfold unitMaxwellian1D; ring
  rw [hrew, integral_const_mul, integral_odd_pow_exp_neg_sq_div_two n, mul_zero]

private lemma gMom1_add_two (k : ℕ) : gMom1 (k + 2) = ((k : ℝ) + 1) * gMom1 k := by
  unfold gMom1
  have hrew1 : (fun x : ℝ => x ^ (k + 2) * unitMaxwellian1D x) =
      fun x => (2 * Real.pi) ^ (-(1 : ℝ) / 2) * (x ^ (k + 2) * Real.exp (-(x ^ 2) / 2)) := by
    ext x; unfold unitMaxwellian1D; ring
  have hrew2 : (fun x : ℝ => x ^ k * unitMaxwellian1D x) =
      fun x => (2 * Real.pi) ^ (-(1 : ℝ) / 2) * (x ^ k * Real.exp (-(x ^ 2) / 2)) := by
    ext x; unfold unitMaxwellian1D; ring
  rw [hrew1, hrew2, integral_const_mul, integral_const_mul, integral_pow_add_two_exp_neg_sq_div_two]
  ring

private lemma gMom1_1 : gMom1 1 = 0 := gMom1_odd 0
private lemma gMom1_2 : gMom1 2 = 1 := by rw [gMom1_add_two 0, gMom1_zero]; norm_num
private lemma gMom1_3 : gMom1 3 = 0 := gMom1_odd 1
private lemma gMom1_4 : gMom1 4 = 3 := by rw [gMom1_add_two 2, gMom1_2]; norm_num
private lemma gMom1_5 : gMom1 5 = 0 := gMom1_odd 2
private lemma gMom1_6 : gMom1 6 = 15 := by rw [gMom1_add_two 4, gMom1_4]; norm_num

/-- Factoring the 3D unit Maxwellian into the product of three 1D unit Maxwellians. -/
private lemma vec3_eval0 (a b c : ℝ) : (![a, b, c] : Vec3) 0 = a := rfl
private lemma vec3_eval1 (a b c : ℝ) : (![a, b, c] : Vec3) 1 = b := rfl
private lemma vec3_eval2 (a b c : ℝ) : (![a, b, c] : Vec3) 2 = c := rfl

private lemma unitMaxwellian_eq_prod (v₀ v₁ v₂ : ℝ) :
    unitMaxwellian ![v₀, v₁, v₂] =
      unitMaxwellian1D v₀ * unitMaxwellian1D v₁ * unitMaxwellian1D v₂ := by
  unfold unitMaxwellian unitMaxwellian1D
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hrpow :
      (2 * Real.pi) ^ (-(1 : ℝ) / 2) * (2 * Real.pi) ^ (-(1 : ℝ) / 2) *
        (2 * Real.pi) ^ (-(1 : ℝ) / 2) = (2 * Real.pi) ^ (-(3 : ℝ) / 2) := by
    rw [← Real.rpow_add h2pi, ← Real.rpow_add h2pi]
    congr 1; norm_num
  have hexp :
      Real.exp (-(v₀ ^ 2) / 2) * Real.exp (-(v₁ ^ 2) / 2) * Real.exp (-(v₂ ^ 2) / 2) =
        Real.exp (-(normSq3 ![v₀, v₁, v₂]) / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    simp only [normSq3, dot3, Fin.sum_univ_three, vec3_eval0, vec3_eval1, vec3_eval2]
    ring
  calc (2 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (-(normSq3 ![v₀, v₁, v₂]) / 2)
      = ((2 * Real.pi) ^ (-(1 : ℝ) / 2) * (2 * Real.pi) ^ (-(1 : ℝ) / 2) *
          (2 * Real.pi) ^ (-(1 : ℝ) / 2)) *
        (Real.exp (-(v₀ ^ 2) / 2) * Real.exp (-(v₁ ^ 2) / 2) * Real.exp (-(v₂ ^ 2) / 2)) := by
          rw [hrpow, hexp]
    _ = _ := by ring

/-- Predicate certifying iterated integrability for `gaussianExpect3D`. -/
private structure IterInt3D (h : Vec3 → ℝ) : Prop where
  int2 : ∀ v₀ v₁ : ℝ, Integrable (fun v₂ : ℝ => h ![v₀, v₁, v₂] * unitMaxwellian ![v₀, v₁, v₂])
  int1 : ∀ v₀ : ℝ, Integrable (fun v₁ : ℝ => ∫ v₂ : ℝ, h ![v₀, v₁, v₂] * unitMaxwellian ![v₀, v₁, v₂])
  int0 : Integrable (fun v₀ : ℝ => ∫ v₁ : ℝ, ∫ v₂ : ℝ, h ![v₀, v₁, v₂] * unitMaxwellian ![v₀, v₁, v₂])

private lemma iterInt3D_congr {h₁ h₂ : Vec3 → ℝ} (heq : ∀ v, h₁ v = h₂ v) (hh : IterInt3D h₁) :
    IterInt3D h₂ := by
  have hf : h₁ = h₂ := funext heq
  rwa [← hf]

private lemma iterInt3D_mono (a b c : ℕ) :
    IterInt3D (fun v : Vec3 => v 0 ^ a * v 1 ^ b * v 2 ^ c) := by
  have h2 : ∀ v₀ v₁ : ℝ,
      (fun v₂ : ℝ => (![v₀, v₁, v₂] 0 ^ a * ![v₀, v₁, v₂] 1 ^ b * ![v₀, v₁, v₂] 2 ^ c) *
        unitMaxwellian ![v₀, v₁, v₂]) =
        fun v₂ => (v₀ ^ a * unitMaxwellian1D v₀ * (v₁ ^ b * unitMaxwellian1D v₁)) *
          (v₂ ^ c * unitMaxwellian1D v₂) := by
    intro v₀ v₁; ext v₂
    simp only [vec3_eval0, vec3_eval1, vec3_eval2]
    rw [unitMaxwellian_eq_prod]; ring
  have hint2 : ∀ v₀ v₁ : ℝ,
      Integrable (fun v₂ : ℝ => (![v₀, v₁, v₂] 0 ^ a * ![v₀, v₁, v₂] 1 ^ b * ![v₀, v₁, v₂] 2 ^ c) *
        unitMaxwellian ![v₀, v₁, v₂]) := by
    intro v₀ v₁
    rw [h2 v₀ v₁]
    exact (integrable_pow_unitMaxwellian1D c).const_mul
      (v₀ ^ a * unitMaxwellian1D v₀ * (v₁ ^ b * unitMaxwellian1D v₁))
  have h1 : ∀ v₀ : ℝ,
      (fun v₁ : ℝ => ∫ v₂ : ℝ, (![v₀, v₁, v₂] 0 ^ a * ![v₀, v₁, v₂] 1 ^ b * ![v₀, v₁, v₂] 2 ^ c) *
        unitMaxwellian ![v₀, v₁, v₂]) =
      fun v₁ => (v₀ ^ a * unitMaxwellian1D v₀ * gMom1 c) * (v₁ ^ b * unitMaxwellian1D v₁) := by
    intro v₀; ext v₁
    rw [h2 v₀ v₁, integral_const_mul]
    unfold gMom1; ring
  have hint1 : ∀ v₀ : ℝ,
      Integrable (fun v₁ : ℝ => ∫ v₂ : ℝ,
        (![v₀, v₁, v₂] 0 ^ a * ![v₀, v₁, v₂] 1 ^ b * ![v₀, v₁, v₂] 2 ^ c) *
          unitMaxwellian ![v₀, v₁, v₂]) := by
    intro v₀
    rw [h1 v₀]
    exact (integrable_pow_unitMaxwellian1D b).const_mul (v₀ ^ a * unitMaxwellian1D v₀ * gMom1 c)
  have h0 :
      (fun v₀ : ℝ => ∫ v₁ : ℝ, ∫ v₂ : ℝ,
        (![v₀, v₁, v₂] 0 ^ a * ![v₀, v₁, v₂] 1 ^ b * ![v₀, v₁, v₂] 2 ^ c) *
          unitMaxwellian ![v₀, v₁, v₂]) =
      fun v₀ => (gMom1 b * gMom1 c) * (v₀ ^ a * unitMaxwellian1D v₀) := by
    ext v₀
    rw [h1 v₀, integral_const_mul]
    unfold gMom1; ring
  refine ⟨hint2, hint1, ?_⟩
  rw [h0]
  exact (integrable_pow_unitMaxwellian1D a).const_mul (gMom1 b * gMom1 c)

private lemma gaussianExpect3D_mono (a b c : ℕ) :
    gaussianExpect3D (fun v : Vec3 => v 0 ^ a * v 1 ^ b * v 2 ^ c) =
      gMom1 a * gMom1 b * gMom1 c := by
  unfold gaussianExpect3D
  have h2 : ∀ v₀ v₁ : ℝ,
      (fun v₂ : ℝ => (![v₀, v₁, v₂] 0 ^ a * ![v₀, v₁, v₂] 1 ^ b * ![v₀, v₁, v₂] 2 ^ c) *
        unitMaxwellian ![v₀, v₁, v₂]) =
        fun v₂ => (v₀ ^ a * unitMaxwellian1D v₀ * (v₁ ^ b * unitMaxwellian1D v₁)) *
          (v₂ ^ c * unitMaxwellian1D v₂) := by
    intro v₀ v₁; ext v₂
    simp only [vec3_eval0, vec3_eval1, vec3_eval2]
    rw [unitMaxwellian_eq_prod]; ring
  simp_rw [h2, integral_const_mul]
  have h1 : ∀ v₀ : ℝ,
      (fun v₁ : ℝ => v₀ ^ a * unitMaxwellian1D v₀ * (v₁ ^ b * unitMaxwellian1D v₁) *
        ∫ v₂ : ℝ, v₂ ^ c * unitMaxwellian1D v₂) =
      fun v₁ => (v₀ ^ a * unitMaxwellian1D v₀ * gMom1 c) * (v₁ ^ b * unitMaxwellian1D v₁) := by
    intro v₀; ext v₁; unfold gMom1; ring
  simp_rw [h1, integral_const_mul]
  have h0 :
      (fun v₀ : ℝ => v₀ ^ a * unitMaxwellian1D v₀ * gMom1 c *
        ∫ v₁ : ℝ, v₁ ^ b * unitMaxwellian1D v₁) =
      fun v₀ => (gMom1 b * gMom1 c) * (v₀ ^ a * unitMaxwellian1D v₀) := by
    ext v₀; unfold gMom1; ring
  rw [h0, integral_const_mul]
  unfold gMom1; ring

private lemma iterInt3D_const_mul (c : ℝ) {h : Vec3 → ℝ} (hh : IterInt3D h) :
    IterInt3D (fun v => c * h v) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v₀ v₁
    have hrew : (fun v₂ => c * h ![v₀, v₁, v₂] * unitMaxwellian ![v₀, v₁, v₂]) =
        fun v₂ => c * (h ![v₀, v₁, v₂] * unitMaxwellian ![v₀, v₁, v₂]) := by ext v₂; ring
    rw [hrew]; exact (hh.int2 v₀ v₁).const_mul c
  · intro v₀
    have hrew : (fun v₁ => ∫ v₂, c * h ![v₀, v₁, v₂] * unitMaxwellian ![v₀, v₁, v₂]) =
        fun v₁ => c * ∫ v₂, h ![v₀, v₁, v₂] * unitMaxwellian ![v₀, v₁, v₂] := by
      ext v₁
      simp_rw [mul_assoc, integral_const_mul]
    rw [hrew]; exact (hh.int1 v₀).const_mul c
  · have hrew : (fun v₀ => ∫ v₁, ∫ v₂, c * h ![v₀, v₁, v₂] * unitMaxwellian ![v₀, v₁, v₂]) =
        fun v₀ => c * ∫ v₁, ∫ v₂, h ![v₀, v₁, v₂] * unitMaxwellian ![v₀, v₁, v₂] := by
      ext v₀
      simp_rw [mul_assoc, integral_const_mul]
    rw [hrew]; exact hh.int0.const_mul c

private lemma gaussianExpect3D_const_mul (c : ℝ) (h : Vec3 → ℝ) :
    gaussianExpect3D (fun v => c * h v) = c * gaussianExpect3D h := by
  unfold gaussianExpect3D
  simp_rw [mul_assoc, integral_const_mul]

private lemma iterInt3D_add {h₁ h₂ : Vec3 → ℝ} (hh₁ : IterInt3D h₁) (hh₂ : IterInt3D h₂) :
    IterInt3D (fun v => h₁ v + h₂ v) := by
  have h2 : ∀ v₀ v₁ : ℝ,
      (fun v₂ => (h₁ ![v₀, v₁, v₂] + h₂ ![v₀, v₁, v₂]) * unitMaxwellian ![v₀, v₁, v₂]) =
      fun v₂ => h₁ ![v₀, v₁, v₂] * unitMaxwellian ![v₀, v₁, v₂] +
        h₂ ![v₀, v₁, v₂] * unitMaxwellian ![v₀, v₁, v₂] := by
    intro v₀ v₁; ext v₂; ring
  have hint2 : ∀ v₀ v₁, Integrable (fun v₂ => (h₁ ![v₀, v₁, v₂] + h₂ ![v₀, v₁, v₂]) *
      unitMaxwellian ![v₀, v₁, v₂]) := fun v₀ v₁ => by
    rw [h2 v₀ v₁]; exact (hh₁.int2 v₀ v₁).add (hh₂.int2 v₀ v₁)
  have h1 : ∀ v₀ : ℝ,
      (fun v₁ => ∫ v₂, (h₁ ![v₀, v₁, v₂] + h₂ ![v₀, v₁, v₂]) * unitMaxwellian ![v₀, v₁, v₂]) =
      fun v₁ => (∫ v₂, h₁ ![v₀, v₁, v₂] * unitMaxwellian ![v₀, v₁, v₂]) +
        (∫ v₂, h₂ ![v₀, v₁, v₂] * unitMaxwellian ![v₀, v₁, v₂]) := by
    intro v₀; ext v₁
    rw [h2 v₀ v₁, integral_add (hh₁.int2 v₀ v₁) (hh₂.int2 v₀ v₁)]
  have hint1 : ∀ v₀, Integrable (fun v₁ => ∫ v₂, (h₁ ![v₀, v₁, v₂] + h₂ ![v₀, v₁, v₂]) *
      unitMaxwellian ![v₀, v₁, v₂]) := fun v₀ => by
    rw [h1 v₀]; exact (hh₁.int1 v₀).add (hh₂.int1 v₀)
  have h0 :
      (fun v₀ => ∫ v₁, ∫ v₂, (h₁ ![v₀, v₁, v₂] + h₂ ![v₀, v₁, v₂]) * unitMaxwellian ![v₀, v₁, v₂]) =
      fun v₀ => (∫ v₁, ∫ v₂, h₁ ![v₀, v₁, v₂] * unitMaxwellian ![v₀, v₁, v₂]) +
        (∫ v₁, ∫ v₂, h₂ ![v₀, v₁, v₂] * unitMaxwellian ![v₀, v₁, v₂]) := by
    ext v₀
    rw [h1 v₀, integral_add (hh₁.int1 v₀) (hh₂.int1 v₀)]
  exact ⟨hint2, hint1, by rw [h0]; exact hh₁.int0.add hh₂.int0⟩

private lemma gaussianExpect3D_add {h₁ h₂ : Vec3 → ℝ} (hh₁ : IterInt3D h₁) (hh₂ : IterInt3D h₂) :
    gaussianExpect3D (fun v => h₁ v + h₂ v) = gaussianExpect3D h₁ + gaussianExpect3D h₂ := by
  unfold gaussianExpect3D
  have h2 : ∀ v₀ v₁ : ℝ,
      ∫ v₂, (h₁ ![v₀, v₁, v₂] + h₂ ![v₀, v₁, v₂]) * unitMaxwellian ![v₀, v₁, v₂] =
      (∫ v₂, h₁ ![v₀, v₁, v₂] * unitMaxwellian ![v₀, v₁, v₂]) +
        (∫ v₂, h₂ ![v₀, v₁, v₂] * unitMaxwellian ![v₀, v₁, v₂]) := by
    intro v₀ v₁
    have hrew : (fun v₂ => (h₁ ![v₀, v₁, v₂] + h₂ ![v₀, v₁, v₂]) * unitMaxwellian ![v₀, v₁, v₂]) =
        fun v₂ => h₁ ![v₀, v₁, v₂] * unitMaxwellian ![v₀, v₁, v₂] +
          h₂ ![v₀, v₁, v₂] * unitMaxwellian ![v₀, v₁, v₂] := by ext v₂; ring
    rw [hrew, integral_add (hh₁.int2 v₀ v₁) (hh₂.int2 v₀ v₁)]
  simp_rw [h2]
  have h1 : ∀ v₀ : ℝ,
      ∫ v₁, ((∫ v₂, h₁ ![v₀, v₁, v₂] * unitMaxwellian ![v₀, v₁, v₂]) +
        (∫ v₂, h₂ ![v₀, v₁, v₂] * unitMaxwellian ![v₀, v₁, v₂])) =
      (∫ v₁, ∫ v₂, h₁ ![v₀, v₁, v₂] * unitMaxwellian ![v₀, v₁, v₂]) +
        (∫ v₁, ∫ v₂, h₂ ![v₀, v₁, v₂] * unitMaxwellian ![v₀, v₁, v₂]) :=
    fun v₀ => integral_add (hh₁.int1 v₀) (hh₂.int1 v₀)
  simp_rw [h1]
  exact integral_add hh₁.int0 hh₂.int0

private lemma iterInt3D_sub {h₁ h₂ : Vec3 → ℝ} (hh₁ : IterInt3D h₁) (hh₂ : IterInt3D h₂) :
    IterInt3D (fun v => h₁ v - h₂ v) := by
  have hrew : ∀ v, h₁ v - h₂ v = h₁ v + (-1 : ℝ) * h₂ v := fun v => by ring
  exact iterInt3D_congr (fun v => (hrew v).symm) (iterInt3D_add hh₁ (iterInt3D_const_mul (-1) hh₂))

private lemma gaussianExpect3D_sub {h₁ h₂ : Vec3 → ℝ} (hh₁ : IterInt3D h₁) (hh₂ : IterInt3D h₂) :
    gaussianExpect3D (fun v => h₁ v - h₂ v) = gaussianExpect3D h₁ - gaussianExpect3D h₂ := by
  have hrew : (fun v => h₁ v - h₂ v) = fun v => h₁ v + (-1 : ℝ) * h₂ v := by ext v; ring
  rw [hrew, gaussianExpect3D_add hh₁ (iterInt3D_const_mul (-1) hh₂), gaussianExpect3D_const_mul]
  ring

private lemma iterInt3D_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Vec3 → ℝ)
    (hf : ∀ i ∈ s, IterInt3D (f i)) :
    IterInt3D (fun v => ∑ i ∈ s, f i v) := by
  classical
  induction s using Finset.induction with
  | empty =>
    have h0 : IterInt3D (fun _ : Vec3 => (0 : ℝ)) := by
      have hrew : ∀ v : Vec3, (0 : ℝ) * (v 0 ^ 0 * v 1 ^ 0 * v 2 ^ 0) = 0 := fun _ => by ring
      exact iterInt3D_congr hrew (iterInt3D_const_mul 0 (iterInt3D_mono 0 0 0))
    simpa using h0
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hrew : ∀ v : Vec3, f a v + ∑ i ∈ s, f i v = ∑ i ∈ insert a s, f i v := fun v =>
      (Finset.sum_insert (f := fun i => f i v) ha).symm
    exact iterInt3D_congr hrew (iterInt3D_add h1 h2)

private lemma gaussianExpect3D_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Vec3 → ℝ)
    (hf : ∀ i ∈ s, IterInt3D (f i)) :
    gaussianExpect3D (fun v => ∑ i ∈ s, f i v) = ∑ i ∈ s, gaussianExpect3D (f i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    have hrew : (fun _ : Vec3 => (0 : ℝ)) = fun v => (0 : ℝ) * (v 0 ^ 0 * v 1 ^ 0 * v 2 ^ 0) := by
      ext v; ring
    simp only [Finset.sum_empty]
    rw [hrew, gaussianExpect3D_const_mul, zero_mul]
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := iterInt3D_finset_sum s f (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hrew : (fun v : Vec3 => ∑ i ∈ insert a s, f i v) = fun v => f a v + ∑ i ∈ s, f i v := by
      ext v; exact Finset.sum_insert ha
    rw [hrew, gaussianExpect3D_add h1 h2, Finset.sum_insert ha,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-- Parity vanishing: any odd function `h(-v) = -h(v)` has `gaussianExpect3D h = 0`. -/
private lemma gaussianExpect3D_odd_eq_zero {h : Vec3 → ℝ}
    (hodd : ∀ v : Vec3, h (fun i => -v i) = -h v) :
    gaussianExpect3D h = 0 := by
  have hmp : MeasurePreserving (fun x : ℝ => -x) volume volume := Measure.measurePreserving_neg volume
  have hneg : ∀ f : ℝ → ℝ, ∫ x : ℝ, f (-x) = ∫ x : ℝ, f x := fun f =>
    hmp.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding f
  have hMneg : ∀ v₀ v₁ v₂ : ℝ, unitMaxwellian ![-v₀, -v₁, -v₂] = unitMaxwellian ![v₀, v₁, v₂] := by
    intro v₀ v₁ v₂
    simp only [unitMaxwellian, normSq3, dot3, Fin.sum_univ_three,
      vec3_eval0, vec3_eval1, vec3_eval2]
    congr 2; ring
  have hvec : ∀ v₀ v₁ v₂ : ℝ, ![-v₀, -v₁, -v₂] = (fun i : Fin 3 => - (![v₀, v₁, v₂] i)) := by
    intro v₀ v₁ v₂; funext i; fin_cases i <;> rfl
  have hEq : gaussianExpect3D h = -gaussianExpect3D h := by
    unfold gaussianExpect3D
    calc ∫ v₀, ∫ v₁, ∫ v₂, h ![v₀, v₁, v₂] * unitMaxwellian ![v₀, v₁, v₂]
        = ∫ v₀, ∫ v₁, ∫ v₂, h ![-v₀, -v₁, -v₂] * unitMaxwellian ![-v₀, -v₁, -v₂] := by
          rw [← hneg (fun v₀ => ∫ v₁, ∫ v₂, h ![v₀, v₁, v₂] * unitMaxwellian ![v₀, v₁, v₂])]
          congr 1; ext v₀
          rw [← hneg (fun v₁ => ∫ v₂, h ![-v₀, v₁, v₂] * unitMaxwellian ![-v₀, v₁, v₂])]
          congr 1; ext v₁
          rw [← hneg (fun v₂ => h ![-v₀, -v₁, v₂] * unitMaxwellian ![-v₀, -v₁, v₂])]
      _ = ∫ v₀, ∫ v₁, ∫ v₂, -(h ![v₀, v₁, v₂] * unitMaxwellian ![v₀, v₁, v₂]) := by
          congr 1; ext v₀; congr 1; ext v₁; congr 1; ext v₂
          rw [hMneg, hvec, hodd]; ring
      _ = -∫ v₀, ∫ v₁, ∫ v₂, h ![v₀, v₁, v₂] * unitMaxwellian ![v₀, v₁, v₂] := by
          simp_rw [integral_neg]
  linarith

/-! ### Exact coordinate-indexed 3D Gaussian moment helpers -/

private lemma monomial_eq_prod_pow (i : Fin 3) (v : Vec3) :
    v i = v 0 ^ (if i = 0 then 1 else 0) * v 1 ^ (if i = 1 then 1 else 0) *
      v 2 ^ (if i = 2 then 1 else 0) := by
  fin_cases i <;> simp

private lemma monomial_sq_eq_prod_pow (i : Fin 3) (v : Vec3) :
    v i ^ 2 = v 0 ^ (if i = 0 then 2 else 0) * v 1 ^ (if i = 1 then 2 else 0) *
      v 2 ^ (if i = 2 then 2 else 0) := by
  fin_cases i <;> simp

private lemma iterInt3D_coord (i : Fin 3) : IterInt3D (fun v : Vec3 => v i) := by
  refine iterInt3D_congr (fun v => (monomial_eq_prod_pow i v).symm) (iterInt3D_mono
    (if i = 0 then 1 else 0) (if i = 1 then 1 else 0) (if i = 2 then 1 else 0))

private lemma iterInt3D_v2 (i j : Fin 3) : IterInt3D (fun v : Vec3 => v i * v j) := by
  refine iterInt3D_congr (fun v => ?_) (iterInt3D_mono
    ((if i = 0 then 1 else 0) + (if j = 0 then 1 else 0))
    ((if i = 1 then 1 else 0) + (if j = 1 then 1 else 0))
    ((if i = 2 then 1 else 0) + (if j = 2 then 1 else 0)))
  rw [monomial_eq_prod_pow i v, monomial_eq_prod_pow j v]
  simp only [pow_add]; ring

private lemma gaussianExpect3D_vv (i j : Fin 3) :
    gaussianExpect3D (fun v : Vec3 => v i * v j) = kroneckerDelta i j := by
  have hrew : (fun v : Vec3 => v i * v j) = fun v =>
      v 0 ^ ((if i = 0 then 1 else 0) + (if j = 0 then 1 else 0)) *
      v 1 ^ ((if i = 1 then 1 else 0) + (if j = 1 then 1 else 0)) *
      v 2 ^ ((if i = 2 then 1 else 0) + (if j = 2 then 1 else 0)) := by
    ext v; rw [monomial_eq_prod_pow i v, monomial_eq_prod_pow j v]; simp only [pow_add]; ring
  rw [hrew, gaussianExpect3D_mono]
  fin_cases i <;> fin_cases j <;>
    simp [kroneckerDelta, gMom1_zero, gMom1_1, gMom1_2]

private lemma iterInt3D_v4 (i j k l : Fin 3) :
    IterInt3D (fun v : Vec3 => v i * v j * v k * v l) := by
  refine iterInt3D_congr (fun v => ?_) (iterInt3D_mono
    ((if i = 0 then 1 else 0) + (if j = 0 then 1 else 0) + (if k = 0 then 1 else 0) + (if l = 0 then 1 else 0))
    ((if i = 1 then 1 else 0) + (if j = 1 then 1 else 0) + (if k = 1 then 1 else 0) + (if l = 1 then 1 else 0))
    ((if i = 2 then 1 else 0) + (if j = 2 then 1 else 0) + (if k = 2 then 1 else 0) + (if l = 2 then 1 else 0)))
  rw [monomial_eq_prod_pow i v, monomial_eq_prod_pow j v, monomial_eq_prod_pow k v, monomial_eq_prod_pow l v]
  simp only [pow_add]; ring

private lemma gaussianExpect3D_vvvv (i j k l : Fin 3) :
    gaussianExpect3D (fun v : Vec3 => v i * v j * v k * v l) =
      kroneckerDelta i j * kroneckerDelta k l +
      kroneckerDelta i k * kroneckerDelta j l +
      kroneckerDelta i l * kroneckerDelta j k := by
  have hrew : (fun v : Vec3 => v i * v j * v k * v l) = fun v =>
      v 0 ^ ((if i = 0 then 1 else 0) + (if j = 0 then 1 else 0) + (if k = 0 then 1 else 0) + (if l = 0 then 1 else 0)) *
      v 1 ^ ((if i = 1 then 1 else 0) + (if j = 1 then 1 else 0) + (if k = 1 then 1 else 0) + (if l = 1 then 1 else 0)) *
      v 2 ^ ((if i = 2 then 1 else 0) + (if j = 2 then 1 else 0) + (if k = 2 then 1 else 0) + (if l = 2 then 1 else 0)) := by
    ext v
    rw [monomial_eq_prod_pow i v, monomial_eq_prod_pow j v, monomial_eq_prod_pow k v, monomial_eq_prod_pow l v]
    simp only [pow_add]; ring
  rw [hrew, gaussianExpect3D_mono]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [kroneckerDelta, gMom1_zero, gMom1_1, gMom1_2, gMom1_3, gMom1_4] <;>
    norm_num

private lemma iterInt3D_v2_sq_sq (i j k l : Fin 3) :
    IterInt3D (fun v : Vec3 => v i * v j * v k ^ 2 * v l ^ 2) := by
  refine iterInt3D_congr (fun v => ?_) (iterInt3D_mono
    ((if i = 0 then 1 else 0) + (if j = 0 then 1 else 0) + (if k = 0 then 2 else 0) + (if l = 0 then 2 else 0))
    ((if i = 1 then 1 else 0) + (if j = 1 then 1 else 0) + (if k = 1 then 2 else 0) + (if l = 1 then 2 else 0))
    ((if i = 2 then 1 else 0) + (if j = 2 then 1 else 0) + (if k = 2 then 2 else 0) + (if l = 2 then 2 else 0)))
  rw [monomial_eq_prod_pow i v, monomial_eq_prod_pow j v, monomial_sq_eq_prod_pow k v, monomial_sq_eq_prod_pow l v]
  simp only [pow_add]; ring

private lemma gaussianExpect3D_v2_sq_sq_sum (i j : Fin 3) :
    gaussianExpect3D (fun v : Vec3 => ∑ k : Fin 3, ∑ l : Fin 3, v i * v j * v k ^ 2 * v l ^ 2) =
      35 * kroneckerDelta i j := by
  rw [gaussianExpect3D_finset_sum Finset.univ _ (fun k _ =>
    iterInt3D_finset_sum Finset.univ _ (fun l _ => iterInt3D_v2_sq_sq i j k l))]
  simp_rw [gaussianExpect3D_finset_sum Finset.univ _ (fun l _ => iterInt3D_v2_sq_sq i j _ l)]
  have hval : ∀ k l : Fin 3,
      gaussianExpect3D (fun v : Vec3 => v i * v j * v k ^ 2 * v l ^ 2) =
        gMom1 ((if i = 0 then 1 else 0) + (if j = 0 then 1 else 0) +
               (if k = 0 then 2 else 0) + (if l = 0 then 2 else 0)) *
        gMom1 ((if i = 1 then 1 else 0) + (if j = 1 then 1 else 0) +
               (if k = 1 then 2 else 0) + (if l = 1 then 2 else 0)) *
        gMom1 ((if i = 2 then 1 else 0) + (if j = 2 then 1 else 0) +
               (if k = 2 then 2 else 0) + (if l = 2 then 2 else 0)) := by
    intro k l
    have hrew : (fun v : Vec3 => v i * v j * v k ^ 2 * v l ^ 2) = fun v =>
        v 0 ^ ((if i = 0 then 1 else 0) + (if j = 0 then 1 else 0) + (if k = 0 then 2 else 0) + (if l = 0 then 2 else 0)) *
        v 1 ^ ((if i = 1 then 1 else 0) + (if j = 1 then 1 else 0) + (if k = 1 then 2 else 0) + (if l = 1 then 2 else 0)) *
        v 2 ^ ((if i = 2 then 1 else 0) + (if j = 2 then 1 else 0) + (if k = 2 then 2 else 0) + (if l = 2 then 2 else 0)) := by
      ext v
      rw [monomial_eq_prod_pow i v, monomial_eq_prod_pow j v, monomial_sq_eq_prod_pow k v, monomial_sq_eq_prod_pow l v]
      simp only [pow_add]; ring
    rw [hrew, gaussianExpect3D_mono]
  simp_rw [hval]
  simp only [Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    simp [kroneckerDelta, gMom1_zero, gMom1_1, gMom1_2, gMom1_3, gMom1_4, gMom1_5, gMom1_6] <;>
    norm_num

private lemma iterInt3D_one : IterInt3D (fun _ : Vec3 => (1 : ℝ)) :=
  iterInt3D_congr (fun v => by ring) (iterInt3D_mono 0 0 0)

private lemma gaussianExpect3D_one : gaussianExpect3D (fun _ : Vec3 => (1 : ℝ)) = 1 := by
  have hrew : (fun _ : Vec3 => (1 : ℝ)) = fun v => v 0 ^ 0 * v 1 ^ 0 * v 2 ^ 0 := by ext v; ring
  rw [hrew, gaussianExpect3D_mono, gMom1_zero]
  norm_num

private lemma iterInt3D_normSq3 : IterInt3D normSq3 := by
  have hrew : ∀ v : Vec3, (∑ i : Fin 3, v i * v i) = normSq3 v := fun _ => rfl
  exact iterInt3D_congr hrew (iterInt3D_finset_sum Finset.univ _ (fun i _ => iterInt3D_v2 i i))

private lemma gaussianExpect3D_normSq3 : gaussianExpect3D normSq3 = 3 := by
  have hrew : normSq3 = fun v : Vec3 => ∑ i : Fin 3, v i * v i := rfl
  rw [hrew, gaussianExpect3D_finset_sum Finset.univ _ (fun i _ => iterInt3D_v2 i i)]
  simp only [gaussianExpect3D_vv, kroneckerDelta, Fin.sum_univ_three]
  norm_num

private lemma iterInt3D_energyMode : IterInt3D energyMode := by
  have hrew : ∀ v : Vec3, (1 / 2 : ℝ) * normSq3 v - (5 / 2 : ℝ) * (1 : ℝ) = energyMode v := by
    intro v; unfold energyMode; ring
  exact iterInt3D_congr hrew
    (iterInt3D_sub (iterInt3D_const_mul _ iterInt3D_normSq3) (iterInt3D_const_mul _ iterInt3D_one))

private lemma gaussianExpect3D_energyMode : gaussianExpect3D energyMode = -1 := by
  have hrew : energyMode = fun v : Vec3 => (1 / 2 : ℝ) * normSq3 v - (5 / 2 : ℝ) * (1 : ℝ) := by
    ext v; unfold energyMode; ring
  rw [hrew, gaussianExpect3D_sub (iterInt3D_const_mul _ iterInt3D_normSq3)
    (iterInt3D_const_mul _ iterInt3D_one), gaussianExpect3D_const_mul, gaussianExpect3D_const_mul,
    gaussianExpect3D_normSq3, gaussianExpect3D_one]
  norm_num

private lemma iterInt3D_energyMode_sq : IterInt3D (fun v => (energyMode v) ^ 2) := by
  have hrew : ∀ v : Vec3,
      (1 / 4 : ℝ) * (∑ i : Fin 3, ∑ j : Fin 3, v i * v i * v j * v j) -
      (5 / 2 : ℝ) * normSq3 v + (25 / 4 : ℝ) * (1 : ℝ) = (energyMode v) ^ 2 := by
    intro v; simp only [energyMode, normSq3, dot3, Fin.sum_univ_three]; ring
  exact iterInt3D_congr hrew
    (iterInt3D_add
      (iterInt3D_sub
        (iterInt3D_const_mul _ (iterInt3D_finset_sum Finset.univ _ fun i _ =>
          iterInt3D_finset_sum Finset.univ _ fun j _ => iterInt3D_v4 i i j j))
        (iterInt3D_const_mul _ iterInt3D_normSq3))
      (iterInt3D_const_mul _ iterInt3D_one))

private lemma gaussianExpect3D_energyMode_sq :
    gaussianExpect3D (fun v => (energyMode v) ^ 2) = thermalHeatCapacity := by
  have h4 : IterInt3D (fun v : Vec3 => ∑ i : Fin 3, ∑ j : Fin 3, v i * v i * v j * v j) :=
    iterInt3D_finset_sum Finset.univ _ fun i _ =>
      iterInt3D_finset_sum Finset.univ _ fun j _ => iterInt3D_v4 i i j j
  have hrew : (fun v : Vec3 => (energyMode v) ^ 2) =
      fun v => (1 / 4 : ℝ) * (∑ i : Fin 3, ∑ j : Fin 3, v i * v i * v j * v j) -
        (5 / 2 : ℝ) * normSq3 v + (25 / 4 : ℝ) * (1 : ℝ) := by
    ext v; simp only [energyMode, normSq3, dot3, Fin.sum_univ_three]; ring
  rw [hrew, gaussianExpect3D_add (iterInt3D_sub (iterInt3D_const_mul _ h4) (iterInt3D_const_mul _ iterInt3D_normSq3))
    (iterInt3D_const_mul _ iterInt3D_one),
    gaussianExpect3D_sub (iterInt3D_const_mul _ h4) (iterInt3D_const_mul _ iterInt3D_normSq3),
    gaussianExpect3D_const_mul, gaussianExpect3D_const_mul, gaussianExpect3D_const_mul,
    gaussianExpect3D_finset_sum Finset.univ _ (fun i _ => iterInt3D_finset_sum Finset.univ _ fun j _ => iterInt3D_v4 i i j j)]
  simp_rw [gaussianExpect3D_finset_sum Finset.univ _ (fun j _ => iterInt3D_v4 _ _ j j),
    gaussianExpect3D_vvvv]
  rw [gaussianExpect3D_normSq3, gaussianExpect3D_one]
  simp only [thermalHeatCapacity, kroneckerDelta, Fin.sum_univ_three]
  norm_num

private lemma iterInt3D_vv_energy (i j : Fin 3) :
    IterInt3D (fun v : Vec3 => v i * v j * energyMode v) := by
  have hrew : ∀ v : Vec3,
      (1 / 2 : ℝ) * (∑ k : Fin 3, v i * v j * v k * v k) - (5 / 2 : ℝ) * (v i * v j) =
        v i * v j * energyMode v := by
    intro v; simp only [energyMode, normSq3, dot3, Fin.sum_univ_three]; ring
  exact iterInt3D_congr hrew
    (iterInt3D_sub
      (iterInt3D_const_mul _ (iterInt3D_finset_sum Finset.univ _ fun k _ => iterInt3D_v4 i j k k))
      (iterInt3D_const_mul _ (iterInt3D_v2 i j)))

private lemma gaussianExpect3D_vv_energy (i j : Fin 3) :
    gaussianExpect3D (fun v : Vec3 => v i * v j * energyMode v) = 0 := by
  have h4 : IterInt3D (fun v : Vec3 => ∑ k : Fin 3, v i * v j * v k * v k) :=
    iterInt3D_finset_sum Finset.univ _ fun k _ => iterInt3D_v4 i j k k
  have hrew : (fun v : Vec3 => v i * v j * energyMode v) =
      fun v => (1 / 2 : ℝ) * (∑ k : Fin 3, v i * v j * v k * v k) - (5 / 2 : ℝ) * (v i * v j) := by
    ext v; simp only [energyMode, normSq3, dot3, Fin.sum_univ_three]; ring
  rw [hrew, gaussianExpect3D_sub (iterInt3D_const_mul _ h4) (iterInt3D_const_mul _ (iterInt3D_v2 i j)),
    gaussianExpect3D_const_mul, gaussianExpect3D_const_mul,
    gaussianExpect3D_finset_sum Finset.univ _ (fun k _ => iterInt3D_v4 i j k k)]
  simp only [gaussianExpect3D_vvvv, gaussianExpect3D_vv, kroneckerDelta, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> norm_num

private lemma iterInt3D_vv_energy_sq (i j : Fin 3) :
    IterInt3D (fun v : Vec3 => v i * v j * (energyMode v) ^ 2) := by
  have hrew : ∀ v : Vec3,
      (1 / 4 : ℝ) * (∑ k : Fin 3, ∑ l : Fin 3, v i * v j * v k ^ 2 * v l ^ 2) -
      (5 / 2 : ℝ) * (∑ k : Fin 3, v i * v j * v k * v k) +
      (25 / 4 : ℝ) * (v i * v j) = v i * v j * (energyMode v) ^ 2 := by
    intro v; simp only [energyMode, normSq3, dot3, Fin.sum_univ_three]; ring
  exact iterInt3D_congr hrew
    (iterInt3D_add
      (iterInt3D_sub
        (iterInt3D_const_mul _ (iterInt3D_finset_sum Finset.univ _ fun k _ =>
          iterInt3D_finset_sum Finset.univ _ fun l _ => iterInt3D_v2_sq_sq i j k l))
        (iterInt3D_const_mul _ (iterInt3D_finset_sum Finset.univ _ fun k _ => iterInt3D_v4 i j k k)))
      (iterInt3D_const_mul _ (iterInt3D_v2 i j)))

private lemma gaussianExpect3D_vv_energy_sq (i j : Fin 3) :
    gaussianExpect3D (fun v : Vec3 => v i * v j * (energyMode v) ^ 2) =
      thermalHeatCapacity * kroneckerDelta i j := by
  have h6 : IterInt3D (fun v : Vec3 => ∑ k : Fin 3, ∑ l : Fin 3, v i * v j * v k ^ 2 * v l ^ 2) :=
    iterInt3D_finset_sum Finset.univ _ fun k _ =>
      iterInt3D_finset_sum Finset.univ _ fun l _ => iterInt3D_v2_sq_sq i j k l
  have h4 : IterInt3D (fun v : Vec3 => ∑ k : Fin 3, v i * v j * v k * v k) :=
    iterInt3D_finset_sum Finset.univ _ fun k _ => iterInt3D_v4 i j k k
  have hrew : (fun v : Vec3 => v i * v j * (energyMode v) ^ 2) =
      fun v =>
        (1 / 4 : ℝ) * (∑ k : Fin 3, ∑ l : Fin 3, v i * v j * v k ^ 2 * v l ^ 2) -
        (5 / 2 : ℝ) * (∑ k : Fin 3, v i * v j * v k * v k) +
        (25 / 4 : ℝ) * (v i * v j) := by
    ext v; simp only [energyMode, normSq3, dot3, Fin.sum_univ_three]; ring
  rw [hrew,
    gaussianExpect3D_add (iterInt3D_sub (iterInt3D_const_mul _ h6) (iterInt3D_const_mul _ h4))
      (iterInt3D_const_mul _ (iterInt3D_v2 i j)),
    gaussianExpect3D_sub (iterInt3D_const_mul _ h6) (iterInt3D_const_mul _ h4),
    gaussianExpect3D_const_mul, gaussianExpect3D_const_mul, gaussianExpect3D_const_mul,
    gaussianExpect3D_v2_sq_sq_sum i j,
    gaussianExpect3D_finset_sum Finset.univ _ (fun k _ => iterInt3D_v4 i j k k)]
  simp only [gaussianExpect3D_vvvv, gaussianExpect3D_vv, thermalHeatCapacity, kroneckerDelta,
    Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> norm_num

private lemma gaussianExpect3D_vv_udotv_sq (u : Vec3) (i j : Fin 3) :
    gaussianExpect3D (fun v : Vec3 => v i * v j * (dot3 u v) ^ 2) =
      normSq3 u * kroneckerDelta i j + 2 * u i * u j := by
  have hrew : (fun v : Vec3 => v i * v j * (dot3 u v) ^ 2) =
      fun v => ∑ k : Fin 3, ∑ l : Fin 3, (u k * u l) * (v i * v j * v k * v l) := by
    ext v; simp only [dot3, Fin.sum_univ_three]; ring
  rw [hrew,
    gaussianExpect3D_finset_sum Finset.univ _ (fun k _ =>
      iterInt3D_finset_sum Finset.univ _ (fun l _ => iterInt3D_const_mul _ (iterInt3D_v4 i j k l)))]
  simp_rw [gaussianExpect3D_finset_sum Finset.univ _ (fun l _ =>
    iterInt3D_const_mul _ (iterInt3D_v4 i j _ l)),
    gaussianExpect3D_const_mul, gaussianExpect3D_vvvv]
  simp only [normSq3, dot3, kroneckerDelta, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> norm_num <;> ring

theorem gaussian_moments_exact_proof :
    gaussianExpect3D (fun _ => 1) = 1 ∧
    gaussianExpect3D energyMode = -1 ∧
    gaussianExpect3D (fun v => (energyMode v) ^ 2) = thermalHeatCapacity ∧
    (∀ i j : Fin 3, gaussianExpect3D (fun v => v i * v j * energyMode v) = 0) ∧
    (∀ i j : Fin 3,
      gaussianExpect3D (fun v => v i * v j * (energyMode v) ^ 2) =
        thermalHeatCapacity * kroneckerDelta i j) ∧
    (∀ u : Vec3, ∀ i j : Fin 3,
      gaussianExpect3D (fun v => v i * v j * (dot3 u v) ^ 2) =
        normSq3 u * kroneckerDelta i j + 2 * u i * u j) :=
  ⟨gaussianExpect3D_one, gaussianExpect3D_energyMode, gaussianExpect3D_energyMode_sq,
   gaussianExpect3D_vv_energy, gaussianExpect3D_vv_energy_sq, gaussianExpect3D_vv_udotv_sq⟩

/-! ### Part 3: Fluctuation-dissipation intensities, duality, and convection identity -/

private lemma iterInt3D_v_energy (i : Fin 3) : IterInt3D (fun v : Vec3 => v i * energyMode v) := by
  have hrew : ∀ v : Vec3,
      (1 / 2 : ℝ) * (∑ k : Fin 3, v i * v k * v k) - (5 / 2 : ℝ) * v i = v i * energyMode v := by
    intro v; simp only [energyMode, normSq3, dot3, Fin.sum_univ_three]; ring
  have hint3 : ∀ k : Fin 3, IterInt3D (fun v : Vec3 => v i * v k * v k) := fun k => by
    refine iterInt3D_congr (fun v => ?_) (iterInt3D_mono
      ((if i = 0 then 1 else 0) + (if k = 0 then 2 else 0))
      ((if i = 1 then 1 else 0) + (if k = 1 then 2 else 0))
      ((if i = 2 then 1 else 0) + (if k = 2 then 2 else 0)))
    rw [show v i * v k * v k = v i * v k ^ 2 by ring,
      monomial_eq_prod_pow i v, monomial_sq_eq_prod_pow k v]
    simp only [pow_add]; ring
  exact iterInt3D_congr hrew
    (iterInt3D_sub
      (iterInt3D_const_mul _ (iterInt3D_finset_sum Finset.univ _ fun k _ => hint3 k))
      (iterInt3D_const_mul _ (iterInt3D_coord i)))

theorem bracket_eq_two_dirichlet_and_equilibrium_intensities_proof
    (D : ℝ) (b w : Vec3) (d φ : ℝ) :
    (1 / 2 : ℝ) = 2 * (1 / 4 : ℝ) ∧
    (1 / thermalHeatCapacity = 2 / 5) ∧
    (2 * D / thermalHeatCapacity = 4 * D / 5) ∧
    gaussianExpect3D (fun v => (dot3 v b + energyMode v * d) * hydroTest w φ v) =
      dot3 b w + d * φ := by
  refine ⟨by norm_num, by unfold thermalHeatCapacity; norm_num,
    by unfold thermalHeatCapacity; ring, ?_⟩
  let t1 : Vec3 → ℝ := fun v => ∑ i : Fin 3, ∑ j : Fin 3, (b i * w j) * (v i * v j)
  let t2 : Vec3 → ℝ := fun v =>
    (∑ i : Fin 3, (b i * (φ / thermalHeatCapacity) + d * w i) * (v i * energyMode v))
  let t3 : Vec3 → ℝ := fun v => (d * φ / thermalHeatCapacity) * (energyMode v) ^ 2
  have ht1 : IterInt3D t1 :=
    iterInt3D_finset_sum Finset.univ _ fun i _ =>
      iterInt3D_finset_sum Finset.univ _ fun j _ => iterInt3D_const_mul _ (iterInt3D_v2 i j)
  have ht2 : IterInt3D t2 :=
    iterInt3D_finset_sum Finset.univ _ fun i _ => iterInt3D_const_mul _ (iterInt3D_v_energy i)
  have ht3 : IterInt3D t3 := iterInt3D_const_mul _ iterInt3D_energyMode_sq
  have hrew : (fun v : Vec3 => (dot3 v b + energyMode v * d) * hydroTest w φ v) =
      fun v => t1 v + t2 v + t3 v := by
    ext v
    simp only [t1, t2, t3, hydroTest, dot3, Fin.sum_univ_three]
    ring
  rw [hrew, gaussianExpect3D_add (iterInt3D_add ht1 ht2) ht3, gaussianExpect3D_add ht1 ht2]
  have he1 : gaussianExpect3D t1 = dot3 b w := by
    dsimp only [t1]
    rw [gaussianExpect3D_finset_sum Finset.univ _ fun i _ =>
      iterInt3D_finset_sum Finset.univ _ fun j _ => iterInt3D_const_mul _ (iterInt3D_v2 i j)]
    simp_rw [gaussianExpect3D_finset_sum Finset.univ _ fun j _ =>
      iterInt3D_const_mul _ (iterInt3D_v2 _ j),
      gaussianExpect3D_const_mul, gaussianExpect3D_vv]
    simp only [dot3, kroneckerDelta, Fin.sum_univ_three]
    norm_num
  have he2 : gaussianExpect3D t2 = 0 := by
    apply gaussianExpect3D_odd_eq_zero
    intro v
    have hE : energyMode (fun i => -v i) = energyMode v := by
      simp only [energyMode, normSq3, dot3, Fin.sum_univ_three]; ring
    simp only [t2, hE, Fin.sum_univ_three]
    ring
  have he3 : gaussianExpect3D t3 = d * φ := by
    dsimp only [t3]
    rw [gaussianExpect3D_const_mul, gaussianExpect3D_energyMode_sq]
    unfold thermalHeatCapacity
    ring
  rw [he1, he2, he3, add_zero]

private lemma iterInt3D_v3 (i j k : Fin 3) : IterInt3D (fun v : Vec3 => v i * v j * v k) := by
  refine iterInt3D_congr (fun v => ?_) (iterInt3D_mono
    ((if i = 0 then 1 else 0) + (if j = 0 then 1 else 0) + (if k = 0 then 1 else 0))
    ((if i = 1 then 1 else 0) + (if j = 1 then 1 else 0) + (if k = 1 then 1 else 0))
    ((if i = 2 then 1 else 0) + (if j = 2 then 1 else 0) + (if k = 2 then 1 else 0)))
  rw [monomial_eq_prod_pow i v, monomial_eq_prod_pow j v, monomial_eq_prod_pow k v]
  simp only [pow_add]; ring

private lemma iterInt3D_v5 (i j k l m : Fin 3) :
    IterInt3D (fun v : Vec3 => v i * v j * v k * v l * v m) := by
  refine iterInt3D_congr (fun v => ?_) (iterInt3D_mono
    ((if i = 0 then 1 else 0) + (if j = 0 then 1 else 0) + (if k = 0 then 1 else 0) + (if l = 0 then 1 else 0) + (if m = 0 then 1 else 0))
    ((if i = 1 then 1 else 0) + (if j = 1 then 1 else 0) + (if k = 1 then 1 else 0) + (if l = 1 then 1 else 0) + (if m = 1 then 1 else 0))
    ((if i = 2 then 1 else 0) + (if j = 2 then 1 else 0) + (if k = 2 then 1 else 0) + (if l = 2 then 1 else 0) + (if m = 2 then 1 else 0)))
  rw [monomial_eq_prod_pow i v, monomial_eq_prod_pow j v, monomial_eq_prod_pow k v,
    monomial_eq_prod_pow l v, monomial_eq_prod_pow m v]
  simp only [pow_add]; ring

private lemma iterInt3D_v3_energy (i j k : Fin 3) :
    IterInt3D (fun v : Vec3 => v i * v j * v k * energyMode v) := by
  have hrew : ∀ v : Vec3,
      (1 / 2 : ℝ) * (∑ l : Fin 3, v i * v j * v k * v l * v l) -
      (5 / 2 : ℝ) * (v i * v j * v k) = v i * v j * v k * energyMode v := by
    intro v; simp only [energyMode, normSq3, dot3, Fin.sum_univ_three]; ring
  exact iterInt3D_congr hrew
    (iterInt3D_sub
      (iterInt3D_const_mul _ (iterInt3D_finset_sum Finset.univ _ fun l _ => iterInt3D_v5 i j k l l))
      (iterInt3D_const_mul _ (iterInt3D_v3 i j k)))

private lemma iterInt3D_v_energy_cubed (i : Fin 3) :
    IterInt3D (fun v : Vec3 => v i * (energyMode v) ^ 3) := by
  have hrew : ∀ v : Vec3,
      (1 / 8 : ℝ) * (∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        v i * v j ^ 2 * v k ^ 2 * v l ^ 2) -
      (15 / 8 : ℝ) * (∑ j : Fin 3, ∑ k : Fin 3, v i * v j ^ 2 * v k ^ 2) +
      (75 / 8 : ℝ) * (∑ j : Fin 3, v i * v j * v j) -
      (125 / 8 : ℝ) * v i = v i * (energyMode v) ^ 3 := by
    intro v; simp only [energyMode, normSq3, dot3, Fin.sum_univ_three]; ring
  have h7 : ∀ j k l : Fin 3, IterInt3D (fun v : Vec3 => v i * v j ^ 2 * v k ^ 2 * v l ^ 2) := by
    intro j k l
    refine iterInt3D_congr (fun v => ?_) (iterInt3D_mono
      ((if i = 0 then 1 else 0) + (if j = 0 then 2 else 0) + (if k = 0 then 2 else 0) + (if l = 0 then 2 else 0))
      ((if i = 1 then 1 else 0) + (if j = 1 then 2 else 0) + (if k = 1 then 2 else 0) + (if l = 1 then 2 else 0))
      ((if i = 2 then 1 else 0) + (if j = 2 then 2 else 0) + (if k = 2 then 2 else 0) + (if l = 2 then 2 else 0)))
    rw [monomial_eq_prod_pow i v, monomial_sq_eq_prod_pow j v, monomial_sq_eq_prod_pow k v,
      monomial_sq_eq_prod_pow l v]
    simp only [pow_add]; ring
  have h5 : ∀ j k : Fin 3, IterInt3D (fun v : Vec3 => v i * v j ^ 2 * v k ^ 2) := by
    intro j k
    refine iterInt3D_congr (fun v => ?_) (iterInt3D_mono
      ((if i = 0 then 1 else 0) + (if j = 0 then 2 else 0) + (if k = 0 then 2 else 0))
      ((if i = 1 then 1 else 0) + (if j = 1 then 2 else 0) + (if k = 1 then 2 else 0))
      ((if i = 2 then 1 else 0) + (if j = 2 then 2 else 0) + (if k = 2 then 2 else 0)))
    rw [monomial_eq_prod_pow i v, monomial_sq_eq_prod_pow j v, monomial_sq_eq_prod_pow k v]
    simp only [pow_add]; ring
  exact iterInt3D_congr hrew
    (iterInt3D_sub
      (iterInt3D_add
        (iterInt3D_sub
          (iterInt3D_const_mul _ (iterInt3D_finset_sum Finset.univ _ fun j _ =>
            iterInt3D_finset_sum Finset.univ _ fun k _ =>
              iterInt3D_finset_sum Finset.univ _ fun l _ => h7 j k l))
          (iterInt3D_const_mul _ (iterInt3D_finset_sum Finset.univ _ fun j _ =>
            iterInt3D_finset_sum Finset.univ _ fun k _ => h5 j k)))
        (iterInt3D_const_mul _ (iterInt3D_finset_sum Finset.univ _ fun j _ => iterInt3D_v3 i j j)))
      (iterInt3D_const_mul _ (iterInt3D_coord i)))

theorem invariant_flux_convection_identity_proof
    (b u ψ : Vec3) (d θ : ℝ) (G : Fin 3 → Fin 3 → ℝ)
    (hDivFree : ∑ i : Fin 3, G i i = 0) :
    gaussianExpect3D (fun v =>
      (dot3 v b + energyMode v * d) *
      (dot3 v u + energyMode v * θ) *
      ((∑ i : Fin 3, ∑ j : Fin 3, tracelessStress v i j * G i j) +
        (∑ k : Fin 3, heatFluxMode v k * ψ k) / thermalHeatCapacity)) =
      (∑ i : Fin 3, ∑ j : Fin 3, (b i * u j + u i * b j) * G i j) +
      dot3 (add3 (smul3 θ b) (smul3 d u)) ψ := by
  -- Notice that because `∑ i, G i i = 0`, the trace term in `tracelessStress` vanishes identically!
  have hStress : ∀ v : Vec3,
      (∑ i : Fin 3, ∑ j : Fin 3, tracelessStress v i j * G i j) =
        ∑ i : Fin 3, ∑ j : Fin 3, v i * v j * G i j := by
    intro v
    have htr : ∑ i : Fin 3, ∑ j : Fin 3, ((normSq3 v / 3) * kroneckerDelta i j) * G i j = 0 := by
      have hsum : (∑ i : Fin 3, ∑ j : Fin 3, ((normSq3 v / 3) * kroneckerDelta i j) * G i j) =
          (normSq3 v / 3) * (∑ i : Fin 3, G i i) := by
        simp only [kroneckerDelta, Fin.sum_univ_three]
        norm_num; ring
      rw [hsum, hDivFree, mul_zero]
    have hsplit :
        (∑ i : Fin 3, ∑ j : Fin 3, tracelessStress v i j * G i j) =
        (∑ i : Fin 3, ∑ j : Fin 3, v i * v j * G i j) -
        (∑ i : Fin 3, ∑ j : Fin 3, ((normSq3 v / 3) * kroneckerDelta i j) * G i j) := by
      simp only [tracelessStress, Fin.sum_univ_three]
      ring
    rw [hsplit, htr, sub_zero]
  -- Split into three surviving even pieces + one odd piece (which integrates to 0).
  let p1 : Vec3 → ℝ := fun v =>
    ∑ p : Fin 3, ∑ q : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
      (b p * u q * G i j) * (v p * v q * v i * v j)
  let p2 : Vec3 → ℝ := fun v =>
    ∑ i : Fin 3, ∑ j : Fin 3, (d * θ * G i j) * (v i * v j * (energyMode v) ^ 2)
  let p3 : Vec3 → ℝ := fun v =>
    ∑ j : Fin 3, ∑ k : Fin 3,
      (((θ * b j + d * u j) * ψ k) / thermalHeatCapacity) * (v j * v k * (energyMode v) ^ 2)
  let pOdd : Vec3 → ℝ := fun v =>
    (∑ p : Fin 3, ∑ q : Fin 3, ∑ k : Fin 3,
      (b p * u q * ψ k / thermalHeatCapacity) * (v p * v q * v k * energyMode v)) +
    (∑ p : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
      ((θ * b p + d * u p) * G i j) * (v p * v i * v j * energyMode v)) +
    (∑ k : Fin 3, (d * θ * ψ k / thermalHeatCapacity) * (v k * (energyMode v) ^ 3))
  have hp1 : IterInt3D p1 :=
    iterInt3D_finset_sum Finset.univ _ fun p _ =>
      iterInt3D_finset_sum Finset.univ _ fun q _ =>
        iterInt3D_finset_sum Finset.univ _ fun i _ =>
          iterInt3D_finset_sum Finset.univ _ fun j _ =>
            iterInt3D_const_mul _ (iterInt3D_v4 p q i j)
  have hp2 : IterInt3D p2 :=
    iterInt3D_finset_sum Finset.univ _ fun i _ =>
      iterInt3D_finset_sum Finset.univ _ fun j _ =>
        iterInt3D_const_mul _ (iterInt3D_vv_energy_sq i j)
  have hp3 : IterInt3D p3 :=
    iterInt3D_finset_sum Finset.univ _ fun j _ =>
      iterInt3D_finset_sum Finset.univ _ fun k _ =>
        iterInt3D_const_mul _ (iterInt3D_vv_energy_sq j k)
  have hpOdd : IterInt3D pOdd :=
    iterInt3D_add
      (iterInt3D_add
        (iterInt3D_finset_sum Finset.univ _ fun p _ =>
          iterInt3D_finset_sum Finset.univ _ fun q _ =>
            iterInt3D_finset_sum Finset.univ _ fun k _ =>
              iterInt3D_const_mul _ (iterInt3D_v3_energy p q k))
        (iterInt3D_finset_sum Finset.univ _ fun p _ =>
          iterInt3D_finset_sum Finset.univ _ fun i _ =>
            iterInt3D_finset_sum Finset.univ _ fun j _ =>
              iterInt3D_const_mul _ (iterInt3D_v3_energy p i j)))
      (iterInt3D_finset_sum Finset.univ _ fun k _ =>
        iterInt3D_const_mul _ (iterInt3D_v_energy_cubed k))
  have hrew : (fun v : Vec3 =>
      (dot3 v b + energyMode v * d) *
      (dot3 v u + energyMode v * θ) *
      ((∑ i : Fin 3, ∑ j : Fin 3, tracelessStress v i j * G i j) +
        (∑ k : Fin 3, heatFluxMode v k * ψ k) / thermalHeatCapacity)) =
      fun v => p1 v + p2 v + p3 v + pOdd v := by
    ext v
    rw [hStress v]
    simp only [p1, p2, p3, pOdd, dot3, heatFluxMode, Fin.sum_univ_three]
    ring
  rw [hrew,
    gaussianExpect3D_add (iterInt3D_add (iterInt3D_add hp1 hp2) hp3) hpOdd,
    gaussianExpect3D_add (iterInt3D_add hp1 hp2) hp3,
    gaussianExpect3D_add hp1 hp2]
  have he1 : gaussianExpect3D p1 = ∑ i : Fin 3, ∑ j : Fin 3, (b i * u j + u i * b j) * G i j := by
    dsimp only [p1]
    rw [gaussianExpect3D_finset_sum Finset.univ _ fun p _ =>
      iterInt3D_finset_sum Finset.univ _ fun q _ =>
        iterInt3D_finset_sum Finset.univ _ fun i _ =>
          iterInt3D_finset_sum Finset.univ _ fun j _ =>
            iterInt3D_const_mul _ (iterInt3D_v4 p q i j)]
    simp_rw [gaussianExpect3D_finset_sum Finset.univ _ fun q _ =>
      iterInt3D_finset_sum Finset.univ _ fun i _ =>
        iterInt3D_finset_sum Finset.univ _ fun j _ =>
          iterInt3D_const_mul _ (iterInt3D_v4 _ q i j)]
    simp_rw [gaussianExpect3D_finset_sum Finset.univ _ fun i _ =>
      iterInt3D_finset_sum Finset.univ _ fun j _ =>
        iterInt3D_const_mul _ (iterInt3D_v4 _ _ i j)]
    simp_rw [gaussianExpect3D_finset_sum Finset.univ _ fun j _ =>
      iterInt3D_const_mul _ (iterInt3D_v4 _ _ _ j),
      gaussianExpect3D_const_mul, gaussianExpect3D_vvvv]
    simp only [kroneckerDelta, Fin.sum_univ_three] at hDivFree ⊢
    norm_num
    linear_combination (b 0 * u 0 + b 1 * u 1 + b 2 * u 2) * hDivFree
  have he2 : gaussianExpect3D p2 = 0 := by
    dsimp only [p2]
    rw [gaussianExpect3D_finset_sum Finset.univ _ fun i _ =>
      iterInt3D_finset_sum Finset.univ _ fun j _ =>
        iterInt3D_const_mul _ (iterInt3D_vv_energy_sq i j)]
    simp_rw [gaussianExpect3D_finset_sum Finset.univ _ fun j _ =>
      iterInt3D_const_mul _ (iterInt3D_vv_energy_sq _ j),
      gaussianExpect3D_const_mul, gaussianExpect3D_vv_energy_sq]
    simp only [kroneckerDelta, Fin.sum_univ_three] at hDivFree ⊢
    norm_num
    linear_combination (d * θ * thermalHeatCapacity) * hDivFree
  have he3 : gaussianExpect3D p3 = dot3 (add3 (smul3 θ b) (smul3 d u)) ψ := by
    dsimp only [p3]
    rw [gaussianExpect3D_finset_sum Finset.univ _ fun j _ =>
      iterInt3D_finset_sum Finset.univ _ fun k _ =>
        iterInt3D_const_mul _ (iterInt3D_vv_energy_sq j k)]
    simp_rw [gaussianExpect3D_finset_sum Finset.univ _ fun k _ =>
      iterInt3D_const_mul _ (iterInt3D_vv_energy_sq _ k),
      gaussianExpect3D_const_mul, gaussianExpect3D_vv_energy_sq]
    simp only [dot3, add3, smul3, kroneckerDelta, thermalHeatCapacity, Fin.sum_univ_three]
    norm_num
  have heOdd : gaussianExpect3D pOdd = 0 := by
    apply gaussianExpect3D_odd_eq_zero
    intro v
    have hE : energyMode (fun i => -v i) = energyMode v := by
      simp only [energyMode, normSq3, dot3, Fin.sum_univ_three]; ring
    simp only [pOdd, hE, Fin.sum_univ_three]
    ring
  rw [he1, he2, he3, heOdd, add_zero, add_zero]

/-! ### Part 4: Second-order background positivity, cancellation, and bootstrap (Section 4) -/

theorem second_order_datum_positivity_and_collision_cancel_proof
    (κ a₀ a aStar a' aStar' : ℝ)
    (hInv : a' + aStar' = a + aStar) :
    (1 / 2 : ℝ) ≤ secondOrderFactor κ a₀ ∧
    0 < secondOrderFactor κ a₀ ∧
    a' * aStar' - a * aStar = -((1 / 2 : ℝ) * (a' ^ 2 + aStar' ^ 2 - a ^ 2 - aStar ^ 2)) := by
  have hge : (1 / 2 : ℝ) ≤ secondOrderFactor κ a₀ := by
    unfold secondOrderFactor
    nlinarith [sq_nonneg (κ * a₀ + 1)]
  refine ⟨hge, by linarith, ?_⟩
  have hsq : (a' + aStar') ^ 2 = (a + aStar) ^ 2 := by rw [hInv]
  linarith

theorem background_bootstrap_closure_proof
    (C κ Y : ℝ) (hC : 0 < C) (_hκpos : 0 < κ) (hκ : κ ≤ (8 * C)⁻¹)
    (hY0 : 0 ≤ Y) (hY1 : Y ≤ 1)
    (hBoot : Y ≤ C * κ + (1 / 4 : ℝ) * Y + C * κ * (Y + Y ^ 2)) :
    Y ≤ 2 * C * κ := by
  have hCκ : C * κ ≤ 1 / 8 := by
    have h8C : 0 < 8 * C := by positivity
    have h1 := mul_le_mul_of_nonneg_left hκ h8C.le
    rw [mul_inv_cancel₀ h8C.ne'] at h1
    linarith
  have hYsq : Y ^ 2 ≤ Y := by nlinarith
  have hquad : C * κ * (Y + Y ^ 2) ≤ (1 / 4 : ℝ) * Y := by
    have h1 : Y + Y ^ 2 ≤ 2 * Y := by linarith
    have h2 : C * κ * (Y + Y ^ 2) ≤ C * κ * (2 * Y) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : C * κ * (2 * Y) ≤ (1 / 8 : ℝ) * (2 * Y) := by
      have h2Y : 0 ≤ 2 * Y := by linarith
      exact mul_le_mul_of_nonneg_right hCκ h2Y
    linarith
  linarith

/-! ### Part 5: Lemma 3.1 (`op_lem`) and Theorem 4.1 (`bg_thm`) -/

theorem op_lem_proof (O : CollisionOperatorSystem) :
    (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ v : Vec3, c₁ * weightM v ≤ O.collisionFreq v ∧ O.collisionFreq v ≤ c₂ * weightM v) ∧
    (∀ b : ℝ, 0 < b → b < 2 → O.CompactK b) ∧
    O.SelfAdjointOnL2M ∧
    (∀ h k : O.FormFn, O.dirichletForm h k = (1 / 4 : ℝ) * O.collisionFormIntegral h k) ∧
    (∀ h k : O.FormFn, O.dirichletForm h k = O.dirichletForm k h) ∧
    (∃ c₀ : ℝ, 0 < c₀ ∧ ∀ h : O.FormFn, c₀ * O.orthFormNormSq h ≤ O.dirichletForm h h) ∧
    (∀ b : ℝ, 0 < b → b ≤ 1 → ∃ M_b : ℝ, 0 < M_b ∧ O.FredholmInverseBound b M_b) ∧
    0 < O.viscosity ∧
    0 < O.diffusivity ∧
    (∀ i j k l : Fin 3,
      O.invPairing (fun v => tracelessStress v i j) (fun v => tracelessStress v k l) =
        O.viscosity * isotropicRank4 i j k l) ∧
    (∀ i j : Fin 3,
      O.invPairing (fun v => heatFluxMode v i) (fun v => heatFluxMode v j) =
        thermalHeatCapacity * O.diffusivity * kroneckerDelta i j) ∧
    (∀ i j k : Fin 3,
      O.invPairing (fun v => tracelessStress v i j) (fun v => heatFluxMode v k) = 0) := by
  obtain ⟨α_A, hαA_pos, hαA⟩ := O.isotropicA
  obtain ⟨α_J, hαJ_pos, hαJ⟩ := O.isotropicJ
  have hViscEq : O.viscosity = α_A := by
    unfold CollisionOperatorSystem.viscosity
    simp_rw [hαA]
    simp only [isotropicRank4, kroneckerDelta, Fin.sum_univ_three]
    norm_num
    ring
  have hDiffEq : O.diffusivity = α_J / thermalHeatCapacity := by
    unfold CollisionOperatorSystem.diffusivity
    simp_rw [hαJ]
    simp only [kroneckerDelta, thermalHeatCapacity, Fin.sum_univ_three]
    norm_num
    ring
  have hDiffPos : 0 < O.diffusivity := by
    rw [hDiffEq]
    unfold thermalHeatCapacity
    positivity
  have hCompact : ∀ b : ℝ, 0 < b → b < 2 → O.CompactK b :=
    fun b hb0 hb2 => O.compactFromSchur b hb0 hb2 (O.schurKernel b hb0 hb2)
  have hSA : O.SelfAdjointOnL2M := O.selfAdjointFromBoundedSymm (hCompact 1 zero_lt_one one_lt_two)
  have hSymm : ∀ h k : O.FormFn, O.dirichletForm h k = O.dirichletForm k h := by
    intro h k
    rw [O.dirichletQuarterIdentity h k, O.dirichletQuarterIdentity k h, O.collisionFormSymmetric h k]
  have hGap := O.spectralGapFromCompact (hCompact 1 zero_lt_one one_lt_two) hSA
  have hFred : ∀ b : ℝ, 0 < b → b ≤ 1 → ∃ M_b : ℝ, 0 < M_b ∧ O.FredholmInverseBound b M_b :=
    fun b hb0 hb1 => O.fredholmFromCompact b hb0 hb1 (hCompact b hb0 (by linarith))
  have hCross : ∀ i j k : Fin 3,
      O.invPairing (fun v => tracelessStress v i j) (fun v => heatFluxMode v k) = 0 := by
    intro i j k
    have hEven : (fun v : Vec3 => tracelessStress (smul3 (-1) v) i j) =
        fun v => tracelessStress v i j := by
      ext v
      simp only [tracelessStress, smul3, normSq3, dot3, Fin.sum_univ_three]
      ring
    have hOdd : (fun v : Vec3 => heatFluxMode (smul3 (-1) v) k) =
        fun v => -(heatFluxMode v k) := by
      ext v
      simp only [heatFluxMode, energyMode, smul3, normSq3, dot3, Fin.sum_univ_three]
      ring
    have hPar := O.invPairingParity (fun v => tracelessStress v i j) (fun v => heatFluxMode v k)
    rw [hEven, hOdd, O.invPairingNegRight] at hPar
    linarith
  refine ⟨O.freqComparable, hCompact, hSA, O.dirichletQuarterIdentity, hSymm, hGap, hFred,
    hViscEq ▸ hαA_pos, hDiffPos, ?_, ?_, hCross⟩
  · intro i j k l
    rw [hViscEq]
    exact hαA i j k l
  · intro i j
    rw [hDiffEq]
    have hc : thermalHeatCapacity ≠ 0 := by unfold thermalHeatCapacity; norm_num
    rw [mul_div_cancel₀ _ hc]
    exact hαJ i j

theorem bg_thm_proof (B : BackgroundSystem) :
    ∃ C_Ts κ_star : ℝ, 0 < C_Ts ∧ 0 < κ_star ∧
      ∀ κ : ℝ, 0 < κ → κ ≤ κ_star →
        B.SolvesBoltzmann κ ∧
        B.RegularityInC0Hs κ ∧
        (∀ t : ℝ, 0 ≤ t → t ≤ B.T → ∀ x v : Vec3,
          B.densityF κ t x v =
            unitMaxwellian v + κ * Real.sqrt (unitMaxwellian v) * B.perturbationG κ t x v ∧
          0 ≤ B.densityF κ t x v) ∧
        (∀ x v : Vec3,
          B.densityF κ 0 x v = unitMaxwellian v * secondOrderFactor κ (B.initAmplitude x v)) ∧
        B.strongErrorNorm κ ≤ C_Ts * κ := by
  refine ⟨2 * B.C_r + B.C_b, min B.κ₀ (8 * B.C_r)⁻¹,
    by linarith [B.hCr, B.hCb], lt_min B.hκ₀ (inv_pos.mpr (by linarith [B.hCr])), ?_⟩
  intro κ hκpos hκle
  have hκ0 : κ ≤ B.κ₀ := le_trans hκle (min_le_left _ _)
  have hκ8 : κ ≤ (8 * B.C_r)⁻¹ := le_trans hκle (min_le_right _ _)
  obtain ⟨hY0, hY1, hBoot⟩ := B.dampedBootstrap κ hκpos hκ0
  have hYbound : B.remainderNormY κ ≤ 2 * B.C_r * κ :=
    background_bootstrap_closure_proof B.C_r κ (B.remainderNormY κ) B.hCr hκpos hκ8 hY0 hY1 hBoot
  have hYlt1 : B.remainderNormY κ < 1 := by
    have h8C : 0 < 8 * B.C_r := by linarith [B.hCr]
    have h1 := mul_le_mul_of_nonneg_left hκ8 h8C.le
    rw [mul_inv_cancel₀ h8C.ne'] at h1
    linarith
  have hPosDatum : ∀ x v : Vec3, 0 < secondOrderFactor κ (B.initAmplitude x v) := fun x v =>
    (second_order_datum_positivity_and_collision_cancel_proof κ (B.initAmplitude x v) 0 0 0 0 rfl).2.1
  obtain ⟨hSol, hReg, hForm, hInit⟩ := B.continuationFromBootstrap κ hκpos hκ0 hPosDatum hYlt1
  have hErr : B.strongErrorNorm κ ≤ (2 * B.C_r + B.C_b) * κ := by
    have hTri := B.triangleToStrongError κ hκpos hκ0 hYlt1
    linarith
  exact ⟨hSol, hReg, hForm, hInit, hErr⟩

end HardSphereFluctuations.Proofs
