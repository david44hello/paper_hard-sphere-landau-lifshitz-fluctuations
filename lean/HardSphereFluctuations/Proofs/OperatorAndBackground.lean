-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.CoreSpaces
public import HardSphereFluctuations.Defs.PaperInterfaces
import HardSphereFluctuations.Proofs.CarlemanCompact
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace HardSphereFluctuations.Proofs

open scoped BigOperators
open MeasureTheory Set Filter Topology Real

/-! ### Collision invariants, and the collision as an involution (Section 3) -/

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

/-! ### Moments of the Maxwellian in one and three dimensions (Sections 3, 4 and 6) -/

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

/-- The three coordinates of `![a, b, c]`, in this and the next two lemmas. With them the Maxwellian on `ℝ³` is written as a
product of three Maxwellians on `ℝ`. -/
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

/-- Integrability of the iterated integrals in `gaussianExpect3D`. -/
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

/-- An odd function has mean zero: if `h(-v) = -h(v)` for all `v`, then `gaussianExpect3D h = 0`. -/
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

/-! ### Gaussian moments on `ℝ³` in coordinates -/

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

/-! ### The covariances of the fluctuations, duality, and the convection identity -/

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
  -- Since `∑ i, G i i = 0`, the trace part of `tracelessStress` does not contribute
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

/-! ### The background of Section 4: positivity, cancellation, and the bootstrap -/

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


/-! ### Bounds of the collision frequency (Lemma 3.1) -/

private lemma op_normSq3_nonneg (v : Vec3) : 0 ≤ normSq3 v := by
  simp only [normSq3, dot3, Fin.sum_univ_three]
  nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]

private lemma op_norm3_nonneg (v : Vec3) : 0 ≤ norm3 v := Real.sqrt_nonneg _

private lemma op_norm3_sq (v : Vec3) : (norm3 v) ^ 2 = normSq3 v :=
  Real.sq_sqrt (op_normSq3_nonneg v)

private lemma op_norm3_neg (v : Vec3) : norm3 (smul3 (-1) v) = norm3 v := by
  unfold norm3 normSq3 dot3 smul3
  congr 1; simp only [Fin.sum_univ_three]; ring

private lemma op_cauchy_schwarz_vec3 (a b : Vec3) :
    (dot3 a b) ^ 2 ≤ normSq3 a * normSq3 b := by
  simp only [normSq3, dot3, Fin.sum_univ_three]
  nlinarith [sq_nonneg (a 0 * b 1 - a 1 * b 0),
    sq_nonneg (a 0 * b 2 - a 2 * b 0),
    sq_nonneg (a 1 * b 2 - a 2 * b 1)]

private lemma op_norm3_add_le (a b : Vec3) : norm3 (add3 a b) ≤ norm3 a + norm3 b := by
  have hsq : normSq3 (add3 a b) ≤ (norm3 a + norm3 b) ^ 2 := by
    have hcs : dot3 a b ≤ norm3 a * norm3 b := by
      have h1 : (dot3 a b) ^ 2 ≤ (norm3 a * norm3 b) ^ 2 := by
        rw [mul_pow, op_norm3_sq, op_norm3_sq]
        exact op_cauchy_schwarz_vec3 a b
      exact le_of_sq_le_sq h1 (mul_nonneg (op_norm3_nonneg a) (op_norm3_nonneg b))
    have hexp : normSq3 (add3 a b) = normSq3 a + 2 * dot3 a b + normSq3 b := by
      simp only [normSq3, dot3, add3, Fin.sum_univ_three]; ring
    rw [hexp, add_sq, op_norm3_sq, op_norm3_sq]
    linarith
  calc norm3 (add3 a b) = Real.sqrt (normSq3 (add3 a b)) := rfl
    _ ≤ Real.sqrt ((norm3 a + norm3 b) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = norm3 a + norm3 b := Real.sqrt_sq (add_nonneg (op_norm3_nonneg a) (op_norm3_nonneg b))

private lemma op_norm3_sub_le (a b : Vec3) : norm3 (sub3 a b) ≤ norm3 a + norm3 b := by
  have h : sub3 a b = add3 a (smul3 (-1) b) := by
    ext i; simp [sub3, add3, smul3, sub_eq_add_neg]
  rw [h]
  simpa [op_norm3_neg] using op_norm3_add_le a (smul3 (-1) b)

private lemma op_symm_norm3_lower (v w : Vec3) :
    norm3 v + norm3 w ≤ norm3 (sub3 v w) + norm3 (add3 v w) := by
  have h1 : add3 (sub3 v w) (add3 v w) = smul3 2 v := by
    ext i; simp [add3, sub3, smul3]; ring
  have h2 : sub3 (add3 v w) (sub3 v w) = smul3 2 w := by
    ext i; simp [add3, sub3, smul3]; ring
  have hsmul : ∀ u : Vec3, norm3 (smul3 2 u) = 2 * norm3 u := by
    intro u; unfold norm3
    have hsq : normSq3 (smul3 2 u) = 4 * normSq3 u := by
      simp only [normSq3, dot3, smul3, Fin.sum_univ_three]; ring
    rw [hsq, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    have : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [this]
  have hv : 2 * norm3 v ≤ norm3 (sub3 v w) + norm3 (add3 v w) := by
    rw [← hsmul v, ← h1]; exact op_norm3_add_le _ _
  have hw : 2 * norm3 w ≤ norm3 (add3 v w) + norm3 (sub3 v w) := by
    rw [← hsmul w, ← h2]; exact op_norm3_sub_le _ _
  linarith

private lemma op_weightM_ge_one (v : Vec3) : 1 ≤ weightM v := by
  unfold weightM
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (1 + normSq3 v) := Real.sqrt_le_sqrt (by linarith [op_normSq3_nonneg v])

private lemma op_norm3_le_weightM (v : Vec3) : norm3 v ≤ weightM v := by
  unfold norm3 weightM; exact Real.sqrt_le_sqrt (by linarith)

private lemma op_weightM_le_one_add_norm3 (v : Vec3) : weightM v ≤ 1 + norm3 v := by
  unfold weightM
  have h : 1 + normSq3 v ≤ (1 + norm3 v) ^ 2 := by
    rw [add_sq, one_pow, op_norm3_sq]; linarith [op_norm3_nonneg v]
  calc Real.sqrt (1 + normSq3 v) ≤ Real.sqrt ((1 + norm3 v) ^ 2) := Real.sqrt_le_sqrt h
    _ = 1 + norm3 v := Real.sqrt_sq (by linarith [op_norm3_nonneg v])

private lemma op_unitMaxwellian1D_nonneg (x : ℝ) : 0 ≤ unitMaxwellian1D x := by
  unfold unitMaxwellian1D; positivity

private lemma op_unitMaxwellian_nonneg (v : Vec3) : 0 ≤ unitMaxwellian v := by
  unfold unitMaxwellian; positivity

private lemma op_continuous_unitMaxwellian1D : Continuous unitMaxwellian1D := by
  unfold unitMaxwellian1D; fun_prop

private lemma op_integrable_unitMaxwellian1D : Integrable unitMaxwellian1D := by
  simpa using integrable_pow_unitMaxwellian1D 0

private lemma op_integrable_abs_unitMaxwellian1D :
    Integrable (fun x : ℝ => |x| * unitMaxwellian1D x) := by
  have h1 := (integrable_pow_unitMaxwellian1D 1).abs
  refine h1.congr (Filter.Eventually.of_forall fun x => ?_)
  simp [pow_one, abs_mul, abs_of_nonneg (op_unitMaxwellian1D_nonneg x)]

private lemma op_norm3_le_abs_sum (v : Vec3) : norm3 v ≤ |v 0| + |v 1| + |v 2| := by
  unfold norm3
  have hsq : normSq3 v ≤ (|v 0| + |v 1| + |v 2|) ^ 2 := by
    simp only [normSq3, dot3, Fin.sum_univ_three]
    nlinarith [abs_nonneg (v 0), abs_nonneg (v 1), abs_nonneg (v 2),
      sq_abs (v 0), sq_abs (v 1), sq_abs (v 2)]
  calc Real.sqrt (normSq3 v) ≤ Real.sqrt ((|v 0| + |v 1| + |v 2|) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = |v 0| + |v 1| + |v 2| := Real.sqrt_sq (by positivity)

private lemma op_continuous_norm3_sub (v : Vec3) :
    Continuous (fun w : ℝ × ℝ × ℝ => norm3 (sub3 v ![w.1, w.2.1, w.2.2])) := by
  unfold norm3 normSq3 dot3 sub3
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  fun_prop

private lemma op_integrable_slice2 (v : Vec3) (w₀ w₁ : ℝ) :
    Integrable (fun w₂ : ℝ =>
      norm3 (sub3 v ![w₀, w₁, w₂]) * unitMaxwellian ![w₀, w₁, w₂]) := by
  have hcont : Continuous (fun w₂ : ℝ =>
      norm3 (sub3 v ![w₀, w₁, w₂]) * unitMaxwellian ![w₀, w₁, w₂]) := by
    have h1 : Continuous (fun w₂ : ℝ => norm3 (sub3 v ![w₀, w₁, w₂])) :=
      (op_continuous_norm3_sub v).comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    have h2 : Continuous (fun w₂ : ℝ => unitMaxwellian ![w₀, w₁, w₂]) := by
      simp_rw [unitMaxwellian_eq_prod]
      exact continuous_const.mul op_continuous_unitMaxwellian1D
    exact h1.mul h2
  have hdom : Integrable (fun w₂ : ℝ =>
      ((norm3 v + |w₀| + |w₁|) * unitMaxwellian1D w₀ * unitMaxwellian1D w₁) * unitMaxwellian1D w₂ +
      (unitMaxwellian1D w₀ * unitMaxwellian1D w₁) * (|w₂| * unitMaxwellian1D w₂)) :=
    (op_integrable_unitMaxwellian1D.const_mul _).add (op_integrable_abs_unitMaxwellian1D.const_mul _)
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun w₂ => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (op_norm3_nonneg _) (op_unitMaxwellian_nonneg _)),
    unitMaxwellian_eq_prod]
  have hle : norm3 (sub3 v ![w₀, w₁, w₂]) ≤ norm3 v + |w₀| + |w₁| + |w₂| := by
    have h1 := op_norm3_sub_le v ![w₀, w₁, w₂]
    have h2 := op_norm3_le_abs_sum ![w₀, w₁, w₂]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h2
    linarith
  have hM01 : 0 ≤ unitMaxwellian1D w₀ * unitMaxwellian1D w₁ :=
    mul_nonneg (op_unitMaxwellian1D_nonneg w₀) (op_unitMaxwellian1D_nonneg w₁)
  have hM : 0 ≤ unitMaxwellian1D w₀ * unitMaxwellian1D w₁ * unitMaxwellian1D w₂ :=
    mul_nonneg hM01 (op_unitMaxwellian1D_nonneg w₂)
  have hmul := mul_le_mul_of_nonneg_right hle hM
  linarith

private lemma op_integrable_slice1 (v : Vec3) (w₀ : ℝ) :
    Integrable (fun w₁ : ℝ =>
      ∫ w₂ : ℝ, norm3 (sub3 v ![w₀, w₁, w₂]) * unitMaxwellian ![w₀, w₁, w₂]) := by
  have hdom : Integrable (fun w₁ : ℝ =>
      ((norm3 v + |w₀| + ∫ x, |x| * unitMaxwellian1D x) * unitMaxwellian1D w₀) * unitMaxwellian1D w₁ +
      unitMaxwellian1D w₀ * (|w₁| * unitMaxwellian1D w₁)) :=
    (op_integrable_unitMaxwellian1D.const_mul _).add (op_integrable_abs_unitMaxwellian1D.const_mul _)
  have haesm : AEStronglyMeasurable
      (fun w₁ : ℝ => ∫ w₂ : ℝ, norm3 (sub3 v ![w₀, w₁, w₂]) * unitMaxwellian ![w₀, w₁, w₂]) volume := by
    have hcont : Continuous (fun p : ℝ × ℝ =>
        norm3 (sub3 v ![w₀, p.1, p.2]) * unitMaxwellian ![w₀, p.1, p.2]) := by
      have h1 : Continuous (fun p : ℝ × ℝ => norm3 (sub3 v ![w₀, p.1, p.2])) :=
        (op_continuous_norm3_sub v).comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))
      have h2 : Continuous (fun p : ℝ × ℝ => unitMaxwellian ![w₀, p.1, p.2]) := by
        simp_rw [unitMaxwellian_eq_prod]
        exact (continuous_const.mul (op_continuous_unitMaxwellian1D.comp continuous_fst)).mul
          (op_continuous_unitMaxwellian1D.comp continuous_snd)
      exact h1.mul h2
    exact hcont.aestronglyMeasurable.integral_prod_right'
  refine hdom.mono' haesm (Filter.Eventually.of_forall fun w₁ => ?_)
  have hnonneg : 0 ≤ ∫ w₂ : ℝ, norm3 (sub3 v ![w₀, w₁, w₂]) * unitMaxwellian ![w₀, w₁, w₂] :=
    integral_nonneg fun w₂ => mul_nonneg (op_norm3_nonneg _) (op_unitMaxwellian_nonneg _)
  rw [Real.norm_of_nonneg hnonneg]
  have hbound : ∫ w₂ : ℝ, norm3 (sub3 v ![w₀, w₁, w₂]) * unitMaxwellian ![w₀, w₁, w₂] ≤
      ∫ w₂ : ℝ, (((norm3 v + |w₀| + |w₁|) * unitMaxwellian1D w₀ * unitMaxwellian1D w₁) *
        unitMaxwellian1D w₂ +
        (unitMaxwellian1D w₀ * unitMaxwellian1D w₁) * (|w₂| * unitMaxwellian1D w₂)) := by
    refine integral_mono (op_integrable_slice2 v w₀ w₁)
      ((op_integrable_unitMaxwellian1D.const_mul _).add (op_integrable_abs_unitMaxwellian1D.const_mul _)) ?_
    intro w₂; dsimp only
    rw [unitMaxwellian_eq_prod]
    have hle : norm3 (sub3 v ![w₀, w₁, w₂]) ≤ norm3 v + |w₀| + |w₁| + |w₂| := by
      have h1 := op_norm3_sub_le v ![w₀, w₁, w₂]
      have h2 := op_norm3_le_abs_sum ![w₀, w₁, w₂]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h2
      linarith
    have hM01 : 0 ≤ unitMaxwellian1D w₀ * unitMaxwellian1D w₁ :=
      mul_nonneg (op_unitMaxwellian1D_nonneg w₀) (op_unitMaxwellian1D_nonneg w₁)
    have hM : 0 ≤ unitMaxwellian1D w₀ * unitMaxwellian1D w₁ * unitMaxwellian1D w₂ :=
      mul_nonneg hM01 (op_unitMaxwellian1D_nonneg w₂)
    have hmul := mul_le_mul_of_nonneg_right hle hM
    linarith
  rw [integral_add (op_integrable_unitMaxwellian1D.const_mul _)
        (op_integrable_abs_unitMaxwellian1D.const_mul _),
      integral_const_mul, integral_const_mul, integral_unitMaxwellian1D, mul_one] at hbound
  linarith

private lemma op_integrable_slice0 (v : Vec3) :
    Integrable (fun w₀ : ℝ =>
      ∫ w₁ : ℝ, ∫ w₂ : ℝ, norm3 (sub3 v ![w₀, w₁, w₂]) * unitMaxwellian ![w₀, w₁, w₂]) := by
  set I1 : ℝ := ∫ x, |x| * unitMaxwellian1D x
  have hdom : Integrable (fun w₀ : ℝ =>
      (norm3 v + 2 * I1) * unitMaxwellian1D w₀ + |w₀| * unitMaxwellian1D w₀) :=
    (op_integrable_unitMaxwellian1D.const_mul _).add op_integrable_abs_unitMaxwellian1D
  have haesm : AEStronglyMeasurable
      (fun w₀ : ℝ => ∫ w₁ : ℝ, ∫ w₂ : ℝ,
        norm3 (sub3 v ![w₀, w₁, w₂]) * unitMaxwellian ![w₀, w₁, w₂]) volume := by
    have hcont : Continuous (fun p : (ℝ × ℝ) × ℝ =>
        norm3 (sub3 v ![p.1.1, p.1.2, p.2]) * unitMaxwellian ![p.1.1, p.1.2, p.2]) := by
      have h1 : Continuous (fun p : (ℝ × ℝ) × ℝ => norm3 (sub3 v ![p.1.1, p.1.2, p.2])) :=
        (op_continuous_norm3_sub v).comp
          ((continuous_fst.comp continuous_fst).prodMk
            ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
      have h2 : Continuous (fun p : (ℝ × ℝ) × ℝ => unitMaxwellian ![p.1.1, p.1.2, p.2]) := by
        simp_rw [unitMaxwellian_eq_prod]
        exact ((op_continuous_unitMaxwellian1D.comp (continuous_fst.comp continuous_fst)).mul
          (op_continuous_unitMaxwellian1D.comp (continuous_snd.comp continuous_fst))).mul
          (op_continuous_unitMaxwellian1D.comp continuous_snd)
      exact h1.mul h2
    exact hcont.aestronglyMeasurable.integral_prod_right'.integral_prod_right'
  refine hdom.mono' haesm (Filter.Eventually.of_forall fun w₀ => ?_)
  have hnonneg : 0 ≤ ∫ w₁ : ℝ, ∫ w₂ : ℝ,
      norm3 (sub3 v ![w₀, w₁, w₂]) * unitMaxwellian ![w₀, w₁, w₂] :=
    integral_nonneg fun w₁ => integral_nonneg fun w₂ =>
      mul_nonneg (op_norm3_nonneg _) (op_unitMaxwellian_nonneg _)
  rw [Real.norm_of_nonneg hnonneg]
  have hbound : ∫ w₁ : ℝ, (∫ w₂ : ℝ,
      norm3 (sub3 v ![w₀, w₁, w₂]) * unitMaxwellian ![w₀, w₁, w₂]) ≤
      ∫ w₁ : ℝ, (((norm3 v + |w₀| + I1) * unitMaxwellian1D w₀) * unitMaxwellian1D w₁ +
        unitMaxwellian1D w₀ * (|w₁| * unitMaxwellian1D w₁)) := by
    refine integral_mono (op_integrable_slice1 v w₀)
      ((op_integrable_unitMaxwellian1D.const_mul _).add (op_integrable_abs_unitMaxwellian1D.const_mul _)) ?_
    intro w₁; dsimp only
    have h1 : ∫ w₂ : ℝ, norm3 (sub3 v ![w₀, w₁, w₂]) * unitMaxwellian ![w₀, w₁, w₂] ≤
        ∫ w₂ : ℝ, (((norm3 v + |w₀| + |w₁|) * unitMaxwellian1D w₀ * unitMaxwellian1D w₁) *
          unitMaxwellian1D w₂ +
          (unitMaxwellian1D w₀ * unitMaxwellian1D w₁) * (|w₂| * unitMaxwellian1D w₂)) := by
      refine integral_mono (op_integrable_slice2 v w₀ w₁)
        ((op_integrable_unitMaxwellian1D.const_mul _).add (op_integrable_abs_unitMaxwellian1D.const_mul _)) ?_
      intro w₂; dsimp only
      rw [unitMaxwellian_eq_prod]
      have hle : norm3 (sub3 v ![w₀, w₁, w₂]) ≤ norm3 v + |w₀| + |w₁| + |w₂| := by
        have ha := op_norm3_sub_le v ![w₀, w₁, w₂]
        have hb := op_norm3_le_abs_sum ![w₀, w₁, w₂]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hb
        linarith
      have hM01 : 0 ≤ unitMaxwellian1D w₀ * unitMaxwellian1D w₁ :=
        mul_nonneg (op_unitMaxwellian1D_nonneg w₀) (op_unitMaxwellian1D_nonneg w₁)
      have hM : 0 ≤ unitMaxwellian1D w₀ * unitMaxwellian1D w₁ * unitMaxwellian1D w₂ :=
        mul_nonneg hM01 (op_unitMaxwellian1D_nonneg w₂)
      have hmul := mul_le_mul_of_nonneg_right hle hM
      linarith
    rw [integral_add (op_integrable_unitMaxwellian1D.const_mul _)
          (op_integrable_abs_unitMaxwellian1D.const_mul _),
        integral_const_mul, integral_const_mul, integral_unitMaxwellian1D, mul_one] at h1
    linarith
  rw [integral_add (op_integrable_unitMaxwellian1D.const_mul _)
        (op_integrable_abs_unitMaxwellian1D.const_mul _),
      integral_const_mul, integral_const_mul, integral_unitMaxwellian1D, mul_one] at hbound
  linarith

private lemma op_gaussianExpect3D_sub_eq_add (v : Vec3) :
    gaussianExpect3D (fun w => norm3 (add3 v w)) =
      gaussianExpect3D (fun w => norm3 (sub3 v w)) := by
  unfold gaussianExpect3D
  have hM : ∀ a b c : ℝ, unitMaxwellian ![-a, -b, -c] = unitMaxwellian ![a, b, c] := by
    intro a b c
    unfold unitMaxwellian normSq3 dot3
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    congr 3; ring
  have hsub : ∀ a b c : ℝ, add3 v ![-a, -b, -c] = sub3 v ![a, b, c] := by
    intro a b c
    ext i; fin_cases i <;> simp [add3, sub3, sub_eq_add_neg]
  calc ∫ v₀ : ℝ, ∫ v₁ : ℝ, ∫ v₂ : ℝ, norm3 (add3 v ![v₀, v₁, v₂]) * unitMaxwellian ![v₀, v₁, v₂]
      = ∫ v₀ : ℝ, ∫ v₁ : ℝ, ∫ v₂ : ℝ,
          norm3 (add3 v ![-v₀, v₁, v₂]) * unitMaxwellian ![-v₀, v₁, v₂] := by
        rw [← integral_neg_eq_self]
    _ = ∫ v₀ : ℝ, ∫ v₁ : ℝ, ∫ v₂ : ℝ,
          norm3 (add3 v ![-v₀, -v₁, v₂]) * unitMaxwellian ![-v₀, -v₁, v₂] := by
        congr 1; ext v₀; rw [← integral_neg_eq_self]
    _ = ∫ v₀ : ℝ, ∫ v₁ : ℝ, ∫ v₂ : ℝ,
          norm3 (add3 v ![-v₀, -v₁, -v₂]) * unitMaxwellian ![-v₀, -v₁, -v₂] := by
        congr 1; ext v₀; congr 1; ext v₁; rw [← integral_neg_eq_self]
    _ = ∫ v₀ : ℝ, ∫ v₁ : ℝ, ∫ v₂ : ℝ,
          norm3 (sub3 v ![v₀, v₁, v₂]) * unitMaxwellian ![v₀, v₁, v₂] := by
        simp_rw [hsub, hM]

private lemma op_gaussianExpect3D_norm3_pos : 0 < gaussianExpect3D norm3 := by
  unfold gaussianExpect3D
  have hlow1 : ∀ w₀ w₁ : ℝ,
      (if (1 : ℝ) ≤ w₀ ∧ w₀ ≤ 2 ∧ 1 ≤ w₁ ∧ w₁ ≤ 2 then
        unitMaxwellian1D w₀ * unitMaxwellian1D w₁ * ∫ w₂ in Icc (1 : ℝ) 2, unitMaxwellian1D w₂
       else 0) ≤
      ∫ w₂ : ℝ, norm3 ![w₀, w₁, w₂] * unitMaxwellian ![w₀, w₁, w₂] := by
    intro w₀ w₁
    split_ifs with h
    · calc unitMaxwellian1D w₀ * unitMaxwellian1D w₁ * ∫ w₂ in Icc (1 : ℝ) 2, unitMaxwellian1D w₂
          = ∫ w₂ in Icc (1 : ℝ) 2, unitMaxwellian ![w₀, w₁, w₂] := by
            simp_rw [unitMaxwellian_eq_prod, integral_const_mul]
        _ ≤ ∫ w₂ in Icc (1 : ℝ) 2, norm3 ![w₀, w₁, w₂] * unitMaxwellian ![w₀, w₁, w₂] := by
            refine setIntegral_mono_on ?_ ?_ measurableSet_Icc ?_
            · simp_rw [unitMaxwellian_eq_prod]
              exact (op_integrable_unitMaxwellian1D.const_mul _).integrableOn
            · have h0 : ∀ w₂, norm3 ![w₀, w₁, w₂] = norm3 (sub3 0 ![w₀, w₁, w₂]) := by
                intro w₂; unfold norm3 normSq3 dot3 sub3
                simp only [Fin.sum_univ_three, Pi.zero_apply, zero_sub, Matrix.cons_val_zero,
                  Matrix.cons_val_one, Matrix.cons_val]; congr 1; ring
              simpa [h0] using (op_integrable_slice2 0 w₀ w₁).integrableOn
            · intro w₂ hw₂
              have hge1 : 1 ≤ norm3 ![w₀, w₁, w₂] := by
                unfold norm3 normSq3 dot3
                calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
                  _ ≤ Real.sqrt _ := by
                    apply Real.sqrt_le_sqrt
                    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
                      Matrix.cons_val]
                    nlinarith [h.1, h.2.2.1, hw₂.1]
              nlinarith [op_unitMaxwellian_nonneg ![w₀, w₁, w₂]]
        _ ≤ ∫ w₂ : ℝ, norm3 ![w₀, w₁, w₂] * unitMaxwellian ![w₀, w₁, w₂] := by
            refine setIntegral_le_integral ?_ (Filter.Eventually.of_forall fun w₂ =>
              mul_nonneg (op_norm3_nonneg _) (op_unitMaxwellian_nonneg _))
            have h0 : ∀ w₂, norm3 ![w₀, w₁, w₂] = norm3 (sub3 0 ![w₀, w₁, w₂]) := by
              intro w₂; unfold norm3 normSq3 dot3 sub3
              simp only [Fin.sum_univ_three, Pi.zero_apply, zero_sub, Matrix.cons_val_zero,
                Matrix.cons_val_one, Matrix.cons_val]; congr 1; ring
            simpa [h0] using op_integrable_slice2 0 w₀ w₁
    · exact integral_nonneg fun w₂ => mul_nonneg (op_norm3_nonneg _) (op_unitMaxwellian_nonneg _)
  have hI_pos : 0 < ∫ x in Icc (1 : ℝ) 2, unitMaxwellian1D x := by
    have hlow : ∀ x ∈ Icc (1 : ℝ) 2, unitMaxwellian1D 2 ≤ unitMaxwellian1D x := by
      intro x hx; unfold unitMaxwellian1D
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr; nlinarith [hx.1, hx.2]
    have hpos2 : 0 < unitMaxwellian1D 2 := by unfold unitMaxwellian1D; positivity
    have hle : ∫ _ in Icc (1 : ℝ) 2, unitMaxwellian1D 2 ≤
        ∫ x in Icc (1 : ℝ) 2, unitMaxwellian1D x :=
      setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
        op_integrable_unitMaxwellian1D.integrableOn measurableSet_Icc hlow
    have hval : ∫ _ in Icc (1 : ℝ) 2, unitMaxwellian1D 2 = unitMaxwellian1D 2 := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc]; norm_num
    linarith
  set J : ℝ := ∫ x in Icc (1 : ℝ) 2, unitMaxwellian1D x
  have h1 : ∀ w₀ : ℝ,
      (if (1 : ℝ) ≤ w₀ ∧ w₀ ≤ 2 then unitMaxwellian1D w₀ * J * J else 0) ≤
      ∫ w₁ : ℝ, ∫ w₂ : ℝ, norm3 ![w₀, w₁, w₂] * unitMaxwellian ![w₀, w₁, w₂] := by
    intro w₀
    split_ifs with h0
    · have hint : Integrable (fun w₁ : ℝ =>
          ∫ w₂ : ℝ, norm3 ![w₀, w₁, w₂] * unitMaxwellian ![w₀, w₁, w₂]) := by
        have heq : ∀ w₁ w₂, norm3 ![w₀, w₁, w₂] = norm3 (sub3 0 ![w₀, w₁, w₂]) := by
          intro w₁ w₂; unfold norm3 normSq3 dot3 sub3
          simp only [Fin.sum_univ_three, Pi.zero_apply, zero_sub, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val]; congr 1; ring
        simpa [heq] using op_integrable_slice1 0 w₀
      calc unitMaxwellian1D w₀ * J * J
          = ∫ w₁ in Icc (1 : ℝ) 2, unitMaxwellian1D w₀ * unitMaxwellian1D w₁ * J := by
            have : (fun w₁ => unitMaxwellian1D w₀ * unitMaxwellian1D w₁ * J) =
                fun w₁ => (unitMaxwellian1D w₀ * J) * unitMaxwellian1D w₁ := by ext w₁; ring
            rw [this, integral_const_mul]
        _ ≤ ∫ w₁ in Icc (1 : ℝ) 2,
              ∫ w₂ : ℝ, norm3 ![w₀, w₁, w₂] * unitMaxwellian ![w₀, w₁, w₂] := by
            refine setIntegral_mono_on ?_ hint.integrableOn measurableSet_Icc ?_
            · have : (fun w₁ => unitMaxwellian1D w₀ * unitMaxwellian1D w₁ * J) =
                  fun w₁ => (unitMaxwellian1D w₀ * J) * unitMaxwellian1D w₁ := by ext w₁; ring
              rw [this]; exact (op_integrable_unitMaxwellian1D.const_mul _).integrableOn
            · intro w₁ hw₁
              have hle := hlow1 w₀ w₁
              simp only [h0.1, h0.2, hw₁.1, hw₁.2, and_self, ↓reduceIte] at hle
              exact hle
        _ ≤ ∫ w₁ : ℝ, ∫ w₂ : ℝ, norm3 ![w₀, w₁, w₂] * unitMaxwellian ![w₀, w₁, w₂] :=
            setIntegral_le_integral hint (Filter.Eventually.of_forall fun w₁ =>
              integral_nonneg fun w₂ => mul_nonneg (op_norm3_nonneg _) (op_unitMaxwellian_nonneg _))
    · exact integral_nonneg fun w₁ => integral_nonneg fun w₂ =>
        mul_nonneg (op_norm3_nonneg _) (op_unitMaxwellian_nonneg _)
  have hint0 : Integrable (fun w₀ : ℝ =>
      ∫ w₁ : ℝ, ∫ w₂ : ℝ, norm3 ![w₀, w₁, w₂] * unitMaxwellian ![w₀, w₁, w₂]) := by
    have heq : ∀ w₀ w₁ w₂, norm3 ![w₀, w₁, w₂] = norm3 (sub3 0 ![w₀, w₁, w₂]) := by
      intro w₀ w₁ w₂; unfold norm3 normSq3 dot3 sub3
      simp only [Fin.sum_univ_three, Pi.zero_apply, zero_sub, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]; congr 1; ring
    simpa [heq] using op_integrable_slice0 0
  have hfinal : J ^ 3 ≤ ∫ w₀ : ℝ, ∫ w₁ : ℝ, ∫ w₂ : ℝ,
      norm3 ![w₀, w₁, w₂] * unitMaxwellian ![w₀, w₁, w₂] := by
    calc J ^ 3 = ∫ w₀ in Icc (1 : ℝ) 2, unitMaxwellian1D w₀ * J * J := by
          have : (fun w₀ => unitMaxwellian1D w₀ * J * J) =
              fun w₀ => (J * J) * unitMaxwellian1D w₀ := by ext w₀; ring
          rw [this, integral_const_mul]; ring
      _ ≤ ∫ w₀ in Icc (1 : ℝ) 2,
            ∫ w₁ : ℝ, ∫ w₂ : ℝ, norm3 ![w₀, w₁, w₂] * unitMaxwellian ![w₀, w₁, w₂] := by
          refine setIntegral_mono_on ?_ hint0.integrableOn measurableSet_Icc ?_
          · have : (fun w₀ => unitMaxwellian1D w₀ * J * J) =
                fun w₀ => (J * J) * unitMaxwellian1D w₀ := by ext w₀; ring
            rw [this]; exact (op_integrable_unitMaxwellian1D.const_mul _).integrableOn
          · intro w₀ hw₀
            have hle := h1 w₀
            simp only [hw₀.1, hw₀.2, and_self, ↓reduceIte] at hle
            exact hle
      _ ≤ ∫ w₀ : ℝ, ∫ w₁ : ℝ, ∫ w₂ : ℝ,
            norm3 ![w₀, w₁, w₂] * unitMaxwellian ![w₀, w₁, w₂] :=
          setIntegral_le_integral hint0 (Filter.Eventually.of_forall fun w₀ =>
            integral_nonneg fun w₁ => integral_nonneg fun w₂ =>
              mul_nonneg (op_norm3_nonneg _) (op_unitMaxwellian_nonneg _))
  exact lt_of_lt_of_le (pow_pos hI_pos 3) hfinal

theorem collision_freq_comparable_proof :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ v : Vec3, c₁ * weightM v ≤ collisionFreq v ∧ collisionFreq v ≤ c₂ * weightM v := by
  set μ₁ : ℝ := gaussianExpect3D norm3
  have hμ₁_pos : 0 < μ₁ := op_gaussianExpect3D_norm3_pos
  have hnorm0_eq : ∀ w : Vec3, norm3 w = norm3 (sub3 0 w) := by
    intro w; unfold norm3 normSq3 dot3 sub3
    simp only [Fin.sum_univ_three, Pi.zero_apply, zero_sub]; congr 1; ring
  have hadd_eq : ∀ v w : Vec3, norm3 (add3 v w) = norm3 (sub3 (smul3 (-1) v) w) := by
    intro v w; unfold norm3 normSq3 dot3 add3 sub3 smul3
    simp only [Fin.sum_univ_three]; congr 1; ring
  refine ⟨Real.pi * (min 1 μ₁ / 2), Real.pi * (1 + μ₁),
    by positivity, by positivity, fun v => ⟨?_, ?_⟩⟩
  · have hstep : norm3 v + μ₁ ≤ 2 * gaussianExpect3D (fun w => norm3 (sub3 v w)) := by
      have hsum : gaussianExpect3D (fun w => norm3 v + norm3 w) ≤
          gaussianExpect3D (fun w => norm3 (sub3 v w) + norm3 (add3 v w)) := by
        unfold gaussianExpect3D
        have hintL2 : ∀ w₀ w₁, Integrable (fun w₂ =>
            (norm3 v + norm3 ![w₀, w₁, w₂]) * unitMaxwellian ![w₀, w₁, w₂]) := fun w₀ w₁ => by
          have : (fun w₂ => (norm3 v + norm3 ![w₀, w₁, w₂]) * unitMaxwellian ![w₀, w₁, w₂]) =
              fun w₂ => (norm3 v * unitMaxwellian1D w₀ * unitMaxwellian1D w₁) * unitMaxwellian1D w₂ +
                norm3 (sub3 0 ![w₀, w₁, w₂]) * unitMaxwellian ![w₀, w₁, w₂] := by
            ext w₂; rw [← hnorm0_eq, unitMaxwellian_eq_prod]; ring
          rw [this]
          exact (op_integrable_unitMaxwellian1D.const_mul _).add (op_integrable_slice2 0 w₀ w₁)
        have hintR2 : ∀ w₀ w₁, Integrable (fun w₂ =>
            (norm3 (sub3 v ![w₀, w₁, w₂]) + norm3 (add3 v ![w₀, w₁, w₂])) *
              unitMaxwellian ![w₀, w₁, w₂]) := fun w₀ w₁ => by
          have : (fun w₂ => (norm3 (sub3 v ![w₀, w₁, w₂]) + norm3 (add3 v ![w₀, w₁, w₂])) *
              unitMaxwellian ![w₀, w₁, w₂]) =
              fun w₂ => norm3 (sub3 v ![w₀, w₁, w₂]) * unitMaxwellian ![w₀, w₁, w₂] +
                norm3 (sub3 (smul3 (-1) v) ![w₀, w₁, w₂]) * unitMaxwellian ![w₀, w₁, w₂] := by
            ext w₂; rw [← hadd_eq]; ring
          rw [this]
          exact (op_integrable_slice2 v w₀ w₁).add (op_integrable_slice2 (smul3 (-1) v) w₀ w₁)
        have hintL1 : ∀ w₀, Integrable (fun w₁ => ∫ w₂,
            (norm3 v + norm3 ![w₀, w₁, w₂]) * unitMaxwellian ![w₀, w₁, w₂]) := fun w₀ => by
          have : (fun w₁ => ∫ w₂, (norm3 v + norm3 ![w₀, w₁, w₂]) * unitMaxwellian ![w₀, w₁, w₂]) =
              fun w₁ => (norm3 v * unitMaxwellian1D w₀) * unitMaxwellian1D w₁ +
                ∫ w₂, norm3 (sub3 0 ![w₀, w₁, w₂]) * unitMaxwellian ![w₀, w₁, w₂] := by
            ext w₁
            have h2 : (fun w₂ => (norm3 v + norm3 ![w₀, w₁, w₂]) * unitMaxwellian ![w₀, w₁, w₂]) =
                fun w₂ => (norm3 v * unitMaxwellian1D w₀ * unitMaxwellian1D w₁) * unitMaxwellian1D w₂ +
                  norm3 (sub3 0 ![w₀, w₁, w₂]) * unitMaxwellian ![w₀, w₁, w₂] := by
              ext w₂; rw [← hnorm0_eq, unitMaxwellian_eq_prod]; ring
            rw [h2, integral_add (op_integrable_unitMaxwellian1D.const_mul _) (op_integrable_slice2 0 w₀ w₁),
              integral_const_mul, integral_unitMaxwellian1D, mul_one]
          rw [this]
          exact (op_integrable_unitMaxwellian1D.const_mul _).add (op_integrable_slice1 0 w₀)
        have hintR1 : ∀ w₀, Integrable (fun w₁ => ∫ w₂,
            (norm3 (sub3 v ![w₀, w₁, w₂]) + norm3 (add3 v ![w₀, w₁, w₂])) *
              unitMaxwellian ![w₀, w₁, w₂]) := fun w₀ => by
          have : (fun w₁ => ∫ w₂, (norm3 (sub3 v ![w₀, w₁, w₂]) + norm3 (add3 v ![w₀, w₁, w₂])) *
              unitMaxwellian ![w₀, w₁, w₂]) =
              fun w₁ => (∫ w₂, norm3 (sub3 v ![w₀, w₁, w₂]) * unitMaxwellian ![w₀, w₁, w₂]) +
                ∫ w₂, norm3 (sub3 (smul3 (-1) v) ![w₀, w₁, w₂]) * unitMaxwellian ![w₀, w₁, w₂] := by
            ext w₁
            have h2 : (fun w₂ => (norm3 (sub3 v ![w₀, w₁, w₂]) + norm3 (add3 v ![w₀, w₁, w₂])) *
                unitMaxwellian ![w₀, w₁, w₂]) =
                fun w₂ => norm3 (sub3 v ![w₀, w₁, w₂]) * unitMaxwellian ![w₀, w₁, w₂] +
                  norm3 (sub3 (smul3 (-1) v) ![w₀, w₁, w₂]) * unitMaxwellian ![w₀, w₁, w₂] := by
              ext w₂; rw [← hadd_eq]; ring
            rw [h2, integral_add (op_integrable_slice2 v w₀ w₁) (op_integrable_slice2 (smul3 (-1) v) w₀ w₁)]
          rw [this]
          exact (op_integrable_slice1 v w₀).add (op_integrable_slice1 (smul3 (-1) v) w₀)
        have hintL0 : Integrable (fun w₀ => ∫ w₁, ∫ w₂,
            (norm3 v + norm3 ![w₀, w₁, w₂]) * unitMaxwellian ![w₀, w₁, w₂]) := by
          have : (fun w₀ => ∫ w₁, ∫ w₂, (norm3 v + norm3 ![w₀, w₁, w₂]) * unitMaxwellian ![w₀, w₁, w₂]) =
              fun w₀ => norm3 v * unitMaxwellian1D w₀ +
                ∫ w₁, ∫ w₂, norm3 (sub3 0 ![w₀, w₁, w₂]) * unitMaxwellian ![w₀, w₁, w₂] := by
            ext w₀
            have h1 : (fun w₁ => ∫ w₂, (norm3 v + norm3 ![w₀, w₁, w₂]) * unitMaxwellian ![w₀, w₁, w₂]) =
                fun w₁ => (norm3 v * unitMaxwellian1D w₀) * unitMaxwellian1D w₁ +
                  ∫ w₂, norm3 (sub3 0 ![w₀, w₁, w₂]) * unitMaxwellian ![w₀, w₁, w₂] := by
              ext w₁
              have h2 : (fun w₂ => (norm3 v + norm3 ![w₀, w₁, w₂]) * unitMaxwellian ![w₀, w₁, w₂]) =
                  fun w₂ => (norm3 v * unitMaxwellian1D w₀ * unitMaxwellian1D w₁) * unitMaxwellian1D w₂ +
                    norm3 (sub3 0 ![w₀, w₁, w₂]) * unitMaxwellian ![w₀, w₁, w₂] := by
                ext w₂; rw [← hnorm0_eq, unitMaxwellian_eq_prod]; ring
              rw [h2, integral_add (op_integrable_unitMaxwellian1D.const_mul _) (op_integrable_slice2 0 w₀ w₁),
                integral_const_mul, integral_unitMaxwellian1D, mul_one]
            rw [h1, integral_add (op_integrable_unitMaxwellian1D.const_mul _) (op_integrable_slice1 0 w₀),
              integral_const_mul, integral_unitMaxwellian1D, mul_one]
          rw [this]
          exact (op_integrable_unitMaxwellian1D.const_mul _).add (op_integrable_slice0 0)
        have hintR0 : Integrable (fun w₀ => ∫ w₁, ∫ w₂,
            (norm3 (sub3 v ![w₀, w₁, w₂]) + norm3 (add3 v ![w₀, w₁, w₂])) *
              unitMaxwellian ![w₀, w₁, w₂]) := by
          have : (fun w₀ => ∫ w₁, ∫ w₂,
              (norm3 (sub3 v ![w₀, w₁, w₂]) + norm3 (add3 v ![w₀, w₁, w₂])) *
                unitMaxwellian ![w₀, w₁, w₂]) =
              fun w₀ => (∫ w₁, ∫ w₂, norm3 (sub3 v ![w₀, w₁, w₂]) * unitMaxwellian ![w₀, w₁, w₂]) +
                ∫ w₁, ∫ w₂, norm3 (sub3 (smul3 (-1) v) ![w₀, w₁, w₂]) *
                  unitMaxwellian ![w₀, w₁, w₂] := by
            ext w₀
            have h1 : (fun w₁ => ∫ w₂, (norm3 (sub3 v ![w₀, w₁, w₂]) + norm3 (add3 v ![w₀, w₁, w₂])) *
                unitMaxwellian ![w₀, w₁, w₂]) =
                fun w₁ => (∫ w₂, norm3 (sub3 v ![w₀, w₁, w₂]) * unitMaxwellian ![w₀, w₁, w₂]) +
                  ∫ w₂, norm3 (sub3 (smul3 (-1) v) ![w₀, w₁, w₂]) * unitMaxwellian ![w₀, w₁, w₂] := by
              ext w₁
              have h2 : (fun w₂ => (norm3 (sub3 v ![w₀, w₁, w₂]) + norm3 (add3 v ![w₀, w₁, w₂])) *
                  unitMaxwellian ![w₀, w₁, w₂]) =
                  fun w₂ => norm3 (sub3 v ![w₀, w₁, w₂]) * unitMaxwellian ![w₀, w₁, w₂] +
                    norm3 (sub3 (smul3 (-1) v) ![w₀, w₁, w₂]) * unitMaxwellian ![w₀, w₁, w₂] := by
                ext w₂; rw [← hadd_eq]; ring
              rw [h2, integral_add (op_integrable_slice2 v w₀ w₁) (op_integrable_slice2 (smul3 (-1) v) w₀ w₁)]
            rw [h1, integral_add (op_integrable_slice1 v w₀) (op_integrable_slice1 (smul3 (-1) v) w₀)]
          rw [this]
          exact (op_integrable_slice0 v).add (op_integrable_slice0 (smul3 (-1) v))
        refine integral_mono hintL0 hintR0 fun w₀ =>
          integral_mono (hintL1 w₀) (hintR1 w₀) fun w₁ =>
            integral_mono (hintL2 w₀ w₁) (hintR2 w₀ w₁) fun w₂ =>
              mul_le_mul_of_nonneg_right (op_symm_norm3_lower v ![w₀, w₁, w₂]) (op_unitMaxwellian_nonneg _)
      have hLHS : gaussianExpect3D (fun w => norm3 v + norm3 w) = norm3 v + μ₁ := by
        unfold gaussianExpect3D μ₁
        have hstep1 : ∀ w₀, ∫ w₁, ∫ w₂, (norm3 v + norm3 ![w₀, w₁, w₂]) * unitMaxwellian ![w₀, w₁, w₂] =
            norm3 v * unitMaxwellian1D w₀ +
              ∫ w₁, ∫ w₂, norm3 (sub3 0 ![w₀, w₁, w₂]) * unitMaxwellian ![w₀, w₁, w₂] := by
          intro w₀
          have h1 : (fun w₁ => ∫ w₂, (norm3 v + norm3 ![w₀, w₁, w₂]) * unitMaxwellian ![w₀, w₁, w₂]) =
              fun w₁ => (norm3 v * unitMaxwellian1D w₀) * unitMaxwellian1D w₁ +
                ∫ w₂, norm3 (sub3 0 ![w₀, w₁, w₂]) * unitMaxwellian ![w₀, w₁, w₂] := by
            ext w₁
            have h2 : (fun w₂ => (norm3 v + norm3 ![w₀, w₁, w₂]) * unitMaxwellian ![w₀, w₁, w₂]) =
                fun w₂ => (norm3 v * unitMaxwellian1D w₀ * unitMaxwellian1D w₁) * unitMaxwellian1D w₂ +
                  norm3 (sub3 0 ![w₀, w₁, w₂]) * unitMaxwellian ![w₀, w₁, w₂] := by
              ext w₂; rw [← hnorm0_eq, unitMaxwellian_eq_prod]; ring
            rw [h2, integral_add (op_integrable_unitMaxwellian1D.const_mul _) (op_integrable_slice2 0 w₀ w₁),
              integral_const_mul, integral_unitMaxwellian1D, mul_one]
          rw [h1, integral_add (op_integrable_unitMaxwellian1D.const_mul _) (op_integrable_slice1 0 w₀),
            integral_const_mul, integral_unitMaxwellian1D, mul_one]
        simp_rw [hstep1]
        rw [integral_add (op_integrable_unitMaxwellian1D.const_mul _) (op_integrable_slice0 0),
          integral_const_mul, integral_unitMaxwellian1D, mul_one]
        congr 1; unfold gaussianExpect3D; simp_rw [← hnorm0_eq]
      have hRHS : gaussianExpect3D (fun w => norm3 (sub3 v w) + norm3 (add3 v w)) =
          2 * gaussianExpect3D (fun w => norm3 (sub3 v w)) := by
        have hsplit : gaussianExpect3D (fun w => norm3 (sub3 v w) + norm3 (add3 v w)) =
            gaussianExpect3D (fun w => norm3 (sub3 v w)) +
              gaussianExpect3D (fun w => norm3 (add3 v w)) := by
          unfold gaussianExpect3D
          have hstep1 : ∀ w₀, ∫ w₁, ∫ w₂,
              (norm3 (sub3 v ![w₀, w₁, w₂]) + norm3 (add3 v ![w₀, w₁, w₂])) *
                unitMaxwellian ![w₀, w₁, w₂] =
              (∫ w₁, ∫ w₂, norm3 (sub3 v ![w₀, w₁, w₂]) * unitMaxwellian ![w₀, w₁, w₂]) +
                ∫ w₁, ∫ w₂, norm3 (sub3 (smul3 (-1) v) ![w₀, w₁, w₂]) *
                  unitMaxwellian ![w₀, w₁, w₂] := by
            intro w₀
            have h1 : (fun w₁ => ∫ w₂, (norm3 (sub3 v ![w₀, w₁, w₂]) + norm3 (add3 v ![w₀, w₁, w₂])) *
                unitMaxwellian ![w₀, w₁, w₂]) =
                fun w₁ => (∫ w₂, norm3 (sub3 v ![w₀, w₁, w₂]) * unitMaxwellian ![w₀, w₁, w₂]) +
                  ∫ w₂, norm3 (sub3 (smul3 (-1) v) ![w₀, w₁, w₂]) * unitMaxwellian ![w₀, w₁, w₂] := by
              ext w₁
              have h2 : (fun w₂ => (norm3 (sub3 v ![w₀, w₁, w₂]) + norm3 (add3 v ![w₀, w₁, w₂])) *
                  unitMaxwellian ![w₀, w₁, w₂]) =
                  fun w₂ => norm3 (sub3 v ![w₀, w₁, w₂]) * unitMaxwellian ![w₀, w₁, w₂] +
                    norm3 (sub3 (smul3 (-1) v) ![w₀, w₁, w₂]) * unitMaxwellian ![w₀, w₁, w₂] := by
                ext w₂; rw [← hadd_eq]; ring
              rw [h2, integral_add (op_integrable_slice2 v w₀ w₁) (op_integrable_slice2 (smul3 (-1) v) w₀ w₁)]
            rw [h1, integral_add (op_integrable_slice1 v w₀) (op_integrable_slice1 (smul3 (-1) v) w₀)]
          simp_rw [hstep1]
          rw [integral_add (op_integrable_slice0 v) (op_integrable_slice0 (smul3 (-1) v))]
          congr 1; simp_rw [← hadd_eq]
        rw [hsplit, op_gaussianExpect3D_sub_eq_add v]; ring
      linarith
    have hm : min 1 μ₁ * weightM v ≤ norm3 v + μ₁ := by
      have h1 := op_weightM_le_one_add_norm3 v
      have hmin1 : min 1 μ₁ ≤ 1 := min_le_left _ _
      have hmin2 : min 1 μ₁ ≤ μ₁ := min_le_right _ _
      have hmin_pos : 0 ≤ min 1 μ₁ := le_min zero_le_one hμ₁_pos.le
      nlinarith [op_norm3_nonneg v]
    unfold collisionFreq
    nlinarith [Real.pi_pos]
  · have hstep : gaussianExpect3D (fun w => norm3 (sub3 v w)) ≤ norm3 v + μ₁ := by
      have hsum : gaussianExpect3D (fun w => norm3 (sub3 v w)) ≤
          gaussianExpect3D (fun w => norm3 v + norm3 w) := by
        unfold gaussianExpect3D
        have hintR2 : ∀ w₀ w₁, Integrable (fun w₂ =>
            (norm3 v + norm3 ![w₀, w₁, w₂]) * unitMaxwellian ![w₀, w₁, w₂]) := fun w₀ w₁ => by
          have : (fun w₂ => (norm3 v + norm3 ![w₀, w₁, w₂]) * unitMaxwellian ![w₀, w₁, w₂]) =
              fun w₂ => (norm3 v * unitMaxwellian1D w₀ * unitMaxwellian1D w₁) * unitMaxwellian1D w₂ +
                norm3 (sub3 0 ![w₀, w₁, w₂]) * unitMaxwellian ![w₀, w₁, w₂] := by
            ext w₂; rw [← hnorm0_eq, unitMaxwellian_eq_prod]; ring
          rw [this]
          exact (op_integrable_unitMaxwellian1D.const_mul _).add (op_integrable_slice2 0 w₀ w₁)
        have hintR1 : ∀ w₀, Integrable (fun w₁ => ∫ w₂,
            (norm3 v + norm3 ![w₀, w₁, w₂]) * unitMaxwellian ![w₀, w₁, w₂]) := fun w₀ => by
          have : (fun w₁ => ∫ w₂, (norm3 v + norm3 ![w₀, w₁, w₂]) * unitMaxwellian ![w₀, w₁, w₂]) =
              fun w₁ => (norm3 v * unitMaxwellian1D w₀) * unitMaxwellian1D w₁ +
                ∫ w₂, norm3 (sub3 0 ![w₀, w₁, w₂]) * unitMaxwellian ![w₀, w₁, w₂] := by
            ext w₁
            have h2 : (fun w₂ => (norm3 v + norm3 ![w₀, w₁, w₂]) * unitMaxwellian ![w₀, w₁, w₂]) =
                fun w₂ => (norm3 v * unitMaxwellian1D w₀ * unitMaxwellian1D w₁) * unitMaxwellian1D w₂ +
                  norm3 (sub3 0 ![w₀, w₁, w₂]) * unitMaxwellian ![w₀, w₁, w₂] := by
              ext w₂; rw [← hnorm0_eq, unitMaxwellian_eq_prod]; ring
            rw [h2, integral_add (op_integrable_unitMaxwellian1D.const_mul _) (op_integrable_slice2 0 w₀ w₁),
              integral_const_mul, integral_unitMaxwellian1D, mul_one]
          rw [this]
          exact (op_integrable_unitMaxwellian1D.const_mul _).add (op_integrable_slice1 0 w₀)
        have hintR0 : Integrable (fun w₀ => ∫ w₁, ∫ w₂,
            (norm3 v + norm3 ![w₀, w₁, w₂]) * unitMaxwellian ![w₀, w₁, w₂]) := by
          have : (fun w₀ => ∫ w₁, ∫ w₂, (norm3 v + norm3 ![w₀, w₁, w₂]) * unitMaxwellian ![w₀, w₁, w₂]) =
              fun w₀ => norm3 v * unitMaxwellian1D w₀ +
                ∫ w₁, ∫ w₂, norm3 (sub3 0 ![w₀, w₁, w₂]) * unitMaxwellian ![w₀, w₁, w₂] := by
            ext w₀
            have h1 : (fun w₁ => ∫ w₂, (norm3 v + norm3 ![w₀, w₁, w₂]) * unitMaxwellian ![w₀, w₁, w₂]) =
                fun w₁ => (norm3 v * unitMaxwellian1D w₀) * unitMaxwellian1D w₁ +
                  ∫ w₂, norm3 (sub3 0 ![w₀, w₁, w₂]) * unitMaxwellian ![w₀, w₁, w₂] := by
              ext w₁
              have h2 : (fun w₂ => (norm3 v + norm3 ![w₀, w₁, w₂]) * unitMaxwellian ![w₀, w₁, w₂]) =
                  fun w₂ => (norm3 v * unitMaxwellian1D w₀ * unitMaxwellian1D w₁) * unitMaxwellian1D w₂ +
                    norm3 (sub3 0 ![w₀, w₁, w₂]) * unitMaxwellian ![w₀, w₁, w₂] := by
                ext w₂; rw [← hnorm0_eq, unitMaxwellian_eq_prod]; ring
              rw [h2, integral_add (op_integrable_unitMaxwellian1D.const_mul _) (op_integrable_slice2 0 w₀ w₁),
                integral_const_mul, integral_unitMaxwellian1D, mul_one]
            rw [h1, integral_add (op_integrable_unitMaxwellian1D.const_mul _) (op_integrable_slice1 0 w₀),
              integral_const_mul, integral_unitMaxwellian1D, mul_one]
          rw [this]
          exact (op_integrable_unitMaxwellian1D.const_mul _).add (op_integrable_slice0 0)
        refine integral_mono (op_integrable_slice0 v) hintR0 fun w₀ =>
          integral_mono (op_integrable_slice1 v w₀) (hintR1 w₀) fun w₁ =>
            integral_mono (op_integrable_slice2 v w₀ w₁) (hintR2 w₀ w₁) fun w₂ =>
              mul_le_mul_of_nonneg_right (op_norm3_sub_le v ![w₀, w₁, w₂]) (op_unitMaxwellian_nonneg _)
      have hRHS : gaussianExpect3D (fun w => norm3 v + norm3 w) = norm3 v + μ₁ := by
        unfold gaussianExpect3D μ₁
        have hstep1 : ∀ w₀, ∫ w₁, ∫ w₂, (norm3 v + norm3 ![w₀, w₁, w₂]) * unitMaxwellian ![w₀, w₁, w₂] =
            norm3 v * unitMaxwellian1D w₀ +
              ∫ w₁, ∫ w₂, norm3 (sub3 0 ![w₀, w₁, w₂]) * unitMaxwellian ![w₀, w₁, w₂] := by
          intro w₀
          have h1 : (fun w₁ => ∫ w₂, (norm3 v + norm3 ![w₀, w₁, w₂]) * unitMaxwellian ![w₀, w₁, w₂]) =
              fun w₁ => (norm3 v * unitMaxwellian1D w₀) * unitMaxwellian1D w₁ +
                ∫ w₂, norm3 (sub3 0 ![w₀, w₁, w₂]) * unitMaxwellian ![w₀, w₁, w₂] := by
            ext w₁
            have h2 : (fun w₂ => (norm3 v + norm3 ![w₀, w₁, w₂]) * unitMaxwellian ![w₀, w₁, w₂]) =
                fun w₂ => (norm3 v * unitMaxwellian1D w₀ * unitMaxwellian1D w₁) * unitMaxwellian1D w₂ +
                  norm3 (sub3 0 ![w₀, w₁, w₂]) * unitMaxwellian ![w₀, w₁, w₂] := by
              ext w₂; rw [← hnorm0_eq, unitMaxwellian_eq_prod]; ring
            rw [h2, integral_add (op_integrable_unitMaxwellian1D.const_mul _) (op_integrable_slice2 0 w₀ w₁),
              integral_const_mul, integral_unitMaxwellian1D, mul_one]
          rw [h1, integral_add (op_integrable_unitMaxwellian1D.const_mul _) (op_integrable_slice1 0 w₀),
            integral_const_mul, integral_unitMaxwellian1D, mul_one]
        simp_rw [hstep1]
        rw [integral_add (op_integrable_unitMaxwellian1D.const_mul _) (op_integrable_slice0 0),
          integral_const_mul, integral_unitMaxwellian1D, mul_one]
        congr 1; unfold gaussianExpect3D; simp_rw [← hnorm0_eq]
      linarith
    have hm1 := op_weightM_ge_one v
    have hm2 := op_norm3_le_weightM v
    have h1 : norm3 v + μ₁ ≤ (1 + μ₁) * weightM v := by nlinarith [hm1, hm2, hμ₁_pos]
    unfold collisionFreq
    nlinarith [Real.pi_pos, hstep, h1]

/-! ### The collision form with the factor one quarter (Lemma 3.1) -/

private def collisionVelocityEquiv (ω : Vec3) (hω : normSq3 ω = 1) :
    (Vec3 × Vec3) ≃ₗ[ℝ] (Vec3 × Vec3) where
  toFun p := (postCollisionV p.1 p.2 ω, postCollisionVStar p.1 p.2 ω)
  invFun p := (postCollisionV p.1 p.2 ω, postCollisionVStar p.1 p.2 ω)
  map_add' p q := by
    ext i <;> simp [postCollisionV, postCollisionVStar, dot3, sub3, Fin.sum_univ_three] <;> ring
  map_smul' c p := by
    ext i <;> simp [postCollisionV, postCollisionVStar, dot3, sub3, Fin.sum_univ_three] <;> ring
  left_inv p := by
    have hinv := (elastic_collision_invariants_proof p.1 p.2 ω hω).2.2
    exact Prod.ext hinv.1 hinv.2.1
  right_inv p := by
    have hinv := (elastic_collision_invariants_proof p.1 p.2 ω hω).2.2
    exact Prod.ext hinv.1 hinv.2.1

private lemma linearEquiv_invol_measurePreserving
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    (T : E ≃ₗ[ℝ] E) (hT : ∀ x, T (T x) = x) :
    MeasurePreserving T.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv volume volume := by
  have hsymm : T.symm = T := LinearEquiv.ext fun x => by
    apply T.injective; rw [T.apply_symm_apply, hT]
  have hcomp : T.toLinearMap.comp T.toLinearMap = LinearMap.id := by
    ext x; exact hT x
  have hdet2 : (LinearMap.det T.toLinearMap) ^ 2 = 1 := by
    rw [sq, ← LinearMap.det_comp, hcomp, LinearMap.det_id]
  have habs : |LinearMap.det T.toLinearMap| = 1 := by
    rcases sq_eq_one_iff.mp hdet2 with h | h <;> simp [h]
  refine ⟨T.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply T.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.measurable hs]
  change volume (T ⁻¹' s) = volume s
  rw [Measure.addHaar_preimage_linearEquiv, hsymm, habs, ENNReal.ofReal_one, one_mul]

private lemma volume_prod_isAddHaarMeasure :
    Measure.IsAddHaarMeasure (volume : Measure (Vec3 × Vec3)) := by
  have hinv : Measure.IsAddLeftInvariant (volume : Measure (Vec3 × Vec3)) := by
    change Measure.IsAddLeftInvariant ((volume : Measure Vec3).prod (volume : Measure Vec3))
    infer_instance
  exact ⟨⟩

private lemma swapVelocityEquiv_measurePreserving :
    MeasurePreserving
      (LinearEquiv.prodComm ℝ Vec3 Vec3).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
      volume volume := by
  have := volume_prod_isAddHaarMeasure
  exact linearEquiv_invol_measurePreserving (LinearEquiv.prodComm ℝ Vec3 Vec3) (fun _ => rfl)

private lemma collisionVelocityEquiv_measurePreserving (ω : Vec3) (hω : normSq3 ω = 1) :
    MeasurePreserving
      (collisionVelocityEquiv ω hω).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
      volume volume := by
  have := volume_prod_isAddHaarMeasure
  exact linearEquiv_invol_measurePreserving (collisionVelocityEquiv ω hω)
    (collisionVelocityEquiv ω hω).left_inv

private lemma antipodalEquiv_measurePreserving (μ_S : Measure Vec3)
    (hAnti : MeasurePreserving (smul3 (-1)) μ_S μ_S) :
    MeasurePreserving (MeasurableEquiv.neg Vec3) μ_S μ_S := by
  have heq : (⇑(MeasurableEquiv.neg Vec3) : Vec3 → Vec3) = smul3 (-1) := by
    ext ω i; simp [smul3]
  rwa [heq]

theorem collision_quarter_form_identity_proof
    (μ_S : Measure Vec3)
    (hAnti : MeasurePreserving (smul3 (-1)) μ_S μ_S)
    (hUnit : ∀ᵐ ω ∂μ_S, normSq3 ω = 1)
    (h k : Vec3 → ℝ)
    (hInt1 : Integrable (fun q : (Vec3 × Vec3) × Vec3 =>
      collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 * unitMaxwellian q.1.2 *
        h q.1.1 * pairDiff k q.1.1 q.1.2 q.2) (volume.prod μ_S))
    (hInt2 : Integrable (fun q : (Vec3 × Vec3) × Vec3 =>
      collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 * unitMaxwellian q.1.2 *
        h q.1.2 * pairDiff k q.1.1 q.1.2 q.2) (volume.prod μ_S))
    (hInt3 : Integrable (fun q : (Vec3 × Vec3) × Vec3 =>
      collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 * unitMaxwellian q.1.2 *
        h (postCollisionV q.1.1 q.1.2 q.2) * pairDiff k q.1.1 q.1.2 q.2) (volume.prod μ_S))
    (hInt4 : Integrable (fun q : (Vec3 × Vec3) × Vec3 =>
      collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 * unitMaxwellian q.1.2 *
        h (postCollisionVStar q.1.1 q.1.2 q.2) * pairDiff k q.1.1 q.1.2 q.2) (volume.prod μ_S)) :
    (∫ q : (Vec3 × Vec3) × Vec3,
      collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 * unitMaxwellian q.1.2 *
        h q.1.1 * (-(pairDiff k q.1.1 q.1.2 q.2)) ∂(volume.prod μ_S)) =
    (1 / 4 : ℝ) * ∫ q : (Vec3 × Vec3) × Vec3,
      collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 * unitMaxwellian q.1.2 *
        pairDiff h q.1.1 q.1.2 q.2 * pairDiff k q.1.1 q.1.2 q.2 ∂(volume.prod μ_S) ∧
    0 ≤ (1 / 4 : ℝ) * ∫ q : (Vec3 × Vec3) × Vec3,
      collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 * unitMaxwellian q.1.2 *
        pairDiff h q.1.1 q.1.2 q.2 * pairDiff h q.1.1 q.1.2 q.2 ∂(volume.prod μ_S) := by
  have hNonneg : 0 ≤ (1 / 4 : ℝ) * ∫ q : (Vec3 × Vec3) × Vec3,
      collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 * unitMaxwellian q.1.2 *
        pairDiff h q.1.1 q.1.2 q.2 * pairDiff h q.1.1 q.1.2 q.2 ∂(volume.prod μ_S) := by
    refine mul_nonneg (by norm_num) (integral_nonneg fun q => ?_)
    have hB : 0 ≤ collisionKernelB q.1.1 q.1.2 q.2 := le_max_left 0 _
    have hM1 : 0 ≤ unitMaxwellian q.1.1 := op_unitMaxwellian_nonneg _
    have hM2 : 0 ≤ unitMaxwellian q.1.2 := op_unitMaxwellian_nonneg _
    have hsq : 0 ≤ pairDiff h q.1.1 q.1.2 q.2 * pairDiff h q.1.1 q.1.2 q.2 := mul_self_nonneg _
    have hBM : 0 ≤ collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 * unitMaxwellian q.1.2 := by
      positivity
    rw [mul_assoc]
    exact mul_nonneg hBM hsq
  refine ⟨?_, hNonneg⟩
  by_cases hSF : SFinite μ_S
  · have : SFinite μ_S := hSF
    -- Useful pointwise collision identities
    have hB_swap : ∀ v w ω, collisionKernelB w v (smul3 (-1) ω) = collisionKernelB v w ω := by
      intro v w ω; unfold collisionKernelB dot3 sub3 smul3
      congr 1; simp only [Fin.sum_univ_three]; ring
    have hB_coll : ∀ v w ω, normSq3 ω = 1 →
        collisionKernelB (postCollisionV v w ω) (postCollisionVStar v w ω) (smul3 (-1) ω) =
          collisionKernelB v w ω := by
      intro v w ω hω
      have hω' : ω 0 * ω 0 + ω 1 * ω 1 + ω 2 * ω 2 = 1 := by
        simpa [normSq3, dot3, Fin.sum_univ_three] using hω
      unfold collisionKernelB postCollisionV postCollisionVStar dot3 sub3 smul3
      congr 1; simp only [Fin.sum_univ_three]
      linear_combination 2 * ((v 0 - w 0) * ω 0 + (v 1 - w 1) * ω 1 + (v 2 - w 2) * ω 2) * hω'
    have hM_coll : ∀ v w ω, normSq3 ω = 1 →
        unitMaxwellian (postCollisionV v w ω) * unitMaxwellian (postCollisionVStar v w ω) =
          unitMaxwellian v * unitMaxwellian w := by
      intro v w ω hω
      have hen := (elastic_collision_invariants_proof v w ω hω).2.1
      unfold unitMaxwellian
      have : Real.exp (-(normSq3 (postCollisionV v w ω)) / 2) *
          Real.exp (-(normSq3 (postCollisionVStar v w ω)) / 2) =
          Real.exp (-(normSq3 v) / 2) * Real.exp (-(normSq3 w) / 2) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1; linarith
      calc (2 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (-(normSq3 (postCollisionV v w ω)) / 2) *
            ((2 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (-(normSq3 (postCollisionVStar v w ω)) / 2))
          = ((2 * Real.pi) ^ (-(3 : ℝ) / 2) * (2 * Real.pi) ^ (-(3 : ℝ) / 2)) *
            (Real.exp (-(normSq3 (postCollisionV v w ω)) / 2) *
              Real.exp (-(normSq3 (postCollisionVStar v w ω)) / 2)) := by ring
        _ = ((2 * Real.pi) ^ (-(3 : ℝ) / 2) * (2 * Real.pi) ^ (-(3 : ℝ) / 2)) *
            (Real.exp (-(normSq3 v) / 2) * Real.exp (-(normSq3 w) / 2)) := by rw [this]
        _ = _ := by ring
    have hpost_neg : ∀ v w ω,
        postCollisionV v w (smul3 (-1) ω) = postCollisionV v w ω ∧
        postCollisionVStar v w (smul3 (-1) ω) = postCollisionVStar v w ω := by
      intro v w ω; constructor <;>
        (ext i; simp only [postCollisionV, postCollisionVStar, dot3, sub3, smul3, Fin.sum_univ_three]; ring)
    have hpost_swap : ∀ v w ω,
        postCollisionV w v (smul3 (-1) ω) = postCollisionVStar v w ω ∧
        postCollisionVStar w v (smul3 (-1) ω) = postCollisionV v w ω := by
      intro v w ω; constructor <;>
        (ext i; simp only [postCollisionV, postCollisionVStar, dot3, sub3, smul3, Fin.sum_univ_three]; ring)
    have hpair_swap : ∀ v w ω, pairDiff k w v (smul3 (-1) ω) = pairDiff k v w ω := by
      intro v w ω; unfold pairDiff
      rw [(hpost_swap v w ω).1, (hpost_swap v w ω).2]; ring
    have hpair_coll : ∀ v w ω, normSq3 ω = 1 →
        pairDiff k (postCollisionV v w ω) (postCollisionVStar v w ω) (smul3 (-1) ω) =
          -(pairDiff k v w ω) := by
      intro v w ω hω
      have hinv := (elastic_collision_invariants_proof v w ω hω).2.2
      unfold pairDiff
      rw [(hpost_neg _ _ ω).1, (hpost_neg _ _ ω).2, hinv.1, hinv.2.1]; ring
    have hAntiEq := antipodalEquiv_measurePreserving μ_S hAnti
    -- Integral 2 = Integral 1 via particle exchange × antipodal
    have hI2 : ∫ q : (Vec3 × Vec3) × Vec3,
        collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 * unitMaxwellian q.1.2 *
          h q.1.2 * pairDiff k q.1.1 q.1.2 q.2 ∂(volume.prod μ_S) =
        ∫ q : (Vec3 × Vec3) × Vec3,
          collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 * unitMaxwellian q.1.2 *
            h q.1.1 * pairDiff k q.1.1 q.1.2 q.2 ∂(volume.prod μ_S) := by
      rw [integral_prod_symm _ hInt2, integral_prod_symm _ hInt1]
      rw [← hAntiEq.integral_comp' (g := fun ω => ∫ p : Vec3 × Vec3,
        collisionKernelB p.1 p.2 ω * unitMaxwellian p.1 * unitMaxwellian p.2 *
          h p.1 * pairDiff k p.1 p.2 ω)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      dsimp only
      have hneg : (MeasurableEquiv.neg Vec3) ω = smul3 (-1) ω := by ext i; simp [smul3]
      rw [hneg, ← swapVelocityEquiv_measurePreserving.integral_comp' (g := fun p : Vec3 × Vec3 =>
        collisionKernelB p.1 p.2 (smul3 (-1) ω) * unitMaxwellian p.1 * unitMaxwellian p.2 *
          h p.1 * pairDiff k p.1 p.2 (smul3 (-1) ω))]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      simp only [Homeomorph.toMeasurableEquiv_coe, ContinuousLinearEquiv.coe_toHomeomorph]
      change collisionKernelB p.1 p.2 ω * unitMaxwellian p.1 * unitMaxwellian p.2 *
          h p.2 * pairDiff k p.1 p.2 ω =
        collisionKernelB p.2 p.1 (smul3 (-1) ω) * unitMaxwellian p.2 * unitMaxwellian p.1 *
          h p.2 * pairDiff k p.2 p.1 (smul3 (-1) ω)
      rw [hB_swap, hpair_swap]; ring
    -- Integral 3 = -Integral 1 via collision swap × antipodal
    have hI3 : ∫ q : (Vec3 × Vec3) × Vec3,
        collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 * unitMaxwellian q.1.2 *
          h (postCollisionV q.1.1 q.1.2 q.2) * pairDiff k q.1.1 q.1.2 q.2 ∂(volume.prod μ_S) =
        -(∫ q : (Vec3 × Vec3) × Vec3,
          collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 * unitMaxwellian q.1.2 *
            h q.1.1 * pairDiff k q.1.1 q.1.2 q.2 ∂(volume.prod μ_S)) := by
      rw [integral_prod_symm _ hInt3, integral_prod_symm _ hInt1]
      rw [← hAntiEq.integral_comp' (g := fun ω => ∫ p : Vec3 × Vec3,
        collisionKernelB p.1 p.2 ω * unitMaxwellian p.1 * unitMaxwellian p.2 *
          h p.1 * pairDiff k p.1 p.2 ω), ← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [hUnit] with ω hω
      have hneg : (MeasurableEquiv.neg Vec3) ω = smul3 (-1) ω := by ext i; simp [smul3]
      rw [hneg, ← (collisionVelocityEquiv_measurePreserving ω hω).integral_comp'
        (g := fun p : Vec3 × Vec3 =>
          collisionKernelB p.1 p.2 (smul3 (-1) ω) * unitMaxwellian p.1 * unitMaxwellian p.2 *
            h p.1 * pairDiff k p.1 p.2 (smul3 (-1) ω)), ← integral_neg]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      simp only [Homeomorph.toMeasurableEquiv_coe, ContinuousLinearEquiv.coe_toHomeomorph]
      change collisionKernelB p.1 p.2 ω * unitMaxwellian p.1 * unitMaxwellian p.2 *
          h (postCollisionV p.1 p.2 ω) * pairDiff k p.1 p.2 ω =
        -(collisionKernelB (postCollisionV p.1 p.2 ω) (postCollisionVStar p.1 p.2 ω) (smul3 (-1) ω) *
          unitMaxwellian (postCollisionV p.1 p.2 ω) * unitMaxwellian (postCollisionVStar p.1 p.2 ω) *
          h (postCollisionV p.1 p.2 ω) *
          pairDiff k (postCollisionV p.1 p.2 ω) (postCollisionVStar p.1 p.2 ω) (smul3 (-1) ω))
      have hM := hM_coll p.1 p.2 ω hω
      rw [hB_coll p.1 p.2 ω hω, hpair_coll p.1 p.2 ω hω]
      calc collisionKernelB p.1 p.2 ω * unitMaxwellian p.1 * unitMaxwellian p.2 *
            h (postCollisionV p.1 p.2 ω) * pairDiff k p.1 p.2 ω
          = collisionKernelB p.1 p.2 ω * (unitMaxwellian p.1 * unitMaxwellian p.2) *
            h (postCollisionV p.1 p.2 ω) * pairDiff k p.1 p.2 ω := by ring
        _ = collisionKernelB p.1 p.2 ω *
            (unitMaxwellian (postCollisionV p.1 p.2 ω) * unitMaxwellian (postCollisionVStar p.1 p.2 ω)) *
            h (postCollisionV p.1 p.2 ω) * pairDiff k p.1 p.2 ω := by rw [← hM]
        _ = _ := by ring
    -- Integral 4 = -Integral 2 = -Integral 1 via collision swap × antipodal
    have hI4 : ∫ q : (Vec3 × Vec3) × Vec3,
        collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 * unitMaxwellian q.1.2 *
          h (postCollisionVStar q.1.1 q.1.2 q.2) * pairDiff k q.1.1 q.1.2 q.2 ∂(volume.prod μ_S) =
        -(∫ q : (Vec3 × Vec3) × Vec3,
          collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 * unitMaxwellian q.1.2 *
            h q.1.1 * pairDiff k q.1.1 q.1.2 q.2 ∂(volume.prod μ_S)) := by
      rw [← hI2, integral_prod_symm _ hInt4, integral_prod_symm _ hInt2]
      rw [← hAntiEq.integral_comp' (g := fun ω => ∫ p : Vec3 × Vec3,
        collisionKernelB p.1 p.2 ω * unitMaxwellian p.1 * unitMaxwellian p.2 *
          h p.2 * pairDiff k p.1 p.2 ω), ← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [hUnit] with ω hω
      have hneg : (MeasurableEquiv.neg Vec3) ω = smul3 (-1) ω := by ext i; simp [smul3]
      rw [hneg, ← (collisionVelocityEquiv_measurePreserving ω hω).integral_comp'
        (g := fun p : Vec3 × Vec3 =>
          collisionKernelB p.1 p.2 (smul3 (-1) ω) * unitMaxwellian p.1 * unitMaxwellian p.2 *
            h p.2 * pairDiff k p.1 p.2 (smul3 (-1) ω)), ← integral_neg]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      simp only [Homeomorph.toMeasurableEquiv_coe, ContinuousLinearEquiv.coe_toHomeomorph]
      change collisionKernelB p.1 p.2 ω * unitMaxwellian p.1 * unitMaxwellian p.2 *
          h (postCollisionVStar p.1 p.2 ω) * pairDiff k p.1 p.2 ω =
        -(collisionKernelB (postCollisionV p.1 p.2 ω) (postCollisionVStar p.1 p.2 ω) (smul3 (-1) ω) *
          unitMaxwellian (postCollisionV p.1 p.2 ω) * unitMaxwellian (postCollisionVStar p.1 p.2 ω) *
          h (postCollisionVStar p.1 p.2 ω) *
          pairDiff k (postCollisionV p.1 p.2 ω) (postCollisionVStar p.1 p.2 ω) (smul3 (-1) ω))
      have hM := hM_coll p.1 p.2 ω hω
      rw [hB_coll p.1 p.2 ω hω, hpair_coll p.1 p.2 ω hω]
      calc collisionKernelB p.1 p.2 ω * unitMaxwellian p.1 * unitMaxwellian p.2 *
            h (postCollisionVStar p.1 p.2 ω) * pairDiff k p.1 p.2 ω
          = collisionKernelB p.1 p.2 ω * (unitMaxwellian p.1 * unitMaxwellian p.2) *
            h (postCollisionVStar p.1 p.2 ω) * pairDiff k p.1 p.2 ω := by ring
        _ = collisionKernelB p.1 p.2 ω *
            (unitMaxwellian (postCollisionV p.1 p.2 ω) * unitMaxwellian (postCollisionVStar p.1 p.2 ω)) *
            h (postCollisionVStar p.1 p.2 ω) * pairDiff k p.1 p.2 ω := by rw [← hM]
        _ = _ := by ring
    have hLHS : (∫ q : (Vec3 × Vec3) × Vec3,
        collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 * unitMaxwellian q.1.2 *
          h q.1.1 * (-(pairDiff k q.1.1 q.1.2 q.2)) ∂(volume.prod μ_S)) =
        -(∫ q : (Vec3 × Vec3) × Vec3,
          collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 * unitMaxwellian q.1.2 *
            h q.1.1 * pairDiff k q.1.1 q.1.2 q.2 ∂(volume.prod μ_S)) := by
      rw [← integral_neg]; congr 1; ext q; ring
    have hRHS_eq : (fun q : (Vec3 × Vec3) × Vec3 =>
        collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 * unitMaxwellian q.1.2 *
          pairDiff h q.1.1 q.1.2 q.2 * pairDiff k q.1.1 q.1.2 q.2) =
        fun q =>
          ((collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 * unitMaxwellian q.1.2 *
            h (postCollisionV q.1.1 q.1.2 q.2) * pairDiff k q.1.1 q.1.2 q.2 +
           collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 * unitMaxwellian q.1.2 *
            h (postCollisionVStar q.1.1 q.1.2 q.2) * pairDiff k q.1.1 q.1.2 q.2) -
           collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 * unitMaxwellian q.1.2 *
            h q.1.1 * pairDiff k q.1.1 q.1.2 q.2) -
          collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 * unitMaxwellian q.1.2 *
            h q.1.2 * pairDiff k q.1.1 q.1.2 q.2 := by
      ext q; unfold pairDiff; ring
    have hint34 : Integrable (fun q : (Vec3 × Vec3) × Vec3 =>
        collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 * unitMaxwellian q.1.2 *
          h (postCollisionV q.1.1 q.1.2 q.2) * pairDiff k q.1.1 q.1.2 q.2 +
        collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 * unitMaxwellian q.1.2 *
          h (postCollisionVStar q.1.1 q.1.2 q.2) * pairDiff k q.1.1 q.1.2 q.2) (volume.prod μ_S) :=
      hInt3.add hInt4
    have hint341 : Integrable (fun q : (Vec3 × Vec3) × Vec3 =>
        (collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 * unitMaxwellian q.1.2 *
          h (postCollisionV q.1.1 q.1.2 q.2) * pairDiff k q.1.1 q.1.2 q.2 +
         collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 * unitMaxwellian q.1.2 *
          h (postCollisionVStar q.1.1 q.1.2 q.2) * pairDiff k q.1.1 q.1.2 q.2) -
         collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 * unitMaxwellian q.1.2 *
          h q.1.1 * pairDiff k q.1.1 q.1.2 q.2) (volume.prod μ_S) :=
      hint34.sub hInt1
    rw [hLHS, hRHS_eq, integral_sub hint341 hInt2, integral_sub hint34 hInt1,
      integral_add hInt3 hInt4, hI2, hI3, hI4]
    ring
  · have hzero : (volume : Measure (Vec3 × Vec3)).prod μ_S = 0 := by
      rw [Measure.prod]; simp [hSF]
    simp [hzero]

/-! ### The exponent of the Carleman kernel (3.3), and the weight -/

theorem carleman_kernel_exponent_bound_proof
    (b : ℝ) (hb0 : 0 < b) :
    (b < 2 →
      ∃ a_b : ℝ, 0 < a_b ∧ ∀ x r : ℝ,
        a_b * (r ^ 2 + x ^ 2) ≤ (b * x ^ 2 + (2 - b) * (x - r) ^ 2) / 4) ∧
    (b ≤ 1 → ∀ v : Vec3, unitMaxwellian v ≤ (unitMaxwellian v) ^ b) := by
  refine ⟨fun hb2 => ?_, fun hb1 v => ?_⟩
  · refine ⟨min b (2 - b) / 12, by have : 0 < min b (2 - b) := lt_min hb0 (by linarith); linarith,
      fun x r => ?_⟩
    have hr_sq : r ^ 2 ≤ 2 * x ^ 2 + 2 * (x - r) ^ 2 := by
      nlinarith [sq_nonneg (2 * x - r)]
    have hm1 : min b (2 - b) ≤ b := min_le_left _ _
    have hm2 : min b (2 - b) ≤ 2 - b := min_le_right _ _
    have hm0 : 0 ≤ min b (2 - b) := le_min hb0.le (by linarith)
    have h1 : min b (2 - b) * (x ^ 2 + (x - r) ^ 2) ≤ b * x ^ 2 + (2 - b) * (x - r) ^ 2 := by
      nlinarith [sq_nonneg x, sq_nonneg (x - r)]
    have h2 : min b (2 - b) * (r ^ 2 + x ^ 2) ≤
        3 * (min b (2 - b) * (x ^ 2 + (x - r) ^ 2)) := by
      nlinarith [hr_sq, hm0, sq_nonneg (x - r)]
    linarith
  · have hM_pos : 0 < unitMaxwellian v := by unfold unitMaxwellian; positivity
    have hM_le1 : unitMaxwellian v ≤ 1 := by
      unfold unitMaxwellian
      have hpi : 1 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
      have h1 : (2 * Real.pi) ^ (-(3 : ℝ) / 2) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hpi (by norm_num)
      have h2 : Real.exp (-(normSq3 v) / 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith [op_normSq3_nonneg v])
      nlinarith [Real.exp_pos (-(normSq3 v) / 2)]
    calc unitMaxwellian v = (unitMaxwellian v) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (unitMaxwellian v) ^ b := Real.rpow_le_rpow_of_exponent_ge hM_pos hM_le1 hb1

/-! ### Invariance under `O(3)`: the tensors (3.2), and `ν > 0`, `D > 0` -/

private lemma tracelessStress_01_orth_invariants :
    IsOrthToInvariants (fun v => tracelessStress v 0 1) := by
  intro α d b
  have hfun : (fun v : Vec3 => tracelessStress v 0 1 * collisionInvariant α b d v) =
      fun v => α * (v 0 * v 1) +
        (∑ i : Fin 3, b i * (v 0 * v 1 * v i)) +
        d * (v 0 * v 1 * energyMode v) := by
    ext v
    simp only [tracelessStress, kroneckerDelta, collisionInvariant, dot3, Fin.sum_univ_three]
    norm_num; ring
  rw [hfun]
  have hi1 : IterInt3D (fun v : Vec3 => α * (v 0 * v 1)) := iterInt3D_const_mul α (iterInt3D_v2 0 1)
  have hi2 : IterInt3D (fun v : Vec3 => ∑ i : Fin 3, b i * (v 0 * v 1 * v i)) :=
    iterInt3D_finset_sum Finset.univ _ fun i _ => iterInt3D_const_mul (b i) (iterInt3D_v3 0 1 i)
  have hi3 : IterInt3D (fun v : Vec3 => d * (v 0 * v 1 * energyMode v)) :=
    iterInt3D_const_mul d (iterInt3D_vv_energy 0 1)
  rw [gaussianExpect3D_add (iterInt3D_add hi1 hi2) hi3,
    gaussianExpect3D_add hi1 hi2,
    gaussianExpect3D_const_mul, gaussianExpect3D_vv 0 1,
    gaussianExpect3D_const_mul, gaussianExpect3D_vv_energy 0 1]
  have hodd : gaussianExpect3D (fun v : Vec3 => ∑ i : Fin 3, b i * (v 0 * v 1 * v i)) = 0 := by
    apply gaussianExpect3D_odd_eq_zero
    intro v; simp only [Fin.sum_univ_three]; ring
  rw [hodd]; simp [kroneckerDelta]

private lemma tracelessStress_01_sq_pos :
    0 < gaussianExpect3D (fun v => (tracelessStress v 0 1) ^ 2) := by
  have hfun : (fun v : Vec3 => (tracelessStress v 0 1) ^ 2) =
      fun v => v 0 * v 1 * v 0 * v 1 := by
    ext v; simp [tracelessStress, kroneckerDelta]; ring
  rw [hfun, gaussianExpect3D_vvvv 0 1 0 1]
  simp [kroneckerDelta]

private lemma heatFluxMode_0_orth_invariants :
    IsOrthToInvariants (fun v => heatFluxMode v 0) := by
  intro α d b
  have hfun : (fun v : Vec3 => heatFluxMode v 0 * collisionInvariant α b d v) =
      fun v => (α * (v 0 * energyMode v) + d * (v 0 * (energyMode v) ^ 2)) +
        ∑ i : Fin 3, b i * (v 0 * v i * energyMode v) := by
    ext v
    simp only [heatFluxMode, collisionInvariant, dot3, Fin.sum_univ_three]; ring
  rw [hfun]
  have hodd_int : IterInt3D (fun v : Vec3 => α * (v 0 * energyMode v) + d * (v 0 * (energyMode v) ^ 2)) := by
    have h1 : IterInt3D (fun v : Vec3 => v 0 * (energyMode v) ^ 2) := by
      have heq : (fun v : Vec3 => v 0 * (energyMode v) ^ 2) =
          fun v => (1 / 4 : ℝ) * (∑ i : Fin 3, ∑ j : Fin 3, v 0 * v i * v i * v j * v j) -
            (5 / 2 : ℝ) * (∑ i : Fin 3, v 0 * v i * v i) + (25 / 4 : ℝ) * v 0 := by
        ext v; simp only [energyMode, normSq3, dot3, Fin.sum_univ_three]; ring
      rw [heq]
      exact iterInt3D_add (iterInt3D_sub
        (iterInt3D_const_mul _ (iterInt3D_finset_sum Finset.univ _ fun i _ =>
          iterInt3D_finset_sum Finset.univ _ fun j _ => iterInt3D_v5 0 i i j j))
        (iterInt3D_const_mul _ (iterInt3D_finset_sum Finset.univ _ fun i _ => iterInt3D_v3 0 i i)))
        (iterInt3D_const_mul _ (iterInt3D_coord 0))
    exact iterInt3D_add (iterInt3D_const_mul α (iterInt3D_v_energy 0)) (iterInt3D_const_mul d h1)
  have heven_int : IterInt3D (fun v : Vec3 => ∑ i : Fin 3, b i * (v 0 * v i * energyMode v)) :=
    iterInt3D_finset_sum Finset.univ _ fun i _ => iterInt3D_const_mul (b i) (iterInt3D_vv_energy 0 i)
  rw [gaussianExpect3D_add hodd_int heven_int]
  have hodd : gaussianExpect3D (fun v : Vec3 => α * (v 0 * energyMode v) + d * (v 0 * (energyMode v) ^ 2)) = 0 := by
    apply gaussianExpect3D_odd_eq_zero
    intro v
    have hE : energyMode (fun i => -v i) = energyMode v := by
      simp only [energyMode, normSq3, dot3, Fin.sum_univ_three]; ring
    simp [hE]; ring
  have heven : gaussianExpect3D (fun v : Vec3 => ∑ i : Fin 3, b i * (v 0 * v i * energyMode v)) = 0 := by
    rw [gaussianExpect3D_finset_sum Finset.univ _ fun i _ =>
      iterInt3D_const_mul (b i) (iterInt3D_vv_energy 0 i)]
    simp_rw [gaussianExpect3D_const_mul, gaussianExpect3D_vv_energy]
    simp
  rw [hodd, heven, add_zero]

private lemma heatFluxMode_0_sq_pos :
    0 < gaussianExpect3D (fun v => (heatFluxMode v 0) ^ 2) := by
  have hfun : (fun v : Vec3 => (heatFluxMode v 0) ^ 2) =
      fun v => v 0 * v 0 * (energyMode v) ^ 2 := by
    ext v; unfold heatFluxMode; ring
  rw [hfun, gaussianExpect3D_vv_energy_sq 0 0]
  simp [thermalHeatCapacity, kroneckerDelta]

theorem isotropic_tensors_from_O3_proof
    (InvDomain : (Vec3 → ℝ) → Prop)
    (hStress : ∀ i j : Fin 3, InvDomain (fun v => tracelessStress v i j))
    (hHeat : ∀ i : Fin 3, InvDomain (fun v => heatFluxMode v i))
    (hDomAdd : ∀ f g : Vec3 → ℝ, InvDomain f → InvDomain g → InvDomain (fun v => f v + g v))
    (hDomSmul : ∀ c : ℝ, ∀ f : Vec3 → ℝ, InvDomain f → InvDomain (fun v => c * f v))
    (_hDomOrth : ∀ R : Fin 3 → Fin 3 → ℝ, IsOrthogonal3 R → ∀ f : Vec3 → ℝ,
      InvDomain f → InvDomain (fun v => f (applyMat3 R v)))
    (P : (Vec3 → ℝ) → (Vec3 → ℝ) → ℝ)
    (hSymm : ∀ f g : Vec3 → ℝ, InvDomain f → InvDomain g → P f g = P g f)
    (hAdd : ∀ f₁ f₂ g : Vec3 → ℝ, InvDomain f₁ → InvDomain f₂ → InvDomain g →
      P (fun v => f₁ v + f₂ v) g = P f₁ g + P f₂ g)
    (hSmul : ∀ c : ℝ, ∀ f g : Vec3 → ℝ, InvDomain f → InvDomain g →
      P (fun v => c * f v) g = c * P f g)
    (hOrth : ∀ R : Fin 3 → Fin 3 → ℝ, IsOrthogonal3 R → ∀ f g : Vec3 → ℝ,
      InvDomain f → InvDomain g →
      P (fun v => f (applyMat3 R v)) (fun v => g (applyMat3 R v)) = P f g)
    (hPos : ∀ f : Vec3 → ℝ, InvDomain f → IsOrthToInvariants f →
      0 < gaussianExpect3D (fun v => (f v) ^ 2) → 0 < P f f) :
    let ν := (1 / 10 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
      P (fun v => tracelessStress v i j) (fun v => tracelessStress v i j)
    let D := (1 / (3 * thermalHeatCapacity)) * ∑ i : Fin 3,
      P (fun v => heatFluxMode v i) (fun v => heatFluxMode v i)
    0 < ν ∧
    0 < D ∧
    (∀ i j k l : Fin 3,
      P (fun v => tracelessStress v i j) (fun v => tracelessStress v k l) =
        ν * isotropicRank4 i j k l) ∧
    (∀ i j : Fin 3,
      P (fun v => heatFluxMode v i) (fun v => heatFluxMode v j) =
        thermalHeatCapacity * D * kroneckerDelta i j) ∧
    (∀ i j k : Fin 3,
      P (fun v => tracelessStress v i j) (fun v => heatFluxMode v k) = 0) := by
  have hDomNeg : ∀ f, InvDomain f → InvDomain (fun v => -(f v)) := fun f hf => by
    have : (fun v => -(f v)) = fun v => (-1 : ℝ) * f v := by ext v; ring
    rw [this]; exact hDomSmul (-1) f hf
  have hDomSub : ∀ f g, InvDomain f → InvDomain g → InvDomain (fun v => f v - g v) := fun f g hf hg => by
    have : (fun v => f v - g v) = fun v => f v + -(g v) := by ext v; ring
    rw [this]; exact hDomAdd f _ hf (hDomNeg g hg)
  have hDomZero : InvDomain (fun _ => 0) := by
    have : (fun _ : Vec3 => (0 : ℝ)) = fun v => (0 : ℝ) * heatFluxMode v 0 := by ext v; ring
    rw [this]; exact hDomSmul 0 _ (hHeat 0)
  have hSmulR : ∀ c f g, InvDomain f → InvDomain g → P f (fun v => c * g v) = c * P f g :=
    fun c f g hf hg => by
      rw [hSymm f _ hf (hDomSmul c g hg), hSmul c g f hg hf, hSymm g f hg hf]
  have hAddR : ∀ f g₁ g₂, InvDomain f → InvDomain g₁ → InvDomain g₂ →
      P f (fun v => g₁ v + g₂ v) = P f g₁ + P f g₂ := fun f g₁ g₂ hf hg₁ hg₂ => by
    rw [hSymm f _ hf (hDomAdd g₁ g₂ hg₁ hg₂), hAdd g₁ g₂ f hg₁ hg₂ hf,
      hSymm g₁ f hg₁ hf, hSymm g₂ f hg₂ hf]
  have hNegL : ∀ f g, InvDomain f → InvDomain g → P (fun v => -(f v)) g = -(P f g) := fun f g hf hg => by
    have : (fun v => -(f v)) = fun v => (-1 : ℝ) * f v := by ext v; ring
    rw [this, hSmul (-1) f g hf hg]; ring
  have hNegR : ∀ f g, InvDomain f → InvDomain g → P f (fun v => -(g v)) = -(P f g) := fun f g hf hg => by
    have : (fun v => -(g v)) = fun v => (-1 : ℝ) * g v := by ext v; ring
    rw [this, hSmulR (-1) f g hf hg]; ring
  have hSubL : ∀ f₁ f₂ g, InvDomain f₁ → InvDomain f₂ → InvDomain g →
      P (fun v => f₁ v - f₂ v) g = P f₁ g - P f₂ g := fun f₁ f₂ g hf₁ hf₂ hg => by
    have : (fun v => f₁ v - f₂ v) = fun v => f₁ v + -(f₂ v) := by ext v; ring
    rw [this, hAdd f₁ _ g hf₁ (hDomNeg f₂ hf₂) hg, hNegL f₂ g hf₂ hg]; ring
  have hSubR : ∀ f g₁ g₂, InvDomain f → InvDomain g₁ → InvDomain g₂ →
      P f (fun v => g₁ v - g₂ v) = P f g₁ - P f g₂ := fun f g₁ g₂ hf hg₁ hg₂ => by
    have : (fun v => g₁ v - g₂ v) = fun v => g₁ v + -(g₂ v) := by ext v; ring
    rw [this, hAddR f g₁ _ hf hg₁ (hDomNeg g₂ hg₂), hNegR f g₂ hf hg₂]; ring
  have hP_zero_L : ∀ g, InvDomain g → P (fun _ => 0) g = 0 := fun g hg => by
    have h1 := hSmul 0 (fun _ => 0) g hDomZero hg
    simpa using h1
  -- Explicit O(3) matrices
  let negMat : Fin 3 → Fin 3 → ℝ := fun i j => if i = j then -1 else 0
  have hnegMat_apply : ∀ v i, applyMat3 negMat v i = -(v i) := fun v i => by
    fin_cases i <;> simp [applyMat3, negMat]
  have hnegMat_O3 : IsOrthogonal3 negMat := fun u v => by
    simp only [dot3, Fin.sum_univ_three, hnegMat_apply]; ring
  let flipMat (m : Fin 3) : Fin 3 → Fin 3 → ℝ :=
    fun i j => if i = j then (if i = m then -1 else 1) else 0
  have hflipMat_apply : ∀ m v i, applyMat3 (flipMat m) v i = if i = m then -(v i) else v i := by
    intro m v i; fin_cases m <;> fin_cases i <;> simp [applyMat3, flipMat]
  have hflipMat_O3 : ∀ m : Fin 3, IsOrthogonal3 (flipMat m) := fun m u v => by
    fin_cases m <;> simp [dot3, Fin.sum_univ_three, hflipMat_apply]
  let permMat (σ : Equiv.Perm (Fin 3)) : Fin 3 → Fin 3 → ℝ :=
    fun i j => if σ i = j then 1 else 0
  have hpermMat_apply : ∀ σ v i, applyMat3 (permMat σ) v i = v (σ i) := by
    intro σ v i
    simp only [applyMat3, permMat, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  have hpermMat_O3 : ∀ σ : Equiv.Perm (Fin 3), IsOrthogonal3 (permMat σ) := fun σ u v => by
    unfold dot3; simp_rw [hpermMat_apply]
    exact Equiv.sum_comp σ (fun i => u i * v i)
  let rot45Mat : Fin 3 → Fin 3 → ℝ :=
    ![![(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹, 0],
      ![(Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹, 0],
      ![0, 0, 1]]
  have hrot45_apply : ∀ v,
      applyMat3 rot45Mat v 0 = (v 0 + v 1) / Real.sqrt 2 ∧
      applyMat3 rot45Mat v 1 = (v 0 - v 1) / Real.sqrt 2 ∧
      applyMat3 rot45Mat v 2 = v 2 := by
    intro v
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [applyMat3, rot45Mat, Fin.sum_univ_three, div_eq_mul_inv] <;> ring
  have hrot45_O3 : IsOrthogonal3 rot45Mat := fun u v => by
    simp only [dot3, Fin.sum_univ_three, (hrot45_apply u).1, (hrot45_apply u).2.1,
      (hrot45_apply u).2.2, (hrot45_apply v).1, (hrot45_apply v).2.1, (hrot45_apply v).2.2]
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
    rw [hs2]; ring
  -- 1. Parity kills `⟨A_{ij}, L⁻¹ J_k⟩`
  have hCross : ∀ i j k : Fin 3,
      P (fun v => tracelessStress v i j) (fun v => heatFluxMode v k) = 0 := by
    intro i j k
    have h1 := hOrth negMat hnegMat_O3
      (fun v => tracelessStress v i j) (fun v => heatFluxMode v k) (hStress i j) (hHeat k)
    have hEven : (fun v => tracelessStress (applyMat3 negMat v) i j) =
        fun v => tracelessStress v i j := by
      ext v
      have hns : normSq3 (applyMat3 negMat v) = normSq3 v := hnegMat_O3 v v
      simp [tracelessStress, hns, hnegMat_apply]
    have hOdd : (fun v => heatFluxMode (applyMat3 negMat v) k) =
        fun v => -(heatFluxMode v k) := by
      ext v
      have hns : normSq3 (applyMat3 negMat v) = normSq3 v := hnegMat_O3 v v
      simp [heatFluxMode, energyMode, hns, hnegMat_apply]
    rw [hEven, hOdd, hNegR _ _ (hStress i j) (hHeat k)] at h1
    linarith
  -- 2. Isotropic J
  set α_J : ℝ := P (fun v => heatFluxMode v 0) (fun v => heatFluxMode v 0)
  have hPosJ0 : 0 < α_J := hPos _ (hHeat 0) heatFluxMode_0_orth_invariants heatFluxMode_0_sq_pos
  have hJ : ∀ i j : Fin 3,
      P (fun v => heatFluxMode v i) (fun v => heatFluxMode v j) = α_J * kroneckerDelta i j := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp only [kroneckerDelta, ↓reduceIte, mul_one]
      let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 i
      have h1 := hOrth (permMat σ) (hpermMat_O3 σ)
        (fun v => heatFluxMode v 0) (fun v => heatFluxMode v 0) (hHeat 0) (hHeat 0)
      have hcomp : (fun v => heatFluxMode (applyMat3 (permMat σ) v) 0) = fun v => heatFluxMode v i := by
        ext v
        have hns : normSq3 (applyMat3 (permMat σ) v) = normSq3 v := hpermMat_O3 σ v v
        simp [heatFluxMode, energyMode, hns, hpermMat_apply, σ]
      rw [hcomp] at h1; exact h1
    · simp only [kroneckerDelta, hij, ↓reduceIte, mul_zero]
      have h1 := hOrth (flipMat i) (hflipMat_O3 i)
        (fun v => heatFluxMode v i) (fun v => heatFluxMode v j) (hHeat i) (hHeat j)
      have hL : (fun v => heatFluxMode (applyMat3 (flipMat i) v) i) = fun v => -(heatFluxMode v i) := by
        ext v
        have hns : normSq3 (applyMat3 (flipMat i) v) = normSq3 v := hflipMat_O3 i v v
        simp [heatFluxMode, energyMode, hns, hflipMat_apply]
      have hR : (fun v => heatFluxMode (applyMat3 (flipMat i) v) j) = fun v => heatFluxMode v j := by
        ext v
        have hns : normSq3 (applyMat3 (flipMat i) v) = normSq3 v := hflipMat_O3 i v v
        simp [heatFluxMode, energyMode, hns, hflipMat_apply, Ne.symm hij]
      rw [hL, hR, hNegL _ _ (hHeat i) (hHeat j)] at h1
      linarith
  -- 3. Isotropic A
  set α_A : ℝ := P (fun v => tracelessStress v 0 1) (fun v => tracelessStress v 0 1)
  have hPosA01 : 0 < α_A :=
    hPos _ (hStress 0 1) tracelessStress_01_orth_invariants tracelessStress_01_sq_pos
  have hA_symm_arg : ∀ i j : Fin 3,
      (fun v => tracelessStress v i j) = fun v => tracelessStress v j i := by
    intro i j; ext v; simp only [tracelessStress, kroneckerDelta, eq_comm]; ring
  have hA_perm : ∀ σ : Equiv.Perm (Fin 3), ∀ i j k l : Fin 3,
      P (fun v => tracelessStress v (σ i) (σ j)) (fun v => tracelessStress v (σ k) (σ l)) =
        P (fun v => tracelessStress v i j) (fun v => tracelessStress v k l) := by
    intro σ i j k l
    have h1 := hOrth (permMat σ) (hpermMat_O3 σ)
      (fun v => tracelessStress v i j) (fun v => tracelessStress v k l) (hStress i j) (hStress k l)
    have hcomp : ∀ a b : Fin 3,
        (fun v => tracelessStress (applyMat3 (permMat σ) v) a b) =
          fun v => tracelessStress v (σ a) (σ b) := by
      intro a b; ext v
      have hns : normSq3 (applyMat3 (permMat σ) v) = normSq3 v := hpermMat_O3 σ v v
      simp [tracelessStress, hns, hpermMat_apply, kroneckerDelta, σ.injective.eq_iff]
    rw [hcomp, hcomp] at h1; exact h1
  have hA_flip_neg : ∀ m a b : Fin 3, ((a = m ∧ b ≠ m) ∨ (a ≠ m ∧ b = m)) →
      (fun v => tracelessStress (applyMat3 (flipMat m) v) a b) = fun v => -(tracelessStress v a b) := by
    intro m a b h; ext v
    have hns : normSq3 (applyMat3 (flipMat m) v) = normSq3 v := hflipMat_O3 m v v
    rcases h with ⟨rfl, hne⟩ | ⟨hne, rfl⟩
    · simp [tracelessStress, hns, kroneckerDelta, hne, hne.symm, hflipMat_apply]
    · simp [tracelessStress, hns, kroneckerDelta, hne, hflipMat_apply]
  have hA_flip_pos : ∀ m a b : Fin 3, ((a = m ∧ b = m) ∨ (a ≠ m ∧ b ≠ m)) →
      (fun v => tracelessStress (applyMat3 (flipMat m) v) a b) = fun v => tracelessStress v a b := by
    intro m a b h; ext v
    have hns : normSq3 (applyMat3 (flipMat m) v) = normSq3 v := hflipMat_O3 m v v
    rcases h with ⟨rfl, rfl⟩ | ⟨ha, hb⟩
    · simp only [tracelessStress, hns, hflipMat_apply, ↓reduceIte, neg_mul, mul_neg, neg_neg]
    · simp [tracelessStress, hns, hflipMat_apply, ha, hb]
  have hA_trace : (fun v => tracelessStress v 0 0 + tracelessStress v 1 1 + tracelessStress v 2 2) =
      fun _ => 0 := by
    ext v; simp only [tracelessStress, kroneckerDelta, normSq3, dot3, Fin.sum_univ_three]
    norm_num; ring
  set a₀ : ℝ := P (fun v => tracelessStress v 0 0) (fun v => tracelessStress v 0 0)
  set b₀ : ℝ := P (fun v => tracelessStress v 0 0) (fun v => tracelessStress v 1 1)
  have hdiag_eq : ∀ i : Fin 3,
      P (fun v => tracelessStress v i i) (fun v => tracelessStress v i i) = a₀ := fun i => by
    simpa [Equiv.swap_apply_left] using hA_perm (Equiv.swap 0 i) 0 0 0 0
  have hdiag_02 : P (fun v => tracelessStress v 0 0) (fun v => tracelessStress v 2 2) = b₀ := by
    have h := hA_perm (Equiv.swap 1 2) 0 0 1 1
    have h0 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 := by decide
    have h1 : (Equiv.swap (1 : Fin 3) 2) 1 = 2 := by decide
    rw [h0, h1] at h; exact h
  have hdiag_12 : P (fun v => tracelessStress v 1 1) (fun v => tracelessStress v 2 2) = b₀ := by
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    have h := hA_perm σ 0 0 1 1
    have h0 : σ 0 = 1 := by decide
    have h1 : σ 1 = 2 := by decide
    rw [h0, h1] at h; exact h
  have hdiag_diff : ∀ i j : Fin 3, i ≠ j →
      P (fun v => tracelessStress v i i) (fun v => tracelessStress v j j) = b₀ := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · rfl
    · exact hdiag_02
    · change P (fun v => tracelessStress v 1 1) (fun v => tracelessStress v 0 0) = b₀
      rw [hSymm _ _ (hStress 1 1) (hStress 0 0)]
    · exact absurd rfl hij
    · exact hdiag_12
    · change P (fun v => tracelessStress v 2 2) (fun v => tracelessStress v 0 0) = b₀
      rw [hSymm _ _ (hStress 2 2) (hStress 0 0)]; exact hdiag_02
    · change P (fun v => tracelessStress v 2 2) (fun v => tracelessStress v 1 1) = b₀
      rw [hSymm _ _ (hStress 2 2) (hStress 1 1)]; exact hdiag_12
    · exact absurd rfl hij
  have hab_rel : a₀ + 2 * b₀ = 0 := by
    have h0 : P (fun v => tracelessStress v 0 0 + tracelessStress v 1 1 + tracelessStress v 2 2)
        (fun v => tracelessStress v 0 0) = 0 := by
      rw [hA_trace, hP_zero_L _ (hStress 0 0)]
    rw [hAdd _ _ _ (hDomAdd _ _ (hStress 0 0) (hStress 1 1)) (hStress 2 2) (hStress 0 0),
      hAdd _ _ _ (hStress 0 0) (hStress 1 1) (hStress 0 0)] at h0
    have h10 := hdiag_diff 1 0 (by decide)
    have h20 := hdiag_diff 2 0 (by decide)
    linarith
  have hrot_A01 : (fun v => tracelessStress (applyMat3 rot45Mat v) 0 1) =
      fun v => (1 / 2 : ℝ) * (tracelessStress v 0 0 - tracelessStress v 1 1) := by
    ext v
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    simp only [tracelessStress, kroneckerDelta, (hrot45_apply v).1, (hrot45_apply v).2.1]
    norm_num
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
    nlinarith [hs2]
  have hαA_rel : α_A = (3 / 4 : ℝ) * a₀ := by
    have h1 := hOrth rot45Mat hrot45_O3
      (fun v => tracelessStress v 0 1) (fun v => tracelessStress v 0 1) (hStress 0 1) (hStress 0 1)
    have hdSub : InvDomain (fun v => tracelessStress v 0 0 - tracelessStress v 1 1) :=
      hDomSub _ _ (hStress 0 0) (hStress 1 1)
    rw [hrot_A01, hSmul _ _ _ hdSub (hDomSmul _ _ hdSub),
      hSmulR _ _ _ hdSub hdSub,
      hSubL _ _ _ (hStress 0 0) (hStress 1 1) hdSub,
      hSubR _ _ _ (hStress 0 0) (hStress 0 0) (hStress 1 1),
      hSubR _ _ _ (hStress 1 1) (hStress 0 0) (hStress 1 1)] at h1
    have h11 := hdiag_eq 1
    have h10 := hdiag_diff 1 0 (by decide)
    linarith
  have hoff_02 : P (fun v => tracelessStress v 0 2) (fun v => tracelessStress v 0 2) = α_A := by
    have h := hA_perm (Equiv.swap 1 2) 0 1 0 1
    have h0 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 := by decide
    have h1 : (Equiv.swap (1 : Fin 3) 2) 1 = 2 := by decide
    rw [h0, h1] at h; exact h
  have hoff_12 : P (fun v => tracelessStress v 1 2) (fun v => tracelessStress v 1 2) = α_A := by
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    have h := hA_perm σ 0 1 0 1
    have h0 : σ 0 = 1 := by decide
    have h1 : σ 1 = 2 := by decide
    rw [h0, h1] at h; exact h
  have hoff_eq : ∀ i j : Fin 3, i ≠ j →
      P (fun v => tracelessStress v i j) (fun v => tracelessStress v i j) = α_A := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · rfl
    · exact hoff_02
    · change P (fun v => tracelessStress v 1 0) (fun v => tracelessStress v 1 0) = α_A
      rw [hA_symm_arg 1 0]
    · exact absurd rfl hij
    · exact hoff_12
    · change P (fun v => tracelessStress v 2 0) (fun v => tracelessStress v 2 0) = α_A
      rw [hA_symm_arg 2 0]; exact hoff_02
    · change P (fun v => tracelessStress v 2 1) (fun v => tracelessStress v 2 1) = α_A
      rw [hA_symm_arg 2 1]; exact hoff_12
    · exact absurd rfl hij
  have hA : ∀ i j k l : Fin 3,
      P (fun v => tracelessStress v i j) (fun v => tracelessStress v k l) =
        α_A * isotropicRank4 i j k l := by
    intro i j k l
    by_cases hij : i = j
    · subst hij
      by_cases hkl : k = l
      · subst hkl
        by_cases hik : i = k
        · subst hik; rw [hdiag_eq i]
          simp only [isotropicRank4, kroneckerDelta, ↓reduceIte]; linarith
        · rw [hdiag_diff i k hik]
          simp only [isotropicRank4, kroneckerDelta, hik, ↓reduceIte]; linarith
      · have h1 := hOrth (flipMat k) (hflipMat_O3 k)
          (fun v => tracelessStress v i i) (fun v => tracelessStress v k l)
          (hStress i i) (hStress k l)
        have hL := hA_flip_pos k i i (by by_cases hik : i = k <;> tauto)
        have hR := hA_flip_neg k k l (Or.inl ⟨rfl, Ne.symm hkl⟩)
        rw [hL, hR, hNegR _ _ (hStress i i) (hStress k l)] at h1
        have hzero : P (fun v => tracelessStress v i i) (fun v => tracelessStress v k l) = 0 := by
          linarith
        rw [hzero]
        have hiso : isotropicRank4 i i k l = 0 := by
          simp only [isotropicRank4, kroneckerDelta, hkl, ↓reduceIte, mul_zero, sub_zero]
          by_cases hik : i = k
          · subst hik; simp [hkl]
          · by_cases hil : i = l
            · subst hil; simp [hik]
            · simp [hik, hil]
        rw [hiso, mul_zero]
    · by_cases hkl : k = l
      · subst hkl
        rw [hSymm _ _ (hStress i j) (hStress k k)]
        have h1 := hOrth (flipMat i) (hflipMat_O3 i)
          (fun v => tracelessStress v k k) (fun v => tracelessStress v i j)
          (hStress k k) (hStress i j)
        have hL := hA_flip_pos i k k (by by_cases hki : k = i <;> tauto)
        have hR := hA_flip_neg i i j (Or.inl ⟨rfl, Ne.symm hij⟩)
        rw [hL, hR, hNegR _ _ (hStress k k) (hStress i j)] at h1
        have hzero : P (fun v => tracelessStress v k k) (fun v => tracelessStress v i j) = 0 := by
          linarith
        rw [hzero]
        have hiso : isotropicRank4 i j k k = 0 := by
          simp only [isotropicRank4, kroneckerDelta, hij, ↓reduceIte, mul_zero]
          by_cases hik : i = k
          · have hjk : j ≠ k := by intro h; exact hij (hik.trans h.symm)
            simp [hik, hjk]
          · simp [hik]
        rw [hiso, mul_zero]
      · by_cases hsame : (i = k ∧ j = l) ∨ (i = l ∧ j = k)
        · rcases hsame with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [hoff_eq i j hij]
            simp only [isotropicRank4, kroneckerDelta, hij, Ne.symm hij, ↓reduceIte]; ring
          · rw [hA_symm_arg j i, hoff_eq i j hij]
            simp only [isotropicRank4, kroneckerDelta, hij, Ne.symm hij, ↓reduceIte]; ring
        · have hex : (i ≠ k ∧ i ≠ l) ∨ (j ≠ k ∧ j ≠ l) := by
            by_contra hall
            push Not at hall
            rcases hall with ⟨hi, hj⟩
            by_cases hik : i = k
            · have hjl : j = l := by
                by_contra hjl
                have hjk : j = k := by
                  rcases (by tauto : j = k ∨ j = l) with h | h
                  · exact h
                  · exact absurd h hjl
                exact hij (hik.trans hjk.symm)
              exact hsame (Or.inl ⟨hik, hjl⟩)
            · have hil : i = l := hi hik
              have hjk : j = k := by
                by_contra hjk
                have hjl : j = l := hj hjk
                exact hij (hil.trans hjl.symm)
              exact hsame (Or.inr ⟨hil, hjk⟩)
          have hzero : P (fun v => tracelessStress v i j) (fun v => tracelessStress v k l) = 0 := by
            rcases hex with ⟨hik, hil⟩ | ⟨hjk, hjl⟩
            · have h1 := hOrth (flipMat i) (hflipMat_O3 i)
                (fun v => tracelessStress v i j) (fun v => tracelessStress v k l)
                (hStress i j) (hStress k l)
              have hL := hA_flip_neg i i j (Or.inl ⟨rfl, Ne.symm hij⟩)
              have hR := hA_flip_pos i k l (Or.inr ⟨Ne.symm hik, Ne.symm hil⟩)
              rw [hL, hR, hNegL _ _ (hStress i j) (hStress k l)] at h1
              linarith
            · have h1 := hOrth (flipMat j) (hflipMat_O3 j)
                (fun v => tracelessStress v i j) (fun v => tracelessStress v k l)
                (hStress i j) (hStress k l)
              have hL := hA_flip_neg j i j (Or.inr ⟨hij, rfl⟩)
              have hR := hA_flip_pos j k l (Or.inr ⟨Ne.symm hjk, Ne.symm hjl⟩)
              rw [hL, hR, hNegL _ _ (hStress i j) (hStress k l)] at h1
              linarith
          rw [hzero]
          have hiso : isotropicRank4 i j k l = 0 := by
            simp only [isotropicRank4, kroneckerDelta, hij, hkl, ↓reduceIte, mul_zero, sub_zero]
            rcases hex with ⟨hik, hil⟩ | ⟨hjk, hjl⟩
            · simp [hik, hil]
            · simp [hjk, hjl]
          rw [hiso, mul_zero]
  have hViscEq : (1 / 10 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
      P (fun v => tracelessStress v i j) (fun v => tracelessStress v i j) = α_A := by
    simp_rw [hA]
    simp only [isotropicRank4, kroneckerDelta, Fin.sum_univ_three]
    norm_num; ring
  have hDiffEq : (1 / (3 * thermalHeatCapacity)) * ∑ i : Fin 3,
      P (fun v => heatFluxMode v i) (fun v => heatFluxMode v i) = α_J / thermalHeatCapacity := by
    simp_rw [hJ]
    simp only [kroneckerDelta, thermalHeatCapacity, Fin.sum_univ_three]
    norm_num; ring
  have hc_pos : 0 < thermalHeatCapacity := by unfold thermalHeatCapacity; norm_num
  refine ⟨by rw [hViscEq]; exact hPosA01,
    by rw [hDiffEq]; exact div_pos hPosJ0 hc_pos,
    fun i j k l => by rw [hViscEq]; exact hA i j k l,
    fun i j => by rw [hDiffEq, mul_div_cancel₀ _ hc_pos.ne']; exact hJ i j,
    hCross⟩

/-! ### The Fredholm alternative, and Lemma 3.1 for a record (`op_lem_proof`) -/

theorem fredholm_inverse_from_compact_and_injective_proof
    (X : BanachSpaceR) (K : X.Carrier →L[ℝ] X.Carrier)
    (hK : IsCompactOperator K)
    (hInj : Function.Injective (ContinuousLinearMap.id ℝ X.Carrier - K)) :
    ∃ inv : X.Carrier ≃L[ℝ] X.Carrier,
      inv.symm.toContinuousLinearMap = ContinuousLinearMap.id ℝ X.Carrier - K := by
  have hNoEig : ¬ Module.End.HasEigenvalue (K : Module.End ℝ X.Carrier) (1 : ℝ) := by
    intro hEig
    rw [Module.End.hasEigenvalue_iff] at hEig
    obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hEig
    rw [Module.End.mem_eigenspace_iff, one_smul] at hv_mem
    have hKv : K v = v := hv_mem
    have hsub : (ContinuousLinearMap.id ℝ X.Carrier - K) v =
        (ContinuousLinearMap.id ℝ X.Carrier - K) 0 := by
      simp [hKv]
    exact hv_ne (hInj hsub)
  have hRes : (1 : ℝ) ∈ resolventSet ℝ K := by
    rcases hK.hasEigenvalue_or_mem_resolventSet one_ne_zero with h | h
    · exact absurd h hNoEig
    · exact h
  rw [spectrum.mem_resolventSet_iff, ContinuousLinearMap.isUnit_iff_bijective] at hRes
  have hEq : (algebraMap ℝ (X.Carrier →L[ℝ] X.Carrier) 1 - K) =
      ContinuousLinearMap.id ℝ X.Carrier - K := by
    ext x; simp
  rw [hEq] at hRes
  let e : X.Carrier ≃L[ℝ] X.Carrier :=
    ContinuousLinearEquiv.ofBijective (ContinuousLinearMap.id ℝ X.Carrier - K)
      (LinearMap.ker_eq_bot.mpr hRes.1) (LinearMap.range_eq_top.mpr hRes.2)
  exact ⟨e.symm, by ext x; rfl⟩

/-- A limit of compact operators in the operator norm is compact, on a real Banach space (used in Lemma 3.1). -/
theorem compact_limit_of_compact_truncations_proof
    (X : BanachSpaceR) (T : X.Carrier →L[ℝ] X.Carrier)
    (trunc : ℕ → X.Carrier →L[ℝ] X.Carrier)
    (hComp : ∀ n : ℕ, IsCompactOperator (trunc n))
    (hNorm : Tendsto (fun n : ℕ => ‖trunc n - T‖) atTop (nhds 0)) :
    IsCompactOperator T :=
  isCompactOperator_of_tendsto (tendsto_iff_norm_sub_tendsto_zero.mpr hNorm)
    (Filter.Eventually.of_forall hComp)

theorem op_lem_proof (O : CollisionOperatorSystem) :
    (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ v : Vec3, c₁ * weightM v ≤ collisionFreq v ∧ collisionFreq v ≤ c₂ * weightM v) ∧
    (∀ b : ℝ, 0 < b → b < 2 → IsCompactOperator (O.K_op b) ∧ IsCompactOperator (O.compactPert b)) ∧
    O.SelfAdjointOnL2M ∧
    (∃ c₀ : ℝ, 0 < c₀ ∧ ∀ h : O.FormFn, c₀ * O.orthFormNormSq h ≤ O.dirichletForm h h) ∧
    (∀ b : ℝ, 0 < b → b ≤ 1 →
      ∃ inv : (O.L2Mb b).Carrier ≃L[ℝ] (O.L2Mb b).Carrier,
        inv.symm.toContinuousLinearMap =
          ContinuousLinearMap.id ℝ (O.L2Mb b).Carrier - O.compactPert b) ∧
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
  -- 1. Compactness of O.K_op b on L²(M^b): O.K_op_carleman_rep carries it over from the operator with the
  --    kernel (3.3) on L²(ℝ³).
  have hKCompact : ∀ b : ℝ, 0 < b → b < 2 → IsCompactOperator (O.K_op b) := by
    intro b hb0 hb2
    obtain ⟨K_L2, hKL2_comp, hKL2_rep⟩ := carleman_operator_compact_on_L2_proof b hb0 hb2
    set e := O.conjEquiv b hb0 hb2
    have hConjEq : (e.toContinuousLinearMap.comp (O.K_op b)).comp e.symm.toContinuousLinearMap = K_L2 := by
      ext1 f
      apply Lp.ext_iff.mpr
      have h1 := O.K_op_carleman_rep b hb0 hb2 f
      have h2 := (hKL2_rep f).2
      filter_upwards [h1, h2] with v hv1 hv2
      change (e (O.K_op b (e.symm f)) : Vec3 → ℝ) v = (K_L2 f : Vec3 → ℝ) v
      rw [hv1, hv2]
    have hK_eq : O.K_op b = (e.symm.toContinuousLinearMap.comp K_L2).comp e.toContinuousLinearMap := by
      ext x
      have hx := congrArg (fun T : L2Vec3 →L[ℝ] L2Vec3 => e.symm (T (e x))) hConjEq
      simpa using hx
    rw [hK_eq]
    exact (hKL2_comp.clm_comp e.symm.toContinuousLinearMap).comp_clm e.toContinuousLinearMap
  -- 2. Finite-rank compactness of P_op b on L²(M^b) from 5 rank-1 functionals
  have hPCompact : ∀ b : ℝ, 0 < b → b < 2 → IsCompactOperator (O.P_op b) := by
    intro b hb0 hb2
    obtain ⟨φ, ψ, hPeq⟩ := O.P_op_finiteRank b hb0 hb2
    rw [hPeq]
    have hRank1 : ∀ i : Fin 5, IsCompactOperator ((φ i).smulRight (ψ i)) := fun i => by
      have hφ : IsCompactOperator (φ i : (O.L2Mb b).Carrier → ℝ) :=
        (isCompactOperator_id (E := ℝ)).comp_clm (φ i)
      have hsmul : ((ContinuousLinearMap.id ℝ ℝ).smulRight (ψ i)).comp (φ i) = (φ i).smulRight (ψ i) := by
        ext x; simp
      rw [← hsmul]
      exact hφ.clm_comp ((ContinuousLinearMap.id ℝ ℝ).smulRight (ψ i))
    have hSum : ∀ s : Finset (Fin 5),
        IsCompactOperator ((∑ i ∈ s, (φ i).smulRight (ψ i) : (O.L2Mb b).Carrier →L[ℝ] (O.L2Mb b).Carrier) :
          (O.L2Mb b).Carrier → (O.L2Mb b).Carrier) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty =>
        simpa using (isCompactOperator_zero :
          IsCompactOperator (0 : (O.L2Mb b).Carrier → (O.L2Mb b).Carrier))
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact (hRank1 a).add ih
    exact hSum Finset.univ
  -- 3. Compactness of compactPert b = (K_op b - P_op b) ∘ invFreqOp b
  have hPertCompact : ∀ b : ℝ, 0 < b → b < 2 → IsCompactOperator (O.compactPert b) := fun b hb0 hb2 => by
    unfold CollisionOperatorSystem.compactPert
    exact ((hKCompact b hb0 hb2).sub (hPCompact b hb0 hb2)).comp_clm (O.invFreqOp b)
  have hCompactBoth : ∀ b : ℝ, 0 < b → b < 2 →
      IsCompactOperator (O.K_op b) ∧ IsCompactOperator (O.compactPert b) :=
    fun b hb0 hb2 => ⟨hKCompact b hb0 hb2, hPertCompact b hb0 hb2⟩
  have hSA : O.SelfAdjointOnL2M := O.selfAdjointFromBoundedSymm (hKCompact 1 zero_lt_one one_lt_two)
  -- Spectral gap deduced by contradiction from weak sequential compactness + ker L = N
  have hGap : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ h : O.FormFn, c₀ * O.orthFormNormSq h ≤ O.dirichletForm h h := by
    by_contra hNoGap
    push Not at hNoGap
    have hSeqEx : ∀ n : ℕ, ∃ h : O.FormFn,
        O.orthFormNormSq h = 1 ∧ O.dirichletForm h h < (1 : ℝ) / ((n : ℝ) + 1) := by
      intro n
      have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      obtain ⟨h₀, hlt⟩ := hNoGap (1 / ((n : ℝ) + 1)) hε
      have h0le : 0 ≤ O.dirichletForm h₀ h₀ := O.dirichlet_nonneg h₀
      have hNpos : 0 < O.orthFormNormSq h₀ := by
        have hNn : 0 ≤ O.orthFormNormSq h₀ := O.orthFormNormSq_nonneg h₀
        by_contra hle0
        have hzero : O.orthFormNormSq h₀ = 0 := le_antisymm (le_of_not_gt hle0) hNn
        rw [hzero, mul_zero] at hlt; linarith
      set c : ℝ := (Real.sqrt (O.orthFormNormSq h₀))⁻¹
      refine ⟨O.smulForm c h₀, ?_, ?_⟩
      · rw [O.orthNormSq_smul]
        have hcsq : c ^ 2 = (O.orthFormNormSq h₀)⁻¹ := by
          dsimp only [c]; rw [inv_pow, Real.sq_sqrt hNpos.le]
        rw [hcsq, inv_mul_cancel₀ hNpos.ne']
      · rw [O.dirichlet_smul]
        have hcsq : c ^ 2 = (O.orthFormNormSq h₀)⁻¹ := by
          dsimp only [c]; rw [inv_pow, Real.sq_sqrt hNpos.le]
        rw [hcsq, ← div_eq_inv_mul, div_lt_iff₀ hNpos]
        linarith
    choose seq hSeqNorm hSeqDir using hSeqEx
    have hTend : Tendsto (fun n : ℕ => O.dirichletForm (seq n) (seq n)) atTop (𝓝 0) := by
      refine squeeze_zero (fun n => O.dirichlet_nonneg (seq n))
        (fun n => le_of_lt (hSeqDir n)) ?_
      exact (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0))
    obtain ⟨h_lim, hLimLe, hLimComp⟩ :=
      O.weakCompactMinimizer (hKCompact 1 zero_lt_one one_lt_two) hSA seq hSeqNorm hTend
    have hLimZero : O.dirichletForm h_lim h_lim = 0 :=
      le_antisymm hLimLe (O.dirichlet_nonneg h_lim)
    have hOrthZero : O.orthFormNormSq h_lim = 0 :=
      (O.orthFormNormSq_zero_iff h_lim).mpr (O.ker_eq_invariants h_lim hLimZero)
    have hSub := O.dirichlet_eq_sub h_lim
    linarith
  have hFred : ∀ b : ℝ, 0 < b → b ≤ 1 →
      ∃ inv : (O.L2Mb b).Carrier ≃L[ℝ] (O.L2Mb b).Carrier,
        inv.symm.toContinuousLinearMap =
          ContinuousLinearMap.id ℝ (O.L2Mb b).Carrier - O.compactPert b :=
    fun b hb0 hb1 =>
      fredholm_inverse_from_compact_and_injective_proof (O.L2Mb b) (O.compactPert b)
        (hPertCompact b hb0 (by linarith))
        (O.injectiveFromEmbedding b hb0 hb1 ((carleman_kernel_exponent_bound_proof b hb0).2 hb1))
  have hIso := isotropic_tensors_from_O3_proof O.InvDomain O.invDomain_stress O.invDomain_heat
    O.invDomain_add O.invDomain_smul O.invDomain_orth O.invPairing O.invPairingSymm
    O.invPairingAddLeft O.invPairingSmulLeft O.invPairingOrthogonal O.invPairingPosOnOrth
  exact ⟨collision_freq_comparable_proof, hCompactBoth, hSA, hGap, hFred, hIso⟩

/-! ### Estimates for Section 4: Chapman-Enskog terms, Grönwall and Duhamel, and weights -/

theorem chapman_enskog_flux_and_solvability_proof
    (u d gradTheta : Vec3) (gradU : Fin 3 → Fin 3 → ℝ)
    (θ p ν D : ℝ)
    (dtTheta divD divUTheta lapTheta : ℝ) (dtU divUU gradP lapU : Vec3)
    (divD_eq : divD = dtTheta)
    (hDivFree : ∑ i : Fin 3, gradU i i = 0)
    (hMom : ∀ i : Fin 3, dtU i + divUU i + gradP i = ν * lapU i)
    (hHeat : dtTheta + divUTheta = D * lapTheta) :
    let a := fun v : Vec3 => dot3 u v + θ * energyMode v
    let b_inv := fun v : Vec3 =>
      (1 / 2 : ℝ) * (a v) ^ 2 + dot3 d v + p - (1 / 2 : ℝ) * normSq3 u -
        (thermalHeatCapacity / 2) * θ ^ 2
    (∀ i : Fin 3, gaussianExpect3D (fun v => v i * b_inv v) = d i) ∧
    (∀ i j : Fin 3,
      gaussianExpect3D (fun v => v i * v j * b_inv v) -
        ν * (∑ k : Fin 3, ∑ l : Fin 3, isotropicRank4 i j k l * gradU k l) =
        u i * u j + p * kroneckerDelta i j - ν * (gradU i j + gradU j i)) ∧
    (∀ i : Fin 3,
      gaussianExpect3D (fun v => heatFluxMode v i * b_inv v) -
        thermalHeatCapacity * D * gradTheta i =
        thermalHeatCapacity * (u i * θ - D * gradTheta i)) ∧
    (-dtTheta + divD = 0) ∧
    (∀ i : Fin 3, dtU i + (divUU i + gradP i - ν * lapU i) = 0) ∧
    (thermalHeatCapacity * dtTheta + thermalHeatCapacity * (divUTheta - D * lapTheta) = 0) := by
  intro a b_inv
  have hIter_a_even : ∀ (c : ℝ), IterInt3D (fun v : Vec3 => c) := fun c => by
    simpa using iterInt3D_const_mul c iterInt3D_one
  have hIter_b_even_const :
      IterInt3D (fun v : Vec3 => (1 / 2 : ℝ) * (dot3 u v) ^ 2 +
        (1 / 2 : ℝ) * θ ^ 2 * (energyMode v) ^ 2 +
        (p - (1 / 2 : ℝ) * normSq3 u - (thermalHeatCapacity / 2) * θ ^ 2)) := by
    have h1 : IterInt3D (fun v : Vec3 => (dot3 u v) ^ 2) := by
      have : (fun v : Vec3 => (dot3 u v) ^ 2) =
          fun v => ∑ k : Fin 3, ∑ l : Fin 3, (u k * u l) * (v k * v l) := by
        ext v; simp only [dot3, Fin.sum_univ_three]; ring
      rw [this]
      exact iterInt3D_finset_sum Finset.univ _ fun k _ =>
        iterInt3D_finset_sum Finset.univ _ fun l _ => iterInt3D_const_mul _ (iterInt3D_v2 k l)
    exact iterInt3D_add (iterInt3D_add (iterInt3D_const_mul _ h1)
      (iterInt3D_const_mul _ iterInt3D_energyMode_sq)) (hIter_a_even _)
  refine ⟨?_, ?_, ?_, by linarith, fun i => by linarith [hMom i],
    by linear_combination thermalHeatCapacity * hHeat⟩
  · -- 1. `⟨v_i b_inv⟩ = d_i`
    intro i
    let pEven : Vec3 → ℝ := fun v =>
      (∑ k : Fin 3, d k * (v i * v k)) +
      (∑ k : Fin 3, (θ * u k) * (v i * v k * energyMode v))
    let pOdd : Vec3 → ℝ := fun v =>
      v i * ((1 / 2 : ℝ) * (dot3 u v) ^ 2 + (1 / 2 : ℝ) * θ ^ 2 * (energyMode v) ^ 2 +
        (p - (1 / 2 : ℝ) * normSq3 u - (thermalHeatCapacity / 2) * θ ^ 2))
    have hsplit : (fun v : Vec3 => v i * b_inv v) = fun v => pEven v + pOdd v := by
      ext v; simp only [pEven, pOdd, b_inv, a, dot3, Fin.sum_univ_three]; ring
    have hiE1 : IterInt3D (fun v : Vec3 => ∑ k : Fin 3, d k * (v i * v k)) :=
      iterInt3D_finset_sum Finset.univ _ fun k _ => iterInt3D_const_mul _ (iterInt3D_v2 i k)
    have hiE2 : IterInt3D (fun v : Vec3 => ∑ k : Fin 3, (θ * u k) * (v i * v k * energyMode v)) :=
      iterInt3D_finset_sum Finset.univ _ fun k _ => iterInt3D_const_mul _ (iterInt3D_vv_energy i k)
    have hiO : IterInt3D pOdd := by
      have hrew : pOdd = fun v =>
          (1 / 2 : ℝ) * (∑ k : Fin 3, ∑ l : Fin 3, (u k * u l) * (v i * v k * v l)) +
          (1 / 2 : ℝ) * θ ^ 2 *
            ((1 / 4 : ℝ) * (∑ k : Fin 3, ∑ l : Fin 3, v i * v k * v k * v l * v l) -
             (5 / 2 : ℝ) * (∑ k : Fin 3, v i * v k * v k) + (25 / 4 : ℝ) * v i) +
          (p - (1 / 2 : ℝ) * normSq3 u - (thermalHeatCapacity / 2) * θ ^ 2) * v i := by
        ext v; simp only [pOdd, dot3, energyMode, normSq3, Fin.sum_univ_three]; ring
      rw [hrew]
      exact iterInt3D_add (iterInt3D_add
        (iterInt3D_const_mul _ (iterInt3D_finset_sum Finset.univ _ fun k _ =>
          iterInt3D_finset_sum Finset.univ _ fun l _ => iterInt3D_const_mul _ (iterInt3D_v3 i k l)))
        (iterInt3D_const_mul _ (iterInt3D_add (iterInt3D_sub
          (iterInt3D_const_mul _ (iterInt3D_finset_sum Finset.univ _ fun k _ =>
            iterInt3D_finset_sum Finset.univ _ fun l _ => iterInt3D_v5 i k k l l))
          (iterInt3D_const_mul _ (iterInt3D_finset_sum Finset.univ _ fun k _ => iterInt3D_v3 i k k)))
          (iterInt3D_const_mul _ (iterInt3D_coord i)))))
        (iterInt3D_const_mul _ (iterInt3D_coord i))
    rw [hsplit, gaussianExpect3D_add (iterInt3D_add hiE1 hiE2) hiO]
    have hOddZero : gaussianExpect3D pOdd = 0 := by
      apply gaussianExpect3D_odd_eq_zero
      intro v
      have hE : energyMode (fun m => -v m) = energyMode v := by
        simp only [energyMode, normSq3, dot3, Fin.sum_univ_three]; ring
      simp only [pOdd, hE, dot3, Fin.sum_univ_three]; ring
    rw [hOddZero, add_zero, gaussianExpect3D_add hiE1 hiE2,
      gaussianExpect3D_finset_sum Finset.univ _ fun k _ => iterInt3D_const_mul _ (iterInt3D_v2 i k),
      gaussianExpect3D_finset_sum Finset.univ _ fun k _ => iterInt3D_const_mul _ (iterInt3D_vv_energy i k)]
    simp_rw [gaussianExpect3D_const_mul, gaussianExpect3D_vv, gaussianExpect3D_vv_energy]
    fin_cases i <;> simp [kroneckerDelta]
  · -- 2. `⟨v_i v_j b_inv⟩ - ν ∑_{k,l} isotropicRank4 i j k l gradU k l = ...`
    intro i j
    have hIsoContract :
        ∑ k : Fin 3, ∑ l : Fin 3, isotropicRank4 i j k l * gradU k l = gradU i j + gradU j i := by
      have htr : gradU 0 0 + gradU 1 1 + gradU 2 2 = 0 := by
        simpa [Fin.sum_univ_three] using hDivFree
      fin_cases i <;> fin_cases j <;>
        simp [isotropicRank4, kroneckerDelta, Fin.sum_univ_three] <;> linarith
    rw [hIsoContract]
    let pEven : Vec3 → ℝ := fun v =>
      (1 / 2 : ℝ) * (v i * v j * (dot3 u v) ^ 2) +
      ((1 / 2 : ℝ) * θ ^ 2) * (v i * v j * (energyMode v) ^ 2) +
      (p - (1 / 2 : ℝ) * normSq3 u - (thermalHeatCapacity / 2) * θ ^ 2) * (v i * v j)
    let pOdd : Vec3 → ℝ := fun v =>
      (∑ k : Fin 3, (θ * u k) * (v i * v j * v k * energyMode v)) +
      (∑ k : Fin 3, d k * (v i * v j * v k))
    have hsplit : (fun v : Vec3 => v i * v j * b_inv v) = fun v => pEven v + pOdd v := by
      ext v; simp only [pEven, pOdd, b_inv, a, dot3, Fin.sum_univ_three]; ring
    have hiE1 : IterInt3D (fun v : Vec3 => (1 / 2 : ℝ) * (v i * v j * (dot3 u v) ^ 2)) := by
      have : (fun v : Vec3 => (1 / 2 : ℝ) * (v i * v j * (dot3 u v) ^ 2)) =
          fun v => ∑ k : Fin 3, ∑ l : Fin 3, ((1 / 2 : ℝ) * u k * u l) * (v i * v j * v k * v l) := by
        ext v; simp only [dot3, Fin.sum_univ_three]; ring
      rw [this]
      exact iterInt3D_finset_sum Finset.univ _ fun k _ =>
        iterInt3D_finset_sum Finset.univ _ fun l _ => iterInt3D_const_mul _ (iterInt3D_v4 i j k l)
    have hiE2 : IterInt3D (fun v : Vec3 => ((1 / 2 : ℝ) * θ ^ 2) * (v i * v j * (energyMode v) ^ 2)) :=
      iterInt3D_const_mul _ (iterInt3D_vv_energy_sq i j)
    have hiE3 : IterInt3D (fun v : Vec3 =>
        (p - (1 / 2 : ℝ) * normSq3 u - (thermalHeatCapacity / 2) * θ ^ 2) * (v i * v j)) :=
      iterInt3D_const_mul _ (iterInt3D_v2 i j)
    have hiO : IterInt3D pOdd :=
      iterInt3D_add
        (iterInt3D_finset_sum Finset.univ _ fun k _ => iterInt3D_const_mul _ (iterInt3D_v3_energy i j k))
        (iterInt3D_finset_sum Finset.univ _ fun k _ => iterInt3D_const_mul _ (iterInt3D_v3 i j k))
    have hOddZero : gaussianExpect3D pOdd = 0 := by
      apply gaussianExpect3D_odd_eq_zero
      intro v
      have hE : energyMode (fun m => -v m) = energyMode v := by
        simp only [energyMode, normSq3, dot3, Fin.sum_univ_three]; ring
      simp only [pOdd, hE, Fin.sum_univ_three]; ring
    have hEvenVal : gaussianExpect3D pEven = u i * u j + p * kroneckerDelta i j := by
      rw [show pEven = fun v =>
          ((1 / 2 : ℝ) * (v i * v j * (dot3 u v) ^ 2) +
            ((1 / 2 : ℝ) * θ ^ 2) * (v i * v j * (energyMode v) ^ 2)) +
          (p - (1 / 2 : ℝ) * normSq3 u - (thermalHeatCapacity / 2) * θ ^ 2) * (v i * v j) from rfl,
        gaussianExpect3D_add (iterInt3D_add hiE1 hiE2) hiE3,
        gaussianExpect3D_add hiE1 hiE2,
        gaussianExpect3D_const_mul, gaussianExpect3D_vv_udotv_sq u i j,
        gaussianExpect3D_const_mul, gaussianExpect3D_vv_energy_sq i j,
        gaussianExpect3D_const_mul, gaussianExpect3D_vv i j]
      ring
    rw [hsplit, gaussianExpect3D_add (iterInt3D_add (iterInt3D_add hiE1 hiE2) hiE3) hiO,
      hOddZero, add_zero, hEvenVal]
  · -- 3. `⟨J_i b_inv⟩ - c D gradTheta i = c (u_i θ - D gradTheta i)`
    intro i
    let pEven : Vec3 → ℝ := fun v =>
      (∑ k : Fin 3, (θ * u k) * (v i * v k * (energyMode v) ^ 2)) +
      (∑ k : Fin 3, d k * (v i * v k * energyMode v))
    let pOdd : Vec3 → ℝ := fun v =>
      v i * energyMode v *
        ((1 / 2 : ℝ) * (dot3 u v) ^ 2 + (1 / 2 : ℝ) * θ ^ 2 * (energyMode v) ^ 2 +
         (p - (1 / 2 : ℝ) * normSq3 u - (thermalHeatCapacity / 2) * θ ^ 2))
    have hsplit : (fun v : Vec3 => heatFluxMode v i * b_inv v) = fun v => pEven v + pOdd v := by
      ext v; simp only [pEven, pOdd, heatFluxMode, b_inv, a, dot3, Fin.sum_univ_three]; ring
    have hiE1 : IterInt3D (fun v : Vec3 => ∑ k : Fin 3, (θ * u k) * (v i * v k * (energyMode v) ^ 2)) :=
      iterInt3D_finset_sum Finset.univ _ fun k _ => iterInt3D_const_mul _ (iterInt3D_vv_energy_sq i k)
    have hiE2 : IterInt3D (fun v : Vec3 => ∑ k : Fin 3, d k * (v i * v k * energyMode v)) :=
      iterInt3D_finset_sum Finset.univ _ fun k _ => iterInt3D_const_mul _ (iterInt3D_vv_energy i k)
    have hiO : IterInt3D pOdd := by
      have hrew : pOdd = fun v =>
          (1 / 2 : ℝ) * (∑ k : Fin 3, ∑ l : Fin 3, (u k * u l) * (v i * v k * v l * energyMode v)) +
          ((1 / 2 : ℝ) * θ ^ 2) * (v i * (energyMode v) ^ 3) +
          (p - (1 / 2 : ℝ) * normSq3 u - (thermalHeatCapacity / 2) * θ ^ 2) * (v i * energyMode v) := by
        ext v; simp only [pOdd, dot3, Fin.sum_univ_three]; ring
      rw [hrew]
      exact iterInt3D_add (iterInt3D_add
        (iterInt3D_const_mul _ (iterInt3D_finset_sum Finset.univ _ fun k _ =>
          iterInt3D_finset_sum Finset.univ _ fun l _ => iterInt3D_const_mul _ (iterInt3D_v3_energy i k l)))
        (iterInt3D_const_mul _ (iterInt3D_v_energy_cubed i)))
        (iterInt3D_const_mul _ (iterInt3D_v_energy i))
    have hOddZero : gaussianExpect3D pOdd = 0 := by
      apply gaussianExpect3D_odd_eq_zero
      intro v
      have hE : energyMode (fun m => -v m) = energyMode v := by
        simp only [energyMode, normSq3, dot3, Fin.sum_univ_three]; ring
      simp only [pOdd, hE, dot3, Fin.sum_univ_three]; ring
    have hEvenVal : gaussianExpect3D pEven = thermalHeatCapacity * (u i * θ) := by
      rw [show pEven = fun v =>
          (∑ k : Fin 3, (θ * u k) * (v i * v k * (energyMode v) ^ 2)) +
          (∑ k : Fin 3, d k * (v i * v k * energyMode v)) from rfl,
        gaussianExpect3D_add hiE1 hiE2,
        gaussianExpect3D_finset_sum Finset.univ _ fun k _ =>
          iterInt3D_const_mul _ (iterInt3D_vv_energy_sq i k),
        gaussianExpect3D_finset_sum Finset.univ _ fun k _ =>
          iterInt3D_const_mul _ (iterInt3D_vv_energy i k)]
      simp_rw [gaussianExpect3D_const_mul, gaussianExpect3D_vv_energy_sq, gaussianExpect3D_vv_energy]
      fin_cases i <;> simp [kroneckerDelta] <;> ring
    rw [hsplit, gaussianExpect3D_add (iterInt3D_add hiE1 hiE2) hiO, hOddZero, add_zero, hEvenVal]
    ring

theorem gronwall_X_energy_and_duhamel_damping_proof
    (T C κ lam : ℝ) (_hT : 0 < T) (hC : 0 < C) (hκ : 0 < κ) (hlam : 0 < lam)
    (E : ℝ → ℝ)
    (hEderiv : ∀ t : ℝ, 0 ≤ t → t ≤ T →
      ∃ dE : ℝ, HasDerivAt E dE t ∧ dE ≤ C * E t + C * κ ^ 2) :
    (∀ t : ℝ, 0 ≤ t → t ≤ T →
      E t ≤ Real.exp (C * t) * (E 0 + C * t * κ ^ 2)) ∧
    (∀ t : ℝ, 0 ≤ t →
      (∫ s in Set.Icc 0 t, (lam / κ ^ 2) * Real.exp (-((lam / κ ^ 2) * (t - s)))) =
        1 - Real.exp (-((lam * t) / κ ^ 2)) ∧
      (∫ s in Set.Icc 0 t, (lam / κ ^ 2) * Real.exp (-((lam / κ ^ 2) * (t - s)))) ≤ 1) ∧
    (∀ (f₀ : ℝ) (g dam : ℝ → ℝ) (t : ℝ), 0 ≤ f₀ → 0 ≤ t →
      (∀ s ∈ Set.Icc 0 t, 0 ≤ g s) →
      0 ≤ Real.exp (-(dam t)) * f₀ + ∫ s in Set.Icc 0 t, Real.exp (-(dam t - dam s)) * g s) := by
  refine ⟨?_, ?_, ?_⟩
  · -- 1. Gronwall via exponential integrating factor `g(t) = e^{-Ct} E(t) - C κ² t`
    let g : ℝ → ℝ := fun t => Real.exp (-(C * t)) * E t - C * κ ^ 2 * t
    have hg_deriv : ∀ t ∈ Icc (0 : ℝ) T, ∃ dg : ℝ, HasDerivWithinAt g dg (Icc 0 T) t ∧ dg ≤ 0 := by
      intro t ht
      obtain ⟨dE, hEd, hEbound⟩ := hEderiv t ht.1 ht.2
      have hexp : HasDerivAt (fun x : ℝ => Real.exp (-(C * x))) (-C * Real.exp (-(C * t))) t := by
        have hi : HasDerivAt (fun x : ℝ => -(C * x)) (-C) t := by
          convert (((hasDerivAt_id t).const_mul C).neg) using 1
          · ext x; simp
          · ring
        convert hi.exp using 1; ring
      have hlin : HasDerivAt (fun x : ℝ => C * κ ^ 2 * x) (C * κ ^ 2) t := by
        convert (hasDerivAt_id t).const_mul (C * κ ^ 2) using 1
        · ext x; simp
        · ring
      have hgd : HasDerivAt g
          ((-C * Real.exp (-(C * t))) * E t + Real.exp (-(C * t)) * dE - C * κ ^ 2) t :=
        (hexp.mul hEd).sub hlin
      refine ⟨_, hgd.hasDerivWithinAt, ?_⟩
      have hexp_le1 : Real.exp (-(C * t)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
      have hexp_pos : 0 < Real.exp (-(C * t)) := Real.exp_pos _
      have h1 : (-C * Real.exp (-(C * t))) * E t + Real.exp (-(C * t)) * dE =
          Real.exp (-(C * t)) * (dE - C * E t) := by ring
      rw [h1]
      have h2 : Real.exp (-(C * t)) * (dE - C * E t) ≤ Real.exp (-(C * t)) * (C * κ ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hexp_pos.le
      have h3 : Real.exp (-(C * t)) * (C * κ ^ 2) ≤ 1 * (C * κ ^ 2) :=
        mul_le_mul_of_nonneg_right hexp_le1 (by positivity)
      linarith
    have hg_cont : ContinuousOn g (Icc 0 T) := fun t ht => by
      obtain ⟨_, hd, _⟩ := hg_deriv t ht
      exact hd.continuousWithinAt
    have hg_anti : AntitoneOn g (Icc 0 T) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hg_cont ?_ ?_
      · intro t ht
        have ht_oo : t ∈ Ioo (0 : ℝ) T := by rwa [interior_Icc] at ht
        obtain ⟨_, hd, _⟩ := hg_deriv t (Ioo_subset_Icc_self ht_oo)
        exact (hd.hasDerivAt (Icc_mem_nhds ht_oo.1 ht_oo.2)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht_oo : t ∈ Ioo (0 : ℝ) T := by rwa [interior_Icc] at ht
        obtain ⟨dg, hd, hle⟩ := hg_deriv t (Ioo_subset_Icc_self ht_oo)
        have hda : HasDerivAt g dg t := hd.hasDerivAt (Icc_mem_nhds ht_oo.1 ht_oo.2)
        rw [hda.deriv]
        exact hle
    intro t ht0 htT
    have hgle : g t ≤ g 0 := hg_anti ⟨le_rfl, by linarith⟩ ⟨ht0, htT⟩ ht0
    simp only [g, mul_zero, neg_zero, Real.exp_zero, one_mul, sub_zero] at hgle
    have hmul : Real.exp (C * t) * (Real.exp (-(C * t)) * E t) ≤
        Real.exp (C * t) * (E 0 + C * t * κ ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    have hcancel : Real.exp (C * t) * (Real.exp (-(C * t)) * E t) = E t := by
      rw [← mul_assoc, ← Real.exp_add]; simp
    linarith
  · -- 2. The exponential integral in Duhamel's formula
    intro t ht
    set α : ℝ := lam / κ ^ 2
    have hα : 0 < α := div_pos hlam (pow_pos hκ 2)
    have heq : ∫ s in Icc (0 : ℝ) t, α * Real.exp (-(α * (t - s))) =
        1 - Real.exp (-((lam * t) / κ ^ 2)) := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht]
      have hderiv : ∀ s ∈ uIcc 0 t,
          HasDerivAt (fun x => Real.exp (-(α * (t - x))))
            (α * Real.exp (-(α * (t - s)))) s := by
        intro s _
        have h0 : HasDerivAt (fun x : ℝ => -(α * (t - x))) α s := by
          have h1 : HasDerivAt (fun x : ℝ => α * x - α * t) (α * 1 - 0) s :=
            ((hasDerivAt_id s).const_mul α).sub (hasDerivAt_const s (α * t))
          convert h1 using 1
          · ext x; ring
          · ring
        have h2 := h0.exp
        convert h2 using 1; ring
      have hcont : Continuous (fun s => α * Real.exp (-(α * (t - s)))) := by fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 t)]
      simp only [sub_self, mul_zero, neg_zero, Real.exp_zero, sub_zero]
      congr 2; dsimp only [α]; ring
    exact ⟨heq, by rw [heq]; linarith [Real.exp_pos (-((lam * t) / κ ^ 2))]⟩
  · -- 3. Positivity preservation of nonnegative Duhamel iterates
    intro f₀ g dam t hf₀ _ht hg
    refine add_nonneg (mul_nonneg (Real.exp_pos _).le hf₀) ?_
    exact setIntegral_nonneg measurableSet_Icc fun s hs =>
      mul_nonneg (Real.exp_pos _).le (hg s hs)

theorem gaussian_comparison_weight_bounds_proof
    (v vStar ω : Vec3) (hω : normSq3 ω = 1) (a : ℝ) (ha : 0 < a) :
    weightM v ≤ weightM (postCollisionV v vStar ω) * weightM (postCollisionVStar v vStar ω) ∧
    weightM v * Real.exp (-(a * normSq3 v)) ≤ 1 + (2 * a) ^ (-(1 : ℝ) / 2) := by
  refine ⟨?_, ?_⟩
  · unfold weightM
    have hcons := (elastic_collision_invariants_proof v vStar ω hω).2.1
    have h1 : 0 ≤ 1 + normSq3 (postCollisionV v vStar ω) := by
      linarith [op_normSq3_nonneg (postCollisionV v vStar ω)]
    rw [← Real.sqrt_mul h1]
    apply Real.sqrt_le_sqrt
    nlinarith [op_normSq3_nonneg vStar, op_normSq3_nonneg (postCollisionV v vStar ω),
      op_normSq3_nonneg (postCollisionVStar v vStar ω)]
  · have h1 : weightM v ≤ 1 + norm3 v := op_weightM_le_one_add_norm3 v
    have hexp_le_one : Real.exp (-(a * normSq3 v)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [op_normSq3_nonneg v])
    have h2 : norm3 v * Real.exp (-(a * normSq3 v)) ≤ (2 * a) ^ (-(1 : ℝ) / 2) := by
      have hexp_pos : 0 < Real.exp (a * normSq3 v) := Real.exp_pos _
      have hsq : 1 + a * normSq3 v ≤ Real.exp (a * normSq3 v) := by
        have := Real.add_one_le_exp (a * normSq3 v); linarith
      have hsq2 : 2 * a * normSq3 v ≤ (Real.exp (a * normSq3 v)) ^ 2 := by
        have hnonneg : 0 ≤ a * normSq3 v := by nlinarith [op_normSq3_nonneg v]
        have hlin : (1 + a * normSq3 v) ^ 2 ≤ (Real.exp (a * normSq3 v)) ^ 2 :=
          pow_le_pow_left₀ (by linarith) hsq 2
        nlinarith [sq_nonneg (a * normSq3 v)]
      have hroot : Real.sqrt (2 * a) * norm3 v ≤ Real.exp (a * normSq3 v) := by
        rw [← Real.sqrt_sq hexp_pos.le]
        have hmul : Real.sqrt (2 * a) * norm3 v = Real.sqrt (2 * a * normSq3 v) := by
          unfold norm3; rw [← Real.sqrt_mul (by linarith)]
        rw [hmul]
        exact Real.sqrt_le_sqrt hsq2
      have hrpow : (2 * a) ^ (-(1 : ℝ) / 2) = (Real.sqrt (2 * a))⁻¹ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by linarith)]; congr 1; norm_num
      rw [hrpow, Real.exp_neg]
      have hs_pos : 0 < Real.sqrt (2 * a) := Real.sqrt_pos.mpr (by linarith)
      rw [← div_eq_mul_inv, div_le_iff₀ hexp_pos]
      exact (le_inv_mul_iff₀ hs_pos).mpr hroot
    have hexp_pos : 0 ≤ Real.exp (-(a * normSq3 v)) := (Real.exp_pos _).le
    nlinarith

/-! ### The integrated form of (6.15) (Section 6.2) -/

/-- Section 6.2, the identity (6.15) `⟨r, B_{ϖ a} χ⟩ = ⟨r a, L χ⟩` for `r, a ∈ N`, in the form
`∫ B M M_* r(v) a(v_*) Δχ = ∫ B M M_* r(v) a(v) (-Δχ)`. It holds for any measure `μ_S` on unit vectors that is invariant
under `ω ↦ -ω`, if both integrands are integrable. -/
theorem collision_invariant_flux_integral_identity_proof
    (μ_S : Measure Vec3)
    (hAnti : MeasurePreserving (smul3 (-1)) μ_S μ_S)
    (hUnit : ∀ᵐ ω ∂μ_S, normSq3 ω = 1)
    (α_r d_r α_a d_a : ℝ) (b_r b_a : Vec3) (χ : Vec3 → ℝ)
    (hInt_rv_av : Integrable (fun q : (Vec3 × Vec3) × Vec3 =>
      collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 * unitMaxwellian q.1.2 *
        collisionInvariant α_r b_r d_r q.1.1 * collisionInvariant α_a b_a d_a q.1.1 *
        pairDiff χ q.1.1 q.1.2 q.2) (volume.prod μ_S))
    (hInt_rv_astar : Integrable (fun q : (Vec3 × Vec3) × Vec3 =>
      collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 * unitMaxwellian q.1.2 *
        collisionInvariant α_r b_r d_r q.1.1 * collisionInvariant α_a b_a d_a q.1.2 *
        pairDiff χ q.1.1 q.1.2 q.2) (volume.prod μ_S)) :
    (∫ q : (Vec3 × Vec3) × Vec3,
      collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 * unitMaxwellian q.1.2 *
        collisionInvariant α_r b_r d_r q.1.1 * collisionInvariant α_a b_a d_a q.1.2 *
        pairDiff χ q.1.1 q.1.2 q.2 ∂(volume.prod μ_S)) =
    (∫ q : (Vec3 × Vec3) × Vec3,
      collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 * unitMaxwellian q.1.2 *
        collisionInvariant α_r b_r d_r q.1.1 * collisionInvariant α_a b_a d_a q.1.1 *
        (-(pairDiff χ q.1.1 q.1.2 q.2)) ∂(volume.prod μ_S)) := by
  let r : Vec3 → ℝ := collisionInvariant α_r b_r d_r
  let a : Vec3 → ℝ := collisionInvariant α_a b_a d_a
  by_cases hSF : SFinite μ_S
  · have : SFinite μ_S := hSF
    have hB_swap : ∀ v w ω, collisionKernelB w v (smul3 (-1) ω) = collisionKernelB v w ω := by
      intro v w ω; unfold collisionKernelB dot3 sub3 smul3
      congr 1; simp only [Fin.sum_univ_three]; ring
    have hB_coll : ∀ v w ω, normSq3 ω = 1 →
        collisionKernelB (postCollisionV v w ω) (postCollisionVStar v w ω) (smul3 (-1) ω) =
          collisionKernelB v w ω := by
      intro v w ω hω
      have hω' : ω 0 * ω 0 + ω 1 * ω 1 + ω 2 * ω 2 = 1 := by
        simpa [normSq3, dot3, Fin.sum_univ_three] using hω
      unfold collisionKernelB postCollisionV postCollisionVStar dot3 sub3 smul3
      congr 1; simp only [Fin.sum_univ_three]
      linear_combination 2 * ((v 0 - w 0) * ω 0 + (v 1 - w 1) * ω 1 + (v 2 - w 2) * ω 2) * hω'
    have hM_coll : ∀ v w ω, normSq3 ω = 1 →
        unitMaxwellian (postCollisionV v w ω) * unitMaxwellian (postCollisionVStar v w ω) =
          unitMaxwellian v * unitMaxwellian w := by
      intro v w ω hω
      have hen := (elastic_collision_invariants_proof v w ω hω).2.1
      unfold unitMaxwellian
      have : Real.exp (-(normSq3 (postCollisionV v w ω)) / 2) *
          Real.exp (-(normSq3 (postCollisionVStar v w ω)) / 2) =
          Real.exp (-(normSq3 v) / 2) * Real.exp (-(normSq3 w) / 2) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; linarith
      calc (2 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (-(normSq3 (postCollisionV v w ω)) / 2) *
            ((2 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (-(normSq3 (postCollisionVStar v w ω)) / 2))
          = ((2 * Real.pi) ^ (-(3 : ℝ) / 2) * (2 * Real.pi) ^ (-(3 : ℝ) / 2)) *
            (Real.exp (-(normSq3 (postCollisionV v w ω)) / 2) *
              Real.exp (-(normSq3 (postCollisionVStar v w ω)) / 2)) := by ring
        _ = ((2 * Real.pi) ^ (-(3 : ℝ) / 2) * (2 * Real.pi) ^ (-(3 : ℝ) / 2)) *
            (Real.exp (-(normSq3 v) / 2) * Real.exp (-(normSq3 w) / 2)) := by rw [this]
        _ = _ := by ring
    have hpost_neg : ∀ v w ω,
        postCollisionV v w (smul3 (-1) ω) = postCollisionV v w ω ∧
        postCollisionVStar v w (smul3 (-1) ω) = postCollisionVStar v w ω := by
      intro v w ω; constructor <;>
        (ext i; simp only [postCollisionV, postCollisionVStar, dot3, sub3, smul3, Fin.sum_univ_three]; ring)
    have hpost_swap : ∀ v w ω,
        postCollisionV w v (smul3 (-1) ω) = postCollisionVStar v w ω ∧
        postCollisionVStar w v (smul3 (-1) ω) = postCollisionV v w ω := by
      intro v w ω; constructor <;>
        (ext i; simp only [postCollisionV, postCollisionVStar, dot3, sub3, smul3, Fin.sum_univ_three]; ring)
    have hpair_swap : ∀ v w ω, pairDiff χ w v (smul3 (-1) ω) = pairDiff χ v w ω := by
      intro v w ω; unfold pairDiff
      rw [(hpost_swap v w ω).1, (hpost_swap v w ω).2]; ring
    have hpair_coll : ∀ v w ω, normSq3 ω = 1 →
        pairDiff χ (postCollisionV v w ω) (postCollisionVStar v w ω) (smul3 (-1) ω) =
          -(pairDiff χ v w ω) := by
      intro v w ω hω
      have hinv := (elastic_collision_invariants_proof v w ω hω).2.2
      unfold pairDiff
      rw [(hpost_neg _ _ ω).1, (hpost_neg _ _ ω).2, hinv.1, hinv.2.1]; ring
    have hInvProd : ∀ v w ω, normSq3 ω = 1 →
        (r (postCollisionV v w ω) + r (postCollisionVStar v w ω)) *
          (a (postCollisionV v w ω) + a (postCollisionVStar v w ω)) =
          (r v + r w) * (a v + a w) := by
      intro v w ω hω
      have hr0 := (elastic_collision_invariants_proof v w ω hω).2.2.2.2 α_r d_r b_r
      have ha0 := (elastic_collision_invariants_proof v w ω hω).2.2.2.2 α_a d_a b_a
      unfold pairDiff at hr0 ha0
      have hr : r (postCollisionV v w ω) + r (postCollisionVStar v w ω) = r v + r w := by
        dsimp only [r]; linarith
      have ha : a (postCollisionV v w ω) + a (postCollisionVStar v w ω) = a v + a w := by
        dsimp only [a]; linarith
      rw [hr, ha]
    have hAntiEq := antipodalEquiv_measurePreserving μ_S hAnti
    let eSwapAnti : ((Vec3 × Vec3) × Vec3) ≃ᵐ ((Vec3 × Vec3) × Vec3) :=
      (LinearEquiv.prodComm ℝ Vec3 Vec3).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.prodCongr
        (MeasurableEquiv.neg Vec3)
    have hSwapAntiMP : MeasurePreserving eSwapAnti (volume.prod μ_S) (volume.prod μ_S) :=
      swapVelocityEquiv_measurePreserving.prod hAntiEq
    have heSwapAnti_apply : ∀ q : (Vec3 × Vec3) × Vec3,
        eSwapAnti q = ((q.1.2, q.1.1), smul3 (-1) q.2) := by
      intro q
      apply Prod.ext
      · rfl
      · ext i
        change (-q.2) i = smul3 (-1) q.2 i
        simp [smul3]
    -- Derive integrability and equality of swapped terms via `hSwapAntiMP`
    have hInt_rstar_astar : Integrable (fun q : (Vec3 × Vec3) × Vec3 =>
        collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 * unitMaxwellian q.1.2 *
          r q.1.2 * a q.1.2 * pairDiff χ q.1.1 q.1.2 q.2) (volume.prod μ_S) := by
      have hcomp := (hSwapAntiMP.integrable_comp_emb eSwapAnti.measurableEmbedding).mpr hInt_rv_av
      refine hcomp.congr (Filter.Eventually.of_forall fun q => ?_)
      simp only [Function.comp, heSwapAnti_apply]
      change collisionKernelB q.1.2 q.1.1 (smul3 (-1) q.2) * unitMaxwellian q.1.2 *
          unitMaxwellian q.1.1 * r q.1.2 * a q.1.2 * pairDiff χ q.1.2 q.1.1 (smul3 (-1) q.2) =
        collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 * unitMaxwellian q.1.2 *
          r q.1.2 * a q.1.2 * pairDiff χ q.1.1 q.1.2 q.2
      rw [hB_swap, hpair_swap]; ring
    have hInt_rstar_av : Integrable (fun q : (Vec3 × Vec3) × Vec3 =>
        collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 * unitMaxwellian q.1.2 *
          r q.1.2 * a q.1.1 * pairDiff χ q.1.1 q.1.2 q.2) (volume.prod μ_S) := by
      have hcomp := (hSwapAntiMP.integrable_comp_emb eSwapAnti.measurableEmbedding).mpr hInt_rv_astar
      refine hcomp.congr (Filter.Eventually.of_forall fun q => ?_)
      simp only [Function.comp, heSwapAnti_apply]
      change collisionKernelB q.1.2 q.1.1 (smul3 (-1) q.2) * unitMaxwellian q.1.2 *
          unitMaxwellian q.1.1 * r q.1.2 * a q.1.1 * pairDiff χ q.1.2 q.1.1 (smul3 (-1) q.2) =
        collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 * unitMaxwellian q.1.2 *
          r q.1.2 * a q.1.1 * pairDiff χ q.1.1 q.1.2 q.2
      rw [hB_swap, hpair_swap]; ring
    have hEq_diag : (∫ q : (Vec3 × Vec3) × Vec3,
        collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 * unitMaxwellian q.1.2 *
          r q.1.2 * a q.1.2 * pairDiff χ q.1.1 q.1.2 q.2 ∂(volume.prod μ_S)) =
        ∫ q : (Vec3 × Vec3) × Vec3,
          collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 * unitMaxwellian q.1.2 *
            r q.1.1 * a q.1.1 * pairDiff χ q.1.1 q.1.2 q.2 ∂(volume.prod μ_S) := by
      rw [← hSwapAntiMP.integral_comp' (g := fun q : (Vec3 × Vec3) × Vec3 =>
        collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 * unitMaxwellian q.1.2 *
          r q.1.1 * a q.1.1 * pairDiff χ q.1.1 q.1.2 q.2)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
      simp only [heSwapAnti_apply]
      rw [hB_swap, hpair_swap]; ring
    have hEq_cross : (∫ q : (Vec3 × Vec3) × Vec3,
        collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 * unitMaxwellian q.1.2 *
          r q.1.2 * a q.1.1 * pairDiff χ q.1.1 q.1.2 q.2 ∂(volume.prod μ_S)) =
        ∫ q : (Vec3 × Vec3) × Vec3,
          collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 * unitMaxwellian q.1.2 *
            r q.1.1 * a q.1.2 * pairDiff χ q.1.1 q.1.2 q.2 ∂(volume.prod μ_S) := by
      rw [← hSwapAntiMP.integral_comp' (g := fun q : (Vec3 × Vec3) × Vec3 =>
        collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 * unitMaxwellian q.1.2 *
          r q.1.1 * a q.1.2 * pairDiff χ q.1.1 q.1.2 q.2)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
      simp only [heSwapAnti_apply]
      rw [hB_swap, hpair_swap]; ring
    -- Combined invariant product integrand `B M M_* (r + r_*)(a + a_*) Δχ` is integrable and integrates to 0
    have hInt_tot : Integrable (fun q : (Vec3 × Vec3) × Vec3 =>
        collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 * unitMaxwellian q.1.2 *
          ((r q.1.1 + r q.1.2) * (a q.1.1 + a q.1.2)) * pairDiff χ q.1.1 q.1.2 q.2)
        (volume.prod μ_S) := by
      have h12 := hInt_rv_av.add hInt_rstar_astar
      have h34 := hInt_rv_astar.add hInt_rstar_av
      refine (h12.add h34).congr (Filter.Eventually.of_forall fun q => ?_)
      simp only [Pi.add_apply]; dsimp only [r, a]; ring
    have hTot_zero : (∫ q : (Vec3 × Vec3) × Vec3,
        collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 * unitMaxwellian q.1.2 *
          ((r q.1.1 + r q.1.2) * (a q.1.1 + a q.1.2)) * pairDiff χ q.1.1 q.1.2 q.2
        ∂(volume.prod μ_S)) = 0 := by
      have hNegEq : (∫ q : (Vec3 × Vec3) × Vec3,
          collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 * unitMaxwellian q.1.2 *
            ((r q.1.1 + r q.1.2) * (a q.1.1 + a q.1.2)) * pairDiff χ q.1.1 q.1.2 q.2
          ∂(volume.prod μ_S)) =
          -(∫ q : (Vec3 × Vec3) × Vec3,
            collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 * unitMaxwellian q.1.2 *
              ((r q.1.1 + r q.1.2) * (a q.1.1 + a q.1.2)) * pairDiff χ q.1.1 q.1.2 q.2
            ∂(volume.prod μ_S)) := by
        rw [integral_prod_symm _ hInt_tot]
        conv_rhs =>
          rw [← hAntiEq.integral_comp' (g := fun ω => ∫ p : Vec3 × Vec3,
            collisionKernelB p.1 p.2 ω * unitMaxwellian p.1 * unitMaxwellian p.2 *
              ((r p.1 + r p.2) * (a p.1 + a p.2)) * pairDiff χ p.1 p.2 ω)]
        rw [← integral_neg]
        refine integral_congr_ae ?_
        filter_upwards [hUnit] with ω hω
        have hneg : (MeasurableEquiv.neg Vec3) ω = smul3 (-1) ω := by ext i; simp [smul3]
        conv_rhs =>
          rw [hneg, ← (collisionVelocityEquiv_measurePreserving ω hω).integral_comp'
            (g := fun p : Vec3 × Vec3 =>
              collisionKernelB p.1 p.2 (smul3 (-1) ω) * unitMaxwellian p.1 * unitMaxwellian p.2 *
                ((r p.1 + r p.2) * (a p.1 + a p.2)) * pairDiff χ p.1 p.2 (smul3 (-1) ω))]
        rw [← integral_neg]
        refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
        simp only [Homeomorph.toMeasurableEquiv_coe, ContinuousLinearEquiv.coe_toHomeomorph]
        change collisionKernelB p.1 p.2 ω * unitMaxwellian p.1 * unitMaxwellian p.2 *
            ((r p.1 + r p.2) * (a p.1 + a p.2)) * pairDiff χ p.1 p.2 ω =
          -(collisionKernelB (postCollisionV p.1 p.2 ω) (postCollisionVStar p.1 p.2 ω) (smul3 (-1) ω) *
            unitMaxwellian (postCollisionV p.1 p.2 ω) * unitMaxwellian (postCollisionVStar p.1 p.2 ω) *
            ((r (postCollisionV p.1 p.2 ω) + r (postCollisionVStar p.1 p.2 ω)) *
              (a (postCollisionV p.1 p.2 ω) + a (postCollisionVStar p.1 p.2 ω))) *
            pairDiff χ (postCollisionV p.1 p.2 ω) (postCollisionVStar p.1 p.2 ω) (smul3 (-1) ω))
        have hM := hM_coll p.1 p.2 ω hω
        rw [hB_coll p.1 p.2 ω hω, hInvProd p.1 p.2 ω hω, hpair_coll p.1 p.2 ω hω]
        calc collisionKernelB p.1 p.2 ω * unitMaxwellian p.1 * unitMaxwellian p.2 *
              ((r p.1 + r p.2) * (a p.1 + a p.2)) * pairDiff χ p.1 p.2 ω
            = collisionKernelB p.1 p.2 ω * (unitMaxwellian p.1 * unitMaxwellian p.2) *
              ((r p.1 + r p.2) * (a p.1 + a p.2)) * pairDiff χ p.1 p.2 ω := by ring
          _ = collisionKernelB p.1 p.2 ω *
              (unitMaxwellian (postCollisionV p.1 p.2 ω) * unitMaxwellian (postCollisionVStar p.1 p.2 ω)) *
              ((r p.1 + r p.2) * (a p.1 + a p.2)) * pairDiff χ p.1 p.2 ω := by rw [← hM]
          _ = _ := by ring
      linarith
    -- Expand `I_tot = 2 I(r, a) + 2 I(r, a_*) = 0`
    have hExpFun : (fun q : (Vec3 × Vec3) × Vec3 =>
        collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 * unitMaxwellian q.1.2 *
          ((r q.1.1 + r q.1.2) * (a q.1.1 + a q.1.2)) * pairDiff χ q.1.1 q.1.2 q.2) =
        fun q =>
          (collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 * unitMaxwellian q.1.2 *
            r q.1.1 * a q.1.1 * pairDiff χ q.1.1 q.1.2 q.2 +
           collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 * unitMaxwellian q.1.2 *
            r q.1.2 * a q.1.2 * pairDiff χ q.1.1 q.1.2 q.2) +
          (collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 * unitMaxwellian q.1.2 *
            r q.1.1 * a q.1.2 * pairDiff χ q.1.1 q.1.2 q.2 +
           collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 * unitMaxwellian q.1.2 *
            r q.1.2 * a q.1.1 * pairDiff χ q.1.1 q.1.2 q.2) := by
      ext q; ring
    have h12 : Integrable (fun q : (Vec3 × Vec3) × Vec3 =>
        collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 * unitMaxwellian q.1.2 *
          r q.1.1 * a q.1.1 * pairDiff χ q.1.1 q.1.2 q.2 +
        collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 * unitMaxwellian q.1.2 *
          r q.1.2 * a q.1.2 * pairDiff χ q.1.1 q.1.2 q.2) (volume.prod μ_S) :=
      hInt_rv_av.add hInt_rstar_astar
    have h34 : Integrable (fun q : (Vec3 × Vec3) × Vec3 =>
        collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 * unitMaxwellian q.1.2 *
          r q.1.1 * a q.1.2 * pairDiff χ q.1.1 q.1.2 q.2 +
        collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 * unitMaxwellian q.1.2 *
          r q.1.2 * a q.1.1 * pairDiff χ q.1.1 q.1.2 q.2) (volume.prod μ_S) :=
      hInt_rv_astar.add hInt_rstar_av
    rw [hExpFun, integral_add h12 h34, integral_add hInt_rv_av hInt_rstar_astar,
      integral_add hInt_rv_astar hInt_rstar_av, hEq_diag, hEq_cross] at hTot_zero
    have hRHS : (∫ q : (Vec3 × Vec3) × Vec3,
        collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 * unitMaxwellian q.1.2 *
          r q.1.1 * a q.1.1 * (-(pairDiff χ q.1.1 q.1.2 q.2)) ∂(volume.prod μ_S)) =
        -(∫ q : (Vec3 × Vec3) × Vec3,
          collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 * unitMaxwellian q.1.2 *
            r q.1.1 * a q.1.1 * pairDiff χ q.1.1 q.1.2 q.2 ∂(volume.prod μ_S)) := by
      rw [← integral_neg]; congr 1; ext q; ring
    change (∫ q : (Vec3 × Vec3) × Vec3,
        collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 * unitMaxwellian q.1.2 *
          r q.1.1 * a q.1.2 * pairDiff χ q.1.1 q.1.2 q.2 ∂(volume.prod μ_S)) =
      (∫ q : (Vec3 × Vec3) × Vec3,
        collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 * unitMaxwellian q.1.2 *
          r q.1.1 * a q.1.1 * (-(pairDiff χ q.1.1 q.1.2 q.2)) ∂(volume.prod μ_S))
    rw [hRHS]; linarith
  · have hzero : (volume : Measure (Vec3 × Vec3)).prod μ_S = 0 := by
      rw [Measure.prod]; simp [hSF]
    simp [hzero]

end HardSphereFluctuations.Proofs
