-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.Cutoff
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Fields, weights and the operators of the comparison

A field is a function of `(t, x, v)`. The weight on `[0, T]` is `e^{λ t} e^{-α(t) |v|²}` with the decreasing exponent
`α(t) = 1/5 - t / (10 T)`, which lies in `[1/10, 1/5]`. The factor `e^{λ t}` makes the linear terms small on the
whole interval, so one fixed point gives the solution on `[0, T]`.
-/

namespace HardSphereFluctuations.Proofs.Cutoff

open scoped BigOperators
open MeasureTheory Set

/-! ### The bilinear collision integral -/

/-- Integrand of `𝒬(f, g)(v)`: `B (f(v') g(v_*') - f(v) g(v_*))`. For `f = g` it is `collisionIntegrand f`. -/
noncomputable def pairIntegrand (f g : Vec3 → ℝ) (v : Vec3) (p : Vec3 × UnitSphere3) : ℝ :=
  collisionKernelB v p.1 (WithLp.ofLp p.2.1) *
    (f (postCollisionV v p.1 (WithLp.ofLp p.2.1)) * g (postCollisionVStar v p.1 (WithLp.ofLp p.2.1)) -
      f v * g p.1)

/-- The bilinear collision integral `𝒬(f, g)(v) = ∫ B (f' g_*' - f g_*) dv_* dω`. -/
noncomputable def pairIntegral (f g : Vec3 → ℝ) (v : Vec3) : ℝ :=
  ∫ p : Vec3 × UnitSphere3, pairIntegrand f g v p ∂((volume : Measure Vec3).prod sphereMeasure3)

lemma collisionIntegrand_eq (f : Vec3 → ℝ) : collisionIntegrand f = pairIntegrand f f := rfl

lemma collisionIntegral_eq (f : Vec3 → ℝ) : collisionIntegral f = pairIntegral f f := rfl

/-! ### Fields with a continuous space derivative -/

/-- Functions of `(t, x, v)`. -/
abbrev Field := ℝ → Vec3 → Vec3 → ℝ

/-- The field is jointly continuous on `[0, T] × ℝ³ × ℝ³`. -/
def JointCont (T : ℝ) (f : Field) : Prop :=
  ContinuousOn (fun q : ℝ × Vec3 × Vec3 => f q.1 q.2.1 q.2.2) (Icc 0 T ×ˢ univ)

/-- A field is continuous in the velocity at a fixed time and point. -/
lemma JointCont.continuous_velocity {T : ℝ} {f : Field} (hf : JointCont T f) {t : ℝ} (ht : t ∈ Icc 0 T)
    (x : Vec3) : Continuous (f t x) :=
  ContinuousOn.comp_continuous (f := fun v : Vec3 => ((t, x, v) : ℝ × Vec3 × Vec3)) hf (by fun_prop)
    fun _ => ⟨ht, mem_univ _⟩

/-- The field `f` is jointly continuous on `[0, T] × ℝ³ × ℝ³` together with its partial derivatives `df i` in
`x_i`. -/
structure IsSpaceC1 (T : ℝ) (f : Field) (df : Fin 3 → Field) : Prop where
  cont : JointCont T f
  cont_grad : ∀ i, JointCont T (df i)
  hasGrad : ∀ t ∈ Icc 0 T, ∀ x v : Vec3, HasFDerivAt (fun y => f t y v)
    (∑ i : Fin 3, df i t x v • (ContinuousLinearMap.proj i : Vec3 →L[ℝ] ℝ)) x

/-! ### Gaussian weights -/

/-- The Gaussian `e^{-α |v|²}`. -/
noncomputable def gauss (α : ℝ) (v : Vec3) : ℝ := Real.exp (-(α * normSq3 v))

/-- The decreasing exponent `α(t) = 1/5 - t / (10 T)`. -/
noncomputable def expo (T t : ℝ) : ℝ := 1 / 5 - t / (10 * T)

/-- The weight `e^{λ t} e^{-α(t) |v|²}`. -/
noncomputable def wt (T lam t : ℝ) (v : Vec3) : ℝ := Real.exp (lam * t) * gauss (expo T t) v

lemma gauss_pos (α : ℝ) (v : Vec3) : 0 < gauss α v := Real.exp_pos _

lemma wt_pos (T lam t : ℝ) (v : Vec3) : 0 < wt T lam t v := mul_pos (Real.exp_pos _) (gauss_pos _ _)

lemma normSq3_nonneg (v : Vec3) : 0 ≤ normSq3 v := by
  unfold normSq3 dot3
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

lemma weightM_pos (v : Vec3) : 0 < weightM v := Real.sqrt_pos.mpr (by linarith [normSq3_nonneg v])

lemma gauss_anti {α β : ℝ} (h : α ≤ β) (v : Vec3) : gauss β v ≤ gauss α v :=
  Real.exp_le_exp.mpr (by nlinarith [normSq3_nonneg v])

lemma expo_mem {T t : ℝ} (hT : 0 < T) (ht : t ∈ Icc 0 T) : 1 / 10 ≤ expo T t ∧ expo T t ≤ 1 / 5 := by
  have h1 : 0 ≤ t / (10 * T) := div_nonneg ht.1 (by positivity)
  have h2 : t / (10 * T) ≤ 1 / 10 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [ht.2]
  unfold expo
  constructor <;> linarith

/-- On `[0, T]` the weight lies between `e^{-|v|²/5}` and `e^{λ T} e^{-|v|²/10}`. -/
lemma gauss_le_wt {T lam t : ℝ} (hT : 0 < T) (hlam : 0 ≤ lam) (ht : t ∈ Icc 0 T) (v : Vec3) :
    gauss (1 / 5) v ≤ wt T lam t v := by
  have h1 := gauss_anti (expo_mem hT ht).2 v
  have h2 : 1 ≤ Real.exp (lam * t) := Real.one_le_exp (mul_nonneg hlam ht.1)
  calc gauss (1 / 5) v ≤ 1 * gauss (expo T t) v := by rw [one_mul]; exact h1
    _ ≤ _ := mul_le_mul_of_nonneg_right h2 (gauss_pos _ _).le

lemma wt_le_gauss {T lam t : ℝ} (hT : 0 < T) (hlam : 0 ≤ lam) (ht : t ∈ Icc 0 T) (v : Vec3) :
    wt T lam t v ≤ Real.exp (lam * T) * gauss (1 / 10) v :=
  mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hlam)) (gauss_anti (expo_mem hT ht).1 v)
    (gauss_pos _ _).le (Real.exp_pos _).le

lemma gauss_le_one {α : ℝ} (hα : 0 ≤ α) (v : Vec3) : gauss α v ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hα (normSq3_nonneg v)))

/-! ### The transport integral -/

/-- The transport integral `∫_0^t S(s, x - (t - s) v / κ, v) ds`: the solution of `∂_t u + κ⁻¹ v · ∇u = S` with
`u(0) = 0`. -/
noncomputable def duhamel (κ : ℝ) (S : Field) : Field := fun t x v =>
  ∫ s in (0 : ℝ)..t, S s (x - ((t - s) / κ) • v) v

/-! ### The equation of the difference -/

/-- The right side of the equation of `h = F_R - H`:
`κ⁻² (𝒬(H, h) + 𝒬(h, H) + 𝒬(h, h)) + S`. -/
noncomputable def src (κ : ℝ) (H S h : Field) : Field := fun t x v =>
  (κ ^ 2)⁻¹ * (pairIntegral (H t x) (h t x) v + pairIntegral (h t x) (H t x) v +
    pairIntegral (h t x) (h t x) v) + S t x v

/-- The derivative of `src` in `x_i`. -/
noncomputable def dsrc (κ : ℝ) (H : Field) (dH dS : Fin 3 → Field) (h : Field) (dh : Fin 3 → Field)
    (i : Fin 3) : Field := fun t x v =>
  (κ ^ 2)⁻¹ * ((pairIntegral (dH i t x) (h t x) v + pairIntegral (H t x) (dh i t x) v) +
    (pairIntegral (dh i t x) (H t x) v + pairIntegral (h t x) (dH i t x) v) +
    (pairIntegral (dh i t x) (h t x) v + pairIntegral (h t x) (dh i t x) v)) + dS i t x v

/-- The residual of `ρ_R F`, with the sign of a source:
`S = κ⁻² (χ² - χ) 𝒞(F, F) - κ⁻¹ (v · ∇χ) F` for the cutoff `χ`. -/
noncomputable def cutResidual (κ : ℝ) (χ : Vec3 → ℝ) (F : Field) : Field := fun t x v =>
  (κ ^ 2)⁻¹ * ((χ x ^ 2 - χ x) * collisionIntegral (F t x) v) -
    κ⁻¹ * dot3 v (gradScalar3D χ x) * F t x v

end HardSphereFluctuations.Proofs.Cutoff
