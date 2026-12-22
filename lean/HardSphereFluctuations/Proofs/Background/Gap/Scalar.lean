-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Background.CollisionBounds
public import HardSphereFluctuations.Lemma62.AdjointCommon
import HardSphereFluctuations.Lemma62.AdjointOperators_Coer
import HardSphereFluctuations.Lemma62.AdjointOperators_Proj
import HardSphereFluctuations.Lemma62.H2
import HardSphereFluctuations.Lemma62.H2_Basic
import HardSphereFluctuations.Lemma62.H2_LinBoltz
import HardSphereFluctuations.Proofs.Background.Gap.Parseval
import HardSphereFluctuations.Proofs.Background.KernelBounds.Weights
import HardSphereFluctuations.Proofs.CollisionInvariantsAndOperators
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The form of `𝓛` on scalar functions

The substitution `f = √M q` turns `λ f - 𝒦 f` into `√M L q` at every velocity. So `𝓛 𝒫 f = 0`, the form of `𝓛`
sees only `𝒬 f = f - 𝒫 f`, and the gap of `L` applies.
-/

namespace HardSphereFluctuations.Proofs.Background.GapAux

open scoped BigOperators
open MeasureTheory Set
open HardSphereFluctuations.Lemma62
open HardSphereFluctuations.Proofs.Background.KernelBoundsAux (continuous_velFn continuous_sqrtM)

/-! ### The substitution `f = √M q` -/

lemma sqrtM_pos (v : Vec3) : 0 < Real.sqrt (unitMaxwellian v) := H2.hM_pos v

/-- The function `q = f / √M`. -/
noncomputable def relFn (f : Vec3 → ℝ) (v : Vec3) : ℝ := f v / Real.sqrt (unitMaxwellian v)

lemma sqrtM_mul_relFn (f : Vec3 → ℝ) (v : Vec3) :
    Real.sqrt (unitMaxwellian v) * relFn f v = f v :=
  mul_div_cancel₀ _ (sqrtM_pos v).ne'

lemma measurable_relFn (F : VelY ℝ) : Measurable (relFn (velFn F)) :=
  ((continuous_velFn F).div continuous_sqrtM fun v => (sqrtM_pos v).ne').measurable

lemma memLp_velFn (F : VelY ℝ) : MemLp (velFn F) 2 (volume : Measure Vec3) := by
  rw [memLp_two_iff_integrable_sq (continuous_velFn F).aestronglyMeasurable]
  simpa only [Real.norm_eq_abs, sq_abs] using (velFn_sq_integrable F).1

/-- `λ f - 𝒦 f = √M L(f / √M)` at every velocity. -/
lemma sqrtM_mul_linBoltz (F : VelY ℝ) (v : Vec3) :
    Real.sqrt (unitMaxwellian v) * linBoltzOpVel (relFn (velFn F)) v =
      collisionFreq v * velFn F v - kernelOp (velFn F) v := by
  have hhalf : ∀ w : Vec3, unitMaxwellian w ^ ((1 : ℝ) / 2) = Real.sqrt (unitMaxwellian w) :=
    fun w => (Real.sqrt_eq_rpow _).symm
  have hae : ((memLp_velFn F).toLp (velFn F) : Vec3 → ℝ) =ᵐ[volume] velFn F := (memLp_velFn F).coeFn_toLp
  have hrep : ((memLp_velFn F).toLp (velFn F) : Vec3 → ℝ) =ᵐ[volume]
      fun w => unitMaxwellian w ^ ((1 : ℝ) / 2) * relFn (velFn F) w := by
    filter_upwards [hae] with w hw
    rw [hw, hhalf, sqrtM_mul_relFn]
  have hint : (∫ w : Vec3, carlemanKernel 1 v w * ((memLp_velFn F).toLp (velFn F) : Vec3 → ℝ) w) =
      kernelOp (velFn F) v := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with w hw
    rw [hw, smul_eq_mul]
  have hinv : Real.sqrt (unitMaxwellian v) * unitMaxwellian v ^ (-((1 : ℝ) / 2)) = 1 := by
    rw [← hhalf, ← Real.rpow_add (H2.M_pos v), add_neg_cancel, Real.rpow_zero]
  rw [H2.linBoltzOpVel_eq zero_lt_one one_lt_two _ (measurable_relFn F) hrep v, hint]
  linear_combination collisionFreq v * sqrtM_mul_relFn (velFn F) v - kernelOp (velFn F) v * hinv

/-! ### The projection -/

lemma relFn_mul_basis (f : Vec3 → ℝ) (i : Fin 5) (w : Vec3) :
    relFn f w * (invBasis i w * unitMaxwellian w) = invMode i w • f w := by
  have h1 := sqrtM_mul_relFn f w
  have h2 : Real.sqrt (unitMaxwellian w) ^ 2 = unitMaxwellian w := H2.hM_sq w
  rw [invMode, smul_eq_mul]
  linear_combination (-(relFn f w * invBasis i w)) * h2 +
    Real.sqrt (unitMaxwellian w) * invBasis i w * h1

/-- `𝒫 f = √M P(f / √M)`. -/
lemma invProj_eq (f : Vec3 → ℝ) (v : Vec3) :
    invProj f v = Real.sqrt (unitMaxwellian v) * projInvariants (relFn f) v := by
  rw [H2.projInvariants_eq, invProj, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [relFn_mul_basis]
  rw [smul_eq_mul, invMode]
  ring

lemma relFn_invProj (f : Vec3 → ℝ) : relFn (invProj f) = projInvariants (relFn f) := by
  funext v
  rw [relFn, invProj_eq, mul_div_cancel_left₀ _ (sqrtM_pos v).ne']

/-- `P(f / √M - P(f / √M)) = 0`. -/
lemma proj_relFn_sub (F : VelY ℝ) (v : Vec3) :
    projInvariants (relFn (fun w => velFn F w - invProj (velFn F) w)) v = 0 := by
  have h : relFn (fun w => velFn F w - invProj (velFn F) w) = projOrth (relFn (velFn F)) := by
    funext w
    rw [projOrth, ← relFn_invProj]
    exact sub_div _ _ _
  rw [h]
  refine Operators.proj_projOrth (fun i => ?_) v
  simp only [relFn_mul_basis]
  exact (invMode_smul_integrable F i).1

lemma sphere_normSq (ω : UnitSphere3) : normSq3 (WithLp.ofLp ω.1) = 1 := by
  have h1 : ‖ω.1‖ = 1 := mem_sphere_zero_iff_norm.mp ω.2
  have h2 := EuclideanSpace.norm_sq_eq ω.1
  rw [h1] at h2
  simp only [normSq3, dot3]
  simp only [Real.norm_eq_abs, sq_abs, one_pow] at h2
  rw [h2]
  exact Finset.sum_congr rfl fun i _ => (sq _).symm

/-- `L P q = 0` at every velocity. -/
lemma linBoltz_proj (q : Vec3 → ℝ) (v : Vec3) : linBoltzOpVel (projInvariants q) v = 0 := by
  unfold linBoltzOpVel
  simp only [Operators.pairDiff_proj q v _ _ (sphere_normSq _), mul_zero, integral_zero, neg_zero]

/-- `𝓛 𝒫 f = 0` at every velocity. -/
lemma form_invProj {F G : VelY ℝ} (hG : ∀ v, velFn G v = invProj (velFn F) v) (v : Vec3) :
    collisionFreq v * velFn G v - kernelOp (velFn G) v = 0 := by
  have h : velFn G = invProj (velFn F) := funext hG
  rw [← sqrtM_mul_linBoltz, h, relFn_invProj, linBoltz_proj, mul_zero]

/-! ### Symmetry of `𝒦` -/

/-- `∫ f 𝒦 g = ∫ g 𝒦 f` for `f`, `g` in `Y`. -/
lemma kernelOp_symm (F G : VelY ℝ) :
    ∫ v : Vec3, velFn F v * kernelOp (velFn G) v = ∫ v : Vec3, velFn G v * kernelOp (velFn F) v := by
  obtain ⟨K, _, _, _, _, _, hK, hsymm, _⟩ :=
    HardSphereFluctuations.Proofs.concrete_hard_sphere_L2_operators_proof 1 zero_lt_one one_lt_two
  have hrep : ∀ F : VelY ℝ, (K ((memLp_velFn F).toLp (velFn F)) : Vec3 → ℝ) =ᵐ[volume]
      kernelOp (velFn F) := fun F => by
    filter_upwards [hK ((memLp_velFn F).toLp (velFn F))] with v hv
    rw [hv]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_velFn F).coeFn_toLp] with w hw
    rw [hw, smul_eq_mul]
  have h := hsymm rfl ((memLp_velFn F).toLp (velFn F)) ((memLp_velFn G).toLp (velFn G))
  rw [L2.inner_def, L2.inner_def] at h
  have h1 : (∫ v : Vec3, velFn G v * kernelOp (velFn F) v) = ∫ v : Vec3,
      inner ℝ ((K ((memLp_velFn F).toLp (velFn F)) : Vec3 → ℝ) v)
        (((memLp_velFn G).toLp (velFn G) : Vec3 → ℝ) v) := by
    refine integral_congr_ae ?_
    filter_upwards [hrep F, (memLp_velFn G).coeFn_toLp] with v h2 h3
    simp only [h2, h3, RCLike.inner_apply, conj_trivial]
  have h2 : (∫ v : Vec3, velFn F v * kernelOp (velFn G) v) = ∫ v : Vec3,
      inner ℝ (((memLp_velFn F).toLp (velFn F) : Vec3 → ℝ) v)
        ((K ((memLp_velFn G).toLp (velFn G)) : Vec3 → ℝ) v) := by
    refine integral_congr_ae ?_
    filter_upwards [hrep G, (memLp_velFn F).coeFn_toLp] with v h2 h3
    simp only [h2, h3, RCLike.inner_apply, conj_trivial]
    ring
  rw [h1, h2, h]

/-! ### The form -/

lemma integrable_mul_velFn (F G : VelY ℝ) : Integrable (fun v => velFn F v * velFn G v) :=
  (integrable_inner_velFn F G).congr (ae_of_all _ fun v => by
    simp only [RCLike.inner_apply, conj_trivial]; ring)

lemma integrable_freq_mul_velFn (F G : VelY ℝ) :
    Integrable (fun v => collisionFreq v * (velFn F v * velFn G v)) :=
  (integrable_freq_inner_velFn F G).congr (ae_of_all _ fun v => by
    simp only [RCLike.inner_apply, conj_trivial]; ring)

lemma integrable_mul_kernelOp (F G : VelY ℝ) :
    Integrable (fun v => velFn F v * kernelOp (velFn G) v) := by
  obtain ⟨K, hK, -⟩ := kernelOp_on_Y (H := ℝ)
  simpa only [hK] using integrable_mul_velFn F (K G)

lemma form_eq (F G : VelY ℝ) (v : Vec3) :
    velFn F v * (collisionFreq v * velFn G v - kernelOp (velFn G) v) =
      collisionFreq v * (velFn F v * velFn G v) - velFn F v * kernelOp (velFn G) v := by ring

lemma form_integrable (F G : VelY ℝ) :
    Integrable (fun v => velFn F v * (collisionFreq v * velFn G v - kernelOp (velFn G) v)) := by
  simp only [form_eq]
  exact (integrable_freq_mul_velFn F G).sub (integrable_mul_kernelOp F G)

lemma form_integral (F G : VelY ℝ) :
    ∫ v : Vec3, velFn F v * (collisionFreq v * velFn G v - kernelOp (velFn G) v) =
      (∫ v : Vec3, collisionFreq v * (velFn F v * velFn G v)) -
        ∫ v : Vec3, velFn F v * kernelOp (velFn G) v := by
  simp only [form_eq]
  exact integral_sub (integrable_freq_mul_velFn F G) (integrable_mul_kernelOp F G)

/-- The form `∫ f 𝓛 g` is symmetric on `Y`. -/
lemma form_symm (F G : VelY ℝ) :
    ∫ v : Vec3, velFn F v * (collisionFreq v * velFn G v - kernelOp (velFn G) v) =
      ∫ v : Vec3, velFn G v * (collisionFreq v * velFn F v - kernelOp (velFn F) v) := by
  rw [form_integral, form_integral, kernelOp_symm F G]
  simp only [mul_comm (velFn F _) (velFn G _)]

lemma kernelOp_sub (F G : VelY ℝ) (v : Vec3) :
    kernelOp (velFn (F - G)) v = kernelOp (velFn F) v - kernelOp (velFn G) v := by
  obtain ⟨K, hK, -⟩ := kernelOp_on_Y (H := ℝ)
  rw [← hK, ← hK, ← hK, map_sub, velFn_sub]

/-- The form does not see the invariant part: `∫ f 𝓛 f = ∫ 𝒬f 𝓛 𝒬f`. -/
lemma form_reduce {F G : VelY ℝ} (hG : ∀ v, velFn G v = invProj (velFn F) v) :
    ∫ v : Vec3, velFn F v * (collisionFreq v * velFn F v - kernelOp (velFn F) v) =
      ∫ v : Vec3, velFn (F - G) v *
        (collisionFreq v * velFn (F - G) v - kernelOp (velFn (F - G)) v) := by
  have h0 := form_invProj hG
  have hL : ∀ v, collisionFreq v * velFn (F - G) v - kernelOp (velFn (F - G)) v =
      collisionFreq v * velFn F v - kernelOp (velFn F) v := fun v => by
    rw [kernelOp_sub, velFn_sub]
    linear_combination -(h0 v)
  have hzero : ∫ v : Vec3, velFn G v * (collisionFreq v * velFn F v - kernelOp (velFn F) v) = 0 := by
    rw [form_symm G F]
    simp only [h0, mul_zero, integral_zero]
  have hsplit : ∀ v, velFn (F - G) v * (collisionFreq v * velFn F v - kernelOp (velFn F) v) =
      velFn F v * (collisionFreq v * velFn F v - kernelOp (velFn F) v) -
        velFn G v * (collisionFreq v * velFn F v - kernelOp (velFn F) v) := fun v => by
    rw [velFn_sub]; ring
  simp only [hL, hsplit]
  rw [integral_sub (form_integrable F F) (form_integrable G F), hzero, sub_zero]

/-- The gap of `L` for `f = √M q` with `P q = 0`. -/
lemma form_coercive : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ F : VelY ℝ,
    (∀ v, projInvariants (relFn (velFn F)) v = 0) →
    c₀ * normXlSq (velFn F) ≤
      ∫ v : Vec3, velFn F v * (collisionFreq v * velFn F v - kernelOp (velFn F) v) := by
  obtain ⟨c₀, hc₀, hgap⟩ := H2.collision_operator_HM_coercive
  refine ⟨c₀, hc₀, fun F hF => ?_⟩
  have hsq : ∀ v, Real.sqrt (unitMaxwellian v) ^ 2 = unitMaxwellian v := fun v => H2.hM_sq v
  have hq : ∀ v, collisionFreq v * unitMaxwellian v * relFn (velFn F) v ^ 2 =
      collisionFreq v * ‖velFn F v‖ ^ 2 := fun v => by
    rw [Real.norm_eq_abs, sq_abs]
    linear_combination (-(collisionFreq v * relFn (velFn F) v ^ 2)) * hsq v +
      collisionFreq v * (Real.sqrt (unitMaxwellian v) * relFn (velFn F) v + velFn F v) *
        sqrtM_mul_relFn (velFn F) v
  have hform : ∀ v, unitMaxwellian v * linBoltzOpVel (relFn (velFn F)) v * relFn (velFn F) v =
      velFn F v * (collisionFreq v * velFn F v - kernelOp (velFn F) v) := fun v => by
    rw [← sqrtM_mul_linBoltz]
    linear_combination (-(linBoltzOpVel (relFn (velFn F)) v * relFn (velFn F) v)) * hsq v +
      Real.sqrt (unitMaxwellian v) * linBoltzOpVel (relFn (velFn F)) v *
        sqrtM_mul_relFn (velFn F) v
  have h := hgap (relFn (velFn F)) (measurable_relFn F)
    (by simpa only [hq] using (velFn_sq_integrable F).2) hF
  simpa only [velVNormSq, normXlSq, hq, hform] using h

end HardSphereFluctuations.Proofs.Background.GapAux
