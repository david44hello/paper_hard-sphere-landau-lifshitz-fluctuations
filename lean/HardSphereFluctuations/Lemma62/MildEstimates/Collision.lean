-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.MildEstimates.Gradient
public import HardSphereFluctuations.Lemma62.AdjointMildSeries
public import HardSphereFluctuations.Lemma62.H3_Collision
import HardSphereFluctuations.Proofs.CarlemanCollisionIdentity
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

@[expose] public section

/-!
# One collision: pointwise bounds, continuity and gradient

The collision integral is split into the direction integral `colJ` and the velocity integral. Energy
conservation bounds the integrand by a Gaussian in `v_*`, uniformly in `x`. This gives the pointwise
bound, joint continuity (also in a parameter such as time) and the product rule for the gradient.
-/

namespace HardSphereFluctuations.Lemma62.MildEvolution.MildEstimatesAux

open scoped BigOperators
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62

attribute [local instance] H3.sphere_finite

/-! ### Velocity estimates -/

lemma continuous_nsq : Continuous normSq3 := by
  unfold normSq3 dot3
  fun_prop

lemma continuous_nrm : Continuous norm3 := Real.continuous_sqrt.comp continuous_nsq

lemma nrm_nonneg (v : Vec3) : 0 ≤ norm3 v := Real.sqrt_nonneg _

lemma nsq_nonneg (v : Vec3) : 0 ≤ normSq3 v := Spaces.normSq3_nonneg v

lemma nrm_sq (v : Vec3) : norm3 v ^ 2 = normSq3 v := Real.sq_sqrt (nsq_nonneg v)

/-- Elastic energy conservation. -/
lemma energy_conserved (v w ω : Vec3) (hω : normSq3 ω = 1) :
    normSq3 (postCollisionV v w ω) + normSq3 (postCollisionVStar v w ω) =
      normSq3 v + normSq3 w := by
  simp only [normSq3, dot3, postCollisionV, postCollisionVStar, sub3, Fin.sum_univ_three] at hω ⊢
  linear_combination
    2 * ((v 0 - w 0) * ω 0 + (v 1 - w 1) * ω 1 + (v 2 - w 2) * ω 2) ^ 2 * hω

lemma nrm_sub_le (v w : Vec3) : norm3 (sub3 v w) ≤ 2 * ((1 + norm3 v) * (1 + norm3 w)) := by
  have hv := nrm_nonneg v
  have hw := nrm_nonneg w
  have hsq : normSq3 (sub3 v w) ≤ 2 * normSq3 v + 2 * normSq3 w := by
    simp only [normSq3, dot3, sub3, Fin.sum_univ_three]
    nlinarith [sq_nonneg (v 0 + w 0), sq_nonneg (v 1 + w 1), sq_nonneg (v 2 + w 2)]
  have hvw := mul_nonneg hv hw
  have hle : norm3 (sub3 v w) ≤ 2 * (norm3 v + norm3 w) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [nrm_sq v, nrm_sq w, sq_nonneg (norm3 v), sq_nonneg (norm3 w)]
  nlinarith

/-- One factor of the speed costs `1 + Δ^{-1/2}` and the exponent loss `Δ`. -/
lemma one_add_nrm_le {Δ : ℝ} (hΔ : 0 < Δ) (v : Vec3) :
    1 + norm3 v ≤ (1 + (Real.sqrt Δ)⁻¹) * Real.exp (Δ * normSq3 v) := by
  have hs : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hΔ
  have h1 : 1 ≤ Real.exp (Δ * normSq3 v) :=
    Real.one_le_exp (mul_nonneg hΔ.le (nsq_nonneg v))
  have h2 : Real.sqrt Δ * norm3 v ≤ Real.exp (Δ * normSq3 v) := by
    have h3 := Real.add_one_le_exp (Δ * normSq3 v)
    have h4 : (Real.sqrt Δ * norm3 v) ^ 2 = Δ * normSq3 v := by
      rw [mul_pow, Real.sq_sqrt hΔ.le, nrm_sq]
    nlinarith [sq_nonneg (Real.sqrt Δ * norm3 v - 1)]
  have h5 : norm3 v ≤ (Real.sqrt Δ)⁻¹ * Real.exp (Δ * normSq3 v) := by
    rw [inv_mul_eq_div, le_div_iff₀ hs]
    linarith
  linarith

lemma integrable_gauss {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : Vec3 => Real.exp (-(c * normSq3 x))) volume := by
  have h1D : Integrable (fun u : ℝ => Real.exp (-(c * u ^ 2))) volume := by
    simpa [neg_mul] using integrable_exp_neg_mul_sq hc
  have hprod := Integrable.fintype_prod (f := fun (_ : Fin 3) (u : ℝ) => Real.exp (-(c * u ^ 2)))
    (fun _ => h1D)
  refine hprod.congr (ae_of_all _ fun x => ?_)
  simp only [normSq3, dot3, Fin.prod_univ_three, Fin.sum_univ_three]
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- The dominating function `(1 + |w|) e^{-|w|²/8}` in the velocity of the partner. -/
noncomputable def speedGauss (w : Vec3) : ℝ := (1 + norm3 w) * Real.exp (-(normSq3 w / 8))

lemma speedGauss_nonneg (w : Vec3) : 0 ≤ speedGauss w :=
  mul_nonneg (by linarith [nrm_nonneg w]) (Real.exp_pos _).le

lemma integrable_speedGauss : Integrable speedGauss volume := by
  have hcont : Continuous speedGauss :=
    (continuous_const.add continuous_nrm).mul
      (Real.continuous_exp.comp (continuous_nsq.div_const 8).neg)
  refine ((integrable_gauss (c := 1 / 16) (by norm_num)).const_mul
    (1 + (Real.sqrt (1 / 16))⁻¹)).mono' hcont.aestronglyMeasurable (ae_of_all _ fun w => ?_)
  rw [Real.norm_of_nonneg (speedGauss_nonneg w)]
  have h1 := mul_le_mul_of_nonneg_right (one_add_nrm_le (Δ := 1 / 16) (by norm_num) w)
    (Real.exp_pos (-(normSq3 w / 8))).le
  refine h1.trans (le_of_eq ?_)
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

lemma halfMaxwellian_le_exp (w : Vec3) : halfMaxwellian w ≤ Real.exp (-(normSq3 w / 4)) := by
  refine Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le, ?_⟩
  rw [← Real.exp_nat_mul]
  unfold unitMaxwellian
  refine (mul_le_of_le_one_left (Real.exp_pos _).le H3.maxwellian_const_le_one).trans (le_of_eq ?_)
  congr 1
  push_cast
  ring

/-! ### Continuity of the ingredients -/

section Ingredients

variable {Z : Type*} [TopologicalSpace Z] {v w ω : Z → Vec3}

lemma continuous_kernelB (hv : Continuous v) (hw : Continuous w) (hω : Continuous ω) :
    Continuous fun z => collisionKernelB (v z) (w z) (ω z) := by
  unfold collisionKernelB dot3 sub3
  fun_prop

lemma continuous_postV (hv : Continuous v) (hw : Continuous w) (hω : Continuous ω) :
    Continuous fun z => postCollisionV (v z) (w z) (ω z) := by
  unfold postCollisionV dot3 sub3
  fun_prop

lemma continuous_postVStar (hv : Continuous v) (hw : Continuous w) (hω : Continuous ω) :
    Continuous fun z => postCollisionVStar (v z) (w z) (ω z) := by
  unfold postCollisionVStar dot3 sub3
  fun_prop

lemma continuous_pairDiff {h : Z → Vec3 → ℝ} (hh : Continuous (Function.uncurry h))
    (hv : Continuous v) (hw : Continuous w) (hω : Continuous ω) :
    Continuous fun z => pairDiff (h z) (v z) (w z) (ω z) := by
  unfold pairDiff
  exact (((hh.comp (continuous_id.prodMk (continuous_postV hv hw hω))).add
    (hh.comp (continuous_id.prodMk (continuous_postVStar hv hw hω)))).sub
      (hh.comp (continuous_id.prodMk hv))).sub (hh.comp (continuous_id.prodMk hw))

end Ingredients

lemma continuous_sphere_coe : Continuous fun ω : UnitSphere3 => (WithLp.ofLp ω.1 : Vec3) :=
  (PiLp.continuous_ofLp 2 _).comp continuous_subtype_val

/-! ### The collision integrand and its direction integral -/

/-- The integrand of the collision operator. -/
noncomputable def colI (F h : Vec3 → Vec3 → ℝ) (x v w : Vec3) (ω : UnitSphere3) : ℝ :=
  collisionKernelB v w (WithLp.ofLp ω.1) * F x w * pairDiff (h x) v w (WithLp.ofLp ω.1)

/-- The integral over the scattering direction. -/
noncomputable def colJ (F h : Vec3 → Vec3 → ℝ) (x v w : Vec3) : ℝ :=
  ∫ ω : UnitSphere3, colI F h x v w ω ∂sphereMeasure3

lemma adjointCollision_eq (F h : Vec3 → Vec3 → ℝ) (x v : Vec3) :
    adjointCollision F h x v = ∫ w : Vec3, colJ F h x v w := rfl

/-- Continuity and Gaussian bounds of the two arguments of the collision operator. -/
structure ColHyp (A a M : ℝ) (F h : Vec3 → Vec3 → ℝ) : Prop where
  hA : 0 ≤ A
  ha : 0 ≤ a
  ha8 : a ≤ 1 / 8
  hM : 0 ≤ M
  contF : Continuous (Function.uncurry F)
  conth : Continuous (Function.uncurry h)
  boundF : ∀ x v, |F x v| ≤ A * halfMaxwellian v
  boundh : ∀ x v, |h x v| ≤ M * Real.exp (a * normSq3 v)

/-- Bound of the integrand without the kernel. -/
noncomputable def colK (A a M : ℝ) (v w : Vec3) : ℝ :=
  A * halfMaxwellian w * (4 * (M * (Real.exp (a * normSq3 v) * Real.exp (a * normSq3 w))))

/-- The velocity factor in the bound of one collision. -/
noncomputable def colN (A a M : ℝ) (v : Vec3) : ℝ :=
  8 * Real.pi * A * M * Real.exp (a * normSq3 v) * (1 + norm3 v)

section Bounds

variable {A a M : ℝ} {F h : Vec3 → Vec3 → ℝ}

lemma abs_pairDiff_le (H : ColHyp A a M F h) (x v w ω : Vec3) (hω : normSq3 ω = 1) :
    |pairDiff (h x) v w ω| ≤ 4 * (M * (Real.exp (a * normSq3 v) * Real.exp (a * normSq3 w))) := by
  have hE := energy_conserved v w ω hω
  have hterm : ∀ u : Vec3, normSq3 u ≤ normSq3 v + normSq3 w →
      |h x u| ≤ M * (Real.exp (a * normSq3 v) * Real.exp (a * normSq3 w)) := by
    intro u hu
    refine (H.boundh x u).trans (mul_le_mul_of_nonneg_left ?_ H.hM)
    rw [← Real.exp_add, ← mul_add]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu H.ha)
  have h1 := abs_le.mp (hterm (postCollisionV v w ω)
    (by linarith [nsq_nonneg (postCollisionVStar v w ω)]))
  have h2 := abs_le.mp (hterm (postCollisionVStar v w ω)
    (by linarith [nsq_nonneg (postCollisionV v w ω)]))
  have h3 := abs_le.mp (hterm v (by linarith [nsq_nonneg w]))
  have h4 := abs_le.mp (hterm w (by linarith [nsq_nonneg v]))
  unfold pairDiff
  exact abs_le.mpr ⟨by linarith [h1.1, h2.1, h3.2, h4.2], by linarith [h1.2, h2.2, h3.1, h4.1]⟩

lemma abs_colI_le (H : ColHyp A a M F h) (x v w : Vec3) (ω : UnitSphere3) :
    |colI F h x v w ω| ≤ collisionKernelB v w (WithLp.ofLp ω.1) * colK A a M v w := by
  have hB : 0 ≤ collisionKernelB v w (WithLp.ofLp ω.1) := le_max_left 0 _
  unfold colI colK
  rw [abs_mul, abs_mul, abs_of_nonneg hB, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (H.boundF x w) (abs_pairDiff_le H x v w _ (H3.sphere_normSq ω))
      (abs_nonneg _) (mul_nonneg H.hA (Spaces.halfMaxwellian_pos w).le)) hB

lemma continuous_colI_sphere (H : ColHyp A a M F h) (x v w : Vec3) :
    Continuous (colI F h x v w) := by
  unfold colI
  refine ((continuous_kernelB continuous_const continuous_const continuous_sphere_coe).mul
    continuous_const).mul (continuous_pairDiff ?_ continuous_const continuous_const
      continuous_sphere_coe)
  exact H.conth.comp (continuous_const.prodMk continuous_snd)

lemma integrable_kernelB (v w : Vec3) :
    Integrable (fun ω : UnitSphere3 => collisionKernelB v w (WithLp.ofLp ω.1)) sphereMeasure3 :=
  (continuous_kernelB continuous_const continuous_const
    continuous_sphere_coe).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma integrable_colI (H : ColHyp A a M F h) (x v w : Vec3) :
    Integrable (colI F h x v w) sphereMeasure3 :=
  (continuous_colI_sphere H x v w).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

lemma colK_nonneg (hA : 0 ≤ A) (hM : 0 ≤ M) (v w : Vec3) : 0 ≤ colK A a M v w := by
  have := (Spaces.halfMaxwellian_pos w).le
  unfold colK
  positivity

lemma colN_nonneg (hA : 0 ≤ A) (hM : 0 ≤ M) (v : Vec3) : 0 ≤ colN A a M v := by
  have := nrm_nonneg v
  have := Real.pi_pos
  unfold colN
  positivity

lemma colK_le (hA : 0 ≤ A) (hM : 0 ≤ M) (ha8 : a ≤ 1 / 8) (v w : Vec3) :
    colK A a M v w ≤ 4 * A * M * Real.exp (a * normSq3 v) * Real.exp (-(normSq3 w / 8)) := by
  have hg : halfMaxwellian w * Real.exp (a * normSq3 w) ≤ Real.exp (-(normSq3 w / 8)) := by
    refine (mul_le_mul_of_nonneg_right (halfMaxwellian_le_exp w) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    nlinarith [mul_le_mul_of_nonneg_right ha8 (nsq_nonneg w)]
  calc colK A a M v w = 4 * A * M * Real.exp (a * normSq3 v) *
        (halfMaxwellian w * Real.exp (a * normSq3 w)) := by unfold colK; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hg (by positivity)

lemma integral_kernelB_mul_colK_le (hA : 0 ≤ A) (hM : 0 ≤ M) (ha8 : a ≤ 1 / 8) (v w : Vec3) :
    ∫ ω : UnitSphere3, collisionKernelB v w (WithLp.ofLp ω.1) * colK A a M v w ∂sphereMeasure3 ≤
      colN A a M v * speedGauss w := by
  have hv := nrm_nonneg v
  have hw := nrm_nonneg w
  have hpi := Real.pi_pos
  have h1 : ∫ ω : UnitSphere3, collisionKernelB v w (WithLp.ofLp ω.1) ∂sphereMeasure3 =
      Real.pi * norm3 (sub3 v w) := HardSphereFluctuations.Proofs.sphere_pos_dot_integral (sub3 v w)
  rw [integral_mul_const, h1]
  calc _ ≤ Real.pi * (2 * ((1 + norm3 v) * (1 + norm3 w))) *
        (4 * A * M * Real.exp (a * normSq3 v) * Real.exp (-(normSq3 w / 8))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (nrm_sub_le v w) hpi.le) (colK_le hA hM ha8 v w)
          (colK_nonneg hA hM v w) (by positivity)
    _ = _ := by unfold colN speedGauss; ring

lemma abs_colJ_le (H : ColHyp A a M F h) (x v w : Vec3) :
    |colJ F h x v w| ≤ colN A a M v * speedGauss w :=
  (abs_integral_le_of_le ((integrable_kernelB v w).mul_const _)
    fun ω => abs_colI_le H x v w ω).trans
      (integral_kernelB_mul_colK_le H.hA H.hM H.ha8 v w)

end Bounds

/-! ### Joint continuity with a parameter -/

section Parameter

variable {P : Type*} [TopologicalSpace P] [FirstCountableTopology P] [LocallyCompactSpace P]
  {F h : P → Vec3 → Vec3 → ℝ}

lemma continuous_colJ_param (hF : Continuous fun q : P × Vec3 × Vec3 => F q.1 q.2.1 q.2.2)
    (hh : Continuous fun q : P × Vec3 × Vec3 => h q.1 q.2.1 q.2.2) :
    Continuous fun q : P × Vec3 × Vec3 × Vec3 => colJ (F q.1) (h q.1) q.2.1 q.2.2.1 q.2.2.2 := by
  have hc : Continuous (Function.uncurry fun (q : P × Vec3 × Vec3 × Vec3) (ω : UnitSphere3) =>
      colI (F q.1) (h q.1) q.2.1 q.2.2.1 q.2.2.2 ω) := by
    have hv : Continuous fun z : (P × Vec3 × Vec3 × Vec3) × UnitSphere3 => z.1.2.2.1 := by fun_prop
    have hw : Continuous fun z : (P × Vec3 × Vec3 × Vec3) × UnitSphere3 => z.1.2.2.2 := by fun_prop
    have hω : Continuous fun z : (P × Vec3 × Vec3 × Vec3) × UnitSphere3 =>
        (WithLp.ofLp z.2.1 : Vec3) := continuous_sphere_coe.comp continuous_snd
    have hF' : Continuous fun z : (P × Vec3 × Vec3 × Vec3) × UnitSphere3 =>
        F z.1.1 z.1.2.1 z.1.2.2.2 :=
      hF.comp (f := fun z : (P × Vec3 × Vec3 × Vec3) × UnitSphere3 =>
        (z.1.1, z.1.2.1, z.1.2.2.2)) (by fun_prop)
    have hh' : Continuous (Function.uncurry fun (z : (P × Vec3 × Vec3 × Vec3) × UnitSphere3)
        (u : Vec3) => h z.1.1 z.1.2.1 u) :=
      hh.comp (f := fun y : ((P × Vec3 × Vec3 × Vec3) × UnitSphere3) × Vec3 =>
        (y.1.1.1, y.1.1.2.1, y.2)) (by fun_prop)
    exact ((continuous_kernelB hv hw hω).mul hF').mul (continuous_pairDiff hh' hv hw hω)
  have h1 := continuous_parametric_integral_of_continuous (μ := sphereMeasure3) hc
    (isCompact_univ : IsCompact (univ : Set UnitSphere3))
  rw [Measure.restrict_univ] at h1
  exact h1

/-- The collision operator is jointly continuous in the parameter and in `(x, v)`. -/
lemma continuous_adjointCollision_param {A a : ℝ} {M : P → ℝ} (hM : Continuous M)
    (hF : Continuous fun q : P × Vec3 × Vec3 => F q.1 q.2.1 q.2.2)
    (hh : Continuous fun q : P × Vec3 × Vec3 => h q.1 q.2.1 q.2.2)
    (H : ∀ p, ColHyp A a (M p) (F p) (h p)) :
    Continuous fun q : P × Vec3 × Vec3 => adjointCollision (F q.1) (h q.1) q.2.1 q.2.2 := by
  have hJ := continuous_colJ_param hF hh
  have hN : Continuous fun q : P × Vec3 × Vec3 => colN A a (M q.1) q.2.2 := by
    have h1 : Continuous fun q : P × Vec3 × Vec3 => normSq3 q.2.2 :=
      continuous_nsq.comp (by fun_prop)
    have h2 : Continuous fun q : P × Vec3 × Vec3 => norm3 q.2.2 :=
      continuous_nrm.comp (by fun_prop)
    unfold colN
    fun_prop
  simp only [adjointCollision_eq]
  refine continuous_iff_continuousAt.mpr fun q₀ => ?_
  refine continuousAt_of_dominated
    (F := fun (q : P × Vec3 × Vec3) w => colJ (F q.1) (h q.1) q.2.1 q.2.2 w)
    (bound := fun w => (colN A a (M q₀.1) q₀.2.2 + 1) * speedGauss w)
    (Eventually.of_forall fun q => ?_) ?_ (integrable_speedGauss.const_mul _)
    (ae_of_all _ fun w => ?_)
  · exact (hJ.comp (f := fun w : Vec3 => (q.1, q.2.1, q.2.2, w)) (by fun_prop)).aestronglyMeasurable
  · filter_upwards [hN.continuousAt.eventually_lt_const (lt_add_one _)] with q hq
    exact ae_of_all _ fun w => (abs_colJ_le (H q.1) q.2.1 q.2.2 w).trans
      (mul_le_mul_of_nonneg_right hq.le (speedGauss_nonneg w))
  · exact (hJ.comp (f := fun q : P × Vec3 × Vec3 => (q.1, q.2.1, q.2.2, w))
      (by fun_prop)).continuousAt

end Parameter

/-! ### One collision without parameter -/

section Single

variable {A a M : ℝ} {F h : Vec3 → Vec3 → ℝ}

lemma continuous_colJ (H : ColHyp A a M F h) (x v : Vec3) : Continuous (colJ F h x v) :=
  (continuous_colJ_param (P := Unit) (F := fun _ => F) (h := fun _ => h)
    (H.contF.comp continuous_snd) (H.conth.comp continuous_snd)).comp
      (f := fun w : Vec3 => ((), x, v, w)) (by fun_prop)

lemma integrable_colJ (H : ColHyp A a M F h) (x v : Vec3) : Integrable (colJ F h x v) volume :=
  (integrable_speedGauss.const_mul _).mono' (continuous_colJ H x v).aestronglyMeasurable
    (ae_of_all _ fun w => abs_colJ_le H x v w)

lemma continuous_adjointCollision (H : ColHyp A a M F h) :
    Continuous (Function.uncurry (adjointCollision F h)) :=
  (continuous_adjointCollision_param (P := Unit) (F := fun _ => F) (h := fun _ => h)
    (M := fun _ => M) continuous_const (H.contF.comp continuous_snd) (H.conth.comp continuous_snd)
      fun _ => H).comp (f := fun q : Vec3 × Vec3 => ((), q)) (by fun_prop)

lemma abs_adjointCollision_le (H : ColHyp A a M F h) (x v : Vec3) :
    |adjointCollision F h x v| ≤ colN A a M v * ∫ w, speedGauss w := by
  rw [adjointCollision_eq, ← integral_const_mul]
  exact abs_integral_le_of_le (integrable_speedGauss.const_mul _) fun w => abs_colJ_le H x v w

/-! ### The gradient -/

lemma hasFDerivAt_pairDiff (hh : ∀ v, ContDiff ℝ 1 fun x : Vec3 => h x v) (v w ω x : Vec3) :
    HasFDerivAt (fun y => pairDiff (h y) v w ω)
      (coordForm fun j => pairDiff (gradX h j x) v w ω) x := by
  have h1 := (((hasFDerivAt_gradX (hh (postCollisionV v w ω)) x).add
    (hasFDerivAt_gradX (hh (postCollisionVStar v w ω)) x)).sub
      (hasFDerivAt_gradX (hh v) x)).sub (hasFDerivAt_gradX (hh w) x)
  rw [← map_add, ← map_sub, ← map_sub] at h1
  exact h1

lemma hasFDerivAt_colI (hF : ∀ v, ContDiff ℝ 1 fun x : Vec3 => F x v)
    (hh : ∀ v, ContDiff ℝ 1 fun x : Vec3 => h x v) (v w : Vec3) (ω : UnitSphere3) (x : Vec3) :
    HasFDerivAt (fun y => colI F h y v w ω)
      (coordForm fun j => colI (gradX F j) h x v w ω + colI F (gradX h j) x v w ω) x := by
  have h1 := ((hasFDerivAt_gradX (hF w) x).const_mul (collisionKernelB v w (WithLp.ofLp ω.1))).mul
    (hasFDerivAt_pairDiff hh v w (WithLp.ofLp ω.1) x)
  refine h1.congr_fderiv ?_
  ext y
  simp only [add_apply, smul_apply, coordForm_apply,
    smul_eq_mul, Fin.sum_univ_three, colI]
  ring

variable (H : ColHyp A a M F h) (hF : ∀ v, ContDiff ℝ 1 fun x : Vec3 => F x v)
  (hh : ∀ v, ContDiff ℝ 1 fun x : Vec3 => h x v) (H1 : ∀ j, ColHyp A a M (gradX F j) h)
  (H2 : ∀ j, ColHyp A a M F (gradX h j))

include H hF hh H1 H2

lemma hasFDerivAt_colJ (v w x : Vec3) :
    HasFDerivAt (fun y => colJ F h y v w)
      (coordForm fun j => colJ (gradX F j) h x v w + colJ F (gradX h j) x v w) x := by
  have h1 := hasFDerivAt_integral_coordForm (μ := sphereMeasure3)
    (f := fun ω y => colI F h y v w ω)
    (g := fun j ω y => colI (gradX F j) h y v w ω + colI F (gradX h j) y v w ω)
    (bound := fun ω => 2 * (collisionKernelB v w (WithLp.ofLp ω.1) * colK A a M v w))
    (((integrable_kernelB v w).mul_const _).const_mul 2)
    (fun y => (integrable_colI H y v w).aestronglyMeasurable)
    (fun j y => ((integrable_colI (H1 j) y v w).add
      (integrable_colI (H2 j) y v w)).aestronglyMeasurable)
    (fun ω y => by
      have h2 := abs_colI_le H y v w ω
      have h3 := (abs_nonneg _).trans h2
      linarith)
    (fun j ω y => (abs_add_le _ _).trans (by
      have h2 := abs_colI_le (H1 j) y v w ω
      have h3 := abs_colI_le (H2 j) y v w ω
      linarith))
    (fun ω y => hasFDerivAt_colI hF hh v w ω y) x
  have h2 : (fun j => ∫ ω, (colI (gradX F j) h x v w ω + colI F (gradX h j) x v w ω)
      ∂sphereMeasure3) = fun j => colJ (gradX F j) h x v w + colJ F (gradX h j) x v w :=
    funext fun j => integral_add (integrable_colI (H1 j) x v w) (integrable_colI (H2 j) x v w)
  rw [h2] at h1
  exact h1

lemma hasFDerivAt_adjointCollision (v x : Vec3) :
    HasFDerivAt (fun y => adjointCollision F h y v)
      (coordForm fun j => adjointCollision (gradX F j) h x v +
        adjointCollision F (gradX h j) x v) x := by
  have h1 := hasFDerivAt_integral_coordForm (μ := (volume : Measure Vec3))
    (f := fun w y => colJ F h y v w)
    (g := fun j w y => colJ (gradX F j) h y v w + colJ F (gradX h j) y v w)
    (bound := fun w => 2 * (colN A a M v * speedGauss w))
    ((integrable_speedGauss.const_mul _).const_mul 2)
    (fun y => (integrable_colJ H y v).aestronglyMeasurable)
    (fun j y => ((integrable_colJ (H1 j) y v).add
      (integrable_colJ (H2 j) y v)).aestronglyMeasurable)
    (fun w y => by
      have h2 := abs_colJ_le H y v w
      have h3 := (abs_nonneg _).trans h2
      linarith)
    (fun j w y => (abs_add_le _ _).trans (by
      have h2 := abs_colJ_le (H1 j) y v w
      have h3 := abs_colJ_le (H2 j) y v w
      linarith))
    (fun w y => hasFDerivAt_colJ H hF hh H1 H2 v w y) x
  have h2 : (fun j => ∫ w, (colJ (gradX F j) h x v w + colJ F (gradX h j) x v w)) =
      fun j => adjointCollision (gradX F j) h x v + adjointCollision F (gradX h j) x v :=
    funext fun j => integral_add (integrable_colJ (H1 j) x v) (integrable_colJ (H2 j) x v)
  rw [h2] at h1
  exact h1

lemma gradX_adjointCollision (j : Fin 3) (x v : Vec3) :
    gradX (adjointCollision F h) j x v =
      adjointCollision (gradX F j) h x v + adjointCollision F (gradX h j) x v :=
  gradX_eq_of_hasFDerivAt (hasFDerivAt_adjointCollision H hF hh H1 H2 v x) j

end Single

end HardSphereFluctuations.Lemma62.MildEvolution.MildEstimatesAux
