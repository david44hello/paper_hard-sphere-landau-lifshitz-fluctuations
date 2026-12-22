-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Volume.Setting
public import HardSphereFluctuations.Proofs.Fluctuation.KineticIncrement.Collision
import HardSphereFluctuations.Proofs.CarlemanCollisionIdentity
import Mathlib.Tactic

@[expose] public section

/-!
# The collision integral with a Gaussian density

The density is at most `A e^{-γ |v|²}` and the other argument at most `M e^{a |v|²}` with `a < γ`. Then the integrand of
the collision operator has a Gaussian bound in the velocity of the partner. So the collision integral is jointly
continuous, also in a parameter, and it commutes with time integrals.
-/

namespace HardSphereFluctuations.Proofs.Volume.IncrementsAux

open scoped BigOperators
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.MildEvolution.MildEstimatesAux
open HardSphereFluctuations.Proofs.Fluctuation.KineticIncrementAux

attribute [local instance] H3.sphere_finite

/-! ### The dominating function -/

/-- `(1 + |w|) e^{-c |w|²}`. -/
noncomputable def partnerGauss (c : ℝ) (w : Vec3) : ℝ := (1 + norm3 w) * Real.exp (-(c * normSq3 w))

lemma partnerGauss_nonneg (c : ℝ) (w : Vec3) : 0 ≤ partnerGauss c w :=
  mul_nonneg (by linarith [nrm_nonneg w]) (Real.exp_pos _).le

lemma integrable_partnerGauss {c : ℝ} (hc : 0 < c) : Integrable (partnerGauss c) volume := by
  have hcont : Continuous (partnerGauss c) :=
    (continuous_const.add continuous_nrm).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_nsq).neg)
  refine ((integrable_gauss (c := c / 2) (by positivity)).const_mul
    (1 + (Real.sqrt (c / 2))⁻¹)).mono' hcont.aestronglyMeasurable (ae_of_all _ fun w => ?_)
  rw [Real.norm_of_nonneg (partnerGauss_nonneg c w)]
  have h1 := mul_le_mul_of_nonneg_right (one_add_nrm_le (Δ := c / 2) (by positivity) w)
    (Real.exp_pos (-(c * normSq3 w))).le
  refine h1.trans (le_of_eq ?_)
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-! ### Pointwise bounds -/

/-- Continuity and Gaussian bounds of the two arguments of the collision operator. -/
structure DensityHyp (γ A a M : ℝ) (F h : Vec3 → Vec3 → ℝ) : Prop where
  ha : 0 ≤ a
  haγ : a < γ
  contF : Continuous (Function.uncurry F)
  conth : Continuous (Function.uncurry h)
  boundF : ∀ x v, |F x v| ≤ A * Real.exp (-(γ * normSq3 v))
  boundh : ∀ x v, |h x v| ≤ M * Real.exp (a * normSq3 v)

section Bounds

variable {γ A a M : ℝ} {F h : Vec3 → Vec3 → ℝ}

lemma DensityHyp.hM (H : DensityHyp γ A a M F h) : 0 ≤ M :=
  nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (H.boundh 0 0)) (Real.exp_pos _)

lemma DensityHyp.hA (H : DensityHyp γ A a M F h) : 0 ≤ A :=
  nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (H.boundF 0 0)) (Real.exp_pos _)

lemma DensityHyp.abs_pairDiff_le (H : DensityHyp γ A a M F h) (x v w ω : Vec3) (hω : normSq3 ω = 1) :
    |pairDiff (h x) v w ω| ≤ 4 * (M * (Real.exp (a * normSq3 v) * Real.exp (a * normSq3 w))) := by
  have hE := energy_conserved v w ω hω
  have hterm : ∀ u : Vec3, normSq3 u ≤ normSq3 v + normSq3 w →
      |h x u| ≤ M * (Real.exp (a * normSq3 v) * Real.exp (a * normSq3 w)) := by
    intro u hu
    refine (H.boundh x u).trans (mul_le_mul_of_nonneg_left ?_ H.hM)
    rw [← Real.exp_add, ← mul_add]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu H.ha)
  have h1 := abs_le.mp (hterm (postCollisionV v w ω) (by linarith [nsq_nonneg (postCollisionVStar v w ω)]))
  have h2 := abs_le.mp (hterm (postCollisionVStar v w ω) (by linarith [nsq_nonneg (postCollisionV v w ω)]))
  have h3 := abs_le.mp (hterm v (by linarith [nsq_nonneg w]))
  have h4 := abs_le.mp (hterm w (by linarith [nsq_nonneg v]))
  unfold pairDiff
  exact abs_le.mpr ⟨by linarith [h1.1, h2.1, h3.2, h4.2], by linarith [h1.2, h2.2, h3.1, h4.1]⟩

/-- The bound of the integrand without the kernel. -/
lemma DensityHyp.abs_colI_le (H : DensityHyp γ A a M F h) (x v w : Vec3) (ω : UnitSphere3) :
    |colI F h x v w ω| ≤ collisionKernelB v w (WithLp.ofLp ω.1) *
      (4 * A * M * Real.exp (a * normSq3 v) * Real.exp (-((γ - a) * normSq3 w))) := by
  have hB : 0 ≤ collisionKernelB v w (WithLp.ofLp ω.1) := le_max_left 0 _
  have h1 := mul_le_mul (H.boundF x w) (H.abs_pairDiff_le x v w _ (H3.sphere_normSq ω)) (abs_nonneg _)
    (mul_nonneg H.hA (Real.exp_pos _).le)
  unfold colI
  rw [abs_mul, abs_mul, abs_of_nonneg hB, mul_assoc]
  refine mul_le_mul_of_nonneg_left (h1.trans (le_of_eq ?_)) hB
  rw [show -((γ - a) * normSq3 w) = -(γ * normSq3 w) + a * normSq3 w by ring, Real.exp_add]
  ring

lemma DensityHyp.abs_colJ_le (H : DensityHyp γ A a M F h) (x v w : Vec3) :
    |colJ F h x v w| ≤ colN A a M v * partnerGauss (γ - a) w := by
  have hv := nrm_nonneg v
  have hw := nrm_nonneg w
  have hpi := Real.pi_pos
  have hA := H.hA
  have hM := H.hM
  have h1 : ∫ ω : UnitSphere3, collisionKernelB v w (WithLp.ofLp ω.1) ∂sphereMeasure3 =
      Real.pi * norm3 (sub3 v w) := HardSphereFluctuations.Proofs.sphere_pos_dot_integral (sub3 v w)
  refine (abs_integral_le_of_le ((integrable_kernelB v w).mul_const _) fun ω => H.abs_colI_le x v w ω).trans ?_
  rw [integral_mul_const, h1]
  calc _ ≤ Real.pi * (2 * ((1 + norm3 v) * (1 + norm3 w))) *
        (4 * A * M * Real.exp (a * normSq3 v) * Real.exp (-((γ - a) * normSq3 w))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (nrm_sub_le v w) hpi.le) (by positivity)
    _ = _ := by unfold colN partnerGauss; ring

lemma DensityHyp.integrable_partner (H : DensityHyp γ A a M F h) : Integrable (partnerGauss (γ - a)) volume :=
  integrable_partnerGauss (sub_pos.mpr H.haγ)

lemma DensityHyp.abs_adjointCollision_le (H : DensityHyp γ A a M F h) (x v : Vec3) :
    |adjointCollision F h x v| ≤ colN A a M v * ∫ w, partnerGauss (γ - a) w := by
  rw [adjointCollision_eq, ← integral_const_mul]
  exact abs_integral_le_of_le (H.integrable_partner.const_mul _) fun w => H.abs_colJ_le x v w

/-- The factor of one collision that loses the exponent `Δ`. -/
noncomputable def collisionConst (γ A a Δ : ℝ) : ℝ :=
  8 * Real.pi * A * (1 + (Real.sqrt Δ)⁻¹) * ∫ w, partnerGauss (γ - a) w

lemma DensityHyp.abs_adjointCollision_le_exp (H : DensityHyp γ A a M F h) {Δ : ℝ} (hΔ : 0 < Δ) (x v : Vec3) :
    |adjointCollision F h x v| ≤ collisionConst γ A a Δ * M * Real.exp ((a + Δ) * normSq3 v) := by
  have hA := H.hA
  have hM := H.hM
  have hpi := Real.pi_pos
  have hI : 0 ≤ ∫ w, partnerGauss (γ - a) w := integral_nonneg (partnerGauss_nonneg _)
  refine (H.abs_adjointCollision_le x v).trans ?_
  calc colN A a M v * ∫ w, partnerGauss (γ - a) w
      = 8 * Real.pi * A * M * Real.exp (a * normSq3 v) * (∫ w, partnerGauss (γ - a) w) * (1 + norm3 v) := by
        unfold colN
        ring
    _ ≤ 8 * Real.pi * A * M * Real.exp (a * normSq3 v) * (∫ w, partnerGauss (γ - a) w) *
        ((1 + (Real.sqrt Δ)⁻¹) * Real.exp (Δ * normSq3 v)) :=
        mul_le_mul_of_nonneg_left (one_add_nrm_le hΔ v) (by positivity)
    _ = _ := by
        unfold collisionConst
        rw [add_mul a Δ, Real.exp_add]
        ring

end Bounds

/-! ### Joint continuity with a parameter -/

section Parameter

variable {P : Type*} [TopologicalSpace P] [FirstCountableTopology P] [LocallyCompactSpace P]
  {F h : P → Vec3 → Vec3 → ℝ}

/-- The collision integral is jointly continuous in the parameter, the position and the velocity. -/
lemma continuous_collision_param {γ A a : ℝ} {M : P → ℝ} (hM : Continuous M)
    (hF : Continuous fun q : P × Vec3 × Vec3 => F q.1 q.2.1 q.2.2)
    (hh : Continuous fun q : P × Vec3 × Vec3 => h q.1 q.2.1 q.2.2)
    (H : ∀ p, DensityHyp γ A a (M p) (F p) (h p)) :
    Continuous fun q : P × Vec3 × Vec3 => adjointCollision (F q.1) (h q.1) q.2.1 q.2.2 := by
  have hJ := continuous_colJ_param hF hh
  have hN : Continuous fun q : P × Vec3 × Vec3 => colN A a (M q.1) q.2.2 := by
    have h1 : Continuous fun q : P × Vec3 × Vec3 => normSq3 q.2.2 := continuous_nsq.comp (by fun_prop)
    have h2 : Continuous fun q : P × Vec3 × Vec3 => norm3 q.2.2 := continuous_nrm.comp (by fun_prop)
    unfold colN
    fun_prop
  simp only [adjointCollision_eq]
  refine continuous_iff_continuousAt.mpr fun q₀ => ?_
  refine continuousAt_of_dominated (F := fun (q : P × Vec3 × Vec3) w => colJ (F q.1) (h q.1) q.2.1 q.2.2 w)
    (bound := fun w => (colN A a (M q₀.1) q₀.2.2 + 1) * partnerGauss (γ - a) w)
    (Eventually.of_forall fun q => ?_) ?_ ((H q₀.1).integrable_partner.const_mul _) (ae_of_all _ fun w => ?_)
  · exact (hJ.comp (f := fun w : Vec3 => (q.1, q.2.1, q.2.2, w)) (by fun_prop)).aestronglyMeasurable
  · filter_upwards [hN.continuousAt.eventually_lt_const (lt_add_one _)] with q hq
    exact ae_of_all _ fun w => ((H q.1).abs_colJ_le q.2.1 q.2.2 w).trans
      (mul_le_mul_of_nonneg_right hq.le (partnerGauss_nonneg _ w))
  · exact (hJ.comp (f := fun q : P × Vec3 × Vec3 => (q.1, q.2.1, q.2.2, w)) (by fun_prop)).continuousAt

end Parameter

/-! ### The collision integral of a time integral -/

/-- The collision integral commutes with a time integral. -/
lemma collision_intervalIntegral {γ A a : ℝ} {M : ℝ → ℝ} {F : Vec3 → Vec3 → ℝ} {h : ℝ → Vec3 → Vec3 → ℝ}
    (hh : Continuous fun q : ℝ × Vec3 × Vec3 => h q.1 q.2.1 q.2.2) (hM : Continuous M)
    (H : ∀ τ, DensityHyp γ A a (M τ) F (h τ)) (s t : ℝ) (x v : Vec3) :
    adjointCollision F (fun y u => ∫ τ in s..t, h τ y u) x v = ∫ τ in s..t, adjointCollision F (h τ) x v := by
  simp only [adjointCollision_eq]
  have hF : Continuous fun q : ℝ × Vec3 × Vec3 => F q.2.1 q.2.2 := (H 0).contF.comp (by fun_prop)
  have hJ : Continuous fun z : ℝ × Vec3 => colJ F (h z.1) x v z.2 :=
    (continuous_colJ_param (F := fun _ => F) hF hh).comp (f := fun z : ℝ × Vec3 => (z.1, x, v, z.2)) (by fun_prop)
  have hN : Integrable (fun τ => colN A a (M τ) v) (volume.restrict (uIoc s t)) :=
    ((continuous_colN hM v).intervalIntegrable s t).def'
  have hi : Integrable (Function.uncurry fun τ w => colJ F (h τ) x v w)
      ((volume.restrict (uIoc s t)).prod (volume : Measure Vec3)) := by
    refine (hN.mul_prod (H 0).integrable_partner).mono' hJ.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    exact (H z.1).abs_colJ_le x v z.2
  rw [intervalIntegral_integral_swap hi]
  exact integral_congr_ae (ae_of_all _ fun w => colJ_intervalIntegral hh s t x v w)

end HardSphereFluctuations.Proofs.Volume.IncrementsAux
