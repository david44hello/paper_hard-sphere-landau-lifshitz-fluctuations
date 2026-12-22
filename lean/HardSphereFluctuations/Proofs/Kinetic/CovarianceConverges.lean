-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.ExpansionInputs
public import HardSphereFluctuations.Defs.HardSphereInputs
import HardSphereFluctuations.Proofs.Kinetic.CovarianceConverges.Bracket
import HardSphereFluctuations.Proofs.Kinetic.Expansion.Elementary
import HardSphereFluctuations.Proofs.Kinetic.Observable
import HardSphereFluctuations.Proofs.Kinetic.TestExtension.Tests
import HardSphereFluctuations.Proofs.Volume.CovarianceScaling

@[expose] public section

/-!
# The covariance of Theorem 2.1 is given by convergent series and integrals

The series for the backward evolution converges at every point, by the bound (2.22) of [O, Lemma 2.4]. The two integrals in
[O, (2.23)] converge because `f_t` has a Gaussian bound in the velocity that is summable in space.
-/

namespace HardSphereFluctuations.Proofs.Kinetic

open scoped BigOperators Topology
open MeasureTheory Set Filter

open CovarianceConvergesAux
open HardSphereFluctuations.Lemma62.MildEvolution.MildEstimatesAux (clampTime clampTime_mem clampTime_of_mem)

/-- The tests of Theorem 2.1 belong to the space `E⁰_a` of [O, (2.18)] for every `a > 0`. -/
theorem kineticTestFn_growth {b : ℕ} {φ : Fin b → Phase → ℝ} (hφ : ∀ j, IsFieldTest (φ j)) (g : PhaseHs 5)
    (w : Fin 5 → Hs 3) (c : Fin b → ℝ) {a : ℝ} (ha : 0 < a) : IsGrowthTest a (kineticTestFn φ g w c) := by
  have h := TestExtensionAux.tame_isGrowthTest ha
    (TestExtensionAux.observable_tame (kineticObservable_isKineticObservable hφ) (KineticSpace.mk g w c))
  simp only [inner_kineticObservable] at h
  exact h

/-- The integrals and the series in the backward evolution converge at every point. -/
theorem backwardEvolution_converges {β T : ℝ} {f₀ : Vec3 → Vec3 → ℝ} {f : ℝ → Vec3 → Vec3 → ℝ}
    (hf : IsRegularBoltzmannFlow β T f₀ f) {a : ℝ} (ha : a ∈ Ico 0 β) {h : Phase → ℝ} (hh : IsGrowthTest a h)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∀ r ∈ Icc 0 t, ∀ z : Phase,
      (∀ n, Integrable (fun p : Vec3 × UnitSphere3 =>
        collisionKernelB z.2 p.1 (WithLp.ofLp p.2.1) * f r z.1 p.1 * testDiff (backwardTerm f t h n r) z p)
        ((volume : Measure Vec3).prod sphereMeasure3)) ∧
      (∀ n, IntegrableOn (fun s => backwardCollision (f s) (backwardTerm f t h n s) (z.1 + (s - r) • z.2, z.2))
        (Ioo r t)) ∧
      Summable fun n => backwardTerm f t h n r z := by
  intro r hr z
  obtain ⟨b, hab, hbβ⟩ := exists_between (show a < 2 * β by linarith [ha.1, ha.2])
  have hb : 0 ≤ b := ha.1.trans hab.le
  obtain ⟨C, hC0, hC⟩ := growthTest_bound hh
  obtain ⟨c, hc0, hc, H⟩ := exists_term_bound hf ha.1 hab hbβ
  have H' := H C h hC0 hh.continuous hC t ht
  refine ⟨fun n => ?_, fun n => ?_, ?_⟩
  · refine integrable_collision_flow hf hb hbβ (mul_nonneg hC0 (hc0 n)) ?_ ((H' n).2 r hr) ⟨hr.1, hr.2.trans ht.2⟩ z
    exact continuousOn_univ.mp ((H' n).1.comp (f := fun y : Phase => (r, y)) (s := univ) (by fun_prop)
      fun y _ => ⟨hr, mem_univ _⟩)
  · exact integrableOn_term_flight hf ha.1 (hab.trans hbβ) hC0 hh.continuous hC ht n hr z
  · exact Summable.of_norm_bounded ((hc.mul_left C).mul_right (Real.exp (b * normSq3 z.2))) fun n =>
      (Real.norm_eq_abs _).trans_le ((H' n).2 r hr z)

/-- The integrals in the covariance [O, (2.23)] converge. -/
theorem fluctuationCov_integrable {β T : ℝ} {f₀ : Vec3 → Vec3 → ℝ} {f : ℝ → Vec3 → Vec3 → ℝ}
    (hf : IsRegularBoltzmannFlow β T f₀ f) (hKE : KineticEnvelope) {a : ℝ} (ha : a ∈ Ico 0 (β / 2))
    {h k : Phase → ℝ} (hh : IsGrowthTest a h) (hk : IsGrowthTest a k) {s t : ℝ} (hs : s ∈ Icc 0 T)
    (ht : t ∈ Icc 0 T) :
    Integrable (fun z : Phase => f 0 z.1 z.2 * backwardPropagator f 0 t h z * backwardPropagator f 0 s k z) ∧
    (∀ r ∈ Ioo 0 (min t s), Integrable (fun q : Phase × Vec3 × UnitSphere3 =>
      collisionKernelB q.1.2 q.2.1 (WithLp.ofLp q.2.2.1) * f r q.1.1 q.1.2 * f r q.1.1 q.2.1 *
        testDiff (backwardPropagator f r t h) q.1 q.2 * testDiff (backwardPropagator f r s k) q.1 q.2)
      ((volume : Measure Phase).prod ((volume : Measure Vec3).prod sphereMeasure3))) ∧
    IntegrableOn (fun r => noiseCovariance (f r) (backwardPropagator f r t h) (backwardPropagator f r s k))
      (Ioo 0 (min t s)) := by
  obtain ⟨b, hab, hbβ⟩ := exists_between ha.2
  have hb : 0 ≤ b := ha.1.trans hab.le
  have hβ := hf.beta_pos
  obtain ⟨C, hC0, hCc, hC⟩ := exists_propagator_bound hf ha.1 hab (by linarith) hh ht
  obtain ⟨D, hD0, hDc, hD⟩ := exists_propagator_bound hf ha.1 hab (by linarith) hk hs
  obtain ⟨B, hB⟩ := hKE β T f₀ f hf
  have hm : 0 ≤ min t s := le_min ht.1 hs.1
  have hmT : min t s ∈ Icc 0 T := ⟨hm, (min_le_left _ _).trans ht.2⟩
  have hmt : Icc 0 (min t s) ⊆ Icc 0 t := Icc_subset_Icc_right (min_le_left _ _)
  have hms : Icc 0 (min t s) ⊆ Icc 0 s := Icc_subset_Icc_right (min_le_right _ _)
  obtain ⟨A, hA⟩ := clamped_gaussianFlow hf hmT
  have hU := clamped_growingFamily hm (u := fun r => backwardPropagator f r t h)
    (hCc.mono (prod_mono hmt le_rfl)) fun r hr => hC r (hmt hr)
  have hV := clamped_growingFamily hm (u := fun r => backwardPropagator f r s k)
    (hDc.mono (prod_mono hms le_rfl)) fun r hr => hD r (hms hr)
  have hFG : ∀ r, HasGaussianBound β B fun z => f (clampTime (min t s) r) z.1 z.2 := fun r =>
    hB _ ⟨(clampTime_mem hm r).1, (clampTime_mem hm r).2.trans hmT.2⟩
  have hFc : ∀ r, Continuous fun z : Phase => f (clampTime (min t s) r) z.1 z.2 := fun r =>
    hA.cont.comp (f := fun z : Phase => (r, z.1, z.2)) (by fun_prop)
  refine ⟨?_, fun r hr => ?_, ?_⟩
  · have e : clampTime (min t s) 0 = 0 := clampTime_of_mem ⟨le_rfl, hm⟩
    have h1 := gaussianBound_mul (gaussianBound_mul (hFG 0) hC0 (hU.bound 0)) hD0 (hV.bound 0)
    have h2 : Measurable fun z : Phase => f (clampTime (min t s) 0) z.1 z.2 *
        backwardPropagator f (clampTime (min t s) 0) t h z * backwardPropagator f (clampTime (min t s) 0) s k z :=
      (((hFc 0).mul (hU.continuous_at 0)).mul (hV.continuous_at 0)).measurable
    have h3 := ElementaryAux.integrable_of_gaussianBound (by linarith) h2 h1
    simp only [e] at h3
    exact h3
  · obtain ⟨L, hL⟩ := exists_bracket_bound (γ := 2 * β) (A := A) (β := β) (B := B) hA.const_nonneg hb
      (by linarith) (by linarith) hC0 hD0
    have h1 := (hL _ _ _ (hFc r) (hA.nonneg r) (hA.bound r) (hFG r) (hU.continuous_at r) (hV.continuous_at r)
      (hU.bound r) (hV.bound r)).1
    simp only [clampTime_of_mem (⟨hr.1.le, hr.2.le⟩ : r ∈ Icc 0 (min t s))] at h1
    exact h1
  · refine (integrableOn_noiseCovariance hA.const_nonneg hb (by linarith) (by linarith) hC0 hD0 hA hFG hU hV
      (min t s)).congr_fun (fun r hr => ?_) measurableSet_Ioo
    simp only [clampTime_of_mem (⟨hr.1.le, hr.2.le⟩ : r ∈ Icc 0 (min t s))]

end HardSphereFluctuations.Proofs.Kinetic
