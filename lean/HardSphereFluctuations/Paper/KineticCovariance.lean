-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.ExpansionInputs
public import HardSphereFluctuations.Defs.HardSphereInputs
import HardSphereFluctuations.Proofs.Kinetic.CovarianceConverges

@[expose] public section

/-!
# The covariance of Theorem 2.1 is given by convergent series and integrals

The covariance [O, (2.23)] contains the series of the backward evolution and two integrals. They converge for all tests of
Theorem 2.1. For the integrals the published result `KineticEnvelope` is a hypothesis.
-/

namespace HardSphereFluctuations

open scoped BigOperators Topology
open MeasureTheory Set Filter

/-- The tests of Theorem 2.1 belong to the space `E⁰_a` of [O, (2.18)] for every `a > 0`. -/
theorem kineticTestFn_isGrowthTest {b : ℕ} {φ : Fin b → Phase → ℝ} (hφ : ∀ j, IsFieldTest (φ j)) (g : PhaseHs 5)
    (w : Fin 5 → Hs 3) (c : Fin b → ℝ) {a : ℝ} (ha : 0 < a) : IsGrowthTest a (kineticTestFn φ g w c) :=
  Proofs.Kinetic.kineticTestFn_growth hφ g w c ha

/-- For a test `h ∈ E⁰_a` with `0 ≤ a < β`, the integrals and the series in the backward evolution `U(r, t) h` of
[O, Lemma 2.4] converge at every point. -/
theorem backwardEvolution_converges {β T : ℝ} {f₀ : Vec3 → Vec3 → ℝ} {f : ℝ → Vec3 → Vec3 → ℝ}
    (hf : IsRegularBoltzmannFlow β T f₀ f) {a : ℝ} (ha : a ∈ Ico 0 β) {h : Phase → ℝ} (hh : IsGrowthTest a h)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∀ r ∈ Icc 0 t, ∀ z : Phase,
      (∀ n, Integrable (fun p : Vec3 × UnitSphere3 =>
        collisionKernelB z.2 p.1 (WithLp.ofLp p.2.1) * f r z.1 p.1 * testDiff (backwardTerm f t h n r) z p)
        ((volume : Measure Vec3).prod sphereMeasure3)) ∧
      (∀ n, IntegrableOn (fun s => backwardCollision (f s) (backwardTerm f t h n s) (z.1 + (s - r) • z.2, z.2))
        (Ioo r t)) ∧
      Summable fun n => backwardTerm f t h n r z :=
  Proofs.Kinetic.backwardEvolution_converges hf ha hh ht

/-- The integrals in the covariance [O, (2.23)] converge. The bound `β / 2` for the exponent comes from the exponent `β` in
`KineticEnvelope`. By `kineticTestFn_isGrowthTest` the theorem covers all tests of Theorem 2.1. -/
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
      (Ioo 0 (min t s)) :=
  Proofs.Kinetic.fluctuationCov_integrable hf hKE ha hh hk hs ht

end HardSphereFluctuations
