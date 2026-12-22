-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.HardSphereInputs
public import HardSphereFluctuations.Proofs.Volume.Gas
public import HardSphereFluctuations.Proofs.Volume.Tests
public import HardSphereFluctuations.Proofs.Kinetic.SumIntegrable

@[expose] public section

/-!
# The expectation in the field of a finite cloud exists

`∑_j h(z_j(t / κ))` is integrable under the law (5.1), for every intensity with a Gaussian bound and bounded support in `x`.
The dilation with `l = 1` writes (5.1) as the law (2.1) for `ε = d` and the density `κ⁻¹ G`, which need not be smooth or
have mass one.
-/

namespace HardSphereFluctuations.Proofs.Volume

open scoped BigOperators ENNReal
open MeasureTheory Set Filter

namespace SumIntegrableAux

open Kinetic.EnsembleAux

lemma norm_le_norm3 (x : Vec3) : ‖x‖ ≤ norm3 x :=
  (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => abs_coord_le x i

/-- A density with a Gaussian bound and bounded support in `x` has finite mass with the weight `e^{a(1 + |v|²)}`,
`a < γ`. -/
lemma lintegral_tilted_ne_top {g : Vec3 → Vec3 → ℝ} {A γ R a : ℝ} (ha : a < γ)
    (hgb : ∀ x v, 0 ≤ g x v ∧ g x v ≤ A * Real.exp (-(γ * normSq3 v))) (hgs : ∀ x v, R < norm3 x → g x v = 0) :
    ∫⁻ z, tiltedDensity a g z ≠ ∞ := by
  set S : Vec3 → ℝ≥0∞ := (Metric.closedBall (0 : Vec3) R).indicator fun _ => 1 with hS
  set B : Vec3 → ℝ≥0∞ := fun v =>
    ENNReal.ofReal (A * Real.exp a * Real.exp (-((γ - a) * normSq3 v))) with hB
  have hball : MeasurableSet (Metric.closedBall (0 : Vec3) R) := Metric.isClosed_closedBall.measurableSet
  have hgauss := (integrable_gauss (sub_pos.2 ha)).const_mul (A * Real.exp a)
  have hpoint : ∀ z : Phase, tiltedDensity a g z ≤ S z.1 * B z.2 := by
    rintro ⟨x, v⟩
    change ENNReal.ofReal (g x v) * ENNReal.ofReal (Real.exp (a * (1 + normSq3 v))) ≤ S x * B v
    by_cases hx : R < norm3 x
    · simp [hgs x v hx]
    · have hmem : x ∈ Metric.closedBall (0 : Vec3) R :=
        mem_closedBall_zero_iff.2 ((norm_le_norm3 x).trans (not_lt.1 hx))
      rw [hS, indicator_of_mem hmem, one_mul, hB, ← ENNReal.ofReal_mul (hgb x v).1]
      refine ENNReal.ofReal_le_ofReal ?_
      refine (mul_le_mul_of_nonneg_right (hgb x v).2 (Real.exp_pos _).le).trans (le_of_eq ?_)
      rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
      congr 2
      ring
  refine ne_top_of_le_ne_top ?_ (lintegral_mono hpoint)
  rw [Measure.volume_eq_prod, lintegral_prod_mul (measurable_const.indicator hball).aemeasurable
    hgauss.aestronglyMeasurable.aemeasurable.ennreal_ofReal, lintegral_indicator_const hball, one_mul]
  exact ENNReal.mul_ne_top measure_closedBall_lt_top.ne
    ((lintegral_ofReal_le_lintegral_enorm _).trans_lt hgauss.2).ne

/-- The energy is integrable under the law (2.1) with the density `(κ l)⁻¹ G(y / l, v)`, `l = 1`. -/
lemma integrable_energy_scaled {κ : ℝ} (hκ : 0 < κ) {G : Vec3 → Vec3 → ℝ}
    (hG : Measurable fun z : Phase => G z.1 z.2) {A γ R : ℝ} (hγ : 0 < γ)
    (hGb : ∀ x v, 0 ≤ G x v ∧ G x v ≤ A * Real.exp (-(γ * normSq3 v))) (hGs : ∀ x v, R < norm3 x → G x v = 0)
    {ε : ℝ} (hε : 0 < ε) :
    Integrable Kinetic.particleEnergy (grandCanonicalLaw ε (scaledDatum κ 1 G)) := by
  have he : scaledDatum κ 1 G = fun x v => κ⁻¹ * G x v := by
    funext x v
    simp [scaledDatum]
  have hκ' : 0 ≤ κ⁻¹ := (inv_pos.2 hκ).le
  rw [he]
  refine Kinetic.SumIntegrableAux.integrable_energy (hG.const_mul κ⁻¹) (fun x v => mul_nonneg hκ' (hGb x v).1)
    (half_pos hγ) (lintegral_tilted_ne_top (A := κ⁻¹ * A) (R := R) (half_lt_self hγ) (fun x v => ⟨?_, ?_⟩)
      fun x v hx => ?_) hε
  · exact mul_nonneg hκ' (hGb x v).1
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hGb x v).2 hκ'
  · rw [hGs x v hx, mul_zero]

end SumIntegrableAux

theorem cloudSum_integrable (hHS : HardSphereFlowExists) {κ d T : ℝ} (hκ : 0 < κ) (hd : 0 < d) (hT : 0 < T)
    {G : Vec3 → Vec3 → ℝ} (hG : Measurable fun z : Phase => G z.1 z.2) {A γ R : ℝ} (hγ : 0 < γ)
    (hGb : ∀ x v, 0 ≤ G x v ∧ G x v ≤ A * Real.exp (-(γ * normSq3 v))) (hGs : ∀ x v, R < norm3 x → G x v = 0)
    {h : Vec3 → Vec3 → ℝ} (hh : IsInvariantTest h) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Integrable (cloudSum κ T d (fun z : Phase => h z.1 z.2) t) (cloudLaw κ d G) := by
  have hd' : 0 < 1 * d := by rwa [one_mul]
  have hT' : 0 < 1 * (T / κ) := by rw [one_mul]; exact div_pos hT hκ
  have hs : 1 * (t / κ) ∈ Icc 0 (1 * (T / κ)) := by
    rw [one_mul, one_mul]
    exact ⟨div_nonneg ht.1 hκ.le, div_le_div_of_nonneg_right ht.2 hκ.le⟩
  have htest := IsInvariantTest.isFieldTest hh one_pos
  obtain ⟨C, hC⟩ := htest.growth
  have hint := Kinetic.SumIntegrableAux.integrable_sum hHS hd' hT' htest.smooth.continuous
    (fun x v => (le_add_of_nonneg_right (norm_nonneg _)).trans (hC x v))
    (SumIntegrableAux.integrable_energy_scaled hκ hG hγ hGb hGs hd') hs
  rw [← cloudLaw_map_dilate hκ hd one_pos, (measurableEmbedding_dilateConfig one_pos).integrable_map_iff] at hint
  exact hint.congr (ae_of_all _ fun ω => (cloudSum_eq hκ hd one_pos _ ht ω).symm)

end HardSphereFluctuations.Proofs.Volume
