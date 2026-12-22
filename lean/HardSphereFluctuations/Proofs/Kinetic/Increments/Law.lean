-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Cumulants

@[expose] public section

/-!
# Sums over the particles under the grand-canonical law

Measurability and integrability of `∑_j Ψ(z_j(t))`, and the fourth moment of `Y + 𝔼 Y`.
-/

namespace HardSphereFluctuations.Proofs.Kinetic

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace
open MeasureTheory Set Filter

namespace IncrementsAux

variable {β T : ℝ} {f₀ : Vec3 → Vec3 → ℝ} {f : ℝ → Vec3 → Vec3 → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]

/-! ### The law -/

lemma ensemblePart_absolutelyContinuous (ε : ℝ) (f₀ : Vec3 → Vec3 → ℝ) (N : ℕ) :
    ensemblePart ε f₀ N ≪ (volume : Measure (Fin N → Phase)) := by
  unfold ensemblePart ensembleWeight
  exact Measure.smul_absolutelyContinuous.trans (Measure.smul_absolutelyContinuous.trans
    ((withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous))

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
/-- The sum over the particles is measurable. -/
lemma particleSum_aestronglyMeasurable {ε : ℝ} {Φ : Dynamics} {t : ℝ}
    (hΦ : ∀ N : ℕ, AEMeasurable (fun z : Fin N → Phase => Φ N z t)) {Ψ : Phase → E} (hΨ : Continuous Ψ) :
    AEStronglyMeasurable (particleSum Φ Ψ t) (grandCanonicalLaw ε f₀) := by
  borelize E
  have hsum : AEMeasurable (particleSum Φ Ψ t) (grandCanonicalLaw ε f₀) := by
    refine aemeasurable_grandCanonicalLaw fun N => ?_
    unfold particleSum
    have hterm : ∀ i : Fin N, AEMeasurable (fun z : Fin N → Phase => Ψ (Φ N z t i))
        ((volume : Measure (Fin N → Phase)).restrict (nonOverlapping ε N)) := fun i =>
      hΨ.measurable.comp_aemeasurable
        ((measurable_pi_apply i).comp_aemeasurable ((hΦ N).mono_measure Measure.restrict_le_self))
    exact Finset.aemeasurable_fun_sum Finset.univ fun i _ => hterm i
  exact hsum.aestronglyMeasurable

/-- The sum over the particles is integrable. -/
lemma particleSum_integrable (hf : IsRegularBoltzmannFlow β T f₀ f) {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1)
    {rule : CollisionRule} (hrule : IsFairRule rule) {t : ℝ} (ht : t ∈ Icc 0 T)
    (hflow : ∀ N : ℕ, AEMeasurable (fun z : Fin N → Phase => sphereDynamics ε T rule N z t))
    {Ψ : Phase → E} (hΨ : IsKineticObservable Ψ) :
    Integrable (particleSum (sphereDynamics ε T rule) Ψ t) (grandCanonicalLaw ε f₀) := by
  refine ⟨particleSum_aestronglyMeasurable hflow hΨ.continuous, ?_⟩
  obtain ⟨C, hC, hbound⟩ := norm_particleSum_le T hΨ
  obtain ⟨D, hD⟩ := energy_moment hf 1
  have hμ : 0 < activity ε := by have := hε.1; unfold activity; positivity
  calc ∫⁻ ω, ‖particleSum (sphereDynamics ε T rule) Ψ t ω‖ₑ ∂(grandCanonicalLaw ε f₀)
      ≤ ∫⁻ ω, ENNReal.ofReal (C * activity ε) * ENNReal.ofReal ((particleEnergy ω / activity ε) ^ 1)
          ∂(grandCanonicalLaw ε f₀) := by
        refine lintegral_mono fun ω => ?_
        rw [← ENNReal.ofReal_mul (by positivity), ← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ((hbound ε hε.1 rule hrule t ht ω).trans_eq ?_)
        field_simp
    _ = ENNReal.ofReal (C * activity ε) * ∫⁻ ω, ENNReal.ofReal ((particleEnergy ω / activity ε) ^ 1)
          ∂(grandCanonicalLaw ε f₀) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (C * activity ε) * ENNReal.ofReal D := by gcongr; exact hD ε hε
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- Jensen's inequality for the fourth power. -/
lemma pow_four_lintegral_le {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν] {g : α → ℝ≥0∞}
    (hg : AEMeasurable g ν) : (∫⁻ a, g a ∂ν) ^ 4 ≤ ∫⁻ a, g a ^ 4 ∂ν := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν (p := 4) (q := 4 / 3)
    (by rw [Real.holderConjugate_iff]; norm_num) hg (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, measure_univ] at h
  calc (∫⁻ a, g a ∂ν) ^ 4 ≤ ((∫⁻ a, g a ^ (4 : ℝ) ∂ν) ^ (1 / (4 : ℝ))) ^ 4 := by gcongr
    _ = ∫⁻ a, g a ^ (4 : ℝ) ∂ν := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
    _ = ∫⁻ a, g a ^ 4 ∂ν := lintegral_congr fun a => by exact_mod_cast ENNReal.rpow_natCast (g a) 4

/-- The fourth moment of `Y + 𝔼 Y`. -/
lemma lintegral_add_mean_pow_four_le {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν]
    {g : α → ℝ≥0∞} (hg : AEMeasurable g ν) :
    ∫⁻ a, (g a + ∫⁻ b, g b ∂ν) ^ 4 ∂ν ≤ 16 * ∫⁻ a, g a ^ 4 ∂ν := by
  have hsum : ∀ x y : ℝ≥0∞, (x + y) ^ 4 ≤ 8 * x ^ 4 + 8 * y ^ 4 := fun x y => by
    have h := ENNReal.rpow_add_le_mul_rpow_add_rpow x y (p := 4) (by norm_num)
    have h8 : (2 : ℝ≥0∞) ^ ((4 : ℝ) - 1) = 8 := by
      rw [show (4 : ℝ) - 1 = ((3 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]; norm_num
    rw [h8, mul_add] at h
    exact_mod_cast h
  calc ∫⁻ a, (g a + ∫⁻ b, g b ∂ν) ^ 4 ∂ν
      ≤ ∫⁻ a, (8 * g a ^ 4 + 8 * (∫⁻ b, g b ∂ν) ^ 4) ∂ν := lintegral_mono fun a => hsum _ _
    _ = 8 * ∫⁻ a, g a ^ 4 ∂ν + 8 * (∫⁻ b, g b ∂ν) ^ 4 := by
        rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ (by norm_num), lintegral_const,
          measure_univ, mul_one]
    _ ≤ 8 * ∫⁻ a, g a ^ 4 ∂ν + 8 * ∫⁻ a, g a ^ 4 ∂ν := by gcongr; exact pow_four_lintegral_le hg
    _ = 16 * ∫⁻ a, g a ^ 4 ∂ν := by rw [← add_mul]; norm_num

end IncrementsAux

end HardSphereFluctuations.Proofs.Kinetic
