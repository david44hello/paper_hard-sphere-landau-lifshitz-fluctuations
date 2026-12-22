-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Ensemble
public import HardSphereFluctuations.Proofs.Kinetic.TestExtension.Tests

@[expose] public section

/-!
# The centered field for observables of cubic velocity growth

By conservation of energy the sum over the particles is at most `C Y²`, so it is integrable and the centered field
is linear in the observable.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.TestExtensionAux

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace
open MeasureTheory Set Filter

variable {β T : ℝ} {f₀ : Vec3 → Vec3 → ℝ} {f : ℝ → Vec3 → Vec3 → ℝ}

/-! ### Powers of the energy -/

lemma particleEnergy_nonneg (ω : Config) : 0 ≤ particleEnergy ω :=
  Finset.sum_nonneg fun i _ => by linarith [normSq3_nonneg (ω.2 i).2]

lemma aemeasurable_particleEnergy (ε : ℝ) : AEMeasurable particleEnergy (grandCanonicalLaw ε f₀) := by
  refine aemeasurable_grandCanonicalLaw fun N => Continuous.aemeasurable ?_
  change Continuous fun z : Fin N → Phase => ∑ i : Fin N, (1 + normSq3 (z i).2)
  have h : ∀ i : Fin N, Continuous fun z : Fin N → Phase => (1 : ℝ) + normSq3 (z i).2 := fun i => by
    have := continuous_normSq3
    fun_prop
  exact continuous_finsetSum _ fun i _ => h i

lemma pow_le_const_mul_exp {a : ℝ} (ha : 0 < a) (n : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    y ^ n ≤ n.factorial / a ^ n * Real.exp (a * y) := by
  have h := Real.pow_div_factorial_le_exp (a * y) (mul_nonneg ha.le hy) n
  rw [div_le_iff₀ (by positivity), mul_pow] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

lemma integrable_particleEnergy_pow (hf : IsRegularBoltzmannFlow β T f₀ f) {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    Integrable (fun ω => particleEnergy ω ^ n) (grandCanonicalLaw ε f₀) := by
  obtain ⟨a, Λ, ha, -, h⟩ := energy_exp_moment hf
  refine ⟨((aemeasurable_particleEnergy ε).pow_const n).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => pow_nonneg (particleEnergy_nonneg ω) n)]
  calc ∫⁻ ω, ENNReal.ofReal (particleEnergy ω ^ n) ∂(grandCanonicalLaw ε f₀)
      ≤ ∫⁻ ω, ENNReal.ofReal (n.factorial / a ^ n) * ENNReal.ofReal (Real.exp (a * particleEnergy ω))
          ∂(grandCanonicalLaw ε f₀) := by
        refine lintegral_mono fun ω => ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (pow_le_const_mul_exp ha n (particleEnergy_nonneg ω))
    _ = ENNReal.ofReal (n.factorial / a ^ n) *
          ∫⁻ ω, ENNReal.ofReal (Real.exp (a * particleEnergy ω)) ∂(grandCanonicalLaw ε f₀) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((h ε hε).trans_lt ENNReal.ofReal_lt_top)

/-! ### Sums over the particles -/

section Sum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ε : ℝ} {rule : CollisionRule}

lemma sum_energy_eq (hε : 0 < ε) (hrule : IsFairRule rule) {t : ℝ} (ht : t ∈ Icc 0 T) (ω : Config) :
    ∑ i : Fin ω.1, (1 + normSq3 (sphereDynamics ε T rule ω.1 ω.2 t i).2) = particleEnergy ω := by
  unfold particleEnergy
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, dynamics_energy hε hrule ω.1 ω.2 ht]

omit [InnerProductSpace ℝ E] in
lemma norm_particleSum_le_sq (hε : 0 < ε) (hrule : IsFairRule rule) {Ψ : Phase → E} {K : ℝ} (hK : 0 ≤ K)
    (hΨ : ∀ z, ‖Ψ z‖ ≤ K * (1 + norm3 z.2) ^ 3) {t : ℝ} (ht : t ∈ Icc 0 T) (ω : Config) :
    ‖particleSum (sphereDynamics ε T rule) Ψ t ω‖ ≤ 4 * K * particleEnergy ω ^ 2 := by
  rw [← sum_energy_eq hε hrule ht ω]
  unfold particleSum
  calc ‖∑ i : Fin ω.1, Ψ (sphereDynamics ε T rule ω.1 ω.2 t i)‖
      ≤ ∑ i : Fin ω.1, 4 * K * (1 + normSq3 (sphereDynamics ε T rule ω.1 ω.2 t i).2) ^ 2 := by
        refine norm_sum_le_of_le _ fun i _ => (hΨ _).trans ?_
        calc _ ≤ K * (4 * (1 + normSq3 (sphereDynamics ε T rule ω.1 ω.2 t i).2) ^ 2) := by
              gcongr
              exact weight_cube_le _
          _ = _ := by ring
    _ = 4 * K * ∑ i : Fin ω.1, (1 + normSq3 (sphereDynamics ε T rule ω.1 ω.2 t i).2) ^ 2 :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ _ := by
        gcongr
        exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => by
          linarith [normSq3_nonneg (sphereDynamics ε T rule ω.1 ω.2 t i).2]

variable [CompleteSpace E] [SecondCountableTopology E]

lemma aestronglyMeasurable_particleSum (hf : IsRegularBoltzmannFlow β T f₀ f) (hε : 0 < ε)
    (hflow : ∀ N : ℕ, ∀ t ∈ Icc 0 T, AEMeasurable (fun z => sphereDynamics ε T rule N z t)
      ((volume : Measure (Fin N → Phase)).restrict (nonOverlapping ε N)))
    {Ψ : Phase → E} (hΨ : Continuous Ψ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    AEStronglyMeasurable (particleSum (sphereDynamics ε T rule) Ψ t) (grandCanonicalLaw ε f₀) := by
  have h := centeredField_aestronglyMeasurable hf hε hflow hΨ ht
  refine ((h.const_smul ε⁻¹).add (aestronglyMeasurable_const
    (b := ∫ ω', particleSum (sphereDynamics ε T rule) Ψ t ω' ∂(grandCanonicalLaw ε f₀)))).congr
    (ae_of_all _ fun ω => ?_)
  change ε⁻¹ • centeredField ε f₀ (sphereDynamics ε T rule) Ψ t ω + _ = _
  unfold centeredField
  rw [smul_smul, inv_mul_cancel₀ hε.ne', one_smul, sub_add_cancel]

/-- The sum over the particles is integrable for an observable of cubic velocity growth. -/
lemma integrable_particleSum (hf : IsRegularBoltzmannFlow β T f₀ f) (hε : 0 < ε) (hrule : IsFairRule rule)
    (hflow : ∀ N : ℕ, ∀ t ∈ Icc 0 T, AEMeasurable (fun z => sphereDynamics ε T rule N z t)
      ((volume : Measure (Fin N → Phase)).restrict (nonOverlapping ε N)))
    {Ψ : Phase → E} (hΨ : Continuous Ψ) (hb : ∃ K : ℝ, 0 ≤ K ∧ ∀ z, ‖Ψ z‖ ≤ K * (1 + norm3 z.2) ^ 3)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    Integrable (particleSum (sphereDynamics ε T rule) Ψ t) (grandCanonicalLaw ε f₀) := by
  obtain ⟨K, hK, hb⟩ := hb
  exact ((integrable_particleEnergy_pow hf hε 2).const_mul (4 * K)).mono'
    (aestronglyMeasurable_particleSum hf hε hflow hΨ ht)
    (ae_of_all _ fun ω => norm_particleSum_le_sq hε hrule hK hb ht ω)

lemma integrable_centeredField (hf : IsRegularBoltzmannFlow β T f₀ f) (hε : 0 < ε) (hrule : IsFairRule rule)
    (hflow : ∀ N : ℕ, ∀ t ∈ Icc 0 T, AEMeasurable (fun z => sphereDynamics ε T rule N z t)
      ((volume : Measure (Fin N → Phase)).restrict (nonOverlapping ε N)))
    {Ψ : Phase → E} (hΨ : Continuous Ψ) (hb : ∃ K : ℝ, 0 ≤ K ∧ ∀ z, ‖Ψ z‖ ≤ K * (1 + norm3 z.2) ^ 3)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    Integrable (centeredField ε f₀ (sphereDynamics ε T rule) Ψ t) (grandCanonicalLaw ε f₀) := by
  have := grandCanonicalLaw_isProbabilityMeasure hf hε
  exact ((integrable_particleSum hf hε hrule hflow hΨ hb ht).sub (integrable_const _)).smul ε

end Sum

lemma particleSum_sub {E : Type*} [AddCommGroup E] (Φ : Dynamics) (Ψ Ψ' : Phase → E) (t : ℝ) (ω : Config) :
    particleSum Φ (Ψ - Ψ') t ω = particleSum Φ Ψ t ω - particleSum Φ Ψ' t ω :=
  Finset.sum_sub_distrib _ _

/-- The centered field is additive on integrable observables. -/
lemma centeredField_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (ε : ℝ) (Φ : Dynamics)
    {Ψ Ψ' : Phase → E} {t : ℝ} (h : Integrable (particleSum Φ Ψ t) (grandCanonicalLaw ε f₀))
    (h' : Integrable (particleSum Φ Ψ' t) (grandCanonicalLaw ε f₀)) (ω : Config) :
    centeredField ε f₀ Φ (Ψ - Ψ') t ω = centeredField ε f₀ Φ Ψ t ω - centeredField ε f₀ Φ Ψ' t ω := by
  unfold centeredField
  simp only [particleSum_sub]
  rw [integral_sub h h', ← smul_sub]
  congr 1
  abel

/-- The field of an observable, tested with `e`. -/
lemma inner_centeredField_of_integrable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (ε : ℝ) (Φ : Dynamics) {Ψ : Phase → E} {t : ℝ}
    (h : Integrable (particleSum Φ Ψ t) (grandCanonicalLaw ε f₀)) (e : E) (ω : Config) :
    ⟪centeredField ε f₀ Φ Ψ t ω, e⟫_ℝ = centeredField ε f₀ Φ (fun z => ⟪Ψ z, e⟫_ℝ) t ω := by
  have hsum : ∀ ω' : Config, particleSum Φ (fun z => ⟪Ψ z, e⟫_ℝ) t ω' = ⟪e, particleSum Φ Ψ t ω'⟫_ℝ := by
    intro ω'
    unfold particleSum
    rw [inner_sum]
    exact Finset.sum_congr rfl fun i _ => real_inner_comm _ _
  unfold centeredField
  simp only [hsum]
  rw [integral_inner h e, real_inner_smul_left, inner_sub_left, smul_eq_mul, real_inner_comm e, real_inner_comm e]

end HardSphereFluctuations.Proofs.Kinetic.TestExtensionAux
