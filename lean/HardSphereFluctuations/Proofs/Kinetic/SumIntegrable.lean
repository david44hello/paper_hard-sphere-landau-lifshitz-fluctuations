-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Ensemble
public import HardSphereFluctuations.Proofs.Kinetic.Setting
public import HardSphereFluctuations.Proofs.Kinetic.Trajectory

@[expose] public section

/-!
# The expectation in the centered field exists

`∑_j Ψ(z_j(t))` is integrable under the law (2.1): the motion conserves the number of the particles and their energy, and the
energy has an exponential moment. The auxiliary lemmas hold for every measurable density `g ≥ 0` with
`∫ g e^{a(1 + |v|²)} < ∞` for some `a > 0`.
-/

namespace HardSphereFluctuations.Proofs.Kinetic

open scoped BigOperators ENNReal InnerProductSpace
open MeasureTheory Set Filter

namespace SumIntegrableAux

open EnsembleAux

/-! ### The energy for a general density -/

section Density

variable {g : Vec3 → Vec3 → ℝ}

lemma ofReal_prod_density (hg0 : ∀ x v, 0 ≤ g x v) (N : ℕ) :
    (fun z : Fin N → Phase => ENNReal.ofReal (∏ i, g (z i).1 (z i).2)) = fun z => ∏ i, density g (z i) :=
  funext fun _ => ENNReal.ofReal_prod_of_nonneg fun _ _ => hg0 _ _

lemma measurable_density_of (hg : Measurable fun z : Phase => g z.1 z.2) : Measurable (density g) :=
  hg.ennreal_ofReal

/-- The normalizing constant is at least one, from the empty configuration. -/
lemma one_le_partitionFunction (hg0 : ∀ x v, 0 ≤ g x v) (ε : ℝ) : 1 ≤ partitionFunction ε g := by
  have h : partitionFunction ε g = gibbsSum ε (activity ε) (density g) := tsum_congr fun N => by
    unfold ensembleWeight
    rw [ofReal_prod_density hg0, Measure.smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rfl
  rw [h]
  exact one_le_gibbsSum _ _ _

/-- The exponential moment with `N` particles. -/
lemma lintegral_exp_energy_part (hg : Measurable fun z : Phase => g z.1 z.2) (hg0 : ∀ x v, 0 ≤ g x v) (a ε : ℝ)
    (N : ℕ) : ∫⁻ z, ENNReal.ofReal (Real.exp (a * particleEnergy ⟨N, z⟩)) ∂(ensemblePart ε g N) =
      (partitionFunction ε g)⁻¹ * (coeff (activity ε) N * freeInt ε (tiltedDensity a g) (Fin N)) := by
  have hm : Measurable fun z : Fin N → Phase => ∏ i, ENNReal.ofReal (Real.exp (a * (1 + normSq3 (z i).2))) :=
    measurable_prod_comp (continuous_tilt a).measurable.ennreal_ofReal _
  simp only [ofReal_exp_energy]
  unfold ensemblePart ensembleWeight
  rw [lintegral_smul_measure, lintegral_smul_measure, ofReal_prod_density hg0,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_prod_comp (measurable_density_of hg) _) hm]
  change _ * (_ * ∫⁻ z in nonOverlapping ε N, _) = _ * (_ * ∫⁻ z in freeSet ε (Fin N), _)
  congr 2
  exact lintegral_congr fun z => Finset.prod_mul_distrib.symm

/-- The exponential moment is finite if the tilted density has finite mass. -/
lemma lintegral_exp_energy_lt_top (hg : Measurable fun z : Phase => g z.1 z.2) (hg0 : ∀ x v, 0 ≤ g x v) {a : ℝ}
    (hfin : ∫⁻ z, tiltedDensity a g z ≠ ∞) {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (a * particleEnergy ω)) ∂(grandCanonicalLaw ε g) < ∞ := by
  have ht : Measurable (tiltedDensity a g) :=
    (measurable_density_of hg).mul (continuous_tilt a).measurable.ennreal_ofReal
  have hsum := gibbsSum_le ε (m := activity ε) ht
  rw [← ENNReal.ofReal_toReal hfin, tsum_coeff (activity_pos hε).le ENNReal.toReal_nonneg] at hsum
  rw [lintegral_law, tsum_congr (lintegral_exp_energy_part hg hg0 a ε), ENNReal.tsum_mul_left]
  exact ENNReal.mul_lt_top
    (ENNReal.inv_lt_top.2 (zero_lt_one.trans_le (one_le_partitionFunction hg0 ε)))
    (lt_of_le_of_lt hsum ENNReal.ofReal_lt_top)

/-- The energy is integrable if the tilted density has finite mass. -/
lemma integrable_energy (hg : Measurable fun z : Phase => g z.1 z.2) (hg0 : ∀ x v, 0 ≤ g x v) {a : ℝ} (ha : 0 < a)
    (hfin : ∫⁻ z, tiltedDensity a g z ≠ ∞) {ε : ℝ} (hε : 0 < ε) :
    Integrable particleEnergy (grandCanonicalLaw ε g) := by
  refine ⟨(aemeasurable_grandCanonicalLaw fun N =>
    (measurable_particleEnergy_mk N).aemeasurable).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ particleEnergy_nonneg)]
  calc ∫⁻ ω, ENNReal.ofReal (particleEnergy ω) ∂(grandCanonicalLaw ε g)
      ≤ ∫⁻ ω, ENNReal.ofReal a⁻¹ * ENNReal.ofReal (Real.exp (a * particleEnergy ω)) ∂(grandCanonicalLaw ε g) := by
        refine lintegral_mono fun ω => ?_
        rw [← ENNReal.ofReal_mul (inv_nonneg.2 ha.le)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [inv_mul_eq_div, le_div_iff₀ ha]
        linarith [Real.add_one_le_exp (a * particleEnergy ω)]
    _ < ∞ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_exp_energy_lt_top hg hg0 hfin hε)

end Density

/-! ### The sum over the particles -/

section Sum

variable {E : Type*} [NormedAddCommGroup E] {g : Vec3 → Vec3 → ℝ}

/-- Quadratic growth in the velocity is growth like `1 + |v|²`. -/
lemma growth_le {Ψ : Phase → E} {C : ℝ} (hC : ∀ x v : Vec3, ‖Ψ (x, v)‖ ≤ C * (1 + norm3 v) ^ 2) (z : Phase) :
    ‖Ψ z‖ ≤ 2 * max C 0 * (1 + normSq3 z.2) := by
  have h1 : (1 + norm3 z.2) ^ 2 ≤ 2 * (1 + normSq3 z.2) := by
    rw [← norm3_sq]
    nlinarith [sq_nonneg (norm3 z.2 - 1)]
  calc ‖Ψ z‖ ≤ C * (1 + norm3 z.2) ^ 2 := hC z.1 z.2
    _ ≤ max C 0 * (1 + norm3 z.2) ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    _ ≤ max C 0 * (2 * (1 + normSq3 z.2)) := mul_le_mul_of_nonneg_left h1 (le_max_right _ _)
    _ = _ := by ring

/-- `‖∑_j Ψ(z_j(t))‖ ≤ K Y`, since the motion conserves `Y`. -/
lemma norm_sum_le_energy {Ψ : Phase → E} {K : ℝ} (hK : ∀ z : Phase, ‖Ψ z‖ ≤ K * (1 + normSq3 z.2)) {ε T : ℝ}
    (hε : 0 < ε) {t : ℝ} (ht : t ∈ Icc 0 T) (ω : Config) :
    ‖particleSum (hardSphereDynamics ε T) Ψ t ω‖ ≤ K * particleEnergy ω := by
  calc ‖particleSum (hardSphereDynamics ε T) Ψ t ω‖
      ≤ ∑ i, K * (1 + normSq3 (sphereDynamics ε T hardSphereRule ω.1 ω.2 t i).2) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hK _)
    _ = K * particleEnergy ω := by
        unfold particleEnergy
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
          dynamics_energy hε hardSphereRule_fair ω.1 ω.2 ht]

/-- The sum is measurable at each time. The space `E` need not be separable, since the phase space is. -/
lemma aestronglyMeasurable_sum (hHS : HardSphereFlowExists) {ε T : ℝ} (hε : 0 < ε) (hT : 0 < T) {Ψ : Phase → E}
    (hΨ : Continuous Ψ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    AEStronglyMeasurable (particleSum (hardSphereDynamics ε T) Ψ t) (grandCanonicalLaw ε g) := by
  unfold grandCanonicalLaw
  refine aestronglyMeasurable_sum_measure_iff.2 fun N =>
    (measurableEmbedding_mk N).aestronglyMeasurable_map_iff.2 ?_
  change AEStronglyMeasurable (fun z : Fin N → Phase => ∑ i : Fin N, Ψ (hardSphereDynamics ε T N z t i)) _
  refine Finset.aestronglyMeasurable_fun_sum _ fun i _ => ?_
  have hflow := ((hHS ε T hε hT N).2 t ht).mono_ac (ensemblePart_absolutelyContinuous ε g N)
  exact hΨ.stronglyMeasurable.aestronglyMeasurable.comp_aemeasurable
    ((measurable_pi_apply i).comp_aemeasurable hflow)

/-- The sum is integrable for every law whose energy is integrable. -/
theorem integrable_sum (hHS : HardSphereFlowExists) {ε T : ℝ} (hε : 0 < ε) (hT : 0 < T) {Ψ : Phase → E}
    (hΨ : Continuous Ψ) {C : ℝ} (hC : ∀ x v : Vec3, ‖Ψ (x, v)‖ ≤ C * (1 + norm3 v) ^ 2)
    (hE : Integrable particleEnergy (grandCanonicalLaw ε g)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Integrable (particleSum (hardSphereDynamics ε T) Ψ t) (grandCanonicalLaw ε g) :=
  (hE.const_mul (2 * max C 0)).mono' (aestronglyMeasurable_sum hHS hε hT hΨ ht)
    (ae_of_all _ (norm_sum_le_energy (growth_le hC) hε ht))

end Sum

end SumIntegrableAux

theorem particleSum_integrable {β T : ℝ} {f₀ : Vec3 → Vec3 → ℝ} {f : ℝ → Vec3 → Vec3 → ℝ}
    (hf : IsRegularBoltzmannFlow β T f₀ f) (hHS : HardSphereFlowExists) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Ψ : Phase → E} (hΨ : IsKineticObservable Ψ) {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Integrable (particleSum (hardSphereDynamics ε T) Ψ t) (grandCanonicalLaw ε f₀) := by
  obtain ⟨C, hC⟩ := hΨ.growth
  exact SumIntegrableAux.integrable_sum hHS hε hf.time_pos hΨ.continuous hC
    (EnsembleAux.integrable_particleEnergy hf hε) ht

end HardSphereFluctuations.Proofs.Kinetic
