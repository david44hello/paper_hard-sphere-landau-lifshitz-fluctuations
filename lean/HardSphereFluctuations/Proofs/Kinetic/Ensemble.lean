-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Trajectory
public import HardSphereFluctuations.Proofs.Kinetic.Ensemble.Law

@[expose] public section

/-!
# The grand-canonical law

The law (2.1) is a probability measure, `Y = N + ∑ |v_j|²` has the exponential moment (2.4), and the factorial
measures have mass at most one. All statements hold for every `ε > 0`.
-/

namespace HardSphereFluctuations.Proofs.Kinetic

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter
open EnsembleAux

variable {β T : ℝ} {f₀ : Vec3 → Vec3 → ℝ} {f : ℝ → Vec3 → Vec3 → ℝ}

theorem grandCanonicalLaw_isProbabilityMeasure (hf : IsRegularBoltzmannFlow β T f₀ f) {ε : ℝ} (hε : 0 < ε) :
    IsProbabilityMeasure (grandCanonicalLaw ε f₀) := by
  refine ⟨?_⟩
  have h := lintegral_law ε f₀ fun _ => 1
  simp only [lintegral_one] at h
  have hpart : ∀ N, ensemblePart ε f₀ N univ = (partitionFunction ε f₀)⁻¹ * ensembleWeight ε f₀ N univ :=
    fun N => rfl
  rw [h, tsum_congr hpart, ENNReal.tsum_mul_left]
  exact ENNReal.inv_mul_cancel (partitionFunction_ne_zero hf ε) (partitionFunction_ne_top hf hε)

/-- An event that is almost sure in each `N`-particle space is almost sure. -/
theorem ae_grandCanonicalLaw {ε : ℝ} {p : Config → Prop}
    (h : ∀ N : ℕ, ∀ᵐ z ∂((volume : Measure (Fin N → Phase)).restrict (nonOverlapping ε N)), p ⟨N, z⟩) :
    ∀ᵐ ω ∂(grandCanonicalLaw ε f₀), p ω := by
  unfold grandCanonicalLaw
  rw [Measure.ae_sum_iff]
  intro N
  rw [(measurableEmbedding_mk N).ae_map_iff]
  exact (ensemblePart_absolutelyContinuous ε f₀ N).ae_le (h N)

/-- Measurability on the configuration space from measurability for each `N`. -/
theorem aemeasurable_grandCanonicalLaw {ε : ℝ} {X : Type*} [MeasurableSpace X] {g : Config → X}
    (h : ∀ N : ℕ, AEMeasurable (fun z : Fin N → Phase => g ⟨N, z⟩)
      ((volume : Measure (Fin N → Phase)).restrict (nonOverlapping ε N))) :
    AEMeasurable g (grandCanonicalLaw ε f₀) :=
  aemeasurable_sum_measure_iff.2 fun N => (measurableEmbedding_mk N).aemeasurable_map_iff.2
    ((h N).mono_ac (ensemblePart_absolutelyContinuous ε f₀ N))

/-! ### Moments of the energy -/

namespace EnsembleAux

lemma particleEnergy_nonneg (ω : Config) : 0 ≤ particleEnergy ω :=
  Finset.sum_nonneg fun _ _ => add_nonneg zero_le_one (normSq3_nonneg' _)

lemma ofReal_exp_energy (a : ℝ) (N : ℕ) (z : Fin N → Phase) :
    ENNReal.ofReal (Real.exp (a * particleEnergy ⟨N, z⟩)) =
      ∏ i, ENNReal.ofReal (Real.exp (a * (1 + normSq3 (z i).2))) := by
  unfold particleEnergy
  rw [Finset.mul_sum, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]

/-- `𝔼 e^{aY} = 𝒵(f₀ e^{a(1 + |v|²)}) / 𝒵(f₀)`. -/
lemma lintegral_exp_energy (hf : IsRegularBoltzmannFlow β T f₀ f) (a ε : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (a * particleEnergy ω)) ∂(grandCanonicalLaw ε f₀) =
      (partitionFunction ε f₀)⁻¹ * gibbsSum ε (activity ε) (tiltedDensity a f₀) := by
  rw [lintegral_law, gibbsSum, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun N => ?_
  have hm : Measurable fun z : Fin N → Phase => ∏ i, ENNReal.ofReal (Real.exp (a * (1 + normSq3 (z i).2))) :=
    measurable_prod_comp (continuous_tilt a).measurable.ennreal_ofReal _
  simp only [ofReal_exp_energy]
  rw [lintegral_ensemblePart hf ε N hm]
  congr 2
  exact lintegral_congr fun z => Finset.prod_mul_distrib.symm

lemma gibbsSum_mono (ε m : ℝ) {g h : Phase → ℝ≥0∞} (hgh : ∀ z, g z ≤ h z) : gibbsSum ε m g ≤ gibbsSum ε m h :=
  ENNReal.tsum_le_tsum fun _ => mul_le_mul_right
    (lintegral_mono fun z => Finset.prod_le_prod fun i _ => hgh (z i)) _

/-- The exponential moment for each `a < 2β`. -/
lemma lintegral_exp_energy_le (hf : IsRegularBoltzmannFlow β T f₀ f) {a : ℝ} (ha : a < 2 * β) {ε : ℝ}
    (hε : 0 < ε) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (a * particleEnergy ω)) ∂(grandCanonicalLaw ε f₀) ≤
      ENNReal.ofReal (Real.exp ((∫⁻ z, tiltedDensity a f₀ z).toReal * activity ε)) := by
  have hH := lintegral_tiltedDensity_ne_top hf ha
  have hsum := gibbsSum_add_le ε (activity_pos hε).le (measurable_density hf) (measurable_tiltedDensity hf a)
  rw [← ENNReal.ofReal_toReal hH, tsum_coeff (activity_pos hε).le ENNReal.toReal_nonneg,
    ← partitionFunction_eq hf] at hsum
  have hle : gibbsSum ε (activity ε) (tiltedDensity a f₀) ≤ _ :=
    (gibbsSum_mono ε (activity ε) fun z => le_self_add).trans hsum
  rw [lintegral_exp_energy hf]
  refine (mul_le_mul_right hle _).trans (le_of_eq ?_)
  rw [mul_left_comm, ENNReal.inv_mul_cancel (partitionFunction_ne_zero hf ε) (partitionFunction_ne_top hf hε),
    mul_one, mul_comm (activity ε)]

/-- A power of `y / m` is bounded by a constant and a small multiple of `e^{ay}`. -/
lemma pow_le_const_add_exp {a Λ m y : ℝ} (ha : 0 < a) (hΛ : 0 ≤ Λ) (hm : 1 ≤ m) (hy : 0 ≤ y) (p : ℕ) :
    (y / m) ^ p ≤ (2 * Λ / a) ^ p + p.factorial * (2 / a) ^ p * Real.exp (-(Λ * m)) * Real.exp (a * y) := by
  have hm0 : 0 < m := by linarith
  have hw : 0 ≤ y / m := by positivity
  have hyw : y = y / m * m := by field_simp
  rcases le_total (y / m) (2 * Λ / a) with hle | hle
  · have := pow_le_pow_left₀ hw hle p
    have h2 : 0 ≤ p.factorial * (2 / a) ^ p * Real.exp (-(Λ * m)) * Real.exp (a * y) := by positivity
    linarith
  · have h1 : (a / 2 * (y / m)) ^ p ≤ p.factorial * Real.exp (a / 2 * (y / m)) := by
      have := Real.pow_div_factorial_le_exp (a / 2 * (y / m)) (by positivity) p
      rw [div_le_iff₀ (by positivity)] at this
      exact this.trans (mul_comm _ _).le
    have h2 : Real.exp (a / 2 * (y / m)) ≤ Real.exp (-(Λ * m)) * Real.exp (a * y) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h3 : 2 * Λ ≤ y / m * a := (div_le_iff₀ ha).1 hle
      have h4 : a * y = a * (y / m) * m := by rw [mul_assoc, ← hyw]
      rw [h4]
      nlinarith [mul_nonneg ha.le hw]
    have h5 : (y / m) ^ p = (2 / a) ^ p * (a / 2 * (y / m)) ^ p := by
      rw [← mul_pow]
      congr 1
      field_simp
    have h6 : 0 ≤ (2 * Λ / a) ^ p := by positivity
    calc (y / m) ^ p ≤ (2 / a) ^ p * (p.factorial * (Real.exp (-(Λ * m)) * Real.exp (a * y))) := by
          rw [h5]
          exact mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))) (by positivity)
      _ ≤ _ := by linarith

end EnsembleAux

/-- (2.4): `𝔼 e^{aY} ≤ e^{Λ μ}` for some `a > 0`. -/
theorem energy_exp_moment (hf : IsRegularBoltzmannFlow β T f₀ f) :
    ∃ a Λ : ℝ, 0 < a ∧ 0 ≤ Λ ∧ ∀ ε : ℝ, 0 < ε →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (a * particleEnergy ω)) ∂(grandCanonicalLaw ε f₀) ≤
        ENNReal.ofReal (Real.exp (Λ * activity ε)) :=
  ⟨β, (∫⁻ z, tiltedDensity β f₀ z).toReal, hf.beta_pos, ENNReal.toReal_nonneg, fun _ hε =>
    lintegral_exp_energy_le hf (by linarith [hf.beta_pos]) hε⟩

/-- The moments of `Y / μ` are bounded for `ε ≤ 1`. -/
theorem energy_moment (hf : IsRegularBoltzmannFlow β T f₀ f) (p : ℕ) :
    ∃ C : ℝ, ∀ ε ∈ Ioc (0 : ℝ) 1,
      ∫⁻ ω, ENNReal.ofReal ((particleEnergy ω / activity ε) ^ p) ∂(grandCanonicalLaw ε f₀) ≤ ENNReal.ofReal C := by
  obtain ⟨a, Λ, ha, hΛ, hexp⟩ := energy_exp_moment hf
  refine ⟨(2 * Λ / a) ^ p + p.factorial * (2 / a) ^ p, fun ε hε => ?_⟩
  have := grandCanonicalLaw_isProbabilityMeasure hf hε.1
  set K : ℝ := p.factorial * (2 / a) ^ p * Real.exp (-(Λ * activity ε)) with hK
  have hK0 : 0 ≤ K := by positivity
  have hM : 0 ≤ (2 * Λ / a) ^ p := by positivity
  calc ∫⁻ ω, ENNReal.ofReal ((particleEnergy ω / activity ε) ^ p) ∂(grandCanonicalLaw ε f₀)
      ≤ ∫⁻ ω, (ENNReal.ofReal ((2 * Λ / a) ^ p) +
          ENNReal.ofReal K * ENNReal.ofReal (Real.exp (a * particleEnergy ω))) ∂(grandCanonicalLaw ε f₀) := by
        refine lintegral_mono fun ω => ?_
        rw [← ENNReal.ofReal_mul hK0, ← ENNReal.ofReal_add hM (by positivity)]
        exact ENNReal.ofReal_le_ofReal
          (pow_le_const_add_exp ha hΛ (one_le_activity hε) (particleEnergy_nonneg ω) p)
    _ ≤ ENNReal.ofReal ((2 * Λ / a) ^ p) +
          ENNReal.ofReal K * ENNReal.ofReal (Real.exp (Λ * activity ε)) := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact add_le_add le_rfl (mul_le_mul_right (hexp ε hε.1) _)
    _ = ENNReal.ofReal ((2 * Λ / a) ^ p + p.factorial * (2 / a) ^ p) := by
        rw [← ENNReal.ofReal_mul hK0, hK, mul_assoc _ (Real.exp _), ← Real.exp_add, neg_add_cancel, Real.exp_zero,
          mul_one, ENNReal.ofReal_add hM (by positivity)]

/-- The factorial measures of measurable records have mass at most one. -/
theorem factorialMeasure_univ_le (hf : IsRegularBoltzmannFlow β T f₀ f) {ε : ℝ} (hε : 0 < ε)
    {R : Type*} [MeasurableSpace R] (ρ : RecordRule R)
    (hρ : ∀ (N : ℕ) (i : Fin N), AEMeasurable (fun z => ρ N z i) (ensemblePart ε f₀ N)) (r : ℕ) :
    factorialMeasure ε f₀ ρ r univ ≤ 1 := by
  set Z := partitionFunction ε f₀ with hZ
  have hact := activity_pos hε
  have hpow : ENNReal.ofReal (activity ε ^ r) ≠ 0 := (ENNReal.ofReal_pos.2 (pow_pos hact r)).ne'
  have hpart : ∀ N, ensemblePart ε f₀ N univ = Z⁻¹ * (coeff (activity ε) N * freeInt ε (density f₀) (Fin N)) :=
    fun N => by rw [← ensembleWeight_univ hf]; rfl
  have hterm : ∀ N : ℕ, (∑ e : Fin r ↪ Fin N, (ensemblePart ε f₀ N).map fun z k => ρ N z (e k)) univ ≤
      Z⁻¹ * ((N.descFactorial r : ℝ≥0∞) * (coeff (activity ε) N * freeInt ε (density f₀) (Fin N))) := fun N => by
    have hmap : ∀ e : Fin r ↪ Fin N, ((ensemblePart ε f₀ N).map fun z k => ρ N z (e k)) univ =
        ensemblePart ε f₀ N univ := fun e => by
      rw [Measure.map_apply_of_aemeasurable (AEMeasurable.of_eval fun k => hρ N (e k)) MeasurableSet.univ,
        preimage_univ]
    rw [Measure.finsetSum_apply, Finset.sum_congr rfl fun e _ => hmap e]
    refine le_of_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin, hpart,
      nsmul_eq_mul]
    ring
  unfold factorialMeasure
  rw [Measure.smul_apply, Measure.sum_apply _ MeasurableSet.univ, smul_eq_mul]
  calc (ENNReal.ofReal (activity ε ^ r))⁻¹ *
        ∑' N : ℕ, (∑ e : Fin r ↪ Fin N, (ensemblePart ε f₀ N).map fun z k => ρ N z (e k)) univ
      ≤ (ENNReal.ofReal (activity ε ^ r))⁻¹ * (Z⁻¹ * (ENNReal.ofReal (activity ε ^ r) * Z)) := by
        refine mul_le_mul_right ((ENNReal.tsum_le_tsum hterm).trans ?_) _
        rw [ENNReal.tsum_mul_left, hZ, partitionFunction_eq hf]
        exact mul_le_mul_right
          (tsum_descFactorial_le ε hact.le (measurable_density hf) (lintegral_density hf).le r) _
    _ = 1 := by
        rw [mul_left_comm Z⁻¹, ENNReal.inv_mul_cancel (partitionFunction_ne_zero hf ε) (partitionFunction_ne_top hf hε),
          mul_one, ENNReal.inv_mul_cancel hpow ENNReal.ofReal_ne_top]

/-! ### The centered field -/

section Field

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]

/-- `‖∑_j Ψ(z_j(t))‖ ≤ C Y` for every fair rule, with `C` from `Ψ` only. -/
theorem norm_particleSum_le (T : ℝ) {Ψ : Phase → E} (hΨ : IsKineticObservable Ψ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∀ rule : CollisionRule, IsFairRule rule → ∀ t ∈ Icc 0 T, ∀ ω : Config,
      ‖particleSum (sphereDynamics ε T rule) Ψ t ω‖ ≤ C * particleEnergy ω := by
  obtain ⟨C, hC⟩ := hΨ.growth
  have hC' : ∀ z : Phase, ‖Ψ z‖ ≤ 2 * max C 0 * (1 + normSq3 z.2) := fun z => by
    have h1 : (1 + norm3 z.2) ^ 2 ≤ 2 * (1 + normSq3 z.2) := by
      rw [← norm3_sq]
      nlinarith [sq_nonneg (norm3 z.2 - 1)]
    calc ‖Ψ z‖ ≤ C * (1 + norm3 z.2) ^ 2 := hC z.1 z.2
      _ ≤ max C 0 * (1 + norm3 z.2) ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
      _ ≤ max C 0 * (2 * (1 + normSq3 z.2)) := mul_le_mul_of_nonneg_left h1 (le_max_right _ _)
      _ = _ := by ring
  refine ⟨2 * max C 0, by positivity, fun ε hε rule hrule t ht ω => ?_⟩
  calc ‖particleSum (sphereDynamics ε T rule) Ψ t ω‖
      ≤ ∑ i, 2 * max C 0 * (1 + normSq3 (sphereDynamics ε T rule ω.1 ω.2 t i).2) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hC' _)
    _ = 2 * max C 0 * particleEnergy ω := by
        unfold particleEnergy
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, dynamics_energy hε hrule ω.1 ω.2 ht]

namespace EnsembleAux

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
/-- The uncentered sum is measurable at each time. -/
lemma particleSum_aestronglyMeasurable {ε : ℝ} {Φ : Dynamics} {t : ℝ}
    (hflow : ∀ N : ℕ, AEMeasurable (fun z => Φ N z t)
      ((volume : Measure (Fin N → Phase)).restrict (nonOverlapping ε N)))
    {Ψ : Phase → E} (hΨ : Continuous Ψ) :
    AEStronglyMeasurable (particleSum Φ Ψ t) (grandCanonicalLaw ε f₀) := by
  borelize E
  refine (aemeasurable_grandCanonicalLaw fun N => ?_).aestronglyMeasurable
  change AEMeasurable (fun z : Fin N → Phase => ∑ i : Fin N, Ψ (Φ N z t i)) _
  exact Finset.aemeasurable_fun_sum (Finset.univ : Finset (Fin N)) fun i _ =>
    hΨ.measurable.comp_aemeasurable ((measurable_pi_apply i).comp_aemeasurable (hflow N))

lemma measurable_particleEnergy_mk (N : ℕ) : Measurable fun z : Fin N → Phase => particleEnergy ⟨N, z⟩ := by
  have hterm : ∀ i : Fin N, Measurable fun z : Fin N → Phase => 1 + normSq3 (z i).2 := fun i =>
    (continuous_const.add (continuous_normSq3.comp (continuous_snd.comp (continuous_apply i)))).measurable
  change Measurable fun z : Fin N → Phase => ∑ i : Fin N, (1 + normSq3 (z i).2)
  exact Finset.measurable_fun_sum (Finset.univ : Finset (Fin N)) fun i _ => hterm i

/-- The energy is integrable. -/
lemma integrable_particleEnergy (hf : IsRegularBoltzmannFlow β T f₀ f) {ε : ℝ} (hε : 0 < ε) :
    Integrable particleEnergy (grandCanonicalLaw ε f₀) := by
  obtain ⟨a, Λ, ha, -, hexp⟩ := energy_exp_moment hf
  refine ⟨(aemeasurable_grandCanonicalLaw fun N =>
    (measurable_particleEnergy_mk N).aemeasurable).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ particleEnergy_nonneg)]
  calc ∫⁻ ω, ENNReal.ofReal (particleEnergy ω) ∂(grandCanonicalLaw ε f₀)
      ≤ ∫⁻ ω, ENNReal.ofReal a⁻¹ * ENNReal.ofReal (Real.exp (a * particleEnergy ω)) ∂(grandCanonicalLaw ε f₀) := by
        refine lintegral_mono fun ω => ?_
        rw [← ENNReal.ofReal_mul (inv_nonneg.2 ha.le)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [inv_mul_eq_div, le_div_iff₀ ha]
        linarith [Real.add_one_le_exp (a * particleEnergy ω)]
    _ < ∞ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((hexp ε hε).trans_lt ENNReal.ofReal_lt_top)

lemma isCadlag_sum {S ι F : Type*} [Preorder S] [TopologicalSpace S] [NormedAddCommGroup F] {x : ι → S → F}
    (s : Finset ι) (hx : ∀ i ∈ s, IsCadlag (x i)) : IsCadlag fun t => ∑ i ∈ s, x i t where
  isRightContinuous t := tendsto_finsetSum s fun i hi => (hx i hi).isRightContinuous t
  tendsto_nhdsLT t := by
    choose! l hl using fun i hi => (hx i hi).tendsto_nhdsLT t
    exact ⟨∑ i ∈ s, l i, tendsto_finsetSum s hl⟩

/-- The mean of a dominated family of càdlàg paths is càdlàg. -/
lemma isCadlag_integral {S Ω F : Type*} [Preorder S] [TopologicalSpace S] [FirstCountableTopology S]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace Ω] {ν : Measure Ω} {x : S → Ω → F} {b : Ω → ℝ}
    (hm : ∀ t, AEStronglyMeasurable (x t) ν) (hb : ∀ t ω, ‖x t ω‖ ≤ b ω) (hint : Integrable b ν)
    (hx : ∀ ω, IsCadlag fun t => x t ω) : IsCadlag fun t => ∫ ω, x t ω ∂ν where
  isRightContinuous t := tendsto_integral_filter_of_dominated_convergence b (Eventually.of_forall hm)
    (Eventually.of_forall fun s => ae_of_all _ (hb s)) hint (ae_of_all _ fun ω => (hx ω).isRightContinuous t)
  tendsto_nhdsLT t := by
    choose l hl using fun ω => (hx ω).tendsto_nhdsLT t
    exact ⟨∫ ω, l ω ∂ν, tendsto_integral_filter_of_dominated_convergence b (Eventually.of_forall hm)
      (Eventually.of_forall fun s => ae_of_all _ (hb s)) hint (ae_of_all _ hl)⟩

omit [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E] in
/-- The uncentered sum has a càdlàg path. -/
lemma isCadlag_particleSum (ε T : ℝ) (rule : CollisionRule) {Ψ : Phase → E} (hΨ : Continuous Ψ) (ω : Config) :
    IsCadlag fun t : Icc (0 : ℝ) T => particleSum (sphereDynamics ε T rule) Ψ t ω :=
  isCadlag_sum _ fun i _ => (dynamics_cadlag ε T rule ω.1 ω.2 i).continuous_comp hΨ

end EnsembleAux

/-- The centered field is measurable at each time. -/
theorem centeredField_aestronglyMeasurable (hf : IsRegularBoltzmannFlow β T f₀ f) {ε : ℝ} (hε : 0 < ε)
    {rule : CollisionRule}
    (hflow : ∀ N : ℕ, ∀ t ∈ Icc 0 T, AEMeasurable (fun z => sphereDynamics ε T rule N z t)
      ((volume : Measure (Fin N → Phase)).restrict (nonOverlapping ε N)))
    {Ψ : Phase → E} (hΨ : Continuous Ψ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    AEStronglyMeasurable (centeredField ε f₀ (sphereDynamics ε T rule) Ψ t) (grandCanonicalLaw ε f₀) :=
  ((particleSum_aestronglyMeasurable (fun N => hflow N t ht) hΨ).sub aestronglyMeasurable_const).const_smul ε

/-- The path of the centered field is right-continuous with left limits. -/
theorem fieldPath_cadlag (hf : IsRegularBoltzmannFlow β T f₀ f) {ε : ℝ} (hε : 0 < ε) {rule : CollisionRule}
    (hrule : IsFairRule rule)
    (hflow : ∀ N : ℕ, ∀ t ∈ Icc 0 T, AEMeasurable (fun z => sphereDynamics ε T rule N z t)
      ((volume : Measure (Fin N → Phase)).restrict (nonOverlapping ε N)))
    {Ψ : Phase → E} (hΨ : IsKineticObservable Ψ) (ω : Config) :
    IsCadlag (fieldPath ε T f₀ (sphereDynamics ε T rule) Ψ ω) := by
  obtain ⟨C, -, hC⟩ := norm_particleSum_le T hΨ
  have hmean : IsCadlag fun t : Icc (0 : ℝ) T =>
      ∫ ω', particleSum (sphereDynamics ε T rule) Ψ t ω' ∂(grandCanonicalLaw ε f₀) :=
    isCadlag_integral (fun t => particleSum_aestronglyMeasurable (fun N => hflow N t t.2) hΨ.continuous)
      (fun t ω' => hC ε hε rule hrule t t.2 ω') ((integrable_particleEnergy hf hε).const_mul C)
      fun ω' => isCadlag_particleSum ε T rule hΨ.continuous ω'
  exact ((isCadlag_particleSum ε T rule hΨ.continuous ω).sub hmean).const_smul ε

end Field

end HardSphereFluctuations.Proofs.Kinetic
