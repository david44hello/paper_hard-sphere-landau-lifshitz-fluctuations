-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Ensemble

@[expose] public section

/-!
# The hard-sphere field and the pasted field
-/

namespace HardSphereFluctuations.Proofs.Kinetic

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

variable {β T : ℝ} {f₀ : Vec3 → Vec3 → ℝ} {f : ℝ → Vec3 → Vec3 → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]

/-- The bound of [O, Proposition 7.1] for the cutoffs `Γ`, `L`. -/
def IsDiscrepancyBound (T : ℝ) (f₀ : Vec3 → Vec3 → ℝ) (Γ L : ℕ) (η : ℝ) : Prop :=
  ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioc 0 ε₀,
    grandCanonicalLaw ε f₀ {ω | ∃ t ∈ Icc 0 T,
      hardSphereDynamics ε T ω.1 ω.2 t ≠ pastedDynamics ε T Γ L ω.1 ω.2 t} ≤ ENNReal.ofReal (C * ε ^ (1 + η))

namespace ComparisonAux

/-! ### The event of a discrepancy -/

/-- The configurations for which the two motions differ at some time in `[0, T]`. -/
def discrepancySet (ε T : ℝ) (Γ L : ℕ) : Set Config :=
  {ω | ∃ t ∈ Icc 0 T, hardSphereDynamics ε T ω.1 ω.2 t ≠ pastedDynamics ε T Γ L ω.1 ω.2 t}

/-- Off the event the two particle sums agree. -/
lemma particleSum_congr {F : Type*} [AddCommMonoid F] {ε T : ℝ} {Γ L : ℕ} (Ψ : Phase → F) {ω : Config}
    (hω : ω ∉ discrepancySet ε T Γ L) {t : ℝ} (ht : t ∈ Icc 0 T) :
    particleSum (hardSphereDynamics ε T) Ψ t ω = particleSum (pastedDynamics ε T Γ L) Ψ t ω := by
  have h : hardSphereDynamics ε T ω.1 ω.2 t = pastedDynamics ε T Γ L ω.1 ω.2 t := by
    by_contra hne
    exact hω ⟨t, ht, hne⟩
  simp only [particleSum, h]

/-! ### The conserved quantity `Y` -/

lemma activity_pos {ε : ℝ} (hε : 0 < ε) : 0 < activity ε := by
  unfold activity; positivity

lemma particleEnergy_nonneg (ω : Config) : 0 ≤ particleEnergy ω :=
  Finset.sum_nonneg fun i _ => add_nonneg zero_le_one (normSq3_nonneg' (ω.2 i).2)

lemma measurable_particleEnergy : Measurable particleEnergy := by
  intro s hs
  refine MeasurableSpace.measurableSet_iInf.2 fun N => ?_
  have h : Continuous fun z : Fin N → Phase => ∑ i, (1 + normSq3 (z i).2) :=
    continuous_finsetSum _ fun i _ =>
      continuous_const.add (continuous_normSq3.comp (continuous_snd.comp (continuous_apply i)))
  exact h.measurable hs

lemma integrable_particleEnergy (hf : IsRegularBoltzmannFlow β T f₀ f) {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) :
    Integrable particleEnergy (grandCanonicalLaw ε f₀) := by
  obtain ⟨C, hC⟩ := energy_moment hf 1
  have hμ := activity_pos hε.1
  have h : Integrable (fun ω => particleEnergy ω / activity ε) (grandCanonicalLaw ε f₀) := by
    refine ⟨(measurable_particleEnergy.div_const _).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun ω => div_nonneg (particleEnergy_nonneg ω) hμ.le)]
    refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := C))
    simpa using hC ε hε
  refine (h.mul_const (activity ε)).congr (Eventually.of_forall fun ω => ?_)
  exact div_mul_cancel₀ _ hμ.ne'

/-! ### The particle sums are integrable -/

lemma particleSum_aestronglyMeasurable (hf : IsRegularBoltzmannFlow β T f₀ f) {ε : ℝ} (hε : 0 < ε)
    {rule : CollisionRule}
    (hflow : ∀ N : ℕ, ∀ t ∈ Icc 0 T, AEMeasurable (fun z => sphereDynamics ε T rule N z t)
      ((volume : Measure (Fin N → Phase)).restrict (nonOverlapping ε N)))
    {Ψ : Phase → E} (hΨ : Continuous Ψ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    AEStronglyMeasurable (particleSum (sphereDynamics ε T rule) Ψ t) (grandCanonicalLaw ε f₀) := by
  have h := ((centeredField_aestronglyMeasurable hf hε hflow hΨ ht).const_smul ε⁻¹).add
    (aestronglyMeasurable_const
      (b := ∫ ω', particleSum (sphereDynamics ε T rule) Ψ t ω' ∂(grandCanonicalLaw ε f₀)))
  refine h.congr (Eventually.of_forall fun ω => ?_)
  simp [centeredField, smul_smul, inv_mul_cancel₀ hε.ne']

lemma integrable_particleSum (hf : IsRegularBoltzmannFlow β T f₀ f) {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1)
    {rule : CollisionRule} (hrule : IsFairRule rule)
    (hflow : ∀ N : ℕ, ∀ t ∈ Icc 0 T, AEMeasurable (fun z => sphereDynamics ε T rule N z t)
      ((volume : Measure (Fin N → Phase)).restrict (nonOverlapping ε N)))
    {Ψ : Phase → E} (hΨ : IsKineticObservable Ψ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Integrable (particleSum (sphereDynamics ε T rule) Ψ t) (grandCanonicalLaw ε f₀) := by
  obtain ⟨C, -, hC⟩ := norm_particleSum_le T hΨ
  exact ((integrable_particleEnergy hf hε).const_mul C).mono'
    (particleSum_aestronglyMeasurable hf hε.1 hflow hΨ.continuous ht)
    (Eventually.of_forall fun ω => hC ε hε.1 rule hrule t ht ω)

lemma integrable_hardSphere (hf : IsRegularBoltzmannFlow β T f₀ f) (hHS : HardSphereFlowExists) {ε : ℝ}
    (hε : ε ∈ Ioc (0 : ℝ) 1) {Ψ : Phase → E} (hΨ : IsKineticObservable Ψ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Integrable (particleSum (hardSphereDynamics ε T) Ψ t) (grandCanonicalLaw ε f₀) :=
  integrable_particleSum hf hε hardSphereRule_fair (fun N => (hHS ε T hε.1 hf.time_pos N).2) hΨ ht

lemma integrable_pasted (hf : IsRegularBoltzmannFlow β T f₀ f) (hPD : PastedFlowExists) {Γ L : ℕ} (hL : 0 < L)
    {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) {Ψ : Phase → E} (hΨ : IsKineticObservable Ψ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Integrable (particleSum (pastedDynamics ε T Γ L) Ψ t) (grandCanonicalLaw ε f₀) :=
  integrable_particleSum hf hε (pastedRule_fair _ _ _ _)
    (fun N s hs => ((hPD ε T Γ L hε.1 hf.time_pos hL N).2 s hs).mono_measure Measure.restrict_le_self) hΨ ht

/-! ### The difference of the particle sums -/

omit [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E] in
/-- The difference of the two sums is at most `2 C μ (Y / μ)` on the event of a discrepancy and `0` off it. -/
lemma enorm_sub_le {ε T : ℝ} (hε : 0 < ε) {Γ L : ℕ} {Ψ : Phase → E} {C : ℝ}
    (hC : ∀ ε : ℝ, 0 < ε → ∀ rule : CollisionRule, IsFairRule rule → ∀ t ∈ Icc 0 T, ∀ ω : Config,
      ‖particleSum (sphereDynamics ε T rule) Ψ t ω‖ ≤ C * particleEnergy ω) {t : ℝ} (ht : t ∈ Icc 0 T)
    (ω : Config) :
    ‖particleSum (hardSphereDynamics ε T) Ψ t ω - particleSum (pastedDynamics ε T Γ L) Ψ t ω‖ₑ ≤
      (discrepancySet ε T Γ L).indicator
        (fun ω => ENNReal.ofReal (2 * C * activity ε) * ENNReal.ofReal (particleEnergy ω / activity ε)) ω := by
  by_cases hω : ω ∈ discrepancySet ε T Γ L
  · have hμ := activity_pos hε
    have h1 := hC ε hε hardSphereRule hardSphereRule_fair t ht ω
    have h2 := hC ε hε (pastedRule ε (T / L) Γ L) (pastedRule_fair _ _ _ _) t ht ω
    rw [indicator_of_mem hω, ← ENNReal.ofReal_mul' (div_nonneg (particleEnergy_nonneg ω) hμ.le),
      ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_)))
    field_simp
    ring
  · rw [particleSum_congr Ψ hω ht, sub_self, enorm_zero]
    exact zero_le

/-- Hölder's inequality for a function on an event that need not be measurable. -/
lemma lintegral_indicator_le_rpow {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {g : Ω → ℝ≥0∞}
    (hg : AEMeasurable g P) (s : Set Ω) {p : ℝ} (hp : 1 < p) :
    ∫⁻ ω, s.indicator g ω ∂P ≤ (∫⁻ ω, g ω ^ p ∂P) ^ (1 / p) * P s ^ (1 - 1 / p) := by
  have hpq := Real.HolderConjugate.conjExponent hp
  have hq : 1 / p.conjExponent = 1 - 1 / p := by
    have := hpq.inv_add_inv_eq_one
    simp only [one_div]
    linarith
  have hm := measurableSet_toMeasurable P s
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq P hpq hg
    ((measurable_const (a := (1 : ℝ≥0∞))).indicator hm).aemeasurable
  have hind : ∀ ω, (toMeasurable P s).indicator (fun _ => (1 : ℝ≥0∞)) ω ^ p.conjExponent =
      (toMeasurable P s).indicator (fun _ => (1 : ℝ≥0∞)) ω := fun ω => by
    by_cases hω : ω ∈ toMeasurable P s <;> simp [hω, hpq.symm.pos]
  simp only [hind, lintegral_indicator_const hm, one_mul, measure_toMeasurable, hq] at h
  refine (lintegral_mono fun ω => ?_).trans h
  by_cases hω : ω ∈ s
  · simp [hω, subset_toMeasurable P s hω]
  · simp [hω]

/-- The difference of the two centerings, before normalization. -/
lemma enorm_integral_sub_le (hf : IsRegularBoltzmannFlow β T f₀ f) (hHS : HardSphereFlowExists)
    (hPD : PastedFlowExists) {Γ L : ℕ} (hL : 0 < L) {Ψ : Phase → E} (hΨ : IsKineticObservable Ψ) {n : ℕ}
    (hn : 1 < n) :
    ∃ C M : ℝ, 0 ≤ C ∧ 0 ≤ M ∧ ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T,
      ‖(∫ ω, particleSum (hardSphereDynamics ε T) Ψ t ω ∂(grandCanonicalLaw ε f₀)) -
        ∫ ω, particleSum (pastedDynamics ε T Γ L) Ψ t ω ∂(grandCanonicalLaw ε f₀)‖ₑ ≤
      ENNReal.ofReal (C * activity ε) * (ENNReal.ofReal M ^ (1 / (n : ℝ)) *
        grandCanonicalLaw ε f₀ (discrepancySet ε T Γ L) ^ (1 - 1 / (n : ℝ))) := by
  obtain ⟨C, hC0, hC⟩ := norm_particleSum_le T hΨ
  obtain ⟨M, hM⟩ := energy_moment hf n
  refine ⟨2 * C, max M 0, by positivity, le_max_right _ _, fun ε hε t ht => ?_⟩
  have hμ := activity_pos hε.1
  have hmeas : Measurable fun ω => ENNReal.ofReal (particleEnergy ω / activity ε) :=
    (measurable_particleEnergy.div_const _).ennreal_ofReal
  rw [← integral_sub (integrable_hardSphere hf hHS hε hΨ ht) (integrable_pasted hf hPD hL hε hΨ ht)]
  refine (enorm_integral_le_lintegral_enorm _).trans
    ((lintegral_mono fun ω => enorm_sub_le hε.1 hC ht ω).trans ?_)
  simp only [indicator_const_mul]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  gcongr
  refine (lintegral_indicator_le_rpow _ hmeas.aemeasurable _ (p := n) (by exact_mod_cast hn)).trans ?_
  gcongr
  refine le_trans (le_of_eq (lintegral_congr fun ω => ?_))
    ((hM ε hε).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
  rw [ENNReal.rpow_natCast, ENNReal.ofReal_pow (div_nonneg (particleEnergy_nonneg ω) hμ.le)]

/-! ### The rate -/

/-- For large `n` the exponent of `ε` in the bound of the centerings is positive. -/
lemma exists_exponent {η : ℝ} (hη : 0 < η) : ∃ n : ℕ, 1 < n ∧ 0 < (1 + η) * (1 - 1 / (n : ℝ)) - 1 := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((1 + η) / η)
  have h1 : 1 < (1 + η) / η := by rw [lt_div_iff₀ hη]; linarith
  have hn1 : (1 : ℝ) < n := h1.trans hn
  have hn0 : (0 : ℝ) < n := by linarith
  refine ⟨n, by exact_mod_cast hn1, ?_⟩
  rw [div_lt_iff₀ hη] at hn
  have h2 : (1 + η) * (1 - 1 / (n : ℝ)) - 1 = (n * η - (1 + η)) / n := by field_simp; ring
  rw [h2]
  exact div_pos (by linarith) hn0

lemma tendsto_const_mul_rpow (c : ℝ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun ε : ℝ => c * ε ^ a) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun ε : ℝ => c * ε ^ a) (𝓝 0) (𝓝 (c * 0 ^ a)) :=
    ((Real.continuousAt_rpow_const 0 a (Or.inr ha.le)).tendsto).const_mul c
  rw [Real.zero_rpow ha.ne', mul_zero] at h
  exact h.mono_left nhdsWithin_le_nhds

/-- The powers of `ε` in the bound of the centerings: `ε μ ε^{(1+η)q} = ε^{(1+η)q - 1}`. -/
lemma power_identity {ε : ℝ} (hε : 0 < ε) (C M K η q : ℝ) (hK : 0 ≤ K) :
    ε * (C * activity ε * (M * (K * ε ^ (1 + η)) ^ q)) = C * M * K ^ q * ε ^ ((1 + η) * q - 1) := by
  rw [Real.mul_rpow hK (Real.rpow_nonneg hε.le _), ← Real.rpow_mul hε.le, Real.rpow_sub_one hε.ne', activity]
  field_simp

/-- The probability of a discrepancy tends to zero. -/
lemma tendsto_discrepancy {Γ L : ℕ} {η : ℝ} (hη : 0 < η) (hd : IsDiscrepancyBound T f₀ Γ L η) :
    Tendsto (fun ε => grandCanonicalLaw ε f₀ (discrepancySet ε T Γ L)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, ε₀, hε₀, hC⟩ := hd
  have h := ENNReal.tendsto_ofReal (tendsto_const_mul_rpow C (by linarith : 0 < 1 + η))
  rw [ENNReal.ofReal_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [Ioc_mem_nhdsGT hε₀] with ε hε using hC ε hε

end ComparisonAux

open ComparisonAux

/-- The two exact centerings differ by `o(1)` after normalization, uniformly in time. -/
theorem centering_difference (hf : IsRegularBoltzmannFlow β T f₀ f) (hHS : HardSphereFlowExists)
    (hPD : PastedFlowExists) {Γ L : ℕ} (hL : 0 < L) {η : ℝ} (hη : 0 < η) (hd : IsDiscrepancyBound T f₀ Γ L η)
    {Ψ : Phase → E} (hΨ : IsKineticObservable Ψ) :
    ∃ b : ℝ → ℝ, Tendsto b (𝓝[>] 0) (𝓝 0) ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc 0 T,
      ε * ‖(∫ ω, particleSum (hardSphereDynamics ε T) Ψ t ω ∂(grandCanonicalLaw ε f₀)) -
        ∫ ω, particleSum (pastedDynamics ε T Γ L) Ψ t ω ∂(grandCanonicalLaw ε f₀)‖ ≤ b ε := by
  obtain ⟨n, hn, ha⟩ := exists_exponent hη
  obtain ⟨C, M, hC, hM, hbound⟩ := enorm_integral_sub_le hf hHS hPD hL hΨ hn
  obtain ⟨K, ε₀, hε₀, hK⟩ := hd
  have hq : 0 ≤ 1 - 1 / (n : ℝ) := by
    have h1 : (1 : ℝ) < n := by exact_mod_cast hn
    rw [sub_nonneg, div_le_one (by linarith)]
    exact h1.le
  refine ⟨fun ε => C * M ^ (1 / (n : ℝ)) * max K 0 ^ (1 - 1 / (n : ℝ)) * ε ^ ((1 + η) * (1 - 1 / (n : ℝ)) - 1),
    tendsto_const_mul_rpow _ ha, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT hε₀, Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε hε1 t ht
  have hμ := activity_pos hε.1
  have hKε : 0 ≤ max K 0 * ε ^ (1 + η) := mul_nonneg (le_max_right _ _) (Real.rpow_nonneg hε.1.le _)
  have hP : grandCanonicalLaw ε f₀ (discrepancySet ε T Γ L) ≤ ENNReal.ofReal (max K 0 * ε ^ (1 + η)) :=
    (hK ε hε).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hε.1.le _)))
  have h : ‖(∫ ω, particleSum (hardSphereDynamics ε T) Ψ t ω ∂(grandCanonicalLaw ε f₀)) -
      ∫ ω, particleSum (pastedDynamics ε T Γ L) Ψ t ω ∂(grandCanonicalLaw ε f₀)‖ₑ ≤
      ENNReal.ofReal (C * activity ε * (M ^ (1 / (n : ℝ)) * (max K 0 * ε ^ (1 + η)) ^ (1 - 1 / (n : ℝ)))) := by
    refine (hbound ε hε1 t ht).trans ?_
    rw [ENNReal.ofReal_mul (mul_nonneg hC hμ.le), ENNReal.ofReal_mul (Real.rpow_nonneg hM _),
      ← ENNReal.ofReal_rpow_of_nonneg hM (by positivity), ← ENNReal.ofReal_rpow_of_nonneg hKε hq]
    gcongr
  rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  exact (mul_le_mul_of_nonneg_left h hε.1.le).trans (le_of_eq (power_identity hε.1 _ _ _ _ _ (le_max_right _ _)))

/-- The hard-sphere field and the pasted field are uniformly close, with probability tending to one. -/
theorem hardSphere_close (hf : IsRegularBoltzmannFlow β T f₀ f) (hHS : HardSphereFlowExists)
    (hPD : PastedFlowExists) {Γ L : ℕ} (hL : 0 < L) {η : ℝ} (hη : 0 < η) (hd : IsDiscrepancyBound T f₀ Γ L η)
    {Ψ : Phase → E} (hΨ : IsKineticObservable Ψ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun ε => grandCanonicalLaw ε f₀ {ω | ∃ t : Icc (0 : ℝ) T,
      δ ≤ ‖centeredField ε f₀ (hardSphereDynamics ε T) Ψ t ω -
        centeredField ε f₀ (pastedDynamics ε T Γ L) Ψ t ω‖}) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨b, hb, hcenter⟩ := centering_difference hf hHS hPD hL hη hd hΨ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_discrepancy hη hd)
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hcenter, hb.eventually (gt_mem_nhds hδ), self_mem_nhdsWithin] with ε hε hbδ hε0
  refine measure_mono fun ω hω => ?_
  obtain ⟨t, ht⟩ := hω
  by_contra hne
  refine absurd ((ht.trans_eq ?_).trans (hε t t.2)) (not_le.2 hbδ)
  rw [centeredField, centeredField, particleSum_congr Ψ hne t.2, ← smul_sub, sub_sub_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg (le_of_lt hε0), norm_sub_rev]

end HardSphereFluctuations.Proofs.Kinetic
