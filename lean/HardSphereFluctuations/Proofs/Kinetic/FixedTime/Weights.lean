-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Cumulants
public import HardSphereFluctuations.Proofs.Kinetic.FixedTime.Signed

@[expose] public section

/-!
# Velocity moments of the cumulants at one time, and square integrability of the field

The bounds (2.3) for the records with the largest speed `V` give velocity moments of the cumulants of the phase points
at one time, since `|v(t)| ≤ V` (`phaseCumulant_weight_le`). The moments of the energy show that all integrals in the
second moment formula (2.6) are finite for `ε ≤ 1`, so that
`𝔼‖ζ_t(g)‖² = ∫ ‖g‖² dc₁ + μ ∫ ⟪g, g⟫ dc₂` (`lintegral_centeredField_sq`).
-/

namespace HardSphereFluctuations.Proofs.Kinetic.FixedTimeAux

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace
open MeasureTheory Set Filter

variable {β T : ℝ} {f₀ : Vec3 → Vec3 → ℝ} {f : ℝ → Vec3 → Vec3 → ℝ}

lemma activity_pos {ε : ℝ} (hε : 0 < ε) : 0 < activity ε := by unfold activity; positivity

lemma sq_mul_activity {ε : ℝ} (hε : 0 < ε) : ε ^ 2 * activity ε = 1 :=
  mul_inv_cancel₀ (by positivity)

/-! ### Measurability of the records -/

lemma ensemblePart_absolutelyContinuous (ε : ℝ) (f₀ : Vec3 → Vec3 → ℝ) (N : ℕ) :
    ensemblePart ε f₀ N ≪ (volume : Measure (Fin N → Phase)) := by
  unfold ensemblePart ensembleWeight
  exact Measure.smul_absolutelyContinuous.trans (Measure.smul_absolutelyContinuous.trans
    ((withDensity_absolutelyContinuous _ _).trans Measure.absolutelyContinuous_restrict))

lemma pasted_flow_aemeasurable (hPD : PastedFlowExists) (hT : 0 < T) {Γ L : ℕ} (hL : 0 < L) {ε : ℝ} (hε : 0 < ε)
    (N : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    AEMeasurable (fun z : Fin N → Phase => pastedDynamics ε T Γ L N z t) :=
  (hPD ε T Γ L hε hT hL N).2 t ht

lemma phaseRecord_aemeasurable (hPD : PastedFlowExists) (hT : 0 < T) {Γ L : ℕ} (hL : 0 < L) {ε : ℝ} (hε : 0 < ε)
    {t : ℝ} (ht : t ∈ Icc 0 T) (N : ℕ) (i : Fin N) :
    AEMeasurable (fun z => phaseRecord (pastedDynamics ε T Γ L) (fun _ : Fin 1 => t) N z i)
      (ensemblePart ε f₀ N) := by
  refine AEMeasurable.mono_ac ?_ (ensemblePart_absolutelyContinuous ε f₀ N)
  exact AEMeasurable.of_eval fun _ =>
    (measurable_pi_apply i).comp_aemeasurable (pasted_flow_aemeasurable hPD hT hL hε N ht)

/-- The records of Lemma 2.2 for the time `t` and the empty interval at `0`. -/
noncomputable abbrev speedRecord (ε T : ℝ) (Γ L : ℕ) (t : ℝ) : RecordRule ((Fin 1 → Phase) × ℝ × ℝ) :=
  markedRecord ε T (pastedDynamics ε T Γ L) 0 0 fun _ : Fin 1 => t

lemma speedRecord_aemeasurable (hPD : PastedFlowExists) (hT : 0 < T) {Γ L : ℕ} (hL : 0 < L) {ε : ℝ} (hε : 0 < ε)
    {t : ℝ} (ht : t ∈ Icc 0 T) (N : ℕ) (i : Fin N) :
    AEMeasurable (fun z => speedRecord ε T Γ L t N z i) (ensemblePart ε f₀ N) := by
  refine AEMeasurable.mono_ac ?_ (ensemblePart_absolutelyContinuous ε f₀ N)
  exact markedRecord_aemeasurable hε hT (pastedRule_fair _ _ _ _) N volume
    (fun s hs => pasted_flow_aemeasurable hPD hT hL hε N hs) le_rfl le_rfl hT.le _ (fun _ => ht) i

/-! ### The cumulants live where the records live -/

/-- If all records lie in `A`, then the cumulants are concentrated on the tuples with entries in `A`. -/
lemma cumulant_ae_mem {R : Type*} [MeasurableSpace R] (hf : IsRegularBoltzmannFlow β T f₀ f) {ε : ℝ} (hε : 0 < ε)
    (ρ : RecordRule R) (hρ : ∀ (N : ℕ) (i : Fin N), AEMeasurable (fun z => ρ N z i) (ensemblePart ε f₀ N))
    {A : Set R} (hA : MeasurableSet A) {a₀ : R} (ha₀ : a₀ ∈ A) (hmem : ∀ N z i, ρ N z i ∈ A) (r : ℕ) :
    ∀ᵐ q ∂(factorialCumulant (factorialMeasure ε f₀ ρ) r).totalVariation, ∀ i, q i ∈ A := by
  classical
  let p : R → R := fun x => if x ∈ A then x else a₀
  have hp : Measurable p := Measurable.ite hA measurable_id measurable_const
  have hpA : ∀ x, p x ∈ A := fun x => by
    by_cases hx : x ∈ A
    · simp [p, hx]
    · simpa [p, hx] using ha₀
  have heq : (fun N z i => p (ρ N z i)) = ρ := by
    funext N z i
    simp [p, hmem N z i]
  have hle := totalVariation_cumulant_map_le hf hε ρ hρ hp r
  rw [heq] at hle
  refine hle.absolutelyContinuous.ae_le ?_
  have hpm : Measurable fun (q : Fin r → R) i => p (q i) :=
    Measurable.of_eval fun i => hp.comp (measurable_pi_apply i)
  have hset : MeasurableSet {q : Fin r → R | ∀ i, q i ∈ A} := by
    have : {q : Fin r → R | ∀ i, q i ∈ A} = ⋂ i, (fun q : Fin r → R => q i) ⁻¹' A := by ext q; simp
    rw [this]
    exact MeasurableSet.iInter fun i => measurable_pi_apply i hA
  exact (ae_map_iff hpm.aemeasurable hset).2 (Eventually.of_forall fun q i => hpA (q i))

/-- The records with speed at most `V`. -/
def speedSet : Set ((Fin 1 → Phase) × ℝ × ℝ) := {x | norm3 (x.1 0).2 ≤ x.2.1}

lemma measurableSet_speedSet : MeasurableSet speedSet := by
  refine (isClosed_le ?_ (continuous_fst.comp continuous_snd)).measurableSet
  exact continuous_norm3.comp (continuous_snd.comp ((continuous_apply 0).comp continuous_fst))

lemma speedRecord_mem {ε : ℝ} (hε : 0 < ε) (Γ L : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) (N : ℕ) (z : Fin N → Phase)
    (i : Fin N) : speedRecord ε T Γ L t N z i ∈ speedSet :=
  (speed_le_maxSpeed hε (pastedRule_fair ε (T / L) Γ L) N z i).1 t ht

/-! ### Velocity moments of the cumulants at one time -/

lemma tupleWeight_le_speedWeight {r : ℕ} (d : ℕ) {q : Fin r → (Fin 1 → Phase) × ℝ × ℝ}
    (hq : ∀ i, q i ∈ speedSet) : tupleWeight d (fun i => (q i).1) ≤ speedWeight (d : ℝ) q := by
  unfold tupleWeight speedWeight
  refine Finset.prod_le_prod₀ (fun i _ => ?_) fun i _ => ?_
  · exact pow_nonneg (by linarith [norm3_nonneg ((q i).1 0).2]) d
  · rw [Real.rpow_natCast]
    have h0 := norm3_nonneg ((q i).1 0).2
    have h1 : norm3 ((q i).1 0).2 ≤ (q i).2.1 := hq i
    gcongr

/-- `∫ ∏_i (1 + |v_i|)^d d|c_r| ≤ C μ^{1-r}` for the cumulants of the phase points at any one time in `[0, T]`. -/
theorem phaseCumulant_weight_le (hf : IsRegularBoltzmannFlow β T f₀ f) (hPD : PastedFlowExists) {Γ L : ℕ}
    (hL : 0 < L) (hMB : MarkBounds T f₀ Γ L) {r : ℕ} (hr : 1 ≤ r) (hr4 : r ≤ 4) (d : ℕ) :
    ∃ C ε₀ : ℝ, 0 ≤ C ∧ 0 < ε₀ ∧ ∀ ε ∈ Ioc 0 ε₀, ∀ t ∈ Icc 0 T,
      ENNReal.ofReal (activity ε ^ (r - 1)) *
        ∫⁻ q, ENNReal.ofReal (tupleWeight d q)
          ∂(phaseCumulant ε T f₀ Γ L (fun _ : Fin 1 => t) r).totalVariation ≤ ENNReal.ofReal C := by
  obtain ⟨C, ε₀, hε₀, hb⟩ := hMB r hr hr4 (d : ℝ) 1 (Nat.cast_nonneg d) one_pos 1
  refine ⟨|C|, ε₀, abs_nonneg C, hε₀, fun ε hε t ht => ?_⟩
  have hT := hf.time_pos
  have hμ : 0 < activity ε ^ (r - 1) := pow_pos (activity_pos hε.1) _
  have h1 := (hb ε hε 0 0 le_rfl le_rfl hT.le (fun _ => t) fun _ => ht).1
  have hmap := totalVariation_cumulant_map_le hf hε.1 (speedRecord ε T Γ L t)
    (fun N i => speedRecord_aemeasurable hPD hT hL hε.1 ht N i) (measurable_fst (α := Fin 1 → Phase)) r
  have hpm : Measurable fun (q : Fin r → (Fin 1 → Phase) × ℝ × ℝ) i => (q i).1 :=
    Measurable.of_eval fun i => measurable_fst.comp (measurable_pi_apply i)
  have hwm : Measurable fun q : Tuple r => ENNReal.ofReal (tupleWeight d q) :=
    (continuous_tupleWeight d).measurable.ennreal_ofReal
  have hae := cumulant_ae_mem hf hε.1 (speedRecord ε T Γ L t)
    (fun N i => speedRecord_aemeasurable hPD hT hL hε.1 ht N i) measurableSet_speedSet
    (a₀ := (fun _ => (0, 0), 0, 0)) (by simp [speedSet, norm3_zero]) (speedRecord_mem hε.1 Γ L ht) r
  have h2 : ∫⁻ q, ENNReal.ofReal (tupleWeight d q)
      ∂(phaseCumulant ε T f₀ Γ L (fun _ : Fin 1 => t) r).totalVariation ≤
        ENNReal.ofReal (C * (activity ε ^ (r - 1))⁻¹) := by
    refine (lintegral_mono' hmap le_rfl).trans ?_
    rw [lintegral_map hwm hpm]
    refine le_trans (lintegral_mono_ae ?_) h1
    filter_upwards [hae] with q hq
    exact ENNReal.ofReal_le_ofReal (tupleWeight_le_speedWeight d hq)
  calc _ ≤ ENNReal.ofReal (activity ε ^ (r - 1)) * ENNReal.ofReal (C * (activity ε ^ (r - 1))⁻¹) := by gcongr
    _ = ENNReal.ofReal C := by
        rw [← ENNReal.ofReal_mul hμ.le]
        congr 1
        field_simp
    _ ≤ ENNReal.ofReal |C| := ENNReal.ofReal_le_ofReal (le_abs_self C)

/-! ### Moments of the energy -/

lemma particleEnergy_nonneg (ω : Config) : 0 ≤ particleEnergy ω :=
  Finset.sum_nonneg fun i _ => by linarith [normSq3_nonneg' (ω.2 i).2]

lemma card_le_particleEnergy (ω : Config) : (ω.1 : ℝ) ≤ particleEnergy ω := by
  unfold particleEnergy
  calc (ω.1 : ℝ) = ∑ _i : Fin ω.1, (1 : ℝ) := by simp
    _ ≤ _ := Finset.sum_le_sum fun i _ => by linarith [normSq3_nonneg' (ω.2 i).2]

lemma measurable_particleEnergy : Measurable particleEnergy := by
  intro s hs
  refine MeasurableSpace.measurableSet_iInf.2 fun N => ?_
  have h : Measurable fun z : Fin N → Phase => ∑ i, (1 + normSq3 (z i).2) := by
    refine Finset.measurable_sum _ fun i _ => ?_
    exact measurable_const.add (continuous_normSq3.measurable.comp (measurable_snd.comp (measurable_pi_apply i)))
  exact h hs

/-- The energy at time `t` is the initial energy. -/
lemma sum_energy_dynamics {ε : ℝ} (hε : 0 < ε) (Γ L : ℕ) (ω : Config) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∑ i, (1 + normSq3 (pastedDynamics ε T Γ L ω.1 ω.2 t i).2) = particleEnergy ω := by
  unfold particleEnergy
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  congr 1
  exact dynamics_energy hε (pastedRule_fair ε (T / L) Γ L) ω.1 ω.2 ht

lemma energy_dynamics_le {ε : ℝ} (hε : 0 < ε) (Γ L : ℕ) (ω : Config) {t : ℝ} (ht : t ∈ Icc 0 T) (i : Fin ω.1) :
    1 + normSq3 (pastedDynamics ε T Γ L ω.1 ω.2 t i).2 ≤ particleEnergy ω := by
  rw [← sum_energy_dynamics hε Γ L ω ht]
  exact Finset.single_le_sum (f := fun i => 1 + normSq3 (pastedDynamics ε T Γ L ω.1 ω.2 t i).2)
    (fun j _ => by linarith [normSq3_nonneg' (pastedDynamics ε T Γ L ω.1 ω.2 t j).2]) (Finset.mem_univ i)

lemma lintegral_energy_pow_lt_top (hf : IsRegularBoltzmannFlow β T f₀ f) {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) (c : ℝ)
    (p : ℕ) : ∫⁻ ω, ENNReal.ofReal (c * particleEnergy ω ^ p) ∂(grandCanonicalLaw ε f₀) < ∞ := by
  obtain ⟨C, hC⟩ := energy_moment hf p
  have hμ := activity_pos hε.1
  have h1 : ∀ ω, ENNReal.ofReal (c * particleEnergy ω ^ p) ≤
      ENNReal.ofReal (|c| * activity ε ^ p) * ENNReal.ofReal ((particleEnergy ω / activity ε) ^ p) := by
    intro ω
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : |c| * activity ε ^ p * (particleEnergy ω / activity ε) ^ p = |c| * particleEnergy ω ^ p := by
      rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ hμ.ne']
    rw [h2]
    exact mul_le_mul_of_nonneg_right (le_abs_self c) (pow_nonneg (particleEnergy_nonneg ω) p)
  refine (lintegral_mono h1).trans_lt ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((hC ε hε).trans_lt ENNReal.ofReal_lt_top)

/-- The expectation as a sum over the number of particles. -/
lemma lintegral_grandCanonicalLaw (ε : ℝ) (f₀ : Vec3 → Vec3 → ℝ) {G : Config → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω, G ω ∂(grandCanonicalLaw ε f₀) = ∑' N, ∫⁻ z, G ⟨N, z⟩ ∂(ensemblePart ε f₀ N) := by
  unfold grandCanonicalLaw
  rw [lintegral_sum_measure]
  refine tsum_congr fun N => lintegral_map hG ?_
  intro s hs
  exact MeasurableSpace.measurableSet_iInf.1 hs N

lemma card_embedding_le (r N : ℕ) : (Fintype.card (Fin r ↪ Fin N) : ℝ) ≤ (N : ℝ) ^ r := by
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  exact_mod_cast Nat.descFactorial_le_pow N r

/-- A function of `r` records that is bounded by a power of the energy has a finite integral against the factorial
measure of order `r`. -/
lemma lintegral_factorialMeasure_lt_top (hf : IsRegularBoltzmannFlow β T f₀ f) {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1)
    {R : Type*} [MeasurableSpace R] (ρ : RecordRule R)
    (hρ : ∀ (N : ℕ) (i : Fin N), AEMeasurable (fun z => ρ N z i) (ensemblePart ε f₀ N)) {r : ℕ}
    {G : (Fin r → R) → ℝ≥0∞} (hG : Measurable G) {c : ℝ} (hc : 0 ≤ c) {p : ℕ}
    (hb : ∀ (N : ℕ) (z : Fin N → Phase) (e : Fin r ↪ Fin N),
      G (fun k => ρ N z (e k)) ≤ ENNReal.ofReal (c * particleEnergy ⟨N, z⟩ ^ p)) :
    ∫⁻ q, G q ∂(factorialMeasure ε f₀ ρ r) < ∞ := by
  unfold factorialMeasure
  rw [lintegral_smul_measure, lintegral_sum_measure, smul_eq_mul]
  have hμ : 0 < activity ε ^ r := pow_pos (activity_pos hε.1) r
  refine ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (ENNReal.ofReal_pos.2 hμ)) ?_
  refine lt_of_le_of_lt ?_ (lintegral_energy_pow_lt_top hf hε c (p + r))
  rw [lintegral_grandCanonicalLaw ε f₀
    ((measurable_particleEnergy.pow_const (p + r)).const_mul c).ennreal_ofReal]
  refine ENNReal.tsum_le_tsum fun N => ?_
  rw [lintegral_finsetSum_measure]
  have h1 : ∀ e : Fin r ↪ Fin N, ∫⁻ q, G q ∂(ensemblePart ε f₀ N).map (fun z k => ρ N z (e k)) ≤
      ∫⁻ z, ENNReal.ofReal (c * particleEnergy ⟨N, z⟩ ^ p) ∂(ensemblePart ε f₀ N) := by
    intro e
    rw [lintegral_map' hG.aemeasurable (AEMeasurable.of_eval fun k => hρ N (e k))]
    exact lintegral_mono fun z => hb N z e
  refine (Finset.sum_le_sum fun e _ => h1 e).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
  refine lintegral_mono fun z => ?_
  have h0 := particleEnergy_nonneg ⟨N, z⟩
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : (Fintype.card (Fin r ↪ Fin N) : ℝ) ≤ particleEnergy ⟨N, z⟩ ^ r :=
    (card_embedding_le r N).trans (pow_le_pow_left₀ (Nat.cast_nonneg N) (card_le_particleEnergy ⟨N, z⟩) r)
  calc (Fintype.card (Fin r ↪ Fin N) : ℝ) * (c * particleEnergy ⟨N, z⟩ ^ p)
      ≤ particleEnergy ⟨N, z⟩ ^ r * (c * particleEnergy ⟨N, z⟩ ^ p) := by gcongr
    _ = c * particleEnergy ⟨N, z⟩ ^ (p + r) := by rw [pow_add]; ring

/-! ### Tests of cubic growth -/

section Test

variable {E : Type*} [NormedAddCommGroup E]

lemma cubic_le (v : Vec3) : (1 + norm3 v) ^ 3 ≤ 4 * (1 + normSq3 v) ^ 2 := by
  have h0 := norm3_nonneg v
  rw [← norm3_sq]
  nlinarith [sq_nonneg (norm3 v - 1), sq_nonneg (norm3 v ^ 2 - norm3 v), pow_nonneg h0 3, pow_nonneg h0 4]

/-- A test of cubic growth along the pasted motion is at most `4 K Y²`. -/
lemma norm_test_le {g : Phase → E} {K : ℝ} (hK : 0 ≤ K) (hg : ∀ z, ‖g z‖ ≤ K * (1 + norm3 z.2) ^ 3) {ε : ℝ}
    (hε : 0 < ε) (Γ L : ℕ) (ω : Config) {t : ℝ} (ht : t ∈ Icc 0 T) (i : Fin ω.1) :
    ‖g (pastedDynamics ε T Γ L ω.1 ω.2 t i)‖ ≤ 4 * K * particleEnergy ω ^ 2 := by
  have h1 := energy_dynamics_le hε Γ L ω ht i
  have h2 := normSq3_nonneg' (pastedDynamics ε T Γ L ω.1 ω.2 t i).2
  calc _ ≤ K * (1 + norm3 (pastedDynamics ε T Γ L ω.1 ω.2 t i).2) ^ 3 := hg _
    _ ≤ K * (4 * (1 + normSq3 (pastedDynamics ε T Γ L ω.1 ω.2 t i).2) ^ 2) := by gcongr; exact cubic_le _
    _ ≤ K * (4 * particleEnergy ω ^ 2) := by gcongr
    _ = 4 * K * particleEnergy ω ^ 2 := by ring

lemma norm_particleSum_test_le {g : Phase → E} {K : ℝ} (hK : 0 ≤ K) (hg : ∀ z, ‖g z‖ ≤ K * (1 + norm3 z.2) ^ 3)
    {ε : ℝ} (hε : 0 < ε) (Γ L : ℕ) (ω : Config) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖particleSum (pastedDynamics ε T Γ L) g t ω‖ ≤ 4 * K * particleEnergy ω ^ 3 := by
  have h0 := particleEnergy_nonneg ω
  calc _ ≤ ∑ i, ‖g (pastedDynamics ε T Γ L ω.1 ω.2 t i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin ω.1, 4 * K * particleEnergy ω ^ 2 :=
        Finset.sum_le_sum fun i _ => norm_test_le hK hg hε Γ L ω ht i
    _ = ω.1 * (4 * K * particleEnergy ω ^ 2) := by simp
    _ ≤ particleEnergy ω * (4 * K * particleEnergy ω ^ 2) := by gcongr; exact card_le_particleEnergy ω
    _ = 4 * K * particleEnergy ω ^ 3 := by ring

variable [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]

lemma centeredField_test_aestronglyMeasurable (hf : IsRegularBoltzmannFlow β T f₀ f) (hPD : PastedFlowExists)
    {Γ L : ℕ} (hL : 0 < L) {ε : ℝ} (hε : 0 < ε) {g : Phase → E} (hgc : Continuous g) {t : ℝ} (ht : t ∈ Icc 0 T) :
    AEStronglyMeasurable (centeredField ε f₀ (pastedDynamics ε T Γ L) g t) (grandCanonicalLaw ε f₀) :=
  centeredField_aestronglyMeasurable hf hε
    (fun N _ hs => (pasted_flow_aemeasurable hPD hf.time_pos hL hε N hs).mono_measure Measure.restrict_le_self)
    hgc ht

lemma particleSum_memLp (hf : IsRegularBoltzmannFlow β T f₀ f) (hPD : PastedFlowExists) {Γ L : ℕ} (hL : 0 < L)
    {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) {g : Phase → E} (hgc : Continuous g) {K : ℝ} (hK : 0 ≤ K)
    (hg : ∀ z, ‖g z‖ ≤ K * (1 + norm3 z.2) ^ 3) {t : ℝ} (ht : t ∈ Icc 0 T) :
    MemLp (particleSum (pastedDynamics ε T Γ L) g t) 2 (grandCanonicalLaw ε f₀) := by
  have hm : AEStronglyMeasurable (particleSum (pastedDynamics ε T Γ L) g t) (grandCanonicalLaw ε f₀) := by
    have h1 := ((centeredField_test_aestronglyMeasurable hf hPD hL hε.1 hgc ht (Γ := Γ)).const_smul ε⁻¹).add
      (aestronglyMeasurable_const
        (b := ∫ ω', particleSum (pastedDynamics ε T Γ L) g t ω' ∂(grandCanonicalLaw ε f₀)))
    refine h1.congr (Eventually.of_forall fun ω => ?_)
    simp only [Pi.add_apply, Pi.smul_apply, centeredField]
    rw [inv_smul_smul₀ hε.1.ne', sub_add_cancel]
  refine (memLp_two_iff_integrable_sq_norm hm).2 ⟨(hm.norm.pow 2), ?_⟩
  refine lt_of_le_of_lt (lintegral_mono fun ω => ?_) (lintegral_energy_pow_lt_top hf hε ((4 * K) ^ 2) 6)
  rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ‖particleSum (pastedDynamics ε T Γ L) g t ω‖ ^ 2 ≤ (4 * K * particleEnergy ω ^ 3) ^ 2 := by
        gcongr; exact norm_particleSum_test_le hK hg hε.1 Γ L ω ht
    _ = (4 * K) ^ 2 * particleEnergy ω ^ 6 := by ring

lemma particleSum_integrable (hf : IsRegularBoltzmannFlow β T f₀ f) (hPD : PastedFlowExists) {Γ L : ℕ} (hL : 0 < L)
    {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) {g : Phase → E} (hgc : Continuous g) {K : ℝ} (hK : 0 ≤ K)
    (hg : ∀ z, ‖g z‖ ≤ K * (1 + norm3 z.2) ^ 3) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Integrable (particleSum (pastedDynamics ε T Γ L) g t) (grandCanonicalLaw ε f₀) := by
  have := grandCanonicalLaw_isProbabilityMeasure hf hε.1
  exact (particleSum_memLp hf hPD hL hε hgc hK hg ht).integrable one_le_two

lemma centeredField_memLp (hf : IsRegularBoltzmannFlow β T f₀ f) (hPD : PastedFlowExists) {Γ L : ℕ} (hL : 0 < L)
    {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) {g : Phase → E} (hgc : Continuous g) {K : ℝ} (hK : 0 ≤ K)
    (hg : ∀ z, ‖g z‖ ≤ K * (1 + norm3 z.2) ^ 3) {t : ℝ} (ht : t ∈ Icc 0 T) :
    MemLp (centeredField ε f₀ (pastedDynamics ε T Γ L) g t) 2 (grandCanonicalLaw ε f₀) := by
  have := grandCanonicalLaw_isProbabilityMeasure hf hε.1
  exact ((particleSum_memLp hf hPD hL hε hgc hK hg ht).sub (memLp_const _)).const_smul ε

/-! ### The second moment of the field -/

/-- `∫ ‖g‖² dc₁ + μ ∫ ⟪g, g⟫ dc₂` for the cumulants of the phase points at time `t`. -/
noncomputable def cumulantForm (ε T : ℝ) (f₀ : Vec3 → Vec3 → ℝ) (Γ L : ℕ) (t : ℝ) (g : Phase → E) : ℝ :=
  activity ε ^ (1 - 1) *
      signedIntegral (phaseCumulant ε T f₀ Γ L (fun _ : Fin 1 => t) 1) (fun q => ‖g (q 0 0)‖ ^ 2) +
    activity ε ^ (2 - 1) *
      signedIntegral (phaseCumulant ε T f₀ Γ L (fun _ : Fin 1 => t) 2) (fun q => ⟪g (q 0 0), g (q 1 0)⟫_ℝ)

/-- (2.6) for the field at one time. -/
lemma integral_centeredField_sq (hf : IsRegularBoltzmannFlow β T f₀ f) (hPD : PastedFlowExists) {Γ L : ℕ}
    (hL : 0 < L) {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) {g : Phase → E} (hgc : Continuous g) {K : ℝ} (hK : 0 ≤ K)
    (hg : ∀ z, ‖g z‖ ≤ K * (1 + norm3 z.2) ^ 3) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∫ ω, ‖centeredField ε f₀ (pastedDynamics ε T Γ L) g t ω‖ ^ 2 ∂(grandCanonicalLaw ε f₀) =
      cumulantForm ε T f₀ Γ L t g := by
  have hT := hf.time_pos
  set ρ := phaseRecord (pastedDynamics ε T Γ L) (fun _ : Fin 1 => t) with hρdef
  have hρ : ∀ (N : ℕ) (i : Fin N), AEMeasurable (fun z => ρ N z i) (ensemblePart ε f₀ N) :=
    fun N i => phaseRecord_aemeasurable hPD hT hL hε.1 ht N i
  have hg' : Continuous fun q : Fin 1 → Phase => g (q 0) := hgc.comp (continuous_apply 0)
  have hbound : ∀ (N : ℕ) (z : Fin N → Phase) (i : Fin N),
      ‖g (ρ N z i 0)‖ₑ ≤ ENNReal.ofReal (4 * K * particleEnergy ⟨N, z⟩ ^ 2) := fun N z i => by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (norm_test_le hK hg hε.1 Γ L ⟨N, z⟩ ht i)
  have h1 : ∫⁻ q, ‖g (q 0 0)‖ₑ ^ 2 ∂(factorialMeasure ε f₀ ρ 1) < ∞ := by
    refine lintegral_factorialMeasure_lt_top hf hε ρ hρ (c := (4 * K) ^ 2) (p := 4) ?_ (by positivity) ?_
    · exact (hg'.comp (continuous_apply 0)).enorm.measurable.pow_const 2
    · intro N z e
      have h0 := particleEnergy_nonneg ⟨N, z⟩
      calc ‖g (ρ N z (e 0) 0)‖ₑ ^ 2 ≤ ENNReal.ofReal (4 * K * particleEnergy ⟨N, z⟩ ^ 2) ^ 2 := by
            gcongr; exact hbound N z (e 0)
        _ = ENNReal.ofReal ((4 * K) ^ 2 * particleEnergy ⟨N, z⟩ ^ 4) := by
            rw [← ENNReal.ofReal_pow (by positivity)]; congr 1; ring
  have h2 : ∫⁻ q, ‖g (q 0 0)‖ₑ * ‖g (q 1 0)‖ₑ ∂(factorialMeasure ε f₀ ρ 2) < ∞ := by
    refine lintegral_factorialMeasure_lt_top hf hε ρ hρ (c := (4 * K) ^ 2) (p := 4) ?_ (by positivity) ?_
    · exact (hg'.comp (continuous_apply 0)).enorm.measurable.mul (hg'.comp (continuous_apply 1)).enorm.measurable
    · intro N z e
      have h0 := particleEnergy_nonneg ⟨N, z⟩
      calc ‖g (ρ N z (e 0) 0)‖ₑ * ‖g (ρ N z (e 1) 0)‖ₑ
          ≤ ENNReal.ofReal (4 * K * particleEnergy ⟨N, z⟩ ^ 2) *
              ENNReal.ofReal (4 * K * particleEnergy ⟨N, z⟩ ^ 2) :=
            mul_le_mul' (hbound N z (e 0)) (hbound N z (e 1))
        _ = ENNReal.ofReal ((4 * K) ^ 2 * particleEnergy ⟨N, z⟩ ^ 4) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have key := second_central_moment hf hε.1 ρ hρ (fun q : Fin 1 → Phase => g (q 0)) hg'.stronglyMeasurable h1 h2
  have hS : ∀ ω, markSum ρ (fun q : Fin 1 → Phase => g (q 0)) ω = particleSum (pastedDynamics ε T Γ L) g t ω :=
    fun ω => rfl
  simp only [hS] at key
  have h3 : ∀ ω, ‖centeredField ε f₀ (pastedDynamics ε T Γ L) g t ω‖ ^ 2 =
      ε ^ 2 * ‖particleSum (pastedDynamics ε T Γ L) g t ω -
        ∫ ω', particleSum (pastedDynamics ε T Γ L) g t ω' ∂(grandCanonicalLaw ε f₀)‖ ^ 2 := fun ω => by
    unfold centeredField
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have h4 := sq_mul_activity hε.1
  rw [integral_congr_ae (Eventually.of_forall h3), integral_const_mul, key]
  unfold cumulantForm phaseCumulant
  rw [← hρdef]
  simp only [Nat.sub_self, pow_zero, one_mul, Nat.add_one_sub_one, pow_one]
  set a := signedIntegral (factorialCumulant (factorialMeasure ε f₀ ρ) 1) fun q => ‖g (q 0 0)‖ ^ 2
  set b := signedIntegral (factorialCumulant (factorialMeasure ε f₀ ρ) 2) fun q => ⟪g (q 0 0), g (q 1 0)⟫_ℝ
  calc ε ^ 2 * (activity ε * a + activity ε ^ 2 * b)
      = (ε ^ 2 * activity ε) * a + (ε ^ 2 * activity ε) * activity ε * b := by ring
    _ = a + activity ε * b := by rw [h4]; ring

lemma lintegral_centeredField_sq (hf : IsRegularBoltzmannFlow β T f₀ f) (hPD : PastedFlowExists) {Γ L : ℕ}
    (hL : 0 < L) {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) {g : Phase → E} (hgc : Continuous g) {K : ℝ} (hK : 0 ≤ K)
    (hg : ∀ z, ‖g z‖ ≤ K * (1 + norm3 z.2) ^ 3) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∫⁻ ω, ‖centeredField ε f₀ (pastedDynamics ε T Γ L) g t ω‖ₑ ^ 2 ∂(grandCanonicalLaw ε f₀) =
      ENNReal.ofReal (cumulantForm ε T f₀ Γ L t g) := by
  have hL2 := centeredField_memLp hf hPD hL hε hgc hK hg ht (Γ := Γ)
  rw [← integral_centeredField_sq hf hPD hL hε hgc hK hg ht,
    ofReal_integral_eq_lintegral_ofReal ((memLp_two_iff_integrable_sq_norm hL2.aestronglyMeasurable).1 hL2)
      (Eventually.of_forall fun ω => by positivity)]
  refine lintegral_congr fun ω => ?_
  rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

end Test

end HardSphereFluctuations.Proofs.Kinetic.FixedTimeAux
