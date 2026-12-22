-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.FunctionTheory
public import HardSphereFluctuations.Lemma62.FieldFeatures
public import HardSphereFluctuations.Lemma62.GaussianExtension
public import HardSphereFluctuations.Lemma62.TestDensity
public import HardSphereFluctuations.Lemma62.MildEnergySolution

@[expose] public section

/-!
# Assembly of Lemma 6.2 for functions and for the kinetic field
-/

namespace HardSphereFluctuations.Lemma62.FunctionSolutions

open scoped BigOperators ENNReal
open MeasureTheory Set Filter Topology ProbabilityTheory
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Operators

/-- The index set of the kinetic field. -/
def kineticTests (T : ℝ) : Set (ℝ × (Vec3 → Vec3 → ℝ)) :=
  {p | p.1 ∈ Set.Icc (0 : ℝ) T ∧ IsKineticTest p.2}

theorem kineticTests_subset (T δ : ℝ) : kineticTests T ⊆ finiteEnergyTests T δ := fun _ hp =>
  ⟨hp.1, finiteEnergy_of_isKineticTest hp.2⟩

/-- On its tests the covariance (5.2) of the kinetic field is the covariance along the energy
evolution. -/
theorem kineticCov_eq_energyCov {T G C_F κ δ C : ℝ} (hκ : 0 < κ) {F g : ℝ → Vec3 → Vec3 → ℝ}
    (hBG : Assembly.IsTheorem41Background T G C_F κ F g) (H : HomogeneousTheory κ T δ C F)
    {p q : ℝ × (Vec3 → Vec3 → ℝ)} (hp : p ∈ kineticTests T) (hq : q ∈ kineticTests T) :
    kineticCov κ F p q = energyCov κ δ F p q := by
  have key : ∀ a ∈ kineticTests T, ∀ s ∈ Set.Icc (0 : ℝ) a.1,
      Function.uncurry (mildEvolution κ F a.1 a.2 s) =ᵐ[phM]
        Function.uncurry (energyEvolution κ δ F a.1 a.2 s) := fun a ha => by
    have hf := finiteEnergy_of_isKineticTest (δ := δ) ha.2
    exact H.unique a.1 ha.1 a.2 hf.1 _ _
      (MildEvolution.mildEvolution_isEnergySolution hκ hBG ha.2 ha.1)
      (H.energyEvolution_spec ha.1 hf.1 hf.2)
  exact evolutionCov_congr (U := fun a => mildEvolution κ F a.1 a.2)
    (U' := fun a => energyEvolution κ δ F a.1 a.2) hp.1.1 hq.1.1 (key p hp) (key q hq)

/-- Features of the kinetic tests are dense among the features of the tests of finite energy. -/
theorem features_dense {T δ C_var : ℝ} (hδ : 0 < δ) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {Φ : ℝ × (Vec3 → Vec3 → ℝ) → H}
    (hΦ : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ f k : Vec3 → Vec3 → ℝ,
      (t, f) ∈ finiteEnergyTests T δ → (t, k) ∈ finiteEnergyTests T δ →
      ENNReal.ofReal (‖Φ (t, f) - Φ (t, k)‖ ^ 2) ≤
        ENNReal.ofReal C_var * adjointEnergy δ (fun x v => f x v - k x v))
    {p : ℝ × (Vec3 → Vec3 → ℝ)} (hp : p ∈ finiteEnergyTests T δ) :
    Φ p ∈ closure (Φ '' kineticTests T) := by
  obtain ⟨t, f⟩ := p
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hη : (0 : ℝ≥0∞) < ENNReal.ofReal (ε ^ 2) / ENNReal.ofReal (max C_var 1) :=
    ENNReal.div_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top
  obtain ⟨φ, hφ, hlt⟩ := exists_testFunction_energy_lt hδ hp.2.1 hp.2.2 hη
  have hk : (t, φ) ∈ kineticTests T := ⟨hp.1, isKineticTest_of_isTestFunction hφ⟩
  refine ⟨Φ (t, φ), ⟨_, hk, rfl⟩, ?_⟩
  have h1 := hΦ t hp.1 φ f (kineticTests_subset T δ hk) hp
  have hC1 : (0 : ℝ) < max C_var 1 := lt_max_of_lt_right one_pos
  have h2 : ENNReal.ofReal (‖Φ (t, φ) - Φ (t, f)‖ ^ 2) < ENNReal.ofReal (ε ^ 2) := by
    refine h1.trans_lt ?_
    refine (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left C_var 1)) _).trans_lt ?_
    rw [mul_comm]
    exact (ENNReal.lt_div_iff_mul_lt (Or.inl (ENNReal.ofReal_pos.mpr hC1).ne')
      (Or.inl ENNReal.ofReal_ne_top)).mp hlt
  rw [dist_comm, dist_eq_norm]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp h2)

/-- The part of Lemma 6.2 on the kinetic field, from the feature map. -/
theorem field_extension {T G C_F κ δ C C_var : ℝ} (hκ : 0 < κ) (hδ : 0 < δ)
    {F g : ℝ → Vec3 → Vec3 → ℝ} (hBG : Assembly.IsTheorem41Background T G C_F κ F g)
    (H : HomogeneousTheory κ T δ C F) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Φ : ℝ × (Vec3 → Vec3 → ℝ) → E}
    (hcov : ∀ p ∈ finiteEnergyTests T δ, ∀ q ∈ finiteEnergyTests T δ,
      energyCov κ δ F p q = inner ℝ (Φ p) (Φ q))
    (hbd : ∀ p ∈ finiteEnergyTests T δ,
      ENNReal.ofReal (‖Φ p‖ ^ 2) ≤ ENNReal.ofReal C_var * adjointEnergy δ p.2)
    (hΦ : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ f k : Vec3 → Vec3 → ℝ,
      (t, f) ∈ finiteEnergyTests T δ → (t, k) ∈ finiteEnergyTests T δ →
      ENNReal.ofReal (‖Φ (t, f) - Φ (t, k)‖ ^ 2) ≤
        ENNReal.ofReal C_var * adjointEnergy δ (fun x v => f x v - k x v))
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : ℝ × (Vec3 → Vec3 → ℝ) → Ω → ℝ} (hZ : IsKineticField κ T F μ Z) :
    ∃ Z' : ℝ × (Vec3 → Vec3 → ℝ) → Ω → ℝ,
      IsCenteredGaussianFamily μ (finiteEnergyTests T δ) (energyCov κ δ F) Z' ∧
      (∀ p, p.1 ∈ Set.Icc (0 : ℝ) T → IsKineticTest p.2 → Z' p =ᵐ[μ] Z p) ∧
      (∀ p ∈ finiteEnergyTests T δ,
        ∫⁻ ω, ENNReal.ofReal (Z' p ω ^ 2) ∂μ ≤ ENNReal.ofReal C_var * adjointEnergy δ p.2) ∧
      ∀ (t : ℝ) (f : Vec3 → Vec3 → ℝ) (φ : ℕ → Vec3 → Vec3 → ℝ), (t, f) ∈ finiteEnergyTests T δ →
        (∀ n, IsKineticTest (φ n)) →
        Tendsto (fun n => adjointEnergy δ fun x v => φ n x v - f x v) atTop (𝓝 0) →
        Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal ((Z (t, φ n) ω - Z' (t, f) ω) ^ 2) ∂μ) atTop (𝓝 0) := by
  have hsub := kineticTests_subset T δ
  have hZ₁ : IsCenteredGaussianFamily μ (kineticTests T) (fun p q => inner ℝ (Φ p) (Φ q)) Z :=
    GaussianFeatures.gaussianFamily_congr_cov hZ fun p hp q hq =>
      (kineticCov_eq_energyCov hκ hBG H hp hq).trans (hcov p (hsub hp) q (hsub hq))
  obtain ⟨Z', hG, hag, hvar, hdist⟩ := GaussianFeatures.exists_gaussian_extension hsub Φ hZ₁
    fun p hp => features_dense hδ hΦ hp
  refine ⟨Z', GaussianFeatures.gaussianFamily_congr_cov hG fun p hp q hq => (hcov p hp q hq).symm,
    fun p h1 h2 => hag p ⟨h1, h2⟩, fun p hp => (hvar p hp).trans_le (hbd p hp), ?_⟩
  intro t f φ hf hφ hlim
  have hk : ∀ n, (t, φ n) ∈ kineticTests T := fun n => ⟨hf.1, hφ n⟩
  have h0 : Tendsto (fun n => ENNReal.ofReal C_var * adjointEnergy δ fun x v => φ n x v - f x v)
      atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hlim (Or.inr ENNReal.ofReal_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le) fun n => ?_
  have h1 : ∫⁻ ω, ENNReal.ofReal ((Z (t, φ n) ω - Z' (t, f) ω) ^ 2) ∂μ =
      ∫⁻ ω, ENNReal.ofReal ((Z' (t, φ n) ω - Z' (t, f) ω) ^ 2) ∂μ :=
    lintegral_congr_ae ((hag _ (hk n)).mono fun ω hω => by simp only [hω])
  change ∫⁻ ω, ENNReal.ofReal ((Z (t, φ n) ω - Z' (t, f) ω) ^ 2) ∂μ ≤ _
  rw [h1, hdist _ (hsub (hk n)) _ hf]
  exact hΦ t hf.1 (φ n) f (hsub (hk n)) hf

/-- Lemma 6.2 for functions and for the kinetic field, with the existence of the field. -/
theorem two_weight_energy_and_field {T G C_F : ℝ} (hT : 0 < T) (hG : 0 ≤ G) (hCF : 0 ≤ C_F)
    (hLions : Assembly.LionsTripleInput) :
    ∃ δ κ₀ C : ℝ, 0 < δ ∧ 0 < κ₀ ∧ 0 < C ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∀ F g : ℝ → Vec3 → Vec3 → ℝ, Assembly.IsTheorem41Background T G C_F κ F g →
      (∀ t : ℝ, 0 < t → t ≤ T → ∀ (f : Vec3 → Vec3 → ℝ) (R : ℝ → Vec3 → Vec3 → ℝ),
        Measurable (Function.uncurry f) → IsMeasurableOn t R →
        (adjointEnergy δ f + adjointSourceCost κ t R < ⊤ →
          (∃ h, IsEnergySolution κ t δ F f R h) ∧
          ∀ h h', IsEnergySolution κ t δ F f R h → IsEnergySolution κ t δ F f R h' →
            ∀ s ∈ Set.Icc (0 : ℝ) t, Function.uncurry (h s) =ᵐ[phM] Function.uncurry (h' s)) ∧
        ∀ h, IsEnergySolution κ t δ F f R h →
          (⨆ s ∈ Set.Icc (0 : ℝ) t, adjointEnergy δ (h s)) +
              ENNReal.ofReal (κ ^ 2)⁻¹ * ∫⁻ s in Set.Icc (0 : ℝ) t, adjointDissipation δ (h s) ≤
            ENNReal.ofReal C * (adjointEnergy δ f + adjointSourceCost κ t R)) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) T, ∀ h : Vec3 → Vec3 → ℝ, Measurable (Function.uncurry h) →
        weightedSqNorm (fun v => collisionFreq v * halfMaxwellian v) (projOrthXV h) < ⊤ →
        Integrable (bracketDensity (F s) h h)
            (phaseVol.prod ((volume : Measure Vec3).prod sphereMeasure3)) ∧
          ENNReal.ofReal (instantBracket κ (F s) h h) ≤ ENNReal.ofReal (C * (κ ^ 2)⁻¹) *
            weightedSqNorm (fun v => collisionFreq v * halfMaxwellian v) (projOrthXV h)) ∧
      (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (Z : ℝ × (Vec3 → Vec3 → ℝ) → Ω → ℝ), IsKineticField κ T F μ Z →
        ∃ Z' : ℝ × (Vec3 → Vec3 → ℝ) → Ω → ℝ,
          IsCenteredGaussianFamily μ (finiteEnergyTests T δ) (energyCov κ δ F) Z' ∧
          (∀ p, p.1 ∈ Set.Icc (0 : ℝ) T → IsKineticTest p.2 → Z' p =ᵐ[μ] Z p) ∧
          (∀ p ∈ finiteEnergyTests T δ,
            ∫⁻ ω, ENNReal.ofReal (Z' p ω ^ 2) ∂μ ≤ ENNReal.ofReal C * adjointEnergy δ p.2) ∧
          ∀ (t : ℝ) (f : Vec3 → Vec3 → ℝ) (φ : ℕ → Vec3 → Vec3 → ℝ),
            (t, f) ∈ finiteEnergyTests T δ → (∀ n, IsKineticTest (φ n)) →
            Tendsto (fun n => adjointEnergy δ fun x v => φ n x v - f x v) atTop (𝓝 0) →
            Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal ((Z (t, φ n) ω - Z' (t, f) ω) ^ 2) ∂μ)
              atTop (𝓝 0)) ∧
      ∃ Z : ℝ × (Vec3 → Vec3 → ℝ) → (ℕ → ℝ) → ℝ,
        IsKineticField κ T F (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1) Z := by
  obtain ⟨δ, κ₀, C₁, hδ, hκ₀, hC₁, hall⟩ := exists_function_solution_theory hT hG hCF hLions
  obtain ⟨C_var, hCv, hfeat⟩ := exists_feature_map hδ (zero_lt_one.trans_le hC₁) hCF
  obtain ⟨C_br, hCbr, hbr⟩ := bracket_bound
  set C : ℝ := max C₁ (max C_var (C_br * C_F ^ 2)) with hCdef
  have hle1 : C₁ ≤ C := le_max_left _ _
  have hle2 : C_var ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hle3 : C_br * C_F ^ 2 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨δ, κ₀, C, hδ, hκ₀, hCv.trans_le hle2, fun κ hκ hκle F g hBG => ?_⟩
  have hsol := hall κ hκ hκle F g hBG
  have H := homogeneousTheory_of_positive hC₁ hsol
  obtain ⟨E, _, _, _, _, Φ, hcov, hbd, hΦ⟩ := hfeat hT hκ hBG H
  refine ⟨fun t ht htT f R hf hR => ⟨(hsol t ht htT f R hf hR).1, fun h hh =>
    ((hsol t ht htT f R hf hR).2 h hh).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal hle1) _)⟩, ?_, ?_, ?_⟩
  · intro s hs h hm hfin
    obtain ⟨h1, h2⟩ := hbr κ C_F hκ hCF (F s) h (hBG.2.1 s hs) hm (hBG.2.2.1 s hs) hfin
    refine ⟨h1, h2.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)⟩
    exact mul_le_mul_of_nonneg_right hle3 (by positivity)
  · intro Ω _ μ _ Z hZ
    obtain ⟨Z', h1, h2, h3, h4⟩ := field_extension hκ hδ hBG H hcov hbd hΦ hZ
    exact ⟨Z', h1, h2, fun p hp => (h3 p hp).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal hle2) _), h4⟩
  · obtain ⟨Z, hZ⟩ := GaussianFeatures.exists_gaussian_of_features Φ
    refine ⟨Z, ?_⟩
    intro n x c hx
    obtain ⟨v, hv, hL⟩ := hZ n x c fun _ => Set.mem_univ _
    refine ⟨v, hv.trans ?_, hL⟩
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => congrArg _ ?_
    have hsub := kineticTests_subset T δ
    exact ((kineticCov_eq_energyCov hκ hBG H (hx i) (hx j)).trans
      (hcov _ (hsub (hx i)) _ (hsub (hx j)))).symm

end HardSphereFluctuations.Lemma62.FunctionSolutions
