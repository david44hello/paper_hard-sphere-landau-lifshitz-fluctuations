-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Cumulants
public import HardSphereFluctuations.Proofs.Kinetic.FixedTime.Weights

@[expose] public section

/-!
# The pasted field at a fixed time: second moments and the finite-rank tail
-/

namespace HardSphereFluctuations.Proofs.Kinetic

open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction InnerProductSpace
open MeasureTheory Set Filter

variable {β T : ℝ} {f₀ : Vec3 → Vec3 → ℝ} {f : ℝ → Vec3 → Vec3 → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]

namespace FixedTimeAux

/-! ### Bounds for the two terms of the second moment -/

/-- A scaled signed integral is bounded by a scaled velocity moment of the total variation. -/
lemma ofReal_abs_signedIntegral_le {r : ℕ} {c : SignedMeasure (Tuple r)} {a C K : ℝ} (ha : 0 ≤ a) (hK : 0 ≤ K)
    {d : ℕ} (hW : ENNReal.ofReal a * ∫⁻ q, ENNReal.ofReal (tupleWeight d q) ∂c.totalVariation ≤ ENNReal.ofReal C)
    (hC : 0 ≤ C) {F : Tuple r → ℝ} (hb : ∀ q, |F q| ≤ K * tupleWeight d q) :
    |a * signedIntegral c F| ≤ K * C := by
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_
  rw [abs_mul, abs_of_nonneg ha, ENNReal.ofReal_mul ha, ← Real.enorm_eq_ofReal_abs, ENNReal.ofReal_mul hK]
  have h1 : ∫⁻ q, ‖F q‖ₑ ∂c.totalVariation ≤
      ENNReal.ofReal K * ∫⁻ q, ENNReal.ofReal (tupleWeight d q) ∂c.totalVariation := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun q => ?_
    rw [← ENNReal.ofReal_mul hK, Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (hb q)
  calc ENNReal.ofReal a * ‖signedIntegral c F‖ₑ
      ≤ ENNReal.ofReal a * (ENNReal.ofReal K * ∫⁻ q, ENNReal.ofReal (tupleWeight d q) ∂c.totalVariation) := by
        gcongr; exact (enorm_signedIntegral_le c F).trans h1
    _ = ENNReal.ofReal K * (ENNReal.ofReal a * ∫⁻ q, ENNReal.ofReal (tupleWeight d q) ∂c.totalVariation) := by ring
    _ ≤ ENNReal.ofReal K * ENNReal.ofReal C := by gcongr

omit [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E] in
lemma abs_diag_le {g : Phase → E} {K : ℝ} (n : ℕ) (hg : ∀ z, ‖g z‖ ≤ K * (1 + norm3 z.2) ^ n) (q : Tuple 1) :
    |‖g (q 0 0)‖ ^ 2| ≤ K ^ 2 * tupleWeight (2 * n) q := by
  have h1 : tupleWeight (2 * n) q = ((1 + norm3 (q 0 0).2) ^ n) ^ 2 := by
    simp [tupleWeight, ← pow_mul, mul_comm]
  rw [h1, ← mul_pow, abs_of_nonneg (by positivity)]
  gcongr
  exact hg _

omit [CompleteSpace E] [SecondCountableTopology E] in
lemma abs_pair_le {g : Phase → E} {K : ℝ} (hK : 0 ≤ K) (n : ℕ) (hg : ∀ z, ‖g z‖ ≤ K * (1 + norm3 z.2) ^ n)
    (q : Tuple 2) : |⟪g (q 0 0), g (q 1 0)⟫_ℝ| ≤ K ^ 2 * tupleWeight (2 * n) q := by
  have h0 := norm3_nonneg (q 0 0).2
  have h1 := norm3_nonneg (q 1 0).2
  have h2 : tupleWeight (2 * n) q = (1 + norm3 (q 0 0).2) ^ (2 * n) * (1 + norm3 (q 1 0).2) ^ (2 * n) := by
    simp [tupleWeight, Fin.prod_univ_two]
  have h3 : n ≤ 2 * n := by omega
  calc |⟪g (q 0 0), g (q 1 0)⟫_ℝ| ≤ ‖g (q 0 0)‖ * ‖g (q 1 0)‖ := abs_real_inner_le_norm _ _
    _ ≤ (K * (1 + norm3 (q 0 0).2) ^ n) * (K * (1 + norm3 (q 1 0).2) ^ n) := by
        gcongr
        · exact hg _
        · exact hg _
    _ ≤ (K * (1 + norm3 (q 0 0).2) ^ (2 * n)) * (K * (1 + norm3 (q 1 0).2) ^ (2 * n)) := by
        gcongr <;> linarith
    _ = K ^ 2 * tupleWeight (2 * n) q := by rw [h2]; ring

/-! ### The complementary projection -/

section Projection

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- `x ↦ x - P_S x` for the orthogonal projection `P_S` onto `S`. -/
noncomputable def coProj (S : Submodule ℝ F) [S.HasOrthogonalProjection] : F →L[ℝ] F :=
  ContinuousLinearMap.id ℝ F - S.starProjection

lemma norm_coProj (S : Submodule ℝ F) [S.HasOrthogonalProjection] (x : F) :
    ‖coProj S x‖ = Metric.infDist x S := by
  rw [← S.dist_starProjection_eq_infDist x, dist_eq_norm]
  rfl

lemma norm_coProj_le (S : Submodule ℝ F) [S.HasOrthogonalProjection] {x y : F} (hy : y ∈ S) :
    ‖coProj S x‖ ≤ ‖x - y‖ := by
  rw [norm_coProj, ← dist_eq_norm]
  exact Metric.infDist_le_dist_of_mem hy

lemma norm_coProj_le_norm (S : Submodule ℝ F) [S.HasOrthogonalProjection] (x : F) : ‖coProj S x‖ ≤ ‖x‖ := by
  simpa using norm_coProj_le S (x := x) S.zero_mem

variable [SecondCountableTopology F]

/-- The span of the first `n` members of a dense sequence. -/
noncomputable def denseSpan (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [SecondCountableTopology F]
    (n : ℕ) : Submodule ℝ F :=
  Submodule.span ℝ (TopologicalSpace.denseSeq F '' Iio n)

instance (n : ℕ) : FiniteDimensional ℝ (denseSpan F n) :=
  FiniteDimensional.span_of_finite ℝ ((finite_Iio n).image _)

/-- The complementary projections of the spans tend to zero at each vector. -/
lemma tendsto_coProj_denseSpan (x : F) : Tendsto (fun n => coProj (denseSpan F n) x) atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.2 fun δ hδ => ?_
  obtain ⟨m, hm⟩ := (TopologicalSpace.denseRange_denseSeq F).exists_dist_lt x hδ
  refine ⟨m + 1, fun n hn => ?_⟩
  have hmem : TopologicalSpace.denseSeq F m ∈ denseSpan F n :=
    Submodule.subset_span ⟨m, Nat.lt_of_succ_le hn, rfl⟩
  rw [dist_zero_right]
  exact (norm_coProj_le _ hmem).trans_lt (by rwa [← dist_eq_norm])

end Projection

omit [CompleteSpace E] [SecondCountableTopology E] in
lemma tendsto_inner_zero {a b : ℕ → E} (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0)) :
    Tendsto (fun n => ⟪a n, b n⟫_ℝ) atTop (𝓝 0) := by
  have h : Tendsto (fun n => ⟪a n, b n⟫_ℝ) atTop (𝓝 ⟪(0 : E), (0 : E)⟫_ℝ) := Tendsto.inner ha hb
  rwa [inner_zero_left] at h

omit [SecondCountableTopology E] in
/-- A continuous linear map commutes with the centered field. -/
lemma centeredField_clm (A : E →L[ℝ] E) {ε : ℝ} {Φ : Dynamics} {Ψ : Phase → E} {t : ℝ}
    (hint : Integrable (particleSum Φ Ψ t) (grandCanonicalLaw ε f₀)) (ω : Config) :
    centeredField ε f₀ Φ (fun z => A (Ψ z)) t ω = A (centeredField ε f₀ Φ Ψ t ω) := by
  have h1 : ∀ ω, particleSum Φ (fun z => A (Ψ z)) t ω = A (particleSum Φ Ψ t ω) := fun ω => by
    simp only [particleSum, map_sum]
  unfold centeredField
  rw [map_smul, map_sub, ← A.integral_comp_comm hint, h1]
  simp only [h1]

/-- For small `ε` the scale `ε` satisfies all smallness conditions. -/
lemma eventually_mem_Ioc {ε₀ : ℝ} (h : 0 < ε₀) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioc 0 ε₀ :=
  Ioc_mem_nhdsGT h

end FixedTimeAux

open FixedTimeAux

/-- Second moments of the pasted field with a test of cubic velocity growth. The constant depends on neither the
test nor the time. -/
theorem second_moment_le (hf : IsRegularBoltzmannFlow β T f₀ f) (hPD : PastedFlowExists) {Γ L : ℕ} (hL : 0 < L)
    (hMB : MarkBounds T f₀ Γ L) :
    ∃ C ε₀ : ℝ, 0 ≤ C ∧ 0 < ε₀ ∧ ∀ ε ∈ Ioc 0 ε₀, ∀ t ∈ Icc 0 T, ∀ (g : Phase → E) (K : ℝ), Continuous g → 0 ≤ K →
      (∀ z, ‖g z‖ ≤ K * (1 + norm3 z.2) ^ 3) →
      ∫⁻ ω, ‖centeredField ε f₀ (pastedDynamics ε T Γ L) g t ω‖ₑ ^ 2 ∂(grandCanonicalLaw ε f₀) ≤
        ENNReal.ofReal (C * K ^ 2) := by
  obtain ⟨C₁, ε₁, hC₁, hε₁, h1⟩ := phaseCumulant_weight_le hf hPD hL hMB (r := 1) le_rfl (by norm_num) (2 * 3)
  obtain ⟨C₂, ε₂, hC₂, hε₂, h2⟩ := phaseCumulant_weight_le hf hPD hL hMB (r := 2) (by norm_num) (by norm_num) (2 * 3)
  refine ⟨C₁ + C₂, min 1 (min ε₁ ε₂), by positivity, by positivity, fun ε hε t ht g K hgc hK hg => ?_⟩
  have hle1 : ε ∈ Ioc (0 : ℝ) 1 := ⟨hε.1, hε.2.trans (min_le_left _ _)⟩
  have hle2 : ε ∈ Ioc 0 ε₁ := ⟨hε.1, hε.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hle3 : ε ∈ Ioc 0 ε₂ := ⟨hε.1, hε.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hμ := activity_pos hε.1
  rw [lintegral_centeredField_sq hf hPD hL hle1 hgc hK hg ht]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 := ofReal_abs_signedIntegral_le (by positivity) (sq_nonneg K) (h1 ε hle2 t ht) hC₁ (abs_diag_le 3 hg)
  have h4 := ofReal_abs_signedIntegral_le (by positivity) (sq_nonneg K) (h2 ε hle3 t ht) hC₂ (abs_pair_le hK 3 hg)
  unfold cumulantForm
  linarith [(abs_le.1 h3).2, (abs_le.1 h4).2]

/-- The limits of [O, Theorem 5.1] for the cutoffs `Γ`, `L`, at one time and for one or two particles. -/
def HasPhaseLimits (T : ℝ) (f₀ : Vec3 → Vec3 → ℝ) (Γ L : ℕ) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ r ∈ Icc 1 2, ∃ ν : SignedMeasure (Fin r → Fin 1 → Phase), ∀ g : (Fin r → Fin 1 → Phase) →ᵇ ℝ,
    Tendsto (fun ε => activity ε ^ (r - 1) * signedIntegral (phaseCumulant ε T f₀ Γ L (fun _ : Fin 1 => t) r) g)
      (𝓝[>] 0) (𝓝 (signedIntegral ν g))

/-- The finite-rank tail: up to `δ` in mean square, the field at time `t` lies in a finite-dimensional space, for
all small `ε`. -/
theorem fixed_time_tail (hf : IsRegularBoltzmannFlow β T f₀ f) (hPD : PastedFlowExists) {Γ L : ℕ} (hL : 0 < L)
    (hMB : MarkBounds T f₀ Γ L) (hlim : HasPhaseLimits T f₀ Γ L) {Ψ : Phase → E} (hΨ : IsKineticObservable Ψ)
    {t : ℝ} (ht : t ∈ Icc 0 T) {δ : ℝ} (hδ : 0 < δ) :
    ∃ S : Submodule ℝ E, FiniteDimensional ℝ S ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∫⁻ ω, ENNReal.ofReal (Metric.infDist (centeredField ε f₀ (pastedDynamics ε T Γ L) Ψ t ω) S ^ 2)
        ∂(grandCanonicalLaw ε f₀) ≤ ENNReal.ofReal δ := by
  obtain ⟨K, hgrow⟩ := hΨ.growth
  have hΨ2 : ∀ z : Phase, ‖Ψ z‖ ≤ K * (1 + norm3 z.2) ^ 2 := fun z => hgrow z.1 z.2
  have hK : 0 ≤ K := by
    have h := (norm_nonneg _).trans (hΨ2 (0, 0))
    simpa [norm3_zero] using h
  have hΨ3 : ∀ z : Phase, ‖Ψ z‖ ≤ K * (1 + norm3 z.2) ^ 3 := fun z => by
    have h0 := norm3_nonneg z.2
    refine (hΨ2 z).trans ?_
    gcongr <;> linarith
  obtain ⟨C₁, ε₁, hC₁, hε₁, h1⟩ := phaseCumulant_weight_le hf hPD hL hMB (r := 1) le_rfl (by norm_num) (2 * 2 + 1)
  obtain ⟨C₂, ε₂, hC₂, hε₂, h2⟩ :=
    phaseCumulant_weight_le hf hPD hL hMB (r := 2) (by norm_num) (by norm_num) (2 * 2 + 1)
  obtain ⟨ν₁, hν₁⟩ := hlim t ht 1 (by simp)
  obtain ⟨ν₂, hν₂⟩ := hlim t ht 2 (by simp)
  set g : ℕ → Phase → E := fun n z => coProj (denseSpan E n) (Ψ z) with hgdef
  have hgc : ∀ n, Continuous (g n) := fun n => (coProj (denseSpan E n)).continuous.comp hΨ.continuous
  have hg2 : ∀ n z, ‖g n z‖ ≤ K * (1 + norm3 z.2) ^ 2 := fun n z => (norm_coProj_le_norm _ _).trans (hΨ2 z)
  have hg3 : ∀ n z, ‖g n z‖ ≤ K * (1 + norm3 z.2) ^ 3 := fun n z => (norm_coProj_le_norm _ _).trans (hΨ3 z)
  have hg0 : ∀ z, Tendsto (fun n => g n z) atTop (𝓝 0) := fun z => tendsto_coProj_denseSpan (Ψ z)
  have hev : ∀ (k : ℕ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < activity ε ^ k := fun k => by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact pow_pos (activity_pos hε) k
  have hsmall1 := eventually_abs_signedIntegral_le hν₁ hC₁ (d := 2 * 2) (hev (1 - 1))
    ((eventually_mem_Ioc hε₁).mono fun ε hε => h1 ε hε t ht)
    (F := fun n q => ‖g n (q 0 0)‖ ^ 2)
    (fun n => (((hgc n).comp ((continuous_apply 0).comp (continuous_apply 0))).norm.pow 2)) (sq_nonneg K)
    (fun n => abs_diag_le 2 (hg2 n)) (fun q => by simpa using (hg0 (q 0 0)).norm.pow 2) (half_pos hδ)
  have hsmall2 := eventually_abs_signedIntegral_le hν₂ hC₂ (d := 2 * 2) (hev (2 - 1))
    ((eventually_mem_Ioc hε₂).mono fun ε hε => h2 ε hε t ht)
    (F := fun n q => ⟪g n (q 0 0), g n (q 1 0)⟫_ℝ)
    (fun n => ((hgc n).comp ((continuous_apply 0).comp (continuous_apply 0))).inner
      ((hgc n).comp ((continuous_apply 0).comp (continuous_apply 1)))) (sq_nonneg K)
    (fun n => abs_pair_le hK 2 (hg2 n)) (fun q => tendsto_inner_zero (hg0 (q 0 0)) (hg0 (q 1 0))) (half_pos hδ)
  obtain ⟨n, hn1, hn2⟩ := (hsmall1.and hsmall2).exists
  refine ⟨denseSpan E n, inferInstance, ?_⟩
  filter_upwards [hn1, hn2, eventually_mem_Ioc one_pos] with ε h3 h4 hε
  have hint := particleSum_integrable hf hPD hL hε hΨ.continuous hK hΨ3 ht (Γ := Γ)
  have h5 : ∀ ω, ENNReal.ofReal
      (Metric.infDist (centeredField ε f₀ (pastedDynamics ε T Γ L) Ψ t ω) (denseSpan E n) ^ 2) =
        ‖centeredField ε f₀ (pastedDynamics ε T Γ L) (g n) t ω‖ₑ ^ 2 := fun ω => by
    rw [hgdef, centeredField_clm _ hint, ← norm_coProj, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  rw [lintegral_congr h5, lintegral_centeredField_sq hf hPD hL hε (hgc n) hK (hg3 n) ht]
  refine ENNReal.ofReal_le_ofReal ?_
  exact (add_le_add (abs_le.1 h3).2 (abs_le.1 h4).2).trans_eq (add_halves δ)

end HardSphereFluctuations.Proofs.Kinetic
