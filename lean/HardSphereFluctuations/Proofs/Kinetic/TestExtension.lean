-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.FixedTime
public import HardSphereFluctuations.Proofs.Kinetic.TestExtension.Covariance
public import HardSphereFluctuations.Proofs.Kinetic.TestExtension.Field
public import HardSphereFluctuations.Proofs.Kinetic.TestExtension.WeakLimit

@[expose] public section

/-!
# Finite-dimensional limits for tests of quadratic velocity growth
-/

namespace HardSphereFluctuations.Proofs.Kinetic

open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction InnerProductSpace
open MeasureTheory ProbabilityTheory Set Filter

variable {β T : ℝ} {f₀ : Vec3 → Vec3 → ℝ} {f : ℝ → Vec3 → Vec3 → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The scalar tests of a kinetic observable are tame. -/
theorem IsKineticObservable.tame {Ψ : Phase → E} (hΨ : IsKineticObservable Ψ) (e : E) :
    IsTameTest fun z => ⟪Ψ z, e⟫_ℝ :=
  TestExtensionAux.observable_tame hΨ e

open scoped ContDiff in
/-- A tame test is a limit of smooth compactly supported tests in the norm `sup (1 + |v|)⁻³ |q|`. -/
theorem IsTameTest.exists_approx {q : Phase → ℝ} (hq : IsTameTest q) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : Phase → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ ∀ z, |q z - g z| ≤ δ * (1 + norm3 z.2) ^ 3 :=
  TestExtensionAux.tame_exists_approx hq hδ

/-- The covariance (2.23) is continuous for this approximation. -/
theorem fluctuationCov_tendsto (hf : IsRegularBoltzmannFlow β T f₀ f) (hGT : GaussianTarget) {s t : ℝ}
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) {q q' : Phase → ℝ} (hq : IsTameTest q) (hq' : IsTameTest q')
    {g g' : ℕ → Phase → ℝ} (hg : ∀ n, IsTameTest (g n)) (hg' : ∀ n, IsTameTest (g' n)) {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0)) (happ : ∀ n z, |q z - g n z| ≤ δ n * (1 + norm3 z.2) ^ 3)
    (happ' : ∀ n z, |q' z - g' n z| ≤ δ n * (1 + norm3 z.2) ^ 3) :
    Tendsto (fun n => fluctuationCov f (t, g n) (s, g' n)) atTop (𝓝 (fluctuationCov f (t, q) (s, q'))) :=
  TestExtensionAux.cov_tendsto hf hGT hs ht hq hq' hg hg' hδ happ happ'

namespace TestExtensionAux

lemma pasted_flow_aemeasurable (hPD : PastedFlowExists) {ε : ℝ} (hε : 0 < ε) (hT : 0 < T) {Γ L : ℕ} (hL : 0 < L)
    (N : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) :
    AEMeasurable (fun z => sphereDynamics ε T (pastedRule ε (T / L) Γ L) N z t)
      ((volume : Measure (Fin N → Phase)).restrict (nonOverlapping ε N)) :=
  ((hPD ε T Γ L hε hT hL N).2 t ht).mono_measure Measure.restrict_le_self

lemma tame_integrable_particleSum (hf : IsRegularBoltzmannFlow β T f₀ f) (hPD : PastedFlowExists) {ε : ℝ}
    (hε : 0 < ε) {Γ L : ℕ} (hL : 0 < L) {q : Phase → ℝ} (hq : IsTameTest q) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Integrable (particleSum (pastedDynamics ε T Γ L) q t) (grandCanonicalLaw ε f₀) :=
  integrable_particleSum hf hε (pastedRule_fair _ _ _ _) (pasted_flow_aemeasurable hPD hε hf.time_pos hL)
    hq.continuous (tame_bound hq) ht

lemma tame_integrable_field (hf : IsRegularBoltzmannFlow β T f₀ f) (hPD : PastedFlowExists) {ε : ℝ}
    (hε : 0 < ε) {Γ L : ℕ} (hL : 0 < L) {q : Phase → ℝ} (hq : IsTameTest q) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Integrable (centeredField ε f₀ (pastedDynamics ε T Γ L) q t) (grandCanonicalLaw ε f₀) :=
  integrable_centeredField hf hε (pastedRule_fair _ _ _ _) (pasted_flow_aemeasurable hPD hε hf.time_pos hL)
    hq.continuous (tame_bound hq) ht

/-- Tests that are close in the norm `sup (1 + |v|)⁻³ |q|` have fields that are close in mean, uniformly in `ε`
and in the time. -/
lemma field_close_in_mean (hf : IsRegularBoltzmannFlow β T f₀ f) (hPD : PastedFlowExists) {Γ L : ℕ} (hL : 0 < L)
    (hMB : MarkBounds T f₀ Γ L) :
    ∃ C ε₀ : ℝ, 0 ≤ C ∧ 0 < ε₀ ∧ ∀ ε ∈ Ioc 0 ε₀, ∀ t ∈ Icc 0 T, ∀ q g : Phase → ℝ, IsTameTest q → IsTameTest g →
      ∀ δ : ℝ, 0 < δ → (∀ z, |q z - g z| ≤ δ * (1 + norm3 z.2) ^ 3) →
      ∫ ω, |centeredField ε f₀ (pastedDynamics ε T Γ L) q t ω -
        centeredField ε f₀ (pastedDynamics ε T Γ L) g t ω| ∂(grandCanonicalLaw ε f₀) ≤ C * δ := by
  obtain ⟨C, ε₀, hC, hε₀, h⟩ := second_moment_le (E := ℝ) hf hPD hL hMB
  refine ⟨1 + C, ε₀, by linarith, hε₀, fun ε hε t ht q g hq hg δ hδ happ => ?_⟩
  have := grandCanonicalLaw_isProbabilityMeasure hf hε.1
  have hqg := tame_sub hq hg
  have h1 := integral_abs_le_of_second_moment (tame_integrable_field hf hPD hε.1 hL hqg ht).1 hC hδ
    (h ε hε t ht (q - g) δ hqg.continuous hδ.le happ)
  refine le_of_eq_of_le (integral_congr_ae (ae_of_all _ fun ω => ?_)) h1
  exact congrArg abs (centeredField_sub ε _ (tame_integrable_particleSum hf hPD hε.1 hL hq ht)
    (tame_integrable_particleSum hf hPD hε.1 hL hg ht) ω).symm

/-- The same for finite sums of fields. -/
lemma field_sum_close_in_mean (hf : IsRegularBoltzmannFlow β T f₀ f) (hPD : PastedFlowExists) {Γ L : ℕ}
    (hL : 0 < L) (hMB : MarkBounds T f₀ Γ L) :
    ∃ C ε₀ : ℝ, 0 ≤ C ∧ 0 < ε₀ ∧ ∀ ε ∈ Ioc 0 ε₀, ∀ (m : ℕ) (obs : Fin m → ℝ) (φ g : Fin m → Phase → ℝ),
      (∀ k, obs k ∈ Icc 0 T) → (∀ k, IsTameTest (φ k)) → (∀ k, IsTameTest (g k)) → ∀ δ : ℝ, 0 < δ →
      (∀ k z, |φ k z - g k z| ≤ δ * (1 + norm3 z.2) ^ 3) →
      ∫ ω, |∑ k, centeredField ε f₀ (pastedDynamics ε T Γ L) (φ k) (obs k) ω -
        ∑ k, centeredField ε f₀ (pastedDynamics ε T Γ L) (g k) (obs k) ω| ∂(grandCanonicalLaw ε f₀) ≤
        m * (C * δ) := by
  obtain ⟨C, ε₀, hC, hε₀, h⟩ := field_close_in_mean hf hPD hL hMB
  refine ⟨C, ε₀, hC, hε₀, fun ε hε m obs φ g hobs hφ hg δ hδ happ => ?_⟩
  have hint : ∀ k, Integrable (fun ω => |centeredField ε f₀ (pastedDynamics ε T Γ L) (φ k) (obs k) ω -
      centeredField ε f₀ (pastedDynamics ε T Γ L) (g k) (obs k) ω|) (grandCanonicalLaw ε f₀) := fun k =>
    ((tame_integrable_field hf hPD hε.1 hL (hφ k) (hobs k)).sub
      (tame_integrable_field hf hPD hε.1 hL (hg k) (hobs k))).abs
  calc _ ≤ ∫ ω, ∑ k, |centeredField ε f₀ (pastedDynamics ε T Γ L) (φ k) (obs k) ω -
          centeredField ε f₀ (pastedDynamics ε T Γ L) (g k) (obs k) ω| ∂(grandCanonicalLaw ε f₀) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
          (integrable_finsetSum _ fun k _ => hint k) (ae_of_all _ fun ω => ?_)
        beta_reduce
        rw [← Finset.sum_sub_distrib]
        exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k, ∫ ω, |centeredField ε f₀ (pastedDynamics ε T Γ L) (φ k) (obs k) ω -
          centeredField ε f₀ (pastedDynamics ε T Γ L) (g k) (obs k) ω| ∂(grandCanonicalLaw ε f₀) :=
        integral_finsetSum _ fun k _ => hint k
    _ ≤ ∑ _k : Fin m, C * δ :=
        Finset.sum_le_sum fun k _ => h ε hε (obs k) (hobs k) (φ k) (g k) (hφ k) (hg k) δ hδ (happ k)
    _ = m * (C * δ) := by simp

end TestExtensionAux

open scoped ContDiff in
/-- [O, Proposition 6.2] for tame tests. -/
theorem tame_fdd_limit (hf : IsRegularBoltzmannFlow β T f₀ f) (hPD : PastedFlowExists) (hGT : GaussianTarget)
    {Γ L : ℕ} (hL : 0 < L) (hMB : MarkBounds T f₀ Γ L)
    (hsmooth : ∀ (m : ℕ) (obs : Fin m → ℝ) (φ : Fin m → Phase → ℝ), (∀ k, obs k ∈ Icc 0 T) →
      (∀ k, ContDiff ℝ ∞ (φ k) ∧ HasCompactSupport (φ k)) → PastedFddLimit T f₀ f Γ L obs φ)
    {m : ℕ} (obs : Fin m → ℝ) (φ : Fin m → Phase → ℝ) (hobs : ∀ k, obs k ∈ Icc 0 T)
    (hφ : ∀ k, IsTameTest (φ k)) : PastedFddLimit T f₀ f Γ L obs φ := by
  have hδ : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hδ0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  choose g hg hgs happ using fun (n : ℕ) (k : Fin m) => (hφ k).exists_approx (hδ n)
  have hgt : ∀ n k, IsTameTest (g n k) := fun n k =>
    TestExtensionAux.tame_of_hasCompactSupport (hg n k).continuous (hgs n k)
  choose v hv hlaw using fun n => hsmooth m obs (g n) hobs fun k => ⟨hg n k, hgs n k⟩
  have hcov : Tendsto (fun n => (v n : ℝ)) atTop
      (𝓝 (∑ i, ∑ j, fluctuationCov f (obs i, φ i) (obs j, φ j))) := by
    simp only [hv]
    exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      fluctuationCov_tendsto hf hGT (hobs j) (hobs i) (hφ i) (hφ j) (fun n => hgt n i) (fun n => hgt n j) hδ0
        (fun n => happ n i) (fun n => happ n j)
  obtain ⟨w, hw⟩ : ∃ w : ℝ≥0, (w : ℝ) = ∑ i, ∑ j, fluctuationCov f (obs i, φ i) (obs j, φ j) :=
    ⟨⟨_, ge_of_tendsto' hcov fun n => (v n).2⟩, rfl⟩
  refine ⟨w, hw, fun k => ?_⟩
  rw [← hw] at hcov
  obtain ⟨C, ε₀, -, hε₀, hclose⟩ := TestExtensionAux.field_sum_close_in_mean hf hPD hL hMB
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioc 0 ε₀ := Ioc_mem_nhdsGT hε₀
  have hsum : ∀ ε ∈ Ioc 0 ε₀, ∀ ψ : Fin m → Phase → ℝ, (∀ k, IsTameTest (ψ k)) →
      Integrable (fun conf => ∑ k, centeredField ε f₀ (pastedDynamics ε T Γ L) (ψ k) (obs k) conf)
        (grandCanonicalLaw ε f₀) := fun ε hε ψ hψ =>
    integrable_finsetSum _ fun k _ => TestExtensionAux.tame_integrable_field hf hPD hε.1 hL (hψ k) (hobs k)
  refine TestExtensionAux.tendsto_law_of_approx (v := v)
    (Y := fun n ε conf => ∑ k, centeredField ε f₀ (pastedDynamics ε T Γ L) (g n k) (obs k) conf)
    (η := fun n => m * (C * (1 / ((n : ℝ) + 1)))) ?_ ?_ (fun n => ?_) (NNReal.tendsto_coe.1 hcov) hlaw k
  · filter_upwards [hsmall] with ε hε
    exact ⟨grandCanonicalLaw_isProbabilityMeasure hf hε.1, (hsum ε hε φ hφ).aemeasurable,
      fun n => (hsum ε hε (g n) (hgt n)).aemeasurable⟩
  · simpa using (hδ0.const_mul C).const_mul (m : ℝ)
  · filter_upwards [hsmall] with ε hε
    exact ⟨(hsum ε hε φ hφ).sub (hsum ε hε (g n) (hgt n)),
      hclose ε hε m obs φ (g n) hobs hφ (hgt n) _ (hδ n) (happ n)⟩

/-- The field of an observable, tested with `e`, is the field of the scalar test. -/
theorem inner_centeredField [CompleteSpace E] [SecondCountableTopology E] (hf : IsRegularBoltzmannFlow β T f₀ f)
    {ε : ℝ} (hε : 0 < ε) {rule : CollisionRule} (hrule : IsFairRule rule)
    (hflow : ∀ N : ℕ, ∀ t ∈ Icc 0 T, AEMeasurable (fun z => sphereDynamics ε T rule N z t)
      ((volume : Measure (Fin N → Phase)).restrict (nonOverlapping ε N)))
    {Ψ : Phase → E} (hΨ : IsKineticObservable Ψ) {t : ℝ} (ht : t ∈ Icc 0 T) (e : E) (ω : Config) :
    ⟪centeredField ε f₀ (sphereDynamics ε T rule) Ψ t ω, e⟫_ℝ =
      centeredField ε f₀ (sphereDynamics ε T rule) (fun z => ⟪Ψ z, e⟫_ℝ) t ω := by
  obtain ⟨C, hC⟩ := hΨ.growth
  refine TestExtensionAux.inner_centeredField_of_integrable ε _ ?_ e ω
  refine TestExtensionAux.integrable_particleSum hf hε hrule hflow hΨ.continuous
    ⟨|C|, abs_nonneg C, fun z => (hC z.1 z.2).trans ?_⟩ ht
  calc C * (1 + norm3 z.2) ^ 2 ≤ |C| * (1 + norm3 z.2) ^ 2 := by gcongr; exact le_abs_self C
    _ ≤ |C| * (1 + norm3 z.2) ^ 3 :=
      mul_le_mul_of_nonneg_left (TestExtensionAux.weight_sq_le_cube z.2) (abs_nonneg C)

end HardSphereFluctuations.Proofs.Kinetic
