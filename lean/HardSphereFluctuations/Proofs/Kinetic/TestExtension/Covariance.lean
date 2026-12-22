-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.TestExtension.Tests
public import HardSphereFluctuations.Proofs.BulkField.Growth.GaussClosure
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

@[expose] public section

/-!
# The covariance (2.23) on tame tests

The limit field is realized by elements of `L²`. Their inner products are the covariances, and the map from tests
to `L²` is Lipschitz for the norm `sup (1 + |v|)⁻³ |q|`.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.TestExtensionAux

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace
open MeasureTheory ProbabilityTheory Set Filter
open HardSphereFluctuations.Proofs.BulkField.Growth (gaussianFamily_inner_eq lp_norm_sq_eq_integral)

/-! ### Symmetry -/

lemma noiseCovariance_comm (F : Vec3 → Vec3 → ℝ) (h k : Phase → ℝ) :
    noiseCovariance F h k = noiseCovariance F k h := by
  unfold noiseCovariance
  congr 1
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  exact mul_right_comm _ _ _

lemma fluctuationCov_comm (f : ℝ → Vec3 → Vec3 → ℝ) (p q : ℝ × (Phase → ℝ)) :
    fluctuationCov f p q = fluctuationCov f q p := by
  unfold fluctuationCov
  rw [min_comm q.1 p.1]
  congr 1
  · exact integral_congr_ae (ae_of_all _ fun z => mul_right_comm _ _ _)
  · exact integral_congr_ae (ae_of_all _ fun r => noiseCovariance_comm _ _ _)

/-! ### Representatives in `L²` -/

section Family

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S : Set ι} {C : ι → ι → ℝ}

lemma family_memLp {Z : ι → Ω → ℝ} (hZ : IsCenteredGaussianFamily P S C Z) {i : ι} (hi : i ∈ S) :
    MemLp (Z i) 2 P := by
  obtain ⟨v, -, hL⟩ := hZ 1 (fun _ => i) (fun _ => 1) fun _ => hi
  have hL' : HasLaw (Z i) (gaussianReal 0 v) P := by simpa using hL
  exact hL'.hasGaussianLaw.memLp_two

lemma family_exists_lp {Z : ι → Ω → ℝ} (hZ : IsCenteredGaussianFamily P S C Z) :
    ∃ F : ι → Lp ℝ 2 P, (∀ i ∈ S, F i =ᵐ[P] Z i) ∧ IsCenteredGaussianFamily P S C (fun i ω => F i ω) := by
  classical
  let F : ι → Lp ℝ 2 P := fun i => if hi : i ∈ S then (family_memLp hZ hi).toLp (Z i) else 0
  have hF : ∀ i ∈ S, F i =ᵐ[P] Z i := by
    intro i hi
    simp only [F, dite_eq_left hi]
    exact (family_memLp hZ hi).coeFn_toLp
  refine ⟨F, hF, fun n x c hx => ?_⟩
  obtain ⟨v, hv, hL⟩ := hZ n x c hx
  refine ⟨v, hv, hL.congr ?_⟩
  filter_upwards [ae_all_iff.mpr fun k => hF (x k) (hx k)] with ω hω
  exact Finset.sum_congr rfl fun k _ => by rw [hω k]

end Family

/-! ### The field on tame tests -/

variable {β T : ℝ} {f₀ : Vec3 → Vec3 → ℝ} {f : ℝ → Vec3 → Vec3 → ℝ}

/-- The limit field in `L²`, with a Lipschitz bound on tame tests. -/
lemma exists_tame_field (hf : IsRegularBoltzmannFlow β T f₀ f) (hGT : GaussianTarget) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (F : ℝ × (Phase → ℝ) → Lp ℝ 2 P) (C : ℝ), 0 ≤ C ∧
      (∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ∀ q q' : Phase → ℝ, IsTameTest q → IsTameTest q' →
        ⟪F (t, q), F (s, q')⟫_ℝ = fluctuationCov f (t, q) (s, q')) ∧
      ∀ t ∈ Icc 0 T, ∀ q g : Phase → ℝ, IsTameTest q → IsTameTest g → ∀ δ : ℝ, 0 ≤ δ →
        (∀ z, |q z - g z| ≤ δ * (1 + norm3 z.2) ^ 3) → ‖F (t, q) - F (t, g)‖ ≤ C * δ := by
  obtain ⟨Ω, _, P, _, ζ, hfam, hlin, hcont⟩ := hGT β T f₀ f hf
  have hβ := hf.beta_pos
  have ha : β / 2 ∈ Ico 0 β := ⟨by linarith, by linarith⟩
  have ha0 : 0 < β / 2 := half_pos hβ
  obtain ⟨C₀, hC₀⟩ := hcont (β / 2) ha
  obtain ⟨F, hF, hFfam⟩ := family_exists_lp hfam
  have hmem : ∀ t ∈ Icc 0 T, ∀ q : Phase → ℝ, IsTameTest q →
      (t, q) ∈ {p : ℝ × (Phase → ℝ) | p.1 ∈ Icc 0 T ∧ ∃ a ∈ Ico 0 β, IsGrowthTest a p.2} :=
    fun t ht q hq => ⟨ht, β / 2, ha, tame_isGrowthTest ha0 hq⟩
  refine ⟨Ω, _, P, F, √|C₀| * cubeConst (β / 2), mul_nonneg (Real.sqrt_nonneg _) (cubeConst_nonneg _), ?_, ?_⟩
  · intro s hs t ht q q' hq hq'
    exact gaussianFamily_inner_eq hFfam (hmem t ht q hq) (hmem s hs q' hq') (fluctuationCov_comm f _ _)
  · intro t ht q g hq hg δ hδ happ
    have hsub : (-1 : ℝ) • g + q = q - g := by
      funext z
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
    have hL := hlin t ht (β / 2) ha (-1) g q (tame_isGrowthTest ha0 hg) (tame_isGrowthTest ha0 hq)
    rw [hsub] at hL
    have h1 : ‖F (t, q) - F (t, g)‖ ^ 2 = ∫ ω, ζ t (q - g) ω ^ 2 ∂P := by
      rw [lp_norm_sq_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (F (t, q)) (F (t, g)), hF _ (hmem t ht q hq), hF _ (hmem t ht g hg), hL]
        with ω e1 e2 e3 e4
      rw [e1, e4, Pi.sub_apply, e2, e3]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have h2 := hC₀ t ht (q - g) (tame_isGrowthTest ha0 (tame_sub hq hg))
    have h3 := growthNorm_le ha0 hδ (h := q - g) happ
    have h4 := growthNorm_nonneg (β / 2) (q - g)
    have hR : 0 ≤ √|C₀| * cubeConst (β / 2) * δ :=
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (cubeConst_nonneg _)) hδ
    refine (sq_le_sq₀ (norm_nonneg _) hR).1 ?_
    calc ‖F (t, q) - F (t, g)‖ ^ 2 ≤ C₀ * growthNorm (β / 2) (q - g) ^ 2 := h1.trans_le h2
      _ ≤ |C₀| * (δ * cubeConst (β / 2)) ^ 2 := by
        gcongr
        exact le_abs_self _
      _ = (√|C₀| * cubeConst (β / 2) * δ) ^ 2 := by
        rw [mul_pow (√|C₀| * _), mul_pow √|C₀|, Real.sq_sqrt (abs_nonneg _)]
        ring

lemma cov_tendsto (hf : IsRegularBoltzmannFlow β T f₀ f) (hGT : GaussianTarget) {s t : ℝ}
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) {q q' : Phase → ℝ} (hq : IsTameTest q) (hq' : IsTameTest q')
    {g g' : ℕ → Phase → ℝ} (hg : ∀ n, IsTameTest (g n)) (hg' : ∀ n, IsTameTest (g' n)) {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0)) (happ : ∀ n z, |q z - g n z| ≤ δ n * (1 + norm3 z.2) ^ 3)
    (happ' : ∀ n z, |q' z - g' n z| ≤ δ n * (1 + norm3 z.2) ^ 3) :
    Tendsto (fun n => fluctuationCov f (t, g n) (s, g' n)) atTop (𝓝 (fluctuationCov f (t, q) (s, q'))) := by
  obtain ⟨Ω, _, P, F, C, hC, hinner, hlip⟩ := exists_tame_field hf hGT
  have hδ0 : ∀ n, 0 ≤ δ n := fun n =>
    nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (happ n 0))
      (zero_lt_one.trans_le (one_le_weight_cube (0 : Phase).2))
  have hlim : ∀ r ∈ Icc 0 T, ∀ (p : Phase → ℝ) (k : ℕ → Phase → ℝ), IsTameTest p → (∀ n, IsTameTest (k n)) →
      (∀ n z, |p z - k n z| ≤ δ n * (1 + norm3 z.2) ^ 3) →
      Tendsto (fun n => F (r, k n)) atTop (𝓝 (F (r, p))) := by
    intro r hr p k hp hk hpk
    refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
    have h0 : Tendsto (fun n => C * δ n) atTop (𝓝 0) := by simpa using hδ.const_mul C
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) h0
    rw [norm_sub_rev]
    exact hlip r hr p (k n) hp (hk n) (δ n) (hδ0 n) (hpk n)
  have h := (hlim t ht q g hq hg happ).inner (𝕜 := ℝ) (hlim s hs q' g' hq' hg' happ')
  rw [hinner s hs t ht q q' hq hq'] at h
  exact h.congr fun n => hinner s hs t ht _ _ (hg n) (hg' n)

end HardSphereFluctuations.Proofs.Kinetic.TestExtensionAux
