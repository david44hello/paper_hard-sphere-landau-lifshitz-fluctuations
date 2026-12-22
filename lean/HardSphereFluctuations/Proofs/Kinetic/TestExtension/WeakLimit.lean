-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.MeasureTheory.Measure.Portmanteau

@[expose] public section

/-!
# Convergence in law of real variables

Bounded Lipschitz functions suffice, centered Gaussian laws depend continuously on the variance, and a family of
variables that is approximated in mean, uniformly in the parameter, inherits the limit law.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.TestExtensionAux

open scoped ENNReal NNReal Topology BoundedContinuousFunction
open MeasureTheory ProbabilityTheory Set Filter

lemma integral_gaussianReal_eq (v : ℝ≥0) {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ x, g x ∂(gaussianReal 0 v) = ∫ x, g (√(v : ℝ) * x) ∂(gaussianReal 0 1) := by
  have h : (gaussianReal 0 1).map (√(v : ℝ) * ·) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext; simp
  rw [← h, integral_map (by fun_prop) hg.aestronglyMeasurable]

/-- Centered Gaussian laws depend continuously on the variance. -/
lemma tendsto_integral_gaussianReal {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {v : ι → ℝ≥0} {w : ℝ≥0}
    (h : Tendsto v l (𝓝 w)) (g : ℝ →ᵇ ℝ) :
    Tendsto (fun i => ∫ x, g x ∂(gaussianReal 0 (v i))) l (𝓝 (∫ x, g x ∂(gaussianReal 0 w))) := by
  simp only [integral_gaussianReal_eq _ g.continuous]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => ‖g‖) ?_ ?_ (integrable_const _) ?_
  · exact Eventually.of_forall fun i => (g.continuous.comp (by fun_prop)).aestronglyMeasurable
  · exact Eventually.of_forall fun i => ae_of_all _ fun x => g.norm_coe_le_norm _
  · refine ae_of_all _ fun x => (g.continuous.tendsto _).comp ?_
    exact ((Real.continuous_sqrt.tendsto _).comp ((NNReal.continuous_coe.tendsto w).comp h)).mul_const x

/-- Bounded Lipschitz functions determine the convergence in law. -/
lemma tendsto_integral_of_lipschitz {ι Ω : Type*} {l : Filter ι} [l.IsCountablyGenerated] [MeasurableSpace Ω]
    {P : ι → Measure Ω} {X : ι → Ω → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hP : ∀ᶠ i in l, IsProbabilityMeasure (P i) ∧ AEMeasurable (X i) (P i))
    (h : ∀ g : ℝ → ℝ, (∃ C : ℝ, ∀ x y, dist (g x) (g y) ≤ C) → (∃ L, LipschitzWith L g) →
      Tendsto (fun i => ∫ ω, g (X i ω) ∂(P i)) l (𝓝 (∫ x, g x ∂ν))) (g : ℝ →ᵇ ℝ) :
    Tendsto (fun i => ∫ ω, g (X i ω) ∂(P i)) l (𝓝 (∫ x, g x ∂ν)) := by
  have hex : ∀ i, ∃ Q : ProbabilityMeasure ℝ, IsProbabilityMeasure (P i) ∧ AEMeasurable (X i) (P i) →
      (Q : Measure ℝ) = (P i).map (X i) := by
    intro i
    by_cases hi : IsProbabilityMeasure (P i) ∧ AEMeasurable (X i) (P i)
    · have := hi.1
      exact ⟨⟨(P i).map (X i), (Measure.isProbabilityMeasure_map_iff hi.2).2 this⟩, fun _ => rfl⟩
    · exact ⟨⟨ν, inferInstance⟩, fun h => absurd h hi⟩
  choose Q hQmap using hex
  have hQ : ∀ᶠ i in l, ∀ k : ℝ → ℝ, Continuous k → ∫ x, k x ∂(Q i : Measure ℝ) = ∫ ω, k (X i ω) ∂(P i) := by
    filter_upwards [hP] with i hi k hk
    rw [hQmap i hi, integral_map hi.2 hk.aestronglyMeasurable]
  have hlim : Tendsto Q l (𝓝 (⟨ν, inferInstance⟩ : ProbabilityMeasure ℝ)) := by
    refine tendsto_iff_forall_lipschitz_integral_tendsto.2 fun k hk hkL => ?_
    obtain ⟨L, hL⟩ := hkL
    exact (h k hk ⟨L, hL⟩).congr' (hQ.mono fun i hi => (hi k hL.continuous).symm)
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim g).congr'
    (hQ.mono fun i hi => hi g g.continuous)

/-- Lipschitz functions of two variables that are close in mean. -/
lemma abs_integral_comp_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hXY : Integrable (fun ω => X ω - Y ω) P)
    {g : ℝ → ℝ} {C : ℝ} (hb : ∀ x y, dist (g x) (g y) ≤ C) {L : ℝ≥0} (hL : LipschitzWith L g) :
    |∫ ω, g (X ω) ∂P - ∫ ω, g (Y ω) ∂P| ≤ L * ∫ ω, |X ω - Y ω| ∂P := by
  have hint : ∀ Z : Ω → ℝ, AEMeasurable Z P → Integrable (fun ω => g (Z ω)) P := fun Z hZ => by
    refine Integrable.of_bound (hL.continuous.comp_aestronglyMeasurable hZ.aestronglyMeasurable) (C + |g 0|)
      (ae_of_all _ fun ω => ?_)
    have h1 := hb (Z ω) 0
    rw [Real.dist_eq] at h1
    rw [Real.norm_eq_abs]
    have h2 : |g (Z ω)| ≤ |g (Z ω) - g 0| + |g 0| := by simpa using abs_add_le (g (Z ω) - g 0) (g 0)
    linarith
  rw [← integral_sub (hint X hX) (hint Y hY), ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans
    (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (hXY.abs.const_mul _) (ae_of_all _ fun ω => ?_))
  have := hL.dist_le_mul (X ω) (Y ω)
  rwa [Real.dist_eq, Real.dist_eq] at this

/-- Uniform approximation in mean carries Gaussian limit laws to the limit. -/
lemma tendsto_law_of_approx {ι Ω : Type*} {l : Filter ι} [l.IsCountablyGenerated] [MeasurableSpace Ω]
    {P : ι → Measure Ω} {X : ι → Ω → ℝ} {Y : ℕ → ι → Ω → ℝ} {v : ℕ → ℝ≥0} {w : ℝ≥0} {η : ℕ → ℝ}
    (hP : ∀ᶠ i in l, IsProbabilityMeasure (P i) ∧ AEMeasurable (X i) (P i) ∧ ∀ n, AEMeasurable (Y n i) (P i))
    (hη : Tendsto η atTop (𝓝 0))
    (happ : ∀ n, ∀ᶠ i in l, Integrable (fun ω => X i ω - Y n i ω) (P i) ∧ ∫ ω, |X i ω - Y n i ω| ∂(P i) ≤ η n)
    (hv : Tendsto v atTop (𝓝 w))
    (hY : ∀ n, ∀ g : ℝ →ᵇ ℝ, Tendsto (fun i => ∫ ω, g (Y n i ω) ∂(P i)) l (𝓝 (∫ x, g x ∂(gaussianReal 0 (v n)))))
    (g : ℝ →ᵇ ℝ) : Tendsto (fun i => ∫ ω, g (X i ω) ∂(P i)) l (𝓝 (∫ x, g x ∂(gaussianReal 0 w))) := by
  refine tendsto_integral_of_lipschitz (hP.mono fun i hi => ⟨hi.1, hi.2.1⟩) (fun k hk hkL => ?_) g
  obtain ⟨C, hC⟩ := hk
  obtain ⟨L, hL⟩ := hkL
  let k' : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨k, hL.continuous⟩ C hC
  refine Metric.tendsto_nhds.2 fun r hr => ?_
  have h1 : ∀ᶠ n in atTop, (L : ℝ) * η n < r / 3 := by
    have : Tendsto (fun n => (L : ℝ) * η n) atTop (𝓝 0) := by simpa using hη.const_mul (L : ℝ)
    exact this.eventually_lt_const (by positivity)
  have h2 := Metric.tendsto_nhds.1 (tendsto_integral_gaussianReal hv k') (r / 3) (by positivity)
  obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
  filter_upwards [hP, happ n, Metric.tendsto_nhds.1 (hY n k') (r / 3) (by positivity)] with i hi hi1 hi2
  have := hi.1
  have h3 := abs_integral_comp_sub_le hi.2.1 (hi.2.2 n) hi1.1 hC hL
  have h4 : (L : ℝ) * ∫ ω, |X i ω - Y n i ω| ∂(P i) ≤ L * η n := by gcongr; exact hi1.2
  rw [Real.dist_eq] at hn2 hi2 ⊢
  change |∫ x, k x ∂(gaussianReal 0 (v n)) - ∫ x, k x ∂(gaussianReal 0 w)| < r / 3 at hn2
  change |∫ ω, k (Y n i ω) ∂(P i) - ∫ x, k x ∂(gaussianReal 0 (v n))| < r / 3 at hi2
  have h5 := abs_sub_le (∫ ω, k (X i ω) ∂(P i)) (∫ ω, k (Y n i ω) ∂(P i)) (∫ x, k x ∂(gaussianReal 0 w))
  have h6 := abs_sub_le (∫ ω, k (Y n i ω) ∂(P i)) (∫ x, k x ∂(gaussianReal 0 (v n))) (∫ x, k x ∂(gaussianReal 0 w))
  linarith

/-- A mean bound from a second moment bound with a free scale `K`. -/
lemma integral_abs_le_of_second_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEStronglyMeasurable X P) {C K : ℝ} (hC : 0 ≤ C) (hK : 0 < K)
    (h : ∫⁻ ω, ‖X ω‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal (C * K ^ 2)) : ∫ ω, |X ω| ∂P ≤ (1 + C) * K := by
  have h1 : ∫⁻ ω, ENNReal.ofReal (X ω ^ 2) ∂P ≤ ENNReal.ofReal (C * K ^ 2) := by
    refine le_of_eq_of_le (lintegral_congr fun ω => ?_) h
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have hsq : Integrable (fun ω => X ω ^ 2) P := by
    refine ⟨hX.pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => sq_nonneg _)]
    exact h1.trans_lt ENNReal.ofReal_lt_top
  have h2 : ∫ ω, X ω ^ 2 ∂P ≤ C * K ^ 2 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => sq_nonneg _) hsq.1]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h1
  calc ∫ ω, |X ω| ∂P ≤ ∫ ω, (K + X ω ^ 2 / K) ∂P := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
          ((integrable_const K).add (hsq.div_const K)) (ae_of_all _ fun ω => ?_)
        change |X ω| ≤ K + X ω ^ 2 / K
        have h3 : K + X ω ^ 2 / K = (K ^ 2 + |X ω| ^ 2) / K := by rw [sq_abs]; field_simp
        rw [h3, le_div_iff₀ hK]
        nlinarith [sq_nonneg (K - |X ω|), abs_nonneg (X ω)]
    _ = K + (∫ ω, X ω ^ 2 ∂P) / K := by
        rw [integral_add (integrable_const K) (hsq.div_const K), integral_div]
        simp
    _ ≤ K + C * K ^ 2 / K := by gcongr
    _ = (1 + C) * K := by field_simp

end HardSphereFluctuations.Proofs.Kinetic.TestExtensionAux
