-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Volume.Majorant
public import HardSphereFluctuations.Proofs.Volume.Features.Norms
import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section

/-!
# The isonormal integrands and their limit as the cutoff is removed

For `2 b₁ < γ` the two integrands of (5.2) are square integrable, with a bound that is uniform in the density. If densities
with common constants converge at every point, the integrands converge in `L²`.
-/

namespace HardSphereFluctuations.Proofs.Volume

open scoped BigOperators InnerProductSpace
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62.MildEvolution.MildEstimatesAux
open HardSphereFluctuations.Lemma62.Operators (phM sfinite_collM)
open HardSphereFluctuations.Lemma62.H3 (collM)
open HardSphereFluctuations.Lemma62.FunctionSolutions.FieldFeaturesAux

variable {κ T γ A b₀ : ℝ}

namespace FeaturesAux

/-- The norm of the feature is at most `√(K₀ + K₁) M` if the evolution has the growth constant `M`. -/
lemma feature_bound {b M t : ℝ} (hA : 0 ≤ A) (hb : 0 ≤ b) (hbγ : 2 * b < γ) (hM : 0 ≤ M) (ht : t ∈ Icc 0 T)
    {G h : ℝ → Vec3 → Vec3 → ℝ} (hG : IsGaussianDensity T γ A G) (hm : IsMeasurableOn t h)
    (hh : ∀ r ∈ Icc 0 t, HasSlowGrowth b M (h r)) :
    FeatureMem κ t G h ∧ ‖feature κ t G h‖ ≤ Real.sqrt (initialConst γ A b + noiseConst κ γ A b * T) * M := by
  have h0 : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht.1⟩
  have hsub : ∀ r ∈ Icc 0 t, r ∈ Icc 0 T := fun r hr => ⟨hr.1, hr.2.trans ht.2⟩
  have hI0 := initialConst_nonneg (γ := γ) (b := b) hA
  have hN0 : 0 ≤ noiseConst κ γ A b * T := mul_nonneg noiseConst_nonneg (ht.1.trans ht.2)
  have h1 : ∫⁻ z, ENNReal.ofReal (initialFeature (G 0) (h 0) z ^ 2) ∂phM ≤
      ENNReal.ofReal (initialConst γ A b * M ^ 2) :=
    (lintegral_mono fun z => ENNReal.ofReal_le_ofReal (sq_le_sq.mpr
      (abs_initialFeature_le (hG.bound 0 (hsub 0 h0)) (fun _ _ => le_rfl) z))).trans
      (lintegral_initialFeature_gauss_le hA hbγ (hh 0 h0))
  have h2 : ∫⁻ y, ENNReal.ofReal (noiseFeature κ t G h y ^ 2) ∂noiseMeasure ≤
      ENNReal.ofReal (noiseConst κ γ A b * T * M ^ 2) :=
    (lintegral_mono fun y => ENNReal.ofReal_le_ofReal (sq_le_sq.mpr
      ((abs_noiseFeature_le (fun r hr => hG.nonneg r (hsub r hr)) (fun r hr => hG.bound r (hsub r hr))
        (fun _ _ _ _ => le_rfl) y).trans (le_abs_self _)))).trans (lintegral_noiseBound_le hA hb hbγ ht hh)
  have h3 := add_le_add h1 h2
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul] at h3
  have hmem : FeatureMem κ t G h :=
    featureMem_of_lt_top ht.1 (isMeasurableOn_of_continuousOn (density_continuousOn hG ht)) hm
      (h3.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨hmem, ?_⟩
  rw [← ofReal_norm_feature_sq hmem, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hM) two_ne_zero).mp ?_
  rwa [mul_pow, Real.sq_sqrt (add_nonneg hI0 hN0)]

/-- One function dominates the mild evolution for all densities. It has the growth of the test with a larger
exponent. -/
lemma exists_mildEvolution_majorant {b C t : ℝ} (hκ : 0 < κ) (hA : 0 ≤ A) (hb₀ : 0 ≤ b₀) (hb : b₀ < b)
    (hbγ : b < γ) {f : Vec3 → Vec3 → ℝ} (hf : HasSlowGrowth b₀ C f) (ht : t ∈ Icc 0 T) :
    ∃ (M : ℝ) (H : ℝ → Vec3 → Vec3 → ℝ), IsMeasurableOn t H ∧ (∀ r ∈ Icc 0 t, HasSlowGrowth b M (H r)) ∧
      ∀ G : ℝ → Vec3 → Vec3 → ℝ, IsGaussianDensity T γ A G → IsMeasurableOn t (mildEvolution κ G t f) ∧
        ∀ r ∈ Icc 0 t, ∀ x v, |mildEvolution κ G t f r x v| ≤ |H r x v| := by
  obtain ⟨a, -, ha, hgr⟩ := exists_majorantTerm_growth (T := T) hκ hA hb₀ hb hbγ
  obtain ⟨K, -, hK⟩ := exists_mildEvolution_growth (T := T) hκ hA hb₀ hb hbγ
  have hs : Summable fun n => C * a n := ha.mul_left C
  have hcont := continuousOn_tsum_growth (b := b) (h := fun n => majorantTerm κ γ A t f n) hs
    (fun n => (hgr C f hf t ht n).1) fun n r hr => ((hgr C f hf t ht n).2 r hr).bound
  refine ⟨∑' n, C * a n, fun r x v => ∑' n, majorantTerm κ γ A t f n r x v,
    isMeasurableOn_of_continuousOn hcont, fun r hr => slowGrowth_tsum hs fun n => (hgr C f hf t ht n).2 r hr,
    fun G hG => ⟨isMeasurableOn_of_continuousOn (hK G hG C f hf t ht).1, fun r hr x v => ?_⟩⟩
  have hsum : Summable fun n => majorantTerm κ γ A t f n r x v :=
    summable_of_bound hs fun n => ((hgr C f hf t ht n).2 r hr).bound x v
  exact (tsum_of_norm_bounded hsum.hasSum fun n =>
    (Real.norm_eq_abs _).trans_le (abs_mildTerm_le hκ hG hb₀ (hb.trans hbγ) hf ht n hr x v)).trans (le_abs_self _)

end FeaturesAux

open FeaturesAux

/-- The integrands are square integrable and their norm is at most `K` times the norm of the test. -/
theorem exists_cloudFeature_bound (hκ : 0 < κ) (hA : 0 ≤ A) (hb₀ : 0 ≤ b₀) (hbγ : 2 * b₀ < γ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ G : ℝ → Vec3 → Vec3 → ℝ, IsGaussianDensity T γ A G →
      ∀ (C : ℝ) (f : Vec3 → Vec3 → ℝ), HasSlowGrowth b₀ C f → ∀ t ∈ Icc 0 T,
        FeatureMem κ t G (mildEvolution κ G t f) ∧ ‖cloudFeature κ G t f‖ ≤ K * C := by
  obtain ⟨b, hb, hb'⟩ := exists_between (show b₀ < γ / 2 by linarith)
  obtain ⟨K, hK0, hK⟩ := exists_mildEvolution_growth (T := T) hκ hA hb₀ hb (show b < γ by linarith)
  refine ⟨Real.sqrt (initialConst γ A b + noiseConst κ γ A b * T) * K,
    mul_nonneg (Real.sqrt_nonneg _) hK0, fun G hG C f hf t ht => ?_⟩
  obtain ⟨h1, h2⟩ := hK G hG C f hf t ht
  obtain ⟨h3, h4⟩ := feature_bound (κ := κ) hA (hb₀.trans hb.le) (by linarith) (mul_nonneg hf.nonneg hK0) ht hG
    (isMeasurableOn_of_continuousOn h1) h2
  exact ⟨h3, h4.trans (le_of_eq (by ring))⟩

/-- The covariance (5.2) is the inner product of the integrands. -/
theorem kineticCov_eq_inner (hκ : 0 < κ) (hA : 0 ≤ A) (hb₀ : 0 ≤ b₀) (hbγ : 2 * b₀ < γ)
    {G : ℝ → Vec3 → Vec3 → ℝ} (hG : IsGaussianDensity T γ A G) {C C' : ℝ} {f k : Vec3 → Vec3 → ℝ}
    (hf : HasSlowGrowth b₀ C f) (hk : HasSlowGrowth b₀ C' k) {s t : ℝ} (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T) :
    kineticCov κ G (t, f) (s, k) = ⟪cloudFeature κ G t f, cloudFeature κ G s k⟫_ℝ := by
  obtain ⟨K, -, hK⟩ := exists_cloudFeature_bound (T := T) hκ hA hb₀ hbγ
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  exact evolutionCov_eq_inner (U := fun a => mildEvolution κ G a.1 a.2) (p := (t, f)) (q := (s, k)) hκ
    (hG.nonneg 0 h0) (fun r hr => hG.nonneg r ⟨hr.1.le, (hr.2.le.trans (min_le_left _ _)).trans ht.2⟩)
    (hK G hG C f hf t ht).1 (hK G hG C' k hk s hs).1

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {Gs : ι → ℝ → Vec3 → Vec3 → ℝ}
  {G : ℝ → Vec3 → Vec3 → ℝ} {C : ℝ} {f : Vec3 → Vec3 → ℝ} {t : ℝ}

/-- Each term of the mild series converges at every point. -/
theorem mildTerm_tendsto (hκ : 0 < κ) (hA : 0 ≤ A) (hGs : ∀ i, IsGaussianDensity T γ A (Gs i))
    (hG : IsGaussianDensity T γ A G)
    (hlim : ∀ s ∈ Icc 0 T, ∀ x v : Vec3, Tendsto (fun i => Gs i s x v) l (𝓝 (G s x v))) (hb₀ : 0 ≤ b₀)
    (hbγ : b₀ < γ) (hf : HasSlowGrowth b₀ C f) (ht : t ∈ Icc 0 T) (n : ℕ) {r : ℝ} (hr : r ∈ Icc 0 t) (x v : Vec3) :
    Tendsto (fun i => mildTerm κ (Gs i) t f n r x v) l (𝓝 (mildTerm κ G t f n r x v)) := by
  induction n generalizing r x v with
  | zero => exact tendsto_const_nhds
  | succ n ih => exact tendsto_mildTerm_succ hκ hA hGs hlim hb₀ hbγ hf ht n (fun s hs y w => ih hs y w) hr x v

/-- The mild evolution converges at every point. -/
theorem mildEvolution_tendsto (hκ : 0 < κ) (hA : 0 ≤ A) (hGs : ∀ i, IsGaussianDensity T γ A (Gs i))
    (hG : IsGaussianDensity T γ A G)
    (hlim : ∀ s ∈ Icc 0 T, ∀ x v : Vec3, Tendsto (fun i => Gs i s x v) l (𝓝 (G s x v))) (hb₀ : 0 ≤ b₀)
    (hbγ : b₀ < γ) (hf : HasSlowGrowth b₀ C f) (ht : t ∈ Icc 0 T) {r : ℝ} (hr : r ∈ Icc 0 t) (x v : Vec3) :
    Tendsto (fun i => mildEvolution κ (Gs i) t f r x v) l (𝓝 (mildEvolution κ G t f r x v)) := by
  obtain ⟨b₁, hb, hb₁⟩ := exists_between hbγ
  obtain ⟨a, -, ha, hgr⟩ := exists_majorantTerm_growth (T := T) hκ hA hb₀ hb hb₁
  refine tendsto_tsum_of_dominated_convergence
    (bound := fun n => C * a n * Real.exp (b₁ * normSq3 v)) ((ha.mul_left C).mul_right _)
    (fun n => mildTerm_tendsto hκ hA hGs hG hlim hb₀ hbγ hf ht n hr x v)
    (Eventually.of_forall fun i n => ?_)
  exact (abs_mildTerm_le hκ (hGs i) hb₀ hbγ hf ht n hr x v).trans
    ((le_abs_self _).trans (((hgr C f hf t ht n).2 r hr).bound x v))

/-- The integrands converge in `L²`. -/
theorem cloudFeature_tendsto (hκ : 0 < κ) (hA : 0 ≤ A) (hGs : ∀ i, IsGaussianDensity T γ A (Gs i))
    (hG : IsGaussianDensity T γ A G)
    (hlim : ∀ s ∈ Icc 0 T, ∀ x v : Vec3, Tendsto (fun i => Gs i s x v) l (𝓝 (G s x v))) (hb₀ : 0 ≤ b₀)
    (hbγ : 2 * b₀ < γ) (hf : HasSlowGrowth b₀ C f) (ht : t ∈ Icc 0 T) :
    Tendsto (fun i => cloudFeature κ (Gs i) t f) l (𝓝 (cloudFeature κ G t f)) := by
  obtain ⟨b, hb, hb'⟩ := exists_between (show b₀ < γ / 2 by linarith)
  have hbγ' : b₀ < γ := by linarith
  have h0 : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht.1⟩
  have hsub : ∀ r ∈ Icc 0 t, r ∈ Icc 0 T := fun r hr => ⟨hr.1, hr.2.trans ht.2⟩
  obtain ⟨M, H, hHm, hH, hdom⟩ := exists_mildEvolution_majorant hκ hA hb₀ hb (show b < γ by linarith) hf ht
  have hGm : ∀ G', IsGaussianDensity T γ A G' → IsMeasurableOn t G' := fun G' hG' =>
    isMeasurableOn_of_continuousOn (density_continuousOn hG' ht)
  have hEm := fun G' hG' => (hdom G' hG').1
  have hEb := fun G' hG' => (hdom G' hG').2
  have hEl : ∀ r ∈ Icc 0 t, ∀ x v,
      Tendsto (fun i => mildEvolution κ (Gs i) t f r x v) l (𝓝 (mildEvolution κ G t f r x v)) :=
    fun r hr x v => mildEvolution_tendsto hκ hA hGs hG hlim hb₀ hbγ' hf ht hr x v
  have hbd0 := fun G' (hG' : IsGaussianDensity T γ A G') =>
    abs_initialFeature_le (hG'.bound 0 (hsub 0 h0)) (hEb G' hG' 0 h0)
  have hbd1 := fun G' (hG' : IsGaussianDensity T γ A G') y =>
    (abs_noiseFeature_le (κ := κ) (fun r hr => hG'.nonneg r (hsub r hr)) (fun r hr => hG'.bound r (hsub r hr))
      (hEb G' hG') y).trans (le_abs_self _)
  have hm0 := fun G' hG' =>
    measurable_initialFeature (measurable_slice (hGm G' hG') h0) (measurable_slice (hEm G' hG') h0)
  have hm1 := fun G' hG' => measurable_noiseFeature (κ := κ) (hGm G' hG') (hEm G' hG')
  have hfst := lpClass_tendsto (μ := phM) (fun i => hm0 _ (hGs i)) (hm0 G hG)
    (measurable_initialFeature continuous_gaussBound.measurable (hH 0 h0).continuous.measurable)
    ((lintegral_initialFeature_gauss_le hA (by linarith) (hH 0 h0)).trans_lt ENNReal.ofReal_lt_top)
    (fun i => hbd0 _ (hGs i)) (hbd0 G hG)
    (tendsto_initialFeature (hlim 0 (hsub 0 h0)) (hEl 0 h0))
  have : SFinite collM := sfinite_collM
  have hsnd := lpClass_tendsto (μ := noiseMeasure) (fun i => hm1 _ (hGs i)) (hm1 G hG)
    (measurable_noiseBound hHm)
    ((lintegral_noiseBound_le hA (hb₀.trans hb.le) (by linarith) ht hH).trans_lt ENNReal.ofReal_lt_top)
    (fun i => hbd1 _ (hGs i)) (hbd1 G hG)
    (tendsto_noiseFeature (fun r hr => hlim r (hsub r hr)) hEl)
  exact ((WithLp.prod_continuous_toLp 2 _ _).tendsto _).comp (hfst.prodMk_nhds hsnd)

end HardSphereFluctuations.Proofs.Volume
