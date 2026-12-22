-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.RestFluid
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import HardSphereFluctuations.Proofs.BulkField.Growth.GaussClosure
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Covariance

@[expose] public section

/-!
# Gaussian families with covariance `⟪Φ i, Φ j⟫`

Such a family extends from a set of indices to every index whose feature `Φ i` is a limit of features of
that set. For a separable feature space the family exists.
-/

namespace HardSphereFluctuations.Lemma62.GaussianFeatures

open scoped BigOperators NNReal ENNReal
open MeasureTheory ProbabilityTheory Set Filter Topology

namespace GaussianExtensionAux

open HardSphereFluctuations.Proofs.BulkField.Growth

/-! ### Extension by density -/

section Extension

variable {Ω ι H : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {S S' : Set ι} {Φ : ι → H}

/-- Each member of a centered Gaussian family is square integrable. -/
lemma memLp_of_family {C : ι → ι → ℝ} {Z : ι → Ω → ℝ} (hZ : IsCenteredGaussianFamily μ S C Z)
    {i : ι} (hi : i ∈ S) : MemLp (Z i) 2 μ := by
  obtain ⟨v, -, hL⟩ := hZ 1 (fun _ => i) (fun _ => 1) fun _ => hi
  have hL' : HasLaw (Z i) (gaussianReal 0 v) μ := by simpa using hL
  exact hL'.hasGaussianLaw.memLp_two

/-- Representatives in `L²` of a centered Gaussian family. -/
lemma exists_lp_family {C : ι → ι → ℝ} {Z : ι → Ω → ℝ} (hZ : IsCenteredGaussianFamily μ S C Z) :
    ∃ F : ι → Lp ℝ 2 μ, (∀ i ∈ S, F i =ᵐ[μ] Z i) ∧
      IsCenteredGaussianFamily μ S C (fun i ω => F i ω) := by
  classical
  let F : ι → Lp ℝ 2 μ := fun i => if hi : i ∈ S then (memLp_of_family hZ hi).toLp (Z i) else 0
  have hF : ∀ i ∈ S, F i =ᵐ[μ] Z i := by
    intro i hi
    simp only [F, dite_eq_left hi]
    exact (memLp_of_family hZ hi).coeFn_toLp
  refine ⟨F, hF, fun n x c hx => ?_⟩
  obtain ⟨v, hv, hL⟩ := hZ n x c hx
  refine ⟨v, hv, hL.congr ?_⟩
  filter_upwards [ae_all_iff.mpr fun k => hF (x k) (hx k)] with ω hω
  exact Finset.sum_congr rfl fun k _ => by rw [hω k]

/-- Two families with the same inner products have the same distances. -/
lemma norm_sub_eq_of_inner {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] {F : ι → K}
    (hF : ∀ i ∈ S, ∀ j ∈ S, inner ℝ (F i) (F j) = inner ℝ (Φ i) (Φ j)) {i j : ι} (hi : i ∈ S)
    (hj : j ∈ S) : ‖F i - F j‖ = ‖Φ i - Φ j‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sub_sq_real, norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hF i hi i hi, hF i hi j hj,
    hF j hj j hj]

/-- A family with prescribed inner products follows convergent sequences of features. -/
lemma exists_limit_of_inner {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [CompleteSpace K] {F : ι → K}
    (hF : ∀ i ∈ S, ∀ j ∈ S, inner ℝ (F i) (F j) = inner ℝ (Φ i) (Φ j)) {i : ι}
    (hi : Φ i ∈ closure (Φ '' S)) :
    ∃ (s : ℕ → ι) (z : K), (∀ n, s n ∈ S) ∧ Tendsto (fun n => Φ (s n)) atTop (𝓝 (Φ i)) ∧
      Tendsto (fun n => F (s n)) atTop (𝓝 z) := by
  obtain ⟨y, hy, hlim⟩ := mem_closure_iff_seq_limit.mp hi
  choose s hsS hs using hy
  have hΦ : Tendsto (fun n => Φ (s n)) atTop (𝓝 (Φ i)) := by simpa only [hs] using hlim
  have hcau : CauchySeq fun n => F (s n) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hΦ.cauchySeq ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    have h := hN m hm n hn
    rw [dist_eq_norm] at h ⊢
    rwa [norm_sub_eq_of_inner hF (hsS m) (hsS n)]
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcau
  exact ⟨s, z, hsS, hΦ, hz⟩

/-- Extension of a family with prescribed inner products by density of the features. -/
lemma exists_extension_of_inner {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [CompleteSpace K] {F : ι → K}
    (hF : ∀ i ∈ S, ∀ j ∈ S, inner ℝ (F i) (F j) = inner ℝ (Φ i) (Φ j)) (hS : S ⊆ S')
    (hd : ∀ i ∈ S', Φ i ∈ closure (Φ '' S)) :
    ∃ R : ι → K, (∀ i ∈ S', R i ∈ closure (F '' S)) ∧ (∀ i ∈ S, R i = F i) ∧
      ∀ i ∈ S', ∀ j ∈ S', inner ℝ (R i) (R j) = inner ℝ (Φ i) (Φ j) := by
  classical
  choose! s R hsS hΦ hR using fun (i : ι) (hi : i ∈ S') => exists_limit_of_inner hF (hd i hi)
  refine ⟨R, fun i hi => ?_, fun i hi => ?_, fun i hi j hj => ?_⟩
  · exact mem_closure_of_tendsto (hR i hi)
      (Eventually.of_forall fun n => mem_image_of_mem F (hsS i hi n))
  · have h1 : Tendsto (fun n => ‖Φ (s i n) - Φ i‖) atTop (𝓝 0) := by
      simpa using ((hΦ i (hS hi)).sub_const (Φ i)).norm
    have h2 : Tendsto (fun n => ‖F (s i n) - F i‖) atTop (𝓝 0) :=
      h1.congr fun n => (norm_sub_eq_of_inner hF (hsS i (hS hi) n) hi).symm
    exact tendsto_nhds_unique (hR i (hS hi)) (tendsto_iff_norm_sub_tendsto_zero.mpr h2)
  · refine tendsto_nhds_unique ((hR i hi).inner (hR j hj)) ?_
    exact ((hΦ i hi).inner (hΦ j hj)).congr fun n =>
      (hF _ (hsS i hi n) _ (hsS j hj n)).symm

/-- The second moment of an element of `L²` as an integral with values in `[0, ∞]`. -/
lemma lintegral_sq_eq (z : Lp ℝ 2 μ) :
    ∫⁻ ω, ENNReal.ofReal (z ω ^ 2) ∂μ = ENNReal.ofReal (‖z‖ ^ 2) := by
  rw [lp_norm_sq_eq_integral, ofReal_integral_eq_lintegral_ofReal (Lp.memLp z).integrable_sq
    (ae_of_all _ fun ω => sq_nonneg _)]

/-- The second moment of a difference in `L²`. -/
lemma lintegral_sub_sq_eq (y z : Lp ℝ 2 μ) :
    ∫⁻ ω, ENNReal.ofReal ((y ω - z ω) ^ 2) ∂μ = ENNReal.ofReal (‖y - z‖ ^ 2) := by
  rw [← lintegral_sq_eq]
  refine lintegral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub y z] with ω hω
  rw [hω, Pi.sub_apply]

end Extension

/-! ### Existence -/

section Existence

/-- The law of independent standard Gaussian variables. -/
local notation "γ" => Measure.infinitePi fun _ : ℕ => gaussianReal 0 1

lemma eval_hasLaw (m : ℕ) : HasLaw (fun ω : ℕ → ℝ => ω m) (gaussianReal 0 1) γ :=
  ⟨(measurable_pi_apply m).aemeasurable, Measure.infinitePi_map_eval _ m⟩

lemma eval_memLp (m : ℕ) : MemLp (fun ω : ℕ → ℝ => ω m) 2 γ :=
  (eval_hasLaw m).hasGaussianLaw.memLp_two

lemma eval_integral (m : ℕ) : ∫ ω, ω m ∂γ = 0 := by
  rw [(eval_hasLaw m).integral_eq, integral_id_gaussianReal]

lemma eval_iIndepFun : iIndepFun (fun (m : ℕ) (ω : ℕ → ℝ) => ω m) γ :=
  iIndepFun_infinitePi (P := fun _ : ℕ => gaussianReal 0 1) (X := fun _ => id)
    fun _ => measurable_id

lemma eval_isGaussianProcess : IsGaussianProcess (fun (m : ℕ) (ω : ℕ → ℝ) => ω m) γ where
  hasGaussianLaw I := iIndepFun.hasGaussianLaw (X := fun (m : I) (ω : ℕ → ℝ) => ω m)
    (fun m => (eval_hasLaw m).hasGaussianLaw) (eval_iIndepFun.precomp Subtype.val_injective)

lemma eval_covariance (k m : ℕ) :
    cov[fun ω : ℕ → ℝ => ω k, fun ω => ω m; γ] = if k = m then 1 else 0 := by
  split_ifs with h
  · subst h
    rw [covariance_self (eval_hasLaw k).aemeasurable, (eval_hasLaw k).variance_eq,
      variance_id_gaussianReal, NNReal.coe_one]
  · exact (eval_iIndepFun.indepFun h).covariance_eq_zero (eval_memLp k) (eval_memLp m)

/-- The coordinates are a centered Gaussian family with the identity as covariance. -/
lemma eval_family : IsCenteredGaussianFamily γ univ (fun k m : ℕ => if k = m then (1 : ℝ) else 0)
    (fun m ω => ω m) := by
  intro n x c _
  have hG : HasGaussianLaw (fun ω : ℕ → ℝ => ∑ i, c i * ω (x i)) γ :=
    ((eval_isGaussianProcess.comp_right x).smul c).hasGaussianLaw_fun_sum (I := Finset.univ)
  have hmean : ∫ ω : ℕ → ℝ, ∑ i, c i * ω (x i) ∂γ = 0 := by
    rw [integral_finsetSum _ fun i _ => ((eval_memLp (x i)).integrable one_le_two).const_mul (c i)]
    exact Finset.sum_eq_zero fun i _ => by rw [integral_const_mul, eval_integral, mul_zero]
  have hvar : Var[fun ω : ℕ → ℝ => ∑ i, c i * ω (x i); γ] =
      ∑ i, ∑ j, c i * c j * (if x i = x j then (1 : ℝ) else 0) := by
    rw [variance_fun_sum fun i => (eval_memLp (x i)).const_mul (c i)]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [covariance_const_mul_left, covariance_const_mul_right, eval_covariance, mul_assoc]
  refine ⟨Var[fun ω : ℕ → ℝ => ∑ i, c i * ω (x i); γ].toNNReal, ?_, hG.aemeasurable, ?_⟩
  · rw [Real.coe_toNNReal _ (variance_nonneg _ _), hvar]
  · rw [hG.map_eq_gaussianReal, hmean]

/-- An orthonormal family in a separable space is countable. -/
lemma countable_of_orthonormal {H κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [TopologicalSpace.SeparableSpace H] {e : κ → H} (he : Orthonormal ℝ e) : Countable κ := by
  refine Pairwise.countable_of_isOpen_disjoint (s := fun k => Metric.ball (e k) (1 / 2)) ?_
    (fun k => Metric.isOpen_ball) fun k => ⟨e k, Metric.mem_ball_self (by norm_num)⟩
  intro k m hkm
  refine Metric.ball_disjoint_ball ?_
  have h2 : ‖e k - e m‖ ^ 2 = 2 := by
    rw [norm_sub_sq_real, he.1 k, he.1 m, he.2 hkm]
    norm_num
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (e k - e m)]

/-- A separable Hilbert space embeds isometrically into the closed span of an orthonormal sequence. -/
lemma exists_isometry_of_orthonormal {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] [NormedAddCommGroup K]
    [InnerProductSpace ℝ K] [CompleteSpace K] {e : ℕ → K} (he : Orthonormal ℝ e) :
    ∃ U : H →ₗᵢ[ℝ] K, ∀ x, U x ∈ (Submodule.span ℝ (e '' univ)).topologicalClosure := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℝ H
  have : Countable w := countable_of_orthonormal b.orthonormal
  obtain ⟨f, hf⟩ := exists_injective_nat w
  have hV := (he.comp f hf).orthogonalFamily
  refine ⟨hV.linearIsometry.comp b.repr.toLinearIsometry, fun x => ?_⟩
  refine mem_closure_of_tendsto (hV.hasSum_linearIsometry (b.repr x)) (Eventually.of_forall ?_)
  intro s
  refine Submodule.sum_mem _ fun k _ => ?_
  exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_image_of_mem e (mem_univ (f k))))

end Existence

end GaussianExtensionAux

open GaussianExtensionAux HardSphereFluctuations.Proofs.BulkField.Growth in
/-- Extension of a Gaussian family by density. The distances in `L²(Ω)` are the distances of the
features. -/
theorem exists_gaussian_extension {Ω ι H : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup H] [InnerProductSpace ℝ H] {S S' : Set ι}
    (hS : S ⊆ S') (Φ : ι → H) {Z : ι → Ω → ℝ}
    (hZ : IsCenteredGaussianFamily μ S (fun i j => inner ℝ (Φ i) (Φ j)) Z)
    (hd : ∀ i ∈ S', Φ i ∈ closure (Φ '' S)) :
    ∃ Z' : ι → Ω → ℝ, IsCenteredGaussianFamily μ S' (fun i j => inner ℝ (Φ i) (Φ j)) Z' ∧
      (∀ i ∈ S, Z' i =ᵐ[μ] Z i) ∧
      (∀ i ∈ S', ∫⁻ ω, ENNReal.ofReal (Z' i ω ^ 2) ∂μ = ENNReal.ofReal (‖Φ i‖ ^ 2)) ∧
      ∀ i ∈ S', ∀ j ∈ S',
        ∫⁻ ω, ENNReal.ofReal ((Z' i ω - Z' j ω) ^ 2) ∂μ = ENNReal.ofReal (‖Φ i - Φ j‖ ^ 2) := by
  obtain ⟨F, hFZ, hF⟩ := exists_lp_family hZ
  have hin : ∀ i ∈ S, ∀ j ∈ S, inner ℝ (F i) (F j) = inner ℝ (Φ i) (Φ j) := fun i hi j hj =>
    gaussianFamily_inner_eq hF hi hj (real_inner_comm _ _)
  obtain ⟨R, hRmem, hRF, hR⟩ := exists_extension_of_inner hin hS hd
  have hcl : ∀ i ∈ S', R i ∈ (Submodule.span ℝ (F '' S)).topologicalClosure := fun i hi =>
    closure_mono Submodule.subset_span (hRmem i hi)
  refine ⟨fun i ω => R i ω, ?_, fun i hi => ?_, fun i hi => ?_, fun i hi j hj => ?_⟩
  · exact isCenteredGaussianFamily_of_mem
      (fun z hz => gaussianFamily_isGaussL2_of_mem_closure hF hz) hcl hR
  · dsimp only
    rw [hRF i hi]
    exact hFZ i hi
  · rw [lintegral_sq_eq, ← real_inner_self_eq_norm_sq, hR i hi i hi, real_inner_self_eq_norm_sq]
  · rw [lintegral_sub_sq_eq, norm_sub_eq_of_inner hR hi hj]

open GaussianExtensionAux HardSphereFluctuations.Proofs.BulkField.Growth in
/-- A Gaussian family with prescribed features in a separable Hilbert space exists. -/
theorem exists_gaussian_of_features {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] (Φ : ι → H) :
    ∃ Z : ι → (ℕ → ℝ) → ℝ, IsCenteredGaussianFamily
      (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1) Set.univ
      (fun i j => inner ℝ (Φ i) (Φ j)) Z := by
  obtain ⟨e, -, he⟩ := exists_lp_family eval_family
  have horth : Orthonormal ℝ e := by
    rw [orthonormal_iff_ite]
    intro k m
    exact gaussianFamily_inner_eq he (mem_univ k) (mem_univ m) (by simp only [eq_comm])
  obtain ⟨U, hU⟩ := exists_isometry_of_orthonormal (H := H) horth
  exact ⟨fun i ω => U (Φ i) ω, isCenteredGaussianFamily_of_mem
    (fun z hz => gaussianFamily_isGaussL2_of_mem_closure he hz) (fun i _ => hU (Φ i))
    fun i _ j _ => U.inner_map_map _ _⟩

/-- A Gaussian family depends on the covariance only on its index set. -/
theorem gaussianFamily_congr_cov {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {S : Set ι}
    {C C' : ι → ι → ℝ} {Z : ι → Ω → ℝ} (hZ : IsCenteredGaussianFamily μ S C Z)
    (hC : ∀ i ∈ S, ∀ j ∈ S, C i j = C' i j) : IsCenteredGaussianFamily μ S C' Z := by
  intro n x c hx
  obtain ⟨v, hv, hL⟩ := hZ n x c hx
  refine ⟨v, hv.trans ?_, hL⟩
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [hC _ (hx i) _ (hx j)]

end HardSphereFluctuations.Lemma62.GaussianFeatures
