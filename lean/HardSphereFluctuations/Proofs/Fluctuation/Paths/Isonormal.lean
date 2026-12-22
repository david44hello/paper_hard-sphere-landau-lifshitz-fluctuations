-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.RestFluid
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Probability.ProductMeasure
import HardSphereFluctuations.Proofs.BulkGaussianResponse
import HardSphereFluctuations.Proofs.GaussianCoupling
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An isonormal process on a sequence of standard normal variables

A separable Hilbert space embeds isometrically in the square summable sequences, and a sequence `u` gives the
Gaussian variable `∑ u_n ω_n`. Curves in the Hilbert space with increments of order `|t - s|^{1/2}` have continuous
versions, and dyadic chaining bounds the supremum of a small one.
-/

namespace HardSphereFluctuations.Proofs.Fluctuation.PathsAux

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℝ K]

/-- A separable Hilbert space embeds isometrically in the square summable sequences. -/
theorem exists_coordinates (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    [TopologicalSpace.SeparableSpace K] :
    ∃ u : K →ₗ[ℝ] (ℕ → ℝ), ∀ x : K, HasSum (fun n => u x n ^ 2) (‖x‖ ^ 2) := by
  have : SecondCountableTopology K := UniformSpace.secondCountable_of_separable K
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℝ K
  have : Countable w := countable_of_hilbertBasis_secondCountable b
  obtain ⟨e, he⟩ := Countable.exists_injective_nat w
  refine ⟨(Function.ExtendByZero.linearMap ℝ ℝ e).comp
    (LinearMap.pi fun i => (innerSL ℝ (b i) : K →L[ℝ] ℝ).toLinearMap), fun x => ?_⟩
  have h1 : HasSum (fun i => (inner ℝ (b i) x) ^ 2) (‖x‖ ^ 2) := by
    have h := b.hasSum_inner_mul_inner x x
    rw [real_inner_self_eq_norm_sq] at h
    refine h.congr_fun fun i => ?_
    rw [real_inner_comm (b i) x, sq]
  have h2 := (hasSum_extend_zero he).mpr h1
  refine h2.congr_fun fun n => ?_
  by_cases hn : ∃ i, e i = n
  · obtain ⟨i, rfl⟩ := hn
    simp [Function.ExtendByZero.linearMap, he.extend_apply]
  · simp [Function.ExtendByZero.linearMap, Function.extend_apply' _ _ _ hn]

/-! ### Laws of linear combinations -/

lemma norm_sum_smul_sq {ι : Type*} [Fintype ι] (c : ι → ℝ) (x : ι → K) :
    ‖∑ i, c i • x i‖ ^ 2 = ∑ i, ∑ j, c i * c j * inner ℝ (x i) (x j) := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right]
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {W : K → Ω → ℝ}

/-- A linear combination of an isonormal process over a finite index type. -/
lemma hasLaw_sum (hW : IsCenteredGaussianFamily μ univ (fun x y : K => inner ℝ x y) W) {ι : Type*} [Fintype ι]
    (c : ι → ℝ) (x : ι → K) :
    HasLaw (fun ω => ∑ i, c i * W (x i) ω) (gaussianReal 0 (‖∑ i, c i • x i‖₊ ^ 2)) μ := by
  let e := Fintype.equivFin ι
  obtain ⟨v, hv, hL⟩ := hW (Fintype.card ι) (fun i => x (e.symm i)) (fun i => c (e.symm i)) fun _ => mem_univ _
  have h1 : v = ‖∑ i, c i • x i‖₊ ^ 2 := by
    refine NNReal.coe_injective (hv.trans ?_)
    rw [NNReal.coe_pow, coe_nnnorm, ← e.symm.sum_comp, norm_sum_smul_sq]
  rw [← h1]
  have h2 : (fun ω => ∑ i, c i * W (x i) ω) = fun ω => ∑ i, c (e.symm i) * W (x (e.symm i)) ω := by
    funext ω
    exact (e.symm.sum_comp fun i => c i * W (x i) ω).symm
  rw [h2]
  exact hL

/-- The difference of a variable and a finite linear combination. -/
lemma hasLaw_sub_sum (hW : IsCenteredGaussianFamily μ univ (fun x y : K => inner ℝ x y) W) (y : K) {ι : Type*}
    (s : Finset ι) (c : ι → ℝ) (x : ι → K) :
    HasLaw (fun ω => W y ω - ∑ i ∈ s, c i * W (x i) ω)
      (gaussianReal 0 (‖y - ∑ i ∈ s, c i • x i‖₊ ^ 2)) μ := by
  have h := hasLaw_sum hW (ι := Option s) (fun o => o.elim 1 fun i => -c i) (fun o => o.elim y fun i => x i)
  simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, one_smul, one_mul, neg_smul, neg_mul,
    Finset.sum_neg_distrib, ← sub_eq_add_neg] at h
  rw [Finset.sum_coe_sort s fun i => c i • x i] at h
  refine h.congr (Filter.Eventually.of_forall fun ω => ?_)
  exact congrArg (W y ω - ·) (Finset.sum_coe_sort s fun i => c i * W (x i) ω).symm

lemma hasLaw_eval (hW : IsCenteredGaussianFamily μ univ (fun x y : K => inner ℝ x y) W) (y : K) :
    HasLaw (W y) (gaussianReal 0 (‖y‖₊ ^ 2)) μ := by
  simpa using hasLaw_sub_sum hW y (∅ : Finset ℕ) (fun _ => 0) fun _ => 0

lemma hasLaw_sub (hW : IsCenteredGaussianFamily μ univ (fun x y : K => inner ℝ x y) W) (y x : K) :
    HasLaw (fun ω => W y ω - W x ω) (gaussianReal 0 (‖y - x‖₊ ^ 2)) μ := by
  simpa using hasLaw_sub_sum hW y ({0} : Finset ℕ) (fun _ => 1) fun _ => x

/-- The second moment of a centered normal variable. -/
lemma lintegral_sq_of_hasLaw {X : Ω → ℝ} {v : ℝ≥0} (h : HasLaw X (gaussianReal 0 v) μ) :
    ∫⁻ ω, ‖X ω‖ₑ ^ 2 ∂μ = v := by
  have h1 : ∫⁻ ω, ‖X ω‖ₑ ^ 2 ∂μ = ∫⁻ x, ‖x‖ₑ ^ 2 ∂gaussianReal 0 v := by
    rw [← h.map_eq, lintegral_map' (by fun_prop) h.aemeasurable]
  have h2 : eVar[fun x : ℝ => x; gaussianReal 0 v] = ∫⁻ x, ‖x‖ₑ ^ 2 ∂gaussianReal 0 v := by
    simp [evariance, integral_id_gaussianReal]
  have h3 : MemLp (fun x : ℝ => x) 2 (gaussianReal 0 v) := memLp_id_gaussianReal 2
  rw [h1, ← h2, ← h3.ofReal_variance_eq, variance_fun_id_gaussianReal, ENNReal.ofReal_coe_nnreal]

/-! ### Existence of the process with continuous versions -/

/-- The isonormal process on `K`. Every curve with increments of order `|t - s|^{1/2}` has a continuous version. -/
theorem exists_isonormal (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    [TopologicalSpace.SeparableSpace K] {T : ℝ} (hT : 0 < T) :
    ∃ W : K → (ℕ → ℝ) → ℝ,
      IsCenteredGaussianFamily (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1) univ
        (fun x y : K => inner ℝ x y) W ∧
      ∀ (D : ℝ → K) (a : ℝ), (∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖D t - D s‖ ≤ a * Real.sqrt |t - s|) →
        ∃ Y : (ℕ → ℝ) → C(Icc (0 : ℝ) T, ℝ),
          AEMeasurable Y (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1) ∧
          ∀ t : Icc (0 : ℝ) T, (fun ω => Y ω t) =ᵐ[Measure.infinitePi fun _ : ℕ => gaussianReal 0 1] W (D t) := by
  obtain ⟨u, hu⟩ := exists_coordinates K
  refine ⟨fun x => gaussSeqSum (u x) (hu x).summable, ?_, ?_⟩
  · intro n x c _
    have hs : ∀ m, u (∑ i, c i • x i) m = ∑ i, c i * u (x i) m := fun m => by
      simp [map_sum, map_smul, Finset.sum_apply]
    have hsum : HasSum (fun m => (∑ i, c i * u (x i) m) ^ 2) (‖∑ i, c i • x i‖ ^ 2) := by
      have h := hu (∑ i, c i • x i)
      simp only [hs] at h
      exact h
    refine ⟨_, ?_, (gaussSeqSum_hasLaw hsum.summable).congr
      (gaussSeqSum_finset_sum c (fun i => u (x i)) (fun i => (hu (x i)).summable) hsum.summable).symm⟩
    exact hsum.tsum_eq.trans (norm_sum_smul_sq c x)
  · intro D a hD
    have hb : ∀ t s : Icc (0 : ℝ) T, Summable (fun n => (u (D t) n - u (D s) n) ^ 2) ∧
        ∑' n, (u (D t) n - u (D s) n) ^ 2 ≤ (a ^ 2 * Real.sqrt T + 1) * Real.sqrt |(t : ℝ) - s| := by
      intro t s
      have h := hu (D t - D s)
      simp only [map_sub, Pi.sub_apply] at h
      refine ⟨h.summable, h.tsum_eq.le.trans ?_⟩
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (hD s s.2 t t.2) 2
      have h2 : |(t : ℝ) - s| ≤ T := by
        rw [abs_le]; constructor <;> linarith [t.2.1, t.2.2, s.2.1, s.2.2]
      have h3 : Real.sqrt |(t : ℝ) - s| ≤ Real.sqrt T := Real.sqrt_le_sqrt h2
      have h4 := Real.sqrt_nonneg |(t : ℝ) - s|
      calc ‖D t - D s‖ ^ 2 ≤ (a * Real.sqrt |(t : ℝ) - s|) ^ 2 := h1
        _ = a ^ 2 * (Real.sqrt |(t : ℝ) - s| * Real.sqrt |(t : ℝ) - s|) := by ring
        _ ≤ a ^ 2 * (Real.sqrt T * Real.sqrt |(t : ℝ) - s|) := by gcongr
        _ ≤ (a ^ 2 * Real.sqrt T + 1) * Real.sqrt |(t : ℝ) - s| := by linarith
    obtain ⟨Y, hYm, hY⟩ := exists_continuous_gaussian_of_seq_family hT (fun t : Icc (0 : ℝ) T => u (D t))
      (fun t => (hu (D t)).summable) (a ^ 2 * Real.sqrt T + 1) (by positivity) hb
    exact ⟨Y, hYm, hY⟩

/-! ### The supremum of a small curve -/

/-- Dyadic chaining for a continuous version of a curve in `K`. -/
theorem exists_sup_bound {T : ℝ} (hT : 0 < T) : ∃ C : ℝ, 0 < C ∧
    ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℝ K] (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] (W : K → Ω → ℝ),
      IsCenteredGaussianFamily μ univ (fun x y : K => inner ℝ x y) W →
      ∀ (D : ℝ → K) (a κ : ℝ), 0 < a → 0 < κ → κ ≤ 1 / 2 → (∀ t ∈ Icc 0 T, ‖D t‖ ≤ a * κ) →
        (∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖D t - D s‖ ≤ a * Real.sqrt |t - s|) →
        ∀ Y : Ω → C(Icc (0 : ℝ) T, ℝ), (∀ t : Icc (0 : ℝ) T, (fun ω => Y ω t) =ᵐ[μ] W (D t)) →
          ∫⁻ ω, ‖Y ω‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal ((C * a * κ * Real.sqrt (Real.log (1 / κ))) ^ 2) := by
  obtain ⟨C, hC, hch⟩ := gaussian_process_dyadic_chaining_L2_proof
  refine ⟨C * (1 + Real.sqrt T), by positivity, ?_⟩
  intro K _ _ Ω _ μ _ W hW D a κ ha hκ hκ2 hD hinc Y hY
  let Z : ℝ → Ω → ℝ := fun t ω => IccExtend hT.le (Y ω) t
  have hZ : ∀ t (ht : t ∈ Icc 0 T), Z t =ᵐ[μ] W (D t) := fun t ht => by
    refine (Filter.EventuallyEq.of_eq (funext fun ω => ?_)).trans (hY ⟨t, ht⟩)
    exact IccExtend_of_mem hT.le (Y ω) ht
  obtain ⟨h1, h2⟩ := hch μ T a κ hT ha hκ (by linarith) Z
    (fun ω => ((Y ω).continuous.Icc_extend' (h := hT.le)).continuousOn)
    (fun t ht => ⟨‖D t‖₊ ^ 2, by
      rw [NNReal.coe_pow, coe_nnnorm]
      exact pow_le_pow_left₀ (norm_nonneg _) (hD t ht) 2, (hasLaw_eval hW (D t)).congr (hZ t ht)⟩)
    (fun s hs t ht => ⟨‖D t - D s‖₊ ^ 2, by
      rw [NNReal.coe_pow, coe_nnnorm]
      refine (pow_le_pow_left₀ (norm_nonneg _) (hinc s hs t ht) 2).trans_eq ?_
      rw [mul_pow, Real.sq_sqrt (abs_nonneg _)],
      (hasLaw_sub hW (D t) (D s)).congr ((hZ t ht).sub (hZ s hs))⟩)
  set S : Ω → ℝ := fun ω => sSup ((fun t => |Z t ω|) '' Icc 0 T)
  have hle : ∀ ω, ‖Y ω‖ ≤ S ω := fun ω => by
    have hb : BddAbove ((fun t => |Z t ω|) '' Icc 0 T) := by
      refine ⟨‖Y ω‖, ?_⟩
      rintro _ ⟨t, _, rfl⟩
      exact (Y ω).norm_coe_le_norm _
    have hm : ∀ t : Icc (0 : ℝ) T, |Y ω t| ≤ S ω := fun t => by
      refine le_csSup hb ⟨t, t.2, ?_⟩
      change |IccExtend hT.le (Y ω) t| = _
      rw [IccExtend_val]
    exact (ContinuousMap.norm_le _ ((abs_nonneg _).trans (hm ⟨0, le_rfl, hT.le⟩))).mpr hm
  have hlog : 0 ≤ Real.log (1 / κ) := Real.log_nonneg (by rw [le_div_iff₀ hκ]; linarith)
  calc ∫⁻ ω, ‖Y ω‖ₑ ^ 2 ∂μ ≤ ∫⁻ ω, ENNReal.ofReal (S ω ^ 2) ∂μ := by
        refine lintegral_mono fun ω => ?_
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hle ω) 2)
    _ = ENNReal.ofReal (∫ ω, S ω ^ 2 ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal h1 (ae_of_all _ fun _ => sq_nonneg _)).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Real.sq_sqrt (integral_nonneg fun ω => sq_nonneg (S ω))]
        refine pow_le_pow_left₀ (Real.sqrt_nonneg _) (h2.trans_eq ?_) 2
        ring

end HardSphereFluctuations.Proofs.Fluctuation.PathsAux
