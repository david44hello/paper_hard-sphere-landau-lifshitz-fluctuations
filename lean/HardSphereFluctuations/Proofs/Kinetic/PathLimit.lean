-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.RestFluid
public import HardSphereFluctuations.Proofs.Kinetic.PathSpace
public import HardSphereFluctuations.Proofs.Kinetic.PathLimit.Cover
public import HardSphereFluctuations.Proofs.Kinetic.PathLimit.Gaussian
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov

@[expose] public section

/-!
# Tightness and identification of the limit

An abstract limit theorem for processes `X_i` on `[0, T]` with values in a separable Hilbert space `E`. The processes
are uniformly close to continuous processes `Y_i` with a Kolmogorov bound, they are tight at each fixed time, and
their finite-dimensional laws have Gaussian limits with the covariance `K`.
-/

namespace HardSphereFluctuations.Proofs.Kinetic

open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction InnerProductSpace
open MeasureTheory ProbabilityTheory Set Filter

variable {T : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The hypotheses of the limit theorem. -/
structure IsPathApproximation {ι : Type*} (l : Filter ι) {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (P : ∀ i, Measure (Ω i)) (X : ∀ i, Icc (0 : ℝ) T → Ω i → E) (Y : ∀ i, Ω i → C(Icc (0 : ℝ) T, E))
    (K : Icc (0 : ℝ) T × E → Icc (0 : ℝ) T × E → ℝ) : Prop where
  measurable : ∀ i t, AEStronglyMeasurable (X i t) (P i)
  cadlag : ∀ i, ∀ᵐ ω ∂(P i), IsCadlag fun t => X i t ω
  measurable_approx : ∀ i t, AEStronglyMeasurable (fun ω => Y i ω t) (P i)
  close : ∀ δ : ℝ, 0 < δ → Tendsto (fun i => P i {ω | ∃ t, δ ≤ ‖X i t ω - Y i ω t‖}) l (𝓝 0)
  increments : ∃ C : ℝ, ∀ᶠ i in l, ∀ s t : Icc (0 : ℝ) T,
    ∫⁻ ω, ‖Y i ω t - Y i ω s‖ₑ ^ 4 ∂(P i) ≤ ENNReal.ofReal (C * ((t : ℝ) - s) ^ 2)
  second : ∃ C : ℝ, ∀ᶠ i in l, ∀ t, ∫⁻ ω, ‖X i t ω‖ₑ ^ 2 ∂(P i) ≤ ENNReal.ofReal C
  tail : ∀ t, ∀ δ : ℝ, 0 < δ → ∃ S : Submodule ℝ E, FiniteDimensional ℝ S ∧
    ∀ᶠ i in l, ∫⁻ ω, ENNReal.ofReal (Metric.infDist (X i t ω) S ^ 2) ∂(P i) ≤ ENNReal.ofReal δ
  fdd : ∀ (m : ℕ) (p : Fin m → Icc (0 : ℝ) T × E), ∃ v : ℝ≥0, (v : ℝ) = ∑ j, ∑ k, K (p j) (p k) ∧
    ∀ g : ℝ →ᵇ ℝ, Tendsto (fun i => ∫ ω, g (∑ k, ⟪X i (p k).1 ω, (p k).2⟫_ℝ) ∂(P i)) l
      (𝓝 (∫ x, g x ∂(gaussianReal 0 v)))

variable [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace C(Icc (0 : ℝ) T, E)]
  [BorelSpace C(Icc (0 : ℝ) T, E)] {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {Ω : ι → Type*}
  [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
  {X : ∀ i, Icc (0 : ℝ) T → Ω i → E} {Y : ∀ i, Ω i → C(Icc (0 : ℝ) T, E)}
  {K : Icc (0 : ℝ) T × E → Icc (0 : ℝ) T × E → ℝ}

/-- The hypotheses pass to a sequence of indices that tends to the filter. -/
theorem IsPathApproximation.comp_seq {l : Filter ι} (h : IsPathApproximation l P X Y K) {i : ℕ → ι}
    (hi : Tendsto i atTop l) :
    IsPathApproximation atTop (fun n => P (i n)) (fun n => X (i n)) (fun n => Y (i n)) K := by
  obtain ⟨C, hC⟩ := h.increments
  obtain ⟨C', hC'⟩ := h.second
  refine ⟨fun n => h.measurable _, fun n => h.cadlag _, fun n => h.measurable_approx _,
    fun δ hδ => (h.close δ hδ).comp hi, ⟨C, hi.eventually hC⟩, ⟨C', hi.eventually hC'⟩, fun t δ hδ => ?_,
    fun m p => ?_⟩
  · obtain ⟨S, hS, hev⟩ := h.tail t δ hδ
    exact ⟨S, hS, hi.eventually hev⟩
  · obtain ⟨v, hv, hg⟩ := h.fdd m p
    exact ⟨v, hv, fun g => (hg g).comp hi⟩

open PathLimitAux

omit [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace C(Icc (0 : ℝ) T, E)]
  [BorelSpace C(Icc (0 : ℝ) T, E)] [l.IsCountablyGenerated] [∀ i, IsProbabilityMeasure (P i)] in
/-- At each time finitely many small balls carry almost all the mass of `Y`. -/
theorem PathLimitAux.exists_cover_at (h : IsPathApproximation l P X Y K) (t : Icc (0 : ℝ) T) {ε : ℝ≥0∞}
    (hε : 0 < ε) {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : Set E, F.Finite ∧ ∀ᶠ i in l, P i {ω | Y i ω t ∉ nbhd F δ} ≤ ε := by
  refine exists_cover_of_tail (U := fun i => X i t) (fun i => h.measurable i t) (fun η hη => ?_) ?_
    (h.tail t) hε hδ
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h.close η hη) (fun _ => bot_le)
      fun i => measure_mono fun ω hω => ⟨t, hω⟩
  · obtain ⟨C, hC⟩ := h.second
    exact ⟨C, hC.mono fun i hi => hi t⟩

/-- Along a sequence the laws of the continuous processes are tight on `C([0, T], E)`. (Along a general filter there
need not be one compact set for all indices.) -/
theorem IsPathApproximation.tight {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {X : ∀ n, Icc (0 : ℝ) T → Ω n → E} {Y : ∀ n, Ω n → C(Icc (0 : ℝ) T, E)}
    (h : IsPathApproximation atTop P X Y K) :
    IsTightMeasureSet (range fun n => (P n).map (Y n)) := by
  have hYm : ∀ n, AEMeasurable (Y n) (P n) := fun n => aemeasurable_path (h.measurable_approx n)
  have hfin : ∀ n, IsFiniteMeasure ((P n).map (Y n)) := fun n => inferInstance
  refine isTightMeasureSet_range_of_cover fun ε hε δ hδ => ?_
  obtain ⟨G, hG, hev⟩ := exists_cover_paths h.measurable_approx h.increments
    (fun t ε hε δ hδ => exists_cover_at h t hε hδ) hε hδ
  refine ⟨G, hG, hev.mono fun n hn => ?_⟩
  rw [Measure.map_apply_of_aemeasurable (hYm n) (isClosed_nbhd hG δ).measurableSet.compl]
  exact hn

/-- Two Gaussian laws on `C([0, T], E)` with the same covariance agree. -/
theorem gaussian_path_law_unique {Q Q' : Measure C(Icc (0 : ℝ) T, E)} [IsProbabilityMeasure Q]
    [IsProbabilityMeasure Q']
    (hQ : IsCenteredGaussianFamily Q univ K fun p x => ⟪x p.1, p.2⟫_ℝ)
    (hQ' : IsCenteredGaussianFamily Q' univ K fun p x => ⟪x p.1, p.2⟫_ℝ) : Q = Q' :=
  path_law_unique hQ hQ'

omit [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace C(Icc (0 : ℝ) T, E)]
  [BorelSpace C(Icc (0 : ℝ) T, E)] [l.IsCountablyGenerated] [∀ i, IsProbabilityMeasure (P i)] in
/-- The finite sums of scalar values of `X` and `Y` are close in probability. -/
theorem PathLimitAux.close_sum (h : IsPathApproximation l P X Y K) {m : ℕ}
    (p : Fin m → Icc (0 : ℝ) T × E) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun i => P i {ω | η ≤ |∑ k, ⟪X i (p k).1 ω, (p k).2⟫_ℝ - ∑ k, ⟪Y i ω (p k).1, (p k).2⟫_ℝ|}) l
      (𝓝 0) := by
  have hM : 0 ≤ ∑ k, ‖(p k).2‖ := Finset.sum_nonneg fun k _ => norm_nonneg _
  set M : ℝ := ∑ k, ‖(p k).2‖ + 1 with hMdef
  have hM0 : 0 < M := by positivity
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h.close (η / M) (by positivity))
    (fun _ => bot_le) fun i => measure_mono fun ω hω => ?_
  by_contra hcon
  simp only [mem_ofPred_eq, not_exists, not_le] at hcon
  refine absurd (mem_ofPred_eq ▸ hω : η ≤ _) (not_le.2 ?_)
  rw [← Finset.sum_sub_distrib]
  calc |∑ k, (⟪X i (p k).1 ω, (p k).2⟫_ℝ - ⟪Y i ω (p k).1, (p k).2⟫_ℝ)|
      ≤ ∑ k, |⟪X i (p k).1 ω, (p k).2⟫_ℝ - ⟪Y i ω (p k).1, (p k).2⟫_ℝ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, η / M * ‖(p k).2‖ := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [← inner_sub_left]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hcon (p k).1).le (norm_nonneg _))
    _ = η / M * (M - 1) := by rw [← Finset.mul_sum, hMdef, add_sub_cancel_right]
    _ < η / M * M := mul_lt_mul_of_pos_left (sub_one_lt M) (by positivity)
    _ = η := div_mul_cancel₀ _ hM0.ne'

omit [CompleteSpace E] [SecondCountableTopology E] in
/-- A limit in law of `Y` is Gaussian with the covariance `K`. -/
theorem PathLimitAux.gaussian_of_tendsto [l.NeBot] (h : IsPathApproximation l P X Y K)
    {Q : Measure C(Icc (0 : ℝ) T, E)} [IsProbabilityMeasure Q] (hQ : TendstoInDistribution Y l id P Q) :
    IsCenteredGaussianFamily Q univ K fun p x => ⟪x p.1, p.2⟫_ℝ := by
  refine isCenteredGaussianFamily_of_sums (fun m p => ?_) fun c p => ⟨(p.1, c • p.2), fun x => ?_⟩
  swap
  · exact real_inner_smul_right _ _ _
  obtain ⟨v, hv, hg⟩ := h.fdd m p
  set S : C(Icc (0 : ℝ) T, E) → ℝ := fun x => ∑ k, ⟪x (p k).1, (p k).2⟫_ℝ with hS
  have hSc : Continuous S := continuous_finsetSum _ fun k _ => continuous_pathValue (p k)
  have hSY : ∀ i, AEMeasurable (S ∘ Y i) (P i) := fun i =>
    hSc.measurable.comp_aemeasurable (hQ.forall_aemeasurable i)
  have hXm : ∀ i, AEMeasurable (fun ω => ∑ k, ⟪X i (p k).1 ω, (p k).2⟫_ℝ) (P i) := fun i =>
    Finset.aemeasurable_fun_sum _ fun k _ =>
      ((h.measurable i (p k).1).inner aestronglyMeasurable_const).aemeasurable
  have t1 : TendstoInDistribution (fun i => S ∘ Y i) l id P (gaussianReal 0 v) := by
    refine ⟨hSY, aemeasurable_id, ?_⟩
    refine tendsto_iff_forall_lipschitz_integral_tendsto.2 ?_
    rintro g ⟨B, hB⟩ ⟨L, hL⟩
    have e : ∀ i, ∫ x, g x ∂((P i).map (S ∘ Y i)) = ∫ ω, g (S (Y i ω)) ∂(P i) := fun i =>
      integral_map (hSY i) hL.continuous.aestronglyMeasurable
    simp only [ProbabilityMeasure.coe_mk, e, Measure.map_id]
    have h1 := hg (BoundedContinuousFunction.mkOfBound ⟨g, hL.continuous⟩ B hB)
    have h2 := tendsto_integral_sub_of_close hXm hSY (fun η hη => close_sum h p hη) hB hL
    have h3 := h1.sub h2
    simp only [sub_zero] at h3
    exact h3.congr fun i => sub_sub_cancel _ _
  have t2 : TendstoInDistribution (fun i => S ∘ Y i) l (S ∘ id) P Q := hQ.continuous_comp hSc
  have e := tendstoInDistribution_unique _ t2 t1
  rw [Measure.map_id, Function.comp_id] at e
  exact ⟨v, hv, hSc.measurable.aemeasurable, e⟩

/-- Along a sequence a subsequence of `Y` converges in law. -/
theorem PathLimitAux.exists_subseq_limit {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {X : ∀ n, Icc (0 : ℝ) T → Ω n → E}
    {Y : ∀ n, Ω n → C(Icc (0 : ℝ) T, E)} (h : IsPathApproximation atTop P X Y K) :
    ∃ (Q : ProbabilityMeasure C(Icc (0 : ℝ) T, E)) (φ : ℕ → ℕ), StrictMono φ ∧
      TendstoInDistribution (fun n => Y (φ n)) atTop id (fun n => P (φ n)) (Q : Measure _) := by
  have hYm : ∀ n, AEMeasurable (Y n) (P n) := fun n => aemeasurable_path (h.measurable_approx n)
  set ν : ℕ → ProbabilityMeasure C(Icc (0 : ℝ) T, E) := fun n => ⟨(P n).map (Y n), inferInstance⟩
  have hcomp : IsCompact (closure (range ν)) := by
    refine isCompact_closure_of_isTightMeasureSet (h.tight.subset ?_)
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact ⟨n, rfl⟩
  obtain ⟨Q, -, φ, hφ, hQ⟩ := hcomp.tendsto_subseq fun n => subset_closure (mem_range_self n)
  refine ⟨Q, φ, hφ, fun n => hYm _, aemeasurable_id, ?_⟩
  have e : (⟨(Q : Measure C(Icc (0 : ℝ) T, E)).map id, inferInstance⟩ : ProbabilityMeasure C(Icc (0 : ℝ) T, E)) = Q :=
    Subtype.ext Measure.map_id
  rw [e]
  exact hQ

/-- The Gaussian law on `C([0, T], E)` with the covariance `K` exists. -/
theorem IsPathApproximation.exists_limit [l.NeBot] (h : IsPathApproximation l P X Y K) :
    ∃ Q : Measure C(Icc (0 : ℝ) T, E), IsProbabilityMeasure Q ∧
      IsCenteredGaussianFamily Q univ K fun p x => ⟪x p.1, p.2⟫_ℝ := by
  obtain ⟨i, hi⟩ := exists_seq_tendsto l
  obtain ⟨Q, φ, hφ, hQ⟩ := exists_subseq_limit (h.comp_seq hi)
  exact ⟨Q, inferInstance, gaussian_of_tendsto ((h.comp_seq hi).comp_seq hφ.tendsto_atTop) hQ⟩

/-- Convergence in law of the continuous processes in `C([0, T], E)`. -/
theorem PathLimitAux.tendsto_approx (h : IsPathApproximation l P X Y K) {Q : Measure C(Icc (0 : ℝ) T, E)}
    [IsProbabilityMeasure Q] (hQ : IsCenteredGaussianFamily Q univ K fun p x => ⟪x p.1, p.2⟫_ℝ) :
    TendstoInDistribution Y l id P Q := by
  refine ⟨fun i => aemeasurable_path (h.measurable_approx i), aemeasurable_id, ?_⟩
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨Q', φ, hφ, hQ'⟩ := exists_subseq_limit (h.comp_seq hns)
  have hG := gaussian_of_tendsto ((h.comp_seq hns).comp_seq hφ.tendsto_atTop) hQ'
  obtain rfl := path_law_unique hQ hG
  exact ⟨φ, hQ'.tendsto⟩

omit [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
  [MeasurableSpace C(Icc (0 : ℝ) T, E)] [BorelSpace C(Icc (0 : ℝ) T, E)] in
/-- A continuous path as an element of `D([0, T], E)`. -/
lemma PathLimitAux.ofFun_path (x : C(Icc (0 : ℝ) T, E)) :
    CadlagPath.ofFun (fun t => x t) = CadlagPath.ofContinuous x :=
  Subtype.ext (funext fun t => CadlagPath.ofFun_apply x.continuous.isCadlag t)

/-- Convergence in law in `D([0, T], E)` with the `J₁` topology. -/
theorem IsPathApproximation.tendsto (h : IsPathApproximation l P X Y K) {Q : Measure C(Icc (0 : ℝ) T, E)}
    [IsProbabilityMeasure Q] (hQ : IsCenteredGaussianFamily Q univ K fun p x => ⟪x p.1, p.2⟫_ℝ) :
    TendstoInDistribution (fun i ω => CadlagPath.ofFun fun t => X i t ω) l CadlagPath.ofContinuous P Q := by
  have h1 := (tendsto_approx h hQ).continuous_comp continuous_ofContinuous
  have h2 : TendstoInDistribution (fun i ω => CadlagPath.ofFun fun t => Y i ω t) l CadlagPath.ofContinuous P Q := by
    simp_rw [ofFun_path]
    exact h1
  exact tendstoInDistribution_of_close h.measurable (fun i => ae_of_all _ fun ω => (Y i ω).continuous.isCadlag)
    h.cadlag h.close h2

end HardSphereFluctuations.Proofs.Kinetic
