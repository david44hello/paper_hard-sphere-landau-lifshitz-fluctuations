-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Tightness on `C([0, T], E)` from finite covers

A sequence of finite measures on a complete separable metric space is tight if finitely many small balls carry
almost all the mass of almost all the measures. On the path space such covers come from covers at the points of a dyadic
grid and a bound for the fourth moments of the increments, by chaining along the dyadic grids.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.PathLimitAux

open scoped ENNReal NNReal Topology
open MeasureTheory Set Filter

/-! ### Tightness from finite covers -/

section Cover

variable {M : Type*} [PseudoMetricSpace M]

/-- The union of the closed balls with radius `δ` around the points of `F`. -/
def nbhd (F : Set M) (δ : ℝ) : Set M := ⋃ y ∈ F, Metric.closedBall y δ

lemma mem_nbhd {F : Set M} {δ : ℝ} {x : M} : x ∈ nbhd F δ ↔ ∃ y ∈ F, dist x y ≤ δ := by
  simp [nbhd]

lemma isClosed_nbhd {F : Set M} (hF : F.Finite) (δ : ℝ) : IsClosed (nbhd F δ) :=
  hF.isClosed_biUnion fun _ _ => Metric.isClosed_closedBall

lemma nbhd_mono {F F' : Set M} (h : F ⊆ F') (δ : ℝ) : nbhd F δ ⊆ nbhd F' δ :=
  biUnion_subset_biUnion_left h

variable [CompleteSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

/-- Finitely many balls carry almost all the mass of one finite measure. -/
lemma exists_cover_single (μ : Measure M) [IsFiniteMeasure μ] {ε : ℝ≥0∞} (hε : 0 < ε) {δ : ℝ}
    (hδ : 0 < δ) : ∃ F : Set M, F.Finite ∧ μ (nbhd F δ)ᶜ ≤ ε := by
  obtain ⟨K, hK, hle⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
    (isTightMeasureSet_singleton (μ := μ)) ε hε
  obtain ⟨F, -, hF, hcov⟩ := hK.finite_cover_balls hδ
  refine ⟨F, hF, (measure_mono (compl_subset_compl.2 ?_)).trans (hle μ rfl)⟩
  exact hcov.trans (iUnion₂_mono fun y _ => Metric.ball_subset_closedBall)

/-- A cover for almost all indices extends to a cover for all indices. -/
lemma exists_cover_all {μ : ℕ → Measure M} [∀ n, IsFiniteMeasure (μ n)] {ε : ℝ≥0∞} (hε : 0 < ε) {δ : ℝ}
    (hδ : 0 < δ) (h : ∃ F : Set M, F.Finite ∧ ∀ᶠ n in atTop, μ n (nbhd F δ)ᶜ ≤ ε) :
    ∃ F : Set M, F.Finite ∧ ∀ n, μ n (nbhd F δ)ᶜ ≤ ε := by
  obtain ⟨F, hF, hev⟩ := h
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  choose G hG hGle using fun n => exists_cover_single (μ n) hε hδ
  refine ⟨F ∪ ⋃ n ∈ Iio N, G n, hF.union ((finite_Iio N).biUnion fun n _ => hG n), fun n => ?_⟩
  rcases lt_or_ge n N with hn | hn
  · have hsub : G n ⊆ F ∪ ⋃ n ∈ Iio N, G n :=
      (subset_biUnion_of_mem (u := G) (mem_Iio.2 hn)).trans subset_union_right
    exact (measure_mono (compl_subset_compl.2 (nbhd_mono hsub δ))).trans (hGle n)
  · exact (measure_mono (compl_subset_compl.2 (nbhd_mono subset_union_left δ))).trans (hN n hn)

/-- A sequence of finite measures is tight if finitely many small balls carry almost all the mass. -/
theorem isTightMeasureSet_range_of_cover {μ : ℕ → Measure M} [∀ n, IsFiniteMeasure (μ n)]
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∀ δ : ℝ, 0 < δ →
      ∃ F : Set M, F.Finite ∧ ∀ᶠ n in atTop, μ n (nbhd F δ)ᶜ ≤ ε) :
    IsTightMeasureSet (range μ) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨e, he, hsum⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ℕ
  have hpos : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  choose F hF hle using fun k : ℕ => exists_cover_all (he k) (hpos k) (h _ (he k) _ (hpos k))
  refine ⟨⋂ k : ℕ, nbhd (F k) (1 / ((k : ℝ) + 1)), ?_, ?_⟩
  · refine TotallyBounded.isCompact_of_isClosed ?_ (isClosed_iInter fun k => isClosed_nbhd (hF k) _)
    rw [Metric.totallyBounded_iff]
    intro r hr
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hr
    exact ⟨F k, hF k, (iInter_subset _ k).trans
      (iUnion₂_mono fun y _ => Metric.closedBall_subset_ball hk)⟩
  · rintro _ ⟨n, rfl⟩
    rw [compl_iInter]
    exact (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum fun k => hle k n).trans hsum.le)

end Cover

/-! ### Two elementary estimates -/

/-- The inequality of Markov with real constants. -/
lemma measure_le_of_lintegral_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → ℝ≥0∞}
    (hf : AEMeasurable f P) {a e : ℝ} (ha : 0 < a) (h : ∫⁻ ω, f ω ∂P ≤ ENNReal.ofReal (e * a)) :
    P {ω | ENNReal.ofReal a ≤ f ω} ≤ ENNReal.ofReal e := by
  refine (meas_ge_le_lintegral_div hf (ENNReal.ofReal_pos.2 ha).ne' ENNReal.ofReal_ne_top).trans ?_
  refine ENNReal.div_le_of_le_mul ?_
  rwa [← ENNReal.ofReal_mul' ha.le]

/-- Room for three errors. -/
lemma exists_third {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ e : ℝ, 0 < e ∧ ENNReal.ofReal e + ENNReal.ofReal e + ENNReal.ofReal e ≤ ε := by
  obtain ⟨r, hr0, hr, hrε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  have hr' : 0 < r := ENNReal.ofReal_pos.1 hr
  refine ⟨r / 3, by positivity, ?_⟩
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity)
    (by positivity)]
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hrε.le
  linarith

/-! ### Measurability of random paths -/

section Paths

variable {T : ℝ} {E : Type*} [NormedAddCommGroup E]

/-- A random path is measurable if its values at fixed times are measurable. -/
lemma aemeasurable_path [SecondCountableTopology E] [mC : MeasurableSpace C(Icc (0 : ℝ) T, E)]
    [hB : BorelSpace C(Icc (0 : ℝ) T, E)] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → C(Icc (0 : ℝ) T, E)} (hY : ∀ t, AEStronglyMeasurable (fun ω => Y ω t) P) :
    AEMeasurable Y P := by
  classical
  borelize E
  obtain rfl : mC = ContinuousMap.measurableSpace := hB.measurable_eq
  obtain ⟨D, hD, hDd⟩ := TopologicalSpace.exists_countable_dense (Icc (0 : ℝ) T)
  have := hD.to_subtype
  have hall : ∀ᵐ ω ∂P, ∀ t : D, Y ω t = (hY t).mk _ ω := ae_all_iff.2 fun t => (hY t).ae_eq_mk
  obtain ⟨A, hA, hAm, hAeq⟩ := hall.exists_measurable_mem
  set Y' : Ω → C(Icc (0 : ℝ) T, E) := fun ω => if ω ∈ A then Y ω else 0 with hY'
  refine ⟨Y', ?_, by filter_upwards [hA] with ω hω; simp [hY', hω]⟩
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  obtain ⟨s, hs, hst⟩ := mem_closure_iff_seq_limit.1 (hDd t)
  refine measurable_of_tendsto_metrizable (f := fun n ω => Y' ω (s n)) (fun n => ?_)
    (tendsto_pi_nhds.2 fun ω => ((Y' ω).continuous.tendsto t).comp hst)
  have e : (fun ω => Y' ω (s n)) = A.indicator ((hY (s n)).mk _) := by
    funext ω
    by_cases hω : ω ∈ A
    · simp only [hY', ite_eq_left hω, indicator_of_mem hω]
      exact hAeq ω hω ⟨s n, hs n⟩
    · simp [hY', hω]
  rw [e]
  exact (hY (s n)).stronglyMeasurable_mk.measurable.indicator hAm

/-! ### The dyadic grids -/

/-- The point `j T / 2^k` of `[0, T]`. -/
noncomputable def gridPt (hT : 0 ≤ T) (k j : ℕ) : Icc (0 : ℝ) T := projIcc 0 T hT (T * j / 2 ^ k)

/-- The number of the last point of the grid `k` in front of `s`. -/
noncomputable def gridIdx (k : ℕ) (s : Icc (0 : ℝ) T) : ℕ := ⌊(2 : ℝ) ^ k * ((s : ℝ) / T)⌋₊

lemma gridIdx_le (k : ℕ) (s : Icc (0 : ℝ) T) : gridIdx k s ≤ 2 ^ k := by
  have h : (2 : ℝ) ^ k * ((s : ℝ) / T) ≤ 2 ^ k :=
    mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀ s.2.2 (s.2.1.trans s.2.2))
  exact Nat.floor_le_of_le (by exact_mod_cast h)

lemma gridIdx_succ_div_two (k : ℕ) (s : Icc (0 : ℝ) T) : gridIdx (k + 1) s / 2 = gridIdx k s := by
  unfold gridIdx
  rw [← Nat.floor_div_ofNat]
  congr 1
  rw [pow_succ]
  ring

lemma abs_gridPt_succ_sub_le (hT : 0 ≤ T) (k j : ℕ) :
    |(gridPt hT (k + 1) j : ℝ) - gridPt hT k (j / 2)| ≤ T / 2 ^ (k + 1) := by
  refine (abs_projIcc_sub_projIcc hT).trans ?_
  have hj : (j : ℝ) = 2 * ((j / 2 : ℕ) : ℝ) + ((j % 2 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod j 2).symm
  have hr : ((j % 2 : ℕ) : ℝ) ≤ 1 := by
    exact_mod_cast Nat.lt_succ_iff.1 (Nat.mod_lt j two_pos)
  have hr0 : (0 : ℝ) ≤ ((j % 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have e : T * (j : ℝ) / 2 ^ (k + 1) - T * ((j / 2 : ℕ) : ℝ) / 2 ^ k =
      T / 2 ^ (k + 1) * ((j % 2 : ℕ) : ℝ) := by
    rw [hj, pow_succ]
    field_simp
    ring
  rw [e, abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) hr

lemma tendsto_gridPt (hT : 0 ≤ T) (s : Icc (0 : ℝ) T) :
    Tendsto (fun k => gridPt hT k (gridIdx k s)) atTop (𝓝 s) := by
  have hs : T * ((s : ℝ) / T) = s := by
    rcases hT.eq_or_lt with h | h
    · have h1 := s.2.1
      have h2 := s.2.2
      have : (s : ℝ) = 0 := le_antisymm (h2.trans h.symm.le) h1
      simp [this]
    · field_simp
  have hb : ∀ k : ℕ, dist (gridPt hT k (gridIdx k s)) s ≤ T * (1 / 2) ^ k := by
    intro k
    have hx : 0 ≤ (2 : ℝ) ^ k * ((s : ℝ) / T) := mul_nonneg (by positivity) (div_nonneg s.2.1 hT)
    have h1 := Nat.floor_le hx
    have h2 := (Nat.lt_floor_add_one ((2 : ℝ) ^ k * ((s : ℝ) / T))).le
    have hp : projIcc 0 T hT (s : ℝ) = s := projIcc_val hT s
    rw [Subtype.dist_eq, Real.dist_eq]
    nth_rewrite 2 [← hp]
    refine (abs_projIcc_sub_projIcc hT).trans ?_
    have e : T * (gridIdx k s : ℝ) / 2 ^ k - s =
        T * (1 / 2) ^ k * ((gridIdx k s : ℝ) - 2 ^ k * ((s : ℝ) / T)) := by
      have h2 : (1 / 2 : ℝ) ^ k * 2 ^ k = 1 := by rw [← mul_pow]; norm_num
      have h3 : (1 : ℝ) / 2 ^ k = (1 / 2) ^ k := by rw [one_div, one_div, inv_pow]
      calc T * (gridIdx k s : ℝ) / 2 ^ k - s = T * (gridIdx k s : ℝ) * (1 / 2 ^ k) - s := by ring
        _ = T * (gridIdx k s : ℝ) * (1 / 2) ^ k - T * ((s : ℝ) / T) * ((1 / 2) ^ k * 2 ^ k) := by
          rw [h3, h2, hs, mul_one]
        _ = _ := by ring
    rw [e, abs_mul, abs_of_nonneg (by positivity)]
    refine mul_le_of_le_one_right (by positivity) (abs_le.2 ⟨?_, ?_⟩) <;> unfold gridIdx <;> linarith
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) hb ?_)
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul T

/-! ### Chaining -/

/-- The increments of `y` between the grids `k` and `k + 1` are at most `(9/10)^k` for `k ≥ m`. -/
def IsTamePath (hT : 0 ≤ T) (m : ℕ) (y : C(Icc (0 : ℝ) T, E)) : Prop :=
  ∀ k, m ≤ k → ∀ j ≤ 2 ^ (k + 1), ‖y (gridPt hT (k + 1) j) - y (gridPt hT k (j / 2))‖ ≤ (9 / 10 : ℝ) ^ k

/-- A tame path stays close to its values on the grid. -/
lemma IsTamePath.norm_sub_le {hT : 0 ≤ T} {m : ℕ} {y : C(Icc (0 : ℝ) T, E)} (h : IsTamePath hT m y)
    (s : Icc (0 : ℝ) T) : ‖y s - y (gridPt hT m (gridIdx m s))‖ ≤ 10 * (9 / 10 : ℝ) ^ m := by
  have hind : ∀ i : ℕ, ‖y (gridPt hT (m + i) (gridIdx (m + i) s)) - y (gridPt hT m (gridIdx m s))‖ ≤
      10 * (9 / 10 : ℝ) ^ m - 10 * (9 / 10 : ℝ) ^ (m + i) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have h1 := h (m + i) (Nat.le_add_right _ _) (gridIdx (m + i + 1) s) (gridIdx_le _ s)
      rw [gridIdx_succ_div_two] at h1
      have h2 := norm_sub_le_norm_sub_add_norm_sub (y (gridPt hT (m + i + 1) (gridIdx (m + i + 1) s)))
        (y (gridPt hT (m + i) (gridIdx (m + i) s))) (y (gridPt hT m (gridIdx m s)))
      have h3 : (9 / 10 : ℝ) ^ (m + (i + 1)) = (9 / 10 : ℝ) ^ (m + i) * (9 / 10) := by
        rw [← add_assoc, pow_succ]
      rw [h3, ← add_assoc]
      linarith
  have hlim : Tendsto (fun i => ‖y (gridPt hT (m + i) (gridIdx (m + i) s)) - y (gridPt hT m (gridIdx m s))‖)
      atTop (𝓝 ‖y s - y (gridPt hT m (gridIdx m s))‖) := by
    have h1 := (y.continuous.tendsto s).comp ((tendsto_gridPt hT s).comp (tendsto_add_atTop_nat m))
    have h2 : Tendsto (fun i => y (gridPt hT (m + i) (gridIdx (m + i) s))) atTop (𝓝 (y s)) :=
      h1.congr fun i => by simp only [Function.comp_apply, add_comm]
    exact (h2.sub_const _).norm
  refine le_of_tendsto hlim (Eventually.of_forall fun i => (hind i).trans ?_)
  have : (0 : ℝ) ≤ 10 * (9 / 10 : ℝ) ^ (m + i) := by positivity
  linarith

/-- The numerical estimate for the sum over one grid. -/
lemma grid_sum_le {C : ℝ} (hC : 0 ≤ C) (k : ℕ) :
    ((2 ^ (k + 1) + 1 : ℕ) : ℝ) * (C * (T / 2 ^ (k + 1)) ^ 2 / ((9 / 10 : ℝ) ^ k) ^ 4) ≤
      C * T ^ 2 * (4 / 5) ^ k := by
  have ha : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hb : (0 : ℝ) < ((9 / 10 : ℝ) ^ k) ^ 4 := by positivity
  have hc : (1 : ℝ) ≤ (4 / 5 : ℝ) ^ k * 2 ^ k * ((9 / 10 : ℝ) ^ k) ^ 4 := by
    rw [← pow_mul, mul_comm k 4, pow_mul, ← mul_pow, ← mul_pow]
    exact one_le_pow₀ (by norm_num)
  have hd : ((2 ^ (k + 1) + 1 : ℕ) : ℝ) ≤ 4 * 2 ^ k := by
    push_cast
    rw [pow_succ]
    linarith
  have h0 : 0 ≤ C * (T / 2 ^ (k + 1)) ^ 2 / ((9 / 10 : ℝ) ^ k) ^ 4 := by positivity
  refine (mul_le_mul_of_nonneg_right hd h0).trans ?_
  have e : 4 * (2 : ℝ) ^ k * (C * (T / 2 ^ (k + 1)) ^ 2 / ((9 / 10 : ℝ) ^ k) ^ 4) =
      C * T ^ 2 / (2 ^ k * ((9 / 10 : ℝ) ^ k) ^ 4) := by
    rw [pow_succ]
    field_simp
    ring
  rw [e, div_le_iff₀ (by positivity)]
  calc C * T ^ 2 = C * T ^ 2 * 1 := (mul_one _).symm
    _ ≤ C * T ^ 2 * ((4 / 5 : ℝ) ^ k * 2 ^ k * ((9 / 10 : ℝ) ^ k) ^ 4) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ = C * T ^ 2 * (4 / 5) ^ k * (2 ^ k * ((9 / 10 : ℝ) ^ k) ^ 4) := by ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → C(Icc (0 : ℝ) T, E)}

/-- The probability of a large increment. -/
lemma measure_increment_le (hY : ∀ t, AEStronglyMeasurable (fun ω => Y ω t) P) {C : ℝ}
    (hinc : ∀ s t : Icc (0 : ℝ) T,
      ∫⁻ ω, ‖Y ω t - Y ω s‖ₑ ^ 4 ∂P ≤ ENNReal.ofReal (C * ((t : ℝ) - s) ^ 2))
    (hC : 0 ≤ C) {s t : Icc (0 : ℝ) T} {d η : ℝ} (hd : |(t : ℝ) - s| ≤ d) (hη : 0 < η) :
    P {ω | η < ‖Y ω t - Y ω s‖} ≤ ENNReal.ofReal (C * d ^ 2 / η ^ 4) := by
  have hη4 : 0 < η ^ 4 := by positivity
  have hsq : ((t : ℝ) - s) ^ 2 ≤ d ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hd 2
  have h1 : ∫⁻ ω, ‖Y ω t - Y ω s‖ₑ ^ 4 ∂P ≤ ENNReal.ofReal (C * d ^ 2 / η ^ 4 * η ^ 4) := by
    rw [div_mul_cancel₀ _ hη4.ne']
    exact (hinc s t).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsq hC))
  refine le_trans (measure_mono fun ω hω => ?_)
    (measure_le_of_lintegral_le (((hY t).sub (hY s)).enorm.pow_const 4) hη4 h1)
  change ENNReal.ofReal (η ^ 4) ≤ ‖Y ω t - Y ω s‖ₑ ^ 4
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hη.le (le_of_lt hω) 4)

/-- The probability that a path is not tame. -/
lemma measure_not_isTamePath_le (hY : ∀ t, AEStronglyMeasurable (fun ω => Y ω t) P) {C : ℝ}
    (hinc : ∀ s t : Icc (0 : ℝ) T,
      ∫⁻ ω, ‖Y ω t - Y ω s‖ₑ ^ 4 ∂P ≤ ENNReal.ofReal (C * ((t : ℝ) - s) ^ 2))
    (hC : 0 ≤ C) (hT : 0 ≤ T) (m : ℕ) :
    P {ω | ¬ IsTamePath hT m (Y ω)} ≤ ∑' i : ℕ, ENNReal.ofReal (C * T ^ 2 * (4 / 5) ^ (i + m)) := by
  set B : ℕ → ℕ → Set Ω := fun k j =>
    {ω | (9 / 10 : ℝ) ^ k < ‖Y ω (gridPt hT (k + 1) j) - Y ω (gridPt hT k (j / 2))‖} with hB
  have hsub : {ω | ¬ IsTamePath hT m (Y ω)} ⊆
      ⋃ i : ℕ, ⋃ j ∈ Finset.range (2 ^ (i + m + 1) + 1), B (i + m) j := by
    intro ω hω
    simp only [mem_ofPred_eq, IsTamePath, not_forall, not_le] at hω
    obtain ⟨k, hk, j, hj, hlt⟩ := hω
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact mem_iUnion.2 ⟨i, mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le hj))) hlt⟩
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun i => ?_))
  refine (measure_biUnion_finset_le _ _).trans ?_
  refine (Finset.sum_le_sum fun j _ => measure_increment_le hY hinc hC
    (abs_gridPt_succ_sub_le hT (i + m) j) (by positivity)).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (grid_sum_le hC (i + m))

/-- The bound for paths that are not tame tends to zero. -/
lemma tendsto_tame_bound (D : ℝ) :
    Tendsto (fun m : ℕ => ∑' i : ℕ, ENNReal.ofReal (D * (4 / 5) ^ (i + m))) atTop (𝓝 0) := by
  refine ENNReal.tendsto_sum_nat_add (fun i => ENNReal.ofReal (D * (4 / 5) ^ i)) ?_
  have hs : Summable fun i : ℕ => D * (4 / 5 : ℝ) ^ i :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left D
  exact hs.tsum_ofReal_ne_top

/-! ### Covers of the path space -/

/-- Tame paths with values near finite sets on the grid lie in finitely many balls. -/
lemma exists_cover_tame (hT : 0 ≤ T) {m : ℕ} {δ : ℝ} (hδ : 10 * (9 / 10 : ℝ) ^ m ≤ δ) (F : ℕ → Set E)
    (hF : ∀ j, (F j).Finite) :
    ∃ G : Set C(Icc (0 : ℝ) T, E), G.Finite ∧ ∀ y, IsTamePath hT m y →
      (∀ j ≤ 2 ^ m, y (gridPt hT m j) ∈ nbhd (F j) δ) → y ∈ nbhd G (4 * δ) := by
  classical
  have hδ0 : 0 ≤ δ := le_trans (by positivity) hδ
  set good : (Fin (2 ^ m + 1) → E) → C(Icc (0 : ℝ) T, E) → Prop := fun f y =>
    IsTamePath hT m y ∧ ∀ j : Fin (2 ^ m + 1), dist (y (gridPt hT m j)) (f j) ≤ δ
  set center : (Fin (2 ^ m + 1) → E) → C(Icc (0 : ℝ) T, E) := fun f =>
    if h : ∃ y, good f y then h.choose else 0 with hcenter
  have hfin : {f : Fin (2 ^ m + 1) → E | ∀ j : Fin (2 ^ m + 1), f j ∈ F j}.Finite := Set.Finite.pi' fun j => hF j
  refine ⟨center '' {f | ∀ j : Fin (2 ^ m + 1), f j ∈ F j}, hfin.image _, fun y hy hval => ?_⟩
  choose f hf hdist using fun j : Fin (2 ^ m + 1) =>
    mem_nbhd.1 (hval j (Nat.lt_succ_iff.1 j.2))
  have hex : ∃ y, good f y := ⟨y, hy, hdist⟩
  have hc : good f (center f) := by
    simp only [hcenter, dite_eq_left hex]
    exact hex.choose_spec
  refine mem_nbhd.2 ⟨center f, mem_image_of_mem _ hf, ?_⟩
  refine (ContinuousMap.dist_le (by positivity)).2 fun s => ?_
  have h1 := (hy.norm_sub_le s).trans hδ
  have h2 := (hc.1.norm_sub_le s).trans hδ
  have h3 := hdist ⟨gridIdx m s, Nat.lt_succ_of_le (gridIdx_le m s)⟩
  have h4 := hc.2 ⟨gridIdx m s, Nat.lt_succ_of_le (gridIdx_le m s)⟩
  rw [← dist_eq_norm] at h1 h2
  rw [dist_comm] at h2 h4
  have t1 := dist_triangle (y s) (y (gridPt hT m (gridIdx m s))) (center f s)
  have t2 := dist_triangle (y (gridPt hT m (gridIdx m s)))
    (f ⟨gridIdx m s, Nat.lt_succ_of_le (gridIdx_le m s)⟩) (center f s)
  have t3 := dist_triangle (f ⟨gridIdx m s, Nat.lt_succ_of_le (gridIdx_le m s)⟩)
    (center f (gridPt hT m (gridIdx m s))) (center f s)
  simp only at h3 h4
  linarith

end Paths

/-- Finitely many small balls of the path space carry almost all the mass, if this holds at each time and the
increments have bounded fourth moments. -/
theorem exists_cover_paths {T : ℝ} {E : Type*} [NormedAddCommGroup E] {ι : Type*} {l : Filter ι} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)} {Y : ∀ i, Ω i → C(Icc (0 : ℝ) T, E)}
    (hY : ∀ i t, AEStronglyMeasurable (fun ω => Y i ω t) (P i))
    (hinc : ∃ C : ℝ, ∀ᶠ i in l, ∀ s t : Icc (0 : ℝ) T,
      ∫⁻ ω, ‖Y i ω t - Y i ω s‖ₑ ^ 4 ∂(P i) ≤ ENNReal.ofReal (C * ((t : ℝ) - s) ^ 2))
    (hpt : ∀ t, ∀ ε : ℝ≥0∞, 0 < ε → ∀ δ : ℝ, 0 < δ →
      ∃ F : Set E, F.Finite ∧ ∀ᶠ i in l, P i {ω | Y i ω t ∉ nbhd F δ} ≤ ε)
    {ε : ℝ≥0∞} (hε : 0 < ε) {δ : ℝ} (hδ : 0 < δ) :
    ∃ G : Set C(Icc (0 : ℝ) T, E), G.Finite ∧ ∀ᶠ i in l, P i {ω | Y i ω ∉ nbhd G δ} ≤ ε := by
  rcases lt_or_ge T 0 with hT | hT
  · refine ⟨{0}, finite_singleton _, Eventually.of_forall fun i => ?_⟩
    have : {ω | Y i ω ∉ nbhd {(0 : C(Icc (0 : ℝ) T, E))} δ} = ∅ := by
      refine eq_empty_of_forall_notMem fun ω hω => hω (mem_nbhd.2 ⟨0, rfl, ?_⟩)
      refine (ContinuousMap.dist_le hδ.le).2 fun s => ?_
      exact absurd (s.2.1.trans s.2.2) (not_le.2 hT)
    simp [this]
  obtain ⟨C, hC⟩ := hinc
  have hC' : ∀ᶠ i in l, ∀ s t : Icc (0 : ℝ) T,
      ∫⁻ ω, ‖Y i ω t - Y i ω s‖ₑ ^ 4 ∂(P i) ≤ ENNReal.ofReal (max C 0 * ((t : ℝ) - s) ^ 2) := by
    filter_upwards [hC] with i hi s t
    exact (hi s t).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)))
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  have hm1 := (tendsto_tame_bound (max C 0 * T ^ 2)).eventually
    (ge_mem_nhds hε2)
  have hm2 : ∀ᶠ m : ℕ in atTop, 10 * (9 / 10 : ℝ) ^ m ≤ δ / 4 := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (9 / 10 : ℝ) < 1)).const_mul 10
    rw [mul_zero] at h
    exact h.eventually (ge_mem_nhds (by positivity))
  obtain ⟨m, hm1, hm2⟩ := (hm1.and hm2).exists
  set N : ℕ := 2 ^ m + 1 with hN
  have hεN : 0 < ε / 2 / N := ENNReal.div_pos hε2.ne' (ENNReal.natCast_ne_top N)
  choose F hF hFle using fun j : ℕ => hpt (gridPt hT m j) (ε / 2 / N) hεN (δ / 4) (by positivity)
  obtain ⟨G, hG, hcov⟩ := exists_cover_tame hT hm2 F hF
  refine ⟨G, hG, ?_⟩
  have hall : ∀ᶠ i in l, ∀ j ∈ Finset.range N, P i {ω | Y i ω (gridPt hT m j) ∉ nbhd (F j) (δ / 4)} ≤ ε / 2 / N :=
    (Finset.eventually_all _).2 fun j _ => hFle j
  filter_upwards [hC', hall] with i hi hgrid
  have hsub : {ω | Y i ω ∉ nbhd G δ} ⊆ {ω | ¬ IsTamePath hT m (Y i ω)} ∪
      ⋃ j ∈ Finset.range N, {ω | Y i ω (gridPt hT m j) ∉ nbhd (F j) (δ / 4)} := by
    intro ω hω
    by_contra hcon
    simp only [mem_union, mem_ofPred_eq, mem_iUnion, not_or, not_not, exists_prop, not_exists, not_and,
      Finset.mem_range] at hcon
    refine hω ?_
    have := hcov (Y i ω) hcon.1 fun j hj => hcon.2 j (Nat.lt_succ_of_le hj)
    rwa [mul_div_cancel₀ δ (by norm_num : (4 : ℝ) ≠ 0)] at this
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [← ENNReal.add_halves ε]
  refine add_le_add ((measure_not_isTamePath_le (hY i) hi (le_max_right _ _) hT m).trans hm1) ?_
  refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hgrid).trans ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact ENNReal.mul_div_le

/-- Finitely many small balls carry almost all the mass of `V`, if `V` is close to `U`, and `U` has bounded second
moments and is close to finite-dimensional subspaces. -/
theorem exists_cover_of_tail {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} {l : Filter ι}
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)} {U V : ∀ i, Ω i → E}
    (hU : ∀ i, AEStronglyMeasurable (U i) (P i))
    (hclose : ∀ δ : ℝ, 0 < δ → Tendsto (fun i => P i {ω | δ ≤ ‖U i ω - V i ω‖}) l (𝓝 0))
    (hsec : ∃ C : ℝ, ∀ᶠ i in l, ∫⁻ ω, ‖U i ω‖ₑ ^ 2 ∂(P i) ≤ ENNReal.ofReal C)
    (htail : ∀ δ : ℝ, 0 < δ → ∃ S : Submodule ℝ E, FiniteDimensional ℝ S ∧
      ∀ᶠ i in l, ∫⁻ ω, ENNReal.ofReal (Metric.infDist (U i ω) S ^ 2) ∂(P i) ≤ ENNReal.ofReal δ)
    {ε : ℝ≥0∞} (hε : 0 < ε) {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : Set E, F.Finite ∧ ∀ᶠ i in l, P i {ω | V i ω ∉ nbhd F δ} ≤ ε := by
  obtain ⟨e, he, hle⟩ := exists_third hε
  obtain ⟨C, hC⟩ := hsec
  set d : ℝ := δ / 3 with hd
  have hd0 : 0 < d := by positivity
  obtain ⟨S, hS, htl⟩ := htail (e * d ^ 2) (by positivity)
  set R : ℝ := Real.sqrt (max C 0 / e) + 1 with hR
  have hR0 : 0 < R := by positivity
  have hRC : C ≤ e * R ^ 2 := by
    have h1 : max C 0 / e ≤ R ^ 2 := by
      have h2 := Real.sq_sqrt (show 0 ≤ max C 0 / e by positivity)
      nlinarith [Real.sqrt_nonneg (max C 0 / e)]
    calc C ≤ max C 0 := le_max_left _ _
      _ = e * (max C 0 / e) := by field_simp
      _ ≤ e * R ^ 2 := mul_le_mul_of_nonneg_left h1 he.le
  have hK : IsCompact ((↑) '' (Metric.closedBall (0 : S) (R + d)) : Set E) :=
    (isCompact_closedBall (0 : S) (R + d)).image continuous_subtype_val
  obtain ⟨F, -, hF, hcov⟩ := hK.finite_cover_balls hd0
  refine ⟨F, hF, ?_⟩
  filter_upwards [hC, htl, (hclose d hd0).eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 he))]
    with i h1 h2 h3
  have m1 : P i {ω | ENNReal.ofReal (R ^ 2) ≤ ‖U i ω‖ₑ ^ 2} ≤ ENNReal.ofReal e :=
    measure_le_of_lintegral_le ((hU i).enorm.pow_const 2) (by positivity)
      (h1.trans (ENNReal.ofReal_le_ofReal hRC))
  have m2 : P i {ω | ENNReal.ofReal (d ^ 2) ≤ ENNReal.ofReal (Metric.infDist (U i ω) S ^ 2)} ≤
      ENNReal.ofReal e := by
    refine measure_le_of_lintegral_le ?_ (by positivity) h2
    have hc : Continuous fun x : E => Metric.infDist x (S : Set E) ^ 2 :=
      (Metric.continuous_infDist_pt _).pow 2
    exact (hc.comp_aestronglyMeasurable (hU i)).aemeasurable.ennreal_ofReal
  have hsub : {ω | V i ω ∉ nbhd F δ} ⊆ {ω | ENNReal.ofReal (R ^ 2) ≤ ‖U i ω‖ₑ ^ 2} ∪
      {ω | ENNReal.ofReal (d ^ 2) ≤ ENNReal.ofReal (Metric.infDist (U i ω) S ^ 2)} ∪
      {ω | d ≤ ‖U i ω - V i ω‖} := by
    intro ω hω
    by_contra hcon
    simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hcon
    obtain ⟨⟨c1, c2⟩, c3⟩ := hcon
    have c1' : ‖U i ω‖ < R := by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_lt_ofReal_iff (by positivity)] at c1
      exact lt_of_pow_lt_pow_left₀ 2 hR0.le c1
    have c2' : Metric.infDist (U i ω) (S : Set E) < d := by
      rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)] at c2
      exact lt_of_pow_lt_pow_left₀ 2 hd0.le c2
    obtain ⟨x, hxS, hx⟩ := (Metric.infDist_lt_iff ⟨0, S.zero_mem⟩).1 c2'
    have hxR : ‖x‖ ≤ R + d := by
      have := norm_le_norm_add_norm_sub' x (U i ω)
      rw [dist_eq_norm] at hx
      rw [norm_sub_rev] at this
      linarith
    have hxK : x ∈ ((↑) '' (Metric.closedBall (0 : S) (R + d)) : Set E) :=
      ⟨⟨x, hxS⟩, by simpa using hxR, rfl⟩
    obtain ⟨y, hyF, hy⟩ := mem_iUnion₂.1 (hcov hxK)
    refine hω (mem_nbhd.2 ⟨y, hyF, ?_⟩)
    have t1 := dist_triangle4 (V i ω) (U i ω) x y
    rw [dist_comm (V i ω) (U i ω), dist_eq_norm (U i ω) (V i ω)] at t1
    have hy' : dist x y < d := hy
    linarith
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans (le_trans ?_ hle))
  exact add_le_add ((measure_union_le _ _).trans (add_le_add m1 m2)) h3

end HardSphereFluctuations.Proofs.Kinetic.PathLimitAux
