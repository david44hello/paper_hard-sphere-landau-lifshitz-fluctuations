-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Paths in `ℓ²` from square summable coordinate paths

If `∑ ‖y_i‖²` converges for the supremum norms of continuous functions `y_i`, then `t ↦ (y_i(t))_i` is a continuous
path in `ℓ²`, with a supremum norm of at most `(∑ ‖y_i‖²)^{1/2}`. It depends measurably on the coordinates.
-/

namespace HardSphereFluctuations.Proofs.Fluctuation.PathsAux

open scoped BigOperators ENNReal
open MeasureTheory Set Filter Topology

variable {ι α : Type*} [TopologicalSpace α] [CompactSpace α]

/-- The real Hilbert space of square summable families. -/
abbrev SeqSpace (ι : Type*) := lp (fun _ : ι => ℝ) 2

lemma seqSpace_norm_sq (y : SeqSpace ι) : ‖y‖ ^ 2 = ∑' i, y i ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) y
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs, sq_abs] at h
  exact h

lemma summable_eval {y : ι → C(α, ℝ)} (h : Summable fun i => ‖y i‖ ^ 2) (t : α) :
    Summable fun i => y i t ^ 2 := by
  refine Summable.of_nonneg_of_le (fun i => sq_nonneg _) (fun i => ?_) h
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ((y i).norm_coe_le_norm t) 2

lemma memℓp_eval {y : ι → C(α, ℝ)} (h : Summable fun i => ‖y i‖ ^ 2) (t : α) : Memℓp (fun i => y i t) 2 := by
  refine memℓp_gen ?_
  simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs, sq_abs] using summable_eval h t

/-- The value of the path at the time `t`. -/
noncomputable def seqVal (y : ι → C(α, ℝ)) (h : Summable fun i => ‖y i‖ ^ 2) (t : α) : SeqSpace ι :=
  ⟨fun i => y i t, memℓp_eval h t⟩

lemma continuous_seqVal (y : ι → C(α, ℝ)) (h : Summable fun i => ‖y i‖ ^ 2) : Continuous (seqVal y h) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have h1 : Tendsto (fun s => ∑' i, (y i s - y i t) ^ 2) (𝓝 t) (𝓝 (∑' _ : ι, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence (h.mul_left 4) (fun i => ?_) (Eventually.of_forall fun s i => ?_)
    · have h2 : Continuous fun s => (y i s - y i t) ^ 2 := by fun_prop
      simpa using h2.tendsto t
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      have h2 : |y i s - y i t| ≤ 2 * ‖y i‖ := by
        have h3 := (y i).norm_coe_le_norm s
        have h4 := (y i).norm_coe_le_norm t
        rw [Real.norm_eq_abs] at h3 h4
        linarith [abs_sub (y i s) (y i t)]
      exact (pow_le_pow_left₀ (abs_nonneg _) h2 2).trans_eq (by ring)
  rw [tsum_zero] at h1
  have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
  rw [Real.sqrt_zero] at h2
  refine h2.congr fun s => ?_
  have h3 := seqSpace_norm_sq (seqVal y h s - seqVal y h t)
  change Real.sqrt (∑' i, (y i s - y i t) ^ 2) = _
  rw [← Real.sqrt_sq (norm_nonneg (seqVal y h s - seqVal y h t)), h3]
  rfl

open Classical in
/-- The path `t ↦ (y_i(t))_i`, and zero if the supremum norms are not square summable. -/
noncomputable def seqPath (y : ι → C(α, ℝ)) : C(α, SeqSpace ι) :=
  if h : Summable fun i => ‖y i‖ ^ 2 then ⟨seqVal y h, continuous_seqVal y h⟩ else 0

lemma seqPath_apply {y : ι → C(α, ℝ)} (h : Summable fun i => ‖y i‖ ^ 2) (t : α) (i : ι) :
    seqPath y t i = y i t := by
  unfold seqPath
  rw [dite_eq_left h]
  rfl

lemma seqPath_norm_sq_le {y : ι → C(α, ℝ)} (h : Summable fun i => ‖y i‖ ^ 2) :
    ‖seqPath y‖ ^ 2 ≤ ∑' i, ‖y i‖ ^ 2 := by
  have h0 : 0 ≤ ∑' i, ‖y i‖ ^ 2 := tsum_nonneg fun i => sq_nonneg _
  refine Real.le_sqrt (norm_nonneg _) h0 |>.mp ((ContinuousMap.norm_le _ (Real.sqrt_nonneg _)).mpr fun t => ?_)
  refine Real.le_sqrt (norm_nonneg _) h0 |>.mpr ?_
  rw [seqSpace_norm_sq]
  simp only [seqPath_apply h]
  refine (summable_eval h t).tsum_le_tsum (fun i => ?_) h
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ((y i).norm_coe_le_norm t) 2

lemma summable_sub {y z : ι → C(α, ℝ)} (hy : Summable fun i => ‖y i‖ ^ 2) (hz : Summable fun i => ‖z i‖ ^ 2) :
    Summable fun i => ‖y i - z i‖ ^ 2 := by
  refine Summable.of_nonneg_of_le (fun i => sq_nonneg _) (fun i => ?_) ((hy.add hz).mul_left 2)
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (y i) (z i)) 2
  nlinarith [sq_nonneg (‖y i‖ - ‖z i‖)]

lemma seqPath_sub {y z : ι → C(α, ℝ)} (hy : Summable fun i => ‖y i‖ ^ 2) (hz : Summable fun i => ‖z i‖ ^ 2) :
    seqPath y - seqPath z = seqPath fun i => y i - z i := by
  ext t i
  rw [ContinuousMap.sub_apply, lp.coeFn_sub, Pi.sub_apply, seqPath_apply hy, seqPath_apply hz,
    seqPath_apply (summable_sub hy hz), ContinuousMap.sub_apply]

/-- The square of the supremum norm of the path in `[0, ∞]`, without any condition. -/
lemma seqPath_enorm_sq_le (y : ι → C(α, ℝ)) : ‖seqPath y‖ₑ ^ 2 ≤ ∑' i, ‖y i‖ₑ ^ 2 := by
  by_cases h : Summable fun i => ‖y i‖ ^ 2
  · have h1 : ∀ i, ‖y i‖ₑ ^ 2 = ENNReal.ofReal (‖y i‖ ^ 2) := fun i => by
      rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
    simp only [h1]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg _) h, ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (seqPath_norm_sq_le h)
  · unfold seqPath
    rw [dite_eq_right h]
    simp

lemma summable_of_tsum_enorm {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] {y : ∀ i, E i}
    (h : ∑' i, ‖y i‖ₑ ^ 2 ≠ ∞) : Summable fun i => ‖y i‖ ^ 2 := by
  refine (ENNReal.summable_toReal h).congr fun i => ?_
  rw [ENNReal.toReal_pow, toReal_enorm]

/-! ### Measurability -/

/-- A finite partial sum of the path. -/
noncomputable def partialPath [DecidableEq ι] (s : Finset ι) (y : ι → C(α, ℝ)) : C(α, SeqSpace ι) :=
  ∑ i ∈ s, (lp.singleContinuousLinearMap ℝ (fun _ : ι => ℝ) 2 i).compLeftContinuous ℝ α (y i)

omit [CompactSpace α] in
lemma continuous_partialPath [DecidableEq ι] (s : Finset ι) :
    Continuous (partialPath s : (ι → C(α, ℝ)) → C(α, SeqSpace ι)) :=
  continuous_finsetSum s fun i _ => (ContinuousLinearMap.continuous _).comp (continuous_apply i)

omit [CompactSpace α] in
lemma partialPath_apply [DecidableEq ι] (s : Finset ι) (y : ι → C(α, ℝ)) (t : α) (j : ι) :
    partialPath s y t j = if j ∈ s then y j t else 0 := by
  unfold partialPath
  rw [ContinuousMap.sum_apply, lp.coeFn_sum, Finset.sum_apply]
  simp only [ContinuousLinearMap.compLeftContinuous_apply]
  have h : ∀ i ∈ s, (lp.singleContinuousLinearMap ℝ (fun _ : ι => ℝ) 2 i (y i t) : SeqSpace ι) j =
      if j = i then y j t else 0 := fun i _ => by
    rw [lp.singleContinuousLinearMap_apply]
    by_cases hij : j = i
    · subst hij
      rw [lp.single_apply_self, ite_eq_left rfl]
    · rw [lp.single_apply_ne _ _ _ hij, ite_eq_right hij]
  exact (Finset.sum_congr rfl h).trans (Finset.sum_ite_eq s j _)

lemma tendsto_partialPath [DecidableEq ι] {y : ι → C(α, ℝ)} (h : Summable fun i => ‖y i‖ ^ 2) :
    Tendsto (fun s => partialPath s y) atTop (𝓝 (seqPath y)) := by
  have h1 : ∀ s : Finset ι, Summable fun i => ‖if i ∈ s then (0 : C(α, ℝ)) else y i‖ ^ 2 := fun s => by
    refine Summable.of_nonneg_of_le (fun i => sq_nonneg _) (fun i => ?_) h
    split_ifs
    · simp
    · exact le_rfl
  have h2 : ∀ s : Finset ι, partialPath s y - seqPath y = -seqPath fun i => if i ∈ s then 0 else y i := fun s => by
    ext t i
    rw [ContinuousMap.sub_apply, lp.coeFn_sub, Pi.sub_apply, partialPath_apply, seqPath_apply h,
      ContinuousMap.neg_apply, lp.coeFn_neg, Pi.neg_apply, seqPath_apply (h1 s)]
    split_ifs <;> simp
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have h3 : Tendsto (fun s : Finset ι => ∑' i, ‖if i ∈ s then (0 : C(α, ℝ)) else y i‖ ^ 2) atTop
      (𝓝 (∑' _ : ι, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence h (fun i => ?_) (Eventually.of_forall fun s i => ?_)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop {i}] with s hs
      rw [ite_eq_left (hs (Finset.mem_singleton_self i))]
      simp
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      split_ifs
      · simp
      · exact le_rfl
  rw [tsum_zero] at h3
  have h4 := (Real.continuous_sqrt.tendsto 0).comp h3
  rw [Real.sqrt_zero] at h4
  refine squeeze_zero (fun s => norm_nonneg _) (fun s => ?_) h4
  rw [h2, norm_neg]
  exact Real.le_sqrt (norm_nonneg _) (tsum_nonneg fun i => sq_nonneg _) |>.mpr (seqPath_norm_sq_le (h1 s))

variable [SecondCountableTopology α] [T2Space α]

/-- The path depends measurably on its coordinates. -/
theorem aemeasurable_seqPath [Countable ι] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : ι → Ω → C(α, ℝ)} (hY : ∀ i, AEMeasurable (Y i) μ) (hs : ∀ᵐ ω ∂μ, Summable fun i => ‖Y i ω‖ ^ 2) :
    AEMeasurable (fun ω => seqPath fun i => Y i ω) μ := by
  classical
  refine aemeasurable_of_tendsto_metrizable_ae (atTop : Filter (Finset ι))
    (f := fun s ω => partialPath s fun i => Y i ω) (fun s => ?_) ?_
  · exact (continuous_partialPath s).measurable.comp_aemeasurable (aemeasurable_pi_iff.mpr hY)
  · filter_upwards [hs] with ω hω
    exact tendsto_partialPath hω

end HardSphereFluctuations.Proofs.Fluctuation.PathsAux
