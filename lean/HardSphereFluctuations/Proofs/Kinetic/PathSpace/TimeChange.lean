-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.PathSpace
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.Monotone.Union

@[expose] public section

/-!
# Time changes and step functions on a grid

A càdlàg path is the limit in the `J₁` topology of its step functions on the grids `k T / N`
(Billingsley, Convergence of Probability Measures, Section 12). The time change moves each of the finitely many
times of large jumps to the next grid time.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.PathSpaceAux

open scoped Topology
open Set Filter

variable {T : ℝ} {E : Type*}

/-! ### Oscillation of a càdlàg path -/

/-- Near each time `a` a càdlàg path is nearly constant on the left of `a` and on the right of `a`. -/
lemma exists_nhds_dist_le [PseudoMetricSpace E] {x : Icc (0 : ℝ) T → E} (hx : IsCadlag x) {ε : ℝ}
    (hε : 0 < ε) (a : Icc (0 : ℝ) T) :
    ∃ U : Set (Icc (0 : ℝ) T), IsOpen U ∧ a ∈ U ∧
      ∀ s ∈ U, ∀ t ∈ U, (a ≤ s ↔ a ≤ t) → dist (x s) (x t) ≤ ε := by
  obtain ⟨l, hl⟩ := hx.tendsto_nhdsLT a
  have hr : Tendsto x (𝓝[≥] a) (𝓝 (x a)) := continuousWithinAt_Ioi_iff_Ici.1 (hx.isRightContinuous a)
  obtain ⟨V, hVo, haV, hV⟩ := mem_nhdsWithin.1 (hl (Metric.ball_mem_nhds l (half_pos hε)))
  obtain ⟨W, hWo, haW, hW⟩ := mem_nhdsWithin.1 (hr (Metric.ball_mem_nhds (x a) (half_pos hε)))
  refine ⟨V ∩ W, hVo.inter hWo, ⟨haV, haW⟩, fun s hs t ht hst => ?_⟩
  rcases le_or_gt a s with h | h
  · have h1 : dist (x s) (x a) < ε / 2 := hW ⟨hs.2, h⟩
    have h2 : dist (x t) (x a) < ε / 2 := hW ⟨ht.2, hst.1 h⟩
    linarith [dist_triangle_right (x s) (x t) (x a)]
  · have h' : t < a := not_le.1 fun hh => absurd (hst.2 hh) (not_le.2 h)
    have h1 : dist (x s) l < ε / 2 := hV ⟨hs.1, h⟩
    have h2 : dist (x t) l < ε / 2 := hV ⟨ht.1, h'⟩
    linarith [dist_triangle_right (x s) (x t) l]

/-- A càdlàg path varies by at most `ε` over short intervals that contain none of finitely many times. -/
lemma exists_finset_dist_le [PseudoMetricSpace E] {x : Icc (0 : ℝ) T → E} (hx : IsCadlag x) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ F : Finset (Icc (0 : ℝ) T), ∃ δ : ℝ, 0 < δ ∧
      ∀ s t, dist s t < δ → (∀ a ∈ F, a ≤ s ↔ a ≤ t) → dist (x s) (x t) ≤ ε := by
  choose U hUo haU hU using exists_nhds_dist_le hx hε
  obtain ⟨F, -, hF⟩ := (isCompact_univ (X := Icc (0 : ℝ) T)).elim_nhds_subcover U
    fun a _ => (hUo a).mem_nhds (haU a)
  obtain ⟨δ, hδ, h⟩ := lebesgue_number_lemma_of_metric (c := fun a : F => U a) isCompact_univ
    (fun a => hUo a) (by simpa [iUnion_subtype] using hF)
  refine ⟨F, δ, hδ, fun s t hst hs => ?_⟩
  obtain ⟨a, ha⟩ := h t (mem_univ t)
  exact hU a s (ha hst) t (ha (Metric.mem_ball_self hδ)) (hs a a.2)

/-! ### Time changes with prescribed values -/

/-- The ramp from `0` on `(-∞, a]` to `1` on `[b, ∞)`. -/
noncomputable def ramp (a b t : ℝ) : ℝ := max 0 (min 1 ((t - a) / (b - a)))

lemma continuous_ramp (a b : ℝ) : Continuous (ramp a b) := by
  unfold ramp; fun_prop

lemma ramp_of_le {a b t : ℝ} (hab : a < b) (ht : t ≤ a) : ramp a b t = 0 := by
  have h : (t - a) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  exact max_eq_left ((min_le_right _ _).trans h)

lemma ramp_of_ge {a b t : ℝ} (hab : a < b) (ht : b ≤ t) : ramp a b t = 1 := by
  have h : 1 ≤ (t - a) / (b - a) := (one_le_div (by linarith)).2 (by linarith)
  rw [ramp, min_eq_left h, max_eq_right zero_le_one]

lemma ramp_of_mem {a b t : ℝ} (hab : a < b) (ht : t ∈ Icc a b) : ramp a b t = (t - a) / (b - a) := by
  have h : (t - a) / (b - a) ≤ 1 := (div_le_one (by linarith)).2 (by linarith [ht.2])
  rw [ramp, min_eq_right h, max_eq_right (div_nonneg (by linarith [ht.1]) (by linarith))]

/-- One more node for a time change that is a translation on the right of the last node `a`. -/
lemma extend_node {g : ℝ → ℝ} {η a b p q : ℝ} (hab : a < b) (hpq : a + p < b + q) (hp : |p| ≤ η)
    (hq : |q| ≤ η) (hcont : Continuous g) (hmono : StrictMono g) (hclose : ∀ t, |g t - t| ≤ η)
    (hright : ∀ t, a ≤ t → g t = t + p) :
    ∃ h : ℝ → ℝ, Continuous h ∧ StrictMono h ∧ (∀ t, |h t - t| ≤ η) ∧ (∀ t, t ≤ a → h t = g t) ∧
      ∀ t, b ≤ t → h t = t + q := by
  have hba : 0 < b - a := by linarith
  have hl : ∀ t, t ≤ a → g t + (q - p) * ramp a b t = g t := fun t ht => by simp [ramp_of_le hab ht]
  have hr : ∀ t, b ≤ t → g t + (q - p) * ramp a b t = t + q := fun t ht => by
    rw [ramp_of_ge hab ht, hright t (hab.le.trans ht)]; ring
  have hm : ∀ t ∈ Icc a b, g t + (q - p) * ramp a b t = t + p + (q - p) * ((t - a) / (b - a)) :=
    fun t ht => by rw [ramp_of_mem hab ht, hright t ht.1]
  refine ⟨fun t => g t + (q - p) * ramp a b t, hcont.add (continuous_const.mul (continuous_ramp a b)),
    StrictMonoOn.Iic_union_Ici (a := a) ?_ ?_, fun t => ?_, hl, hr⟩
  · intro s hs t ht hst
    simp only [hl s hs, hl t ht]
    exact hmono hst
  · rw [← Icc_union_Ici_eq_Ici hab.le]
    refine StrictMonoOn.union (c := b) ?_ ?_ (isGreatest_Icc hab.le) isLeast_Ici
    · intro s hs t ht hst
      simp only [hm s hs, hm t ht]
      have key : (t + p + (q - p) * ((t - a) / (b - a))) - (s + p + (q - p) * ((s - a) / (b - a)))
          = (t - s) * ((b + q - (a + p)) / (b - a)) := by field_simp; ring
      have : 0 < (t - s) * ((b + q - (a + p)) / (b - a)) :=
        mul_pos (by linarith) (div_pos (by linarith) hba)
      linarith
    · intro s hs t ht hst
      simp only [hr s hs, hr t ht]
      linarith
  · rcases le_total t a with h | h
    · simpa only [hl t h] using hclose t
    rcases le_total b t with h' | h'
    · simpa only [hr t h', add_sub_cancel_left] using hq
    simp only [hm t ⟨h, h'⟩]
    set r := (t - a) / (b - a)
    have h0 : 0 ≤ r := div_nonneg (by linarith) hba.le
    have h1 : r ≤ 1 := (div_le_one hba).2 (by linarith)
    have hp' := abs_le.1 hp
    have hq' := abs_le.1 hq
    rw [abs_le]
    constructor <;> nlinarith

/-- A strictly increasing function on finitely many times that moves each time by at most `η` extends to an
increasing bijection of the line that moves each time by at most `η`. -/
lemma exists_extension {η : ℝ} (hη : 0 ≤ η) {c : ℝ → ℝ} (F : Finset ℝ) (hc : StrictMonoOn c F)
    (hclose : ∀ a ∈ F, |c a - a| ≤ η) :
    ∃ g : ℝ → ℝ, Continuous g ∧ StrictMono g ∧ (∀ t, |g t - t| ≤ η) ∧ (∀ a ∈ F, g a = c a) ∧
      ∀ a ∈ F, (∀ b ∈ F, b ≤ a) → ∀ t, a ≤ t → g t = t + (c a - a) := by
  induction F using Finset.induction_on_max with
  | empty => exact ⟨id, continuous_id, strictMono_id, by simpa using hη, by simp, by simp⟩
  | insert m F hm ih =>
    have hcm : |c m - m| ≤ η := hclose m (Finset.mem_insert_self m F)
    have hlast : ∀ {h : ℝ → ℝ}, (∀ t, m ≤ t → h t = t + (c m - m)) →
        ∀ a ∈ insert m F, (∀ b ∈ insert m F, b ≤ a) → ∀ t, a ≤ t → h t = t + (c a - a) := by
      intro h hh a ha hmax t hat
      have hma : m ≤ a := hmax m (Finset.mem_insert_self m F)
      rcases Finset.mem_insert.1 ha with rfl | ha
      · exact hh t hat
      · exact absurd (hm a ha) (not_lt.2 hma)
    rcases F.eq_empty_or_nonempty with rfl | hne
    · refine ⟨fun t => t + (c m - m), by fun_prop, fun s t hst => by simpa using hst,
        fun t => by simpa using hcm, by simp, hlast fun t _ => rfl⟩
    obtain ⟨g, hg1, hg2, hg3, hg4, hg5⟩ :=
      ih (hc.mono (by simp)) fun a ha => hclose a (Finset.mem_insert_of_mem ha)
    set a := F.max' hne with ha
    have haF : a ∈ F := F.max'_mem hne
    have ham : a < m := hm a haF
    have hca : c a < c m := hc (by simp [haF]) (by simp) ham
    obtain ⟨h, h1, h2, h3, h4, h5⟩ := extend_node (p := c a - a) (q := c m - m) ham (by linarith)
      (hclose a (Finset.mem_insert_of_mem haF)) hcm hg1 hg2 hg3
      (hg5 a haF fun b hb => F.le_max' b hb)
    refine ⟨h, h1, h2, h3, fun b hb => ?_, hlast h5⟩
    rcases Finset.mem_insert.1 hb with rfl | hb
    · rw [h5 b le_rfl]; ring
    · rw [h4 b (F.le_max' b hb), hg4 b hb]

/-- An increasing continuous function that fixes `0` and `T` is a time change of `[0, T]`. -/
lemma exists_orderIso (hT : 0 ≤ T) {g : ℝ → ℝ} (hg : Continuous g) (hmono : StrictMono g) (h0 : g 0 = 0)
    (h1 : g T = T) : ∃ σ : Icc (0 : ℝ) T ≃o Icc (0 : ℝ) T, ∀ t, (σ t : ℝ) = g t := by
  have hmem : ∀ t : Icc (0 : ℝ) T, g t ∈ Icc (0 : ℝ) T := fun t =>
    ⟨h0.symm.le.trans (hmono.monotone t.2.1), (hmono.monotone t.2.2).trans h1.le⟩
  let f : Icc (0 : ℝ) T → Icc (0 : ℝ) T := fun t => ⟨g t, hmem t⟩
  have hf : StrictMono f := fun s t hst => hmono hst
  have hsurj : Function.Surjective f := by
    intro u
    obtain ⟨t, ht, htu⟩ := intermediate_value_Icc hT hg.continuousOn (by rw [h0, h1]; exact u.2)
    exact ⟨⟨t, ht⟩, Subtype.ext htu⟩
  exact ⟨hf.orderIsoOfSurjective f hsurj, fun t => rfl⟩

/-! ### The grid -/

/-- The last grid time `k T / N` before `u`. -/
noncomputable def gridFloor (T : ℝ) (N : ℕ) (u : ℝ) : ℝ := (⌊N * u / T⌋₊ : ℝ) * T / N

/-- The first grid time `k T / N` after `a`. -/
noncomputable def gridCeil (T : ℝ) (N : ℕ) (a : ℝ) : ℝ := (⌈N * a / T⌉₊ : ℝ) * T / N

lemma le_gridFloor_iff (hT : 0 < T) {N : ℕ} (hN : 0 < N) (a : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    a ≤ gridFloor T N u ↔ gridCeil T N a ≤ u := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [gridFloor, gridCeil, le_div_iff₀ hN', div_le_iff₀ hN', ← div_le_iff₀ hT, ← le_div_iff₀ hT,
    mul_comm a, mul_comm u, ← Nat.ceil_le, Nat.le_floor_iff (by positivity)]

lemma gridFloor_nonneg (hT : 0 < T) (N : ℕ) (u : ℝ) : 0 ≤ gridFloor T N u := by
  unfold gridFloor; positivity

lemma gridFloor_le (hT : 0 < T) {N : ℕ} (hN : 0 < N) {u : ℝ} (hu : 0 ≤ u) : gridFloor T N u ≤ u := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [gridFloor, div_le_iff₀ hN', ← le_div_iff₀ hT, mul_comm u]
  exact Nat.floor_le (by positivity)

lemma lt_gridFloor_add (hT : 0 < T) {N : ℕ} (hN : 0 < N) (u : ℝ) : u < gridFloor T N u + T / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h := Nat.lt_floor_add_one (N * u / T)
  rw [div_lt_iff₀ hT] at h
  rw [gridFloor, ← add_div, lt_div_iff₀ hN']
  linarith

lemma le_gridCeil (hT : 0 < T) {N : ℕ} (hN : 0 < N) (a : ℝ) : a ≤ gridCeil T N a := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [gridCeil, le_div_iff₀ hN', ← div_le_iff₀ hT, mul_comm a]
  exact Nat.le_ceil _

lemma gridCeil_lt_add (hT : 0 < T) {N : ℕ} (hN : 0 < N) {a : ℝ} (ha : 0 ≤ a) :
    gridCeil T N a < a + T / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h := Nat.ceil_lt_add_one (a := N * a / T) (by positivity)
  rw [← sub_lt_iff_lt_add, lt_div_iff₀ hT] at h
  rw [gridCeil, div_lt_iff₀ hN', add_mul, div_mul_cancel₀ _ hN'.ne']
  linarith

lemma gridCeil_zero (T : ℝ) (N : ℕ) : gridCeil T N 0 = 0 := by simp [gridCeil]

lemma gridCeil_self (hT : 0 < T) {N : ℕ} (hN : 0 < N) : gridCeil T N T = T := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [gridCeil, mul_div_cancel_right₀ _ hT.ne', Nat.ceil_natCast, mul_div_cancel_left₀ _ hN'.ne']

/-- On a finite set of times the map to a fine grid is strictly increasing. -/
lemma eventually_strictMonoOn_gridCeil (hT : 0 < T) (F : Finset ℝ) (hF : ∀ a ∈ F, 0 ≤ a) :
    ∀ᶠ N : ℕ in atTop, StrictMonoOn (gridCeil T N) F := by
  have hlim : Tendsto (fun N : ℕ => T / N) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat T
  have h : ∀ᶠ N : ℕ in atTop, ∀ a ∈ F, ∀ b ∈ F, a < b → T / N < b - a := by
    refine (Finset.eventually_all F).2 fun a _ => (Finset.eventually_all F).2 fun b _ => ?_
    by_cases hab : a < b
    · filter_upwards [hlim.eventually_lt_const (sub_pos.2 hab)] with N hN _ using hN
    · exact Eventually.of_forall fun N hh => absurd hh hab
  filter_upwards [h, eventually_gt_atTop 0] with N hN hN0 a ha b hb hab
  have h1 := hN a ha b hb hab
  have h2 := gridCeil_lt_add hT hN0 (hF a ha)
  have h3 := le_gridCeil hT hN0 b
  linarith

/-- The last grid time before `u`, as a point of `[0, T]`. -/
noncomputable def gridTime (hT : 0 < T) {N : ℕ} (hN : 0 < N) (u : Icc (0 : ℝ) T) : Icc (0 : ℝ) T :=
  ⟨gridFloor T N u, gridFloor_nonneg hT N u, (gridFloor_le hT hN u.2.1).trans u.2.2⟩

/-- The step functions of a càdlàg path on fine grids are close to the path in the `J₁` topology. -/
lemma eventually_exists_timeChange [PseudoMetricSpace E] (hT : 0 < T) {x : Icc (0 : ℝ) T → E}
    (hx : IsCadlag x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ hN : 0 < N, ∃ σ : Icc (0 : ℝ) T ≃o Icc (0 : ℝ) T,
      (∀ t, dist (σ t) t ≤ ε) ∧ ∀ t, dist (x t) (x (gridTime hT hN (σ t))) ≤ ε := by
  obtain ⟨F, δ, hδ, hF⟩ := exists_finset_dist_le hx hε
  let G : Finset ℝ := insert 0 (insert T (F.image Subtype.val))
  have hG : ∀ a ∈ G, 0 ≤ a := by
    intro a ha
    simp only [G, Finset.mem_insert, Finset.mem_image] at ha
    rcases ha with rfl | rfl | ⟨b, -, rfl⟩
    exacts [le_rfl, hT.le, b.2.1]
  have hlim : Tendsto (fun N : ℕ => T / N) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat T
  filter_upwards [eventually_strictMonoOn_gridCeil hT G hG, hlim.eventually_lt_const hε,
    hlim.eventually_lt_const (half_pos hδ)] with N hmono h1 h2 hN
  have hclose : ∀ a ∈ G, |gridCeil T N a - a| ≤ T / N := fun a ha => by
    rw [abs_of_nonneg (sub_nonneg.2 (le_gridCeil hT hN a))]
    linarith [gridCeil_lt_add hT hN (hG a ha)]
  obtain ⟨g, hg1, hg2, hg3, hg4, -⟩ := exists_extension (by positivity) G hmono hclose
  obtain ⟨σ, hσ⟩ := exists_orderIso hT.le hg1 hg2
    ((hg4 0 (by simp [G])).trans (gridCeil_zero T N)) ((hg4 T (by simp [G])).trans (gridCeil_self hT hN))
  have hdist : ∀ t, dist (σ t) t ≤ T / N := fun t => by
    rw [Subtype.dist_eq, Real.dist_eq, hσ]; exact hg3 t
  refine ⟨σ, fun t => (hdist t).trans h1.le, fun t => hF _ _ ?_ fun a ha => ?_⟩
  · have h3 : dist (gridTime hT hN (σ t)) (σ t) ≤ T / N := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_le]
      have h4 := gridFloor_le hT hN (σ t).2.1
      have h5 := lt_gridFloor_add hT hN (σ t)
      constructor <;> simp only [gridTime] <;> linarith
    rw [dist_comm]
    linarith [dist_triangle (gridTime hT hN (σ t)) (σ t) t, hdist t]
  · have hga : g a = gridCeil T N a := hg4 a
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ha)))
    rw [← Subtype.coe_le_coe (y := gridTime hT hN (σ t))]
    simp only [gridTime]
    rw [le_gridFloor_iff hT hN _ (σ t).2.1, ← hga, hσ, hg2.le_iff_le, Subtype.coe_le_coe]

end HardSphereFluctuations.Proofs.Kinetic.PathSpaceAux
