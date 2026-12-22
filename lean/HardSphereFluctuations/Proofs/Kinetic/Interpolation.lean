-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Order.Cadlag

@[expose] public section

/-!
# Piecewise linear interpolation on `n` equal cells

For a process `X` on `[0, T]` in a normed space. The two statements are independent of the gas.
-/

namespace HardSphereFluctuations.Proofs.Kinetic

open scoped ENNReal Topology
open MeasureTheory Set Filter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The piecewise linear function with the values of `x` at the points `k T / n`. -/
noncomputable def cellInterp (T : ℝ) (n : ℕ) (x : ℝ → E) (t : ℝ) : E :=
  (1 - (t * n / T - ⌊t * n / T⌋₊)) • x (⌊t * n / T⌋₊ * T / n) +
    (t * n / T - ⌊t * n / T⌋₊) • x ((⌊t * n / T⌋₊ + 1) * T / n)

namespace InterpolationAux

theorem natCast_pos {n : ℕ} (hn : 0 < n) : (0 : ℝ) < n := by exact_mod_cast hn

/-- Every time of `[0, T]` lies in one of the `n` closed cells. -/
theorem exists_cell {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∃ k < n, t ∈ Icc (k * T / n : ℝ) ((k + 1) * T / n) := by
  have hn' := natCast_pos hn
  rcases ht.2.lt_or_eq with hlt | rfl
  · have hr : 0 ≤ t * n / T := div_nonneg (mul_nonneg ht.1 hn'.le) hT.le
    have h1 := Nat.floor_le hr
    have h2 := Nat.lt_floor_add_one (t * n / T)
    rw [le_div_iff₀ hT] at h1
    rw [div_lt_iff₀ hT] at h2
    refine ⟨⌊t * n / T⌋₊, ?_, ?_, ?_⟩
    · rw [Nat.floor_lt hr, div_lt_iff₀ hT]
      nlinarith
    · rw [div_le_iff₀ hn']
      exact h1
    · rw [le_div_iff₀ hn']
      exact h2.le
  · refine ⟨n - 1, Nat.sub_lt hn one_pos, ?_, ?_⟩
    · rw [div_le_iff₀ hn', Nat.cast_pred hn]
      nlinarith
    · rw [le_div_iff₀ hn', Nat.cast_pred hn]
      nlinarith

/-- On a closed cell the interpolation is affine. -/
theorem cellInterp_eq {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 0 < n) (x : ℝ → E) {k : ℕ} {t : ℝ}
    (ht : t ∈ Icc (k * T / n : ℝ) ((k + 1) * T / n)) :
    cellInterp T n x t =
      (1 - (t * n / T - k)) • x (k * T / n) + (t * n / T - k) • x ((k + 1) * T / n) := by
  have hn' := natCast_pos hn
  have h1 : (k : ℝ) ≤ t * n / T := by
    rw [le_div_iff₀ hT]
    exact (div_le_iff₀ hn').1 ht.1
  have h2 : t * n / T ≤ k + 1 := by
    rw [div_le_iff₀ hT]
    exact (le_div_iff₀ hn').1 ht.2
  rcases h2.lt_or_eq with hlt | heq
  · have hfloor : ⌊t * n / T⌋₊ = k :=
      (Nat.floor_eq_iff ((Nat.cast_nonneg k).trans h1)).2 ⟨h1, hlt⟩
    simp only [cellInterp, hfloor]
  · have hfloor : ⌊(k : ℝ) + 1⌋₊ = k + 1 := by
      exact_mod_cast Nat.floor_natCast (R := ℝ) (k + 1)
    simp only [cellInterp, heq, hfloor]
    simp

/-- The weight of the right end point of a cell lies in `[0, 1]`. -/
theorem weight_mem {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 0 < n) {k : ℕ} {t : ℝ}
    (ht : t ∈ Icc (k * T / n : ℝ) ((k + 1) * T / n)) : t * n / T - k ∈ Icc (0 : ℝ) 1 := by
  have hn' := natCast_pos hn
  have h1 : (k : ℝ) ≤ t * n / T := by
    rw [le_div_iff₀ hT]
    exact (div_le_iff₀ hn').1 ht.1
  have h2 : t * n / T ≤ k + 1 := by
    rw [div_le_iff₀ hT]
    exact (le_div_iff₀ hn').1 ht.2
  constructor <;> linarith

theorem left_mem {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 0 < n) {k : ℕ} (hk : k ≤ n) :
    (k * T / n : ℝ) ∈ Icc 0 T := by
  have hn' := natCast_pos hn
  have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ hn']
  nlinarith

theorem right_mem {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 0 < n) {k : ℕ} (hk : k < n) :
    ((k + 1) * T / n : ℝ) ∈ Icc 0 T := by
  exact_mod_cast left_mem hT hn (Nat.succ_le_of_lt hk)

theorem continuousOn_cell {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 0 < n) (x : ℝ → E) (k : ℕ) :
    ContinuousOn (cellInterp T n x) (Icc (k * T / n : ℝ) ((k + 1) * T / n)) := by
  refine ContinuousOn.congr (Continuous.continuousOn ?_) fun t ht => cellInterp_eq hT hn x ht
  fun_prop

end InterpolationAux

open InterpolationAux

theorem continuousOn_cellInterp {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 0 < n) (x : ℝ → E) :
    ContinuousOn (cellInterp T n x) (Icc 0 T) := by
  have hcover : ContinuousOn (cellInterp T n x)
      (⋃ k : Fin n, Icc (((k : ℕ) : ℝ) * T / n) (((k : ℕ) + 1) * T / n)) :=
    (locallyFinite_of_finite _).continuousOn_iUnion (fun _ => isClosed_Icc)
      fun k => continuousOn_cell hT hn x k
  refine hcover.mono fun t ht => ?_
  obtain ⟨k, hk, hmem⟩ := exists_cell hT hn ht
  exact mem_iUnion.2 ⟨⟨k, hk⟩, hmem⟩

/-- The interpolation as a continuous path. -/
noncomputable def cellPath {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 0 < n) (x : ℝ → E) : C(Icc (0 : ℝ) T, E) :=
  ⟨fun t => cellInterp T n x t, (continuousOn_cellInterp hT hn x).domRestrict⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ → Ω → E}

theorem cellInterp_aestronglyMeasurable {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 0 < n)
    (hX : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (X t) P) {t : ℝ} (ht : t ∈ Icc 0 T) :
    AEStronglyMeasurable (fun ω => cellInterp T n (X · ω) t) P := by
  obtain ⟨k, hk, hmem⟩ := exists_cell hT hn ht
  simp only [cellInterp_eq hT hn _ hmem]
  exact ((hX _ (left_mem hT hn hk.le)).const_smul _).add ((hX _ (right_mem hT hn hk)).const_smul _)

namespace InterpolationAux

omit [NormedSpace ℝ E] in
theorem enorm_add_three_pow_le (a b c : E) :
    ‖a + b + c‖ₑ ^ 4 ≤ 27 * (‖a‖ₑ ^ 4 + ‖b‖ₑ ^ 4 + ‖c‖ₑ ^ 4) := by
  have hnorm : ‖a + b + c‖₊ ^ 4 ≤ 27 * (‖a‖₊ ^ 4 + ‖b‖₊ ^ 4 + ‖c‖₊ ^ 4) := by
    rw [← NNReal.coe_le_coe]
    push_cast
    have h3 : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := norm_add₃_le
    have hsq : (‖a‖ + ‖b‖ + ‖c‖) ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
      nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖a‖ - ‖c‖)]
    have hsq' : (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) ^ 2 ≤ 3 * (‖a‖ ^ 4 + ‖b‖ ^ 4 + ‖c‖ ^ 4) := by
      nlinarith [sq_nonneg (‖a‖ ^ 2 - ‖b‖ ^ 2), sq_nonneg (‖b‖ ^ 2 - ‖c‖ ^ 2),
        sq_nonneg (‖a‖ ^ 2 - ‖c‖ ^ 2)]
    calc ‖a + b + c‖ ^ 4 ≤ (‖a‖ + ‖b‖ + ‖c‖) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) h3 4
      _ = ((‖a‖ + ‖b‖ + ‖c‖) ^ 2) ^ 2 := by ring
      _ ≤ (3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hsq 2
      _ = 9 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) ^ 2 := by ring
      _ ≤ 27 * (‖a‖ ^ 4 + ‖b‖ ^ 4 + ‖c‖ ^ 4) := by linarith
  simp only [enorm_eq_nnnorm]
  exact_mod_cast hnorm

omit [NormedSpace ℝ E] [IsProbabilityMeasure P] in
theorem lintegral_add_three_le {A B D : Ω → E} (hA : AEStronglyMeasurable A P)
    (hB : AEStronglyMeasurable B P) :
    ∫⁻ ω, ‖A ω + B ω + D ω‖ₑ ^ 4 ∂P ≤
      27 * (∫⁻ ω, ‖A ω‖ₑ ^ 4 ∂P + ∫⁻ ω, ‖B ω‖ₑ ^ 4 ∂P + ∫⁻ ω, ‖D ω‖ₑ ^ 4 ∂P) := by
  refine (lintegral_mono fun ω => enorm_add_three_pow_le (A ω) (B ω) (D ω)).trans_eq ?_
  rw [lintegral_const_mul' _ _ (by norm_num),
    lintegral_add_left' (f := fun ω => ‖A ω‖ₑ ^ 4 + ‖B ω‖ₑ ^ 4)
      ((hA.enorm.pow_const 4).add (hB.enorm.pow_const 4)),
    lintegral_add_left' (hA.enorm.pow_const 4)]

omit [IsProbabilityMeasure P] in
/-- A weight `c ∈ [0, 1]` turns the bound `C h²` into `C (c h)²`. -/
theorem lintegral_smul_le {Y : Ω → E} {C h c : ℝ} (hC : 0 ≤ C) (hc : c ∈ Icc (0 : ℝ) 1)
    (hY : ∫⁻ ω, ‖Y ω‖ₑ ^ 4 ∂P ≤ ENNReal.ofReal (C * h ^ 2)) :
    ∫⁻ ω, ‖c • Y ω‖ₑ ^ 4 ∂P ≤ ENNReal.ofReal (C * (c * h) ^ 2) := by
  have hweight : ∫⁻ ω, ‖c • Y ω‖ₑ ^ 4 ∂P = ENNReal.ofReal (c ^ 4) * ∫⁻ ω, ‖Y ω‖ₑ ^ 4 ∂P := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun ω => ?_
    rw [enorm_smul, mul_pow, Real.enorm_of_nonneg hc.1, ENNReal.ofReal_pow hc.1]
  have hc2 : c ^ 4 ≤ c ^ 2 := pow_le_pow_of_le_one hc.1 hc.2 (by norm_num)
  calc ∫⁻ ω, ‖c • Y ω‖ₑ ^ 4 ∂P
      ≤ ENNReal.ofReal (c ^ 4) * ENNReal.ofReal (C * h ^ 2) := by
        rw [hweight]
        gcongr
    _ = ENNReal.ofReal (c ^ 4 * (C * h ^ 2)) := (ENNReal.ofReal_mul (by positivity)).symm
    _ ≤ ENNReal.ofReal (C * (c * h) ^ 2) := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc c ^ 4 * (C * h ^ 2) ≤ c ^ 2 * (C * h ^ 2) := by gcongr
          _ = C * (c * h) ^ 2 := by ring

theorem cell_length {T : ℝ} {n : ℕ} (k : ℕ) :
    ((k + 1) * T / n : ℝ) - k * T / n = T / n := by ring

/-- The distance from the left end of the cell, as a multiple of the cell length. -/
theorem weight_mul {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 0 < n) (k : ℕ) (t : ℝ) :
    (t * n / T - k) * (T / n) = t - k * T / n := by
  have hn' := (natCast_pos hn).ne'
  have hT' := hT.ne'
  field_simp

omit [NormedSpace ℝ E] [IsProbabilityMeasure P] in
/-- The increment over a full cell. -/
theorem increment_cell {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 0 < n) {C : ℝ}
    (hinc : ∀ u w : ℝ, 0 ≤ u → w ≤ T → T / n ≤ w - u →
      ∫⁻ ω, ‖X w ω - X u ω‖ₑ ^ 4 ∂P ≤ ENNReal.ofReal (C * (w - u) ^ 2)) {k : ℕ} (hk : k < n) :
    ∫⁻ ω, ‖X ((k + 1) * T / n) ω - X (k * T / n) ω‖ₑ ^ 4 ∂P ≤
      ENNReal.ofReal (C * (T / n) ^ 2) := by
  have h := hinc (k * T / n) ((k + 1) * T / n) (left_mem hT hn hk.le).1 (right_mem hT hn hk).2
    (cell_length k).ge
  rwa [cell_length] at h

omit [NormedSpace ℝ E] [IsProbabilityMeasure P] in
/-- The increment between two points of the grid. For equal points it is zero. -/
theorem increment_grid {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 0 < n) {C : ℝ}
    (hinc : ∀ u w : ℝ, 0 ≤ u → w ≤ T → T / n ≤ w - u →
      ∫⁻ ω, ‖X w ω - X u ω‖ₑ ^ 4 ∂P ≤ ENNReal.ofReal (C * (w - u) ^ 2)) {j k : ℕ}
    (hjk : j < k) (hk : k < n) :
    ∫⁻ ω, ‖X (k * T / n) ω - X ((j + 1) * T / n) ω‖ₑ ^ 4 ∂P ≤
      ENNReal.ofReal (C * (k * T / n - (j + 1) * T / n) ^ 2) := by
  rcases (Nat.succ_le_of_lt hjk).lt_or_eq with hlt | heq
  · refine hinc _ _ (right_mem hT hn (hjk.trans hk)).1 (left_mem hT hn hk.le).2 ?_
    have hcast : (j : ℝ) + 2 ≤ k := by exact_mod_cast hlt
    have hh : 0 < T / n := div_pos hT (natCast_pos hn)
    have hsplit : (k * T / n - (j + 1) * T / n : ℝ) = (k - (j + 1)) * (T / n) := by ring
    rw [hsplit]
    nlinarith
  · have hcast : (k : ℝ) = j + 1 := by exact_mod_cast heq.symm
    simp [hcast]

/-- The increment of the interpolation inside one cell. -/
theorem interp_sub_same {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 0 < n) (x : ℝ → E) {k : ℕ} {s t : ℝ}
    (hs : s ∈ Icc (k * T / n : ℝ) ((k + 1) * T / n))
    (ht : t ∈ Icc (k * T / n : ℝ) ((k + 1) * T / n)) :
    cellInterp T n x t - cellInterp T n x s =
      ((t * n / T - k) - (s * n / T - k)) • (x ((k + 1) * T / n) - x (k * T / n)) := by
  rw [cellInterp_eq hT hn x hs, cellInterp_eq hT hn x ht]
  module

/-- The increment of the interpolation between two cells, in three parts. -/
theorem interp_sub_split {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 0 < n) (x : ℝ → E) {j k : ℕ} {s t : ℝ}
    (hs : s ∈ Icc (j * T / n : ℝ) ((j + 1) * T / n))
    (ht : t ∈ Icc (k * T / n : ℝ) ((k + 1) * T / n)) :
    cellInterp T n x t - cellInterp T n x s =
      (1 - (s * n / T - j)) • (x ((j + 1) * T / n) - x (j * T / n)) +
        (x (k * T / n) - x ((j + 1) * T / n)) +
        (t * n / T - k) • (x ((k + 1) * T / n) - x (k * T / n)) := by
  rw [cellInterp_eq hT hn x hs, cellInterp_eq hT hn x ht]
  module

omit [IsProbabilityMeasure P] in
theorem increment_same {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 0 < n) {C : ℝ} (hC : 0 ≤ C)
    (hinc : ∀ u w : ℝ, 0 ≤ u → w ≤ T → T / n ≤ w - u →
      ∫⁻ ω, ‖X w ω - X u ω‖ₑ ^ 4 ∂P ≤ ENNReal.ofReal (C * (w - u) ^ 2)) {k : ℕ} (hk : k < n)
    {s t : ℝ} (hst : s ≤ t) (hs : s ∈ Icc (k * T / n : ℝ) ((k + 1) * T / n))
    (ht : t ∈ Icc (k * T / n : ℝ) ((k + 1) * T / n)) :
    ∫⁻ ω, ‖cellInterp T n (X · ω) t - cellInterp T n (X · ω) s‖ₑ ^ 4 ∂P ≤
      ENNReal.ofReal (27 * C * (t - s) ^ 2) := by
  have hs' := weight_mem hT hn hs
  have ht' := weight_mem hT hn ht
  have hmono : s * n / T ≤ t * n / T := by gcongr
  simp only [interp_sub_same hT hn _ hs ht]
  refine (lintegral_smul_le hC ⟨by linarith, by linarith [hs'.1, ht'.2]⟩
    (increment_cell hT hn hinc hk)).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [sub_mul, weight_mul hT hn, weight_mul hT hn]
  have hsq : 0 ≤ C * (t - s) ^ 2 := by positivity
  linarith [show C * (t - k * T / n - (s - k * T / n)) ^ 2 = C * (t - s) ^ 2 by ring]

omit [IsProbabilityMeasure P] in
theorem increment_split {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 0 < n)
    (hX : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (X t) P) {C : ℝ} (hC : 0 ≤ C)
    (hinc : ∀ u w : ℝ, 0 ≤ u → w ≤ T → T / n ≤ w - u →
      ∫⁻ ω, ‖X w ω - X u ω‖ₑ ^ 4 ∂P ≤ ENNReal.ofReal (C * (w - u) ^ 2)) {j k : ℕ}
    (hjk : j < k) (hk : k < n) {s t : ℝ} (hs : s ∈ Icc (j * T / n : ℝ) ((j + 1) * T / n))
    (ht : t ∈ Icc (k * T / n : ℝ) ((k + 1) * T / n)) :
    ∫⁻ ω, ‖cellInterp T n (X · ω) t - cellInterp T n (X · ω) s‖ₑ ^ 4 ∂P ≤
      ENNReal.ofReal (27 * C * (t - s) ^ 2) := by
  have hj := hjk.trans hk
  have hs' := weight_mem hT hn hs
  have hXj := hX _ (left_mem hT hn hj.le)
  have hXj' := hX _ (right_mem hT hn hj)
  have hXk := hX _ (left_mem hT hn hk.le)
  have hfirst := lintegral_smul_le hC (c := 1 - (s * n / T - j))
    ⟨by linarith [hs'.2], by linarith [hs'.1]⟩ (increment_cell hT hn hinc hj)
  have hlast := lintegral_smul_le hC (weight_mem hT hn ht) (increment_cell hT hn hinc hk)
  have hmiddle := increment_grid hT hn hinc hjk hk
  have hw : (1 - (s * n / T - j)) * (T / n) = (j + 1) * T / n - s := by
    rw [sub_mul, weight_mul hT hn]
    ring
  rw [hw] at hfirst
  rw [weight_mul hT hn] at hlast
  have hgrid : ((j : ℝ) + 1) * T / n ≤ k * T / n := by
    have hcast : (j : ℝ) + 1 ≤ k := by exact_mod_cast hjk
    gcongr
  simp only [interp_sub_split hT hn _ hs ht]
  refine (lintegral_add_three_le ((hXj'.sub hXj).const_smul _) (hXk.sub hXj')).trans ?_
  refine (mul_le_mul_right (add_le_add (add_le_add hfirst hmiddle) hlast) 27).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    show (27 : ℝ≥0∞) = ENNReal.ofReal 27 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have ha : 0 ≤ (j + 1) * T / n - s := sub_nonneg.2 hs.2
  have hb : 0 ≤ k * T / n - (j + 1) * T / n := sub_nonneg.2 hgrid
  have hc : 0 ≤ t - k * T / n := sub_nonneg.2 ht.1
  generalize (j + 1) * T / n = p at *
  generalize k * T / n = q at *
  have hsum : (p - s) ^ 2 + (q - p) ^ 2 + (t - q) ^ 2 ≤ (t - s) ^ 2 := by
    nlinarith [mul_nonneg ha hb, mul_nonneg hb hc, mul_nonneg ha hc]
  nlinarith [mul_le_mul_of_nonneg_left hsum hC]

end InterpolationAux

/-- If the increments over times at least `T / n` have fourth moments at most `C h²`, all increments of the
interpolation have fourth moments at most `27 C h²`. -/
theorem cellInterp_increment {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 0 < n)
    (hX : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (X t) P) {C : ℝ} (hC : 0 ≤ C)
    (hinc : ∀ u w : ℝ, 0 ≤ u → w ≤ T → T / n ≤ w - u →
      ∫⁻ ω, ‖X w ω - X u ω‖ₑ ^ 4 ∂P ≤ ENNReal.ofReal (C * (w - u) ^ 2)) :
    ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      ∫⁻ ω, ‖cellInterp T n (X · ω) t - cellInterp T n (X · ω) s‖ₑ ^ 4 ∂P ≤
        ENNReal.ofReal (27 * C * (t - s) ^ 2) := by
  have hordered : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t →
      ∫⁻ ω, ‖cellInterp T n (X · ω) t - cellInterp T n (X · ω) s‖ₑ ^ 4 ∂P ≤
        ENNReal.ofReal (27 * C * (t - s) ^ 2) := by
    intro s hs t ht hst
    obtain ⟨j, hj, hsj⟩ := exists_cell hT hn hs
    obtain ⟨k, hk, htk⟩ := exists_cell hT hn ht
    rcases lt_trichotomy j k with hjk | rfl | hkj
    · exact increment_split hT hn hX hC hinc hjk hk hsj htk
    · exact increment_same hT hn hC hinc hj hst hsj htk
    · have hgrid : ((k : ℝ) + 1) * T / n ≤ j * T / n := by
        have hcast : (k : ℝ) + 1 ≤ j := by exact_mod_cast hkj
        gcongr
      have heq : t = s := le_antisymm (htk.2.trans (hgrid.trans hsj.1)) hst
      simp [heq]
  intro s hs t ht
  rcases le_total s t with hst | hts
  · exact hordered s hs t ht hst
  · have h := hordered t ht s hs hts
    simp only [enorm_sub_rev (cellInterp T n _ s)] at h
    rwa [show (s - t) ^ 2 = (t - s) ^ 2 by ring] at h

namespace InterpolationAux

/-- The oscillation from the left end of a cell. -/
noncomputable def cellOsc (x : ℝ → E) (a b : ℝ) : ℝ≥0∞ := ⨆ t ∈ Icc a b, ‖x t - x a‖ₑ

omit [NormedSpace ℝ E] in
/-- For a right-continuous path the oscillation is a supremum over the rational times and the right end. -/
theorem cellOsc_eq {T : ℝ} {x : ℝ → E} (hx : IsRightContinuous fun t : Icc (0 : ℝ) T => x t)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ T) :
    cellOsc x a b = ⨆ t ∈ Icc a b ∩ insert b (range ((↑) : ℚ → ℝ)), ‖x t - x a‖ₑ := by
  refine le_antisymm (iSup₂_le fun t ht => ?_) (biSup_mono fun t ht => ht.1)
  rcases ht.2.lt_or_eq with hlt | rfl
  swap
  · exact le_iSup₂_of_le t ⟨ht, mem_insert _ _⟩ le_rfl
  have hts : t ∈ Icc 0 T := ⟨ha.trans ht.1, ht.2.trans hb⟩
  have hright : ContinuousWithinAt x (Ioc t T) t := by
    have h : Tendsto x (map Subtype.val (𝓝[>] (⟨t, hts⟩ : Icc (0 : ℝ) T))) (𝓝 (x t)) :=
      tendsto_map'_iff.2 (hx ⟨t, hts⟩)
    rw [Topology.IsInducing.subtypeVal.map_nhdsWithin_eq] at h
    refine h.mono_left (nhdsWithin_mono _ fun r hr => ?_)
    exact ⟨⟨r, hts.1.trans hr.1.le, hr.2⟩, hr.1, rfl⟩
  have hlim : Tendsto (fun r => ‖x r - x a‖ₑ) (𝓝[Ioo t b ∩ range ((↑) : ℚ → ℝ)] t)
      (𝓝 ‖x t - x a‖ₑ) := by
    have hsub : Ioo t b ∩ range ((↑) : ℚ → ℝ) ⊆ Ioc t T :=
      fun r hr => ⟨hr.1.1, hr.1.2.le.trans hb⟩
    exact ((hright.mono hsub).tendsto.sub_const (x a)).enorm
  have hne : (𝓝[Ioo t b ∩ range ((↑) : ℚ → ℝ)] t).NeBot := by
    have hdense : Dense (range ((↑) : ℚ → ℝ)) := Rat.denseRange_cast
    have hclosure : closure (Ioo t b) ⊆ closure (Ioo t b ∩ range ((↑) : ℚ → ℝ)) :=
      closure_minimal (hdense.open_subset_closure_inter isOpen_Ioo) isClosed_closure
    rw [← mem_closure_iff_nhdsWithin_neBot]
    refine hclosure ?_
    rw [closure_Ioo hlt.ne]
    exact left_mem_Icc.2 hlt.le
  refine le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun r hr => ?_)
  exact le_iSup₂_of_le r ⟨⟨ht.1.trans hr.1.1.le, hr.1.2.le⟩, mem_insert_of_mem _ hr.2⟩ le_rfl

omit [NormedSpace ℝ E] [IsProbabilityMeasure P] in
theorem cellOsc_aemeasurable {T : ℝ} (hX : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (X t) P)
    (hcad : ∀ᵐ ω ∂P, IsCadlag fun t : Icc (0 : ℝ) T => X t ω) {a b : ℝ} (ha : a ∈ Icc 0 T)
    (hb : b ≤ T) : AEMeasurable (fun ω => cellOsc (X · ω) a b) P := by
  have hcountable : (Icc a b ∩ insert b (range ((↑) : ℚ → ℝ))).Countable :=
    ((countable_range _).insert b).mono inter_subset_right
  have hsup : AEMeasurable
      (fun ω => ⨆ t ∈ Icc a b ∩ insert b (range ((↑) : ℚ → ℝ)), ‖X t ω - X a ω‖ₑ) P :=
    AEMeasurable.biSup _ hcountable fun t ht =>
      ((hX t ⟨ha.1.trans ht.1.1, ht.1.2.trans hb⟩).sub (hX a ha)).enorm
  refine hsup.congr ?_
  filter_upwards [hcad] with ω hω
  exact (cellOsc_eq hω.isRightContinuous ha.1 hb).symm

/-- On a cell the path and its interpolation differ by at most twice the oscillation. -/
theorem enorm_sub_cellInterp_le {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 0 < n) (x : ℝ → E) {k : ℕ} {t : ℝ}
    (ht : t ∈ Icc (k * T / n : ℝ) ((k + 1) * T / n)) :
    ‖x t - cellInterp T n x t‖ₑ ≤ 2 * cellOsc x (k * T / n) ((k + 1) * T / n) := by
  have hw := weight_mem hT hn ht
  have hsplit : x t - cellInterp T n x t =
      (x t - x (k * T / n)) - (t * n / T - k) • (x ((k + 1) * T / n) - x (k * T / n)) := by
    rw [cellInterp_eq hT hn x ht]
    module
  have hosc : ∀ r ∈ Icc (k * T / n : ℝ) ((k + 1) * T / n),
      ‖x r - x (k * T / n)‖ₑ ≤ cellOsc x (k * T / n) ((k + 1) * T / n) :=
    fun r hr => le_iSup₂_of_le r hr le_rfl
  have hw1 : ‖t * n / T - k‖ₑ ≤ 1 := by
    rw [Real.enorm_of_nonneg hw.1]
    exact ENNReal.ofReal_le_one.2 hw.2
  rw [hsplit, two_mul]
  refine enorm_sub_le.trans (add_le_add (hosc t ht) ?_)
  rw [enorm_smul]
  exact (mul_le_of_le_one_left' hw1).trans (hosc _ (right_mem_Icc.2 (ht.1.trans ht.2)))

omit [NormedSpace ℝ E] [IsProbabilityMeasure P] in
/-- Markov's inequality for the oscillation over one cell. -/
theorem measure_cellOsc_ge_le {a b D δ : ℝ} (hδ : 0 < δ)
    (hmeas : AEMeasurable (fun ω => cellOsc (X · ω) a b) P)
    (hosc : ∫⁻ ω, cellOsc (X · ω) a b ^ 4 ∂P ≤ ENNReal.ofReal D) :
    P {ω | ENNReal.ofReal (δ / 2) ≤ cellOsc (X · ω) a b} ≤ ENNReal.ofReal (16 * D / δ ^ 4) := by
  have hpos : 0 < (δ / 2) ^ 4 := by positivity
  have hsub : {ω | ENNReal.ofReal (δ / 2) ≤ cellOsc (X · ω) a b} ⊆
      {ω | ENNReal.ofReal ((δ / 2) ^ 4) ≤ cellOsc (X · ω) a b ^ 4} := by
    intro ω hω
    rw [mem_ofPred_eq, ENNReal.ofReal_pow (by positivity)]
    exact pow_le_pow_left₀ zero_le hω 4
  calc P {ω | ENNReal.ofReal (δ / 2) ≤ cellOsc (X · ω) a b}
      ≤ P {ω | ENNReal.ofReal ((δ / 2) ^ 4) ≤ cellOsc (X · ω) a b ^ 4} := measure_mono hsub
    _ ≤ (∫⁻ ω, cellOsc (X · ω) a b ^ 4 ∂P) / ENNReal.ofReal ((δ / 2) ^ 4) :=
        meas_ge_le_lintegral_div (hmeas.pow_const 4) (ENNReal.ofReal_pos.2 hpos).ne'
          ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal D / ENNReal.ofReal ((δ / 2) ^ 4) := by gcongr
    _ = ENNReal.ofReal (16 * D / δ ^ 4) := by
        rw [← ENNReal.ofReal_div_of_pos hpos]
        congr 1
        have hδ' := hδ.ne'
        field_simp
        norm_num

/-- If the path and its interpolation differ by `δ`, the oscillation over some cell is at least `δ / 2`. -/
theorem exists_cellOsc_ge {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 0 < n) (x : ℝ → E) {δ t : ℝ}
    (ht : t ∈ Icc 0 T) (h : δ ≤ ‖x t - cellInterp T n x t‖) :
    ∃ k < n, ENNReal.ofReal (δ / 2) ≤ cellOsc x (k * T / n) ((k + 1) * T / n) := by
  obtain ⟨k, hk, hmem⟩ := exists_cell hT hn ht
  refine ⟨k, hk, ?_⟩
  rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat]
  refine ENNReal.div_le_of_le_mul' ((ENNReal.ofReal_le_ofReal h).trans ?_)
  rw [ofReal_norm]
  exact enorm_sub_cellInterp_le hT hn x hmem

end InterpolationAux

/-- The union bound over the cells: if the oscillation from the left end of each cell has a fourth moment at most
`D`, the process and its interpolation differ somewhere by `δ` with probability at most `16 n D / δ⁴`. -/
theorem cellInterp_close {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 0 < n)
    (hX : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (X t) P)
    (hcad : ∀ᵐ ω ∂P, IsCadlag fun t : Icc (0 : ℝ) T => X t ω) {D : ℝ} (hD : 0 ≤ D)
    (hosc : ∀ k < n, ∫⁻ ω, (⨆ t ∈ Icc (k * T / n : ℝ) ((k + 1) * T / n),
      ‖X t ω - X (k * T / n) ω‖ₑ) ^ 4 ∂P ≤ ENNReal.ofReal D) {δ : ℝ} (hδ : 0 < δ) :
    P {ω | ∃ t ∈ Icc 0 T, δ ≤ ‖X t ω - cellInterp T n (X · ω) t‖} ≤ ENNReal.ofReal (16 * n * D / δ ^ 4) := by
  have hcell : ∀ k ∈ Finset.range n,
      P {ω | ENNReal.ofReal (δ / 2) ≤ cellOsc (X · ω) (k * T / n) ((k + 1) * T / n)} ≤
        ENNReal.ofReal (16 * D / δ ^ 4) := by
    intro k hk
    have hk' := Finset.mem_range.1 hk
    exact measure_cellOsc_ge_le hδ
      (cellOsc_aemeasurable hX hcad (left_mem hT hn hk'.le) (right_mem hT hn hk').2) (hosc k hk')
  have hsub : {ω | ∃ t ∈ Icc 0 T, δ ≤ ‖X t ω - cellInterp T n (X · ω) t‖} ⊆
      ⋃ k ∈ Finset.range n,
        {ω | ENNReal.ofReal (δ / 2) ≤ cellOsc (X · ω) (k * T / n) ((k + 1) * T / n)} := by
    rintro ω ⟨t, ht, h⟩
    obtain ⟨k, hk, hle⟩ := exists_cellOsc_ge hT hn (X · ω) ht h
    exact mem_iUnion₂.2 ⟨k, Finset.mem_range.2 hk, hle⟩
  calc P {ω | ∃ t ∈ Icc 0 T, δ ≤ ‖X t ω - cellInterp T n (X · ω) t‖}
      ≤ ∑ k ∈ Finset.range n,
          P {ω | ENNReal.ofReal (δ / 2) ≤ cellOsc (X · ω) (k * T / n) ((k + 1) * T / n)} :=
        (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    _ ≤ n * ENNReal.ofReal (16 * D / δ ^ 4) := by
        simpa using Finset.sum_le_card_nsmul _ _ _ hcell
    _ = ENNReal.ofReal (16 * n * D / δ ^ 4) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
        congr 1
        ring

end HardSphereFluctuations.Proofs.Kinetic
