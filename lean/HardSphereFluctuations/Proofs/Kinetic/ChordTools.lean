-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.CoreSpaces
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

/-!
# Tools for Lemma 2.2: chords, swept volumes, and the order of summation

These statements do not mention the gas. The merger coordinates are the contact times `t : ι → ℝ` and the initial
link vectors `y : κ → ℝ³`. The common time translation by `s` sends `(t, y)` to `(t + s, y - s w)`.
-/

namespace HardSphereFluctuations.Proofs.Kinetic

open scoped BigOperators ENNReal
open MeasureTheory Set

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The common time translation: all contact times move by `s`, the link vectors move by `-s w`. -/
def timeShift (w : κ → Vec3) (s : ℝ) (p : (ι → ℝ) × (κ → Vec3)) : (ι → ℝ) × (κ → Vec3) :=
  (fun a => p.1 a + s, fun j => p.2 j - s • w j)

/-- The points that the time translation by some `s ∈ [0, τ]` moves into `D`. -/
def sweptSet (w : κ → Vec3) (τ : ℝ) (D : Set ((ι → ℝ) × (κ → Vec3))) : Set ((ι → ℝ) × (κ → Vec3)) :=
  {p | ∃ s ∈ Icc 0 τ, timeShift w s p ∈ D}

lemma measurePreserving_timeShift (w : κ → Vec3) (s : ℝ) :
    MeasurePreserving (timeShift (ι := ι) w s) volume volume := by
  have h1 : MeasurePreserving (fun t : ι → ℝ => t + fun _ => s) volume volume :=
    measurePreserving_add_right volume _
  have h2 : MeasurePreserving (fun y : κ → Vec3 => y + fun j => -(s • w j)) volume volume :=
    volume_preserving_pi (fun j => measurePreserving_add_right (volume : Measure Vec3) (-(s • w j)))
  have h := h1.prod h2
  have he : (Prod.map (fun t : ι → ℝ => t + fun _ => s) fun y : κ → Vec3 => y + fun j => -(s • w j)) =
      timeShift w s := by
    funext p; simp [timeShift, Prod.map, sub_eq_add_neg]; exact ⟨rfl, rfl⟩
  rw [he] at h
  exact h

omit [Fintype ι] [Fintype κ] in
lemma measurable_timeShift (w : κ → Vec3) :
    Measurable fun q : ℝ × ((ι → ℝ) × (κ → Vec3)) => timeShift w q.1 q.2 := by
  unfold timeShift
  fun_prop

/-- **The chord integral.** Let `g ≥ 0` be constant along the time translation, and let the marked points on each chord
fill a set of parameters of length at most `h`. Then the integral of `g` over the marked points of `D` is at most
`h / τ` times its integral over the swept set. This replaces the boundary integral over the incoming faces of `D`. -/
theorem lintegral_marked_le_swept (w : κ → Vec3) {τ h : ℝ} (hτ : 0 < τ)
    {D A : Set ((ι → ℝ) × (κ → Vec3))} (hD : MeasurableSet D) (hA : MeasurableSet A)
    {g : (ι → ℝ) × (κ → Vec3) → ℝ≥0∞} (hg : Measurable g) (hinv : ∀ s p, g (timeShift w s p) = g p)
    (hmark : ∀ p, volume {s : ℝ | timeShift w s p ∈ D ∩ A} ≤ ENNReal.ofReal h) :
    ∫⁻ p in D ∩ A, g p ≤ ENNReal.ofReal (h / τ) * ∫⁻ p in toMeasurable volume (sweptSet w τ D), g p := by
  classical
  have hDA := hD.inter hA
  have hS := measurableSet_toMeasurable volume (sweptSet w τ D)
  set F : ℝ → ((ι → ℝ) × (κ → Vec3)) → ℝ≥0∞ := fun s p => (D ∩ A).indicator g (timeShift w s p) with hF
  have hFm : Measurable (Function.uncurry F) := (hg.indicator hDA).comp (measurable_timeShift w)
  have h1 : ∀ s, ∫⁻ p, F s p = ∫⁻ p in D ∩ A, g p := fun s => by
    rw [← lintegral_indicator hDA]
    exact (measurePreserving_timeShift w s).lintegral_comp (hg.indicator hDA)
  have h2 : ENNReal.ofReal τ * ∫⁻ p in D ∩ A, g p = ∫⁻ p, ∫⁻ s in Icc 0 τ, F s p := by
    rw [lintegral_lintegral_swap (f := fun p s => F s p) (hFm.comp measurable_swap).aemeasurable]
    simp only [h1, lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Icc, sub_zero]
    rw [mul_comm]
  have h3 : ∀ p, ∫⁻ s in Icc 0 τ, F s p ≤
      ENNReal.ofReal h * (toMeasurable volume (sweptSet w τ D)).indicator g p := fun p => by
    by_cases hp : p ∈ toMeasurable volume (sweptSet w τ D)
    · have hset : MeasurableSet {s : ℝ | timeShift w s p ∈ D ∩ A} :=
        ((measurable_timeShift w).comp (measurable_id.prodMk measurable_const)) hDA
      have he : ∀ s, F s p = {s : ℝ | timeShift w s p ∈ D ∩ A}.indicator (fun _ => g p) s := fun s => by
        simp only [hF, indicator, mem_ofPred_eq, hinv]
      simp only [he]
      rw [indicator_of_mem hp]
      calc ∫⁻ s in Icc 0 τ, {s : ℝ | timeShift w s p ∈ D ∩ A}.indicator (fun _ => g p) s
          ≤ ∫⁻ s, {s : ℝ | timeShift w s p ∈ D ∩ A}.indicator (fun _ => g p) s := setLIntegral_le_lintegral _ _
        _ = g p * volume {s : ℝ | timeShift w s p ∈ D ∩ A} := lintegral_indicator_const hset _
        _ ≤ g p * ENNReal.ofReal h := by gcongr; exact hmark p
        _ = ENNReal.ofReal h * g p := mul_comm _ _
    · have hz : ∀ s ∈ Icc 0 τ, F s p = 0 := fun s hs => by
        refine indicator_of_notMem (fun hmem => hp (subset_toMeasurable _ _ ⟨s, hs, hmem.1⟩)) _
      rw [setLIntegral_congr_fun measurableSet_Icc hz]
      simp
  have h4 : ENNReal.ofReal τ * ∫⁻ p in D ∩ A, g p ≤
      ENNReal.ofReal h * ∫⁻ p in toMeasurable volume (sweptSet w τ D), g p := by
    rw [h2, ← lintegral_indicator hS, ← lintegral_const_mul _ (hg.indicator hS)]
    exact lintegral_mono h3
  have hτ' : ENNReal.ofReal τ ≠ 0 := by simpa using hτ
  rw [ENNReal.ofReal_div_of_pos hτ, ENNReal.mul_comm_div, ← mul_div_assoc]
  rw [ENNReal.le_div_iff_mul_le (Or.inl hτ') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact h4

/-- **The successive pair summation.** At each of `a` steps a branch is chosen in `β`. If, for every earlier history, the
weights of the next choices have sum at most `S i`, the sum over all histories of the products of the weights is at
most `∏ S i`. -/
theorem sum_histories_le {β : Type*} [Fintype β] (a : ℕ) (W : ∀ i : Fin a, (Fin i → β) → β → ℝ≥0∞) (S : Fin a → ℝ≥0∞)
    (hW : ∀ i p, ∑ x, W i p x ≤ S i) :
    ∑ c : Fin a → β, ∏ i, W i (fun j => c ⟨j, j.2.trans i.2⟩) (c i) ≤ ∏ i, S i := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [← (Fin.snocEquiv fun _ : Fin (a + 1) => β).sum_comp, Fintype.sum_prod_type_right]
    simp only [Fin.prod_univ_castSucc]
    calc _ = ∑ c : Fin a → β, (∏ i : Fin a, W i.castSucc (fun j => c ⟨j, j.2.trans i.2⟩) (c i)) *
          ∑ x, W (Fin.last a) c x := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          have hs : ∀ j : Fin a, (Fin.snocEquiv (fun _ : Fin (a + 1) => β) (x, c)) j.castSucc = c j := fun j => by
            simp [Fin.snocEquiv]
          have hl : (Fin.snocEquiv (fun _ : Fin (a + 1) => β) (x, c)) (Fin.last a) = x := by
            simp [Fin.snocEquiv]
          rw [hl]
          refine congrArg₂ _ (Finset.prod_congr rfl fun i _ => ?_) ?_
          · rw [hs i]
            exact congrArg (fun q => W i.castSucc q (c i)) (funext fun j => hs ⟨j, j.2.trans i.2⟩)
          · exact congrArg (fun q => W (Fin.last a) q x) (funext fun j => hs j)
      _ ≤ ∑ c : Fin a → β, (∏ i : Fin a, W i.castSucc (fun j => c ⟨j, j.2.trans i.2⟩) (c i)) * S (Fin.last a) := by
          gcongr with c; exact hW _ _
      _ = (∑ c : Fin a → β, ∏ i : Fin a, W i.castSucc (fun j => c ⟨j, j.2.trans i.2⟩) (c i)) * S (Fin.last a) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ _ := by
          gcongr
          exact ih (fun i => W i.castSucc) (fun i => S i.castSucc) fun i p => hW _ _

namespace ChordToolsAux

/-! ### The swept volume -/

lemma norm3_nonneg (v : Vec3) : 0 ≤ norm3 v := Real.sqrt_nonneg _

/-- The sup norm is at most the Euclidean norm. -/
lemma norm_le_norm3 (v : Vec3) : ‖v‖ ≤ norm3 v := by
  refine (pi_norm_le_iff_of_nonneg (norm3_nonneg v)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  refine Real.abs_le_sqrt ?_
  rw [normSq3, dot3, pow_two]
  exact Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)

/-- The number of the grid step of length `r / S` that contains `s`. -/
noncomputable def gridIndex (S r s : ℝ) : ℕ := ⌊s * S / r⌋₊

/-- A time and its grid point differ by at most `r / S`. -/
lemma abs_sub_grid_mul_le {S r s c : ℝ} (hr : 0 < r) (hs : 0 ≤ s) (hc : 0 ≤ c) (hcS : c ≤ S) :
    |s - gridIndex S r s * (r / S)| * c ≤ r := by
  rcases hc.eq_or_lt with rfl | hc
  · simpa using hr.le
  have hS : 0 < S := hc.trans_le hcS
  have h0 : 0 ≤ s * S / r := by positivity
  have h1 : (gridIndex S r s : ℝ) ≤ s * S / r := Nat.floor_le h0
  have h2 : s * S / r < gridIndex S r s + 1 := Nat.lt_floor_add_one _
  have he : s = s * S / r * (r / S) := by field_simp
  have hd : s - gridIndex S r s * (r / S) = (s * S / r - gridIndex S r s) * (r / S) := by
    rw [sub_mul, ← he]
  have hrS : 0 < r / S := by positivity
  rw [hd, abs_of_nonneg (mul_nonneg (by linarith) hrS.le)]
  calc (s * S / r - gridIndex S r s) * (r / S) * c ≤ 1 * (r / S) * S := by
        gcongr; linarith
    _ = r := by field_simp

/-- The swept product of balls lies in finitely many balls of twice the radius. -/
lemma swept_subset_iUnion (w : κ → Vec3) {τ r : ℝ} (hr : 0 < r) :
    {y : κ → Vec3 | ∃ s ∈ Icc 0 τ, ∀ j, norm3 (sub3 (y j) (s • w j)) ≤ r} ⊆
      ⋃ i ∈ Finset.range (gridIndex (∑ j, norm3 (w j)) r τ + 1),
        Metric.closedBall (fun j => ((i : ℝ) * (r / ∑ j, norm3 (w j))) • w j) (2 * r) := by
  rintro y ⟨s, hs, hy⟩
  set S := ∑ j, norm3 (w j) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => norm3_nonneg _
  refine mem_iUnion₂.2 ⟨gridIndex S r s, ?_, ?_⟩
  · refine Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.floor_le_floor ?_))
    have := hs.2
    gcongr
  · rw [Metric.mem_closedBall, dist_pi_le_iff (by positivity)]
    intro j
    have hj : norm3 (w j) ≤ S :=
      Finset.single_le_sum (f := fun j => norm3 (w j)) (fun j _ => norm3_nonneg _) (Finset.mem_univ j)
    have h1 : ‖y j - s • w j‖ ≤ r := (norm_le_norm3 _).trans (hy j)
    have h2 : ‖s • w j - ((gridIndex S r s : ℝ) * (r / S)) • w j‖ ≤ r := by
      rw [← sub_smul, norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (norm_le_norm3 _) (abs_nonneg _)).trans
        (abs_sub_grid_mul_le hr hs.1 (norm3_nonneg _) hj)
    rw [dist_eq_norm]
    calc _ ≤ ‖y j - s • w j‖ + ‖s • w j - ((gridIndex S r s : ℝ) * (r / S)) • w j‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 2 * r := by linarith

/-- The volume of a ball of radius `2 r` for the sup norm on the link vectors. -/
lemma volume_links_closedBall (y : κ → Vec3) {r : ℝ} (hr : 0 < r) :
    volume (Metric.closedBall y (2 * r)) = ENNReal.ofReal ((64 * r ^ 3) ^ Fintype.card κ) := by
  have h2 : 0 ≤ 2 * r := by positivity
  rw [volume_pi_closedBall _ h2]
  simp only [Real.volume_pi_closedBall _ h2, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
  rw [← ENNReal.ofReal_pow (by positivity)]
  congr 2
  ring

/-! ### The dyadic sum -/

/-- One factor `1 + y` costs the constant `max 1 (8 / b)` and a small exponential. -/
lemma one_add_le_exp {b y : ℝ} (hb : 0 < b) (hy : 0 ≤ y) :
    1 + y ≤ max 1 (8 / b) * Real.exp (b * y / 8) := by
  have h1 : (1 : ℝ) ≤ max 1 (8 / b) := le_max_left _ _
  have h2 : y ≤ max 1 (8 / b) * (b * y / 8) := by
    calc y = 8 / b * (b * y / 8) := by field_simp
      _ ≤ _ := by gcongr; exact le_max_right _ _
  calc 1 + y ≤ max 1 (8 / b) * (b * y / 8 + 1) := by linarith
    _ ≤ _ := by gcongr; exact Real.add_one_le_exp _

/-- A fixed power of `1 + y` costs a constant and one small exponential. -/
lemma one_add_pow_le_exp {b y : ℝ} (hb : 0 < b) (hy : 0 ≤ y) (k : ℕ) :
    (1 + y) ^ k ≤ k.factorial * (8 / b) ^ k * Real.exp (b / 8) * Real.exp (b * y / 8) := by
  have h := Real.pow_div_factorial_le_exp (b * (1 + y) / 8) (by positivity) k
  rw [div_le_iff₀ (by positivity)] at h
  calc (1 + y) ^ k = (8 / b) ^ k * (b * (1 + y) / 8) ^ k := by
        rw [← mul_pow]; congr 1; field_simp
    _ ≤ (8 / b) ^ k * (Real.exp (b * (1 + y) / 8) * k.factorial) := by gcongr
    _ = _ := by
        rw [show b * (1 + y) / 8 = b / 8 + b * y / 8 by ring, Real.exp_add]; ring

/-- The part of the constant in the dyadic sum that depends on the increase `k` of the exponent. -/
noncomputable def dyadicConst (b : ℝ) (k : ℕ) : ℝ := k.factorial * (8 / b) ^ k * Real.exp (b / 8)

/-- A power of `x ≥ 0` against the exponential, with the factorial growth in the form `(1 + a) ^ ((a + k) / 2)`. -/
lemma rpow_le_exp {b x : ℝ} (hb : 0 < b) (hx : 0 ≤ x) (a k : ℕ) :
    x ^ (((a + k : ℕ) : ℝ) / 2) ≤
      dyadicConst b k * max 1 (8 / b) ^ a * (1 + a : ℝ) ^ (((a + k : ℕ) : ℝ) / 2) * Real.exp (b * x / 4) := by
  have hu : (0 : ℝ) < 1 + a := by positivity
  set p : ℝ := ((a + k : ℕ) : ℝ) / 2 with hp
  set y : ℝ := x / (1 + a) with hyd
  have hy : 0 ≤ y := by positivity
  have hxy : x = y * (1 + a) := by rw [hyd]; field_simp
  have hp0 : 0 ≤ p := by positivity
  have h1 : y ^ p ≤ (1 + y) ^ a * (1 + y) ^ k := by
    calc y ^ p ≤ (1 + y) ^ p := Real.rpow_le_rpow hy (by linarith) hp0
      _ ≤ (1 + y) ^ ((a + k : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (half_le_self (Nat.cast_nonneg _))
      _ = _ := by rw [Real.rpow_natCast, pow_add]
  have h2 : (1 + y) ^ a ≤ max 1 (8 / b) ^ a * Real.exp (a * (b * y / 8)) := by
    calc (1 + y) ^ a ≤ (max 1 (8 / b) * Real.exp (b * y / 8)) ^ a := by
          gcongr; exact one_add_le_exp hb hy
      _ = _ := by rw [mul_pow, ← Real.exp_nat_mul]
  have h3 : (1 + y) ^ k ≤ dyadicConst b k * Real.exp (b * y / 8) := one_add_pow_le_exp hb hy k
  have h4 : Real.exp (a * (b * y / 8)) * Real.exp (b * y / 8) ≤ Real.exp (b * x / 4) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have hbx : 0 ≤ b * x := by positivity
    calc a * (b * y / 8) + b * y / 8 = b * x / 8 := by rw [hxy]; ring
      _ ≤ b * x / 4 := by linarith
  have hD : 0 ≤ dyadicConst b k := by unfold dyadicConst; positivity
  calc x ^ p = y ^ p * (1 + a : ℝ) ^ p := by rw [hxy, Real.mul_rpow hy hu.le]
    _ ≤ (max 1 (8 / b) ^ a * Real.exp (a * (b * y / 8))) * (dyadicConst b k * Real.exp (b * y / 8)) *
          (1 + a : ℝ) ^ p := by
        gcongr; exact h1.trans (by gcongr)
    _ = dyadicConst b k * max 1 (8 / b) ^ a * (1 + a : ℝ) ^ p *
          (Real.exp (a * (b * y / 8)) * Real.exp (b * y / 8)) := by ring
    _ ≤ _ := by gcongr

/-- The dyadic exponentials are summable. -/
lemma summable_exp_dyadic {b : ℝ} (hb : 0 < b) : Summable fun n : ℕ => Real.exp (-(b * 2 ^ n / 4)) := by
  have hs : Summable fun n : ℕ => Real.exp (n * (-(b / 4))) :=
    Real.summable_exp_nat_mul_iff.2 (by linarith)
  refine hs.of_nonneg_of_le (fun n => (Real.exp_pos _).le) fun n => Real.exp_le_exp.2 ?_
  have hn : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
  nlinarith

/-- One term of the dyadic sum. -/
lemma dyadic_term_le {b : ℝ} (hb : 0 < b) (a k n : ℕ) :
    Real.exp (-(b * 2 ^ n / 2)) * ((2 : ℝ) ^ n) ^ (((a + k : ℕ) : ℝ) / 2) ≤
      dyadicConst b k * max 1 (8 / b) ^ a * (1 + a : ℝ) ^ (((a + k : ℕ) : ℝ) / 2) *
        Real.exp (-(b * 2 ^ n / 4)) := by
  refine (mul_le_mul_of_nonneg_left (rpow_le_exp hb (by positivity) a k) (Real.exp_pos _).le).trans_eq ?_
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  ring

end ChordToolsAux

open ChordToolsAux

/-- The volume that a product of balls of radius `r` sweeps during the time `τ`. A swept ball costs one factor
`r⁻¹`, for all links together. -/
theorem volume_swept_links_le (w : κ → Vec3) {τ r : ℝ} (hτ : 0 ≤ τ) (hr : 0 < r) :
    volume {y : κ → Vec3 | ∃ s ∈ Icc 0 τ, ∀ j, norm3 (sub3 (y j) (s • w j)) ≤ r} ≤
      ENNReal.ofReal ((1 + τ * (∑ j, norm3 (w j)) / r) * (64 * r ^ 3) ^ Fintype.card κ) := by
  have hS0 : 0 ≤ ∑ j, norm3 (w j) := Finset.sum_nonneg fun j _ => norm3_nonneg _
  have h0 : 0 ≤ τ * (∑ j, norm3 (w j)) / r := by positivity
  refine (measure_mono (swept_subset_iUnion w hr)).trans ((measure_biUnion_finset_le _ _).trans ?_)
  simp only [volume_links_closedBall _ hr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast]
  gcongr
  rw [Nat.cast_add, Nat.cast_one, add_comm]
  gcongr
  exact Nat.floor_le h0

/-- The dyadic energy sum (5.13) of [O] with the exponent increased by a fixed number `k`. The exponential base `C`
does not depend on `k`. -/
theorem dyadic_energy_sum_le {b : ℝ} (hb : 0 < b) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ k : ℕ, ∃ C' : ℝ, 0 ≤ C' ∧ ∀ a : ℕ,
      ∑' n : ℕ, Real.exp (-(b * 2 ^ n / 2)) * ((2 : ℝ) ^ n) ^ (((a + k : ℕ) : ℝ) / 2) ≤
        C' * C ^ a * (1 + a : ℝ) ^ (((a + k : ℕ) : ℝ) / 2) := by
  refine ⟨max 1 (8 / b), le_max_left _ _, fun k =>
    ⟨dyadicConst b k * ∑' n : ℕ, Real.exp (-(b * 2 ^ n / 4)), ?_, fun a => ?_⟩⟩
  · exact mul_nonneg (by unfold dyadicConst; positivity) (tsum_nonneg fun n => (Real.exp_pos _).le)
  · have hs := (summable_exp_dyadic hb).mul_left
      (dyadicConst b k * max 1 (8 / b) ^ a * (1 + a : ℝ) ^ (((a + k : ℕ) : ℝ) / 2))
    have hl := hs.of_nonneg_of_le (fun n => by positivity) (dyadic_term_le hb a k)
    refine (hl.tsum_le_tsum (dyadic_term_le hb a k) hs).trans_eq ?_
    rw [tsum_mul_left]
    ring

end HardSphereFluctuations.Proofs.Kinetic
