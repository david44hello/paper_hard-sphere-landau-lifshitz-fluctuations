-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.DiagramBound.Defs
public import Mathlib.Analysis.SpecialFunctions.Stirling

@[expose] public section

/-!
# The factorials and the geometric series

`1 / ∏ f_i!`, the times `∏ ℓ^{a_i} / a_i!`, the pair sums `∏ n_i^{3 a_i / 2}` and the energy factor `(1 + s)^{s/2}` together are
at most a polynomial times `(C T / √L)^n`. The base does not depend on the complexity.
-/

namespace HardSphereFluctuations.Proofs.Kinetic

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

namespace SeriesAux

/-! ### One slab -/

/-- The half power of the pair sums against the factorial of the fresh lines. -/
lemma sqrt_pow_mul_le {K f n a : ℕ} (hf : f ≤ n) (hn : n ≤ f + K) (ha : a ≤ n + K) :
    √(n : ℝ) ^ a * √(n : ℝ) ^ n ≤ (n : ℝ) ^ f * (1 + n : ℝ) ^ (2 * K) := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · obtain rfl : f = 0 := by omega
    rcases Nat.eq_zero_or_pos a with rfl | hapos
    · simp
    · simp [hapos.ne']
  · have hone : (1 : ℝ) ≤ n := by exact_mod_cast hpos
    have hsq : √(n : ℝ) ^ 2 = n := Real.sq_sqrt (by positivity)
    calc √(n : ℝ) ^ a * √(n : ℝ) ^ n = √(n : ℝ) ^ (a + n) := (pow_add _ _ _).symm
      _ ≤ √(n : ℝ) ^ (2 * (f + 2 * K)) :=
          pow_le_pow_right₀ (Real.one_le_sqrt.2 hone) (by omega)
      _ = (n : ℝ) ^ f * (n : ℝ) ^ (2 * K) := by rw [pow_mul, hsq, pow_add]
      _ ≤ (n : ℝ) ^ f * (1 + n : ℝ) ^ (2 * K) := by
          gcongr
          linarith

lemma sqrt_pow_self_pos (n : ℕ) : 0 < √(n : ℝ) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp
  · positivity

/-- The two factorials of one slab. -/
lemma factorial_mul_le {K f n a : ℕ} (hf : f ≤ n) (hn : n ≤ f + K) (ha : a ≤ n + K) :
    ((f.factorial : ℝ))⁻¹ * ((n * √(n : ℝ)) ^ a / a.factorial) ≤
      Real.exp 2 ^ n * (1 + n : ℝ) ^ (2 * K) * (√(n : ℝ) ^ n)⁻¹ := by
  have hpos := sqrt_pow_self_pos n
  have hroot : √(n : ℝ) ^ a ≤ (n : ℝ) ^ f * (1 + n : ℝ) ^ (2 * K) * (√(n : ℝ) ^ n)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hpos]
    exact sqrt_pow_mul_le hf hn ha
  have hfirst : (n : ℝ) ^ f / f.factorial ≤ Real.exp n := Real.pow_div_factorial_le_exp _ (by positivity) f
  have hsecond : (n : ℝ) ^ a / a.factorial ≤ Real.exp n := Real.pow_div_factorial_le_exp _ (by positivity) a
  have hexp : Real.exp 2 ^ n = Real.exp n * Real.exp n := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    ring_nf
  calc ((f.factorial : ℝ))⁻¹ * ((n * √(n : ℝ)) ^ a / a.factorial)
      = ((f.factorial : ℝ))⁻¹ * ((n : ℝ) ^ a / a.factorial) * √(n : ℝ) ^ a := by rw [mul_pow]; ring
    _ ≤ ((f.factorial : ℝ))⁻¹ * ((n : ℝ) ^ a / a.factorial) *
          ((n : ℝ) ^ f * (1 + n : ℝ) ^ (2 * K) * (√(n : ℝ) ^ n)⁻¹) := by gcongr
    _ = ((n : ℝ) ^ f / f.factorial) * ((n : ℝ) ^ a / a.factorial) *
          ((1 + n : ℝ) ^ (2 * K) * (√(n : ℝ) ^ n)⁻¹) := by ring
    _ ≤ Real.exp n * Real.exp n * ((1 + n : ℝ) ^ (2 * K) * (√(n : ℝ) ^ n)⁻¹) := by gcongr
    _ = _ := by rw [hexp]; ring

/-- All factors of one slab. -/
lemma slab_term_le {K f n a e N : ℕ} {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hf : f ≤ n) (hn : n ≤ f + K) (hN : n ≤ N)
    (he : e ≤ n + K) (ha : a ≤ e) :
    ((f.factorial : ℝ))⁻¹ *
        ((e.choose a : ℝ) * (2 * (n : ℝ) ^ 2) ^ (e - a) * ((n * √(n : ℝ)) * ℓ) ^ a / a.factorial) ≤
      (2 * Real.exp 2) ^ n * 2 ^ K * (1 + N : ℝ) ^ (2 * K) * (2 * (1 + N : ℝ) ^ 2) ^ (e - a) * ℓ ^ a *
        (√(n : ℝ) ^ n)⁻¹ := by
  have hpos := sqrt_pow_self_pos n
  have hNreal : (n : ℝ) ≤ N := by exact_mod_cast hN
  have hchoose : (e.choose a : ℝ) ≤ 2 ^ (n + K) := by
    calc (e.choose a : ℝ) ≤ 2 ^ e := by exact_mod_cast Nat.choose_le_two_pow e a
      _ ≤ 2 ^ (n + K) := pow_le_pow_right₀ (by norm_num) he
  calc ((f.factorial : ℝ))⁻¹ *
        ((e.choose a : ℝ) * (2 * (n : ℝ) ^ 2) ^ (e - a) * ((n * √(n : ℝ)) * ℓ) ^ a / a.factorial)
      = (e.choose a : ℝ) * (2 * (n : ℝ) ^ 2) ^ (e - a) * ℓ ^ a *
          (((f.factorial : ℝ))⁻¹ * ((n * √(n : ℝ)) ^ a / a.factorial)) := by
        rw [mul_pow _ ℓ]; ring
    _ ≤ 2 ^ (n + K) * (2 * (1 + N : ℝ) ^ 2) ^ (e - a) * ℓ ^ a *
          (Real.exp 2 ^ n * (1 + N : ℝ) ^ (2 * K) * (√(n : ℝ) ^ n)⁻¹) := by
        have hfac := factorial_mul_le (K := K) hf hn (ha.trans he)
        have hstep : Real.exp 2 ^ n * (1 + n : ℝ) ^ (2 * K) * (√(n : ℝ) ^ n)⁻¹ ≤
            Real.exp 2 ^ n * (1 + N : ℝ) ^ (2 * K) * (√(n : ℝ) ^ n)⁻¹ := by gcongr
        have hbase : 2 * (n : ℝ) ^ 2 ≤ 2 * (1 + N : ℝ) ^ 2 := by
          gcongr
          linarith
        have hleft : (e.choose a : ℝ) * (2 * (n : ℝ) ^ 2) ^ (e - a) * ℓ ^ a ≤
            2 ^ (n + K) * (2 * (1 + N : ℝ) ^ 2) ^ (e - a) * ℓ ^ a := by gcongr
        exact mul_le_mul hleft (hfac.trans hstep) (by positivity) (by positivity)
    _ = _ := by rw [mul_pow 2 (Real.exp 2), pow_add]; ring

/-! ### All slabs -/

/-- The number of the redundant contacts is bounded. -/
lemma sum_sub_le {L K K' s : ℕ} {n e a : Fin L → ℕ} (he : ∀ i, e i ≤ n i + K) (ha : ∀ i, a i ≤ e i)
    (hsum : ∑ i, a i = s) (hs : ∑ i, n i ≤ s + K') : ∑ i, (e i - a i) ≤ K' + K * L := by
  have hsplit : ∑ i, (e i - a i) + ∑ i, a i = ∑ i, e i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (ha i)
  have htotal : ∑ i, e i ≤ ∑ i, n i + K * L := by
    calc ∑ i, e i ≤ ∑ i, (n i + K) := Finset.sum_le_sum fun i _ => he i
      _ = ∑ i, n i + K * L := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm L K]
  omega

/-- The bound of one summand of `mergerSum` together with the factorials of the fresh lines. It does not depend on the
numbers of the contacts and mergers. -/
noncomputable def termBound {L : ℕ} (n : Fin L → ℕ) (K K' s : ℕ) (ℓ : ℝ) : ℝ :=
  (2 * Real.exp 2) ^ (∑ i, n i) * (2 ^ K) ^ L * ((1 + (∑ i, n i : ℕ) : ℝ) ^ (2 * K)) ^ L *
    (2 * (1 + (∑ i, n i : ℕ) : ℝ) ^ 2) ^ (K' + K * L) * ℓ ^ s * (∏ i, √(n i : ℝ) ^ n i)⁻¹

lemma prod_term_le {L K K' s : ℕ} {ℓ : ℝ} {f n e a : Fin L → ℕ} (hℓ : 0 ≤ ℓ) (hf : ∀ i, f i ≤ n i)
    (hn : ∀ i, n i ≤ f i + K) (he : ∀ i, e i ≤ n i + K) (ha : ∀ i, a i ≤ e i) (hsum : ∑ i, a i = s)
    (hs : ∑ i, n i ≤ s + K') :
    (∏ i, ((f i).factorial : ℝ))⁻¹ *
        ∏ i, ((e i).choose (a i) : ℝ) * (2 * (n i : ℝ) ^ 2) ^ (e i - a i) * ((n i * √(n i)) * ℓ) ^ a i /
          (a i).factorial ≤ termBound n K K' s ℓ := by
  have hsingle : ∀ i, n i ≤ ∑ i, n i := fun i => Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hprodpos : 0 < ∏ i, √(n i : ℝ) ^ n i := Finset.prod_pos fun i _ => sqrt_pow_self_pos (n i)
  have hbase : (1 : ℝ) ≤ 2 * (1 + (∑ i, n i : ℕ) : ℝ) ^ 2 := by
    have hnonneg : (0 : ℝ) ≤ (∑ i, n i : ℕ) := Nat.cast_nonneg _
    nlinarith
  rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  calc _ ≤ ∏ i, (2 * Real.exp 2) ^ n i * 2 ^ K * (1 + (∑ i, n i : ℕ) : ℝ) ^ (2 * K) *
          (2 * (1 + (∑ i, n i : ℕ) : ℝ) ^ 2) ^ (e i - a i) * ℓ ^ a i * (√(n i : ℝ) ^ n i)⁻¹ := by
        refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
        exact slab_term_le hℓ (hf i) (hn i) (hsingle i) (he i) (ha i)
    _ = (2 * Real.exp 2) ^ (∑ i, n i) * (2 ^ K) ^ L * ((1 + (∑ i, n i : ℕ) : ℝ) ^ (2 * K)) ^ L *
          (2 * (1 + (∑ i, n i : ℕ) : ℝ) ^ 2) ^ (∑ i, (e i - a i)) * ℓ ^ s * (∏ i, √(n i : ℝ) ^ n i)⁻¹ := by
        simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Finset.prod_inv_distrib]
        simp only [Finset.prod_pow_eq_pow_sum, hsum]
    _ ≤ termBound n K K' s ℓ := by
        unfold termBound
        gcongr
        exact sum_sub_le he ha hsum hs

lemma termBound_nonneg {L : ℕ} (n : Fin L → ℕ) (K K' s : ℕ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) : 0 ≤ termBound n K K' s ℓ := by
  have hprodpos : 0 < ∏ i, √(n i : ℝ) ^ n i := Finset.prod_pos fun i _ => sqrt_pow_self_pos (n i)
  unfold termBound
  positivity

/-- The number of the choices of the contacts, and of the mergers, is polynomial. -/
lemma card_choices_le {L K : ℕ} {n e : Fin L → ℕ} (he : ∀ i, e i ≤ n i + K + 1) :
    ((Fintype.piFinset fun i => Finset.range (e i)).card : ℝ) ≤ ((1 + K : ℝ) * (1 + (∑ i, n i : ℕ))) ^ L := by
  rw [Fintype.card_piFinset]
  simp only [Finset.card_range]
  push_cast
  have hfactor : ∀ i, (e i : ℝ) ≤ (1 + K : ℝ) * (1 + (∑ i, n i : ℕ)) := by
    intro i
    have hsingle : n i ≤ ∑ i, n i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have hnat : e i ≤ (1 + K) * (1 + ∑ i, n i) := by nlinarith [he i, Nat.zero_le (K * ∑ i, n i)]
    exact_mod_cast hnat
  calc ∏ i, (e i : ℝ) ≤ ∏ _i : Fin L, (1 + K : ℝ) * (1 + (∑ i, n i : ℕ)) :=
        Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) fun i _ => hfactor i
    _ = _ := by simp

/-- The sum over the contacts and mergers. -/
lemma factorial_mul_mergerSum_le {L K K' s : ℕ} {ℓ : ℝ} {f n : Fin L → ℕ} (hℓ : 0 ≤ ℓ) (hf : ∀ i, f i ≤ n i)
    (hn : ∀ i, n i ≤ f i + K) (hs : ∑ i, n i ≤ s + K') :
    (∏ i, ((f i).factorial : ℝ))⁻¹ * mergerSum n K s ℓ ≤
      ((1 + K : ℝ) * (1 + (∑ i, n i : ℕ))) ^ L * (((1 + K : ℝ) * (1 + (∑ i, n i : ℕ))) ^ L * termBound n K K' s ℓ) := by
  have hbound := termBound_nonneg n K K' s hℓ
  unfold mergerSum
  rw [Finset.mul_sum]
  have hinner : ∀ e ∈ Fintype.piFinset fun i => Finset.range (n i + K + 1),
      (∏ i, ((f i).factorial : ℝ))⁻¹ *
        ∑ a ∈ (Fintype.piFinset fun i => Finset.range (e i + 1)) with ∑ i, a i = s,
          ∏ i, ((e i).choose (a i) : ℝ) * (2 * (n i : ℝ) ^ 2) ^ (e i - a i) * ((n i * √(n i)) * ℓ) ^ a i /
            (a i).factorial ≤
        ((1 + K : ℝ) * (1 + (∑ i, n i : ℕ))) ^ L * termBound n K K' s ℓ := by
    intro e hemem
    have he : ∀ i, e i ≤ n i + K := fun i =>
      Nat.lt_succ_iff.1 (Finset.mem_range.1 (Fintype.mem_piFinset.1 hemem i))
    rw [Finset.mul_sum]
    refine (Finset.sum_le_card_nsmul _ _ (termBound n K K' s ℓ) fun a hamem => ?_).trans ?_
    · obtain ⟨hamem, hsum⟩ := Finset.mem_filter.1 hamem
      have ha : ∀ i, a i ≤ e i := fun i =>
        Nat.lt_succ_iff.1 (Finset.mem_range.1 (Fintype.mem_piFinset.1 hamem i))
      exact prod_term_le hℓ hf hn he ha hsum hs
    · rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ hbound
      refine le_trans ?_ (card_choices_le (K := K) (n := n) (e := fun i => e i + 1) fun i => Nat.succ_le_succ (he i))
      exact_mod_cast Finset.card_filter_le _ _
  refine (Finset.sum_le_card_nsmul _ _ _ hinner).trans ?_
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact card_choices_le fun i => le_rfl

/-! ### The entropy of the slabs -/

/-- `N^N ≤ L^N ∏ n_i^{n_i}` for `N = ∑ n_i`. -/
lemma sum_pow_sum_le {L : ℕ} (n : Fin L → ℕ) :
    ((∑ i, n i : ℕ) : ℝ) ^ (∑ i, n i) ≤ (L : ℝ) ^ (∑ i, n i) * ∏ i, (n i : ℝ) ^ n i := by
  rcases Nat.eq_zero_or_pos (∑ i, n i) with hzero | hpos
  · have hall : ∀ i, n i = 0 := fun i => (Finset.sum_eq_zero_iff.1 hzero) i (Finset.mem_univ i)
    simp [hall]
  · set N := ∑ i, n i with hNdef
    have hNreal : (0 : ℝ) < N := by exact_mod_cast hpos
    have hcast : ∑ i, (n i : ℝ) = N := by rw [hNdef]; push_cast; rfl
    have hprodpos : 0 < ∏ i, (n i : ℝ) ^ n i := by
      refine Finset.prod_pos fun i _ => ?_
      rcases Nat.eq_zero_or_pos (n i) with hi | hi
      · simp [hi]
      · positivity
    have hmean := Real.geom_mean_le_arith_mean Finset.univ (fun i => (n i : ℝ)) (fun i => ((n i : ℝ))⁻¹)
      (fun i _ => Nat.cast_nonneg _) (by rw [hcast]; exact hNreal) fun i _ => by positivity
    rw [hcast] at hmean
    have hsum : ∑ i, (n i : ℝ) * ((n i : ℝ))⁻¹ ≤ L := by
      calc ∑ i, (n i : ℝ) * ((n i : ℝ))⁻¹ ≤ ∑ _i : Fin L, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ => mul_inv_le_one
        _ = L := by simp
    have hprod : ∏ i, ((n i : ℝ))⁻¹ ^ ((n i : ℕ) : ℝ) = (∏ i, (n i : ℝ) ^ n i)⁻¹ := by
      rw [← Finset.prod_inv_distrib]
      exact Finset.prod_congr rfl fun i _ => by rw [Real.rpow_natCast, inv_pow]
    rw [hprod] at hmean
    have hroot : ((∏ i, (n i : ℝ) ^ n i)⁻¹ ^ ((N : ℝ))⁻¹) ^ N ≤ ((L : ℝ) / N) ^ N :=
      pow_le_pow_left₀ (by positivity) (hmean.trans (by gcongr)) N
    rw [Real.rpow_inv_natCast_pow (by positivity) hpos.ne', div_pow, inv_eq_one_div,
      div_le_div_iff₀ hprodpos (by positivity), one_mul] at hroot
    exact hroot

lemma sqrt_sum_pow_sum_le {L : ℕ} (n : Fin L → ℕ) :
    √((∑ i, n i : ℕ) : ℝ) ^ (∑ i, n i) * (∏ i, √(n i : ℝ) ^ n i)⁻¹ ≤ √(L : ℝ) ^ (∑ i, n i) := by
  have hprodpos : 0 < ∏ i, √(n i : ℝ) ^ n i := Finset.prod_pos fun i _ => sqrt_pow_self_pos (n i)
  rw [← div_eq_mul_inv, div_le_iff₀ hprodpos]
  refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
  have hsquare : ∀ (x : ℝ) (m : ℕ), 0 ≤ x → (√x ^ m) ^ 2 = x ^ m := fun x m hx => by
    rw [← pow_mul, mul_comm m 2, pow_mul, Real.sq_sqrt hx]
  rw [mul_pow, hsquare _ _ (Nat.cast_nonneg _), hsquare _ _ (Nat.cast_nonneg _), ← Finset.prod_pow]
  rw [Finset.prod_congr rfl fun i _ => hsquare (n i : ℝ) (n i) (Nat.cast_nonneg _)]
  exact sum_pow_sum_le n

/-! ### The energy factor -/

lemma sqrt_add_pow_le (N m : ℕ) : √(1 + N + m : ℝ) ^ N ≤ Real.exp (1 + m) * √(N : ℝ) ^ N := by
  rcases Nat.eq_zero_or_pos N with rfl | hpos
  · have hexp : (1 : ℝ) ≤ Real.exp (1 + m) := Real.one_le_exp (by positivity)
    simpa using hexp
  · have hNreal : (0 : ℝ) < N := by exact_mod_cast hpos
    have hbase : (1 + N + m : ℝ) ≤ N * Real.exp ((1 + m) / N) ^ 2 := by
      have hexp : 1 + (1 + m : ℝ) / N ≤ Real.exp ((1 + m) / N) := by
        linarith [Real.add_one_le_exp ((1 + m : ℝ) / N)]
      have hge : (1 : ℝ) ≤ Real.exp ((1 + m) / N) := Real.one_le_exp (by positivity)
      calc (1 + N + m : ℝ) = N * (1 + (1 + m) / N) := by field_simp; ring
        _ ≤ N * Real.exp ((1 + m) / N) ^ 2 := by
          gcongr
          nlinarith
    have hroot : √(1 + N + m : ℝ) ≤ √(N : ℝ) * Real.exp ((1 + m) / N) := by
      calc √(1 + N + m : ℝ) ≤ √(N * Real.exp ((1 + m) / N) ^ 2) := Real.sqrt_le_sqrt hbase
        _ = √(N : ℝ) * Real.exp ((1 + m) / N) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (Real.exp_pos _).le]
    calc √(1 + N + m : ℝ) ^ N ≤ (√(N : ℝ) * Real.exp ((1 + m) / N)) ^ N := by gcongr
      _ = Real.exp (1 + m) * √(N : ℝ) ^ N := by
        rw [mul_pow, ← Real.exp_nat_mul, mul_div_cancel₀ _ hNreal.ne', mul_comm]

lemma rpow_half_eq (s : ℕ) : (1 + s : ℝ) ^ ((s : ℝ) / 2) = √(1 + s : ℝ) ^ s := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  congr 1
  ring

lemma energy_factor_le {N m s : ℕ} (hs : s ≤ N + m) :
    (1 + s : ℝ) ^ ((s : ℝ) / 2) ≤
      Real.exp (1 + m) * ((1 + m : ℝ) * (1 + N)) ^ m * √(N : ℝ) ^ N := by
  have hsreal : (s : ℝ) ≤ N + m := by exact_mod_cast hs
  have hone : (1 : ℝ) ≤ 1 + N + m := by
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    linarith
  have hroot : √(1 + N + m : ℝ) ≤ (1 + m : ℝ) * (1 + N) := by
    calc √(1 + N + m : ℝ) ≤ 1 + N + m := Real.sqrt_le_self_iff.2 (Or.inr hone)
      _ ≤ (1 + m : ℝ) * (1 + N) := by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (Nat.cast_nonneg (α := ℝ) m)]
  rw [rpow_half_eq]
  calc √(1 + s : ℝ) ^ s ≤ √(1 + N + m : ℝ) ^ s :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (by linarith)) s
    _ ≤ √(1 + N + m : ℝ) ^ (N + m) := pow_le_pow_right₀ (Real.one_le_sqrt.2 hone) hs
    _ = √(1 + N + m : ℝ) ^ N * √(1 + N + m : ℝ) ^ m := pow_add _ _ _
    _ ≤ (Real.exp (1 + m) * √(N : ℝ) ^ N) * ((1 + m : ℝ) * (1 + N)) ^ m := by
        gcongr
        exact sqrt_add_pow_le N m
    _ = _ := by ring

/-! ### The base -/

lemma pow_le_of_near {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ' : ℓ ≤ 1) {N s m : ℕ} (hs : N ≤ s + m) :
    ℓ ^ s ≤ (ℓ ^ m)⁻¹ * ℓ ^ N := by
  rw [inv_mul_eq_div, le_div_iff₀ (by positivity), ← pow_add]
  exact pow_le_pow_of_le_one hℓ.le hℓ' hs

/-- For many slabs the slabs are short and the base is at most `1/2`. -/
lemma eventually_base_le (c T : ℝ) :
    ∀ᶠ L : ℕ in atTop, 0 < L ∧ 2 * (T / L) ≤ 1 ∧ c * (2 * Real.exp 2) * (2 * (T / L)) * √(L : ℝ) ≤ 1 / 2 := by
  filter_upwards [eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * T),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop ((8 * c * Real.exp 2 * T) ^ 2)] with L hpos hshort hlong
  have hL : (0 : ℝ) < L := by exact_mod_cast hpos
  have hroot : 0 < √(L : ℝ) := Real.sqrt_pos.2 hL
  have hlower : 8 * c * Real.exp 2 * T ≤ √(L : ℝ) := Real.le_sqrt_of_sq_le hlong
  refine ⟨hpos, ?_, ?_⟩
  · rw [← mul_div_assoc, div_le_one hL]
    exact hshort
  · have hquot : √(L : ℝ) / L = 1 / √(L : ℝ) := by
      rw [div_eq_div_iff hL.ne' hroot.ne', one_mul, Real.mul_self_sqrt hL.le]
    calc c * (2 * Real.exp 2) * (2 * (T / L)) * √(L : ℝ) = 4 * c * Real.exp 2 * T * (√(L : ℝ) / L) := by ring
      _ = 4 * c * Real.exp 2 * T / √(L : ℝ) := by rw [hquot]; ring
      _ ≤ 1 / 2 := by
        rw [div_le_iff₀ hroot]
        linarith

/-! ### The estimate for fixed slabs -/

/-- The constant of the majorant. -/
noncomputable def seriesConst (L K K' : ℕ) (ℓ : ℝ) : ℝ :=
  Real.exp (1 + K') * (1 + K' : ℝ) ^ K' * ((1 + K : ℝ) ^ L) ^ 2 * (2 ^ K) ^ L * 2 ^ (K' + K * L) * (ℓ ^ K')⁻¹

/-- The power of the majorant. -/
def seriesPower (L K K' j : ℕ) : ℕ := j + K' + 2 * L + 2 * K * L + 2 * (K' + K * L)

lemma seriesConst_nonneg (L K K' : ℕ) {ℓ : ℝ} (hℓ : 0 < ℓ) : 0 ≤ seriesConst L K K' ℓ := by
  unfold seriesConst
  positivity

/-- All factors in terms of the total number `N` of the lines. -/
lemma weight_le_total {L K K' j s : ℕ} {c ℓ : ℝ} {f n : Fin L → ℕ} (hc : 0 ≤ c) (hℓ : 0 < ℓ) (hℓ' : ℓ ≤ 1)
    (hf : ∀ i, f i ≤ n i) (hn : ∀ i, n i ≤ f i + K) (hsn : s ≤ ∑ i, n i + K') (hs : ∑ i, n i ≤ s + K') :
    (∏ i, ((f i).factorial : ℝ))⁻¹ * ((1 + (∑ i, n i : ℕ) : ℝ) ^ j *
        (c ^ (∑ i, n i) * (1 + s : ℝ) ^ ((s : ℝ) / 2) * mergerSum n K s ℓ)) ≤
      seriesConst L K K' ℓ * (1 + (∑ i, n i : ℕ) : ℝ) ^ seriesPower L K K' j *
        (c * (2 * Real.exp 2) * ℓ * √(L : ℝ)) ^ (∑ i, n i) := by
  have hprodpos : 0 < ∏ i, √(n i : ℝ) ^ n i := Finset.prod_pos fun i _ => sqrt_pow_self_pos (n i)
  have hbound := termBound_nonneg n K K' s hℓ.le
  have hmerger := factorial_mul_mergerSum_le hℓ.le hf hn hs
  have henergy := energy_factor_le hsn
  have hentropy := sqrt_sum_pow_sum_le n
  have hnear := pow_le_of_near hℓ hℓ' hs
  unfold termBound at hmerger
  set N := ∑ i, n i with hNdef
  set P : ℝ := 1 + (N : ℝ) with hP
  set R : ℝ := ∏ i, √(n i : ℝ) ^ n i with hR
  have hPpos : 0 < P := by positivity
  calc (∏ i, ((f i).factorial : ℝ))⁻¹ * (P ^ j * (c ^ N * (1 + s : ℝ) ^ ((s : ℝ) / 2) * mergerSum n K s ℓ))
      = P ^ j * c ^ N * ((1 + s : ℝ) ^ ((s : ℝ) / 2) *
          ((∏ i, ((f i).factorial : ℝ))⁻¹ * mergerSum n K s ℓ)) := by ring
    _ ≤ P ^ j * c ^ N * ((Real.exp (1 + K') * ((1 + K' : ℝ) * P) ^ K' * √(N : ℝ) ^ N) *
          (((1 + K : ℝ) * P) ^ L * (((1 + K : ℝ) * P) ^ L * ((2 * Real.exp 2) ^ N * (2 ^ K) ^ L *
            (P ^ (2 * K)) ^ L * (2 * P ^ 2) ^ (K' + K * L) * ℓ ^ s * R⁻¹)))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact (mul_le_mul_of_nonneg_left hmerger (by positivity)).trans
          (mul_le_mul_of_nonneg_right henergy (by positivity))
    _ = P ^ j * c ^ N * (Real.exp (1 + K') * ((1 + K' : ℝ) * P) ^ K' *
          (((1 + K : ℝ) * P) ^ L * (((1 + K : ℝ) * P) ^ L * ((2 * Real.exp 2) ^ N * (2 ^ K) ^ L *
            (P ^ (2 * K)) ^ L * (2 * P ^ 2) ^ (K' + K * L))))) * (ℓ ^ s * (√(N : ℝ) ^ N * R⁻¹)) := by ring
    _ ≤ P ^ j * c ^ N * (Real.exp (1 + K') * ((1 + K' : ℝ) * P) ^ K' *
          (((1 + K : ℝ) * P) ^ L * (((1 + K : ℝ) * P) ^ L * ((2 * Real.exp 2) ^ N * (2 ^ K) ^ L *
            (P ^ (2 * K)) ^ L * (2 * P ^ 2) ^ (K' + K * L))))) *
              (((ℓ ^ K')⁻¹ * ℓ ^ N) * √(L : ℝ) ^ N) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul hnear hentropy (by positivity) (by positivity)
    _ = _ := by
        unfold seriesConst seriesPower
        simp only [mul_pow, pow_add, ← pow_mul]
        ring

/-- The total number of the lines in terms of the numbers of the fresh lines. -/
lemma one_add_total_le {L K : ℕ} {f n : Fin L → ℕ} (hn : ∀ i, n i ≤ f i + K) :
    (1 + (∑ i, n i : ℕ) : ℝ) ≤ (1 + K * L : ℝ) * (1 + ∑ i, (f i : ℝ)) := by
  have hnat : ∑ i, n i ≤ ∑ i, f i + K * L := by
    calc ∑ i, n i ≤ ∑ i, (f i + K) := Finset.sum_le_sum fun i _ => hn i
      _ = ∑ i, f i + K * L := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm L K]
  have hreal : ((∑ i, n i : ℕ) : ℝ) ≤ ∑ i, (f i : ℝ) + K * L := by exact_mod_cast hnat
  have hfresh : 0 ≤ ∑ i, (f i : ℝ) := Finset.sum_nonneg fun i _ => Nat.cast_nonneg _
  have hKL : (0 : ℝ) ≤ K * L := by positivity
  nlinarith [mul_nonneg hKL hfresh]

/-! ### The geometric series -/

/-- One factor of the majorant of the geometric series. -/
noncomputable def geomWeight (k m : ℕ) : ℝ := (1 + m : ℝ) ^ k * (1 / 2) ^ m

lemma geomWeight_nonneg (k m : ℕ) : 0 ≤ geomWeight k m := by
  unfold geomWeight
  positivity

lemma summable_geomWeight (k : ℕ) : Summable (geomWeight k) := by
  have hseries : Summable fun m : ℕ => (m : ℝ) ^ k * (1 / 2 : ℝ) ^ m :=
    summable_pow_mul_geometric_of_norm_lt_one k (by norm_num)
  refine (((summable_nat_add_iff 1).2 hseries).mul_left 2).congr fun m => ?_
  unfold geomWeight
  push_cast
  ring

lemma one_add_sum_le_prod {L : ℕ} (f : Fin L → ℕ) : 1 + ∑ i, (f i : ℝ) ≤ ∏ i, (1 + f i : ℝ) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Fin.sum_univ_succ, Fin.prod_univ_succ]
    have htail := ih fun i => f i.succ
    have hsum : 0 ≤ ∑ i : Fin L, (f i.succ : ℝ) := Finset.sum_nonneg fun i _ => Nat.cast_nonneg _
    have hhead : (0 : ℝ) ≤ f 0 := Nat.cast_nonneg _
    calc 1 + ((f 0 : ℝ) + ∑ i : Fin L, (f i.succ : ℝ)) ≤ (1 + f 0 : ℝ) * (1 + ∑ i : Fin L, (f i.succ : ℝ)) := by
          nlinarith [mul_nonneg hhead hsum]
      _ ≤ (1 + f 0 : ℝ) * ∏ i : Fin L, (1 + f i.succ : ℝ) := by gcongr

lemma geometric_le_prod {L : ℕ} (k : ℕ) (f : Fin L → ℕ) :
    (1 + ∑ i, (f i : ℝ)) ^ k * (1 / 2) ^ (∑ i, f i) ≤ ∏ i, geomWeight k (f i) := by
  unfold geomWeight
  rw [Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_pow_eq_pow_sum]
  have hsum : 0 ≤ ∑ i, (f i : ℝ) := Finset.sum_nonneg fun i _ => Nat.cast_nonneg _
  gcongr
  exact one_add_sum_le_prod f

lemma tsum_prod_eq_pow (g : ℕ → ℝ≥0∞) (L : ℕ) : ∑' f : Fin L → ℕ, ∏ i, g (f i) = (∑' m, g m) ^ L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [← (Fin.consEquiv fun _ => ℕ).tsum_eq, ENNReal.tsum_prod', pow_succ', ← ENNReal.tsum_mul_right]
    refine tsum_congr fun m => ?_
    rw [← ih, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun f => ?_
    simp [Fin.consEquiv, Fin.prod_univ_succ]

end SeriesAux

open SeriesAux

/-- **The summable majorant.** `f` are the numbers of the fresh lines, `n` the numbers of the lines, `s` the number of the
mergers. The slabs have the length `2 T / L`. `L` depends on `c` and `T` only. -/
theorem exists_series_bound {c T : ℝ} (hc : 1 ≤ c) (hT : 0 < T) :
    ∀ᶠ L : ℕ in atTop, ∀ K K' j : ℕ, ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ (f n : Fin L → ℕ) (s : ℕ),
      (∀ i, f i ≤ n i) → (∀ i, n i ≤ f i + K) → s ≤ ∑ i, n i + K' → ∑ i, n i ≤ s + K' →
        (∏ i, ((f i).factorial : ℝ))⁻¹ * ((1 + ∑ i, (n i : ℝ)) ^ j *
          (c ^ (∑ i, n i) * (1 + s : ℝ) ^ ((s : ℝ) / 2) * mergerSum n K s (2 * (T / L)))) ≤
          C * (1 + ∑ i, (f i : ℝ)) ^ k * (1 / 2) ^ (∑ i, f i) := by
  filter_upwards [eventually_base_le c T] with L ⟨hpos, hshort, hbase⟩ K K' j
  have hL : (0 : ℝ) < L := by exact_mod_cast hpos
  have hℓ : 0 < 2 * (T / L) := by positivity
  have hconst := seriesConst_nonneg L K K' hℓ
  refine ⟨seriesConst L K K' (2 * (T / L)) * (1 + K * L : ℝ) ^ seriesPower L K K' j, seriesPower L K K' j,
    by positivity, fun f n s hf hn hsn hs => ?_⟩
  have hfresh : 0 ≤ ∑ i, (f i : ℝ) := Finset.sum_nonneg fun i _ => Nat.cast_nonneg _
  have htotal := weight_le_total (j := j) (zero_le_one.trans hc) hℓ hshort hf hn hsn hs
  rw [← Nat.cast_sum]
  refine htotal.trans ?_
  calc seriesConst L K K' (2 * (T / L)) * (1 + (∑ i, n i : ℕ) : ℝ) ^ seriesPower L K K' j *
        (c * (2 * Real.exp 2) * (2 * (T / L)) * √(L : ℝ)) ^ (∑ i, n i)
      ≤ seriesConst L K K' (2 * (T / L)) * ((1 + K * L : ℝ) * (1 + ∑ i, (f i : ℝ))) ^ seriesPower L K K' j *
          (1 / 2) ^ (∑ i, f i) := by
        have hpow : (c * (2 * Real.exp 2) * (2 * (T / L)) * √(L : ℝ)) ^ (∑ i, n i) ≤ (1 / 2 : ℝ) ^ (∑ i, f i) :=
          (pow_le_pow_left₀ (by positivity) hbase _).trans
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Finset.sum_le_sum fun i _ => hf i))
        have hpoly := pow_le_pow_left₀ (by positivity) (one_add_total_le hn) (seriesPower L K K' j)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hpoly hconst) hpow (by positivity) (by positivity)
    _ = _ := by rw [mul_pow]; ring

/-- The geometric series with a polynomial factor. -/
theorem tsum_geometric_ne_top (L k : ℕ) :
    ∑' f : Fin L → ℕ, ENNReal.ofReal ((1 + ∑ i, (f i : ℝ)) ^ k * (1 / 2) ^ (∑ i, f i)) ≠ ∞ := by
  have hbound : ∑' f : Fin L → ℕ, ENNReal.ofReal ((1 + ∑ i, (f i : ℝ)) ^ k * (1 / 2) ^ (∑ i, f i)) ≤
      (∑' m, ENNReal.ofReal (geomWeight k m)) ^ L := by
    rw [← tsum_prod_eq_pow]
    refine ENNReal.tsum_le_tsum fun f => ?_
    rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => geomWeight_nonneg k (f i)]
    exact ENNReal.ofReal_le_ofReal (geometric_le_prod k f)
  exact ne_top_of_le_ne_top (ENNReal.pow_ne_top (summable_geomWeight k).tsum_ofReal_ne_top) hbound

end HardSphereFluctuations.Proofs.Kinetic
