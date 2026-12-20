-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.CoreSpaces
public import HardSphereFluctuations.Defs.PaperInterfaces
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace HardSphereFluctuations.Proofs

open scoped BigOperators
open Filter Topology MeasureTheory

theorem dhm_v4_connection_count_threshold_proof
    (δ B κ m S : ℝ)
    (hδ : 0 < δ) (hB : 0 ≤ B) (hκ : (3 / 20 : ℝ) < κ)
    (hm : 2 * (100000 + 100 / δ) * (1 + 2 * B) * κ < m)
    (hS : S ≤ (1 + 2 * B) * κ) :
    (6 / 5 : ℝ) < 8 * (1 + 2 * B) * κ ∧
    8 * (1 + 2 * B) * κ ≤ 10 * (1 + 2 * B) * κ - 2 * S ∧
    10 * (1 + 2 * B) * κ - 2 * S < δ * ((m / 2 - 100000 * S) / 10) - 2 * S := by
  have h1 : (6 / 5 : ℝ) < 8 * (1 + 2 * B) * κ := by nlinarith
  have h2 : 8 * (1 + 2 * B) * κ ≤ 10 * (1 + 2 * B) * κ - 2 * S := by linarith
  have h3 : (100 / δ) * (1 + 2 * B) * κ < m / 2 - 100000 * S := by nlinarith
  have h4 : 10 * (1 + 2 * B) * κ < δ * ((m / 2 - 100000 * S) / 10) := by
    have hmul := mul_lt_mul_of_pos_left h3 (div_pos hδ (by norm_num : (0 : ℝ) < 10))
    have hsimp : (δ / 10) * ((100 / δ) * (1 + 2 * B) * κ) = 10 * (1 + 2 * B) * κ := by
      field_simp [ne_of_gt hδ]
      ring
    have hrhs : (δ / 10) * (m / 2 - 100000 * S) = δ * ((m / 2 - 100000 * S) / 10) := by ring
    linarith
  exact ⟨h1, h2, by linarith⟩

theorem dhm_v4_gaussian_exponent_allocation_proof
    (β L E_in E_out E_rem : ℝ)
    (hβ : 0 < β) (hL : 0 < L)
    (hOut : E_out ≤ E_in) (hRem : E_rem ≤ E_in) :
    0 < β / (80 * L) ∧
    (β / (80 * L)) * E_out + (β / (80 * L)) * E_rem ≤ (β / (40 * L)) * E_in := by
  have hpos : 0 < β / (80 * L) := by positivity
  refine ⟨hpos, ?_⟩
  have hsum : (β / (80 * L)) * E_out + (β / (80 * L)) * E_rem ≤
      (β / (80 * L)) * E_in + (β / (80 * L)) * E_in := by
    nlinarith
  have heq : (β / (80 * L)) * E_in + (β / (80 * L)) * E_in = (β / (40 * L)) * E_in := by
    field_simp [ne_of_gt hL]
    ring
  linarith

theorem affine_time_shift_invariance_proof
    (x_j x_k v_j v_k : Vec3) (t s t₀ u w : ℝ) (_huw : u ≤ w) :
    add3 (sub3 x_j (smul3 s v_j)) (smul3 (t + s) v_j) = add3 x_j (smul3 t v_j) ∧
    sub3 (sub3 x_j (smul3 s v_j)) (sub3 x_k (smul3 s v_k)) =
      sub3 (sub3 x_j x_k) (smul3 s (sub3 v_j v_k)) ∧
    normSq3 (sub3 (add3 (sub3 x_j (smul3 s v_j)) (smul3 (t + s) v_j))
                  (add3 (sub3 x_k (smul3 s v_k)) (smul3 (t + s) v_k))) =
      normSq3 (sub3 (add3 x_j (smul3 t v_j)) (add3 x_k (smul3 t v_k))) ∧
    {τ : ℝ | u < t₀ + τ ∧ t₀ + τ ≤ w} = Set.Ioc (u - t₀) (w - t₀) ∧
    (w - t₀) - (u - t₀) = w - u := by
  have hj : add3 (sub3 x_j (smul3 s v_j)) (smul3 (t + s) v_j) = add3 x_j (smul3 t v_j) := by
    funext i; simp [add3, sub3, smul3]; ring
  have hk : add3 (sub3 x_k (smul3 s v_k)) (smul3 (t + s) v_k) = add3 x_k (smul3 t v_k) := by
    funext i; simp [add3, sub3, smul3]; ring
  refine ⟨hj, ?_, ?_, ?_, by ring⟩
  · funext i; simp [sub3, smul3]; ring
  · rw [hj, hk]
  · ext τ
    simp only [Set.mem_Ioc]
    exact ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩,
           fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩

private lemma normSq3_nonneg (v : Vec3) : 0 ≤ normSq3 v := by
  simp only [normSq3, dot3]
  exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (v i))

private lemma cauchy_schwarz_vec3 (a b : Vec3) :
    (dot3 a b) ^ 2 ≤ normSq3 a * normSq3 b := by
  simp only [normSq3, dot3, Fin.sum_univ_three]
  nlinarith [sq_nonneg (a 0 * b 1 - a 1 * b 0),
             sq_nonneg (a 0 * b 2 - a 2 * b 0),
             sq_nonneg (a 1 * b 2 - a 2 * b 1)]

private lemma norm3_sq (v : Vec3) : (norm3 v) ^ 2 = normSq3 v :=
  Real.sq_sqrt (normSq3_nonneg v)

private lemma norm3_sub_le (a b : Vec3) :
    norm3 (sub3 a b) ≤ norm3 a + norm3 b := by
  have ha : 0 ≤ norm3 a := Real.sqrt_nonneg _
  have hb : 0 ≤ norm3 b := Real.sqrt_nonneg _
  have hsq : normSq3 (sub3 a b) ≤ (norm3 a + norm3 b) ^ 2 := by
    have hcs : -(dot3 a b) ≤ norm3 a * norm3 b := by
      have h1 : (dot3 a b) ^ 2 ≤ (norm3 a * norm3 b) ^ 2 := by
        rw [mul_pow, norm3_sq a, norm3_sq b]
        exact cauchy_schwarz_vec3 a b
      have h2 := abs_le_of_sq_le_sq h1 (mul_nonneg ha hb)
      linarith [neg_le_abs (dot3 a b)]
    have hexp : normSq3 (sub3 a b) = normSq3 a - 2 * dot3 a b + normSq3 b := by
      simp only [normSq3, dot3, sub3, Fin.sum_univ_three]; ring
    have hrhs : (norm3 a + norm3 b) ^ 2 = normSq3 a + 2 * (norm3 a * norm3 b) + normSq3 b := by
      rw [add_sq, norm3_sq a, norm3_sq b]
      ring
    linarith
  calc norm3 (sub3 a b) = Real.sqrt (normSq3 (sub3 a b)) := rfl
    _ ≤ Real.sqrt ((norm3 a + norm3 b) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = norm3 a + norm3 b := Real.sqrt_sq (add_nonneg ha hb)

theorem pair_speed_sum_bound_proof
    (n : ℕ) (v : Fin n → Vec3) (P : ℝ)
    (hP : ∑ j : Fin n, normSq3 (v j) ≤ P) :
    (∑ j : Fin n, ∑ k : Fin n, if j < k then norm3 (sub3 (v j) (v k)) else 0) ≤
      (n : ℝ) * Real.sqrt (n : ℝ) * Real.sqrt P := by
  have htri :
      (∑ j : Fin n, ∑ k : Fin n, if j < k then norm3 (sub3 (v j) (v k)) else 0) ≤
      ∑ j : Fin n, ∑ k : Fin n, if j < k then norm3 (v j) + norm3 (v k) else 0 := by
    apply Finset.sum_le_sum; intro j _
    apply Finset.sum_le_sum; intro k _
    split_ifs
    · exact norm3_sub_le (v j) (v k)
    · exact le_rfl
  have hsplit :
      (∑ j : Fin n, ∑ k : Fin n, if j < k then norm3 (v j) + norm3 (v k) else 0) =
      (∑ j : Fin n, ∑ k : Fin n, if j < k then norm3 (v j) else 0) +
      (∑ j : Fin n, ∑ k : Fin n, if j < k then norm3 (v k) else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k _
    split_ifs <;> ring
  have hswap :
      (∑ j : Fin n, ∑ k : Fin n, if j < k then norm3 (v k) else 0) =
      ∑ j : Fin n, ∑ k : Fin n, if k < j then norm3 (v j) else 0 := by
    rw [Finset.sum_comm]
  have hcount :
      (∑ j : Fin n, ∑ k : Fin n, if j < k then norm3 (v j) else 0) +
      (∑ j : Fin n, ∑ k : Fin n, if k < j then norm3 (v j) else 0) ≤
      (n : ℝ) * ∑ j : Fin n, norm3 (v j) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_le_sum; intro j _
    rw [← Finset.sum_add_distrib]
    have hinner :
        (∑ k : Fin n, ((if j < k then norm3 (v j) else 0) + (if k < j then norm3 (v j) else 0))) ≤
        ∑ _k : Fin n, norm3 (v j) := by
      apply Finset.sum_le_sum; intro k _
      by_cases hjk : j < k
      · have hkj : ¬ k < j := not_lt.mpr (le_of_lt hjk)
        simp [hjk, hkj]
      · by_cases hkj : k < j
        · simp [hjk, hkj]
        · simp [hjk, hkj, norm3, Real.sqrt_nonneg]
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hinner
  have hcs_sum : ∑ j : Fin n, norm3 (v j) ≤ Real.sqrt (n : ℝ) * Real.sqrt P := by
    have hsq : (∑ j : Fin n, norm3 (v j)) ^ 2 ≤ (n : ℝ) * P := by
      have h1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := fun j => norm3 (v j))
      simp only [Finset.card_univ, Fintype.card_fin] at h1
      have h2 : ∑ j : Fin n, (norm3 (v j)) ^ 2 = ∑ j : Fin n, normSq3 (v j) := by
        apply Finset.sum_congr rfl; intro j _
        exact norm3_sq (v j)
      rw [h2] at h1
      exact le_trans h1 (mul_le_mul_of_nonneg_left hP (Nat.cast_nonneg n))
    have hnonneg : 0 ≤ ∑ j : Fin n, norm3 (v j) :=
      Finset.sum_nonneg (fun j _ => Real.sqrt_nonneg _)
    calc ∑ j : Fin n, norm3 (v j)
        = Real.sqrt ((∑ j : Fin n, norm3 (v j)) ^ 2) := (Real.sqrt_sq hnonneg).symm
      _ ≤ Real.sqrt ((n : ℝ) * P) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (n : ℝ) * Real.sqrt P := Real.sqrt_mul (Nat.cast_nonneg n) P
  calc (∑ j : Fin n, ∑ k : Fin n, if j < k then norm3 (sub3 (v j) (v k)) else 0)
      ≤ (n : ℝ) * ∑ j : Fin n, norm3 (v j) := by linarith
    _ ≤ (n : ℝ) * (Real.sqrt (n : ℝ) * Real.sqrt P) :=
        mul_le_mul_of_nonneg_left hcs_sum (Nat.cast_nonneg n)
    _ = (n : ℝ) * Real.sqrt (n : ℝ) * Real.sqrt P := by ring

theorem fourth_moment_regime_bound_proof
    (μ c₀ h : ℝ) (hμ : 0 < μ) (hc₀ : 0 < c₀) (hh : c₀ / μ ≤ h) :
    μ⁻¹ ^ 2 * (μ * h + (μ * h) ^ 2) ≤ (1 + c₀⁻¹) * h ^ 2 := by
  have hhpos : 0 < h := lt_of_lt_of_le (div_pos hc₀ hμ) hh
  have h1 : μ⁻¹ ^ 2 * (μ * h + (μ * h) ^ 2) = h / μ + h ^ 2 := by
    field_simp [ne_of_gt hμ]
  have h2 : 1 / μ ≤ h / c₀ := by
    rw [div_le_div_iff₀ hμ hc₀]
    have hmul := mul_le_mul_of_nonneg_right hh (le_of_lt hμ)
    have hsimp : c₀ / μ * μ = c₀ := div_mul_cancel₀ c₀ (ne_of_gt hμ)
    linarith
  have h3 : h / μ ≤ c₀⁻¹ * h ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left h2 (le_of_lt hhpos)
    have hl : h * (1 / μ) = h / μ := by ring
    have hr : h * (h / c₀) = c₀⁻¹ * h ^ 2 := by field_simp [ne_of_gt hc₀]
    linarith
  linarith

private lemma tendsto_rpow_zero_right (α : ℝ) (hα : 0 < α) :
    Tendsto (fun x : ℝ => x ^ α) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hcont : ContinuousAt (fun x : ℝ => x ^ α) 0 :=
    Real.continuousAt_rpow_const 0 α (Or.inr (le_of_lt hα))
  have h0 : (0 : ℝ) ^ α = 0 := Real.zero_rpow (ne_of_gt hα)
  have ht : Tendsto (fun x : ℝ => x ^ α) (nhdsWithin 0 (Set.Ioi 0)) (nhds ((0 : ℝ) ^ α)) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  rwa [h0] at ht

theorem discrepancy_centering_decay_proof
    (η C_E C_p p : ℝ) (hη : 0 < η) (hCE : 0 ≤ C_E) (hCp : 0 ≤ C_p)
    (hp : (1 + η) / η < p)
    (P_E shift : ℝ → ℝ) (ε₀ : ℝ) (hε₀ : 0 < ε₀)
    (hPE : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → 0 ≤ P_E ε ∧ P_E ε ≤ C_E * ε ^ (1 + η))
    (hSh : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      0 ≤ shift ε ∧ shift ε ≤ C_p * ε⁻¹ * (P_E ε) ^ (1 - 1 / p)) :
    Tendsto P_E (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
    Tendsto shift (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hmem : Set.Ioc (0 : ℝ) ε₀ ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    Ioc_mem_nhdsGT hε₀
  have hPE_tendsto : Tendsto P_E (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hupper : Tendsto (fun ε : ℝ => C_E * ε ^ (1 + η)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h := (tendsto_rpow_zero_right (1 + η) (by linarith)).const_mul C_E
      simpa using h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [hmem] with ε hε
      exact (hPE ε hε.1 hε.2).1
    · filter_upwards [hmem] with ε hε
      exact (hPE ε hε.1 hε.2).2
  have hp1 : 1 < p := by
    have h1 : (1 : ℝ) < (1 + η) / η := by
      rw [one_lt_div hη]; linarith
    linarith
  have hq_pos : 0 < 1 - 1 / p := by
    have h1 : 1 / p < 1 := by rw [div_lt_one (by linarith)]; exact hp1
    linarith
  have hexp_pos : 0 < (1 + η) * (1 - 1 / p) - 1 := by
    have hmul : 1 + η < p * η := by
      have := (div_lt_iff₀ hη).mp hp
      linarith
    have hp0 : 0 < p := by linarith
    have hcalc : (1 + η) * (1 - 1 / p) - 1 = (p * η - (1 + η)) / p := by
      field_simp [ne_of_gt hp0]
      ring
    rw [hcalc]
    exact div_pos (by linarith) hp0
  have hSh_tendsto : Tendsto shift (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    set α := (1 + η) * (1 - 1 / p) - 1
    set K := C_p * C_E ^ (1 - 1 / p)
    have hupper : Tendsto (fun ε : ℝ => K * ε ^ α) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h := (tendsto_rpow_zero_right α hexp_pos).const_mul K
      simpa using h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [hmem] with ε hε
      exact (hSh ε hε.1 hε.2).1
    · filter_upwards [hmem] with ε hε
      have hpe := hPE ε hε.1 hε.2
      have hsh := hSh ε hε.1 hε.2
      have hmon : (P_E ε) ^ (1 - 1 / p) ≤ (C_E * ε ^ (1 + η)) ^ (1 - 1 / p) :=
        Real.rpow_le_rpow hpe.1 hpe.2 (le_of_lt hq_pos)
      have hsplit : (C_E * ε ^ (1 + η)) ^ (1 - 1 / p) =
          C_E ^ (1 - 1 / p) * ε ^ ((1 + η) * (1 - 1 / p)) := by
        rw [Real.mul_rpow hCE (le_of_lt (Real.rpow_pos_of_pos hε.1 _)),
            ← Real.rpow_mul (le_of_lt hε.1)]
      have hcomb : C_p * ε⁻¹ * (C_E ^ (1 - 1 / p) * ε ^ ((1 + η) * (1 - 1 / p))) =
          K * ε ^ α := by
        have hr : ε⁻¹ * ε ^ ((1 + η) * (1 - 1 / p)) = ε ^ α := by
          rw [← Real.rpow_neg_one ε, ← Real.rpow_add hε.1]
          congr 1; simp only [α]; ring
        calc C_p * ε⁻¹ * (C_E ^ (1 - 1 / p) * ε ^ ((1 + η) * (1 - 1 / p)))
            = C_p * C_E ^ (1 - 1 / p) * (ε⁻¹ * ε ^ ((1 + η) * (1 - 1 / p))) := by ring
          _ = K * ε ^ α := by rw [hr]
      calc shift ε ≤ C_p * ε⁻¹ * (P_E ε) ^ (1 - 1 / p) := hsh.2
        _ ≤ C_p * ε⁻¹ * (C_E * ε ^ (1 + η)) ^ (1 - 1 / p) :=
            mul_le_mul_of_nonneg_left hmon (mul_nonneg hCp (inv_nonneg.mpr (le_of_lt hε.1)))
        _ = K * ε ^ α := by rw [hsplit, hcomb]
  exact ⟨hPE_tendsto, hSh_tendsto⟩

private lemma sqrt_pow_nat (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    (Real.sqrt x) ^ n = Real.sqrt (x ^ n) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ, ih, ← Real.sqrt_mul (pow_nonneg hx m)]

private lemma summable_mild_series_majorant (A : ℝ) (hA : 0 ≤ A) :
    Summable (fun n : ℕ => A ^ n * (Real.sqrt ((n + 1 : ℕ) : ℝ)) ^ n / (n.factorial : ℝ)) := by
  by_cases hA0 : A = 0
  · subst hA0
    refine summable_of_ne_finset_zero (s := {0}) ?_
    intro n hn
    have hn0 : n ≠ 0 := by simpa using hn
    simp [zero_pow hn0]
  have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
  set c : ℕ → ℝ := fun n => A ^ n * (Real.sqrt ((n + 1 : ℕ) : ℝ)) ^ n / (n.factorial : ℝ)
  have hc_pos : ∀ n : ℕ, 0 < c n := fun n => by
    dsimp [c]
    positivity
  have hratio : ∀ᶠ n : ℕ in atTop, ‖c (n + 1)‖ ≤ (1 / 2 : ℝ) * ‖c n‖ := by
    have hN : ∃ N : ℕ, 4 * A * Real.sqrt (Real.exp 1) ≤ Real.sqrt (N : ℝ) := by
      refine ⟨Nat.ceil ((4 * A * Real.sqrt (Real.exp 1)) ^ 2), ?_⟩
      have h0 : 0 ≤ 4 * A * Real.sqrt (Real.exp 1) := by positivity
      calc 4 * A * Real.sqrt (Real.exp 1)
          = Real.sqrt ((4 * A * Real.sqrt (Real.exp 1)) ^ 2) := (Real.sqrt_sq h0).symm
        _ ≤ Real.sqrt ((Nat.ceil ((4 * A * Real.sqrt (Real.exp 1)) ^ 2) : ℕ) : ℝ) :=
            Real.sqrt_le_sqrt (Nat.le_ceil _)
    rcases hN with ⟨N, hN⟩
    filter_upwards [eventually_ge_atTop (max N 2)] with n hn
    have hnN : N ≤ n := le_trans (le_max_left _ _) hn
    have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
    rw [Real.norm_of_nonneg (le_of_lt (hc_pos (n + 1))),
        Real.norm_of_nonneg (le_of_lt (hc_pos n))]
    have hfac : ((n + 1).factorial : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hsqrt_pow :
        (Real.sqrt ((n + 2 : ℕ) : ℝ)) ^ (n + 1) / (Real.sqrt ((n + 1 : ℕ) : ℝ)) ^ n =
        Real.sqrt ((n + 2 : ℕ) : ℝ) * Real.sqrt (((1 + 1 / ((n + 1 : ℕ) : ℝ)) ^ n)) := by
      have hpos1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hpos2 : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
      have hdiv : ((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) = 1 + 1 / ((n + 1 : ℕ) : ℝ) := by
        push_cast; field_simp [ne_of_gt hpos1]; ring
      rw [pow_succ, mul_div_right_comm, ← div_pow, ← Real.sqrt_div (le_of_lt hpos2), hdiv,
          sqrt_pow_nat _ (by positivity), mul_comm]
    have hexp_bound : (1 + 1 / ((n + 1 : ℕ) : ℝ)) ^ n ≤ Real.exp 1 := by
      have h1 : 1 + 1 / ((n + 1 : ℕ) : ℝ) ≤ Real.exp (1 / ((n + 1 : ℕ) : ℝ)) := by
        linarith [Real.add_one_le_exp (1 / ((n + 1 : ℕ) : ℝ))]
      calc (1 + 1 / ((n + 1 : ℕ) : ℝ)) ^ n
          ≤ (Real.exp (1 / ((n + 1 : ℕ) : ℝ))) ^ n :=
            pow_le_pow_left₀ (by positivity) h1 n
        _ = Real.exp ((n : ℝ) * (1 / ((n + 1 : ℕ) : ℝ))) := by
            rw [← Real.exp_nat_mul]
        _ ≤ Real.exp 1 := by
            apply Real.exp_le_exp.mpr
            have hpos1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
            rw [mul_one_div, div_le_one hpos1]
            push_cast; linarith
    have hsqrt_n2 : Real.sqrt ((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ 2 / Real.sqrt (n : ℝ) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        linarith
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      rw [div_le_div_iff₀ hn1_pos (Real.sqrt_pos.mpr hn_pos)]
      have hsq : (Real.sqrt ((n + 2 : ℕ) : ℝ) * Real.sqrt (n : ℝ)) ^ 2 ≤
          (2 * ((n + 1 : ℕ) : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (le_of_lt hn_pos)]
        push_cast; nlinarith
      exact (le_abs_self _).trans (abs_le_of_sq_le_sq hsq (by positivity))
    have hsmall : A * (Real.sqrt ((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) *
        Real.sqrt (Real.exp 1) ≤ 1 / 2 := by
      have hn_pos : (0 : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        linarith)
      have hN' : 4 * A * Real.sqrt (Real.exp 1) ≤ Real.sqrt (n : ℝ) :=
        le_trans hN (Real.sqrt_le_sqrt (Nat.cast_le.mpr hnN))
      have h1 : A * (2 / Real.sqrt (n : ℝ)) * Real.sqrt (Real.exp 1) ≤ 1 / 2 := by
        have hcalc : A * (2 / Real.sqrt (n : ℝ)) * Real.sqrt (Real.exp 1) =
            (2 * A * Real.sqrt (Real.exp 1)) / Real.sqrt (n : ℝ) := by ring
        rw [hcalc, div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      have h2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsqrt_n2 (le_of_lt hApos)) (Real.sqrt_nonneg (Real.exp 1))
      exact le_trans h2 h1
    have hratio_eq : c (n + 1) =
        (A * (Real.sqrt ((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) *
          Real.sqrt ((1 + 1 / ((n + 1 : ℕ) : ℝ)) ^ n)) * c n := by
      have hpos1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hsp : (Real.sqrt ((n + 1 : ℕ) : ℝ)) ^ n ≠ 0 := by positivity
      have hnf : (n.factorial : ℝ) ≠ 0 := by positivity
      have hmul : (Real.sqrt ((n + 2 : ℕ) : ℝ)) ^ (n + 1) =
          Real.sqrt ((n + 2 : ℕ) : ℝ) * Real.sqrt ((1 + 1 / ((n + 1 : ℕ) : ℝ)) ^ n) *
            (Real.sqrt ((n + 1 : ℕ) : ℝ)) ^ n := by
        rw [← hsqrt_pow, div_mul_cancel₀ _ hsp]
      dsimp only [c]
      rw [hfac, pow_succ, hmul]
      field_simp [ne_of_gt hpos1, hnf]
    rw [hratio_eq]
    have hcoeff :
        A * (Real.sqrt ((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) *
          Real.sqrt ((1 + 1 / ((n + 1 : ℕ) : ℝ)) ^ n) ≤ 1 / 2 :=
      le_trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hexp_bound) (by positivity))
        hsmall
    exact mul_le_mul_of_nonneg_right hcoeff (le_of_lt (hc_pos n))
  exact summable_of_ratio_norm_eventually_le (by norm_num : (1 / 2 : ℝ) < 1) hratio

theorem volume_rescaling_identities_proof
    (κ mR d C T b₀ b₁ : ℝ)
    (hκ : 0 < κ) (hmR : 0 < mR) (hd : 0 < d)
    (hC : 0 ≤ C) (hT : 0 ≤ T) (hb : b₀ < b₁) :
    let l := Real.sqrt (κ / mR)
    let η := (κ * d ^ 2)⁻¹
    let ε := l * d
    let μ := (ε ^ 2)⁻¹
    (μ = η * mR ∧
     mR * l ^ 3 * (l / κ) * (κ * l)⁻¹ ^ 2 = (κ ^ 2)⁻¹) ∧
    Summable (fun n : ℕ =>
      (C * T) ^ n / (n.factorial : ℝ) * (1 + Real.sqrt ((n : ℝ) / (b₁ - b₀))) ^ n) := by
  dsimp only
  have hl_pos : 0 < Real.sqrt (κ / mR) := Real.sqrt_pos.mpr (div_pos hκ hmR)
  have hl_sq : (Real.sqrt (κ / mR)) ^ 2 = κ / mR := Real.sq_sqrt (le_of_lt (div_pos hκ hmR))
  have hμ : ((Real.sqrt (κ / mR) * d) ^ 2)⁻¹ = (κ * d ^ 2)⁻¹ * mR := by
    rw [mul_pow, hl_sq]
    field_simp [ne_of_gt hκ, ne_of_gt hmR, ne_of_gt hd]
  have hbr : mR * Real.sqrt (κ / mR) ^ 3 * (Real.sqrt (κ / mR) / κ) *
      (κ * Real.sqrt (κ / mR))⁻¹ ^ 2 = (κ ^ 2)⁻¹ := by
    have hlne : Real.sqrt (κ / mR) ≠ 0 := ne_of_gt hl_pos
    have h1 : mR * Real.sqrt (κ / mR) ^ 3 * (Real.sqrt (κ / mR) / κ) *
        (κ * Real.sqrt (κ / mR))⁻¹ ^ 2 =
        mR * Real.sqrt (κ / mR) ^ 2 / κ ^ 3 := by
      field_simp [ne_of_gt hκ, hlne]
    rw [h1, hl_sq]
    field_simp [ne_of_gt hκ, ne_of_gt hmR]
  refine ⟨⟨hμ, hbr⟩, ?_⟩
  set δ := b₁ - b₀
  have hδ : 0 < δ := sub_pos.mpr hb
  set K := 1 + (Real.sqrt δ)⁻¹
  have hdom : Summable (fun n : ℕ =>
      (C * T * K) ^ n * (Real.sqrt ((n + 1 : ℕ) : ℝ)) ^ n / (n.factorial : ℝ)) :=
    summable_mild_series_majorant (C * T * K) (by positivity)
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hdom
  have h1 : 1 + Real.sqrt ((n : ℝ) / δ) ≤ K * Real.sqrt ((n + 1 : ℕ) : ℝ) := by
    have hsn : 1 ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) := by
      rw [← Real.sqrt_one]
      apply Real.sqrt_le_sqrt
      exact_mod_cast Nat.succ_pos n
    have hsn2 : Real.sqrt ((n : ℝ) / δ) ≤ (Real.sqrt δ)⁻¹ * Real.sqrt ((n + 1 : ℕ) : ℝ) := by
      rw [Real.sqrt_div (Nat.cast_nonneg n), div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ n)) (by positivity)
    dsimp only [K]
    linarith
  have hpow : (1 + Real.sqrt ((n : ℝ) / δ)) ^ n ≤
      K ^ n * (Real.sqrt ((n + 1 : ℕ) : ℝ)) ^ n := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h1 n
  calc (C * T) ^ n / (n.factorial : ℝ) * (1 + Real.sqrt ((n : ℝ) / δ)) ^ n
      ≤ (C * T) ^ n / (n.factorial : ℝ) * (K ^ n * (Real.sqrt ((n + 1 : ℕ) : ℝ)) ^ n) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = (C * T * K) ^ n * (Real.sqrt ((n + 1 : ℕ) : ℝ)) ^ n / (n.factorial : ℝ) := by
        rw [div_mul_eq_mul_div, ← mul_assoc, ← mul_pow]

theorem kin_mark_proof (K : KineticSystem)
    (r : ℕ) (hr1 : 1 ≤ r) (hr4 : r ≤ 4) (d A : ℝ) (hd : 0 ≤ d) (hA : 0 < A) :
    ∃ C ε₀ : ℝ, 0 ≤ C ∧ 0 < ε₀ ∧
      ∀ ts : K.ObsTimes, ∀ u w ε : ℝ,
        0 ≤ u → u ≤ w → w ≤ K.T → 0 < ε → ε ≤ ε₀ →
        K.cumulantVar r d ts ε ≤ C * (ε ^ 2) ^ (r - 1) ∧
        K.markedCumulantVar r d ts u w ε ≤ C * (ε ^ 2) ^ (r - 1) * ((w - u) + ε ^ A) := by
  set k := Nat.ceil d
  obtain ⟨C_tr, ε_tr, hCtr, hεtr, htr⟩ := K.truncationBound r k hr1 hr4 A hA
  obtain ⟨C_un, C_mk, ε_ch, hCun, hCmk, hεch, hch⟩ := K.retainedChordBounds r k hr1 hr4 A hA
  refine ⟨max (C_un + C_tr) (max C_mk C_tr), min 1 (min ε_tr ε_ch),
    le_trans (add_nonneg hCun hCtr) (le_max_left _ _),
    lt_min zero_lt_one (lt_min hεtr hεch), ?_⟩
  intro ts u w ε hu huw hw hε hε0
  have hε1 : ε ≤ 1 := le_trans hε0 (min_le_left _ _)
  have hε_tr : ε ≤ ε_tr := le_trans hε0 (le_trans (min_le_right _ _) (min_le_left _ _))
  have hε_ch : ε ≤ ε_ch := le_trans hε0 (le_trans (min_le_right _ _) (min_le_right _ _))
  have hceil := K.ceilingWeightDomination r d hd ts u w ε hu huw hw hε
  have hdec := K.cumulantDecomposition r k hr1 hr4 A hA ts u w ε hu huw hw hε
  have htr_b := htr ts ε hε hε_tr
  have hch_b := hch ts u w ε hu huw hw hε hε_ch
  have hpow_nonneg : 0 ≤ (ε ^ 2) ^ (r - 1) := by positivity
  have hεA_le1 : ε ^ A ≤ 1 := Real.rpow_le_one (le_of_lt hε) hε1 (le_of_lt hA)
  have hεA_pos : 0 ≤ ε ^ A := le_of_lt (Real.rpow_pos_of_pos hε A)
  set C := max (C_un + C_tr) (max C_mk C_tr)
  have hC1 : C_un + C_tr ≤ C := le_max_left _ _
  have hC2 : C_mk ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hC3 : C_tr ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  constructor
  · calc K.cumulantVar r d ts ε
        ≤ K.cumulantVar r (k : ℝ) ts ε := hceil.1
      _ ≤ K.retainedUnmarkedVar r k A ts ε + K.truncationErr r k A ts ε := hdec.1
      _ ≤ C_un * (ε ^ 2) ^ (r - 1) + C_tr * (ε ^ 2) ^ (r - 1) * ε ^ A := add_le_add hch_b.1 htr_b
      _ ≤ C_un * (ε ^ 2) ^ (r - 1) + C_tr * (ε ^ 2) ^ (r - 1) * 1 := by
          gcongr
      _ = (C_un + C_tr) * (ε ^ 2) ^ (r - 1) := by ring
      _ ≤ C * (ε ^ 2) ^ (r - 1) := mul_le_mul_of_nonneg_right hC1 hpow_nonneg
  · calc K.markedCumulantVar r d ts u w ε
        ≤ K.markedCumulantVar r (k : ℝ) ts u w ε := hceil.2
      _ ≤ K.retainedMarkedVar r k A ts u w ε + K.truncationErr r k A ts ε := hdec.2
      _ ≤ C_mk * (ε ^ 2) ^ (r - 1) * (w - u) + C_tr * (ε ^ 2) ^ (r - 1) * ε ^ A :=
          add_le_add hch_b.2 htr_b
      _ ≤ C * (ε ^ 2) ^ (r - 1) * (w - u) + C * (ε ^ 2) ^ (r - 1) * ε ^ A := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hC2 hpow_nonneg) (sub_nonneg.mpr huw)
          · exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hC3 hpow_nonneg) hεA_pos
      _ = C * (ε ^ 2) ^ (r - 1) * ((w - u) + ε ^ A) := by ring

theorem kin_main_proof (K : KineticSystem) :
    K.TrueConvergesInJ1 ∧
    ∀ t s : ℝ, 0 ≤ t → t ≤ K.T → 0 ≤ s → s ≤ K.T →
      ∀ φ ψ : K.AdmissibleTest, K.limitJointCov t φ s ψ = K.openAICov223 t φ s ψ := by
  have hmark :
      ∀ r : ℕ, 1 ≤ r → r ≤ 4 → ∀ d A : ℝ, 0 ≤ d → 0 < A →
        ∃ C ε₀ : ℝ, 0 ≤ C ∧ 0 < ε₀ ∧
          ∀ ts : K.ObsTimes, ∀ u w ε : ℝ,
            0 ≤ u → u ≤ w → w ≤ K.T → 0 < ε → ε ≤ ε₀ →
            K.cumulantVar r d ts ε ≤ C * (ε ^ 2) ^ (r - 1) ∧
            K.markedCumulantVar r d ts u w ε ≤ C * (ε ^ 2) ^ (r - 1) * ((w - u) + ε ^ A) :=
    fun r hr1 hr4 d A hd hA => kin_mark_proof K r hr1 hr4 d A hd hA
  obtain ⟨C₄, ε₁, hC₄, hε₁, h4th⟩ := K.fourthMomentFromCumulants hmark 1 zero_lt_one
  have htight : K.PastedTightInJ1 := by
    apply K.tightnessFromFourthMoment
    refine ⟨1, C₄ * 2, ε₁, zero_lt_one, by positivity, hε₁, ?_⟩
    intro u w ε hu hw hε hε1 hgap
    have hε2 : 0 < ε ^ 2 := by positivity
    have hbound := h4th u w ε hu hw hε hε1 hgap
    have hreg := fourth_moment_regime_bound_proof (ε ^ 2)⁻¹ 1 (w - u) (inv_pos.mpr hε2) zero_lt_one
      (by simpa [div_eq_mul_inv, inv_inv] using hgap)
    calc K.fourthMomentIncrement u w ε
        ≤ C₄ * (((ε ^ 2)⁻¹)⁻¹ ^ 2 * ((ε ^ 2)⁻¹ * (w - u) + ((ε ^ 2)⁻¹ * (w - u)) ^ 2)) := by
          simpa [mul_assoc] using hbound
      _ ≤ C₄ * ((1 + (1 : ℝ)⁻¹) * (w - u) ^ 2) :=
          mul_le_mul_of_nonneg_left hreg hC₄
      _ = C₄ * 2 * (w - u) ^ 2 := by norm_num; ring
  obtain ⟨hfdd, hcov⟩ := K.extendFddFromCompact K.pastedCompactFdd K.compactCutoffApproximation
  set p := (1 + K.η) / K.η + 1
  have hp_gt : (1 + K.η) / K.η < p := by dsimp [p]; linarith
  have hp1 : 1 < p := by
    have hpos : 0 < (1 + K.η) / K.η := div_pos (by linarith [K.hη]) K.hη
    dsimp [p]; linarith
  obtain ⟨C_E, ε₃, hCE, hε₃, hPE⟩ := K.discrepancyRate
  obtain ⟨C_p, ε₄, hCp, hε₄, hSh⟩ := K.centeringHolderBound p hp1
  have hdec := discrepancy_centering_decay_proof K.η C_E C_p p K.hη hCE hCp hp_gt
    K.discrepancyProb K.centeringShift (min ε₃ ε₄) (lt_min hε₃ hε₄)
    (fun ε hε hle => hPE ε hε (le_trans hle (min_le_left _ _)))
    (fun ε hε hle => hSh ε hε (le_trans hle (min_le_right _ _)))
  exact ⟨K.transferToTrueMotion htight hfdd hdec.1 hdec.2, hcov⟩

theorem vol_prop_proof (V : VolumeSystem) :
    (∀ R : ℝ, V.R₀ ≤ R → ∀ L : List V.InvariantTest, V.FixedRDiluteLimit R L) ∧
    (∀ L : List V.InvariantTest, V.VolumeLimitInD L) ∧
    (∀ t s : ℝ, 0 ≤ t → t ≤ V.T → 0 ≤ s → s ≤ V.T →
      ∀ h k : V.InvariantTest,
        V.wholeSpaceCov t h s k =
          V.initCovTerm t h s k +
          ∫ r in Set.Icc (0 : ℝ) (min t s),
            (1 / (2 * V.κ ^ 2)) * V.unscaledBracket r t h s k) := by
  have hfixed : ∀ R : ℝ, V.R₀ ≤ R → ∀ L : List V.InvariantTest, V.FixedRDiluteLimit R L := by
    intro R hR
    apply V.fixedRLimitFromRescaling R hR
    intro d hd
    exact (volume_rescaling_identities_proof V.κ (V.cloudMass R) d V.C_κ V.T V.b₀ V.b₁
      V.hκ (V.hCloudMassPos R hR) hd V.hCκ (le_of_lt V.hT) V.hb₀₁).1
  have hsum :
      Summable (fun n : ℕ =>
        (V.C_κ * V.T) ^ n / (n.factorial : ℝ) *
          (1 + Real.sqrt ((n : ℝ) / (V.b₁ - V.b₀))) ^ n) :=
    (volume_rescaling_identities_proof V.κ (V.cloudMass V.R₀) 1 V.C_κ V.T V.b₀ V.b₁
      V.hκ (V.hCloudMassPos V.R₀ le_rfl) zero_lt_one V.hCκ (le_of_lt V.hT) V.hb₀₁).2
  obtain ⟨hvol, hcov⟩ := V.volumeLimitFromSeries hfixed hsum
  exact ⟨hfixed, hvol, hcov⟩

end HardSphereFluctuations.Proofs
