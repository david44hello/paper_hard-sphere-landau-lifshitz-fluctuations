-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.CoreSpaces
public import HardSphereFluctuations.Defs.PaperInterfaces
import HardSphereFluctuations.Proofs.CarlemanAndSpeed
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Topology.Algebra.InfiniteSum.Order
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

theorem affine_redundant_contact_unique_proof
    (x₀ v : Vec3) (ε t₁ t₂ : ℝ)
    (h1 : normSq3 (add3 x₀ (smul3 t₁ v)) = ε ^ 2)
    (hin1 : dot3 (add3 x₀ (smul3 t₁ v)) v < 0)
    (h2 : normSq3 (add3 x₀ (smul3 t₂ v)) = ε ^ 2)
    (hin2 : dot3 (add3 x₀ (smul3 t₂ v)) v < 0) :
    t₁ = t₂ := by
  have hexp : ∀ t : ℝ,
      normSq3 (add3 x₀ (smul3 t v)) = normSq3 x₀ + 2 * t * dot3 x₀ v + t ^ 2 * normSq3 v := by
    intro t; simp only [normSq3, dot3, add3, smul3, Fin.sum_univ_three]; ring
  have hdot : ∀ t : ℝ,
      dot3 (add3 x₀ (smul3 t v)) v = dot3 x₀ v + t * normSq3 v := by
    intro t; simp only [normSq3, dot3, add3, smul3, Fin.sum_univ_three]; ring
  rw [hexp t₁] at h1
  rw [hexp t₂] at h2
  rw [hdot t₁] at hin1
  rw [hdot t₂] at hin2
  have hdiff : (t₂ - t₁) * (2 * dot3 x₀ v + (t₁ + t₂) * normSq3 v) = 0 := by nlinarith
  have hneg : 2 * dot3 x₀ v + (t₁ + t₂) * normSq3 v < 0 := by linarith
  have hzero : t₂ - t₁ = 0 := (mul_eq_zero.mp hdiff).resolve_right (ne_of_lt hneg)
  linarith

theorem incoming_boundary_volume_ratio_proof
    (τ R ε : ℝ) (hτ : 0 < τ) (hR : 0 < R) (hε : 0 < ε) (hε1 : ε ≤ 1)
    {m p : ℕ} (a : Fin m → ℕ) (relVel : Fin p → Vec3) :
    (∀ k : ℕ, 1 ≤ k →
      (τ ^ (k - 1) / ((k - 1).factorial : ℝ)) / (τ ^ k / (k.factorial : ℝ)) = (k : ℝ) / τ) ∧
    (∀ w : Vec3,
      (Real.pi * (R * ε) ^ 2 * norm3 w) / ((4 / 3 : ℝ) * Real.pi * (R * ε) ^ 3) =
        3 * norm3 w / (4 * R * ε)) ∧
    (1 ≤ p →
      ε ^ p * incomingBoundaryWeightRatio τ R ε a relVel ≤
        (∑ i : Fin m, (a i : ℝ) / τ) + ∑ j : Fin p, 3 * norm3 (relVel j) / (4 * R)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp only [Nat.add_one_sub_one]
    have hfac : ((j + 1).factorial : ℝ) = ((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hjf : (j.factorial : ℝ) ≠ 0 := by positivity
    have hτj : τ ^ j ≠ 0 := pow_ne_zero j (ne_of_gt hτ)
    rw [pow_succ, hfac]
    field_simp [ne_of_gt hτ, hjf, hτj]
  · intro w
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    field_simp [hpi, ne_of_gt hR, ne_of_gt hε]
  · intro hp
    dsimp only [incomingBoundaryWeightRatio]
    rw [mul_add]
    apply add_le_add
    · have hsum_nn : 0 ≤ ∑ i : Fin m, (a i : ℝ) / τ :=
        Finset.sum_nonneg (fun i _ => div_nonneg (Nat.cast_nonneg _) (le_of_lt hτ))
      have hpow_le1 : ε ^ p ≤ 1 := pow_le_one₀ (le_of_lt hε) hε1
      calc ε ^ p * (∑ i : Fin m, (a i : ℝ) / τ)
          ≤ 1 * (∑ i : Fin m, (a i : ℝ) / τ) := mul_le_mul_of_nonneg_right hpow_le1 hsum_nn
        _ = ∑ i : Fin m, (a i : ℝ) / τ := one_mul _
    · rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
      have hpow_le1 : ε ^ q ≤ 1 := pow_le_one₀ (le_of_lt hε) hε1
      have hterm_nn : 0 ≤ 3 * norm3 (relVel j) / (4 * R) := by
        have : 0 ≤ norm3 (relVel j) := Real.sqrt_nonneg _
        positivity
      have heq : ε ^ (q + 1) * (3 * norm3 (relVel j) / (4 * R * ε)) =
          ε ^ q * (3 * norm3 (relVel j) / (4 * R)) := by
        rw [pow_succ]
        field_simp [ne_of_gt hR, ne_of_gt hε]
      rw [heq]
      calc ε ^ q * (3 * norm3 (relVel j) / (4 * R))
          ≤ 1 * (3 * norm3 (relVel j) / (4 * R)) := mul_le_mul_of_nonneg_right hpow_le1 hterm_nn
        _ = 3 * norm3 (relVel j) / (4 * R) := one_mul _

theorem truncation_power_and_speed_cutoff_proof
    (r : ℕ) (_hr1 : 1 ≤ r) (d A A_tr ε a C₀ Y : ℝ)
    (_hd : 0 ≤ d) (hAtr : A + 2 * ((r - 1 : ℕ) : ℝ) + (r : ℝ) * d ≤ A_tr)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (ha : 0 < a) (_hY : 0 ≤ Y) :
    let μ := (ε ^ 2)⁻¹
    μ ^ (((r : ℝ) * d) / 2) * ε ^ A_tr ≤ (ε ^ 2) ^ (r - 1) * ε ^ A ∧
    (if C₀ ^ 2 * μ < Y then (1 : ℝ) else 0) ≤ Real.exp (-(a * C₀ ^ 2 * μ)) * Real.exp (a * Y) := by
  dsimp only
  constructor
  · have hμ : ((ε ^ 2)⁻¹) ^ (((r : ℝ) * d) / 2) = ε ^ (-((r : ℝ) * d)) := by
      have h1 : (ε ^ 2)⁻¹ = ε ^ (-(2 : ℝ)) := by
        rw [Real.rpow_neg (le_of_lt hε), Real.rpow_two]
      rw [h1, ← Real.rpow_mul (le_of_lt hε)]
      congr 1; ring
    have hlhs : ((ε ^ 2)⁻¹) ^ (((r : ℝ) * d) / 2) * ε ^ A_tr = ε ^ (A_tr - (r : ℝ) * d) := by
      rw [hμ, ← Real.rpow_add hε]
      congr 1; ring
    have hrhs : (ε ^ 2) ^ (r - 1) * ε ^ A = ε ^ (A + 2 * ((r - 1 : ℕ) : ℝ)) := by
      rw [← pow_mul, ← Real.rpow_natCast ε (2 * (r - 1)), ← Real.rpow_add hε]
      congr 1; push_cast; ring
    rw [hlhs, hrhs]
    exact Real.rpow_le_rpow_of_exponent_ge hε hε1 (by linarith)
  · split_ifs with hlt
    · rw [← Real.exp_add]
      have hnonneg : 0 ≤ -(a * C₀ ^ 2 * (ε ^ 2)⁻¹) + a * Y := by nlinarith
      exact Real.one_le_exp hnonneg
    · positivity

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

theorem piecewise_linear_interpolant_fourth_moment_and_union_bound_proof
    (T C' C_osc δ : ℝ) (hT : 0 < T) (hC' : 0 ≤ C') (hCosc : 0 ≤ C_osc) (hδ : 0 < δ) :
    (∀ h₀ a b c : ℝ, 0 < h₀ → 0 ≤ a → a ≤ h₀ → 0 ≤ b → 0 ≤ c → c ≤ h₀ →
      27 * ((a / h₀) ^ 4 * (C' * h₀ ^ 2) + C' * b ^ 2 + (c / h₀) ^ 4 * (C' * h₀ ^ 2)) ≤
        27 * C' * (a + b + c) ^ 2) ∧
    Tendsto (fun ε : ℝ => (Nat.ceil (T / ε ^ 2) : ℝ) * (C_osc * (ε ^ 2) ^ 2) / δ ^ 4)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  constructor
  · intro h₀ a b c hh₀ ha hah hb hc hch
    have hstep : ∀ x : ℝ, 0 ≤ x → x ≤ h₀ → (x / h₀) ^ 4 * h₀ ^ 2 ≤ x ^ 2 := by
      intro x hx hxh
      have hdiv_le1 : x / h₀ ≤ 1 := (div_le_one hh₀).mpr hxh
      have hdiv_sq : (x / h₀) ^ 2 ≤ 1 := by nlinarith [div_nonneg hx (le_of_lt hh₀)]
      have heq : (x / h₀) ^ 4 * h₀ ^ 2 = (x / h₀) ^ 2 * x ^ 2 := by
        field_simp [ne_of_gt hh₀]
      rw [heq]
      nlinarith [sq_nonneg x]
    have ha' := hstep a ha hah
    have hc' := hstep c hc hch
    have hsum_sq : a ^ 2 + b ^ 2 + c ^ 2 ≤ (a + b + c) ^ 2 := by nlinarith
    have hinner : (a / h₀) ^ 4 * (C' * h₀ ^ 2) + C' * b ^ 2 + (c / h₀) ^ 4 * (C' * h₀ ^ 2) ≤
        C' * (a ^ 2 + b ^ 2 + c ^ 2) := by
      have h1 : (a / h₀) ^ 4 * (C' * h₀ ^ 2) = C' * ((a / h₀) ^ 4 * h₀ ^ 2) := by ring
      have h2 : (c / h₀) ^ 4 * (C' * h₀ ^ 2) = C' * ((c / h₀) ^ 4 * h₀ ^ 2) := by ring
      rw [h1, h2]
      nlinarith
    nlinarith
  · have hmem : Set.Ioc (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      Ioc_mem_nhdsGT zero_lt_one
    have hupper : Tendsto (fun ε : ℝ => ((T + 1) * C_osc / δ ^ 4) * ε ^ (2 : ℝ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using (tendsto_rpow_zero_right 2 zero_lt_two).const_mul ((T + 1) * C_osc / δ ^ 4)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [hmem] with ε hε
      positivity
    · filter_upwards [hmem] with ε hε
      have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε.1
      have hceil : (Nat.ceil (T / ε ^ 2) : ℝ) ≤ T / ε ^ 2 + 1 := by
        have hlt := Nat.ceil_lt_add_one (le_of_lt (div_pos hT hε2_pos))
        linarith
      have hmul : (Nat.ceil (T / ε ^ 2) : ℝ) * (ε ^ 2) ^ 2 ≤ (T + 1) * ε ^ 2 := by
        have h1 : (T / ε ^ 2 + 1) * (ε ^ 2) ^ 2 = T * ε ^ 2 + (ε ^ 2) ^ 2 := by
          have hεne : ε ≠ 0 := ne_of_gt hε.1
          field_simp [hεne]
        have hε4 : (ε ^ 2) ^ 2 ≤ ε ^ 2 := by
          have : ε ^ 2 ≤ 1 := by nlinarith [hε.1, hε.2]
          nlinarith [sq_nonneg (ε ^ 2)]
        calc (Nat.ceil (T / ε ^ 2) : ℝ) * (ε ^ 2) ^ 2
            ≤ (T / ε ^ 2 + 1) * (ε ^ 2) ^ 2 := mul_le_mul_of_nonneg_right hceil (by positivity)
          _ = T * ε ^ 2 + (ε ^ 2) ^ 2 := h1
          _ ≤ (T + 1) * ε ^ 2 := by linarith
      have hrpow2 : ε ^ (2 : ℝ) = ε ^ 2 := Real.rpow_two ε
      rw [hrpow2]
      calc (Nat.ceil (T / ε ^ 2) : ℝ) * (C_osc * (ε ^ 2) ^ 2) / δ ^ 4
          = ((Nat.ceil (T / ε ^ 2) : ℝ) * (ε ^ 2) ^ 2) * (C_osc / δ ^ 4) := by ring
        _ ≤ ((T + 1) * ε ^ 2) * (C_osc / δ ^ 4) :=
            mul_le_mul_of_nonneg_right hmul (by positivity)
        _ = (T + 1) * C_osc / δ ^ 4 * ε ^ 2 := by ring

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

theorem cutoff_bootstrap_and_mild_series_convergence_proof :
    (∀ (N : ℕ) (D : ℕ → ℝ) (res : ℝ), 0 ≤ res → D 0 = 0 →
      (∀ k : ℕ, k < N → D (k + 1) ≤ D k + res + (1 / 2 : ℝ) * D (k + 1)) →
      D N ≤ ((2 : ℝ) ^ N - 1) * (2 * res)) ∧
    (∀ (R₀ : ℝ) (a : ℝ → ℕ → ℝ) (b maj : ℕ → ℝ),
      Summable maj →
      (∀ R : ℝ, R₀ ≤ R → ∀ n : ℕ, |a R n| ≤ maj n) →
      (∀ n : ℕ, Tendsto (fun R => a R n) atTop (nhds (b n))) →
      Tendsto (fun R => ∑' n : ℕ, a R n) atTop (nhds (∑' n : ℕ, b n))) := by
  constructor
  · intro N D res hres h0 hstep
    induction N with
    | zero => simp [h0]
    | succ m ih =>
      have hm := ih (fun k hk => hstep k (Nat.lt_succ_of_lt hk))
      have hlast := hstep m (Nat.lt_succ_self m)
      have h2 : D (m + 1) ≤ 2 * D m + 2 * res := by linarith
      calc D (m + 1) ≤ 2 * D m + 2 * res := h2
        _ ≤ 2 * (((2 : ℝ) ^ m - 1) * (2 * res)) + 2 * res := by linarith
        _ = ((2 : ℝ) ^ (m + 1) - 1) * (2 * res) := by rw [pow_succ]; ring
  · intro R₀ a b maj hmaj hdom hlim
    refine tendsto_tsum_of_dominated_convergence hmaj hlim ?_
    filter_upwards [eventually_ge_atTop R₀] with R hR n
    simpa [Real.norm_eq_abs] using hdom R hR n

private lemma rpow_le_ceil_pow_integral
    (μ : Measure ℝ) (d : ℝ) (_hd : 0 ≤ d)
    (hint : IntegrableOn (fun V : ℝ => (1 + V) ^ (Nat.ceil d)) (Set.Ici (0 : ℝ)) μ) :
    (∫ V in Set.Ici (0 : ℝ), (1 + V) ^ d ∂μ) ≤
      ∫ V in Set.Ici (0 : ℝ), (1 + V) ^ (Nat.ceil d) ∂μ := by
  have hle_pt : ∀ V ∈ Set.Ici (0 : ℝ), (1 + V) ^ d ≤ (1 + V) ^ (Nat.ceil d) := by
    intro V hV
    have h1 : (1 : ℝ) ≤ 1 + V := by linarith [Set.mem_Ici.mp hV]
    rw [← Real.rpow_natCast (1 + V) (Nat.ceil d)]
    exact Real.rpow_le_rpow_of_exponent_le h1 (Nat.le_ceil d)
  have hint_d : IntegrableOn (fun V : ℝ => (1 + V) ^ d) (Set.Ici (0 : ℝ)) μ := by
    refine Integrable.mono' hint ?_ ?_
    · have hcont : ContinuousOn (fun V : ℝ => (1 + V) ^ d) (Set.Ici (0 : ℝ)) := by
        intro V hV
        have hne : (1 : ℝ) + V ≠ 0 := by linarith [Set.mem_Ici.mp hV]
        exact ((continuous_const.add continuous_id).continuousWithinAt).rpow_const
          (Or.inl (by simpa using hne))
      exact hcont.aestronglyMeasurable measurableSet_Ici
    · filter_upwards [ae_restrict_mem measurableSet_Ici] with V hV
      have hnn : 0 ≤ (1 + V) ^ d := Real.rpow_nonneg (by linarith [Set.mem_Ici.mp hV]) d
      rw [Real.norm_of_nonneg hnn]
      exact hle_pt V hV
  exact setIntegral_mono_on hint_d hint measurableSet_Ici hle_pt

theorem kin_mark_proof (K : KineticSystem)
    (r : ℕ) (hr1 : 1 ≤ r) (hr4 : r ≤ 4) (d A : ℝ) (hd : 0 ≤ d) (hA : 0 < A) :
    ∃ C ε₀ : ℝ, 0 ≤ C ∧ 0 < ε₀ ∧
      ∀ ts : K.ObsTimes, ∀ u w ε : ℝ,
        0 ≤ u → u ≤ w → w ≤ K.T → 0 < ε → ε ≤ ε₀ →
        K.cumulantVar r d ts ε ≤ C * (ε ^ 2) ^ (r - 1) ∧
        K.markedCumulantVar r d ts u w ε ≤ C * (ε ^ 2) ^ (r - 1) * ((w - u) + ε ^ A) := by
  set k := Nat.ceil d
  -- The tail beyond the speed cutoff, from the exponential moment (2.4), by speed_cutoff_tail_from_exp_moment_proof
  obtain ⟨m, C_w, C₀, ε_sc, hCw, hεsc, hεsc1, hC₀, hSCdom⟩ := K.speedCutoffDom r k hr1 hr4 A hA
  let _ : MeasurableSpace (K.expCopyΩ r) := K.expCopyMeas r
  obtain ⟨C_cut, hCcut_pos, hCutBound⟩ :=
    speed_cutoff_tail_from_exp_moment_proof (K.expCopyLaw r) (K.expCopyEnergy r) r m
      K.expCopyA K.expCopyLam A C₀ K.hExpCopyA K.hExpCopyLam hA hC₀
      (K.hExpCopyNonneg r) (K.hExpCopyMeas r) (K.hExpCopyInt r hr1 hr4) (K.hExpCopyBound r hr1 hr4)
  -- The bounds for large complexity and for the tail of the initial trees, from the record
  obtain ⟨C_cplx, C_tree, A_tr, ε_ct, hCcplx, hCtree, hεct, hεct1, hAtr, hCT⟩ :=
    K.complexityAndTreeBounds r k hr1 hr4 A hA
  set C_tr : ℝ := C_w * C_cut + C_cplx + C_tree
  have hCtr : 0 ≤ C_tr := by dsimp only [C_tr]; positivity
  set ε_tr : ℝ := min ε_sc ε_ct
  have hεtr : 0 < ε_tr := lt_min hεsc hεct
  have htr : ∀ ts : K.ObsTimes, ∀ ε : ℝ, 0 < ε → ε ≤ ε_tr →
      K.speedCutoffErr r k A ts ε + K.complexityTruncErr r k A ts ε + K.initialTreeTailErr r k A ts ε ≤
        C_tr * (ε ^ 2) ^ (r - 1) * ε ^ A := by
    intro ts ε hε hεle
    have hε_sc : ε ≤ ε_sc := le_trans hεle (min_le_left _ _)
    have hε_ct : ε ≤ ε_ct := le_trans hεle (min_le_right _ _)
    have hε1 : ε ≤ 1 := le_trans hε_sc hεsc1
    have h1 : K.speedCutoffErr r k A ts ε ≤ C_w * C_cut * (ε ^ 2) ^ (r - 1) * ε ^ A := by
      have hdom := hSCdom ts ε hε hε_sc
      have hcb := hCutBound ε hε hε1
      calc K.speedCutoffErr r k A ts ε
          ≤ C_w * ∫ ω in {ω | C₀ ^ 2 * (ε ^ 2)⁻¹ < K.expCopyEnergy r ε ω},
              (1 + K.expCopyEnergy r ε ω) ^ m ∂(K.expCopyLaw r ε) := hdom
        _ ≤ C_w * (C_cut * (ε ^ 2) ^ (r - 1) * ε ^ A) := mul_le_mul_of_nonneg_left hcb hCw
        _ = C_w * C_cut * (ε ^ 2) ^ (r - 1) * ε ^ A := by ring
    have h2 : K.complexityTruncErr r k A ts ε ≤ C_cplx * (ε ^ 2) ^ (r - 1) * ε ^ A := by
      have hpow := (truncation_power_and_speed_cutoff_proof r hr1 (k : ℝ) A A_tr ε 1 1 0
        (Nat.cast_nonneg k) hAtr hε hε1 zero_lt_one le_rfl).1
      have hct1 := (hCT ts ε hε hε_ct).1
      calc K.complexityTruncErr r k A ts ε
          ≤ C_cplx * ((ε ^ 2)⁻¹) ^ (((r : ℝ) * (k : ℝ)) / 2) * ε ^ A_tr := hct1
        _ = C_cplx * (((ε ^ 2)⁻¹) ^ (((r : ℝ) * (k : ℝ)) / 2) * ε ^ A_tr) := by ring
        _ ≤ C_cplx * ((ε ^ 2) ^ (r - 1) * ε ^ A) := mul_le_mul_of_nonneg_left hpow hCcplx
        _ = C_cplx * (ε ^ 2) ^ (r - 1) * ε ^ A := by ring
    have h3 : K.initialTreeTailErr r k A ts ε ≤ C_tree * (ε ^ 2) ^ (r - 1) * ε ^ A :=
      (hCT ts ε hε hε_ct).2
    dsimp only [C_tr]; linarith
  obtain ⟨C_un, C_mk, ε_ch, hCun, hCmk, hεch, hch⟩ := K.retainedChordBounds r k hr1 hr4 A hA
  refine ⟨max (C_un + C_tr) (max C_mk C_tr), min 1 (min ε_tr ε_ch),
    le_trans (add_nonneg hCun hCtr) (le_max_left _ _),
    lt_min zero_lt_one (lt_min hεtr hεch), ?_⟩
  intro ts u w ε hu huw hw hε hε0
  have hε1 : ε ≤ 1 := le_trans hε0 (min_le_left _ _)
  have hε_tr : ε ≤ ε_tr := le_trans hε0 (le_trans (min_le_right _ _) (min_le_left _ _))
  have hε_ch : ε ≤ ε_ch := le_trans hε0 (le_trans (min_le_right _ _) (min_le_right _ _))
  have hceil_un := rpow_le_ceil_pow_integral (K.unmarkedSpeedMeasure r ts ε) d hd
    (K.unmarkedIntegrable r k ts ε hε)
  have hceil_mk := rpow_le_ceil_pow_integral (K.markedSpeedMeasure r ts u w ε) d hd
    (K.markedIntegrable r k ts u w ε hu huw hw hε)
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
        ≤ ∫ V in Set.Ici (0 : ℝ), (1 + V) ^ k ∂(K.unmarkedSpeedMeasure r ts ε) := hceil_un
      _ ≤ K.retainedUnmarkedVar r k A ts ε +
            (K.speedCutoffErr r k A ts ε + K.complexityTruncErr r k A ts ε + K.initialTreeTailErr r k A ts ε) := by
          linarith [hdec.1]
      _ ≤ C_un * (ε ^ 2) ^ (r - 1) + C_tr * (ε ^ 2) ^ (r - 1) * ε ^ A := add_le_add hch_b.1 htr_b
      _ ≤ C_un * (ε ^ 2) ^ (r - 1) + C_tr * (ε ^ 2) ^ (r - 1) * 1 := by gcongr
      _ = (C_un + C_tr) * (ε ^ 2) ^ (r - 1) := by ring
      _ ≤ C * (ε ^ 2) ^ (r - 1) := mul_le_mul_of_nonneg_right hC1 hpow_nonneg
  · calc K.markedCumulantVar r d ts u w ε
        ≤ ∫ V in Set.Ici (0 : ℝ), (1 + V) ^ k ∂(K.markedSpeedMeasure r ts u w ε) := hceil_mk
      _ ≤ K.retainedMarkedVar r k A ts u w ε +
            (K.speedCutoffErr r k A ts ε + K.complexityTruncErr r k A ts ε + K.initialTreeTailErr r k A ts ε) := by
          linarith [hdec.2]
      _ ≤ C_mk * (ε ^ 2) ^ (r - 1) * (w - u) + C_tr * (ε ^ 2) ^ (r - 1) * ε ^ A :=
          add_le_add hch_b.2 htr_b
      _ ≤ C * (ε ^ 2) ^ (r - 1) * (w - u) + C * (ε ^ 2) ^ (r - 1) * ε ^ A := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hC2 hpow_nonneg) (sub_nonneg.mpr huw)
          · exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hC3 hpow_nonneg) hεA_pos
      _ = C * (ε ^ 2) ^ (r - 1) * ((w - u) + ε ^ A) := by ring

private lemma holder_set_integral_abs_prod
    (μ : Measure (ℝ × Bool)) [IsProbabilityMeasure μ] (E : Set (ℝ × Bool))
    (p : ℝ) (hp : 1 < p) (hint : Integrable (fun q : ℝ × Bool => |q.1| ^ p) μ) :
    (∫ q in E, |q.1| ∂μ) ≤
      (∫ q : ℝ × Bool, |q.1| ^ p ∂μ) ^ (1 / p) * (μ E).toReal ^ (1 - 1 / p) := by
  have hp0 : 0 < p := by linarith
  have hinv_p_pos : 0 < 1 / p := div_pos zero_lt_one hp0
  have hinv_q_pos : 0 < 1 - 1 / p := by
    have : 1 / p < 1 := (div_lt_one hp0).mpr hp
    linarith
  have hsum_w : 1 / p + (1 - 1 / p) = 1 := by ring
  set I := ∫ q : ℝ × Bool, |q.1| ^ p ∂μ
  set m := (μ E).toReal
  have hI_nn : 0 ≤ I := integral_nonneg (fun q => by positivity)
  have hm_nn : 0 ≤ m := ENNReal.toReal_nonneg
  by_cases hm0 : m = 0
  · have hμE : μ E = 0 := by
      have hne : μ E ≠ ⊤ := measure_ne_top μ E
      exact (ENNReal.toReal_eq_zero_iff (μ E)).mp hm0 |>.resolve_right hne
    rw [Measure.restrict_eq_zero.mpr hμE, integral_zero_measure]
    positivity
  have hm_pos : 0 < m := lt_of_le_of_ne hm_nn (Ne.symm hm0)
  by_cases hI0 : I = 0
  · have hae : (fun q : ℝ × Bool => |q.1| ^ p) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun q => by positivity) hint).mp hI0
    have hae_abs : (fun q : ℝ × Bool => |q.1|) =ᵐ[μ] 0 := by
      filter_upwards [hae] with q hq
      simp only [Pi.zero_apply] at hq ⊢
      by_contra hne
      have hpos : 0 < |q.1| := lt_of_le_of_ne (abs_nonneg q.1) (Ne.symm hne)
      exact ne_of_gt (Real.rpow_pos_of_pos hpos p) hq
    have hzero : ∫ q in E, |q.1| ∂μ = 0 := by
      have hae_res : (fun q : ℝ × Bool => |q.1|) =ᵐ[μ.restrict E] 0 := ae_restrict_of_ae hae_abs
      rw [integral_congr_ae hae_res]
      simp
    rw [hzero]; positivity
  have hI_pos : 0 < I := lt_of_le_of_ne hI_nn (Ne.symm hI0)
  set A := I ^ (1 / p)
  set B := m ^ (1 - 1 / p)
  have hA_pos : 0 < A := Real.rpow_pos_of_pos hI_pos _
  have hB_pos : 0 < B := Real.rpow_pos_of_pos hm_pos _
  have hpt : ∀ q : ℝ × Bool, |q.1| ≤ A * B * ((1 / p) * (|q.1| ^ p / I) + (1 - 1 / p) * (1 / m)) := by
    intro q
    have hq_young : (|q.1| ^ p / I) ^ (1 / p) * (1 / m) ^ (1 - 1 / p) ≤
        (1 / p) * (|q.1| ^ p / I) + (1 - 1 / p) * (1 / m) :=
      Real.geom_mean_le_arith_mean2_weighted (le_of_lt hinv_p_pos) (le_of_lt hinv_q_pos)
        (by positivity) (by positivity) hsum_w
    have hlhs : A * B * ((|q.1| ^ p / I) ^ (1 / p) * (1 / m) ^ (1 - 1 / p)) = |q.1| := by
      rw [Real.div_rpow (by positivity) (le_of_lt hI_pos),
          Real.div_rpow zero_le_one (le_of_lt hm_pos), Real.one_rpow,
          ← Real.rpow_mul (abs_nonneg q.1), mul_one_div_cancel (ne_of_gt hp0), Real.rpow_one]
      dsimp [A, B]
      field_simp [ne_of_gt hA_pos, ne_of_gt hB_pos]
    calc |q.1| = A * B * ((|q.1| ^ p / I) ^ (1 / p) * (1 / m) ^ (1 - 1 / p)) := hlhs.symm
      _ ≤ A * B * ((1 / p) * (|q.1| ^ p / I) + (1 - 1 / p) * (1 / m)) :=
          mul_le_mul_of_nonneg_left hq_young (by positivity)
  have hint_rhs : IntegrableOn (fun q : ℝ × Bool => A * B * ((1 / p) * (|q.1| ^ p / I) + (1 - 1 / p) * (1 / m))) E μ := by
    refine Integrable.const_mul ?_ (A * B)
    refine Integrable.add ?_ (integrable_const _)
    exact ((hint.div_const I).const_mul (1 / p)).integrableOn
  have hint_lhs : IntegrableOn (fun q : ℝ × Bool => |q.1|) E μ := by
    refine Integrable.mono' hint_rhs ?_ ?_
    · exact (continuous_abs.comp continuous_fst).measurable.aestronglyMeasurable
    · filter_upwards with q
      rw [Real.norm_of_nonneg (abs_nonneg q.1)]
      exact hpt q
  have hint_le : (∫ q in E, |q.1| ∂μ) ≤
      ∫ q in E, A * B * ((1 / p) * (|q.1| ^ p / I) + (1 - 1 / p) * (1 / m)) ∂μ :=
    integral_mono hint_lhs hint_rhs hpt
  have hset_le : (∫ q in E, |q.1| ^ p ∂μ) ≤ I :=
    setIntegral_le_integral hint (Eventually.of_forall (fun q => by positivity))
  have hcalc : (∫ q in E, A * B * ((1 / p) * (|q.1| ^ p / I) + (1 - 1 / p) * (1 / m)) ∂μ) =
      A * B * ((1 / p) * ((∫ q in E, |q.1| ^ p ∂μ) / I) + (1 - 1 / p) * (m / m)) := by
    rw [integral_const_mul, integral_add ((hint.div_const I).const_mul (1 / p)).integrableOn (integrable_const _),
        integral_const_mul, integral_div, setIntegral_const, smul_eq_mul]
    simp only [Measure.real, m]
    ring
  rw [hcalc] at hint_le
  have hfrac1 : (∫ q in E, |q.1| ^ p ∂μ) / I ≤ 1 := (div_le_one hI_pos).mpr hset_le
  have hfrac2 : m / m = 1 := div_self (ne_of_gt hm_pos)
  rw [hfrac2] at hint_le
  have hcomb : (1 / p) * ((∫ q in E, |q.1| ^ p ∂μ) / I) + (1 - 1 / p) * 1 ≤ 1 := by nlinarith
  calc (∫ q in E, |q.1| ∂μ)
      ≤ A * B * ((1 / p) * ((∫ q in E, |q.1| ^ p ∂μ) / I) + (1 - 1 / p) * 1) := hint_le
    _ ≤ A * B * 1 := mul_le_mul_of_nonneg_left hcomb (by positivity)
    _ = A * B := mul_one _

theorem kin_main_proof (K : KineticSystem) :
    K.TrueConvergesInJ1 ∧
    ∀ t s : ℝ, 0 ≤ t → t ≤ K.T → 0 ≤ s → s ≤ K.T →
      ∀ φ ψ : K.AdmissibleTest, K.limitJointCov t φ s ψ = K.openAICov223 t φ s ψ := by
  -- 1. Fourth moments of the increments on the mesh scale, from Lemma 2.2 and the partition split (2.7)-(2.8)
  obtain ⟨C1, ε1, hC1, hε1, hm1⟩ := kin_mark_proof K 1 (by norm_num) (by norm_num) 12 3 (by norm_num) (by norm_num)
  obtain ⟨C2, ε2, hC2, hε2, hm2⟩ := kin_mark_proof K 2 (by norm_num) (by norm_num) 12 3 (by norm_num) (by norm_num)
  obtain ⟨C3, ε3, hC3, hε3, hm3⟩ := kin_mark_proof K 3 (by norm_num) (by norm_num) 12 3 (by norm_num) (by norm_num)
  obtain ⟨C4, ε4, hC4, hε4, hm4⟩ := kin_mark_proof K 4 (by norm_num) (by norm_num) 12 3 (by norm_num) (by norm_num)
  obtain ⟨C_p, hCp, hsplit⟩ := K.fourthMomentCumulantSplit
  set C_m := max (max C1 C2) (max C3 C4)
  have hCm_nn : 0 ≤ C_m := le_trans hC1 (le_trans (le_max_left _ _) (le_max_left _ _))
  have hC1m : C1 ≤ C_m := le_trans (le_max_left _ _) (le_max_left _ _)
  have hC2m : C2 ≤ C_m := le_trans (le_max_right _ _) (le_max_left _ _)
  have hC3m : C3 ≤ C_m := le_trans (le_max_left _ _) (le_max_right _ _)
  have hC4m : C4 ≤ C_m := le_trans (le_max_right _ _) (le_max_right _ _)
  set ε_m := min (min (min ε1 ε2) (min ε3 ε4)) (min (1 / 2) (Real.sqrt K.T))
  have hεm_pos : 0 < ε_m :=
    lt_min (lt_min (lt_min hε1 hε2) (lt_min hε3 hε4)) (lt_min (by norm_num) (Real.sqrt_pos.mpr K.hT))
  have hmesh_bound :
      ∃ C' ε₂ : ℝ, 0 ≤ C' ∧ 0 < ε₂ ∧
        ∀ u w ε : ℝ, 0 ≤ u → w ≤ K.T → 0 < ε → ε ≤ ε₂ → (K.T / (Nat.ceil (K.T / ε ^ 2) : ℝ)) ≤ w - u →
          K.fourthMomentIncrement u w ε ≤ C' * (w - u) ^ 2 := by
    set C_4th := max (12 * C_p * C_m) (3 * (6 * C_p * C_m) ^ 2)
    refine ⟨C_4th * 3, ε_m, by positivity, hεm_pos, ?_⟩
    intro u w ε hu hw hε hεle hgap
    have hε1' : ε ≤ ε1 := le_trans hεle (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))
    have hε2' : ε ≤ ε2 := le_trans hεle (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _)))
    have hε3' : ε ≤ ε3 := le_trans hεle (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
    have hε4' : ε ≤ ε4 := le_trans hεle (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
    have hε_half : ε ≤ 1 / 2 := le_trans hεle (le_trans (min_le_right _ _) (min_le_left _ _))
    have hε_sqrtT : ε ≤ Real.sqrt K.T := le_trans hεle (le_trans (min_le_right _ _) (min_le_right _ _))
    have hε2_pos : 0 < ε ^ 2 := by positivity
    have hε2_le_T : ε ^ 2 ≤ K.T := by
      calc ε ^ 2 ≤ (Real.sqrt K.T) ^ 2 := pow_le_pow_left₀ (le_of_lt hε) hε_sqrtT 2
        _ = K.T := Real.sq_sqrt (le_of_lt K.hT)
    have hceil_le : (Nat.ceil (K.T / ε ^ 2) : ℝ) ≤ 2 * (K.T / ε ^ 2) := by
      have h1 : (Nat.ceil (K.T / ε ^ 2) : ℝ) < K.T / ε ^ 2 + 1 :=
        Nat.ceil_lt_add_one (le_of_lt (div_pos K.hT hε2_pos))
      have h2 : 1 ≤ K.T / ε ^ 2 := (one_le_div hε2_pos).mpr hε2_le_T
      linarith
    have hhalf_le_gap : (1 / 2 : ℝ) * ε ^ 2 ≤ w - u := by
      have hceil_pos : (0 : ℝ) < (Nat.ceil (K.T / ε ^ 2) : ℝ) := by
        exact_mod_cast Nat.ceil_pos.mpr (div_pos K.hT hε2_pos)
      have hstep : (1 / 2 : ℝ) * ε ^ 2 ≤ K.T / (Nat.ceil (K.T / ε ^ 2) : ℝ) := by
        rw [le_div_iff₀ hceil_pos]
        have heq : (1 / 2 : ℝ) * ε ^ 2 * (2 * (K.T / ε ^ 2)) = K.T := by
          field_simp [ne_of_gt hε2_pos]
        calc (1 / 2 : ℝ) * ε ^ 2 * (Nat.ceil (K.T / ε ^ 2) : ℝ)
            ≤ (1 / 2 : ℝ) * ε ^ 2 * (2 * (K.T / ε ^ 2)) :=
              mul_le_mul_of_nonneg_left hceil_le (by positivity)
          _ = K.T := heq
      exact le_trans hstep hgap
    have huw : u ≤ w := by linarith [hε2_pos]
    have hε3_le_gap : ε ^ (3 : ℝ) ≤ w - u := by
      have h3 : ε ^ (3 : ℝ) = ε ^ 3 := by norm_cast
      rw [h3]
      have : ε ^ 3 ≤ (1 / 2 : ℝ) * ε ^ 2 := by nlinarith [hε, hε_half, hε2_pos]
      linarith
    set ts := K.obsTimesPair u w
    have hu1 := (hm1 ts u w ε hu huw hw hε hε1').1
    have hu2 := (hm2 ts u w ε hu huw hw hε hε2').1
    have hu3 := (hm3 ts u w ε hu huw hw hε hε3').1
    have hu4 := (hm4 ts u w ε hu huw hw hε hε4').1
    have hb1 := (hm1 ts u w ε hu huw hw hε hε1').2
    have hb2 := (hm2 ts u w ε hu huw hw hε hε2').2
    have hb3 := (hm3 ts u w ε hu huw hw hε hε3').2
    have hb4 := (hm4 ts u w ε hu huw hw hε hε4').2
    have hsp := hsplit u w ε hu huw hw hε
    dsimp only at hsp
    set μ := (ε ^ 2)⁻¹
    have hμ_pos : 0 < μ := inv_pos.mpr hε2_pos
    have hμ_mul_ε2 : μ * ε ^ 2 = 1 := inv_mul_cancel₀ (ne_of_gt hε2_pos)
    have hgap_sum : (w - u) + ε ^ (3 : ℝ) ≤ 2 * (w - u) := by linarith
    have hm1' : μ * ((w - u) * K.cumulantVar 1 12 ts ε + K.markedCumulantVar 1 12 ts u w ε) ≤
        3 * C_m * (μ * (w - u)) := by
      have h0u : (w - u) * K.cumulantVar 1 12 ts ε ≤ C_m * (w - u) := by
        calc (w - u) * K.cumulantVar 1 12 ts ε
            ≤ (w - u) * (C1 * (ε ^ 2) ^ (1 - 1)) := mul_le_mul_of_nonneg_left hu1 (sub_nonneg.mpr huw)
          _ = C1 * (w - u) := by simp; ring
          _ ≤ C_m * (w - u) := mul_le_mul_of_nonneg_right hC1m (sub_nonneg.mpr huw)
      have h0m : K.markedCumulantVar 1 12 ts u w ε ≤ C_m * (2 * (w - u)) := by
        calc K.markedCumulantVar 1 12 ts u w ε
            ≤ C1 * (ε ^ 2) ^ (1 - 1) * ((w - u) + ε ^ (3 : ℝ)) := hb1
          _ = C1 * ((w - u) + ε ^ (3 : ℝ)) := by simp
          _ ≤ C_m * (2 * (w - u)) := mul_le_mul hC1m hgap_sum (by positivity) hCm_nn
      calc μ * ((w - u) * K.cumulantVar 1 12 ts ε + K.markedCumulantVar 1 12 ts u w ε)
          ≤ μ * (3 * C_m * (w - u)) := mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hμ_pos)
        _ = 3 * C_m * (μ * (w - u)) := by ring
    have hm2' : μ ^ 2 * ((w - u) * K.cumulantVar 2 12 ts ε + K.markedCumulantVar 2 12 ts u w ε) ≤
        3 * C_m * (μ * (w - u)) := by
      have h0u : (w - u) * K.cumulantVar 2 12 ts ε ≤ C_m * ε ^ 2 * (w - u) := by
        calc (w - u) * K.cumulantVar 2 12 ts ε
            ≤ (w - u) * (C2 * (ε ^ 2) ^ (2 - 1)) := mul_le_mul_of_nonneg_left hu2 (sub_nonneg.mpr huw)
          _ = C2 * ε ^ 2 * (w - u) := by simp; ring
          _ ≤ C_m * ε ^ 2 * (w - u) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC2m (le_of_lt hε2_pos)) (sub_nonneg.mpr huw)
      have h0m : K.markedCumulantVar 2 12 ts u w ε ≤ C_m * ε ^ 2 * (2 * (w - u)) := by
        calc K.markedCumulantVar 2 12 ts u w ε
            ≤ C2 * (ε ^ 2) ^ (2 - 1) * ((w - u) + ε ^ (3 : ℝ)) := hb2
          _ = C2 * ε ^ 2 * ((w - u) + ε ^ (3 : ℝ)) := by simp
          _ ≤ C_m * ε ^ 2 * (2 * (w - u)) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hC2m (le_of_lt hε2_pos)) hgap_sum (by positivity) (by positivity)
      calc μ ^ 2 * ((w - u) * K.cumulantVar 2 12 ts ε + K.markedCumulantVar 2 12 ts u w ε)
          ≤ μ ^ 2 * (3 * C_m * ε ^ 2 * (w - u)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 3 * C_m * ((μ * ε ^ 2) * (μ * (w - u))) := by ring
        _ = 3 * C_m * (μ * (w - u)) := by rw [hμ_mul_ε2, one_mul]
    have hm3' : μ ^ 3 * ((w - u) * K.cumulantVar 3 12 ts ε + K.markedCumulantVar 3 12 ts u w ε) ≤
        3 * C_m * (μ * (w - u)) := by
      have h0u : (w - u) * K.cumulantVar 3 12 ts ε ≤ C_m * (ε ^ 2) ^ 2 * (w - u) := by
        calc (w - u) * K.cumulantVar 3 12 ts ε
            ≤ (w - u) * (C3 * (ε ^ 2) ^ (3 - 1)) := mul_le_mul_of_nonneg_left hu3 (sub_nonneg.mpr huw)
          _ = C3 * (ε ^ 2) ^ 2 * (w - u) := by norm_num; ring
          _ ≤ C_m * (ε ^ 2) ^ 2 * (w - u) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC3m (by positivity)) (sub_nonneg.mpr huw)
      have h0m : K.markedCumulantVar 3 12 ts u w ε ≤ C_m * (ε ^ 2) ^ 2 * (2 * (w - u)) := by
        calc K.markedCumulantVar 3 12 ts u w ε
            ≤ C3 * (ε ^ 2) ^ (3 - 1) * ((w - u) + ε ^ (3 : ℝ)) := hb3
          _ = C3 * (ε ^ 2) ^ 2 * ((w - u) + ε ^ (3 : ℝ)) := by norm_num
          _ ≤ C_m * (ε ^ 2) ^ 2 * (2 * (w - u)) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hC3m (by positivity)) hgap_sum (by positivity) (by positivity)
      calc μ ^ 3 * ((w - u) * K.cumulantVar 3 12 ts ε + K.markedCumulantVar 3 12 ts u w ε)
          ≤ μ ^ 3 * (3 * C_m * (ε ^ 2) ^ 2 * (w - u)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 3 * C_m * ((μ * ε ^ 2) ^ 2 * (μ * (w - u))) := by ring
        _ = 3 * C_m * (μ * (w - u)) := by rw [hμ_mul_ε2]; ring
    have hm4' : μ ^ 4 * ((w - u) * K.cumulantVar 4 12 ts ε + K.markedCumulantVar 4 12 ts u w ε) ≤
        3 * C_m * (μ * (w - u)) := by
      have h0u : (w - u) * K.cumulantVar 4 12 ts ε ≤ C_m * (ε ^ 2) ^ 3 * (w - u) := by
        calc (w - u) * K.cumulantVar 4 12 ts ε
            ≤ (w - u) * (C4 * (ε ^ 2) ^ (4 - 1)) := mul_le_mul_of_nonneg_left hu4 (sub_nonneg.mpr huw)
          _ = C4 * (ε ^ 2) ^ 3 * (w - u) := by norm_num; ring
          _ ≤ C_m * (ε ^ 2) ^ 3 * (w - u) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC4m (by positivity)) (sub_nonneg.mpr huw)
      have h0m : K.markedCumulantVar 4 12 ts u w ε ≤ C_m * (ε ^ 2) ^ 3 * (2 * (w - u)) := by
        calc K.markedCumulantVar 4 12 ts u w ε
            ≤ C4 * (ε ^ 2) ^ (4 - 1) * ((w - u) + ε ^ (3 : ℝ)) := hb4
          _ = C4 * (ε ^ 2) ^ 3 * ((w - u) + ε ^ (3 : ℝ)) := by norm_num
          _ ≤ C_m * (ε ^ 2) ^ 3 * (2 * (w - u)) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hC4m (by positivity)) hgap_sum (by positivity) (by positivity)
      calc μ ^ 4 * ((w - u) * K.cumulantVar 4 12 ts ε + K.markedCumulantVar 4 12 ts u w ε)
          ≤ μ ^ 4 * (3 * C_m * (ε ^ 2) ^ 3 * (w - u)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 3 * C_m * ((μ * ε ^ 2) ^ 3 * (μ * (w - u))) := by ring
        _ = 3 * C_m * (μ * (w - u)) := by rw [hμ_mul_ε2]; ring
    have hcum2 : |K.incCum2 u w ε| ≤ 6 * C_p * C_m * (μ * (w - u)) := by
      have h2 : |K.incCum2 u w ε| ≤ C_p *
        (μ * ((w - u) * K.cumulantVar 1 12 ts ε + K.markedCumulantVar 1 12 ts u w ε) +
         μ ^ 2 * ((w - u) * K.cumulantVar 2 12 ts ε + K.markedCumulantVar 2 12 ts u w ε)) := hsp.2.1
      have hsum : μ * ((w - u) * K.cumulantVar 1 12 ts ε + K.markedCumulantVar 1 12 ts u w ε) +
          μ ^ 2 * ((w - u) * K.cumulantVar 2 12 ts ε + K.markedCumulantVar 2 12 ts u w ε) ≤
          6 * C_m * (μ * (w - u)) := by linarith [hm1', hm2']
      exact le_trans h2 (by
        have hmul := mul_le_mul_of_nonneg_left hsum hCp
        linarith [show C_p * (6 * C_m * (μ * (w - u))) = 6 * C_p * C_m * (μ * (w - u)) by ring])
    have hcum4 : |K.incCum4 u w ε| ≤ 12 * C_p * C_m * (μ * (w - u)) := by
      have h4 : |K.incCum4 u w ε| ≤ C_p *
        (μ * ((w - u) * K.cumulantVar 1 12 ts ε + K.markedCumulantVar 1 12 ts u w ε) +
         μ ^ 2 * ((w - u) * K.cumulantVar 2 12 ts ε + K.markedCumulantVar 2 12 ts u w ε) +
         μ ^ 3 * ((w - u) * K.cumulantVar 3 12 ts ε + K.markedCumulantVar 3 12 ts u w ε) +
         μ ^ 4 * ((w - u) * K.cumulantVar 4 12 ts ε + K.markedCumulantVar 4 12 ts u w ε)) := hsp.2.2
      have hsum : μ * ((w - u) * K.cumulantVar 1 12 ts ε + K.markedCumulantVar 1 12 ts u w ε) +
          μ ^ 2 * ((w - u) * K.cumulantVar 2 12 ts ε + K.markedCumulantVar 2 12 ts u w ε) +
          μ ^ 3 * ((w - u) * K.cumulantVar 3 12 ts ε + K.markedCumulantVar 3 12 ts u w ε) +
          μ ^ 4 * ((w - u) * K.cumulantVar 4 12 ts ε + K.markedCumulantVar 4 12 ts u w ε) ≤
          12 * C_m * (μ * (w - u)) := by linarith [hm1', hm2', hm3', hm4']
      exact le_trans h4 (by
        have hmul := mul_le_mul_of_nonneg_left hsum hCp
        linarith [show C_p * (12 * C_m * (μ * (w - u))) = 12 * C_p * C_m * (μ * (w - u)) by ring])
    have hcum2_sq : (K.incCum2 u w ε) ^ 2 ≤ (6 * C_p * C_m) ^ 2 * (μ * (w - u)) ^ 2 := by
      have hsq : |K.incCum2 u w ε| ^ 2 ≤ (6 * C_p * C_m * (μ * (w - u))) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hcum2 2
      rw [sq_abs] at hsq
      linarith [show (6 * C_p * C_m * (μ * (w - u))) ^ 2 = (6 * C_p * C_m) ^ 2 * (μ * (w - u)) ^ 2 by ring]
    have h4th_reg : μ⁻¹ ^ 2 * (μ * (w - u) + (μ * (w - u)) ^ 2) ≤ (1 + ((1 / 2 : ℝ))⁻¹) * (w - u) ^ 2 :=
      fourth_moment_regime_bound_proof μ (1 / 2) (w - u) hμ_pos (by norm_num)
        (by simpa [μ, div_eq_mul_inv, inv_inv] using hhalf_le_gap)
    have hC4th_1 : 12 * C_p * C_m ≤ C_4th := le_max_left _ _
    have hC4th_2 : 3 * (6 * C_p * C_m) ^ 2 ≤ C_4th := le_max_right _ _
    calc K.fourthMomentIncrement u w ε
        ≤ μ⁻¹ ^ 2 * (|K.incCum4 u w ε| + 3 * (K.incCum2 u w ε) ^ 2) := hsp.1
      _ ≤ μ⁻¹ ^ 2 * (C_4th * (μ * (w - u)) + C_4th * (μ * (w - u)) ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply add_le_add
          · exact le_trans hcum4 (mul_le_mul_of_nonneg_right hC4th_1 (by positivity))
          · calc 3 * (K.incCum2 u w ε) ^ 2
                ≤ 3 * ((6 * C_p * C_m) ^ 2 * (μ * (w - u)) ^ 2) :=
                  mul_le_mul_of_nonneg_left hcum2_sq (by norm_num)
              _ = (3 * (6 * C_p * C_m) ^ 2) * (μ * (w - u)) ^ 2 := by ring
              _ ≤ C_4th * (μ * (w - u)) ^ 2 :=
                  mul_le_mul_of_nonneg_right hC4th_2 (sq_nonneg _)
      _ = C_4th * (μ⁻¹ ^ 2 * (μ * (w - u) + (μ * (w - u)) ^ 2)) := by ring
      _ ≤ C_4th * ((1 + ((1 / 2 : ℝ))⁻¹) * (w - u) ^ 2) :=
          mul_le_mul_of_nonneg_left h4th_reg (le_trans (by positivity) hC4th_1)
      _ = C_4th * 3 * (w - u) ^ 2 := by norm_num; ring
  have hinterp := K.interpFromMeshBound hmesh_bound
  have hdist_tendsto : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun ε => K.interpDistTailProb ε δ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    intro δ hδ
    obtain ⟨C_osc, ε_osc, hCosc, hεosc, hosc⟩ := K.cellOscBound
    have hup := (piecewise_linear_interpolant_fourth_moment_and_union_bound_proof
      K.T 0 C_osc δ K.hT le_rfl hCosc hδ).2
    have hmem : Set.Ioc (0 : ℝ) ε_osc ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) := Ioc_mem_nhdsGT hεosc
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [hmem] with ε hε
      exact (hosc ε δ hε.1 hε.2 hδ).1
    · filter_upwards [hmem] with ε hε
      exact (hosc ε δ hε.1 hε.2 hδ).2
  have htight : K.PastedTightInJ1 :=
    K.tightnessFromInterpAndTail hinterp hdist_tendsto K.fixedTimeProjTailVanishes
  -- 2. Convergence of the covariances from compact to admissible tests (three-epsilon argument)
  have hcov_tendsto : ∀ t s : ℝ, 0 ≤ t → t ≤ K.T → 0 ≤ s → s ≤ K.T →
      ∀ φ ψ : K.AdmissibleTest,
        Tendsto (fun ε => K.pastedCov ε t φ s ψ) (nhdsWithin 0 (Set.Ioi 0))
          (nhds (K.openAICov223 t φ s ψ)) := by
    intro t s ht htT hs hsT φ ψ
    rw [Metric.tendsto_nhds]
    intro δ hδ
    obtain ⟨C_cov, ε_cov, hCcov, hεcov, hunif⟩ := K.pastedCovApproxUniform t s ht htT hs hsT φ ψ
    have hlim_cov := Metric.tendsto_nhds.mp (K.openAICovApproxConverges t s ht htT hs hsT φ ψ)
      (δ / 3) (by positivity)
    have hlim_errφ := Metric.tendsto_nhds.mp (K.compactCutoffApproximation φ)
      (δ / (6 * (C_cov + 1))) (by positivity)
    have hlim_errψ := Metric.tendsto_nhds.mp (K.compactCutoffApproximation ψ)
      (δ / (6 * (C_cov + 1))) (by positivity)
    obtain ⟨m, hm1, hm2, hm3⟩ := (hlim_cov.and (hlim_errφ.and hlim_errψ)).exists
    have hlim_pasted := Metric.tendsto_nhds.mp (K.pastedCompactCovConverges t s ht htT hs hsT φ ψ m)
      (δ / 3) (by positivity)
    have hmem_cov : Set.Ioc (0 : ℝ) ε_cov ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) := Ioc_mem_nhdsGT hεcov
    filter_upwards [hlim_pasted, hmem_cov] with ε hε_p hε_c
    rw [Real.dist_eq] at hε_p hm1 hm2 hm3 ⊢
    simp only [sub_zero] at hm2 hm3
    have herr_sum : C_cov * (K.compactApproxErr φ m + K.compactApproxErr ψ m) < δ / 3 := by
      have h1 : K.compactApproxErr φ m < δ / (6 * (C_cov + 1)) := lt_of_le_of_lt (le_abs_self _) hm2
      have h2 : K.compactApproxErr ψ m < δ / (6 * (C_cov + 1)) := lt_of_le_of_lt (le_abs_self _) hm3
      have h3 : K.compactApproxErr φ m + K.compactApproxErr ψ m < δ / (3 * (C_cov + 1)) := by
        have hsum_eq : δ / (6 * (C_cov + 1)) + δ / (6 * (C_cov + 1)) = δ / (3 * (C_cov + 1)) := by
          field_simp [show C_cov + 1 ≠ 0 by linarith]; ring
        linarith
      have h4 : C_cov * (δ / (3 * (C_cov + 1))) < δ / 3 := by
        have hpos : (0 : ℝ) < 3 * (C_cov + 1) := by linarith
        rw [show C_cov * (δ / (3 * (C_cov + 1))) = (C_cov * δ) / (3 * (C_cov + 1)) by ring]
        rw [div_lt_div_iff₀ hpos (by norm_num : (0 : ℝ) < 3)]
        nlinarith
      by_cases hC0 : C_cov = 0
      · subst hC0; simp; positivity
      · have hCpos : 0 < C_cov := lt_of_le_of_ne hCcov (Ne.symm hC0)
        exact lt_trans (mul_lt_mul_of_pos_left h3 hCpos) h4
    have htr1 := hunif m ε hε_c.1 hε_c.2
    have htri : |K.pastedCov ε t φ s ψ - K.openAICov223 t φ s ψ| ≤
        |K.pastedCov ε t φ s ψ - K.pastedCov ε t (K.compactApprox φ m) s (K.compactApprox ψ m)| +
        |K.pastedCov ε t (K.compactApprox φ m) s (K.compactApprox ψ m) -
          K.openAICov223 t (K.compactApprox φ m) s (K.compactApprox ψ m)| +
        |K.openAICov223 t (K.compactApprox φ m) s (K.compactApprox ψ m) -
          K.openAICov223 t φ s ψ| := by
      calc |K.pastedCov ε t φ s ψ - K.openAICov223 t φ s ψ|
          = |(K.pastedCov ε t φ s ψ - K.pastedCov ε t (K.compactApprox φ m) s (K.compactApprox ψ m)) +
             ((K.pastedCov ε t (K.compactApprox φ m) s (K.compactApprox ψ m) -
               K.openAICov223 t (K.compactApprox φ m) s (K.compactApprox ψ m)) +
              (K.openAICov223 t (K.compactApprox φ m) s (K.compactApprox ψ m) -
               K.openAICov223 t φ s ψ))| := by ring_nf
        _ ≤ |K.pastedCov ε t φ s ψ - K.pastedCov ε t (K.compactApprox φ m) s (K.compactApprox ψ m)| +
            |(K.pastedCov ε t (K.compactApprox φ m) s (K.compactApprox ψ m) -
              K.openAICov223 t (K.compactApprox φ m) s (K.compactApprox ψ m)) +
             (K.openAICov223 t (K.compactApprox φ m) s (K.compactApprox ψ m) -
              K.openAICov223 t φ s ψ)| := abs_add_le _ _
        _ ≤ _ := by
            have htri2 := abs_add_le
              (K.pastedCov ε t (K.compactApprox φ m) s (K.compactApprox ψ m) -
               K.openAICov223 t (K.compactApprox φ m) s (K.compactApprox ψ m))
              (K.openAICov223 t (K.compactApprox φ m) s (K.compactApprox ψ m) -
               K.openAICov223 t φ s ψ)
            linarith
    linarith
  obtain ⟨hfdd, hcov⟩ := K.extendFddFromCovConvergence K.pastedCompactFdd hcov_tendsto
  -- 3. Decay of the exact centering, from Hölder's inequality and [O, Proposition 7.1]
  set p := (1 + K.η) / K.η + 1
  have hp_gt : (1 + K.η) / K.η < p := by dsimp [p]; linarith
  have hp1 : 1 < p := by
    have hpos : 0 < (1 + K.η) / K.η := div_pos (by linarith [K.hη]) K.hη
    dsimp [p]; linarith
  obtain ⟨C_E, ε_d, hCE, hεd, hPE⟩ := K.discrepancyRate
  obtain ⟨M_p, ε_m', hMp, hεm', hMom⟩ := K.energyMomentBound p hp1
  obtain ⟨C_sh, ε_sh, hCsh, hεsh, hSh⟩ := K.centeringShiftByEnergy
  set ε_all := min ε_d (min ε_m' ε_sh)
  have hεall_pos : 0 < ε_all := lt_min hεd (lt_min hεm' hεsh)
  have hdec := discrepancy_centering_decay_proof K.η C_E (C_sh * M_p ^ (1 / p)) p K.hη hCE
    (by positivity) hp_gt
    (fun ε => (K.jointEnergyLaw ε {q : ℝ × Bool | q.2 = true}).toReal) K.centeringShift ε_all hεall_pos
    (fun ε hε hle => ⟨ENNReal.toReal_nonneg, hPE ε hε (le_trans hle (min_le_left _ _))⟩)
    (fun ε hε hle => by
      have := K.hJointEnergyLawProb ε hε
      have hsh := hSh ε hε (le_trans hle (le_trans (min_le_right _ _) (min_le_right _ _)))
      have hmom := hMom ε hε (le_trans hle (le_trans (min_le_right _ _) (min_le_left _ _)))
      have hhol := holder_set_integral_abs_prod (K.jointEnergyLaw ε) {q : ℝ × Bool | q.2 = true}
        p hp1 hmom.1
      have hMp_le : (∫ q : ℝ × Bool, |q.1| ^ p ∂(K.jointEnergyLaw ε)) ^ (1 / p) ≤ M_p ^ (1 / p) :=
        Real.rpow_le_rpow (integral_nonneg (fun q => by positivity)) hmom.2 (by positivity)
      have hq_nn : 0 ≤ (K.jointEnergyLaw ε {q : ℝ × Bool | q.2 = true}).toReal ^ (1 - 1 / p) :=
        Real.rpow_nonneg ENNReal.toReal_nonneg _
      refine ⟨hsh.1, ?_⟩
      calc K.centeringShift ε
          ≤ C_sh * ε⁻¹ * ∫ q in {q : ℝ × Bool | q.2 = true}, |q.1| ∂(K.jointEnergyLaw ε) := hsh.2
        _ ≤ C_sh * ε⁻¹ * ((∫ q : ℝ × Bool, |q.1| ^ p ∂(K.jointEnergyLaw ε)) ^ (1 / p) *
              (K.jointEnergyLaw ε {q : ℝ × Bool | q.2 = true}).toReal ^ (1 - 1 / p)) :=
            mul_le_mul_of_nonneg_left hhol (by positivity)
        _ ≤ C_sh * ε⁻¹ * (M_p ^ (1 / p) *
              (K.jointEnergyLaw ε {q : ℝ × Bool | q.2 = true}).toReal ^ (1 - 1 / p)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hMp_le hq_nn) (by positivity)
        _ = C_sh * M_p ^ (1 / p) * ε⁻¹ *
              (K.jointEnergyLaw ε {q : ℝ × Bool | q.2 = true}).toReal ^ (1 - 1 / p) := by ring)
  exact ⟨K.transferToTrueMotion htight hfdd hdec.1 hdec.2, hcov⟩

theorem vol_prop_proof (V : VolumeSystem) :
    (∀ R : ℝ, V.R₀ ≤ R → ∀ L : List V.InvariantTest, V.FixedRDiluteLimit R L) ∧
    (∀ L : List V.InvariantTest, V.VolumeLimitInD L) ∧
    (∀ t s : ℝ, 0 ≤ t → t ≤ V.T → 0 ≤ s → s ≤ V.T →
      ∀ h k : V.InvariantTest,
        Tendsto (fun R => V.finiteCloudCov R t h s k) atTop (nhds (V.wholeSpaceCov t h s k)) ∧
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
  have hcut_tendsto : Tendsto (fun R => V.cutoffDiff R V.N_sub) atTop (nhds 0) := by
    have hupper : Tendsto (fun R => ((2 : ℝ) ^ V.N_sub - 1) * (2 * V.cutoffResidual R))
        atTop (nhds 0) := by
      have h := (V.cutoffResidualVanishes.const_mul 2).const_mul ((2 : ℝ) ^ V.N_sub - 1)
      simpa using h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [eventually_ge_atTop V.R₀] with R hR
      exact V.cutoffDiffNonneg R hR V.N_sub
    · filter_upwards [eventually_ge_atTop V.R₀] with R hR
      exact cutoff_bootstrap_and_mild_series_convergence_proof.1 V.N_sub (V.cutoffDiff R)
        (V.cutoffResidual R) (V.hCutoffResidualNonneg R) (V.cutoffDiffZero R hR)
        (V.cutoffBootstrapStep R hR)
  have hcov_lim : ∀ t s : ℝ, 0 ≤ t → t ≤ V.T → 0 ≤ s → s ≤ V.T →
      ∀ h k : V.InvariantTest,
        Tendsto (fun R => V.finiteCloudCov R t h s k) atTop (nhds (V.wholeSpaceCov t h s k)) := by
    intro t s ht htT hs hsT h k
    obtain ⟨C_hk, hChk, hdom⟩ := V.mildCovDominated t s ht htT hs hsT h k
    have hterm := V.mildCovTermwiseLimit hcut_tendsto t s ht htT hs hsT h k
    have hseries := cutoff_bootstrap_and_mild_series_convergence_proof.2 V.R₀
      (fun R n => V.mildCovTermR R t h s k n) (V.mildCovTermLim t h s k)
      (fun n => C_hk * ((V.C_κ * V.T) ^ n / (n.factorial : ℝ) *
        (1 + Real.sqrt ((n : ℝ) / (V.b₁ - V.b₀))) ^ n))
      (hsum.mul_left C_hk) hdom hterm
    rw [show V.wholeSpaceCov t h s k = ∑' n : ℕ, V.mildCovTermLim t h s k n from
      (V.wholeSpaceCovEqSeries t s ht htT hs hsT h k).1]
    refine hseries.congr' ?_
    filter_upwards [eventually_ge_atTop V.R₀] with R hR
    exact (V.finiteCloudCovEqSeries R t s hR ht htT hs hsT h k).symm
  have htight4 : ∃ C₄ : ℝ, 0 ≤ C₄ ∧ ∀ R : ℝ, V.R₀ ≤ R →
      ∀ t s : ℝ, 0 ≤ t → t ≤ V.T → 0 ≤ s → s ≤ V.T →
      ∀ h : V.InvariantTest,
        3 * (V.finiteCloudCov R t h t h + V.finiteCloudCov R s h s h - 2 * V.finiteCloudCov R t h s h) ^ 2 ≤
          C₄ * (V.testH1Norm h) ^ 4 * |t - s| ^ 4 := by
    obtain ⟨C_inc, hCinc, hinc⟩ := V.invariantIncrementBound
    refine ⟨3 * C_inc ^ 4, by positivity, ?_⟩
    intro R hR t s ht htT hs hsT h
    have hv := hinc R hR t s ht htT hs hsT h
    have hv_nn := V.hCovIncNonneg R t s hR ht htT hs hsT h
    have hv_sq := pow_le_pow_left₀ hv_nn hv 2
    have hrhs : ((C_inc * V.testH1Norm h * |t - s|) ^ 2) ^ 2 =
        C_inc ^ 4 * (V.testH1Norm h) ^ 4 * |t - s| ^ 4 := by ring
    linarith [mul_le_mul_of_nonneg_left (hrhs ▸ hv_sq) (by norm_num : (0 : ℝ) ≤ 3)]
  refine ⟨hfixed, V.volumeLimitFromCovAndTightness hfixed hcov_lim htight4, ?_⟩
  intro t s ht htT hs hsT h k
  exact ⟨hcov_lim t s ht htT hs hsT h k, (V.wholeSpaceCovEqSeries t s ht htT hs hsT h k).2⟩

end HardSphereFluctuations.Proofs
