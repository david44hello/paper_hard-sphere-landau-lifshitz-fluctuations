-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.Background
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Gronwall's lemma with a decreasing Gaussian exponent

On a step of length `ℓ` the exponent decreases at the rate `β = 1/(10 ℓ)`. The time integral of
`m(v) e^{-β (t - r) |v|²}` is at most `4 ℓ` for every `v`, so a bound on a short step improves by the factor `1/2`.
-/

namespace HardSphereFluctuations.Proofs.Background.PositivityAux

open scoped BigOperators
open MeasureTheory Set

lemma normSq3_nonneg (v : Vec3) : 0 ≤ normSq3 v := by
  unfold normSq3 dot3
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

lemma weightM_nonneg (v : Vec3) : 0 ≤ weightM v := Real.sqrt_nonneg _

lemma weightM_sq (v : Vec3) : weightM v ^ 2 = 1 + normSq3 v :=
  Real.sq_sqrt (by linarith [normSq3_nonneg v])

/-- `q ∫_a^t β e^{-β (t - r) q} dr ≤ 1`. -/
lemma mul_integral_exp_le (β q a t : ℝ) :
    β * q * ∫ r in a..t, Real.exp (-(β * (t - r) * q)) ≤ 1 := by
  have hd : ∀ r ∈ uIcc a t, HasDerivAt (fun s => Real.exp (-(β * (t - s) * q)))
      (β * q * Real.exp (-(β * (t - r) * q))) r := fun r _ => by
    have h1 : HasDerivAt (fun s : ℝ => -(β * (t - s) * q)) (-(β * (-1) * q)) r :=
      ((((hasDerivAt_id r).const_sub t).const_mul β).mul_const q).neg
    refine h1.exp.congr_deriv ?_
    ring
  have hc : Continuous (fun r => β * q * Real.exp (-(β * (t - r) * q))) := by fun_prop
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable a t)]
  simp only [sub_self, mul_zero, zero_mul, neg_zero, Real.exp_zero]
  linarith [Real.exp_pos (-(β * (t - a) * q))]

/-- `m(v) ∫_a^t e^{-β (t - r) |v|²} dr ≤ 4 ℓ` for `β = 1/(10 ℓ)` and `t - a ≤ ℓ`. -/
lemma weight_mul_integral_exp_le {ℓ a t : ℝ} (hℓ : 0 < ℓ) (hat : a ≤ t) (htℓ : t - a ≤ ℓ) (v : Vec3) :
    weightM v * ∫ r in a..t, Real.exp (-(1 / (10 * ℓ) * (t - r) * normSq3 v)) ≤ 4 * ℓ := by
  set q := normSq3 v with hq
  have hq0 : 0 ≤ q := normSq3_nonneg v
  set I := ∫ r in a..t, Real.exp (-(1 / (10 * ℓ) * (t - r) * q)) with hI
  have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg hat fun _ _ => (Real.exp_pos _).le
  have hc : Continuous (fun r : ℝ => Real.exp (-(1 / (10 * ℓ) * (t - r) * q))) := by fun_prop
  have h1 : I ≤ ℓ := by
    have h := intervalIntegral.integral_mono_on (μ := volume) hat (hc.intervalIntegrable a t)
      (intervalIntegrable_const (c := (1 : ℝ))) fun r hr => by
        have : 0 ≤ 1 / (10 * ℓ) * (t - r) * q :=
          mul_nonneg (mul_nonneg (by positivity) (by linarith [hr.2])) hq0
        exact Real.exp_le_one_iff.mpr (by linarith)
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h
    exact h.trans htℓ
  have h2 : q * I ≤ 10 * ℓ := by
    have h := mul_integral_exp_le (1 / (10 * ℓ)) q a t
    rw [← hI, one_div, mul_assoc, inv_mul_le_iff₀ (by positivity), mul_one] at h
    exact h
  have h3 : (weightM v * I) ^ 2 ≤ (4 * ℓ) ^ 2 := by
    rw [mul_pow, weightM_sq, ← hq]
    have h4 : (1 + q) * I ≤ 11 * ℓ := by linarith
    calc (1 + q) * I ^ 2 = ((1 + q) * I) * I := by ring
      _ ≤ (11 * ℓ) * ℓ := mul_le_mul h4 h1 hI0 (by positivity)
      _ ≤ (4 * ℓ) ^ 2 := by nlinarith [sq_nonneg ℓ]
  exact le_of_sq_le_sq h3 (by positivity)

/-- The right side of the comparison on a short step is at most `4 ℓ e^{-α(t) |v|²}`. -/
lemma integral_weight_exp_le {ℓ a t : ℝ} (hℓ : 0 < ℓ) (hat : a ≤ t) (htℓ : t - a ≤ ℓ) (v : Vec3) :
    ∫ r in a..t, weightM v * Real.exp (-((1 / 5 - 1 / (10 * ℓ) * (r - a)) * normSq3 v)) ≤
      4 * ℓ * Real.exp (-((1 / 5 - 1 / (10 * ℓ) * (t - a)) * normSq3 v)) := by
  have he : ∀ r : ℝ, weightM v * Real.exp (-((1 / 5 - 1 / (10 * ℓ) * (r - a)) * normSq3 v)) =
      Real.exp (-((1 / 5 - 1 / (10 * ℓ) * (t - a)) * normSq3 v)) * weightM v *
        Real.exp (-(1 / (10 * ℓ) * (t - r) * normSq3 v)) := fun r => by
    rw [mul_right_comm, ← Real.exp_add, mul_comm]
    congr 2; ring
  simp only [he]
  rw [intervalIntegral.integral_const_mul, mul_assoc, mul_comm (4 * ℓ)]
  exact mul_le_mul_of_nonneg_left (weight_mul_integral_exp_le hℓ hat htℓ v) (Real.exp_pos _).le

/-- The comparison on one step of length `ℓ` with `8 C₁ ℓ ≤ 1`. -/
lemma gronwall_step {C₀ C₁ ℓ a t : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hℓ : 0 < ℓ) (hℓC : 8 * C₁ * ℓ ≤ 1)
    (htℓ : t - a ≤ ℓ) {n : ℝ → Vec3 → Vec3 → ℝ}
    (hb : ∀ r ∈ Icc a t, ∀ x v, n r x v ≤ C₀ * Real.exp (-(normSq3 v / 4)))
    (hstep : ∀ s ∈ Icc a t, ∀ B : ℝ, 0 ≤ B →
      (∀ r ∈ Icc a s, ∀ x v, n r x v ≤ B * Real.exp (-((1 / 5 - 1 / (10 * ℓ) * (r - a)) * normSq3 v))) →
      ∀ x v, n s x v ≤ C₁ * B * ∫ r in a..s, weightM v *
        Real.exp (-((1 / 5 - 1 / (10 * ℓ) * (r - a)) * normSq3 v))) :
    ∀ s ∈ Icc a t, ∀ x v, n s x v ≤ 0 := by
  have hβ : 0 < 1 / (10 * ℓ) := by positivity
  have key : ∀ k : ℕ, ∀ s ∈ Icc a t, ∀ x v,
      n s x v ≤ C₀ * (1 / 2) ^ k * Real.exp (-((1 / 5 - 1 / (10 * ℓ) * (s - a)) * normSq3 v)) := by
    intro k
    induction k with
    | zero =>
      intro s hs x v
      rw [pow_zero, mul_one]
      refine (hb s hs x v).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC₀)
      nlinarith [normSq3_nonneg v, mul_nonneg (mul_nonneg hβ.le (sub_nonneg.mpr hs.1)) (normSq3_nonneg v)]
    | succ k ih =>
      intro s hs x v
      have hB : 0 ≤ C₀ * (1 / 2 : ℝ) ^ k := by positivity
      have h1 := hstep s hs _ hB (fun r hr => ih r ⟨hr.1, hr.2.trans hs.2⟩) x v
      have h2 := integral_weight_exp_le hℓ hs.1 (by linarith [hs.2]) v
      refine h1.trans ((mul_le_mul_of_nonneg_left h2 (mul_nonneg hC₁ hB)).trans ?_)
      set E := Real.exp (-((1 / 5 - 1 / (10 * ℓ) * (s - a)) * normSq3 v))
      have hE : 0 < E := Real.exp_pos _
      calc C₁ * (C₀ * (1 / 2 : ℝ) ^ k) * (4 * ℓ * E) = (8 * C₁ * ℓ) * (C₀ * (1 / 2 : ℝ) ^ k * (1 / 2) * E) := by ring
        _ ≤ 1 * (C₀ * (1 / 2 : ℝ) ^ k * (1 / 2) * E) := mul_le_mul_of_nonneg_right hℓC (by positivity)
        _ = C₀ * (1 / 2 : ℝ) ^ (k + 1) * E := by rw [pow_succ]; ring
  intro s hs x v
  have hlim : Filter.Tendsto (fun k : ℕ => C₀ * (1 / 2 : ℝ) ^ k *
      Real.exp (-((1 / 5 - 1 / (10 * ℓ) * (s - a)) * normSq3 v))) Filter.atTop (nhds 0) := by
    have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul
      C₀).mul_const (Real.exp (-((1 / 5 - 1 / (10 * ℓ) * (s - a)) * normSq3 v)))
    simpa using h
  exact ge_of_tendsto' hlim fun k => key k s hs x v

/-- Gronwall's lemma on `[0, T]`, by steps of a fixed length. -/
lemma gronwall_all {T C₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    {n : ℝ → Vec3 → Vec3 → ℝ} (hn : ∀ t ∈ Icc 0 T, ∀ x v, 0 ≤ n t x v)
    (hb : ∀ t ∈ Icc 0 T, ∀ x v, n t x v ≤ C₀ * Real.exp (-(normSq3 v / 4)))
    (h0 : ∀ x v, n 0 x v = 0)
    (hstep : ∀ a ∈ Icc 0 T, ∀ t ∈ Icc a T, (∀ x v, n a x v = 0) →
      ∀ (β : ℝ) (B : ℝ), 0 < β → β * (t - a) ≤ 1 / 10 → 0 ≤ B →
      (∀ r ∈ Icc a t, ∀ x v, n r x v ≤ B * Real.exp (-((1 / 5 - β * (r - a)) * normSq3 v))) →
      ∀ x v, n t x v ≤ C₁ * B * ∫ r in a..t, weightM v *
        Real.exp (-((1 / 5 - β * (r - a)) * normSq3 v))) :
    ∀ t ∈ Icc 0 T, ∀ x v, n t x v = 0 := by
  set ℓ : ℝ := 1 / (8 * (C₁ + 1)) with hℓdef
  have hℓ : 0 < ℓ := by positivity
  have hℓC : 8 * C₁ * ℓ ≤ 1 := by
    rw [hℓdef, mul_one_div, div_le_one (by positivity)]; linarith
  have key : ∀ k : ℕ, ∀ t ∈ Icc 0 T, t ≤ k * ℓ → ∀ x v, n t x v = 0 := by
    intro k
    induction k with
    | zero =>
      intro t ht htk x v
      have : t = 0 := le_antisymm (by simpa using htk) ht.1
      rw [this]; exact h0 x v
    | succ k ih =>
      intro t ht htk x v
      have ha0 : 0 ≤ max 0 (t - ℓ) := le_max_left _ _
      have hat : max 0 (t - ℓ) ≤ t := max_le ht.1 (by linarith)
      have hlen : t - max 0 (t - ℓ) ≤ ℓ := by linarith [le_max_right 0 (t - ℓ)]
      have hak : max 0 (t - ℓ) ≤ k * ℓ := by
        refine max_le (by positivity) ?_
        push_cast at htk; linarith
      set a := max 0 (t - ℓ)
      have haT : a ∈ Icc 0 T := ⟨ha0, hat.trans ht.2⟩
      have hna := ih a haT hak
      have hIcc : ∀ r ∈ Icc a t, r ∈ Icc 0 T := fun r hr => ⟨ha0.trans hr.1, hr.2.trans ht.2⟩
      refine le_antisymm (gronwall_step hC₀ hC₁ hℓ hℓC hlen (fun r hr => hb r (hIcc r hr)) ?_ t
        (right_mem_Icc.mpr hat) x v) (hn t ht x v)
      intro s hs B hB hr
      refine hstep a haT s ⟨hs.1, hs.2.trans ht.2⟩ hna (1 / (10 * ℓ)) B (by positivity) ?_ hB hr
      rw [one_div, inv_mul_le_iff₀ (by positivity)]
      linarith [hs.2]
  intro t ht
  obtain ⟨k, hk⟩ := exists_nat_ge (t / ℓ)
  exact key k t ht ((div_le_iff₀ hℓ).mp hk)

end HardSphereFluctuations.Proofs.Background.PositivityAux
