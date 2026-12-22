-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.Factorization.Charges
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

/-!
# Sums of measures

Reindexing of sums of measures, products of sums of charges, and the binomial formula
`∑_j c^j / j! ∑_{K ⊆ {1, ..., j}} D(|K|, j - |K|) = ∑_{a, b} (c^a / a!) (c^b / b!) D(a, b)`.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.FactorizationAux

open scoped ENNReal
open MeasureTheory Set Filter Finset

variable {ι κ α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- A sum of measures is reindexed along a map that is a bijection between the summands that are not zero. -/
theorem sum_reindex {f : ι → Measure α} {g : κ → Measure α} (P : κ → Prop) (i : κ → ι) (hP : ∀ k, ¬ P k → g k = 0)
    (hinj : ∀ k k', P k → P k' → i k = i k' → k = k') (hsurj : ∀ x, f x ≠ 0 → ∃ k, P k ∧ i k = x)
    (hfg : ∀ k, P k → f (i k) = g k) : Measure.sum f = Measure.sum g := by
  refine Measure.ext fun s hs => ?_
  rw [Measure.sum_apply _ hs, Measure.sum_apply _ hs]
  have hsupp : ∀ k, g k s ≠ 0 → P k := fun k hk => by
    by_contra h
    exact hk (by rw [hP k h]; rfl)
  refine tsum_eq_tsum_of_ne_zero_bij (fun k : Function.support fun k => g k s => i k) ?_ ?_ ?_
  · exact fun k k' h => Subtype.ext (hinj _ _ (hsupp _ k.2) (hsupp _ k'.2) h)
  · intro x hx
    obtain ⟨k, hk, rfl⟩ := hsurj x fun h => hx (by
      change f x s = 0
      rw [h]
      rfl)
    refine ⟨⟨k, ?_⟩, rfl⟩
    change g k s ≠ 0
    rw [← hfg k hk]
    exact hx
  · exact fun k => by rw [hfg _ (hsupp _ k.2)]

theorem sum_sigma {κ : ι → Type*} (f : (Σ i, κ i) → Measure α) :
    Measure.sum f = Measure.sum fun i => Measure.sum fun k => f ⟨i, k⟩ := by
  refine Measure.ext fun s hs => ?_
  simp only [Measure.sum_apply _ hs]
  exact ENNReal.tsum_sigma' _

/-- A finite sum of measures as a sum over all indices. -/
theorem finset_sum_eq_sum {f : ℕ → Measure α} {n : ℕ} (h : ∀ j, n < j → f j = 0) :
    ∑ j ∈ range (n + 1), f j = Measure.sum f := by
  refine Measure.ext fun s hs => ?_
  rw [Measure.sum_apply _ hs, Measure.finsetSum_apply, tsum_eq_sum (s := range (n + 1))]
  intro j hj
  rw [h j (by simpa using hj)]
  rfl

theorem absolutelyContinuous_sum {f : ι → Measure α} {ν : Measure β} {g : α → β}
    (hg : AEMeasurable g (Measure.sum f)) (h : ∀ i, (f i).map g ≪ ν) : (Measure.sum f).map g ≪ ν := by
  rw [Measure.map_sum hg]
  exact Measure.absolutelyContinuous_sum_left h

/-! ### Products of sums of charges -/

section Charges

variable {A V₁ V₂ : Type} [MeasurableSpace A]

theorem zero_join (ν : Charge (V₂ → A)) : (0 : Charge (V₁ → A)).join ν = 0 := by
  unfold Charge.join
  rw [Measure.zero_prod, Measure.map_zero]

theorem join_zero (ν : Charge (V₁ → A)) : ν.join (0 : Charge (V₂ → A)) = 0 := by
  unfold Charge.join
  rw [Measure.prod_zero, Measure.map_zero]

theorem sum_join_sum [Countable κ] (f : ι → Charge (V₁ → A)) (g : κ → Charge (V₂ → A)) [∀ k, SFinite (g k)] :
    Charge.join (Measure.sum f) (Measure.sum g) = Measure.sum fun p : ι × κ => (f p.1).join (g p.2) := by
  refine Measure.ext_of_lintegral _ fun φ hφ => ?_
  have hm : ∀ k, Measurable fun p₁ : (V₁ → A) × ℤˣ => ∫⁻ p₂, φ (Sum.elim p₁.1 p₂.1, p₁.2 * p₂.2) ∂(g k) := fun k =>
    (hφ.comp measurable_joinMap).lintegral_prod_right'
  rw [lintegral_join _ _ hφ, lintegral_sum_measure, lintegral_sum_measure, ENNReal.tsum_prod']
  refine tsum_congr fun x => ?_
  simp only [lintegral_sum_measure]
  rw [lintegral_tsum fun k => (hm k).aemeasurable]
  exact tsum_congr fun k => (lintegral_join _ _ hφ).symm

theorem smul_join_smul (a b : ℝ≥0∞) (f : Charge (V₁ → A)) (g : Charge (V₂ → A)) [SFinite g] [SFinite (b • g)]
    (hb : b ≠ ∞) : Charge.join (a • f) (b • g) = (a * b) • f.join g := by
  refine Measure.ext_of_lintegral _ fun φ hφ => ?_
  rw [lintegral_join _ _ hφ, lintegral_smul_measure, lintegral_smul_measure, lintegral_join _ _ hφ]
  simp only [lintegral_smul_measure, smul_eq_mul]
  rw [lintegral_const_mul' _ _ hb, mul_assoc]

end Charges

/-! ### The binomial formula -/

theorem tsum_antidiagonal (F : ℕ × ℕ → ℝ≥0∞) : ∑' j, ∑ p ∈ antidiagonal j, F p = ∑' p, F p := by
  rw [← HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq F, ENNReal.tsum_sigma']
  refine tsum_congr fun j => ?_
  rw [tsum_fintype, ← Finset.sum_coe_sort]
  rfl

theorem coefficient {μ : ℝ} (hμ : 0 ≤ μ) (a b : ℕ) :
    ENNReal.ofReal (μ ^ (a + b) / (a + b).factorial) * ((a + b).choose a : ℝ≥0∞) =
      ENNReal.ofReal (μ ^ a / a.factorial) * ENNReal.ofReal (μ ^ b / b.factorial) := by
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have h : (((a + b).choose a : ℕ) : ℝ) * (a.factorial * b.factorial) = (a + b).factorial := by
    have hn := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
    rw [Nat.add_sub_cancel_left, mul_assoc] at hn
    exact_mod_cast hn
  have ha : (a.factorial : ℝ) ≠ 0 := by positivity
  have hb : (b.factorial : ℝ) ≠ 0 := by positivity
  have hab : ((a + b).factorial : ℝ) ≠ 0 := by positivity
  field_simp
  rw [← h, pow_add]
  ring

/-- **The distribution of `j` labels over two sets**, with the weights `μ^j / j!`. -/
theorem binomial_sum {μ : ℝ} (hμ : 0 ≤ μ) (D : ℕ → ℕ → Measure α) :
    (Measure.sum fun j : ℕ => ENNReal.ofReal (μ ^ j / j.factorial) •
      ∑ K : Finset (Fin j), D K.card (j - K.card)) =
    Measure.sum fun p : ℕ × ℕ =>
      (ENNReal.ofReal (μ ^ p.1 / p.1.factorial) * ENNReal.ofReal (μ ^ p.2 / p.2.factorial)) • D p.1 p.2 := by
  refine Measure.ext fun s hs => ?_
  rw [Measure.sum_apply _ hs, Measure.sum_apply _ hs, ← tsum_antidiagonal]
  refine tsum_congr fun j => ?_
  have hpow := Finset.sum_powerset_apply_card (fun a => D a (j - a) s) (x := (Finset.univ : Finset (Fin j)))
  rw [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin] at hpow
  rw [Measure.smul_apply, Measure.finsetSum_apply, hpow, smul_eq_mul, Finset.mul_sum,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun a ha => ?_
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 ha))
  simp only [Nat.add_sub_cancel_left, Measure.smul_apply, smul_eq_mul, nsmul_eq_mul]
  rw [← mul_assoc, coefficient hμ]

end HardSphereFluctuations.Proofs.Kinetic.FactorizationAux
