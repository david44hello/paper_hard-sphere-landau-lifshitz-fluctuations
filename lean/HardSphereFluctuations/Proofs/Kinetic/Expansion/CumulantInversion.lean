-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.CumulantInversion.Exponential

@[expose] public section

/-!
# From factorial measures to factorial cumulants

If the measures `F_n` are close to the sums over partitions of products of charges `Y`, then the factorial cumulant of
order `r` is close to `Y` on `r` labels. This is the inversion on the lattice of partitions together with the
telescoping of products.

The measures `F_n` are not assumed to be symmetric. They are compared with a sum that is symmetric, so the hypothesis for one
numbering of the labels gives the bound for the identical numbering (`CumulantInversionAux.abs_integral_sub_expCharge_le`).
-/

namespace HardSphereFluctuations.Proofs.Kinetic

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

namespace CumulantInversionAux

variable {R : Type} [MeasurableSpace R] {F : ∀ n : ℕ, Measure (Fin n → R)} {Y : ∀ (V : Type) [Finite V], Charge (V → R)}
  {r : ℕ} {δ : ℝ}

/-- `F_n` is close to the sum over the partitions of `n` labels of the products of `Y`, for `n ≤ r`. -/
def IsNear (F : ∀ n : ℕ, Measure (Fin n → R)) (Y : ∀ (V : Type) [Finite V], Charge (V → R)) (r : ℕ) (δ : ℝ) : Prop :=
  ∀ (V : Type) [Finite V], Nat.card V ≤ r → ∀ φ : (V → R) → ℝ, Measurable φ → (∀ y, |φ y| ≤ 1) →
    |∫ y, φ (fun l => y (Finite.equivFin V l)) ∂(F (Nat.card V)) -
      ∑ᶠ π : Setoid V, (Charge.glue π fun q => Y (ClassOf π q)).pair φ| ≤ δ

theorem exists_numbering (hY : IsLabelFree Y) (h : IsNear F Y r δ) {n : ℕ} (hn : n ≤ r) (m : ℕ) (hm : Nat.card (Fin n) = m) :
    ∃ e : Fin n ≃ Fin m, ∀ φ : (Fin n → R) → ℝ, IsB 1 φ →
      |∫ y, φ (fun l => y (e l)) ∂(F m) - (expCharge Y n).pair φ| ≤ δ := by
  subst hm
  refine ⟨Finite.equivFin (Fin n), fun φ hφ => ?_⟩
  rw [pair_expCharge hY hφ]
  exact h (Fin n) (by rwa [Nat.card_eq_fintype_card, Fintype.card_fin]) φ hφ.meas hφ.le

/-- The numbering of the labels does not matter. -/
theorem abs_integral_sub_expCharge_le (hY : IsLabelFree Y) (h : IsNear F Y r δ) {n : ℕ} (hn : n ≤ r) {φ : (Fin n → R) → ℝ}
    (hφ : IsB 1 φ) : |∫ y, φ y ∂(F n) - (expCharge Y n).pair φ| ≤ δ := by
  obtain ⟨e, he⟩ := exists_numbering hY h hn n (by rw [Nat.card_eq_fintype_card, Fintype.card_fin])
  have hc : Measurable fun x : Fin n → R => fun k => x (e.symm k) :=
    measurable_pi_iff.2 fun k => measurable_pi_apply (e.symm k)
  have h1 := he _ (hφ.comp hc)
  rw [expCharge_perm hY e.symm hφ] at h1
  simpa only [Equiv.apply_symm_apply] using h1

theorem abs_integral_le_one {n : ℕ} (hF : F n Set.univ ≤ 1) {φ : (Fin n → R) → ℝ} (hφ : IsB 1 φ) :
    |∫ y, φ y ∂(F n)| ≤ 1 := by
  have : IsFiniteMeasure (F n) := ⟨hF.trans_lt ENNReal.one_lt_top⟩
  have hb : ∀ y, ‖φ y‖ ≤ 1 := hφ.le
  have h := norm_integral_le_of_norm_le_const (μ := F n) (ae_of_all _ hb)
  rw [one_mul] at h
  exact h.trans (ENNReal.toReal_le_of_le_ofReal zero_le_one (by rwa [ENNReal.ofReal_one]))

theorem integral_partitionProduct_eq [∀ n, IsFiniteMeasure (F n)] (P : Finpartition (Finset.univ : Finset (Fin r)))
    {φ : (Fin r → R) → ℝ} (hφ : Measurable φ) : ∫ q, φ q ∂(partitionProduct F P) =
      (prodCharge fun D : {D // D ∈ P.parts} => plain (F D.1.card)).pair fun y => φ (CumulantsAux.glue P y) := by
  have hg := CumulantsAux.measurable_glue (R := R) P
  have hφ' : Measurable fun y => φ (CumulantsAux.glue P y) := hφ.comp hg
  rw [pair_prodCharge_plain _ hφ', CumulantsAux.partitionProduct_eq,
    integral_map hg.aemeasurable hφ.aestronglyMeasurable]

/-- The product over the blocks changes by at most `k 2^k δ` for `k` blocks. -/
theorem abs_partitionProduct_sub_le (hF : ∀ n, F n Set.univ ≤ 1) (hY : IsLabelFree Y) (h : IsNear F Y r δ) (hδ : 0 ≤ δ)
    (hδ1 : δ ≤ 1) (P : Finpartition (Finset.univ : Finset (Fin r))) {φ : (Fin r → R) → ℝ} (hφ : IsB 1 φ) :
    |∫ q, φ q ∂(partitionProduct F P) - (blockCharge Y P).pair φ| ≤ P.parts.card * 2 ^ P.parts.card * δ := by
  have : ∀ n, IsFiniteMeasure (F n) := fun n => ⟨(hF n).trans_lt ENNReal.one_lt_top⟩
  have := expCharge_isFinite hY
  have hg := CumulantsAux.measurable_glue (R := R) P
  have hcard : ∀ D : {D // D ∈ P.parts}, D.1.card ≤ r := fun D => by
    simpa using Finset.card_le_univ D.1
  have hnear : ∀ (D : {D // D ∈ P.parts}) (ψ : (Fin D.1.card → R) → ℝ), IsB 1 ψ →
      |(plain (F D.1.card)).pair ψ - (expCharge Y D.1.card).pair ψ| ≤ δ := fun D ψ hψ => by
    rw [pair_plain _ hψ.meas]
    exact abs_integral_sub_expCharge_le hY h (hcard D) hψ
  have hone : ∀ (D : {D // D ∈ P.parts}) (ψ : (Fin D.1.card → R) → ℝ), IsB 1 ψ →
      |(plain (F D.1.card)).pair ψ| ≤ 1 := fun D ψ hψ => by
    rw [pair_plain _ hψ.meas]
    exact abs_integral_le_one (hF _) hψ
  rw [integral_partitionProduct_eq P hφ.meas, blockCharge, pair_image hg _ hφ.meas, ← Fintype.card_coe P.parts]
  refine abs_prodCharge_sub_le one_le_two hδ _ _ (fun D ψ hψ => (hone D ψ hψ).trans one_le_two) (fun D ψ hψ => ?_) hnear
    (hφ.comp hg)
  have h1 := abs_sub_abs_le_abs_sub ((expCharge Y D.1.card).pair ψ) ((plain (F D.1.card)).pair ψ)
  rw [abs_sub_comm] at h1
  linarith [hnear D ψ hψ, hone D ψ hψ]

end CumulantInversionAux

open CumulantInversionAux in
/-- `∑_σ (-1)^{|σ| - 1} (|σ| - 1)!` over the partitions of a finite nonempty set is one for one point and zero else. -/
theorem sum_partition_moebius (n : ℕ) (hn : 1 ≤ n) :
    ∑ σ : Finpartition (Finset.univ : Finset (Fin n)),
      ((-1 : ℤ) ^ (σ.parts.card - 1) * ((σ.parts.card - 1).factorial : ℤ)) = if n = 1 then 1 else 0 :=
  sum_partition_mob n hn

open CumulantInversionAux in
/-- **Stable cumulant inversion.** -/
theorem cumulant_compare (r : ℕ) (hr : 1 ≤ r) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {R : Type} [MeasurableSpace R]
    (F : ∀ n : ℕ, Measure (Fin n → R)) (Y : ∀ (V : Type) [Finite V], Charge (V → R)) (δ : ℝ), 0 ≤ δ → δ ≤ 1 →
    (∀ n, F n univ ≤ 1) → (∀ (V : Type) [Finite V], IsFiniteMeasure (Y V)) →
    (∀ (V V' : Type) [Finite V] [Finite V'] (e : V' ≃ V), Y V' = Charge.relabel e.symm (Y V)) →
    (∀ (V : Type) [Finite V], Nat.card V ≤ r → ∀ φ : (V → R) → ℝ, Measurable φ → (∀ y, |φ y| ≤ 1) →
      |∫ y, φ (fun l => y (Finite.equivFin V l)) ∂(F (Nat.card V)) -
        ∑ᶠ π : Setoid V, (Charge.glue π fun q => Y (ClassOf π q)).pair φ| ≤ δ) →
    ∀ φ : (Fin r → R) → ℝ, Measurable φ → (∀ y, |φ y| ≤ 1) →
      |signedIntegral (factorialCumulant F r) φ - (Y (Fin r)).pair φ| ≤ C * δ := by
  refine ⟨∑ P : Finpartition (Finset.univ : Finset (Fin r)), |(mob P.parts.card : ℝ)| * (P.parts.card * 2 ^ P.parts.card),
    Finset.sum_nonneg fun P _ => by positivity, ?_⟩
  intro R _ F Y δ hδ hδ1 hF hfin hrel hnear φ hφ hφ1
  have hY : IsLabelFree Y := ⟨hfin, hrel⟩
  have hB : IsB 1 φ := ⟨hφ, hφ1⟩
  have : ∀ n, IsFiniteMeasure (F n) := fun n => ⟨(hF n).trans_lt ENNReal.one_lt_top⟩
  have hw : ∀ k : ℕ, (-1 : ℝ) ^ (k - 1) * ((k - 1).factorial : ℝ) = (mob k : ℝ) := fun k => by simp [mob]
  rw [CumulantsAux.signedIntegral_factorialCumulant F fun P => hB.integrable _, ← sum_blockCharge_eq hr hY hB,
    ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun P _ => ?_)
  rw [hw, ← mul_sub, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (abs_partitionProduct_sub_le hF hY hnear hδ hδ1 P hB) (abs_nonneg _)

end HardSphereFluctuations.Proofs.Kinetic
