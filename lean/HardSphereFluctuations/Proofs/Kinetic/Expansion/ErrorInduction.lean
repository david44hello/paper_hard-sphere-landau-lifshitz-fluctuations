-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.FactorialStep
public import HardSphereFluctuations.Proofs.Kinetic.Expansion.ErrorInduction.Counting
public import HardSphereFluctuations.Proofs.Kinetic.Expansion.ErrorInduction.Gap
public import HardSphereFluctuations.Proofs.Kinetic.Expansion.ErrorInduction.Numbers

@[expose] public section

/-!
# The error of the retained hierarchy

[O, Lemma 4.8] for the records of Lemma 2.2. The telescoping (4.23) starts from the marked identity `actual_step`. The
stopped errors are bounded by the published unmarked sum (4.24), since the stopped kernel does not see the records. The
constants do not depend on the interval `(u, w]` and the observation times.
-/

namespace HardSphereFluctuations.Proofs.Kinetic

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

section Forget

variable {m : ℕ} {ε T : ℝ} {f₀ : Vec3 → Vec3 → ℝ} {Γ L : ℕ}

theorem dropRecords_fst {V : Type} (mk : V → Bool) (X : V → Marked m) (l : V) : (dropRecords mk X l).1 = (X l).1 := by
  unfold dropRecords; split_ifs <;> rfl

theorem layerEvolve_fst {V : Type} [Finite V] (Q : Slab) (O : Observation m) (i : ℕ) (y : Layer V) (X : V → Marked m)
    (l : V) : (layerEvolve Q O i y X l).1 = Q.layerFlow y (fun k => (X k).1) Q.τ l := rfl

/-- Forgetting the records commutes with the retained hierarchy. -/
theorem markedRetained_forget (O : Observation m) (i : ℕ) (V : Type) [Finite V] (mk : V → Bool)
    (φ : (V → Phase) → ℝ) :
    markedRetained ε T f₀ Γ L O i V mk (fun X => φ fun l => (X l).1) = retained ε T f₀ Γ L i V φ := by
  induction i generalizing V with
  | zero => simp only [markedRetained, retained, dropRecords_fst]
  | succ i ih =>
    simp only [markedRetained, retained]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← ih (V ⊕ Fin j) (freshMark mk)]
    congr 2
    funext X
    simp only [markedKernel, Slab.kernel, dropRecords_fst, layerEvolve_fst]

end Forget

/-- A crude bound [O, (4.14)] by counting partitions and graphs. It is enough because `Λ_{i} = Λ_{i+1}^{900}`. -/
theorem abs_markedKernel_le {m : ℕ} (Q : Slab) (O : Observation m) (i : ℕ) {S J : Type} [Finite S] [Finite J]
    (mk : S → Bool) {φ : (S → Marked m) → ℝ} {A : ℝ} (hφ : ∀ X, |φ X| ≤ A) (X : S ⊕ J → Marked m) :
    |markedKernel Q O i S J mk φ X| ≤ 2 ^ (3 * Nat.card (S ⊕ J) ^ 2) * A :=
  ErrorInductionAux.markedKernel_bound Q O i mk hφ X

theorem abs_stoppedKernel_le (Q : Slab) {S J : Type} [Finite S] [Finite J] {φ : (S → Phase) → ℝ} {A : ℝ}
    (hφ : ∀ X, |φ X| ≤ A) (X : S ⊕ J → Phase) :
    |Q.stoppedKernel S J φ X| ≤ 2 ^ (2 * Nat.card (S ⊕ J) ^ 2) * A :=
  ErrorInductionAux.stoppedKernel_bound Q hφ X

namespace ErrorInductionAux

variable {m : ℕ} {ε T : ℝ} {f₀ : Vec3 → Vec3 → ℝ} {Γ L : ℕ} {O : Observation m}

/-! ### One slab

`Δ_{i+1}(φ) = R(φ) + ∑_j μ^j / j! Δ_i(K_j φ)` with `|R(φ)| ≤ ∑_j μ^j / j! F_i(E_j 1)`. The stopped kernel `E_j 1`
does not see the records, so its retained part is the unmarked stopped sum. -/

/-- **One step**: `|Δ_{i+1}| ≤ 2 ∑_j μ^j / j! 2^{3 n_j²} δ + σ`, where `δ` bounds `Δ_i` and `σ`
bounds the stopped sum. -/
theorem abs_gap_succ_le {β : ℝ} {f : ℝ → Vec3 → Vec3 → ℝ} (hf : IsRegularBoltzmannFlow β T f₀ f)
    (hTR : TruncatedFlowRegular) (hAP : AutonomousPartition) (hε : 0 < ε) (hlog : 2 ≤ ⌈|Real.log ε|⌉₊)
    (hO : O.IsIn T) {i : ℕ} (hi : i < L) {V : Type} [Finite V] {δ σ : ℝ}
    (hδ : ∀ j ≤ (slabOf ε T Γ L i).freshBound (Nat.card V), ∀ (mk : V ⊕ Fin j → Bool)
      (φ : (V ⊕ Fin j → Marked m) → ℝ), IsTest φ → (∀ X, |φ X| ≤ 1) → |gap ε T f₀ Γ L O i (V ⊕ Fin j) mk φ| ≤ δ)
    (hσ : |stoppedRetained ε T f₀ Γ L i V fun _ => 1| ≤ σ) (mk : V → Bool) {φ : (V → Marked m) → ℝ}
    (hφ : IsTest φ) (h1 : ∀ X, |φ X| ≤ 1) :
    |gap ε T f₀ Γ L O (i + 1) V mk φ| ≤
      2 * ((∑ j ∈ Finset.range ((slabOf ε T Γ L i).freshBound (Nat.card V) + 1),
        activity ε ^ j / j.factorial * 2 ^ (3 * (Nat.card V + j) ^ 2)) * δ) + σ := by
  set Q := slabOf ε T Γ L i with hQ
  set s := Finset.range (Q.freshBound (Nat.card V) + 1) with hs
  have hQε : 0 < Q.ε := hε
  have hQτ : 0 < Q.τ := div_pos hf.time_pos (by exact_mod_cast (Nat.zero_le i).trans_lt hi)
  have hOs := hO.start_le
  have hc : ∀ j : ℕ, 0 ≤ activity ε ^ j / j.factorial := fun j => by unfold activity; positivity
  let K : ∀ j : ℕ, (V ⊕ Fin j → Marked m) → ℝ := fun j => markedKernel Q O i V (Fin j) mk φ
  let E : ∀ j : ℕ, (V ⊕ Fin j → Marked m) → ℝ := fun j X => Q.stoppedKernel V (Fin j) (fun _ => 1) fun l => (X l).1
  have hcard : ∀ j : ℕ, Nat.card (V ⊕ Fin j) = Nat.card V + j := fun j => by
    rw [Nat.card_sum, Nat.card_eq_fintype_card (α := Fin j), Fintype.card_fin]
  have hKb : ∀ j X, |K j X| ≤ 2 ^ (3 * (Nat.card V + j) ^ 2) := fun j X => by
    have := abs_markedKernel_le Q O i (J := Fin j) mk h1 X
    rwa [mul_one, hcard] at this
  have hEb : ∀ j X, |E j X| ≤ 2 ^ (3 * (Nat.card V + j) ^ 2) := fun j X => by
    have := abs_stoppedKernel_le Q (S := V) (J := Fin j) (φ := fun _ => 1) (A := 1) (fun _ => abs_one.le)
      fun l => (X l).1
    rw [mul_one, hcard] at this
    exact this.trans (pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right _ (by norm_num)))
  have hgap : ∀ F : ∀ j : ℕ, (V ⊕ Fin j → Marked m) → ℝ, (∀ j, IsTest (F j)) →
      (∀ j X, |F j X| ≤ 2 ^ (3 * (Nat.card V + j) ^ 2)) →
      |∑ j ∈ s, activity ε ^ j / j.factorial * gap ε T f₀ Γ L O i (V ⊕ Fin j) (freshMark mk) (F j)| ≤
        (∑ j ∈ s, activity ε ^ j / j.factorial * 2 ^ (3 * (Nat.card V + j) ^ 2)) * δ := fun F hF hFb => by
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    rw [abs_mul, abs_of_nonneg (hc j), mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_gap_le (hδ j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) _) (hF j)
      (by positivity) (hFb j)) (hc j)
  have hK := hgap K (fun j => isTest_markedKernel hTR hQε hQτ hOs i mk hφ) hKb
  have hE := hgap E (fun j => isTest_stoppedKernel hTR hQε hQτ measurable_const ⟨1, fun _ => abs_one.le⟩) hEb
  have hR := actual_step hf hTR hAP hε hlog (Γ := Γ) hO hi mk hφ h1
  have hstop : ∑ j ∈ s, activity ε ^ j / j.factorial * markedRetained ε T f₀ Γ L O i (V ⊕ Fin j) (freshMark mk) (E j) =
      stoppedRetained ε T f₀ Γ L i V fun _ => 1 :=
    Finset.sum_congr rfl fun j _ => by
      rw [← markedRetained_forget O i (V ⊕ Fin j) (freshMark mk) (Q.stoppedKernel V (Fin j) fun _ => 1)]
  have hsplit : ∀ F : ∀ j : ℕ, (V ⊕ Fin j → Marked m) → ℝ,
      ∑ j ∈ s, activity ε ^ j / j.factorial * gap ε T f₀ Γ L O i (V ⊕ Fin j) (freshMark mk) (F j) =
        ∑ j ∈ s, activity ε ^ j / j.factorial * actual ε T f₀ Γ L O i (V ⊕ Fin j) (freshMark mk) (F j) -
        ∑ j ∈ s, activity ε ^ j / j.factorial *
          markedRetained ε T f₀ Γ L O i (V ⊕ Fin j) (freshMark mk) (F j) := fun F => by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [gap, mul_sub]
  have hnext : markedRetained ε T f₀ Γ L O (i + 1) V mk φ =
      ∑ j ∈ s, activity ε ^ j / j.factorial * markedRetained ε T f₀ Γ L O i (V ⊕ Fin j) (freshMark mk) (K j) := rfl
  rw [hsplit, ← hnext] at hK
  rw [hsplit, hstop] at hE
  have hR' : |actual ε T f₀ Γ L O (i + 1) V mk φ -
      ∑ j ∈ s, activity ε ^ j / j.factorial * actual ε T f₀ Γ L O i (V ⊕ Fin j) (freshMark mk) (K j)| ≤
      ∑ j ∈ s, activity ε ^ j / j.factorial * actual ε T f₀ Γ L O i (V ⊕ Fin j) (freshMark mk) (E j) := hR
  rw [gap]
  rw [abs_le] at hK hE hσ hR' ⊢
  constructor <;> linarith [hK.1, hK.2, hE.1, hE.2, hσ.1, hσ.2, hR'.1, hR'.2]

/-! ### All slabs -/

/-- The bound of the difference at the interface `i`, for at most `A_i / 2` labels. -/
def IsGapBound (T : ℝ) (f₀ : Vec3 → Vec3 → ℝ) (Γ L i : ℕ) (κ ε₀ : ℝ) : Prop :=
  ∀ ε ∈ Ioc 0 ε₀, ∀ (m : ℕ) (O : Observation m), O.IsIn T → ∀ (V : Type) [Finite V],
    2 * Nat.card V ≤ rootCap ε L i → ∀ (mk : V → Bool) (φ : (V → Marked m) → ℝ), IsTest φ → (∀ X, |φ X| ≤ 1) →
      |gap ε T f₀ Γ L O i V mk φ| ≤ Real.exp (-(κ * sizeCap ε L i))

/-- The bound of the stopped sum in slab `i`, for at most `A_{i+1} / 2` labels. -/
def IsStoppedBound (T : ℝ) (f₀ : Vec3 → Vec3 → ℝ) (Γ L i : ℕ) (c ε₀ : ℝ) : Prop :=
  ∀ ε ∈ Ioc 0 ε₀, ∀ (V : Type) [Finite V], 2 * Nat.card V ≤ rootCap ε L (i + 1) →
    ∀ φ : (V → Phase) → ℝ, Measurable φ → (∀ y, |φ y| ≤ 1) →
      |stoppedRetained ε T f₀ Γ L i V φ| ≤ Real.exp (-(c * sizeCap ε L (i + 1)))

theorem gapBound_succ {β : ℝ} {f : ℝ → Vec3 → Vec3 → ℝ} (hf : IsRegularBoltzmannFlow β T f₀ f)
    (hTR : TruncatedFlowRegular) (hAP : AutonomousPartition) {i : ℕ} (hi : i < L) {κ ε₁ c ε₂ : ℝ} (hκ : 0 < κ)
    (hε₁ : 0 < ε₁) (hc : 0 < c) (hε₂ : 0 < ε₂) (hgap : IsGapBound T f₀ Γ L i κ ε₁)
    (hstop : IsStoppedBound T f₀ Γ L i c ε₂) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ IsGapBound T f₀ Γ L (i + 1) (min 1 c / 2) ε₀ := by
  have hk : 0 < min 1 c / 2 := by positivity
  obtain ⟨ε₃, hε₃, hlarge⟩ := exists_log_large (max 2 (max ⌈8 / κ⌉₊ ⌈1 / (min 1 c / 2)⌉₊))
  refine ⟨min ε₃ (min ε₁ ε₂), by positivity, fun ε hε m O hO V _ hV mk φ hφ h1 => ?_⟩
  have hA := hlarge ε ⟨hε.1, hε.2.trans (min_le_left _ _)⟩
  have hεs := hε.2.trans (min_le_right _ _)
  have hlog : 2 ≤ ⌈|Real.log ε|⌉₊ := (le_max_left _ _).trans hA
  have hAb := le_rootCap ε L (i + 1)
  have hlogb : |Real.log ε| ≤ rootCap ε L (i + 1) := (Nat.le_ceil _).trans (by exact_mod_cast hAb)
  have hδ : ∀ j ≤ (slabOf ε T Γ L i).freshBound (Nat.card V), ∀ (mk : V ⊕ Fin j → Bool)
      (φ : (V ⊕ Fin j → Marked m) → ℝ), IsTest φ → (∀ X, |φ X| ≤ 1) →
      |gap ε T f₀ Γ L O i (V ⊕ Fin j) mk φ| ≤ Real.exp (-(κ * sizeCap ε L i)) := fun j hj mk φ hφ h1 => by
    refine hgap ε ⟨hε.1, hεs.trans (min_le_left _ _)⟩ m O hO (V ⊕ Fin j) ?_ mk φ hφ h1
    rw [Nat.card_sum, Nat.card_eq_fintype_card (α := Fin j), Fintype.card_fin, rootCap_step ε hi]
    exact two_labels_le (hlog.trans hAb) hV (hj.trans (freshBound_le (hlog.trans hAb) hV))
  have hσ := hstop ε ⟨hε.1, hεs.trans (min_le_right _ _)⟩ V hV (fun _ => 1) measurable_const fun _ => abs_one.le
  have hstep := abs_gap_succ_le hf hTR hAP hε.1 hlog hO hi hδ hσ mk hφ h1
  have hsum := step_sum_le hε.1 (hlog.trans hAb) hlogb hV (freshBound_le (T := T) (Γ := Γ) (hlog.trans hAb) hV)
  rw [sizeCap_step ε hi, sizeCap_eq ε L (i + 1)] at hstep
  rw [sizeCap_eq ε L (i + 1)]
  have hb8 : ((max ⌈8 / κ⌉₊ ⌈1 / (min 1 c / 2)⌉₊ : ℕ) : ℝ) ≤ rootCap ε L (i + 1) := by
    exact_mod_cast ((le_max_right _ _).trans hA).trans hAb
  have hb2 : (2 : ℝ) ≤ rootCap ε L (i + 1) := by exact_mod_cast hlog.trans hAb
  generalize rootCap ε L (i + 1) = b at *
  push_cast at hstep hb8 ⊢
  have hb : 8 / κ ≤ b := (Nat.le_ceil _).trans ((le_max_left _ _).trans hb8)
  have hb' : 1 / (min 1 c / 2) ≤ b := (Nat.le_ceil _).trans ((le_max_right _ _).trans hb8)
  rw [div_le_iff₀' hκ] at hb
  rw [div_le_iff₀' hk] at hb'
  have hb1 : (1 : ℝ) ≤ b := by linarith
  refine hstep.trans (le_trans ?_ (two_errors_le hb1 hc hb'))
  refine add_le_add_left (le_trans ?_ (absorb hκ hb1 hb)) _
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsum (Real.exp_pos _).le) zero_le_two

theorem gapBound_all {β : ℝ} {f : ℝ → Vec3 → Vec3 → ℝ} (hf : IsRegularBoltzmannFlow β T f₀ f)
    (hTR : TruncatedFlowRegular) (hAP : AutonomousPartition)
    (hst : ∀ i < L, ∃ c ε₀ : ℝ, 0 < c ∧ 0 < ε₀ ∧ IsStoppedBound T f₀ Γ L i c ε₀) :
    ∀ i ≤ L, ∃ κ ε₀ : ℝ, 0 < κ ∧ 0 < ε₀ ∧ IsGapBound T f₀ Γ L i κ ε₀
  | 0, _ => ⟨1, 1, one_pos, one_pos, fun ε _ m O _ V _ _ mk φ _ _ => by
      rw [gap_zero, abs_zero]; exact (Real.exp_pos _).le⟩
  | i + 1, hi => by
    obtain ⟨κ, ε₁, hκ, hε₁, hgap⟩ := gapBound_all hf hTR hAP hst i (Nat.le_of_succ_le hi)
    obtain ⟨c, ε₂, hc, hε₂, hstop⟩ := hst i hi
    obtain ⟨ε₀, hε₀, h⟩ := gapBound_succ hf hTR hAP hi hκ hε₁ hc hε₂ hgap hstop
    exact ⟨_, ε₀, by positivity, hε₀, h⟩

end ErrorInductionAux

/-- **[O, Lemma 4.8] for the records of Lemma 2.2.** -/
theorem retained_error {β T : ℝ} {f₀ : Vec3 → Vec3 → ℝ} {f : ℝ → Vec3 → Vec3 → ℝ} (hf : IsRegularBoltzmannFlow β T f₀ f)
    (hTR : TruncatedFlowRegular) (hAP : AutonomousPartition) (hST : StoppedSumBound) :
    ∀ᶠ Γ : ℕ in atTop, ∀ᶠ L : ℕ in atTop, ∃ κ : ℝ, 0 < κ ∧ ∀ s : ℕ, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioc 0 ε₀,
      ∀ (m : ℕ) (O : Observation m), O.IsIn T → ∀ (V : Type) [Finite V], Nat.card V ≤ s →
        ∀ (mk : V → Bool) (φ : (V → Marked m) → ℝ), IsTest φ → (∀ X, |φ X| ≤ 1) →
          |actual ε T f₀ Γ L O L V mk φ - markedRetained ε T f₀ Γ L O L V mk φ| ≤
            Real.exp (-(κ * sizeCap ε L L)) := by
  filter_upwards [hST β T f₀ f hf] with Γ hΓ
  filter_upwards [hΓ] with L hL
  obtain ⟨κ, ε₁, hκ, hε₁, hgap⟩ := ErrorInductionAux.gapBound_all hf hTR hAP hL L le_rfl
  refine ⟨κ, hκ, fun s => ?_⟩
  obtain ⟨ε₂, hε₂, hlarge⟩ := exists_log_large (2 * s)
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε m O hO V _ hV mk φ hφ h1 => ?_⟩
  refine hgap ε ⟨hε.1, hε.2.trans (min_le_left _ _)⟩ m O hO V ?_ mk φ hφ h1
  rw [ErrorInductionAux.rootCap_last]
  exact (Nat.mul_le_mul_left 2 hV).trans (hlarge ε ⟨hε.1, hε.2.trans (min_le_right _ _)⟩)

end HardSphereFluctuations.Proofs.Kinetic
