-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.DiagramBound.Components
public import HardSphereFluctuations.Proofs.Kinetic.DiagramBound.Contact
public import HardSphereFluctuations.Proofs.Kinetic.DiagramBound.Tube

@[expose] public section

/-!
# The integral over all mergers

One contact is integrated at a time. The sum over the choices of the next pair is taken for fixed earlier contacts, so it
only sees `∑_{a, b} |v_a - v_b| ≤ 2 n^{3/2} √P`.
-/

namespace HardSphereFluctuations.Proofs.Kinetic

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- The triangle inequality for the Euclidean norm. -/
theorem norm3_sub3_le (a b : Vec3) : norm3 (sub3 a b) ≤ norm3 a + norm3 b := by
  have h1 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ a (fun i => -b i)
  have ha : √(∑ i, a i ^ 2) = norm3 a := by simp only [norm3, normSq3, dot3, pow_two]
  have hb : √(∑ i, (-b i) ^ 2) = norm3 b := by simp only [norm3, normSq3, dot3, neg_mul_neg, pow_two]
  rw [ha, hb] at h1
  have ha0 : norm3 a ^ 2 = normSq3 a := Real.sq_sqrt (normSq3_nonneg_vec _)
  have hb0 : norm3 b ^ 2 = normSq3 b := Real.sq_sqrt (normSq3_nonneg_vec _)
  refine Real.sqrt_le_iff.2 ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  have h2 : normSq3 (sub3 a b) = normSq3 a + normSq3 b + 2 * ∑ i, a i * -b i := by
    simp only [normSq3, dot3, sub3, Fin.sum_univ_three]; ring
  rw [h2]
  nlinarith

omit [DecidableEq ι] in
/-- The sum of the relative speeds of the pairs of `n` lines. -/
theorem sum_pair_speed_le (A : Finset ι) (v : ι → Vec3) :
    ∑ a ∈ A, ∑ b ∈ A, norm3 (sub3 (v a) (v b)) ≤ 2 * (A.card * √A.card) * √(energy v) := by
  have h1 : ∑ a ∈ A, norm3 (v a) ≤ √A.card * √(energy v) := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt A (fun _ => (1 : ℝ)) fun a => norm3 (v a)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
    refine h.trans ?_
    gcongr
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) fun _ _ _ => sq_nonneg _).trans_eq ?_
    exact Finset.sum_congr rfl fun a _ => Real.sq_sqrt (normSq3_nonneg_vec _)
  calc ∑ a ∈ A, ∑ b ∈ A, norm3 (sub3 (v a) (v b)) ≤ ∑ a ∈ A, ∑ b ∈ A, (norm3 (v a) + norm3 (v b)) := by
        gcongr; exact norm3_sub3_le _ _
    _ = 2 * A.card * ∑ a ∈ A, norm3 (v a) := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]; ring
    _ ≤ 2 * A.card * (√A.card * √(energy v)) := by gcongr
    _ = _ := by ring

omit [DecidableEq ι] [Fintype ι] in
/-- The bound decreases in the time after which the contacts happen. -/
theorem slotBound_antitone (κ : ℝ) (w : List (Slot ι)) (s : ℕ) : Antitone (slotBound κ w s) := by
  induction w generalizing s with
  | nil => cases s <;> exact antitone_const
  | cons σ w ih =>
    intro t t' h
    cases s with
    | zero => simp only [slotBound]; gcongr; exact ih 0 h
    | succ s =>
      simp only [slotBound]
      gcongr
      exact ih _ h

/-- A contact inside a component: the integral over the translations is taken after the contact. -/
theorem compIntegral_afterContact_le {ε : ℝ} (l₀ : ι) {σ : Slot ι} {c : ι × ι × Bool} {comp : ι → ι}
    (hc : comp c.1 = comp c.2.1) {Ψ : ℝ → (ι → Phase) → ℝ≥0∞} {t : ℝ} {F : ι → Phase} {B : ℝ → ℝ≥0∞} (X₀ : ι → Vec3)
    (hB : ∀ p, contactStep ε c F = some p → compIntegral l₀ comp (Ψ p.1) p.2 X₀ ≤ B p.1) :
    compIntegral l₀ comp (afterContact ε σ c Ψ t) F X₀ ≤ afterContact ε σ c (fun t' _ => B t') t F := by
  simp only [compIntegral, afterContact, contactStep_translateBy ε c comp hc]
  cases h : contactStep ε c F with
  | none => simp [lmarginal]
  | some p =>
    simp only [Option.map_some, Option.elim_some]
    split_ifs
    · exact hB p h
    · simp [lmarginal]

/-- **The integral over the mergers.** -/
theorem compIntegral_historySum_le {ε : ℝ} (hε : 0 < ε) (l₀ : ι) {w : List (Slot ι)}
    (hw : ∀ σ ∈ w, MeasurableSet σ.window) (comp : ι → ι) (t : ℝ) {P : ℝ} (F : ι → Phase)
    (hP : energy (fun l => (F l).2) ≤ P) (X₀ : ι → Vec3) :
    compIntegral l₀ comp (historySum ε l₀ w comp t) F X₀ ≤
      slotBound (256 * ε ^ 2 * √P) w (freeComps l₀ comp).card t := by
  induction w generalizing comp t F with
  | nil =>
    by_cases h : ∀ l, comp l = comp l₀
    · have h0 := (freeComps_eq_empty_iff l₀ comp).2 h
      simp only [compIntegral, h0, lmarginal_empty, historySum, Finset.card_empty, slotBound]
      rw [ite_eq_left h]
    · have h0 : compIntegral l₀ comp (historySum ε l₀ [] comp t) F X₀ = 0 := by
        simp only [compIntegral, historySum, ite_eq_right h, lmarginal, lintegral_zero]
      rw [h0]
      exact zero_le
  | cons σ w ih =>
    have hσ : MeasurableSet σ.window := hw σ List.mem_cons_self
    have hw' : ∀ σ ∈ w, MeasurableSet σ.window := fun σ' h => hw σ' (List.mem_cons_of_mem _ h)
    set κ := 256 * ε ^ 2 * √P with hκ
    have hm : ∀ c : ι × ι × Bool, Measurable (afterContact ε σ c (historySum ε l₀ w (mergeComp l₀ comp c.1 c.2.1)) t) :=
      fun c => measurable_afterContact_right ε hσ c (measurable_historySum ε l₀ hw' _) t
    have hsum : compIntegral l₀ comp (historySum ε l₀ (σ :: w) comp t) F X₀ =
        ∑ c ∈ σ.lines ×ˢ σ.lines ×ˢ (Finset.univ : Finset Bool),
          compIntegral l₀ comp (afterContact ε σ c (historySum ε l₀ w (mergeComp l₀ comp c.1 c.2.1)) t) F X₀ :=
      compIntegral_sum l₀ comp _ hm F X₀
    rw [hsum]
    -- a contact inside a component
    have hred : ∀ c : ι × ι × Bool, comp c.1 = comp c.2.1 →
        compIntegral l₀ comp (afterContact ε σ c (historySum ε l₀ w (mergeComp l₀ comp c.1 c.2.1)) t) F X₀ ≤
          slotBound κ w (freeComps l₀ comp).card t := by
      intro c hc
      rw [mergeComp_of_eq l₀ hc]
      refine (compIntegral_afterContact_le l₀ hc X₀ fun p hp => ih hw' comp p.1 p.2 ?_).trans ?_
      · rw [contactStep_energy hε hp]; exact hP
      · unfold afterContact
        cases contactStep ε c F with
        | none => exact zero_le
        | some p =>
          simp only [Option.elim_some]
          split_ifs with h
          · exact slotBound_antitone κ w _ h.1.le
          · exact zero_le
    -- a merger
    have hmer : ∀ c : ι × ι × Bool, comp c.1 ≠ comp c.2.1 → ∀ s, (freeComps l₀ comp).card = s + 1 →
        compIntegral l₀ comp (afterContact ε σ c (historySum ε l₀ w (mergeComp l₀ comp c.1 c.2.1)) t) F X₀ ≤
          ENNReal.ofReal (64 * ε ^ 2 * norm3 (sub3 (F c.1).2 (F c.2.1).2)) *
            ∫⁻ t' in Ioi t ∩ σ.window, slotBound κ w s t' := by
      intro c hc s hs
      have hcard : (freeComps l₀ (mergeComp l₀ comp c.1 c.2.1)).card = s := by
        have := card_freeComps_mergeComp l₀ hc
        omega
      rw [compIntegral_mergeComp l₀ hc (hm c)]
      refine (lintegral_mono fun y => compIntegral_afterContact_le l₀ (mergeComp_eq l₀ comp c.1 c.2.1) X₀
        (B := slotBound κ w s) fun p hp => ?_).trans
        (lintegral_afterContact_shiftComp_le hε hσ c comp hc (removedComp_eq_or l₀ comp c.1 c.2.1)
          (slotBound_antitone κ w s).measurable t F)
      rw [← hcard]
      refine ih hw' _ p.1 p.2 ?_
      rw [contactStep_energy hε hp]
      refine le_of_eq_of_le (congrArg energy (funext fun l => ?_)) hP
      simp only [shiftComp]
      split_ifs <;> rfl
    have hcount : ((σ.lines ×ˢ σ.lines ×ˢ (Finset.univ : Finset Bool)).card : ℝ≥0∞) =
        ENNReal.ofReal (2 * (σ.lines.card : ℝ) ^ 2) := by
      rw [← ENNReal.ofReal_natCast]
      congr 1
      simp only [Finset.card_product, Finset.card_univ, Fintype.card_bool]
      push_cast; ring
    cases hs : (freeComps l₀ comp).card with
    | zero =>
      have hall := (freeComps_eq_empty_iff l₀ comp).1 (Finset.card_eq_zero.1 hs)
      refine (Finset.sum_le_sum fun c _ => hred c ((hall _).trans (hall _).symm)).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, hcount, hs, slotBound]
    | succ s =>
      set I := ∫⁻ t' in Ioi t ∩ σ.window, slotBound κ w s t' with hI
      have hterm : ∀ c ∈ σ.lines ×ˢ σ.lines ×ˢ (Finset.univ : Finset Bool),
          compIntegral l₀ comp (afterContact ε σ c (historySum ε l₀ w (mergeComp l₀ comp c.1 c.2.1)) t) F X₀ ≤
            slotBound κ w (s + 1) t + ENNReal.ofReal (64 * ε ^ 2 * norm3 (sub3 (F c.1).2 (F c.2.1).2)) * I := by
        intro c _
        by_cases hc : comp c.1 = comp c.2.1
        · exact ((hred c hc).trans_eq (by rw [hs])).trans le_self_add
        · exact (hmer c hc s hs).trans le_add_self
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcount, slotBound, ← Finset.sum_mul]
      gcongr
      rw [← ENNReal.ofReal_sum_of_nonneg fun c _ => by unfold norm3; positivity]
      refine ENNReal.ofReal_le_ofReal ?_
      calc ∑ c ∈ σ.lines ×ˢ σ.lines ×ˢ (Finset.univ : Finset Bool),
            64 * ε ^ 2 * norm3 (sub3 (F c.1).2 (F c.2.1).2)
          = 128 * ε ^ 2 * ∑ a ∈ σ.lines, ∑ b ∈ σ.lines, norm3 (sub3 (F a).2 (F b).2) := by
            simp only [Finset.sum_product, Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul,
              ← Finset.mul_sum]
            push_cast; ring
        _ ≤ 128 * ε ^ 2 * (2 * (σ.lines.card * √σ.lines.card) * √P) := by
            gcongr
            refine (sum_pair_speed_le σ.lines fun l => (F l).2).trans ?_
            gcongr
        _ = _ := by rw [hκ]; ring

end HardSphereFluctuations.Proofs.Kinetic
