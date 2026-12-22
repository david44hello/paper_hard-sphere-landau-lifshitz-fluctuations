-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.DiagramBound.Defs

@[expose] public section

/-!
# One contact

A contact inside a component commutes with the translations of the components, conserves the energy, and is a measurable
function of the flights.
-/

namespace HardSphereFluctuations.Proofs.Kinetic

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

variable {ι : Type*} [DecidableEq ι]

omit [DecidableEq ι] in
lemma normSq3_nonneg_vec (v : Vec3) : 0 ≤ normSq3 v := by
  unfold normSq3 dot3
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

omit [DecidableEq ι] in
/-- At the crossing time the distance of the two flights is `ε`. -/
lemma normSq3_crossing {ε : ℝ} {d u : Vec3} (hD : 0 < crossingDisc ε d u) (hu : 0 < normSq3 u) :
    normSq3 (d + ((-dot3 d u - √(crossingDisc ε d u)) / normSq3 u) • u) = ε ^ 2 := by
  set t := (-dot3 d u - √(crossingDisc ε d u)) / normSq3 u with ht
  have h1 : normSq3 u * t + dot3 d u = -√(crossingDisc ε d u) := by
    rw [ht]; field_simp; ring
  have h2 : (normSq3 u * t + dot3 d u) ^ 2 = crossingDisc ε d u := by
    rw [h1, neg_sq, Real.sq_sqrt hD.le]
  have h3 : normSq3 (d + t • u) = normSq3 d + 2 * t * dot3 d u + t ^ 2 * normSq3 u := by
    simp only [normSq3, dot3, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [h3]
  refine mul_left_cancel₀ hu.ne' ?_
  unfold crossingDisc at h2
  linear_combination h2

/-- A translation of the components does not change a contact inside a component. -/
theorem contactStep_translateBy (ε : ℝ) (c : ι × ι × Bool) (comp : ι → ι) (hc : comp c.1 = comp c.2.1) (X : ι → Vec3)
    (F : ι → Phase) :
    contactStep ε c (translateBy comp X F) = (contactStep ε c F).map fun p => (p.1, translateBy comp X p.2) := by
  have hd : sub3 (translateBy comp X F c.1).1 (translateBy comp X F c.2.1).1 = sub3 (F c.1).1 (F c.2.1).1 := by
    funext i; simp [translateBy, sub3, hc]
  have hv : ∀ l, (translateBy comp X F l).2 = (F l).2 := fun _ => rfl
  have ht : crossingTime ε (translateBy comp X F c.1) (translateBy comp X F c.2.1) = crossingTime ε (F c.1) (F c.2.1) := by
    unfold crossingTime; rw [hd]; rfl
  unfold contactStep
  simp only [hd, hv, ht]
  split_ifs with h h1
  · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and]
    set t := crossingTime ε (F c.1) (F c.2.1)
    have hk : sub3 ((translateBy comp X F c.1).1 + t • (F c.1).2) ((translateBy comp X F c.2.1).1 + t • (F c.2.1).2) =
        sub3 ((F c.1).1 + t • (F c.1).2) ((F c.2.1).1 + t • (F c.2.1).2) := by
      funext i; simp [translateBy, sub3, hc]; ring
    rw [hk]
    funext l
    by_cases h2 : l = c.2.1
    · subst h2
      simp only [Function.update_self, translateBy, flightThrough]
      refine Prod.ext ?_ rfl
      funext i; simp; ring
    · by_cases h3 : l = c.1
      · subst h3
        simp only [Function.update_of_ne h2, Function.update_self, translateBy, flightThrough]
        refine Prod.ext ?_ rfl
        funext i; simp; ring
      · simp only [Function.update_of_ne h2, Function.update_of_ne h3, translateBy]
  · rfl
  · rfl

/-- A contact conserves the sum of the squared speeds. -/
theorem contactStep_energy [Fintype ι] {ε : ℝ} (hε : 0 < ε) {c : ι × ι × Bool} {F : ι → Phase} {p : ℝ × (ι → Phase)}
    (h : contactStep ε c F = some p) : energy (fun l => (p.2 l).2) = energy fun l => (F l).2 := by
  unfold contactStep at h
  split_ifs at h with h1 h2
  · obtain ⟨hD, hu⟩ := h1
    have hne : c.2.1 ≠ c.1 := by
      intro h'
      rw [h'] at hu
      simp [normSq3, dot3, sub3] at hu
    simp only [Option.some.injEq] at h
    subst h
    set t := crossingTime ε (F c.1) (F c.2.1) with ht
    set k := smul3 ε⁻¹ (sub3 ((F c.1).1 + t • (F c.1).2) ((F c.2.1).1 + t • (F c.2.1).2)) with hk
    have hkk : normSq3 k = 1 := by
      have h3 : normSq3 (sub3 (F c.1).1 (F c.2.1).1 + t • sub3 (F c.1).2 (F c.2.1).2) = ε ^ 2 :=
        normSq3_crossing hD hu
      have h4 : sub3 ((F c.1).1 + t • (F c.1).2) ((F c.2.1).1 + t • (F c.2.1).2) =
          sub3 (F c.1).1 (F c.2.1).1 + t • sub3 (F c.1).2 (F c.2.1).2 := by
        funext i; simp [sub3]; ring
      have h5 : normSq3 k = ε⁻¹ ^ 2 * ε ^ 2 := by
        rw [← h3, hk, h4]
        simp only [normSq3, dot3, smul3, Fin.sum_univ_three]
        ring
      rw [h5]; field_simp
    have hpair : normSq3 (postCollisionV (F c.1).2 (F c.2.1).2 k) + normSq3 (postCollisionVStar (F c.1).2 (F c.2.1).2 k) =
        normSq3 (F c.1).2 + normSq3 (F c.2.1).2 := by
      simp only [normSq3, dot3, postCollisionV, postCollisionVStar, sub3, Fin.sum_univ_three] at hkk ⊢
      linear_combination 2 * (((F c.1).2 0 - (F c.2.1).2 0) * k 0 + ((F c.1).2 1 - (F c.2.1).2 1) * k 1 +
        ((F c.1).2 2 - (F c.2.1).2 2) * k 2) ^ 2 * hkk
    have hsplit : ∀ G : ι → ℝ, ∑ l, G l = G c.1 + (G c.2.1 + ∑ l ∈ (Finset.univ.erase c.1).erase c.2.1, G l) := by
      intro G
      rw [← Finset.add_sum_erase _ G (Finset.mem_univ c.1),
        ← Finset.add_sum_erase _ G (Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩)]
    unfold energy
    rw [hsplit, hsplit fun l => normSq3 (F l).2, ← add_assoc, ← add_assoc]
    congr 1
    · simp only [Function.update_self, Function.update_of_ne hne.symm, flightThrough]
      exact hpair
    · refine Finset.sum_congr rfl fun l hl => ?_
      have h6 := (Finset.mem_erase.1 hl).1
      have h7 := (Finset.mem_erase.1 (Finset.mem_erase.1 hl).2).1
      simp only [Function.update_of_ne h6, Function.update_of_ne h7]
  · simp only [Option.some.injEq] at h
    subst h
    rfl

/-- The largest speed of a line along a history is at most the root of the energy. -/
theorem historySpeed_le [Fintype ι] {ε : ℝ} (hε : 0 < ε) (cs : List (ι × ι × Bool)) (F : ι → Phase) (l : ι) :
    0 ≤ historySpeed ε cs F l ∧ historySpeed ε cs F l ≤ √(energy fun l => (F l).2) := by
  have h0 : ∀ F : ι → Phase, norm3 (F l).2 ≤ √(energy fun l => (F l).2) := fun F => by
    refine Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun l => normSq3 (F l).2) (fun j _ => ?_) (Finset.mem_univ l))
    exact normSq3_nonneg_vec _
  induction cs generalizing F with
  | nil => exact ⟨Real.sqrt_nonneg _, h0 F⟩
  | cons c cs ih =>
    refine ⟨(Real.sqrt_nonneg _).trans (le_max_left _ _), max_le (h0 F) ?_⟩
    cases h : contactStep ε c F with
    | none => simp
    | some p =>
      simp only [Option.map_some, Option.getD_some]
      rw [← contactStep_energy hε h]
      exact (ih p.2).2

lemma measurable_postCollisionV : Measurable fun q : Vec3 × Vec3 × Vec3 => postCollisionV q.1 q.2.1 q.2.2 := by
  refine measurable_pi_iff.2 fun i => ?_
  unfold postCollisionV dot3 sub3; fun_prop

lemma measurable_postCollisionVStar : Measurable fun q : Vec3 × Vec3 × Vec3 => postCollisionVStar q.1 q.2.1 q.2.2 := by
  refine measurable_pi_iff.2 fun i => ?_
  unfold postCollisionVStar dot3 sub3; fun_prop

lemma measurable_smul3_sub3 (r : ℝ) : Measurable fun q : Vec3 × Vec3 => smul3 r (sub3 q.1 q.2) := by
  refine measurable_pi_iff.2 fun i => ?_
  unfold smul3 sub3; fun_prop

lemma measurable_flightThrough : Measurable fun q : ℝ × Vec3 × Vec3 => flightThrough q.1 q.2.1 q.2.2 := by
  unfold flightThrough; fun_prop

theorem measurable_afterContact [Countable ι] (ε : ℝ) {σ : Slot ι} (hσ : MeasurableSet σ.window) (c : ι × ι × Bool)
    {Φ : ℝ → (ι → Phase) → ℝ≥0∞} (hΦ : Measurable fun p : ℝ × (ι → Phase) => Φ p.1 p.2) :
    Measurable fun p : ℝ × (ι → Phase) => afterContact ε σ c Φ p.1 p.2 := by
  have hD : Measurable fun p : ℝ × (ι → Phase) =>
      crossingDisc ε (sub3 (p.2 c.1).1 (p.2 c.2.1).1) (sub3 (p.2 c.1).2 (p.2 c.2.1).2) := by
    unfold crossingDisc normSq3 dot3 sub3; fun_prop
  have hu : Measurable fun p : ℝ × (ι → Phase) => normSq3 (sub3 (p.2 c.1).2 (p.2 c.2.1).2) := by
    unfold normSq3 dot3 sub3; fun_prop
  have ht : Measurable fun p : ℝ × (ι → Phase) => crossingTime ε (p.2 c.1) (p.2 c.2.1) := by
    unfold crossingTime
    refine Measurable.div (Measurable.sub (Measurable.neg ?_) hD.sqrt) hu
    unfold dot3 sub3; fun_prop
  have hx : ∀ l, Measurable fun p : ℝ × (ι → Phase) => (p.2 l).1 := fun l => by fun_prop
  have hv : ∀ l, Measurable fun p : ℝ × (ι → Phase) => (p.2 l).2 := fun l => by fun_prop
  have hy : ∀ l, Measurable fun p : ℝ × (ι → Phase) => (p.2 l).1 + crossingTime ε (p.2 c.1) (p.2 c.2.1) • (p.2 l).2 :=
    fun l => (hx l).add (ht.smul (hv l))
  have hk : Measurable fun p : ℝ × (ι → Phase) => smul3 ε⁻¹ (sub3
      ((p.2 c.1).1 + crossingTime ε (p.2 c.1) (p.2 c.2.1) • (p.2 c.1).2)
      ((p.2 c.2.1).1 + crossingTime ε (p.2 c.1) (p.2 c.2.1) • (p.2 c.2.1).2)) :=
    (measurable_smul3_sub3 ε⁻¹).comp ((hy c.1).prodMk (hy c.2.1))
  have hA := measurable_flightThrough.comp (ht.prodMk ((hy c.1).prodMk
    (measurable_postCollisionV.comp ((hv c.1).prodMk ((hv c.2.1).prodMk hk)))))
  have hB := measurable_flightThrough.comp (ht.prodMk ((hy c.2.1).prodMk
    (measurable_postCollisionVStar.comp ((hv c.1).prodMk ((hv c.2.1).prodMk hk)))))
  have hF : Measurable fun p : ℝ × (ι → Phase) => (if c.2.2 then
      Function.update (Function.update p.2 c.1 (flightThrough (crossingTime ε (p.2 c.1) (p.2 c.2.1))
        ((p.2 c.1).1 + crossingTime ε (p.2 c.1) (p.2 c.2.1) • (p.2 c.1).2)
        (postCollisionV (p.2 c.1).2 (p.2 c.2.1).2 (smul3 ε⁻¹ (sub3
          ((p.2 c.1).1 + crossingTime ε (p.2 c.1) (p.2 c.2.1) • (p.2 c.1).2)
          ((p.2 c.2.1).1 + crossingTime ε (p.2 c.1) (p.2 c.2.1) • (p.2 c.2.1).2)))))) c.2.1
        (flightThrough (crossingTime ε (p.2 c.1) (p.2 c.2.1))
        ((p.2 c.2.1).1 + crossingTime ε (p.2 c.1) (p.2 c.2.1) • (p.2 c.2.1).2)
        (postCollisionVStar (p.2 c.1).2 (p.2 c.2.1).2 (smul3 ε⁻¹ (sub3
          ((p.2 c.1).1 + crossingTime ε (p.2 c.1) (p.2 c.2.1) • (p.2 c.1).2)
          ((p.2 c.2.1).1 + crossingTime ε (p.2 c.1) (p.2 c.2.1) • (p.2 c.2.1).2)))))
      else p.2) := by
    split_ifs
    · refine measurable_pi_iff.2 fun l => ?_
      by_cases h2 : l = c.2.1
      · subst h2
        simp only [Function.update_self]
        exact hB
      · by_cases h1 : l = c.1
        · subst h1
          simp only [Function.update_of_ne h2, Function.update_self]
          exact hA
        · simp only [Function.update_of_ne h2, Function.update_of_ne h1]
          exact (hx l).prodMk (hv l)
    · exact measurable_snd
  have hset : MeasurableSet {p : ℝ × (ι → Phase) |
      0 < crossingDisc ε (sub3 (p.2 c.1).1 (p.2 c.2.1).1) (sub3 (p.2 c.1).2 (p.2 c.2.1).2) ∧
        0 < normSq3 (sub3 (p.2 c.1).2 (p.2 c.2.1).2)} :=
    (measurableSet_lt measurable_const hD).inter (measurableSet_lt measurable_const hu)
  have hset' : MeasurableSet {p : ℝ × (ι → Phase) |
      p.1 < crossingTime ε (p.2 c.1) (p.2 c.2.1) ∧ crossingTime ε (p.2 c.1) (p.2 c.2.1) ∈ σ.window} :=
    (measurableSet_lt measurable_fst ht).inter (ht hσ)
  have hM := ((hΦ.comp (ht.prodMk hF)).indicator hset').indicator hset
  refine Eq.mpr (congrArg Measurable (funext fun p => ?_)) hM
  unfold afterContact contactStep
  by_cases h : 0 < crossingDisc ε (sub3 (p.2 c.1).1 (p.2 c.2.1).1) (sub3 (p.2 c.1).2 (p.2 c.2.1).2) ∧
      0 < normSq3 (sub3 (p.2 c.1).2 (p.2 c.2.1).2)
  · rw [ite_eq_left h, indicator_of_mem (a := p) h]
    simp only [Option.elim_some]
    by_cases h' : p.1 < crossingTime ε (p.2 c.1) (p.2 c.2.1) ∧ crossingTime ε (p.2 c.1) (p.2 c.2.1) ∈ σ.window
    · rw [ite_eq_left h', indicator_of_mem (a := p) h']
      rfl
    · rw [ite_eq_right h', indicator_of_notMem (a := p) h']
  · rw [ite_eq_right h, indicator_of_notMem (a := p) h]
    rfl

theorem measurable_afterContact_right [Countable ι] (ε : ℝ) {σ : Slot ι} (hσ : MeasurableSet σ.window)
    (c : ι × ι × Bool) {Φ : ℝ → (ι → Phase) → ℝ≥0∞} (hΦ : Measurable fun p : ℝ × (ι → Phase) => Φ p.1 p.2) (t : ℝ) :
    Measurable (afterContact ε σ c Φ t) := by
  have h := measurable_afterContact ε hσ c hΦ
  have h2 : Measurable fun F : ι → Phase => (t, F) := measurable_const.prodMk measurable_id
  generalize afterContact ε σ c Φ = Ψ at h ⊢
  exact h.comp h2

theorem measurable_historyWeight [Countable ι] (ε : ℝ) {cs : List (Slot ι × ι × ι × Bool)}
    (hcs : ∀ c ∈ cs, MeasurableSet c.1.window) :
    Measurable fun p : ℝ × (ι → Phase) => historyWeight ε cs p.1 p.2 := by
  induction cs with
  | nil => exact measurable_const
  | cons c cs ih =>
    exact measurable_afterContact ε (hcs c List.mem_cons_self) c.2
      (ih fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc'))

theorem measurable_historySum [Fintype ι] (ε : ℝ) (l₀ : ι) {w : List (Slot ι)} (hw : ∀ σ ∈ w, MeasurableSet σ.window)
    (comp : ι → ι) : Measurable fun p : ℝ × (ι → Phase) => historySum ε l₀ w comp p.1 p.2 := by
  induction w generalizing comp with
  | nil => exact measurable_const
  | cons σ w ih =>
    exact Finset.measurable_fun_sum _ fun c _ => measurable_afterContact ε (hw σ List.mem_cons_self) c
      (ih (fun σ' hσ' => hw σ' (List.mem_cons_of_mem _ hσ')) _)

open Classical in
/-- The weight of a history in terms of `runHistory`: it is the indicator that all contacts exist, in this order, each
in its window. -/
theorem historyWeight_eq (ε : ℝ) (cs : List (Slot ι × ι × ι × Bool)) (t : ℝ) (F : ι → Phase) :
    historyWeight ε cs t F =
      if ∃ ts, (runHistory ε (cs.map Prod.snd) F).map Prod.fst = some ts ∧ (t :: ts).Pairwise (· < ·) ∧
        List.Forall₂ (fun t' c => t' ∈ c.1.window) ts cs then 1 else 0 := by
  induction cs generalizing t F with
  | nil => simp [historyWeight, runHistory]
  | cons c cs ih =>
    simp only [historyWeight, afterContact, List.map_cons, runHistory]
    cases h : contactStep ε c.2 F with
    | none => simp
    | some p =>
      simp only [Option.elim_some, Option.bind_some, ih]
      rw [← ite_and]
      refine if_congr ?_ rfl rfl
      constructor
      · rintro ⟨⟨h1, h2⟩, ts, h3, h4, h5⟩
        refine ⟨p.1 :: ts, ?_, ?_, List.Forall₂.cons h2 h5⟩
        · rw [Option.map_map]
          rw [Option.map_eq_some_iff] at h3 ⊢
          obtain ⟨q, hq, rfl⟩ := h3
          exact ⟨q, hq, rfl⟩
        · refine List.pairwise_cons.2 ⟨fun t' ht' => ?_, h4⟩
          rcases List.mem_cons.1 ht' with rfl | ht'
          · exact h1
          · exact h1.trans ((List.pairwise_cons.1 h4).1 t' ht')
      · rintro ⟨ts, h3, h4, h5⟩
        rw [Option.map_map, Option.map_eq_some_iff] at h3
        obtain ⟨q, hq, rfl⟩ := h3
        simp only [Function.comp_apply] at h4 h5
        obtain ⟨h4a, h4b⟩ := List.pairwise_cons.1 h4
        cases h5 with
        | cons h6 h7 =>
          exact ⟨⟨h4a _ List.mem_cons_self, h6⟩, q.1, by rw [hq]; rfl, h4b, h7⟩

theorem historyWeight_le_one (ε : ℝ) (cs : List (Slot ι × ι × ι × Bool)) (t : ℝ) (F : ι → Phase) :
    historyWeight ε cs t F ≤ 1 := by
  rw [historyWeight_eq]
  split_ifs <;> simp

end HardSphereFluctuations.Proofs.Kinetic
