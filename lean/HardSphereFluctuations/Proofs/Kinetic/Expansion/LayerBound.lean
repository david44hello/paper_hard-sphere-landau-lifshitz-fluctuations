-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.ContactTimes
public import HardSphereFluctuations.Proofs.Kinetic.Expansion.TreeInequality
public import HardSphereFluctuations.Proofs.Kinetic.Expansion.LayerBound.Selection

@[expose] public section

/-!
# The weight of a layer is bounded by lists of contacts

For almost every start, `|∏_B (∏_C κ_C) u(B)|` is at most the number of the contact lists that are realized from this
start and have the given clusters and blocks. Each list contains the elastic collisions of the clusters and one
encounter for every edge of a spanning tree of every block. Along each of these lists the final states, the largest
speeds and the collision marks are those of the autonomous evolution.
-/

namespace HardSphereFluctuations.Proofs.Kinetic

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

section Lists

variable {V : Type}

/-- Two labels have an elastic collision in the list. -/
def Hits (ℓ : List (V × V × Bool)) (a b : V) : Prop := (a, b, true) ∈ ℓ

/-- Two labels have a contact in the list. -/
def Contacts (ℓ : List (V × V × Bool)) (a b : V) : Prop := ∃ s, (a, b, s) ∈ ℓ

/-- The cluster of `l`. -/
def hitClass (ℓ : List (V × V × Bool)) (l : V) : Set V := {k | Relation.EqvGen (Hits ℓ) l k}

/-- The block of `l`. -/
def contactClass (ℓ : List (V × V × Bool)) (l : V) : Set V := {k | Relation.EqvGen (Contacts ℓ) l k}

open Classical in
/-- The caps of a slab and the forest condition for a list of contacts. -/
structure IsLayerList (Q : Slab) (ℓ : List (V × V × Bool)) : Prop where
  ne : ∀ c ∈ ℓ, c.1 ≠ c.2.1
  cluster_le : ∀ l, (hitClass ℓ l).ncard ≤ Q.Λ
  excess_le : ∀ l, (ℓ.filter fun c => c.2.2 = true ∧ c.1 ∈ hitClass ℓ l).length + 1 ≤ Q.Γ + (hitClass ℓ l).ncard
  block_lt : ∀ l, (hitClass ℓ '' contactClass ℓ l).ncard < Q.M
  forest : (ℓ.filter fun c => c.2.2 = false).length + (range (contactClass ℓ)).ncard = (range (hitClass ℓ)).ncard

/-- The list has the clusters and the blocks of the layer `y`. -/
structure FitsLayer (Q : Slab) (y : Layer V) (ℓ : List (V × V × Bool)) : Prop where
  isLayerList : IsLayerList Q ℓ
  blocks : ∀ a b, Relation.EqvGen (Contacts ℓ) a b ↔ y.1 a b
  clusters : ∀ a b, Relation.EqvGen (Hits ℓ) a b ↔
    ∃ h : Quotient.mk y.1 a = Quotient.mk y.1 b, y.2 (Quotient.mk y.1 b) ⟨a, h⟩ ⟨b, rfl⟩

/-- The record of a label along the autonomous evolution of its cluster. -/
noncomputable def layerRecord [Finite V] {m : ℕ} (Q : Slab) (O : Observation m) (i : ℕ) (y : Layer V) (X : V → Phase)
    (l : V) : Rec m :=
  slabRecord Q O i (V := ClassOf (y.2 (Quotient.mk y.1 l)) (Quotient.mk _ ⟨l, rfl⟩)) (fun k => X k) ⟨⟨l, rfl⟩, rfl⟩

theorem layerEvolve_eq [Finite V] {m : ℕ} (Q : Slab) (O : Observation m) (i : ℕ) (y : Layer V) (X : V → Marked m)
    (l : V) : layerEvolve Q O i y X l = (Q.layerFlow y (fun k => (X k).1) Q.τ l,
      mergeRecord Q.τ O i (X l).2 (layerRecord Q O i y (fun k => (X k).1) l)) := rfl

open Classical in
/-- State at time `τ`, largest speed, and mark of a collision in `(u, w]`, along a list of contacts. -/
noncomputable def listOutput (ε τ u w : ℝ) (ℓ : List (V × V × Bool)) (X : V → Phase) (l : V) : Phase × ℝ × ℝ :=
  match runHistory ε ℓ X with
  | none => (X l, 0, 0)
  | some p => (flightAt τ (p.2 l), historySpeed ε ℓ X l,
      if ∃ e ∈ p.1.zip ℓ, e.1 ∈ Ioc u w ∧ e.2.2.2 = true ∧ (e.2.1 = l ∨ e.2.2.1 = l) then 1 else 0)

/-! ### The list of a tree family -/

namespace LayerBoundAux

theorem length_filter_map {α β : Type*} {C : List α} (hC : C.Nodup) (f : α → β) (p : β → Prop) [DecidablePred p] :
    ((C.map f).filter fun c => p c).length = {e | e ∈ C ∧ p (f e)}.ncard := by
  classical
  have h : {e | e ∈ C ∧ p (f e)} = ((C.filter fun e => p (f e)).toFinset : Set α) := by
    ext e; simp
  rw [h, ncard_coe_finset, List.toFinset_card_of_nodup (hC.filter _), List.filter_map, List.length_map]
  rfl

section Fits

variable [Finite V] {Q : Slab} {y : Layer V} {x : V → Phase} {T : ∀ b, TreeOf Q y x b} {C : List (ℝ × V × V × Bool)}

theorem hits_iff (hC : ∀ p, p ∈ C ↔ p ∈ events T) {a b : V} :
    Hits (C.map Prod.snd) a b ↔ ∃ t, (t, a, b) ∈ layerHits Q y x := by
  simp [Hits, hC, events]

theorem encounters_iff (hC : ∀ p, p ∈ C ↔ p ∈ events T) {a b : V} :
    (a, b, false) ∈ C.map Prod.snd ↔ ∃ t, (t, a, b) ∈ encounters T := by
  simp [hC, events]

theorem contacts_iff (hC : ∀ p, p ∈ C ↔ p ∈ events T) {a b : V} : Contacts (C.map Prod.snd) a b ↔
    (∃ t, (t, a, b) ∈ layerHits Q y x) ∨ ∃ t, (t, a, b) ∈ encounters T := by
  rw [← hits_iff hC, ← encounters_iff hC]
  constructor
  · rintro ⟨s, hs⟩
    cases s with
    | true => exact Or.inl hs
    | false => exact Or.inr hs
  · rintro (h | h)
    · exact ⟨_, h⟩
    · exact ⟨_, h⟩

theorem hits_eqvGen (hε : 0 < Q.ε) (hg : IsGoodStart Q y x) (hw : Q.layerWeight y x ≠ 0)
    (hC : ∀ p, p ∈ C ↔ p ∈ events T) {a b : V} :
    Relation.EqvGen (Hits (C.map Prod.snd)) a b ↔ clusterAt y a = clusterAt y b := by
  rw [show Hits (C.map Prod.snd) = fun a b => ∃ t, (t, a, b) ∈ layerHits Q y x from
    funext fun a => funext fun b => propext (hits_iff hC)]
  exact ⟨hits_same, hits_connect hε hg fun w => (block_spec hw w.1).1 w.2⟩

theorem contacts_eqvGen (hε : 0 < Q.ε) (hg : IsGoodStart Q y x) (hw : Q.layerWeight y x ≠ 0)
    (hC : ∀ p, p ∈ C ↔ p ∈ events T) {a b : V} :
    Relation.EqvGen (Contacts (C.map Prod.snd)) a b ↔ Quotient.mk y.1 a = Quotient.mk y.1 b := by
  constructor
  · intro h
    induction h with
    | rel a b h =>
      rcases (contacts_iff hC).1 h with ⟨t, h⟩ | ⟨t, h⟩
      · exact congrArg Sigma.fst (hit_spec hg h).2.2
      · obtain ⟨_, _, _, -, h1, h2⟩ := encounter_clusters h
        exact (congrArg Sigma.fst h1).trans (congrArg Sigma.fst h2).symm
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  · refine blocks_connect hg T (fun a a' h => ?_) fun a a' h => (contacts_iff hC).2 (Or.inr h)
    exact eqvGen_lift id (fun a b h => Relation.EqvGen.rel _ _ ⟨true, h⟩) ((hits_eqvGen hε hg hw hC).2 h)

theorem hitClass_eq (hε : 0 < Q.ε) (hg : IsGoodStart Q y x) (hw : Q.layerWeight y x ≠ 0)
    (hC : ∀ p, p ∈ C ↔ p ∈ events T) :
    hitClass (C.map Prod.snd) = fun l => {k | clusterAt y k = clusterAt y l} := by
  funext l
  ext k
  exact (hits_eqvGen hε hg hw hC).trans eq_comm

theorem contactClass_eq (hε : 0 < Q.ε) (hg : IsGoodStart Q y x) (hw : Q.layerWeight y x ≠ 0)
    (hC : ∀ p, p ∈ C ↔ p ∈ events T) :
    contactClass (C.map Prod.snd) = fun l => {k | Quotient.mk y.1 k = Quotient.mk y.1 l} := by
  funext l
  ext k
  exact (contacts_eqvGen hε hg hw hC).trans eq_comm

/-- The number of the encounters in the list. -/
theorem length_encounters (hC : ∀ p, p ∈ C ↔ p ∈ events T) :
    {e | e ∈ C ∧ e.2.2.2 = false}.ncard = (encounters T).ncard := by
  have h : {e | e ∈ C ∧ e.2.2.2 = false} = (fun e : ℝ × V × V => (e.1, e.2.1, e.2.2, false)) '' encounters T := by
    ext ⟨t, a, b, s⟩
    simp only [hC, events, mem_ofPred_eq, mem_image, Prod.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hs, h⟩ | ⟨hs, h⟩, hf⟩
      · exact absurd (hs.symm.trans hf) (by simp)
      · exact ⟨t, a, b, h, rfl, rfl, rfl, hf.symm⟩
    · rintro ⟨_, _, _, h, rfl, rfl, rfl, rfl⟩
      exact ⟨Or.inr ⟨rfl, h⟩, rfl⟩
  rw [h, ncard_image_of_injective]
  rintro ⟨t, a, b⟩ ⟨t', a', b'⟩ h
  simp only [Prod.mk.injEq, and_true] at h ⊢
  exact h

/-- The number of the collisions of a set of labels in the list. -/
theorem length_hits (hC : ∀ p, p ∈ C ↔ p ∈ events T) (S : Set V) :
    {e | e ∈ C ∧ (e.2.2.2 = true ∧ e.2.1 ∈ S)}.ncard = {h ∈ layerHits Q y x | h.2.1 ∈ S}.ncard := by
  have h : {e | e ∈ C ∧ (e.2.2.2 = true ∧ e.2.1 ∈ S)} =
      (fun e : ℝ × V × V => (e.1, e.2.1, e.2.2, true)) '' {h ∈ layerHits Q y x | h.2.1 ∈ S} := by
    ext ⟨t, a, b, s⟩
    simp only [hC, events, mem_ofPred_eq, mem_image, Prod.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hs, h⟩ | ⟨hs, h⟩, hf, ha⟩
      · exact ⟨t, a, b, ⟨h, ha⟩, rfl, rfl, rfl, hf.symm⟩
      · exact absurd (hs.symm.trans hf) (by simp)
    · rintro ⟨_, _, _, ⟨h, ha⟩, rfl, rfl, rfl, rfl⟩
      exact ⟨Or.inl ⟨rfl, h⟩, rfl, ha⟩
  rw [h, ncard_image_of_injective]
  rintro ⟨t, a, b⟩ ⟨t', a', b'⟩ h
  simp only [Prod.mk.injEq, and_true] at h ⊢
  exact h

open Classical in
/-- **The list has the clusters and the blocks of the layer, and the caps hold.** -/
theorem fitsLayer (hε : 0 < Q.ε) (hΛ : 1 ≤ Q.Λ) (hg : IsGoodStart Q y x) (hw : Q.layerWeight y x ≠ 0) (hnd : C.Nodup)
    (hC : ∀ p, p ∈ C ↔ p ∈ events T) : FitsLayer Q y (C.map Prod.snd) := by
  have hcl := hitClass_eq hε hg hw hC
  have hbl := contactClass_eq hε hg hw hC
  have hcaps := cluster_caps hε hΛ hg fun w => (block_spec hw w.1).1 w.2
  refine ⟨⟨fun c hc => ?_, fun l => ?_, fun l => ?_, fun l => ?_, ?_⟩, fun a b => ?_, fun a b => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hc
    exact (event_contact hg ((hC p).1 hp)).2.1
  · rw [hcl]
    exact (hcaps l).1
  · rw [length_filter_map hnd Prod.snd fun c => c.2.2 = true ∧ c.1 ∈ hitClass (C.map Prod.snd) l, length_hits hC, hcl]
    exact (hcaps l).2
  · rw [hcl, hbl, ncard_fibers (clusterAt y), ncard_clusters]
    exact (block_spec hw _).2.1
  · rw [length_filter_map hnd Prod.snd fun c => c.2.2 = false, length_encounters hC, hcl, hbl, ← image_univ,
      ← image_univ, ncard_fibers (Quotient.mk y.1), ncard_fibers (clusterAt y), image_univ, image_univ,
      Quotient.mk_surjective.range_eq, (clusterAt_surjective y).range_eq, ncard_univ, ncard_univ]
    exact ncard_encounters hg T
  · rw [contacts_eqvGen hε hg hw hC]
    exact Quotient.eq
  · rw [hits_eqvGen hε hg hw hC, clusterAt_eq_iff]

/-! ### The list gives back the evolution -/

open Classical in
theorem list_run (hε : 0 < Q.ε) (hτ : 0 < Q.τ) (hg : IsGoodStart Q y x) (hC : ∀ p, p ∈ C ↔ p ∈ events T)
    (hs : C.Pairwise fun p q => p.1 < q.1) :
    ∃ F, Passes Q.ε Q.τ (C.map Prod.snd) x (C.map Prod.fst) F ∧ (∀ l, flightAt Q.τ (F l) = Q.layerFlow y x Q.τ l) ∧
      ∀ l, historySpeed Q.ε (C.map Prod.snd) x l = ⨆ t : Icc (0 : ℝ) Q.τ, norm3 (Q.layerFlow y x t l).2 := by
  have hlist : IsTimedList Q.ε Q.τ (Q.layerFlow y x) (layerHits Q y x) 0 C := by
    refine ⟨hs, fun p hp => ?_, fun t a b => ?_⟩
    · have h := event_contact hg ((hC p).1 hp)
      exact ⟨h.1.1, h.1.2, h.2⟩
    · rw [hC]
      simp only [events, mem_ofPred_eq, true_and, reduceCtorEq, false_and, or_false]
      exact ⟨fun h => ⟨h, (hit_spec hg h).1.1⟩, fun h => h.1⟩
  obtain ⟨F, h1, h2, h3⟩ := run_along (layer_system hε hg) C 0 x le_rfl hτ hlist fun l => by
    rw [layerFlow_zero]
    refine Prod.ext ?_ rfl
    simp [flightAt]
  refine ⟨F, ⟨h1, List.pairwise_map.2 hs, fun t ht => ?_⟩, h2, fun l => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ht
    exact (event_contact hg ((hC p).1 hp)).1
  · rw [← (h3 l).csSup_eq, speeds, sSup_image']

theorem zip_split {α β : Type*} (C : List (α × β)) : (C.map Prod.fst).zip (C.map Prod.snd) = C := by
  induction C with
  | nil => rfl
  | cons c C ih => simp [ih]

open Classical in
theorem layerRecord_snd {m : ℕ} (O : Observation m) (i : ℕ) (l : V) : (layerRecord Q O i y x l).2 =
    (⨆ t : Icc (0 : ℝ) Q.τ, norm3 (Q.layerFlow y x t l).2,
      if ∃ s ∈ Ioc (localTime Q.τ i O.start) (localTime Q.τ i O.stop), ∃ j,
        IsCollision Q.ε (motionOf Q y x (clusterAt y l)) s (Finite.equivFin _ (toMember y l)) j then 1 else 0) := rfl

/-- **The output along the list** is the output of the autonomous evolution of the clusters. -/
theorem listOutput_eq (hε : 0 < Q.ε) (hτ : 0 < Q.τ) (hg : IsGoodStart Q y x) (hC : ∀ p, p ∈ C ↔ p ∈ events T)
    (hs : C.Pairwise fun p q => p.1 < q.1) {m : ℕ} (O : Observation m) (i : ℕ) (l : V) :
    listOutput Q.ε Q.τ (localTime Q.τ i O.start) (localTime Q.τ i O.stop) (C.map Prod.snd) x l =
      (Q.layerFlow y x Q.τ l, (layerRecord Q O i y x l).2) := by
  classical
  obtain ⟨F, hp, h1, h2⟩ := list_run hε hτ hg hC hs
  have hmark := mark_iff hε hg (u := localTime Q.τ i O.start) (w := localTime Q.τ i O.stop) (le_max_left _ _)
    (max_le hτ.le (min_le_left _ _)) l
  have hiff : (∃ e ∈ C, e.1 ∈ Ioc (localTime Q.τ i O.start) (localTime Q.τ i O.stop) ∧ e.2.2.2 = true ∧
      (e.2.1 = l ∨ e.2.2.1 = l)) ↔ ∃ h ∈ layerHits Q y x,
        h.1 ∈ Ioc (localTime Q.τ i O.start) (localTime Q.τ i O.stop) ∧ (h.2.1 = l ∨ h.2.2 = l) := by
    constructor
    · rintro ⟨e, he, ht, hf, hl⟩
      rcases (hC e).1 he with ⟨-, h⟩ | ⟨hf', -⟩
      · exact ⟨_, h, ht, hl⟩
      · exact absurd (hf'.symm.trans hf) (by simp)
    · rintro ⟨h, hh, ht, hl⟩
      exact ⟨(h.1, h.2.1, h.2.2, true), (hC _).2 (Or.inl ⟨rfl, hh⟩), ht, rfl, hl⟩
  rw [layerRecord_snd]
  unfold listOutput
  rw [hp.1]
  simp only [zip_split, h1, h2, hiff, hmark]

end Fits

end LayerBoundAux

open LayerBoundAux

open Classical in
/-- **The contact lists of a layer.** -/
theorem layer_le [Finite V] (hTR : TruncatedFlowRegular) {Q : Slab} (hε : 0 < Q.ε) (hτ : 0 < Q.τ) (hΛ : 1 ≤ Q.Λ)
    {m : ℕ} {O : Observation m} (hO : O.start ≤ O.stop) (i : ℕ) (y : Layer V) :
    ∀ᵐ x ∂(phaseVolume V), ∀ ψ : (V → Phase × ℝ × ℝ) → ℝ≥0∞,
      ENNReal.ofReal |(Q.layerWeight y x : ℝ)| *
          ψ (fun l => (Q.layerFlow y x Q.τ l, (layerRecord Q O i y x l).2)) ≤
        ∑' ℓ : List (V × V × Bool), if FitsLayer Q y ℓ ∧ ∃ ts F, Passes Q.ε Q.τ ℓ x ts F then
          ψ (listOutput Q.ε Q.τ (localTime Q.τ i O.start) (localTime Q.τ i O.stop) ℓ x) else 0 := by
  filter_upwards [ae_goodStart hTR hε hτ y] with x hg ψ
  by_cases hw : Q.layerWeight y x = 0
  · simp [hw]
  choose C hnd hC hs using fun T : ∀ b, TreeOf Q y x b => exists_sorted_list (events_finite hg T) (events_tie hg T)
  have hinj : Function.Injective fun T => (C T).map Prod.snd := fun T T' h => by
    have hsub : ∀ {T T'}, (C T).map Prod.snd = (C T').map Prod.snd → edgesOf T ⊆ edgesOf T' := fun {T T'} h =>
      edgesOf_subset hg fun a b hab => by rwa [← encounters_iff (hC T'), ← h, encounters_iff (hC T)]
    exact edgesOf_injective ((hsub h).antisymm (hsub h.symm))
  refine le_trans ?_ (ENNReal.tsum_comp_le_tsum_of_injective hinj _)
  have hterm : ∀ T, FitsLayer Q y ((C T).map Prod.snd) ∧ ∃ ts F, Passes Q.ε Q.τ ((C T).map Prod.snd) x ts F := fun T =>
    ⟨fitsLayer hε hΛ hg hw (hnd T) (hC T), _, (list_run hε hτ hg (hC T) (hs T)).imp fun _ h => h.1⟩
  have hout : ∀ T, listOutput Q.ε Q.τ (localTime Q.τ i O.start) (localTime Q.τ i O.stop) ((C T).map Prod.snd) x =
      fun l => (Q.layerFlow y x Q.τ l, (layerRecord Q O i y x l).2) := fun T =>
    funext fun l => listOutput_eq hε hτ hg (hC T) (hs T) O i l
  simp only [ite_eq_left (hterm _), hout]
  let _ := Fintype.ofFinite (∀ b, TreeOf Q y x b)
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
  refine mul_le_mul_left ?_ _
  rw [← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (by exact_mod_cast abs_layerWeight_le hw)

end Lists

end HardSphereFluctuations.Proofs.Kinetic
