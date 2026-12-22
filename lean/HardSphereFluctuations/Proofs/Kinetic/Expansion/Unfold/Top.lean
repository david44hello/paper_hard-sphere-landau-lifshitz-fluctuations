-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.Unfold.Induct

@[expose] public section

/-!
# Chronicles over all slabs are diagrams

A chronicle over all `L` slabs whose roots are all designated and connected is a connected layered diagram with initial
blocks. Its value is the integral of this diagram.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.UnfoldAux

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

section Diagram

variable {L r : ℕ} {n : Fin L → ℕ}

/-- The diagram of a chronicle over all slabs. -/
abbrev toDiagram (hL : 0 < L) (n : Fin L → ℕ) (x : Chron (Lines (Fin r) n) L) : Diagram L r where
  fresh := n
  birth l := ⟨min (x.birth l) (L - 1), by omega⟩
  contacts := x.contacts
  links := []

/-- The property of the chronicles that remain at the top. -/
def IsTopGood (ε : ℝ) (Γ L r : ℕ) (n : Fin L → ℕ) (x : Chron (Lines (Fin r) n) L) : Prop :=
  Good ε Γ L r Sum.inl (lastOf (Fin r) n) (markOf (fun _ => true) n) ⊤ x

variable {ε : ℝ} {Γ : ℕ} {x : Chron (Lines (Fin r) n) L}

theorem IsTopGood.birth_lt (hL : 0 < L) (hx : IsTopGood ε Γ L r n x) (l : Lines (Fin r) n) : x.birth l < L := by
  rcases l with a | p
  · rw [hx.mark_birth (.inl a) rfl]
    exact hL
  · exact (hx.birth_le (.inr p)).trans_lt p.1.2

theorem toDiagram_birth (hL : 0 < L) (hx : IsTopGood ε Γ L r n x) (l : Lines (Fin r) n) :
    ((toDiagram hL n x).birth l : ℕ) = x.birth l := by
  have h := hx.birth_lt hL l
  change min (x.birth l) (L - 1) = _
  omega

theorem toDiagram_present (hL : 0 < L) (hx : IsTopGood ε Γ L r n x) (k : Fin L) (l : Lines (Fin r) n) :
    (toDiagram hL n x).IsPresent k l ↔ x.birth l ≤ k ∧ (k : ℕ) ≤ lastOf (Fin r) n l := by
  rw [← toDiagram_birth hL hx]
  rcases l with a | p
  · exact ⟨fun h => ⟨h, k.2.le⟩, fun h => h.1⟩
  · exact Iff.rfl

theorem toDiagram_top (hL : 0 < L) (hx : IsTopGood ε Γ L r n x) (k : Fin L) (l : Lines (Fin r) n) :
    (toDiagram hL n x).IsTop k l ↔ x.birth l ≤ k ∧ (k : ℕ) < lastOf (Fin r) n l := by
  rw [← toDiagram_birth hL hx]
  rcases l with a | p
  · exact ⟨fun h => ⟨h, k.2⟩, fun h => h.1⟩
  · exact Iff.rfl

/-- **The conditions of a layered diagram.** -/
theorem toDiagram_isLayered (hL : 0 < L) (hx : IsTopGood ε Γ L r n x) :
    (toDiagram hL n x).IsLayered ε Γ (IsTied x.block) := by
  classical
  have hp := toDiagram_present hL hx
  have ht := toDiagram_top hL hx
  have hb := toDiagram_birth hL hx
  refine ⟨fun a => ?_, fun p => ?_, fun k c hc => ?_, fun k l hl => ?_, fun k => ?_,
    fun k l => (hx.slab k).cluster_le l, fun k l => ?_, fun k l => (hx.slab k).block_lt l, fun k => ?_, fun k p htop => ?_⟩
  · exact (hb (.inl a)).trans (hx.mark_birth (.inl a) rfl)
  · exact Fin.le_def.2 ((hb (.inr p)).trans_le (hx.birth_le (.inr p)))
  · obtain ⟨h1, h2, h3⟩ := (hx.slab k).contacts_present c hc
    exact ⟨(hp k _).2 h1, (hp k _).2 h2, h3⟩
  · obtain ⟨l', h1, h2⟩ := (hx.slab k).rooted l ((hp k l).1 hl)
    exact ⟨l', (ht k l').2 h1, h2⟩
  · refine le_trans (le_of_eq ?_) (hx.slab k).top_le
    congr 1
    exact Nat.card_congr (Equiv.subtypeEquivRight (ht k))
  · exact (hx.slab k).excess_le l
  · have hset : (toDiagram hL n x).present k = {l | x.birth l ≤ k ∧ (k : ℕ) ≤ lastOf (Fin r) n l} := by
      ext l
      exact hp k l
    rw [hset]
    exact (hx.slab k).forest
  · rcases (hx.slab k).continued (.inr p) (fun h => h) ((ht k _).1 htop) with ⟨l', h1, h2, h3⟩ | ⟨l', h1, h2, h3⟩
    · exact Or.inl ⟨l', h1, (ht k l').2 h2, h3⟩
    · refine Or.inr ⟨l', h1, (hp k l').2 h2, ?_⟩
      rcases h3 with h3 | ⟨h3, h4⟩
      · left
        exact Fin.lt_def.2 ((hb l').trans_lt h3)
      · refine Or.inr ⟨h3, h4.imp id fun h5 => ?_⟩
        rcases l' with a | q
        · exact ⟨a, rfl⟩
        · exact h5.elim

theorem toDiagram_isBlockDiagram (hL : 0 < L) (hx : IsTopGood ε Γ L r n x) :
    (toDiagram hL n x).IsBlockDiagram ε Γ x.block := by
  refine ⟨rfl, toDiagram_isLayered hL hx, fun l hl => ?_, fun l l' => ?_⟩
  · rw [toDiagram_birth hL hx]
    exact hx.tied_birth l hl
  · obtain ⟨v, hv⟩ := hx.rooted l
    obtain ⟨v', hv'⟩ := hx.rooted l'
    exact .trans _ _ _ hv (.trans _ _ _ ((hx.comps v v').1 trivial) (.symm _ _ hv'))

/-! ### The value -/

theorem toDiagram_timeline (hL : 0 < L) (x : Chron (Lines (Fin r) n) L) :
    timeline x.contacts = (toDiagram hL n x).timeline.map (Prod.map Fin.val id) := by
  unfold timeline Diagram.timeline
  rw [List.map_flatMap]
  simp only [List.map_map]
  rfl

theorem toDiagram_timeline_snd (hL : 0 < L) (x : Chron (Lines (Fin r) n) L) :
    (timeline x.contacts).map Prod.snd = (toDiagram hL n x).timeline.map Prod.snd := by
  rw [toDiagram_timeline hL, List.map_map]
  rfl

theorem toDiagram_startFlights (hL : 0 < L) (hx : IsTopGood ε Γ L r n x) (τ : ℝ) (z : Lines (Fin r) n → Phase) :
    (toDiagram hL n x).startFlights τ z = starts τ x.birth z := by
  funext l
  unfold Diagram.startFlights starts
  rw [toDiagram_birth hL hx]

theorem realized_iff {Λ : Type} [DecidableEq Λ] {i : ℕ} (ε τ : ℝ) (x : Chron Λ i) (z : Λ → Phase) :
    Realized ε τ x z ↔ RunOk ε ((timeline x.contacts).map Prod.snd) (starts τ x.birth z) ∧
      (runTimes ε ((timeline x.contacts).map Prod.snd) (starts τ x.birth z)).Pairwise (· < ·) ∧
      List.Forall₂ (InWindow τ) (runTimes ε ((timeline x.contacts).map Prod.snd) (starts τ x.birth z))
        (timeline x.contacts) := by
  unfold Realized
  convert Iff.rfl

open Classical in
theorem record_snd {Λ : Type} [DecidableEq Λ] {i : ℕ} (ε τ u w : ℝ) (x : Chron Λ i) (z : Λ → Phase) (l : Λ) :
    (record ε τ u w x z l).2 = (historySpeed ε ((timeline x.contacts).map Prod.snd) (starts τ x.birth z) l,
      if ∃ p ∈ (runTimes ε ((timeline x.contacts).map Prod.snd) (starts τ x.birth z)).zip (timeline x.contacts),
        MarkAt u w l p.1 p.2.2 then 1 else 0) := by
  unfold record
  congr!

theorem realizes_iff (hL : 0 < L) (hx : IsTopGood ε Γ L r n x) (τ : ℝ) (z : Lines (Fin r) n → Phase) (ts : List ℝ) :
    (toDiagram hL n x).Realizes ε τ z ts ↔ Realized ε τ x z ∧
      ts = runTimes ε ((timeline x.contacts).map Prod.snd) (starts τ x.birth z) := by
  rw [realized_iff]
  unfold Diagram.Realizes
  rw [toDiagram_startFlights hL hx, ← toDiagram_timeline_snd hL, toDiagram_timeline hL]
  rw [List.forall₂_map_right_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨⟨ts', F⟩, h4, rfl⟩ := Option.map_eq_some_iff.1 h1
    obtain ⟨h5, h6, _⟩ := runHistory_eq_some_iff.1 h4
    subst h6
    exact ⟨⟨h5, h2, h3⟩, rfl⟩
  · rintro ⟨⟨h1, h2, h3⟩, rfl⟩
    exact ⟨by rw [runHistory_of_ok _ h1]; rfl, h2, h3⟩

theorem record_eq_marks (hL : 0 < L) (hx : IsTopGood ε Γ L r n x) {τ : ℝ} (u w : ℝ) {z : Lines (Fin r) n → Phase}
    (hz : Realized ε τ x z) (a : Fin r) :
    (record ε τ u w x z (.inl a)).2 = (toDiagram hL n x).marks ε τ u w z a := by
  classical
  rw [record_snd]
  unfold Diagram.marks
  rw [toDiagram_startFlights hL hx, ← toDiagram_timeline_snd hL]
  refine Prod.ext rfl (if_congr ?_ rfl rfl)
  simp only [realizes_iff hL hx]
  constructor
  · rintro ⟨p, hp, h1⟩
    refine ⟨_, ⟨hz, rfl⟩, ?_⟩
    nth_rewrite 2 [toDiagram_timeline hL] at hp
    rw [List.zip_map_right, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact ⟨q, hq, h1⟩
  · rintro ⟨ts, ⟨_, rfl⟩, q, hq, h1⟩
    refine ⟨Prod.map id (Prod.map Fin.val id) q, ?_, h1⟩
    nth_rewrite 2 [toDiagram_timeline hL]
    rw [List.zip_map_right]
    exact List.mem_map_of_mem hq

theorem lineWeight_eq (ε : ℝ) (n : Fin L → ℕ) : lineWeight ε n =
    (∏ i, ((n i).factorial : ℝ≥0∞))⁻¹ * ENNReal.ofReal (activity ε ^ (∑ i, n i)) := by
  have h0 : 0 ≤ activity ε := by unfold activity; positivity
  unfold lineWeight
  rw [ENNReal.prod_inv_distrib fun i _ j _ _ => Or.inr (ENNReal.natCast_ne_top _), ← Finset.prod_pow_eq_pow_sum,
    ENNReal.ofReal_prod_of_nonneg fun i _ => pow_nonneg h0 _, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast Nat.factorial_pos _), ENNReal.ofReal_natCast, div_eq_mul_inv,
    mul_comm]

/-- **The value of a chronicle over all slabs.** -/
theorem value_le_blockIntegral (hL : 0 < L) (hx : IsTopGood ε Γ L r n x) (τ u w : ℝ) (g : ℕ → Phase → ℝ)
    (c : ∀ h : ℕ, (Fin h → Phase) → ℝ) (H : (Fin r → ℝ × ℝ) → ℝ≥0∞) :
    lineWeight ε n * value ε τ u w g c x Sum.inl (fun _ => true) (fun X => H fun a => (X a).2) ≤
      (∏ i, (((toDiagram hL n x).fresh i).factorial : ℝ≥0∞))⁻¹ *
        (toDiagram hL n x).blockIntegral ε τ g c x.block fun z => H ((toDiagram hL n x).marks ε τ u w z) := by
  classical
  unfold Diagram.blockIntegral
  rw [lineWeight_eq, mul_assoc]
  refine mul_le_mul_right (mul_le_mul_right ?_ _) _
  refine le_trans (le_of_eq ?_) (lintegral_indicator_le _ _)
  unfold value
  rw [phaseVolume_eq]
  refine lintegral_congr fun z => ?_
  have hset : (z ∈ {z | ∃ ts, (toDiagram hL n x).Realizes ε τ z ts}) ↔ Realized ε τ x z := by
    simp only [mem_ofPred_eq, realizes_iff hL hx]
    exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨_, h, rfl⟩⟩
  by_cases hz : Realized ε τ x z
  · rw [indicator_of_mem (hset.2 hz), ite_eq_left hz]
    congr 1
    · have hb : (fun l => g ((toDiagram hL n x).birth l)) = fun l => g (x.birth l) :=
        funext fun l => congrArg g (toDiagram_birth hL hx l)
      rw [hb]
    · refine congrArg H (funext fun a => ?_)
      exact record_eq_marks hL hx u w hz a
  · rw [indicator_of_notMem fun h => hz (hset.1 h), ite_eq_right hz, mul_zero]

theorem toDiagram_injective (hL : 0 < L) {n₁ n₂ : Fin L → ℕ} {x₁ : Chron (Lines (Fin r) n₁) L}
    {x₂ : Chron (Lines (Fin r) n₂) L} (h₁ : IsTopGood ε Γ L r n₁ x₁) (h₂ : IsTopGood ε Γ L r n₂ x₂)
    (h : (⟨toDiagram hL n₁ x₁, x₁.block⟩ : Σ G : Diagram L r, Setoid G.Line) = ⟨toDiagram hL n₂ x₂, x₂.block⟩) :
    (⟨n₁, x₁⟩ : Σ n : Fin L → ℕ, Chron (Lines (Fin r) n) L) = ⟨n₂, x₂⟩ := by
  obtain rfl : n₁ = n₂ := congrArg (fun q : Σ G : Diagram L r, Setoid G.Line => q.1.fresh) h
  obtain ⟨h3, h4⟩ := Sigma.mk.inj h
  have hbirth := toDiagram_birth hL h₁
  have hbirth' := toDiagram_birth hL h₂
  unfold toDiagram at h3
  simp only [Diagram.mk.injEq, heq_eq_eq, true_and, and_true] at h3
  obtain ⟨h5, h6⟩ := h3
  congr 1
  refine Chron.ext ?_ h6 (eq_of_heq h4)
  funext l
  rw [← hbirth, ← hbirth']
  exact congrArg Fin.val (congrFun h5 l)

/-- The sum over the chronicles at the top is at most the sum over the diagrams. -/
theorem chronSum_le_blockSum (hL : 0 < L) (T u w : ℝ) (g : ℕ → Phase → ℝ) (c : ∀ h : ℕ, (Fin h → Phase) → ℝ)
    (H : (Fin r → ℝ × ℝ) → ℝ≥0∞) :
    chronSum (Fin r) L ε (T / L) u w g c (fun _ => true) (IsDependent ε Γ L r (fun _ => true) ⊤)
      (fun X => H fun a => (X a).2) ≤ blockSum ε T Γ L r g c u w H := by
  classical
  unfold chronSum blockSum
  simp only [← ENNReal.tsum_mul_left]
  rw [← ENNReal.tsum_sigma' fun q : Σ n : Fin L → ℕ, Chron (Lines (Fin r) n) L => lineWeight ε q.1 *
      (if IsDependent ε Γ L r (fun _ => true) ⊤ q.1 q.2 then
        value ε (T / L) u w g c q.2 Sum.inl (fun _ => true) (fun X => H fun a => (X a).2) else 0),
    ← ENNReal.tsum_sigma' fun q : Σ G : Diagram L r, Setoid G.Line => if q.1.IsBlockDiagram ε Γ q.2 then
      (∏ i, ((q.1.fresh i).factorial : ℝ≥0∞))⁻¹ *
        q.1.blockIntegral ε (T / L) g c q.2 fun z => H (q.1.marks ε (T / L) u w z) else 0]
  have hgood : ∀ q : Σ n : Fin L → ℕ, Chron (Lines (Fin r) n) L, lineWeight ε q.1 *
      (if IsDependent ε Γ L r (fun _ => true) ⊤ q.1 q.2 then
        value ε (T / L) u w g c q.2 Sum.inl (fun _ => true) (fun X => H fun a => (X a).2) else 0) ≠ 0 →
      IsDependent ε Γ L r (fun _ => true) ⊤ q.1 q.2 := fun q hq => by
    by_contra hn
    exact hq (by rw [ite_eq_right hn, mul_zero])
  refine tsum_le_tsum_of_injOn (fun q => ⟨toDiagram hL q.1 q.2, q.2.block⟩) (fun q q' hq hq' h => ?_) fun q hq => ?_
  · exact toDiagram_injective hL (hgood q hq).1 (hgood q' hq').1 h
  · have hx := hgood q hq
    rw [ite_eq_left hx, ite_eq_left (toDiagram_isBlockDiagram hL hx.1)]
    exact value_le_blockIntegral hL hx.1 (T / L) u w g c H

end Diagram

end HardSphereFluctuations.Proofs.Kinetic.UnfoldAux
