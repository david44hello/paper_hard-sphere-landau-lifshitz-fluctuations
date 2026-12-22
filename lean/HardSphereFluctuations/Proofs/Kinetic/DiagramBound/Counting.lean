-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.DiagramBound.Links
public import HardSphereFluctuations.Proofs.Kinetic.DiagramBound.Regroup

@[expose] public section

/-!
# The number of shapes

All but `K L` lines live in one slab only, and there are at most `K` links. So the number of the shapes with given fresh
lines is at most a polynomial in the number of the lines.
-/

namespace HardSphereFluctuations.Proofs.Kinetic

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

variable {L r : ℕ}

namespace CountingAux

/-! ### The lines of a slab -/

section Lines

variable {G : Diagram L r} {K : ℕ}

/-- The fresh lines of slab `i` are present in slab `i`. -/
lemma isPresent_fresh (hG : G.IsRetained K) (i : Fin L) (k : Fin (G.fresh i)) : G.IsPresent i (.inr ⟨i, k⟩) :=
  ⟨hG.birth_le ⟨i, k⟩, le_rfl⟩

lemma fresh_le_lineCount (hG : G.IsRetained K) (i : Fin L) : G.fresh i ≤ G.lineCount i := by
  have hinj : Function.Injective
      fun k : Fin (G.fresh i) => (⟨.inr ⟨i, k⟩, isPresent_fresh hG i k⟩ : {l : G.Line // G.IsPresent i l}) := by
    intro k k' h
    simpa using h
  simpa [Diagram.lineCount] using Nat.card_le_card_of_injective _ hinj

/-- A line of slab `i` that is not a top line is a fresh line of slab `i`. -/
lemma eq_fresh_of_not_isTop {i : Fin L} {l : G.Line} (hl : G.IsPresent i l) (ht : ¬ G.IsTop i l) :
    ∃ k : Fin (G.fresh i), l = .inr ⟨i, k⟩ := by
  rcases l with a | ⟨j, k⟩
  · exact absurd hl ht
  · obtain rfl : i = j := le_antisymm hl.2 (not_lt.1 fun h => ht ⟨hl.1, h⟩)
    exact ⟨k, rfl⟩

lemma lineCount_le (hG : G.IsRetained K) (i : Fin L) : G.lineCount i ≤ G.fresh i + K := by
  classical
  have hsurj : ∀ l : {l : G.Line // G.IsPresent i l}, ∃ y : Fin (G.fresh i) ⊕ {l : G.Line // G.IsTop i l},
      Sum.elim (fun k => (.inr ⟨i, k⟩ : G.Line)) Subtype.val y = l.1 := by
    rintro ⟨l, hl⟩
    by_cases ht : G.IsTop i l
    · exact ⟨.inr ⟨l, ht⟩, rfl⟩
    · obtain ⟨k, rfl⟩ := eq_fresh_of_not_isTop hl ht
      exact ⟨.inl k, rfl⟩
  choose f hf using hsurj
  have hinj : Function.Injective f := fun l l' h => Subtype.ext (by rw [← hf l, ← hf l', h])
  have h := Nat.card_le_card_of_injective f hinj
  rw [Nat.card_sum, Nat.card_eq_fintype_card (α := Fin (G.fresh i)), Fintype.card_fin] at h
  exact h.trans (Nat.add_le_add_left (hG.top_le i) _)

lemma card_line (G : Diagram L r) : Fintype.card G.Line = r + ∑ i, G.fresh i := by
  simp [Diagram.Line]

/-- Every line is present in one slab at least. -/
lemma exists_isPresent (hG : G.IsRetained K) (l : G.Line) : ∃ i, G.IsPresent i l := by
  rcases l with a | ⟨j, k⟩
  · exact ⟨G.birth (.inl a), le_refl (G.birth (.inl a))⟩
  · exact ⟨j, isPresent_fresh hG j k⟩

lemma card_line_le_size (hG : G.IsRetained K) : Fintype.card G.Line ≤ G.size := by
  choose f hf using exists_isPresent hG
  have hinj : Function.Injective fun l : G.Line => (⟨f l, l, hf l⟩ : Σ i, {l : G.Line // G.IsPresent i l}) := by
    intro l l' h
    exact congrArg (fun y : Σ i, {l : G.Line // G.IsPresent i l} => (y.2 : G.Line)) h
  have h := Nat.card_le_card_of_injective _ hinj
  rwa [Nat.card_sigma, Nat.card_eq_fintype_card] at h

lemma length_links_lt (hG : G.IsRetained K) (hr : 1 ≤ r) : G.links.length + 1 ≤ Fintype.card G.Line := by
  let l₀ : G.Line := .inl ⟨0, hr⟩
  have h1 := card_freeComps_linkComp l₀ (hG.isLinkForest l₀)
  have h2 := card_freeComps_id l₀
  omega

end Lines

/-! ### Codes for lists and for functions -/

section Codes

variable {α β : Type*}

/-- A list as a finite sequence. -/
def listCode (N : ℕ) (l : List α) : Fin N → Option α := fun i => l[(i : ℕ)]?

/-- A list of length at most `N` is determined by its first `N` entries. -/
lemma eq_of_listCode_eq {N : ℕ} {l l' : List α} (hl : l.length ≤ N) (hl' : l'.length ≤ N)
    (h : listCode N l = listCode N l') : l = l' := by
  refine List.ext_getElem? fun i => ?_
  by_cases hi : i < N
  · exact congrFun h ⟨i, hi⟩
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

open Classical in
/-- The values of `f` at the points where it differs from `f₀`. -/
noncomputable def changes [Fintype α] (f₀ f : α → β) : List (α × β) :=
  (Finset.univ.filter fun x => f x ≠ f₀ x).toList.map fun x => (x, f x)

lemma mem_changes [Fintype α] {f₀ f : α → β} {x : α} {y : β} :
    (x, y) ∈ changes f₀ f ↔ f x ≠ f₀ x ∧ f x = y := by
  simp only [changes, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨x', h, rfl, rfl⟩
    exact ⟨h, rfl⟩
  · rintro ⟨h, rfl⟩
    exact ⟨x, h, rfl, rfl⟩

lemma length_changes [Fintype α] (f₀ f : α → β) : (changes f₀ f).length = Nat.card {x // f x ≠ f₀ x} := by
  classical
  rw [changes, List.length_map, Finset.length_toList, Nat.card_eq_fintype_card, Fintype.card_subtype]

lemma changes_injective [Fintype α] (f₀ : α → β) : Function.Injective (changes f₀) := by
  intro f g h
  funext x
  by_cases hf : f x = f₀ x
  · by_contra hne
    have h1 : (x, g x) ∈ changes f₀ g := mem_changes.2 ⟨fun h' => hne (hf.trans h'.symm), rfl⟩
    rw [← h] at h1
    exact (mem_changes.1 h1).1 hf
  · have h1 : (x, f x) ∈ changes f₀ f := mem_changes.2 ⟨hf, rfl⟩
    rw [h] at h1
    exact (mem_changes.1 h1).2.symm

end Codes

/-! ### The number of the shapes -/

section Shapes

variable {K : ℕ}

/-- The first slabs if all lines except the roots live in one slab only. -/
def baseBirth {fresh : Fin L → ℕ} (b : (Fin r ⊕ Σ i : Fin L, Fin (fresh i)) → Fin L) :
    (Fin r ⊕ Σ i : Fin L, Fin (fresh i)) → Fin L := Sum.elim (fun a => b (.inl a)) fun p => p.1

/-- A line that lives in more than one slab is a top line of its first slab. -/
lemma isTop_birth {G : Diagram L r} (hG : G.IsRetained K) {l : G.Line} (hl : G.birth l ≠ baseBirth G.birth l) :
    G.IsTop (G.birth l) l := by
  rcases l with a | p
  · exact absurd rfl hl
  · exact ⟨le_rfl, lt_of_le_of_ne (hG.birth_le p) hl⟩

/-- At most `L K` lines live in more than one slab. -/
lemma card_long_le {G : Diagram L r} (hG : G.IsRetained K) :
    Nat.card {l : G.Line // G.birth l ≠ baseBirth G.birth l} ≤ L * K := by
  have hinj : Function.Injective fun l : {l : G.Line // G.birth l ≠ baseBirth G.birth l} =>
      (⟨G.birth l.1, l.1, isTop_birth hG l.2⟩ : Σ i, {l : G.Line // G.IsTop i l}) := by
    intro l l' h
    exact Subtype.ext (congrArg (fun y : Σ i, {l : G.Line // G.IsTop i l} => (y.2 : G.Line)) h)
  refine (Nat.card_le_card_of_injective _ hinj).trans ?_
  rw [Nat.card_sigma]
  exact (Finset.sum_le_card_nsmul _ _ K fun i _ => hG.top_le i).trans (by simp)

/-- The roots of all retained diagrams start in the same slab. -/
lemma birth_root_eq {G G' : Diagram L r} (hG : G.IsRetained K) (hG' : G'.IsRetained K)
    (a : Fin r) : G.birth (.inl a) = G'.birth (.inl a) :=
  Fin.ext ((hG.root_birth a).trans (hG'.root_birth a).symm)

/-- The shapes of the retained diagrams with the fresh lines `fresh`. -/
def shapes (r K : ℕ) (fresh : Fin L → ℕ) : Set (((Fin r ⊕ Σ i : Fin L, Fin (fresh i)) → Fin L) ×
    List ((Fin r ⊕ Σ i : Fin L, Fin (fresh i)) × (Fin r ⊕ Σ i : Fin L, Fin (fresh i)))) :=
  {s | ∃ c, (⟨fresh, s.1, c, s.2⟩ : Diagram L r).IsRetained K}

/-- The shapes inject into a finite type. -/
lemma exists_shape_code (K : ℕ) (fresh : Fin L → ℕ) :
    ∃ f : shapes r K fresh →
        (Fin (L * K) → Option ((Fin r ⊕ Σ i : Fin L, Fin (fresh i)) × Fin L)) ×
        (Fin K → Option ((Fin r ⊕ Σ i : Fin L, Fin (fresh i)) × (Fin r ⊕ Σ i : Fin L, Fin (fresh i)))),
      Function.Injective f := by
  rcases isEmpty_or_nonempty (shapes r K fresh) with h | ⟨⟨s₀, c₀, h₀⟩⟩
  · exact ⟨fun s => h.elim s, fun s => h.elim s⟩
  · refine ⟨fun s => (listCode _ (changes (baseBirth s₀.1) s.1.1), listCode _ s.1.2), ?_⟩
    have hlen : ∀ s : shapes r K fresh, (changes (baseBirth s₀.1) s.1.1).length ≤ L * K := by
      rintro ⟨s, c, hs⟩
      have hb : baseBirth s₀.1 = baseBirth s.1 := by
        funext l
        rcases l with a | p
        · exact birth_root_eq h₀ hs a
        · rfl
      rw [length_changes, hb]
      exact card_long_le hs
    have hlinks : ∀ s : shapes r K fresh, s.1.2.length ≤ K := fun ⟨_, _, hs⟩ => hs.links_le
    intro s s' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Subtype.ext (Prod.ext (changes_injective _ (eq_of_listCode_eq (hlen s) (hlen s') h1))
      (eq_of_listCode_eq (hlinks s) (hlinks s') h2))

/-- The number of the codes is at most a polynomial in the number of the fresh lines. -/
lemma card_codes_le (L r K S : ℕ) : (1 + (r + S) * L) ^ (L * K) * (1 + (r + S) * (r + S)) ^ K ≤
    ((1 + L) * (1 + r)) ^ (L * K) * ((1 + r) ^ 2) ^ K * (1 + S) ^ (L * K + 2 * K) := by
  have h1 : 1 + (r + S) * L ≤ (1 + L) * (1 + r) * (1 + S) := by
    nlinarith [Nat.zero_le (r * S), Nat.zero_le (L * r * S), Nat.zero_le L, Nat.zero_le r, Nat.zero_le S]
  have h0 : r + S + 1 ≤ (1 + r) * (1 + S) := by nlinarith [Nat.zero_le (r * S)]
  have h2 : 1 + (r + S) * (r + S) ≤ (1 + r) ^ 2 * (1 + S) ^ 2 := by
    rw [← mul_pow]
    nlinarith [Nat.pow_le_pow_left h0 2]
  calc (1 + (r + S) * L) ^ (L * K) * (1 + (r + S) * (r + S)) ^ K
      ≤ ((1 + L) * (1 + r) * (1 + S)) ^ (L * K) * ((1 + r) ^ 2 * (1 + S) ^ 2) ^ K :=
        Nat.mul_le_mul (Nat.pow_le_pow_left h1 _) (Nat.pow_le_pow_left h2 _)
    _ = _ := by rw [mul_pow, mul_pow _ _ K, ← pow_mul (1 + S) 2 K, pow_add]; ring

open Classical in
/-- The sum over the shapes is at most the number of the codes. -/
lemma tsum_shapes_le (r K : ℕ) (fresh : Fin L → ℕ) :
    ∑' s, (if s ∈ shapes r K fresh then (1 : ℝ≥0∞) else 0) ≤
      (((1 + (r + ∑ i, fresh i) * L) ^ (L * K) * (1 + (r + ∑ i, fresh i) * (r + ∑ i, fresh i)) ^ K : ℕ) : ℝ≥0∞) := by
  obtain ⟨f, hf⟩ := exists_shape_code (r := r) K fresh
  have h1 : ∑' s, (if s ∈ shapes r K fresh then (1 : ℝ≥0∞) else 0) = ∑' _ : shapes r K fresh, (1 : ℝ≥0∞) :=
    (tsum_subtype (shapes r K fresh) fun _ => (1 : ℝ≥0∞)).symm
  rw [h1]
  refine (ENNReal.tsum_comp_le_tsum_of_injective hf fun _ => (1 : ℝ≥0∞)).trans (le_of_eq ?_)
  rw [tsum_fintype, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ]
  congr 1
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_option, Fintype.card_sum, Fintype.card_sigma,
    Fintype.card_fin, add_comm _ 1]

end Shapes

end CountingAux

open CountingAux

/-- The numbers of lines of a retained diagram. The last two bounds are for `s = m - 1 - p`, the number of the mergers. -/
theorem Diagram.IsRetained.sizes {G : Diagram L r} {K : ℕ} (hG : G.IsRetained K) (hL : 1 ≤ L) (hr : 1 ≤ r) :
    (∀ i, G.fresh i ≤ G.lineCount i) ∧ (∀ i, G.lineCount i ≤ G.fresh i + K) ∧
      Fintype.card G.Line = r + ∑ i, G.fresh i ∧ Fintype.card G.Line ≤ G.size ∧
      G.links.length + 1 ≤ Fintype.card G.Line := by
  exact ⟨fresh_le_lineCount hG, lineCount_le hG, card_line G, card_line_le_size hG, length_links_lt hG hr⟩

open Classical in
/-- The number of the shapes is at most a polynomial. -/
theorem exists_shape_count (L r K : ℕ) : ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ fresh : Fin L → ℕ,
    ∑' (birth : (Fin r ⊕ Σ i : Fin L, Fin (fresh i)) → Fin L)
      (links : List ((Fin r ⊕ Σ i : Fin L, Fin (fresh i)) × (Fin r ⊕ Σ i : Fin L, Fin (fresh i)))),
      (if ∃ c, (⟨fresh, birth, c, links⟩ : Diagram L r).IsRetained K then (1 : ℝ≥0∞) else 0) ≤
        ENNReal.ofReal (C * (1 + ∑ i, (fresh i : ℝ)) ^ k) := by
  refine ⟨((((1 + L) * (1 + r)) ^ (L * K) * ((1 + r) ^ 2) ^ K : ℕ) : ℝ), L * K + 2 * K, Nat.cast_nonneg _,
    fun fresh => ?_⟩
  rw [← ENNReal.tsum_prod (f := fun birth links =>
    if ∃ c, (⟨fresh, birth, c, links⟩ : Diagram L r).IsRetained K then (1 : ℝ≥0∞) else 0)]
  refine (tsum_shapes_le r K fresh).trans ?_
  rw [← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ?_
  exact_mod_cast card_codes_le L r K (∑ i, fresh i)

end HardSphereFluctuations.Proofs.Kinetic
