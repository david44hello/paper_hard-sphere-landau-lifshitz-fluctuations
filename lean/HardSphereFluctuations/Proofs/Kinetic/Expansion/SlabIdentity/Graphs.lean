-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.RootedForest

@[expose] public section

/-!
# Graph sums under a bijection of the vertices

The rooted block sum and the number of stopped forests only depend on the incompatibility and on the roots, up to a
bijection of the vertices. A few rules for finite sums are at the start.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.SlabIdentityAux

open scoped BigOperators ENNReal NNReal Topology
open Set Function

/-! ### Finite sums -/

theorem finite_setoid (V : Type) [Finite V] : Finite (Setoid V) :=
  Finite.of_injective (fun r : Setoid V => fun a b => r a b) fun _ _ h => Setoid.ext fun a b => iff_of_eq (congrFun₂ h a b)

theorem finsum_sigma_type {α : Type} {β : α → Type} [Finite α] [∀ a, Finite (β a)] {M : Type} [AddCommMonoid M]
    (F : (Σ a, β a) → M) : ∑ᶠ p, F p = ∑ᶠ a, ∑ᶠ b, F ⟨a, b⟩ := by
  let _ := Fintype.ofFinite α
  let _ := fun a => Fintype.ofFinite (β a)
  simp only [finsum_eq_sum_of_fintype, Fintype.sum_sigma]

theorem finsum_comm_type {α β : Type} [Finite α] [Finite β] {M : Type} [AddCommMonoid M] (F : α → β → M) :
    ∑ᶠ a, ∑ᶠ b, F a b = ∑ᶠ b, ∑ᶠ a, F a b := by
  let _ := Fintype.ofFinite α
  let _ := Fintype.ofFinite β
  simp only [finsum_eq_sum_of_fintype]
  exact Finset.sum_comm

/-- A sum over the range of an injective map. -/
theorem finsum_injective {α β : Type} {M : Type} [AddCommMonoid M] {g : α → β} (hg : Injective g) {F : β → M}
    (h0 : ∀ b, b ∉ range g → F b = 0) : ∑ᶠ b, F b = ∑ᶠ a, F (g a) := by
  classical
  rw [← finsum_mem_range hg]
  refine finsum_congr fun b => ?_
  by_cases hb : b ∈ range g
  · rw [finsum_eq_if, ite_eq_left hb]
  · rw [finsum_eq_if, ite_eq_right hb, h0 b hb]

theorem cast_finsum {α : Type} [Finite α] (F : α → ℤ) : ((∑ᶠ a, F a : ℤ) : ℝ) = ∑ᶠ a, (F a : ℝ) := by
  let _ := Fintype.ofFinite α
  simp only [finsum_eq_sum_of_fintype, Int.cast_sum]

theorem mul_finsum_type {α : Type} [Finite α] (c : ℝ) (F : α → ℝ) : c * ∑ᶠ a, F a = ∑ᶠ a, c * F a := by
  let _ := Fintype.ofFinite α
  simp only [finsum_eq_sum_of_fintype, Finset.mul_sum]

theorem abs_finsum_le {α : Type} [Finite α] {F G : α → ℝ} (h : ∀ a, |F a| ≤ G a) : |∑ᶠ a, F a| ≤ ∑ᶠ a, G a := by
  let _ := Fintype.ofFinite α
  simp only [finsum_eq_sum_of_fintype]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => h a)

theorem finsum_sub_type {α : Type} [Finite α] (F G : α → ℝ) : ∑ᶠ a, F a - ∑ᶠ a, G a = ∑ᶠ a, (F a - G a) := by
  let _ := Fintype.ofFinite α
  simp only [finsum_eq_sum_of_fintype, Finset.sum_sub_distrib]

/-- A product of values with conditions. -/
theorem finprod_ite_zero {α : Type} [Finite α] (P : α → Prop) [DecidablePred P] [Decidable (∀ a, P a)] (u : α → ℤ) :
    ∏ᶠ a, (if P a then u a else 0) = if ∀ a, P a then ∏ᶠ a, u a else 0 := by
  split_ifs with h
  · exact finprod_congr fun a => ite_eq_left (h a)
  · obtain ⟨a, ha⟩ := not_forall.1 h
    exact finprod_eq_zero _ a (ite_eq_right ha) (toFinite _)

/-! ### Setoids and graphs under a bijection -/

variable {W W' : Type}

theorem comap_bijective (e : W ≃ W') : Bijective (Setoid.comap e : Setoid W' → Setoid W) := by
  refine ⟨fun r r' h => Setoid.ext fun a b => ?_, fun r => ⟨r.comap e.symm, Setoid.ext fun a b => ?_⟩⟩
  · obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨b, rfl⟩ := e.surjective b
    exact iff_of_eq (congrArg (fun s : Setoid W => s a b) h)
  · simp only [Setoid.comap_rel, Equiv.symm_apply_apply]

/-- The classes under a bijection. -/
def classesEquiv (e : W ≃ W') (r : Setoid W') : Quotient (r.comap e) ≃ Quotient r := Quotient.congr e fun _ _ => Iff.rfl

theorem classesEquiv_mk (e : W ≃ W') (r : Setoid W') (w : W) :
    classesEquiv e r (Quotient.mk _ w) = Quotient.mk r (e w) := rfl

/-- The elements of a class under a bijection. -/
def memberEquiv (e : W ≃ W') (r : Setoid W') (b : Quotient (r.comap e)) :
    ClassOf (r.comap e) b ≃ ClassOf r (classesEquiv e r b) :=
  e.subtypeEquiv fun w => by rw [← classesEquiv_mk, EmbeddingLike.apply_eq_iff_eq]

theorem memberEquiv_val (e : W ≃ W') (r : Setoid W') (b : Quotient (r.comap e)) (w : ClassOf (r.comap e) b) :
    (memberEquiv e r b w).1 = e w.1 := rfl

section Finite

variable [Finite W] [Finite W']

theorem ursell_congr (e : W ≃ W') {a : W → W → Prop} {a' : W' → W' → Prop} (h : ∀ x y, a x y ↔ a' (e x) (e y)) :
    ursell a = ursell a' := by
  classical
  unfold ursell
  rw [← finsum_comp_equiv e.simpleGraph]
  refine finsum_congr fun G => ?_
  let i : G ≃g e.simpleGraph G := SimpleGraph.Iso.comap e.symm G |>.symm
  have hadj : ∀ x y, (e.simpleGraph G).Adj (e x) (e y) ↔ G.Adj x y := fun x y => by
    simp [Equiv.simpleGraph]
  have h1 : (G.Connected ∧ ∀ x y, G.Adj x y → a x y) ↔
      ((e.simpleGraph G).Connected ∧ ∀ x y, (e.simpleGraph G).Adj x y → a' x y) := by
    refine and_congr i.connected_iff ?_
    rw [← e.forall_congr_right]
    refine forall_congr' fun x => ?_
    rw [← e.forall_congr_right]
    exact forall_congr' fun y => by rw [hadj, h]
  rw [Nat.card_congr i.mapEdgeSet]
  simp only [h1]

/-- The rooted block sum of [O, (4.5)] on all vertices. -/
noncomputable def rootedBlocks (a : W → W → Prop) (root : W → Prop) (M : ℕ) : ℤ :=
  open Classical in
  ∑ᶠ 𝓑 : Setoid W, if ∀ b, (∃ w : ClassOf 𝓑 b, root w.1) ∧ Nat.card (ClassOf 𝓑 b) < M then
    ∏ᶠ b, ursell (fun x y : ClassOf 𝓑 b => a x.1 y.1) else 0

/-- The number of the stopped forests on all vertices. -/
noncomputable def stoppedCount (a : W → W → Prop) (root : W → Prop) (M : ℕ) : ℤ :=
  Nat.card {F : SimpleGraph W // IsStoppedForest M root F ∧ ∀ x y, F.Adj x y → a x y}

theorem rootedBlocks_congr (e : W ≃ W') {a : W → W → Prop} {a' : W' → W' → Prop} {root : W → Prop} {root' : W' → Prop}
    (M : ℕ) (h : ∀ x y, a x y ↔ a' (e x) (e y)) (hr : ∀ x, root x ↔ root' (e x)) :
    rootedBlocks a root M = rootedBlocks a' root' M := by
  classical
  unfold rootedBlocks
  rw [← finsum_comp (Setoid.comap e) (comap_bijective e)]
  refine finsum_congr fun r => ?_
  have h1 : (∀ b, (∃ w : ClassOf (r.comap e) b, root w.1) ∧ Nat.card (ClassOf (r.comap e) b) < M) ↔
      ∀ b, (∃ w : ClassOf r b, root' w.1) ∧ Nat.card (ClassOf r b) < M := by
    rw [← (classesEquiv e r).forall_congr_right]
    refine forall_congr' fun b => ?_
    rw [Nat.card_congr (memberEquiv e r b), ← (memberEquiv e r b).exists_congr_right]
    simp only [memberEquiv_val, hr]
  have h2 : ∏ᶠ b, ursell (fun x y : ClassOf (r.comap e) b => a x.1 y.1) =
      ∏ᶠ b, ursell (fun x y : ClassOf r b => a' x.1 y.1) := by
    rw [← finprod_comp_equiv (classesEquiv e r)]
    exact finprod_congr fun b => ursell_congr (memberEquiv e r b) fun x y => h x.1 y.1
  simp only [h1, h2]

omit [Finite W] [Finite W'] in
theorem isStoppedForest_iso {M : ℕ} {root : W → Prop} {root' : W' → Prop} {F : SimpleGraph W} {F' : SimpleGraph W'}
    (i : F ≃g F') (hr : ∀ x, root x ↔ root' (i x)) (hF : IsStoppedForest M root F) : IsStoppedForest M root' F' := by
  have hcard : ∀ c, (i.connectedComponentEquiv c).supp.ncard = c.supp.ncard := fun c => by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact (Nat.card_congr (SimpleGraph.ConnectedComponent.isoEquivSupp i c)).symm
  refine ⟨i.isAcyclic_iff.1 hF.acyclic, fun c => ?_, ?_⟩
  · obtain ⟨c, rfl⟩ := i.connectedComponentEquiv.surjective c
    obtain ⟨w, hw, rfl⟩ := hF.rooted c
    exact ⟨i w, (hr w).1 hw, rfl⟩
  · obtain ⟨c₀, h1, h2, h3⟩ := hF.one_large
    refine ⟨i.connectedComponentEquiv c₀, by rwa [hcard], by rwa [hcard], fun c hc => ?_⟩
    obtain ⟨c, rfl⟩ := i.connectedComponentEquiv.surjective c
    rw [hcard]
    exact h3 c fun h => hc (h ▸ rfl)

omit [Finite W] [Finite W'] in
theorem stoppedCount_congr (e : W ≃ W') {a : W → W → Prop} {a' : W' → W' → Prop} {root : W → Prop} {root' : W' → Prop}
    (M : ℕ) (h : ∀ x y, a x y ↔ a' (e x) (e y)) (hr : ∀ x, root x ↔ root' (e x)) :
    stoppedCount a root M = stoppedCount a' root' M := by
  unfold stoppedCount
  refine congrArg Nat.cast (Nat.card_congr (e.simpleGraph.subtypeEquiv fun F => ?_))
  let i : F ≃g e.simpleGraph F := SimpleGraph.Iso.comap e.symm F |>.symm
  have hadj : ∀ x y, (e.simpleGraph F).Adj (e x) (e y) ↔ F.Adj x y := fun x y => by
    simp [Equiv.simpleGraph]
  refine and_congr ⟨isStoppedForest_iso i hr, isStoppedForest_iso i.symm fun x => ?_⟩ ?_
  · obtain ⟨x, rfl⟩ := i.surjective x
    rw [RelIso.symm_apply_apply]
    exact (hr x).symm
  · rw [← e.forall_congr_right]
    refine forall_congr' fun x => ?_
    rw [← e.forall_congr_right]
    exact forall_congr' fun y => by rw [hadj, h]

end Finite

end HardSphereFluctuations.Proofs.Kinetic.SlabIdentityAux
