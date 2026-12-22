-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.InitialLinks.Integral

@[expose] public section

/-!
# Diagrams with the links of a forest

A diagram without links and a forest on its lines give a diagram with links. The map is injective, and the conditions
of a diagram with initial blocks become the conditions of a diagram with links.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.InitialLinksAux

open scoped BigOperators ENNReal
open MeasureTheory Set

variable {L r : ℕ}

/-- The diagram `G` with the edges of `F` as links. -/
noncomputable def withForest (G : Diagram L r) (F : SimpleGraph G.Line) : Diagram L r :=
  ⟨G.fresh, G.birth, G.contacts, edgeList F⟩

theorem withForest_injective : Function.Injective
    fun p : Σ G : {G : Diagram L r // G.links = []}, SimpleGraph G.1.Line => withForest p.1.1 p.2 := by
  rintro ⟨⟨⟨fresh, birth, contacts, links⟩, h⟩, F⟩ ⟨⟨⟨fresh', birth', contacts', links'⟩, h'⟩, F'⟩ heq
  simp only [withForest, Diagram.mk.injEq] at heq
  obtain ⟨rfl, hb, hc, hl⟩ := heq
  obtain rfl := eq_of_heq hb
  obtain rfl := eq_of_heq hc
  obtain rfl : links = [] := h
  obtain rfl : links' = [] := h'
  obtain rfl : F = F' := edgeList_injective (eq_of_heq hl)
  rfl

open Classical in
/-- The sum over blocks and forests is part of the sum over all diagrams with links. -/
theorem tsum_blocks_le (W : Diagram L r → ℝ≥0∞) (B : ∀ G : Diagram L r, Setoid G.Line → ℝ≥0∞)
    (h : ∀ G P, B G P ≤ if G.links = [] then
      ∑' F : SimpleGraph G.Line, (if F.IsAcyclic ∧ F.reachableSetoid = P then W (withForest G F) else 0) else 0) :
    ∑' G, ∑' P, B G P ≤ ∑' G, W G := by
  have h1 : ∀ G : Diagram L r, ∑' P, B G P ≤
      ({G | G.links = []} : Set (Diagram L r)).indicator (fun G => ∑' F, W (withForest G F)) G := by
    intro G
    refine (ENNReal.tsum_le_tsum (h G)).trans ?_
    by_cases hG : G.links = []
    · rw [indicator_of_mem (show G ∈ {G : Diagram L r | G.links = []} from hG)]
      simp only [ite_eq_left hG]
      rw [ENNReal.tsum_comm]
      refine ENNReal.tsum_le_tsum fun F => ?_
      refine (ENNReal.tsum_le_tsum fun P => ?_).trans (tsum_ite_eq F.reachableSetoid fun _ => W (withForest G F)).le
      by_cases hP : P = F.reachableSetoid
      · rw [ite_eq_left hP]; split_ifs <;> simp
      · rw [ite_eq_right fun h => hP h.2.symm]; exact zero_le
    · simp [hG]
  refine (ENNReal.tsum_le_tsum h1).trans ?_
  rw [← tsum_subtype {G : Diagram L r | G.links = []} fun G => ∑' F, W (withForest G F)]
  refine le_trans (le_of_eq ?_) (ENNReal.tsum_comp_le_tsum_of_injective withForest_injective W)
  exact (ENNReal.tsum_sigma' (fun p : Σ G : {G : Diagram L r // G.links = []}, SimpleGraph G.1.Line =>
    W (withForest p.1.1 p.2))).symm

/-! ### The conditions -/

section Conditions

variable {G : Diagram L r} {F : SimpleGraph G.Line}

theorem withForest_isLinked (G : Diagram L r) (F : SimpleGraph G.Line) :
    (withForest G F).IsLinked = IsTied F.reachableSetoid :=
  funext fun l => propext (isTied_iff_exists_mem l).symm

theorem isPresent_withForest (i : Fin L) (l : G.Line) : (withForest G F).IsPresent i l ↔ G.IsPresent i l := by
  cases l <;> rfl

theorem isTop_withForest (i : Fin L) (l : G.Line) : (withForest G F).IsTop i l ↔ G.IsTop i l := by
  cases l <;> rfl

theorem present_withForest (i : Fin L) : (withForest G F).present i = G.present i :=
  Set.ext fun l => isPresent_withForest (G := G) i l

theorem lineCount_withForest (i : Fin L) : (withForest G F).lineCount i = G.lineCount i :=
  Nat.card_congr (Equiv.subtypeEquivRight fun l => isPresent_withForest (G := G) i l)

theorem topCount_withForest (i : Fin L) :
    Nat.card {l // (withForest G F).IsTop i l} = Nat.card {l // G.IsTop i l} :=
  Nat.card_congr (Equiv.subtypeEquivRight fun l => isTop_withForest (G := G) i l)

theorem excess_withForest (i : Fin L) : (withForest G F).excess i = G.excess i := by
  have h : ∀ (s : Set G.Line) (n : ℕ), s = G.present i → n = G.lineCount i →
      (G.contacts i).length + (G.componentOf i '' s).ncard - n = G.excess i := by
    rintro _ _ rfl rfl; rfl
  exact h _ _ (present_withForest i) (lineCount_withForest i)

theorem complexity_withForest (tied : G.Line → Prop) : (withForest G F).complexity tied = G.complexity tied :=
  congrArg (Nat.card {l // tied l} + ·)
    (Finset.sum_congr rfl fun i _ => congrArg₂ (· + ·) (topCount_withForest i) (excess_withForest i))

theorem contacts_present_withForest {ε : ℝ} {Γ : ℕ} {tied : G.Line → Prop} (h : G.IsLayered ε Γ tied) (i : Fin L) :
    ∀ c ∈ (withForest G F).contacts i,
      (withForest G F).IsPresent i c.1 ∧ (withForest G F).IsPresent i c.2.1 ∧ c.1 ≠ c.2.1 := fun c hc =>
  have h' := h.contacts_present i c hc
  ⟨(isPresent_withForest i _).2 h'.1, (isPresent_withForest i _).2 h'.2.1, h'.2.2⟩

theorem rooted_withForest {ε : ℝ} {Γ : ℕ} {tied : G.Line → Prop} (h : G.IsLayered ε Γ tied) (i : Fin L) :
    ∀ l, (withForest G F).IsPresent i l →
      ∃ l', (withForest G F).IsTop i l' ∧ Relation.EqvGen ((withForest G F).Touches i) l l' := fun l hl =>
  have ⟨l', h1, h2⟩ := h.rooted i l ((isPresent_withForest (G := G) i l).1 hl)
  ⟨l', (isTop_withForest i l').2 h1, h2⟩

theorem isLayered_congr {ε : ℝ} {Γ : ℕ} {tied : G.Line → Prop} (h : G.IsLayered ε Γ tied) :
    (withForest G F).IsLayered ε Γ tied where
  root_birth := h.root_birth
  birth_le := h.birth_le
  contacts_present := contacts_present_withForest h
  rooted := rooted_withForest h
  top_le i := (congrArg (· + r) (topCount_withForest i)).trans_le (h.top_le i)
  cluster_le := h.cluster_le
  cluster_excess_le := h.cluster_excess_le
  component_lt := h.component_lt
  forest i := by
    have key : ∀ s : Set G.Line, s = G.present i → ((G.contacts i).filter fun c => c.2.2 = false).length +
        (G.componentOf i '' s).ncard = (G.clusterOf i '' s).ncard := by
      rintro _ rfl; exact h.forest i
    exact key _ (present_withForest i)
  continued i p hp := by
    rcases h.continued i p ((isTop_withForest i _).1 hp) with ⟨l', h1, h2, h3⟩ | ⟨l', h1, h2, h3⟩
    · exact .inl ⟨l', h1, (isTop_withForest i l').2 h2, h3⟩
    · exact .inr ⟨l', h1, (isPresent_withForest i l').2 h2, h3⟩

theorem slab_le_complexity (G : Diagram L r) (tied : G.Line → Prop) (i : Fin L) :
    Nat.card {l // G.IsTop i l} + G.excess i ≤ G.complexity tied :=
  (Finset.single_le_sum (f := fun i => Nat.card {l // G.IsTop i l} + G.excess i) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)).trans (Nat.le_add_left _ _)

theorem hasForestLinks_withForest {ε : ℝ} {Γ : ℕ} (hB : G.IsBlockDiagram ε Γ F.reachableSetoid) (hF : F.IsAcyclic) :
    (withForest G F).HasForestLinks where
  links_birth e he := ⟨hB.tied_birth _ ((isTied_iff_exists_mem _).2 ⟨e, he, .inl rfl⟩),
    hB.tied_birth _ ((isTied_iff_exists_mem _).2 ⟨e, he, .inr rfl⟩)⟩
  links_forest _ _ _ h := edgeList_forest hF h

theorem isLayered_withForest {ε : ℝ} {Γ : ℕ} (hB : G.IsBlockDiagram ε Γ F.reachableSetoid) :
    (withForest G F).IsLayered ε Γ (withForest G F).IsLinked := by
  rw [withForest_isLinked]
  exact isLayered_congr hB.layered

theorem connected_withForest {ε : ℝ} {Γ : ℕ} (hB : G.IsBlockDiagram ε Γ F.reachableSetoid) (l l' : G.Line) :
    Relation.EqvGen (fun a b => (a, b) ∈ edgeList F ∨ ∃ i, G.Touches i a b) l l' := by
  induction hB.connected l l' with
  | rel a b hab =>
    rcases hab with hab | hab
    · exact ((eqvGen_edgeList_iff a b).2 hab).mono fun _ _ => .inl
    · exact .rel _ _ (.inr hab)
  | refl => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans _ _ _ ih2

theorem isRetained_withForest {ε : ℝ} {Γ K : ℕ} (hB : G.IsBlockDiagram ε Γ F.reachableSetoid) (hF : F.IsAcyclic)
    (hK : G.complexity (IsTied F.reachableSetoid) ≤ K) : (withForest G F).IsRetained K where
  root_birth := hB.layered.root_birth
  birth_le := hB.layered.birth_le
  contacts_present := contacts_present_withForest hB.layered
  rooted := rooted_withForest hB.layered
  top_le i := (topCount_withForest i).trans_le ((Nat.le_add_right _ _).trans ((slab_le_complexity G _ i).trans hK))
  contacts_le i := by
    have h := (Nat.le_add_left _ _).trans ((slab_le_complexity G _ i).trans hK)
    unfold Diagram.excess at h
    have h' : (G.contacts i).length ≤ G.lineCount i + K := by lia
    exact h'.trans_eq (congrArg (· + K) (lineCount_withForest i).symm)
  links_birth := (hasForestLinks_withForest hB hF).links_birth
  links_le := (edgeList_length_le hF).trans ((Nat.le_add_right _ _).trans hK)
  links_forest := (hasForestLinks_withForest hB hF).links_forest
  connected l l' := connected_withForest (G := G) hB l l'

end Conditions

/-! ### The integrals -/

theorem linkWeight_eq (G : Diagram L r) {ε : ℝ} (hε : 0 ≤ ε) (R : ℝ) (D : ℕ) (z : G.Line → Phase) :
    G.linkWeight ε R D z =
      (G.links.map fun e => ENNReal.ofReal (linkKernel (R * ε) (ε ^ D) (z e.1) (z e.2))).prod := by
  unfold Diagram.linkWeight linkKernel
  congr 1
  refine List.map_congr_left fun e _ => ?_
  rw [ENNReal.ofReal_add (by split_ifs <;> norm_num) (pow_nonneg hε D)]
  split_ifs <;> simp

theorem forestIntegral_eq_integral (G : Diagram L r) (F : SimpleGraph G.Line) {ε : ℝ} (hε : 0 ≤ ε) (τ R : ℝ) (D : ℕ)
    (b : Fin L → Phase → ℝ≥0∞) (H : (G.Line → Phase) → ℝ≥0∞) :
    forestIntegral G ε τ (linkKernel (R * ε) (ε ^ D)) F b H = (withForest G F).integral ε τ R D b H := by
  have h : ∀ z, forestWeight (linkKernel (R * ε) (ε ^ D)) F z = (withForest G F).linkWeight ε R D z := fun z =>
    (forestWeight_eq_list (linkKernel_symm _ _) F z).trans (linkWeight_eq (withForest G F) hε R D z).symm
  unfold forestIntegral
  simp only [h]
  rfl

theorem forestIntegral_le_coarse (G : Diagram L r) (F : SimpleGraph G.Line) (ε τ : ℝ) (b : Fin L → Phase → ℝ≥0∞)
    {H : (G.Line → Phase) → ℝ≥0∞} (hH : ∀ z, H z ≤ 1) :
    forestIntegral G ε τ (linkKernel ε (ε ^ (1 / 81 : ℝ))) F b H ≤ (withForest G F).coarseIntegral ε τ b := by
  have h : ∀ z, (∏ l, b (G.birth l) (z l)) * forestWeight (linkKernel ε (ε ^ (1 / 81 : ℝ))) F z * H z ≤
      (∏ l, b (G.birth l) (z l)) *
        ((edgeList F).map fun e => ENNReal.ofReal (linkKernel ε (ε ^ (1 / 81 : ℝ)) (z e.1) (z e.2))).prod := fun z => by
    rw [forestWeight_eq_list (linkKernel_symm _ _)]
    exact mul_le_of_le_one_right' (hH z)
  exact mul_le_mul_right (lintegral_mono h) _

open Classical in
/-- The bound of one summand of `blockSum`. -/
theorem summand_le (G : Diagram L r) (ε τ ρ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) {f₀ : Vec3 → Vec3 → ℝ}
    (hf : ∀ x v, 0 ≤ f₀ x v) {g : ℕ → Phase → ℝ} (hg : ∀ᵐ z : Phase, |g 0 z| ≤ f₀ z.1 z.2)
    {c : ∀ h : ℕ, (Fin h → Phase) → ℝ} {P : Setoid G.Line} (hP : ∀ l, IsTied P l → (G.birth l : ℕ) = 0) {A : ℕ → ℝ}
    {a : ℝ≥0∞} (ha : a ≠ ∞) (hc : ∀ h, 2 ≤ h → h ≤ Nat.card {l // IsTied P l} → ENNReal.ofReal (A h) ≤ a ^ h ∧
      ∀ y, |c h y| ≤ A h * (∏ j, f₀ (y j).1 (y j).2) * treeSum (linkKernel ρ δ) y) (H : (G.Line → Phase) → ℝ≥0∞)
    {W : Diagram L r → ℝ≥0∞} (N : ℝ≥0∞) (hW : ∀ F : SimpleGraph G.Line, F.IsAcyclic → F.reachableSetoid = P →
      a ^ Nat.card {l // IsTied P l} * (N * forestIntegral G ε τ (linkKernel ρ δ) F (births f₀ g) H) ≤
        W (withForest G F)) :
    N * G.blockIntegral ε τ g c P H ≤
      ∑' F : SimpleGraph G.Line, if F.IsAcyclic ∧ F.reachableSetoid = P then W (withForest G F) else 0 := by
  refine (mul_le_mul_right (blockIntegral_le G ε τ ρ hδ hf hg hP ha hc H) N).trans ?_
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun F => ?_
  split_ifs with h
  · rw [mul_left_comm]; exact hW F h.1 h.2
  · simp

end HardSphereFluctuations.Proofs.Kinetic.InitialLinksAux
