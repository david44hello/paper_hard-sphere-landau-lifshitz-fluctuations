-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.RootedForest.Exploration

@[expose] public section

/-!
# The reached set of a graph

A graph with the reached set `I` is a graph on `I`, all of whose components contain a root, together with a graph outside
`I`. The signed sum over the graphs outside is one or zero.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.RootedForestAux

open scoped BigOperators
open Set SimpleGraph

variable {W : Type}

/-- The edges of `A` outside `I`. -/
def outer (A : SimpleGraph W) (I : Set W) : SimpleGraph W where
  Adj x y := A.Adj x y ∧ x ∉ I ∧ y ∉ I
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- A graph on `I` as a graph on all vertices. -/
def extend {I : Set W} (H : SimpleGraph I) : SimpleGraph W := H.map (Function.Embedding.subtype _)

theorem extend_adj {I : Set W} {H : SimpleGraph I} {u v : W} :
    (extend H).Adj u v ↔ ∃ (hu : u ∈ I) (hv : v ∈ I), H.Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
  rw [extend, SimpleGraph.map_adj]
  constructor
  · rintro ⟨x, y, h, rfl, rfl⟩
    exact ⟨x.2, y.2, h⟩
  · rintro ⟨hu, hv, h⟩
    exact ⟨_, _, h, rfl, rfl⟩

/-- A graph on `I` in which every component contains a root and has fewer than `M` vertices. -/
def IsInner (root : W → Prop) (M : ℕ) {I : Set W} (H : SimpleGraph I) : Prop :=
  ∀ w : I, (∃ r : I, root r ∧ H.Reachable r w) ∧ (comp H w).ncard < M

variable {root : W → Prop} {M : ℕ} {A : SimpleGraph W} {I : Set W}

theorem closed_of_reached {G : SimpleGraph W} (h : reached root G = I) : ∀ u v, G.Adj u v → u ∈ I → v ∈ I := by
  intro u v huv hu
  rw [← h] at hu ⊢
  exact reached_closed hu huv.reachable

theorem isInner_comap {G : SimpleGraph W} (hroot : {w | root w} ⊆ I) (hsmall : IsSmall root M G) (h : reached root G = I) :
    IsInner root M (G.comap (Subtype.val : I → W)) := by
  intro w
  obtain ⟨r, hr, hrw⟩ : w.1 ∈ reached root G := by rw [h]; exact w.2
  have hclosed := closed_of_reached h
  obtain ⟨_, hreach⟩ := reachable_comap (P := (· ∈ I)) (x := ⟨r, hroot hr⟩) hclosed hrw
  refine ⟨⟨⟨r, hroot hr⟩, hr, hreach⟩, ?_⟩
  rw [ncard_comp_comap (P := (· ∈ I)) hclosed w, ← comp_eq hrw]
  exact hsmall r hr

theorem between_of_comap {G : SimpleGraph W} (hG : G ≤ A) (h : reached root G = I) :
    extend (G.comap (Subtype.val : I → W)) ≤ G ∧ G ≤ extend (G.comap (Subtype.val : I → W)) ⊔ outer A I := by
  have hclosed := closed_of_reached h
  refine ⟨fun u v huv => ?_, fun u v huv => ?_⟩
  · obtain ⟨_, _, h'⟩ := extend_adj.1 huv
    exact h'
  · by_cases hu : u ∈ I
    · exact Or.inl (extend_adj.2 ⟨hu, hclosed u v huv hu, huv⟩)
    · exact Or.inr ⟨hG huv, hu, fun hv => hu (hclosed v u huv.symm hv)⟩

theorem closed_of_between {H : SimpleGraph I} {G : SimpleGraph W} (h : G ≤ extend H ⊔ outer A I) :
    ∀ u v, G.Adj u v → u ∈ I → v ∈ I := by
  intro u v huv hu
  rcases h huv with h' | h'
  · exact (extend_adj.1 h').2.1
  · exact absurd hu h'.2.1

theorem comap_of_between {H : SimpleGraph I} {G : SimpleGraph W} (h1 : extend H ≤ G) (h2 : G ≤ extend H ⊔ outer A I) :
    G.comap (Subtype.val : I → W) = H := by
  ext u v
  rw [SimpleGraph.comap_adj]
  constructor
  · intro huv
    rcases h2 huv with h' | h'
    · obtain ⟨_, _, h⟩ := extend_adj.1 h'
      exact h
    · exact absurd u.2 h'.2.1
  · exact fun huv => h1 (extend_adj.2 ⟨u.2, v.2, huv⟩)

theorem reached_of_between {G : SimpleGraph W} (hroot : {w | root w} ⊆ I) (hclosed : ∀ u v, G.Adj u v → u ∈ I → v ∈ I)
    (hinner : IsInner root M (G.comap (Subtype.val : I → W))) : reached root G = I ∧ IsSmall root M G := by
  refine ⟨Set.Subset.antisymm ?_ ?_, ?_⟩
  · rintro y ⟨r, hr, hry⟩
    exact (reachable_comap (P := (· ∈ I)) (x := ⟨r, hroot hr⟩) hclosed hry).1
  · intro y hy
    obtain ⟨⟨r, hr, hry⟩, -⟩ := hinner ⟨y, hy⟩
    exact ⟨r, hr, reachable_of_comap hry⟩
  · intro r hr
    have h := (hinner ⟨r, hroot hr⟩).2
    rwa [ncard_comp_comap (P := (· ∈ I)) hclosed] at h

/-- The graphs with the reached set `I` and the restriction `H` to `I` form an interval. -/
theorem fibre_iff (hroot : {w | root w} ⊆ I) {H : SimpleGraph I} {G : SimpleGraph W} :
    ((G ≤ A ∧ IsSmall root M G ∧ reached root G = I) ∧ G.comap (Subtype.val : I → W) = H) ↔
      (extend H ≤ A ∧ IsInner root M H) ∧ extend H ≤ G ∧ G ≤ extend H ⊔ outer A I := by
  constructor
  · rintro ⟨⟨hG, hsmall, hI⟩, rfl⟩
    obtain ⟨h1, h2⟩ := between_of_comap hG hI
    exact ⟨⟨h1.trans hG, isInner_comap hroot hsmall hI⟩, h1, h2⟩
  · rintro ⟨⟨hA, hinner⟩, h1, h2⟩
    have hcomap := comap_of_between h1 h2
    obtain ⟨hI, hsmall⟩ := reached_of_between (M := M) hroot (closed_of_between h2) (hcomap ▸ hinner)
    refine ⟨⟨h2.trans (sup_le hA fun u v huv => huv.1), hsmall, hI⟩, hcomap⟩

theorem extend_eq_sup_iff (H : SimpleGraph I) : extend H = extend H ⊔ outer A I ↔ outer A I = ⊥ := by
  constructor
  · intro h
    rw [eq_bot_iff]
    intro u v huv
    have h' : (extend H).Adj u v := by rw [h]; exact Or.inr huv
    exact absurd (extend_adj.1 h').1 huv.2.1
  · intro h
    rw [h, sup_bot_eq]

open Classical in
/-- The signed sum over the graphs with the reached set `I`. -/
theorem sum_reached [Finite W] (A : SimpleGraph W) (hroot : {w | root w} ⊆ I) :
    ∑ G ∈ graphs (fun G => G ≤ A ∧ IsSmall root M G ∧ reached root G = I), sign G =
      (∑ H ∈ graphs (fun H : SimpleGraph I => extend H ≤ A ∧ IsInner root M H), sign H) * if outer A I = ⊥ then 1 else 0 := by
  have hmaps : ∀ G ∈ graphs (fun G => G ≤ A ∧ IsSmall root M G ∧ reached root G = I),
      G.comap (Subtype.val : I → W) ∈ graphs (fun H : SimpleGraph I => extend H ≤ A ∧ IsInner root M H) :=
    fun G hG => mem_graphs.2 ((fibre_iff hroot).1 ⟨mem_graphs.1 hG, rfl⟩).1
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_mul]
  refine Finset.sum_congr rfl fun H hH => ?_
  have hfibre : (graphs (fun G => G ≤ A ∧ IsSmall root M G ∧ reached root G = I)).filter
      (fun G => G.comap (Subtype.val : I → W) = H) = graphs (fun G => extend H ≤ G ∧ G ≤ extend H ⊔ outer A I) := by
    ext G
    rw [Finset.mem_filter, mem_graphs, mem_graphs, fibre_iff hroot]
    exact and_iff_right (mem_graphs.1 hH)
  rw [hfibre, sum_interval le_sup_left]
  simp only [extend_eq_sup_iff]
  split_ifs
  · rw [mul_one, extend, sign_map]
  · rw [mul_zero]

/-! ### Stopped forests on the reached set -/

theorem isStoppedForest_comap [Finite W] {F : SimpleGraph W} (h : IsStopped root M A F) (hI : reached root F = I) :
    IsStoppedForest M (fun w : I => root w) (F.comap (Subtype.val : I → W)) := by
  have hroot : {w | root w} ⊆ I := fun r hr => hI ▸ root_mem_reached hr F
  have hclosed := closed_of_reached hI
  have hrooted : ∀ w : I, ∃ r : I, root r ∧ (F.comap (Subtype.val : I → W)).Reachable r w := by
    intro w
    obtain ⟨r, hr, hrw⟩ : w.1 ∈ reached root F := by rw [hI]; exact w.2
    obtain ⟨_, hreach⟩ := reachable_comap (P := (· ∈ I)) (x := ⟨r, hroot hr⟩) hclosed hrw
    exact ⟨⟨r, hroot hr⟩, hr, hreach⟩
  refine ⟨h.acyclic.induce I, ?_, ?_⟩
  · refine ConnectedComponent.ind fun w => ?_
    obtain ⟨r, hr, hrw⟩ := hrooted w
    exact ⟨r, hr, ConnectedComponent.sound hrw⟩
  · obtain ⟨r₀, hr₀, h1, h2, h3⟩ := h.one_large
    refine ⟨connectedComponentMk _ ⟨r₀, hroot hr₀⟩, ?_, ?_, ?_⟩
    · rwa [supp_mk, ncard_comp_comap (P := (· ∈ I)) hclosed]
    · rwa [supp_mk, ncard_comp_comap (P := (· ∈ I)) hclosed]
    · refine ConnectedComponent.ind fun w hw => ?_
      obtain ⟨r, hr, hrw⟩ := hrooted w
      rw [← ConnectedComponent.sound hrw, supp_mk, ncard_comp_comap (P := (· ∈ I)) hclosed]
      refine h3 r hr fun hcon => hw ?_
      obtain ⟨_, hreach⟩ := reachable_comap (P := (· ∈ I)) (x := ⟨r₀, hroot hr₀⟩) hclosed hcon
      exact ConnectedComponent.sound (hrw.symm.trans hreach.symm)

theorem outer_eq_bot {F : SimpleGraph W} (h : IsStopped root M A F) (hI : reached root F = I) : outer A I = ⊥ := by
  rw [eq_bot_iff]
  rintro u v ⟨huv, hu, hv⟩
  rcases h.outside u v huv with h' | h'
  · exact absurd (hI ▸ h') hu
  · exact absurd (hI ▸ h') hv

theorem extend_comap {F : SimpleGraph W} (h : IsStopped root M A F) (hI : reached root F = I) :
    extend (F.comap (Subtype.val : I → W)) = F := by
  ext u v
  rw [extend_adj]
  constructor
  · rintro ⟨_, _, h'⟩
    exact h'
  · exact fun huv => ⟨hI ▸ h.touch u v huv, hI ▸ h.touch v u huv.symm, huv⟩

/-- The stopped forests with the reached set `I` are stopped forests on `I`. -/
theorem card_stopped_fibre_le [Finite W] (A : SimpleGraph W) (I : Set W) :
    (graphs (fun F => (⊥ ≤ F ∧ F ≤ A ∧ IsStopped root M A F) ∧ reached root F = I)).card ≤
      (graphs (fun F : SimpleGraph I => IsStoppedForest M (fun w : I => root w) F ∧ extend F ≤ A)).card := by
  refine Finset.card_le_card_of_injOn (fun F => F.comap (Subtype.val : I → W)) ?_ ?_
  · intro F hF
    obtain ⟨⟨-, hA, h⟩, hI⟩ := mem_graphs.1 (Finset.mem_coe.1 hF)
    refine Finset.mem_coe.2 (mem_graphs.2 ⟨isStoppedForest_comap h hI, ?_⟩)
    rwa [extend_comap h hI]
  · intro F hF F' hF' heq
    obtain ⟨⟨-, -, h⟩, hI⟩ := mem_graphs.1 (Finset.mem_coe.1 hF)
    obtain ⟨⟨-, -, h'⟩, hI'⟩ := mem_graphs.1 (Finset.mem_coe.1 hF')
    rw [← extend_comap h hI, ← extend_comap h' hI']
    exact congrArg extend heq

end HardSphereFluctuations.Proofs.Kinetic.RootedForestAux
