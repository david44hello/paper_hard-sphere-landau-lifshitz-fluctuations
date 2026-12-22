-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.FactorialStep.Caps

@[expose] public section

/-!
# The kernels under a renaming of the fresh labels

For a typical start the kernel (4.9) with records and the stopped kernel do not depend on the names of the fresh labels.
The incompatibility of two clusters needs a typical start, see `IsPaired`.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.FactorialStepAux

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

/-! ### Partitions -/

section Partitions

variable {V V' : Type}

/-- The classes of a renamed partition. -/
def qmap (e : V' ≃ V) (𝒞 : Setoid V) : Quotient (𝒞.comap e) → Quotient 𝒞 :=
  Quotient.map (sb := 𝒞) e fun _ _ h => h

theorem qmap_bijective (e : V' ≃ V) (𝒞 : Setoid V) : Function.Bijective (qmap e 𝒞) := by
  constructor
  · intro q q' h
    induction q using Quotient.ind with | _ a => ?_
    induction q' using Quotient.ind with | _ b => ?_
    have h' : 𝒞 (e a) (e b) := Quotient.exact h
    exact Quotient.sound (s := 𝒞.comap e) h'
  · intro q
    induction q using Quotient.ind with | _ a => ?_
    exact ⟨Quotient.mk (𝒞.comap e) (e.symm a), congrArg (Quotient.mk 𝒞) (e.apply_symm_apply a)⟩

/-- The labels of one class. -/
def classEquiv (e : V' ≃ V) (𝒞 : Setoid V) (q : Quotient (𝒞.comap e)) :
    ClassOf (𝒞.comap e) q ≃ ClassOf 𝒞 (qmap e 𝒞 q) where
  toFun k := ⟨e k.1, congrArg (qmap e 𝒞) k.2⟩
  invFun k := ⟨e.symm k.1, (qmap_bijective e 𝒞).1
    ((congrArg (Quotient.mk 𝒞) (e.apply_symm_apply k.1)).trans k.2)⟩
  left_inv k := Subtype.ext (e.symm_apply_apply k.1)
  right_inv k := Subtype.ext (e.apply_symm_apply k.1)

theorem bijective_of_two {A B : Type*} [Finite A] [Finite B] {g : A → B} {h : B → A} (hg : Function.Injective g)
    (hh : Function.Injective h) : Function.Bijective g :=
  hg.bijective_of_nat_card_le (Nat.card_le_card_of_injective h hh)

/-- A layer as two relations. -/
def layerCode (y : Layer V) : (V → V → Prop) × (V → V → Prop) :=
  (fun a b => y.1 a b, fun a b => ∃ h : Quotient.mk y.1 a = Quotient.mk y.1 b, y.2 (Quotient.mk y.1 b) ⟨a, h⟩ ⟨b, rfl⟩)

theorem layerCode_injective : Function.Injective (layerCode : Layer V → _) := by
  rintro ⟨r, s⟩ ⟨r', s'⟩ h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  obtain rfl : r = r' := Setoid.ext fun a b => iff_of_eq (congrFun₂ h1 a b)
  congr 1
  funext q
  ext ⟨a, ha⟩ ⟨b, hb⟩
  subst hb
  have := iff_of_eq (congrFun₂ h2 a b)
  exact ⟨fun hs => (this.1 ⟨ha, hs⟩).2, fun hs => (this.2 ⟨ha, hs⟩).2⟩

theorem layerCode_comap (e : V' ≃ V) (y : Layer V) : layerCode (comapLayer e y) =
    (fun a b => (layerCode y).1 (e a) (e b), fun a b => (layerCode y).2 (e a) (e b)) := by
  refine Prod.ext rfl ?_
  funext a b
  refine propext ⟨fun ⟨h, hs⟩ => ⟨congrArg (qmap e y.1) h, hs⟩, fun ⟨h, hs⟩ => ⟨(qmap_bijective e y.1).1 h, hs⟩⟩

theorem comapLayer_injective (e : V' ≃ V) : Function.Injective (comapLayer e) := by
  intro y y' h
  have h' := congrArg layerCode h
  rw [layerCode_comap, layerCode_comap] at h'
  obtain ⟨h1, h2⟩ := Prod.mk.inj h'
  refine layerCode_injective (Prod.ext ?_ ?_)
  · funext a b
    simpa using congrFun₂ h1 (e.symm a) (e.symm b)
  · funext a b
    simpa using congrFun₂ h2 (e.symm a) (e.symm b)

theorem comapLayer_bijective [Finite V] [Finite V'] (e : V' ≃ V) : Function.Bijective (comapLayer e) :=
  bijective_of_two (comapLayer_injective e) (comapLayer_injective e.symm)

/-- A partition into clusters with a graph on the clusters. -/
abbrev ClusterGraph (V : Type) : Type := Σ 𝒞 : Setoid V, SimpleGraph (Quotient 𝒞)

/-- A graph on the clusters as two relations. -/
def graphCode (p : ClusterGraph V) : (V → V → Prop) × (V → V → Prop) :=
  (fun a b => p.1 a b, fun a b => p.2.Adj (Quotient.mk p.1 a) (Quotient.mk p.1 b))

theorem graphCode_injective : Function.Injective (graphCode : ClusterGraph V → _) := by
  rintro ⟨r, F⟩ ⟨r', F'⟩ h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  obtain rfl : r = r' := Setoid.ext fun a b => iff_of_eq (congrFun₂ h1 a b)
  congr 1
  ext q q'
  induction q using Quotient.ind with | _ a => ?_
  induction q' using Quotient.ind with | _ b => ?_
  exact iff_of_eq (congrFun₂ h2 a b)

/-- The renaming of a graph on the clusters. -/
def comapGraph (e : V' ≃ V) (p : ClusterGraph V) : ClusterGraph V' := ⟨p.1.comap e, p.2.comap (qmap e p.1)⟩

theorem comapGraph_injective (e : V' ≃ V) : Function.Injective (comapGraph e) := by
  intro p p' h
  obtain ⟨h1, h2⟩ := Prod.mk.inj (congrArg graphCode h)
  refine graphCode_injective (Prod.ext ?_ ?_)
  · funext a b
    have h : p.1 (e (e.symm a)) (e (e.symm b)) = p'.1 (e (e.symm a)) (e (e.symm b)) :=
      congrFun₂ h1 (e.symm a) (e.symm b)
    rwa [e.apply_symm_apply, e.apply_symm_apply] at h
  · funext a b
    have h : p.2.Adj (Quotient.mk p.1 (e (e.symm a))) (Quotient.mk p.1 (e (e.symm b))) =
        p'.2.Adj (Quotient.mk p'.1 (e (e.symm a))) (Quotient.mk p'.1 (e (e.symm b))) :=
      congrFun₂ h2 (e.symm a) (e.symm b)
    rwa [e.apply_symm_apply, e.apply_symm_apply] at h

theorem comapGraph_bijective [Finite V] [Finite V'] (e : V' ≃ V) : Function.Bijective (comapGraph e) :=
  bijective_of_two (comapGraph_injective e) (comapGraph_injective e.symm)

end Partitions

/-! ### Graphs -/

section Graphs

variable {W W' : Type}

theorem ursell_comp [Finite W] [Finite W'] (σ : W' ≃ W) {a : W → W → Prop} {a' : W' → W' → Prop}
    (h : ∀ x y, a' x y ↔ a (σ x) (σ y)) : ursell a' = ursell a := by
  classical
  unfold ursell
  rw [← finsum_comp_equiv σ.symm.simpleGraph]
  refine finsum_congr fun G => ?_
  let ψ : G.comap σ ≃g G := SimpleGraph.Iso.comap σ G
  have h1 : (G.comap σ).Connected ↔ G.Connected := ψ.connected_iff
  have h2 : Nat.card (G.comap σ).edgeSet = Nat.card G.edgeSet := Nat.card_congr ψ.mapEdgeSet
  have h3 : (∀ x y, (G.comap σ).Adj x y → a' x y) ↔ ∀ x y, G.Adj x y → a x y := by
    constructor
    · intro hG x y hxy
      have := (h (σ.symm x) (σ.symm y)).1 (hG _ _ (by simpa using hxy))
      simpa using this
    · intro hG x y hxy
      exact (h x y).2 (hG _ _ hxy)
  exact if_congr (and_congr h1 h3) (congrArg _ h2) rfl

theorem ncard_supp_iso {F : SimpleGraph W} {F' : SimpleGraph W'} (ψ : F' ≃g F) (c : F'.ConnectedComponent) :
    (ψ.connectedComponentEquiv c).supp.ncard = c.supp.ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (SimpleGraph.ConnectedComponent.isoEquivSupp ψ c).symm

theorem isStoppedForest_iso {M : ℕ} {F : SimpleGraph W} {F' : SimpleGraph W'} (ψ : F' ≃g F) {root : W → Prop}
    {root' : W' → Prop} (h : ∀ w, root' w ↔ root (ψ w)) (hF : IsStoppedForest M root F) :
    IsStoppedForest M root' F' := by
  refine ⟨ψ.isAcyclic_iff.2 hF.acyclic, fun c => ?_, ?_⟩
  · obtain ⟨w, hw, hc⟩ := hF.rooted (ψ.connectedComponentEquiv c)
    refine ⟨ψ.symm w, (h _).2 (by simpa using hw), ψ.connectedComponentEquiv.injective ?_⟩
    rw [← hc]
    exact congrArg F.connectedComponentMk (ψ.apply_symm_apply w)
  · obtain ⟨c₀, h1, h2, h3⟩ := hF.one_large
    refine ⟨ψ.connectedComponentEquiv.symm c₀, ?_, ?_, fun c hc => ?_⟩
    · rwa [← ncard_supp_iso ψ, Equiv.apply_symm_apply]
    · rwa [← ncard_supp_iso ψ, Equiv.apply_symm_apply]
    · rw [← ncard_supp_iso ψ]
      exact h3 _ fun heq => hc (by rw [← heq, Equiv.symm_apply_apply])

end Graphs

/-! ### Clusters and blocks -/

section Weights

variable {V V' : Type} [Finite V] [Finite V'] {Q : Slab}

theorem clusterFlow_comap (hε : 0 < Q.ε) (e : V' ≃ V) (𝒞 : Setoid V) (X : V → Phase) {t : ℝ} (ht : t ∈ Icc 0 Q.τ)
    (l : V') : Q.clusterFlow (𝒞.comap e) (fun k => X (e k)) t l = Q.clusterFlow 𝒞 X t (e l) :=
  flow_relabel hε (classEquiv e 𝒞 (Quotient.mk (𝒞.comap e) l)) (fun k => X k) ht ⟨l, rfl⟩

theorem isCluster_comap (hε : 0 < Q.ε) (e : V' ≃ V) (𝒞 : Setoid V) (X : V → Phase) :
    (∀ q, Q.IsCluster fun k : ClassOf (𝒞.comap e) q => X (e k)) ↔ ∀ q, Q.IsCluster fun k : ClassOf 𝒞 q => X k := by
  have h : ∀ q, (Q.IsCluster fun k : ClassOf (𝒞.comap e) q => X (e k)) ↔
      Q.IsCluster fun k : ClassOf 𝒞 (qmap e 𝒞 q) => X k := fun q =>
    isCluster_relabel hε (classEquiv e 𝒞 q) fun k => X k
  refine ⟨fun hq q => ?_, fun hq q => (h q).2 (hq _)⟩
  obtain ⟨q, rfl⟩ := (qmap_bijective e 𝒞).2 q
  exact (h q).1 (hq q)

/-- The incompatibility of two clusters does not depend on the names, if all collisions have two partners. -/
theorem clash_comap (hε : 0 < Q.ε) (e : V' ≃ V) {𝒞 : Setoid V} {X : V → Phase} (hX : IsPaired Q 𝒞 X)
    (q q' : Quotient (𝒞.comap e)) :
    Q.Clash (𝒞.comap e) (fun k => X (e k)) q q' ↔ Q.Clash 𝒞 X (qmap e 𝒞 q) (qmap e 𝒞 q') := by
  have hflow : ∀ t ∈ Ioc 0 Q.τ, ∀ s ∈ Icc 0 t, ∀ l,
      Q.clusterFlow (𝒞.comap e) (fun k => X (e k)) s l = Q.clusterFlow 𝒞 X s (e l) := fun t ht s hs l =>
    clusterFlow_comap hε e 𝒞 X ⟨hs.1, hs.2.trans ht.2⟩ l
  have hinj := (qmap_bijective e 𝒞).1
  refine and_congr hinj.ne_iff.symm (exists_congr fun t => and_congr_right fun ht => ?_)
  constructor
  · rintro ⟨a, b, rfl, rfl, hm, hacc⟩
    exact ⟨e a, e b, rfl, rfl, (meets_comp e.injective (hflow t ht) a b).1 hm,
      (accepts_comp e ht (hflow t ht) (hX.isMutual ht.2) a b).1 hacc⟩
  · rintro ⟨a, b, ha, hb, hm, hacc⟩
    obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨b, rfl⟩ := e.surjective b
    exact ⟨a, b, hinj ha, hinj hb, (meets_comp e.injective (hflow t ht) a b).2 hm,
      (accepts_comp e ht (hflow t ht) (hX.isMutual ht.2) a b).2 hacc⟩

theorem blockWeight_comap (hε : 0 < Q.ε) (e : V' ≃ V) {𝒞 : Setoid V} {X : V → Phase} (hX : IsPaired Q 𝒞 X) :
    Q.blockWeight (𝒞.comap e) (fun k => X (e k)) = Q.blockWeight 𝒞 X := by
  unfold Slab.blockWeight
  let σ : Quotient (𝒞.comap e) ≃ Quotient 𝒞 := Equiv.ofBijective _ (qmap_bijective e 𝒞)
  rw [isCluster_comap hε e 𝒞 X, Nat.card_congr σ, ursell_comp σ (clash_comap hε e hX)]

/-- The weight of a layer does not depend on the names of the labels, for a typical start. -/
theorem layerWeight_comap_of_typical (hε : 0 < Q.ε) (e : V' ≃ V) (y : Layer V) {X : V → Phase} (hX : IsTypical Q X) :
    Q.layerWeight (comapLayer e y) (fun k => X (e k)) = Q.layerWeight y X := by
  unfold Slab.layerWeight
  refine finprod_eq_of_bijective (qmap e y.1) (qmap_bijective e y.1) fun b => ?_
  have hc : (comapLayer e y).2 b = (y.2 (qmap e y.1 b)).comap (classEquiv e y.1 b) := rfl
  rw [hc]
  have hp : IsPaired Q (y.2 (qmap e y.1 b)) fun k : ClassOf y.1 (qmap e y.1 b) => X k :=
    hX.paired_block {l | Quotient.mk y.1 l = qmap e y.1 b} (y.2 (qmap e y.1 b))
  exact blockWeight_comap hε (classEquiv e y.1 b) hp

end Weights

/-! ### The kernels -/

section Kernels

variable {S J J' : Type} [Finite S] [Finite J] [Finite J'] {Q : Slab}

/-- The renaming of the fresh labels. -/
abbrev freshEquiv (S : Type) (e : J' ≃ J) : S ⊕ J' ≃ S ⊕ J := (Equiv.refl S).sumCongr e

omit [Finite S] [Finite J] [Finite J'] in
theorem isRooted_comap (e : J' ≃ J) (y : Layer (S ⊕ J)) : (comapLayer (freshEquiv S e) y).IsRooted ↔ y.IsRooted := by
  constructor
  · intro h b
    obtain ⟨b, rfl⟩ := (qmap_bijective (freshEquiv S e) y.1).2 b
    obtain ⟨a, ha⟩ := h b
    exact ⟨a, congrArg (qmap (freshEquiv S e) y.1) ha⟩
  · intro h b
    obtain ⟨a, ha⟩ := h (qmap (freshEquiv S e) y.1 b)
    exact ⟨a, (qmap_bijective (freshEquiv S e) y.1).1 ha⟩

theorem markedKernel_comap (hε : 0 < Q.ε) (hτ : 0 < Q.τ) {m : ℕ} (O : Observation m) (i : ℕ) (mk : S → Bool)
    (φ : (S → Marked m) → ℝ) (e : J' ≃ J) {X : S ⊕ J → Marked m} (hX : IsTypical Q fun l => (X l).1) :
    markedKernel Q O i S J' mk φ (fun l => X (Sum.map id e l)) = markedKernel Q O i S J mk φ X := by
  classical
  symm
  refine finsum_eq_of_bijective (comapLayer (freshEquiv S e)) (comapLayer_bijective _) fun y => ?_
  have h1 := layerWeight_comap_of_typical hε (freshEquiv S e) y hX
  have h2 : ∀ a : S, layerEvolve Q O i (comapLayer (freshEquiv S e) y) (fun l => X (Sum.map id e l)) (.inl a) =
      layerEvolve Q O i y X (.inl a) := fun a => layerEvolve_comap hε hτ O i (freshEquiv S e) y X (.inl a)
  exact if_congr (isRooted_comap e y).symm (congrArg₂ (· * ·) (congrArg Int.cast h1.symm)
    (congrArg (fun Z => φ (dropRecords mk Z)) (funext fun a => (h2 a).symm))) rfl

theorem stoppedKernel_comap (hε : 0 < Q.ε) (e : J' ≃ J) {X : S ⊕ J → Phase} (hX : IsTypical Q X) :
    Q.stoppedKernel S J' (fun _ => 1) (fun l => X (Sum.map id e l)) = Q.stoppedKernel S J (fun _ => 1) X := by
  classical
  symm
  refine finsum_eq_of_bijective (comapGraph (freshEquiv S e)) (comapGraph_bijective _) fun p => ?_
  let E := freshEquiv S e
  let σ : Quotient (p.1.comap E) ≃ Quotient p.1 := Equiv.ofBijective _ (qmap_bijective E p.1)
  let ψ : p.2.comap (qmap E p.1) ≃g p.2 := SimpleGraph.Iso.comap σ p.2
  have h1 := isCluster_comap hε E p.1 X
  have hroot : ∀ w, (∃ a : S, Quotient.mk (p.1.comap E) (.inl a) = w) ↔ ∃ a : S, Quotient.mk p.1 (.inl a) = ψ w :=
    fun w => ⟨fun ⟨a, ha⟩ => ⟨a, congrArg (qmap E p.1) ha⟩, fun ⟨a, ha⟩ => ⟨a, (qmap_bijective E p.1).1 ha⟩⟩
  have h2 : IsStoppedForest Q.M (fun q => ∃ a : S, Quotient.mk (p.1.comap E) (.inl a) = q) (p.2.comap (qmap E p.1)) ↔
      IsStoppedForest Q.M (fun q => ∃ a : S, Quotient.mk p.1 (.inl a) = q) p.2 :=
    ⟨isStoppedForest_iso ψ.symm fun w => by rw [hroot, ψ.apply_symm_apply], isStoppedForest_iso ψ hroot⟩
  have h3 : (∀ q q', (p.2.comap (qmap E p.1)).Adj q q' → Q.Clash (p.1.comap E) (fun l => X (E l)) q q') ↔
      ∀ q q', p.2.Adj q q' → Q.Clash p.1 X q q' := by
    simp only [clash_comap hε E (hX.paired p.1), SimpleGraph.comap_adj]
    refine ⟨fun h q q' => ?_, fun h q q' => h _ _⟩
    obtain ⟨q, rfl⟩ := σ.surjective q
    obtain ⟨q', rfl⟩ := σ.surjective q'
    exact h q q'
  exact if_congr (and_congr h1.symm (and_congr h2.symm h3.symm)) rfl rfl

end Kernels

end HardSphereFluctuations.Proofs.Kinetic.FactorialStepAux
