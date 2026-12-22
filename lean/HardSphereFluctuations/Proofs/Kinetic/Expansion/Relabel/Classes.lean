-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.Relabel.Dynamics

@[expose] public section

/-!
# The classes of a partition under a renaming of the labels

A bijection `e : V' ≃ V` gives a bijection of the classes of `𝒞.comap e` with those of `𝒞`, and bijections between
corresponding classes. So the autonomous evolutions of the classes and the cluster indicators are renamed for every start.
The incompatibility `Clash` is renamed if the collisions of the juxtaposed evolution are symmetric in the two labels.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.RelabelAux

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter TrajectoryAux RestartAux

/-! ### Bijections of the classes -/

section Classes

variable {V V' : Type}

/-- The classes of the renamed partition. -/
def quotEquiv (e : V' ≃ V) (𝒞 : Setoid V) : Quotient (𝒞.comap e) ≃ Quotient 𝒞 :=
  Quotient.congr (ra := 𝒞.comap e) (rb := 𝒞) e fun _ _ => Iff.rfl

theorem quotEquiv_mk (e : V' ≃ V) (𝒞 : Setoid V) (l : V') :
    quotEquiv e 𝒞 (Quotient.mk (𝒞.comap e) l) = Quotient.mk 𝒞 (e l) := rfl

/-- The labels of one class of the renamed partition. -/
def classEquiv (e : V' ≃ V) (𝒞 : Setoid V) (q : Quotient (𝒞.comap e)) :
    ClassOf (𝒞.comap e) q ≃ ClassOf 𝒞 (quotEquiv e 𝒞 q) :=
  e.subtypeEquiv fun l => by rw [← quotEquiv_mk, (quotEquiv e 𝒞).apply_eq_iff_eq]

theorem classEquiv_coe (e : V' ≃ V) (𝒞 : Setoid V) (q : Quotient (𝒞.comap e)) (l : ClassOf (𝒞.comap e) q) :
    ((classEquiv e 𝒞 q l : ClassOf 𝒞 (quotEquiv e 𝒞 q)) : V) = e l := rfl

end Classes

/-! ### The graph sum -/

section Graphs

variable {W W' : Type} [Finite W] [Finite W']

omit [Finite W] [Finite W'] in
theorem ursell_term (f : W' ≃ W) {a : W → W → Prop} {a' : W' → W' → Prop} (h : ∀ x y, a' x y ↔ a (f x) (f y))
    (G : SimpleGraph W) :
    ((G.comap f).Connected ∧ ∀ x y, (G.comap f).Adj x y → a' x y) ↔ (G.Connected ∧ ∀ x y, G.Adj x y → a x y) := by
  refine and_congr (SimpleGraph.Iso.comap f G).connected_iff ⟨fun hG x y hxy => ?_, fun hG x y hxy => ?_⟩
  · have := (h _ _).1 (hG (f.symm x) (f.symm y) (by simpa using hxy))
    simpa using this
  · exact (h x y).2 (hG _ _ hxy)

theorem ursell_congr (f : W' ≃ W) {a : W → W → Prop} {a' : W' → W' → Prop} (h : ∀ x y, a' x y ↔ a (f x) (f y)) :
    ursell a' = ursell a := by
  unfold ursell
  rw [← finsum_comp_equiv f.symm.simpleGraph]
  refine finsum_congr fun G => ?_
  have hcard : Nat.card (G.comap f).edgeSet = Nat.card G.edgeSet :=
    Nat.card_congr (SimpleGraph.Iso.comap f G).mapEdgeSet
  have hG : f.symm.simpleGraph G = G.comap f := rfl
  rw [hG]
  classical exact if_congr (ursell_term f h G) (by rw [hcard]) rfl

end Graphs

/-! ### Evolutions and records -/

section Slabs

variable {V V' : Type} [Finite V] [Finite V'] {m : ℕ} {Q : Slab}

theorem slabRecord_renamed (hε : 0 < Q.ε) (hτ : 0 < Q.τ) (O : Observation m) (i : ℕ) (e : V' ≃ V) (X : V → Phase)
    (l : V') : slabRecord Q O i (fun k => X (e k)) l = slabRecord Q O i X (e l) := by
  have hcoll : ∀ s ∈ Ioc (localTime Q.τ i O.start) (localTime Q.τ i O.stop),
      ((∃ a, Scatters Q.ε (Q.flow fun k => X (e k)) s l a) ↔ ∃ a, Scatters Q.ε (Q.flow X) s (e l) a) := fun s hs =>
    e.exists_congr fun a => scatters_congr e.injective
      (fun r hr k => flow_renamed hε e X ⟨hr.1, hr.2.trans (hs.2.trans (localTime_mem hτ i O.stop).2)⟩ k) l a
  rw [slabRecord_eq, slabRecord_eq]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext k
    exact flow_renamed hε e X (localTime_mem hτ i _) l
  · exact iSup_congr fun t => by rw [flow_renamed hε e X t.2]
  · have h : (∃ s ∈ Ioc (localTime Q.τ i O.start) (localTime Q.τ i O.stop),
        ∃ a, Scatters Q.ε (Q.flow fun k => X (e k)) s l a) ↔
        ∃ s ∈ Ioc (localTime Q.τ i O.start) (localTime Q.τ i O.stop), ∃ a, Scatters Q.ε (Q.flow X) s (e l) a :=
      exists_congr fun s => and_congr_right fun hs => hcoll s hs
    classical exact if_congr h rfl rfl

theorem isCluster_renamed (hε : 0 < Q.ε) (e : V' ≃ V) (X : V → Phase) :
    Q.IsCluster (fun k => X (e k)) ↔ Q.IsCluster X := by
  have hrel : ∀ a b : V', (∃ t ∈ Ioc 0 Q.τ, Scatters Q.ε (Q.flow fun k => X (e k)) t a b) ↔
      ∃ t ∈ Ioc 0 Q.τ, Scatters Q.ε (Q.flow X) t (e a) (e b) := fun a b =>
    exists_congr fun t => and_congr_right fun ht => scatters_congr e.injective
      (fun s hs k => flow_renamed hε e X ⟨hs.1, hs.2.trans ht.2⟩ k) a b
  constructor
  · intro h a b
    have := eqvGen_map (S := fun c d => ∃ t ∈ Ioc 0 Q.τ, Scatters Q.ε (Q.flow X) t c d) e
      (fun c d hcd => Relation.EqvGen.rel _ _ ((hrel c d).1 hcd)) (h (e.symm a) (e.symm b))
    simpa only [e.apply_symm_apply] using this
  · intro h a b
    have := eqvGen_map (S := fun c d => ∃ t ∈ Ioc 0 Q.τ, Scatters Q.ε (Q.flow fun k => X (e k)) t c d) e.symm
      (fun c d hcd => Relation.EqvGen.rel _ _ ((hrel _ _).2 (by simpa only [e.apply_symm_apply] using hcd)))
      (h (e a) (e b))
    simpa only [e.symm_apply_apply] using this

theorem evolve_renamed (hε : 0 < Q.ε) (hτ : 0 < Q.τ) (O : Observation m) (i : ℕ) (e : V' ≃ V) (X : V → Marked m)
    (l : V') : evolve Q O i (fun k => X (e k)) l = evolve Q O i X (e l) := by
  unfold evolve
  rw [flow_renamed hε e (fun k => (X k).1) ⟨hτ.le, le_rfl⟩, slabRecord_renamed hε hτ O i e fun k => (X k).1]

theorem clusterFlow_renamed (hε : 0 < Q.ε) (e : V' ≃ V) (𝒞 : Setoid V) (X : V → Phase) {t : ℝ} (ht : t ∈ Icc 0 Q.τ)
    (l : V') : Q.clusterFlow (𝒞.comap e) (fun k => X (e k)) t l = Q.clusterFlow 𝒞 X t (e l) :=
  flow_renamed hε (classEquiv e 𝒞 (Quotient.mk _ l)) (fun k => X k) ht ⟨l, rfl⟩

theorem clusterEvolve_renamed (hε : 0 < Q.ε) (hτ : 0 < Q.τ) (O : Observation m) (i : ℕ) (e : V' ≃ V) (𝒞 : Setoid V)
    (X : V → Marked m) (l : V') :
    clusterEvolve Q O i (𝒞.comap e) (fun k => X (e k)) l = clusterEvolve Q O i 𝒞 X (e l) :=
  evolve_renamed hε hτ O i (classEquiv e 𝒞 (Quotient.mk _ l)) (fun k => X k) ⟨l, rfl⟩

/-! ### The incompatibility and the weight of a block -/

theorem clash_renamed_of_symm (hε : 0 < Q.ε) (e : V' ≃ V) (𝒞 : Setoid V) (X : V → Phase)
    (hsym : ScattersSymm Q.ε (Q.clusterFlow 𝒞 X) Q.τ) (q q' : Quotient (𝒞.comap e)) :
    Q.Clash (𝒞.comap e) (fun k => X (e k)) q q' ↔ Q.Clash 𝒞 X (quotEquiv e 𝒞 q) (quotEquiv e 𝒞 q') := by
  have hflow : ∀ t ≤ Q.τ, ∀ s ∈ Icc 0 t, ∀ l,
      Q.clusterFlow (𝒞.comap e) (fun k => X (e k)) s l = Q.clusterFlow 𝒞 X s (e l) := fun t ht s hs l =>
    clusterFlow_renamed hε e 𝒞 X ⟨hs.1, hs.2.trans ht⟩ l
  refine and_congr (quotEquiv e 𝒞).injective.ne_iff.symm (exists_congr fun t => and_congr_right fun ht => ?_)
  refine e.exists_congr fun a => e.exists_congr fun b => ?_
  rw [← quotEquiv_mk, ← quotEquiv_mk, (quotEquiv e 𝒞).apply_eq_iff_eq, (quotEquiv e 𝒞).apply_eq_iff_eq,
    meets_congr e.injective (hflow t ht.2), accepts_congr Q e ht.1 (fun s hs => hflow t ht.2 s ⟨hs.1, hs.2.le⟩)
      fun s hs => hsym s (hs.trans_le ht.2)]

theorem blockWeight_renamed_of_symm (hε : 0 < Q.ε) (e : V' ≃ V) (𝒞 : Setoid V) (X : V → Phase)
    (hsym : ScattersSymm Q.ε (Q.clusterFlow 𝒞 X) Q.τ) :
    Q.blockWeight (𝒞.comap e) (fun k => X (e k)) = Q.blockWeight 𝒞 X := by
  have hcl : (∀ q, Q.IsCluster fun k : ClassOf (𝒞.comap e) q => X (e k)) ↔
      ∀ q, Q.IsCluster fun k : ClassOf 𝒞 q => X k :=
    (quotEquiv e 𝒞).forall_congr fun q => isCluster_renamed hε (classEquiv e 𝒞 q) fun k => X k
  have hcard : Nat.card (Quotient (𝒞.comap e)) < Q.M ↔ Nat.card (Quotient 𝒞) < Q.M := by
    rw [Nat.card_congr (quotEquiv e 𝒞)]
  unfold Slab.blockWeight
  classical
  exact if_congr (and_congr hcl hcard)
    (ursell_congr (quotEquiv e 𝒞) (clash_renamed_of_symm hε e 𝒞 X hsym)) rfl

end Slabs

end HardSphereFluctuations.Proofs.Kinetic.RelabelAux
