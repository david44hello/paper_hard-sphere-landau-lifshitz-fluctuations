-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.SlabIdentity.Restrict
public import HardSphereFluctuations.Proofs.Kinetic.Expansion.Relabel
public import HardSphereFluctuations.Proofs.Kinetic.Expansion.ContactTimes

@[expose] public section

/-!
# Clusters seen from a union of classes

Let `f : A → V` be injective with a range that is a union of classes of `𝒞`. Then the classes of `𝒞.comap f` are classes
of `𝒞`, with the same evolutions, records and cluster indicators. The incompatibility of two classes is also the same if
no collision of the juxtaposed evolution joins two classes. This holds for almost every start.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.SlabIdentityAux

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter
open TrajectoryAux

/-! ### Jumps of the velocity -/

section Spheres

variable {ε T : ℝ} {rule : CollisionRule} {N : ℕ} {z : Fin N → Phase} {t : ℝ} {i j : Fin N}

/-- A jump of the velocity has a partner. -/
theorem exists_partner (hT : t ∈ Ioc 0 T)
    (h : (sphereDynamics ε T rule N z t i).2 ≠ preVelocity (sphereDynamics ε T rule N z) t i) :
    ∃ j, IsIncomingContact ε (sphereDynamics ε T rule N z) t i j ∧ rule N (sphereDynamics ε T rule N z) t i j := by
  rcases dynamics_cases ε T rule N z with hZ | hZ
  · by_contra! hall
    exact h (velocity_of_rejected hZ hT hall)
  · refine absurd (Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)).symm h
    exact Eventually.of_forall fun s => by simp only [hZ]

theorem isMotion_of_jump (h : (sphereDynamics ε T rule N z t i).2 ≠ preVelocity (sphereDynamics ε T rule N z) t i) :
    IsSphereMotion ε T rule z (sphereDynamics ε T rule N z) := by
  refine (dynamics_cases ε T rule N z).resolve_right fun hZ => ?_
  refine absurd (Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)).symm h
  exact Eventually.of_forall fun s => by simp only [hZ]

theorem isCollision_symm (hε : 0 < ε) (hrule : IsFairRule rule) (hT : t ∈ Ioc 0 T)
    (h : IsCollision ε (sphereDynamics ε T rule N z) t i j) : IsCollision ε (sphereDynamics ε T rule N z) t j i := by
  have hZ := isMotion_of_jump h.2
  have htI : t ∈ Icc 0 T := ⟨hT.1.le, hT.2⟩
  obtain ⟨k, hk, hr⟩ := exists_partner hT h.2
  obtain rfl := hZ.binary t htI i j k h.1 hk
  exact isCollision_of_accepted hε hZ htI (contact_symm hk) (hrule.symm N _ t i j hr)

end Spheres

/-! ### The flow of one system -/

section Flow

variable {V V' : Type} [Finite V] [Finite V'] {Q : Slab}

theorem onFin_flow (X : V → Phase) : onFin (Q.flow X) =
    sphereDynamics Q.ε Q.τ (slabRule Q.ε Q.τ Q.Λ Q.Γ) (Nat.card V) fun k => X ((Finite.equivFin V).symm k) := by
  funext t k
  simp only [onFin, Slab.flow, Equiv.apply_symm_apply]

theorem flow_isSymmetric (hε : 0 < Q.ε) (X : V → Phase) : IsSymmetric Q.ε Q.τ (Q.flow X) := by
  intro s hs a b h
  unfold Scatters at h ⊢
  rw [onFin_flow] at h ⊢
  exact isCollision_symm hε (slabRule_fair _ _ _ _) hs h

theorem exists_meets_of_jump {X : V → Phase} {t : ℝ} (ht : t ∈ Ioc 0 Q.τ) {a : V}
    (h : (Q.flow X t a).2 ≠ leftVelocity (Q.flow X) t a) : ∃ b, Meets Q.ε (Q.flow X) t a b := by
  rw [← preVelocity_onFin, onFin_flow] at h
  obtain ⟨j, hj, -⟩ := exists_partner ht h
  obtain ⟨b, rfl⟩ := (Finite.equivFin V).surjective j
  exact ⟨b, by unfold Meets; rwa [onFin_flow]⟩

theorem meets_symm {ε : ℝ} {Z : ℝ → V → Phase} {t : ℝ} {a b : V} (h : Meets ε Z t a b) : Meets ε Z t b a :=
  contact_symm h

theorem accepts_symm {Z : ℝ → V → Phase} {t : ℝ} {a b : V} (h : Q.Accepts Z t a b) : Q.Accepts Z t b a :=
  (slabRule_fair _ _ _ _).symm _ _ _ _ _ h

theorem localTime_mem {τ : ℝ} (hτ : 0 < τ) (i : ℕ) (t : ℝ) : localTime τ i t ∈ Icc 0 τ :=
  ⟨le_max_left _ _, max_le hτ.le (min_le_left _ _)⟩

/-- The record of a label is a function of its path. -/
theorem slabRecord_congr (hε : 0 < Q.ε) (hτ : 0 < Q.τ) {m : ℕ} (O : Observation m) (i : ℕ) {X : V → Phase}
    {X' : V' → Phase} {l : V} {l' : V'} (h : ∀ t ∈ Icc 0 Q.τ, Q.flow X t l = Q.flow X' t l') :
    slabRecord Q O i X l = slabRecord Q O i X' l' := by
  unfold Slab.flow at h
  refine Prod.ext (funext fun k => h _ (localTime_mem hτ i _)) (Prod.ext ?_ ?_)
  · exact iSup_congr fun t => by rw [h t t.2]
  · have hu := localTime_mem hτ i O.start
    have hw := localTime_mem hτ i O.stop
    have key := (exists_collision_iff hε (slabRule Q.ε Q.τ Q.Λ Q.Γ) (Nat.card V)
      (fun k => X ((Finite.equivFin V).symm k)) (Finite.equivFin V l) hu.1 hw.2).trans
      ((exists_congr fun q => and_congr_right fun hq => by
        rw [h q ⟨hu.1.trans hq.1.1, hq.1.2.trans hw.2⟩, h _ hu]).trans
      (exists_collision_iff hε (slabRule Q.ε Q.τ Q.Λ Q.Γ) (Nat.card V')
        (fun k => X' ((Finite.equivFin V').symm k)) (Finite.equivFin V' l') hu.1 hw.2).symm)
    change collisionMark _ _ _ _ _ _ _ = collisionMark _ _ _ _ _ _ _
    unfold collisionMark
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (key.1 h1) h2
    · exact absurd (key.2 h2) h1
    · rfl

end Flow

/-! ### Unions of classes -/

section Saturated

variable {A V : Type} [Finite A] [Finite V] {Q : Slab} {𝒞 : Setoid V} {f : A → V} {m : ℕ}

omit [Finite A] [Finite V] in
theorem mk_eq_iff {W : Type} {r : Setoid W} {x y : W} : Quotient.mk r x = Quotient.mk r y ↔ r x y := Quotient.eq

/-- The range of `f` is a union of classes. -/
def IsSaturated (𝒞 : Setoid V) (f : A → V) : Prop := ∀ a l, 𝒞 (f a) l → l ∈ range f

omit [Finite A] [Finite V] in
theorem mk_comap_eq_iff {a b : A} : Quotient.mk (𝒞.comap f) a = Quotient.mk (𝒞.comap f) b ↔
    Quotient.mk 𝒞 (f a) = Quotient.mk 𝒞 (f b) := by
  rw [mk_eq_iff, mk_eq_iff, Setoid.comap_rel]

/-- A class of the restricted partition is a class. -/
noncomputable def classEquiv (hf : Function.Injective f) (hs : IsSaturated 𝒞 f) (a : A) :
    ClassOf (𝒞.comap f) (Quotient.mk _ a) ≃ ClassOf 𝒞 (Quotient.mk 𝒞 (f a)) :=
  Equiv.ofBijective (fun k => ⟨f k.1, mk_comap_eq_iff.1 k.2⟩) ⟨fun k k' h => Subtype.ext (hf (congrArg Subtype.val h)),
    fun ⟨l, hl⟩ => by
      obtain ⟨b, rfl⟩ := hs a l (mk_eq_iff.1 hl.symm)
      exact ⟨⟨b, mk_comap_eq_iff.2 hl⟩, rfl⟩⟩

theorem clusterFlow_restrict (hε : 0 < Q.ε) (hf : Function.Injective f) (hs : IsSaturated 𝒞 f) (X : V → Phase) :
    ∀ t ∈ Icc 0 Q.τ, ∀ a, Q.clusterFlow 𝒞 X t (f a) = Q.clusterFlow (𝒞.comap f) (fun k => X (f k)) t a :=
  fun _ ht a => (flow_relabel hε (classEquiv hf hs a) (fun k => X k) ht ⟨a, rfl⟩).symm

theorem clusterEvolve_restrict (hε : 0 < Q.ε) (hτ : 0 < Q.τ) (hf : Function.Injective f) (hs : IsSaturated 𝒞 f)
    (O : Observation m) (i : ℕ) (X : V → Marked m) (a : A) :
    clusterEvolve Q O i (𝒞.comap f) (fun k => X (f k)) a = clusterEvolve Q O i 𝒞 X (f a) := by
  refine Prod.ext ?_ ?_
  · exact flow_relabel hε (classEquiv hf hs a) (fun k => (X k).1) (right_mem_Icc.2 hτ.le) ⟨a, rfl⟩
  · exact congrArg (mergeRecord Q.τ O i (X (f a)).2)
      (slabRecord_relabel hε hτ O i (classEquiv hf hs a) (fun k => (X k).1) ⟨a, rfl⟩)

theorem isCluster_restrict (hε : 0 < Q.ε) (hf : Function.Injective f) (hs : IsSaturated 𝒞 f) (X : V → Phase) (a : A) :
    Q.IsCluster (fun k : ClassOf (𝒞.comap f) (Quotient.mk _ a) => X (f k)) ↔
      Q.IsCluster fun k : ClassOf 𝒞 (Quotient.mk 𝒞 (f a)) => X k :=
  isCluster_relabel hε (classEquiv hf hs a) fun k => X k

/-- No collision of the juxtaposed evolution joins two classes. -/
def IsInternal (Q : Slab) (𝒞 : Setoid V) (X : V → Phase) : Prop :=
  ∀ t ∈ Ioc 0 Q.τ, ∀ a b, Scatters Q.ε (Q.clusterFlow 𝒞 X) t a b → 𝒞 a b

theorem clusterFlow_class (X : V → Phase) (t : ℝ) {q : Quotient 𝒞} (k : ClassOf 𝒞 q) :
    Q.clusterFlow 𝒞 X t k.1 = Q.flow (fun k : ClassOf 𝒞 q => X k) t k := by
  obtain ⟨l, rfl⟩ := k
  rfl

theorem isSymmetric_of_isInternal (hε : 0 < Q.ε) {X : V → Phase} (hX : IsInternal Q 𝒞 X) :
    IsSymmetric Q.ε Q.τ (Q.clusterFlow 𝒞 X) := by
  intro t ht a b h
  have hab : Quotient.mk 𝒞 b = Quotient.mk 𝒞 a := (mk_eq_iff.2 (hX t ht a b h)).symm
  have hpath : ∀ t ∈ Icc 0 Q.τ, ∀ k : ClassOf 𝒞 (Quotient.mk 𝒞 a),
      Q.clusterFlow 𝒞 X t k.1 = Q.flow (fun k : ClassOf 𝒞 (Quotient.mk 𝒞 a) => X k) t k :=
    fun t _ k => clusterFlow_class X t k
  have h' := (scatters_restrict Subtype.val_injective hpath ht ⟨a, rfl⟩ ⟨b, hab⟩).1 h
  exact (scatters_restrict Subtype.val_injective hpath ht ⟨b, hab⟩ ⟨a, rfl⟩).2 (flow_isSymmetric hε _ t ht _ _ h')

theorem isInternal_restrict (hε : 0 < Q.ε) (hf : Function.Injective f) (hs : IsSaturated 𝒞 f) {X : V → Phase}
    (hX : IsInternal Q 𝒞 X) : IsInternal Q (𝒞.comap f) fun k => X (f k) := fun t ht a b h =>
  hX t ht _ _ ((scatters_restrict hf (clusterFlow_restrict hε hf hs X) ht a b).2 h)

omit [Finite A] in
theorem isSeparated_of_isSaturated (hs : IsSaturated 𝒞 f) {X : V → Phase} (hX : IsInternal Q 𝒞 X) :
    IsSeparated Q.ε Q.τ f (Q.clusterFlow 𝒞 X) := by
  intro t ht x y h
  have hxy := hX t ht x y h
  exact ⟨fun ⟨a, ha⟩ => hs a y (ha ▸ hxy), fun ⟨a, ha⟩ => hs a x (ha ▸ 𝒞.symm hxy)⟩

/-- The incompatibility of two classes only depends on a union of classes that contains them. -/
theorem clash_restrict (hε : 0 < Q.ε) (hf : Function.Injective f) (hs : IsSaturated 𝒞 f) {X : V → Phase}
    (hX : IsInternal Q 𝒞 X) (a a' : A) :
    Q.Clash (𝒞.comap f) (fun k => X (f k)) (Quotient.mk _ a) (Quotient.mk _ a') ↔
      Q.Clash 𝒞 X (Quotient.mk 𝒞 (f a)) (Quotient.mk 𝒞 (f a')) := by
  have hpath := clusterFlow_restrict hε hf hs X
  have hsym := isSymmetric_of_isInternal hε hX
  have hsep := isSeparated_of_isSaturated hs hX
  refine and_congr (not_congr mk_comap_eq_iff) (exists_congr fun t => and_congr_right fun ht => ⟨?_, ?_⟩)
  · rintro ⟨b, b', hb, hb', hm, hacc⟩
    exact ⟨f b, f b', mk_comap_eq_iff.1 hb, mk_comap_eq_iff.1 hb', (meets_restrict hf hpath ht b b').2 hm,
      (accepts_restrict hf hpath hsym hsep ht b b').2 hacc⟩
  · rintro ⟨l, l', hl, hl', hm, hacc⟩
    obtain ⟨b, rfl⟩ := hs a l (mk_eq_iff.1 hl.symm)
    obtain ⟨b', rfl⟩ := hs a' l' (mk_eq_iff.1 hl'.symm)
    exact ⟨b, b', mk_comap_eq_iff.2 hl, mk_comap_eq_iff.2 hl', (meets_restrict hf hpath ht b b').1 hm,
      (accepts_restrict hf hpath hsym hsep ht b b').1 hacc⟩

theorem clash_symm {X : V → Phase} {q q' : Quotient 𝒞} (h : Q.Clash 𝒞 X q q') : Q.Clash 𝒞 X q' q := by
  obtain ⟨hne, t, ht, a, b, ha, hb, hm, hacc⟩ := h
  exact ⟨hne.symm, t, ht, b, a, hb, ha, meets_symm hm, accepts_symm hacc⟩

/-- The full evolution is the evolution of the classes of the autonomous partition. -/
theorem evolve_eq_clusterEvolve (hε : 0 < Q.ε) (hτ : 0 < Q.τ) (O : Observation m) (i : ℕ) {X : V → Marked m}
    (h : ∀ t ∈ Icc 0 Q.τ, ∀ l, Q.clusterFlow 𝒞 (fun k => (X k).1) t l = Q.flow (fun k => (X k).1) t l) (l : V) :
    evolve Q O i X l = clusterEvolve Q O i 𝒞 X l :=
  Prod.ext (h Q.τ (right_mem_Icc.2 hτ.le) l).symm
    (congrArg (mergeRecord Q.τ O i (X l).2) (slabRecord_congr hε hτ O i fun t ht => (h t ht l).symm))

/-- For almost every start no collision joins two classes. -/
theorem ae_isInternal (hTR : TruncatedFlowRegular) (hε : 0 < Q.ε) (hτ : 0 < Q.τ) (𝒞 : Setoid V) :
    ∀ᵐ X ∂(phaseVolume V), IsInternal Q 𝒞 X := by
  filter_upwards [ae_contact_times hTR hε hτ 𝒞] with X hX t ht a b h
  by_contra hab
  have hpath : ∀ t ∈ Icc 0 Q.τ, ∀ k : ClassOf 𝒞 (Quotient.mk 𝒞 a),
      Q.clusterFlow 𝒞 X t k.1 = Q.flow (fun k : ClassOf 𝒞 (Quotient.mk 𝒞 a) => X k) t k :=
    fun t _ k => clusterFlow_class X t k
  obtain ⟨hm, hjump⟩ := (scatters_iff _ _ _ _ _).1 h
  have hv := leftVelocity_congr hpath ht ⟨a, rfl⟩
  have hp := hpath t ⟨ht.1.le, ht.2⟩ ⟨a, rfl⟩
  simp only at hv hp
  rw [hv, hp] at hjump
  obtain ⟨c, hc⟩ := exists_meets_of_jump ht hjump
  have hc' := (meets_restrict Subtype.val_injective hpath ht ⟨a, rfl⟩ c).2 hc
  have hac : 𝒞 a c.1 := 𝒞.symm (mk_eq_iff.1 c.2)
  rcases hX t ht a c.1 a b hc' hm with ⟨-, hbc⟩ | ⟨-, hba⟩ | ⟨hac', -⟩
  · exact hab (hbc ▸ hac)
  · exact hab (hba ▸ 𝒞.refl a)
  · exact hac' hac

end Saturated

end HardSphereFluctuations.Proofs.Kinetic.SlabIdentityAux
