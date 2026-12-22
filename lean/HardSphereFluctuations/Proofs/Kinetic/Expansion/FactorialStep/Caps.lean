-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.FactorialStep.Labels

@[expose] public section

/-!
# Typical starts

For almost every start all collisions of juxtaposed autonomous evolutions are collisions of both partners, and an
autonomous cluster has at most `Λ` labels.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.FactorialStepAux

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter TrajectoryAux

/-! ### Restriction of the phase volume to some labels -/

theorem phaseVolume_eq {V : Type} [Finite V] [Fintype V] : phaseVolume V = (volume : Measure (V → Phase)) := by
  unfold phaseVolume
  congr!

theorem quasi_subtype {B : Type} [Finite B] (p : B → Prop) :
    QuasiMeasurePreserving (fun (x : B → Phase) (a : Subtype p) => x a) (phaseVolume B) (phaseVolume (Subtype p)) := by
  classical
  let _ := Fintype.ofFinite B
  have h := volume_preserving_piEquivPiSubtypeProd (fun _ : B => Phase) p
  rw [Measure.volume_eq_prod] at h
  rw [phaseVolume_eq, phaseVolume_eq]
  exact Measure.quasiMeasurePreserving_fst.comp h.quasiMeasurePreserving

theorem quasi_equiv {A B : Type} [Finite A] [Finite B] (e : A ≃ B) :
    QuasiMeasurePreserving (fun (x : B → Phase) a => x (e a)) (phaseVolume B) (phaseVolume A) := by
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite B
  rw [phaseVolume_eq, phaseVolume_eq]
  convert (volume_measurePreserving_piCongrLeft (fun _ : A => Phase) e.symm).quasiMeasurePreserving using 1
  funext x a
  obtain ⟨b, rfl⟩ := e.symm.surjective a
  simp only [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply, Equiv.apply_symm_apply]

/-- Null sets of the labels `A` are null sets of more labels. -/
theorem quasi_comp {A B : Type} [Finite A] [Finite B] {ι : A → B} (hι : Function.Injective ι) :
    QuasiMeasurePreserving (fun (x : B → Phase) a => x (ι a)) (phaseVolume B) (phaseVolume A) :=
  (quasi_equiv (Equiv.ofInjective ι hι)).comp (quasi_subtype fun b => b ∈ range ι)

theorem ae_comp {A B : Type} [Finite A] [Finite B] {ι : A → B} (hι : Function.Injective ι) {p : (A → Phase) → Prop}
    (hp : ∀ᵐ x ∂(phaseVolume A), p x) : ∀ᵐ x ∂(phaseVolume B), p fun a => x (ι a) := (quasi_comp hι).ae hp

/-! ### One autonomous evolution -/

section Flow

variable {V : Type} [Finite V] {Q : Slab}

theorem flow_cases (Q : Slab) (X : V → Phase) :
    IsSphereMotion Q.ε Q.τ (slabRule Q.ε Q.τ Q.Λ Q.Γ) (fun k => X ((Finite.equivFin V).symm k)) (onFin (Q.flow X)) ∨
      ∀ t l, Q.flow X t l = ((X l).1 + t • (X l).2, (X l).2) := by
  have heq : onFin (Q.flow X) = sphereDynamics Q.ε Q.τ (slabRule Q.ε Q.τ Q.Λ Q.Γ) (Nat.card V)
      fun k => X ((Finite.equivFin V).symm k) := by
    funext t k
    simp [onFin, Slab.flow]
  rcases dynamics_cases Q.ε Q.τ (slabRule Q.ε Q.τ Q.Λ Q.Γ) (Nat.card V)
    fun k => X ((Finite.equivFin V).symm k) with h | h
  · exact .inl (heq ▸ h)
  · exact .inr fun t l => by simp only [Slab.flow, h, Equiv.symm_apply_apply]

theorem no_jump {X : V → Phase} (hf : ∀ t l, Q.flow X t l = ((X l).1 + t • (X l).2, (X l).2)) (t : ℝ) (a : V) :
    (Q.flow X t a).2 = leftVelocity (Q.flow X) t a := by
  have hconst : (fun s => (Q.flow X s a).2) = fun _ => (X a).2 := funext fun s => by rw [hf]
  rw [leftVelocity, hconst, hf]
  exact tendsto_const_nhds.limUnder_eq.symm

/-- A velocity jumps only at an accepted contact, and then both partners collide. -/
theorem exists_of_jump (hε : 0 < Q.ε) (X : V → Phase) {t : ℝ} (ht : t ∈ Ioc 0 Q.τ) {a : V}
    (hj : (Q.flow X t a).2 ≠ leftVelocity (Q.flow X) t a) :
    ∃ b, Scatters Q.ε (Q.flow X) t a b ∧ Scatters Q.ε (Q.flow X) t b a ∧ Q.Accepts (Q.flow X) t a b := by
  rcases flow_cases Q X with hm | hf
  · have hex : ∃ k, IsIncomingContact Q.ε (onFin (Q.flow X)) t (Finite.equivFin V a) k ∧
        slabRule Q.ε Q.τ Q.Λ Q.Γ _ (onFin (Q.flow X)) t (Finite.equivFin V a) k := by
      by_contra! hno
      refine hj ?_
      have := velocity_of_rejected hm ht hno
      rw [preVelocity_onFin] at this
      simpa [onFin] using this
    obtain ⟨k, hc, hr⟩ := hex
    obtain ⟨b, rfl⟩ := (Finite.equivFin V).surjective k
    have htI : t ∈ Icc 0 Q.τ := ⟨ht.1.le, ht.2⟩
    exact ⟨b, isCollision_of_accepted hε hm htI hc hr, isCollision_of_accepted hε hm htI (contact_symm hc)
      ((slabRule_fair _ _ _ _).symm _ _ _ _ _ hr), hr⟩
  · exact absurd (no_jump hf t a) hj

theorem scatters_flow (hε : 0 < Q.ε) {X : V → Phase} {t : ℝ} (ht : t ∈ Ioc 0 Q.τ) {a b : V}
    (h : Scatters Q.ε (Q.flow X) t a b) : Scatters Q.ε (Q.flow X) t b a ∧ Q.Accepts (Q.flow X) t a b := by
  obtain ⟨hm, hj⟩ := scatters_iff.1 h
  obtain ⟨c, hac, hca, hacc⟩ := exists_of_jump hε X ht hj
  have hbc : b = c := by
    rcases flow_cases Q X with hmo | hf
    · exact (Finite.equivFin V).injective
        (hmo.binary t ⟨ht.1.le, ht.2⟩ _ _ _ (scatters_iff.1 h).1 (scatters_iff.1 hac).1)
    · exact absurd (no_jump hf t a) hj
  subst hbc
  exact ⟨hca, hacc⟩

theorem collisionTimes_finite (X : V → Phase) :
    {t | t ∈ Ioc 0 Q.τ ∧ ∃ a b, Scatters Q.ε (Q.flow X) t a b}.Finite := by
  rcases flow_cases Q X with hm | hf
  · refine (contactTimes_finite hm).subset ?_
    rintro t ⟨ht, a, b, h⟩
    exact ⟨⟨ht.1.le, ht.2⟩, _, _, (scatters_iff.1 h).1⟩
  · refine finite_empty.subset ?_
    rintro t ⟨ht, a, b, h⟩
    exact absurd (no_jump hf t a) (scatters_iff.1 h).2

/-- All contacts at one time are the same contact. -/
def NoTies (Q : Slab) (X : V → Phase) : Prop :=
  ∀ t ∈ Ioc 0 Q.τ, ∀ a b a' b', Meets Q.ε (Q.flow X) t a b → Meets Q.ε (Q.flow X) t a' b' →
    (a' = a ∧ b' = b) ∨ (a' = b ∧ b' = a)

/-- An autonomous cluster has at most `Λ` labels: look at the last collision. -/
theorem card_le_of_isCluster (hε : 0 < Q.ε) (hΛ : 1 ≤ Q.Λ) {X : V → Phase} (hX : NoTies Q X)
    (hC : Q.IsCluster X) : Nat.card V ≤ Q.Λ := by
  rcases {t | t ∈ Ioc 0 Q.τ ∧ ∃ a b, Scatters Q.ε (Q.flow X) t a b}.eq_empty_or_nonempty with h0 | hne
  · have hsub : Subsingleton V := ⟨fun a b => by
      have h := hC a b
      induction h with
      | rel a b hr =>
        obtain ⟨t, ht, hs⟩ := hr
        exact absurd (show t ∈ {t | t ∈ Ioc 0 Q.τ ∧ ∃ a b, Scatters Q.ε (Q.flow X) t a b} from ⟨ht, a, b, hs⟩)
          (h0 ▸ notMem_empty t)
      | refl a => rfl
      | symm a b _ ih => exact ih.symm
      | trans a b c _ _ ih ih' => exact ih.trans ih'⟩
    exact Finite.card_le_one_iff_subsingleton.2 hsub |>.trans hΛ
  · obtain ⟨t, ⟨ht, a, b, hab⟩, hmax⟩ := (collisionTimes_finite X).exists_maximalFor id _ hne
    have hlast : ∀ s ∈ Ioc 0 Q.τ, ∀ c d, Scatters Q.ε (Q.flow X) s c d → s ≤ t := fun s hs c d h => by
      by_contra! hlt
      exact absurd (hmax ⟨hs, c, d, h⟩ hlt.le) (not_le.2 hlt)
    have hmut : IsMutual Q.ε t (Q.flow X) := fun s hs c d h =>
      (scatters_flow hε ⟨hs.1, hs.2.le.trans ht.2⟩ h).1
    have huniv : joined (Scatters Q.ε (Q.flow X)) t a b = univ := by
      refine eq_univ_of_forall fun k => ?_
      refine eqvGen_map id (fun c d hr => ?_) (hC a k)
      obtain ⟨s, hs, hcd⟩ := hr
      rcases (hlast s hs c d hcd).lt_or_eq with hlt | rfl
      · exact Relation.EqvGen.rel _ _ (.inr ⟨s, ⟨hs.1, hlt⟩, hcd⟩)
      · rcases hX s hs a b c d (scatters_iff.1 hab).1 (scatters_iff.1 hcd).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Relation.EqvGen.rel _ _ (.inl ⟨rfl, rfl⟩)
        · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (.inl ⟨rfl, rfl⟩))
    have hacc := ((accepts_iff ht hmut a b).1 (scatters_flow hε ht hab).2).1
    rwa [huniv, ncard_univ] at hacc

theorem ae_noTies (hTR : TruncatedFlowRegular) (hε : 0 < Q.ε) (hτ : 0 < Q.τ) :
    ∀ᵐ X ∂(phaseVolume V), NoTies Q X := by
  filter_upwards [ae_contact_times hTR hε hτ (⊤ : Setoid V)] with X hX t ht a b a' b' h h'
  have heq : ∀ s ∈ Icc 0 t, ∀ l, Q.flow X s l = Q.clusterFlow ⊤ X s (id l) := fun s hs l =>
    (flow_relabel hε (Equiv.subtypeUnivEquiv fun k => Quotient.sound (s := (⊤ : Setoid V)) trivial) X
      ⟨hs.1, hs.2.trans ht.2⟩ (⟨l, rfl⟩ : ClassOf (⊤ : Setoid V) (Quotient.mk _ l))).symm
  rcases hX t ht a b a' b' ((meets_comp Function.injective_id heq a b).1 h)
    ((meets_comp Function.injective_id heq a' b').1 h') with h1 | h1 | h1
  · exact .inl h1
  · exact .inr h1
  · exact absurd trivial h1.1

end Flow

/-! ### Juxtaposed evolutions -/

section Clusters

variable {V : Type} [Finite V] {Q : Slab}

theorem clusterFlow_class (𝒞 : Setoid V) (X : V → Phase) (t : ℝ) {q : Quotient 𝒞} (k : ClassOf 𝒞 q) :
    Q.flow (fun k : ClassOf 𝒞 q => X k) t k = Q.clusterFlow 𝒞 X t k := by
  obtain ⟨k, rfl⟩ := k
  rfl

/-- All collisions of the juxtaposed evolutions are collisions of both partners. -/
def IsPaired (Q : Slab) (𝒞 : Setoid V) (X : V → Phase) : Prop :=
  ∀ t ∈ Ioc 0 Q.τ, ∀ a b, Scatters Q.ε (Q.clusterFlow 𝒞 X) t a b → Scatters Q.ε (Q.clusterFlow 𝒞 X) t b a

theorem IsPaired.isMutual {𝒞 : Setoid V} {X : V → Phase} (h : IsPaired Q 𝒞 X) {t : ℝ} (ht : t ≤ Q.τ) :
    IsMutual Q.ε t (Q.clusterFlow 𝒞 X) := fun s hs c d => h s ⟨hs.1, hs.2.le.trans ht⟩ c d

theorem ae_isPaired (hTR : TruncatedFlowRegular) (hε : 0 < Q.ε) (hτ : 0 < Q.τ) (𝒞 : Setoid V) :
    ∀ᵐ X ∂(phaseVolume V), IsPaired Q 𝒞 X := by
  filter_upwards [ae_contact_times hTR hε hτ 𝒞] with X hX t ht a b h
  obtain ⟨hm, hj⟩ := scatters_iff.1 h
  have hflow := fun s (_ : s ∈ Icc 0 t) => clusterFlow_class (Q := Q) 𝒞 X s (q := Quotient.mk 𝒞 a)
  have hj' : (Q.flow (fun k : ClassOf 𝒞 (Quotient.mk 𝒞 a) => X k) t ⟨a, rfl⟩).2 ≠
      leftVelocity (Q.flow fun k : ClassOf 𝒞 (Quotient.mk 𝒞 a) => X k) t ⟨a, rfl⟩ := by
    rw [hflow t ⟨ht.1.le, le_rfl⟩, leftVelocity_congr ht.1 fun s hs => hflow s ⟨hs.1, hs.2.le⟩ ⟨a, rfl⟩]
    exact hj
  obtain ⟨c, hac, hca, -⟩ := exists_of_jump hε _ ht hj'
  rw [scatters_comp Subtype.val_injective hflow] at hac hca
  have hrel : 𝒞 a c := 𝒞.symm (Quotient.exact c.2)
  rcases hX t ht a c a b (scatters_iff.1 hac).1 hm with h1 | h1 | h1
  · rw [h1.2]; exact hca
  · exact absurd h1.1 (scatters_ne hac)
  · exact absurd hrel h1.1

/-- What the kernels need from a start: the collisions have two partners, for every family of clusters in every block,
and the caps hold. -/
structure IsTypical (Q : Slab) (X : V → Phase) : Prop where
  paired : ∀ 𝒞 : Setoid V, IsPaired Q 𝒞 X
  paired_block : ∀ (B : Set V) (𝒞 : Setoid B), IsPaired Q 𝒞 fun k => X k
  cap : ∀ C : Set V, (Q.IsCluster fun k : C => X k) → Nat.card C ≤ Q.Λ
  cap_block : ∀ (B : Set V) (C : Set B), (Q.IsCluster fun k : C => X k) → Nat.card C ≤ Q.Λ

instance finite_setoid {W : Type} [Finite W] : Finite (Setoid W) :=
  Finite.of_injective (fun 𝒞 : Setoid W => fun a b => 𝒞 a b) fun _ _ h => Setoid.ext fun a b => iff_of_eq (congrFun₂ h a b)

theorem ae_isTypical (hTR : TruncatedFlowRegular) (hε : 0 < Q.ε) (hτ : 0 < Q.τ) (hΛ : 1 ≤ Q.Λ) :
    ∀ᵐ X ∂(phaseVolume V), IsTypical Q X := by
  have h1 : ∀ᵐ X ∂(phaseVolume V), ∀ 𝒞 : Setoid V, IsPaired Q 𝒞 X := ae_all_iff.2 (ae_isPaired hTR hε hτ)
  have h2 : ∀ᵐ X ∂(phaseVolume V), ∀ (B : Set V) (𝒞 : Setoid B), IsPaired Q 𝒞 fun k => X k :=
    ae_all_iff.2 fun B => ae_all_iff.2 fun 𝒞 =>
      ae_comp (ι := fun k : B => (k : V)) Subtype.val_injective (ae_isPaired hTR hε hτ 𝒞)
  have h3 : ∀ᵐ X ∂(phaseVolume V), ∀ C : Set V, NoTies Q fun k : C => X k :=
    ae_all_iff.2 fun C => ae_comp (ι := fun k : C => (k : V)) Subtype.val_injective (ae_noTies hTR hε hτ)
  have h4 : ∀ᵐ X ∂(phaseVolume V), ∀ (B : Set V) (C : Set B), NoTies Q fun k : C => X k :=
    ae_all_iff.2 fun B => ae_all_iff.2 fun C => ae_comp (ι := fun k : C => (k : V))
      (Subtype.val_injective.comp Subtype.val_injective) (ae_noTies hTR hε hτ)
  filter_upwards [h1, h2, h3, h4] with X h1 h2 h3 h4
  exact ⟨h1, h2, fun C hC => card_le_of_isCluster hε hΛ (h3 C) hC,
    fun B C hC => card_le_of_isCluster hε hΛ (h4 B C) hC⟩

end Clusters

end HardSphereFluctuations.Proofs.Kinetic.FactorialStepAux
