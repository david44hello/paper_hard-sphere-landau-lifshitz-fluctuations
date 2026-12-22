-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.SlabHistory
public import HardSphereFluctuations.Proofs.Kinetic.Expansion.Restart.Motion

@[expose] public section

/-!
# Contacts, collisions and the slab dynamics under a renaming of the labels

Contacts and collisions of labels are written without the enumeration of the labels. The dynamics of the truncated rule
commutes with a bijection of the particles for every start: a renamed motion is a motion, and motions are unique.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.RelabelAux

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter TrajectoryAux RestartAux

/-! ### Contacts without the enumeration -/

section Contacts

variable {U V : Type} [Finite U] [Finite V] {ε t : ℝ}

/-- The velocity of the label `l` just before `t`. -/
noncomputable def leftVelocity (Z : ℝ → V → Phase) (t : ℝ) (l : V) : Vec3 := limUnder (𝓝[<] t) fun s => (Z s l).2

theorem onFin_apply (Z : ℝ → V → Phase) (t : ℝ) (l : V) : onFin Z t (Finite.equivFin V l) = Z t l := by
  simp [onFin]

theorem preVelocity_onFin (Z : ℝ → V → Phase) (t : ℝ) (l : V) :
    preVelocity (onFin Z) t (Finite.equivFin V l) = leftVelocity Z t l := by
  simp only [preVelocity, leftVelocity, onFin_apply]

theorem meets_iff (Z : ℝ → V → Phase) (a b : V) :
    Meets ε Z t a b ↔ 0 < t ∧ a ≠ b ∧ norm3 (sub3 (Z t a).1 (Z t b).1) = ε ∧
      dot3 (sub3 (leftVelocity Z t a) (leftVelocity Z t b)) (sub3 (Z t a).1 (Z t b).1) < 0 := by
  simp only [Meets, IsIncomingContact, onFin_apply, preVelocity_onFin, ne_eq, EmbeddingLike.apply_eq_iff_eq]

theorem scatters_iff (Z : ℝ → V → Phase) (a b : V) :
    Scatters ε Z t a b ↔ Meets ε Z t a b ∧ (Z t a).2 ≠ leftVelocity Z t a := by
  simp only [Scatters, Meets, IsCollision, onFin_apply, preVelocity_onFin]

omit [Finite U] [Finite V] in
theorem leftVelocity_congr {Z : ℝ → V → Phase} {Y : ℝ → U → Phase} {f : U → V} (ht : 0 < t)
    (h : ∀ s ∈ Icc 0 t, ∀ l, Y s l = Z s (f l)) (l : U) : leftVelocity Y t l = leftVelocity Z t (f l) := by
  refine congrArg lim (Filter.map_congr ?_)
  filter_upwards [Ioo_mem_nhdsLT ht] with s hs
  rw [h s ⟨hs.1.le, hs.2.le⟩]

/-- Contacts are seen in each sub-family of the labels. -/
theorem meets_congr {Z : ℝ → V → Phase} {Y : ℝ → U → Phase} {f : U → V} (hf : Function.Injective f)
    (h : ∀ s ∈ Icc 0 t, ∀ l, Y s l = Z s (f l)) (a b : U) : Meets ε Y t a b ↔ Meets ε Z t (f a) (f b) := by
  rw [meets_iff, meets_iff]
  refine and_congr_right fun ht => ?_
  have hmem : t ∈ Icc 0 t := ⟨ht.le, le_rfl⟩
  rw [leftVelocity_congr ht h, leftVelocity_congr ht h, h t hmem, h t hmem, hf.ne_iff]

theorem scatters_congr {Z : ℝ → V → Phase} {Y : ℝ → U → Phase} {f : U → V} (hf : Function.Injective f)
    (h : ∀ s ∈ Icc 0 t, ∀ l, Y s l = Z s (f l)) (a b : U) : Scatters ε Y t a b ↔ Scatters ε Z t (f a) (f b) := by
  rw [scatters_iff, scatters_iff, meets_congr hf h]
  refine and_congr_right fun hc => ?_
  have ht : 0 < t := ((meets_iff _ _ _).1 hc).1
  rw [leftVelocity_congr ht h, h t ⟨ht.le, le_rfl⟩]

end Contacts

/-! ### The rule -/

section Rule

variable {V V' : Type} [Finite V] [Finite V'] {ε t : ℝ}

/-- The bijection of the numbers that belongs to a bijection of the labels. -/
noncomputable def finEquiv (e : V' ≃ V) : Fin (Nat.card V') ≃ Fin (Nat.card V) :=
  (Finite.equivFin V').symm.trans (e.trans (Finite.equivFin V))

theorem finEquiv_apply (e : V' ≃ V) (l : V') : finEquiv e (Finite.equivFin V' l) = Finite.equivFin V (e l) := by
  simp [finEquiv]

theorem equivFin_symm_finEquiv (e : V' ≃ V) (k : Fin (Nat.card V')) :
    (Finite.equivFin V).symm (finEquiv e k) = e ((Finite.equivFin V').symm k) := by
  simp [finEquiv]

theorem onFin_eq_renamed {Z : ℝ → V → Phase} {Y : ℝ → V' → Phase} (e : V' ≃ V) {s : ℝ}
    (h : ∀ l, Y s l = Z s (e l)) : onFin Y s = renamed (onFin Z) (finEquiv e) s := by
  funext k
  simp only [onFin, renamed, equivFin_symm_finEquiv, h]

/-- The collisions before `t` are symmetric in the two labels. -/
def ScattersSymm (ε : ℝ) (Z : ℝ → V → Phase) (t : ℝ) : Prop :=
  ∀ s < t, ∀ a b, Scatters ε Z s a b → Scatters ε Z s b a

theorem ScattersSymm.symmetricBefore {Z : ℝ → V → Phase} (h : ScattersSymm ε Z t) :
    SymmetricBefore ε (onFin Z) t := by
  intro s hs i j hc
  obtain ⟨a, rfl⟩ := (Finite.equivFin V).surjective i
  obtain ⟨b, rfl⟩ := (Finite.equivFin V).surjective j
  exact h s hs a b hc

/-- The rule accepts a renamed contact, if the earlier collisions are symmetric. -/
theorem accepts_congr (Q : Slab) {Z : ℝ → V → Phase} {Y : ℝ → V' → Phase} (e : V' ≃ V) (ht : 0 < t)
    (h : ∀ s ∈ Ico 0 t, ∀ l, Y s l = Z s (e l)) (hsym : ScattersSymm Q.ε Z t) (a b : V') :
    Q.Accepts Y t a b ↔ Q.Accepts Z t (e a) (e b) := by
  have hfair := slabRule_isFair Q.ε Q.τ Q.Λ Q.Γ
  have hY : ∀ s ∈ Ico 0 t, onFin Y s = renamed (onFin Z) (finEquiv e) s := fun s hs => onFin_eq_renamed e (h s hs)
  have hren := slabRule_renamed (τ := Q.τ) (Λ := Q.Λ) (Γ := Q.Γ) (finEquiv e) hsym.symmetricBefore
    (Finite.equivFin V' a) (Finite.equivFin V' b)
  rw [finEquiv_apply, finEquiv_apply] at hren
  exact (Iff.intro (hfair.causal _ _ _ t ht hY _ _)
    (hfair.causal _ _ _ t ht (fun s hs => (hY s hs).symm) _ _)).trans hren

end Rule

/-! ### The dynamics -/

section Dynamics

variable {ε τ : ℝ} {Λ Γ M N : ℕ}

theorem dynamics_of_exists {T : ℝ} {rule : CollisionRule} {z : Fin N → Phase} (h : ∃ Z, IsSphereMotion ε T rule z Z) :
    IsSphereMotion ε T rule z (sphereDynamics ε T rule N z) := by
  unfold sphereDynamics
  rw [dite_eq_left h]
  exact h.choose_spec

theorem dynamics_of_not_exists {T : ℝ} {rule : CollisionRule} {z : Fin N → Phase}
    (h : ¬ ∃ Z, IsSphereMotion ε T rule z Z) (t : ℝ) (k : Fin N) :
    sphereDynamics ε T rule N z t k = ((z k).1 + t • (z k).2, (z k).2) := by
  unfold sphereDynamics
  rw [dite_eq_right h]

/-- The dynamics of the truncated rule commutes with a renaming of the particles. -/
theorem dynamics_renamed (hε : 0 < ε) (σ : Fin M ≃ Fin N) (z : Fin N → Phase) {t : ℝ} (ht : t ∈ Icc 0 τ) (k : Fin M) :
    sphereDynamics ε τ (slabRule ε τ Λ Γ) M (fun k => z (σ k)) t k =
      sphereDynamics ε τ (slabRule ε τ Λ Γ) N z t (σ k) := by
  by_cases h : ∃ Z, IsSphereMotion ε τ (slabRule ε τ Λ Γ) z Z
  · have h1 := motion_renamed σ hε (dynamics_of_exists h)
    exact congrFun (motion_unique hε (slabRule_isFair ε τ Λ Γ) (dynamics_of_exists ⟨_, h1⟩) h1 ht) k
  · have h' : ¬ ∃ Z, IsSphereMotion ε τ (slabRule ε τ Λ Γ) (fun k => z (σ k)) Z := by
      rintro ⟨Z, hZ⟩
      have h2 := motion_renamed σ.symm hε hZ
      simp only [Equiv.apply_symm_apply] at h2
      exact h ⟨_, h2⟩
    rw [dynamics_of_not_exists h, dynamics_of_not_exists h']

/-- The slab flow commutes with a renaming of the labels. -/
theorem flow_renamed {V V' : Type} [Finite V] [Finite V'] {Q : Slab} (hε : 0 < Q.ε) (e : V' ≃ V) (X : V → Phase) {t : ℝ}
    (ht : t ∈ Icc 0 Q.τ) (l : V') : Q.flow (fun k => X (e k)) t l = Q.flow X t (e l) := by
  have h := dynamics_renamed (Λ := Q.Λ) (Γ := Q.Γ) hε (finEquiv e) (fun k => X ((Finite.equivFin V).symm k)) ht
    (Finite.equivFin V' l)
  simp only [equivFin_symm_finEquiv, finEquiv_apply] at h
  exact h

end Dynamics

/-! ### The record of a slab in terms of the flow -/

section Record

variable {V : Type} [Finite V] {m : ℕ}

theorem onFin_flow (Q : Slab) (X : V → Phase) :
    onFin (Q.flow X) = sphereDynamics Q.ε Q.τ (slabRule Q.ε Q.τ Q.Λ Q.Γ) (Nat.card V)
      (fun k => X ((Finite.equivFin V).symm k)) := by
  funext t k
  simp [onFin, Slab.flow]

theorem localTime_mem {τ : ℝ} (hτ : 0 < τ) (i : ℕ) (t : ℝ) : localTime τ i t ∈ Icc 0 τ :=
  ⟨le_max_left _ _, max_le hτ.le (min_le_left _ _)⟩

open Classical in
/-- The record of a slab, written with the flow and the collisions of labels. -/
theorem slabRecord_eq (Q : Slab) (O : Observation m) (i : ℕ) (X : V → Phase) (l : V) :
    slabRecord Q O i X l = (fun k => Q.flow X (localTime Q.τ i (O.times k)) l,
      ⨆ t : Icc (0 : ℝ) Q.τ, norm3 (Q.flow X t l).2,
      if ∃ s ∈ Ioc (localTime Q.τ i O.start) (localTime Q.τ i O.stop), ∃ a, Scatters Q.ε (Q.flow X) s l a
        then 1 else 0) := by
  have h : ∀ s, (∃ a, Scatters Q.ε (Q.flow X) s l a) ↔
      ∃ j, IsCollision Q.ε (onFin (Q.flow X)) s (Finite.equivFin V l) j := fun s =>
    (Finite.equivFin V).exists_congr fun a => Iff.rfl
  simp only [h, onFin_flow]
  rfl

end Record

end HardSphereFluctuations.Proofs.Kinetic.RelabelAux
