-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.SlabIdentity.Layers

@[expose] public section

/-!
# Summation over the unreached particles

A partition of `S ⊕ U` into clusters together with a set of clusters that contains all roots is the same as a set
`J ⊆ U`, a partition of `S ⊕ J` and a partition of the other labels. The sum over the last partition is one by
[O, (4.2)].
-/

namespace HardSphereFluctuations.Proofs.Kinetic.SlabIdentityAux

open scoped BigOperators ENNReal NNReal Topology
open Set Function

/-! ### Partitions of a disjoint union -/

section Glue

variable {A B V : Type} (e : A ⊕ B ≃ V)

/-- The partition of `V` with the classes of `r` and of `r'`. -/
def glued (r : Setoid A) (r' : Setoid B) : Setoid V :=
  Setoid.ker fun v => Sum.map (Quotient.mk r) (Quotient.mk r') (e.symm v)

/-- No class of `𝒞` meets both parts. -/
def IsSplit (𝒞 : Setoid V) : Prop := ∀ a b, ¬ 𝒞 (e (.inl a)) (e (.inr b))

variable {e}

theorem glued_iff {r : Setoid A} {r' : Setoid B} {v v' : V} : glued e r r' v v' ↔
    Sum.map (Quotient.mk r) (Quotient.mk r') (e.symm v) = Sum.map (Quotient.mk r) (Quotient.mk r') (e.symm v') := Iff.rfl

theorem isSplit_glued (r : Setoid A) (r' : Setoid B) : IsSplit e (glued e r r') := fun a b h => by
  simp [glued_iff] at h

theorem comap_inl_glued (r : Setoid A) (r' : Setoid B) : (glued e r r').comap (fun a => e (.inl a)) = r := by
  ext a a'
  rw [Setoid.comap_rel, glued_iff]
  simp only [Equiv.symm_apply_apply, Sum.map_inl, Sum.inl.injEq, mk_eq_iff]

theorem comap_inr_glued (r : Setoid A) (r' : Setoid B) : (glued e r r').comap (fun b => e (.inr b)) = r' := by
  ext a a'
  rw [Setoid.comap_rel, glued_iff]
  simp only [Equiv.symm_apply_apply, Sum.map_inr, Sum.inr.injEq, mk_eq_iff]

theorem glued_comap {𝒞 : Setoid V} (h : IsSplit e 𝒞) :
    glued e (𝒞.comap fun a => e (.inl a)) (𝒞.comap fun b => e (.inr b)) = 𝒞 := by
  ext v v'
  obtain ⟨v, rfl⟩ := e.surjective v
  obtain ⟨v', rfl⟩ := e.surjective v'
  rw [glued_iff]
  rcases v with a | b <;> rcases v' with a' | b'
  · simp only [Equiv.symm_apply_apply, Sum.map_inl, Sum.inl.injEq, mk_eq_iff, Setoid.comap_rel]
  · simpa using h a b'
  · simpa using fun hc => h a' b (𝒞.symm hc)
  · simp only [Equiv.symm_apply_apply, Sum.map_inr, Sum.inr.injEq, mk_eq_iff, Setoid.comap_rel]

theorem sum_split [Finite A] [Finite B] {F : Setoid V → ℝ} (h0 : ∀ 𝒞, ¬ IsSplit e 𝒞 → F 𝒞 = 0) :
    ∑ᶠ 𝒞, F 𝒞 = ∑ᶠ r, ∑ᶠ r', F (glued e r r') := by
  have := fun V [Finite V] => finite_setoid V
  have hinj : Injective fun p : Σ _ : Setoid A, Setoid B => glued e p.1 p.2 := by
    rintro ⟨r, r'⟩ ⟨s, s'⟩ h
    simp only at h
    obtain rfl : r = s := by rw [← comap_inl_glued (e := e) r r', h, comap_inl_glued]
    obtain rfl : r' = s' := by rw [← comap_inr_glued (e := e) r r', h, comap_inr_glued]
    rfl
  rw [finsum_injective hinj fun 𝒞 h𝒞 => h0 𝒞 fun h => h𝒞 ⟨⟨_, _⟩, glued_comap h⟩, finsum_sigma_type]

theorem isSaturated_inl {𝒞 : Setoid V} (h : IsSplit e 𝒞) : IsSaturated 𝒞 fun a => e (.inl a) := fun a v hv => by
  obtain ⟨v, rfl⟩ := e.surjective v
  rcases v with a' | b
  · exact ⟨a', rfl⟩
  · exact absurd hv (h a b)

theorem isSaturated_inr {𝒞 : Setoid V} (h : IsSplit e 𝒞) : IsSaturated 𝒞 fun b => e (.inr b) := fun b v hv => by
  obtain ⟨v, rfl⟩ := e.surjective v
  rcases v with a | b'
  · exact absurd (𝒞.symm hv) (h a b)
  · exact ⟨b', rfl⟩

theorem inl_injective : Injective fun a => e (.inl a) := e.injective.comp Sum.inl_injective

theorem inr_injective : Injective fun b => e (.inr b) := e.injective.comp Sum.inr_injective

/-- The classes in the first part. -/
def firstPart (e : A ⊕ B ≃ V) (𝒞 : Setoid V) : Set (Quotient 𝒞) := {q | ∃ a, Quotient.mk 𝒞 (e (.inl a)) = q}

theorem mk_inr_notMem {𝒞 : Setoid V} (h : IsSplit e 𝒞) (b : B) : Quotient.mk 𝒞 (e (.inr b)) ∉ firstPart e 𝒞 :=
  fun ⟨a, ha⟩ => h a b (mk_eq_iff.1 ha)

theorem exists_of_notMem {𝒞 : Setoid V} {q : Quotient 𝒞} (h : q ∉ firstPart e 𝒞) :
    ∃ b, Quotient.mk 𝒞 (e (.inr b)) = q := by
  induction q using Quotient.inductionOn with | _ v
  obtain ⟨v, rfl⟩ := e.surjective v
  rcases v with a | b
  · exact absurd ⟨a, rfl⟩ h
  · exact ⟨b, rfl⟩

end Glue

/-! ### The factors of a split partition -/

section Factors

variable {A B V : Type} [Finite A] [Finite B] [Finite V] {e : A ⊕ B ≃ V} {Q : Slab} {𝒞 : Setoid V} {X : V → Phase}

theorem allClusters_split (hε : 0 < Q.ε) (h : IsSplit e 𝒞) : AllClusters Q 𝒞 X ↔
    AllClusters Q (𝒞.comap fun a => e (.inl a)) (fun a => X (e (.inl a))) ∧
      AllClusters Q (𝒞.comap fun b => e (.inr b)) fun b => X (e (.inr b)) := by
  constructor
  · refine fun hcl => ⟨fun q => ?_, fun q => ?_⟩
    · induction q using Quotient.inductionOn with | _ a
      exact (isCluster_restrict hε inl_injective (isSaturated_inl h) X a).2 (hcl _)
    · induction q using Quotient.inductionOn with | _ b
      exact (isCluster_restrict hε inr_injective (isSaturated_inr h) X b).2 (hcl _)
  · rintro ⟨h1, h2⟩ q
    induction q using Quotient.inductionOn with | _ v
    obtain ⟨v, rfl⟩ := e.surjective v
    rcases v with a | b
    · exact (isCluster_restrict hε inl_injective (isSaturated_inl h) X a).1 (h1 _)
    · exact (isCluster_restrict hε inr_injective (isSaturated_inr h) X b).1 (h2 _)

omit [Finite A] in
theorem compat_split (hε : 0 < Q.ε) (h : IsSplit e 𝒞) (hX : IsInternal Q 𝒞 X) :
    compat (Q.Clash 𝒞 X) (firstPart e 𝒞)ᶜ =
      compat (Q.Clash (𝒞.comap fun b => e (.inr b)) fun b => X (e (.inr b))) univ := by
  classical
  have key : (∀ x ∈ (firstPart e 𝒞)ᶜ, ∀ y ∈ (firstPart e 𝒞)ᶜ, x ≠ y → ¬ Q.Clash 𝒞 X x y) ↔
      ∀ x ∈ (univ : Set (Quotient (𝒞.comap fun b => e (.inr b)))), ∀ y ∈ univ, x ≠ y →
        ¬ Q.Clash (𝒞.comap fun b => e (.inr b)) (fun b => X (e (.inr b))) x y := by
    constructor
    · intro hall x _ y _ hxy
      induction x using Quotient.inductionOn with | _ b
      induction y using Quotient.inductionOn with | _ b'
      rw [clash_restrict hε inr_injective (isSaturated_inr h) hX]
      exact hall _ (mk_inr_notMem h b) _ (mk_inr_notMem h b') fun heq => hxy (mk_comap_eq_iff.2 heq)
    · intro hall x hx y hy hxy
      obtain ⟨b, rfl⟩ := exists_of_notMem hx
      obtain ⟨b', rfl⟩ := exists_of_notMem hy
      rw [← clash_restrict hε inr_injective (isSaturated_inr h) hX]
      exact hall _ (mem_univ _) _ (mem_univ _) fun heq =>
        hxy ((mk_comap_eq_iff (f := fun b => e (.inr b))).1 heq)
  unfold compat
  simp only [key]

end Factors

/-! ### The sum over the partitions of one part -/

section Autonomous

variable {V : Type} [Finite V] {Q : Slab}

open Classical in
/-- By [O, (4.2)] only the autonomous partition contributes. -/
theorem sum_autonomous {X : V → Phase} {𝒞₀ : Setoid V} (h : Q.IsAutonomous 𝒞₀ X)
    (huniq : ∀ 𝒞, Q.IsAutonomous 𝒞 X → 𝒞 = 𝒞₀) (H : Setoid V → ℝ) :
    ∑ᶠ 𝒞, (if AllClusters Q 𝒞 X then H 𝒞 * (compat (Q.Clash 𝒞 X) univ : ℝ) else 0) = H 𝒞₀ := by
  have hterm : ∀ 𝒞, (if AllClusters Q 𝒞 X then H 𝒞 * (compat (Q.Clash 𝒞 X) univ : ℝ) else 0) =
      if Q.IsAutonomous 𝒞 X then H 𝒞 else 0 := fun 𝒞 => by
    have hc : (∀ x ∈ (univ : Set (Quotient 𝒞)), ∀ y ∈ univ, x ≠ y → ¬ Q.Clash 𝒞 X x y) ↔ ∀ q q', ¬ Q.Clash 𝒞 X q q' :=
      ⟨fun hall q q' hq => hall q (mem_univ _) q' (mem_univ _) hq.1 hq, fun hall q _ q' _ _ => hall q q'⟩
    have hA : Q.IsAutonomous 𝒞 X ↔ AllClusters Q 𝒞 X ∧ ∀ q q', ¬ Q.Clash 𝒞 X q q' := Iff.rfl
    simp only [compat, hc, hA]
    split_ifs <;> simp_all
  simp only [hterm]
  rw [finsum_eq_single _ 𝒞₀ fun 𝒞 hne => ite_eq_right fun hA => hne (huniq 𝒞 hA), ite_eq_left h]

end Autonomous

/-! ### Reached labels -/

section Reached

variable {S U : Type}

/-- The labels as the roots, the reached labels `J`, and the other labels. -/
noncomputable def splitEquiv (S : Type) (J : Set U) : (S ⊕ J) ⊕ (Jᶜ : Set U) ≃ S ⊕ U :=
  open Classical in (Equiv.sumAssoc S J (Jᶜ : Set U)).trans (Equiv.sumCongr (Equiv.refl S) (Equiv.Set.sumCompl J))

theorem splitEquiv_inl (J : Set U) (k : S ⊕ J) : splitEquiv S J (.inl k) = Sum.map id Subtype.val k := by
  classical
  rcases k with a | u <;> simp [splitEquiv]

theorem splitEquiv_inr (J : Set U) (u : (Jᶜ : Set U)) : splitEquiv S J (.inr u) = .inr u.1 := by
  classical
  simp [splitEquiv]

variable (𝒞 : Setoid (S ⊕ U))

/-- The labels in the clusters of `I`. -/
def labelsOf (I : Set (Quotient 𝒞)) : Set U := {u | Quotient.mk 𝒞 (.inr u) ∈ I}

variable {𝒞}

theorem isSplit_labelsOf {I : Set (Quotient 𝒞)} (hI : {q | IsRoot 𝒞 q} ⊆ I) : IsSplit (splitEquiv S (labelsOf 𝒞 I)) 𝒞 := by
  intro k u h
  rw [splitEquiv_inl, splitEquiv_inr, ← mk_eq_iff] at h
  refine u.2 (show Quotient.mk 𝒞 (.inr u.1) ∈ I from h ▸ ?_)
  rcases k with a | u'
  · exact hI ⟨a, rfl⟩
  · exact u'.2

theorem firstPart_labelsOf {I : Set (Quotient 𝒞)} (hI : {q | IsRoot 𝒞 q} ⊆ I) :
    firstPart (splitEquiv S (labelsOf 𝒞 I)) 𝒞 = I := by
  ext q
  constructor
  · rintro ⟨k, rfl⟩
    rw [splitEquiv_inl]
    rcases k with a | u
    · exact hI ⟨a, rfl⟩
    · exact u.2
  · intro hq
    induction q using Quotient.inductionOn with | _ v
    rcases v with a | u
    · exact ⟨.inl a, by rw [splitEquiv_inl]; rfl⟩
    · exact ⟨.inr ⟨u, hq⟩, by rw [splitEquiv_inl]; rfl⟩

theorem root_mem_firstPart (J : Set U) : {q | IsRoot 𝒞 q} ⊆ firstPart (splitEquiv S J) 𝒞 := by
  rintro _ ⟨a, rfl⟩
  exact ⟨.inl a, by rw [splitEquiv_inl]; rfl⟩

theorem labelsOf_firstPart {J : Set U} (h : IsSplit (splitEquiv S J) 𝒞) : labelsOf 𝒞 (firstPart (splitEquiv S J) 𝒞) = J := by
  ext u
  constructor
  · intro hu
    by_contra huJ
    refine mk_inr_notMem h ⟨u, huJ⟩ ?_
    rw [splitEquiv_inr]
    exact hu
  · exact fun hu => ⟨.inr ⟨u, hu⟩, by rw [splitEquiv_inl]; rfl⟩

open Classical in
/-- Sets of clusters that contain the roots, as sets of labels. -/
theorem sum_reached [Finite S] [Finite U] (G : Set (Quotient 𝒞) → ℝ) :
    ∑ᶠ I : Set (Quotient 𝒞), (if {q | IsRoot 𝒞 q} ⊆ I then G I else 0) =
      ∑ᶠ J : Set U, if IsSplit (splitEquiv S J) 𝒞 then G (firstPart (splitEquiv S J) 𝒞) else 0 := by
  have hinj : Injective fun I : {I : Set (Quotient 𝒞) // {q | IsRoot 𝒞 q} ⊆ I} => labelsOf 𝒞 I.1 := fun I I' h => by
    simp only at h
    exact Subtype.ext (by rw [← firstPart_labelsOf I.2, ← firstPart_labelsOf I'.2, h])
  rw [finsum_injective (g := fun I : {I : Set (Quotient 𝒞) // {q | IsRoot 𝒞 q} ⊆ I} => I.1) Subtype.val_injective,
    finsum_injective hinj]
  · refine finsum_congr fun I => ?_
    rw [ite_eq_left I.2, ite_eq_left (isSplit_labelsOf I.2), firstPart_labelsOf I.2]
  · exact fun J hJ => ite_eq_right fun h => hJ ⟨⟨_, root_mem_firstPart J⟩, labelsOf_firstPart h⟩
  · exact fun I hI => ite_eq_right fun h => hI ⟨⟨I, h⟩, rfl⟩

end Reached

/-! ### The resummation -/

section Resum

variable {S U : Type} [Finite S] [Finite U] {Q : Slab} {m : ℕ}

/-- A number that only depends on a relation and a set of roots up to a bijection of the vertices. -/
def IsInvariant (T : ∀ (W : Type) [Finite W], (W → W → Prop) → (W → Prop) → ℤ) : Prop :=
  ∀ (W W' : Type) [Finite W] [Finite W'] (e : W ≃ W') (a : W → W → Prop) (a' : W' → W' → Prop) (root : W → Prop)
    (root' : W' → Prop), (∀ x y, a x y ↔ a' (e x) (e y)) → (∀ x, root x ↔ root' (e x)) → T W a root = T W' a' root'

theorem invariant_split (hε : 0 < Q.ε) {T : ∀ (W : Type) [Finite W], (W → W → Prop) → (W → Prop) → ℤ}
    (hT : IsInvariant T) {J : Set U} {𝒞 : Setoid (S ⊕ U)} (h : IsSplit (splitEquiv S J) 𝒞) {X : S ⊕ U → Phase}
    (hX : IsInternal Q 𝒞 X) :
    T (firstPart (splitEquiv S J) 𝒞) (fun q q' => Q.Clash 𝒞 X q.1 q'.1) (fun q => IsRoot 𝒞 q.1) =
      T (Quotient (𝒞.comap fun k => splitEquiv S J (.inl k)))
        (Q.Clash (𝒞.comap fun k => splitEquiv S J (.inl k)) fun k => X (splitEquiv S J (.inl k)))
        (IsRoot (𝒞.comap fun k => splitEquiv S J (.inl k))) := by
  refine (hT _ _ (quotientEquiv 𝒞 (fun k => splitEquiv S J (.inl k)) (· ∈ firstPart (splitEquiv S J) 𝒞)
    (fun k => ⟨k, rfl⟩) fun q hq => hq) _ _ _ _ (fun q q' => ?_) fun q => ?_).symm
  · induction q using Quotient.inductionOn with | _ k
    induction q' using Quotient.inductionOn with | _ k'
    exact clash_restrict hε inl_injective (isSaturated_inl h) hX k k'
  · induction q using Quotient.inductionOn with | _ k
    change _ ↔ IsRoot 𝒞 (Quotient.mk 𝒞 (splitEquiv S J (.inl k)))
    refine exists_congr fun a => ?_
    rw [mk_comap_eq_iff, splitEquiv_inl J (.inl a)]
    rfl

open Classical in
/-- The sum over the partitions of all labels and the reached sets of clusters. -/
theorem resum (hε : 0 < Q.ε) (hτ : 0 < Q.τ) (O : Observation m) (i : ℕ)
    {T : ∀ (W : Type) [Finite W], (W → W → Prop) → (W → Prop) → ℤ} (hT : IsInvariant T) (H : (S → Marked m) → ℝ)
    {X : S ⊕ U → Marked m} (hX : ∀ 𝒞, IsInternal Q 𝒞 fun l => (X l).1)
    (hA : ∀ J : Set U, ∃ 𝒞₀ : Setoid (Jᶜ : Set U), Q.IsAutonomous 𝒞₀ (fun u => (X (splitEquiv S J (.inr u))).1) ∧
      ∀ 𝒞, Q.IsAutonomous 𝒞 (fun u => (X (splitEquiv S J (.inr u))).1) → 𝒞 = 𝒞₀) :
    ∑ᶠ 𝒞 : Setoid (S ⊕ U), (if AllClusters Q 𝒞 (fun l => (X l).1) then
        H (fun a => clusterEvolve Q O i 𝒞 X (.inl a)) *
          ((∑ᶠ I : Set (Quotient 𝒞), if {q | IsRoot 𝒞 q} ⊆ I then
            T I (fun q q' => Q.Clash 𝒞 (fun l => (X l).1) q.1 q'.1) (fun q => IsRoot 𝒞 q.1) *
              compat (Q.Clash 𝒞 fun l => (X l).1) Iᶜ else 0 : ℤ) : ℝ) else 0) =
      ∑ᶠ J : Set U, ∑ᶠ r : Setoid (S ⊕ J), if AllClusters Q r (fun k => (X (splitEquiv S J (.inl k))).1) then
        H (fun a => clusterEvolve Q O i r (fun k => X (splitEquiv S J (.inl k))) (.inl a)) *
          (T (Quotient r) (Q.Clash r fun k => (X (splitEquiv S J (.inl k))).1) (IsRoot r) : ℝ) else 0 := by
  have := fun V [Finite V] => finite_setoid V
  let x : S ⊕ U → Phase := fun l => (X l).1
  let G : Setoid (S ⊕ U) → Set U → ℝ := fun 𝒞 J => if IsSplit (splitEquiv S J) 𝒞 then
    (if AllClusters Q 𝒞 x then H (fun a => clusterEvolve Q O i 𝒞 X (.inl a)) *
      ((T (firstPart (splitEquiv S J) 𝒞) (fun q q' => Q.Clash 𝒞 x q.1 q'.1) (fun q => IsRoot 𝒞 q.1) : ℝ) *
        (compat (Q.Clash 𝒞 x) (firstPart (splitEquiv S J) 𝒞)ᶜ : ℝ)) else 0) else 0
  have h1 : ∀ 𝒞 : Setoid (S ⊕ U), (if AllClusters Q 𝒞 x then H (fun a => clusterEvolve Q O i 𝒞 X (.inl a)) *
      ((∑ᶠ I : Set (Quotient 𝒞), if {q | IsRoot 𝒞 q} ⊆ I then
        T I (fun q q' => Q.Clash 𝒞 x q.1 q'.1) (fun q => IsRoot 𝒞 q.1) * compat (Q.Clash 𝒞 x) Iᶜ else 0 : ℤ) : ℝ)
        else 0) = ∑ᶠ J, G 𝒞 J := fun 𝒞 => by
    by_cases hcl : AllClusters Q 𝒞 x
    · simp only [G, ite_eq_left hcl, cast_finsum, Int.cast_ite, Int.cast_mul, Int.cast_zero]
      rw [mul_finsum_type]
      refine Eq.trans (finsum_congr fun I => ?_) (sum_reached fun I => H (fun a => clusterEvolve Q O i 𝒞 X (.inl a)) *
        ((T I (fun q q' => Q.Clash 𝒞 x q.1 q'.1) (fun q => IsRoot 𝒞 q.1) : ℝ) * (compat (Q.Clash 𝒞 x) Iᶜ : ℝ)))
      rw [mul_ite, mul_zero]
    · simp only [G, ite_eq_right hcl, ite_self, finsum_zero]
  have h2 : ∀ (J : Set U) (r : Setoid (S ⊕ J)) (r' : Setoid (Jᶜ : Set U)), G (glued (splitEquiv S J) r r') J =
      if AllClusters Q r' (fun u => x (splitEquiv S J (.inr u))) then
        (if AllClusters Q r (fun k => x (splitEquiv S J (.inl k))) then
          H (fun a => clusterEvolve Q O i r (fun k => X (splitEquiv S J (.inl k))) (.inl a)) *
            (T (Quotient r) (Q.Clash r fun k => x (splitEquiv S J (.inl k))) (IsRoot r) : ℝ) else 0) *
          (compat (Q.Clash r' fun u => x (splitEquiv S J (.inr u))) univ : ℝ) else 0 := fun J r r' => by
    have hs := isSplit_glued (e := splitEquiv S J) r r'
    have hev : ∀ a : S, clusterEvolve Q O i (glued (splitEquiv S J) r r') X (.inl a) =
        clusterEvolve Q O i r (fun k => X (splitEquiv S J (.inl k))) (.inl a) := fun a => by
      have h := clusterEvolve_restrict hε hτ inl_injective (isSaturated_inl hs) O i X (.inl a)
      rw [comap_inl_glued] at h
      rw [h, splitEquiv_inl]
      rfl
    have hall := allClusters_split hε hs (X := x)
    have hc := compat_split hε hs (hX _)
    have ht := invariant_split hε hT hs (hX _)
    rw [comap_inl_glued] at ht hall
    rw [comap_inr_glued] at hc hall
    simp only [G, ite_eq_left hs, hev, hall]
    rw [ht, hc]
    by_cases hr : AllClusters Q r fun k => x (splitEquiv S J (.inl k))
    · by_cases hr' : AllClusters Q r' fun u => x (splitEquiv S J (.inr u))
      · rw [ite_eq_left ⟨hr, hr'⟩, ite_eq_left hr, ite_eq_left hr', mul_assoc]
      · rw [ite_eq_right fun h => hr' h.2, ite_eq_right hr']
    · rw [ite_eq_right fun h => hr h.1, ite_eq_right hr, zero_mul, ite_self]
  calc _ = ∑ᶠ 𝒞, ∑ᶠ J, G 𝒞 J := finsum_congr h1
    _ = ∑ᶠ J, ∑ᶠ 𝒞, G 𝒞 J := finsum_comm_type G
    _ = _ := finsum_congr fun J => by
      obtain ⟨𝒞₀, h0, huniq⟩ := hA J
      refine (sum_split (e := splitEquiv S J) (F := fun 𝒞 => G 𝒞 J) fun 𝒞 h => ite_eq_right h).trans ?_
      exact finsum_congr fun r => (finsum_congr fun r' => h2 J r r').trans (sum_autonomous h0 huniq fun _ => _)

end Resum

end HardSphereFluctuations.Proofs.Kinetic.SlabIdentityAux
