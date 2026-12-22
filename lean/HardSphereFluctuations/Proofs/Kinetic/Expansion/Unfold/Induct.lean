-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.Unfold.Values

@[expose] public section

/-!
# The majorant as a sum over chronicles

By induction on the slabs, the majorant at the interface `i` with the roots `V` and the components `π` is at most the
sum over all chronicles with these roots and components, in which every root comes from below. The number of fresh labels
in each slab is bounded, so the caps for the number of lines hold automatically.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.UnfoldAux

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

/-! ### Sums -/

section Sums

theorem tsum_le_tsum_of_injOn {α β : Type*} {f : α → ℝ≥0∞} {h : β → ℝ≥0∞} (φ : α → β)
    (hφ : ∀ a b, f a ≠ 0 → f b ≠ 0 → φ a = φ b → a = b) (hle : ∀ a, f a ≠ 0 → f a ≤ h (φ a)) :
    ∑' a, f a ≤ ∑' b, h b := by
  rw [← tsum_subtype_support f]
  calc ∑' a : Function.support f, f a ≤ ∑' a : Function.support f, h (φ a) :=
        ENNReal.tsum_le_tsum fun a => hle a a.2
    _ ≤ ∑' b, h b := ENNReal.tsum_comp_le_tsum_of_injective (f := fun a : Function.support f => φ a)
        (fun a b hab => Subtype.ext (hφ a b a.2 b.2 hab)) h

instance {Λ : Type} [Finite Λ] {i : ℕ} : Countable (Chron Λ i) := by
  refine Function.Injective.countable
    (f := fun x : Chron Λ i => ((x.birth, x.contacts, fun a b => x.block a b) :
      (Λ → ℕ) × (Fin i → List (Λ × Λ × Bool)) × (Λ → Λ → Prop))) fun x y h => ?_
  simp only [Prod.mk.injEq] at h
  refine Chron.ext h.1 h.2.1 ?_
  ext a b
  exact iff_of_eq (congrFun (congrFun h.2.2 a) b)

variable {V : Type} {i : ℕ}

/-- The weight of the numbers of the fresh lines. -/
noncomputable def lineWeight (ε : ℝ) (n : Fin i → ℕ) : ℝ≥0∞ :=
  ∏ k, ENNReal.ofReal (activity ε ^ n k / (n k).factorial)

theorem lineWeight_succ (ε : ℝ) (n : Fin (i + 1) → ℕ) : lineWeight ε n =
    ENNReal.ofReal (activity ε ^ n (Fin.last i) / (n (Fin.last i)).factorial) *
      lineWeight ε fun k : Fin i => n k.castSucc := by
  unfold lineWeight
  rw [Fin.prod_univ_castSucc, mul_comm]

open Classical in
/-- The sum of the values over the chronicles with the property `P`. -/
noncomputable def chronSum (V : Type) [Finite V] (i : ℕ) (ε τ u w : ℝ) (g : ℕ → Phase → ℝ)
    (c : ∀ h : ℕ, (Fin h → Phase) → ℝ) (mk : V → Bool) (P : ∀ n : Fin i → ℕ, Chron (Lines V n) i → Prop)
    (ψ : (V → Phase × ℝ × ℝ) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' n : Fin i → ℕ, lineWeight ε n *
    ∑' x : Chron (Lines V n) i, if P n x then value ε τ u w g c x Sum.inl mk ψ else 0

/-- All conditions hold, and every root comes from below. -/
def IsDependent (ε : ℝ) (Γ L r : ℕ) (mk : V → Bool) (π : Setoid V) (n : Fin i → ℕ) (x : Chron (Lines V n) i) : Prop :=
  Good ε Γ L r Sum.inl (lastOf V n) (markOf mk n) π x ∧ ∀ v, IsOld x (markOf mk n) i (.inl v)

/-- All conditions hold, and the roots in `I` are those that start at the interface. -/
def IsTyped (ε : ℝ) (Γ L r : ℕ) (mk : V → Bool) (π : Setoid V) (I : Set V) (n : Fin i → ℕ) (x : Chron (Lines V n) i) :
    Prop :=
  Good ε Γ L r Sum.inl (lastOf V n) (markOf mk n) π x ∧ ∀ v, v ∈ I ↔ ¬ IsOld x (markOf mk n) i (.inl v)

theorem lastOf_le (n : Fin i → ℕ) (l : Lines V n) : lastOf V n l ≤ i := by
  rcases l with l | l
  · exact le_rfl
  · exact l.1.2.le

/-- The splitting of the numbers of the fresh lines. -/
theorem tsum_fresh (f : ℕ → (Fin i → ℕ) → ℝ≥0∞) :
    ∑' n : Fin (i + 1) → ℕ, f (n (Fin.last i)) (fun k => n k.castSucc) = ∑' j, ∑' n, f j n := by
  have hbij : Function.Bijective fun n : Fin (i + 1) → ℕ => (n (Fin.last i), fun k : Fin i => n k.castSucc) := by
    constructor
    · intro n n' h
      simp only [Prod.mk.injEq] at h
      funext k
      induction k using Fin.lastCases with
      | last => exact h.1
      | cast k => exact congrFun h.2 k
    · rintro ⟨j, n⟩
      refine ⟨Fin.snoc (α := fun _ => ℕ) n j, ?_⟩
      simp only [Fin.snoc_last, Fin.snoc_castSucc]
  rw [← ENNReal.tsum_prod]
  exact (Equiv.ofBijective _ hbij).tsum_eq fun p => f p.1 p.2

end Sums

/-! ### The caps -/

section Caps

variable {ε : ℝ} {L i r : ℕ}

theorem rootCap_eq (hi : i < L) : rootCap ε L i = rootCap ε L (i + 1) ^ 900 := by
  unfold rootCap
  rw [← pow_mul, ← pow_succ]
  congr 2
  omega

theorem sizeCap_eq : sizeCap ε L i = rootCap ε L i ^ 30 := by
  unfold sizeCap rootCap
  rw [← pow_mul, mul_comm]

/-- The number of all labels of a slab is below the next cap. -/
theorem card_labels_le {T : ℝ} {Γ s j : ℕ} (hlog : 2 ≤ ⌈|Real.log ε|⌉₊) (hi : i < L) (hr : 1 ≤ r)
    (hs : s + r ≤ rootCap ε L (i + 1)) (hj : j ≤ (slabOf ε T Γ L i).freshBound s) : s + j + r ≤ rootCap ε L i := by
  rw [rootCap_eq hi]
  have hA : 2 ≤ rootCap ε L (i + 1) := two_le_pow_cap hlog (by positivity)
  have hj' : j ≤ (s + 1) * (sizeCap ε L (i + 1) / 2 - 1) * sizeCap ε L (i + 1) := hj
  rw [sizeCap_eq] at hj'
  set A := rootCap ε L (i + 1)
  have h1 : j ≤ A * A ^ 30 * A ^ 30 := by
    refine hj'.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) ?_))
    exact (Nat.sub_le _ _).trans (Nat.div_le_self _ _)
  have h2 : A * A ^ 30 * A ^ 30 = A ^ 61 := by ring
  have h3 : A ≤ A ^ 61 := Nat.le_self_pow (by norm_num) A
  have h4 : 2 * A ^ 61 ≤ A ^ 62 := by
    rw [pow_succ A 61, mul_comm]
    exact Nat.mul_le_mul_left _ hA
  have h5 : ∀ m, 62 ≤ m → A ^ 62 ≤ A ^ m := fun m hm => Nat.pow_le_pow_right (by omega) hm
  refine le_trans ?_ (h5 _ (by norm_num))
  omega

end Caps

/-! ### Time zero -/

section Base

variable {V : Type} [Finite V] {ε τ u w : ℝ} {g : ℕ → Phase → ℝ} {c : ∀ h : ℕ, (Fin h → Phase) → ℝ}

/-- The chronicle without slabs. -/
def baseChron (π : Setoid V) (n : Fin 0 → ℕ) : Chron (Lines V n) 0 where
  birth _ := 0
  contacts k := k.elim0
  block := extendBlock Sum.inl_injective π

omit [Finite V] in
theorem base_surj (n : Fin 0 → ℕ) (l : Lines V n) : ∃ v : V, .inl v = l := by
  rcases l with v | ⟨k, _⟩
  · exact ⟨v, rfl⟩
  · exact k.elim0

/-- Without slabs, the lines are the roots. -/
noncomputable def baseEquiv (V : Type) (n : Fin 0 → ℕ) : V ≃ Lines V n :=
  Equiv.ofBijective Sum.inl ⟨Sum.inl_injective, base_surj n⟩

omit [Finite V] in
theorem isDependent_base {Γ L r : ℕ} {mk : V → Bool} {π : Setoid V} (h : ¬ ∃ l, mk l = false ∧ IsAlone π l)
    (n : Fin 0 → ℕ) : IsDependent ε Γ L r mk π n (baseChron π n) := by
  refine ⟨⟨fun l => Nat.zero_le _, fun _ _ => rfl, fun _ _ => rfl, fun k => k.elim0, fun v w => ?_, fun l => ?_⟩,
    fun v => Or.inr ⟨rfl, ?_⟩⟩
  · constructor
    · intro hvw
      exact .rel _ _ (Or.inl ((extendBlock_range Sum.inl_injective π v w).2 hvw))
    · intro hvw
      have key : ∀ p q, Linked (baseChron π n) p q → (baseChron π n).block p q := by
        intro p q hpq
        induction hpq with
        | rel p q h =>
          rcases h with h | ⟨k, _⟩
          · exact h
          · exact k.elim0
        | refl p => exact Setoid.refl' _ p
        | symm p q _ ih => exact Setoid.symm' _ ih
        | trans p q s _ _ ih1 ih2 => exact Setoid.trans' _ ih1 ih2
      exact (extendBlock_range Sum.inl_injective π v w).1 (key _ _ hvw)
  · obtain ⟨v, rfl⟩ := base_surj n l
    exact ⟨v, .refl _⟩
  · by_cases hv : mk v = true
    · exact Or.inr hv
    · left
      intro hal
      exact h ⟨v, by simpa using hv, (isAlone_extendBlock Sum.inl_injective π v).1 hal⟩

theorem value_base (hc : ∀ h (σ : Equiv.Perm (Fin h)) z, c h (z ∘ σ) = c h z) (mk : V → Bool) (π : Setoid V)
    (n : Fin 0 → ℕ) (ψ : (V → Phase × ℝ × ℝ) → ℝ≥0∞) :
    ∫⁻ z, ENNReal.ofReal |blockDensity (fun _ => g 0) c π z| *
        ψ (dropSpeeds mk fun l => (z l, norm3 (z l).2, 0)) ∂(phaseVolume V) =
      value ε τ u w g c (baseChron π n) Sum.inl mk ψ := by
  classical
  rw [← lintegral_relabel (baseEquiv V n)]
  refine lintegral_congr fun z => ?_
  have hdens := blockDensity_extend (A := Empty) ((Equiv.emptySum Empty _).trans (baseEquiv V n)) π hc
    (fun _ => g 0) z
  rw [finprod_of_isEmpty, one_mul] at hdens
  have hreal : Realized ε τ (baseChron π n) z := by
    refine ⟨trivial, List.Pairwise.nil, List.Forall₂.nil⟩
  have hrec : ∀ v, record ε τ u w (baseChron π n) z (.inl v) = (z (.inl v), norm3 (z (.inl v)).2, 0) := by
    intro v
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · exact flightAt_starts (i := 0) rfl
    · simp [record, timeline, runTimes]
  rw [ite_eq_left hreal]
  simp only [hrec]
  congr 3
  exact hdens.symm

end Base

/-! ### The induction -/

section Induction

variable {ε T : ℝ} {f₀ : Vec3 → Vec3 → ℝ} {Γ L r : ℕ} {g : ℕ → Phase → ℝ} {c : ∀ h : ℕ, (Fin h → Phase) → ℝ} {u w : ℝ}

/-- The bound at the interface `i`. -/
def StepBound (ε T : ℝ) (Γ L r : ℕ) (g : ℕ → Phase → ℝ) (c : ∀ h : ℕ, (Fin h → Phase) → ℝ) (u w : ℝ) (i : ℕ) : Prop :=
  ∀ (V : Type) [Finite V] (mk : V → Bool) (π : Setoid V), Nat.card V + r ≤ rootCap ε L i →
    ∀ ψ : (V → Phase × ℝ × ℝ) → ℝ≥0∞, Measurable ψ →
      majorant ε T Γ L u w g c i V mk π ψ ≤ chronSum V i ε (T / L) u w g c mk (IsDependent ε Γ L r mk π) ψ

theorem stepBound_zero (hD : IsExpansionData ε T f₀ Γ L g c) : StepBound ε T Γ L r g c u w 0 := by
  classical
  intro V _ mk π _ ψ _
  change (if ∃ l, mk l = false ∧ IsAlone π l then 0 else _) ≤ _
  split_ifs with h
  · exact zero_le
  · rw [value_base (ε := ε) (τ := T / L) (u := u) (w := w) hD.cumulant.symmetric mk π (fun k => k.elim0)]
    unfold chronSum
    refine le_trans ?_ (ENNReal.le_tsum fun k => k.elim0)
    have h1 : lineWeight ε (fun k : Fin 0 => k.elim0) = 1 := Fin.prod_univ_zero _
    rw [h1, one_mul]
    refine le_trans ?_ (ENNReal.le_tsum (baseChron π _))
    rw [ite_eq_left (isDependent_base h _)]

/-- **Independent roots.** -/
theorem typed_le (hD : IsExpansionData ε T f₀ Γ L g c) {i : ℕ} (hi : i ≤ L) (ih : StepBound ε T Γ L r g c u w i)
    (W : Type) [Finite W] (mk : W → Bool) (π : Setoid W) (I : Set W) (hW : Nat.card W + r ≤ rootCap ε L i)
    {ψ : (W → Phase × ℝ × ℝ) → ℝ≥0∞} (hψ : Measurable ψ) :
    typedMajorant (g i) (majorant ε T Γ L u w g c i) W mk π I ψ ≤
      chronSum W i ε (T / L) u w g c mk (IsTyped ε Γ L r mk π I) ψ := by
  classical
  unfold typedMajorant
  split_ifs with hI
  swap
  · exact zero_le
  have hg : ∀ (n : Fin i → ℕ) (x : Chron (Lines {l // l ∉ I} n) i),
      IsDependent ε Γ L r (fun l : {l // l ∉ I} => mk l) (π.comap Subtype.val) n x →
      ∀ l, Measurable (g ((addRoots I n x).birth l)) := fun n x hx l =>
    hD.independent.1 _ (((good_addRoots hD.log_large hI hx.1).birth_le l).trans ((lastOf_le n l).trans hi))
  have hval : ∀ (n : Fin i → ℕ) (x : Chron (Lines {l // l ∉ I} n) i),
      IsDependent ε Γ L r (fun l : {l // l ∉ I} => mk l) (π.comap Subtype.val) n x →
      _ := fun n x hx =>
    value_addRoots (ε := ε) (τ := T / L) (u := u) (w := w) hD.cumulant.symmetric hD.cumulant.measurable
      (fun w hw => (hI w hw).1) (hg n x hx) hψ
  have hcard : Nat.card {l // l ∉ I} + r ≤ rootCap ε L i :=
    (Nat.add_le_add_right (Finite.card_subtype_le _) r).trans hW
  set F : ∀ n : Fin i → ℕ, Chron (Lines {l // l ∉ I} n) i → (I → Phase) → ℝ≥0∞ := fun n x a =>
    if IsDependent ε Γ L r (fun l : {l // l ∉ I} => mk l) (π.comap Subtype.val) n x then
      ENNReal.ofReal |∏ᶠ l, g i (a l)| *
        value ε (T / L) u w g c x Sum.inl (fun w : {w // w ∉ I} => mk w) (fixRoots I ψ a) else 0 with hF
  have hFm : ∀ n x, Measurable (F n x) := fun n x => by
    by_cases hx : IsDependent ε Γ L r (fun l : {l // l ∉ I} => mk l) (π.comap Subtype.val) n x
    · simp only [hF, ite_eq_left hx]
      exact (hval n x hx).1
    · simp only [hF, ite_eq_right hx]
      exact measurable_const
  calc ∫⁻ a : I → Phase, ENNReal.ofReal |∏ᶠ l, g i (a l)| *
        majorant ε T Γ L u w g c i {l // l ∉ I} (fun l => mk l) (π.comap Subtype.val) (fixRoots I ψ a) ∂(phaseVolume I)
      ≤ ∫⁻ a : I → Phase, ∑' n : Fin i → ℕ, lineWeight ε n * ∑' x, F n x a ∂(phaseVolume I) := by
        refine lintegral_mono fun a => ?_
        refine (mul_le_mul_right (ih _ _ _ hcard _ (measurable_fixRoots hψ a)) _).trans (le_of_eq ?_)
        unfold chronSum
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun n => ?_
        rw [mul_left_comm, ← ENNReal.tsum_mul_left]
        congr 1
        refine tsum_congr fun x => ?_
        rw [hF]
        exact mul_ite_zero ..
    _ = ∑' n : Fin i → ℕ, lineWeight ε n * ∑' x, ∫⁻ a, F n x a ∂(phaseVolume I) := by
        rw [lintegral_tsum fun n => ((Measurable.tsum (hFm n)).const_mul _).aemeasurable]
        refine tsum_congr fun n => ?_
        rw [lintegral_const_mul _ (Measurable.tsum (hFm n)), lintegral_tsum fun x => (hFm n x).aemeasurable]
    _ ≤ _ := by
        refine ENNReal.tsum_le_tsum fun n => ?_
        gcongr
        refine tsum_le_tsum_of_injOn (addRoots I n) (fun x y _ _ h => addRoots_injective h) fun x hx0 => ?_
        have hx : IsDependent ε Γ L r (fun l : {l // l ∉ I} => mk l) (π.comap Subtype.val) n x := by
          by_contra hx
          refine hx0 ?_
          simp only [hF, ite_eq_right hx, lintegral_zero]
        rw [ite_eq_left (show IsTyped ε Γ L r mk π I n (addRoots I n x) from
          ⟨good_addRoots hD.log_large hI hx.1, addRoots_isOld hI hx.2⟩)]
        simp only [hF, ite_eq_left hx]
        exact (hval n x hx).2.le

/-- The conditions of one step of the majorant. -/
def StepCond {V : Type} {j : ℕ} (Q : Slab) (π' : Setoid V)
    (p : Setoid (V ⊕ Fin j) × Set (V ⊕ Fin j) × List ((V ⊕ Fin j) × (V ⊕ Fin j) × Bool)) : Prop :=
  IsLayerList Q p.2.2 ∧ (∀ l, ∃ a : V, blocksOf p.2.2 l (.inl a)) ∧ (p.1 ⊔ blocksOf p.2.2).comap Sum.inl = π' ∧
    ∀ a, ¬ IsFree p.2.1 (p.1 ⊔ blocksOf p.2.2) a

open Classical in
/-- The chronicles of one more slab, before gluing. -/
noncomputable def preSum {V : Type} [Finite V] (ε T : ℝ) (Γ L r : ℕ) (u w : ℝ) (g : ℕ → Phase → ℝ)
    (c : ∀ h : ℕ, (Fin h → Phase) → ℝ) {i : ℕ} (mk : V → Bool) (π' : Setoid V) (ψ : (V → Phase × ℝ × ℝ) → ℝ≥0∞) (j : ℕ)
    (n : Fin i → ℕ) : ℝ≥0∞ :=
  ∑' p : Setoid (V ⊕ Fin j) × Set (V ⊕ Fin j) × List ((V ⊕ Fin j) × (V ⊕ Fin j) × Bool),
    ∑' x : Chron (Lines (V ⊕ Fin j) n) i,
      if StepCond (slabOf ε T Γ L i) π' p ∧ (∀ l ∈ p.2.1, IsAlone p.1 l) ∧
          IsTyped ε Γ L r (freshMark mk) p.1 p.2.1 n x then
        value ε (T / L) u w g c x Sum.inl (freshMark mk) (slabTest ε (T / L) u w i mk ψ p.2.2) else 0

/-- The setoid of a chronicle is determined by the chronicle. -/
theorem good_unique {Λ V : Type} {i : ℕ} {root : V → Λ} {last : Λ → ℕ} {mark : Λ → Prop} {π₁ π₂ : Setoid V}
    {x : Chron Λ i} (h₁ : Good ε Γ L r root last mark π₁ x) (h₂ : Good ε Γ L r root last mark π₂ x) : π₁ = π₂ := by
  ext a b
  rw [h₁.comps, h₂.comps]

theorem preSum_le (hD : IsExpansionData ε T f₀ Γ L g c) {i : ℕ} {V : Type} [Finite V] (mk : V → Bool) (π' : Setoid V)
    (hV : Nat.card V + r ≤ rootCap ε L (i + 1)) (ψ : (V → Phase × ℝ × ℝ) → ℝ≥0∞) (n : Fin (i + 1) → ℕ) :
    preSum ε T Γ L r u w g c mk π' ψ (n (Fin.last i)) (fun k => n k.castSucc) ≤
      ∑' x : Chron (Lines V n) (i + 1), open Classical in if IsDependent ε Γ L r mk π' n x then
        value ε (T / L) u w g c x Sum.inl mk ψ else 0 := by
  classical
  unfold preSum
  rw [← ENNReal.tsum_prod]
  have hτ : 0 < T / L := div_pos hD.time_pos (by exact_mod_cast hD.slabs_pos)
  refine tsum_le_tsum_of_injOn (fun q => addSlab n q.2 q.1.2.2) ?_ ?_
  · rintro ⟨⟨π₁, I₁, ℓ₁⟩, x₁⟩ ⟨⟨π₂, I₂, ℓ₂⟩, x₂⟩ h1 h2 h
    obtain ⟨rfl, rfl⟩ := addSlab_injective h
    have c1 := of_not_not fun hn => h1 (ite_eq_right hn)
    have c2 := of_not_not fun hn => h2 (ite_eq_right hn)
    obtain rfl : π₁ = π₂ := good_unique c1.2.2.1 c2.2.2.1
    obtain rfl : I₁ = I₂ := by
      ext a
      exact (c1.2.2.2 a).trans (c2.2.2.2 a).symm
    rfl
  · rintro ⟨⟨π₁, I₁, ℓ₁⟩, x₁⟩ h1
    have c1 := of_not_not fun hn => h1 (ite_eq_right hn)
    obtain ⟨⟨a1, a2, a3, a4⟩, a5, a6, a7⟩ := c1
    have hdep : IsDependent ε Γ L r mk π' n (addSlab n x₁ ℓ₁) :=
      ⟨good_addSlab (T := T) hD.log_large hV a6 a7 a5 a1 a2 a3 a4, isOld_addSlab a6⟩
    rw [ite_eq_left (show StepCond (slabOf ε T Γ L i) π' (π₁, I₁, ℓ₁) ∧ (∀ l ∈ I₁, IsAlone π₁ l) ∧
      IsTyped ε Γ L r (freshMark mk) π₁ I₁ (fun k : Fin i => n k.castSucc) x₁ from ⟨⟨a1, a2, a3, a4⟩, a5, a6, a7⟩),
      ite_eq_left hdep]
    exact value_addSlab hτ hD.cumulant.symmetric x₁ ℓ₁ ψ

/-- One value of `j` in the step of the majorant. -/
theorem step_term_le (hD : IsExpansionData ε T f₀ Γ L g c) (hr : 1 ≤ r) {i : ℕ} (hi : i < L)
    (ih : StepBound ε T Γ L r g c u w i) {V : Type} [Finite V] (mk : V → Bool) (π' : Setoid V)
    (hV : Nat.card V + r ≤ rootCap ε L (i + 1)) {ψ : (V → Phase × ℝ × ℝ) → ℝ≥0∞} (hψ : Measurable ψ) {j : ℕ}
    (hj : j ≤ (slabOf ε T Γ L i).freshBound (Nat.card V)) :
    (∑' p : Setoid (V ⊕ Fin j) × Set (V ⊕ Fin j) × List ((V ⊕ Fin j) × (V ⊕ Fin j) × Bool),
      open Classical in if StepCond (slabOf ε T Γ L i) π' p then
        typedMajorant (g i) (majorant ε T Γ L u w g c i) (V ⊕ Fin j) (freshMark mk) p.1 p.2.1
          (slabTest ε (T / L) u w i mk ψ p.2.2) else 0) ≤
      ∑' n : Fin i → ℕ, lineWeight ε n * preSum ε T Γ L r u w g c mk π' ψ j n := by
  classical
  have hcard : Nat.card (V ⊕ Fin j) + r ≤ rootCap ε L i := by
    rw [Nat.card_sum, Nat.card_fin]
    exact card_labels_le hD.log_large hi hr hV hj
  unfold preSum
  simp only [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine ENNReal.tsum_le_tsum fun p => ?_
  split_ifs with hp
  swap
  · exact zero_le
  by_cases hI : ∀ l ∈ p.2.1, IsAlone p.1 l
  · refine (typed_le hD hi.le ih _ (freshMark mk) p.1 p.2.1 hcard
      (measurable_slabTest ε (T / L) u w i mk hψ p.2.2)).trans (le_of_eq ?_)
    unfold chronSum
    simp only [← ENNReal.tsum_mul_left]
    refine tsum_congr fun n => tsum_congr fun x => ?_
    congr 1
    exact if_congr ⟨fun h => ⟨hp, hI, h⟩, fun h => h.2.2⟩ rfl rfl
  · unfold typedMajorant
    rw [ite_eq_right fun h => hI fun l hl => (h l hl).2]
    exact zero_le

theorem stepBound_succ (hD : IsExpansionData ε T f₀ Γ L g c) (hr : 1 ≤ r) {i : ℕ} (hi : i < L)
    (ih : StepBound ε T Γ L r g c u w i) : StepBound ε T Γ L r g c u w (i + 1) := by
  classical
  intro V _ mk π' hV ψ hψ
  have hstep : majorant ε T Γ L u w g c (i + 1) V mk π' ψ =
      ∑ j ∈ Finset.range ((slabOf ε T Γ L i).freshBound (Nat.card V) + 1),
        ENNReal.ofReal (activity ε ^ j / j.factorial) *
          ∑' p : Setoid (V ⊕ Fin j) × Set (V ⊕ Fin j) × List ((V ⊕ Fin j) × (V ⊕ Fin j) × Bool),
            if StepCond (slabOf ε T Γ L i) π' p then
              typedMajorant (g i) (majorant ε T Γ L u w g c i) (V ⊕ Fin j) (freshMark mk) p.1 p.2.1
                (slabTest ε (T / L) u w i mk ψ p.2.2) else 0 := by
    change stepMajorant (slabOf ε T Γ L i) u w i (g i) (majorant ε T Γ L u w g c i) V mk π' ψ = _
    unfold stepMajorant
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    refine tsum_congr fun p => ?_
    exact if_congr Iff.rfl rfl rfl
  rw [hstep]
  calc _ ≤ ∑ j ∈ Finset.range ((slabOf ε T Γ L i).freshBound (Nat.card V) + 1),
        ∑' n : Fin i → ℕ, ENNReal.ofReal (activity ε ^ j / j.factorial) * (lineWeight ε n *
          preSum ε T Γ L r u w g c mk π' ψ j n) := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [ENNReal.tsum_mul_left]
        gcongr
        exact step_term_le hD hr hi ih mk π' hV hψ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
    _ ≤ ∑' j, ∑' n : Fin i → ℕ, ENNReal.ofReal (activity ε ^ j / j.factorial) * (lineWeight ε n *
          preSum ε T Γ L r u w g c mk π' ψ j n) := ENNReal.sum_le_tsum _
    _ = ∑' n : Fin (i + 1) → ℕ, ENNReal.ofReal (activity ε ^ n (Fin.last i) / (n (Fin.last i)).factorial) *
          (lineWeight ε (fun k : Fin i => n k.castSucc) *
            preSum ε T Γ L r u w g c mk π' ψ (n (Fin.last i)) fun k => n k.castSucc) :=
        (tsum_fresh fun j n => ENNReal.ofReal (activity ε ^ j / j.factorial) * (lineWeight ε n *
          preSum ε T Γ L r u w g c mk π' ψ j n)).symm
    _ ≤ _ := by
        unfold chronSum
        refine ENNReal.tsum_le_tsum fun n => ?_
        rw [← mul_assoc, ← lineWeight_succ]
        gcongr
        exact preSum_le hD mk π' hV ψ n

theorem stepBound (hD : IsExpansionData ε T f₀ Γ L g c) (hr : 1 ≤ r) {i : ℕ} (hi : i ≤ L) :
    StepBound ε T Γ L r g c u w i := by
  induction i with
  | zero => exact stepBound_zero hD
  | succ i ih => exact stepBound_succ hD hr hi (ih (Nat.le_of_succ_le hi))

end Induction

end HardSphereFluctuations.Proofs.Kinetic.UnfoldAux
