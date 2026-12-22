-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.SlabTests
public import HardSphereFluctuations.Proofs.Kinetic.Expansion.Relabel
public import HardSphereFluctuations.Proofs.Kinetic.Expansion.Factorization.Sums
public import HardSphereFluctuations.Proofs.Kinetic.Expansion.Factorization.Terms

@[expose] public section

/-!
# The components of the retained hierarchy are independent

One slab maps a multiplicative family of charges to a multiplicative family. The fresh labels are distributed over the
two halves; this is the binomial formula `1 / j! · j! / (j₁! j₂!)`. All statements are equalities of positive measures.
They replace the label counting in [O, Lemmas 4.6 and 4.7].
-/

namespace HardSphereFluctuations.Proofs.Kinetic

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

/-- The partition of `V₁ ⊕ V₂` with the classes of both partitions. -/
def sumSetoid {V₁ V₂ : Type} (π₁ : Setoid V₁) (π₂ : Setoid V₂) : Setoid (V₁ ⊕ V₂) where
  r := Sum.LiftRel π₁ π₂
  iseqv := by
    refine ⟨fun x => ?_, fun {x y} h => ?_, fun {x y z} h h' => ?_⟩
    · cases x
      · exact .inl (π₁.refl _)
      · exact .inr (π₂.refl _)
    · cases h with
      | inl h => exact .inl (π₁.symm h)
      | inr h => exact .inr (π₂.symm h)
    · cases h with
      | inl h => cases h' with
        | inl h' => exact .inl (π₁.trans h h')
      | inr h => cases h' with
        | inr h' => exact .inr (π₂.trans h h')

/-- What one slab needs from its input family. -/
structure IsGoodFamily {m : ℕ} (ν : TypedFamily m) : Prop where
  finite : ∀ (V : Type) [Finite V] (mk : V → Bool) (π : Setoid V) (I : Set V), IsFiniteMeasure (ν V mk π I)
  /-- The phase points of a null set of configurations have no mass. -/
  regular : ∀ (V : Type) [Finite V] (mk : V → Bool) (π : Setoid V) (I : Set V),
    (ν V mk π I).map (fun p l => (p.1 l).1) ≪ phaseVolume V
  relabel : ∀ (V V' : Type) [Finite V] [Finite V'] (e : V' ≃ V) (mk : V → Bool) (π : Setoid V) (I : Set V),
    ν V' (fun k => mk (e k)) (π.comap e) (e ⁻¹' I) = Charge.relabel e.symm (ν V mk π I)
  join : ∀ (V₁ V₂ : Type) [Finite V₁] [Finite V₂] (mk₁ : V₁ → Bool) (mk₂ : V₂ → Bool) (π₁ : Setoid V₁) (π₂ : Setoid V₂)
    (I₁ : Set V₁) (I₂ : Set V₂), ν (V₁ ⊕ V₂) (Sum.elim mk₁ mk₂) (sumSetoid π₁ π₂) (Sum.inl '' I₁ ∪ Sum.inr '' I₂) =
      (ν V₁ mk₁ π₁ I₁).join (ν V₂ mk₂ π₂ I₂)

namespace FactorizationAux

variable {V V' W W' V₁ V₂ : Type} [Finite V] [Finite V'] [Finite W] [Finite W'] [Finite V₁] [Finite V₂] {m : ℕ} {Q : Slab}
  {O : Observation m} {i : ℕ} {ν : TypedFamily m}

theorem tame (hν : IsGoodFamily ν) (mk : W → Bool) (π : Setoid W) (I : Set W) : Tame (ν W mk π I) :=
  ⟨hν.finite W mk π I, hν.regular W mk π I⟩

/-! ### The sum over all summands with the labels `W` -/

open Classical in
/-- The summand with the index `x`, or zero if `x` does not satisfy the conditions. -/
noncomputable def summand (Q : Slab) (O : Observation m) (i : ℕ) (ν : TypedFamily m) (mkW : W → Bool) (mk : V → Bool)
    (r : V → W) (π' : Setoid V) (I' : Set V) (x : Index W) : Charge (V → Marked m) :=
  if Valid r π' I' x then term Q O i mk r x.2.2.1 x.2.2.2 (ν W mkW x.1 x.2.1) else 0

/-- The sum over all components, independent labels and layers of the labels `W`. -/
noncomputable def slabSum (Q : Slab) (O : Observation m) (i : ℕ) (ν : TypedFamily m) (mkW : W → Bool) (mk : V → Bool)
    (r : V → W) (π' : Setoid V) (I' : Set V) : Charge (V → Marked m) :=
  Measure.sum (summand Q O i ν mkW mk r π' I')

variable {mkW : W → Bool} {mk : V → Bool} {r : V → W} {π' : Setoid V} {I' : Set V}

omit [Finite V] in
theorem summand_of_valid {x : Index W} (h : Valid r π' I' x) :
    summand Q O i ν mkW mk r π' I' x = term Q O i mk r x.2.2.1 x.2.2.2 (ν W mkW x.1 x.2.1) := ite_eq_left h

omit [Finite V] in
theorem summand_of_not_valid {x : Index W} (h : ¬ Valid r π' I' x) : summand Q O i ν mkW mk r π' I' x = 0 :=
  ite_eq_right h

omit [Finite V] in
theorem valid_of_summand_ne {x : Index W} (h : summand Q O i ν mkW mk r π' I' x ≠ 0) : Valid r π' I' x := by
  by_contra hx
  exact h (summand_of_not_valid hx)

theorem finite_index (W : Type) [Finite W] : Finite (Index W) := by
  have : Finite (Setoid W) := Finite.of_injective (fun (s : Setoid W) a b => s a b) fun _ _ h =>
    Setoid.ext fun a b => iff_of_eq (congrFun (congrFun h a) b)
  infer_instance

omit [Finite V] in
theorem isRooted_iff {J : Type} (y : Layer (V ⊕ J)) : y.IsRooted ↔ ∀ l, ∃ a : V, y.1 (.inl a) l := by
  refine ⟨fun h l => ?_, fun h b => ?_⟩
  · obtain ⟨a, ha⟩ := h (Quotient.mk _ l)
    exact ⟨a, Quotient.exact ha⟩
  · obtain ⟨l, rfl⟩ := Quotient.exists_rep b
    obtain ⟨a, ha⟩ := h l
    exact ⟨a, Quotient.sound ha⟩

/-- One slab as a sum over the number of the fresh labels. -/
theorem stepCharge_eq (Q : Slab) (O : Observation m) (i : ℕ) (ν : TypedFamily m) (mk : V → Bool) (π' : Setoid V)
    (I' : Set V) : stepCharge Q O i ν V mk π' I' = ∑ j ∈ Finset.range (Q.freshBound (Nat.card V) + 1),
      ENNReal.ofReal (activity Q.ε ^ j / j.factorial) •
        slabSum Q O i ν (freshMark mk) mk (Sum.inl : V → V ⊕ Fin j) π' I' := by
  unfold stepCharge slabSum
  refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
  refine sum_reindex (fun x : Index (V ⊕ Fin j) => x.2.2.2 ≤ x.2.2.1)
    (fun x => (x.1, x.2.1, mkLayer x.2.2.1 x.2.2.2)) (fun x hx => ?_) (fun x x' hx hx' h => ?_) (fun x _ => ?_)
    fun x hx => ?_
  · exact summand_of_not_valid fun h => hx h.le
  · obtain ⟨π, A, 𝓑, 𝒞⟩ := x
    obtain ⟨π₂, A₂, 𝓑₂, 𝒞₂⟩ := x'
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨h.1, h.2.1, mkLayer_inj hx hx' h.2.2⟩
  · exact ⟨(x.1, x.2.1, x.2.2.1, fine x.2.2), fine_le _, by rw [mkLayer_fine]⟩
  · by_cases hv : Valid Sum.inl π' I' x
    · rw [summand_of_valid hv]
      exact ite_eq_left ⟨(isRooted_iff _).2 hv.rooted, hv.components, hv.free⟩
    · rw [summand_of_not_valid hv]
      exact ite_eq_right fun h => hv ⟨hx, (isRooted_iff _).1 h.1, h.2.1, h.2.2⟩

omit [Finite V] in
theorem slabSum_finite (hν : IsGoodFamily ν) : IsFiniteMeasure (slabSum Q O i ν mkW mk r π' I') := by
  have := finite_index W
  have := Fintype.ofFinite (Index W)
  have : ∀ x, IsFiniteMeasure (summand Q O i ν mkW mk r π' I' x) := fun x => by
    by_cases h : Valid r π' I' x
    · rw [summand_of_valid h]
      exact term_finite _ _ _ _ (tame hν _ _ _)
    · rw [summand_of_not_valid h]
      infer_instance
  unfold slabSum
  rw [Measure.sum_fintype]
  infer_instance

/-- The standing assumptions on a slab and on the times. -/
structure IsSlab (Q : Slab) (O : Observation m) : Prop where
  flow : TruncatedFlowRegular
  eps_pos : 0 < Q.ε
  time_pos : 0 < Q.τ
  cap_pos : 1 ≤ Q.Λ
  start_le : O.start ≤ O.stop

theorem slabSum_regular (hQ : IsSlab Q O) (hν : IsGoodFamily ν) (hr : Function.Injective r) :
    (slabSum Q O i ν mkW mk r π' I').map (fun p l => (p.1 l).1) ≪ phaseVolume V := by
  refine absolutelyContinuous_sum measurable_phases.aemeasurable fun x => ?_
  by_cases h : Valid r π' I' x
  · rw [summand_of_valid h]
    exact term_regular hQ.flow hQ.eps_pos hQ.time_pos hQ.start_le _ hr _ _ (tame hν _ _ _)
  · rw [summand_of_not_valid h, Measure.map_zero]
    exact Measure.AbsolutelyContinuous.zero _

/-- The sum does not depend on the names of all labels. -/
theorem slabSum_relabel (hQ : IsSlab Q O) (hν : IsGoodFamily ν) (e : W' ≃ W) (r : V → W') :
    slabSum Q O i ν (fun k => mkW (e k)) mk r π' I' = slabSum Q O i ν mkW mk (e ∘ r) π' I' := by
  refine sum_reindex (fun _ => True) (Index.comap e) (fun _ h => absurd trivial h)
    (fun _ _ _ _ h => Index.comap_injective e h) (fun x _ => ⟨x.comap e.symm, trivial, Index.comap_symm e x⟩)
    fun x _ => ?_
  by_cases h : Valid (e ∘ r) π' I' x
  · rw [summand_of_valid h, summand_of_valid ((valid_comap e r π' I' x).2 h)]
    change term Q O i mk r (x.2.2.1.comap e) (x.2.2.2.comap e)
      (ν W' (fun k => mkW (e k)) (x.1.comap e) (e ⁻¹' x.2.1)) = _
    rw [hν.relabel W W' e mkW x.1 x.2.1]
    exact term_relabel hQ.flow hQ.eps_pos hQ.time_pos hQ.start_le mk r e _ _ (tame hν _ _ _)
  · rw [summand_of_not_valid h, summand_of_not_valid fun h' => h ((valid_comap e r π' I' x).1 h')]

omit [Finite V'] in
/-- The sum under a renaming of the roots. -/
theorem slabSum_roots (hQ : IsSlab Q O) (hν : IsGoodFamily ν) (e : V' ≃ V) :
    slabSum Q O i ν mkW (fun k => mk (e k)) (r ∘ e) (π'.comap e) (e ⁻¹' I') =
      Charge.relabel e.symm (slabSum Q O i ν mkW mk r π' I') := by
  have hG : Measurable fun p : (V → Marked m) × ℤˣ => (p.1 ∘ e.symm.symm, p.2) :=
    (Measurable.of_eval fun l => (measurable_pi_apply (e l)).comp measurable_fst).prodMk measurable_snd
  unfold slabSum Charge.relabel
  rw [Measure.map_sum hG.aemeasurable]
  congr 1
  funext x
  by_cases h : Valid r π' I' x
  · rw [summand_of_valid h, summand_of_valid ((valid_roots e r π' I' x).2 h)]
    exact term_roots hQ.flow hQ.eps_pos hQ.time_pos hQ.start_le mk r e _ _ (tame hν _ _ _)
  · rw [summand_of_not_valid h, summand_of_not_valid fun h' => h ((valid_roots e r π' I' x).1 h'), Measure.map_zero]

/-- The sum vanishes if there are too many labels. -/
theorem slabSum_eq_zero (hQ : IsSlab Q O) (hν : IsGoodFamily ν)
    (hc : Nat.card V * ((Q.M - 1) * Q.Λ) < Nat.card W) : slabSum Q O i ν mkW mk r π' I' = 0 := by
  have h : summand Q O i ν mkW mk r π' I' = fun _ => 0 := funext fun x => by
    by_cases h : Valid r π' I' x
    · rw [summand_of_valid h]
      exact term_eq_zero hQ.flow hQ.eps_pos hQ.time_pos hQ.cap_pos mk _ h.rooted hc (tame hν _ _ _)
    · exact summand_of_not_valid h
  unfold slabSum
  rw [h]
  exact Measure.sum_zero

/-! ### The labels of the two halves -/

/-- The labels `V₁ ⊕ K` and `V₂ ⊕ Kᶜ` together are the labels `(V₁ ⊕ V₂) ⊕ J`. -/
def halves (V₁ V₂ : Type) {J : Type} [DecidableEq J] (K : Finset J) :
    (V₁ ⊕ {f // f ∈ K}) ⊕ (V₂ ⊕ {f // f ∉ K}) ≃ (V₁ ⊕ V₂) ⊕ J :=
  (Equiv.sumSumSumComm _ _ _ _).trans (Equiv.sumCongr (Equiv.refl _) (Equiv.sumCompl (· ∈ K)))

section Split

variable {J : Type} [Finite J] [DecidableEq J] {π₁ : Setoid V₁} {π₂ : Setoid V₂} {I₁ : Set V₁} {I₂ : Set V₂}

omit [Finite V₁] [Finite V₂] [Finite J] in
theorem halves_roots (K : Finset J) :
    (halves V₁ V₂ K).symm ∘ (Sum.inl : V₁ ⊕ V₂ → (V₁ ⊕ V₂) ⊕ J) = Sum.map Sum.inl Sum.inl := by
  funext a
  rw [Function.comp_apply, Equiv.symm_apply_eq]
  rcases a with a | a <;> rfl

omit [Finite V₁] [Finite V₂] [Finite J] in
theorem halves_symm_mem {K : Finset J} {f : J} (hf : f ∈ K) :
    (halves V₁ V₂ K).symm (.inr f) = .inl (.inr ⟨f, hf⟩) := by
  rw [Equiv.symm_apply_eq]
  rfl

omit [Finite V₁] [Finite V₂] [Finite J] in
theorem halves_symm_notMem {K : Finset J} {f : J} (hf : f ∉ K) :
    (halves V₁ V₂ K).symm (.inr f) = .inr (.inr ⟨f, hf⟩) := by
  rw [Equiv.symm_apply_eq]
  rfl

omit [Finite V₁] [Finite V₂] [Finite J] in
theorem halves_mark (mk₁ : V₁ → Bool) (mk₂ : V₂ → Bool) (K : Finset J) :
    (freshMark (Sum.elim mk₁ mk₂) : (V₁ ⊕ V₂) ⊕ J → Bool) =
      fun k => Sum.elim (freshMark mk₁) (freshMark mk₂) ((halves V₁ V₂ K).symm k) := by
  funext k
  obtain ⟨k, rfl⟩ := (halves V₁ V₂ K).surjective k
  rw [Equiv.symm_apply_apply]
  rcases k with (k | k) | (k | k) <;> rfl

/-- The index of a summand from a set of fresh labels and the indices of the two halves. -/
def glueIndex (p : Σ K : Finset J, Index (V₁ ⊕ {f // f ∈ K}) × Index (V₂ ⊕ {f // f ∉ K})) : Index ((V₁ ⊕ V₂) ⊕ J) :=
  (p.2.1.join p.2.2).comap (halves V₁ V₂ p.1).symm

/-- The conditions on both halves. -/
def BothValid (π₁ : Setoid V₁) (π₂ : Setoid V₂) (I₁ : Set V₁) (I₂ : Set V₂)
    (p : Σ K : Finset J, Index (V₁ ⊕ {f // f ∈ K}) × Index (V₂ ⊕ {f // f ∉ K})) : Prop :=
  Valid Sum.inl π₁ I₁ p.2.1 ∧ Valid Sum.inl π₂ I₂ p.2.2

omit [Finite V₁] [Finite V₂] [Finite J] in
theorem valid_glueIndex (p : Σ K : Finset J, Index (V₁ ⊕ {f // f ∈ K}) × Index (V₂ ⊕ {f // f ∉ K})) :
    Valid Sum.inl (sumSetoid π₁ π₂) (Sum.inl '' I₁ ∪ Sum.inr '' I₂) (glueIndex p) ↔ BothValid π₁ π₂ I₁ I₂ p := by
  unfold glueIndex
  rw [valid_comap, halves_roots]
  exact valid_join

omit [Finite V₁] [Finite V₂] [Finite J] in
/-- The fresh labels of the first half are those in a block with a root of the first half. -/
theorem mem_iff_glueIndex {p : Σ K : Finset J, Index (V₁ ⊕ {f // f ∈ K}) × Index (V₂ ⊕ {f // f ∉ K})}
    (hp : BothValid π₁ π₂ I₁ I₂ p) (f : J) :
    f ∈ p.1 ↔ ∃ a : V₁, (glueIndex p).2.2.1 (.inl (.inl a)) (.inr f) := by
  have hroot : ∀ a : V₁, (halves V₁ V₂ p.1).symm (.inl (.inl a)) = .inl (.inl a) := fun a =>
    congrFun (halves_roots p.1) (.inl a)
  have hrel : ∀ a : V₁, (glueIndex p).2.2.1 (.inl (.inl a)) (.inr f) ↔
      joinSetoid p.2.1.2.2.1 p.2.2.2.2.1 (.inl (.inl a)) ((halves V₁ V₂ p.1).symm (.inr f)) := fun a => by
    rw [← hroot a]
    rfl
  simp only [hrel]
  by_cases hf : f ∈ p.1
  · refine ⟨fun _ => ?_, fun _ => hf⟩
    obtain ⟨a, ha⟩ := hp.1.rooted (.inr ⟨f, hf⟩)
    refine ⟨a, ?_⟩
    rw [halves_symm_mem hf]
    exact join_inl_inl.2 ha
  · refine ⟨fun h => absurd h hf, ?_⟩
    rintro ⟨a, ha⟩
    rw [halves_symm_notMem hf] at ha
    exact absurd ha join_inl_inr

omit [Finite V₁] [Finite V₂] [Finite J] in
theorem glueIndex_injOn {p p' : Σ K : Finset J, Index (V₁ ⊕ {f // f ∈ K}) × Index (V₂ ⊕ {f // f ∉ K})}
    (hp : BothValid π₁ π₂ I₁ I₂ p) (hp' : BothValid π₁ π₂ I₁ I₂ p') (h : glueIndex p = glueIndex p') : p = p' := by
  have hK : p.1 = p'.1 := by
    ext f
    rw [mem_iff_glueIndex hp, mem_iff_glueIndex hp', h]
  obtain ⟨K, x₁, x₂⟩ := p
  obtain ⟨K', y₁, y₂⟩ := p'
  obtain rfl : K = K' := hK
  have hj : x₁.join x₂ = y₁.join y₂ := Index.comap_injective _ h
  have h1 : x₁ = y₁ := by rw [← Index.join_comap_inl x₁ x₂, hj, Index.join_comap_inl]
  have h2 : x₂ = y₂ := by rw [← Index.join_comap_inr x₁ x₂, hj, Index.join_comap_inr]
  rw [h1, h2]

omit [Finite V₁] [Finite V₂] in
/-- Every summand whose components do not meet both halves comes from the two halves. -/
theorem glueIndex_surjOn {x : Index ((V₁ ⊕ V₂) ⊕ J)}
    (hx : Valid Sum.inl (sumSetoid π₁ π₂) (Sum.inl '' I₁ ∪ Sum.inr '' I₂) x) :
    ∃ p : Σ K : Finset J, Index (V₁ ⊕ {f // f ∈ K}) × Index (V₂ ⊕ {f // f ∉ K}),
      BothValid π₁ π₂ I₁ I₂ p ∧ glueIndex p = x := by
  classical
  have := Fintype.ofFinite J
  let ρ := x.1 ⊔ x.2.2.1
  have hπρ : x.1 ≤ ρ := le_sup_left
  have h𝓑ρ : x.2.2.1 ≤ ρ := le_sup_right
  let K : Finset J := Finset.univ.filter fun f => ∃ a : V₁, x.2.2.1 (.inl (.inl a)) (.inr f)
  have hK : ∀ f, f ∈ K ↔ ∃ a : V₁, x.2.2.1 (.inl (.inl a)) (.inr f) := fun f => by simp [K]
  let E := halves V₁ V₂ K
  have h1 : ∀ w₁, ∃ a : V₁, ρ (.inl (.inl a)) (E (.inl w₁)) := by
    rintro (a | ⟨f, hf⟩)
    · exact ⟨a, ρ.refl _⟩
    · obtain ⟨a, ha⟩ := (hK f).1 hf
      exact ⟨a, h𝓑ρ ha⟩
  have h2 : ∀ w₂, ∃ b : V₂, ρ (.inl (.inr b)) (E (.inr w₂)) := by
    rintro (b | ⟨f, hf⟩)
    · exact ⟨b, ρ.refl _⟩
    · obtain ⟨a | b, ha⟩ := hx.rooted (.inr f)
      · exact absurd ((hK f).2 ⟨a, ha⟩) hf
      · exact ⟨b, h𝓑ρ ha⟩
  have h3 : ∀ w₁ w₂, ¬ ρ (E (.inl w₁)) (E (.inr w₂)) := fun w₁ w₂ h => by
    obtain ⟨a, ha⟩ := h1 w₁
    obtain ⟨b, hb⟩ := h2 w₂
    have hab : ρ.comap Sum.inl (.inl a) (.inr b) := ρ.trans (ρ.trans ha h) (ρ.symm hb)
    have hcomp : ρ.comap Sum.inl = joinSetoid π₁ π₂ := hx.components
    rw [hcomp] at hab
    exact join_inl_inr hab
  have hsplit : x.comap E = ((x.comap E).comap Sum.inl).join ((x.comap E).comap Sum.inr) :=
    Index.eq_join (fun a b h => h3 a b (hπρ h)) (fun a b h => h3 a b (h𝓑ρ h)) fun a b h => h3 a b (h𝓑ρ (hx.le h))
  let p : Σ K : Finset J, Index (V₁ ⊕ {f // f ∈ K}) × Index (V₂ ⊕ {f // f ∉ K}) :=
    ⟨K, (x.comap E).comap Sum.inl, (x.comap E).comap Sum.inr⟩
  have hp : glueIndex p = x := by
    change (((x.comap E).comap Sum.inl).join ((x.comap E).comap Sum.inr)).comap E.symm = x
    rw [← hsplit, Index.comap_symm']
  exact ⟨p, (valid_glueIndex p).1 (hp.symm ▸ hx), hp⟩

/-- A summand of the disjoint union is the product of the summands of the halves. -/
theorem summand_glueIndex (hQ : IsSlab Q O) (hν : IsGoodFamily ν) (mk₁ : V₁ → Bool) (mk₂ : V₂ → Bool)
    {p : Σ K : Finset J, Index (V₁ ⊕ {f // f ∈ K}) × Index (V₂ ⊕ {f // f ∉ K})} (hp : BothValid π₁ π₂ I₁ I₂ p) :
    summand Q O i ν (freshMark (Sum.elim mk₁ mk₂)) (Sum.elim mk₁ mk₂) Sum.inl (sumSetoid π₁ π₂)
        (Sum.inl '' I₁ ∪ Sum.inr '' I₂) (glueIndex p) =
      (summand Q O i ν (freshMark mk₁) mk₁ Sum.inl π₁ I₁ p.2.1).join
        (summand Q O i ν (freshMark mk₂) mk₂ Sum.inl π₂ I₂ p.2.2) := by
  obtain ⟨K, x₁, x₂⟩ := p
  rw [summand_of_valid ((valid_glueIndex _).2 hp), summand_of_valid hp.1, summand_of_valid hp.2,
    halves_mark mk₁ mk₂ K]
  let mk' : (V₁ ⊕ {f // f ∈ K}) ⊕ (V₂ ⊕ {f // f ∉ K}) → Bool := Sum.elim (freshMark mk₁) (freshMark mk₂)
  let E := (halves V₁ V₂ K).symm
  have hjoin : ν _ mk' (joinSetoid x₁.1 x₂.1) (Sum.inl '' x₁.2.1 ∪ Sum.inr '' x₂.2.1) =
      (ν _ (freshMark mk₁) x₁.1 x₁.2.1).join (ν _ (freshMark mk₂) x₂.1 x₂.2.1) := hν.join _ _ _ _ _ _ _ _
  have ht := tame hν mk' (joinSetoid x₁.1 x₂.1) (Sum.inl '' x₁.2.1 ∪ Sum.inr '' x₂.2.1)
  change term Q O i (Sum.elim mk₁ mk₂) Sum.inl ((joinSetoid x₁.2.2.1 x₂.2.2.1).comap E)
    ((joinSetoid x₁.2.2.2 x₂.2.2.2).comap E) (ν _ (fun k => mk' (E k)) ((joinSetoid x₁.1 x₂.1).comap E)
      (E ⁻¹' (Sum.inl '' x₁.2.1 ∪ Sum.inr '' x₂.2.1))) = _
  rw [hν.relabel _ _ E mk', term_relabel hQ.flow hQ.eps_pos hQ.time_pos hQ.start_le _ _ E _ _ ht, halves_roots]
  rw [hjoin] at ht ⊢
  exact term_join hQ.flow hQ.eps_pos hQ.time_pos hQ.start_le _ _ _ _ _ _ _ _ (tame hν _ _ _) (tame hν _ _ _) ht

/-- **The fresh labels are distributed over the two halves.** -/
theorem slabSum_split (hQ : IsSlab Q O) (hν : IsGoodFamily ν) (mk₁ : V₁ → Bool) (mk₂ : V₂ → Bool) :
    slabSum Q O i ν (freshMark (Sum.elim mk₁ mk₂)) (Sum.elim mk₁ mk₂) (Sum.inl : V₁ ⊕ V₂ → (V₁ ⊕ V₂) ⊕ J)
        (sumSetoid π₁ π₂) (Sum.inl '' I₁ ∪ Sum.inr '' I₂) =
      Measure.sum fun K : Finset J =>
        (slabSum Q O i ν (freshMark mk₁) mk₁ (Sum.inl : V₁ → V₁ ⊕ {f // f ∈ K}) π₁ I₁).join
          (slabSum Q O i ν (freshMark mk₂) mk₂ (Sum.inl : V₂ → V₂ ⊕ {f // f ∉ K}) π₂ I₂) := by
  have hfin : ∀ (K : Finset J) x, SFinite (summand Q O i ν (freshMark mk₂) mk₂
      (Sum.inl : V₂ → V₂ ⊕ {f // f ∉ K}) π₂ I₂ x) := fun K x => by
    by_cases h : Valid Sum.inl π₂ I₂ x
    · rw [summand_of_valid h]
      have := term_finite (Q := Q) (O := O) (i := i) mk₂ Sum.inl x.2.2.1 x.2.2.2 (tame hν (freshMark mk₂) x.1 x.2.1)
      infer_instance
    · rw [summand_of_not_valid h]
      infer_instance
  have hsum : ∀ K : Finset J, (slabSum Q O i ν (freshMark mk₁) mk₁ (Sum.inl : V₁ → V₁ ⊕ {f // f ∈ K}) π₁ I₁).join
      (slabSum Q O i ν (freshMark mk₂) mk₂ (Sum.inl : V₂ → V₂ ⊕ {f // f ∉ K}) π₂ I₂) =
        Measure.sum fun x : Index (V₁ ⊕ {f // f ∈ K}) × Index (V₂ ⊕ {f // f ∉ K}) =>
          (summand Q O i ν (freshMark mk₁) mk₁ Sum.inl π₁ I₁ x.1).join
            (summand Q O i ν (freshMark mk₂) mk₂ Sum.inl π₂ I₂ x.2) := fun K => by
    have := hfin K
    have := finite_index (V₂ ⊕ {f // f ∉ K})
    exact sum_join_sum _ _
  simp only [hsum]
  rw [← sum_sigma fun p : Σ K : Finset J, Index (V₁ ⊕ {f // f ∈ K}) × Index (V₂ ⊕ {f // f ∉ K}) =>
    (summand Q O i ν (freshMark mk₁) mk₁ Sum.inl π₁ I₁ p.2.1).join
      (summand Q O i ν (freshMark mk₂) mk₂ Sum.inl π₂ I₂ p.2.2)]
  refine sum_reindex (BothValid π₁ π₂ I₁ I₂) glueIndex (fun p hp => ?_) (fun p p' hp hp' h => glueIndex_injOn hp hp' h)
    (fun x hx => glueIndex_surjOn (valid_of_summand_ne hx)) fun p hp => summand_glueIndex hQ hν mk₁ mk₂ hp
  by_cases h1 : Valid Sum.inl π₁ I₁ p.2.1
  · rw [summand_of_not_valid (r := (Sum.inl : V₂ → V₂ ⊕ {f // f ∉ p.1})) fun h2 => hp ⟨h1, h2⟩]
    exact join_zero _
  · rw [summand_of_not_valid (r := (Sum.inl : V₁ → V₁ ⊕ {f // f ∈ p.1})) h1]
    exact zero_join _

end Split

/-! ### The number of the fresh labels -/

/-- The sum with `j` fresh labels. -/
noncomputable def freshSum (Q : Slab) (O : Observation m) (i : ℕ) (ν : TypedFamily m) (mk : V → Bool) (π' : Setoid V)
    (I' : Set V) (j : ℕ) : Charge (V → Marked m) :=
  slabSum Q O i ν (freshMark mk) mk (Sum.inl : V → V ⊕ Fin j) π' I'

/-- The sum depends on the number of the fresh labels only. -/
theorem slabSum_fresh (hQ : IsSlab Q O) (hν : IsGoodFamily ν) {J : Type} [Finite J] {j : ℕ} (hJ : Nat.card J = j) :
    slabSum Q O i ν (freshMark mk) mk (Sum.inl : V → V ⊕ J) π' I' = freshSum Q O i ν mk π' I' j := by
  let e : V ⊕ J ≃ V ⊕ Fin j := Equiv.sumCongr (Equiv.refl V) (Finite.equivFinOfCardEq hJ)
  have hmk : (freshMark mk : V ⊕ J → Bool) = fun k => (freshMark mk : V ⊕ Fin j → Bool) (e k) := by
    funext k
    rcases k with k | k <;> rfl
  have hroot : e ∘ (Sum.inl : V → V ⊕ J) = Sum.inl := rfl
  rw [hmk, slabSum_relabel hQ hν e, hroot]
  rfl

theorem freshSum_eq_zero (hQ : IsSlab Q O) (hν : IsGoodFamily ν) {j : ℕ} (hj : Q.freshBound (Nat.card V) < j) :
    freshSum Q O i ν mk π' I' j = 0 := by
  refine slabSum_eq_zero hQ hν ?_
  rw [Nat.card_sum, Nat.card_fin]
  refine lt_of_le_of_lt ?_ (lt_of_lt_of_le hj (Nat.le_add_left _ _))
  unfold Slab.freshBound
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _))

/-- One slab as a sum over all numbers of fresh labels. -/
theorem stepCharge_eq_sum (hQ : IsSlab Q O) (hν : IsGoodFamily ν) (mk : V → Bool) (π' : Setoid V) (I' : Set V) :
    stepCharge Q O i ν V mk π' I' =
      Measure.sum fun j : ℕ => ENNReal.ofReal (activity Q.ε ^ j / j.factorial) • freshSum Q O i ν mk π' I' j := by
  rw [stepCharge_eq]
  exact finset_sum_eq_sum (f := fun j => ENNReal.ofReal (activity Q.ε ^ j / j.factorial) • freshSum Q O i ν mk π' I' j)
    fun j hj => by rw [freshSum_eq_zero hQ hν hj, smul_zero]

theorem activity_nonneg (ε : ℝ) : 0 ≤ activity ε := inv_nonneg.2 (sq_nonneg ε)

/-! ### The four properties -/

omit [Finite V] in
theorem smul_finite {c : ℝ} {μ : Charge (V → Marked m)} (hμ : IsFiniteMeasure μ) :
    IsFiniteMeasure (ENNReal.ofReal c • μ) := μ.smul_finite ENNReal.ofReal_ne_top

theorem stepCharge_finite (hν : IsGoodFamily ν) (mk : V → Bool) (π' : Setoid V) (I' : Set V) :
    IsFiniteMeasure (stepCharge Q O i ν V mk π' I') := by
  rw [stepCharge_eq]
  have : ∀ j : ℕ, IsFiniteMeasure (ENNReal.ofReal (activity Q.ε ^ j / j.factorial) •
      slabSum Q O i ν (freshMark mk) mk (Sum.inl : V → V ⊕ Fin j) π' I') := fun j => smul_finite (slabSum_finite hν)
  infer_instance

theorem stepCharge_regular (hQ : IsSlab Q O) (hν : IsGoodFamily ν) (mk : V → Bool) (π' : Setoid V) (I' : Set V) :
    (stepCharge Q O i ν V mk π' I').map (fun p l => (p.1 l).1) ≪ phaseVolume V := by
  rw [stepCharge_eq_sum hQ hν]
  refine absolutelyContinuous_sum measurable_phases.aemeasurable fun j => ?_
  rw [Measure.map_smul]
  · exact Measure.smul_absolutelyContinuous.trans (slabSum_regular hQ hν Sum.inl_injective)
  · exact measurable_phases.aemeasurable

theorem stepCharge_relabel (hQ : IsSlab Q O) (hν : IsGoodFamily ν) (e : V' ≃ V) (mk : V → Bool) (π' : Setoid V)
    (I' : Set V) : stepCharge Q O i ν V' (fun k => mk (e k)) (π'.comap e) (e ⁻¹' I') =
      Charge.relabel e.symm (stepCharge Q O i ν V mk π' I') := by
  have hG : Measurable fun p : (V → Marked m) × ℤˣ => (p.1 ∘ e.symm.symm, p.2) :=
    (Measurable.of_eval fun l => (measurable_pi_apply (e l)).comp measurable_fst).prodMk measurable_snd
  have hj : ∀ j, freshSum Q O i ν (fun k => mk (e k)) (π'.comap e) (e ⁻¹' I') j =
      Charge.relabel e.symm (freshSum Q O i ν mk π' I' j) := fun j => by
    let e' : V' ⊕ Fin j ≃ V ⊕ Fin j := Equiv.sumCongr e (Equiv.refl _)
    have hmk : (freshMark fun k => mk (e k) : V' ⊕ Fin j → Bool) = fun k => (freshMark mk : V ⊕ Fin j → Bool) (e' k) := by
      funext k
      rcases k with k | k <;> rfl
    have hroot : e' ∘ (Sum.inl : V' → V' ⊕ Fin j) = Sum.inl ∘ e := rfl
    unfold freshSum
    rw [hmk, slabSum_relabel hQ hν e', hroot, slabSum_roots hQ hν e]
  rw [stepCharge_eq_sum hQ hν, stepCharge_eq_sum hQ hν]
  unfold Charge.relabel at hj ⊢
  rw [Measure.map_sum hG.aemeasurable]
  congr 1
  funext j
  rw [hj, Measure.map_smul]
  exact hG.aemeasurable

theorem stepCharge_join (hQ : IsSlab Q O) (hν : IsGoodFamily ν) (mk₁ : V₁ → Bool) (mk₂ : V₂ → Bool) (π₁ : Setoid V₁)
    (π₂ : Setoid V₂) (I₁ : Set V₁) (I₂ : Set V₂) :
    stepCharge Q O i ν (V₁ ⊕ V₂) (Sum.elim mk₁ mk₂) (sumSetoid π₁ π₂) (Sum.inl '' I₁ ∪ Sum.inr '' I₂) =
      (stepCharge Q O i ν V₁ mk₁ π₁ I₁).join (stepCharge Q O i ν V₂ mk₂ π₂ I₂) := by
  have hsplit : ∀ j, freshSum Q O i ν (Sum.elim mk₁ mk₂) (sumSetoid π₁ π₂) (Sum.inl '' I₁ ∪ Sum.inr '' I₂) j =
      ∑ K : Finset (Fin j), (freshSum Q O i ν mk₁ π₁ I₁ K.card).join (freshSum Q O i ν mk₂ π₂ I₂ (j - K.card)) := by
    intro j
    unfold freshSum
    rw [slabSum_split hQ hν, Measure.sum_fintype]
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [slabSum_fresh hQ hν (J := {f // f ∈ K}) (j := K.card) (by simp),
      slabSum_fresh hQ hν (J := {f // f ∉ K}) (j := j - K.card) (by simp [Fintype.card_subtype_compl])]
    rfl
  have hfin : ∀ j, IsFiniteMeasure (freshSum Q O i ν mk₂ π₂ I₂ j) := fun j => slabSum_finite hν
  have hfin' : ∀ j : ℕ, IsFiniteMeasure
      (ENNReal.ofReal (activity Q.ε ^ j / j.factorial) • freshSum Q O i ν mk₂ π₂ I₂ j) := fun j => smul_finite (hfin j)
  rw [stepCharge_eq_sum hQ hν, stepCharge_eq_sum hQ hν, stepCharge_eq_sum hQ hν, sum_join_sum]
  simp only [hsplit]
  rw [binomial_sum (activity_nonneg Q.ε) fun a b => (freshSum Q O i ν mk₁ π₁ I₁ a).join (freshSum Q O i ν mk₂ π₂ I₂ b)]
  congr 1
  funext p
  exact (smul_join_smul _ _ _ _ ENNReal.ofReal_ne_top).symm

end FactorizationAux

open FactorizationAux in
/-- **One slab keeps the product structure.** -/
theorem stepCharge_good (hTR : TruncatedFlowRegular) {Q : Slab} (hε : 0 < Q.ε) (hτ : 0 < Q.τ) (hΛ : 1 ≤ Q.Λ) {m : ℕ}
    {O : Observation m} (hO : O.start ≤ O.stop) (i : ℕ) {ν : TypedFamily m} (hν : IsGoodFamily ν) :
    IsGoodFamily (stepCharge Q O i ν) := by
  have hQ : IsSlab Q O := ⟨hTR, hε, hτ, hΛ, hO⟩
  exact ⟨fun _ _ mk π I => stepCharge_finite hν mk π I, fun _ _ mk π I => stepCharge_regular hQ hν mk π I,
    fun _ _ _ _ e mk π I => stepCharge_relabel hQ hν e mk π I,
    fun _ _ _ _ mk₁ mk₂ π₁ π₂ I₁ I₂ => stepCharge_join hQ hν mk₁ mk₂ π₁ π₂ I₁ I₂⟩

end HardSphereFluctuations.Proofs.Kinetic
