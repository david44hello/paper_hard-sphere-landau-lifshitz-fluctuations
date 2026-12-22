-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.SlabMeasurable
public import HardSphereFluctuations.Proofs.Kinetic.Expansion.ContactTimes.Null
public import HardSphereFluctuations.Proofs.Kinetic.Expansion.ContactTimes.Paths

@[expose] public section

/-!
# Contacts at the same time

The contacts of the juxtaposed evolutions of the clusters happen at different times for almost every start, apart from
several contacts between the same two clusters. If a cluster `D` takes part in only one of two contacts, fix the starts of
the other clusters. The other contact then has countably many possible times `s`, and for a fixed `s` the condition
`|x_p(s) - x_q(s)| = ε` with `p ∈ D` is a null set, because the flow of `D` pulls null sets back to null sets.
-/

namespace HardSphereFluctuations.Proofs.Kinetic

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

variable {V : Type} [Finite V] {Q : Slab}

/-- At a fixed time no two particles have the distance `ε`, for almost every start. -/
theorem ae_dist_ne (hTR : TruncatedFlowRegular) (hε : 0 < Q.ε) (hτ : 0 < Q.τ) (𝒞 : Setoid V) {t : ℝ} (ht : t ∈ Icc 0 Q.τ) :
    ∀ᵐ X ∂(phaseVolume V), ∀ a b : V, a ≠ b →
      norm3 (sub3 (Q.clusterFlow 𝒞 X t a).1 (Q.clusterFlow 𝒞 X t b).1) ≠ Q.ε := by
  obtain ⟨hm, hac⟩ := clusterFlow_regular hTR hε hτ 𝒞 ht
  simp only [ae_all_iff]
  intro a b hab
  exact ae_of_ae_map hm (hac.ae_le (ContactTimesAux.ae_distance_ne hε hab))

namespace ContactTimesAux

/-! ### Two contacts such that one cluster takes part in only one of them -/

/-- At some time in `[0, τ]` both pairs have the distance `ε`. -/
def Coincide (Q : Slab) (𝒞 : Setoid V) (a b a' b' : V) (X : V → Phase) : Prop :=
  ∃ t ∈ Icc 0 Q.τ, gap Q 𝒞 X t a b = Q.ε ∧ gap Q 𝒞 X t a' b' = Q.ε

theorem coincide_iff (hτ : 0 < Q.τ) (𝒞 : Setoid V) (a b a' b' : V) (X : V → Phase) :
    Coincide Q 𝒞 a b a' b' X ↔ ∀ n : ℕ, ∃ q : ℚ, (q : ℝ) ∈ Icc 0 Q.τ ∧
      |gap Q 𝒞 X q a b - Q.ε| + |gap Q 𝒞 X q a' b' - Q.ε| < 1 / (n + 1) := by
  have hc : ContinuousOn (fun t => |gap Q 𝒞 X t a b - Q.ε| + |gap Q 𝒞 X t a' b' - Q.ε|) (Icc 0 Q.τ) :=
    ((gap_continuousOn Q 𝒞 X a b).sub continuousOn_const).abs.add
      ((gap_continuousOn Q 𝒞 X a' b').sub continuousOn_const).abs
  rw [← exists_zero_iff hτ hc fun t => add_nonneg (abs_nonneg _) (abs_nonneg _)]
  refine exists_congr fun t => and_congr_right fun _ => ?_
  rw [add_eq_zero_iff_of_nonneg (abs_nonneg _) (abs_nonneg _), abs_eq_zero, abs_eq_zero, sub_eq_zero, sub_eq_zero]

theorem gap_aemeasurable (hTR : TruncatedFlowRegular) (hε : 0 < Q.ε) (hτ : 0 < Q.τ) (𝒞 : Setoid V) {t : ℝ}
    (ht : t ∈ Icc 0 Q.τ) (a b : V) : AEMeasurable (fun X => gap Q 𝒞 X t a b) (phaseVolume V) := by
  have h : Measurable fun Y : V → Phase => norm3 (sub3 (Y a).1 (Y b).1) :=
    measurable_dist3.comp (by unfold sub3; fun_prop)
  exact h.comp_aemeasurable (clusterFlow_regular hTR hε hτ 𝒞 ht).1

theorem coincide_nullMeasurable (hTR : TruncatedFlowRegular) (hε : 0 < Q.ε) (hτ : 0 < Q.τ) (𝒞 : Setoid V)
    (a b a' b' : V) : NullMeasurableSet {X | Coincide Q 𝒞 a b a' b' X} (phaseVolume V) := by
  simp only [coincide_iff hτ, ofPred_forall, ofPred_exists]
  refine NullMeasurableSet.iInter fun n => NullMeasurableSet.iUnion fun q => ?_
  by_cases hq : (q : ℝ) ∈ Icc 0 Q.τ
  · simp only [hq, true_and]
    exact nullMeasurableSet_lt
      ((continuous_abs.measurable.comp_aemeasurable ((gap_aemeasurable hTR hε hτ 𝒞 hq a b).sub_const _)).add
        (continuous_abs.measurable.comp_aemeasurable ((gap_aemeasurable hTR hε hτ 𝒞 hq a' b').sub_const _)))
      aemeasurable_const
  · simp [hq]

/-- For fixed starts outside the class of `a`, and a fixed time, almost no start of this class gives the distance `ε`. -/
theorem ae_gap_ne (hTR : TruncatedFlowRegular) (hε : 0 < Q.ε) (hτ : 0 < Q.τ) (𝒞 : Setoid V) {t : ℝ}
    (ht : t ∈ Icc 0 Q.τ) {a b : V} (hab : a ≠ b) (G : (ClassOf 𝒞 (Quotient.mk 𝒞 a) → Phase) → V → Phase)
    (hin : ∀ x (k : ClassOf 𝒞 (Quotient.mk 𝒞 a)), G x k = x k)
    (hout : ∀ x x' k, Quotient.mk 𝒞 k ≠ Quotient.mk 𝒞 a → G x k = G x' k) :
    ∀ᵐ x ∂(phaseVolume (ClassOf 𝒞 (Quotient.mk 𝒞 a))), gap Q 𝒞 (G x) t a b ≠ Q.ε := by
  have hG : ∀ x, (fun k : ClassOf 𝒞 (Quotient.mk 𝒞 a) => G x k) = x := fun x => funext (hin x)
  by_cases hb : Quotient.mk 𝒞 b = Quotient.mk 𝒞 a
  · have hne : (⟨a, rfl⟩ : ClassOf 𝒞 (Quotient.mk 𝒞 a)) ≠ ⟨b, hb⟩ := fun h => hab (congrArg Subtype.val h)
    filter_upwards [ae_flow_distance_ne hTR hε hτ ht hne] with x hx
    rwa [gap, clusterFlow_eq Q 𝒞 (G x) t (rfl : Quotient.mk 𝒞 a = _), clusterFlow_eq Q 𝒞 (G x) t hb, hG]
  · filter_upwards [ae_flow_point_ne hTR hε hτ ht (⟨a, rfl⟩ : ClassOf 𝒞 (Quotient.mk 𝒞 a))
      (Q.clusterFlow 𝒞 (G fun _ => 0) t b).1] with x hx
    rwa [gap, clusterFlow_eq Q 𝒞 (G x) t (rfl : Quotient.mk 𝒞 a = _), hG,
      clusterFlow_congr Q 𝒞 (X := G x) (X' := G fun _ => 0) fun k hk => hout _ _ k (hk.trans_ne hb)]

/-- **If the cluster of `a` contains neither `a'` nor `b'`, then the pairs `a, b` and `a', b'` almost never have the
distance `ε` at the same time.** -/
theorem ae_not_coincide (hTR : TruncatedFlowRegular) (hε : 0 < Q.ε) (hτ : 0 < Q.τ) (𝒞 : Setoid V) {a b a' b' : V}
    (hab : a ≠ b) (hab' : a' ≠ b') (ha' : Quotient.mk 𝒞 a' ≠ Quotient.mk 𝒞 a)
    (hb' : Quotient.mk 𝒞 b' ≠ Quotient.mk 𝒞 a) : ∀ᵐ X ∂(phaseVolume V), ¬ Coincide Q 𝒞 a b a' b' X := by
  classical
  let := Fintype.ofFinite V
  let A : V → Prop := fun l => Quotient.mk 𝒞 l = Quotient.mk 𝒞 a
  let e := (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : V => Phase) A).trans MeasurableEquiv.prodComm
  have he : MeasurePreserving e volume (volume.prod volume) :=
    Measure.measurePreserving_swap.comp (volume_preserving_piEquivPiSubtypeProd (fun _ : V => Phase) A)
  have hs : MeasurePreserving e.symm (volume.prod volume) volume := he.symm e
  have hin : ∀ y x (k : ClassOf 𝒞 (Quotient.mk 𝒞 a)), e.symm (y, x) k = x k := fun y x k => dite_eq_left k.2
  have hout : ∀ y x k (hk : ¬ A k), e.symm (y, x) k = y ⟨k, hk⟩ := fun y x k hk => dite_eq_right hk
  have hrat : ∀ᵐ X : V → Phase, ∀ q : ℚ, (q : ℝ) ∈ Icc 0 Q.τ → gap Q 𝒞 X q a' b' ≠ Q.ε := by
    rw [← phaseVolume_eq V]
    simp only [ae_all_iff]
    intro q hq
    filter_upwards [ae_dist_ne hTR hε hτ 𝒞 hq] with X hX using hX a' b' hab'
  have hB : NullMeasurableSet {X | Coincide Q 𝒞 a b a' b' X} := by
    have h := coincide_nullMeasurable hTR hε hτ 𝒞 a b a' b'
    rwa [phaseVolume_eq V] at h
  rw [phaseVolume_eq V]
  change volume {X | ¬ ¬ Coincide Q 𝒞 a b a' b' X} = 0
  simp only [not_not]
  rw [← hs.measure_preimage hB, Measure.prod_apply₀ (hB.preimage hs.quasiMeasurePreserving)]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  have hbot : (ae (volume : Measure (ClassOf 𝒞 (Quotient.mk 𝒞 a) → Phase))).NeBot := by
    rw [← phaseVolume_eq (ClassOf 𝒞 (Quotient.mk 𝒞 a))]
    infer_instance
  filter_upwards [Measure.ae_ae_of_ae_prod (hs.quasiMeasurePreserving.ae hrat)] with y hy
  obtain ⟨x₀, hx₀⟩ := hbot.nonempty_of_mem hy
  have hS := countable_gap_times Q 𝒞 hε (e.symm (y, x₀)) a' b' hx₀
  have hfix : ∀ x l t, ¬ A l → Q.clusterFlow 𝒞 (e.symm (y, x)) t l = Q.clusterFlow 𝒞 (e.symm (y, x₀)) t l :=
    fun x l t hl => clusterFlow_congr Q 𝒞 (fun k hk => by
      have hk' : ¬ A k := fun h => hl (hk.symm.trans h)
      rw [hout y x k hk', hout y x₀ k hk']) t
  have hslice : ∀ᵐ x : ClassOf 𝒞 (Quotient.mk 𝒞 a) → Phase, ∀ t ∈ {t | t ∈ Icc 0 Q.τ ∧
      gap Q 𝒞 (e.symm (y, x₀)) t a' b' = Q.ε}, gap Q 𝒞 (e.symm (y, x)) t a b ≠ Q.ε := by
    rw [ae_ball_iff hS, ← phaseVolume_eq (ClassOf 𝒞 (Quotient.mk 𝒞 a))]
    exact fun t ht => ae_gap_ne hTR hε hτ 𝒞 ht.1 hab (fun x => e.symm (y, x)) (hin y) fun x x' k hk => by
      rw [hout y x k hk, hout y x' k hk]
  refine measure_eq_zero_iff_ae_notMem.2 (hslice.mono fun x hx => ?_)
  rintro ⟨t, ht, h1, h2⟩
  refine hx t ⟨ht, ?_⟩ h1
  rw [← h2, gap, gap, hfix x a' t ha', hfix x b' t hb']

/-! ### Two contacts inside one cluster -/

theorem meets_iff {W : Type} [Finite W] (ε : ℝ) (Z : ℝ → W → Phase) (t : ℝ) (a b : W) :
    Meets ε Z t a b ↔ 0 < t ∧ a ≠ b ∧ norm3 (sub3 (Z t a).1 (Z t b).1) = ε ∧
      dot3 (sub3 (limUnder (𝓝[<] t) fun s => (Z s a).2) (limUnder (𝓝[<] t) fun s => (Z s b).2))
        (sub3 (Z t a).1 (Z t b).1) < 0 := by
  simp only [Meets, IsIncomingContact, onFin, preVelocity, Equiv.symm_apply_apply, ne_eq, EmbeddingLike.apply_eq_iff_eq]

theorem dynamics_isMotion {ε T : ℝ} {rule : CollisionRule} {N : ℕ} {z : Fin N → Phase}
    (h : ∃ Z, IsSphereMotion ε T rule z Z) : IsSphereMotion ε T rule z (sphereDynamics ε T rule N z) := by
  unfold sphereDynamics
  rw [dite_eq_left h]
  exact h.choose_spec

/-- Contacts at the same time in the autonomous evolution of one cluster are the same contact. -/
theorem ae_flow_contact_times {W : Type} [Finite W] (hTR : TruncatedFlowRegular) (hε : 0 < Q.ε) (hτ : 0 < Q.τ) :
    ∀ᵐ X ∂(phaseVolume W), ∀ t ∈ Ioc 0 Q.τ, ∀ a b a' b' : W, Meets Q.ε (Q.flow X) t a b →
      Meets Q.ε (Q.flow X) t a' b' → (a' = a ∧ b' = b) ∨ (a' = b ∧ b' = a) := by
  have h := (quasiMeasurePreserving_rename W).ae (hTR Q.ε Q.τ Q.Λ Q.Γ (Nat.card W) hε hτ).1
  filter_upwards [h] with X hX t ht a b a' b' h1 h2
  obtain ⟨Z, hZ, hties⟩ := hX
  have hD := dynamics_isMotion ⟨Z, hZ⟩
  have hflow : onFin (Q.flow X) = sphereDynamics Q.ε Q.τ (slabRule Q.ε Q.τ Q.Λ Q.Γ) (Nat.card W)
      fun k => X ((Finite.equivFin W).symm k) := by
    funext s k
    simp [onFin, Slab.flow]
  have heq := motion_unique hε (slabRule_fair Q.ε Q.τ Q.Λ Q.Γ) hD hZ
  have hpre := TrajectoryAux.preVelocity_congr ht.1 fun s hs => heq ⟨hs.1, hs.2.le.trans ht.2⟩
  have hc : ∀ i j, IsIncomingContact Q.ε (onFin (Q.flow X)) t i j → IsIncomingContact Q.ε Z t i j := fun i j hij => by
    rw [hflow] at hij
    exact (TrajectoryAux.contact_congr hpre (heq ⟨ht.1.le, ht.2⟩)).1 hij
  simpa only [EmbeddingLike.apply_eq_iff_eq] using hties t ⟨ht.1.le, ht.2⟩ _ _ _ _ (hc _ _ h1) (hc _ _ h2)

/-- A contact of two labels of the class `q` is a contact of the autonomous evolution of this class. -/
theorem meets_class {𝒞 : Setoid V} {X : V → Phase} {t : ℝ} {a b : V} {q : Quotient 𝒞} (ha : Quotient.mk 𝒞 a = q)
    (hb : Quotient.mk 𝒞 b = q) (h : Meets Q.ε (Q.clusterFlow 𝒞 X) t a b) :
    Meets Q.ε (Q.flow (V := ClassOf 𝒞 q) fun k => X k) t ⟨a, ha⟩ ⟨b, hb⟩ := by
  rw [meets_iff] at h ⊢
  simp only [clusterFlow_eq Q 𝒞 X _ ha, clusterFlow_eq Q 𝒞 X _ hb] at h
  exact ⟨h.1, fun hab => h.2.1 (congrArg Subtype.val hab), h.2.2⟩

/-- Contacts at the same time inside one cluster are the same contact. -/
theorem ae_same_class (hTR : TruncatedFlowRegular) (hε : 0 < Q.ε) (hτ : 0 < Q.τ) (𝒞 : Setoid V) :
    ∀ᵐ X ∂(phaseVolume V), ∀ t ∈ Ioc 0 Q.τ, ∀ a b a' b' : V, Quotient.mk 𝒞 b = Quotient.mk 𝒞 a →
      Quotient.mk 𝒞 a' = Quotient.mk 𝒞 a → Quotient.mk 𝒞 b' = Quotient.mk 𝒞 a →
      Meets Q.ε (Q.clusterFlow 𝒞 X) t a b → Meets Q.ε (Q.clusterFlow 𝒞 X) t a' b' →
      (a' = a ∧ b' = b) ∨ (a' = b ∧ b' = a) := by
  have h : ∀ᵐ X ∂(phaseVolume V), ∀ q : Quotient 𝒞, ∀ t ∈ Ioc 0 Q.τ, ∀ a b a' b' : ClassOf 𝒞 q,
      Meets Q.ε (Q.flow fun k : ClassOf 𝒞 q => X k) t a b → Meets Q.ε (Q.flow fun k : ClassOf 𝒞 q => X k) t a' b' →
        (a' = a ∧ b' = b) ∨ (a' = b ∧ b' = a) :=
    ae_all_iff.2 fun q => (quasiMeasurePreserving_class 𝒞 q).ae (ae_flow_contact_times hTR hε hτ)
  filter_upwards [h] with X hX t ht a b a' b' hb ha' hb' h1 h2
  simpa only [Subtype.mk.injEq] using hX _ t ht _ _ _ _ (meets_class rfl hb h1) (meets_class ha' hb' h2)

theorem gap_of_meets {𝒞 : Setoid V} {X : V → Phase} {t : ℝ} {a b : V} (h : Meets Q.ε (Q.clusterFlow 𝒞 X) t a b) :
    a ≠ b ∧ gap Q 𝒞 X t a b = Q.ε ∧ gap Q 𝒞 X t b a = Q.ε := by
  obtain ⟨-, hab, hd, -⟩ := (meets_iff _ _ _ _ _).1 h
  refine ⟨hab, hd, ?_⟩
  rw [← hd]
  simp only [gap, norm3, normSq3, dot3, sub3, Fin.sum_univ_three]
  congr 1
  ring

end ContactTimesAux

open ContactTimesAux

/-- Two contacts at the same time are the same contact, or both are between the same two clusters. -/
theorem ae_contact_times (hTR : TruncatedFlowRegular) (hε : 0 < Q.ε) (hτ : 0 < Q.τ) (𝒞 : Setoid V) :
    ∀ᵐ X ∂(phaseVolume V), ∀ t ∈ Ioc 0 Q.τ, ∀ a b a' b' : V, Meets Q.ε (Q.clusterFlow 𝒞 X) t a b →
      Meets Q.ε (Q.clusterFlow 𝒞 X) t a' b' → (a' = a ∧ b' = b) ∨ (a' = b ∧ b' = a) ∨
        (¬ 𝒞 a b ∧ ((𝒞 a' a ∧ 𝒞 b' b) ∨ (𝒞 a' b ∧ 𝒞 b' a))) := by
  have hdiff : ∀ᵐ X ∂(phaseVolume V), ∀ a b a' b' : V, a ≠ b → a' ≠ b' → Quotient.mk 𝒞 a' ≠ Quotient.mk 𝒞 a →
      Quotient.mk 𝒞 b' ≠ Quotient.mk 𝒞 a → ¬ Coincide Q 𝒞 a b a' b' X := by
    simp only [ae_all_iff]
    exact fun a b a' b' hab hab' ha' hb' => ae_not_coincide hTR hε hτ 𝒞 hab hab' ha' hb'
  filter_upwards [ae_same_class hTR hε hτ 𝒞, hdiff] with X hsame hX t ht a b a' b' h1 h2
  have htI : t ∈ Icc 0 Q.τ := ⟨ht.1.le, ht.2⟩
  obtain ⟨hab, g1, g1'⟩ := gap_of_meets h1
  obtain ⟨hab', g2, g2'⟩ := gap_of_meets h2
  have ka : Quotient.mk 𝒞 a' = Quotient.mk 𝒞 a ∨ Quotient.mk 𝒞 b' = Quotient.mk 𝒞 a := by
    by_contra! h
    exact hX a b a' b' hab hab' h.1 h.2 ⟨t, htI, g1, g2⟩
  have kb : Quotient.mk 𝒞 a' = Quotient.mk 𝒞 b ∨ Quotient.mk 𝒞 b' = Quotient.mk 𝒞 b := by
    by_contra! h
    exact hX b a a' b' hab.symm hab' h.1 h.2 ⟨t, htI, g1', g2⟩
  have ka' : Quotient.mk 𝒞 a = Quotient.mk 𝒞 a' ∨ Quotient.mk 𝒞 b = Quotient.mk 𝒞 a' := by
    by_contra! h
    exact hX a' b' a b hab' hab h.1 h.2 ⟨t, htI, g2, g1⟩
  have kb' : Quotient.mk 𝒞 a = Quotient.mk 𝒞 b' ∨ Quotient.mk 𝒞 b = Quotient.mk 𝒞 b' := by
    by_contra! h
    exact hX b' a' a b hab'.symm hab h.1 h.2 ⟨t, htI, g2', g1⟩
  have hrel : ∀ k l : V, 𝒞 k l ↔ Quotient.mk 𝒞 k = Quotient.mk 𝒞 l := fun k l => Quotient.eq.symm
  simp only [hrel]
  by_cases hcl : Quotient.mk 𝒞 a = Quotient.mk 𝒞 b
  · have ha' : Quotient.mk 𝒞 a' = Quotient.mk 𝒞 a := ka'.elim Eq.symm fun h => h.symm.trans hcl.symm
    have hb' : Quotient.mk 𝒞 b' = Quotient.mk 𝒞 a := kb'.elim Eq.symm fun h => h.symm.trans hcl.symm
    exact (hsame t ht a b a' b' hcl.symm ha' hb' h1 h2).imp_right Or.inl
  · refine Or.inr (Or.inr ⟨hcl, ?_⟩)
    rcases ka with h | h <;> rcases kb with h' | h'
    · exact absurd (h.symm.trans h') hcl
    · exact Or.inl ⟨h, h'⟩
    · exact Or.inr ⟨h', h⟩
    · exact absurd (h.symm.trans h') hcl

end HardSphereFluctuations.Proofs.Kinetic
