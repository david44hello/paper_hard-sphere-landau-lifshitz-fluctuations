-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Trajectory.Motion

@[expose] public section

/-!
# Elementary facts on the motion of the spheres

They hold for every configuration, since a configuration without a motion moves by free flight.
-/

namespace HardSphereFluctuations.Proofs.Kinetic

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

namespace TrajectoryAux

/-! ### The pasted rule -/

/-- The slab collisions before `t` only depend on the past of `t`. -/
theorem slabCollisions_congr (ε τ : ℝ) {N : ℕ} {Z Z' : ℝ → Fin N → Phase} {t : ℝ}
    (h : ∀ s ∈ Ico 0 t, Z s = Z' s) : slabCollisions ε τ Z t = slabCollisions ε τ Z' t := by
  ext e
  simp only [slabCollisions, mem_ofPred_eq]
  refine and_congr_right fun _ => and_congr_right fun het => and_congr_right fun _ => ?_
  by_cases h0 : 0 < e.1
  · exact isCollision_congr (preVelocity_congr h0 fun s hs => h s ⟨hs.1, hs.2.trans het⟩) (h e.1 ⟨h0.le, het⟩)
  · exact ⟨fun hc => absurd hc.1.1 h0, fun hc => absurd hc.1.1 h0⟩

/-- Reversing one edge does not change the generated equivalence relation. -/
theorem eqvGen_flip {α : Type*} {S : α → α → Prop} {i j a b : α}
    (h : Relation.EqvGen (fun a b => (a = i ∧ b = j) ∨ S a b) a b) :
    Relation.EqvGen (fun a b => (a = j ∧ b = i) ∨ S a b) a b := by
  induction h with
  | rel a b hab =>
    rcases hab with ⟨rfl, rfl⟩ | hab
    · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl ⟨rfl, rfl⟩))
    · exact Relation.EqvGen.rel _ _ (Or.inr hab)
  | refl a => exact Relation.EqvGen.refl a
  | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans a b c _ _ ih ih' => exact ih.trans _ _ _ ih'

theorem mergedCluster_subset (ε τ : ℝ) {N : ℕ} (Z : ℝ → Fin N → Phase) (t : ℝ) (i j : Fin N) :
    mergedCluster ε τ Z t i j ⊆ mergedCluster ε τ Z t j i := fun _ hk =>
  (Relation.EqvGen.rel j i (Or.inl ⟨rfl, rfl⟩)).trans _ _ _ (eqvGen_flip hk)

theorem mergedCluster_comm (ε τ : ℝ) {N : ℕ} (Z : ℝ → Fin N → Phase) (t : ℝ) (i j : Fin N) :
    mergedCluster ε τ Z t i j = mergedCluster ε τ Z t j i :=
  (mergedCluster_subset ε τ Z t i j).antisymm (mergedCluster_subset ε τ Z t j i)

end TrajectoryAux

open TrajectoryAux

theorem hardSphereRule_fair : IsFairRule hardSphereRule := ⟨fun _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ _ _ _ => trivial⟩

theorem pastedRule_fair (ε τ : ℝ) (Γ L : ℕ) : IsFairRule (pastedRule ε τ Γ L) := by
  refine ⟨fun N Z t i j h => ?_, fun N Z Z' t _ hpast i j h => ?_⟩
  · unfold pastedRule at h ⊢
    rwa [mergedCluster_comm ε τ Z t j i]
  · have hs := slabCollisions_congr ε τ hpast
    have hm : mergedCluster ε τ Z t i j = mergedCluster ε τ Z' t i j := by
      simp only [mergedCluster, hs]
    unfold pastedRule at h ⊢
    rwa [← hs, ← hm]

/-- The conditions of `IsSphereMotion` determine the motion on `[0, T]`. -/
theorem motion_unique {ε T : ℝ} (hε : 0 < ε) {rule : CollisionRule} (hrule : IsFairRule rule) {N : ℕ}
    {z : Fin N → Phase} {Z Z' : ℝ → Fin N → Phase} (hZ : IsSphereMotion ε T rule z Z)
    (hZ' : IsSphereMotion ε T rule z Z') : EqOn Z Z' (Icc 0 T) :=
  interval_induction (hZ.initial.trans hZ'.initial.symm) (fun _ ht h => agree_left hrule hZ hZ' ht h)
    fun _ ht h => agree_right hZ hZ' ht h

theorem dynamics_zero (ε T : ℝ) (rule : CollisionRule) (N : ℕ) (z : Fin N → Phase) :
    sphereDynamics ε T rule N z 0 = z := by
  unfold sphereDynamics
  split_ifs with h
  · exact h.choose_spec.initial
  · funext i; simp

namespace TrajectoryAux

/-! ### The two cases of the dynamics -/

/-- The dynamics is a motion, or all particles fly freely for all times. -/
theorem dynamics_cases (ε T : ℝ) (rule : CollisionRule) (N : ℕ) (z : Fin N → Phase) :
    IsSphereMotion ε T rule z (sphereDynamics ε T rule N z) ∨
      ∀ t i, sphereDynamics ε T rule N z t i = ((z i).1 + t • (z i).2, (z i).2) := by
  unfold sphereDynamics
  split_ifs with h
  · exact Or.inl h.choose_spec
  · exact Or.inr fun _ _ => rfl

end TrajectoryAux

/-- Conservation of the kinetic energy. -/
theorem dynamics_energy {ε T : ℝ} (hε : 0 < ε) {rule : CollisionRule} (hrule : IsFairRule rule) (N : ℕ)
    (z : Fin N → Phase) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∑ i, normSq3 (sphereDynamics ε T rule N z t i).2 = ∑ i, normSq3 (z i).2 := by
  rcases dynamics_cases ε T rule N z with h | h
  · exact motion_energy hε hrule h t ht
  · simp only [h]

/-- Each particle has a right-continuous path with left limits. -/
theorem dynamics_cadlag (ε T : ℝ) (rule : CollisionRule) (N : ℕ) (z : Fin N → Phase) (i : Fin N) :
    IsCadlag fun t : Icc (0 : ℝ) T => sphereDynamics ε T rule N z t i := by
  rcases dynamics_cases ε T rule N z with h | h
  · exact motion_cadlag h i
  · simp only [h]
    exact Continuous.isCadlag (by fun_prop)

/-- Free flight over an interval without a collision of the particle. -/
theorem dynamics_free_flight {ε T : ℝ} (hε : 0 < ε) (rule : CollisionRule) (N : ℕ) (z : Fin N → Phase) (i : Fin N)
    {u w : ℝ} (hu : 0 ≤ u) (hw : w ≤ T)
    (hfree : ∀ s ∈ Ioc u w, ∀ j, ¬ IsCollision ε (sphereDynamics ε T rule N z) s i j) :
    ∀ t ∈ Icc u w, sphereDynamics ε T rule N z t i =
      ((sphereDynamics ε T rule N z u i).1 + (t - u) • (sphereDynamics ε T rule N z u i).2,
        (sphereDynamics ε T rule N z u i).2) := by
  intro t ht
  rcases dynamics_cases ε T rule N z with h | h
  · refine h.flight i u t hu ht.1 (ht.2.trans hw) fun r hr j hc hacc => ?_
    have hrw : r ≤ w := hr.2.trans ht.2
    exact hfree r ⟨hr.1, hrw⟩ j (isCollision_of_accepted hε h ⟨hu.trans hr.1.le, hrw.trans hw⟩ hc hacc)
  · simp only [h]
    refine Prod.ext ?_ rfl
    simp only [add_assoc, ← add_smul]
    congr 2
    ring

namespace TrajectoryAux

/-! ### Speeds -/

theorem norm3_nonneg (v : Vec3) : 0 ≤ norm3 v := Real.sqrt_nonneg _

/-- Each speed is at most the square root of the energy. -/
theorem speed_le_sqrt_energy {ε T : ℝ} (hε : 0 < ε) {rule : CollisionRule} (hrule : IsFairRule rule) (N : ℕ)
    (z : Fin N → Phase) (i : Fin N) {t : ℝ} (ht : t ∈ Icc 0 T) :
    norm3 (sphereDynamics ε T rule N z t i).2 ≤ √(∑ j, normSq3 (z j).2) := by
  rw [← dynamics_energy hε hrule N z ht]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum
    (f := fun j => normSq3 (sphereDynamics ε T rule N z t j).2) (fun j _ => normSq3_nonneg _)
    (Finset.mem_univ i))

end TrajectoryAux

/-- The speed of a particle is at most `V`, and `V² ≤ ∑_j |v_j|²`. -/
theorem speed_le_maxSpeed {ε T : ℝ} (hε : 0 < ε) {rule : CollisionRule} (hrule : IsFairRule rule) (N : ℕ)
    (z : Fin N → Phase) (i : Fin N) :
    (∀ t ∈ Icc 0 T, norm3 (sphereDynamics ε T rule N z t i).2 ≤ maxSpeed T (sphereDynamics ε T rule) N z i) ∧
      0 ≤ maxSpeed T (sphereDynamics ε T rule) N z i ∧
      maxSpeed T (sphereDynamics ε T rule) N z i ^ 2 ≤ ∑ j, normSq3 (z j).2 := by
  have hbound : ∀ t : Icc (0 : ℝ) T, norm3 (sphereDynamics ε T rule N z t i).2 ≤ √(∑ j, normSq3 (z j).2) :=
    fun t => speed_le_sqrt_energy hε hrule N z i t.2
  have hnonneg : 0 ≤ maxSpeed T (sphereDynamics ε T rule) N z i := Real.iSup_nonneg fun _ => norm3_nonneg _
  refine ⟨fun t ht => ?_, hnonneg, ?_⟩
  · exact le_ciSup (f := fun t : Icc (0 : ℝ) T => norm3 (sphereDynamics ε T rule N z t i).2)
      ⟨_, forall_mem_range.2 hbound⟩ ⟨t, ht⟩
  · have hle : maxSpeed T (sphereDynamics ε T rule) N z i ≤ √(∑ j, normSq3 (z j).2) :=
      Real.iSup_le hbound (Real.sqrt_nonneg _)
    calc maxSpeed T (sphereDynamics ε T rule) N z i ^ 2 ≤ √(∑ j, normSq3 (z j).2) ^ 2 :=
          pow_le_pow_left₀ hnonneg hle 2
      _ = ∑ j, normSq3 (z j).2 := Real.sq_sqrt (Finset.sum_nonneg fun j _ => normSq3_nonneg _)

namespace TrajectoryAux

/-! ### Reduction to countably many times -/

/-- The rational times in `[u, w]` and the time `w`. -/
def testTimes (u w : ℝ) : Set ℝ := {q | q ∈ Icc u w ∧ (q = w ∨ q ∈ range ((↑) : ℚ → ℝ))}

theorem countable_testTimes (u w : ℝ) : (testTimes u w).Countable := by
  refine ((countable_singleton w).union (countable_range ((↑) : ℚ → ℝ))).mono ?_
  rintro q ⟨-, hq⟩
  exact hq

/-- The velocity of a particle is constant for a short time after `t`. -/
theorem dynamics_velocity_right (ε T : ℝ) (rule : CollisionRule) (N : ℕ) (z : Fin N → Phase) (i : Fin N)
    {t : ℝ} (ht : t ∈ Ico 0 T) : ∃ b ∈ Ioc t T, ∀ s ∈ Ico t b,
      (sphereDynamics ε T rule N z s i).2 = (sphereDynamics ε T rule N z t i).2 := by
  rcases dynamics_cases ε T rule N z with h | h
  · obtain ⟨b, hb, hfl⟩ := flight_right h ht
    exact ⟨b, hb, fun s hs => by rw [hfl s hs i]⟩
  · exact ⟨T, ⟨ht.2, le_rfl⟩, fun s _ => by simp only [h]⟩

/-- The velocities at the test times are all velocities. -/
theorem exists_testTime (ε : ℝ) {T : ℝ} (rule : CollisionRule) (N : ℕ) (z : Fin N → Phase) (i : Fin N)
    {u w t : ℝ} (hu : 0 ≤ u) (hw : w ≤ T) (ht : t ∈ Icc u w) : ∃ q ∈ testTimes u w,
      (sphereDynamics ε T rule N z q i).2 = (sphereDynamics ε T rule N z t i).2 := by
  rcases ht.2.eq_or_lt with rfl | hlt
  · exact ⟨t, ⟨ht, Or.inl rfl⟩, rfl⟩
  · obtain ⟨b, hb, hv⟩ := dynamics_velocity_right ε T rule N z i ⟨hu.trans ht.1, hlt.trans_le hw⟩
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (lt_min hlt hb.1)
    exact ⟨q, ⟨⟨ht.1.trans hq.le, (hq'.trans_le (min_le_left _ _)).le⟩, Or.inr ⟨q, rfl⟩⟩,
      hv q ⟨hq.le, hq'.trans_le (min_le_right _ _)⟩⟩

/-- The largest speed is a supremum over the test times. -/
theorem maxSpeed_eq_iSup (ε T : ℝ) (rule : CollisionRule) (N : ℕ) (z : Fin N → Phase) (i : Fin N) :
    maxSpeed T (sphereDynamics ε T rule) N z i =
      ⨆ q : testTimes 0 T, norm3 (sphereDynamics ε T rule N z q i).2 := by
  unfold maxSpeed
  refine congrArg sSup (Subset.antisymm ?_ ?_)
  · rintro _ ⟨t, rfl⟩
    obtain ⟨q, hq, hv⟩ := exists_testTime ε rule N z i le_rfl le_rfl t.2
    exact ⟨⟨q, hq⟩, congrArg norm3 hv⟩
  · rintro _ ⟨q, rfl⟩
    exact ⟨⟨q, q.2.1⟩, rfl⟩

/-- A particle with constant velocity on `[u, w]` has no collision in `(u, w]`. -/
theorem no_collision_of_constant {ε : ℝ} {N : ℕ} {Z : ℝ → Fin N → Phase} {i : Fin N} {u w : ℝ}
    (hconst : ∀ t ∈ Icc u w, (Z t i).2 = (Z u i).2) : ∀ s ∈ Ioc u w, ∀ j, ¬ IsCollision ε Z s i j := by
  intro s hs j hc
  refine hc.2 ?_
  rw [hconst s ⟨hs.1.le, hs.2⟩]
  refine (Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)).symm
  filter_upwards [Ioo_mem_nhdsLT hs.1] with r hr
  exact (hconst r ⟨hr.1.le, hr.2.le.trans hs.2⟩).symm

/-- A particle collides in `(u, w]` exactly when its velocity at some test time differs from the one at `u`. -/
theorem exists_collision_iff {ε T : ℝ} (hε : 0 < ε) (rule : CollisionRule) (N : ℕ) (z : Fin N → Phase)
    (i : Fin N) {u w : ℝ} (hu : 0 ≤ u) (hw : w ≤ T) :
    (∃ s ∈ Ioc u w, ∃ j, IsCollision ε (sphereDynamics ε T rule N z) s i j) ↔
      ∃ q ∈ testTimes u w, (sphereDynamics ε T rule N z q i).2 ≠ (sphereDynamics ε T rule N z u i).2 := by
  constructor
  · rintro ⟨s, hs, j, hc⟩
    by_contra! hall
    refine no_collision_of_constant (fun t ht => ?_) s hs j hc
    obtain ⟨q, hq, hv⟩ := exists_testTime ε rule N z i hu hw ht
    rw [← hv, hall q hq]
  · rintro ⟨q, hq, hne⟩
    by_contra! hall
    exact hne (by rw [dynamics_free_flight hε rule N z i hu hw hall q hq.1])

/-! ### Measurability of the records -/

theorem measurable_norm3 : Measurable norm3 := by
  unfold norm3 normSq3 dot3
  fun_prop

theorem particle_aemeasurable {ε T : ℝ} {rule : CollisionRule} {N : ℕ} {ν : Measure (Fin N → Phase)} {t : ℝ}
    (h : AEMeasurable (fun z => sphereDynamics ε T rule N z t) ν) (i : Fin N) :
    AEMeasurable (fun z => sphereDynamics ε T rule N z t i) ν :=
  (measurable_pi_apply i).comp_aemeasurable h

theorem velocity_aemeasurable {ε T : ℝ} {rule : CollisionRule} {N : ℕ} {ν : Measure (Fin N → Phase)} {t : ℝ}
    (h : AEMeasurable (fun z => sphereDynamics ε T rule N z t) ν) (i : Fin N) :
    AEMeasurable (fun z => (sphereDynamics ε T rule N z t i).2) ν :=
  measurable_snd.comp_aemeasurable (particle_aemeasurable h i)

theorem maxSpeed_aemeasurable {ε T : ℝ} {rule : CollisionRule} (N : ℕ) (ν : Measure (Fin N → Phase))
    (hflow : ∀ t ∈ Icc 0 T, AEMeasurable (fun z => sphereDynamics ε T rule N z t) ν) (i : Fin N) :
    AEMeasurable (fun z => maxSpeed T (sphereDynamics ε T rule) N z i) ν := by
  have : Countable (testTimes 0 T) := (countable_testTimes 0 T).to_subtype
  simp only [maxSpeed_eq_iSup]
  exact AEMeasurable.iSup fun q =>
    measurable_norm3.comp_aemeasurable (velocity_aemeasurable (hflow q q.2.1) i)

theorem collisionMark_aemeasurable {ε T : ℝ} (hε : 0 < ε) {rule : CollisionRule} (N : ℕ)
    (ν : Measure (Fin N → Phase))
    (hflow : ∀ t ∈ Icc 0 T, AEMeasurable (fun z => sphereDynamics ε T rule N z t) ν) {u w : ℝ} (hu : 0 ≤ u)
    (huw : u ≤ w) (hw : w ≤ T) (i : Fin N) :
    AEMeasurable (fun z => collisionMark ε (sphereDynamics ε T rule) u w N z i) ν := by
  classical
  let D : Set (Fin N → Phase) := ⋃ q ∈ testTimes u w,
    {z | (sphereDynamics ε T rule N z q i).2 ≠ (sphereDynamics ε T rule N z u i).2}
  have hD : NullMeasurableSet D ν := by
    refine NullMeasurableSet.biUnion (countable_testTimes u w) fun q hq => ?_
    exact (nullMeasurableSet_eq_fun
      (velocity_aemeasurable (hflow q ⟨hu.trans hq.1.1, hq.1.2.trans hw⟩) i)
      (velocity_aemeasurable (hflow u ⟨hu, huw.trans hw⟩) i)).compl
  have heq : (fun z => collisionMark ε (sphereDynamics ε T rule) u w N z i) =
      D.indicator fun _ => (1 : ℝ) := by
    funext z
    have hmem : z ∈ D ↔ ∃ s ∈ Ioc u w, ∃ j, IsCollision ε (sphereDynamics ε T rule N z) s i j := by
      rw [exists_collision_iff hε rule N z i hu hw]
      simp only [D, mem_iUnion, mem_ofPred_eq, exists_prop]
    simp only [collisionMark, indicator_apply, hmem]
  rw [heq]
  exact aemeasurable_const.indicator₀ hD

end TrajectoryAux

/-- The records of Lemma 2.2 are measurable when the flow maps are. -/
theorem markedRecord_aemeasurable {ε T : ℝ} (hε : 0 < ε) (hT : 0 < T) {rule : CollisionRule}
    (hrule : IsFairRule rule) (N : ℕ) (ν : Measure (Fin N → Phase))
    (hflow : ∀ t ∈ Icc 0 T, AEMeasurable (fun z => sphereDynamics ε T rule N z t) ν) {u w : ℝ} (hu : 0 ≤ u)
    (huw : u ≤ w) (hw : w ≤ T) {m : ℕ} (obs : Fin m → ℝ) (hobs : ∀ k, obs k ∈ Icc 0 T) (i : Fin N) :
    AEMeasurable (fun z => markedRecord ε T (sphereDynamics ε T rule) u w obs N z i) ν := by
  unfold markedRecord
  refine AEMeasurable.prodMk ?_ ((maxSpeed_aemeasurable N ν hflow i).prodMk
    (collisionMark_aemeasurable hε N ν hflow hu huw hw i))
  exact AEMeasurable.of_eval fun k => particle_aemeasurable (hflow (obs k) (hobs k)) i

end HardSphereFluctuations.Proofs.Kinetic
