-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.SlabTests
public import HardSphereFluctuations.Proofs.Kinetic.Expansion.Relabel
public import HardSphereFluctuations.Proofs.Kinetic.Expansion.Restart.Motion
public import HardSphereFluctuations.Proofs.Kinetic.Ensemble.Law

@[expose] public section

/-!
# The pasted dynamics slab by slab

The pasted motion on slab `i` is the autonomous evolution of all particles from the state at the interface. So the
records of Lemma 2.2 are the records that `stateRecord` collects over the slabs.
-/

namespace HardSphereFluctuations.Proofs.Kinetic

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

namespace RestartAux

open TrajectoryAux

/-! ### The flow of a slab along a pasted motion -/

section Flow

variable {ε τ T : ℝ} {N : ℕ} {Z : ℝ → Fin N → Phase} {z : Fin N → Phase} {Γ L i : ℕ}

/-- The truncated dynamics from the state at the interface `i τ`, in the names of `Finite.equivFin`. -/
noncomputable def slabPath (ε τ : ℝ) (Λ Γ : ℕ) (X : Fin N → Phase) : ℝ → Fin (Nat.card (Fin N)) → Phase :=
  sphereDynamics ε τ (slabRule ε τ Λ Γ) _ fun k => X ((Finite.equivFin (Fin N)).symm k)

/-- On `[0, τ]` this dynamics is the pasted motion. -/
theorem slabPath_eq (hε : 0 < ε) (hτ : 0 < τ) (hi : i * τ + τ ≤ T)
    (hZ : IsSphereMotion ε T (pastedRule ε τ Γ L) z Z) :
    EqOn (slabPath ε τ (sizeCap ε L (i + 1)) Γ (Z (i * τ)))
      (renamed (shifted Z (i * τ)) (Finite.equivFin (Fin N)).symm) (Icc 0 τ) := by
  have h := motion_renamed (Finite.equivFin (Fin N)).symm hε (motion_shifted hτ hi hZ)
  refine motion_unique hε (slabRule_isFair ε τ _ Γ) ?_ h
  have hex : ∃ Y, IsSphereMotion ε τ (slabRule ε τ (sizeCap ε L (i + 1)) Γ)
      (fun k => Z (i * τ) ((Finite.equivFin (Fin N)).symm k)) Y := ⟨_, h⟩
  unfold slabPath sphereDynamics
  rw [dite_eq_left hex]
  exact hex.choose_spec

theorem slabPath_apply (hε : 0 < ε) (hτ : 0 < τ) (hi : i * τ + τ ≤ T)
    (hZ : IsSphereMotion ε T (pastedRule ε τ Γ L) z Z) {t : ℝ} (ht : t ∈ Icc 0 τ) (l : Fin N) :
    slabPath ε τ (sizeCap ε L (i + 1)) Γ (Z (i * τ)) t (Finite.equivFin (Fin N) l) = Z (i * τ + t) l := by
  rw [slabPath_eq hε hτ hi hZ ht]
  simp [renamed, shifted]

theorem slabPath_collision (hε : 0 < ε) (hτ : 0 < τ) (hi : i * τ + τ ≤ T)
    (hZ : IsSphereMotion ε T (pastedRule ε τ Γ L) z Z) {t : ℝ} (ht : t ∈ Ioc 0 τ) (l : Fin N) :
    (∃ j, IsCollision ε (slabPath ε τ (sizeCap ε L (i + 1)) Γ (Z (i * τ))) t (Finite.equivFin (Fin N) l) j) ↔
      ∃ j, IsCollision ε Z (i * τ + t) l j := by
  have heq := slabPath_eq hε hτ hi hZ
  have hpre := preVelocity_congr ht.1 fun s hs => heq ⟨hs.1, hs.2.le.trans ht.2⟩
  have hiff : ∀ j, IsCollision ε (slabPath ε τ (sizeCap ε L (i + 1)) Γ (Z (i * τ))) t (Finite.equivFin (Fin N) l) j ↔
      IsCollision ε Z (i * τ + t) l ((Finite.equivFin (Fin N)).symm j) := fun j => by
    rw [isCollision_congr hpre (heq ⟨ht.1.le, ht.2⟩), collision_renamed, collision_shifted (by positivity) ht.1,
      Equiv.symm_apply_apply]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨_, (hiff j).1 hj⟩
  · rintro ⟨j, hj⟩
    exact ⟨Finite.equivFin (Fin N) j, (hiff _).2 (by rwa [Equiv.symm_apply_apply])⟩

end Flow

/-! ### The records up to an interface -/

section Records

variable {m N : ℕ}

/-- The largest speed on the time set `A`. -/
noncomputable def topSpeed (Z : ℝ → Fin N → Phase) (A : Set ℝ) (l : Fin N) : ℝ :=
  sSup ((fun t => norm3 (Z t l).2) '' A)

open Classical in
/-- The mark of a collision in `(u, w]` up to the time `c`. -/
noncomputable def markUntil (ε : ℝ) (Z : ℝ → Fin N → Phase) (u w c : ℝ) (l : Fin N) : ℝ :=
  if ∃ s ∈ Ioc u w, s ≤ c ∧ ∃ j, IsCollision ε Z s l j then 1 else 0

/-- The record of the path `Z` up to the time `c`. -/
noncomputable def recordUntil (ε : ℝ) (O : Observation m) (Z : ℝ → Fin N → Phase) (c : ℝ) (l : Fin N) : Rec m :=
  (fun k => open Classical in if O.times k ≤ c then Z (O.times k) l else Z 0 l, topSpeed Z (Icc 0 c) l,
    markUntil ε Z O.start O.stop c l)

theorem recordUntil_zero (ε : ℝ) {T : ℝ} {O : Observation m} (hO : O.IsIn T) (Z : ℝ → Fin N → Phase) (l : Fin N) :
    recordUntil ε O Z 0 l = firstRecord (Z 0 l) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext k
    simp only [recordUntil, firstRecord]
    split_ifs with h
    · rw [le_antisymm h (hO.times_mem k).1]
    · rfl
  · simp [recordUntil, firstRecord, topSpeed]
  · simp only [recordUntil, firstRecord, markUntil]
    refine ite_eq_right ?_
    rintro ⟨s, hs, hs0, -⟩
    linarith [hs.1, hO.start_nonneg]

theorem topSpeed_union {Z : ℝ → Fin N → Phase} {l : Fin N} {A B : Set ℝ} (hA : A.Nonempty) (hB : B.Nonempty)
    {C : ℝ} (hC : ∀ t ∈ A ∪ B, norm3 (Z t l).2 ≤ C) :
    topSpeed Z (A ∪ B) l = max (topSpeed Z A l) (topSpeed Z B l) := by
  unfold topSpeed
  rw [image_union]
  refine csSup_union ⟨C, ?_⟩ (hA.image _) ⟨C, ?_⟩ (hB.image _)
  · rintro _ ⟨t, ht, rfl⟩
    exact hC t (Or.inl ht)
  · rintro _ ⟨t, ht, rfl⟩
    exact hC t (Or.inr ht)

theorem maxSpeed_eq_topSpeed (T : ℝ) (Φ : Dynamics) (z : Fin N → Phase) (l : Fin N) :
    maxSpeed T Φ N z l = topSpeed (Φ N z) (Icc 0 T) l := by
  unfold maxSpeed topSpeed iSup
  rw [image_eq_range]

theorem collisionMark_eq_markUntil {ε T u w : ℝ} (hw : w ≤ T) (Φ : Dynamics) (z : Fin N → Phase) (l : Fin N) :
    collisionMark ε Φ u w N z l = markUntil ε (Φ N z) u w T l := by
  classical
  unfold collisionMark markUntil
  refine if_congr (exists_congr fun s => and_congr_right fun hs => ?_) rfl rfl
  exact ⟨fun h => ⟨hs.2.trans hw, h⟩, fun h => h.2⟩

theorem max_ite {p q : Prop} [Decidable p] [Decidable q] [Decidable (p ∨ q)] :
    max (if p then (1 : ℝ) else 0) (if q then 1 else 0) = if p ∨ q then 1 else 0 := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

/-- A time of the slab lies in the window on the clock of the slab exactly when it lies in the window. -/
theorem mem_localWindow {τ : ℝ} (i : ℕ) {u w s : ℝ} (hs : s ∈ Ioc 0 τ) :
    s ∈ Ioc (localTime τ i u) (localTime τ i w) ↔ i * τ + s ∈ Ioc u w := by
  simp only [localTime, mem_Ioc, max_lt_iff, min_lt_iff, le_max_iff, le_min_iff]
  constructor
  · rintro ⟨⟨-, h1⟩, h2⟩
    refine ⟨?_, ?_⟩
    · rcases h1 with h1 | h1 <;> linarith [hs.2]
    · rcases h2 with h2 | h2
      · linarith [hs.1]
      · linarith [h2.2]
  · rintro ⟨h1, h2⟩
    exact ⟨⟨hs.1, Or.inr (by linarith)⟩, Or.inr ⟨hs.2, by linarith⟩⟩

theorem localWindow_subset {τ : ℝ} (hτ : 0 < τ) (i : ℕ) {u w s : ℝ}
    (hs : s ∈ Ioc (localTime τ i u) (localTime τ i w)) : s ∈ Ioc 0 τ :=
  ⟨(le_max_left _ _).trans_lt hs.1, hs.2.trans (max_le hτ.le (min_le_left _ _))⟩

/-- The speeds along a pasted motion are bounded. -/
theorem exists_speed_bound {ε T τ : ℝ} (hε : 0 < ε) {Γ L : ℕ} {z : Fin N → Phase} {Z : ℝ → Fin N → Phase}
    (hZ : IsSphereMotion ε T (pastedRule ε τ Γ L) z Z) (l : Fin N) : ∃ C, ∀ t ∈ Icc 0 T, norm3 (Z t l).2 ≤ C := by
  refine ⟨√(∑ j, normSq3 (z j).2), fun t ht => ?_⟩
  rw [← motion_energy hε (pastedRule_fair ε τ Γ L) hZ t ht]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j => normSq3 (Z t j).2) (fun j _ => normSq3_nonneg _)
    (Finset.mem_univ l))

/-! ### One slab -/

variable {ε τ T : ℝ} {Γ L i : ℕ} {z : Fin N → Phase} {Z : ℝ → Fin N → Phase}

theorem slab_topSpeed (hε : 0 < ε) (hτ : 0 < τ) (hi : i * τ + τ ≤ T)
    (hZ : IsSphereMotion ε T (pastedRule ε τ Γ L) z Z) (l : Fin N) :
    topSpeed (slabPath ε τ (sizeCap ε L (i + 1)) Γ (Z (i * τ))) (Icc 0 τ) (Finite.equivFin (Fin N) l) =
      topSpeed Z (Icc (i * τ) (i * τ + τ)) l := by
  have hset : Icc (i * τ) (i * τ + τ) = (i * τ + ·) '' Icc 0 τ := by simp [add_comm]
  unfold topSpeed
  rw [hset, image_image]
  refine congrArg sSup (image_congr fun t ht => ?_)
  simp only [slabPath_apply hε hτ hi hZ ht l]

open Classical in
theorem slab_mark (hε : 0 < ε) (hτ : 0 < τ) (hi : i * τ + τ ≤ T)
    (hZ : IsSphereMotion ε T (pastedRule ε τ Γ L) z Z) (u w : ℝ) (l : Fin N) :
    markUntil ε (slabPath ε τ (sizeCap ε L (i + 1)) Γ (Z (i * τ))) (localTime τ i u) (localTime τ i w) τ
      (Finite.equivFin (Fin N) l) =
      if ∃ s ∈ Ioc u w, s ∈ Ioc (i * τ) (i * τ + τ) ∧ ∃ j, IsCollision ε Z s l j then 1 else 0 := by
  unfold markUntil
  refine if_congr ⟨?_, ?_⟩ rfl rfl
  · rintro ⟨s, hs, -, hc⟩
    have hs' := localWindow_subset hτ i hs
    exact ⟨i * τ + s, (mem_localWindow i hs').1 hs, ⟨by linarith [hs'.1], by linarith [hs'.2]⟩,
      (slabPath_collision hε hτ hi hZ hs' l).1 hc⟩
  · rintro ⟨s, hs, hsi, hc⟩
    have hs' : s - i * τ ∈ Ioc 0 τ := ⟨by linarith [hsi.1], by linarith [hsi.2]⟩
    have hadd : i * τ + (s - i * τ) = s := by ring
    exact ⟨s - i * τ, (mem_localWindow i hs').2 (by rwa [hadd]), hs'.2,
      (slabPath_collision hε hτ hi hZ hs' l).2 (by rwa [hadd])⟩

theorem slab_mark_merge (hε : 0 < ε) (hτ : 0 < τ) (hi : i * τ + τ ≤ T)
    (hZ : IsSphereMotion ε T (pastedRule ε τ Γ L) z Z) (u w : ℝ) (l : Fin N) :
    max (markUntil ε Z u w (i * τ) l) (markUntil ε (slabPath ε τ (sizeCap ε L (i + 1)) Γ (Z (i * τ)))
      (localTime τ i u) (localTime τ i w) τ (Finite.equivFin (Fin N) l)) = markUntil ε Z u w (i * τ + τ) l := by
  classical
  rw [slab_mark hε hτ hi hZ]
  unfold markUntil
  rw [max_ite]
  refine if_congr ⟨?_, ?_⟩ rfl rfl
  · rintro (⟨s, hs, hsi, hc⟩ | ⟨s, hs, hsi, hc⟩)
    · exact ⟨s, hs, by linarith, hc⟩
    · exact ⟨s, hs, hsi.2, hc⟩
  · rintro ⟨s, hs, hsi, hc⟩
    rcases le_or_gt s (i * τ) with h | h
    · exact Or.inl ⟨s, hs, h, hc⟩
    · exact Or.inr ⟨s, hs, ⟨h, hsi⟩, hc⟩

theorem slab_topSpeed_merge (hε : 0 < ε) (hτ : 0 < τ) (hi : i * τ + τ ≤ T)
    (hZ : IsSphereMotion ε T (pastedRule ε τ Γ L) z Z) (l : Fin N) :
    max (topSpeed Z (Icc 0 (i * τ)) l) (topSpeed (slabPath ε τ (sizeCap ε L (i + 1)) Γ (Z (i * τ))) (Icc 0 τ)
      (Finite.equivFin (Fin N) l)) = topSpeed Z (Icc 0 (i * τ + τ)) l := by
  have h0 : (0 : ℝ) ≤ i * τ := by positivity
  have h1 : (i * τ : ℝ) ≤ i * τ + τ := by linarith
  obtain ⟨C, hC⟩ := exists_speed_bound hε hZ l
  have hU : Icc 0 (i * τ) ∪ Icc (i * τ) (i * τ + τ) = Icc 0 (i * τ + τ) := Icc_union_Icc_eq_Icc h0 h1
  rw [slab_topSpeed hε hτ hi hZ, ← hU]
  refine (topSpeed_union (nonempty_Icc.2 h0) (nonempty_Icc.2 h1) fun t ht => hC t ?_).symm
  rw [hU] at ht
  exact ⟨ht.1, ht.2.trans hi⟩

theorem slab_time (hε : 0 < ε) (hτ : 0 < τ) (hi : i * τ + τ ≤ T)
    (hZ : IsSphereMotion ε T (pastedRule ε τ Γ L) z Z) {t : ℝ} (ht : t ∈ Ioc (i * τ) (i * τ + τ)) (l : Fin N) :
    slabPath ε τ (sizeCap ε L (i + 1)) Γ (Z (i * τ)) (localTime τ i t) (Finite.equivFin (Fin N) l) = Z t l := by
  have hloc : localTime τ i t = t - i * τ := by
    unfold localTime
    rw [min_eq_right (by linarith [ht.2]), max_eq_right (by linarith [ht.1])]
  rw [hloc, slabPath_apply hε hτ hi hZ ⟨by linarith [ht.1], by linarith [ht.2]⟩, add_sub_cancel]

/-- The record of slab `i` from the state at its interface, as a record of the truncated path. -/
theorem slabRecord_eq (Q : Slab) (O : Observation m) (X : Fin N → Phase) (l : Fin N) :
    slabRecord Q O i X l =
      (fun k => slabPath Q.ε Q.τ Q.Λ Q.Γ X (localTime Q.τ i (O.times k)) (Finite.equivFin (Fin N) l),
        topSpeed (slabPath Q.ε Q.τ Q.Λ Q.Γ X) (Icc 0 Q.τ) (Finite.equivFin (Fin N) l),
        collisionMark Q.ε (sphereDynamics Q.ε Q.τ (slabRule Q.ε Q.τ Q.Λ Q.Γ)) (localTime Q.τ i O.start)
          (localTime Q.τ i O.stop) _ (fun k => X ((Finite.equivFin (Fin N)).symm k)) (Finite.equivFin (Fin N) l)) := by
  unfold slabRecord markedRecord
  rw [maxSpeed_eq_topSpeed]
  rfl

/-- The record up to the next interface is the old record, merged with the record of the slab. -/
theorem recordUntil_succ (hε : 0 < ε) (hτ : 0 < τ) (hi : i * τ + τ ≤ T)
    (hZ : IsSphereMotion ε T (pastedRule ε τ Γ L) z Z) (O : Observation m) (M : ℕ) (l : Fin N) :
    mergeRecord τ O i (recordUntil ε O Z (i * τ) l)
      (slabRecord ⟨ε, τ, sizeCap ε L (i + 1), Γ, M⟩ O i (Z (i * τ)) l) = recordUntil ε O Z (i * τ + τ) l := by
  have hstop : localTime τ i O.stop ≤ τ := max_le hτ.le (min_le_left _ _)
  rw [slabRecord_eq, collisionMark_eq_markUntil hstop]
  refine Prod.ext ?_ (Prod.ext (slab_topSpeed_merge hε hτ hi hZ l) (slab_mark_merge hε hτ hi hZ _ _ l))
  funext k
  have hstep : ((i : ℝ) + 1) * τ = i * τ + τ := by ring
  simp only [mergeRecord, recordUntil, hstep]
  by_cases h1 : O.times k ≤ i * τ
  · rw [ite_eq_right (fun h => absurd h.1 h1.not_gt), ite_eq_left h1, ite_eq_left (by linarith)]
  · by_cases h2 : O.times k ≤ i * τ + τ
    · rw [ite_eq_left ⟨not_le.1 h1, h2⟩, ite_eq_left h2]
      exact slab_time hε hτ hi hZ ⟨not_le.1 h1, h2⟩ l
    · rw [ite_eq_right (fun h => h2 h.2), ite_eq_right h1, ite_eq_right h2]

end Records

/-! ### All slabs -/

section Assembly

variable {ε T : ℝ} {m N Γ L : ℕ} {z : Fin N → Phase} {Z : ℝ → Fin N → Phase}

/-- The interfaces of the pasted motion are the states of `stateRecord`, with the records up to there. -/
theorem stateRecord_eq (hε : 0 < ε) (hT : 0 < T) (hL : 0 < L) {O : Observation m} (hO : O.IsIn T)
    (hZ : IsSphereMotion ε T (pastedRule ε (T / L) Γ L) z Z) :
    ∀ i ≤ L, ∀ l, stateRecord ε T Γ L O i N z l = (Z (i * (T / L)) l, recordUntil ε O Z (i * (T / L)) l) := by
  have hL' : (0 : ℝ) < L := Nat.cast_pos.2 hL
  have hτ : 0 < T / L := div_pos hT hL'
  intro i
  induction i with
  | zero =>
    intro _ l
    have h0 : ((0 : ℕ) : ℝ) * (T / L) = 0 := by simp
    rw [h0, recordUntil_zero ε hO, hZ.initial]
    rfl
  | succ i ih =>
    intro hi l
    have hstep : ((i + 1 : ℕ) : ℝ) * (T / L) = i * (T / L) + T / L := by push_cast; ring
    have hle : i * (T / L) + T / L ≤ T := by
      rw [← hstep, ← mul_div_assoc, div_le_iff₀ hL', mul_comm T]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hi) hT.le
    have hold : stateRecord ε T Γ L O i N z = fun l => (Z (i * (T / L)) l, recordUntil ε O Z (i * (T / L)) l) :=
      funext (ih (Nat.le_of_succ_le hi))
    rw [hstep, ← recordUntil_succ hε hτ hle hZ O (sizeCap ε L (i + 1) / 2) l]
    change evolve (slabOf ε T Γ L i) O i (stateRecord ε T Γ L O i N z) l = _
    rw [hold]
    exact Prod.ext (slabPath_apply hε hτ hle hZ ⟨hτ.le, le_rfl⟩ l) rfl

/-- The record of Lemma 2.2 along a motion is the record up to the time `T`. -/
theorem markedRecord_eq {O : Observation m} (hO : O.IsIn T) (Φ : Dynamics) (z : Fin N → Phase) (l : Fin N) :
    markedRecord ε T Φ O.start O.stop O.times N z l = recordUntil ε O (Φ N z) T l := by
  unfold markedRecord recordUntil
  rw [maxSpeed_eq_topSpeed, collisionMark_eq_markUntil hO.stop_le]
  refine Prod.ext ?_ rfl
  funext k
  exact (ite_eq_left (hO.times_mem k).2).symm

/-- For a configuration with a pasted motion both records agree. -/
theorem markedRecord_eq_stateRecord (hε : 0 < ε) (hT : 0 < T) (hL : 0 < L) {O : Observation m} (hO : O.IsIn T)
    (hex : ∃ Z, IsSphereMotion ε T (pastedRule ε (T / L) Γ L) z Z) (l : Fin N) :
    markedRecord ε T (pastedDynamics ε T Γ L) O.start O.stop O.times N z l = (stateRecord ε T Γ L O L N z l).2 := by
  have hZ : IsSphereMotion ε T (pastedRule ε (T / L) Γ L) z (pastedDynamics ε T Γ L N z) := by
    unfold pastedDynamics sphereDynamics
    rw [dite_eq_left hex]
    exact hex.choose_spec
  have hend : (L : ℝ) * (T / L) = T := mul_div_cancel₀ T (Nat.cast_ne_zero.2 hL.ne')
  rw [markedRecord_eq hO, stateRecord_eq hε hT hL hO hZ L le_rfl l, hend]

end Assembly

end RestartAux

open RestartAux

/-- The factorial measures of the records of Lemma 2.2 are those of the records at the last interface. -/
theorem factorialMeasure_markedRecord (hPD : PastedFlowExists) {ε T : ℝ} (hε : 0 < ε) (hT : 0 < T) (f₀ : Vec3 → Vec3 → ℝ)
    (Γ : ℕ) {L : ℕ} (hL : 0 < L) {m : ℕ} {O : Observation m} (hO : O.IsIn T) (n : ℕ) :
    factorialMeasure ε f₀ (markedRecord ε T (pastedDynamics ε T Γ L) O.start O.stop O.times) n =
      factorialMeasure ε f₀ (fun N z k => (stateRecord ε T Γ L O L N z k).2) n := by
  unfold factorialMeasure
  refine congrArg _ (congrArg _ (funext fun N => Finset.sum_congr rfl fun e _ => Measure.map_congr ?_))
  have hac : ensemblePart ε f₀ N ≪ (volume : Measure (Fin N → Phase)) :=
    (EnsembleAux.ensemblePart_absolutelyContinuous ε f₀ N).trans Measure.restrict_le_self.absolutelyContinuous
  filter_upwards [hac.ae_le (hPD ε T Γ L hε hT hL N).1] with z hz
  funext k
  exact markedRecord_eq_stateRecord hε hT hL hO hz (e k)

end HardSphereFluctuations.Proofs.Kinetic
