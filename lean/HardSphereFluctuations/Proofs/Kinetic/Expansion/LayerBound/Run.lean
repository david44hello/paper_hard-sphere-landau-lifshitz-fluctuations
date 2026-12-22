-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.SlabHistory

@[expose] public section

/-!
# A list of contacts follows given paths

Labels move along given paths on `[0, τ]`. A finite set `H` of triples `(t, a, b)` contains all elastic collisions of
the paths. If a list in the order of time contains the collisions `H` and, with the flag `false`, some further times at
which two paths approach each other at the distance `ε`,
then `runHistory` along this list gives back the paths: the contact
times are the given ones, the final flights are those of the paths, and the largest speed along the list is the largest
speed of the path.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.LayerBoundAux

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

/-! ### One contact of two paths -/

/-- The velocity of a path just before the time `t`. -/
noncomputable def leftVelocity (p : ℝ → Phase) (t : ℝ) : Vec3 := limUnder (𝓝[<] t) fun s => (p s).2

/-- At the time `t` two paths have the distance `ε` and approach each other. -/
def Approach (ε : ℝ) (p p' : ℝ → Phase) (t : ℝ) : Prop :=
  norm3 (sub3 (p t).1 (p' t).1) = ε ∧
    dot3 (sub3 (leftVelocity p t) (leftVelocity p' t)) (sub3 (p t).1 (p' t).1) < 0

theorem normSq3_eq_of_norm3 {ε : ℝ} {d : Vec3} (h : norm3 d = ε) : normSq3 d = ε ^ 2 := by
  have hnn := TrajectoryAux.normSq3_nonneg d
  rw [← h, norm3, Real.sq_sqrt hnn]

/-- The crossing time of two flights that approach each other at the distance `ε` at the time `t`. -/
theorem crossing_of_approach {ε t : ℝ} {a b : Phase} (h1 : norm3 (sub3 (a.1 + t • a.2) (b.1 + t • b.2)) = ε)
    (h2 : dot3 (sub3 a.2 b.2) (sub3 (a.1 + t • a.2) (b.1 + t • b.2)) < 0) :
    0 < crossingDisc ε (sub3 a.1 b.1) (sub3 a.2 b.2) ∧ 0 < normSq3 (sub3 a.2 b.2) ∧ crossingTime ε a b = t := by
  have hd : sub3 (a.1 + t • a.2) (b.1 + t • b.2) = sub3 a.1 b.1 + t • sub3 a.2 b.2 := by
    funext i; simp [sub3]; ring
  have h3 := normSq3_eq_of_norm3 h1
  rw [hd] at h2 h3
  set d := sub3 a.1 b.1
  set u := sub3 a.2 b.2
  have e1 : dot3 u (d + t • u) = dot3 d u + t * normSq3 u := by
    simp only [normSq3, dot3, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have e2 : normSq3 (d + t • u) = normSq3 d + 2 * t * dot3 d u + t ^ 2 * normSq3 u := by
    simp only [normSq3, dot3, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e1] at h2
  rw [e2] at h3
  have hD : crossingDisc ε d u = (-(dot3 d u + t * normSq3 u)) ^ 2 := by
    unfold crossingDisc
    linear_combination (-normSq3 u) * h3
  have hu : 0 < normSq3 u := by
    refine (TrajectoryAux.normSq3_nonneg u).lt_of_ne fun h0 => ?_
    have hz : ∀ i, u i = 0 := fun i => by
      have hs : ∑ i, u i * u i = 0 := h0.symm
      exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (u i)).1 hs i
        (Finset.mem_univ i))
    have hdu : dot3 d u = 0 := by simp [dot3, hz]
    rw [← h0, hdu] at h2
    simp at h2
  refine ⟨?_, hu, ?_⟩
  · rw [hD]
    exact pow_pos (by linarith) 2
  · change (-dot3 d u - √(crossingDisc ε d u)) / normSq3 u = t
    rw [hD, Real.sqrt_sq (by linarith), div_eq_iff hu.ne']
    ring

section Labels

variable {V : Type} [DecidableEq V]

/-- The flights after one contact of `a` and `b` at the time `t`. -/
noncomputable def nextFlights (ε t : ℝ) (a b : V) (s : Bool) (F : V → Phase) : V → Phase :=
  if s then Function.update (Function.update F a (flightThrough t ((F a).1 + t • (F a).2)
      (postCollisionV (F a).2 (F b).2 (smul3 ε⁻¹ (sub3 ((F a).1 + t • (F a).2) ((F b).1 + t • (F b).2)))))) b
    (flightThrough t ((F b).1 + t • (F b).2)
      (postCollisionVStar (F a).2 (F b).2 (smul3 ε⁻¹ (sub3 ((F a).1 + t • (F a).2) ((F b).1 + t • (F b).2)))))
  else F

theorem contactStep_of_approach {ε t : ℝ} {a b : V} (s : Bool) {F : V → Phase}
    (h1 : norm3 (sub3 ((F a).1 + t • (F a).2) ((F b).1 + t • (F b).2)) = ε)
    (h2 : dot3 (sub3 (F a).2 (F b).2) (sub3 ((F a).1 + t • (F a).2) ((F b).1 + t • (F b).2)) < 0) :
    contactStep ε (a, b, s) F = some (t, nextFlights ε t a b s F) := by
  obtain ⟨hD, hu, ht⟩ := crossing_of_approach h1 h2
  unfold contactStep nextFlights
  rw [ite_eq_left ⟨hD, hu⟩]
  simp only [ht]

/-! ### Paths with collisions -/

omit [DecidableEq V] in
/-- Paths `Z` of the labels on `[0, τ]` whose velocities change only at the elastic collisions `H`. -/
structure IsPathSystem (ε τ : ℝ) (Z : ℝ → V → Phase) (H : Set (ℝ × V × V)) : Prop where
  continuous : ∀ l, ContinuousOn (fun t => (Z t l).1) (Icc 0 τ)
  flight : ∀ l s t, 0 ≤ s → s ≤ t → t ≤ τ → (∀ h ∈ H, h.1 ∈ Ioc s t → h.2.1 ≠ l ∧ h.2.2 ≠ l) →
    Z t l = ((Z s l).1 + (t - s) • (Z s l).2, (Z s l).2)
  scatter : ∀ t a b, (t, a, b) ∈ H →
    (Z t a).2 = postCollisionV (leftVelocity (fun s => Z s a) t) (leftVelocity (fun s => Z s b) t)
      (smul3 ε⁻¹ (sub3 (Z t a).1 (Z t b).1)) ∧
    (Z t b).2 = postCollisionVStar (leftVelocity (fun s => Z s a) t) (leftVelocity (fun s => Z s b) t)
      (smul3 ε⁻¹ (sub3 (Z t a).1 (Z t b).1))

omit [DecidableEq V] in
/-- The contacts after the time `s₀` in the order of time. Those with the flag `true` are the collisions `H`. -/
structure IsTimedList (ε τ : ℝ) (Z : ℝ → V → Phase) (H : Set (ℝ × V × V)) (s₀ : ℝ)
    (C : List (ℝ × V × V × Bool)) : Prop where
  sorted : C.Pairwise fun p q => p.1 < q.1
  approach : ∀ p ∈ C, s₀ < p.1 ∧ p.1 < τ ∧ p.2.1 ≠ p.2.2.1 ∧
    Approach ε (fun s => Z s p.2.1) (fun s => Z s p.2.2.1) p.1
  hits : ∀ t a b, (t, a, b, true) ∈ C ↔ (t, a, b) ∈ H ∧ s₀ < t

section Steps

variable {ε τ : ℝ} {Z : ℝ → V → Phase} {H : Set (ℝ × V × V)}

omit [DecidableEq V] in
theorem flightAt_step (s t : ℝ) (a : Phase) :
    ((flightAt s a).1 + (t - s) • (flightAt s a).2, (flightAt s a).2) = flightAt t a := by
  refine Prod.ext ?_ rfl
  funext i; simp [flightAt]; ring

omit [DecidableEq V] in
theorem flightAt_flightThrough (t : ℝ) (y v : Vec3) : flightAt t (flightThrough t y v) = (y, v) := by
  refine Prod.ext ?_ rfl
  funext i; simp [flightAt, flightThrough]

omit [DecidableEq V] in
/-- Until the next collision the paths are the flights. -/
theorem path_eq_flight (hZ : IsPathSystem ε τ Z H) {F : V → Phase} {s₀ : ℝ} (h0 : 0 ≤ s₀)
    (hF : ∀ l, Z s₀ l = flightAt s₀ (F l)) {t : ℝ} (hst : s₀ ≤ t) (htτ : t ≤ τ) {l : V}
    (hq : ∀ h ∈ H, h.1 ∈ Ioc s₀ t → h.2.1 ≠ l ∧ h.2.2 ≠ l) : Z t l = flightAt t (F l) := by
  rw [hZ.flight l s₀ t h0 hst htτ hq, hF l, flightAt_step]

omit [DecidableEq V] in
theorem leftVelocity_eq {p : ℝ → Phase} {s₀ t : ℝ} {a : Phase} (hst : s₀ < t)
    (h : ∀ r ∈ Ico s₀ t, p r = flightAt r a) : leftVelocity p t = a.2 := by
  refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
  filter_upwards [Ioo_mem_nhdsLT hst] with r hr
  rw [h r ⟨hr.1.le, hr.2⟩]
  rfl

omit [DecidableEq V] in
/-- The position at the next contact is that of the flight. -/
theorem position_eq {p : ℝ → Phase} {s₀ t : ℝ} {a : Phase} (h0 : 0 ≤ s₀) (hst : s₀ < t) (htτ : t ≤ τ)
    (hc : ContinuousOn (fun t => (p t).1) (Icc 0 τ)) (h : ∀ r ∈ Ico s₀ t, p r = flightAt r a) :
    (p t).1 = a.1 + t • a.2 := by
  have hsub : Ioo s₀ t ⊆ Icc 0 τ := fun s hs => ⟨h0.trans hs.1.le, hs.2.le.trans htτ⟩
  have h1 : Tendsto (fun s => (p s).1) (𝓝[<] t) (𝓝 (p t).1) := by
    rw [← nhdsWithin_Ioo_eq_nhdsLT hst]
    exact (hc t ⟨h0.trans hst.le, htτ⟩).mono_left (nhdsWithin_mono t hsub)
  have h2 : Tendsto (fun s : ℝ => a.1 + s • a.2) (𝓝[<] t) (𝓝 (a.1 + t • a.2)) :=
    Tendsto.mono_left (Continuous.tendsto (by fun_prop) t) nhdsWithin_le_nhds
  refine tendsto_nhds_unique_of_eventuallyEq h1 h2 ?_
  filter_upwards [Ioo_mem_nhdsLT hst] with s hs
  rw [h s ⟨hs.1.le, hs.2⟩]
  rfl

omit [DecidableEq V] in
/-- The first contact of the list is the first collision after `s₀`. -/
theorem no_hit_before {c : ℝ × V × V × Bool} {C : List (ℝ × V × V × Bool)} {s₀ : ℝ}
    (hC : IsTimedList ε τ Z H s₀ (c :: C)) {h : ℝ × V × V} (hh : h ∈ H) (hs : s₀ < h.1) :
    c.1 ≤ h.1 ∧ (h.1 = c.1 → c = (h.1, h.2.1, h.2.2, true)) := by
  have hm : (h.1, h.2.1, h.2.2, true) ∈ c :: C := (hC.hits _ _ _).2 ⟨hh, hs⟩
  rcases List.mem_cons.1 hm with he | hm
  · rw [← he]
    exact ⟨le_rfl, fun _ => rfl⟩
  · have hlt := (List.pairwise_cons.1 hC.sorted).1 _ hm
    exact ⟨hlt.le, fun he => absurd he hlt.ne'⟩

omit [DecidableEq V] in
theorem timedList_tail {c : ℝ × V × V × Bool} {C : List (ℝ × V × V × Bool)} {s₀ : ℝ}
    (hC : IsTimedList ε τ Z H s₀ (c :: C)) : IsTimedList ε τ Z H c.1 C := by
  have hs := List.pairwise_cons.1 hC.sorted
  have h0 := (hC.approach c List.mem_cons_self).1
  refine ⟨hs.2, fun p hp => ⟨hs.1 p hp, (hC.approach p (List.mem_cons_of_mem _ hp)).2⟩, fun t a b =>
    ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact ⟨((hC.hits t a b).1 (List.mem_cons_of_mem _ h)).1, hs.1 _ h⟩
  · rcases List.mem_cons.1 ((hC.hits t a b).2 ⟨h.1, h0.trans h.2⟩) with he | hm
    · exact absurd h.2 (by rw [← he]; exact lt_irrefl _)
    · exact hm

/-- After the next contact the paths are the new flights. -/
theorem path_after (hZ : IsPathSystem ε τ Z H) {t : ℝ} {a b : V} {s : Bool} {C : List (ℝ × V × V × Bool)} {s₀ : ℝ}
    (hC : IsTimedList ε τ Z H s₀ ((t, a, b, s) :: C)) {F : V → Phase} (h0 : 0 ≤ s₀)
    (hF : ∀ l, Z s₀ l = flightAt s₀ (F l)) :
    contactStep ε (a, b, s) F = some (t, nextFlights ε t a b s F) ∧ (∀ l, ∀ r ∈ Ico s₀ t, Z r l = flightAt r (F l)) ∧
      ∀ l, Z t l = flightAt t (nextFlights ε t a b s F l) := by
  obtain ⟨hst, htτ, hab, hn, hd⟩ := hC.approach (t, a, b, s) List.mem_cons_self
  simp only at hst htτ hab hn hd
  have hbefore : ∀ l, ∀ r ∈ Ico s₀ t, Z r l = flightAt r (F l) := fun l r hr =>
    path_eq_flight hZ h0 hF hr.1 (hr.2.le.trans htτ.le) fun h hh ht =>
      absurd (no_hit_before hC hh ht.1).1 (not_le.2 (ht.2.trans_lt hr.2))
  have hpos : ∀ l, (Z t l).1 = (F l).1 + t • (F l).2 := fun l =>
    position_eq h0 hst htτ.le (hZ.continuous l) (hbefore l)
  have hvel : ∀ l, leftVelocity (fun s => Z s l) t = (F l).2 := fun l => leftVelocity_eq hst (hbefore l)
  rw [hpos, hpos] at hn hd
  rw [hvel, hvel] at hd
  refine ⟨contactStep_of_approach s hn hd, hbefore, fun l => ?_⟩
  have hfree : (s = true → a ≠ l ∧ b ≠ l) → Z t l = flightAt t (F l) := fun hl =>
    path_eq_flight hZ h0 hF hst.le htτ.le fun h hh ht => by
      have h1 := no_hit_before hC hh ht.1
      have h2 := h1.2 (le_antisymm ht.2 h1.1)
      simp only [Prod.mk.injEq] at h2
      rw [← h2.2.1, ← h2.2.2.1]
      exact hl h2.2.2.2
  cases s with
  | false => exact hfree fun h => absurd h Bool.false_ne_true
  | true =>
    have hH : (t, a, b) ∈ H := ((hC.hits t a b).1 List.mem_cons_self).1
    obtain ⟨hva, hvb⟩ := hZ.scatter t a b hH
    rw [hvel, hvel, hpos, hpos] at hva hvb
    simp only [nextFlights, ite_true]
    by_cases hlb : l = b
    · subst hlb
      rw [Function.update_self, flightAt_flightThrough]
      exact Prod.ext (hpos l) hvb
    · rw [Function.update_of_ne hlb]
      by_cases hla : l = a
      · subst hla
        rw [Function.update_self, flightAt_flightThrough]
        exact Prod.ext (hpos l) hva
      · rw [Function.update_of_ne hla]
        exact hfree fun _ => ⟨Ne.symm hla, Ne.symm hlb⟩

end Steps

/-! ### The whole list -/

/-- The speeds of the label `l` on `[s, τ]`. -/
def speeds (Z : ℝ → V → Phase) (τ s : ℝ) (l : V) : Set ℝ := (fun t => norm3 (Z t l).2) '' Icc s τ

/-- **A list of contacts follows the paths.** -/
theorem run_along {ε τ : ℝ} {Z : ℝ → V → Phase} {H : Set (ℝ × V × V)} (hZ : IsPathSystem ε τ Z H)
    (C : List (ℝ × V × V × Bool)) : ∀ (s₀ : ℝ) (F : V → Phase), 0 ≤ s₀ → s₀ < τ → IsTimedList ε τ Z H s₀ C →
      (∀ l, Z s₀ l = flightAt s₀ (F l)) →
      ∃ F', runHistory ε (C.map Prod.snd) F = some (C.map Prod.fst, F') ∧ (∀ l, flightAt τ (F' l) = Z τ l) ∧
        ∀ l, IsGreatest (speeds Z τ s₀ l) (historySpeed ε (C.map Prod.snd) F l) := by
  induction C with
  | nil =>
    intro s₀ F h0 hτ hC hF
    have hall : ∀ l, ∀ t ∈ Icc s₀ τ, Z t l = flightAt t (F l) := fun l t ht =>
      path_eq_flight hZ h0 hF ht.1 ht.2 fun h hh hs =>
        absurd ((hC.hits h.1 h.2.1 h.2.2).2 ⟨hh, hs.1⟩) List.not_mem_nil
    refine ⟨F, rfl, fun l => (hall l τ ⟨hτ.le, le_rfl⟩).symm, fun l => ⟨⟨s₀, ⟨le_rfl, hτ.le⟩, ?_⟩, ?_⟩⟩
    · simp only [hF l]
      rfl
    · rintro _ ⟨t, ht, rfl⟩
      simp only [hall l t ht]
      exact le_rfl
  | cons c C ih =>
    intro s₀ F h0 hτ hC hF
    obtain ⟨t, a, b, s⟩ := c
    obtain ⟨hstep, hbefore, hafter⟩ := path_after hZ hC h0 hF
    obtain ⟨hst, htτ, -, -⟩ := hC.approach (t, a, b, s) List.mem_cons_self
    simp only at hst htτ
    obtain ⟨F', hrun, hend, hspeed⟩ := ih t (nextFlights ε t a b s F) (h0.trans hst.le) htτ (timedList_tail hC) hafter
    refine ⟨F', ?_, hend, fun l => ?_⟩
    · simp only [List.map_cons, runHistory, hstep, Option.bind_some, hrun, Option.map_some]
    · have hun : speeds Z τ s₀ l = (fun t => norm3 (Z t l).2) '' Ico s₀ t ∪ speeds Z τ t l := by
        unfold speeds
        rw [← image_union, Ico_union_Icc_eq_Icc hst.le htτ.le]
      rw [hun]
      simp only [List.map_cons, historySpeed, hstep, Option.map_some, Option.getD_some]
      refine IsGreatest.union ⟨⟨s₀, ⟨le_rfl, hst⟩, ?_⟩, ?_⟩ (hspeed l)
      · simp only [hF l]
        rfl
      · rintro _ ⟨r, hr, rfl⟩
        simp only [hbefore l r hr]
        exact le_rfl

end Labels

end HardSphereFluctuations.Proofs.Kinetic.LayerBoundAux
