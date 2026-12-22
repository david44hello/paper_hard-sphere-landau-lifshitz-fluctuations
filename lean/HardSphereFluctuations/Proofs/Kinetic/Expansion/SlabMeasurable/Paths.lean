-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.Marked
public import HardSphereFluctuations.Proofs.Kinetic.Trajectory

@[expose] public section

/-!
# Paths with finitely many kinks

The motions of finitely many particles and their juxtapositions are free flights apart from finitely many times. For such
a path an incoming contact at time `t` is found from the state at any earlier time `q` without a kink in `(q, t)`: `t` is
the crossing time of the two free flights from time `q`. That there is no kink in between can be tested at countably many
times. So a contact event is a countable combination of conditions on the states at fixed times.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.SlabMeasurableAux

open scoped BigOperators Topology
open MeasureTheory Set Filter TrajectoryAux

/-! ### Kinks -/

/-- Apart from the finitely many times in `J` all particles fly freely on `[0, τ]`, and the positions are continuous. -/
structure HasKinks {ι : Type*} (τ : ℝ) (J : Set ℝ) (W : ℝ → ι → Phase) : Prop where
  finite : J.Finite
  position : ∀ s t, 0 ≤ s → s ≤ t → t ≤ τ → (∀ r ∈ Ioo s t, r ∉ J) →
    ∀ l, (W t l).1 = (W s l).1 + (t - s) • (W s l).2
  velocity : ∀ s t, 0 ≤ s → s ≤ t → t ≤ τ → (∀ r ∈ Ioc s t, r ∉ J) → ∀ l, (W t l).2 = (W s l).2

/-- A motion has its kinks at the contact times. -/
theorem hasKinks_motion {ε τ : ℝ} {rule : CollisionRule} {N : ℕ} {z : Fin N → Phase} {Z : ℝ → Fin N → Phase}
    (hZ : IsSphereMotion ε τ rule z Z) :
    HasKinks τ {t | t ∈ Icc 0 τ ∧ ∃ i j, IsIncomingContact ε Z t i j} Z := by
  have hfly : ∀ s t, 0 ≤ s → s ≤ t → t ≤ τ →
      (∀ r ∈ Ioc s t, r ∉ {t | t ∈ Icc 0 τ ∧ ∃ i j, IsIncomingContact ε Z t i j}) →
      ∀ l, Z t l = ((Z s l).1 + (t - s) • (Z s l).2, (Z s l).2) := fun s t hs hst ht h l =>
    hZ.flight l s t hs hst ht fun r hr j hc =>
      absurd ⟨⟨hs.trans hr.1.le, hr.2.trans ht⟩, l, j, hc⟩ (h r hr)
  refine ⟨contactTimes_finite hZ, fun s t hs hst ht h l => ?_, fun s t hs hst ht h l => by rw [hfly s t hs hst ht h l]⟩
  rcases hst.eq_or_lt with rfl | hlt
  · simp
  have h1 : Tendsto (fun r => (Z r l).1) (𝓝[<] t) (𝓝 (Z t l).1) := by
    have hsub : Ioo 0 t ⊆ Icc 0 τ := fun r hr => ⟨hr.1.le, hr.2.le.trans ht⟩
    have h0 : 0 < t := hs.trans_lt hlt
    rw [← nhdsWithin_Ioo_eq_nhdsLT h0]
    exact (hZ.continuous_position l t ⟨h0.le, ht⟩).mono_left (nhdsWithin_mono t hsub)
  have h2 : Tendsto (fun r => (Z s l).1 + (r - s) • (Z s l).2) (𝓝[<] t) (𝓝 ((Z s l).1 + (t - s) • (Z s l).2)) := by
    have hc : Continuous fun r : ℝ => (Z s l).1 + (r - s) • (Z s l).2 := by fun_prop
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique_of_eventuallyEq h1 h2 ?_
  filter_upwards [Ioo_mem_nhdsLT hlt] with r hr
  rw [hfly s r hs hr.1.le (hr.2.le.trans ht) (fun q hq => h q ⟨hq.1, hq.2.trans_lt hr.2⟩) l]

/-- Every path of the dynamics has finitely many kinks. -/
theorem exists_hasKinks_dynamics (ε τ : ℝ) (rule : CollisionRule) (N : ℕ) (z : Fin N → Phase) :
    ∃ J, HasKinks τ J (sphereDynamics ε τ rule N z) := by
  rcases dynamics_cases ε τ rule N z with h | h
  · exact ⟨_, hasKinks_motion h⟩
  · refine ⟨∅, finite_empty, fun s t _ _ _ _ l => ?_, fun s t _ _ _ _ l => by simp only [h]⟩
    simp only [h, add_assoc, ← add_smul]
    congr 2
    ring

section Kinks

variable {ι : Type*} {τ : ℝ} {J : Set ℝ} {W : ℝ → ι → Phase}

theorem HasKinks.eventually_left (h : HasKinks τ J W) (s : ℝ) : ∀ᶠ r in 𝓝[<] s, ∀ r' ∈ Ico r s, r' ∉ J := by
  have h1 : ∀ᶠ r in 𝓝[<] s, ∀ j ∈ J, ∀ r' ∈ Ico r s, r' ≠ j := by
    refine (eventually_all_finite h.finite).2 fun j _ => ?_
    rcases lt_or_ge j s with hj | hj
    · filter_upwards [Ioo_mem_nhdsLT hj] with r hr r' hr' he
      exact absurd (hr.1.trans_le hr'.1) (he ▸ lt_irrefl _)
    · exact Eventually.of_forall fun r r' hr' he => absurd hr'.2 (not_lt.2 (he ▸ hj))
  filter_upwards [h1] with r hr r' hr' hJ
  exact hr r' hJ r' hr' rfl

theorem HasKinks.eventually_right (h : HasKinks τ J W) (s : ℝ) : ∀ᶠ r in 𝓝[>] s, ∀ r' ∈ Ioc s r, r' ∉ J := by
  have h1 : ∀ᶠ r in 𝓝[>] s, ∀ j ∈ J, ∀ r' ∈ Ioc s r, r' ≠ j := by
    refine (eventually_all_finite h.finite).2 fun j _ => ?_
    rcases lt_or_ge s j with hj | hj
    · filter_upwards [Ioo_mem_nhdsGT hj] with r hr r' hr' he
      exact absurd (hr'.2.trans_lt hr.2) (he ▸ lt_irrefl _)
    · exact Eventually.of_forall fun r r' hr' he => absurd hr'.1 (not_lt.2 (he ▸ hj))
  filter_upwards [h1] with r hr r' hr' hJ
  exact hr r' hJ r' hr' rfl

/-- A property that holds just before `s` holds at some test time before `s`. -/
theorem exists_test_left {s : ℝ} (hs : s ∈ Ioc 0 τ) {P : ℝ → Prop} (hP : ∀ᶠ r in 𝓝[<] s, P r) :
    ∃ q ∈ testTimes 0 τ, q < s ∧ P q := by
  obtain ⟨a, ha, hsub⟩ := (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset hs.1).1 hP
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn ha.2
  exact ⟨q, ⟨⟨ha.1.trans hq.le, hq'.le.trans hs.2⟩, Or.inr ⟨q, rfl⟩⟩, hq', hsub ⟨hq, hq'⟩⟩

/-- A property that holds just after `s` holds at some test time after `s`. -/
theorem exists_test_right {s : ℝ} (hs : s ∈ Ico 0 τ) {P : ℝ → Prop} (hP : ∀ᶠ r in 𝓝[>] s, P r) :
    ∃ q ∈ testTimes 0 τ, s < q ∧ P q := by
  obtain ⟨b, hb, hsub⟩ := (mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset hs.2).1 hP
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hb.1
  exact ⟨q, ⟨⟨hs.1.trans hq.le, hq'.le.trans hb.2⟩, Or.inr ⟨q, rfl⟩⟩, hq, hsub ⟨hq, hq'⟩⟩

/-! ### Quiet intervals -/

/-- Free flight over the time `s`. -/
def drift (s : ℝ) (a : Phase) : Phase := (a.1 + s • a.2, a.2)

/-- At the test times in `(q, t)` all particles are on the free flights from time `q`. -/
def Quiet (τ : ℝ) (W : ℝ → ι → Phase) (q t : ℝ) : Prop :=
  ∀ r ∈ testTimes 0 τ, q < r → r < t → ∀ l, W r l = drift (r - q) (W q l)

theorem Quiet.mono {q t t' : ℝ} (h : Quiet τ W q t) (ht : t' ≤ t) : Quiet τ W q t' :=
  fun r hr h1 h2 => h r hr h1 (h2.trans_le ht)

theorem quiet_of_no_kink (h : HasKinks τ J W) {q t : ℝ} (hq : 0 ≤ q) (ht : t ≤ τ) (hJ : ∀ r ∈ Ico q t, r ∉ J) :
    Quiet τ W q t := fun r _ h1 h2 l =>
  Prod.ext (h.position q r hq h1.le (h2.le.trans ht) (fun s hs => hJ s ⟨hs.1.le, hs.2.trans h2⟩) l)
    (h.velocity q r hq h1.le (h2.le.trans ht) (fun s hs => hJ s ⟨hs.1.le, hs.2.trans_lt h2⟩) l)

/-- The positions at the end of a quiet interval. -/
theorem Quiet.position (h : HasKinks τ J W) {q t : ℝ} (hq : 0 ≤ q) (hqt : q < t) (ht : t ≤ τ) (hQ : Quiet τ W q t)
    (l : ι) : (W t l).1 = (W q l).1 + (t - q) • (W q l).2 := by
  obtain ⟨r, hr, hrt, hr1, hr2⟩ := exists_test_left ⟨hq.trans_lt hqt, ht⟩
    ((h.eventually_left t).and (Ioo_mem_nhdsLT hqt))
  rw [h.position r t (hq.trans hr2.1.le) hrt.le ht (fun s hs => hr1 s ⟨hs.1.le, hs.2⟩) l, hQ r hr hr2.1 hrt l]
  simp only [drift, add_assoc, ← add_smul]
  congr 2
  ring

/-- The velocities just before the end of a quiet interval. -/
theorem Quiet.eventually_velocity (h : HasKinks τ J W) {q t : ℝ} (hq : 0 ≤ q) (hqt : q < t) (ht : t ≤ τ)
    (hQ : Quiet τ W q t) (l : ι) : ∀ᶠ s in 𝓝[<] t, (W s l).2 = (W q l).2 := by
  obtain ⟨r, hr, hrt, hr1, hr2⟩ := exists_test_left ⟨hq.trans_lt hqt, ht⟩
    ((h.eventually_left t).and (Ioo_mem_nhdsLT hqt))
  filter_upwards [Ioo_mem_nhdsLT hrt] with s hs
  rw [h.velocity r s (hq.trans hr2.1.le) hs.1.le (hs.2.le.trans ht)
    (fun s' hs' => hr1 s' ⟨hs'.1.le, hs'.2.trans_lt hs.2⟩) l, hQ r hr hr2.1 hrt l]
  rfl

/-- A quiet interval is quiet at all times. -/
theorem Quiet.velocity (h : HasKinks τ J W) {q t : ℝ} (hq : 0 ≤ q) (ht : t ≤ τ) (hQ : Quiet τ W q t) {r : ℝ}
    (hr : r ∈ Ioo q t) (l : ι) : (W r l).2 = (W q l).2 := by
  obtain ⟨r', hr', hrr', h1, h2⟩ := exists_test_right ⟨hq.trans hr.1.le, hr.2.trans_le ht⟩
    ((h.eventually_right r).and (Ioo_mem_nhdsGT hr.2))
  rw [← h.velocity r r' (hq.trans hr.1.le) hrr'.le (h2.2.le.trans ht) h1 l, hQ r' hr' (hr.1.trans hrr') h2.2 l]
  rfl

/-! ### Jumps -/

/-- The velocity of `l` shortly after `t` is not `v`, tested at countably many times. -/
def Jumps (τ : ℝ) (W : ℝ → ι → Phase) (t : ℝ) (v : Vec3) (l : ι) : Prop :=
  ∃ m : ℕ, ∀ r ∈ testTimes 0 τ, t ≤ r → r < t + 1 / ((m : ℝ) + 1) → (W r l).2 ≠ v

theorem last_mem_testTimes (hτ : 0 ≤ τ) : τ ∈ testTimes 0 τ := ⟨⟨hτ, le_rfl⟩, Or.inl rfl⟩

theorem jumps_iff (h : HasKinks τ J W) {t : ℝ} (ht : t ∈ Icc 0 τ) (v : Vec3) (l : ι) :
    Jumps τ W t v l ↔ (W t l).2 ≠ v := by
  rcases ht.2.eq_or_lt with rfl | hlt
  · constructor
    · rintro ⟨m, hm⟩
      exact hm t (last_mem_testTimes ht.1) le_rfl (lt_add_of_pos_right t Nat.one_div_pos_of_nat)
    · exact fun hv => ⟨0, fun r hr htr _ => by rwa [le_antisymm hr.1.2 htr]⟩
  · constructor
    · rintro ⟨m, hm⟩ hv
      obtain ⟨r, hr, htr, h1, h2⟩ := exists_test_right ⟨ht.1, hlt⟩ ((h.eventually_right t).and
        (Ioo_mem_nhdsGT (lt_add_of_pos_right t (Nat.one_div_pos_of_nat (α := ℝ) (n := m)))))
      exact hm r hr htr.le h2.2 (by rw [h.velocity t r ht.1 htr.le hr.1.2 h1 l, hv])
    · intro hv
      obtain ⟨b, hb, hsub⟩ := (mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset hlt).1 (h.eventually_right t)
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 hb.1)
      refine ⟨m, fun r hr htr hrm => ?_⟩
      rcases htr.eq_or_lt with rfl | htr'
      · exact hv
      · rwa [h.velocity t r ht.1 htr hr.1.2 (hsub ⟨htr', by linarith⟩) l]

end Kinks

/-! ### Contacts at the end of a quiet interval -/

/-- The incoming crossing of the sphere of radius `ε` is at the smaller root. -/
theorem crossing_iff {ε : ℝ} (hε : 0 < ε) (d u : Vec3) (s : ℝ) :
    norm3 (d + s • u) = ε ∧ dot3 u (d + s • u) < 0 ↔
      0 < crossingDisc ε d u ∧ 0 < normSq3 u ∧ s = (-dot3 d u - √(crossingDisc ε d u)) / normSq3 u := by
  have hdot : dot3 u (d + s • u) = dot3 d u + s * normSq3 u := by
    simp only [normSq3, dot3, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hsq : normSq3 (d + s • u) = normSq3 d + 2 * s * dot3 d u + s ^ 2 * normSq3 u := by
    simp only [normSq3, dot3, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hnorm : norm3 (d + s • u) = ε ↔ normSq3 (d + s • u) = ε ^ 2 := by
    rw [norm3, Real.sqrt_eq_iff_mul_self_eq_of_pos hε, sq, eq_comm]
  rw [hnorm, hdot, hsq]
  have hu0 := normSq3_nonneg u
  constructor
  · rintro ⟨h1, h2⟩
    have hdisc : crossingDisc ε d u = (dot3 d u + s * normSq3 u) ^ 2 := by
      unfold crossingDisc; rw [← h1]; ring
    have hupos : 0 < normSq3 u := by
      refine lt_of_le_of_ne hu0 fun h0 => ?_
      have h3 : u 0 * u 0 + u 1 * u 1 + u 2 * u 2 = 0 := by
        have := h0.symm
        simpa only [normSq3, dot3, Fin.sum_univ_three] using this
      have hs0 := mul_self_nonneg (u 0)
      have hs1 := mul_self_nonneg (u 1)
      have hs2 := mul_self_nonneg (u 2)
      have hz0 : u 0 = 0 := mul_self_eq_zero.1 (by linarith)
      have hz1 : u 1 = 0 := mul_self_eq_zero.1 (by linarith)
      have hz2 : u 2 = 0 := mul_self_eq_zero.1 (by linarith)
      have h4 : dot3 d u = 0 := by simp only [dot3, Fin.sum_univ_three, hz0, hz1, hz2, mul_zero, add_zero]
      rw [h4, ← h0] at h2
      simp at h2
    refine ⟨by rw [hdisc]; exact sq_pos_of_neg h2, hupos, ?_⟩
    rw [hdisc, Real.sqrt_sq_eq_abs, abs_of_neg h2]
    field_simp
    ring
  · rintro ⟨h1, h2, rfl⟩
    have hs : (-dot3 d u - √(crossingDisc ε d u)) / normSq3 u * normSq3 u = -dot3 d u - √(crossingDisc ε d u) :=
      div_mul_cancel₀ _ h2.ne'
    set s := (-dot3 d u - √(crossingDisc ε d u)) / normSq3 u
    have hroot := Real.sqrt_pos.2 h1
    refine ⟨?_, by rw [hs]; linarith⟩
    have h3 : (s * normSq3 u + dot3 d u) ^ 2 = crossingDisc ε d u := by
      rw [hs]; linear_combination Real.sq_sqrt h1.le
    unfold crossingDisc at h3
    have h4 : normSq3 u * (normSq3 d + 2 * s * dot3 d u + s ^ 2 * normSq3 u) = normSq3 u * ε ^ 2 := by
      linear_combination h3
    exact mul_left_cancel₀ h2.ne' h4

section Contacts

variable {ε τ : ℝ} {J : Set ℝ} {N : ℕ} {W : ℝ → Fin N → Phase}

/-- The arrival time of the free flights of `i` and `j` from their states at time `q`. -/
noncomputable def arrival (ε : ℝ) (W : ℝ → Fin N → Phase) (q : ℝ) (i j : Fin N) : ℝ :=
  q + crossingTime ε (W q i) (W q j)

/-- The free flights of `i` and `j` from time `q` have a transversal incoming crossing. -/
def Meeting (ε : ℝ) (W : ℝ → Fin N → Phase) (q : ℝ) (i j : Fin N) : Prop :=
  0 < crossingDisc ε (sub3 (W q i).1 (W q j).1) (sub3 (W q i).2 (W q j).2) ∧
    0 < normSq3 (sub3 (W q i).2 (W q j).2)

theorem Quiet.preVelocity_eq (h : HasKinks τ J W) {q t : ℝ} (hq : 0 ≤ q) (hqt : q < t) (ht : t ≤ τ)
    (hQ : Quiet τ W q t) (l : Fin N) : preVelocity W t l = (W q l).2 := by
  refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
  filter_upwards [hQ.eventually_velocity h hq hqt ht l] with s hs
  exact hs.symm

theorem contact_iff_of_quiet (hε : 0 < ε) (h : HasKinks τ J W) {q t : ℝ} (hq : 0 ≤ q) (hqt : q < t) (ht : t ≤ τ)
    (hQ : Quiet τ W q t) (i j : Fin N) :
    IsIncomingContact ε W t i j ↔ Meeting ε W q i j ∧ t = arrival ε W q i j := by
  have hd : sub3 (W t i).1 (W t j).1 =
      sub3 (W q i).1 (W q j).1 + (t - q) • sub3 (W q i).2 (W q j).2 := by
    rw [hQ.position h hq hqt ht i, hQ.position h hq hqt ht j]
    funext k
    simp only [sub3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hc := crossing_iff hε (sub3 (W q i).1 (W q j).1) (sub3 (W q i).2 (W q j).2) (t - q)
  simp only [IsIncomingContact, hQ.preVelocity_eq h hq hqt ht, hd]
  constructor
  · rintro ⟨_, _, h1⟩
    obtain ⟨h2, h3, h4⟩ := hc.1 h1
    exact ⟨⟨h2, h3⟩, by rw [arrival, crossingTime, ← h4]; ring⟩
  · rintro ⟨⟨h2, h3⟩, h4⟩
    refine ⟨hq.trans_lt hqt, ?_, hc.2 ⟨h2, h3, ?_⟩⟩
    · rintro rfl
      simp [normSq3, dot3, sub3] at h3
    · rw [arrival, crossingTime] at h4
      linarith

/-- A velocity jumps at a kink only. -/
theorem collision_mem (h : HasKinks τ J W) {s : ℝ} (hs : s ∈ Ioc 0 τ) {i j : Fin N} (hc : IsCollision ε W s i j) :
    s ∈ J := by
  by_contra hJ
  obtain ⟨q, hq, hqs, h1⟩ := exists_test_left hs (h.eventually_left s)
  refine hc.2 ?_
  rw [(quiet_of_no_kink h hq.1.1 hs.2 h1).preVelocity_eq h hq.1.1 hqs hs.2 i]
  refine h.velocity q s hq.1.1 hqs.le hs.2 (fun r hr hrJ => ?_) i
  rcases hr.2.eq_or_lt with rfl | hlt
  · exact hJ hrJ
  · exact h1 r ⟨hr.1.le, hlt⟩ hrJ

theorem no_collision_of_quiet (h : HasKinks τ J W) {q t : ℝ} (hq : 0 ≤ q) (ht : t ≤ τ) (hQ : Quiet τ W q t) {s : ℝ}
    (hs : s ∈ Ioo q t) (i j : Fin N) : ¬ IsCollision ε W s i j := fun hc => by
  refine hc.2 ?_
  rw [(hQ.mono hs.2.le).preVelocity_eq h hq hs.1 (hs.2.le.trans ht) i, hQ.velocity h hq ht hs i]

/-- The pair `i, j` meets at its arrival time, which lies in `(q, p]`, and the path is quiet before. -/
def Arrives (ε τ : ℝ) (W : ℝ → Fin N → Phase) (q p : ℝ) (i j : Fin N) : Prop :=
  Meeting ε W q i j ∧ q < arrival ε W q i j ∧ arrival ε W q i j ≤ p ∧ Quiet τ W q (arrival ε W q i j)

theorem Arrives.contact (hε : 0 < ε) (h : HasKinks τ J W) {q p : ℝ} (hq : 0 ≤ q) (hp : p ≤ τ) {i j : Fin N}
    (hA : Arrives ε τ W q p i j) : IsIncomingContact ε W (arrival ε W q i j) i j :=
  (contact_iff_of_quiet hε h hq hA.2.1 (hA.2.2.1.trans hp) hA.2.2.2 i j).2 ⟨hA.1, rfl⟩

/-- Every contact is seen from some test time before. -/
theorem exists_arrives (hε : 0 < ε) (h : HasKinks τ J W) {t p : ℝ} (ht : 0 < t) (htp : t ≤ p) (hp : p ≤ τ)
    {i j : Fin N} (hc : IsIncomingContact ε W t i j) {P : ℝ → Prop} (hP : ∀ᶠ r in 𝓝[<] t, P r) :
    ∃ q ∈ testTimes 0 τ, P q ∧ q < t ∧ arrival ε W q i j = t ∧ Arrives ε τ W q p i j := by
  have ht' : t ≤ τ := htp.trans hp
  obtain ⟨q, hq, hqt, h1, h2⟩ := exists_test_left ⟨ht, ht'⟩ ((h.eventually_left t).and hP)
  have hQ := quiet_of_no_kink h hq.1.1 ht' h1
  obtain ⟨h3, h4⟩ := (contact_iff_of_quiet hε h hq.1.1 hqt ht' hQ i j).1 hc
  exact ⟨q, hq, h2, hqt, h4.symm, h3, h4 ▸ hqt, h4 ▸ htp, h4 ▸ hQ⟩

/-- A collision of the pair in `(r, p]`, in terms of countably many times. -/
theorem collision_iff (hε : 0 < ε) (h : HasKinks τ J W) {r p : ℝ} (hr : 0 ≤ r) (hp : p ≤ τ) (i j : Fin N) :
    (∃ s ∈ Ioc r p, IsCollision ε W s i j) ↔
      ∃ q ∈ testTimes 0 τ, r ≤ q ∧ Arrives ε τ W q p i j ∧ Jumps τ W (arrival ε W q i j) (W q i).2 i := by
  constructor
  · rintro ⟨s, hs, hc⟩
    obtain ⟨q, hq, hrq, hqs, h1, h2⟩ := exists_arrives hε h (hr.trans_lt hs.1) hs.2 hp hc.1
      (P := fun q => r ≤ q) (by filter_upwards [Ioo_mem_nhdsLT hs.1] with q hq using hq.1.le)
    refine ⟨q, hq, hrq, h2, ?_⟩
    have hsτ : s ≤ τ := hs.2.trans hp
    rw [h1, jumps_iff h ⟨(hr.trans_lt hs.1).le, hsτ⟩]
    have h3 := h2.2.2.2
    rw [h1] at h3
    rw [← h3.preVelocity_eq h hq.1.1 hqs hsτ i]
    exact hc.2
  · rintro ⟨q, hq, hrq, hA, hJ⟩
    have hle := hA.2.2.1.trans hp
    refine ⟨_, ⟨hrq.trans_lt hA.2.1, hA.2.2.1⟩, hA.contact hε h hq.1.1 hp, ?_⟩
    rw [hA.2.2.2.preVelocity_eq h hq.1.1 hA.2.1 hle i]
    exact (jumps_iff h ⟨hq.1.1.trans hA.2.1.le, hle⟩ _ _).1 hJ

/-! ### Counting collisions -/

/-- The collision times of the pair `i, j` in `(0, p]`. -/
def hits (ε : ℝ) (W : ℝ → Fin N → Phase) (i j : Fin N) (p : ℝ) : Set ℝ := {s | s ∈ Ioc 0 p ∧ IsCollision ε W s i j}

theorem hits_finite (h : HasKinks τ J W) {p : ℝ} (hp : p ≤ τ) (i j : Fin N) : (hits ε W i j p).Finite :=
  h.finite.subset fun _ hs => collision_mem h ⟨hs.1.1, hs.1.2.trans hp⟩ hs.2

theorem succ_le_ncard_iff (h : HasKinks τ J W) {p : ℝ} (hp : p ≤ τ) (i j : Fin N) (k : ℕ) :
    k + 1 ≤ (hits ε W i j p).ncard ↔ ∃ r ∈ testTimes 0 τ, r ≤ p ∧ k ≤ (hits ε W i j r).ncard ∧
      ∃ s ∈ Ioc r p, IsCollision ε W s i j := by
  have hfin := hits_finite (ε := ε) h hp i j
  constructor
  · intro hk
    have hne : (hits ε W i j p).Nonempty := nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨s, hs, hmax⟩ := hfin.exists_maximal hne
    have hlt : ∀ s' ∈ hits ε W i j p \ {s}, s' < s := fun s' hs' =>
      lt_of_le_of_ne (le_of_not_gt fun hgt => absurd (hmax hs'.1 hgt.le) (not_le.2 hgt)) hs'.2
    have hev : ∀ᶠ r in 𝓝[<] s, ∀ s' ∈ hits ε W i j p \ {s}, s' < r :=
      (eventually_all_finite (hfin.subset sdiff_subset)).2 fun s' hs' => by
        filter_upwards [Ioo_mem_nhdsLT (hlt s' hs')] with r hr using hr.1
    obtain ⟨r, hr, hrs, h1⟩ := exists_test_left ⟨hs.1.1, hs.1.2.trans hp⟩ hev
    refine ⟨r, hr, hrs.le.trans hs.1.2, ?_, s, ⟨hrs, hs.1.2⟩, hs.2⟩
    have hsub : hits ε W i j p \ {s} ⊆ hits ε W i j r := fun s' hs' => ⟨⟨hs'.1.1.1, (h1 s' hs').le⟩, hs'.1.2⟩
    have h2 := ncard_le_ncard hsub (hits_finite h hr.1.2 i j)
    have h3 := ncard_sdiff_singleton_add_one hs hfin
    omega
  · rintro ⟨r, hr, hrp, hk, s, hs, hc⟩
    have hs' : s ∉ hits ε W i j r := fun h' => absurd h'.1.2 (not_le.2 hs.1)
    have hsub : insert s (hits ε W i j r) ⊆ hits ε W i j p := by
      refine insert_subset ⟨⟨hr.1.1.trans_lt hs.1, hs.2⟩, hc⟩ fun s' h' => ⟨⟨h'.1.1, h'.1.2.trans hrp⟩, h'.2⟩
    have h1 := ncard_le_ncard hsub hfin
    rw [ncard_insert_of_notMem hs' (hits_finite h hr.1.2 i j)] at h1
    omega

/-! ### The rule of the slab as a function of the numbers of collisions -/

/-- The component of `i` in the collision graph with the numbers of edges `n` and the new edge `i, j`. -/
def joined (n : Fin N → Fin N → ℕ) (i j : Fin N) : Set (Fin N) :=
  {k | Relation.EqvGen (fun a b => (a = i ∧ b = j) ∨ (a < b ∧ 0 < n a b)) i k}

open Classical in
/-- The number of edges that start in `K`. -/
noncomputable def edges (n : Fin N → Fin N → ℕ) (K : Set (Fin N)) : ℕ :=
  ∑ p : Fin N × Fin N, if p.1 < p.2 ∧ p.1 ∈ K then n p.1 p.2 else 0

/-- The rule of the slab for the numbers of collisions `n`. -/
def Allowed (Λ Γ : ℕ) (n : Fin N → Fin N → ℕ) (i j : Fin N) : Prop :=
  (joined n i j).ncard ≤ Λ ∧ edges n (joined n i j) + 2 ≤ Γ + (joined n i j).ncard

/-- The numbers of collisions of all pairs in `(0, q]`. -/
noncomputable def tally (ε : ℝ) (W : ℝ → Fin N → Phase) (q : ℝ) (i j : Fin N) : ℕ := (hits ε W i j q).ncard

theorem ncard_triples {H : Fin N → Fin N → Set ℝ} (hH : ∀ a b, (H a b).Finite) (K : Set (Fin N)) :
    {e : ℝ × Fin N × Fin N | (e.2.1 < e.2.2 ∧ e.1 ∈ H e.2.1 e.2.2) ∧ e.2.1 ∈ K}.ncard =
      edges (fun a b => (H a b).ncard) K := by
  classical
  have hfin : ∀ a b, Finite (H a b) := fun a b => (hH a b).to_subtype
  let β : Fin N × Fin N → Type := fun p => {s : ℝ // (p.1 < p.2 ∧ p.1 ∈ K) ∧ s ∈ H p.1 p.2}
  have hβ : ∀ p, Finite (β p) := fun p => ((hH p.1 p.2).subset fun s hs => hs.2).to_subtype
  let e : {e : ℝ × Fin N × Fin N | (e.2.1 < e.2.2 ∧ e.1 ∈ H e.2.1 e.2.2) ∧ e.2.1 ∈ K} ≃ Σ p, β p :=
    { toFun := fun x => ⟨x.1.2, x.1.1, ⟨x.2.1.1, x.2.2⟩, x.2.1.2⟩
      invFun := fun y => ⟨(y.2.1, y.1), ⟨y.2.2.1.1, y.2.2.2⟩, y.2.2.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_sigma, edges]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs with hp
  · rw [← Nat.card_coe_set_eq]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun s => and_iff_right hp)
  · have : IsEmpty (β p) := ⟨fun s => hp s.2.1⟩
    exact Nat.card_of_isEmpty

theorem slabIndex_eq_one {t : ℝ} (ht : t ∈ Ioc 0 τ) : slabIndex τ t = 1 := by
  have hτ : 0 < τ := ht.1.trans_le ht.2
  rw [slabIndex, Nat.ceil_eq_iff one_ne_zero]
  simp only [Nat.sub_self, Nat.cast_zero, Nat.cast_one]
  exact ⟨div_pos ht.1 hτ, (div_le_one hτ).2 ht.2⟩

theorem slabCollisions_eq (h : HasKinks τ J W) {q t : ℝ} (hq : 0 ≤ q) (hqt : q < t) (ht : t ≤ τ)
    (hQ : Quiet τ W q t) :
    slabCollisions ε τ W t = {e | e.2.1 < e.2.2 ∧ e.1 ∈ hits ε W e.2.1 e.2.2 q} := by
  ext e
  simp only [slabCollisions, slabIndex_eq_one ⟨hq.trans_lt hqt, ht⟩, Nat.cast_one, sub_self, zero_mul, hits, mem_Ioc,
    mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h3, ⟨h1, le_of_not_gt fun h5 => no_collision_of_quiet h hq ht hQ ⟨h5, h2⟩ _ _ h4⟩, h4⟩
  · rintro ⟨h1, ⟨h2, h3⟩, h4⟩
    exact ⟨h2, h3.trans_lt hqt, h1, h4⟩

/-- The rule at the end of a quiet interval only needs the numbers of collisions before the interval. -/
theorem slabRule_iff (h : HasKinks τ J W) {q t : ℝ} (hq : 0 ≤ q) (hqt : q < t) (ht : t ≤ τ) (hQ : Quiet τ W q t)
    (Λ Γ : ℕ) (i j : Fin N) : slabRule ε τ Λ Γ N W t i j ↔ Allowed Λ Γ (tally ε W q) i j := by
  have hs := slabCollisions_eq (ε := ε) h hq hqt ht hQ
  have hm : mergedCluster ε τ W t i j = joined (tally ε W q) i j := by
    have hrel : (fun a b => (a = i ∧ b = j) ∨ ∃ s, (s, a, b) ∈ slabCollisions ε τ W t) =
        fun a b => (a = i ∧ b = j) ∨ (a < b ∧ 0 < tally ε W q a b) := by
      funext a b
      refine congrArg _ (propext ?_)
      rw [hs, tally, ncard_pos (hits_finite h (hqt.le.trans ht) a b)]
      exact ⟨fun ⟨s, h1, h2⟩ => ⟨h1, s, h2⟩, fun ⟨h1, s, h2⟩ => ⟨s, h1, h2⟩⟩
    rw [mergedCluster, hrel, joined]
  have he : ∀ K : Set (Fin N), {e ∈ slabCollisions ε τ W t | e.2.1 ∈ K}.ncard = edges (tally ε W q) K := fun K => by
    rw [hs]
    exact ncard_triples (fun a b => hits_finite h (hqt.le.trans ht) a b) K
  unfold slabRule Allowed
  rw [hm, he]

/-- An accepted contact of the pair, in terms of countably many times. -/
theorem accepted_iff (hε : 0 < ε) (h : HasKinks τ J W) (Λ Γ : ℕ) (i j : Fin N) :
    (∃ t ∈ Ioc 0 τ, IsIncomingContact ε W t i j ∧ slabRule ε τ Λ Γ N W t i j) ↔
      ∃ q ∈ testTimes 0 τ, Arrives ε τ W q τ i j ∧ Allowed Λ Γ (tally ε W q) i j := by
  constructor
  · rintro ⟨t, ht, hc, hr⟩
    obtain ⟨q, hq, -, hqt, h1, h2⟩ := exists_arrives hε h ht.1 ht.2 le_rfl hc (P := fun _ => True)
      (Eventually.of_forall fun _ => trivial)
    refine ⟨q, hq, h2, (slabRule_iff h hq.1.1 hqt ht.2 ?_ Λ Γ i j).1 hr⟩
    have h3 := h2.2.2.2
    rwa [h1] at h3
  · rintro ⟨q, hq, hA, hr⟩
    exact ⟨_, ⟨hq.1.1.trans_lt hA.2.1, hA.2.2.1⟩, hA.contact hε h hq.1.1 le_rfl,
      (slabRule_iff h hq.1.1 hA.2.1 hA.2.2.1 hA.2.2.2 Λ Γ i j).2 hr⟩

end Contacts

end HardSphereFluctuations.Proofs.Kinetic.SlabMeasurableAux
