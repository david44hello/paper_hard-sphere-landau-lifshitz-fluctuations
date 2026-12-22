-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Trajectory
public import HardSphereFluctuations.Proofs.Kinetic.TimeTranslation

@[expose] public section

/-!
# One contact of a sphere motion as a step of a prescribed history

If all particles fly freely before the time `t` of an incoming contact, then `contactStep` computes the time `t` and the
flights after `t`.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.SlabHistoryAux

open scoped BigOperators Topology
open Set Filter TrajectoryAux

/-! ### The time of an incoming crossing -/

theorem crossingDisc_eq (ε t : ℝ) (d u : Vec3) :
    crossingDisc ε d u = dot3 u (d + t • u) ^ 2 - normSq3 u * (normSq3 (d + t • u) - ε ^ 2) := by
  simp only [crossingDisc, normSq3, dot3, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem normSq3_pos_of_dot3_ne {u d : Vec3} (h : dot3 u d ≠ 0) : 0 < normSq3 u := by
  refine lt_of_le_of_ne (normSq3_nonneg u) fun h0 => h ?_
  have hzero : ∀ k ∈ Finset.univ, u k * u k = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_self_nonneg (u k)).1 h0.symm
  exact Finset.sum_eq_zero fun k hk => by rw [mul_self_eq_zero.1 (hzero k hk), zero_mul]

theorem sub3_flight (t : ℝ) (a b : Phase) :
    sub3 (a.1 + t • a.2) (b.1 + t • b.2) = sub3 a.1 b.1 + t • sub3 a.2 b.2 := by
  funext k
  simp only [sub3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem crossing_of_contact {ε t : ℝ} {a b : Phase} (hn : norm3 (sub3 (a.1 + t • a.2) (b.1 + t • b.2)) = ε)
    (hd : dot3 (sub3 a.2 b.2) (sub3 (a.1 + t • a.2) (b.1 + t • b.2)) < 0) :
    (0 < crossingDisc ε (sub3 a.1 b.1) (sub3 a.2 b.2) ∧ 0 < normSq3 (sub3 a.2 b.2)) ∧ crossingTime ε a b = t := by
  rw [sub3_flight] at hn hd
  have hu : 0 < normSq3 (sub3 a.2 b.2) := normSq3_pos_of_dot3_ne hd.ne
  have hsq : normSq3 (sub3 a.1 b.1 + t • sub3 a.2 b.2) = ε ^ 2 := by
    rw [← hn, norm3, Real.sq_sqrt (normSq3_nonneg _)]
  have hdisc : crossingDisc ε (sub3 a.1 b.1) (sub3 a.2 b.2) =
      dot3 (sub3 a.2 b.2) (sub3 a.1 b.1 + t • sub3 a.2 b.2) ^ 2 := by
    rw [crossingDisc_eq ε t, hsq, sub_self, mul_zero, sub_zero]
  refine ⟨⟨by rw [hdisc]; exact sq_pos_of_ne_zero hd.ne, hu⟩, ?_⟩
  unfold crossingTime
  rw [hdisc, Real.sqrt_sq_eq_abs, abs_of_neg hd, div_eq_iff hu.ne']
  simp only [normSq3, dot3, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The flights after the contact `(a, b)` at time `t`. -/
noncomputable def nextFlights {V : Type} [DecidableEq V] (ε t : ℝ) (a b : V) (flag : Bool) (F : V → Phase) :
    V → Phase :=
  if flag then
    Function.update (Function.update F a (flightThrough t ((F a).1 + t • (F a).2) (postCollisionV (F a).2 (F b).2
      (smul3 ε⁻¹ (sub3 ((F a).1 + t • (F a).2) ((F b).1 + t • (F b).2)))))) b
      (flightThrough t ((F b).1 + t • (F b).2) (postCollisionVStar (F a).2 (F b).2
        (smul3 ε⁻¹ (sub3 ((F a).1 + t • (F a).2) ((F b).1 + t • (F b).2)))))
  else F

theorem contactStep_of_contact {V : Type} [DecidableEq V] {ε t : ℝ} {F : V → Phase} {a b : V} (flag : Bool)
    (hn : norm3 (sub3 ((F a).1 + t • (F a).2) ((F b).1 + t • (F b).2)) = ε)
    (hd : dot3 (sub3 (F a).2 (F b).2) (sub3 ((F a).1 + t • (F a).2) ((F b).1 + t • (F b).2)) < 0) :
    contactStep ε (a, b, flag) F = some (t, nextFlights ε t a b flag F) := by
  obtain ⟨hpos, htime⟩ := crossing_of_contact hn hd
  unfold contactStep
  rw [ite_eq_left hpos]
  simp only [htime, nextFlights]

theorem postCollisionVStar_swap (c : ℝ) (v w x y : Vec3) :
    postCollisionVStar v w (smul3 c (sub3 x y)) = postCollisionV w v (smul3 c (sub3 y x)) := by
  funext k
  simp only [postCollisionV, postCollisionVStar, dot3, sub3, smul3, Fin.sum_univ_three]
  ring

theorem flightThrough_position (t : ℝ) (y v : Vec3) : (flightThrough t y v).1 + t • (flightThrough t y v).2 = y := by
  simp [flightThrough]

/-! ### Free flight before a contact -/

variable {ε τ : ℝ} {rule : CollisionRule} {N : ℕ} {z : Fin N → Phase} {Y : ℝ → Fin N → Phase}

/-- A particle without an accepted contact in `(s, t]` stays on its flight. -/
theorem flight_of_quiet (hY : IsSphereMotion ε τ rule z Y) {i : Fin N} {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ τ) {a : Phase} (ha : Y s i = (a.1 + s • a.2, a.2))
    (hq : ∀ r ∈ Ioc s t, ∀ j, IsIncomingContact ε Y r i j → ¬ rule N Y r i j) : Y t i = (a.1 + t • a.2, a.2) := by
  rw [hY.flight i s t hs hst ht hq, ha]
  refine Prod.ext ?_ rfl
  simp only [add_assoc, ← add_smul, add_sub_cancel]

theorem preVelocity_of_flight {i : Fin N} {s t : ℝ} (hst : s < t) {v : Vec3} (h : ∀ r ∈ Ico s t, (Y r i).2 = v) :
    preVelocity Y t i = v := by
  refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
  filter_upwards [Ioo_mem_nhdsLT hst] with r hr
  exact (h r ⟨hr.1.le, hr.2⟩).symm

theorem position_of_flight (hY : IsSphereMotion ε τ rule z Y) {i : Fin N} {s t : ℝ} (hs : 0 ≤ s) (hst : s < t)
    (ht : t ≤ τ) {a : Phase} (h : ∀ r ∈ Ico s t, (Y r i).1 = a.1 + r • a.2) : (Y t i).1 = a.1 + t • a.2 := by
  have hsub : Ioo s t ⊆ Icc 0 τ := fun r hr => ⟨hs.trans hr.1.le, hr.2.le.trans ht⟩
  have hleft : Tendsto (fun r => (Y r i).1) (𝓝[<] t) (𝓝 (Y t i).1) := by
    rw [← nhdsWithin_Ioo_eq_nhdsLT hst]
    exact (hY.continuous_position i t ⟨hs.trans hst.le, ht⟩).mono_left (nhdsWithin_mono t hsub)
  have hright : Tendsto (fun r : ℝ => a.1 + r • a.2) (𝓝[<] t) (𝓝 (a.1 + t • a.2)) :=
    (Continuous.tendsto (by fun_prop) t).mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique_of_eventuallyEq hleft hright ?_
  filter_upwards [Ioo_mem_nhdsLT hst] with r hr
  exact h r ⟨hr.1.le, hr.2⟩

/-! ### One step -/

section Step

variable {V : Type} [DecidableEq V]

/-- The state at the time of a contact, given the flights before it. -/
theorem state_at_contact (hrule : IsFairRule rule) (hY : IsSphereMotion ε τ rule z Y) (e : V ≃ Fin N) {t : ℝ}
    (ht : t ∈ Ioc 0 τ) {F : V → Phase} (hpre : ∀ l, preVelocity Y t (e l) = (F l).2)
    (hpos : ∀ l, (Y t (e l)).1 = (F l).1 + t • (F l).2) {a b : V} (hc : IsIncomingContact ε Y t (e a) (e b))
    (huniq : ∀ i j, IsIncomingContact ε Y t i j → (i = e a ∧ j = e b) ∨ (i = e b ∧ j = e a)) {flag : Bool}
    (hflag : flag = true ↔ rule N Y t (e a) (e b)) (l : V) :
    Y t (e l) = ((nextFlights ε t a b flag F l).1 + t • (nextFlights ε t a b flag F l).2,
      (nextFlights ε t a b flag F l).2) := by
  have htI : t ∈ Icc 0 τ := ⟨ht.1.le, ht.2⟩
  cases flag with
  | false =>
    have hrej : ¬ rule N Y t (e a) (e b) := fun h => Bool.false_ne_true (hflag.2 h)
    refine Prod.ext (hpos l) ?_
    rw [velocity_of_rejected hY ht, hpre]
    · rfl
    · intro j hj hr
      rcases huniq _ _ hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hrej (h1 ▸ h2 ▸ hr)
      · exact hrej (hrule.symm N Y t _ _ (h1 ▸ h2 ▸ hr))
  | true =>
    have hacc : rule N Y t (e a) (e b) := hflag.1 rfl
    simp only [nextFlights, ite_true]
    by_cases hb : l = b
    · subst hb
      rw [Function.update_self, flightThrough_position]
      refine Prod.ext (hpos l) ?_
      rw [hY.collision t htI _ _ (contact_symm hc) (hrule.symm N Y t _ _ hacc), hpre, hpre, hpos, hpos,
        ← postCollisionVStar_swap]
      rfl
    · rw [Function.update_of_ne hb]
      by_cases ha : l = a
      · subst ha
        rw [Function.update_self, flightThrough_position]
        refine Prod.ext (hpos l) ?_
        rw [hY.collision t htI _ _ hc hacc, hpre, hpre, hpos, hpos]
        rfl
      · rw [Function.update_of_ne ha]
        refine Prod.ext (hpos l) ?_
        rw [velocity_of_rejected hY ht, hpre]
        intro j hj _
        rcases huniq _ _ hj with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact ha (e.injective h1)
        · exact hb (e.injective h1)

/-- The first contact after `s` is one step of the prescribed history. -/
theorem step_at_contact (hrule : IsFairRule rule) (hY : IsSphereMotion ε τ rule z Y) (e : V ≃ Fin N) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ τ) {F : V → Phase} (hF : ∀ l, Y s (e l) = ((F l).1 + s • (F l).2, (F l).2))
    (hq : ∀ r ∈ Ioo s t, ∀ i j, ¬ IsIncomingContact ε Y r i j) {a b : V}
    (hc : IsIncomingContact ε Y t (e a) (e b))
    (huniq : ∀ i j, IsIncomingContact ε Y t i j → (i = e a ∧ j = e b) ∨ (i = e b ∧ j = e a)) {flag : Bool}
    (hflag : flag = true ↔ rule N Y t (e a) (e b)) :
    ∃ F', contactStep ε (a, b, flag) F = some (t, F') ∧ ∀ l, Y t (e l) = ((F' l).1 + t • (F' l).2, (F' l).2) := by
  have hfree : ∀ r ∈ Ico s t, ∀ l, Y r (e l) = ((F l).1 + r • (F l).2, (F l).2) := fun r hr l =>
    flight_of_quiet hY hs hr.1 (hr.2.le.trans ht) (hF l) fun r' hr' j hj =>
      absurd hj (hq r' ⟨hr'.1, hr'.2.trans_lt hr.2⟩ _ j)
  have hpre : ∀ l, preVelocity Y t (e l) = (F l).2 := fun l =>
    preVelocity_of_flight hst fun r hr => by rw [hfree r hr l]
  have hpos : ∀ l, (Y t (e l)).1 = (F l).1 + t • (F l).2 := fun l =>
    position_of_flight hY hs hst ht fun r hr => by rw [hfree r hr l]
  refine ⟨nextFlights ε t a b flag F, contactStep_of_contact flag ?_ ?_,
    state_at_contact hrule hY e ⟨hs.trans_lt hst, ht⟩ hpre hpos hc huniq hflag⟩
  · rw [← hpos, ← hpos]
    exact hc.2.2.1
  · rw [← hpos, ← hpos, ← hpre, ← hpre]
    exact hc.2.2.2

end Step

end HardSphereFluctuations.Proofs.Kinetic.SlabHistoryAux
