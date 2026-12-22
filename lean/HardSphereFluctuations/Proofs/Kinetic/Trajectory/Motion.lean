-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Setting

@[expose] public section

/-!
# The local structure of a sphere motion

A motion has finitely many incoming contacts. So near each time `t` there are no other contacts, and all particles
move freely just before `t` and just after `t`. The kinetic energy is constant, and the conditions of
`IsSphereMotion` determine the motion.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.TrajectoryAux

open scoped BigOperators Topology
open Set Filter

/-! ### Induction along an interval -/

/-- A property that holds at `0`, passes to left limits, and extends a little to the right, holds on `[0, T]`. -/
theorem interval_induction {T : ℝ} {P : ℝ → Prop} (h0 : P 0)
    (left : ∀ t ∈ Ioc 0 T, (∀ s ∈ Ico 0 t, P s) → P t)
    (right : ∀ t ∈ Ico 0 T, P t → ∀ᶠ s in 𝓝[>] t, P s) : ∀ t ∈ Icc 0 T, P t := by
  by_contra! hcon
  obtain ⟨b, hb, hPb⟩ := hcon
  let B : Set ℝ := {t | t ∈ Icc 0 T ∧ ¬ P t}
  have hbdd : BddBelow B := ⟨0, fun t ht => ht.1.1⟩
  have hbB : b ∈ B := ⟨hb, hPb⟩
  have hc0 : 0 ≤ sInf B := le_csInf ⟨b, hbB⟩ fun t ht => ht.1.1
  have hcT : sInf B ≤ T := (csInf_le hbdd hbB).trans hb.2
  have hbelow : ∀ s ∈ Ico 0 (sInf B), P s := fun s hs => by
    by_contra h
    exact absurd (csInf_le hbdd (show s ∈ B from ⟨⟨hs.1, hs.2.le.trans hcT⟩, h⟩)) (not_le.2 hs.2)
  have hPc : P (sInf B) := by
    rcases hc0.eq_or_lt with h | h
    · rw [← h]; exact h0
    · exact left _ ⟨h, hcT⟩ hbelow
  have hstrict : ∀ t ∈ B, sInf B < t := fun t ht =>
    lt_of_le_of_ne (csInf_le hbdd ht) fun h => ht.2 (h ▸ hPc)
  obtain ⟨d, hd, hdP⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (right _ ⟨hc0, (hstrict b hbB).trans_le hb.2⟩ hPc)
  obtain ⟨b', hb', hb'd⟩ := exists_lt_of_csInf_lt ⟨b, hbB⟩ hd
  exact hb'.2 (hdP ⟨hstrict b' hb', hb'd⟩)

/-! ### Contacts and the past of a motion -/

variable {ε T : ℝ} {rule : CollisionRule} {N : ℕ} {z : Fin N → Phase} {Z Z' : ℝ → Fin N → Phase}

/-- The left velocity only depends on the past. -/
theorem preVelocity_congr {t : ℝ} (ht : 0 < t) (h : ∀ s ∈ Ico 0 t, Z s = Z' s) :
    preVelocity Z t = preVelocity Z' t := by
  funext i
  refine congrArg lim (Filter.map_congr ?_)
  filter_upwards [Ioo_mem_nhdsLT ht] with s hs
  rw [h s ⟨hs.1.le, hs.2⟩]

theorem contact_congr {t : ℝ} (hv : preVelocity Z t = preVelocity Z' t) (h : Z t = Z' t) {i j : Fin N} :
    IsIncomingContact ε Z t i j ↔ IsIncomingContact ε Z' t i j := by
  simp only [IsIncomingContact, h, hv]

theorem contact_congr_position {t : ℝ} (hv : preVelocity Z t = preVelocity Z' t)
    (h : ∀ i, (Z t i).1 = (Z' t i).1) {i j : Fin N} :
    IsIncomingContact ε Z t i j ↔ IsIncomingContact ε Z' t i j := by
  simp only [IsIncomingContact, h, hv]

theorem isCollision_congr {t : ℝ} (hv : preVelocity Z t = preVelocity Z' t) (h : Z t = Z' t) {i j : Fin N} :
    IsCollision ε Z t i j ↔ IsCollision ε Z' t i j := by
  simp only [IsCollision, contact_congr hv h, h, hv]

theorem contact_symm {t : ℝ} {i j : Fin N} (h : IsIncomingContact ε Z t i j) :
    IsIncomingContact ε Z t j i := by
  obtain ⟨h0, hij, hn, hd⟩ := h
  refine ⟨h0, hij.symm, ?_, ?_⟩
  · rw [← hn]
    simp only [norm3, normSq3, dot3, sub3, Fin.sum_univ_three]
    congr 1
    ring
  · refine lt_of_eq_of_lt ?_ hd
    simp only [dot3, sub3, Fin.sum_univ_three]
    ring

/-! ### Quiet times -/

theorem contactTimes_finite (hZ : IsSphereMotion ε T rule z Z) :
    {t | t ∈ Icc 0 T ∧ ∃ i j, IsIncomingContact ε Z t i j}.Finite := by
  refine (hZ.finite_contacts.image Prod.fst).subset ?_
  rintro t ⟨ht, i, j, h⟩
  exact ⟨(t, i, j), ⟨ht, h⟩, rfl⟩

/-- Near each time `t` there are no contacts at other times. -/
theorem eventually_no_contact (hZ : IsSphereMotion ε T rule z Z) (t : ℝ) :
    ∀ᶠ r in 𝓝[≠] t, r ∈ Icc 0 T → ∀ i j, ¬ IsIncomingContact ε Z r i j := by
  have hfin := (contactTimes_finite hZ).subset (sdiff_subset (t := {t}))
  have hmem := hfin.isClosed.isOpen_compl.mem_nhds (x := t) (by simp)
  filter_upwards [mem_nhdsWithin_of_mem_nhds hmem, self_mem_nhdsWithin] with r hr hrt hrI i j hc
  exact hr ⟨⟨hrI, i, j, hc⟩, hrt⟩

theorem exists_quiet_left (hZ : IsSphereMotion ε T rule z Z) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    ∃ a ∈ Ico 0 t, ∀ r ∈ Ioo a t, ∀ i j, ¬ IsIncomingContact ε Z r i j := by
  have h := (eventually_no_contact hZ t).filter_mono (nhdsWithin_mono t fun r (hr : r < t) => hr.ne)
  obtain ⟨a, ha, hsub⟩ := (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset ht.1).1 h
  exact ⟨a, ha, fun r hr => hsub hr ⟨ha.1.trans hr.1.le, hr.2.le.trans ht.2⟩⟩

theorem exists_quiet_right (hZ : IsSphereMotion ε T rule z Z) {t : ℝ} (ht : t ∈ Ico 0 T) :
    ∃ b ∈ Ioc t T, ∀ r ∈ Ioo t b, ∀ i j, ¬ IsIncomingContact ε Z r i j := by
  have h := (eventually_no_contact hZ t).filter_mono (nhdsWithin_mono t fun r (hr : t < r) => hr.ne')
  obtain ⟨b, hb, hsub⟩ := (mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset ht.2).1 h
  exact ⟨b, hb, fun r hr => hsub hr ⟨ht.1.trans hr.1.le, hr.2.le.trans hb.2⟩⟩

/-- All particles fly freely just after `t`. -/
theorem flight_right (hZ : IsSphereMotion ε T rule z Z) {t : ℝ} (ht : t ∈ Ico 0 T) :
    ∃ b ∈ Ioc t T, ∀ s ∈ Ico t b, ∀ i, Z s i = ((Z t i).1 + (s - t) • (Z t i).2, (Z t i).2) := by
  obtain ⟨b, hb, hq⟩ := exists_quiet_right hZ ht
  refine ⟨b, hb, fun s hs i => hZ.flight i t s ht.1 hs.1 (hs.2.le.trans hb.2) fun r hr j hc => ?_⟩
  exact absurd hc (hq r ⟨hr.1, hr.2.trans_lt hs.2⟩ i j)

/-- Just before `t` there are no contacts, and the velocities are the left velocities at `t`. -/
theorem velocity_left (hZ : IsSphereMotion ε T rule z Z) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    ∃ a ∈ Ico 0 t, (∀ r ∈ Ioo a t, ∀ i j, ¬ IsIncomingContact ε Z r i j) ∧
      ∀ s ∈ Ioo a t, ∀ i, (Z s i).2 = preVelocity Z t i := by
  obtain ⟨a, ha, hq⟩ := exists_quiet_left hZ ht
  refine ⟨a, ha, hq, fun s hs i => (Tendsto.limUnder_eq ?_).symm⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hs.2] with r hr
  rw [hZ.flight i s r (ha.1.trans hs.1.le) hr.1.le (hr.2.le.trans ht.2)]
  exact fun q hq' j hc => absurd hc (hq q ⟨hs.1.trans hq'.1, hq'.2.trans_lt hr.2⟩ i j)

/-- A particle without a collision at `t` keeps its velocity. -/
theorem velocity_of_rejected (hZ : IsSphereMotion ε T rule z Z) {t : ℝ} (ht : t ∈ Ioc 0 T) {i : Fin N}
    (h : ∀ j, IsIncomingContact ε Z t i j → ¬ rule N Z t i j) : (Z t i).2 = preVelocity Z t i := by
  obtain ⟨a, ha, hq, hv⟩ := velocity_left hZ ht
  obtain ⟨s, hs⟩ := exists_between ha.2
  rw [← hv s hs i, hZ.flight i s t (ha.1.trans hs.1.le) hs.2.le ht.2]
  intro r hr j hc
  rcases hr.2.eq_or_lt with rfl | hlt
  · exact h j hc
  · exact absurd hc (hq r ⟨hs.1.trans hr.1, hlt⟩ i j)

/-! ### Elastic collisions -/

theorem dot3_smul_right (c : ℝ) (v d : Vec3) : dot3 v (smul3 c d) = c * dot3 v d := by
  simp only [dot3, smul3, Fin.sum_univ_three]
  ring

theorem postCollisionV_ne {v w n : Vec3} (h : dot3 (sub3 v w) n ≠ 0) : postCollisionV v w n ≠ v := by
  intro heq
  have hn : ∀ k, n k = 0 := fun k => by
    have hk := congrFun heq k
    simp only [postCollisionV, sub_eq_self, mul_eq_zero] at hk
    exact hk.resolve_left h
  exact h (by simp [dot3, hn])

theorem normSq3_nonneg (d : Vec3) : 0 ≤ normSq3 d := by
  unfold normSq3 dot3
  exact Finset.sum_nonneg fun k _ => mul_self_nonneg (d k)

/-- The two outgoing velocities of an elastic collision have the energy of the incoming ones. -/
theorem collision_energy {v w d : Vec3} (hε : 0 < ε) (hd : norm3 d = ε) :
    normSq3 (postCollisionV v w (smul3 ε⁻¹ d)) +
        normSq3 (postCollisionV w v (smul3 ε⁻¹ (fun k => -d k))) = normSq3 v + normSq3 w := by
  have hsq : normSq3 d = ε ^ 2 := by
    have hnn := normSq3_nonneg d
    rw [← hd, norm3, Real.sq_sqrt hnn]
  have hunit : normSq3 (smul3 ε⁻¹ d) = 1 := by
    have : normSq3 (smul3 ε⁻¹ d) = ε⁻¹ ^ 2 * normSq3 d := by
      simp only [normSq3, dot3, smul3, Fin.sum_univ_three]
      ring
    rw [this, hsq]
    field_simp
  have hexp : normSq3 (postCollisionV v w (smul3 ε⁻¹ d)) +
        normSq3 (postCollisionV w v (smul3 ε⁻¹ (fun k => -d k))) - (normSq3 v + normSq3 w) =
      2 * dot3 (sub3 v w) (smul3 ε⁻¹ d) ^ 2 * (normSq3 (smul3 ε⁻¹ d) - 1) := by
    simp only [normSq3, dot3, postCollisionV, sub3, smul3, Fin.sum_univ_three]
    ring
  rw [hunit] at hexp
  linarith

/-- An accepted contact changes the velocity. -/
theorem isCollision_of_accepted (hε : 0 < ε) (hZ : IsSphereMotion ε T rule z Z) {t : ℝ} (ht : t ∈ Icc 0 T)
    {i j : Fin N} (hc : IsIncomingContact ε Z t i j) (hr : rule N Z t i j) : IsCollision ε Z t i j := by
  refine ⟨hc, ?_⟩
  rw [hZ.collision t ht i j hc hr]
  refine postCollisionV_ne ?_
  rw [dot3_smul_right]
  exact mul_ne_zero (inv_ne_zero hε.ne') hc.2.2.2.ne

/-- The energy of the two partners of a collision. -/
theorem pair_energy (hε : 0 < ε) (hrule : IsFairRule rule) (hZ : IsSphereMotion ε T rule z Z) {t : ℝ}
    (ht : t ∈ Icc 0 T) {i j : Fin N} (hc : IsIncomingContact ε Z t i j) (hr : rule N Z t i j) :
    normSq3 (Z t i).2 + normSq3 (Z t j).2 =
      normSq3 (preVelocity Z t i) + normSq3 (preVelocity Z t j) := by
  rw [hZ.collision t ht i j hc hr, hZ.collision t ht j i (contact_symm hc) (hrule.symm N Z t i j hr)]
  have hneg : sub3 (Z t j).1 (Z t i).1 = fun k => -sub3 (Z t i).1 (Z t j).1 k := by
    funext k
    simp only [sub3]
    ring
  rw [hneg]
  exact collision_energy hε hc.2.2.1

/-- The energy does not jump. -/
theorem energy_left (hε : 0 < ε) (hrule : IsFairRule rule) (hZ : IsSphereMotion ε T rule z Z) {t : ℝ}
    (ht : t ∈ Ioc 0 T) : ∑ i, normSq3 (Z t i).2 = ∑ i, normSq3 (preVelocity Z t i) := by
  classical
  have htI : t ∈ Icc 0 T := ⟨ht.1.le, ht.2⟩
  let A : Fin N → Fin N → Prop := fun i j => IsIncomingContact ε Z t i j ∧ rule N Z t i j
  have hsymm : ∀ i j, A i j → A j i := fun i j h => ⟨contact_symm h.1, hrule.symm N Z t i j h.2⟩
  let σ : Fin N → Fin N := fun i => if h : ∃ j, A i j then h.choose else i
  have hσ : ∀ i j, A i j → σ i = j := fun i j h => by
    have hex : ∃ j, A i j := ⟨j, h⟩
    simp only [σ, dite_eq_left hex]
    exact hZ.binary t htI i _ _ hex.choose_spec.1 h.1
  have hσ' : ∀ i, (¬ ∃ j, A i j) → σ i = i := fun i h => by simp only [σ, dite_eq_right h]
  have hinv : ∀ i, σ (σ i) = i := fun i => by
    by_cases h : ∃ j, A i j
    · obtain ⟨j, hj⟩ := h
      rw [hσ i j hj, hσ j i (hsymm i j hj)]
    · rw [hσ' i h, hσ' i h]
  have hpair : ∀ i, (normSq3 (Z t i).2 - normSq3 (preVelocity Z t i)) +
      (normSq3 (Z t (σ i)).2 - normSq3 (preVelocity Z t (σ i))) = 0 := fun i => by
    by_cases h : ∃ j, A i j
    · obtain ⟨j, hj⟩ := h
      rw [hσ i j hj]
      linarith [pair_energy hε hrule hZ htI hj.1 hj.2]
    · rw [hσ' i h, velocity_of_rejected hZ ht fun j hc hr => h ⟨j, hc, hr⟩]
      simp
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  refine Finset.sum_involution (fun i _ => σ i) (fun i _ => hpair i) (fun i _ hne heq => hne ?_)
    (fun i _ => Finset.mem_univ _) fun i _ => hinv i
  have h := hpair i
  rw [heq] at h
  linarith

/-- Conservation of the kinetic energy along a motion. -/
theorem motion_energy (hε : 0 < ε) (hrule : IsFairRule rule) (hZ : IsSphereMotion ε T rule z Z) :
    ∀ t ∈ Icc 0 T, ∑ i, normSq3 (Z t i).2 = ∑ i, normSq3 (z i).2 := by
  refine interval_induction (by rw [hZ.initial]) (fun t ht hpast => ?_) fun t ht hPt => ?_
  · obtain ⟨a, ha, -, hv⟩ := velocity_left hZ ht
    obtain ⟨s, hs⟩ := exists_between ha.2
    rw [energy_left hε hrule hZ ht, ← hpast s ⟨ha.1.trans hs.1.le, hs.2⟩]
    exact Finset.sum_congr rfl fun i _ => by rw [hv s hs i]
  · obtain ⟨b, hb, hfl⟩ := flight_right hZ ht
    filter_upwards [Ioo_mem_nhdsGT hb.1] with s hs
    rw [← hPt]
    exact Finset.sum_congr rfl fun i _ => by rw [hfl s ⟨hs.1.le, hs.2⟩ i]

/-! ### Uniqueness -/

/-- Two continuous positions that agree before `t` agree at `t`. -/
theorem position_left (hZ : IsSphereMotion ε T rule z Z) (hZ' : IsSphereMotion ε T rule z Z') {t : ℝ}
    (ht : t ∈ Ioc 0 T) (hpast : ∀ s ∈ Ico 0 t, Z s = Z' s) (i : Fin N) : (Z t i).1 = (Z' t i).1 := by
  have hsub : Ioo 0 t ⊆ Icc 0 T := fun s hs => ⟨hs.1.le, hs.2.le.trans ht.2⟩
  have hlim : ∀ {Y : ℝ → Fin N → Phase}, IsSphereMotion ε T rule z Y →
      Tendsto (fun s => (Y s i).1) (𝓝[<] t) (𝓝 (Y t i).1) := fun {Y} hY => by
    rw [← nhdsWithin_Ioo_eq_nhdsLT ht.1]
    exact (hY.continuous_position i t ⟨ht.1.le, ht.2⟩).mono_left (nhdsWithin_mono t hsub)
  refine tendsto_nhds_unique_of_eventuallyEq (hlim hZ) (hlim hZ') ?_
  filter_upwards [Ioo_mem_nhdsLT ht.1] with s hs
  rw [hpast s ⟨hs.1.le, hs.2⟩]

/-- Two motions that agree before `t` agree at `t`. -/
theorem agree_left (hrule : IsFairRule rule) (hZ : IsSphereMotion ε T rule z Z)
    (hZ' : IsSphereMotion ε T rule z Z') {t : ℝ} (ht : t ∈ Ioc 0 T) (hpast : ∀ s ∈ Ico 0 t, Z s = Z' s) :
    Z t = Z' t := by
  have htI : t ∈ Icc 0 T := ⟨ht.1.le, ht.2⟩
  have hpos := position_left hZ hZ' ht hpast
  have hpre := preVelocity_congr ht.1 hpast
  have hcon : ∀ i j, IsIncomingContact ε Z t i j ↔ IsIncomingContact ε Z' t i j := fun i j =>
    contact_congr_position hpre hpos
  have hru : ∀ i j, rule N Z t i j ↔ rule N Z' t i j := fun i j =>
    ⟨hrule.causal N Z Z' t ht.1 hpast i j, hrule.causal N Z' Z t ht.1 (fun s hs => (hpast s hs).symm) i j⟩
  funext i
  refine Prod.ext (hpos i) ?_
  by_cases h : ∃ j, IsIncomingContact ε Z t i j ∧ rule N Z t i j
  · obtain ⟨j, hc, hr⟩ := h
    rw [hZ.collision t htI i j hc hr, hZ'.collision t htI i j ((hcon i j).1 hc) ((hru i j).1 hr),
      hpre, hpos i, hpos j]
  · rw [velocity_of_rejected hZ ht fun j hc hr => h ⟨j, hc, hr⟩,
      velocity_of_rejected hZ' ht fun j hc hr => h ⟨j, (hcon i j).2 hc, (hru i j).2 hr⟩, hpre]

/-- Two motions that agree at `t` agree just after `t`. -/
theorem agree_right (hZ : IsSphereMotion ε T rule z Z) (hZ' : IsSphereMotion ε T rule z Z') {t : ℝ}
    (ht : t ∈ Ico 0 T) (h : Z t = Z' t) : ∀ᶠ s in 𝓝[>] t, Z s = Z' s := by
  obtain ⟨b, hb, hfl⟩ := flight_right hZ ht
  obtain ⟨b', hb', hfl'⟩ := flight_right hZ' ht
  filter_upwards [Ioo_mem_nhdsGT hb.1, Ioo_mem_nhdsGT hb'.1] with s hs hs'
  funext i
  rw [hfl s ⟨hs.1.le, hs.2⟩ i, hfl' s ⟨hs'.1.le, hs'.2⟩ i, h]

/-! ### Paths of single particles -/

theorem position_continuousAt (hZ : IsSphereMotion ε T rule z Z) (i : Fin N) (t : Icc (0 : ℝ) T) :
    ContinuousAt (fun s : Icc (0 : ℝ) T => (Z s i).1) t :=
  (continuousOn_iff_continuous_domRestrict.1 (hZ.continuous_position i)).continuousAt

/-- The path of a particle is right-continuous with left limits. -/
theorem motion_cadlag (hZ : IsSphereMotion ε T rule z Z) (i : Fin N) :
    IsCadlag fun t : Icc (0 : ℝ) T => Z t i := by
  refine ⟨fun t => ?_, fun t => ?_⟩
  · refine ((position_continuousAt hZ i t).continuousWithinAt).prodMk ?_
    rcases t.2.2.eq_or_lt with hT | hT
    · have hempty : Ioi t = ∅ := by
        ext s
        simp only [mem_Ioi, mem_empty_iff_false, iff_false, not_lt]
        exact Subtype.coe_le_coe.1 (s.2.2.trans hT.ge)
      simp [ContinuousWithinAt, hempty]
    · obtain ⟨b, hb, hfl⟩ := flight_right hZ ⟨t.2.1, hT⟩
      refine tendsto_const_nhds.congr' ?_
      have hmem : {s : Icc (0 : ℝ) T | (s : ℝ) < b} ∈ 𝓝[>] t :=
        mem_nhdsWithin_of_mem_nhds ((isOpen_Iio.preimage continuous_subtype_val).mem_nhds hb.1)
      filter_upwards [hmem, self_mem_nhdsWithin] with s hsb hst
      rw [hfl s ⟨Subtype.coe_le_coe.2 (le_of_lt hst), hsb⟩ i]
  · rcases t.2.1.eq_or_lt with h0 | h0
    · have hempty : Iio t = ∅ := by
        ext s
        simp only [mem_Iio, mem_empty_iff_false, iff_false, not_lt]
        exact Subtype.coe_le_coe.1 (h0.ge.trans s.2.1)
      exact ⟨Z t i, by simp [hempty]⟩
    · obtain ⟨a, ha, -, hv⟩ := velocity_left hZ ⟨h0, t.2.2⟩
      refine ⟨((Z t i).1, preVelocity Z t i),
        ((position_continuousAt hZ i t).continuousWithinAt.tendsto).prodMk_nhds ?_⟩
      refine tendsto_const_nhds.congr' ?_
      have hmem : {s : Icc (0 : ℝ) T | a < (s : ℝ)} ∈ 𝓝[<] t :=
        mem_nhdsWithin_of_mem_nhds ((isOpen_Ioi.preimage continuous_subtype_val).mem_nhds ha.2)
      filter_upwards [hmem, self_mem_nhdsWithin] with s hsa hst
      exact (hv s ⟨hsa, Subtype.coe_lt_coe.2 hst⟩ i).symm

end HardSphereFluctuations.Proofs.Kinetic.TrajectoryAux
