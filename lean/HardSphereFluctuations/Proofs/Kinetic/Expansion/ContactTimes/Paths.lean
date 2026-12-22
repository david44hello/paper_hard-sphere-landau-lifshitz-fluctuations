-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.SlabMeasurable

@[expose] public section

/-!
# The distance of two particles as a function of time

Along the juxtaposed evolutions of the clusters the positions are continuous, and after each time all particles fly freely
for a while. So the squared distance of two particles is a quadratic polynomial just after each time. If the distance is
different from `ε` at all rational times, then the times at which it is `ε` are isolated on the right, hence countable.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.ContactTimesAux

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter TrajectoryAux

/-! ### Quadratic polynomials -/

/-- A quadratic polynomial with three different zeros is zero. -/
theorem quadratic_eq_zero {A B C h₁ h₂ h₃ : ℝ} (h12 : h₁ ≠ h₂) (h23 : h₂ ≠ h₃) (h13 : h₁ ≠ h₃)
    (e₁ : A + B * h₁ + C * h₁ ^ 2 = 0) (e₂ : A + B * h₂ + C * h₂ ^ 2 = 0) (e₃ : A + B * h₃ + C * h₃ ^ 2 = 0) :
    A = 0 ∧ B = 0 ∧ C = 0 := by
  have h1 : B + C * (h₁ + h₂) = 0 := mul_left_cancel₀ (sub_ne_zero.2 h12) (by linear_combination e₁ - e₂)
  have h2 : B + C * (h₂ + h₃) = 0 := mul_left_cancel₀ (sub_ne_zero.2 h23) (by linear_combination e₂ - e₃)
  have hC : C = 0 := mul_left_cancel₀ (sub_ne_zero.2 h13) (by linear_combination h1 - h2)
  have hB : B = 0 := by simpa [hC] using h1
  exact ⟨by simpa [hB, hC] using e₁, hB, hC⟩

/-- The squared distance along two free flights. -/
theorem normSq3_flight (x y v w : Vec3) (h : ℝ) :
    normSq3 (sub3 (x + h • v) (y + h • w)) =
      normSq3 (sub3 x y) + 2 * dot3 (sub3 x y) (sub3 v w) * h + normSq3 (sub3 v w) * h ^ 2 := by
  simp only [normSq3, dot3, sub3, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem norm3_eq_iff {ε : ℝ} (hε : 0 < ε) (x : Vec3) : norm3 x = ε ↔ normSq3 x = ε ^ 2 := by
  rw [norm3, Real.sqrt_eq_iff_eq_sq (normSq3_nonneg x) hε.le]

/-- If two free flights have the distance `ε` at times arbitrarily close to `t` from the right, then they keep it. -/
theorem isolated_right {ε t b : ℝ} (hε : 0 < ε) (htb : t < b) {p q : ℝ → Phase}
    (hp : ∀ s ∈ Ico t b, p s = ((p t).1 + (s - t) • (p t).2, (p t).2))
    (hq : ∀ s ∈ Ico t b, q s = ((q t).1 + (s - t) • (q t).2, (q t).2))
    {r : ℝ} (hr : r ∈ Ioo t b) (hne : norm3 (sub3 (p r).1 (q r).1) ≠ ε) :
    ∃ y, t < y ∧ ∀ s ∈ Ioo t y, norm3 (sub3 (p s).1 (q s).1) ≠ ε := by
  by_contra! hall
  obtain ⟨s₁, h₁, e₁⟩ := hall b htb
  obtain ⟨s₂, h₂, e₂⟩ := hall s₁ h₁.1
  obtain ⟨s₃, h₃, e₃⟩ := hall s₂ h₂.1
  have key : ∀ s ∈ Ico t b, norm3 (sub3 (p s).1 (q s).1) = ε ↔
      normSq3 (sub3 (p t).1 (q t).1) - ε ^ 2 + 2 * dot3 (sub3 (p t).1 (q t).1) (sub3 (p t).2 (q t).2) * (s - t) +
        normSq3 (sub3 (p t).2 (q t).2) * (s - t) ^ 2 = 0 := fun s hs => by
    rw [norm3_eq_iff hε, hp s hs, hq s hs, normSq3_flight]
    constructor <;> intro h <;> linarith
  have m₁ : s₁ ∈ Ico t b := ⟨h₁.1.le, h₁.2⟩
  have m₂ : s₂ ∈ Ico t b := ⟨h₂.1.le, h₂.2.trans h₁.2⟩
  have m₃ : s₃ ∈ Ico t b := ⟨h₃.1.le, h₃.2.trans m₂.2⟩
  obtain ⟨hA, hB, hC⟩ := quadratic_eq_zero (h₁ := s₁ - t) (h₂ := s₂ - t) (h₃ := s₃ - t)
    (fun h => h₂.2.ne (by linarith)) (fun h => h₃.2.ne (by linarith)) (fun h => (h₃.2.trans h₂.2).ne (by linarith))
    ((key s₁ m₁).1 e₁) ((key s₂ m₂).1 e₂) ((key s₃ m₃).1 e₃)
  refine hne ((key r ⟨hr.1.le, hr.2⟩).2 ?_)
  rw [hA, hB, hC]
  ring

/-! ### Paths of the clusters -/

section Flow

variable {W : Type} [Finite W] (Q : Slab)

theorem flow_position_continuousOn (X : W → Phase) (l : W) : ContinuousOn (fun t => (Q.flow X t l).1) (Icc 0 Q.τ) := by
  unfold Slab.flow
  rcases dynamics_cases Q.ε Q.τ (slabRule Q.ε Q.τ Q.Λ Q.Γ) (Nat.card W)
    (fun k => X ((Finite.equivFin W).symm k)) with h | h
  · exact h.continuous_position _
  · simp only [h]
    fun_prop

theorem flow_flight_right (X : W → Phase) (l : W) {t : ℝ} (ht : t ∈ Ico 0 Q.τ) : ∃ b, t < b ∧ ∀ s ∈ Ico t b,
    Q.flow X s l = ((Q.flow X t l).1 + (s - t) • (Q.flow X t l).2, (Q.flow X t l).2) := by
  unfold Slab.flow
  rcases dynamics_cases Q.ε Q.τ (slabRule Q.ε Q.τ Q.Λ Q.Γ) (Nat.card W)
    (fun k => X ((Finite.equivFin W).symm k)) with h | h
  · obtain ⟨b, hb, hfl⟩ := flight_right h ht
    exact ⟨b, hb.1, fun s hs => hfl s hs _⟩
  · refine ⟨t + 1, by linarith, fun s _ => ?_⟩
    simp only [h]
    refine Prod.ext ?_ rfl
    funext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

end Flow

variable {V : Type} [Finite V] (Q : Slab) (𝒞 : Setoid V)

/-- The distance of `a` and `b` at time `t` along the juxtaposed evolutions of the clusters. -/
noncomputable def gap (X : V → Phase) (t : ℝ) (a b : V) : ℝ :=
  norm3 (sub3 (Q.clusterFlow 𝒞 X t a).1 (Q.clusterFlow 𝒞 X t b).1)

/-- The evolution of `l` in terms of the class `q` that contains `l`. -/
theorem clusterFlow_eq (X : V → Phase) (t : ℝ) {l : V} {q : Quotient 𝒞} (hl : Quotient.mk 𝒞 l = q) :
    Q.clusterFlow 𝒞 X t l = Q.flow (V := ClassOf 𝒞 q) (fun k => X k) t ⟨l, hl⟩ := by
  subst hl
  rfl

/-- The evolution of `l` depends on the starts of its class only. -/
theorem clusterFlow_congr {X X' : V → Phase} {l : V} (h : ∀ k, Quotient.mk 𝒞 k = Quotient.mk 𝒞 l → X k = X' k)
    (t : ℝ) : Q.clusterFlow 𝒞 X t l = Q.clusterFlow 𝒞 X' t l := by
  have hX : (fun k : ClassOf 𝒞 (Quotient.mk 𝒞 l) => X k) = fun k : ClassOf 𝒞 (Quotient.mk 𝒞 l) => X' k :=
    funext fun k => h k k.2
  unfold Slab.clusterFlow
  rw [hX]

theorem clusterFlow_position_continuousOn (X : V → Phase) (l : V) :
    ContinuousOn (fun t => (Q.clusterFlow 𝒞 X t l).1) (Icc 0 Q.τ) :=
  flow_position_continuousOn Q (W := ClassOf 𝒞 (Quotient.mk 𝒞 l)) (fun k => X k) ⟨l, rfl⟩

theorem gap_continuousOn (X : V → Phase) (a b : V) : ContinuousOn (fun t => gap Q 𝒞 X t a b) (Icc 0 Q.τ) := by
  have hc : Continuous fun p : Vec3 × Vec3 => norm3 (sub3 p.1 p.2) := by
    unfold norm3 normSq3 dot3 sub3
    fun_prop
  exact hc.comp_continuousOn
    ((clusterFlow_position_continuousOn Q 𝒞 X a).prodMk (clusterFlow_position_continuousOn Q 𝒞 X b))

/-- **The times at which two particles have the distance `ε` are countable**, if none of them is rational. -/
theorem countable_gap_times (hε : 0 < Q.ε) (X : V → Phase) (a b : V)
    (hrat : ∀ q : ℚ, (q : ℝ) ∈ Icc 0 Q.τ → gap Q 𝒞 X q a b ≠ Q.ε) :
    {t | t ∈ Icc 0 Q.τ ∧ gap Q 𝒞 X t a b = Q.ε}.Countable := by
  set S := {t | t ∈ Icc 0 Q.τ ∧ gap Q 𝒞 X t a b = Q.ε} with hS
  refine ((countable_singleton Q.τ).union (countable_setOfPred_isolated_right_within (s := S))).mono fun t ht => ?_
  rcases ht.1.2.eq_or_lt with h | h
  · exact Or.inl h
  refine Or.inr ⟨ht, ?_⟩
  obtain ⟨b₁, hb₁, h₁⟩ := flow_flight_right Q (W := ClassOf 𝒞 (Quotient.mk 𝒞 a)) (fun k => X k) ⟨a, rfl⟩ ⟨ht.1.1, h⟩
  obtain ⟨b₂, hb₂, h₂⟩ := flow_flight_right Q (W := ClassOf 𝒞 (Quotient.mk 𝒞 b)) (fun k => X k) ⟨b, rfl⟩ ⟨ht.1.1, h⟩
  have hmin : t < min (min b₁ b₂) Q.τ := lt_min (lt_min hb₁ hb₂) h
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hmin
  obtain ⟨y, hy, hall⟩ := isolated_right hε hmin (p := fun s => Q.clusterFlow 𝒞 X s a)
    (q := fun s => Q.clusterFlow 𝒞 X s b)
    (fun s hs => h₁ s ⟨hs.1, hs.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩)
    (fun s hs => h₂ s ⟨hs.1, hs.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩)
    ⟨hq, hq'⟩ (hrat q ⟨ht.1.1.trans hq.le, hq'.le.trans (min_le_right _ _)⟩)
  rw [← empty_mem_iff_bot, mem_nhdsWithin_iff_exists_mem_nhds_inter]
  refine ⟨Iio y, Iio_mem_nhds hy, ?_⟩
  rintro s ⟨hsy, hsS, hts⟩
  exact hall s ⟨hts, hsy⟩ hsS.2

/-! ### A common zero can be seen at rational times -/

theorem exists_rat_near {τ t δ : ℝ} (hτ : 0 < τ) (ht : t ∈ Icc 0 τ) (hδ : 0 < δ) :
    ∃ q : ℚ, (q : ℝ) ∈ Icc 0 τ ∧ |(q : ℝ) - t| < δ := by
  have hlt : max 0 (t - δ) < min τ (t + δ) := by
    refine max_lt (lt_min hτ (by linarith [ht.1])) (lt_min (by linarith [ht.2]) (by linarith))
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hlt
  refine ⟨q, ⟨(le_max_left _ _).trans hq.le, hq'.le.trans (min_le_left _ _)⟩, abs_lt.2 ⟨?_, ?_⟩⟩
  · linarith [(le_max_right 0 (t - δ)).trans_lt hq]
  · linarith [hq'.trans_le (min_le_right τ (t + δ))]

/-- A nonnegative continuous function has a zero in `[0, τ]` if and only if it is arbitrarily small at rational times. -/
theorem exists_zero_iff {τ : ℝ} (hτ : 0 < τ) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 τ)) (h0 : ∀ t, 0 ≤ f t) :
    (∃ t ∈ Icc 0 τ, f t = 0) ↔ ∀ n : ℕ, ∃ q : ℚ, (q : ℝ) ∈ Icc 0 τ ∧ f q < 1 / (n + 1) := by
  constructor
  · rintro ⟨t, ht, hz⟩ n
    obtain ⟨δ, hδ, hd⟩ := Metric.continuousOn_iff.1 hf t ht (1 / (n + 1)) Nat.one_div_pos_of_nat
    obtain ⟨q, hq, hqt⟩ := exists_rat_near hτ ht hδ
    have := hd q hq hqt
    rw [hz, Real.dist_eq, sub_zero] at this
    exact ⟨q, hq, (le_abs_self _).trans_lt this⟩
  · intro h
    obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hτ.le) hf
    refine ⟨t, ht, le_antisymm (le_of_forall_pos_lt_add fun δ hδ => ?_) (h0 t)⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    obtain ⟨q, hq, hqn⟩ := h n
    rw [zero_add]
    exact ((isMinOn_iff.1 hmin q hq).trans_lt hqn).trans hn

end HardSphereFluctuations.Proofs.Kinetic.ContactTimesAux
