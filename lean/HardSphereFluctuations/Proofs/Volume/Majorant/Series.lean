-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Volume.Majorant.Collision
public import HardSphereFluctuations.Lemma62.MildEstimates.Series
import Mathlib.Tactic

@[expose] public section

/-!
# The terms of the majorant series

The terms are families in all real times: after the terminal time `t` the time integrals are zero. The `k`-th term has
the growth constant `C Kᵏ |r - t|ᵏ / k!` when each collision loses the exponent `Δ`. With `Δ = d / n` for the `n`-th
term the constants are summable.
-/

namespace HardSphereFluctuations.Proofs.Volume.MajorantAux

open scoped BigOperators Interval
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.MildEvolution.MildEstimatesAux

/-! ### Elementary rules for slow growth -/

section Rules

variable {b b' C C' : ℝ} {f : Vec3 → Vec3 → ℝ}

lemma slowGrowth_mono (hf : HasSlowGrowth b C f) (hb : b ≤ b') (hC : C ≤ C') :
    HasSlowGrowth b' C' f := by
  have hC0 := hf.nonneg
  have h : ∀ v : Vec3, C * Real.exp (b * normSq3 v) ≤ C' * Real.exp (b' * normSq3 v) := fun v =>
    mul_le_mul hC (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hb (nsq_nonneg v)))
      (Real.exp_pos _).le (hC0.trans hC)
  exact ⟨hf.continuous, fun x v => (hf.bound x v).trans (h v), hf.integrable_sq, fun v =>
    (hf.bound_sq v).trans (pow_le_pow_left₀ (mul_nonneg hC0 (Real.exp_pos _).le) (h v) 2)⟩

lemma slowGrowth_shift (hf : HasSlowGrowth b C f) (a : ℝ) :
    HasSlowGrowth b C fun x v => f (x + a • v) v := by
  refine ⟨hf.continuous.comp (f := fun q : Vec3 × Vec3 => (q.1 + a • q.2, q.2)) (by fun_prop),
    fun x v => hf.bound _ v, fun v => (hf.integrable_sq v).comp_add_right (a • v), fun v => ?_⟩
  rw [integral_add_right_eq_self (μ := (volume : Measure Vec3)) (fun x : Vec3 => f x v ^ 2) (a • v)]
  exact hf.bound_sq v

lemma slowGrowth_abs (hf : HasSlowGrowth b C f) : HasSlowGrowth b C fun x v => |f x v| := by
  refine ⟨hf.continuous.abs, fun x v => ?_, fun v => ?_, fun v => ?_⟩
  · rw [abs_abs]
    exact hf.bound x v
  · simpa only [sq_abs] using hf.integrable_sq v
  · simpa only [sq_abs] using hf.bound_sq v

lemma slowGrowth_const_mul (hf : HasSlowGrowth b C f) {c : ℝ} (hc : 0 ≤ c) :
    HasSlowGrowth b (c * C) fun x v => c * f x v := by
  refine ⟨continuous_const.mul hf.continuous, fun x v => ?_, fun v => ?_, fun v => ?_⟩
  · rw [abs_mul, abs_of_nonneg hc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hf.bound x v) hc
  · simp only [mul_pow]
    exact (hf.integrable_sq v).const_mul _
  · simp only [mul_pow]
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (hf.bound_sq v) (sq_nonneg c)).trans (le_of_eq ?_)
    ring

end Rules

/-! ### Families in time -/

/-- A family in time, jointly continuous, with growth constants `m s`. -/
structure SlowFamily (b : ℝ) (m : ℝ → ℝ) (h : ℝ → Vec3 → Vec3 → ℝ) : Prop where
  contm : Continuous m
  cont : Continuous fun q : ℝ × Vec3 × Vec3 => h q.1 q.2.1 q.2.2
  growth : ∀ s, HasSlowGrowth b (m s) (h s)

/-- The integral over the times `s ∈ [r, t]` along the free flight that starts at `(r, x, v)`. -/
noncomputable def flightIcc (κ t : ℝ) (k : ℝ → Vec3 → Vec3 → ℝ) (r : ℝ) (x v : Vec3) : ℝ :=
  ∫ s in Icc r t, k s (x + ((s - r) / κ) • v) v

section Families

variable {γ A b c Δ κ t : ℝ} {m : ℝ → ℝ} {h k : ℝ → Vec3 → Vec3 → ℝ}

lemma continuous_flow (κ r : ℝ) :
    Continuous fun q : ℝ × Vec3 × Vec3 => (q.1, q.2.1 + ((q.1 - r) / κ) • q.2.2, q.2.2) := by
  fun_prop

lemma continuous_along (hk : Continuous fun q : ℝ × Vec3 × Vec3 => k q.1 q.2.1 q.2.2) (r : ℝ)
    (x v : Vec3) : Continuous fun s : ℝ => k s (x + ((s - r) / κ) • v) v :=
  (hk.comp (continuous_flow κ r)).comp (f := fun s : ℝ => (s, x, v)) (by fun_prop)

lemma setIntegral_Icc_eq_max (φ : ℝ → ℝ) (r t : ℝ) :
    ∫ s in Icc r t, φ s = ∫ s in r..(max r t), φ s := by
  rcases le_total r t with hrt | htr
  · rw [max_eq_right hrt, intervalIntegral.integral_of_le hrt, integral_Icc_eq_integral_Ioc]
  · rw [max_eq_left htr, intervalIntegral.integral_same, integral_Icc_eq_integral_Ioc,
      Ioc_eq_empty (not_lt.mpr htr), Measure.restrict_empty, integral_zero_measure]

lemma continuous_flightIcc (hk : Continuous fun q : ℝ × Vec3 × Vec3 => k q.1 q.2.1 q.2.2) :
    Continuous fun q : ℝ × Vec3 × Vec3 => flightIcc κ t k q.1 q.2.1 q.2.2 := by
  have h1 : Continuous (Function.uncurry fun (q : ℝ × Vec3 × Vec3) (s : ℝ) =>
      k s (q.2.1 + ((s - q.1) / κ) • q.2.2) q.2.2) :=
    hk.comp (f := fun z : (ℝ × Vec3 × Vec3) × ℝ =>
      (z.2, z.1.2.1 + ((z.2 - z.1.1) / κ) • z.1.2.2, z.1.2.2)) (by fun_prop)
  have h2 := fun (s : ℝ × Vec3 × Vec3 → ℝ) (hs : Continuous s) =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (μ := (volume : Measure ℝ)) (a₀ := t) h1 (s := s) hs
  refine ((h2 (fun q => max q.1 t) (by fun_prop)).sub (h2 (fun q => q.1) (by fun_prop))).congr
    fun q => ?_
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun s => k s (q.2.1 + ((s - q.1) / κ) • q.2.2) q.2.2)
      volume a b := fun a b => (continuous_along hk q.1 q.2.1 q.2.2).intervalIntegrable a b
  rw [flightIcc, setIntegral_Icc_eq_max]
  exact intervalIntegral.integral_interval_sub_left (hi _ _) (hi _ _)

lemma flightIcc_family {m' : ℝ → ℝ} (hk : SlowFamily b m k) (hm' : Continuous m')
    (hmm : ∀ r, ∫ s in Icc r t, m s ≤ m' r) : SlowFamily b m' (flightIcc κ t k) := by
  have hc := continuous_flightIcc (κ := κ) (t := t) hk.cont
  refine ⟨hm', hc, fun r => ?_⟩
  have hshift := fun s => slowGrowth_shift (hk.growth s) ((s - r) / κ)
  have hint : IntegrableOn m (Icc r t) := hk.contm.integrableOn_Icc
  have hm0 : ∀ s, 0 ≤ m s := fun s => (hk.growth s).nonneg
  have hI : 0 ≤ ∫ s in Icc r t, m s := integral_nonneg hm0
  have hr : HasSlowGrowth b (∫ s in Icc r t, m s) (flightIcc κ t k r) := by
    have hL2 := fun v : Vec3 => integrable_sq_integral (ν := volume.restrict (Icc r t))
      (μ := (volume : Measure Vec3)) (φ := fun s x => k s (x + ((s - r) / κ) • v) v)
      (m := fun s => m s * Real.exp (b * normSq3 v))
      ((hk.cont.comp (continuous_flow κ r)).comp (f := fun q : ℝ × Vec3 => (q.1, q.2, v))
        (by fun_prop)).measurable
      (fun s => mul_nonneg (hm0 s) (Real.exp_pos _).le) (hk.contm.mul continuous_const).measurable
      (hint.mul_const _) (fun s => (hshift s).integrable_sq v) fun s => (hshift s).bound_sq v
    refine ⟨hc.comp (f := fun q : Vec3 × Vec3 => (r, q)) (by fun_prop),
      abs_average_le (H := fun s x v => k s (x + ((s - r) / κ) • v) v) hint
        fun s => (hshift s).bound, fun v => (hL2 v).1, fun v => ?_⟩
    rw [← integral_mul_const]
    exact (hL2 v).2
  exact slowGrowth_mono hr le_rfl (hmm r)

lemma majorantCollision_family (hA : 0 ≤ A) (hb : 0 ≤ b) (hc : 0 < c) (hbc : b + c ≤ γ) (hΔ : 0 < Δ)
    (hh : SlowFamily b m h) :
    SlowFamily (b + Δ) (fun s => majorantConst c A * (1 + (Real.sqrt Δ)⁻¹) * m s)
      (fun s => majorantCollision γ A (h s)) :=
  ⟨continuous_const.mul hh.contm,
    continuous_majorantCollision_param hA hb hc hbc hh.contm hh.cont fun s => (hh.growth s).bound,
    fun s => slowGrowth_majorantCollision hA hb hc hbc hΔ (hh.growth s)⟩

lemma const_mul_slowFamily (hh : SlowFamily b m h) {a : ℝ} (ha : 0 ≤ a) :
    SlowFamily b (fun s => a * m s) fun s x v => a * h s x v :=
  ⟨continuous_const.mul hh.contm, continuous_const.mul hh.cont, fun s =>
    slowGrowth_const_mul (hh.growth s) ha⟩

lemma slowFamily_congr {b' : ℝ} {m' : ℝ → ℝ} (hh : SlowFamily b m h) (hb : b = b')
    (hm : ∀ s, m s = m' s) : SlowFamily b' m' h := by
  subst hb
  rwa [show m = m' from funext hm] at hh

lemma setIntegral_pow_le {a : ℝ} (ha : 0 ≤ a) (t r : ℝ) (k : ℕ) :
    ∫ s in Icc r t, a * |s - t| ^ k ≤ a * (|r - t| ^ (k + 1) / (k + 1)) := by
  rw [← integral_pow_step, integral_Icc_eq_integral_Ioc]
  have hint : IntegrableOn (fun s => a * |s - t| ^ k) (Ι r t) :=
    (Continuous.intervalIntegrable (by fun_prop) r t).def'
  exact setIntegral_mono_set hint (ae_of_all _ fun s => by positivity)
    (ae_of_all _ fun s hs => Ioc_subset_uIoc hs)

end Families

/-! ### The terms -/

section Terms

variable {κ γ A b c C t : ℝ} {f : Vec3 → Vec3 → ℝ}

lemma majorantTerm_succ (κ γ A t : ℝ) (f : Vec3 → Vec3 → ℝ) (n : ℕ) (r : ℝ) (x v : Vec3) :
    majorantTerm κ γ A t f (n + 1) r x v = (κ ^ 2)⁻¹ *
      flightIcc κ t (fun s => majorantCollision γ A (majorantTerm κ γ A t f n s)) r x v := rfl

lemma majorantTerm_zero_family (hf : HasSlowGrowth b C f) :
    SlowFamily b (fun _ => C) (majorantTerm κ γ A t f 0) :=
  ⟨continuous_const, (hf.continuous.comp (f := fun q : ℝ × Vec3 × Vec3 =>
      (q.2.1 + ((t - q.1) / κ) • q.2.2, q.2.2)) (by fun_prop)).abs,
    fun s => slowGrowth_abs (slowGrowth_shift hf ((t - s) / κ))⟩

/-- The factor of one collision together with one time integral. -/
noncomputable def majorantStep (κ c A Δ : ℝ) : ℝ :=
  (κ ^ 2)⁻¹ * (majorantConst c A * (1 + (Real.sqrt Δ)⁻¹))

lemma majorantTerm_family {Δ : ℝ} (hA : 0 ≤ A) (hc : 0 < c) (hf : HasSlowGrowth b C f) (hb : 0 ≤ b)
    (hΔ : 0 < Δ) {N : ℕ} (hN : b + N * Δ + c ≤ γ) :
    ∀ k ≤ N, SlowFamily (b + k * Δ)
      (fun r => C * (majorantStep κ c A Δ ^ k * |r - t| ^ k / k.factorial))
      (majorantTerm κ γ A t f k) := by
  intro k
  induction k with
  | zero =>
      intro _
      exact slowFamily_congr (majorantTerm_zero_family hf) (by simp) fun s => by simp
  | succ k ih =>
      intro hk
      have hkN : (k : ℝ) * Δ ≤ N * Δ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.le_succ k).trans hk) hΔ.le
      have hbk : 0 ≤ b + k * Δ := by positivity
      have hC := hf.nonneg
      have hP := majorantConst_nonneg (c := c) hA
      have h1 := majorantCollision_family (γ := γ) hA hbk hc (by linarith) hΔ (ih (by omega))
      set D : ℝ := majorantConst c A * (1 + (Real.sqrt Δ)⁻¹) with hD
      set K : ℝ := majorantStep κ c A Δ with hK
      have hD0 : 0 ≤ D := by positivity
      have hK0 : 0 ≤ K := mul_nonneg (by positivity) hD0
      have h2 : SlowFamily (b + k * Δ + Δ)
          (fun r => D * C * (K ^ k / k.factorial) * (|r - t| ^ (k + 1) / (k + 1)))
          (flightIcc κ t fun s => majorantCollision γ A (majorantTerm κ γ A t f k s)) := by
        refine flightIcc_family h1 (by fun_prop) fun r => le_trans (le_of_eq ?_)
          (setIntegral_pow_le (a := D * C * (K ^ k / k.factorial)) (by positivity) t r k)
        congr 1
        funext s
        ring
      refine slowFamily_congr (const_mul_slowFamily h2 (a := (κ ^ 2)⁻¹) (by positivity))
        (by push_cast; ring) fun r => ?_
      have h3 : ((k : ℝ) + 1) ≠ 0 := by positivity
      have h4 : (k.factorial : ℝ) ≠ 0 := by positivity
      rw [pow_succ K k, show K = (κ ^ 2)⁻¹ * D from rfl, Nat.factorial_succ]
      push_cast
      field_simp

/-- The constant in the exponential series of the majorant. -/
noncomputable def seriesConst (κ c A : ℝ) : ℝ := (κ ^ 2)⁻¹ * majorantConst c A

lemma seriesConst_nonneg (hA : 0 ≤ A) : 0 ≤ seriesConst κ c A :=
  mul_nonneg (by positivity) (majorantConst_nonneg hA)

/-- Every term belongs to a family with an exponent of at most `b + d`, and at times `r` with `|r - t| ≤ S` its growth
constant is `termConst`. -/
lemma exists_majorantTerm_family {d S : ℝ} (hA : 0 ≤ A) (hc : 0 < c) (hf : HasSlowGrowth b C f)
    (hb : 0 ≤ b) (hd : 0 < d) (hbd : b + d + c ≤ γ) (n : ℕ) :
    ∃ (b' : ℝ) (m : ℝ → ℝ), 0 ≤ b' ∧ b' ≤ b + d ∧ SlowFamily b' m (majorantTerm κ γ A t f n) ∧
      ∀ r, |r - t| ≤ S → m r ≤ C * termConst 1 (seriesConst κ c A * S) d n := by
  have hC := hf.nonneg
  have hP := majorantConst_nonneg (c := c) hA
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨b, fun _ => C, hb, by linarith, majorantTerm_zero_family hf, fun r _ => by simp [termConst]⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hΔ : 0 < d / n := by positivity
  have hnd : (n : ℝ) * (d / n) = d := by field_simp
  have hroot : (Real.sqrt (d / n))⁻¹ = Real.sqrt (n / d) := by rw [← Real.sqrt_inv, inv_div]
  have hfam := majorantTerm_family (κ := κ) (γ := γ) (t := t) hA hc hf hb hΔ (N := n)
    (by rw [hnd]; exact hbd) n le_rfl
  refine ⟨_, _, by rw [hnd]; linarith, by rw [hnd], hfam, fun r hr => ?_⟩
  unfold termConst majorantStep seriesConst
  rw [hroot, one_mul]
  refine mul_le_mul_of_nonneg_left ?_ hC
  have hpow : |r - t| ^ n ≤ S ^ n := pow_le_pow_left₀ (abs_nonneg _) hr n
  calc _ ≤ ((κ ^ 2)⁻¹ * (majorantConst c A * (1 + Real.sqrt (n / d)))) ^ n * S ^ n / n.factorial := by
        gcongr
    _ = _ := by
        rw [← mul_pow, div_mul_eq_mul_div, ← mul_pow]
        congr 2
        ring

lemma majorantTerm_nonneg (hA : 0 ≤ A) (n : ℕ) (r : ℝ) (x v : Vec3) :
    0 ≤ majorantTerm κ γ A t f n r x v := by
  cases n with
  | zero => exact abs_nonneg _
  | succ n =>
      exact mul_nonneg (by positivity) (integral_nonneg fun s => integral_nonneg fun w =>
        integral_nonneg fun ω => majI_nonneg hA _ _ _ _)

end Terms

/-! ### The terms for a density with a Gaussian bound -/

section Density

variable {κ γ A b C t : ℝ} {f : Vec3 → Vec3 → ℝ} {G : ℝ → Vec3 → Vec3 → ℝ}

/-- The constant `A` of a density on a nonempty time interval is nonnegative. -/
lemma constant_nonneg {T : ℝ} (hG : IsGaussianDensity T γ A G) (ht : t ∈ Icc 0 T) :
    0 ≤ A :=
  nonneg_of_mul_nonneg_left ((hG.nonneg t ht 0 0).trans (hG.bound t ht 0 0)) (Real.exp_pos _)

/-- The family of the `n`-th majorant term when some exponent between `b` and `γ` is free. -/
lemma exists_slowFamily (hA : 0 ≤ A) (hf : HasSlowGrowth b C f) (hb : 0 ≤ b) (hbγ : b < γ) (n : ℕ) :
    ∃ (b' c : ℝ) (m : ℝ → ℝ), 0 ≤ b' ∧ 0 < c ∧ b' + c ≤ γ ∧
      SlowFamily b' m (majorantTerm κ γ A t f n) := by
  have hd : 0 < (γ - b) / 2 := by linarith
  obtain ⟨b', m, h0, h1, h2, -⟩ := exists_majorantTerm_family (κ := κ) (γ := γ) (t := t) (S := 0) hA hd
    hf hb hd (by linarith) n
  exact ⟨b', (γ - b) / 2, m, h0, hd, by linarith, h2⟩

/-- The majorant dominates the terms at all times `r` such that the density has the Gaussian bound on `[r, t]`. -/
lemma abs_mildTerm_le_of_bound (hκ : 0 < κ) (hA : 0 ≤ A) (hf : HasSlowGrowth b C f) (hb : 0 ≤ b)
    (hbγ : b < γ) {r₀ : ℝ} (hG0 : ∀ s ∈ Icc r₀ t, ∀ x v, 0 ≤ G s x v)
    (hG : ∀ s ∈ Icc r₀ t, ∀ x v, G s x v ≤ A * Real.exp (-(γ * normSq3 v))) (n : ℕ) :
    ∀ r, r₀ ≤ r → ∀ x v, |mildTerm κ G t f n r x v| ≤ majorantTerm κ γ A t f n r x v := by
  induction n with
  | zero => exact fun r _ x v => le_rfl
  | succ n ih =>
      intro r hr x v
      obtain ⟨b', c, m, hb', hc, hbc, hfam⟩ := exists_slowFamily (κ := κ) (t := t) hA hf hb hbγ n
      have hk := (majorantCollision_family hA hb' hc hbc one_pos hfam).cont
      have hint : IntegrableOn (fun s => majorantCollision γ A (majorantTerm κ γ A t f n s)
          (x + ((s - r) / κ) • v) v) (Icc r t) :=
        (continuous_along (κ := κ) hk r x v).integrableOn_Icc
      have hκ2 : 0 ≤ (κ ^ 2)⁻¹ := by positivity
      simp only [mildTerm, majorantTerm]
      rw [abs_mul, abs_of_nonneg hκ2]
      refine mul_le_mul_of_nonneg_left ?_ hκ2
      rw [← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le hint ((ae_restrict_iff' measurableSet_Icc).mpr
        (ae_of_all _ fun s hs => ?_))
      have hs' : s ∈ Icc r₀ t := ⟨hr.trans hs.1, hs.2⟩
      rw [Real.norm_eq_abs]
      exact abs_adjointCollision_le_majorant hA hb' hc hbc (hfam.growth s) _ v (hG0 s hs' _)
        (hG s hs' _) fun u => (ih s hs'.1 _ u).trans (le_abs_self _)

/-- Joint continuity of the terms for a density that is defined and has the Gaussian bound at all real times. -/
lemma continuous_mildTerm (hκ : 0 < κ) (hA : 0 ≤ A) (hf : HasSlowGrowth b C f) (hb : 0 ≤ b)
    (hbγ : b < γ) (hGc : Continuous fun q : ℝ × Vec3 × Vec3 => G q.1 q.2.1 q.2.2)
    (hG0 : ∀ s x v, 0 ≤ G s x v) (hG : ∀ s x v, G s x v ≤ A * Real.exp (-(γ * normSq3 v))) (n : ℕ) :
    Continuous fun q : ℝ × Vec3 × Vec3 => mildTerm κ G t f n q.1 q.2.1 q.2.2 := by
  induction n with
  | zero =>
      exact hf.continuous.comp (f := fun q : ℝ × Vec3 × Vec3 =>
        (q.2.1 + ((t - q.1) / κ) • q.2.2, q.2.2)) (by fun_prop)
  | succ n ih =>
      obtain ⟨b', c, m, hb', hc, hbc, hfam⟩ := exists_slowFamily (κ := κ) (t := t) hA hf hb hbγ n
      have hbd : ∀ s x v, |mildTerm κ G t f n s x v| ≤ m s * Real.exp (b' * normSq3 v) := fun s x v =>
        (abs_mildTerm_le_of_bound hκ hA hf hb hbγ (r₀ := s) (fun s' _ => hG0 s') (fun s' _ => hG s') n s
          le_rfl x v).trans ((le_abs_self _).trans ((hfam.growth s).bound x v))
      exact continuous_const.mul (continuous_flightIcc (continuous_adjointCollision_gauss hA hb' hc hbc
        hfam.contm hGc ih hG0 hG hbd))

lemma continuous_clampTime (T : ℝ) : Continuous (clampTime T) := by
  unfold clampTime
  fun_prop

/-- The terms at times in `[0, t]` depend only on the density at these times. -/
lemma mildTerm_congr {G' : ℝ → Vec3 → Vec3 → ℝ} (hGG : ∀ s ∈ Icc (0 : ℝ) t, G s = G' s) (n : ℕ) :
    ∀ r ∈ Icc (0 : ℝ) t, mildTerm κ G t f n r = mildTerm κ G' t f n r := by
  induction n with
  | zero => exact fun r _ => rfl
  | succ n ih =>
      intro r hr
      funext x v
      simp only [mildTerm]
      congr 1
      refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
      have hs' : s ∈ Icc (0 : ℝ) t := ⟨hr.1.trans hs.1, hs.2⟩
      simp only [hGG s hs', ih s hs']

end Density

end HardSphereFluctuations.Proofs.Volume.MajorantAux
