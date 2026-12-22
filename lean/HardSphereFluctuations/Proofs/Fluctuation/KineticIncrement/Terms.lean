-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Fluctuation.KineticIncrement.Collision
import Mathlib.Tactic

@[expose] public section

/-!
# The terms of the free-flight series as functions of the terminal time

For a collision invariant `H` the `n`-th term with terminal value `H` at time `t` is
`δ_{n0} H + κ⁻¹ ∫_r^t (n-th term with terminal value v · ∇ₓ H at time τ) dτ`. The sum over `n` gives the same identity for
the mild evolution.
-/

namespace HardSphereFluctuations.Proofs.Fluctuation.KineticIncrementAux

open scoped BigOperators
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Assembly
open HardSphereFluctuations.Lemma62.MildEvolution HardSphereFluctuations.Lemma62.MildEvolution.MildEstimatesAux

/-! ### Joint continuity in the terminal time -/

section Joint

variable {κ A b C : ℝ} {F : ℝ → Vec3 → Vec3 → ℝ} {f : Vec3 → Vec3 → ℝ}

/-- Growth constants of the `n`-th term that are continuous in both times. -/
lemma mildU_growth (hF : BackgroundFlow A F) (hf : HasGaussianGrowth b C f) (hb : 0 ≤ b) (hb8 : b < 1 / 8) (n : ℕ) :
    ∃ (b' : ℝ) (M : ℝ × ℝ → ℝ), 0 ≤ b' ∧ b' ≤ 1 / 8 ∧ Continuous M ∧
      ∀ p : ℝ × ℝ, HasGaussianGrowth b' (M p) (mildU κ F p.1 f n p.2) := by
  obtain ⟨C₀, -, hstep⟩ := exists_collision_growth
  set Δ : ℝ := (1 / 8 - b) / (2 * (n + 1)) with hΔ
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hΔ0 : 0 < Δ := div_pos (by linarith) (by positivity)
  have h1 : (n : ℝ) * Δ ≤ (1 / 8 - b) / 2 := by
    have h2 : ((n : ℝ) + 1) * Δ = (1 / 8 - b) / 2 := by
      rw [hΔ]
      field_simp
    linarith
  refine ⟨b + n * Δ, fun p => C * (stepConst κ C₀ A Δ ^ n * |p.2 - p.1| ^ n / n.factorial), by positivity,
    by linarith, by fun_prop, fun p => ?_⟩
  exact (mildU_family (κ := κ) (t := p.1) hstep hF hf hb hΔ0 (N := n) (by linarith) n le_rfl).growth p.2

lemma colHyp_mildU {b' : ℝ} {M : ℝ × ℝ → ℝ} {n : ℕ} (hF : BackgroundFlow A F) (hb : 0 ≤ b') (hb8 : b' ≤ 1 / 8)
    (h : ∀ p : ℝ × ℝ, HasGaussianGrowth b' (M p) (mildU κ F p.1 f n p.2)) (p : ℝ × ℝ) :
    ColHyp A b' (M p) (F p.2) (mildU κ F p.1 f n p.2) :=
  colHyp_base (hF.at_time p.2) hb hb8 (h p)

/-- The collision integral of a term is jointly continuous, if the term is. -/
lemma continuous_collision_mildU (hF : BackgroundFlow A F) (hf : HasGaussianGrowth b C f) (hb : 0 ≤ b) (hb8 : b < 1 / 8)
    {n : ℕ} (hn : Continuous fun q : (ℝ × ℝ) × Vec3 × Vec3 => mildU κ F q.1.1 f n q.1.2 q.2.1 q.2.2) :
    Continuous fun q : (ℝ × ℝ) × Vec3 × Vec3 =>
      adjointCollision (F q.1.2) (mildU κ F q.1.1 f n q.1.2) q.2.1 q.2.2 := by
  obtain ⟨b', M, h0, h8, hM, hg⟩ := mildU_growth (κ := κ) hF hf hb hb8 n
  exact continuous_adjointCollision_param (F := fun p : ℝ × ℝ => F p.2)
    (h := fun p : ℝ × ℝ => mildU κ F p.1 f n p.2) hM
    (hF.cont.comp (f := fun q : (ℝ × ℝ) × Vec3 × Vec3 => (q.1.2, q.2)) (by fun_prop)) hn
    (colHyp_mildU hF h0 h8 hg)

/-- The terms are jointly continuous in the terminal time, the time, the position and the velocity. -/
lemma continuous_mildU (hF : BackgroundFlow A F) (hf : HasGaussianGrowth b C f) (hb : 0 ≤ b) (hb8 : b < 1 / 8) (n : ℕ) :
    Continuous fun q : (ℝ × ℝ) × Vec3 × Vec3 => mildU κ F q.1.1 f n q.1.2 q.2.1 q.2.2 := by
  induction n with
  | zero =>
      exact hf.continuous.comp (f := fun q : (ℝ × ℝ) × Vec3 × Vec3 =>
        (q.2.1 + ((q.1.1 - q.1.2) / κ) • q.2.2, q.2.2)) (by fun_prop)
  | succ n ih =>
      have h1 : Continuous (Function.uncurry fun (q : (ℝ × ℝ) × Vec3 × Vec3) (s : ℝ) =>
          adjointCollision (F s) (mildU κ F q.1.1 f n s) (q.2.1 + ((s - q.1.2) / κ) • q.2.2) q.2.2) :=
        (continuous_collision_mildU hF hf hb hb8 ih).comp (f := fun z : ((ℝ × ℝ) × Vec3 × Vec3) × ℝ =>
          ((z.1.1.1, z.2), z.1.2.1 + ((z.2 - z.1.1.2) / κ) • z.1.2.2, z.1.2.2)) (by fun_prop)
      have h2 := (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ := (volume : Measure ℝ))
        (a₀ := 0) h1 (s := fun q : (ℝ × ℝ) × Vec3 × Vec3 => q.1.1) (by fun_prop)).sub
          (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ := (volume : Measure ℝ))
            (a₀ := 0) h1 (s := fun q : (ℝ × ℝ) × Vec3 × Vec3 => q.1.2) (by fun_prop))
      refine (h2.const_mul ((κ ^ 2)⁻¹)).congr fun q => ?_
      have hq : Continuous fun s : ℝ =>
          adjointCollision (F s) (mildU κ F q.1.1 f n s) (q.2.1 + ((s - q.1.2) / κ) • q.2.2) q.2.2 :=
        h1.comp (f := fun s : ℝ => (q, s)) (by fun_prop)
      simp only [mildU, flightInt, Pi.sub_apply]
      rw [intervalIntegral.integral_interval_sub_left (hq.intervalIntegrable _ _) (hq.intervalIntegrable _ _)]

end Joint

/-! ### The derivative along free flights -/

lemma freeTransport_eq_fderiv (h : Vec3 → Vec3 → ℝ) (x v : Vec3) :
    freeTransport h x v = fderiv ℝ (fun y : Vec3 => h y v) x v := by
  have h1 : v = ∑ j : Fin 3, v j • (Pi.single j (1 : ℝ) : Vec3) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  refine Eq.trans ?_ (congrArg (fderiv ℝ (fun y : Vec3 => h y v) x) h1).symm
  simp only [freeTransport, gradX, map_sum, map_smul, smul_eq_mul]

/-- The fundamental theorem of calculus along a free flight. -/
lemma flight_increment {κ : ℝ} {h : Vec3 → Vec3 → ℝ} {b C : ℝ} (hh : HasGaussianGrowth b C h) (r t : ℝ) (x v : Vec3) :
    h (x + ((t - r) / κ) • v) v = h x v + κ⁻¹ * ∫ τ in r..t, freeTransport h (x + ((τ - r) / κ) • v) v := by
  have hd : ∀ τ : ℝ, HasDerivAt (fun τ : ℝ => h (x + ((τ - r) / κ) • v) v)
      (κ⁻¹ * freeTransport h (x + ((τ - r) / κ) • v) v) τ := fun τ => by
    have h1 : HasDerivAt (fun τ : ℝ => x + ((τ - r) / κ) • v) (κ⁻¹ • v) τ := by
      have h2 : HasDerivAt (fun τ : ℝ => (τ - r) / κ) κ⁻¹ τ := by
        simpa using ((hasDerivAt_id τ).sub_const r).div_const κ
      exact (h2.smul_const v).const_add x
    have h3 := (((hh.contDiff v).differentiable one_ne_zero) (x + ((τ - r) / κ) • v)).hasFDerivAt.comp_hasDerivAt τ h1
    rw [map_smul, smul_eq_mul] at h3
    rw [freeTransport_eq_fderiv]
    exact h3
  have hc : Continuous fun τ : ℝ => κ⁻¹ * freeTransport h (x + ((τ - r) / κ) • v) v := by
    unfold freeTransport
    refine continuous_const.mul (continuous_finsetSum _ fun j _ => continuous_const.mul ?_)
    exact (hh.continuous_grad j).comp (f := fun τ : ℝ => (x + ((τ - r) / κ) • v, v)) (by fun_prop)
  have h4 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => hd τ) (hc.intervalIntegrable r t)
  rw [intervalIntegral.integral_const_mul] at h4
  rw [h4]
  simp

/-! ### The identity for each term -/

section Identity

variable {κ A b b₁ C C₁ : ℝ} {F : ℝ → Vec3 → Vec3 → ℝ} {f : Vec3 → Vec3 → ℝ}

/-- The part of the `n`-th term that does not depend on the terminal time. -/
def startTerm (f : Vec3 → Vec3 → ℝ) : ℕ → Vec3 → Vec3 → ℝ
  | 0 => f
  | _ + 1 => fun _ _ => 0

lemma isInvariant_startTerm (hf : IsInvariant f) : ∀ n, IsInvariant (startTerm f n)
  | 0 => hf
  | _ + 1 => isInvariant_zero

/-- The collision integral of the identity for the term `n`. -/
lemma collision_step (hF : BackgroundFlow A F) (hg : HasGaussianGrowth b₁ C₁ (freeTransport f)) (hb₁ : 0 ≤ b₁)
    (hb₁8 : b₁ < 1 / 8) (hinv : IsInvariant f) {n : ℕ} {s t : ℝ}
    (ih : ∀ x v, mildU κ F t f n s x v =
      startTerm f n x v + κ⁻¹ * ∫ τ in s..t, mildU κ F τ (freeTransport f) n s x v) (y v : Vec3) :
    adjointCollision (F s) (mildU κ F t f n s) y v =
      κ⁻¹ * ∫ τ in s..t, adjointCollision (F s) (mildU κ F τ (freeTransport f) n s) y v := by
  obtain ⟨b', M, h0, h8, hM, hgr⟩ := mildU_growth (κ := κ) hF hg hb₁ hb₁8 n
  have h1 : mildU κ F t f n s = fun y u =>
      startTerm f n y u + κ⁻¹ * ∫ τ in s..t, mildU κ F τ (freeTransport f) n s y u :=
    funext fun y => funext fun u => ih y u
  have h2 : Continuous fun q : ℝ × Vec3 × Vec3 => mildU κ F q.1 (freeTransport f) n s q.2.1 q.2.2 :=
    (continuous_mildU hF hg hb₁ hb₁8 n).comp (f := fun q : ℝ × Vec3 × Vec3 => ((q.1, s), q.2)) (by fun_prop)
  rw [h1, adjointCollision_invariant_add (isInvariant_startTerm hinv n),
    adjointCollision_intervalIntegral (M := fun τ => M (τ, s)) (hF.at_time s).cont h2 (by fun_prop)
      fun τ => colHyp_mildU hF h0 h8 hgr (τ, s)]

/-- The `n`-th term as a function of the terminal time. -/
lemma mildU_terminal (hF : BackgroundFlow A F) (hf : HasGaussianGrowth b C f)
    (hg : HasGaussianGrowth b₁ C₁ (freeTransport f)) (hb₁ : 0 ≤ b₁) (hb₁8 : b₁ < 1 / 8) (hinv : IsInvariant f) (n : ℕ) :
    ∀ r t : ℝ, r ≤ t → ∀ x v : Vec3, mildU κ F t f n r x v =
      startTerm f n x v + κ⁻¹ * ∫ τ in r..t, mildU κ F τ (freeTransport f) n r x v := by
  induction n with
  | zero => exact fun r t _ x v => flight_increment hf r t x v
  | succ n ih =>
      intro r t hrt x v
      have hG : Continuous fun z : ℝ × ℝ =>
          adjointCollision (F z.1) (mildU κ F z.2 (freeTransport f) n z.1) (x + ((z.1 - r) / κ) • v) v :=
        (continuous_collision_mildU hF hg hb₁ hb₁8 (continuous_mildU hF hg hb₁ hb₁8 n)).comp
          (f := fun z : ℝ × ℝ => ((z.2, z.1), x + ((z.1 - r) / κ) • v, v)) (by fun_prop)
      have h1 : ∫ s in r..t, adjointCollision (F s) (mildU κ F t f n s) (x + ((s - r) / κ) • v) v =
          ∫ s in r..t, κ⁻¹ * ∫ τ in s..t,
            adjointCollision (F s) (mildU κ F τ (freeTransport f) n s) (x + ((s - r) / κ) • v) v := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le hrt] at hs
        exact collision_step hF hg hb₁ hb₁8 hinv (ih s t hs.2) _ v
      simp only [mildU, flightInt, startTerm]
      rw [h1, intervalIntegral.integral_const_mul, integral_triangle_swap hG hrt, intervalIntegral.integral_const_mul]
      ring

end Identity

/-! ### The sum over all terms -/

section Sum

variable {κ T b b₁ A A₁ : ℝ} {a a₁ : ℕ → ℝ} {F F' : ℝ → Vec3 → Vec3 → ℝ} {f : Vec3 → Vec3 → ℝ}

/-- The mild evolution is measurable and bounded in the terminal time. -/
lemma evolution_intervalIntegrable {k : Vec3 → Vec3 → ℝ} (D : SeriesData κ T b A a F F' k) {C b₂ : ℝ}
    (hk : HasGaussianGrowth b₂ C k) (hb₂ : 0 ≤ b₂) (hb₂8 : b₂ < 1 / 8) {r t : ℝ} (hr : 0 ≤ r) (ht : t ≤ T)
    (x v : Vec3) :
    HasSum (fun n => ∫ τ in Ioc r t, mildU κ F' τ k n r x v) (∫ τ in Ioc r t, mildEvolution κ F τ k r x v) ∧
      IntegrableOn (fun τ => mildEvolution κ F τ k r x v) (Ioc r t) := by
  have hc : ∀ n, Continuous fun τ => mildU κ F' τ k n r x v := fun n =>
    (continuous_mildU D.flow hk hb₂ hb₂8 n).comp (f := fun τ : ℝ => ((τ, r), x, v)) (by fun_prop)
  have hmem : ∀ τ ∈ Ioc r t, τ ∈ Icc (0 : ℝ) T ∧ r ∈ Icc (0 : ℝ) τ := fun τ hτ =>
    ⟨⟨hr.trans hτ.1.le, hτ.2.trans ht⟩, hr, hτ.1.le⟩
  have hbd : ∀ n, ∀ τ ∈ Ioc r t, |mildU κ F' τ k n r x v| ≤ a n * Real.exp (b * normSq3 v) := fun n τ hτ => by
    rw [← agree_term D (hmem τ hτ).1 n (hmem τ hτ).2]
    exact (term_growth D (hmem τ hτ).1 n (hmem τ hτ).2).bound x v
  have hs : ∀ τ ∈ Ioc r t, HasSum (fun n => mildU κ F' τ k n r x v) (mildEvolution κ F τ k r x v) := fun τ hτ => by
    have h1 := (summable_of_bound D.summable fun n => hbd n τ hτ).hasSum
    have h2 : mildEvolution κ F τ k r x v = ∑' n, mildU κ F' τ k n r x v :=
      tsum_congr fun n => by rw [agree_term D (hmem τ hτ).1 n (hmem τ hτ).2]
    rwa [h2]
  refine ⟨hasSum_integral_of_bound (g := fun _ => Real.exp (b * normSq3 v)) D.summable (integrable_const _)
    (fun n => (hc n).aestronglyMeasurable) (fun n => ?_) ?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ using hbd n τ hτ
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ using hs τ hτ
  · refine Integrable.mono' (g := fun _ => 2 * (∑' n, a n) * Real.exp (b * normSq3 v)) (integrable_const _) ?_ ?_
    · refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun N τ => ∑ n ∈ Finset.range N, mildU κ F' τ k n r x v)
        (fun N => (continuous_finsetSum _ fun n _ => hc n).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
      exact (hs τ hτ).tendsto_sum_nat
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
      exact (evolution_growth D (hmem τ hτ).1 (hmem τ hτ).2).bound x v

/-- The terms do not depend on the continuation of the background. -/
lemma integral_mildU_congr {F'' : ℝ → Vec3 → Vec3 → ℝ} {k : Vec3 → Vec3 → ℝ} (h1 : ∀ s ∈ Icc (0 : ℝ) T, F s = F' s)
    (h2 : ∀ s ∈ Icc (0 : ℝ) T, F s = F'' s) (n : ℕ) {r t : ℝ} (hr : 0 ≤ r) (ht : t ≤ T) (x v : Vec3) :
    ∫ τ in Ioc r t, mildU κ F' τ k n r x v = ∫ τ in Ioc r t, mildU κ F'' τ k n r x v := by
  refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ => ?_
  have hrτ : r ∈ Icc (0 : ℝ) τ := ⟨hr, hτ.1.le⟩
  have hs : ∀ s ∈ Icc (0 : ℝ) τ, s ∈ Icc (0 : ℝ) T := fun s hs => ⟨hs.1, hs.2.trans (hτ.2.trans ht)⟩
  rw [← mildTerm_eq_mildU (fun s h => h1 s (hs s h)) n r hrτ, ← mildTerm_eq_mildU (fun s h => h2 s (hs s h)) n r hrτ]

/-- The mild evolution of an invariant as a function of the terminal time. -/
lemma evolution_terminal_integral {F'' : ℝ → Vec3 → Vec3 → ℝ} (D : SeriesData κ T b A a F F' f) {b₂ b₃ C C₁ : ℝ}
    (hf : HasGaussianGrowth b₂ C f) (D₁ : SeriesData κ T b₁ A₁ a₁ F F'' (freeTransport f))
    (hg : HasGaussianGrowth b₃ C₁ (freeTransport f)) (hb₃ : 0 ≤ b₃)
    (hb₃8 : b₃ < 1 / 8) (hinv : IsInvariant f) {r t : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t) (ht : t ≤ T) (x v : Vec3) :
    mildEvolution κ F t f r x v = f x v + κ⁻¹ * ∫ τ in r..t, mildEvolution κ F τ (freeTransport f) r x v := by
  have htm : t ∈ Icc (0 : ℝ) T := ⟨hr.trans hrt, ht⟩
  have h1 := ((evolution_intervalIntegrable D₁ hg hb₃ hb₃8 hr ht x v).1).mul_left κ⁻¹
  have h2 : HasSum (fun n => startTerm f n x v) (f x v) := by
    refine hasSum_single (f := fun n => startTerm f n x v) 0 fun n hn => ?_
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rfl
  rw [intervalIntegral.integral_of_le hrt, ← (h2.add h1).tsum_eq]
  refine tsum_congr fun n => ?_
  rw [agree_term D htm n ⟨hr, hrt⟩, mildU_terminal D.flow hf hg hb₃ hb₃8 hinv n r t hrt x v,
    intervalIntegral.integral_of_le hrt, integral_mildU_congr D.agree D₁.agree n hr ht x v]

end Sum

/-! ### The background of Theorem 4.1 -/

section Background

variable {κ T G C_F : ℝ} {F g : ℝ → Vec3 → Vec3 → ℝ} {f : Vec3 → Vec3 → ℝ}

lemma exists_growth_nonneg {k : Vec3 → Vec3 → ℝ} (hk : IsKineticTest k) :
    ∃ b C : ℝ, 0 ≤ b ∧ b < 1 / 8 ∧ HasGaussianGrowth b C k := by
  obtain ⟨b, C, hb, h⟩ := hk
  exact ⟨max b 0, C, le_max_right _ _, max_lt hb (by norm_num), growth_mono h (le_max_left _ _) le_rfl⟩

/-- `U(r, t) H = H + κ⁻¹ ∫_r^t U(r, τ) (v · ∇ₓ H) dτ` for an invariant `H`. -/
theorem mildEvolution_invariant (hκ : 0 < κ) (hF : IsTheorem41Background T G C_F κ F g) (hf : IsKineticTest f)
    (hg : IsKineticTest (freeTransport f)) (hinv : IsInvariant f) {r t : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t) (ht : t ≤ T)
    (x v : Vec3) :
    IntervalIntegrable (fun τ => mildEvolution κ F τ (freeTransport f) r x v) volume r t ∧
      mildEvolution κ F t f r x v = f x v + κ⁻¹ * ∫ τ in r..t, mildEvolution κ F τ (freeTransport f) r x v := by
  have hT : 0 ≤ T := hr.trans (hrt.trans ht)
  obtain ⟨b, A, a, F', D⟩ := exists_seriesData hT hκ hF hf
  obtain ⟨b₁, A₁, a₁, F'', D₁⟩ := exists_seriesData hT hκ hF hg
  obtain ⟨b₂, C, -, -, hf'⟩ := exists_growth_nonneg hf
  obtain ⟨b₃, C₁, h0, h8, hg'⟩ := exists_growth_nonneg hg
  refine ⟨?_, evolution_terminal_integral D hf' D₁ hg' h0 h8 hinv hr hrt ht x v⟩
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hrt]
  exact (evolution_intervalIntegrable D₁ hg' h0 h8 hr ht x v).2

/-- The mild evolution as a function of both times has a measurable version, and so has the background. -/
theorem exists_measurable_evolution (hT : 0 ≤ T) (hκ : 0 < κ) (hF : IsTheorem41Background T G C_F κ F g)
    {k : Vec3 → Vec3 → ℝ} (hk : IsKineticTest k) :
    ∃ (F' : ℝ → Vec3 → Vec3 → ℝ) (V : ℝ × ℝ → Vec3 → Vec3 → ℝ),
      (Measurable fun q : ℝ × Vec3 × Vec3 => F' q.1 q.2.1 q.2.2) ∧
      (Measurable fun q : (ℝ × ℝ) × Vec3 × Vec3 => V q.1 q.2.1 q.2.2) ∧ (∀ s ∈ Icc (0 : ℝ) T, F s = F' s) ∧
      ∀ τ ∈ Icc (0 : ℝ) T, ∀ r ∈ Icc (0 : ℝ) τ, mildEvolution κ F τ k r = V (τ, r) := by
  obtain ⟨b, A, a, F', D⟩ := exists_seriesData hT hκ hF hk
  obtain ⟨b₁, C, h0, h8, hk'⟩ := exists_growth_nonneg hk
  refine ⟨F', fun p x v => ∑' n, mildU κ F' p.1 k n p.2 x v, D.flow.cont.measurable, ?_, D.agree, fun τ hτ r hr => ?_⟩
  · exact Measurable.tsum fun n => (continuous_mildU D.flow hk' h0 h8 n).measurable
  · funext x v
    exact tsum_congr fun n => by rw [agree_term D hτ n hr]

end Background

end HardSphereFluctuations.Proofs.Fluctuation.KineticIncrementAux
