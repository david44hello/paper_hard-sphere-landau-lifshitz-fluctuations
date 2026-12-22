-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Volume.Majorant
public import HardSphereFluctuations.Proofs.Volume.Tests
public import HardSphereFluctuations.Proofs.Volume.Increments.Collision
public import HardSphereFluctuations.Proofs.Fluctuation.KineticIncrement.Terms
import Mathlib.Tactic

@[expose] public section

/-!
# The mild series of an invariant test as a function of the terminal time

For an invariant test `h` the `n`-th term with terminal value `h` at time `t` is `δ_{n0} h + κ⁻¹ ∫_r^t (n-th term with
terminal value v · ∇ₓ h at time τ) dτ`. The sum over `n` gives the same identity for the mild evolution. The density
is extended constantly in time outside `[0, T]`, so that no boundary cases occur.
-/

namespace HardSphereFluctuations.Proofs.Volume.IncrementsAux

open scoped BigOperators
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.MildEvolution.MildEstimatesAux
open HardSphereFluctuations.Proofs.Fluctuation.KineticIncrementAux

/-! ### Densities at all real times -/

/-- A continuous density at all real times with the Gaussian bound. -/
structure DensityFlow (γ A : ℝ) (F : ℝ → Vec3 → Vec3 → ℝ) : Prop where
  cont : Continuous fun q : ℝ × Vec3 × Vec3 => F q.1 q.2.1 q.2.2
  bound : ∀ s x v, |F s x v| ≤ A * Real.exp (-(γ * normSq3 v))

/-- The density, continued constantly in time outside `[0, T]`. -/
noncomputable def clampDensity (T : ℝ) (G : ℝ → Vec3 → Vec3 → ℝ) (s : ℝ) : Vec3 → Vec3 → ℝ := G (clampTime T s)

lemma clampDensity_of_mem {T s : ℝ} (G : ℝ → Vec3 → Vec3 → ℝ) (hs : s ∈ Icc 0 T) : G s = clampDensity T G s := by
  unfold clampDensity
  rw [clampTime_of_mem hs]

lemma densityFlow_clamp {T γ A : ℝ} {G : ℝ → Vec3 → Vec3 → ℝ} (hT : 0 ≤ T) (hG : IsGaussianDensity T γ A G) :
    DensityFlow γ A (clampDensity T G) := by
  have hc : Continuous (clampTime T) := by
    unfold clampTime
    fun_prop
  refine ⟨?_, fun s x v => ?_⟩
  · exact hG.continuousOn.comp_continuous (f := fun q : ℝ × Vec3 × Vec3 => (clampTime T q.1, q.2)) (by fun_prop)
      fun q => ⟨clampTime_mem hT q.1, mem_univ _⟩
  · have hs := clampTime_mem hT s
    unfold clampDensity
    rw [abs_of_nonneg (hG.nonneg _ hs x v)]
    exact hG.bound _ hs x v

/-! ### Growth and joint continuity of the terms -/

section Joint

variable {κ γ A b C : ℝ} {F : ℝ → Vec3 → Vec3 → ℝ} {f : Vec3 → Vec3 → ℝ}

/-- `(t, r) ↦ ∫_r^t k(t, s) ds` is continuous. -/
lemma continuous_integral_between {k : ℝ × ℝ → ℝ} (hk : Continuous k) :
    Continuous fun p : ℝ × ℝ => ∫ s in p.2..p.1, k (p.1, s) := by
  have h1 : Continuous (Function.uncurry fun (p : ℝ × ℝ) (s : ℝ) => k (p.1, s)) :=
    hk.comp (f := fun z : (ℝ × ℝ) × ℝ => (z.1.1, z.2)) (by fun_prop)
  have h2 := (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ := (volume : Measure ℝ))
    (a₀ := 0) h1 (s := fun p : ℝ × ℝ => p.1) (by fun_prop)).sub
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ := (volume : Measure ℝ))
        (a₀ := 0) h1 (s := fun p : ℝ × ℝ => p.2) (by fun_prop))
  refine h2.congr fun p => ?_
  have hp : Continuous fun s : ℝ => k (p.1, s) := hk.comp (f := fun s : ℝ => (p.1, s)) (by fun_prop)
  exact intervalIntegral.integral_interval_sub_left (hp.intervalIntegrable _ _) (hp.intervalIntegrable _ _)

lemma densityHyp_mildU {b' : ℝ} {M : ℝ × ℝ → ℝ} {n : ℕ} (hF : DensityFlow γ A F) (hb : 0 ≤ b') (hbγ : b' < γ)
    (hc : Continuous fun q : (ℝ × ℝ) × Vec3 × Vec3 => mildU κ F q.1.1 f n q.1.2 q.2.1 q.2.2)
    (h : ∀ (p : ℝ × ℝ) (x v : Vec3), |mildU κ F p.1 f n p.2 x v| ≤ M p * Real.exp (b' * normSq3 v)) (p : ℝ × ℝ) :
    DensityHyp γ A b' (M p) (F p.2) (mildU κ F p.1 f n p.2) :=
  ⟨hb, hbγ, hF.cont.comp (f := fun q : Vec3 × Vec3 => (p.2, q)) (by fun_prop),
    hc.comp (f := fun q : Vec3 × Vec3 => (p, q)) (by fun_prop), hF.bound p.2, h p⟩

/-- The collision integral of a term is jointly continuous, if the term is. -/
lemma continuous_collision_term {b' : ℝ} {M : ℝ × ℝ → ℝ} {n : ℕ} (hF : DensityFlow γ A F) (hb : 0 ≤ b') (hbγ : b' < γ)
    (hc : Continuous fun q : (ℝ × ℝ) × Vec3 × Vec3 => mildU κ F q.1.1 f n q.1.2 q.2.1 q.2.2) (hM : Continuous M)
    (h : ∀ (p : ℝ × ℝ) (x v : Vec3), |mildU κ F p.1 f n p.2 x v| ≤ M p * Real.exp (b' * normSq3 v)) :
    Continuous fun q : (ℝ × ℝ) × Vec3 × Vec3 =>
      adjointCollision (F q.1.2) (mildU κ F q.1.1 f n q.1.2) q.2.1 q.2.2 :=
  continuous_collision_param (F := fun p : ℝ × ℝ => F p.2) (h := fun p : ℝ × ℝ => mildU κ F p.1 f n p.2) hM
    (hF.cont.comp (f := fun q : (ℝ × ℝ) × Vec3 × Vec3 => (q.1.2, q.2)) (by fun_prop)) hc
    (densityHyp_mildU hF hb hbγ hc h)

/-- The next term is jointly continuous, if the collision integral is. -/
lemma continuous_mildU_succ {n : ℕ} (hc : Continuous fun q : (ℝ × ℝ) × Vec3 × Vec3 =>
      adjointCollision (F q.1.2) (mildU κ F q.1.1 f n q.1.2) q.2.1 q.2.2) :
    Continuous fun q : (ℝ × ℝ) × Vec3 × Vec3 => mildU κ F q.1.1 f (n + 1) q.1.2 q.2.1 q.2.2 := by
  have h1 : Continuous (Function.uncurry fun (q : (ℝ × ℝ) × Vec3 × Vec3) (s : ℝ) =>
      adjointCollision (F s) (mildU κ F q.1.1 f n s) (q.2.1 + ((s - q.1.2) / κ) • q.2.2) q.2.2) :=
    hc.comp (f := fun z : ((ℝ × ℝ) × Vec3 × Vec3) × ℝ =>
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

/-- The growth of the next term. -/
lemma abs_mildU_succ_le {b' Δ : ℝ} {M : ℝ × ℝ → ℝ} {n : ℕ} (hΔ : 0 < Δ) (hM : Continuous M)
    (H : ∀ p : ℝ × ℝ, DensityHyp γ A b' (M p) (F p.2) (mildU κ F p.1 f n p.2)) (p : ℝ × ℝ) (x v : Vec3) :
    |mildU κ F p.1 f (n + 1) p.2 x v| ≤
      (κ ^ 2)⁻¹ * |∫ s in p.2..p.1, collisionConst γ A b' Δ * M (p.1, s)| * Real.exp ((b' + Δ) * normSq3 v) := by
  have hc : Continuous fun s : ℝ => collisionConst γ A b' Δ * M (p.1, s) * Real.exp ((b' + Δ) * normSq3 v) :=
    (continuous_const.mul (hM.comp (f := fun s : ℝ => (p.1, s)) (by fun_prop))).mul continuous_const
  have h1 := intervalIntegral.norm_integral_le_abs_of_norm_le (μ := (volume : Measure ℝ)) (a := p.2) (b := p.1)
    (f := fun s => adjointCollision (F s) (mildU κ F p.1 f n s) (x + ((s - p.2) / κ) • v) v)
    (g := fun s => collisionConst γ A b' Δ * M (p.1, s) * Real.exp ((b' + Δ) * normSq3 v))
    (ae_of_all _ fun s => (H (p.1, s)).abs_adjointCollision_le_exp hΔ _ v) (hc.intervalIntegrable _ _)
  rw [intervalIntegral.integral_mul_const, abs_mul, abs_of_pos (Real.exp_pos _)] at h1
  simp only [mildU, flightInt]
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (κ ^ 2)⁻¹), mul_assoc]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

/-- The terms are jointly continuous in both times, the position and the velocity. They grow at most like
`e^{b' |v|²}` for every `b' > b`, with a constant that is continuous in both times. -/
lemma mildU_regular (hF : DensityFlow γ A F) (hf : HasSlowGrowth b C f) (hb : 0 ≤ b) (n : ℕ) :
    ∀ b' : ℝ, b < b' → b' < γ →
      (Continuous fun q : (ℝ × ℝ) × Vec3 × Vec3 => mildU κ F q.1.1 f n q.1.2 q.2.1 q.2.2) ∧
      ∃ M : ℝ × ℝ → ℝ, Continuous M ∧
        ∀ (p : ℝ × ℝ) (x v : Vec3), |mildU κ F p.1 f n p.2 x v| ≤ M p * Real.exp (b' * normSq3 v) := by
  induction n with
  | zero =>
      refine fun b' hb' _ => ⟨?_, fun _ => C, continuous_const, fun p x v => ?_⟩
      · exact hf.continuous.comp (f := fun q : (ℝ × ℝ) × Vec3 × Vec3 =>
          (q.2.1 + ((q.1.1 - q.1.2) / κ) • q.2.2, q.2.2)) (by fun_prop)
      · refine (hf.bound _ v).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hf.nonneg)
        exact mul_le_mul_of_nonneg_right hb'.le (nsq_nonneg v)
  | succ n ih =>
      intro b' hb' hbγ
      obtain ⟨c, hc, hc'⟩ := exists_between hb'
      obtain ⟨h1, M, hM, h2⟩ := ih c hc (hc'.trans hbγ)
      have hc0 : 0 ≤ c := hb.trans hc.le
      refine ⟨continuous_mildU_succ (continuous_collision_term hF hc0 (hc'.trans hbγ) h1 hM h2),
        fun p => (κ ^ 2)⁻¹ * |∫ s in p.2..p.1, collisionConst γ A c (b' - c) * M (p.1, s)|, ?_, fun p x v =>
        (abs_mildU_succ_le (sub_pos.mpr hc') hM (densityHyp_mildU hF hc0 (hc'.trans hbγ) h1 h2) p x v).trans_eq ?_⟩
      · exact continuous_const.mul
          (continuous_integral_between (k := fun p => collisionConst γ A c (b' - c) * M p) (by fun_prop)).abs
      · rw [add_sub_cancel]

lemma continuous_term (hF : DensityFlow γ A F) (hf : HasSlowGrowth b C f) (hb : 0 ≤ b) (hbγ : b < γ) (n : ℕ) :
    Continuous fun q : (ℝ × ℝ) × Vec3 × Vec3 => mildU κ F q.1.1 f n q.1.2 q.2.1 q.2.2 := by
  obtain ⟨b', h1, h2⟩ := exists_between hbγ
  exact (mildU_regular hF hf hb n b' h1 h2).1

end Joint

/-! ### The identity for each term -/

section Identity

variable {κ γ A b b₁ C C₁ : ℝ} {F : ℝ → Vec3 → Vec3 → ℝ} {f : Vec3 → Vec3 → ℝ}

/-- The collision integral of the identity for the term `n`. -/
lemma collision_term_step (hF : DensityFlow γ A F) (hg : HasSlowGrowth b₁ C₁ (freeTransport f)) (hb₁ : 0 ≤ b₁)
    (hb₁γ : b₁ < γ) (hinv : IsInvariant f) {n : ℕ} {s t : ℝ}
    (ih : ∀ x v, mildU κ F t f n s x v =
      startTerm f n x v + κ⁻¹ * ∫ τ in s..t, mildU κ F τ (freeTransport f) n s x v) (y v : Vec3) :
    adjointCollision (F s) (mildU κ F t f n s) y v =
      κ⁻¹ * ∫ τ in s..t, adjointCollision (F s) (mildU κ F τ (freeTransport f) n s) y v := by
  obtain ⟨b', hb', hbγ'⟩ := exists_between hb₁γ
  obtain ⟨hc, M, hM, hgr⟩ := mildU_regular (κ := κ) hF hg hb₁ n b' hb' hbγ'
  have h1 : mildU κ F t f n s = fun y u =>
      startTerm f n y u + κ⁻¹ * ∫ τ in s..t, mildU κ F τ (freeTransport f) n s y u :=
    funext fun y => funext fun u => ih y u
  rw [h1, adjointCollision_invariant_add (isInvariant_startTerm hinv n),
    collision_intervalIntegral (M := fun τ => M (τ, s))
      (hc.comp (f := fun q : ℝ × Vec3 × Vec3 => ((q.1, s), q.2)) (by fun_prop)) (by fun_prop)
      fun τ => densityHyp_mildU hF (hb₁.trans hb'.le) hbγ' hc hgr (τ, s)]

/-- The `n`-th term as a function of the terminal time. -/
lemma mildU_terminal_time (hF : DensityFlow γ A F) (hf : HasGaussianGrowth b C f)
    (hg : HasSlowGrowth b₁ C₁ (freeTransport f)) (hb₁ : 0 ≤ b₁) (hb₁γ : b₁ < γ) (hinv : IsInvariant f) (n : ℕ) :
    ∀ r t : ℝ, r ≤ t → ∀ x v : Vec3, mildU κ F t f n r x v =
      startTerm f n x v + κ⁻¹ * ∫ τ in r..t, mildU κ F τ (freeTransport f) n r x v := by
  induction n with
  | zero => exact fun r t _ x v => flight_increment hf r t x v
  | succ n ih =>
      intro r t hrt x v
      obtain ⟨b', hb', hbγ'⟩ := exists_between hb₁γ
      obtain ⟨hc, M, hM, hgr⟩ := mildU_regular (κ := κ) hF hg hb₁ n b' hb' hbγ'
      have hG : Continuous fun z : ℝ × ℝ =>
          adjointCollision (F z.1) (mildU κ F z.2 (freeTransport f) n z.1) (x + ((z.1 - r) / κ) • v) v :=
        (continuous_collision_term hF (hb₁.trans hb'.le) hbγ' hc hM hgr).comp
          (f := fun z : ℝ × ℝ => ((z.2, z.1), x + ((z.1 - r) / κ) • v, v)) (by fun_prop)
      have h1 : ∫ s in r..t, adjointCollision (F s) (mildU κ F t f n s) (x + ((s - r) / κ) • v) v =
          ∫ s in r..t, κ⁻¹ * ∫ τ in s..t,
            adjointCollision (F s) (mildU κ F τ (freeTransport f) n s) (x + ((s - r) / κ) • v) v := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le hrt] at hs
        exact collision_term_step hF hg hb₁ hb₁γ hinv (ih s t hs.2) _ v
      simp only [mildU, flightInt, startTerm]
      rw [h1, intervalIntegral.integral_const_mul, integral_triangle_swap hG hrt, intervalIntegral.integral_const_mul]
      ring

end Identity

/-! ### The sum over all terms -/

section Sum

variable {κ T γ A b₀ C : ℝ} {G : ℝ → Vec3 → Vec3 → ℝ} {k : Vec3 → Vec3 → ℝ}

/-- On `[0, T]` the terms do not see the continuation of the density. -/
lemma mildTerm_eq_clamp {t : ℝ} (ht : t ∈ Icc 0 T) (n : ℕ) {r : ℝ} (hr : r ∈ Icc 0 t) :
    mildTerm κ G t k n r = mildU κ (clampDensity T G) t k n r :=
  mildTerm_eq_mildU (fun _ hs => clampDensity_of_mem G ⟨hs.1, hs.2.trans ht.2⟩) n r hr

lemma mildEvolution_eq_clamp {t : ℝ} (ht : t ∈ Icc 0 T) {r : ℝ} (hr : r ∈ Icc 0 t) (x v : Vec3) :
    mildEvolution κ G t k r x v = ∑' n, mildU κ (clampDensity T G) t k n r x v :=
  tsum_congr fun n => by rw [mildTerm_eq_clamp ht n hr]

/-- The time integral of the mild evolution is the sum of the time integrals of the terms. -/
lemma hasSum_integral_terms (hκ : 0 < κ) (hA : 0 ≤ A) (hG : IsGaussianDensity T γ A G) (hb₀ : 0 ≤ b₀) (hbγ : b₀ < γ)
    (hk : HasSlowGrowth b₀ C k) {r t : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t) (ht : t ≤ T) (x v : Vec3) :
    HasSum (fun n => ∫ τ in Ioc r t, mildU κ (clampDensity T G) τ k n r x v)
        (∫ τ in Ioc r t, mildEvolution κ G τ k r x v) ∧
      IntegrableOn (fun τ => mildEvolution κ G τ k r x v) (Ioc r t) := by
  obtain ⟨b₁, hb, hb₁⟩ := exists_between hbγ
  obtain ⟨a, -, ha, hgr⟩ := exists_majorantTerm_growth (T := T) hκ hA hb₀ hb hb₁
  have hF := densityFlow_clamp (hr.trans (hrt.trans ht)) hG
  have hc : ∀ n, Continuous fun τ => mildU κ (clampDensity T G) τ k n r x v := fun n =>
    (continuous_term hF hk hb₀ hbγ n).comp (f := fun τ : ℝ => ((τ, r), x, v)) (by fun_prop)
  have hmem : ∀ τ ∈ Ioc r t, τ ∈ Icc (0 : ℝ) T ∧ r ∈ Icc (0 : ℝ) τ := fun τ hτ =>
    ⟨⟨hr.trans hτ.1.le, hτ.2.trans ht⟩, hr, hτ.1.le⟩
  have hs : Summable fun n => C * a n := ha.mul_left C
  have hbd : ∀ n, ∀ τ ∈ Ioc r t, |mildU κ (clampDensity T G) τ k n r x v| ≤ C * a n * Real.exp (b₁ * normSq3 v) :=
    fun n τ hτ => by
      obtain ⟨h1, h2⟩ := hmem τ hτ
      rw [← mildTerm_eq_clamp h1 n h2]
      exact (abs_mildTerm_le hκ hG hb₀ hbγ hk h1 n h2 x v).trans
        ((le_abs_self _).trans (((hgr C k hk τ h1 n).2 r h2).bound x v))
  have hsum : ∀ τ ∈ Ioc r t, HasSum (fun n => mildU κ (clampDensity T G) τ k n r x v) (mildEvolution κ G τ k r x v) :=
    fun τ hτ => by
      rw [mildEvolution_eq_clamp (hmem τ hτ).1 (hmem τ hτ).2]
      exact (summable_of_bound hs fun n => hbd n τ hτ).hasSum
  refine ⟨hasSum_integral_of_bound (g := fun _ => Real.exp (b₁ * normSq3 v)) hs (integrable_const _)
    (fun n => (hc n).aestronglyMeasurable) (fun n => ?_) ?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ using hbd n τ hτ
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ using hsum τ hτ
  · refine Integrable.mono' (g := fun _ => ∑' n, C * a n * Real.exp (b₁ * normSq3 v)) (integrable_const _) ?_ ?_
    · refine aestronglyMeasurable_of_tendsto_ae atTop
        (f := fun N τ => ∑ n ∈ Finset.range N, mildU κ (clampDensity T G) τ k n r x v)
        (fun N => (continuous_finsetSum _ fun n _ => hc n).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
      exact (hsum τ hτ).tendsto_sum_nat
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
      rw [← (hsum τ hτ).tsum_eq]
      exact tsum_of_norm_bounded (hs.mul_right _).hasSum fun n => hbd n τ hτ

end Sum

/-! ### Invariant tests -/

section Invariant

variable {κ T γ A : ℝ} {G : ℝ → Vec3 → Vec3 → ℝ} {h : Vec3 → Vec3 → ℝ}

lemma isInvariant_of_test (hh : IsInvariantTest h) : IsInvariant h := fun x v w ω hω => by
  have h1 : WithLp.toLp 2 ω ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, ← hω]
    simp only [normSq3, dot3, Real.norm_eq_abs, sq, abs_mul_abs_self]
  exact IsInvariantTest.pairDiff_eq_zero hh x v w ⟨_, h1⟩

/-- `𝒰(r, t) h = h + κ⁻¹ ∫_r^t 𝒰(r, τ) (v · ∇ₓ h) dτ` for an invariant test `h`. -/
theorem mildEvolution_invariant_test (hκ : 0 < κ) (hγ : 0 < γ) (hA : 0 ≤ A) (hG : IsGaussianDensity T γ A G)
    (hh : IsInvariantTest h) {r t : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t) (ht : t ≤ T) (x v : Vec3) :
    IntervalIntegrable (fun τ => mildEvolution κ G τ (freeTransport h) r x v) volume r t ∧
      mildEvolution κ G t h r x v = h x v + κ⁻¹ * ∫ τ in r..t, mildEvolution κ G τ (freeTransport h) r x v := by
  obtain ⟨C₁, hg⟩ := IsInvariantTest.slowGrowth_transport hh (half_pos hγ)
  obtain ⟨b, C, -, hf⟩ := IsInvariantTest.isKineticTest hh
  have hF := densityFlow_clamp (hr.trans (hrt.trans ht)) hG
  obtain ⟨h1, h2⟩ := hasSum_integral_terms hκ hA hG (half_pos hγ).le (half_lt_self hγ) hg hr hrt ht x v
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hrt).mpr h2, ?_⟩
  have h3 : HasSum (fun n => startTerm h n x v) (h x v) := by
    refine hasSum_single (f := fun n => startTerm h n x v) 0 fun n hn => ?_
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rfl
  rw [mildEvolution_eq_clamp ⟨hr.trans hrt, ht⟩ ⟨hr, hrt⟩, intervalIntegral.integral_of_le hrt,
    ← (h3.add (h1.mul_left κ⁻¹)).tsum_eq]
  refine tsum_congr fun n => ?_
  rw [mildU_terminal_time hF hf hg (half_pos hγ).le (half_lt_self hγ) (isInvariant_of_test hh) n r t hrt x v,
    intervalIntegral.integral_of_le hrt]

/-- The mild evolution as a function of both times has a measurable version. -/
theorem exists_measurable_evolution_version {b C : ℝ} {k : Vec3 → Vec3 → ℝ} (hT : 0 ≤ T)
    (hG : IsGaussianDensity T γ A G) (hb : 0 ≤ b) (hbγ : b < γ) (hk : HasSlowGrowth b C k) :
    ∃ V : ℝ × ℝ → Vec3 → Vec3 → ℝ, (Measurable fun q : (ℝ × ℝ) × Vec3 × Vec3 => V q.1 q.2.1 q.2.2) ∧
      ∀ τ ∈ Icc (0 : ℝ) T, ∀ r ∈ Icc (0 : ℝ) τ, mildEvolution κ G τ k r = V (τ, r) :=
  ⟨fun p x v => ∑' n, mildU κ (clampDensity T G) p.1 k n p.2 x v,
    Measurable.tsum fun n => (continuous_term (densityFlow_clamp hT hG) hk hb hbγ n).measurable,
    fun _ hτ _ hr => funext fun x => funext fun v => mildEvolution_eq_clamp hτ hr x v⟩

end Invariant

end HardSphereFluctuations.Proofs.Volume.IncrementsAux
