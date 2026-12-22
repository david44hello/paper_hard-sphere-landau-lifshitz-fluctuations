-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.HardSphereInputs
public import HardSphereFluctuations.Proofs.Volume.Majorant
import HardSphereFluctuations.Proofs.Volume.CovarianceScaling
import Mathlib.Tactic

@[expose] public section

/-!
# The backward series for tests with Gaussian growth

The tests are continuous with `|h| ≤ C e^{b |v|²}`. No decay in the position is needed. The `n`-th term of the series for
`U(r, t) h` is at most `C a_n e^{b₁ |v|²}` with a summable sequence `a_n` that depends only on the density, `b` and `b₁`.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.CovarianceConvergesAux

open scoped BigOperators Topology
open MeasureTheory Set Filter
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.MildEvolution.MildEstimatesAux
open HardSphereFluctuations.Proofs.Volume HardSphereFluctuations.Proofs.Volume.MajorantAux
open HardSphereFluctuations.Proofs.Volume.CovarianceScalingAux (kernel_le)

attribute [local instance] H3.sphere_finite

/-! ### Densities and families at all real times -/

/-- A density at all real times that is continuous and at most `A e^{-γ |v|²}`. -/
structure GaussianFlow (γ A : ℝ) (F : ℝ → Vec3 → Vec3 → ℝ) : Prop where
  cont : Continuous fun q : ℝ × Vec3 × Vec3 => F q.1 q.2.1 q.2.2
  nonneg : ∀ s x v, 0 ≤ F s x v
  bound : ∀ s x v, F s x v ≤ A * Real.exp (-(γ * normSq3 v))

/-- A family of functions on phase space that is continuous in `(s, x, v)` and at most `m s e^{b |v|²}`. -/
structure GrowingFamily (b : ℝ) (m : ℝ → ℝ) (u : ℝ → Phase → ℝ) : Prop where
  contm : Continuous m
  cont : Continuous fun q : ℝ × Phase => u q.1 q.2
  bound : ∀ s z, |u s z| ≤ m s * Real.exp (b * normSq3 z.2)

lemma GaussianFlow.const_nonneg {γ A : ℝ} {F : ℝ → Vec3 → Vec3 → ℝ} (hF : GaussianFlow γ A F) : 0 ≤ A :=
  nonneg_of_mul_nonneg_left ((hF.nonneg 0 0 0).trans (hF.bound 0 0 0)) (Real.exp_pos _)

lemma GrowingFamily.const_nonneg {b : ℝ} {m : ℝ → ℝ} {u : ℝ → Phase → ℝ} (hu : GrowingFamily b m u) (s : ℝ) :
    0 ≤ m s :=
  nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hu.bound s 0)) (Real.exp_pos _)

lemma GrowingFamily.continuous_at {b : ℝ} {m : ℝ → ℝ} {u : ℝ → Phase → ℝ} (hu : GrowingFamily b m u) (s : ℝ) :
    Continuous (u s) :=
  hu.cont.comp (f := fun z : Phase => (s, z)) (by fun_prop)

lemma growingFamily_congr {b b' : ℝ} {m m' : ℝ → ℝ} {u : ℝ → Phase → ℝ} (hu : GrowingFamily b m u) (hb : b = b')
    (hm : ∀ s, m s = m' s) : GrowingFamily b' m' u := by
  subst hb
  rwa [show m = m' from funext hm] at hu

/-! ### One collision -/

section Collision

variable {γ A b c M : ℝ} {F : Vec3 → Vec3 → ℝ} {h : Phase → ℝ}

/-- The integrand of one collision, before the integration. -/
lemma abs_collision_le (hA : 0 ≤ A) (hb : 0 ≤ b) (hM : 0 ≤ M) {x : Vec3} (hF0 : ∀ w, 0 ≤ F x w)
    (hF : ∀ w, F x w ≤ A * Real.exp (-(γ * normSq3 w))) (hh : ∀ u, |h (x, u)| ≤ M * Real.exp (b * normSq3 u))
    (v w : Vec3) (ω : UnitSphere3) :
    |colI F (fun y u => h (y, u)) x v w ω| ≤
      collisionKernelB v w (WithLp.ofLp ω.1) * pairBound γ A b M v w :=
  (abs_colI_le_majI (g := fun y u => h (y, u)) x v w ω (hF0 w) (hF w) fun _ => le_rfl).trans
    (majI_le hA hb hM x hh v w ω)

lemma kernel_mul_pairBound_le (hA : 0 ≤ A) (hM : 0 ≤ M) (hbc : b + c ≤ γ) (v w : Vec3) (ω : UnitSphere3) :
    collisionKernelB v w (WithLp.ofLp ω.1) * pairBound γ A b M v w ≤
      8 * A * M * (1 + norm3 v) * Real.exp (b * normSq3 v) * partnerWeight c w := by
  have hB := (kernel_le v w _ (H3.sphere_normSq ω)).trans (nrm_sub_le v w)
  have hv := nrm_nonneg v
  have hw := nrm_nonneg w
  calc _ ≤ 2 * ((1 + norm3 v) * (1 + norm3 w)) *
        (4 * A * M * Real.exp (b * normSq3 v) * Real.exp (-(c * normSq3 w))) :=
        mul_le_mul hB (pairBound_le hA hM hbc v w) (pairBound_nonneg hA hM v w) (by positivity)
    _ = _ := by unfold partnerWeight; ring

lemma continuous_collision {x : Vec3} (hFc : Continuous (F x)) (hhc : Continuous fun u => h (x, u)) (v : Vec3) :
    Continuous fun p : Vec3 × UnitSphere3 => colI F (fun y u => h (y, u)) x v p.1 p.2 := by
  have hω : Continuous fun p : Vec3 × UnitSphere3 => (WithLp.ofLp p.2.1 : Vec3) :=
    continuous_sphere_coe.comp continuous_snd
  unfold colI
  exact ((continuous_kernelB continuous_const continuous_fst hω).mul (hFc.comp continuous_fst)).mul
    (continuous_pairDiff (h := fun _ u => h (x, u)) (hhc.comp continuous_snd) continuous_const continuous_fst hω)

/-- The collision integrand is integrable over the velocity of the partner and the direction. -/
lemma integrable_collision (hA : 0 ≤ A) (hb : 0 ≤ b) (hM : 0 ≤ M) (hbγ : b < γ) {x : Vec3}
    (hFc : Continuous (F x)) (hF0 : ∀ w, 0 ≤ F x w) (hF : ∀ w, F x w ≤ A * Real.exp (-(γ * normSq3 w)))
    (hhc : Continuous fun u => h (x, u)) (hh : ∀ u, |h (x, u)| ≤ M * Real.exp (b * normSq3 u)) (v : Vec3) :
    Integrable (fun p : Vec3 × UnitSphere3 => colI F (fun y u => h (y, u)) x v p.1 p.2)
      ((volume : Measure Vec3).prod sphereMeasure3) := by
  have hc : 0 < γ - b := sub_pos.mpr hbγ
  refine (((integrable_partnerWeight hc).const_mul
    (8 * A * M * (1 + norm3 v) * Real.exp (b * normSq3 v))).comp_fst sphereMeasure3).mono'
    (continuous_collision hFc hhc v).aestronglyMeasurable (ae_of_all _ fun p => ?_)
  exact (abs_collision_le hA hb hM hF0 hF hh v p.1 p.2).trans
    (kernel_mul_pairBound_le hA hM (by linarith) v p.1 p.2)

/-- The collision operator as an iterated integral. -/
lemma backwardCollision_eq (hA : 0 ≤ A) (hb : 0 ≤ b) (hM : 0 ≤ M) (hbγ : b < γ) {x : Vec3}
    (hFc : Continuous (F x)) (hF0 : ∀ w, 0 ≤ F x w) (hF : ∀ w, F x w ≤ A * Real.exp (-(γ * normSq3 w)))
    (hhc : Continuous fun u => h (x, u)) (hh : ∀ u, |h (x, u)| ≤ M * Real.exp (b * normSq3 u)) (v : Vec3) :
    backwardCollision F h (x, v) = adjointCollision F (fun y u => h (y, u)) x v :=
  integral_prod _ (integrable_collision hA hb hM hbγ hFc hF0 hF hhc hh v)

lemma abs_adjoint_le (hA : 0 ≤ A) (hb : 0 ≤ b) (hM : 0 ≤ M) (hc : 0 < c) (hbc : b + c ≤ γ) {x : Vec3}
    (hF0 : ∀ w, 0 ≤ F x w) (hF : ∀ w, F x w ≤ A * Real.exp (-(γ * normSq3 w)))
    (hh : ∀ u, |h (x, u)| ≤ M * Real.exp (b * normSq3 u)) (v : Vec3) :
    |adjointCollision F (fun y u => h (y, u)) x v| ≤ collisionSize A b M v * ∫ w, partnerWeight c w := by
  rw [adjointCollision_eq, ← integral_const_mul]
  exact abs_integral_le_of_le ((integrable_partnerWeight hc).const_mul _) fun w =>
    abs_sphereIntegral_le (Z := Unit) (M := fun _ => M) (V := fun _ => v)
      (I := fun _ w ω => colI F (fun y u => h (y, u)) x v w ω) hA (fun _ => hM) hbc
      (fun _ w ω => abs_collision_le hA hb hM hF0 hF hh v w ω) () w

end Collision

/-! ### Collisions and free flights of families -/

section Families

variable {γ A b c Δ t : ℝ} {m m' : ℝ → ℝ} {F : ℝ → Vec3 → Vec3 → ℝ} {u : ℝ → Phase → ℝ}

lemma GaussianFlow.continuous_velocity (hF : GaussianFlow γ A F) (s : ℝ) (x : Vec3) : Continuous (F s x) :=
  hF.cont.comp (f := fun w : Vec3 => (s, x, w)) (by fun_prop)

lemma family_backwardCollision_eq (hF : GaussianFlow γ A F) (hb : 0 ≤ b) (hbγ : b < γ) (hu : GrowingFamily b m u)
    (s : ℝ) (z : Phase) :
    backwardCollision (F s) (u s) z = adjointCollision (F s) (fun y w => u s (y, w)) z.1 z.2 :=
  backwardCollision_eq hF.const_nonneg hb (hu.const_nonneg s) hbγ (hF.continuous_velocity s z.1) (hF.nonneg s z.1)
    (hF.bound s z.1) ((hu.continuous_at s).comp (by fun_prop)) (fun w => hu.bound s (z.1, w)) z.2

/-- One collision costs the exponent `Δ` and a factor `K (1 + Δ^{-1/2})`. -/
lemma collision_growingFamily (hF : GaussianFlow γ A F) (hb : 0 ≤ b) (hc : 0 < c) (hbc : b + c ≤ γ) (hΔ : 0 < Δ)
    (hu : GrowingFamily b m u) :
    GrowingFamily (b + Δ) (fun s => majorantConst c A * (1 + (Real.sqrt Δ)⁻¹) * m s)
      (fun s => backwardCollision (F s) (u s)) := by
  have hA := hF.const_nonneg
  have hbγ : b < γ := by linarith
  refine ⟨continuous_const.mul hu.contm, ?_, fun s z => ?_⟩
  · simp only [family_backwardCollision_eq hF hb hbγ hu]
    exact continuous_adjointCollision_gauss (P := ℝ) (h := fun s y w => u s (y, w)) hA hb hc hbc hu.contm hF.cont
      hu.cont hF.nonneg hF.bound fun s y w => hu.bound s (y, w)
  · rw [family_backwardCollision_eq hF hb hbγ hu]
    exact (abs_adjoint_le hA hb (hu.const_nonneg s) hc hbc (hF.nonneg s z.1) (hF.bound s z.1)
      (fun w => hu.bound s (z.1, w)) z.2).trans (collisionSize_mul_le hA (hu.const_nonneg s) hΔ z.2)

lemma flight_eq (t : ℝ) (k : ℝ → Phase → ℝ) (r : ℝ) (z : Phase) :
    ∫ s in Ioo r t, k s (z.1 + (s - r) • z.2, z.2) = flightIcc 1 t (fun s y w => k s (y, w)) r z.1 z.2 := by
  unfold flightIcc
  rw [integral_Icc_eq_integral_Ioo]
  simp only [div_one]

lemma continuous_flight (hu : GrowingFamily b m u) (r : ℝ) (z : Phase) :
    Continuous fun s : ℝ => u s (z.1 + (s - r) • z.2, z.2) :=
  hu.cont.comp (f := fun s : ℝ => (s, (z.1 + (s - r) • z.2, z.2))) (by fun_prop)

/-- The time integral along the free flight. -/
lemma flight_growingFamily (hu : GrowingFamily b m u) (hm' : Continuous m')
    (hmm : ∀ r, ∫ s in Icc r t, m s ≤ m' r) :
    GrowingFamily b m' fun r z => ∫ s in Ioo r t, u s (z.1 + (s - r) • z.2, z.2) := by
  refine ⟨hm', ?_, fun r z => ?_⟩
  · simp only [flight_eq]
    exact continuous_flightIcc (κ := 1) (t := t) (k := fun s y w => u s (y, w)) hu.cont
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (hmm r) (Real.exp_pos _).le)
    rw [← integral_mul_const, ← integral_Icc_eq_integral_Ioo]
    exact abs_integral_le_of_le ((hu.contm.integrableOn_Icc (a := r) (b := t)).mul_const _)
      fun s => hu.bound s (z.1 + (s - r) • z.2, z.2)

end Families

/-! ### The terms of the series -/

section Terms

variable {γ A b c C t : ℝ} {F : ℝ → Vec3 → Vec3 → ℝ} {h : Phase → ℝ}

lemma term_zero_family (hh : Continuous h) (hC : ∀ z, |h z| ≤ C * Real.exp (b * normSq3 z.2)) :
    GrowingFamily b (fun _ => C) (backwardTerm F t h 0) :=
  ⟨continuous_const, hh.comp (f := fun q : ℝ × Phase => (q.2.1 + (t - q.1) • q.2.2, q.2.2)) (by fun_prop),
    fun s z => hC (z.1 + (t - s) • z.2, z.2)⟩

/-- The factor of one collision together with one time integral. -/
noncomputable def termStep (c A Δ : ℝ) : ℝ := majorantConst c A * (1 + (Real.sqrt Δ)⁻¹)

lemma term_family {Δ : ℝ} (hF : GaussianFlow γ A F) (hc : 0 < c) (hh : Continuous h) (hC0 : 0 ≤ C)
    (hC : ∀ z, |h z| ≤ C * Real.exp (b * normSq3 z.2)) (hb : 0 ≤ b) (hΔ : 0 < Δ) {N : ℕ}
    (hN : b + N * Δ + c ≤ γ) :
    ∀ k ≤ N, GrowingFamily (b + k * Δ) (fun r => C * (termStep c A Δ ^ k * |r - t| ^ k / k.factorial))
      (backwardTerm F t h k) := by
  intro k
  induction k with
  | zero =>
      intro _
      exact growingFamily_congr (term_zero_family hh hC) (by simp) fun s => by simp
  | succ k ih =>
      intro hk
      have hkN : (k : ℝ) * Δ ≤ N * Δ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.le_succ k).trans hk) hΔ.le
      have hbk : 0 ≤ b + k * Δ := by positivity
      have hP := majorantConst_nonneg (c := c) hF.const_nonneg
      have h1 := collision_growingFamily hF hbk hc (by linarith) hΔ (ih (by omega))
      set D : ℝ := termStep c A Δ with hD
      have hD0 : 0 ≤ D := mul_nonneg hP (by positivity)
      have h2 : GrowingFamily (b + k * Δ + Δ)
          (fun r => D * C * (D ^ k / k.factorial) * (|r - t| ^ (k + 1) / (k + 1)))
          (backwardTerm F t h (k + 1)) := by
        refine flight_growingFamily h1 (by fun_prop) fun r => le_trans (le_of_eq ?_)
          (setIntegral_pow_le (a := D * C * (D ^ k / k.factorial)) (by positivity) t r k)
        congr 1
        funext s
        rw [← termStep, ← hD]
        ring
      refine growingFamily_congr h2 (by push_cast; ring) fun r => ?_
      have h3 : ((k : ℝ) + 1) ≠ 0 := by positivity
      have h4 : (k.factorial : ℝ) ≠ 0 := by positivity
      rw [Nat.factorial_succ, pow_succ D k]
      push_cast
      field_simp

/-- Every term belongs to a family with an exponent of at most `b + d`, and its constants at the times `r` with
`|r - t| ≤ S` form a summable sequence. -/
lemma exists_term_family {d S : ℝ} (hF : GaussianFlow γ A F) (hc : 0 < c) (hh : Continuous h) (hC0 : 0 ≤ C)
    (hC : ∀ z, |h z| ≤ C * Real.exp (b * normSq3 z.2)) (hb : 0 ≤ b) (hd : 0 < d) (hbd : b + d + c ≤ γ) (n : ℕ) :
    ∃ (b' : ℝ) (m : ℝ → ℝ), 0 ≤ b' ∧ b' ≤ b + d ∧ GrowingFamily b' m (backwardTerm F t h n) ∧
      ∀ r, |r - t| ≤ S → m r ≤ C * termConst 1 (majorantConst c A * S) d n := by
  have hP := majorantConst_nonneg (c := c) hF.const_nonneg
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨b, fun _ => C, hb, by linarith, term_zero_family hh hC, fun r _ => by simp [termConst]⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hΔ : 0 < d / n := by positivity
  have hnd : (n : ℝ) * (d / n) = d := by field_simp
  have hroot : (Real.sqrt (d / n))⁻¹ = Real.sqrt (n / d) := by rw [← Real.sqrt_inv, inv_div]
  have hfam := term_family (t := t) hF hc hh hC0 hC hb hΔ (N := n) (by rw [hnd]; exact hbd) n le_rfl
  refine ⟨_, _, by rw [hnd]; linarith, by rw [hnd], hfam, fun r hr => ?_⟩
  unfold termConst termStep
  rw [hroot, one_mul]
  refine mul_le_mul_of_nonneg_left ?_ hC0
  have hpow : |r - t| ^ n ≤ S ^ n := pow_le_pow_left₀ (abs_nonneg _) hr n
  calc _ ≤ (majorantConst c A * (1 + Real.sqrt (n / d))) ^ n * S ^ n / n.factorial := by gcongr
    _ = _ := by
        rw [← mul_pow, div_mul_eq_mul_div, ← mul_pow]
        congr 2
        ring

/-- The terms at times in `[0, t]` depend only on the density at these times. -/
lemma backwardTerm_congr {F' : ℝ → Vec3 → Vec3 → ℝ} (hFF : ∀ s ∈ Icc (0 : ℝ) t, F s = F' s) (n : ℕ) :
    ∀ r ∈ Icc (0 : ℝ) t, backwardTerm F t h n r = backwardTerm F' t h n r := by
  induction n with
  | zero => exact fun r _ => rfl
  | succ n ih =>
      intro r hr
      funext z
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
      have hs' : s ∈ Icc (0 : ℝ) t := ⟨hr.1.trans hs.1.le, hs.2.le⟩
      simp only [hFF s hs', ih s hs']

end Terms

/-! ### The solution of the Boltzmann equation at all real times -/

section Flow

variable {β T : ℝ} {f₀ : Vec3 → Vec3 → ℝ} {f : ℝ → Vec3 → Vec3 → ℝ}

/-- The solution with the time moved into `[0, T]` is a density with exponent `2 β` at all real times. -/
lemma exists_gaussianFlow (hf : IsRegularBoltzmannFlow β T f₀ f) :
    ∃ A : ℝ, GaussianFlow (2 * β) A fun s => f (clampTime T s) := by
  obtain ⟨A, hA⟩ := hf.decay
  have hcl := clampTime_mem hf.time_pos.le
  refine ⟨A, ?_, fun s x v => hf.nonneg _ (hcl s) x v, fun s x v => ?_⟩
  · exact hf.classical.continuousOn.comp_continuous (f := fun q : ℝ × Vec3 × Vec3 => (clampTime T q.1, q.2))
      (((continuous_clampTime T).comp continuous_fst).prodMk continuous_snd) fun q => ⟨hcl q.1, mem_univ _⟩
  · have h1 := hA _ (hcl s) x v
    rwa [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]

/-- A test in `E⁰_a` is at most `C e^{a |v|²}`. -/
lemma growthTest_bound {a : ℝ} {h : Phase → ℝ} (hh : IsGrowthTest a h) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, |h z| ≤ C * Real.exp (a * normSq3 z.2) := by
  have hE : Continuous fun z : Phase => Real.exp (-(a * normSq3 z.2)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_nsq.comp continuous_snd)).neg
  obtain ⟨K, hK, hKb⟩ := mem_cocompact.1 (hh.decay (Metric.ball_mem_nhds 0 one_pos))
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hE.mul hh.continuous).continuousOn
  refine ⟨max 1 M, zero_le_one.trans (le_max_left _ _), fun z => ?_⟩
  have h1 : |Real.exp (-(a * normSq3 z.2)) * h z| ≤ max 1 M := by
    by_cases hz : z ∈ K
    · exact (hM z hz).trans (le_max_right _ _)
    · have h2 := hKb hz
      rw [mem_preimage, mem_ball_zero_iff, Real.norm_eq_abs] at h2
      exact h2.le.trans (le_max_left _ _)
  rwa [abs_mul, abs_of_pos (Real.exp_pos _), Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_comm] at h1

/-- The bound (2.22) of the terms: one summable sequence for all times and all points. -/
theorem exists_term_bound (hf : IsRegularBoltzmannFlow β T f₀ f) {b b₁ : ℝ} (hb : 0 ≤ b) (hbb : b < b₁)
    (hbβ : b₁ < 2 * β) :
    ∃ a : ℕ → ℝ, (∀ n, 0 ≤ a n) ∧ Summable a ∧ ∀ (C : ℝ) (h : Phase → ℝ), 0 ≤ C → Continuous h →
      (∀ z, |h z| ≤ C * Real.exp (b * normSq3 z.2)) → ∀ t ∈ Icc 0 T, ∀ n : ℕ,
        ContinuousOn (fun q : ℝ × Phase => backwardTerm f t h n q.1 q.2) (Icc 0 t ×ˢ univ) ∧
        ∀ r ∈ Icc 0 t, ∀ z, |backwardTerm f t h n r z| ≤ C * a n * Real.exp (b₁ * normSq3 z.2) := by
  obtain ⟨A, hA⟩ := exists_gaussianFlow hf
  have hc : 0 < 2 * β - b₁ := by linarith
  have hd : 0 < min (b₁ - b) (1 / 16) := lt_min (by linarith) (by norm_num)
  have hdb : min (b₁ - b) (1 / 16) ≤ b₁ - b := min_le_left _ _
  have hd8 : min (b₁ - b) (1 / 16) < 1 / 8 := (min_le_right _ _).trans_lt (by norm_num)
  have hK := majorantConst_nonneg (c := 2 * β - b₁) hA.const_nonneg
  have hT := hf.time_pos
  refine ⟨termConst 1 (majorantConst (2 * β - b₁) A * T) (min (b₁ - b) (1 / 16)),
    termConst_nonneg zero_le_one (mul_nonneg hK hT.le) _, summable_termConst hK hT hd hd8,
    fun C h hC0 hh hC t ht n => ?_⟩
  obtain ⟨b', m, -, hb', hfam, hm⟩ := exists_term_family (t := t) (S := T) hA hc hh hC0 hC hb hd (by linarith) n
  have e := backwardTerm_congr (h := h) (F := f) (F' := fun s => f (clampTime T s)) (t := t)
    (fun s hs => by simp only [clampTime_of_mem (⟨hs.1, hs.2.trans ht.2⟩ : s ∈ Icc 0 T)]) n
  refine ⟨hfam.cont.continuousOn.congr fun q hq => congrFun (e q.1 hq.1) q.2, fun r hr z => ?_⟩
  rw [e r hr]
  refine (hfam.bound r z).trans (mul_le_mul (hm r ?_) (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by linarith) (nsq_nonneg z.2))) (Real.exp_pos _).le
    ((hfam.const_nonneg r).trans (hm r ?_))) <;>
  · rw [abs_sub_comm, abs_of_nonneg (by linarith [hr.2])]
    linarith [hr.1, ht.2]

/-- The collision integral of every term, along each free flight, is continuous in the time. -/
lemma integrableOn_term_flight (hf : IsRegularBoltzmannFlow β T f₀ f) {b C : ℝ} (hb : 0 ≤ b) (hbβ : b < 2 * β)
    {h : Phase → ℝ} (hC0 : 0 ≤ C) (hh : Continuous h) (hC : ∀ z, |h z| ≤ C * Real.exp (b * normSq3 z.2)) {t : ℝ}
    (ht : t ∈ Icc 0 T) (n : ℕ) {r : ℝ} (hr : r ∈ Icc 0 t) (z : Phase) :
    IntegrableOn (fun s => backwardCollision (f s) (backwardTerm f t h n s) (z.1 + (s - r) • z.2, z.2))
      (Ioo r t) := by
  obtain ⟨A, hA⟩ := exists_gaussianFlow hf
  have hd : 0 < (2 * β - b) / 2 := by linarith
  have hcl : ∀ s ∈ Icc (0 : ℝ) t, f s = f (clampTime T s) := fun s hs => by
    rw [clampTime_of_mem (⟨hs.1, hs.2.trans ht.2⟩ : s ∈ Icc 0 T)]
  obtain ⟨b', m, h0, hb', hfam, -⟩ := exists_term_family (t := t) (S := 0) hA hd hh hC0 hC hb hd (by linarith) n
  have h1 := collision_growingFamily hA h0 hd (by linarith) one_pos hfam
  refine (((continuous_flight h1 r z).integrableOn_Icc (a := r) (b := t)).mono_set Ioo_subset_Icc_self).congr_fun
    (fun s hs => ?_) measurableSet_Ioo
  have hs' : s ∈ Icc (0 : ℝ) t := ⟨hr.1.trans hs.1.le, hs.2.le⟩
  simp only [← hcl s hs', ← backwardTerm_congr (h := h) (F := f) hcl n s hs']

/-- The collision integrand of a slowly growing function converges at every point. -/
lemma integrable_collision_flow (hf : IsRegularBoltzmannFlow β T f₀ f) {b C : ℝ} (hb : 0 ≤ b) (hbβ : b < 2 * β)
    {u : Phase → ℝ} (hC0 : 0 ≤ C) (hu : Continuous u) (hC : ∀ z, |u z| ≤ C * Real.exp (b * normSq3 z.2)) {r : ℝ}
    (hr : r ∈ Icc 0 T) (z : Phase) :
    Integrable (fun p : Vec3 × UnitSphere3 =>
      collisionKernelB z.2 p.1 (WithLp.ofLp p.2.1) * f r z.1 p.1 * testDiff u z p)
      ((volume : Measure Vec3).prod sphereMeasure3) := by
  obtain ⟨A, hA⟩ := exists_gaussianFlow hf
  have h1 := hA.continuous_velocity r z.1
  have h2 := hA.nonneg r z.1
  have h3 := hA.bound r z.1
  simp only [clampTime_of_mem hr] at h1 h2 h3
  exact integrable_collision hA.const_nonneg hb hC0 hbβ h1 h2 h3 (hu.comp (by fun_prop)) (fun w => hC (z.1, w)) z.2

/-- The backward evolution is jointly continuous and at most `C e^{b₁ |v|²}`. -/
theorem exists_propagator_bound (hf : IsRegularBoltzmannFlow β T f₀ f) {a b₁ : ℝ} (ha : 0 ≤ a) (hab : a < b₁)
    (hbβ : b₁ < 2 * β) {h : Phase → ℝ} (hh : IsGrowthTest a h) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∃ C : ℝ, 0 ≤ C ∧
      ContinuousOn (fun q : ℝ × Phase => backwardPropagator f q.1 t h q.2) (Icc 0 t ×ˢ univ) ∧
      ∀ r ∈ Icc 0 t, ∀ z, |backwardPropagator f r t h z| ≤ C * Real.exp (b₁ * normSq3 z.2) := by
  obtain ⟨C, hC0, hC⟩ := growthTest_bound hh
  obtain ⟨c, hc0, hc, H⟩ := exists_term_bound hf ha hab hbβ
  have H' := H C h hC0 hh.continuous hC t ht
  have hs : Summable fun n => C * c n := hc.mul_left C
  refine ⟨∑' n, C * c n, tsum_nonneg fun n => mul_nonneg hC0 (hc0 n), ?_, fun r hr z => ?_⟩
  · exact continuousOn_tsum_growth (h := fun n r x v => backwardTerm f t h n r (x, v)) hs (fun n => (H' n).1)
      fun n r hr x v => (H' n).2 r hr (x, v)
  · rw [← tsum_mul_right]
    exact tsum_of_norm_bounded (hs.mul_right (Real.exp (b₁ * normSq3 z.2))).hasSum fun n =>
      (Real.norm_eq_abs _).trans_le ((H' n).2 r hr z)

end Flow

end HardSphereFluctuations.Proofs.Kinetic.CovarianceConvergesAux
