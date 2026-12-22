-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.MildEstimates.Average
public import HardSphereFluctuations.Lemma62.MildEstimates.CollisionGrowth
public import HardSphereFluctuations.Lemma62.AdjointEnergyAssembly_Part2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

@[expose] public section

/-!
# The terms of the series for a background at all real times

The background is extended constantly in time outside `[0, T]`. Then the terms are jointly continuous on
the whole space-time and the induction needs no boundary cases. The `k`-th term has growth constant
`C Kᵏ |r - t|ᵏ / k!` when each collision may lose the exponent `Δ`. With `Δ = d / n` for the `n`-th term
the constants are summable.
-/

namespace HardSphereFluctuations.Lemma62.MildEvolution.MildEstimatesAux

open scoped BigOperators Interval
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Assembly

/-- A background at all real times. -/
structure BackgroundFlow (A : ℝ) (F : ℝ → Vec3 → Vec3 → ℝ) : Prop where
  cont : Continuous fun q : ℝ × Vec3 × Vec3 => F q.1 q.2.1 q.2.2
  cont_grad : ∀ j, Continuous fun q : ℝ × Vec3 × Vec3 => gradX (F q.1) j q.2.1 q.2.2
  at_time : ∀ s, BackgroundAt A (F s)

/-- A family in time, jointly continuous with its gradient, with growth constants `m s`. -/
structure GrowthFamily (b : ℝ) (m : ℝ → ℝ) (h : ℝ → Vec3 → Vec3 → ℝ) : Prop where
  contm : Continuous m
  cont : Continuous fun q : ℝ × Vec3 × Vec3 => h q.1 q.2.1 q.2.2
  cont_grad : ∀ j, Continuous fun q : ℝ × Vec3 × Vec3 => gradX (h q.1) j q.2.1 q.2.2
  growth : ∀ s, HasGaussianGrowth b (m s) (h s)

/-- The estimate of one collision with the constant `C₀`. -/
def CollisionStep (C₀ : ℝ) : Prop :=
  ∀ (b Δ A B : ℝ), 0 ≤ b → 0 < Δ → b + Δ < 1 / 8 →
    ∀ F h : Vec3 → Vec3 → ℝ, BackgroundAt A F → HasGaussianGrowth b B h →
      HasGaussianGrowth (b + Δ) (C₀ * A * (1 + (Real.sqrt Δ)⁻¹) * B) (adjointCollision F h)

/-! ### Operations on families -/

section Families

variable {A b Δ C₀ κ t : ℝ} {m : ℝ → ℝ} {F h : ℝ → Vec3 → Vec3 → ℝ}

lemma continuous_collision_family (hF : BackgroundFlow A F) (hh : GrowthFamily b m h) (hb : 0 ≤ b)
    (hb8 : b ≤ 1 / 8) :
    Continuous fun q : ℝ × Vec3 × Vec3 => adjointCollision (F q.1) (h q.1) q.2.1 q.2.2 :=
  continuous_adjointCollision_param hh.contm hF.cont hh.cont fun s =>
    colHyp_base (hF.at_time s) hb hb8 (hh.growth s)

lemma collision_family (hstep : CollisionStep C₀) (hF : BackgroundFlow A F)
    (hh : GrowthFamily b m h) (hb : 0 ≤ b) (hΔ : 0 < Δ) (hbΔ : b + Δ < 1 / 8) :
    GrowthFamily (b + Δ) (fun s => C₀ * A * (1 + (Real.sqrt Δ)⁻¹) * m s)
      (fun s => adjointCollision (F s) (h s)) := by
  have hb8 : b ≤ 1 / 8 := by linarith
  refine ⟨continuous_const.mul hh.contm, continuous_collision_family hF hh hb hb8, fun j => ?_,
    fun s => hstep b Δ A (m s) hb hΔ hbΔ _ _ (hF.at_time s) (hh.growth s)⟩
  simp only [fun s => gradX_collision_of_growth (hF.at_time s) hb hb8 (hh.growth s) j]
  exact (continuous_adjointCollision_param hh.contm (hF.cont_grad j) hh.cont fun s =>
      colHyp_gradF (hF.at_time s) hb hb8 (hh.growth s) j).add
    (continuous_adjointCollision_param hh.contm hF.cont (hh.cont_grad j) fun s =>
      colHyp_gradh (hF.at_time s) hb hb8 (hh.growth s) j)

/-- The integral along the free flight that starts at `(r, x, v)`, up to the time `t`. -/
noncomputable def flightInt (κ t : ℝ) (k : ℝ → Vec3 → Vec3 → ℝ) (r : ℝ) (x v : Vec3) : ℝ :=
  ∫ s in r..t, k s (x + ((s - r) / κ) • v) v

lemma continuous_flightInt {k : ℝ → Vec3 → Vec3 → ℝ}
    (hk : Continuous fun q : ℝ × Vec3 × Vec3 => k q.1 q.2.1 q.2.2) :
    Continuous fun q : ℝ × Vec3 × Vec3 => flightInt κ t k q.1 q.2.1 q.2.2 := by
  have h1 : Continuous (Function.uncurry fun (q : ℝ × Vec3 × Vec3) (s : ℝ) =>
      k s (q.2.1 + ((s - q.1) / κ) • q.2.2) q.2.2) :=
    hk.comp (f := fun z : (ℝ × Vec3 × Vec3) × ℝ =>
      (z.2, z.1.2.1 + ((z.2 - z.1.1) / κ) • z.1.2.2, z.1.2.2)) (by fun_prop)
  have h2 := (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := (volume : Measure ℝ)) (a₀ := t) h1 (s := fun q : ℝ × Vec3 × Vec3 => q.1) (by fun_prop)).neg
  refine h2.congr fun q => ?_
  exact (intervalIntegral.integral_symm _ _).symm

lemma flightInt_eq (κ t : ℝ) (k : ℝ → Vec3 → Vec3 → ℝ) (r : ℝ) (x v : Vec3) :
    flightInt κ t k r x v = (if r ≤ t then 1 else -1 : ℝ) *
      ∫ s in Ι r t, k s (x + ((s - r) / κ) • v) v := by
  unfold flightInt
  rw [intervalIntegral.intervalIntegral_eq_integral_uIoc, smul_eq_mul]

lemma flight_family {k : ℝ → Vec3 → Vec3 → ℝ} {m' : ℝ → ℝ} (hk : GrowthFamily b m k)
    (hm' : Continuous m') (hmm : ∀ r, 2 * ∫ s in Ι r t, m s ≤ m' r) :
    GrowthFamily b m' (flightInt κ t k) := by
  have hshift : ∀ r, HasGaussianGrowth b (2 * ∫ s in Ι r t, m s)
      (fun x v => ∫ s in Ι r t, k s (x + ((s - r) / κ) • v) v) ∧
      ∀ j x v, gradX (fun x v => ∫ s in Ι r t, k s (x + ((s - r) / κ) • v) v) j x v =
        ∫ s in Ι r t, gradX (k s) j (x + ((s - r) / κ) • v) v := by
    intro r
    have hflow : Continuous fun q : ℝ × Vec3 × Vec3 =>
        (q.1, q.2.1 + ((q.1 - r) / κ) • q.2.2, q.2.2) := by fun_prop
    have hint : Integrable m (volume.restrict (Ι r t)) :=
      (hk.contm.intervalIntegrable r t).def'
    have h1 := growth_average (ν := volume.restrict (Ι r t)) (b := b)
      (H := fun s x v => k s (x + ((s - r) / κ) • v) v) hint hk.contm.measurable
      (fun s => growth_shift (hk.growth s) _) (hk.cont.comp hflow).measurable (fun j => by
        simp only [gradX_shift]
        exact ((hk.cont_grad j).comp hflow).measurable)
    refine ⟨h1.1, fun j x v => ?_⟩
    rw [h1.2]
    simp only [gradX_shift]
  have hsign : ∀ r : ℝ, |(if r ≤ t then 1 else -1 : ℝ)| = 1 := fun r => by split_ifs <;> simp
  have hfun : ∀ r, flightInt κ t k r = fun x v => (if r ≤ t then 1 else -1 : ℝ) *
      ∫ s in Ι r t, k s (x + ((s - r) / κ) • v) v := fun r =>
    funext fun x => funext fun v => flightInt_eq κ t k r x v
  have hgrad : ∀ r j x v, gradX (flightInt κ t k r) j x v =
      flightInt κ t (fun s => gradX (k s) j) r x v := fun r j x v => by
    rw [hfun, gradX_const_mul (hshift r).1.contDiff, (hshift r).2, flightInt_eq]
  refine ⟨hm', continuous_flightInt hk.cont, fun j => ?_, fun r => ?_⟩
  · simp only [hgrad]
    exact continuous_flightInt (hk.cont_grad j)
  · have h2 := growth_const_mul (hshift r).1 (if r ≤ t then 1 else -1 : ℝ)
    rw [hsign, one_mul, ← hfun] at h2
    exact growth_mono h2 le_rfl (hmm r)

lemma const_mul_family (hh : GrowthFamily b m h) (c : ℝ) :
    GrowthFamily b (fun s => |c| * m s) (fun s x v => c * h s x v) := by
  refine ⟨continuous_const.mul hh.contm, continuous_const.mul hh.cont, fun j => ?_,
    fun s => growth_const_mul (hh.growth s) c⟩
  simp only [fun s => gradX_const_mul (hh.growth s).contDiff c j]
  exact continuous_const.mul (hh.cont_grad j)

lemma family_congr {b' : ℝ} {m' : ℝ → ℝ} (hh : GrowthFamily b m h) (hb : b = b')
    (hm : ∀ s, m s = m' s) : GrowthFamily b' m' h := by
  subst hb
  rwa [show m = m' from funext hm] at hh

end Families

/-! ### The terms of the series -/

/-- The terms of the series, for all real times. -/
noncomputable def mildU (κ : ℝ) (F : ℝ → Vec3 → Vec3 → ℝ) (t : ℝ) (f : Vec3 → Vec3 → ℝ) :
    ℕ → ℝ → Vec3 → Vec3 → ℝ
  | 0 => fun r x v => f (x + ((t - r) / κ) • v) v
  | n + 1 => fun r x v => (κ ^ 2)⁻¹ *
      flightInt κ t (fun s => adjointCollision (F s) (mildU κ F t f n s)) r x v

lemma integral_pow_step (c t r : ℝ) (k : ℕ) :
    ∫ s in Ι r t, c * |s - t| ^ k = c * (|r - t| ^ (k + 1) / (k + 1)) := by
  rw [integral_const_mul, uIoc_comm, integral_pow_abs_sub_uIoc]

lemma mildU_zero_family {κ t b C : ℝ} {F : ℝ → Vec3 → Vec3 → ℝ} {f : Vec3 → Vec3 → ℝ}
    (hf : HasGaussianGrowth b C f) : GrowthFamily b (fun _ => C) (mildU κ F t f 0) := by
  have hflow : Continuous fun q : ℝ × Vec3 × Vec3 =>
      (q.2.1 + ((t - q.1) / κ) • q.2.2, q.2.2) := by fun_prop
  refine ⟨continuous_const, hf.continuous.comp hflow, fun j => ?_, fun s => growth_shift hf _⟩
  have h1 : (fun q : ℝ × Vec3 × Vec3 => gradX (mildU κ F t f 0 q.1) j q.2.1 q.2.2) =
      fun q : ℝ × Vec3 × Vec3 =>
        Function.uncurry (gradX f j) (q.2.1 + ((t - q.1) / κ) • q.2.2, q.2.2) :=
    funext fun q => gradX_shift f _ j q.2.1 q.2.2
  rw [h1]
  exact (hf.continuous_grad j).comp hflow

/-- The factor of one collision together with one time integral. -/
noncomputable def stepConst (κ C₀ A Δ : ℝ) : ℝ :=
  2 * (κ ^ 2)⁻¹ * (C₀ * A * (1 + (Real.sqrt Δ)⁻¹))

lemma mildU_family {κ t b C C₀ A Δ : ℝ} {F : ℝ → Vec3 → Vec3 → ℝ} {f : Vec3 → Vec3 → ℝ}
    (hstep : CollisionStep C₀) (hF : BackgroundFlow A F) (hf : HasGaussianGrowth b C f)
    (hb : 0 ≤ b) (hΔ : 0 < Δ) {N : ℕ} (hN : b + N * Δ < 1 / 8) :
    ∀ k ≤ N, GrowthFamily (b + k * Δ)
      (fun r => C * (stepConst κ C₀ A Δ ^ k * |r - t| ^ k / k.factorial)) (mildU κ F t f k) := by
  intro k
  induction k with
  | zero =>
      intro _
      exact family_congr (mildU_zero_family hf) (by simp) fun s => by simp
  | succ k ih =>
      intro hk
      have hkN : ((k : ℝ) + 1) * Δ ≤ N * Δ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hΔ.le
      have hbk : 0 ≤ b + k * Δ := by positivity
      have h1 := collision_family hstep hF (ih (by omega)) hbk hΔ (by linarith)
      set D : ℝ := C₀ * A * (1 + (Real.sqrt Δ)⁻¹) with hD
      set K : ℝ := stepConst κ C₀ A Δ with hK
      have h2 : GrowthFamily (b + k * Δ + Δ)
          (fun r => 2 * (D * C * (K ^ k / k.factorial) * (|r - t| ^ (k + 1) / (k + 1))))
          (flightInt κ t fun s => adjointCollision (F s) (mildU κ F t f k s)) := by
        refine flight_family h1 (by fun_prop) fun r => le_of_eq ?_
        rw [← integral_pow_step]
        congr 2
        funext s
        ring
      refine family_congr (const_mul_family h2 (κ ^ 2)⁻¹) (by push_cast; ring) fun r => ?_
      have h3 : ((k : ℝ) + 1) ≠ 0 := by positivity
      have h4 : (k.factorial : ℝ) ≠ 0 := by positivity
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (κ ^ 2)⁻¹), pow_succ K k,
        show K = 2 * (κ ^ 2)⁻¹ * D from rfl, Nat.factorial_succ]
      push_cast
      field_simp

/-- The growth constant of the `n`-th term when the exponent loss `d` is shared equally. -/
noncomputable def termConst (C K d : ℝ) (n : ℕ) : ℝ :=
  C * (K ^ n / (n.factorial : ℝ) * (1 + Real.sqrt ((n : ℝ) / d)) ^ n)

lemma termConst_nonneg {C K : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) (d : ℝ) (n : ℕ) :
    0 ≤ termConst C K d n := by
  unfold termConst
  positivity

lemma summable_termConst {C K S d : ℝ} (hK : 0 ≤ K) (hS : 0 < S) (hd : 0 < d) (hd8 : d < 1 / 8) :
    Summable (termConst C (K * S) d) :=
  ((H4.mild_collision_step_gaussian_bound_and_series.2 hK hS hd hd8).1).mul_left C

/-- Every term belongs to a family with an exponent of at most `b + d`, and at times `r` with
`|r - t| ≤ S` its growth constant is `termConst`. -/
lemma mildU_term {κ t b C C₀ A d S : ℝ} {F : ℝ → Vec3 → Vec3 → ℝ} {f : Vec3 → Vec3 → ℝ}
    (hC₀ : 0 ≤ C₀) (hstep : CollisionStep C₀) (hF : BackgroundFlow A F)
    (hf : HasGaussianGrowth b C f) (hb : 0 ≤ b) (hd : 0 < d) (hbd : b + d < 1 / 8) (n : ℕ) :
    ∃ (b' : ℝ) (m : ℝ → ℝ), 0 ≤ b' ∧ b' ≤ b + d ∧ GrowthFamily b' m (mildU κ F t f n) ∧
      ∀ r, |r - t| ≤ S → m r ≤ termConst C (2 * (κ ^ 2)⁻¹ * (C₀ * A) * S) d n := by
  have hC := growth_nonneg hf
  have hA := (hF.at_time 0).hA
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨b, fun _ => C, hb, by linarith, mildU_zero_family hf, fun r _ => by simp [termConst]⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hΔ : 0 < d / n := by positivity
  have hnd : (n : ℝ) * (d / n) = d := by field_simp
  have hroot : (Real.sqrt (d / n))⁻¹ = Real.sqrt (n / d) := by rw [← Real.sqrt_inv, inv_div]
  have hfam := mildU_family (κ := κ) (t := t) hstep hF hf hb hΔ (N := n) (by rw [hnd]; exact hbd)
    n le_rfl
  refine ⟨_, _, by rw [hnd]; linarith, by rw [hnd], hfam, fun r hr => ?_⟩
  unfold termConst stepConst
  rw [hroot]
  refine mul_le_mul_of_nonneg_left ?_ hC
  have hpow : |r - t| ^ n ≤ S ^ n := pow_le_pow_left₀ (abs_nonneg _) hr n
  calc _ ≤ (2 * (κ ^ 2)⁻¹ * (C₀ * A * (1 + Real.sqrt (n / d)))) ^ n * S ^ n / n.factorial := by
        gcongr
    _ = _ := by
        rw [← mul_pow, div_mul_eq_mul_div, ← mul_pow]
        congr 2
        ring

/-! ### The background and the comparison of the two series -/

lemma gradX_background {κ : ℝ} {g : Vec3 → Vec3 → ℝ} (hg : ∀ v, ContDiff ℝ 1 fun x : Vec3 => g x v)
    (j : Fin 3) (x v : Vec3) :
    gradX (fun x v => unitMaxwellian v + κ * halfMaxwellian v * g x v) j x v =
      κ * halfMaxwellian v * gradX g j x v := by
  unfold gradX
  rw [fderiv_const_add, fderiv_const_mul (((hg v).differentiable one_ne_zero) x)]
  rfl

/-- The time `s` moved into `[0, T]`. -/
noncomputable def clampTime (T s : ℝ) : ℝ := max 0 (min s T)

lemma clampTime_mem {T : ℝ} (hT : 0 ≤ T) (s : ℝ) : clampTime T s ∈ Icc (0 : ℝ) T :=
  ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩

lemma clampTime_of_mem {T s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) : clampTime T s = s := by
  unfold clampTime
  rw [min_eq_left hs.2, max_eq_right hs.1]

lemma le_of_one_add_nrm_pow {G y : ℝ} {v : Vec3} (h : (1 + norm3 v) ^ 4 * |y| ≤ G) : |y| ≤ G := by
  have h1 : (1 : ℝ) ≤ (1 + norm3 v) ^ 4 := one_le_pow₀ (by linarith [nrm_nonneg v])
  nlinarith [abs_nonneg y]

lemma exists_backgroundFlow {T G C_F κ : ℝ} (hT : 0 ≤ T) (hκ : 0 < κ)
    {F g : ℝ → Vec3 → Vec3 → ℝ} (hBG : IsTheorem41Background T G C_F κ F g) :
    ∃ (A : ℝ) (F' : ℝ → Vec3 → Vec3 → ℝ), BackgroundFlow A F' ∧ ∀ s ∈ Icc (0 : ℝ) T, F s = F' s := by
  obtain ⟨hform, -, hbd, hgc, hgd, hgg, hG, hGg⟩ := hBG
  have hcl := clampTime_mem hT
  have hcc : Continuous (clampTime T) := by
    unfold clampTime
    fun_prop
  have hfun : ∀ s, F (clampTime T s) = fun x v =>
      unitMaxwellian v + κ * halfMaxwellian v * g (clampTime T s) x v := fun s =>
    funext fun x => funext fun v => hform _ (hcl s) x v
  have hgr : ∀ s j x v, gradX (F (clampTime T s)) j x v =
      κ * halfMaxwellian v * gradX (g (clampTime T s)) j x v := fun s j x v => by
    rw [hfun]
    exact gradX_background (hgd _) j x v
  have hflow : Continuous fun q : ℝ × Vec3 × Vec3 => (clampTime T q.1, q.2.1, q.2.2) := by fun_prop
  have hM : Continuous fun q : ℝ × Vec3 × Vec3 => unitMaxwellian q.2.2 :=
    Spaces.continuous_unitMaxwellian.comp (by fun_prop)
  have hϖ : Continuous fun q : ℝ × Vec3 × Vec3 => halfMaxwellian q.2.2 :=
    Spaces.continuous_halfMaxwellian.comp (by fun_prop)
  have hc : Continuous fun q : ℝ × Vec3 × Vec3 => F (clampTime T q.1) q.2.1 q.2.2 := by
    simp only [hfun]
    exact hM.add ((continuous_const.mul hϖ).mul (hgc.comp hflow))
  have hcg : ∀ j, Continuous fun q : ℝ × Vec3 × Vec3 =>
      gradX (F (clampTime T q.1)) j q.2.1 q.2.2 := fun j => by
    simp only [hgr]
    exact (continuous_const.mul hϖ).mul ((hgg j).comp hflow)
  refine ⟨|C_F| + κ * |G|, fun s => F (clampTime T s), ⟨hc, hcg, fun s => ?_⟩,
    fun s hs => by simp only [clampTime_of_mem hs]⟩
  have hslice : Continuous fun q : Vec3 × Vec3 => (s, q.1, q.2) := by fun_prop
  refine ⟨by positivity, hc.comp hslice, fun v => ?_, fun j => (hcg j).comp hslice, fun x v => ?_,
    fun j x v => ?_⟩
  · rw [hfun]
    exact contDiff_const.add (contDiff_const.mul (hgd _ v))
  · have h1 := hbd _ (hcl s) x v
    have h2 := (Spaces.halfMaxwellian_pos v).le
    rw [abs_of_nonneg h1.1]
    refine h1.2.trans (mul_le_mul_of_nonneg_right ?_ h2)
    exact (le_abs_self _).trans (le_add_of_nonneg_right (by positivity))
  · have h1 := (le_of_one_add_nrm_pow (hGg _ (hcl s) j x v)).trans (le_abs_self G)
    have h2 := (Spaces.halfMaxwellian_pos v).le
    rw [hgr, abs_mul, abs_of_nonneg (mul_nonneg hκ.le h2)]
    calc κ * halfMaxwellian v * |gradX (g (clampTime T s)) j x v|
        ≤ κ * halfMaxwellian v * |G| := mul_le_mul_of_nonneg_left h1 (mul_nonneg hκ.le h2)
      _ = κ * |G| * halfMaxwellian v := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg _)) h2

lemma mildTerm_eq_mildU {κ t : ℝ} {F F' : ℝ → Vec3 → Vec3 → ℝ} {f : Vec3 → Vec3 → ℝ}
    (hFF : ∀ s ∈ Icc (0 : ℝ) t, F s = F' s) (n : ℕ) :
    ∀ r ∈ Icc (0 : ℝ) t, mildTerm κ F t f n r = mildU κ F' t f n r := by
  induction n with
  | zero => exact fun r _ => rfl
  | succ n ih =>
      intro r hr
      funext x v
      simp only [mildTerm, mildU, flightInt]
      rw [intervalIntegral.integral_of_le hr.2, ← integral_Icc_eq_integral_Ioc]
      congr 1
      refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
      have hs' : s ∈ Icc (0 : ℝ) t := ⟨hr.1.trans hs.1, hs.2⟩
      rw [hFF s hs', ih s hs']

end HardSphereFluctuations.Lemma62.MildEvolution.MildEstimatesAux
