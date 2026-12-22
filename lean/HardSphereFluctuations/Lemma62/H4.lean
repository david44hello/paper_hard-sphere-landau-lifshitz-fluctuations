-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.AdjointCommon
import HardSphereFluctuations.Proofs.CarlemanCollisionIdentity
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

@[expose] public section

/-!
One collision step of the mild series with a Gaussian loss, summability of the series, and the variance bound (6.9b)
for a continuous variance, including `t = 0`.
-/

namespace HardSphereFluctuations.Lemma62.H4

open scoped BigOperators
open MeasureTheory Set HardSphereFluctuations.Lemma62

/-! ### Elementary bounds in velocity space -/

private lemma normSq3_nonneg_h4 (v : Vec3) : 0 ≤ normSq3 v := by
  unfold normSq3 dot3
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

private lemma norm3_nonneg_h4 (v : Vec3) : 0 ≤ norm3 v := Real.sqrt_nonneg _

private lemma norm3_sq_h4 (v : Vec3) : norm3 v ^ 2 = normSq3 v :=
  Real.sq_sqrt (normSq3_nonneg_h4 v)

private lemma continuous_normSq3_h4 : Continuous normSq3 := by
  unfold normSq3 dot3
  fun_prop

private lemma continuous_norm3_h4 : Continuous norm3 :=
  Real.continuous_sqrt.comp continuous_normSq3_h4

/-- Points of `UnitSphere3` have unit Euclidean norm. -/
private lemma normSq3_sphere_h4 (ω : UnitSphere3) : normSq3 (WithLp.ofLp ω.1) = 1 := by
  have h1 : ‖ω.1‖ = 1 := mem_sphere_zero_iff_norm.mp ω.2
  have h2 : ‖ω.1‖ ^ 2 = 1 := by rw [h1]; norm_num
  rw [EuclideanSpace.norm_sq_eq] at h2
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at h2
  simp only [normSq3, dot3, Fin.sum_univ_three]
  linarith

/-- Elastic energy conservation `|v'|² + |v_*'|² = |v|² + |v_*|²`. -/
private lemma energy_conservation_h4 (v w ω : Vec3) (hω : normSq3 ω = 1) :
    normSq3 (postCollisionV v w ω) + normSq3 (postCollisionVStar v w ω) =
      normSq3 v + normSq3 w := by
  simp only [normSq3, dot3, postCollisionV, postCollisionVStar, sub3, Fin.sum_univ_three] at hω ⊢
  linear_combination
    2 * ((v 0 - w 0) * ω 0 + (v 1 - w 1) * ω 1 + (v 2 - w 2) * ω 2) ^ 2 * hω

/-- Relative speed bound `|v - w| ≤ 2 (1 + |v|) (1 + |w|)`. -/
private lemma norm3_sub_le_h4 (v w : Vec3) :
    norm3 (sub3 v w) ≤ 2 * ((1 + norm3 v) * (1 + norm3 w)) := by
  have hv := norm3_nonneg_h4 v
  have hw := norm3_nonneg_h4 w
  have hsq : normSq3 (sub3 v w) ≤ 2 * normSq3 v + 2 * normSq3 w := by
    simp only [normSq3, dot3, sub3, Fin.sum_univ_three]
    nlinarith [sq_nonneg (v 0 + w 0), sq_nonneg (v 1 + w 1), sq_nonneg (v 2 + w 2)]
  have hvw := mul_nonneg hv hw
  have hle : norm3 (sub3 v w) ≤ 2 * (norm3 v + norm3 w) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [norm3_sq_h4 v, norm3_sq_h4 w, sq_nonneg (norm3 v), sq_nonneg (norm3 w)]
  nlinarith

/-- Gaussian absorption of one speed factor: `(1 + r) e^{-d r²} ≤ 1 + (2 d)^{-1/2}`. -/
private lemma one_add_mul_exp_le_h4 {d : ℝ} (hd : 0 < d) (r : ℝ) :
    (1 + r) * Real.exp (-(d * r ^ 2)) ≤ 1 + (2 * d) ^ (-(1 : ℝ) / 2) := by
  have h2d : 0 < 2 * d := by positivity
  have hs : 0 < Real.sqrt (2 * d) := Real.sqrt_pos.mpr h2d
  have hpow : (2 * d) ^ (-(1 : ℝ) / 2) = (Real.sqrt (2 * d))⁻¹ := by
    rw [neg_div, Real.rpow_neg h2d.le, Real.sqrt_eq_rpow]
  have hexp1 : Real.exp (-(d * r ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by
    have := mul_nonneg hd.le (sq_nonneg r)
    linarith)
  have hkey : Real.sqrt (2 * d) * r ≤ Real.exp (d * r ^ 2) := by
    refine le_of_sq_le_sq ?_ (Real.exp_pos _).le
    rw [mul_pow, Real.sq_sqrt h2d.le, ← Real.exp_nat_mul]
    have := Real.add_one_le_exp (((2 : ℕ) : ℝ) * (d * r ^ 2))
    push_cast at this ⊢
    linarith
  have hr2 : r * Real.exp (-(d * r ^ 2)) ≤ (Real.sqrt (2 * d))⁻¹ := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), inv_mul_eq_div,
      le_div_iff₀ hs]
    linarith
  rw [hpow, add_mul, one_mul]
  exact add_le_add hexp1 hr2

private lemma integrable_gaussian_h4 {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : Vec3 => Real.exp (-(c * normSq3 x))) volume := by
  have h1D : Integrable (fun u : ℝ => Real.exp (-(c * u ^ 2))) volume := by
    simpa [neg_mul] using integrable_exp_neg_mul_sq hc
  have hprod := Integrable.fintype_prod (f := fun (_ : Fin 3) (u : ℝ) => Real.exp (-(c * u ^ 2)))
    (fun _ => h1D)
  refine hprod.congr (ae_of_all _ fun x => ?_)
  simp only [normSq3, dot3, Fin.prod_univ_three, Fin.sum_univ_three]
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- Integrability of the speed-weighted Gaussian `(1 + |w|) e^{-|w|²/8}`. -/
private lemma integrable_speed_gaussian_h4 :
    Integrable (fun w : Vec3 => (1 + norm3 w) * Real.exp (-(normSq3 w / 8))) volume := by
  have hdom := (integrable_gaussian_h4 (c := 1 / 16) (by norm_num)).const_mul
    (1 + (2 * (1 / 16 : ℝ)) ^ (-(1 : ℝ) / 2))
  have hcont : Continuous (fun w : Vec3 => (1 + norm3 w) * Real.exp (-(normSq3 w / 8))) :=
    (continuous_const.add continuous_norm3_h4).mul
      (Real.continuous_exp.comp (continuous_normSq3_h4.div_const 8).neg)
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun w => ?_)
  have hw := norm3_nonneg_h4 w
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith) (Real.exp_pos _).le)]
  have hsplit : Real.exp (-(normSq3 w / 8)) =
      Real.exp (-(1 / 16 * norm3 w ^ 2)) * Real.exp (-(1 / 16 * normSq3 w)) := by
    rw [← Real.exp_add, norm3_sq_h4]
    congr 1
    ring
  rw [hsplit, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (one_add_mul_exp_le_h4 (by norm_num) (norm3 w)) (Real.exp_pos _).le

private lemma halfMaxwellian_eq_h4 (w : Vec3) :
    halfMaxwellian w =
      Real.sqrt ((2 * Real.pi) ^ (-(3 : ℝ) / 2)) * Real.exp (-(normSq3 w / 4)) := by
  have hexp : Real.exp (-(normSq3 w) / 2) = Real.exp (-(normSq3 w / 4)) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  unfold halfMaxwellian unitMaxwellian
  rw [Real.sqrt_mul (by positivity), hexp, Real.sqrt_sq (Real.exp_pos _).le]

/-- The hard-sphere kernel is integrable in the scattering direction. -/
private lemma integrable_kernel_h4 (v w : Vec3) :
    Integrable (fun ω : UnitSphere3 => collisionKernelB v w (WithLp.ofLp ω.1)) sphereMeasure3 := by
  by_cases hzero : norm3 (sub3 v w) = 0
  · have hcoord : ∀ i : Fin 3, sub3 v w i = 0 := by
      have hsq : normSq3 (sub3 v w) = 0 := by rw [← norm3_sq_h4, hzero]; norm_num
      unfold normSq3 dot3 at hsq
      intro i
      exact mul_self_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg _).mp hsq i
          (Finset.mem_univ i))
    have hfun : (fun ω : UnitSphere3 => collisionKernelB v w (WithLp.ofLp ω.1)) = fun _ => 0 := by
      funext ω
      simp [collisionKernelB, dot3, hcoord]
    rw [hfun]
    exact integrable_zero _ _ _
  · by_contra hnot
    have hint := HardSphereFluctuations.Proofs.sphere_pos_dot_integral (sub3 v w)
    have hundef := integral_undef hnot
    unfold collisionKernelB at hundef
    rw [hundef] at hint
    exact (mul_ne_zero Real.pi_pos.ne' hzero) hint.symm

/-- Pointwise Gaussian bound on the collision pair difference. -/
private lemma abs_pairDiff_le_h4 {a M_h : ℝ} (ha : 0 ≤ a) (hM : 0 ≤ M_h) {h : Vec3 → ℝ}
    (hh : ∀ v : Vec3, |h v| ≤ M_h * Real.exp (a * normSq3 v)) (v w ω : Vec3)
    (hω : normSq3 ω = 1) :
    |pairDiff h v w ω| ≤ 4 * (M_h * (Real.exp (a * normSq3 v) * Real.exp (a * normSq3 w))) := by
  have hE := energy_conservation_h4 v w ω hω
  have hterm : ∀ u : Vec3, normSq3 u ≤ normSq3 v + normSq3 w →
      |h u| ≤ M_h * (Real.exp (a * normSq3 v) * Real.exp (a * normSq3 w)) := by
    intro u hu
    refine (hh u).trans (mul_le_mul_of_nonneg_left ?_ hM)
    rw [← Real.exp_add, ← mul_add]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu ha)
  have h1 := abs_le.mp (hterm (postCollisionV v w ω)
    (by linarith [normSq3_nonneg_h4 (postCollisionVStar v w ω)]))
  have h2 := abs_le.mp (hterm (postCollisionVStar v w ω)
    (by linarith [normSq3_nonneg_h4 (postCollisionV v w ω)]))
  have h3 := abs_le.mp (hterm v (by linarith [normSq3_nonneg_h4 w]))
  have h4 := abs_le.mp (hterm w (by linarith [normSq3_nonneg_h4 v]))
  unfold pairDiff
  exact abs_le.mpr ⟨by linarith [h1.1, h2.1, h3.2, h4.2], by linarith [h1.2, h2.2, h3.1, h4.1]⟩

/-- Bound on the inner (scattering-direction) integral of the adjoint collision operator. -/
private lemma inner_collision_bound_h4 {a C_F M_h : ℝ} (ha : 0 ≤ a) (ha8 : a ≤ 1 / 8)
    (hCF : 0 ≤ C_F) (hM : 0 ≤ M_h) {F h : Vec3 → ℝ}
    (hF : ∀ v : Vec3, |F v| ≤ C_F * halfMaxwellian v)
    (hh : ∀ v : Vec3, |h v| ≤ M_h * Real.exp (a * normSq3 v)) (v w : Vec3) :
    ‖∫ ω : UnitSphere3, collisionKernelB v w (WithLp.ofLp ω.1) * F w *
        pairDiff h v w (WithLp.ofLp ω.1) ∂sphereMeasure3‖ ≤
      (8 * Real.pi * Real.sqrt ((2 * Real.pi) ^ (-(3 : ℝ) / 2)) * C_F * M_h *
        Real.exp (a * normSq3 v) * (1 + norm3 v)) *
        ((1 + norm3 w) * Real.exp (-(normSq3 w / 8))) := by
  set c0 : ℝ := Real.sqrt ((2 * Real.pi) ^ (-(3 : ℝ) / 2)) with hc0
  have hc0n : 0 ≤ c0 := Real.sqrt_nonneg _
  have hv := norm3_nonneg_h4 v
  have hw := norm3_nonneg_h4 w
  set K : ℝ := (C_F * halfMaxwellian w) *
    (4 * (M_h * (Real.exp (a * normSq3 v) * Real.exp (a * normSq3 w)))) with hK
  have hhalf : 0 ≤ halfMaxwellian w := Real.sqrt_nonneg _
  have hKn : 0 ≤ K := by positivity
  have hstep : ‖∫ ω : UnitSphere3, collisionKernelB v w (WithLp.ofLp ω.1) * F w *
      pairDiff h v w (WithLp.ofLp ω.1) ∂sphereMeasure3‖ ≤
      ∫ ω : UnitSphere3, collisionKernelB v w (WithLp.ofLp ω.1) * K ∂sphereMeasure3 := by
    refine norm_integral_le_of_norm_le ((integrable_kernel_h4 v w).mul_const K)
      (ae_of_all _ fun ω => ?_)
    have hB : 0 ≤ collisionKernelB v w (WithLp.ofLp ω.1) := le_max_left 0 _
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hB, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hF w) (abs_pairDiff_le_h4 ha hM hh v w _ (normSq3_sphere_h4 ω))
        (abs_nonneg _) (mul_nonneg hCF hhalf)) hB
  have hval : ∫ ω : UnitSphere3, collisionKernelB v w (WithLp.ofLp ω.1) * K ∂sphereMeasure3 =
      Real.pi * norm3 (sub3 v w) * K := by
    rw [integral_mul_const]
    congr 1
    exact HardSphereFluctuations.Proofs.sphere_pos_dot_integral (sub3 v w)
  have hgauss : Real.exp (-(normSq3 w / 4)) * Real.exp (a * normSq3 w) ≤
      Real.exp (-(normSq3 w / 8)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    nlinarith [mul_le_mul_of_nonneg_right ha8 (normSq3_nonneg_h4 w)]
  have hKle : K ≤ 4 * c0 * C_F * M_h * Real.exp (a * normSq3 v) *
      Real.exp (-(normSq3 w / 8)) := by
    have hrew : K = 4 * c0 * C_F * M_h * Real.exp (a * normSq3 v) *
        (Real.exp (-(normSq3 w / 4)) * Real.exp (a * normSq3 w)) := by
      rw [hK, halfMaxwellian_eq_h4, ← hc0]
      ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_left hgauss (by positivity)
  calc _ ≤ Real.pi * norm3 (sub3 v w) * K := hstep.trans hval.le
    _ ≤ Real.pi * (2 * ((1 + norm3 v) * (1 + norm3 w))) *
        (4 * c0 * C_F * M_h * Real.exp (a * normSq3 v) * Real.exp (-(normSq3 w / 8))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (norm3_sub_le_h4 v w) Real.pi_pos.le) hKle hKn
        (by positivity)
    _ = _ := by ring

/-! ### Summability of the mild series -/

private lemma mild_term_le_h4 {K b : ℝ} (hK : 0 ≤ K) {n : ℕ} (hn : 0 < n) :
    K ^ n / (n.factorial : ℝ) * (1 + Real.sqrt ((n : ℝ) / b)) ^ n ≤
      (K * Real.exp 1 * ((1 + Real.sqrt ((n : ℝ) / b)) / n)) ^ n := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hfact : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr n.factorial_pos
  have hpow : (0 : ℝ) < (n : ℝ) ^ n := pow_pos hnR n
  have hexp : (n : ℝ) ^ n / (n.factorial : ℝ) ≤ Real.exp 1 ^ n := by
    have := Real.pow_div_factorial_le_exp (n : ℝ) hnR.le n
    rwa [← Real.exp_nat_mul, mul_one]
  have hinv : 1 / (n.factorial : ℝ) ≤ Real.exp 1 ^ n / (n : ℝ) ^ n := by
    rw [le_div_iff₀ hpow]
    calc 1 / (n.factorial : ℝ) * (n : ℝ) ^ n = (n : ℝ) ^ n / (n.factorial : ℝ) := by ring
      _ ≤ _ := hexp
  have hs : 0 ≤ 1 + Real.sqrt ((n : ℝ) / b) := by positivity
  calc K ^ n / (n.factorial : ℝ) * (1 + Real.sqrt ((n : ℝ) / b)) ^ n
      = (K ^ n * (1 + Real.sqrt ((n : ℝ) / b)) ^ n) * (1 / (n.factorial : ℝ)) := by ring
    _ ≤ (K ^ n * (1 + Real.sqrt ((n : ℝ) / b)) ^ n) * (Real.exp 1 ^ n / (n : ℝ) ^ n) :=
      mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = _ := by rw [mul_pow, mul_pow, div_pow]; ring

private lemma mild_ratio_tendsto_h4 (K b : ℝ) :
    Filter.Tendsto (fun n : ℕ => K * Real.exp 1 * ((1 + Real.sqrt ((n : ℝ) / b)) / n))
      Filter.atTop (nhds 0) := by
  have hcast : Filter.Tendsto (fun n : ℕ => (n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have h1 : Filter.Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hcast
  have h2 : Filter.Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hcast)
  have h3 : Filter.Tendsto
      (fun n : ℕ => K * Real.exp 1 * ((n : ℝ)⁻¹ + (Real.sqrt b)⁻¹ * (Real.sqrt (n : ℝ))⁻¹))
      Filter.atTop (nhds 0) := by
    simpa using (h1.add (h2.const_mul (Real.sqrt b)⁻¹)).const_mul (K * Real.exp 1)
  refine h3.congr fun n => ?_
  have hdiv : Real.sqrt (n : ℝ) / n = (Real.sqrt (n : ℝ))⁻¹ := Real.sqrt_div_self
  rw [Real.sqrt_div (Nat.cast_nonneg n), ← hdiv]
  ring

private lemma mild_series_summable_h4 {K b : ℝ} (hK : 0 ≤ K) :
    Summable (fun n : ℕ =>
      K ^ n / (n.factorial : ℝ) * (1 + Real.sqrt ((n : ℝ) / b)) ^ n) := by
  refine Summable.of_norm_bounded_eventually_nat (g := fun n : ℕ => (1 / 2 : ℝ) ^ n)
    summable_geometric_two ?_
  filter_upwards [(mild_ratio_tendsto_h4 K b).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    Filter.eventually_gt_atTop 0] with n hsmall hn
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact (mild_term_le_h4 hK hn).trans (pow_le_pow_left₀ (by positivity) hsmall.le n)

-- the hypothesis `hDiff` binds an index `j` that it does not use
set_option linter.unusedVariables false in
/-- Free transport preserves `e^{-a |v|²} ‖h(·, v)‖_{H^1_x}` for every `v` and every `a`. -/
theorem transport_isometric_gaussian_H1x_norm
    (κ τ a : ℝ) (h : Vec3 → Vec3 → ℝ)
    (hDiff : ∀ j : Fin 3, ∀ x v : Vec3,
      DifferentiableAt ℝ (fun y : Vec3 => h y v) (x - (τ / κ) • v)) (v : Vec3) :
    Real.exp (-(a * normSq3 v)) *
      Real.sqrt ((∫ x : Vec3, (transportConj κ τ h x v) ^ 2) +
        ∑ j : Fin 3, ∫ x : Vec3, (gradX (transportConj κ τ h) j x v) ^ 2) =
    Real.exp (-(a * normSq3 v)) *
      Real.sqrt ((∫ x : Vec3, (h x v) ^ 2) +
        ∑ j : Fin 3, ∫ x : Vec3, (gradX h j x v) ^ 2) := by
  have hbase : ∫ x : Vec3, (transportConj κ τ h x v) ^ 2 = ∫ x : Vec3, (h x v) ^ 2 :=
    integral_sub_right_eq_self (fun y : Vec3 => (h y v) ^ 2) ((τ / κ) • v)
  have hgrad : ∀ j : Fin 3, ∫ x : Vec3, (gradX (transportConj κ τ h) j x v) ^ 2 =
      ∫ x : Vec3, (gradX h j x v) ^ 2 := by
    intro j
    have hpt : ∀ x : Vec3,
        gradX (transportConj κ τ h) j x v = gradX h j (x - (τ / κ) • v) v := by
      intro x
      have hcomp := (hDiff j x v).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const ((τ / κ) • v))
      have hfd : fderiv ℝ (fun y : Vec3 => transportConj κ τ h y v) x =
          fderiv ℝ (fun y : Vec3 => h y v) (x - (τ / κ) • v) := by
        have hfd' := hcomp.fderiv
        rw [ContinuousLinearMap.comp_id] at hfd'
        exact hfd'
      unfold gradX
      rw [hfd]
    simp only [hpt]
    exact integral_sub_right_eq_self (fun y : Vec3 => (gradX h j y v) ^ 2) ((τ / κ) • v)
  rw [hbase, Finset.sum_congr rfl fun j _ => hgrad j]

/-- One collision step with a Gaussian loss `Δa > 0`, `a + Δa < 1/8`. If `|F(v)| ≤ C_F ϖ(v)` and
`|h(v)| ≤ M_h e^{a |v|²}`, then `|∫ B F(v_*) Δh dσ dv_*| ≤ C C_F (1 + (2 Δa)^{-1/2}) M_h e^{(a + Δa)|v|²}`. The second
part is the summability of the mild series with the loss `Δa = b / n` in each step, with a bound uniform in
`s ∈ [0, T]`. -/
theorem mild_collision_step_gaussian_bound_and_series :
    (∃ C : ℝ, 0 < C ∧
      ∀ (a Δa C_F M_h : ℝ), 0 ≤ a → 0 < Δa → a + Δa < 1 / 8 → 0 ≤ C_F → 0 ≤ M_h →
        ∀ (F h : Vec3 → ℝ),
          Measurable F → Measurable h →
          (∀ v : Vec3, |F v| ≤ C_F * halfMaxwellian v) →
          (∀ v : Vec3, |h v| ≤ M_h * Real.exp (a * normSq3 v)) →
          ∀ v : Vec3,
            |∫ vStar : Vec3, ∫ ω : UnitSphere3,
              collisionKernelB v vStar (WithLp.ofLp ω.1) * F vStar *
                pairDiff h v vStar (WithLp.ofLp ω.1) ∂sphereMeasure3| ≤
              C * C_F * (1 + (2 * Δa) ^ (-(1 : ℝ) / 2)) * M_h *
                Real.exp ((a + Δa) * normSq3 v)) ∧
    (∀ {C_κb T b : ℝ}, 0 ≤ C_κb → 0 < T → 0 < b → b < 1 / 8 →
      Summable (fun n : ℕ =>
        (C_κb * T) ^ n / (n.factorial : ℝ) * (1 + Real.sqrt ((n : ℝ) / b)) ^ n) ∧
      ∀ (termNorm : ℕ → ℝ → ℝ) (M₀ : ℝ), 0 ≤ M₀ →
        (∀ n : ℕ, ∀ s ∈ Set.Icc (0 : ℝ) T,
          0 ≤ termNorm n s ∧
          termNorm n s ≤ M₀ * ((C_κb * s) ^ n / (n.factorial : ℝ) * (1 + Real.sqrt ((n : ℝ) / b)) ^ n)) →
        ∃ M_tot : ℝ, 0 ≤ M_tot ∧ ∀ s ∈ Set.Icc (0 : ℝ) T,
          Summable (fun n => termNorm n s) ∧ (∑' n : ℕ, termNorm n s) ≤ M_tot) := by
  refine ⟨?_, ?_⟩
  · -- one collision step
    set c0 : ℝ := Real.sqrt ((2 * Real.pi) ^ (-(3 : ℝ) / 2))
    have hc0 : 0 ≤ c0 := Real.sqrt_nonneg _
    set A : ℝ := ∫ w : Vec3, (1 + norm3 w) * Real.exp (-(normSq3 w / 8))
    have hA : 0 ≤ A := integral_nonneg fun w =>
      mul_nonneg (by linarith [norm3_nonneg_h4 w]) (Real.exp_pos _).le
    have hpi := Real.pi_pos
    refine ⟨8 * Real.pi * c0 * A + 1, by positivity, ?_⟩
    intro a Δa C_F M_h ha hΔ hsum hCF hM F h _ _ hF hh v
    have hv := norm3_nonneg_h4 v
    have hΔpow : 0 ≤ (2 * Δa) ^ (-(1 : ℝ) / 2) := by positivity
    have houter := norm_integral_le_of_norm_le
      (integrable_speed_gaussian_h4.const_mul
        (8 * Real.pi * c0 * C_F * M_h * Real.exp (a * normSq3 v) * (1 + norm3 v)))
      (ae_of_all _ fun w => inner_collision_bound_h4 ha (by linarith) hCF hM hF hh v w)
    rw [integral_const_mul, Real.norm_eq_abs] at houter
    have hspeed : 1 + norm3 v ≤
        (1 + (2 * Δa) ^ (-(1 : ℝ) / 2)) * Real.exp (Δa * normSq3 v) := by
      have habs := one_add_mul_exp_le_h4 hΔ (norm3 v)
      rwa [norm3_sq_h4, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at habs
    have hexp : Real.exp ((a + Δa) * normSq3 v) =
        Real.exp (a * normSq3 v) * Real.exp (Δa * normSq3 v) := by
      rw [← Real.exp_add, add_mul]
    calc _ ≤ (8 * Real.pi * c0 * C_F * M_h * Real.exp (a * normSq3 v) * (1 + norm3 v)) * A :=
        houter
      _ = (8 * Real.pi * c0 * A) * (C_F * M_h * Real.exp (a * normSq3 v)) * (1 + norm3 v) := by
        ring
      _ ≤ (8 * Real.pi * c0 * A + 1) * (C_F * M_h * Real.exp (a * normSq3 v)) *
          ((1 + (2 * Δa) ^ (-(1 : ℝ) / 2)) * Real.exp (Δa * normSq3 v)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hspeed
          (by linarith) (by positivity)
      _ = _ := by rw [hexp]; ring
  · -- summability of the mild series
    intro C_κb T b hC hT _ _
    have hsum := mild_series_summable_h4 (b := b) (mul_nonneg hC hT.le)
    refine ⟨hsum, fun termNorm M₀ hM₀ hterm => ?_⟩
    have hmaj := hsum.mul_left M₀
    refine ⟨∑' n : ℕ, M₀ * ((C_κb * T) ^ n / (n.factorial : ℝ) *
      (1 + Real.sqrt ((n : ℝ) / b)) ^ n), tsum_nonneg fun n => by positivity, fun s hs => ?_⟩
    have hle : ∀ n : ℕ, termNorm n s ≤ M₀ * ((C_κb * T) ^ n / (n.factorial : ℝ) *
        (1 + Real.sqrt ((n : ℝ) / b)) ^ n) := fun n => by
      refine (hterm n s hs).2.trans (mul_le_mul_of_nonneg_left ?_ hM₀)
      have hs0 : 0 ≤ C_κb * s := mul_nonneg hC hs.1
      have hpow : (C_κb * s) ^ n ≤ (C_κb * T) ^ n :=
        pow_le_pow_left₀ hs0 (mul_le_mul_of_nonneg_left hs.2 hC) n
      gcongr
    have hsumS : Summable (fun n => termNorm n s) :=
      Summable.of_nonneg_of_le (fun n => (hterm n s hs).1) hle hmaj
    exact ⟨hsumS, hsumS.tsum_le_tsum hle hmaj⟩

/-- The variance bound (6.9b) for all `t ∈ [0, T]`, with `t = 0` included. Assume that `varAt t` is continuous on `X`
and that on a dense subspace it is the sum of an initial form and a bracket integral, with the bounds that follow from
the energy estimate `(6.8)` and the bracket bound `(6.9a)`. Then `varAt t f ≤ C_var ‖f‖²` for all `f ∈ X`. -/
theorem field_variance_bound_from_mild_cov_and_density
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S_smooth : Submodule ℝ X) (hDense : Dense (S_smooth : Set X))
    (T δ C_0 C_δ C_E C_br κ : ℝ)
    (hT : 0 < T) (hδ : 0 < δ) (hC0 : 0 ≤ C_0) (hCδ : 0 ≤ C_δ)
    (hCE : 0 < C_E) (hCbr : 0 ≤ C_br) (hκ : 0 < κ)
    (varAt : ℝ → X → ℝ)
    (hVarNonneg : ∀ t ∈ Set.Icc 0 T, ∀ f : X, 0 ≤ varAt t f)
    (hVarCont : ∀ t ∈ Set.Icc 0 T, Continuous (varAt t))
    -- the covariance formula on smooth data (with `t = 0`), with `(6.8)` and `(6.9a)`
    (hSmoothBound : ∀ f : S_smooth,
      varAt 0 f ≤ C_0 * C_δ * ‖(f : X)‖ ^ 2 ∧
      ∀ t ∈ Set.Ioc (0 : ℝ) T,
        ∃ (initForm : ℝ) (bracketInt dissInt : ℝ),
          varAt t f = initForm + bracketInt ∧
          initForm ≤ C_0 * C_δ * (C_E * ‖(f : X)‖ ^ 2) ∧
          bracketInt ≤ C_br * (κ ^ 2)⁻¹ * dissInt ∧
          (κ ^ 2)⁻¹ * (δ * dissInt) ≤ C_E * ‖(f : X)‖ ^ 2) :
    let C_var : ℝ := C_0 * C_δ * max 1 C_E + C_br * δ⁻¹ * C_E
    0 ≤ C_var ∧ ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ f : X, varAt t f ≤ C_var * ‖f‖ ^ 2 := by
  -- `hT` and `hVarNonneg` are not needed for the upper bound
  have _ := hT
  have _ := hVarNonneg
  intro C_var
  have hmax1 : (1 : ℝ) ≤ max 1 C_E := le_max_left _ _
  have hmaxE : C_E ≤ max 1 C_E := le_max_right _ _
  have h0δ : 0 ≤ C_0 * C_δ := mul_nonneg hC0 hCδ
  have hbr : 0 ≤ C_br * δ⁻¹ * C_E := by positivity
  have hVar : 0 ≤ C_var := by positivity
  refine ⟨hVar, fun t ht => ?_⟩
  have hsmooth : ∀ f ∈ (S_smooth : Set X), varAt t f ≤ C_var * ‖f‖ ^ 2 := by
    intro f hf
    have hf2 : 0 ≤ ‖f‖ ^ 2 := sq_nonneg _
    obtain ⟨hzero, hpos⟩ := hSmoothBound ⟨f, hf⟩
    rcases ht.1.eq_or_lt with h0 | h0
    · -- Initial time `t = 0`
      rw [← h0]
      refine hzero.trans (mul_le_mul_of_nonneg_right ?_ hf2)
      calc C_0 * C_δ = C_0 * C_δ * 1 := (mul_one _).symm
        _ ≤ C_0 * C_δ * max 1 C_E := mul_le_mul_of_nonneg_left hmax1 h0δ
        _ ≤ C_var := le_add_of_nonneg_right hbr
    · -- Positive times: initial form plus integrated bracket
      obtain ⟨initForm, bracketInt, dissInt, hEq, hInit, hBracket, hDiss⟩ := hpos t ⟨h0, ht.2⟩
      have hb : bracketInt ≤ C_br * δ⁻¹ * (C_E * ‖f‖ ^ 2) := by
        calc bracketInt ≤ C_br * (κ ^ 2)⁻¹ * dissInt := hBracket
          _ = C_br * δ⁻¹ * ((κ ^ 2)⁻¹ * (δ * dissInt)) := by field_simp
          _ ≤ C_br * δ⁻¹ * (C_E * ‖f‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hDiss (by positivity)
      have hi : initForm ≤ C_0 * C_δ * (max 1 C_E * ‖f‖ ^ 2) :=
        hInit.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmaxE hf2) h0δ)
      calc varAt t f = initForm + bracketInt := hEq
        _ ≤ C_0 * C_δ * (max 1 C_E * ‖f‖ ^ 2) + C_br * δ⁻¹ * (C_E * ‖f‖ ^ 2) := add_le_add hi hb
        _ = C_var * ‖f‖ ^ 2 := by simp only [C_var]; ring
  have hclosed : IsClosed {x : X | varAt t x ≤ C_var * ‖x‖ ^ 2} :=
    isClosed_le (hVarCont t ht) (continuous_const.mul (continuous_norm.pow 2))
  intro f
  exact hclosed.closure_subset_iff.mpr hsmooth (hDense f)

end HardSphereFluctuations.Lemma62.H4
