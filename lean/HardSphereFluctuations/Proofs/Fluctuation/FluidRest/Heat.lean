-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Background.SobolevAlgebra

@[expose] public section

/-!
# The heat flow in `H^n(ℝ³)` with its symbol

The flow `S_r` has the symbol `e^{-c |k|² r}`. It is a strongly continuous family of contractions and solves the heat
equation on `H^{n+2}`.
-/

namespace HardSphereFluctuations.Proofs.Fluctuation.FluidRestAux

open scoped BigOperators ENNReal Topology
open MeasureTheory Filter Set
open HardSphereFluctuations.Proofs.Background HardSphereFluctuations.Proofs.Background.SobolevAlgebraAux

/-! ### The heat flow -/

/-- The symbol `e^{-c |k|² r}` for `r ≥ 0`, constant for `r ≤ 0`. -/
noncomputable def heatM (c r : ℝ) (k : Vec3) : ℂ := (Real.exp (-(c * normSq3 k * max r 0)) : ℂ)

lemma heatM_of_nonneg {r : ℝ} (hr : 0 ≤ r) (c : ℝ) (k : Vec3) :
    heatM c r k = (Real.exp (-(c * normSq3 k * r)) : ℂ) := by rw [heatM, max_eq_left hr]

lemma heatM_zero (c : ℝ) (k : Vec3) : heatM c 0 k = 1 := by simp [heatM]

lemma heatM_isMultiplier {c : ℝ} (hc : 0 ≤ c) (r : ℝ) : IsMultiplier (heatM c r) 1 where
  meas := (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
    ((continuous_const.mul continuous_normSq3_sa).mul continuous_const).neg)).measurable
  bound k := by
    rw [heatM, Complex.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (mul_nonneg (mul_nonneg hc (normSq3_nonneg_sa k)) (le_max_right _ _)))
  herm k := by rw [heatM, heatM, normSq3_neg_sa, Complex.conj_ofReal]

/-- The heat flow on `H^n`. -/
noncomputable def heatS {c : ℝ} (hc : 0 ≤ c) (n : ℕ) (r : ℝ) : Hs n →L[ℝ] Hs n :=
  (heatM_isMultiplier hc r).clm n n

section

variable {c : ℝ} (hc : 0 ≤ c) {n : ℕ}

lemma symbol_heatS (r : ℝ) (f : Hs n) :
    (heatS hc n r f).symbol =ᵐ[volume] fun k => heatM c r k * f.symbol k :=
  (heatM_isMultiplier hc r).symbol_clm f

lemma hatFn_clm {m : Vec3 → ℂ} {C : ℝ} (hm : IsMultiplier m C) (f : Hs n) :
    hatFn (hm.clm n n f) =ᵐ[volume] fun k => m k * hatFn f k := by
  filter_upwards [hm.symbol_clm (t := n) f] with k hk
  rw [hatFn, hk, hatFn]
  ring

lemma hatFn_heatS (r : ℝ) (f : Hs n) :
    hatFn (heatS hc n r f) =ᵐ[volume] fun k => heatM c r k * hatFn f k := hatFn_clm _ f

lemma norm_heatS_le (r : ℝ) (f : Hs n) : ‖heatS hc n r f‖ ≤ ‖f‖ :=
  ((heatM_isMultiplier hc r).norm_apply_le f).trans_eq (one_mul _)

lemma heatS_zero (f : Hs n) : heatS hc n 0 f = f := by
  refine symbol_ext ?_
  filter_upwards [symbol_heatS hc 0 f] with k hk
  rw [hk, heatM_zero, one_mul]

lemma continuous_heatM (c : ℝ) (k : Vec3) : Continuous fun r : ℝ => heatM c r k := by
  unfold heatM
  fun_prop

lemma continuous_heatS_left (f : Hs n) : Continuous fun r : ℝ => heatS hc n r f := by
  refine continuous_iff_continuousAt.mpr fun r₀ => ?_
  refine tendsto_sub_nhds_zero_iff.mp ?_
  refine tendsto_zero_of_symbol f (fun r k => heatM c r k - heatM c r₀ k) _ 2 (fun r => ?_)
    (Eventually.of_forall fun r k => ?_) fun k => ?_
  · filter_upwards [symbol_sub (heatS hc n r f) (heatS hc n r₀ f), symbol_heatS hc r f, symbol_heatS hc r₀ f]
      with k h1 h2 h3
    rw [h1, h2, h3, sub_mul]
  · have h1 := (heatM_isMultiplier hc r).bound k
    have h2 := (heatM_isMultiplier hc r₀).bound k
    exact (norm_sub_le _ _).trans (by linarith)
  · exact tendsto_sub_nhds_zero_iff.mpr (continuous_heatM c k).continuousAt

lemma continuous_heatS : Continuous fun q : ℝ × Hs n => heatS hc n q.1 q.2 := by
  refine continuous_prod_of_continuous_lipschitzWith' _ 1 (fun r => ?_) fun f => continuous_heatS_left hc f
  refine LipschitzWith.of_dist_le_mul fun f g => ?_
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, NNReal.coe_one, one_mul]
  exact norm_heatS_le hc r _

end

/-! ### The Laplacian and the time derivative of the flow -/

/-- The inclusion `H^{n+2} → H^n`. -/
noncomputable def inclTwo (n : ℕ) : Hs (n + 1 + 1) →L[ℝ] Hs n := (inclL n).comp (inclL (n + 1))

/-- The Laplacian `H^{n+2} → H^n`. -/
noncomputable def lapL (n : ℕ) : Hs (n + 1 + 1) →L[ℝ] Hs n :=
  ∑ j : Fin 3, (derivL n j).comp (derivL (n + 1) j)

lemma symbol_inclTwo {n : ℕ} (f : Hs (n + 1 + 1)) :
    (inclTwo n f).symbol =ᵐ[volume] fun k => ((wt 1 k ^ 2 : ℝ) : ℂ) * f.symbol k := by
  have h : inclTwo n f = inclL n (inclL (n + 1) f) := rfl
  rw [h]
  filter_upwards [symbol_inclL (inclL (n + 1) f), symbol_inclL f] with k h1 h2
  rw [h1, h2, inclM]
  push_cast
  ring

lemma hatFn_inclTwo {n : ℕ} (f : Hs (n + 1 + 1)) : hatFn (inclTwo n f) =ᵐ[volume] hatFn f :=
  (hatFn_inclL (inclL (n + 1) f)).trans (hatFn_inclL f)

lemma eval_inclTwo {n : ℕ} (f : Hs (n + 1 + 1)) (x : Vec3) : (inclTwo n f).eval x = f.eval x :=
  (eval_inclL (inclL (n + 1) f) x).trans (eval_inclL f x)

lemma lapL_apply {n : ℕ} (f : Hs (n + 1 + 1)) :
    lapL n f = derivL n 0 (derivL (n + 1) 0 f) + derivL n 1 (derivL (n + 1) 1 f) +
      derivL n 2 (derivL (n + 1) 2 f) := by
  simp [lapL, Fin.sum_univ_three]

lemma symbol_lapL {n : ℕ} (f : Hs (n + 1 + 1)) :
    (lapL n f).symbol =ᵐ[volume] fun k => ((-(normSq3 k) * wt 1 k ^ 2 : ℝ) : ℂ) * f.symbol k := by
  rw [lapL_apply]
  filter_upwards [symbol_add (derivL n 0 (derivL (n + 1) 0 f) + derivL n 1 (derivL (n + 1) 1 f))
      (derivL n 2 (derivL (n + 1) 2 f)), symbol_add (derivL n 0 (derivL (n + 1) 0 f)) (derivL n 1 (derivL (n + 1) 1 f)),
    symbol_derivL 0 (derivL (n + 1) 0 f), symbol_derivL 1 (derivL (n + 1) 1 f),
    symbol_derivL 2 (derivL (n + 1) 2 f), symbol_derivL 0 f, symbol_derivL 1 f, symbol_derivL 2 f]
    with k h1 h2 h3 h4 h5 h6 h7 h8
  rw [h1, h2, h3, h4, h5, h6, h7, h8]
  simp only [derivM, normSq3, dot3, Fin.sum_univ_three]
  push_cast
  linear_combination ((k 0 : ℂ) ^ 2 + (k 1 : ℂ) ^ 2 + (k 2 : ℂ) ^ 2) * (wt 1 k : ℂ) ^ 2 * f.symbol k * Complex.I_sq

lemma normSq3_mul_wt_sq_le (k : Vec3) : normSq3 k * wt 1 k ^ 2 ≤ 1 := by
  have h1 : wt 1 k ^ 2 = (1 + normSq3 k)⁻¹ := by
    rw [wt, ← Real.rpow_natCast, ← Real.rpow_mul (one_add_normSq3_pos k).le, ← Real.rpow_neg_one]
    norm_num
  rw [h1, ← div_eq_mul_inv]
  exact div_le_one_of_le₀ (by linarith) (one_add_normSq3_pos k).le

lemma abs_exp_neg_sub_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  have key : ∀ a b : ℝ, 0 ≤ a → a ≤ b → |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := fun a b ha hab => by
    have h1 : Real.exp (-b) = Real.exp (-a) * Real.exp (-(b - a)) := by rw [← Real.exp_add]; congr 1; ring
    have h2 := Real.add_one_le_exp (-(b - a))
    have h3 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h4 : Real.exp (-(b - a)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h5 := Real.exp_pos (-a)
    rw [abs_sub_comm a b, abs_of_nonneg (by linarith : 0 ≤ b - a), abs_of_nonneg (by rw [h1]; nlinarith), h1]
    nlinarith
  rcases le_total a b with h | h
  · exact key a b ha h
  · rw [abs_sub_comm, abs_sub_comm a b]
    exact key b a hb h

/-- The symbol of the difference quotient of the flow minus its limit. -/
noncomputable def heatQ (c r r' : ℝ) (k : Vec3) : ℝ :=
  wt 1 k ^ 2 * ((r' - r)⁻¹ * (Real.exp (-(c * normSq3 k * max r' 0)) - Real.exp (-(c * normSq3 k * max r 0))) +
    c * normSq3 k * Real.exp (-(c * normSq3 k * max r 0)))

lemma abs_heatQ_le {c : ℝ} (hc : 0 ≤ c) (r r' : ℝ) (k : Vec3) : |heatQ c r r' k| ≤ 2 * c := by
  have hk := normSq3_nonneg_sa k
  have hq : 0 ≤ c * normSq3 k := mul_nonneg hc hk
  have h1 : |Real.exp (-(c * normSq3 k * max r' 0)) - Real.exp (-(c * normSq3 k * max r 0))| ≤
      c * normSq3 k * |r' - r| := by
    refine (abs_exp_neg_sub_le (mul_nonneg hq (le_max_right _ _)) (mul_nonneg hq (le_max_right _ _))).trans ?_
    rw [← mul_sub, abs_mul, abs_of_nonneg hq]
    exact mul_le_mul_of_nonneg_left (abs_max_sub_max_le_abs _ _ _) hq
  have h2 : |(r' - r)⁻¹ * (Real.exp (-(c * normSq3 k * max r' 0)) - Real.exp (-(c * normSq3 k * max r 0)))| ≤
      c * normSq3 k := by
    rw [abs_mul, abs_inv]
    rcases eq_or_ne (r' - r) 0 with h | h
    · rw [h]; simpa using hq
    · rw [inv_mul_le_iff₀ (abs_pos.mpr h)]
      exact h1.trans_eq (mul_comm _ _)
  have h3 : |c * normSq3 k * Real.exp (-(c * normSq3 k * max r 0))| ≤ c * normSq3 k := by
    rw [abs_of_nonneg (mul_nonneg hq (Real.exp_pos _).le)]
    exact mul_le_of_le_one_right hq (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg hq (le_max_right _ _))))
  rw [heatQ, abs_mul, abs_of_nonneg (by positivity)]
  calc wt 1 k ^ 2 * |_| ≤ wt 1 k ^ 2 * (c * normSq3 k + c * normSq3 k) :=
        mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h2 h3)) (by positivity)
    _ = 2 * c * (normSq3 k * wt 1 k ^ 2) := by ring
    _ ≤ 2 * c := mul_le_of_le_one_right (by positivity) (normSq3_mul_wt_sq_le k)

lemma tendsto_heatQ (c : ℝ) {r : ℝ} (hr : 0 < r) (k : Vec3) :
    Tendsto (fun r' => heatQ c r r' k) (𝓝[≠] r) (𝓝 0) := by
  have h1 : HasDerivAt (fun r' : ℝ => Real.exp (-(c * normSq3 k * r')))
      (Real.exp (-(c * normSq3 k * r)) * -(c * normSq3 k * 1)) r :=
    (((hasDerivAt_id r).const_mul (c * normSq3 k)).neg).exp
  have h2 : HasDerivAt (fun r' : ℝ => Real.exp (-(c * normSq3 k * max r' 0)))
      (Real.exp (-(c * normSq3 k * r)) * -(c * normSq3 k * 1)) r := by
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hr] with r' hr'
    rw [max_eq_left (le_of_lt hr')]
  have h3 := hasDerivAt_iff_tendsto_slope.mp h2
  have h4 := (h3.add_const (c * normSq3 k * Real.exp (-(c * normSq3 k * max r 0)))).const_mul (wt 1 k ^ 2)
  have h5 : wt 1 k ^ 2 * (Real.exp (-(c * normSq3 k * r)) * -(c * normSq3 k * 1) +
      c * normSq3 k * Real.exp (-(c * normSq3 k * max r 0))) = 0 := by
    rw [max_eq_left hr.le]; ring
  rw [h5] at h4
  refine h4.congr fun r' => ?_
  rw [heatQ, slope_def_module, smul_eq_mul]

/-- The flow solves the heat equation on `H^{n+2}`. -/
lemma hasDerivAt_heatS {c : ℝ} (hc : 0 ≤ c) {n : ℕ} (f : Hs (n + 1 + 1)) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun r => heatS hc n r (inclTwo n f)) (heatS hc n r (c • lapL n f)) r := by
  rw [hasDerivAt_iff_tendsto_slope, ← tendsto_sub_nhds_zero_iff]
  refine tendsto_zero_of_symbol f (fun r' k => ((heatQ c r r' k : ℝ) : ℂ)) _ (2 * c) (fun r' => ?_)
    (Eventually.of_forall fun r' k => ?_) fun k => ?_
  · rw [slope_def_module]
    filter_upwards [symbol_sub ((r' - r)⁻¹ • (heatS hc n r' (inclTwo n f) - heatS hc n r (inclTwo n f)))
        (heatS hc n r (c • lapL n f)),
      symbol_smul (r' - r)⁻¹ (heatS hc n r' (inclTwo n f) - heatS hc n r (inclTwo n f)),
      symbol_sub (heatS hc n r' (inclTwo n f)) (heatS hc n r (inclTwo n f)),
      symbol_heatS hc r' (inclTwo n f), symbol_heatS hc r (inclTwo n f), symbol_heatS hc r (c • lapL n f),
      symbol_smul c (lapL n f), symbol_lapL f, symbol_inclTwo f] with k h1 h2 h3 h4 h5 h6 h7 h8 h9
    rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, heatQ, heatM, heatM]
    push_cast
    ring
  · rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_heatQ_le hc r r' k
  · have h := (Complex.continuous_ofReal.tendsto 0).comp (tendsto_heatQ c hr k)
    rwa [Complex.ofReal_zero] at h

end HardSphereFluctuations.Proofs.Fluctuation.FluidRestAux
