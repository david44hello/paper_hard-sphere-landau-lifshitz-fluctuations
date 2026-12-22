-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Background.FluxCorrectors.Solution
import HardSphereFluctuations.Lemma62.H2_Basic
import HardSphereFluctuations.Lemma62.H2_LinBoltz
import HardSphereFluctuations.Proofs.Background.GammaBounds.Space
import HardSphereFluctuations.Proofs.CarlemanCollisionIdentity
import HardSphereFluctuations.Proofs.CollisionInvariantsAndOperators
import HardSphereFluctuations.Proofs.ConcreteCollisionRealization
import HardSphereFluctuations.Proofs.ConcreteCollisionSystem
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Gaussian decay of the solutions of `λ g - 𝒦 g = √M f`

For `0 < b ≤ 1` the solution in `L²(M^b)` gives `g = M^{(1-b)/2} x` with `x ∈ L²(dv)`. At `b = 1/4` the factor is
`M^{3/8}`. The part `M^{1/8}` of it absorbs every polynomial weight, and `M^{1/4}` is left.
-/

namespace HardSphereFluctuations.Proofs.Fluctuation.CorrectorAux

open scoped BigOperators
open MeasureTheory Set HardSphereFluctuations.Lemma62.H2 HardSphereFluctuations.Proofs.Background
open HardSphereFluctuations.Proofs.Background.FluxCorrectorsAux

/-- `M^p ≤ e^{-p |v|² / 2}`. -/
lemma M_rpow_le {p : ℝ} (hp : 0 ≤ p) (v : Vec3) :
    (unitMaxwellian v) ^ p ≤ Real.exp (-(p / 2 * normSq3 v)) := by
  rw [M_rpow]
  have h1 : (2 * Real.pi) ^ (-(3 : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.two_le_pi]) (by norm_num)
  exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.rpow_le_one (by positivity) h1 hp)

lemma M_rpow_pos (p : ℝ) (v : Vec3) : 0 < (unitMaxwellian v) ^ p := Real.rpow_pos_of_pos (M_pos v) p

lemma continuous_M_rpow (p : ℝ) : Continuous (fun v : Vec3 => (unitMaxwellian v) ^ p) :=
  continuous_M.rpow_const fun v => Or.inl (M_pos v).ne'

/-- `(1 + |v|²)ⁿ M^p` is bounded. -/
lemma pow_mul_M_rpow_le (n : ℕ) {p : ℝ} (hp : 0 < p) : ∃ C : ℝ, 0 < C ∧ ∀ v : Vec3,
    (1 + normSq3 v) ^ n * (unitMaxwellian v) ^ p ≤ C := by
  obtain ⟨C, hC, h⟩ := one_add_pow_le_exp n (half_pos hp)
  refine ⟨C, hC, fun v => ?_⟩
  calc (1 + normSq3 v) ^ n * (unitMaxwellian v) ^ p
      ≤ (C * Real.exp (p / 2 * normSq3 v)) * Real.exp (-(p / 2 * normSq3 v)) :=
        mul_le_mul (h _ (normSq3_nn v)) (M_rpow_le hp.le v) (M_rpow_pos p v).le (by positivity)
    _ = C := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- A function of polynomial growth times `M^p` is in `L²(dv)`. -/
lemma memLp_M_rpow_mul {f : Vec3 → ℝ} (hf : IsTame f) {p : ℝ} (hp : 0 < p) :
    MemLp (fun v => (unitMaxwellian v) ^ p * f v) 2 volume := by
  obtain ⟨C, n, _, h⟩ := hf.bound
  have hm : AEStronglyMeasurable (fun v => (unitMaxwellian v) ^ p * f v) volume :=
    ((continuous_M_rpow p).mul hf.cont).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hm]
  refine ((integrable_poly_exp (n + n) hp).const_mul (C ^ 2)).mono' (hm.pow 2) (ae_of_all _ fun v => ?_)
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (h v) 2
  have h2 : ((unitMaxwellian v) ^ p) ^ 2 ≤ Real.exp (-(p * normSq3 v)) := by
    refine (pow_le_pow_left₀ (M_rpow_pos p v).le (M_rpow_le hp.le v) 2).trans (le_of_eq ?_)
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow, ← sq_abs (f v)]
  calc ((unitMaxwellian v) ^ p) ^ 2 * |f v| ^ 2
      ≤ Real.exp (-(p * normSq3 v)) * (C * (1 + normSq3 v) ^ n) ^ 2 :=
        mul_le_mul h2 h1 (sq_nonneg _) (Real.exp_pos _).le
    _ = _ := by rw [pow_add]; ring

/-- The solution of `λ u - 𝒦 u = √M f` in `L²(dv)` orthogonal to the modes is `M^{(1-b)/2} x` with `x ∈ L²(dv)`,
for every `0 < b ≤ 1` with `M^{b/2} f ∈ L²(dv)`. -/
theorem weight_solution {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1) {f u : Vec3 → ℝ}
    (hf : MemLp (fun v => (unitMaxwellian v) ^ (b / 2) * f v) 2 volume)
    (hu : MemLp u 2 volume) (ho : OrthModes u)
    (hs : SolvesL u (fun v => Real.sqrt (unitMaxwellian v) * f v)) :
    ∃ x : Vec3 → ℝ, MemLp x 2 volume ∧ u =ᵐ[volume] fun v => (unitMaxwellian v) ^ ((1 - b) / 2) * x v := by
  obtain ⟨K_b, P_b, K_1, P_1, invF, J, _, _, ψ_1, _, _, _, _, _, _, _, _, _, _, hK1, hψ1, hP1, hinv, hJ, _, _,
    hJI, hJT, _, hprem⟩ :=
    concrete_weighted_fredholm_intertwining_and_inversion_proof b hb0 hb1
  obtain ⟨_, _, _, sqrtInv, _, _, _, _, _, _, _, _, _, _, hSq, _⟩ :=
    concrete_L2_boltzmann_spectral_gap_and_inverse_proof
  have h3 := carleman_three_b1_premises_proof K_1 sqrtInv ψ_1 hK1 hψ1 hSq
  obtain ⟨hInj, hUnit⟩ := hprem ⟨h3.1, h3.2.2⟩
  obtain ⟨W, hW⟩ := hUnit
  set Fb : L2Vec3 := hf.toLp _
  set U : L2Vec3 := hu.toLp u
  have hU : (U : Vec3 → ℝ) =ᵐ[volume] u := hu.coeFn_toLp
  set G : L2Vec3 := W.inv Fb
  have hG : (ContinuousLinearMap.id ℝ L2Vec3 - (K_b - P_b).comp invF) G = Fb := by
    rw [← hW]
    have h := congrFun (congrArg DFunLike.coe W.val_inv) Fb
    exact h
  -- `λ u = √M f + 𝒦 u` as an element of `L²`
  set L : L2Vec3 := J Fb + K_1 U
  have hL : (L : Vec3 → ℝ) =ᵐ[volume] fun v => collisionFreq v * u v := by
    filter_upwards [Lp.coeFn_add (J Fb) (K_1 U), hJ Fb, hf.coeFn_toLp, hK1 U, hs] with v h1 h2 h4 h5 h6
    have h7 : (∫ w : Vec3, carlemanKernel 1 v w * (U : Vec3 → ℝ) w) =
        ∫ w : Vec3, carlemanKernel 1 v w * u w :=
      integral_congr_ae (by filter_upwards [hU] with w hw; rw [hw])
    have h8 : (unitMaxwellian v) ^ ((1 - b) / 2) * (unitMaxwellian v) ^ (b / 2) =
        Real.sqrt (unitMaxwellian v) := by
      rw [← Real.rpow_add (M_pos v), Real.sqrt_eq_rpow]; congr 1; ring
    rw [h1, Pi.add_apply, h2, h4, h5, h7, ← mul_assoc, h8]
    linarith
  have hIL : invF L = U := by
    apply Lp.ext_iff.mpr
    filter_upwards [hinv L, hL, hU] with v h1 h2 h4
    rw [h1, h2, h4, inv_mul_cancel_left₀ (freq_pos v).ne']
  have hPU : P_1 U = 0 := (proj_eq_zero_iff hψ1 hP1 U).mpr (ho.congr hU.symm)
  have hTL : (ContinuousLinearMap.id ℝ L2Vec3 - (K_1 - P_1).comp invF) L = J Fb := by
    simp only [sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, hIL, hPU, sub_zero]
    exact add_sub_cancel_right _ _
  have hTJ : (ContinuousLinearMap.id ℝ L2Vec3 - (K_1 - P_1).comp invF) (J G) = J Fb := by
    have h := congrFun (congrArg DFunLike.coe hJT) G
    simp only [ContinuousLinearMap.comp_apply] at h
    rw [hG] at h
    exact h.symm
  have hLG : L = J G := hInj (hTL.trans hTJ.symm)
  have hUx : U = J (invF G) := by
    have h := congrFun (congrArg DFunLike.coe hJI) G
    simp only [ContinuousLinearMap.comp_apply] at h
    rw [← hIL, hLG, h]
  refine ⟨invF G, Lp.memLp _, hU.symm.trans ?_⟩
  rw [hUx]
  exact hJ (invF G)

/-- `|𝒦 g| ≤ C M^{(1-b)/2}` for `g = M^{(1-b)/2} x` with `x ∈ L²(dv)`. -/
lemma kernel_bound_of_weight {b : ℝ} (hb0 : 0 < b) (hb2 : b < 2) {g x : Vec3 → ℝ} (hx : MemLp x 2 volume)
    (hg : g =ᵐ[volume] fun v => (unitMaxwellian v) ^ ((1 - b) / 2) * x v) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ v : Vec3,
      |∫ w : Vec3, carlemanKernel 1 v w * g w| ≤ (unitMaxwellian v) ^ ((1 - b) / 2) * B := by
  obtain ⟨C₂, _, hrow⟩ := kernel_row_L2 hb0 hb2
  refine ⟨Real.sqrt (C₂ * ∫ w : Vec3, x w ^ 2), Real.sqrt_nonneg _, fun v => ?_⟩
  have h : (∫ w : Vec3, carlemanKernel 1 v w * g w) =
      (unitMaxwellian v) ^ ((1 - b) / 2) * ∫ w : Vec3, carlemanKernel b v w * x w := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hg] with w hw
    rw [hw, ← mul_assoc, ← carlemanKernel_intertwining_pointwise b v w, mul_assoc]
  rw [h, abs_mul, abs_of_pos (M_rpow_pos _ v)]
  exact mul_le_mul_of_nonneg_left (Real.abs_le_sqrt (hrow v x hx).2) (M_rpow_pos _ v).le

/-- The solution of `λ g - 𝒦 g = √M f` at every `v`, orthogonal to the modes, satisfies
`mⁿ |g| ≤ C M^{1/4}` for every `n`. -/
theorem decay_of_equation {f g : Vec3 → ℝ} (hf : IsTame f) (hg : MemLp g 2 volume) (ho : OrthModes g)
    (he : ∀ v, collisionFreq v * g v - ∫ w : Vec3, carlemanKernel 1 v w * g w =
      Real.sqrt (unitMaxwellian v) * f v) (n : ℕ) :
    ∃ C : ℝ, ∀ v, weightM v ^ n * |g v| ≤ C * unitMaxwellian v ^ ((1 : ℝ) / 4) := by
  have hb0 : (0 : ℝ) < 1 / 4 := by norm_num
  obtain ⟨x, hx, hgx⟩ := weight_solution hb0 (by norm_num) (memLp_M_rpow_mul hf (half_pos hb0)) hg ho
    (ae_of_all _ he)
  obtain ⟨B, hB, hK⟩ := kernel_bound_of_weight hb0 (by norm_num) hx hgx
  obtain ⟨Cf, k, hCf, hfb⟩ := hf.bound
  obtain ⟨c, _, hc, _, hfreq⟩ := freq_bounds
  obtain ⟨C, _, hC⟩ := pow_mul_M_rpow_le (n + k) (show (0 : ℝ) < 1 / 8 by norm_num)
  refine ⟨c⁻¹ * (Cf + B) * C, fun v => ?_⟩
  set q := (unitMaxwellian v) ^ (((1 : ℝ) - 1 / 4) / 2) with hq
  set r := (unitMaxwellian v) ^ ((1 : ℝ) / 8) with hr
  have hq0 : 0 < q := M_rpow_pos _ v
  have hr0 : 0 < r := M_rpow_pos _ v
  have hr1 : r ≤ 1 := Real.rpow_le_one (M_pos v).le (M_le_one v) (by norm_num)
  have hqr : q * r = Real.sqrt (unitMaxwellian v) := by
    rw [hq, hr, ← Real.rpow_add (M_pos v), Real.sqrt_eq_rpow]; norm_num
  have hq4 : q = r * unitMaxwellian v ^ ((1 : ℝ) / 4) := by
    rw [hq, hr, ← Real.rpow_add (M_pos v)]; norm_num
  have h1 : 1 ≤ (1 + normSq3 v) ^ k := one_le_pow₀ (one_le_one_add v)
  have h0 : 0 ≤ 1 + normSq3 v := zero_le_one.trans (one_le_one_add v)
  have hs : |Real.sqrt (unitMaxwellian v) * f v| ≤ q * (Cf * (1 + normSq3 v) ^ k) := by
    rw [← hqr, abs_mul, abs_of_pos (mul_pos hq0 hr0), mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (abs_nonneg _) hr1).trans (hfb v)) hq0.le
  have hlam : collisionFreq v * |g v| ≤ q * ((Cf + B) * (1 + normSq3 v) ^ k) := by
    have e : collisionFreq v * g v = Real.sqrt (unitMaxwellian v) * f v +
        ∫ w : Vec3, carlemanKernel 1 v w * g w := by linarith [he v]
    rw [← abs_of_pos (freq_pos v), ← abs_mul, e]
    refine (abs_add_le _ _).trans ((add_le_add hs (hK v)).trans ?_)
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hq0.le
    nlinarith
  have hgb : |g v| ≤ c⁻¹ * (q * ((Cf + B) * (1 + normSq3 v) ^ k)) := by
    rw [inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
    exact (mul_le_mul_of_nonneg_right (hfreq v).1 (abs_nonneg _)).trans hlam
  calc weightM v ^ n * |g v|
      ≤ (1 + normSq3 v) ^ n * (c⁻¹ * (q * ((Cf + B) * (1 + normSq3 v) ^ k))) :=
        mul_le_mul (weightM_pow_le n v) hgb (abs_nonneg _) (pow_nonneg h0 n)
    _ = c⁻¹ * (Cf + B) * ((1 + normSq3 v) ^ (n + k) * r) * unitMaxwellian v ^ ((1 : ℝ) / 4) := by
        rw [hq4, pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hC v)
        (mul_nonneg (inv_nonneg.mpr hc.le) (add_nonneg hCf hB))) (M_rpow_pos _ v).le

/-- A continuous function at most `C m⁻²` is in `L²(dv)`. -/
lemma memLp_of_weight {g : Vec3 → ℝ} (hg : Continuous g) {C : ℝ} (h : ∀ v, weightM v ^ 2 * |g v| ≤ C) :
    MemLp g 2 volume := by
  rw [memLp_two_iff_integrable_sq hg.aestronglyMeasurable]
  refine (GammaBoundsAux.integrable_inv_weight.const_mul (C ^ 2)).mono' (hg.pow 2).aestronglyMeasurable
    (ae_of_all _ fun v => ?_)
  have hm := weightM_pos v
  have h1 := pow_le_pow_left₀ (by positivity) (h v) 2
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc |g v| ^ 2 * weightM v ^ 4 = (weightM v ^ 2 * |g v|) ^ 2 := by ring
    _ ≤ C ^ 2 := h1

end HardSphereFluctuations.Proofs.Fluctuation.CorrectorAux
