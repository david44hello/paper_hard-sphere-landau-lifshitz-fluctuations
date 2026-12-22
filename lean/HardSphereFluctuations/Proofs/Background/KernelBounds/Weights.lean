-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Background.Setting
import HardSphereFluctuations.Lemma62.AdjointSpaces
import HardSphereFluctuations.Lemma62.H2_Basic
import HardSphereFluctuations.Proofs.OperatorAndBackground
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Weights, Gaussian tails and operators on `Y`

Elementary bounds for `m(v) = (1 + |v|²)^{1/2}`, for the invariant modes, and a constructor of bounded
operators on `VelY H` from pointwise formulas.
-/

namespace HardSphereFluctuations.Proofs.Background.KernelBoundsAux

open scoped BigOperators
open MeasureTheory Set Filter
open HardSphereFluctuations.Lemma62.H2 (normSq3_nn continuous_normSq3 norm3_nn norm3_sq_eq coord_sq_le
  one_add_pow_le_exp integrable_exp_normSq3 invBasis_sq_le continuous_invBasis continuous_M hM_le_exp)

/-! ### The weight `m` -/

lemma weightM_sq (v : Vec3) : weightM v ^ 2 = 1 + normSq3 v :=
  Real.sq_sqrt (by linarith [normSq3_nn v])

lemma continuous_weightM : Continuous weightM :=
  Real.continuous_sqrt.comp (continuous_const.add continuous_normSq3)

lemma continuous_norm3 : Continuous norm3 := Real.continuous_sqrt.comp continuous_normSq3

lemma norm3_le_weightM (v : Vec3) : norm3 v ≤ weightM v :=
  Real.sqrt_le_sqrt (by linarith)

lemma weightM_le_one_add (v : Vec3) : weightM v ≤ 1 + normSq3 v := by
  rw [← weightM_sq]
  exact le_self_pow₀ (one_le_weightM v) (by norm_num)

lemma norm3_triangle (v w : Vec3) : norm3 v ≤ norm3 w + norm3 (sub3 v w) := by
  have h := (abs_le.mp (HardSphereFluctuations.Lemma62.Spaces.norm3_sub_le v w 0)).2
  have h0 : ∀ u : Vec3, sub3 u 0 = u := fun u => by funext i; simp [sub3]
  rw [h0, h0] at h
  linarith

/-- `m(v) ≤ m(w) (1 + |v - w|)`. -/
lemma weightM_le_mul (v w : Vec3) : weightM v ≤ weightM w * (1 + norm3 (sub3 v w)) := by
  have hr := norm3_nn (sub3 v w)
  have hw := norm3_nn w
  have hv := norm3_nn v
  have ht := norm3_triangle v w
  have hm := weightM_pos w
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [mul_pow, weightM_sq, ← norm3_sq_eq v, ← norm3_sq_eq w]
  have h1 : norm3 v ^ 2 ≤ (norm3 w + norm3 (sub3 v w)) ^ 2 := pow_le_pow_left₀ hv ht 2
  have h2 : 0 ≤ norm3 (sub3 v w) * (norm3 w - 1) ^ 2 := mul_nonneg hr (sq_nonneg _)
  have h3 : 0 ≤ norm3 (sub3 v w) * norm3 w := mul_nonneg hr hw
  nlinarith [mul_nonneg (sq_nonneg (norm3 w)) (sq_nonneg (norm3 (sub3 v w)))]

/-- The sup norm of `Vec3` is at most `m`. -/
lemma norm_le_weightM (v : Vec3) : ‖v‖ ≤ weightM v := by
  refine (pi_norm_le_iff_of_nonneg (weightM_pos v).le).mpr fun i => ?_
  rw [Real.norm_eq_abs]
  refine Real.abs_le_sqrt ?_
  linarith [coord_sq_le v i]

lemma tendsto_weightM : Tendsto weightM (cocompact Vec3) atTop :=
  tendsto_atTop_mono norm_le_weightM (tendsto_norm_cocompact_atTop (E := Vec3))

/-- A function bounded by `C / m` vanishes at infinity. -/
lemma tendsto_zero_of_le_div {E : Type} [NormedAddCommGroup E] {f : Vec3 → E} {C : ℝ}
    (h : ∀ v, ‖f v‖ ≤ C / weightM v) : Tendsto f (cocompact Vec3) (nhds 0) :=
  squeeze_zero_norm h (tendsto_const_nhds.div_atTop tendsto_weightM)

/-- `m⁻⁷` is integrable. -/
lemma integrable_weightM_inv_pow : Integrable (fun v : Vec3 => (weightM v ^ 7)⁻¹) := by
  have hdim : (Module.finrank ℝ Vec3 : ℝ) < 7 := by
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]; norm_num
  refine (integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure Vec3)) hdim).mono'
    ((continuous_weightM.pow 7).measurable.inv.aestronglyMeasurable) (ae_of_all _ fun v => ?_)
  have hm := weightM_pos v
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 : (0 : ℝ) < 1 + ‖v‖ ^ 2 := by positivity
  have h2 : Real.sqrt (1 + ‖v‖ ^ 2) ≤ weightM v := by
    refine Real.sqrt_le_sqrt ?_
    have h3 : ‖v‖ ^ 2 ≤ normSq3 v := by
      rw [← norm3_sq_eq]
      refine pow_le_pow_left₀ (norm_nonneg v) ?_ 2
      refine (pi_norm_le_iff_of_nonneg (norm3_nn v)).mpr fun i => ?_
      rw [Real.norm_eq_abs]
      exact Real.abs_le_sqrt (coord_sq_le v i)
    linarith
  have h4 : (1 + ‖v‖ ^ 2) ^ (-(7 : ℝ) / 2) = (Real.sqrt (1 + ‖v‖ ^ 2) ^ 7)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast h1.le, ← Real.rpow_neg h1.le]
    congr 1; norm_num
  rw [h4]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 7)

/-! ### Gaussian tails -/

/-- The Gaussian `e^{-|v|²/8}` that dominates all tails below. -/
noncomputable def gaussTail (v : Vec3) : ℝ := Real.exp (-(1 / 8 * normSq3 v))

lemma gaussTail_pos (v : Vec3) : 0 < gaussTail v := Real.exp_pos _

lemma gaussTail_le_one (v : Vec3) : gaussTail v ≤ 1 :=
  Real.exp_le_one_iff.mpr (by linarith [normSq3_nn v])

lemma continuous_gaussTail : Continuous gaussTail :=
  Real.continuous_exp.comp (continuous_const.mul continuous_normSq3).neg

/-- `m^k e^{-|v|²/8}` is bounded. -/
lemma weightM_pow_mul_gaussTail_le (k : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ v : Vec3, weightM v ^ k * gaussTail v ≤ C := by
  obtain ⟨C, hC, h⟩ := one_add_pow_le_exp k (show (0 : ℝ) < 1 / 8 by norm_num)
  refine ⟨C, hC, fun v => ?_⟩
  have h1 : weightM v ^ k ≤ C * Real.exp (1 / 8 * normSq3 v) :=
    (pow_le_pow_left₀ (weightM_pos v).le (weightM_le_one_add v) k).trans (h _ (normSq3_nn v))
  calc weightM v ^ k * gaussTail v
      ≤ C * Real.exp (1 / 8 * normSq3 v) * gaussTail v :=
        mul_le_mul_of_nonneg_right h1 (gaussTail_pos v).le
    _ = C := by rw [gaussTail, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

lemma gaussTail_le_div (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ v : Vec3, gaussTail v ≤ C / weightM v ^ k := by
  obtain ⟨C, hC, h⟩ := weightM_pow_mul_gaussTail_le k
  refine ⟨C, hC, fun v => ?_⟩
  rw [le_div_iff₀ (pow_pos (weightM_pos v) k), mul_comm]
  exact h v

/-- `m^k e^{-|v|²/8}` is integrable. -/
lemma integrable_weightM_gaussTail (k : ℕ) :
    Integrable (fun v : Vec3 => weightM v ^ k * gaussTail v) := by
  obtain ⟨C, -, h⟩ := weightM_pow_mul_gaussTail_le (k + 7)
  refine (integrable_weightM_inv_pow.const_mul C).mono'
    (((continuous_weightM.pow k).mul continuous_gaussTail).aestronglyMeasurable)
    (ae_of_all _ fun v => ?_)
  have hm := weightM_pos v
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (gaussTail_pos v).le), ← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  calc weightM v ^ k * gaussTail v * weightM v ^ 7 = weightM v ^ (k + 7) * gaussTail v := by ring
    _ ≤ C := h v

lemma integrable_gaussTail : Integrable gaussTail := by
  simpa using integrable_weightM_gaussTail 0

/-- A polynomial in `r ≥ 0` is absorbed by `e^{c r²}`. -/
lemma one_add_pow_le_exp_sq (n : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 ≤ r → (1 + r) ^ n ≤ C * Real.exp (c * r ^ 2) := by
  obtain ⟨C, hC, h⟩ := one_add_pow_le_exp n hc
  refine ⟨2 ^ n * C, by positivity, fun r hr => ?_⟩
  have h1 : 1 + r ≤ 2 * (1 + r ^ 2) := by nlinarith [sq_nonneg (r - 1)]
  calc (1 + r) ^ n ≤ (2 * (1 + r ^ 2)) ^ n := pow_le_pow_left₀ (by positivity) h1 n
    _ = 2 ^ n * (1 + r ^ 2) ^ n := mul_pow _ _ _
    _ ≤ 2 ^ n * (C * Real.exp (c * r ^ 2)) :=
        mul_le_mul_of_nonneg_left (h _ (sq_nonneg r)) (by positivity)
    _ = 2 ^ n * C * Real.exp (c * r ^ 2) := by ring

lemma sqrtM_nonneg (v : Vec3) : 0 ≤ Real.sqrt (unitMaxwellian v) := Real.sqrt_nonneg _

lemma continuous_sqrtM : Continuous (fun v : Vec3 => Real.sqrt (unitMaxwellian v)) :=
  Real.continuous_sqrt.comp continuous_M

lemma sqrtM_le (v : Vec3) : Real.sqrt (unitMaxwellian v) ≤ Real.exp (-(1 / 4 * normSq3 v)) :=
  hM_le_exp v

/-! ### The collision frequency -/

lemma continuous_freq : Continuous collisionFreq :=
  HardSphereFluctuations.Lemma62.Spaces.continuous_collisionFreq

lemma collisionFreq_upper : ∃ c : ℝ, 0 < c ∧ ∀ v : Vec3, collisionFreq v ≤ c * weightM v := by
  obtain ⟨_, c, _, hc, h⟩ := HardSphereFluctuations.Proofs.collision_freq_comparable_proof
  exact ⟨c, hc, fun v => (h v).2⟩

/-! ### The invariant modes -/

lemma continuous_invMode (i : Fin 5) : Continuous (invMode i) :=
  continuous_sqrtM.mul (continuous_invBasis i)

lemma abs_invBasis_le (i : Fin 5) (v : Vec3) : |invBasis i v| ≤ 3 * (1 + normSq3 v) := by
  have h0 := normSq3_nn v
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  calc invBasis i v ^ 2 ≤ 9 * (1 + normSq3 v) ^ 2 := invBasis_sq_le i v
    _ = (3 * (1 + normSq3 v)) ^ 2 := by ring

/-- The modes are dominated by `e^{-|v|²/8}`. -/
lemma abs_invMode_le : ∃ C : ℝ, 0 < C ∧ ∀ (i : Fin 5) (v : Vec3), |invMode i v| ≤ C * gaussTail v := by
  obtain ⟨C, hC, h⟩ := one_add_pow_le_exp 1 (show (0 : ℝ) < 1 / 8 by norm_num)
  refine ⟨3 * C, by positivity, fun i v => ?_⟩
  have h0 := normSq3_nn v
  have h1 := h _ h0
  rw [pow_one] at h1
  have h2 : |invBasis i v| ≤ 3 * (C * Real.exp (1 / 8 * normSq3 v)) :=
    (abs_invBasis_le i v).trans (mul_le_mul_of_nonneg_left h1 (by norm_num))
  unfold invMode
  rw [abs_mul, abs_of_nonneg (sqrtM_nonneg v)]
  calc Real.sqrt (unitMaxwellian v) * |invBasis i v|
      ≤ Real.exp (-(1 / 4 * normSq3 v)) * (3 * (C * Real.exp (1 / 8 * normSq3 v))) :=
        mul_le_mul (sqrtM_le v) h2 (abs_nonneg _) (Real.exp_pos _).le
    _ = 3 * C * (Real.exp (-(1 / 4 * normSq3 v)) * Real.exp (1 / 8 * normSq3 v)) := by ring
    _ = 3 * C * gaussTail v := by rw [← Real.exp_add, gaussTail]; congr 2; ring

section Velocity

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-! ### Elements of `Y` -/

lemma continuous_velFn (F : VelY H) : Continuous (velFn F) :=
  ((continuous_weightM.pow 4).inv₀ fun v => (pow_pos (weightM_pos v) 4).ne').smul F.continuous

lemma norm_velFn_le_div (F : VelY H) (v : Vec3) : ‖velFn F v‖ ≤ ‖F‖ / weightM v ^ 4 := by
  rw [le_div_iff₀ (pow_pos (weightM_pos v) 4), mul_comm]
  exact weight_mul_norm_velFn_le F v

lemma norm_velFn_sq_le (F : VelY H) (v : Vec3) :
    ‖velFn F v‖ ^ 2 ≤ ‖F‖ ^ 2 * (weightM v ^ 8)⁻¹ := by
  calc ‖velFn F v‖ ^ 2 ≤ (‖F‖ / weightM v ^ 4) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_velFn_le_div F v) 2
    _ = ‖F‖ ^ 2 * (weightM v ^ 8)⁻¹ := by rw [div_pow, ← pow_mul, div_eq_mul_inv]

lemma inv_pow_eight_le (v : Vec3) : (weightM v ^ 8)⁻¹ ≤ (weightM v ^ 7)⁻¹ :=
  inv_anti₀ (pow_pos (weightM_pos v) 7) (pow_le_pow_right₀ (one_le_weightM v) (by norm_num))

/-- `λ m⁻⁸ ≤ c m⁻⁷`. -/
lemma freq_mul_inv_le : ∃ c : ℝ, 0 < c ∧
    ∀ v : Vec3, collisionFreq v * (weightM v ^ 8)⁻¹ ≤ c * (weightM v ^ 7)⁻¹ := by
  obtain ⟨c, hc, h⟩ := collisionFreq_upper
  refine ⟨c, hc, fun v => ?_⟩
  have hm := weightM_pos v
  calc collisionFreq v * (weightM v ^ 8)⁻¹ ≤ c * weightM v * (weightM v ^ 8)⁻¹ :=
        mul_le_mul_of_nonneg_right (h v) (by positivity)
    _ = c * (weightM v ^ 7)⁻¹ := by field_simp

/-- A pointwise formula `T F v`, linear in `F`, continuous in `v` and with one more power of the weight
than `Y` asks for, is a bounded operator on `Y`. -/
lemma exists_operator_on_Y (T : VelY H → Vec3 → H)
    (hadd : ∀ F G v, T (F + G) v = T F v + T G v) (hsmul : ∀ (c : ℝ) F v, T (c • F) v = c • T F v)
    (hcont : ∀ F, Continuous (T F)) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ F v, weightM v ^ 4 * ‖T F v‖ ≤ C * ‖F‖ / weightM v) :
    ∃ K : VelY H →L[ℝ] VelY H, ∀ F v, velFn (K F) v = T F v := by
  have hnorm : ∀ F v, ‖weightM v ^ 4 • T F v‖ ≤ C * ‖F‖ / weightM v := fun F v => by
    rw [norm_smul, Real.norm_of_nonneg (pow_pos (weightM_pos v) 4).le]
    exact hbound F v
  let K₀ : VelY H → VelY H := fun F => VelY.mk (fun v => weightM v ^ 4 • T F v)
    ((continuous_weightM.pow 4).smul (hcont F)) (tendsto_zero_of_le_div (hnorm F))
  have hK₀ : ∀ F v, K₀ F v = weightM v ^ 4 • T F v := fun F v => rfl
  let L : VelY H →ₗ[ℝ] VelY H :=
    { toFun := K₀
      map_add' := fun F G => DFunLike.ext _ _ fun v => by
        rw [VelY.add_apply, hK₀, hK₀, hK₀, hadd, smul_add]
      map_smul' := fun c F => DFunLike.ext _ _ fun v => by
        rw [RingHom.id_apply, VelY.smul_apply, hK₀, hK₀, hsmul, smul_comm] }
  refine ⟨L.mkContinuous C fun F => (VelY.norm_le (by positivity)).mpr fun v => ?_, fun F v => ?_⟩
  · exact (hnorm F v).trans (div_le_self (by positivity) (one_le_weightM v))
  · exact inv_smul_smul₀ (pow_pos (weightM_pos v) 4).ne' (T F v)

end Velocity

end HardSphereFluctuations.Proofs.Background.KernelBoundsAux
