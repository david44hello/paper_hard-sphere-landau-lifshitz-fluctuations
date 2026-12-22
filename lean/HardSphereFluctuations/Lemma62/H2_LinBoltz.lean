-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.AdjointCommon
import HardSphereFluctuations.Lemma62.H2_Basic
import HardSphereFluctuations.Proofs.CarlemanAndSpeed
import HardSphereFluctuations.Proofs.CarlemanCollisionIdentity
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

/-!
`L q = λ q - M^{-b/2} K_b (M^{b/2} q)` pointwise, for every `0 < b < 2`
-/

namespace HardSphereFluctuations.Lemma62.H2

open scoped BigOperators
open MeasureTheory Set HardSphereFluctuations.Lemma62 HardSphereFluctuations.Proofs

instance isFiniteMeasure_sphereMeasure3 : IsFiniteMeasure sphereMeasure3 := by
  refine ⟨?_⟩
  unfold sphereMeasure3
  rw [Measure.toSphere_apply_univ']
  exact ENNReal.mul_lt_top (by simp)
    (lt_of_le_of_lt (measure_mono Set.sdiff_subset) measure_ball_lt_top)

lemma B_nn (v w ω : Vec3) : 0 ≤ collisionKernelB v w ω := le_max_left 0 _

/-! ### The gain kernel -/

/-- Unconjugated Carleman gain kernel (half of the gain part of `K_b`, before conjugation). -/
noncomputable def gainKer (v w : Vec3) : ℝ :=
  if v = w then 0 else
    (1 / (Real.sqrt (2 * Real.pi) * norm3 (sub3 v w))) *
      Real.exp (-((dot3 w (smul3 (norm3 (sub3 v w))⁻¹ (sub3 v w))) ^ 2) / 2)

lemma gainKer_nn (v w : Vec3) : 0 ≤ gainKer v w := by
  unfold gainKer
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (one_div_nonneg.mpr (mul_nonneg (Real.sqrt_nonneg _) (norm3_nn _))) (Real.exp_pos _).le

lemma sub3_self' (v : Vec3) : norm3 (sub3 v v) = 0 := by simp [sub3, norm3, normSq3, dot3]

lemma norm3_sub_pos {v w : Vec3} (h : v ≠ w) : 0 < norm3 (sub3 v w) := by
  refine Real.sqrt_pos.mpr (lt_of_le_of_ne (normSq3_nn _) fun h0 => h ?_)
  funext i
  have h1 := coord_sq_le (sub3 v w) i
  rw [← h0] at h1
  have h2 : sub3 v w i = 0 := by nlinarith [sq_nonneg (sub3 v w i)]
  exact sub_eq_zero.mp h2

lemma M_rpow (u : Vec3) (p : ℝ) : (unitMaxwellian u) ^ p =
    ((2 * Real.pi) ^ (-(3 : ℝ) / 2)) ^ p * Real.exp (-(p / 2 * normSq3 u)) := by
  unfold unitMaxwellian
  rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
  congr 2; ring

/-- `|v|² - |w|² = (v·n)² - (w·n)²` for `n = (v-w)/|v-w|`. -/
lemma normSq_diff {v w : Vec3} (hvw : v ≠ w) :
    normSq3 v - normSq3 w =
      dot3 v (smul3 (norm3 (sub3 v w))⁻¹ (sub3 v w)) ^ 2 -
        dot3 w (smul3 (norm3 (sub3 v w))⁻¹ (sub3 v w)) ^ 2 := by
  have hr := norm3_sub_pos hvw
  have hr2 := norm3_sq_eq (sub3 v w)
  set r := norm3 (sub3 v w)
  have e : ∀ u : Vec3, dot3 u (smul3 r⁻¹ (sub3 v w)) = r⁻¹ * dot3 u (sub3 v w) := fun u => by
    simp only [dot3, smul3, Fin.sum_univ_three]; ring
  rw [e, e, mul_pow, mul_pow, ← mul_sub, inv_pow, hr2]
  have h0 : normSq3 (sub3 v w) ≠ 0 := by rw [← hr2]; positivity
  rw [eq_inv_mul_iff_mul_eq₀ h0]
  simp only [normSq3, dot3, sub3, Fin.sum_univ_three]; ring

/-- `2 M(v)^{b/2} G(v,w) M(w)^{-b/2} = K_b(v,w) + π |v-w| M(v)^{b/2} M(w)^{1-b/2}`. -/
lemma two_gain_eq (b : ℝ) (v w : Vec3) :
    2 * ((unitMaxwellian v) ^ (b / 2) * gainKer v w * (unitMaxwellian w) ^ (-(b / 2))) =
      carlemanKernel b v w +
        Real.pi * norm3 (sub3 v w) * (unitMaxwellian v) ^ (b / 2) * (unitMaxwellian w) ^ (1 - b / 2) := by
  by_cases hvw : v = w
  · subst hvw; simp [gainKer, carlemanKernel, sub3_self']
  · have hd := normSq_diff hvw
    unfold gainKer carlemanKernel
    simp only [hvw, ↓reduceIte]
    rw [sub_add_cancel, M_rpow v (b / 2), M_rpow w (-(b / 2))]
    set r := norm3 (sub3 v w)
    set n := smul3 r⁻¹ (sub3 v w)
    set k := (2 * Real.pi) ^ (-(3 : ℝ) / 2) with hk
    have hcancel : k ^ (b / 2) * k ^ (-(b / 2)) = 1 := by
      rw [← Real.rpow_add (by rw [hk]; positivity), add_neg_cancel, Real.rpow_zero]
    have hexp : Real.exp (-(b / 2 / 2 * normSq3 v)) * Real.exp (-(dot3 w n) ^ 2 / 2) *
        Real.exp (-(-(b / 2) / 2 * normSq3 w)) =
        Real.exp (-((b * (dot3 v n) ^ 2 + (2 - b) * (dot3 w n) ^ 2) / 4)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1
      linear_combination (-(b / 4)) * hd
    rw [← hexp]
    calc _ = (k ^ (b / 2) * k ^ (-(b / 2))) * (2 / (Real.sqrt (2 * Real.pi) * r)) *
          (Real.exp (-(b / 2 / 2 * normSq3 v)) * Real.exp (-(dot3 w n) ^ 2 / 2) *
            Real.exp (-(-(b / 2) / 2 * normSq3 w))) := by ring
      _ = _ := by rw [hcancel, one_mul]

lemma measurable_carlemanKernel (b : ℝ) :
    Measurable (fun p : Vec3 × Vec3 => carlemanKernel b p.1 p.2) := by
  unfold carlemanKernel
  refine Measurable.ite (measurableSet_eq_fun measurable_fst measurable_snd) measurable_const ?_
  have hsub : Measurable (fun p : Vec3 × Vec3 => sub3 p.1 p.2) :=
    (continuous_pi fun i => ((continuous_apply i).comp continuous_fst).sub
      ((continuous_apply i).comp continuous_snd) : Continuous fun p : Vec3 × Vec3 => sub3 p.1 p.2).measurable
  have hr : Measurable (fun p : Vec3 × Vec3 => norm3 (sub3 p.1 p.2)) := measurable_norm3.comp hsub
  have hdot : Measurable (fun q : Vec3 × Vec3 => dot3 q.1 q.2) := by
    unfold dot3; fun_prop
  have hsmul : Measurable (fun q : ℝ × Vec3 => smul3 q.1 q.2) :=
    (continuous_pi fun i => continuous_fst.mul ((continuous_apply i).comp continuous_snd) :
      Continuous fun q : ℝ × Vec3 => smul3 q.1 q.2).measurable
  have hn : Measurable (fun p : Vec3 × Vec3 => smul3 (norm3 (sub3 p.1 p.2))⁻¹ (sub3 p.1 p.2)) :=
    hsmul.comp (hr.inv.prodMk hsub)
  have hM := continuous_M.measurable
  refine Measurable.sub ?_ ?_
  · refine (measurable_const.div (measurable_const.mul hr)).mul (Real.measurable_exp.comp ?_)
    exact (((measurable_const.mul ((hdot.comp (measurable_fst.prodMk hn)).pow_const 2)).add
      (measurable_const.mul ((hdot.comp (measurable_snd.prodMk hn)).pow_const 2))).div_const 4).neg
  · exact ((measurable_const.mul hr).mul ((hM.comp measurable_fst).pow_const _)).mul
      ((hM.comp measurable_snd).pow_const _)

/-! ### Continuity of the collision maps -/

lemma continuous_omega : Continuous (fun p : Vec3 × UnitSphere3 => (WithLp.ofLp p.2.1 : Vec3)) :=
  (PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_subtype_val.comp continuous_snd)

lemma continuous_dot_omega (v : Vec3) :
    Continuous (fun p : Vec3 × UnitSphere3 => dot3 (sub3 v p.1) (WithLp.ofLp p.2.1)) :=
  continuous_finsetSum _ fun i _ =>
    (continuous_const.sub ((continuous_apply i).comp continuous_fst)).mul
      ((continuous_apply i).comp continuous_omega)

lemma continuous_BM (v : Vec3) : Continuous (fun p : Vec3 × UnitSphere3 =>
    collisionKernelB v p.1 (WithLp.ofLp p.2.1) * unitMaxwellian p.1) :=
  (continuous_const.max (continuous_dot_omega v)).mul (continuous_M.comp continuous_fst)

lemma continuous_postV (v : Vec3) : Continuous (fun p : Vec3 × UnitSphere3 =>
    postCollisionV v p.1 (WithLp.ofLp p.2.1)) :=
  continuous_pi fun i => continuous_const.sub
    ((continuous_dot_omega v).mul ((continuous_apply i).comp continuous_omega))

lemma continuous_postVStar (v : Vec3) : Continuous (fun p : Vec3 × UnitSphere3 =>
    postCollisionVStar v p.1 (WithLp.ofLp p.2.1)) :=
  continuous_pi fun i => ((continuous_apply i).comp continuous_fst).add
    ((continuous_dot_omega v).mul ((continuous_apply i).comp continuous_omega))

/-- Integrability on `ℝ³ × S²` from a finite iterated `lintegral`. -/
lemma integrable_BM_mul {v : Vec3} {h : Vec3 → ℝ} (hh : Measurable h)
    {T : Vec3 × UnitSphere3 → Vec3} (hT : Measurable T)
    (hfin : (∫⁻ vStar : Vec3, ∫⁻ ω : UnitSphere3,
      ENNReal.ofReal (collisionKernelB v vStar (WithLp.ofLp ω.1) * unitMaxwellian vStar) *
        ENNReal.ofReal |h (T (vStar, ω))| ∂sphereMeasure3 ∂volume) < ⊤) :
    Integrable (fun p : Vec3 × UnitSphere3 =>
      collisionKernelB v p.1 (WithLp.ofLp p.2.1) * unitMaxwellian p.1 * h (T p))
      ((volume : Measure Vec3).prod sphereMeasure3) := by
  have hm : Measurable (fun p : Vec3 × UnitSphere3 =>
      collisionKernelB v p.1 (WithLp.ofLp p.2.1) * unitMaxwellian p.1 * h (T p)) :=
    (continuous_BM v).measurable.mul (hh.comp hT)
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  have e : ∀ p : Vec3 × UnitSphere3,
      ‖collisionKernelB v p.1 (WithLp.ofLp p.2.1) * unitMaxwellian p.1 * h (T p)‖ₑ =
      ENNReal.ofReal (collisionKernelB v p.1 (WithLp.ofLp p.2.1) * unitMaxwellian p.1) *
        ENNReal.ofReal |h (T p)| := fun p => by
    have h0 := mul_nonneg (B_nn v p.1 (WithLp.ofLp p.2.1)) (M_pos p.1).le
    rw [← ENNReal.ofReal_mul h0, Real.enorm_eq_ofReal_abs, abs_mul, abs_of_nonneg h0]
  unfold HasFiniteIntegral
  simp only [e]
  have hmm : Measurable (fun p : Vec3 × UnitSphere3 =>
      ENNReal.ofReal (collisionKernelB v p.1 (WithLp.ofLp p.2.1) * unitMaxwellian p.1) *
        ENNReal.ofReal |h (T p)|) :=
    (continuous_BM v).measurable.ennreal_ofReal.mul
      (continuous_abs.measurable.comp (hh.comp hT)).ennreal_ofReal
  rw [lintegral_prod _ hmm.aemeasurable]
  exact hfin

/-! ### Finiteness of the gain and exchange integrals -/

section Finite

variable {b : ℝ} (hb0 : 0 < b) (hb2 : b < 2) {F q : Vec3 → ℝ}

include hb2 in
/-- The exchange row `π |v-w| M(v)^{b/2} M(w)^{1-b/2}` is square integrable in `w`. -/
lemma exch_row_sq (v : Vec3) : Integrable (fun w : Vec3 =>
    (Real.pi * norm3 (sub3 v w) * (unitMaxwellian v) ^ (b / 2) *
      (unitMaxwellian w) ^ (1 - b / 2)) ^ 2) volume := by
  set a := 1 - b / 2 with ha
  have ha0 : 0 < a := by rw [ha]; linarith
  set k := ((2 * Real.pi) ^ (-(3 : ℝ) / 2)) ^ a with hk
  set C := (Real.pi * (unitMaxwellian v) ^ (b / 2) * k) ^ 2 * (2 * (1 + normSq3 v)) with hC
  have hsub : Continuous (fun w : Vec3 => sub3 v w) :=
    continuous_pi fun i => continuous_const.sub (continuous_apply i)
  have hm : Measurable (fun w : Vec3 =>
      (Real.pi * norm3 (sub3 v w) * (unitMaxwellian v) ^ (b / 2) * (unitMaxwellian w) ^ a) ^ 2) :=
    (((measurable_const.mul (measurable_norm3.comp hsub.measurable)).mul measurable_const).mul
      (continuous_M.measurable.pow_const _)).pow_const 2
  refine ((integrable_poly_exp 1 ha0).const_mul C).mono' hm.aestronglyMeasurable (ae_of_all _ fun w => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), M_rpow w a]
  have h1 : norm3 (sub3 v w) ^ 2 ≤ 2 * (1 + normSq3 v) * (1 + normSq3 w) := by
    rw [norm3_sq_eq]
    have h0 := mul_nonneg (normSq3_nn v) (normSq3_nn w)
    simp only [normSq3_eq, sub3] at h0 ⊢
    nlinarith [sq_nonneg (v 0 + w 0), sq_nonneg (v 1 + w 1), sq_nonneg (v 2 + w 2)]
  have h2 : Real.exp (-(a / 2 * normSq3 w)) ^ 2 = Real.exp (-(a * normSq3 w)) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  calc (Real.pi * norm3 (sub3 v w) * unitMaxwellian v ^ (b / 2) *
        (k * Real.exp (-(a / 2 * normSq3 w)))) ^ 2
      = (Real.pi * unitMaxwellian v ^ (b / 2) * k) ^ 2 * norm3 (sub3 v w) ^ 2 *
          Real.exp (-(a / 2 * normSq3 w)) ^ 2 := by ring
    _ ≤ (Real.pi * unitMaxwellian v ^ (b / 2) * k) ^ 2 * (2 * (1 + normSq3 v) * (1 + normSq3 w)) *
          Real.exp (-(a / 2 * normSq3 w)) ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)) (sq_nonneg _)
    _ = C * ((1 + normSq3 w) ^ 1 * Real.exp (-(a * normSq3 w))) := by rw [h2, hC]; ring

/-- A kernel `k ≥ 0` with `M(v)^{b/2} k(w) M(w)^{-b/2} = κ(w)`, `κ ∈ L²`, integrates `|q|`. -/
lemma lintegral_ker_lt_top (hF2 : Integrable (fun w => F w ^ 2) volume)
    (hFq : F =ᵐ[volume] fun w => (unitMaxwellian w) ^ (b / 2) * q w)
    (v : Vec3) {k κ : Vec3 → ℝ} (hk : ∀ w, 0 ≤ k w)
    (hkκ : ∀ w, (unitMaxwellian v) ^ (b / 2) * k w * (unitMaxwellian w) ^ (-(b / 2)) = κ w)
    (hκ2 : Integrable (fun w => κ w ^ 2) volume) :
    (∫⁻ w : Vec3, ENNReal.ofReal (k w) * ENNReal.ofReal |q w|) < ⊤ := by
  have hMv : 0 < (unitMaxwellian v) ^ (b / 2) := Real.rpow_pos_of_pos (M_pos v) _
  have hDom : Integrable (fun w => ((unitMaxwellian v) ^ (b / 2))⁻¹ * (κ w ^ 2 + F w ^ 2)) volume :=
    (hκ2.add hF2).const_mul _
  refine lt_of_le_of_lt (lintegral_mono_ae (g := fun w =>
    ENNReal.ofReal (((unitMaxwellian v) ^ (b / 2))⁻¹ * (κ w ^ 2 + F w ^ 2))) ?_) ?_
  · filter_upwards [hFq] with w hw
    rw [← ENNReal.ofReal_mul (hk w)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcan : (unitMaxwellian w) ^ (-(b / 2)) * (unitMaxwellian w) ^ (b / 2) = 1 := by
      rw [← Real.rpow_add (M_pos w), neg_add_cancel, Real.rpow_zero]
    have hprod : (unitMaxwellian v) ^ (b / 2) * (k w * |q w|) = κ w * |F w| := by
      rw [hw, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (M_pos w) _), ← hkκ w]
      linear_combination (-((unitMaxwellian v) ^ (b / 2) * k w * |q w|)) * hcan
    have ham : κ w * |F w| ≤ κ w ^ 2 + F w ^ 2 := by
      nlinarith [sq_nonneg (κ w - |F w|), sq_abs (F w), sq_nonneg (κ w), sq_nonneg (F w)]
    rw [← hprod] at ham
    rw [inv_mul_eq_div, le_div_iff₀ hMv]; linarith
  · rw [← ofReal_integral_eq_lintegral_ofReal hDom (ae_of_all _ fun w =>
      mul_nonneg (inv_nonneg.mpr hMv.le) (add_nonneg (sq_nonneg _) (sq_nonneg _)))]
    exact ENNReal.ofReal_lt_top

include hb2 in
lemma exch_lt_top (hF2 : Integrable (fun w => F w ^ 2) volume)
    (hFq : F =ᵐ[volume] fun w => (unitMaxwellian w) ^ (b / 2) * q w) (v : Vec3) :
    (∫⁻ w : Vec3, ENNReal.ofReal (Real.pi * norm3 (sub3 v w) * unitMaxwellian w) *
      ENNReal.ofReal |q w|) < ⊤ := by
  refine lintegral_ker_lt_top hF2 hFq v
    (fun w => mul_nonneg (mul_nonneg Real.pi_pos.le (norm3_nn _)) (M_pos w).le) (fun w => ?_)
    (exch_row_sq hb2 v)
  have h : unitMaxwellian w * (unitMaxwellian w) ^ (-(b / 2)) = (unitMaxwellian w) ^ (1 - b / 2) := by
    rw [sub_eq_add_neg, Real.rpow_add (M_pos w), Real.rpow_one]
  rw [← h]; ring

include hb0 hb2 in
lemma gain_lt_top (hF2 : Integrable (fun w => F w ^ 2) volume)
    (hFq : F =ᵐ[volume] fun w => (unitMaxwellian w) ^ (b / 2) * q w) (v : Vec3) :
    (∫⁻ w : Vec3, ENNReal.ofReal (gainKer v w) * ENNReal.ofReal |q w|) < ⊤ := by
  obtain ⟨_, _, _, _, hRow, _⟩ := carleman_kernel_schur_and_local_hs_proof b hb0 hb2
  refine lintegral_ker_lt_top hF2 hFq v (gainKer_nn v)
    (κ := fun w => (carlemanKernel b v w + Real.pi * norm3 (sub3 v w) * (unitMaxwellian v) ^ (b / 2) *
      (unitMaxwellian w) ^ (1 - b / 2)) / 2) (fun w => ?_) ?_
  · have := two_gain_eq b v w
    linarith
  · have hKm : Measurable (fun w => carlemanKernel b v w) :=
      (measurable_carlemanKernel b).comp (measurable_const.prodMk measurable_id)
    have hsub : Continuous (fun w : Vec3 => sub3 v w) :=
      continuous_pi fun i => continuous_const.sub (continuous_apply i)
    have hEm : Measurable (fun w : Vec3 =>
        Real.pi * norm3 (sub3 v w) * (unitMaxwellian v) ^ (b / 2) * (unitMaxwellian w) ^ (1 - b / 2)) :=
      ((measurable_const.mul (measurable_norm3.comp hsub.measurable)).mul measurable_const).mul
        (continuous_M.measurable.pow_const _)
    refine ((hRow v).1.add (exch_row_sq hb2 v)).mono'
      (((hKm.add hEm).div_const 2).pow_const 2).aestronglyMeasurable (ae_of_all _ fun w => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]
    nlinarith [sq_nonneg (carlemanKernel b v w - Real.pi * norm3 (sub3 v w) *
      (unitMaxwellian v) ^ (b / 2) * (unitMaxwellian w) ^ (1 - b / 2)),
      sq_nonneg (carlemanKernel b v w + Real.pi * norm3 (sub3 v w) *
      (unitMaxwellian v) ^ (b / 2) * (unitMaxwellian w) ^ (1 - b / 2))]

end Finite

/-- **Pointwise representation** `(L q)(v) = λ(v) q(v) - M(v)^{-b/2} ∫ K_b(v,w) f(w) dw` for every `v`,
where `f = M^{b/2} q ∈ L²`. -/
lemma linBoltzOpVel_eq {b : ℝ} (hb0 : 0 < b) (hb2 : b < 2) (f : L2Vec3) {q : Vec3 → ℝ}
    (hq : Measurable q)
    (hfq : (f : Vec3 → ℝ) =ᵐ[volume] fun w => (unitMaxwellian w) ^ (b / 2) * q w) (v : Vec3) :
    linBoltzOpVel q v = collisionFreq v * q v -
      (unitMaxwellian v) ^ (-(b / 2)) * ∫ w : Vec3, carlemanKernel b v w * (f : Vec3 → ℝ) w := by
  have hF2 : Integrable (fun w => (f : Vec3 → ℝ) w ^ 2) volume := (Lp.memLp f).integrable_sq
  have hEq : (fun w : Vec3 => (unitMaxwellian w) ^ (-(b / 2)) * (f : Vec3 → ℝ) w) =ᵐ[volume] q := by
    filter_upwards [hfq] with w hw
    rw [hw, ← mul_assoc, ← Real.rpow_add (M_pos w), neg_add_cancel, Real.rpow_zero, one_mul]
  have habs : Measurable (fun w => ENNReal.ofReal |q w|) :=
    (continuous_abs.measurable.comp hq).ennreal_ofReal
  have hId := carleman_operator_eq_collision_integral_L2_proof b hb0 hb2 f q hq hEq v
  -- integrability of the three pieces
  have i1 := integrable_BM_mul (v := v) hq (T := fun p => postCollisionV v p.1 (WithLp.ofLp p.2.1))
    (continuous_postV v).measurable (by
      rw [carleman_gain_v'_lintegral v habs]; exact gain_lt_top hb0 hb2 hF2 hfq v)
  have i2 := integrable_BM_mul (v := v) hq (T := fun p => postCollisionVStar v p.1 (WithLp.ofLp p.2.1))
    (continuous_postVStar v).measurable (by
      have hsw : (∫⁻ vStar : Vec3, ∫⁻ ω : UnitSphere3,
          ENNReal.ofReal (collisionKernelB v vStar (WithLp.ofLp ω.1) * unitMaxwellian vStar) *
            ENNReal.ofReal |q (postCollisionVStar v vStar (WithLp.ofLp ω.1))| ∂sphereMeasure3 ∂volume) =
          ∫⁻ vStar : Vec3, ∫⁻ ω : UnitSphere3,
          ENNReal.ofReal (collisionKernelB v vStar (WithLp.ofLp ω.1) * unitMaxwellian vStar) *
            ENNReal.ofReal |q (postCollisionV v vStar (WithLp.ofLp ω.1))| ∂sphereMeasure3 ∂volume := by
        refine lintegral_congr fun vStar => ?_
        have hsplit : ∀ (g : UnitSphere3 → ENNReal) (ω : UnitSphere3),
            ENNReal.ofReal (collisionKernelB v vStar (WithLp.ofLp ω.1) * unitMaxwellian vStar) * g ω =
            ENNReal.ofReal (unitMaxwellian vStar) *
              (ENNReal.ofReal (collisionKernelB v vStar (WithLp.ofLp ω.1)) * g ω) := fun g ω => by
          rw [ENNReal.ofReal_mul (B_nn _ _ _)]; ring
        simp only [hsplit (fun ω => ENNReal.ofReal |q (postCollisionVStar v vStar (WithLp.ofLp ω.1))|),
          hsplit (fun ω => ENNReal.ofReal |q (postCollisionV v vStar (WithLp.ofLp ω.1))|)]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          carleman_gain_symm_lintegral v vStar habs]
      simp only
      rw [hsw, carleman_gain_v'_lintegral v habs]; exact gain_lt_top hb0 hb2 hF2 hfq v)
  have i3 := integrable_BM_mul (v := v) hq (T := fun p => p.1) measurable_fst (by
      simp only
      rw [carleman_exchange_lintegral v habs]; exact exch_lt_top hb2 hF2 hfq v)
  -- the loss term
  have hnorm : ∀ w : Vec3, (∫ ω : UnitSphere3,
      collisionKernelB v w (WithLp.ofLp ω.1) * unitMaxwellian w ∂sphereMeasure3) =
      Real.pi * norm3 (sub3 v w) * unitMaxwellian w := fun w => by
    rw [integral_mul_const]; congr 1; exact sphere_pos_dot_integral (sub3 v w)
  have i4 : Integrable (fun p : Vec3 × UnitSphere3 =>
      collisionKernelB v p.1 (WithLp.ofLp p.2.1) * unitMaxwellian p.1)
      ((volume : Measure Vec3).prod sphereMeasure3) := by
    rw [integrable_prod_iff (continuous_BM v).aestronglyMeasurable]
    refine ⟨ae_of_all _ fun w => ?_, ?_⟩
    · exact ((continuous_BM v).comp (Continuous.prodMk_right w)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    · refine Integrable.congr (f := fun w => Real.pi * norm3 (sub3 v w) * unitMaxwellian w) ?_
        (ae_of_all _ fun w => ?_)
      · by_contra hni
        have h0 := collisionFreq_eq_integral v
        rw [integral_undef hni] at h0
        exact (freq_pos v).ne' h0
      · simp only
        rw [← hnorm w]
        refine integral_congr_ae (ae_of_all _ fun ω => ?_)
        exact (Real.norm_of_nonneg (mul_nonneg (B_nn _ _ _) (M_pos w).le)).symm
  have hloss : (∫ p : Vec3 × UnitSphere3, collisionKernelB v p.1 (WithLp.ofLp p.2.1) * unitMaxwellian p.1
      ∂((volume : Measure Vec3).prod sphereMeasure3)) = collisionFreq v := by
    rw [integral_prod _ i4, collisionFreq_eq_integral]
    exact integral_congr_ae (ae_of_all _ hnorm)
  have i5 : Integrable (fun p : Vec3 × UnitSphere3 =>
      collisionKernelB v p.1 (WithLp.ofLp p.2.1) * unitMaxwellian p.1 *
        (q (postCollisionV v p.1 (WithLp.ofLp p.2.1)) +
          q (postCollisionVStar v p.1 (WithLp.ofLp p.2.1)) - q p.1))
      ((volume : Measure Vec3).prod sphereMeasure3) :=
    ((i1.add i2).sub i3).congr (ae_of_all _ fun p => by simp only [Pi.add_apply, Pi.sub_apply]; ring)
  have e : ∀ p : Vec3 × UnitSphere3,
      collisionKernelB v p.1 (WithLp.ofLp p.2.1) * unitMaxwellian p.1 * pairDiff q v p.1 (WithLp.ofLp p.2.1) =
      collisionKernelB v p.1 (WithLp.ofLp p.2.1) * unitMaxwellian p.1 *
        (q (postCollisionV v p.1 (WithLp.ofLp p.2.1)) +
          q (postCollisionVStar v p.1 (WithLp.ofLp p.2.1)) - q p.1) -
      collisionKernelB v p.1 (WithLp.ofLp p.2.1) * unitMaxwellian p.1 * q v := fun p => by
    unfold pairDiff; ring
  have i6 : Integrable (fun p : Vec3 × UnitSphere3 =>
      collisionKernelB v p.1 (WithLp.ofLp p.2.1) * unitMaxwellian p.1 * pairDiff q v p.1 (WithLp.ofLp p.2.1))
      ((volume : Measure Vec3).prod sphereMeasure3) := by
    simp only [e]; exact i5.sub (i4.mul_const _)
  unfold linBoltzOpVel
  rw [← integral_prod _ i6]
  simp only [e]
  rw [integral_sub i5 (i4.mul_const _), integral_mul_const, hloss, hId, ← mul_assoc,
    ← Real.rpow_add (M_pos v), neg_add_cancel, Real.rpow_zero, one_mul]
  ring

end HardSphereFluctuations.Lemma62.H2
