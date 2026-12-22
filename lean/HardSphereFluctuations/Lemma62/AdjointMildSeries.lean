-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.AdjointCommon
public import HardSphereFluctuations.Lemma62.AdjointSpaces
public import HardSphereFluctuations.Lemma62.H1
public import HardSphereFluctuations.Lemma62.H3
public import HardSphereFluctuations.Lemma62.H4
import HardSphereFluctuations.Lemma62.H3_Collision
import HardSphereFluctuations.Proofs.CarlemanCollisionIdentity
import HardSphereFluctuations.Proofs.OperatorAndBackground
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

@[expose] public section

/-!
One collision step of the mild series with a Gaussian loss in `H^1_x`, convergence of the series in
`L²([0,t], V_ϖ^1)`, and the unique extension of the field with its variance bound to the energy space.
-/

namespace HardSphereFluctuations.Lemma62.MildSeries

open scoped BigOperators
open MeasureTheory Set HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Spaces

/-- The adjoint collision operator with a background that depends on `x`:
`(K_F h)(x, v) = ∫_{ℝ³} ∫_{S²} B(v, v_*, ω) F(x, v_*) Δh(x, v, v_*, ω) dσ(ω) dv_*`. -/
noncomputable def spatialCollOp (F h : Vec3 → Vec3 → ℝ) (x v : Vec3) : ℝ :=
  ∫ vStar : Vec3, ∫ ω : UnitSphere3,
    collisionKernelB v vStar (WithLp.ofLp ω.1) * F x vStar *
      pairDiff (h x) v vStar (WithLp.ofLp ω.1) ∂sphereMeasure3

/-- Spatial `H^1_x` squared norm at fixed velocity `v`:
`‖h(·, v)‖_{H^1_x}² = ∫ |h(x, v)|² dx + ∑_j ∫ |∂_{x_j} h(x, v)|² dx`. -/
noncomputable def spatialH1NormSqAt (h : Vec3 → Vec3 → ℝ) (v : Vec3) : ℝ :=
  (∫ x : Vec3, (h x v) ^ 2) + ∑ j : Fin 3, ∫ x : Vec3, (gradX h j x v) ^ 2

/-! ### Elementary bounds in velocity space -/

private lemma norm3_sq' (v : Vec3) : norm3 v ^ 2 = normSq3 v := Real.sq_sqrt (normSq3_nonneg v)

private lemma continuous_normSq3' : Continuous normSq3 := by
  unfold normSq3 dot3; fun_prop

private lemma continuous_norm3' : Continuous norm3 :=
  Real.continuous_sqrt.comp continuous_normSq3'

/-- Elastic energy conservation `|v'|² + |v_*'|² = |v|² + |v_*|²`. -/
private lemma energy_conservation (v w ω : Vec3) (hω : normSq3 ω = 1) :
    normSq3 (postCollisionV v w ω) + normSq3 (postCollisionVStar v w ω) =
      normSq3 v + normSq3 w := by
  simp only [normSq3, dot3, postCollisionV, postCollisionVStar, sub3, Fin.sum_univ_three] at hω ⊢
  linear_combination
    2 * ((v 0 - w 0) * ω 0 + (v 1 - w 1) * ω 1 + (v 2 - w 2) * ω 2) ^ 2 * hω

/-- Relative speed bound `|v - w| ≤ 2 (1 + |v|) (1 + |w|)`. -/
private lemma relSpeed_le (v w : Vec3) :
    norm3 (sub3 v w) ≤ 2 * ((1 + norm3 v) * (1 + norm3 w)) := by
  have hv := norm3_nonneg v
  have hw := norm3_nonneg w
  have hsq : normSq3 (sub3 v w) ≤ 2 * normSq3 v + 2 * normSq3 w := by
    simp only [normSq3, dot3, sub3, Fin.sum_univ_three]
    nlinarith [sq_nonneg (v 0 + w 0), sq_nonneg (v 1 + w 1), sq_nonneg (v 2 + w 2)]
  have hvw := mul_nonneg hv hw
  have hle : norm3 (sub3 v w) ≤ 2 * (norm3 v + norm3 w) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [norm3_sq' v, norm3_sq' w, sq_nonneg (norm3 v), sq_nonneg (norm3 w)]
  nlinarith

/-- Gaussian absorption of one speed factor: `(1 + r) e^{-d r²} ≤ 1 + (2 d)^{-1/2}`. -/
private lemma one_add_mul_exp_le {d : ℝ} (hd : 0 < d) (r : ℝ) :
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

private lemma integrable_gaussian {c : ℝ} (hc : 0 < c) :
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

/-- Integrability of the speed-weighted Gaussian `(1 + |w|) e^{-c |w|²}`. -/
private lemma integrable_speed_gaussian {c : ℝ} (hc : 0 < c) :
    Integrable (fun w : Vec3 => (1 + norm3 w) * Real.exp (-(c * normSq3 w))) volume := by
  have hdom := (integrable_gaussian (c := c / 2) (by positivity)).const_mul
    (1 + (2 * (c / 2)) ^ (-(1 : ℝ) / 2))
  have hcont : Continuous (fun w : Vec3 => (1 + norm3 w) * Real.exp (-(c * normSq3 w))) :=
    (continuous_const.add continuous_norm3').mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_normSq3').neg)
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun w => ?_)
  have hw := norm3_nonneg w
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith) (Real.exp_pos _).le)]
  have hsplit : Real.exp (-(c * normSq3 w)) =
      Real.exp (-(c / 2 * norm3 w ^ 2)) * Real.exp (-(c / 2 * normSq3 w)) := by
    rw [← Real.exp_add, norm3_sq']
    congr 1
    ring
  rw [hsplit, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (one_add_mul_exp_le (by positivity) (norm3 w)) (Real.exp_pos _).le

private lemma half_le_exp (w : Vec3) : halfMaxwellian w ≤ Real.exp (-(normSq3 w) / 4) := by
  rw [H3.halfMaxwellian_eq]
  exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.sqrt_le_one.mpr H3.maxwellian_const_le_one)

/-! ### Measurability of the collision primitives -/

private lemma meas_sph : Measurable (fun ω : UnitSphere3 => (WithLp.ofLp ω.1 : Vec3)) :=
  ((PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).comp continuous_subtype_val).measurable

section Meas
variable {α : Type*} [MeasurableSpace α] {f g s y : α → Vec3}

private lemma meas_apply (hf : Measurable f) (i : Fin 3) : Measurable fun a => f a i :=
  (measurable_pi_apply i).comp hf

private lemma meas_dot3 (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a => dot3 (f a) (g a) :=
  Finset.measurable_sum _ fun i _ => (meas_apply hf i).mul (meas_apply hg i)

private lemma meas_sub3 (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a => sub3 (f a) (g a) :=
  Measurable.of_eval fun i => (meas_apply hf i).sub (meas_apply hg i)

private lemma meas_B (hf : Measurable f) (hg : Measurable g) (hs : Measurable s) :
    Measurable fun a => collisionKernelB (f a) (g a) (s a) :=
  measurable_const.max (meas_dot3 (meas_sub3 hf hg) hs)

private lemma meas_post (hf : Measurable f) (hg : Measurable g) (hs : Measurable s) :
    Measurable fun a => postCollisionV (f a) (g a) (s a) :=
  Measurable.of_eval fun i =>
    (meas_apply hf i).sub ((meas_dot3 (meas_sub3 hf hg) hs).mul (meas_apply hs i))

private lemma meas_postStar (hf : Measurable f) (hg : Measurable g) (hs : Measurable s) :
    Measurable fun a => postCollisionVStar (f a) (g a) (s a) :=
  Measurable.of_eval fun i =>
    (meas_apply hg i).add ((meas_dot3 (meas_sub3 hf hg) hs).mul (meas_apply hs i))

private lemma meas_pairDiff {u : Vec3 → Vec3 → ℝ} (hu : Measurable (Function.uncurry u))
    (hy : Measurable y) (hf : Measurable f) (hg : Measurable g) (hs : Measurable s) :
    Measurable fun a => pairDiff (u (y a)) (f a) (g a) (s a) :=
  (((hu.comp (hy.prodMk (meas_post hf hg hs))).add
    (hu.comp (hy.prodMk (meas_postStar hf hg hs)))).sub
    (hu.comp (hy.prodMk hf))).sub (hu.comp (hy.prodMk hg))

end Meas

private instance sphFinite : IsFiniteMeasure sphereMeasure3 := H3.sphere_finite

/-- The product measure `dv_* dσ(ω)`. -/
private noncomputable abbrev nuS : Measure (Vec3 × UnitSphere3) :=
  (volume : Measure Vec3).prod sphereMeasure3

/-- Collision weight `B(v, v_*, ω) ϖ(v_*)`. -/
private noncomputable def wB (v : Vec3) (q : Vec3 × UnitSphere3) : ℝ :=
  collisionKernelB v q.1 (WithLp.ofLp q.2.1) * halfMaxwellian q.1

/-- Collision-invariant Gaussian factor `e^{a (|v|² + |v_*|²)}`. -/
private noncomputable def gE (a : ℝ) (v : Vec3) (q : Vec3 × UnitSphere3) : ℝ :=
  Real.exp (a * (normSq3 v + normSq3 q.1))

private lemma wB_nonneg (v : Vec3) (q : Vec3 × UnitSphere3) : 0 ≤ wB v q :=
  mul_nonneg (le_max_left _ _) (halfMaxwellian_pos _).le

private lemma gE_pos (a : ℝ) (v : Vec3) (q : Vec3 × UnitSphere3) : 0 < gE a v q := Real.exp_pos _

private lemma meas_sph_snd : Measurable fun q : Vec3 × UnitSphere3 => (WithLp.ofLp q.2.1 : Vec3) :=
  meas_sph.comp measurable_snd

private lemma meas_wB (v : Vec3) : Measurable (wB v) :=
  (meas_B measurable_const measurable_fst meas_sph_snd).mul
    (continuous_halfMaxwellian.measurable.comp measurable_fst)

private lemma meas_gE (a : ℝ) (v : Vec3) : Measurable (gE a v) :=
  Real.measurable_exp.comp (measurable_const.mul
    (measurable_const.add (continuous_normSq3'.measurable.comp measurable_fst)))

private lemma meas_spatialCollOp {G u : Vec3 → Vec3 → ℝ} (hG : Measurable (Function.uncurry G))
    (hu : Measurable (Function.uncurry u)) (v : Vec3) :
    Measurable fun x : Vec3 => spatialCollOp G u x v := by
  have h1 : Measurable fun z : (Vec3 × Vec3) × UnitSphere3 => z.1.1 := by fun_prop
  have h2 : Measurable fun z : (Vec3 × Vec3) × UnitSphere3 => z.1.2 := by fun_prop
  have h3 : Measurable fun z : (Vec3 × Vec3) × UnitSphere3 => (WithLp.ofLp z.2.1 : Vec3) :=
    meas_sph.comp measurable_snd
  have hF : StronglyMeasurable (Function.uncurry fun (p : Vec3 × Vec3) (ω : UnitSphere3) =>
      collisionKernelB v p.2 (WithLp.ofLp ω.1) * G p.1 p.2 *
        pairDiff (u p.1) v p.2 (WithLp.ofLp ω.1)) :=
    (((meas_B measurable_const h2 h3).mul (hG.comp (h1.prodMk h2))).mul
      (meas_pairDiff hu h1 measurable_const h2 h3)).stronglyMeasurable
  have hF2 : StronglyMeasurable (Function.uncurry fun (x w : Vec3) => ∫ ω : UnitSphere3,
      collisionKernelB v w (WithLp.ofLp ω.1) * G x w *
        pairDiff (u x) v w (WithLp.ofLp ω.1) ∂sphereMeasure3) :=
    hF.integral_prod_right (ν := sphereMeasure3)
  exact (hF2.integral_prod_right (ν := (volume : Measure Vec3))).measurable

/-! ### Cauchy–Schwarz and Tonelli for the collision operator -/

/-- Weighted Cauchy–Schwarz `(∫ W |D|)² ≤ (∫ W E) (∫ W E⁻¹ D²)`. -/
private lemma cs_weight {α : Type*} [MeasurableSpace α] (μ : Measure α) {W E D : α → ℝ}
    (hW : ∀ a, 0 ≤ W a) (hE : ∀ a, 0 < E a)
    (hWm : Measurable W) (hEm : Measurable E) (hDm : Measurable D) :
    (∫⁻ a, ENNReal.ofReal (W a * |D a|) ∂μ) ^ 2 ≤
      (∫⁻ a, ENNReal.ofReal (W a * E a) ∂μ) *
        ∫⁻ a, ENNReal.ofReal (W a * (E a)⁻¹ * (D a) ^ 2) ∂μ := by
  have h1 : ∀ a, 0 ≤ W a * E a := fun a => mul_nonneg (hW a) (hE a).le
  have h2 : ∀ a, 0 ≤ W a * (E a)⁻¹ * (D a) ^ 2 := fun a =>
    mul_nonneg (mul_nonneg (hW a) (inv_nonneg.mpr (hE a).le)) (sq_nonneg _)
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (f := fun a => ENNReal.ofReal (Real.sqrt (W a * E a)))
    (g := fun a => ENNReal.ofReal (Real.sqrt (W a * (E a)⁻¹ * (D a) ^ 2)))
    (hWm.mul hEm).sqrt.ennreal_ofReal.aemeasurable
    ((hWm.mul hEm.inv).mul (hDm.pow_const 2)).sqrt.ennreal_ofReal.aemeasurable
  have hsqrt : ∀ X : ENNReal, (X ^ (1 / (2 : ℝ))) ^ 2 = X := fun X => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  have hrp : ∀ r : ℝ, 0 ≤ r → ENNReal.ofReal (Real.sqrt r) ^ (2 : ℝ) = ENNReal.ofReal r := by
    intro r hr
    rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hr]
  have hpt : ∀ a, ENNReal.ofReal (Real.sqrt (W a * E a)) *
      ENNReal.ofReal (Real.sqrt (W a * (E a)⁻¹ * (D a) ^ 2)) = ENNReal.ofReal (W a * |D a|) := by
    intro a
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← Real.sqrt_mul (h1 a)]
    congr 1
    have hE0 := (hE a).ne'
    rw [show W a * E a * (W a * (E a)⁻¹ * D a ^ 2) = (W a * |D a|) ^ 2 by
      rw [mul_pow, sq_abs]; field_simp]
    exact Real.sqrt_sq (mul_nonneg (hW a) (abs_nonneg _))
  simp only [Pi.mul_apply, hpt, hrp _ (h1 _), hrp _ (h2 _)] at hH
  have hSq := pow_le_pow_left₀ zero_le hH 2
  rwa [mul_pow, hsqrt, hsqrt] at hSq

/-- Weighted collision mass: `∫∫ B ϖ_* e^{a(|v|²+|v_*|²)} dσ dv_* ≤ C₁ (1 + |v|) e^{a|v|²}`. -/
private lemma weight_lint : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ a : ℝ, a ≤ 1 / 8 → ∀ v : Vec3,
    ∫⁻ q, ENNReal.ofReal (wB v q * gE a v q) ∂nuS ≤
      ENNReal.ofReal (C₁ * (1 + norm3 v) * Real.exp (a * normSq3 v)) := by
  have hInt := integrable_speed_gaussian (c := 1 / 8) (by norm_num)
  have hnn : ∀ w : Vec3, 0 ≤ (1 + norm3 w) * Real.exp (-(1 / 8 * normSq3 w)) := fun w =>
    mul_nonneg (by linarith [norm3_nonneg w]) (Real.exp_pos _).le
  set J : ℝ := ∫ w : Vec3, (1 + norm3 w) * Real.exp (-(1 / 8 * normSq3 w)) with hJ
  have hJ0 : 0 ≤ J := integral_nonneg hnn
  have hpi := Real.pi_pos
  refine ⟨2 * Real.pi * J + 1, by positivity, fun a ha v => ?_⟩
  have hv := norm3_nonneg v
  have hm : Measurable fun q : Vec3 × UnitSphere3 => ENNReal.ofReal (wB v q * gE a v q) :=
    ((meas_wB v).mul (meas_gE a v)).ennreal_ofReal
  rw [lintegral_prod _ hm.aemeasurable]
  calc _ ≤ ∫⁻ w : Vec3, ENNReal.ofReal (2 * Real.pi * (1 + norm3 v) * Real.exp (a * normSq3 v)) *
        ENNReal.ofReal ((1 + norm3 w) * Real.exp (-(1 / 8 * normSq3 w))) := by
        refine lintegral_mono fun w => ?_
        have hw := norm3_nonneg w
        have hϖ := (halfMaxwellian_pos w).le
        set c : ℝ := halfMaxwellian w * Real.exp (a * (normSq3 v + normSq3 w)) with hc
        have hc0 : 0 ≤ c := mul_nonneg hϖ (Real.exp_pos _).le
        have hin : ∀ ω : UnitSphere3, ENNReal.ofReal (wB v (w, ω) * gE a v (w, ω)) =
            ENNReal.ofReal (max 0 (dot3 (sub3 v w) (WithLp.ofLp ω.1))) * ENNReal.ofReal c := by
          intro ω
          rw [← ENNReal.ofReal_mul (le_max_left _ _)]
          simp only [wB, gE, collisionKernelB, hc]
          rw [mul_assoc]
        simp only [hin]
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, Proofs.sphere_pos_dot_lintegral,
          ← ENNReal.ofReal_mul (mul_nonneg hpi.le (norm3_nonneg _)),
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hcle : c ≤ Real.exp (a * normSq3 v) * Real.exp (-(1 / 8 * normSq3 w)) := by
          calc c ≤ Real.exp (-(normSq3 w) / 4) * Real.exp (a * (normSq3 v + normSq3 w)) :=
                mul_le_mul_of_nonneg_right (half_le_exp w) (Real.exp_pos _).le
            _ ≤ _ := by
                rw [← Real.exp_add, ← Real.exp_add]
                refine Real.exp_le_exp.mpr ?_
                nlinarith [mul_le_mul_of_nonneg_right ha (normSq3_nonneg w)]
        calc Real.pi * norm3 (sub3 v w) * c
            ≤ Real.pi * (2 * ((1 + norm3 v) * (1 + norm3 w))) *
              (Real.exp (a * normSq3 v) * Real.exp (-(1 / 8 * normSq3 w))) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (relSpeed_le v w) hpi.le) hcle hc0
                (by positivity)
          _ = _ := by ring
    _ = ENNReal.ofReal (2 * Real.pi * (1 + norm3 v) * Real.exp (a * normSq3 v)) *
        ENNReal.ofReal J := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hJ,
          ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ hnn)]
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have : 0 ≤ (1 + norm3 v) * Real.exp (a * normSq3 v) := by positivity
        linarith [show (2 * Real.pi * J + 1) * (1 + norm3 v) * Real.exp (a * normSq3 v) =
          2 * Real.pi * (1 + norm3 v) * Real.exp (a * normSq3 v) * J +
            (1 + norm3 v) * Real.exp (a * normSq3 v) by ring]

/-- Pointwise Cauchy–Schwarz bound for the collision operator at fixed `(x, v)`. -/
private lemma collOp_sq_le {C_F : ℝ} (hCF : 0 ≤ C_F) {G u : Vec3 → Vec3 → ℝ}
    (hu : Measurable (Function.uncurry u))
    (hGb : ∀ x v : Vec3, |G x v| ≤ C_F * halfMaxwellian v) (a : ℝ) (x v : Vec3) :
    ENNReal.ofReal ((spatialCollOp G u x v) ^ 2) ≤
      ENNReal.ofReal (C_F ^ 2) * ((∫⁻ q, ENNReal.ofReal (wB v q * gE a v q) ∂nuS) *
        ∫⁻ q, ENNReal.ofReal (wB v q * (gE a v q)⁻¹ *
          (pairDiff (u x) v q.1 (WithLp.ofLp q.2.1)) ^ 2) ∂nuS) := by
  have hDm : Measurable fun q : Vec3 × UnitSphere3 =>
      pairDiff (u x) v q.1 (WithLp.ofLp q.2.1) :=
    meas_pairDiff hu measurable_const measurable_const measurable_fst meas_sph_snd
  have hm : Measurable fun q : Vec3 × UnitSphere3 =>
      ENNReal.ofReal (wB v q * |pairDiff (u x) v q.1 (WithLp.ofLp q.2.1)|) :=
    ((meas_wB v).mul (continuous_abs.measurable.comp hDm)).ennreal_ofReal
  have hA : ‖spatialCollOp G u x v‖ₑ ≤ ENNReal.ofReal C_F *
      ∫⁻ q, ENNReal.ofReal (wB v q * |pairDiff (u x) v q.1 (WithLp.ofLp q.2.1)|) ∂nuS := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_prod _ (hm.const_mul _).aemeasurable]
    unfold spatialCollOp
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun w => ?_)
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun ω => ?_)
    have hB : 0 ≤ collisionKernelB v w (WithLp.ofLp ω.1) := le_max_left _ _
    dsimp only
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul hCF]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hB]
    calc _ ≤ collisionKernelB v w (WithLp.ofLp ω.1) * (C_F * halfMaxwellian w) *
          |pairDiff (u x) v w (WithLp.ofLp ω.1)| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hGb x w) hB) (abs_nonneg _)
      _ = _ := by unfold wB; ring
  have hLHS : ENNReal.ofReal ((spatialCollOp G u x v) ^ 2) = ‖spatialCollOp G u x v‖ₑ ^ 2 := by
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  rw [hLHS, ENNReal.ofReal_pow hCF]
  refine (pow_le_pow_left₀ zero_le hA 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul' le_rfl
    (cs_weight nuS (wB_nonneg v) (gE_pos a v) (meas_wB v) (meas_gE a v) hDm)

/-- `x`-integrated pair-difference bound, using elastic energy conservation. -/
private lemma pairDiff_lint_le {a M : ℝ} (ha : 0 ≤ a) {u : Vec3 → Vec3 → ℝ}
    (hu : Measurable (Function.uncurry u))
    (hub : ∀ v : Vec3, ∫⁻ x : Vec3, ENNReal.ofReal ((u x v) ^ 2) ≤
      ENNReal.ofReal ((M * Real.exp (a * normSq3 v)) ^ 2)) (v : Vec3) (q : Vec3 × UnitSphere3) :
    ∫⁻ x : Vec3, ENNReal.ofReal ((pairDiff (u x) v q.1 (WithLp.ofLp q.2.1)) ^ 2) ≤
      ENNReal.ofReal (16 * M ^ 2 * gE a v q ^ 2) := by
  obtain ⟨w, ω⟩ := q
  dsimp only
  have hE := energy_conservation v w (WithLp.ofLp ω.1) (H3.sphere_normSq ω)
  set p := postCollisionV v w (WithLp.ofLp ω.1) with hp
  set r := postCollisionVStar v w (WithLp.ofLp ω.1) with hr
  set R : ℝ := M ^ 2 * gE a v (w, ω) ^ 2 with hR
  have hR0 : 0 ≤ R := by positivity
  have hterm : ∀ z : Vec3, normSq3 z ≤ normSq3 v + normSq3 w →
      ∫⁻ x : Vec3, ENNReal.ofReal ((u x z) ^ 2) ≤ ENNReal.ofReal R := by
    intro z hz
    refine (hub z).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_pow, hR]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le ?_ 2) (sq_nonneg M)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz ha)
  have hum : ∀ z : Vec3, Measurable fun x : Vec3 => ENNReal.ofReal ((u x z) ^ 2) := fun z =>
    ((hu.comp (measurable_id.prodMk measurable_const)).pow_const 2).ennreal_ofReal
  have nv := normSq3_nonneg v
  have nw := normSq3_nonneg w
  have np := normSq3_nonneg p
  have nr := normSq3_nonneg r
  calc _ ≤ ∫⁻ x : Vec3, ENNReal.ofReal 4 * (ENNReal.ofReal ((u x p) ^ 2) +
        (ENNReal.ofReal ((u x r) ^ 2) + (ENNReal.ofReal ((u x v) ^ 2) +
          ENNReal.ofReal ((u x w) ^ 2)))) := by
        refine lintegral_mono fun x => ?_
        dsimp only
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by norm_num)]
        refine ENNReal.ofReal_le_ofReal ?_
        unfold pairDiff
        rw [← hp, ← hr]
        nlinarith [sq_nonneg (u x p - u x r), sq_nonneg (u x p + u x v),
          sq_nonneg (u x p + u x w), sq_nonneg (u x r + u x v), sq_nonneg (u x r + u x w),
          sq_nonneg (u x v - u x w)]
    _ ≤ ENNReal.ofReal 4 * (ENNReal.ofReal R + (ENNReal.ofReal R +
          (ENNReal.ofReal R + ENNReal.ofReal R))) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left (hum p),
          lintegral_add_left (hum r), lintegral_add_left (hum v)]
        exact mul_le_mul' le_rfl (add_le_add (hterm p (by linarith)) (add_le_add
          (hterm r (by linarith)) (add_le_add (hterm v (by linarith)) (hterm w (by linarith)))))
    _ = _ := by
        rw [← ENNReal.ofReal_add hR0 hR0, ← ENNReal.ofReal_add hR0 (by positivity),
          ← ENNReal.ofReal_add hR0 (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        rw [hR]; ring

/-- `L²_x` one-component collision bound with Gaussian velocity growth. -/
private lemma component_bound : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (a C_F M : ℝ), 0 ≤ a → a ≤ 1 / 8 →
    0 ≤ C_F → 0 ≤ M → ∀ G u : Vec3 → Vec3 → ℝ,
      Measurable (Function.uncurry G) → Measurable (Function.uncurry u) →
      (∀ x v : Vec3, |G x v| ≤ C_F * halfMaxwellian v) →
      (∀ v : Vec3, Integrable (fun x : Vec3 => (u x v) ^ 2) volume) →
      (∀ v : Vec3, ∫ x : Vec3, (u x v) ^ 2 ≤ (M * Real.exp (a * normSq3 v)) ^ 2) →
      ∀ v : Vec3, Integrable (fun x : Vec3 => (spatialCollOp G u x v) ^ 2) volume ∧
        ∫ x : Vec3, (spatialCollOp G u x v) ^ 2 ≤
          (4 * C₁ * C_F * M * (1 + norm3 v) * Real.exp (a * normSq3 v)) ^ 2 := by
  obtain ⟨C₁, hC₁, hmass⟩ := weight_lint
  refine ⟨C₁, hC₁, fun a C_F M ha ha8 hCF hM G u hG hu hGb huI hub v => ?_⟩
  have hv := norm3_nonneg v
  set K : ℝ := C₁ * (1 + norm3 v) * Real.exp (a * normSq3 v) with hK
  have hK0 : 0 ≤ K := by positivity
  have hmassv : ∫⁻ q, ENNReal.ofReal (wB v q * gE a v q) ∂nuS ≤ ENNReal.ofReal K := hmass a ha8 v
  have hub' : ∀ v : Vec3, ∫⁻ x : Vec3, ENNReal.ofReal ((u x v) ^ 2) ≤
      ENNReal.ofReal ((M * Real.exp (a * normSq3 v)) ^ 2) := fun z => by
    rw [← ofReal_integral_eq_lintegral_ofReal (huI z) (ae_of_all _ fun x => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hub z)
  have hjoint : Measurable (Function.uncurry fun (x : Vec3) (q : Vec3 × UnitSphere3) =>
      ENNReal.ofReal (wB v q * (gE a v q)⁻¹ *
        (pairDiff (u x) v q.1 (WithLp.ofLp q.2.1)) ^ 2)) := by
    have h2 : Measurable fun z : Vec3 × (Vec3 × UnitSphere3) => z.2.1 := by fun_prop
    exact ((((meas_wB v).comp measurable_snd).mul ((meas_gE a v).comp measurable_snd).inv).mul
      ((meas_pairDiff hu measurable_fst measurable_const h2
        (meas_sph_snd.comp measurable_snd)).pow_const 2)).ennreal_ofReal
  have hdiss : ∫⁻ x : Vec3, ∫⁻ q, ENNReal.ofReal (wB v q * (gE a v q)⁻¹ *
      (pairDiff (u x) v q.1 (WithLp.ofLp q.2.1)) ^ 2) ∂nuS ≤
      ENNReal.ofReal (16 * M ^ 2) * ENNReal.ofReal K := by
    rw [lintegral_lintegral_swap hjoint.aemeasurable]
    calc _ ≤ ∫⁻ q, ENNReal.ofReal (16 * M ^ 2) * ENNReal.ofReal (wB v q * gE a v q) ∂nuS := by
          refine lintegral_mono fun q => ?_
          have hW := wB_nonneg v q
          have hE := gE_pos a v q
          have hWE : 0 ≤ wB v q * (gE a v q)⁻¹ := mul_nonneg hW (inv_nonneg.mpr hE.le)
          simp only [ENNReal.ofReal_mul hWE]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine (mul_le_mul' le_rfl (pairDiff_lint_le ha hu hub' v q)).trans (le_of_eq ?_)
          rw [← ENNReal.ofReal_mul hWE, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have := hE.ne'
          field_simp
      _ ≤ _ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact mul_le_mul' le_rfl hmassv
  have hfin : ∫⁻ x : Vec3, ENNReal.ofReal ((spatialCollOp G u x v) ^ 2) ≤
      ENNReal.ofReal ((4 * C₁ * C_F * M * (1 + norm3 v) * Real.exp (a * normSq3 v)) ^ 2) := by
    calc _ ≤ ∫⁻ x : Vec3, ENNReal.ofReal (C_F ^ 2 * K) *
          ∫⁻ q, ENNReal.ofReal (wB v q * (gE a v q)⁻¹ *
            (pairDiff (u x) v q.1 (WithLp.ofLp q.2.1)) ^ 2) ∂nuS := by
          refine lintegral_mono fun x => (collOp_sq_le hCF hu hGb a x v).trans ?_
          rw [ENNReal.ofReal_mul (sq_nonneg C_F), mul_assoc]
          exact mul_le_mul' le_rfl (mul_le_mul' hmassv le_rfl)
      _ ≤ ENNReal.ofReal (C_F ^ 2 * K) * (ENNReal.ofReal (16 * M ^ 2) * ENNReal.ofReal K) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact mul_le_mul' le_rfl hdiss
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [hK]; ring
  have hnn : ∀ x : Vec3, 0 ≤ (spatialCollOp G u x v) ^ 2 := fun x => sq_nonneg _
  have hInt : Integrable (fun x : Vec3 => (spatialCollOp G u x v) ^ 2) volume := by
    refine ⟨((meas_spatialCollOp hG hu v).pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hnn)]
    exact hfin.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hInt, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ hnn)] at hfin
  exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hfin

/-- One collision step in `H^1_x` with a Gaussian loss, for `spatialCollOp F h` with `|F(x, v)| ≤ C_F ϖ(v)` and
`|∇_x F(x, v)| ≤ C_F ϖ(v)`:
if `√(spatialH1NormSqAt h v) ≤ M_h e^{a |v|²}` with `0 ≤ a`, `0 < Δa`, `a + Δa < 1/8`, then
`√(spatialH1NormSqAt (spatialCollOp F h) v) ≤ C C_F (1 + (2 Δa)^{-1/2}) M_h e^{(a + Δa)|v|²}`. -/
theorem spatial_collision_step_H1x_gaussian_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ (a Δa C_F M_h : ℝ), 0 ≤ a → 0 < Δa → a + Δa < 1 / 8 → 0 ≤ C_F → 0 ≤ M_h →
        ∀ (F h : Vec3 → Vec3 → ℝ),
          Measurable (Function.uncurry F) →
          Measurable (Function.uncurry h) →
          (∀ j : Fin 3, Measurable (Function.uncurry (gradX F j)) ∧
            Measurable (Function.uncurry (gradX h j))) →
          (∀ x v : Vec3, |F x v| ≤ C_F * halfMaxwellian v) →
          (∀ j : Fin 3, ∀ x v : Vec3, |gradX F j x v| ≤ C_F * halfMaxwellian v) →
          (∀ j : Fin 3, ∀ x v : Vec3,
            gradX (spatialCollOp F h) j x v =
              spatialCollOp (gradX F j) h x v + spatialCollOp F (gradX h j) x v) →
          (∀ v : Vec3, Integrable (fun x : Vec3 => (h x v) ^ 2) volume ∧
            ∀ j : Fin 3, Integrable (fun x : Vec3 => (gradX h j x v) ^ 2) volume) →
          (∀ v : Vec3, Real.sqrt (spatialH1NormSqAt h v) ≤ M_h * Real.exp (a * normSq3 v)) →
          ∀ v : Vec3,
            Integrable (fun x : Vec3 => (spatialCollOp F h x v) ^ 2) volume ∧
            (∀ j : Fin 3, Integrable (fun x : Vec3 => (gradX (spatialCollOp F h) j x v) ^ 2) volume) ∧
            Real.sqrt (spatialH1NormSqAt (spatialCollOp F h) v) ≤
              C * C_F * (1 + (2 * Δa) ^ (-(1 : ℝ) / 2)) * M_h *
                Real.exp ((a + Δa) * normSq3 v) := by
  obtain ⟨C₁, hC₁, hcomp⟩ := component_bound
  refine ⟨16 * C₁, by positivity, ?_⟩
  intro a Δa C_F M_h ha hΔ hsum hCF hM F h hFm hhm hgm hF hgF hprod hInt hN v
  have hsplit : ∀ z : Vec3, spatialH1NormSqAt h z ≤ (M_h * Real.exp (a * normSq3 z)) ^ 2 :=
    fun z => (Real.sqrt_le_iff.mp (hN z)).2
  have hsq : ∀ f : Vec3 → ℝ, 0 ≤ ∫ x : Vec3, (f x) ^ 2 := fun f =>
    integral_nonneg fun x => sq_nonneg _
  have hb0 : ∀ z : Vec3, ∫ x : Vec3, (h x z) ^ 2 ≤ (M_h * Real.exp (a * normSq3 z)) ^ 2 := fun z =>
    (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hsq fun x => gradX h j x z)).trans
      (hsplit z)
  have hbj : ∀ (j : Fin 3) (z : Vec3), ∫ x : Vec3, (gradX h j x z) ^ 2 ≤
      (M_h * Real.exp (a * normSq3 z)) ^ 2 := fun j z =>
    ((Finset.single_le_sum (f := fun j : Fin 3 => ∫ x : Vec3, (gradX h j x z) ^ 2)
      (fun j _ => hsq fun x => gradX h j x z) (Finset.mem_univ j)).trans
      (le_add_of_nonneg_left (hsq fun x => h x z))).trans (hsplit z)
  have ha8 : a ≤ 1 / 8 := by linarith
  have hv := norm3_nonneg v
  set Q : ℝ := 4 * C₁ * C_F * M_h * (1 + norm3 v) * Real.exp (a * normSq3 v) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  obtain ⟨hI0, hB0⟩ := hcomp a C_F M_h ha ha8 hCF hM F h hFm hhm hF (fun z => (hInt z).1) hb0 v
  have hgrad : ∀ j : Fin 3,
      Integrable (fun x : Vec3 => (gradX (spatialCollOp F h) j x v) ^ 2) volume ∧
      ∫ x : Vec3, (gradX (spatialCollOp F h) j x v) ^ 2 ≤ 4 * Q ^ 2 := by
    intro j
    obtain ⟨hIA, hBA⟩ := hcomp a C_F M_h ha ha8 hCF hM (gradX F j) h (hgm j).1 hhm (hgF j)
      (fun z => (hInt z).1) hb0 v
    obtain ⟨hIB, hBB⟩ := hcomp a C_F M_h ha ha8 hCF hM F (gradX h j) hFm (hgm j).2 hF
      (fun z => (hInt z).2 j) (hbj j) v
    simp only [hprod j]
    have hdom := (hIA.const_mul 2).add (hIB.const_mul 2)
    have hpt : ∀ x : Vec3,
        (spatialCollOp (gradX F j) h x v + spatialCollOp F (gradX h j) x v) ^ 2 ≤
          2 * (spatialCollOp (gradX F j) h x v) ^ 2 + 2 * (spatialCollOp F (gradX h j) x v) ^ 2 :=
      fun x => by
        nlinarith [sq_nonneg (spatialCollOp (gradX F j) h x v - spatialCollOp F (gradX h j) x v)]
    have hIs : Integrable (fun x : Vec3 =>
        (spatialCollOp (gradX F j) h x v + spatialCollOp F (gradX h j) x v) ^ 2) volume := by
      refine hdom.mono' (((meas_spatialCollOp (hgm j).1 hhm v).add
        (meas_spatialCollOp hFm (hgm j).2 v)).pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun x => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hpt x
    refine ⟨hIs, (integral_mono hIs hdom hpt).trans ?_⟩
    have hadd := integral_add (hIA.const_mul 2) (hIB.const_mul 2)
    simp only [Pi.add_apply] at hadd ⊢
    rw [hadd, integral_const_mul, integral_const_mul]
    linarith
  refine ⟨hI0, fun j => (hgrad j).1, ?_⟩
  have hsum4 : Real.sqrt (spatialH1NormSqAt (spatialCollOp F h) v) ≤ 4 * Q := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    unfold spatialH1NormSqAt
    rw [Fin.sum_univ_three]
    nlinarith [(hgrad 0).2, (hgrad 1).2, (hgrad 2).2, sq_nonneg Q]
  have hspeed : 1 + norm3 v ≤
      (1 + (2 * Δa) ^ (-(1 : ℝ) / 2)) * Real.exp (Δa * normSq3 v) := by
    have habs := one_add_mul_exp_le hΔ (norm3 v)
    rwa [norm3_sq', Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at habs
  have hexp : Real.exp ((a + Δa) * normSq3 v) =
      Real.exp (a * normSq3 v) * Real.exp (Δa * normSq3 v) := by
    rw [← Real.exp_add, add_mul]
  calc _ ≤ 4 * Q := hsum4
    _ = (16 * C₁ * C_F * M_h * Real.exp (a * normSq3 v)) * (1 + norm3 v) := by rw [hQ]; ring
    _ ≤ (16 * C₁ * C_F * M_h * Real.exp (a * normSq3 v)) *
        ((1 + (2 * Δa) ^ (-(1 : ℝ) / 2)) * Real.exp (Δa * normSq3 v)) :=
      mul_le_mul_of_nonneg_left hspeed (by positivity)
    _ = _ := by rw [hexp]; ring

/-- Integrability of the `V_ϖ` weight against the Gaussian growth `e^{2 b |v|²}`, `b < 1/8`. -/
private lemma integrable_freq_half_gaussian {b : ℝ} (hb8 : b < 1 / 8) :
    Integrable (fun v : Vec3 => collisionFreq v * halfMaxwellian v *
      Real.exp (2 * b * normSq3 v)) volume := by
  obtain ⟨c₁, c₂, _, hc₂, hfreq⟩ := Proofs.collision_freq_comparable_proof
  have hdom := (integrable_speed_gaussian (c := 1 / 4 - 2 * b) (by linarith)).const_mul c₂
  have hcont : Continuous (fun v : Vec3 => collisionFreq v * halfMaxwellian v *
      Real.exp (2 * b * normSq3 v)) :=
    continuous_freq_mul_halfMaxwellian.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_normSq3'))
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun v => ?_)
  have hn := norm3_nonneg v
  have hϖ := (halfMaxwellian_pos v).le
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (collisionFreq_pos v).le hϖ) (Real.exp_pos _).le)]
  have hw : weightM v ≤ 1 + norm3 v := by
    unfold weightM
    refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
    nlinarith [norm3_sq' v]
  have h1 : collisionFreq v ≤ c₂ * (1 + norm3 v) :=
    (hfreq v).2.trans (mul_le_mul_of_nonneg_left hw hc₂.le)
  calc _ ≤ c₂ * (1 + norm3 v) * Real.exp (-(normSq3 v) / 4) * Real.exp (2 * b * normSq3 v) :=
        mul_le_mul_of_nonneg_right (mul_le_mul h1 (half_le_exp v) hϖ (by positivity))
          (Real.exp_pos _).le
    _ = _ := by
        rw [mul_assoc, ← Real.exp_add, mul_assoc]
        congr 3
        ring

/-- Tonelli in the `V_ϖ` phase-space norm for one component. -/
private lemma phaseV_component {b M : ℝ} (hb8 : b < 1 / 8) {g : Vec3 → Vec3 → ℝ}
    (hg : Measurable (Function.uncurry g))
    (hgI : ∀ v : Vec3, Integrable (fun x : Vec3 => (g x v) ^ 2) volume)
    (hgb : ∀ v : Vec3, ∫ x : Vec3, (g x v) ^ 2 ≤ (M * Real.exp (b * normSq3 v)) ^ 2) :
    Integrable (fun p : Vec3 × Vec3 => collisionFreq p.2 * halfMaxwellian p.2 * (g p.1 p.2) ^ 2)
      ((volume : Measure Vec3).prod (volume : Measure Vec3)) ∧
    Integrable (fun v : Vec3 => collisionFreq v * halfMaxwellian v * ∫ x : Vec3, (g x v) ^ 2)
      volume ∧
    phaseVNormSq halfMaxwellian g =
      ∫ v : Vec3, collisionFreq v * halfMaxwellian v * ∫ x : Vec3, (g x v) ^ 2 := by
  have hw0 : ∀ v : Vec3, 0 ≤ collisionFreq v * halfMaxwellian v := fun v =>
    mul_nonneg (collisionFreq_pos v).le (halfMaxwellian_pos v).le
  have hwm : Measurable fun v : Vec3 => collisionFreq v * halfMaxwellian v :=
    continuous_freq_mul_halfMaxwellian.measurable
  have hm : Measurable fun p : Vec3 × Vec3 =>
      collisionFreq p.2 * halfMaxwellian p.2 * (g p.1 p.2) ^ 2 :=
    (hwm.comp measurable_snd).mul (hg.pow_const 2)
  have hgm : Measurable fun v : Vec3 => ∫ x : Vec3, (g x v) ^ 2 := by
    have hs : StronglyMeasurable (Function.uncurry fun v x : Vec3 => (g x v) ^ 2) :=
      ((hg.comp measurable_swap).pow_const 2).stronglyMeasurable
    exact (hs.integral_prod_right (ν := (volume : Measure Vec3))).measurable
  have hIv : Integrable (fun v : Vec3 => collisionFreq v * halfMaxwellian v *
      ∫ x : Vec3, (g x v) ^ 2) volume := by
    refine ((integrable_freq_half_gaussian hb8).const_mul (M ^ 2)).mono'
      (hwm.mul hgm).aestronglyMeasurable (ae_of_all _ fun v => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hw0 v) (integral_nonneg fun x => sq_nonneg _))]
    refine (mul_le_mul_of_nonneg_left (hgb v) (hw0 v)).trans (le_of_eq ?_)
    rw [mul_pow, ← Real.exp_nat_mul]
    push_cast
    ring_nf
  have hI : Integrable (fun p : Vec3 × Vec3 =>
      collisionFreq p.2 * halfMaxwellian p.2 * (g p.1 p.2) ^ 2)
      ((volume : Measure Vec3).prod (volume : Measure Vec3)) := by
    refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun v => (hgI v).const_mul (collisionFreq v * halfMaxwellian v), hIv.congr (ae_of_all _ fun v => ?_)⟩
    dsimp only
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    exact (Real.norm_of_nonneg (mul_nonneg (hw0 v) (sq_nonneg _))).symm
  refine ⟨hI, hIv, ?_⟩
  unfold phaseVNormSq
  rw [integral_prod_symm _ hI]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  exact integral_const_mul (collisionFreq v * halfMaxwellian v) fun x : Vec3 => (g x v) ^ 2

/-- Functions with Gaussian growth lie in `V_ϖ^1`, and the mild series with the loss `Δa = b / n` in each step
converges, for `0 < b < 1/8`:
1. `∫_{ℝ³} λ(v) ϖ(v) e^{2 b |v|²} dv < ∞`, so any function `u` with `√(spatialH1NormSqAt u v) ≤ M e^{b |v|²}`
   has `phaseV1NormSq halfMaxwellian u ≤ C_b * M²`;
2. a series `∑_{n=0}^∞ u_n(s)` in a Banach space `E` with
   `‖u_n(s)‖ ≤ M₀ (C_κb s)^n / n! * (1 + √(n / b))^n` converges at every `s ∈ [0, T]`, and its sum is continuous, bounded
   and in `L²([0, T], E)`. -/
theorem gaussian_H1x_embeds_Vvarpi1_and_mild_series_converges :
    (∀ (b : ℝ), 0 < b → b < 1 / 8 →
      ∃ C_b : ℝ, 0 < C_b ∧
        Integrable (fun v : Vec3 => collisionFreq v * halfMaxwellian v * Real.exp (2 * b * normSq3 v)) volume ∧
        ∀ (M : ℝ), 0 ≤ M → ∀ (u : Vec3 → Vec3 → ℝ),
          Measurable (Function.uncurry u) →
          (∀ j : Fin 3, Measurable (Function.uncurry (gradX u j))) →
          (∀ v : Vec3, Integrable (fun x : Vec3 => (u x v) ^ 2) volume ∧
            ∀ j : Fin 3, Integrable (fun x : Vec3 => (gradX u j x v) ^ 2) volume) →
          (∀ v : Vec3, Real.sqrt (spatialH1NormSqAt u v) ≤ M * Real.exp (b * normSq3 v)) →
          Integrable (fun p : Vec3 × Vec3 => collisionFreq p.2 * halfMaxwellian p.2 * (u p.1 p.2) ^ 2)
            ((volume : Measure Vec3).prod (volume : Measure Vec3)) ∧
          (∀ j : Fin 3, Integrable (fun p : Vec3 × Vec3 =>
            collisionFreq p.2 * halfMaxwellian p.2 * (gradX u j p.1 p.2) ^ 2)
            ((volume : Measure Vec3).prod (volume : Measure Vec3))) ∧
          phaseV1NormSq halfMaxwellian u ≤ C_b * M ^ 2) ∧
    (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (C_κb T b M₀ : ℝ), 0 ≤ C_κb → 0 < T → 0 < b → b < 1 / 8 → 0 ≤ M₀ →
      ∀ (uTerm : ℕ → ℝ → E),
        (∀ n : ℕ, ContinuousOn (uTerm n) (Set.Icc 0 T)) →
        (∀ n : ℕ, ∀ s ∈ Set.Icc (0 : ℝ) T,
          ‖uTerm n s‖ ≤ M₀ * ((C_κb * s) ^ n / (n.factorial : ℝ) *
            (1 + Real.sqrt ((n : ℝ) / b)) ^ n)) →
        ∃ (uSum : ℝ → E) (M_tot : ℝ),
          0 ≤ M_tot ∧
          ContinuousOn uSum (Set.Icc 0 T) ∧
          (∀ s ∈ Set.Icc (0 : ℝ) T, HasSum (fun n => uTerm n s) (uSum s)) ∧
          (∀ s ∈ Set.Icc (0 : ℝ) T, ‖uSum s‖ ≤ M_tot) ∧
          MemLp uSum 2 (volume.restrict (Set.Icc (0 : ℝ) T))) := by
  refine ⟨?_, ?_⟩
  · intro b _ hb8
    have hGI := integrable_freq_half_gaussian hb8
    have hw0 : ∀ v : Vec3, 0 ≤ collisionFreq v * halfMaxwellian v := fun v =>
      mul_nonneg (collisionFreq_pos v).le (halfMaxwellian_pos v).le
    have hI0 : 0 ≤ ∫ v : Vec3, collisionFreq v * halfMaxwellian v *
        Real.exp (2 * b * normSq3 v) :=
      integral_nonneg fun v => mul_nonneg (hw0 v) (Real.exp_pos _).le
    refine ⟨(∫ v : Vec3, collisionFreq v * halfMaxwellian v *
      Real.exp (2 * b * normSq3 v)) + 1, by linarith, hGI, ?_⟩
    intro M _ u hu hgu hInt hN
    have hsplit : ∀ z : Vec3, spatialH1NormSqAt u z ≤ (M * Real.exp (b * normSq3 z)) ^ 2 :=
      fun z => (Real.sqrt_le_iff.mp (hN z)).2
    have hsq : ∀ f : Vec3 → ℝ, 0 ≤ ∫ x : Vec3, (f x) ^ 2 := fun f =>
      integral_nonneg fun x => sq_nonneg _
    have hb0 : ∀ z : Vec3, ∫ x : Vec3, (u x z) ^ 2 ≤ (M * Real.exp (b * normSq3 z)) ^ 2 :=
      fun z => (le_add_of_nonneg_right
        (Finset.sum_nonneg fun j _ => hsq fun x => gradX u j x z)).trans (hsplit z)
    have hbj : ∀ (j : Fin 3) (z : Vec3), ∫ x : Vec3, (gradX u j x z) ^ 2 ≤
        (M * Real.exp (b * normSq3 z)) ^ 2 := fun j z =>
      ((Finset.single_le_sum (f := fun j : Fin 3 => ∫ x : Vec3, (gradX u j x z) ^ 2)
        (fun j _ => hsq fun x => gradX u j x z) (Finset.mem_univ j)).trans
        (le_add_of_nonneg_left (hsq fun x => u x z))).trans (hsplit z)
    obtain ⟨hP0, hV0, hE0⟩ := phaseV_component hb8 hu (fun z => (hInt z).1) hb0
    have hj := fun j : Fin 3 =>
      phaseV_component hb8 (hgu j) (fun z => (hInt z).2 j) (hbj j)
    refine ⟨hP0, fun j => (hj j).1, ?_⟩
    have hsumI : Integrable (fun v : Vec3 => ∑ j : Fin 3, collisionFreq v * halfMaxwellian v *
        ∫ x : Vec3, (gradX u j x v) ^ 2) volume :=
      integrable_finsetSum _ fun j _ => (hj j).2.1
    have hEq : phaseV1NormSq halfMaxwellian u =
        ∫ v : Vec3, collisionFreq v * halfMaxwellian v * spatialH1NormSqAt u v := by
      unfold phaseV1NormSq
      rw [hE0, Finset.sum_congr rfl fun j _ => (hj j).2.2,
        ← integral_finsetSum _ fun j _ => (hj j).2.1, ← integral_add hV0 hsumI]
      refine integral_congr_ae (ae_of_all _ fun v => ?_)
      simp only [spatialH1NormSqAt, mul_add, Finset.mul_sum]
    have hEI : Integrable (fun v : Vec3 => collisionFreq v * halfMaxwellian v *
        spatialH1NormSqAt u v) volume := by
      refine (hV0.add hsumI).congr (ae_of_all _ fun v => ?_)
      simp only [Pi.add_apply, spatialH1NormSqAt, mul_add, Finset.mul_sum]
    rw [hEq]
    calc _ ≤ ∫ v : Vec3, collisionFreq v * halfMaxwellian v *
          Real.exp (2 * b * normSq3 v) * M ^ 2 := by
          refine integral_mono hEI (hGI.mul_const _) fun v => ?_
          refine (mul_le_mul_of_nonneg_left (hsplit v) (hw0 v)).trans (le_of_eq ?_)
          rw [mul_pow, ← Real.exp_nat_mul]
          push_cast
          ring_nf
      _ = (∫ v : Vec3, collisionFreq v * halfMaxwellian v *
          Real.exp (2 * b * normSq3 v)) * M ^ 2 := integral_mul_const _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg M)
  · intro E _ _ _ C_κb T b M₀ hC hT hb hb8 hM₀ uTerm hcont hbound
    have hmaj := ((H4.mild_collision_step_gaussian_bound_and_series.2 hC hT hb hb8).1).mul_left M₀
    set maj : ℕ → ℝ := fun n => M₀ * ((C_κb * T) ^ n / (n.factorial : ℝ) *
      (1 + Real.sqrt ((n : ℝ) / b)) ^ n) with hmajdef
    have hle : ∀ (n : ℕ), ∀ s ∈ Set.Icc (0 : ℝ) T, ‖uTerm n s‖ ≤ maj n := fun n s hs => by
      refine (hbound n s hs).trans (mul_le_mul_of_nonneg_left ?_ hM₀)
      have hs0 : 0 ≤ C_κb * s := mul_nonneg hC hs.1
      have hpow : (C_κb * s) ^ n ≤ (C_κb * T) ^ n :=
        pow_le_pow_left₀ hs0 (mul_le_mul_of_nonneg_left hs.2 hC) n
      gcongr
    have hmaj0 : ∀ n, 0 ≤ maj n := fun n => by
      have := mul_nonneg hC hT.le
      rw [hmajdef]
      positivity
    have hcs : ContinuousOn (fun s => ∑' n : ℕ, uTerm n s) (Set.Icc 0 T) :=
      continuousOn_tsum hcont hmaj hle
    have hbd : ∀ s ∈ Set.Icc (0 : ℝ) T, ‖∑' n : ℕ, uTerm n s‖ ≤ ∑' n, maj n := fun s hs =>
      tsum_of_norm_bounded hmaj.hasSum fun n => hle n s hs
    refine ⟨fun s => ∑' n : ℕ, uTerm n s, ∑' n, maj n, tsum_nonneg hmaj0, hcs, ?_, hbd, ?_⟩
    · exact fun s hs => (Summable.of_norm_bounded hmaj fun n => hle n s hs).hasSum
    · exact MemLp.of_bound (hcs.aestronglyMeasurable measurableSet_Icc) (∑' n, maj n)
        ((ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ hbd))

/-- Extension of the Gaussian field from a dense subspace `S_smooth ⊆ X` (eq. (6.9b)). Assume that
`‖Z_smooth t f‖² = initForm + bracketInt` for `t ∈ (0, T]` with the stated bounds on the two terms, and that
`‖Z_smooth 0 f‖² ≤ C_0 C_δ ‖f‖²`. Then for every `t ∈ [0, T]` there is a unique continuous linear map
`Z_ext : X →L[ℝ] L2Prob` that agrees with `Z_smooth t` on `S_smooth` and satisfies `‖Z_ext f‖² ≤ C_var ‖f‖²` on `X`. -/
theorem constructive_banach_field_variance_extension
    {X L2Prob : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup L2Prob] [NormedSpace ℝ L2Prob] [CompleteSpace L2Prob]
    (S_smooth : Submodule ℝ X) (hDense : Dense (S_smooth : Set X))
    (T δ C_0 C_δ C_E C_br κ : ℝ)
    (hT : 0 < T) (hδ : 0 < δ) (hC0 : 0 ≤ C_0) (hCδ : 0 ≤ C_δ)
    (hCE : 0 < C_E) (hCbr : 0 ≤ C_br) (hκ : 0 < κ)
    (Z_smooth : ℝ → S_smooth →ₗ[ℝ] L2Prob)
    (hSmoothCov : ∀ f : S_smooth,
      ‖Z_smooth 0 f‖ ^ 2 ≤ C_0 * C_δ * ‖(f : X)‖ ^ 2 ∧
      ∀ t ∈ Set.Ioc (0 : ℝ) T,
        ∃ (initForm bracketInt dissInt : ℝ),
          ‖Z_smooth t f‖ ^ 2 = initForm + bracketInt ∧
          initForm ≤ C_0 * C_δ * (C_E * ‖(f : X)‖ ^ 2) ∧
          bracketInt ≤ C_br * (κ ^ 2)⁻¹ * dissInt ∧
          (κ ^ 2)⁻¹ * (δ * dissInt) ≤ C_E * ‖(f : X)‖ ^ 2) :
    let C_var : ℝ := C_0 * C_δ * max 1 C_E + C_br * δ⁻¹ * C_E
    0 ≤ C_var ∧
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      ∃! Z_ext : X →L[ℝ] L2Prob,
        (∀ f : S_smooth, Z_ext f = Z_smooth t f) ∧
        Continuous (fun f : X => ‖Z_ext f‖ ^ 2) ∧
        ∀ f : X, ‖Z_ext f‖ ^ 2 ≤ C_var * ‖f‖ ^ 2 := by
  -- `hT` is not needed for the extension
  have _ := hT
  intro C_var
  have hmax1 : (1 : ℝ) ≤ max 1 C_E := le_max_left _ _
  have hmaxE : C_E ≤ max 1 C_E := le_max_right _ _
  have h0δ : 0 ≤ C_0 * C_δ := mul_nonneg hC0 hCδ
  have hbr : 0 ≤ C_br * δ⁻¹ * C_E := by positivity
  have hVar : 0 ≤ C_var := by positivity
  refine ⟨hVar, fun t ht => ?_⟩
  have hsmooth : ∀ f : S_smooth, ‖Z_smooth t f‖ ^ 2 ≤ C_var * ‖(f : X)‖ ^ 2 := by
    intro f
    have hf2 : 0 ≤ ‖(f : X)‖ ^ 2 := sq_nonneg _
    obtain ⟨hzero, hpos⟩ := hSmoothCov f
    rcases ht.1.eq_or_lt with h0 | h0
    · rw [← h0]
      refine hzero.trans (mul_le_mul_of_nonneg_right ?_ hf2)
      calc C_0 * C_δ = C_0 * C_δ * 1 := (mul_one _).symm
        _ ≤ C_0 * C_δ * max 1 C_E := mul_le_mul_of_nonneg_left hmax1 h0δ
        _ ≤ C_var := le_add_of_nonneg_right hbr
    · obtain ⟨initForm, bracketInt, dissInt, hEq, hInit, hBracket, hDiss⟩ := hpos t ⟨h0, ht.2⟩
      have hb : bracketInt ≤ C_br * δ⁻¹ * (C_E * ‖(f : X)‖ ^ 2) := by
        calc bracketInt ≤ C_br * (κ ^ 2)⁻¹ * dissInt := hBracket
          _ = C_br * δ⁻¹ * ((κ ^ 2)⁻¹ * (δ * dissInt)) := by field_simp
          _ ≤ C_br * δ⁻¹ * (C_E * ‖(f : X)‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hDiss (by positivity)
      have hi : initForm ≤ C_0 * C_δ * (max 1 C_E * ‖(f : X)‖ ^ 2) :=
        hInit.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmaxE hf2) h0δ)
      calc ‖Z_smooth t f‖ ^ 2 = initForm + bracketInt := hEq
        _ ≤ C_0 * C_δ * (max 1 C_E * ‖(f : X)‖ ^ 2) + C_br * δ⁻¹ * (C_E * ‖(f : X)‖ ^ 2) :=
          add_le_add hi hb
        _ = C_var * ‖(f : X)‖ ^ 2 := by simp only [C_var]; ring
  have hroot : ∀ r s : ℝ, 0 ≤ s → r ^ 2 ≤ C_var * s ^ 2 → r ≤ Real.sqrt C_var * s := by
    intro r s hs hrs
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) hs)
    rwa [mul_pow, Real.sq_sqrt hVar]
  obtain ⟨Z_ext, ⟨hagree, hbd⟩, huniq⟩ :=
    H3.energy_solution_completion_and_weighted_density.1 S_smooth hDense (Z_smooth t)
      (Real.sqrt C_var) (Real.sqrt_nonneg _)
      fun f => hroot _ _ (norm_nonneg _) (hsmooth f)
  refine ⟨Z_ext, ⟨hagree, Z_ext.continuous.norm.pow 2, fun f => ?_⟩, fun Z' hZ' => ?_⟩
  · calc ‖Z_ext f‖ ^ 2 ≤ (Real.sqrt C_var * ‖f‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hbd f) 2
      _ = C_var * ‖f‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hVar]
  · exact huniq Z' ⟨hZ'.1, fun f => hroot _ _ (norm_nonneg _) (hZ'.2.2 f)⟩

end HardSphereFluctuations.Lemma62.MildSeries
