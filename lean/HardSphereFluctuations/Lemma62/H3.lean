-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.AdjointCommon
import HardSphereFluctuations.Lemma62.H3_Collision
import HardSphereFluctuations.Proofs.OperatorAndBackground
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
The shear `Φ_τ` as an isometry, boundedness and Gårding inequality of the conjugated form in `H_ϖ^1`, extension of a
bounded solution operator from dense data, and density of compactly supported functions.
-/

namespace HardSphereFluctuations.Lemma62.H3

open scoped BigOperators
open MeasureTheory Set HardSphereFluctuations.Lemma62

/-! ### Free-transport shear -/

/-- The shear `(x, v) ↦ (x - c v, v)` on phase space. -/
private noncomputable def shear (c : ℝ) : (Vec3 × Vec3) ≃ᵐ (Vec3 × Vec3) where
  toFun p := (p.1 - c • p.2, p.2)
  invFun p := (p.1 + c • p.2, p.2)
  left_inv p := by simp
  right_inv p := by simp
  measurable_toFun := by
    change Measurable (fun p : Vec3 × Vec3 => (p.1 - c • p.2, p.2)); fun_prop
  measurable_invFun := by
    change Measurable (fun p : Vec3 × Vec3 => (p.1 + c • p.2, p.2)); fun_prop

private lemma mp_shear (c : ℝ) : MeasurePreserving (shear c)
    ((volume : Measure Vec3).prod (volume : Measure Vec3))
    ((volume : Measure Vec3).prod (volume : Measure Vec3)) := by
  have hm : Measurable (Function.uncurry fun (v x : Vec3) => x - c • v) := by
    change Measurable (fun p : Vec3 × Vec3 => p.2 - c • p.1); fun_prop
  have h1 : MeasurePreserving (fun p : Vec3 × Vec3 => (p.1, p.2 - c • p.1))
      ((volume : Measure Vec3).prod (volume : Measure Vec3))
      ((volume : Measure Vec3).prod (volume : Measure Vec3)) :=
    MeasurePreserving.skew_product (MeasurePreserving.id _) hm
      (ae_of_all _ fun v => (measurePreserving_sub_right (volume : Measure Vec3) (c • v)).map_eq)
  exact Measure.measurePreserving_swap.comp (h1.comp Measure.measurePreserving_swap)

private lemma transport_integral (Wt : Vec3 → ℝ) (κ τ : ℝ) (h : Vec3 → Vec3 → ℝ) :
    ∫ p : Vec3 × Vec3, Wt p.2 * (transportConj κ τ h p.1 p.2) ^ 2
      ∂((volume : Measure Vec3).prod (volume : Measure Vec3)) =
    ∫ p : Vec3 × Vec3, Wt p.2 * (h p.1 p.2) ^ 2
      ∂((volume : Measure Vec3).prod (volume : Measure Vec3)) :=
  (mp_shear (τ / κ)).integral_comp' (fun p : Vec3 × Vec3 => Wt p.2 * (h p.1 p.2) ^ 2)

private lemma gradX_transport (κ τ : ℝ) (h : Vec3 → Vec3 → ℝ) (j : Fin 3) (x v : Vec3) :
    gradX (transportConj κ τ h) j x v = transportConj κ τ (gradX h j) x v := by
  unfold gradX transportConj
  rw [fderiv_comp_sub (f := fun y : Vec3 => h y v)]

private lemma fderiv_apply_eq_freeTransport (h : Vec3 → Vec3 → ℝ) (y v : Vec3) :
    fderiv ℝ (fun z : Vec3 => h z v) y v = freeTransport h y v := by
  have hv : v = ∑ j : Fin 3, v j • (Pi.single j (1 : ℝ) : Vec3) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  unfold freeTransport gradX
  generalize hL : fderiv ℝ (fun z : Vec3 => h z v) y = L
  conv_lhs => rw [hv]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]

/-- The shear `(Φ_τ h)(x, v) = h(x - (τ / κ) v, v)` preserves the norms of `H_W`, `V_W`, `V_W'`, commutes with `∇_x`,
and satisfies `d/dτ [Φ_τ (h τ)] = Φ_τ (∂_τ h - κ⁻¹ T_v h)`. The sign is that of `τ = t - s`. `P` does not commute with
`Φ_τ`. -/
theorem free_transport_conjugation_isometry_and_deriv :
    (∀ (W : Vec3 → ℝ) (κ τ : ℝ) (h : Vec3 → Vec3 → ℝ),
      phaseNormSq W (transportConj κ τ h) = phaseNormSq W h ∧
      phaseVNormSq W (transportConj κ τ h) = phaseVNormSq W h ∧
      phaseVDualNormSq W (transportConj κ τ h) = phaseVDualNormSq W h) ∧
    (∀ (κ τ : ℝ) (h : Vec3 → Vec3 → ℝ) (j : Fin 3) (x v : Vec3),
      DifferentiableAt ℝ (fun y : Vec3 => h y v) (x - (τ / κ) • v) →
      gradX (transportConj κ τ h) j x v = transportConj κ τ (gradX h j) x v) ∧
    (∀ (κ : ℝ), κ ≠ 0 → ∀ (h : ℝ → Vec3 → Vec3 → ℝ) (τ : ℝ) (x v : Vec3) (dh_dt : ℝ),
      HasDerivAt (fun r => h r (x - (τ / κ) • v) v) dh_dt τ →
      DifferentiableAt ℝ (fun y : Vec3 => h τ y v) (x - (τ / κ) • v) →
      (∀ r : ℝ, DifferentiableAt ℝ (fun y : Vec3 => h r y v) (x - (r / κ) • v)) →
      HasFDerivAt (fun p : ℝ × Vec3 => h p.1 p.2 v)
        ((ContinuousLinearMap.fst ℝ ℝ Vec3).smulRight dh_dt +
          (fderiv ℝ (fun y : Vec3 => h τ y v) (x - (τ / κ) • v)).comp
            (ContinuousLinearMap.snd ℝ ℝ Vec3))
        (τ, x - (τ / κ) • v) →
      HasDerivAt (fun r => transportConj κ r (h r) x v)
        (dh_dt - κ⁻¹ * freeTransport (h τ) (x - (τ / κ) • v) v) τ) := by
  refine ⟨fun W κ τ h => ⟨transport_integral W κ τ h,
    transport_integral (fun v => collisionFreq v * W v) κ τ h,
    transport_integral (fun v => W v / collisionFreq v) κ τ h⟩,
    fun κ τ h j x v _ => gradX_transport κ τ h j x v, ?_⟩
  intro κ _ h τ x v dh_dt _ _ _ hF
  have hγ : HasDerivAt (fun r : ℝ => ((r, x - (r / κ) • v) : ℝ × Vec3)) (1, -(κ⁻¹ • v)) τ := by
    have h1 : HasDerivAt (fun r : ℝ => r / κ) κ⁻¹ τ := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id τ).mul_const κ⁻¹
    exact (hasDerivAt_id τ).prodMk ((h1.smul_const v).const_sub x)
  have h2 := HasFDerivAt.comp_hasDerivAt τ hF hγ
  have h3 : ((ContinuousLinearMap.fst ℝ ℝ Vec3).smulRight dh_dt +
      (fderiv ℝ (fun y : Vec3 => h τ y v) (x - (τ / κ) • v)).comp
        (ContinuousLinearMap.snd ℝ ℝ Vec3)) (1, -(κ⁻¹ • v)) =
      dh_dt - κ⁻¹ * freeTransport (h τ) (x - (τ / κ) • v) v := by
    rw [← fderiv_apply_eq_freeTransport]
    simp [sub_eq_add_neg]
  rw [h3] at h2
  exact h2

/-! ### The conjugated bilinear form -/

/-- Regularity bundle: `u` and `∇_x u` are jointly measurable and in `V_ϖ`. -/
private structure Reg (u : Vec3 → Vec3 → ℝ) : Prop where
  meas : Measurable (Function.uncurry u)
  measG : ∀ j : Fin 3, Measurable (Function.uncurry (gradX u j))
  int : VInt u
  intG : ∀ j : Fin 3, VInt (gradX u j)

private lemma measurable_transport (κ τ : ℝ) {h : Vec3 → Vec3 → ℝ}
    (hh : Measurable (Function.uncurry h)) : Measurable (Function.uncurry (transportConj κ τ h)) :=
  hh.comp (shear (τ / κ)).measurable

private lemma VInt_transport (κ τ : ℝ) {h : Vec3 → Vec3 → ℝ} (hh : VInt h) :
    VInt (transportConj κ τ h) :=
  ((mp_shear (τ / κ)).integrable_comp_emb (shear (τ / κ)).measurableEmbedding).mpr hh

private lemma Reg.transport {h : Vec3 → Vec3 → ℝ} (hh : Reg h) (κ τ : ℝ) :
    Reg (transportConj κ τ h) := by
  have hg : ∀ j, gradX (transportConj κ τ h) j = transportConj κ τ (gradX h j) := fun j => by
    funext x v; exact gradX_transport κ τ h j x v
  refine ⟨measurable_transport κ τ hh.meas, fun j => ?_, VInt_transport κ τ hh.int, fun j => ?_⟩
  · rw [hg]; exact measurable_transport κ τ (hh.measG j)
  · rw [hg]; exact VInt_transport κ τ (hh.intG j)

private lemma phaseV1_transport (W : Vec3 → ℝ) (κ τ : ℝ) (h : Vec3 → Vec3 → ℝ) :
    phaseV1NormSq W (transportConj κ τ h) = phaseV1NormSq W h := by
  have hg : ∀ j, gradX (transportConj κ τ h) j = transportConj κ τ (gradX h j) := fun j => by
    funext x v; exact gradX_transport κ τ h j x v
  unfold phaseV1NormSq
  simp only [hg]
  exact congrArg₂ (· + ·) (transport_integral (fun v => collisionFreq v * W v) κ τ h)
    (Finset.sum_congr rfl fun j _ => transport_integral (fun v => collisionFreq v * W v) κ τ (gradX h j))

private lemma phaseH1_transport (W : Vec3 → ℝ) (κ τ : ℝ) (h : Vec3 → Vec3 → ℝ) :
    phaseH1NormSq W (transportConj κ τ h) = phaseH1NormSq W h := by
  have hg : ∀ j, gradX (transportConj κ τ h) j = transportConj κ τ (gradX h j) := fun j => by
    funext x v; exact gradX_transport κ τ h j x v
  unfold phaseH1NormSq
  simp only [hg]
  exact congrArg₂ (· + ·) (transport_integral W κ τ h)
    (Finset.sum_congr rfl fun j _ => transport_integral W κ τ (gradX h j))

/-- `∫ ϖ (B_g u) w` on phase space. -/
private noncomputable def pertForm (g u w : Vec3 → Vec3 → ℝ) : ℝ :=
  ∫ p : Vec3 × Vec3, halfMaxwellian p.2 * adjointPerturbXV g u p.1 p.2 * w p.1 p.2
    ∂((volume : Measure Vec3).prod (volume : Measure Vec3))

/-- `∫ ϖ (L u) w` on phase space. -/
private noncomputable def linForm (u w : Vec3 → Vec3 → ℝ) : ℝ :=
  ∫ p : Vec3 × Vec3, halfMaxwellian p.2 * linBoltzOpXV u p.1 p.2 * w p.1 p.2
    ∂((volume : Measure Vec3).prod (volume : Measure Vec3))

section FormBounds

variable {c₁ : ℝ} (hc₁ : 0 < c₁) (hfr : ∀ v, c₁ * weightM v ≤ collisionFreq v)
include hc₁ hfr

private lemma phaseV_nn (u : Vec3 → Vec3 → ℝ) : 0 ≤ phaseVNormSq halfMaxwellian u :=
  integral_nonneg fun p => by
    have : 0 ≤ collisionFreq p.2 := by nlinarith [hfr p.2, one_le_weightM p.2]
    exact mul_nonneg (mul_nonneg this (halfMaxwellian_nn _)) (sq_nonneg _)

private lemma sqrt_phaseV_le (u : Vec3 → Vec3 → ℝ) :
    Real.sqrt (phaseVNormSq halfMaxwellian u) ≤ Real.sqrt (phaseV1NormSq halfMaxwellian u) :=
  Real.sqrt_le_sqrt (le_add_of_nonneg_right
    (Finset.sum_nonneg fun j _ => phaseV_nn hc₁ hfr (gradX u j)))

private lemma sqrt_phaseV_grad_le (u : Vec3 → Vec3 → ℝ) (j : Fin 3) :
    Real.sqrt (phaseVNormSq halfMaxwellian (gradX u j)) ≤
      Real.sqrt (phaseV1NormSq halfMaxwellian u) := by
  refine Real.sqrt_le_sqrt ?_
  have h1 := Finset.single_le_sum (f := fun j : Fin 3 => phaseVNormSq halfMaxwellian (gradX u j))
    (fun j _ => phaseV_nn hc₁ hfr (gradX u j)) (Finset.mem_univ j)
  have h2 := phaseV_nn hc₁ hfr u
  unfold phaseV1NormSq
  linarith

/-- Splitting of one block of the conjugated form into its `L` and `B` parts. -/
private lemma block_split {G : ℝ} (hG : 0 ≤ G) {g u w : Vec3 → Vec3 → ℝ} (a b : ℝ)
    (hgG : ∀ x v, |g x v| ≤ G) (hg : Measurable (Function.uncurry g))
    (hu : Measurable (Function.uncurry u)) (hw : Measurable (Function.uncurry w))
    (hui : VInt u) (hwi : VInt w) :
    ∫ p : Vec3 × Vec3, halfMaxwellian p.2 *
      (a * linBoltzOpXV u p.1 p.2 - b * adjointPerturbXV g u p.1 p.2) * w p.1 p.2
      ∂((volume : Measure Vec3).prod (volume : Measure Vec3)) =
    a * linForm u w - b * pertForm g u w := by
  have hL := (linBoltz_form_bound hc₁ hfr hu hw hui hwi).1
  have hB := (perturb_form_bound hc₁ hfr hG hgG hg hu hw hui hwi).1
  unfold linForm pertForm
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_sub (hL.const_mul a) (hB.const_mul b)]
  exact integral_congr_ae (ae_of_all _ fun p => by ring)

/-- Splitting of one gradient block of the conjugated form into its `L` and `B` parts. -/
private lemma grad_block_split {G : ℝ} (hG : 0 ≤ G) {g g' u u' w : Vec3 → Vec3 → ℝ} (a b : ℝ)
    (hgG : ∀ x v, |g x v| ≤ G) (hgG' : ∀ x v, |g' x v| ≤ G)
    (hg : Measurable (Function.uncurry g)) (hg' : Measurable (Function.uncurry g'))
    (hu : Measurable (Function.uncurry u)) (hu' : Measurable (Function.uncurry u'))
    (hw : Measurable (Function.uncurry w)) (hui : VInt u) (hui' : VInt u') (hwi : VInt w) :
    ∫ p : Vec3 × Vec3, halfMaxwellian p.2 *
      (a * linBoltzOpXV u' p.1 p.2 -
        b * (adjointPerturbXV g' u p.1 p.2 + adjointPerturbXV g u' p.1 p.2)) * w p.1 p.2
      ∂((volume : Measure Vec3).prod (volume : Measure Vec3)) =
    a * linForm u' w - b * (pertForm g' u w + pertForm g u' w) := by
  have hL := (linBoltz_form_bound hc₁ hfr hu' hw hui' hwi).1
  have hB := (perturb_form_bound hc₁ hfr hG hgG hg hu' hw hui' hwi).1
  have hB' := (perturb_form_bound hc₁ hfr hG hgG' hg' hu hw hui hwi).1
  have hBB : Integrable (fun p : Vec3 × Vec3 =>
      halfMaxwellian p.2 * adjointPerturbXV g' u p.1 p.2 * w p.1 p.2 +
        halfMaxwellian p.2 * adjointPerturbXV g u' p.1 p.2 * w p.1 p.2)
      ((volume : Measure Vec3).prod (volume : Measure Vec3)) := hB'.add hB
  unfold linForm pertForm
  rw [← integral_add hB' hB, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub (hL.const_mul a) (hBB.const_mul b)]
  exact integral_congr_ae (ae_of_all _ fun p => by ring)

private lemma pertForm_le {G : ℝ} (hG : 0 ≤ G) {g u w : Vec3 → Vec3 → ℝ} {X Y : ℝ}
    (hgG : ∀ x v, |g x v| ≤ G) (hg : Measurable (Function.uncurry g))
    (hu : Measurable (Function.uncurry u)) (hw : Measurable (Function.uncurry w))
    (hui : VInt u) (hwi : VInt w) (hX : Real.sqrt (phaseVNormSq halfMaxwellian u) ≤ X)
    (hY : Real.sqrt (phaseVNormSq halfMaxwellian w) ≤ Y) :
    |pertForm g u w| ≤ 4 * margK c₁ * G * (X * Y) := by
  refine (perturb_form_bound hc₁ hfr hG hgG hg hu hw hui hwi).2.trans ?_
  have hK := margK_nn hc₁
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul hX hY (Real.sqrt_nonneg _)
    ((Real.sqrt_nonneg _).trans hX)) (by positivity)

private lemma linForm_le {u w : Vec3 → Vec3 → ℝ} {X Y : ℝ}
    (hu : Measurable (Function.uncurry u)) (hw : Measurable (Function.uncurry w))
    (hui : VInt u) (hwi : VInt w) (hX : Real.sqrt (phaseVNormSq halfMaxwellian u) ≤ X)
    (hY : Real.sqrt (phaseVNormSq halfMaxwellian w) ≤ Y) :
    |linForm u w| ≤ 4 * margK c₁ * (X * Y) := by
  refine (linBoltz_form_bound hc₁ hfr hu hw hui hwi).2.trans ?_
  have hK := margK_nn hc₁
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul hX hY (Real.sqrt_nonneg _)
    ((Real.sqrt_nonneg _).trans hX)) (by positivity)

/-- Fiberwise Gårding coercivity of `L`, integrated in `x`. -/
private lemma linForm_garding {C₂ : ℝ} (hC2 : 0 < C₂)
    (hCoer : ∀ q : Vec3 → ℝ, Measurable q →
      Integrable (fun v : Vec3 => collisionFreq v * halfMaxwellian v * (q v) ^ 2) volume →
      (1 / 2 : ℝ) * velVNormSq halfMaxwellian q - C₂ * velNormSq unitMaxwellian q ≤
        ∫ v : Vec3, halfMaxwellian v * linBoltzOpVel q v * q v)
    {u : Vec3 → Vec3 → ℝ} (hu : Measurable (Function.uncurry u)) (hui : VInt u) :
    (1 / 2 : ℝ) * phaseVNormSq halfMaxwellian u - C₂ * phaseNormSq halfMaxwellian u ≤
      linForm u u := by
  have hL := (linBoltz_form_bound hc₁ hfr hu hu hui hui).1
  have hw := (weight_integrable hc₁ hfr hu hui).1
  have hiH : Integrable (fun p : Vec3 × Vec3 => halfMaxwellian p.2 * (u p.1 p.2) ^ 2)
      ((volume : Measure Vec3).prod (volume : Measure Vec3)) := by
    refine hw.mono' ((continuous_halfMaxwellian.comp continuous_snd).measurable.mul
      (hu.pow_const 2)).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    have h0 : 0 ≤ halfMaxwellian p.2 * (u p.1 p.2) ^ 2 :=
      mul_nonneg (halfMaxwellian_nn _) (sq_nonneg _)
    rw [Real.norm_of_nonneg h0, mul_assoc]
    exact le_mul_of_one_le_left h0 (one_le_weightM p.2)
  have hptM : ∀ p : Vec3 × Vec3, unitMaxwellian p.2 * (u p.1 p.2) ^ 2 ≤
      halfMaxwellian p.2 * (u p.1 p.2) ^ 2 := fun p =>
    mul_le_mul_of_nonneg_right (unitMaxwellian_le_halfMaxwellian _) (sq_nonneg _)
  have hiM : Integrable (fun p : Vec3 × Vec3 => unitMaxwellian p.2 * (u p.1 p.2) ^ 2)
      ((volume : Measure Vec3).prod (volume : Measure Vec3)) := by
    refine hiH.mono' ((continuous_unitMaxwellian.comp continuous_snd).measurable.mul
      (hu.pow_const 2)).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (unitMaxwellian_nn _) (sq_nonneg _))]
    exact hptM p
  have hle : phaseNormSq unitMaxwellian u ≤ phaseNormSq halfMaxwellian u :=
    integral_mono hiM hiH hptM
  have e1 : phaseVNormSq halfMaxwellian u = ∫ x : Vec3, velVNormSq halfMaxwellian (u x) :=
    integral_prod _ hui
  have e2 : phaseNormSq unitMaxwellian u = ∫ x : Vec3, velNormSq unitMaxwellian (u x) :=
    integral_prod _ hiM
  have e3 : linForm u u =
      ∫ x : Vec3, ∫ v : Vec3, halfMaxwellian v * linBoltzOpVel (u x) v * u x v :=
    integral_prod _ hL
  have i1 : Integrable (fun x : Vec3 => velVNormSq halfMaxwellian (u x)) volume :=
    Integrable.integral_prod_left hui
  have i2 : Integrable (fun x : Vec3 => velNormSq unitMaxwellian (u x)) volume :=
    hiM.integral_prod_left
  have i3 : Integrable (fun x : Vec3 =>
      ∫ v : Vec3, halfMaxwellian v * linBoltzOpVel (u x) v * u x v) volume :=
    hL.integral_prod_left
  have hae : ∀ᵐ x : Vec3 ∂volume,
      (1 / 2 : ℝ) * velVNormSq halfMaxwellian (u x) - C₂ * velNormSq unitMaxwellian (u x) ≤
        ∫ v : Vec3, halfMaxwellian v * linBoltzOpVel (u x) v * u x v := by
    filter_upwards [Integrable.prod_right_ae hui] with x hx
    exact hCoer (u x) (hu.comp measurable_prodMk_left) hx
  have h1 := integral_mono_ae ((i1.const_mul (1 / 2 : ℝ)).sub (i2.const_mul C₂)) i3 hae
  rw [integral_sub' (i1.const_mul (1 / 2 : ℝ)) (i2.const_mul C₂), integral_const_mul,
    integral_const_mul, ← e1, ← e2, ← e3] at h1
  linarith [mul_le_mul_of_nonneg_left hle hC2.le]

end FormBounds

private lemma abs_le_of_weight {G a : ℝ} {v : Vec3} (h : (1 + norm3 v) ^ 4 * |a| ≤ G) : |a| ≤ G := by
  have h1 : (1 : ℝ) ≤ (1 + norm3 v) ^ 4 :=
    one_le_pow₀ (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  exact (le_mul_of_one_le_left (abs_nonneg a) h1).trans h

/- The proof bounds the `B_g` and `L` parts by `perturb_form_bound` and `linBoltz_form_bound`. The hypotheses
`hPertH1`, `hKBound` (and `hC1`, `hCK`) are not used. -/
set_option linter.unusedVariables false in
/-- Boundedness and Gårding inequality of the conjugated operator `Ã_τ = Φ_τ (κ⁻² L - κ⁻¹ B_{g_κ}) Φ_τ⁻¹` in the
`H_ϖ^1` inner product on `V_ϖ^1`, for `κ > 0` so small that `κ⁻¹ C₁ G` is absorbed into `(1/2) κ⁻²`:
for `|g| + |∇_x g| ≤ G (1+|v|)⁻⁴` and jointly measurable `h, k ∈ V_ϖ^1`, the form
`a_τ(h, k) := a(Φ_τ⁻¹ h, Φ_τ⁻¹ k)` satisfies `|a_τ(h, k)| ≤ M_κ ‖h‖_{V_ϖ^1} ‖k‖_{V_ϖ^1}` and
`a_τ(h, h) ≥ c_κ ‖h‖_{V_ϖ^1}² - C_κ ‖h‖_{H_ϖ^1}²` with `c_κ > 0`. -/
theorem conjugated_form_bounded_and_garding
    {G C₁ C₂ C_K : ℝ} (hG : 0 ≤ G) (hC1 : 0 < C₁) (hC2 : 0 < C₂) (hCK : 0 < C_K)
    (hPertH1 : ∀ (g h : Vec3 → Vec3 → ℝ),
      (∀ x v : Vec3, (1 + norm3 v) ^ 4 * |g x v| ≤ G) →
      (∀ j : Fin 3, ∀ x v : Vec3, (1 + norm3 v) ^ 4 * |gradX g j x v| ≤ G) →
      (∀ j : Fin 3, ∀ x v : Vec3,
        gradX (adjointPerturbXV g h) j x v =
          adjointPerturbXV (gradX g j) h x v + adjointPerturbXV g (gradX h j) x v) →
      (∀ j : Fin 3, ∀ x v : Vec3, gradX (projOrthXV h) j x v = projOrthXV (gradX h j) x v) →
      Measurable (Function.uncurry g) → Measurable (Function.uncurry h) →
      (∀ j : Fin 3, Measurable (Function.uncurry (gradX g j)) ∧ Measurable (Function.uncurry (gradX h j))) →
      Integrable (fun p : Vec3 × Vec3 => collisionFreq p.2 * halfMaxwellian p.2 * (projOrthXV h p.1 p.2) ^ 2)
        ((volume : Measure Vec3).prod (volume : Measure Vec3)) →
      (∀ j : Fin 3, Integrable (fun p : Vec3 × Vec3 =>
        collisionFreq p.2 * halfMaxwellian p.2 * (projOrthXV (gradX h j) p.1 p.2) ^ 2)
        ((volume : Measure Vec3).prod (volume : Measure Vec3))) →
      phaseVDual1NormSq halfMaxwellian (adjointPerturbXV g h) ≤
        (C₁ * G) ^ 2 * phaseV1NormSq halfMaxwellian (projOrthXV h))
    (hCoer : ∀ q : Vec3 → ℝ, Measurable q →
      Integrable (fun v : Vec3 => collisionFreq v * halfMaxwellian v * (q v) ^ 2) volume →
      (1 / 2 : ℝ) * velVNormSq halfMaxwellian q - C₂ * velNormSq unitMaxwellian q ≤
        ∫ v : Vec3, halfMaxwellian v * linBoltzOpVel q v * q v)
    (hKBound : ∀ h k : Vec3 → ℝ, Measurable h → Measurable k →
      Integrable (fun v : Vec3 => collisionFreq v * halfMaxwellian v * (h v) ^ 2) volume →
      Integrable (fun v : Vec3 => collisionFreq v * halfMaxwellian v * (k v) ^ 2) volume →
      |∫ v : Vec3, halfMaxwellian v * linBoltzOpVel h v * k v| ≤
        C_K * Real.sqrt (velVNormSq halfMaxwellian h) * Real.sqrt (velVNormSq halfMaxwellian k)) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ (κ : ℝ), 0 < κ → κ ≤ κ₀ →
      ∃ M_κ c_κ C_κ : ℝ, 0 ≤ M_κ ∧ 0 < c_κ ∧ 0 ≤ C_κ ∧
        ∀ (τ : ℝ) (g h k : Vec3 → Vec3 → ℝ),
          (∀ x v : Vec3, (1 + norm3 v) ^ 4 * |g x v| ≤ G) →
          (∀ j : Fin 3, ∀ x v : Vec3, (1 + norm3 v) ^ 4 * |gradX g j x v| ≤ G) →
          Measurable (Function.uncurry g) → Measurable (Function.uncurry h) → Measurable (Function.uncurry k) →
          (∀ j : Fin 3, Measurable (Function.uncurry (gradX g j)) ∧
            Measurable (Function.uncurry (gradX h j)) ∧ Measurable (Function.uncurry (gradX k j))) →
          Integrable (fun p : Vec3 × Vec3 => collisionFreq p.2 * halfMaxwellian p.2 * (h p.1 p.2) ^ 2)
            ((volume : Measure Vec3).prod (volume : Measure Vec3)) →
          Integrable (fun p : Vec3 × Vec3 => collisionFreq p.2 * halfMaxwellian p.2 * (k p.1 p.2) ^ 2)
            ((volume : Measure Vec3).prod (volume : Measure Vec3)) →
          (∀ j : Fin 3,
            Integrable (fun p : Vec3 × Vec3 => collisionFreq p.2 * halfMaxwellian p.2 * (gradX h j p.1 p.2) ^ 2)
              ((volume : Measure Vec3).prod (volume : Measure Vec3)) ∧
            Integrable (fun p : Vec3 × Vec3 => collisionFreq p.2 * halfMaxwellian p.2 * (gradX k j p.1 p.2) ^ 2)
              ((volume : Measure Vec3).prod (volume : Measure Vec3))) →
          (∀ j : Fin 3, ∀ x v : Vec3,
            DifferentiableAt ℝ (fun y : Vec3 => h y v) (x + (τ / κ) • v) ∧
            DifferentiableAt ℝ (fun y : Vec3 => k y v) (x + (τ / κ) • v)) →
          let h0 := transportConj κ (-τ) h
          let k0 := transportConj κ (-τ) k
          (∀ j : Fin 3, ∀ x v : Vec3,
            gradX (adjointPerturbXV g h0) j x v =
              adjointPerturbXV (gradX g j) h0 x v + adjointPerturbXV g (gradX h0 j) x v) →
          (∀ j : Fin 3, ∀ x v : Vec3, gradX (projOrthXV h0) j x v = projOrthXV (gradX h0 j) x v) →
          let formVal := fun (u w : Vec3 → Vec3 → ℝ) =>
            (∫ p : Vec3 × Vec3, halfMaxwellian p.2 *
              ((κ ^ 2)⁻¹ * linBoltzOpXV u p.1 p.2 - κ⁻¹ * adjointPerturbXV g u p.1 p.2) * w p.1 p.2
              ∂((volume : Measure Vec3).prod (volume : Measure Vec3))) +
            ∑ j : Fin 3, ∫ p : Vec3 × Vec3, halfMaxwellian p.2 *
              ((κ ^ 2)⁻¹ * linBoltzOpXV (gradX u j) p.1 p.2 -
                κ⁻¹ * (adjointPerturbXV (gradX g j) u p.1 p.2 + adjointPerturbXV g (gradX u j) p.1 p.2)) *
              gradX w j p.1 p.2 ∂((volume : Measure Vec3).prod (volume : Measure Vec3))
          |formVal h0 k0| ≤ M_κ * Real.sqrt (phaseV1NormSq halfMaxwellian h) *
              Real.sqrt (phaseV1NormSq halfMaxwellian k) ∧
          c_κ * phaseV1NormSq halfMaxwellian h - C_κ * phaseH1NormSq halfMaxwellian h ≤
            formVal h0 h0 := by
  obtain ⟨c₁, _, hc₁, _, hfr'⟩ := Proofs.collision_freq_comparable_proof
  have hfr : ∀ v, c₁ * weightM v ≤ collisionFreq v := fun v => (hfr' v).1
  have hK := margK_nn hc₁
  set K : ℝ := 4 * margK c₁ with hKdef
  have hK0 : 0 ≤ K := by positivity
  have hKG : 0 ≤ K * G := mul_nonneg hK0 hG
  refine ⟨(4 * (7 * (K * G) + 1))⁻¹, by positivity, fun κ hκ hκle => ?_⟩
  refine ⟨(κ ^ 2)⁻¹ * (4 * K) + κ⁻¹ * (7 * (K * G)), 1 / 4 * (κ ^ 2)⁻¹, C₂ * (κ ^ 2)⁻¹,
    by positivity, by positivity, by positivity, ?_⟩
  intro τ g h k hgG hgG' hmg hmh hmk hmG hih hik hiG _ h0 k0 _ _ formVal
  have hgB : ∀ x v, |g x v| ≤ G := fun x v => abs_le_of_weight (hgG x v)
  have hgB' : ∀ j, ∀ x v, |gradX g j x v| ≤ G := fun j x v => abs_le_of_weight (hgG' j x v)
  have hRh : Reg h0 := Reg.transport ⟨hmh, fun j => (hmG j).2.1, hih, fun j => (hiG j).1⟩ κ (-τ)
  have hRk : Reg k0 := Reg.transport ⟨hmk, fun j => (hmG j).2.2, hik, fun j => (hiG j).2⟩ κ (-τ)
  have hVh : phaseV1NormSq halfMaxwellian h0 = phaseV1NormSq halfMaxwellian h :=
    phaseV1_transport _ κ (-τ) h
  have hVk : phaseV1NormSq halfMaxwellian k0 = phaseV1NormSq halfMaxwellian k :=
    phaseV1_transport _ κ (-τ) k
  have hHh : phaseH1NormSq halfMaxwellian h0 = phaseH1NormSq halfMaxwellian h :=
    phaseH1_transport _ κ (-τ) h
  -- decomposition of the form into its `L` and `B_g` parts
  have hsplit : ∀ u w : Vec3 → Vec3 → ℝ, Reg u → Reg w → formVal u w =
      (κ ^ 2)⁻¹ * (linForm u w + ∑ j : Fin 3, linForm (gradX u j) (gradX w j)) -
        κ⁻¹ * (pertForm g u w + ∑ j : Fin 3,
          (pertForm (gradX g j) u (gradX w j) + pertForm g (gradX u j) (gradX w j))) := by
    intro u w hu hw
    have e0 := block_split hc₁ hfr hG (κ ^ 2)⁻¹ κ⁻¹ hgB hmg hu.meas hw.meas hu.int hw.int
    have ej := fun j : Fin 3 => grad_block_split hc₁ hfr hG (κ ^ 2)⁻¹ κ⁻¹ hgB (hgB' j) hmg (hmG j).1
      hu.meas (hu.measG j) (hw.measG j) hu.int (hu.intG j) (hw.intG j)
    simp only [formVal]
    rw [e0, Finset.sum_congr rfl fun j _ => ej j]
    simp only [Fin.sum_univ_three]
    ring
  -- bound of the `B_g` part
  have hpert : ∀ u w : Vec3 → Vec3 → ℝ, Reg u → Reg w →
      |pertForm g u w + ∑ j : Fin 3,
        (pertForm (gradX g j) u (gradX w j) + pertForm g (gradX u j) (gradX w j))| ≤
      7 * (K * G) * (Real.sqrt (phaseV1NormSq halfMaxwellian u) *
        Real.sqrt (phaseV1NormSq halfMaxwellian w)) := by
    intro u w hu hw
    have b0 := abs_le.mp (pertForm_le hc₁ hfr hG hgB hmg hu.meas hw.meas hu.int hw.int
      (sqrt_phaseV_le hc₁ hfr u) (sqrt_phaseV_le hc₁ hfr w))
    have b1 := fun j : Fin 3 => abs_le.mp (pertForm_le hc₁ hfr hG (hgB' j) (hmG j).1 hu.meas
      (hw.measG j) hu.int (hw.intG j) (sqrt_phaseV_le hc₁ hfr u) (sqrt_phaseV_grad_le hc₁ hfr w j))
    have b2 := fun j : Fin 3 => abs_le.mp (pertForm_le hc₁ hfr hG hgB hmg (hu.measG j)
      (hw.measG j) (hu.intG j) (hw.intG j) (sqrt_phaseV_grad_le hc₁ hfr u j)
      (sqrt_phaseV_grad_le hc₁ hfr w j))
    rw [← hKdef] at b0 b1 b2
    simp only [Fin.sum_univ_three]
    rw [abs_le]
    constructor
    · linarith [b0.1, (b1 0).1, (b1 1).1, (b1 2).1, (b2 0).1, (b2 1).1, (b2 2).1]
    · linarith [b0.2, (b1 0).2, (b1 1).2, (b1 2).2, (b2 0).2, (b2 1).2, (b2 2).2]
  have hκi : 0 < κ⁻¹ := inv_pos.mpr hκ
  have hκ2i : 0 < (κ ^ 2)⁻¹ := by positivity
  constructor
  · -- boundedness
    have hlin : |linForm h0 k0 + ∑ j : Fin 3, linForm (gradX h0 j) (gradX k0 j)| ≤
        4 * K * (Real.sqrt (phaseV1NormSq halfMaxwellian h0) *
          Real.sqrt (phaseV1NormSq halfMaxwellian k0)) := by
      have b0 := abs_le.mp (linForm_le hc₁ hfr hRh.meas hRk.meas hRh.int hRk.int
        (sqrt_phaseV_le hc₁ hfr h0) (sqrt_phaseV_le hc₁ hfr k0))
      have b1 := fun j : Fin 3 => abs_le.mp (linForm_le hc₁ hfr (hRh.measG j) (hRk.measG j)
        (hRh.intG j) (hRk.intG j) (sqrt_phaseV_grad_le hc₁ hfr h0 j)
        (sqrt_phaseV_grad_le hc₁ hfr k0 j))
      rw [← hKdef] at b0 b1
      simp only [Fin.sum_univ_three]
      rw [abs_le]
      constructor
      · linarith [b0.1, (b1 0).1, (b1 1).1, (b1 2).1]
      · linarith [b0.2, (b1 0).2, (b1 1).2, (b1 2).2]
    have hp := hpert h0 k0 hRh hRk
    rw [hsplit h0 k0 hRh hRk]
    rw [hVh, hVk] at hlin hp
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hκi, abs_of_pos hκ2i]
    have m1 := mul_le_mul_of_nonneg_left hlin hκ2i.le
    have m2 := mul_le_mul_of_nonneg_left hp hκi.le
    linarith
  · -- Gårding inequality
    have hV0 : 0 ≤ phaseV1NormSq halfMaxwellian h0 := add_nonneg (phaseV_nn hc₁ hfr h0)
      (Finset.sum_nonneg fun j _ => phaseV_nn hc₁ hfr (gradX h0 j))
    have hg0 := linForm_garding hc₁ hfr hC2 hCoer hRh.meas hRh.int
    have hgj := fun j : Fin 3 => linForm_garding hc₁ hfr hC2 hCoer (hRh.measG j) (hRh.intG j)
    have hlin : 1 / 2 * phaseV1NormSq halfMaxwellian h0 - C₂ * phaseH1NormSq halfMaxwellian h0 ≤
        linForm h0 h0 + ∑ j : Fin 3, linForm (gradX h0 j) (gradX h0 j) := by
      unfold phaseV1NormSq phaseH1NormSq
      simp only [Fin.sum_univ_three]
      linarith [hgj 0, hgj 1, hgj 2]
    have hp := (abs_le.mp (hpert h0 h0 hRh hRh)).2
    rw [Real.mul_self_sqrt hV0] at hp
    rw [hsplit h0 h0 hRh hRh, ← hVh, ← hHh]
    set V := phaseV1NormSq halfMaxwellian h0
    have hsmall : κ⁻¹ * (7 * (K * G)) ≤ 1 / 4 * (κ ^ 2)⁻¹ := by
      have h1 : κ * (4 * (7 * (K * G) + 1)) ≤ 1 := by
        have h2 := mul_le_mul_of_nonneg_right hκle
          (show 0 ≤ 4 * (7 * (K * G) + 1) by positivity)
        rwa [inv_mul_cancel₀ (by positivity)] at h2
      have h3 : κ⁻¹ * (7 * (K * G)) = (κ ^ 2)⁻¹ * (κ * (7 * (K * G))) := by field_simp
      rw [h3, mul_comm (1 / 4 : ℝ)]
      exact mul_le_mul_of_nonneg_left (by nlinarith) hκ2i.le
    have m1 := mul_le_mul_of_nonneg_left hlin hκ2i.le
    have m2 := mul_le_mul_of_nonneg_left hp hκi.le
    have m3 := mul_le_mul_of_nonneg_right hsmall hV0
    linarith

/-- A linear map with the bound `‖U_smooth d‖ ≤ C_E ‖d‖` on a dense subspace of data extends uniquely to all data with
the same bound. Continuous functions with compact support are dense in `L²(W dx dv)` for every continuous positive
weight `W`. -/
theorem energy_solution_completion_and_weighted_density :
    (∀ {D_data E_sol : Type} [SeminormedAddCommGroup D_data] [NormedSpace ℝ D_data]
       [NormedAddCommGroup E_sol] [NormedSpace ℝ E_sol] [CompleteSpace E_sol]
       (S_data : Submodule ℝ D_data), Dense (S_data : Set D_data) →
       ∀ (U_smooth : S_data →ₗ[ℝ] E_sol) (C_E : ℝ), 0 ≤ C_E →
       (∀ d : S_data, ‖U_smooth d‖ ≤ C_E * ‖(d : D_data)‖) →
       ∃! U : D_data →L[ℝ] E_sol,
         (∀ d : S_data, U d = U_smooth d) ∧
         (∀ d : D_data, ‖U d‖ ≤ C_E * ‖d‖)) ∧
    (∀ (W : Vec3 → ℝ), Continuous W → (∀ v : Vec3, 0 < W v) →
      let μW : Measure (Vec3 × Vec3) :=
        (volume : Measure Vec3).prod ((volume : Measure Vec3).withDensity (fun v => ENNReal.ofReal (W v)))
      ∀ (f : Vec3 × Vec3 → ℝ), MemLp f 2 μW → ∀ ε : ℝ, 0 < ε →
        ∃ g : Vec3 × Vec3 → ℝ, Continuous g ∧ HasCompactSupport g ∧ MemLp g 2 μW ∧
          eLpNorm (f - g) 2 μW ≤ ENNReal.ofReal ε) := by
  constructor
  · intro D_data E_sol _ _ _ _ _ S_data hDense U_smooth C_E _ hU
    have hd : DenseRange S_data.subtype := by
      rw [DenseRange, Submodule.coe_subtype, Subtype.range_coe]; exact hDense
    refine ⟨U_smooth.extendOfNorm S_data.subtype, ⟨fun d => ?_, fun d => ?_⟩, fun U hUex => ?_⟩
    · exact LinearMap.extendOfNorm_eq hd ⟨C_E, hU⟩ d
    · exact LinearMap.norm_extendOfNorm_apply_le hd C_E hU d
    · exact (LinearMap.extendOfNorm_unique hd C_E hU U (LinearMap.ext fun d => hUex.1 d)).symm
  · intro W hW _ μW f hf ε hε
    have : IsLocallyFiniteMeasure ((volume : Measure Vec3).withDensity fun v => ENNReal.ofReal (W v)) :=
      IsLocallyFiniteMeasure.withDensity_ofReal hW
    have : IsLocallyFiniteMeasure μW := Measure.prod.instIsLocallyFiniteMeasure
    obtain ⟨g, hg1, hg2, hg3, hg4⟩ := hf.exists_hasCompactSupport_eLpNorm_sub_le
      ENNReal.ofNat_ne_top (ENNReal.ofReal_pos.mpr hε).ne'
    exact ⟨g, hg3, hg1, hg4, hg2⟩

end HardSphereFluctuations.Lemma62.H3
