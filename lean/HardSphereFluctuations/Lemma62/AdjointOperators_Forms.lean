-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.AdjointOperators_Coer
public import HardSphereFluctuations.Lemma62.AdjointOperators_ProjH1
import HardSphereFluctuations.Lemma62.H2_Basic
import Mathlib.Tactic

@[expose] public section

/-!
The first-order Sobolev form `κ⁻² L - κ⁻¹ B_g` on `V_W^1`, its action on the smooth
core, compatibility of the two weights under multiplication by `ϖ`, and commutation with shears.
-/

namespace HardSphereFluctuations.Lemma62.Operators

open scoped BigOperators ENNReal Topology
open MeasureTheory Set Filter HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Spaces
open HardSphereFluctuations.Lemma62.H3 (CollT collM swapT exchT mp_swapT mp_exchT)

/-! ### Components on `HW1` -/

/-- Zeroth component on `HW1`. -/
noncomputable def c0 {W : Vec3 → ℝ} (hW : Continuous W) : HW1 W hW →L[ℝ] HW W :=
  (comp0 W).comp (HW1Submodule W hW).subtypeL

/-- Gradient component on `HW1`. -/
noncomputable def cG {W : Vec3 → ℝ} (hW : Continuous W) (j : Fin 3) : HW1 W hW →L[ℝ] HW W :=
  (compG W j).comp (HW1Submodule W hW).subtypeL

section comps

variable {W : Vec3 → ℝ} (hW : Continuous W)

lemma c0_apply (u : HW1 W hW) : c0 hW u = comp0 W u.1 := rfl

lemma cG_apply (j : Fin 3) (u : HW1 W hW) : cG hW j u = compG W j u.1 := rfl

lemma hw1_norm_sq (u : HW1 W hW) : ‖u‖ ^ 2 = ‖c0 hW u‖ ^ 2 + ∑ j : Fin 3, ‖cG hW j u‖ ^ 2 :=
  amb_norm_sq u.1

lemma c0_norm_le (u : HW1 W hW) : ‖c0 hW u‖ ≤ ‖u‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [hw1_norm_sq hW u]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma cG_norm_le (j : Fin 3) (u : HW1 W hW) : ‖cG hW j u‖ ≤ ‖u‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [hw1_norm_sq hW u]
  have h := Finset.single_le_sum (f := fun j : Fin 3 => ‖cG hW j u‖ ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ j)
  exact h.trans (le_add_of_nonneg_left (sq_nonneg _))

lemma c0_sh (c : ℝ) (u : HW1 W hW) : c0 hW (sh1L hW c u) = shL hW c (c0 hW u) := rfl

lemma cG_sh (c : ℝ) (j : Fin 3) (u : HW1 W hW) :
    cG hW j (sh1L hW c u) = shL hW c (cG hW j u) := rfl

lemma c0_sE (hpos : ∀ v, 0 < W v) (f : SmoothCore) :
    (c0 hW (sE W hW f) : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => (fun x v => f.fn (x, v)) p.1 p.2 :=
  ae_of_phW hW hpos (f.memLp_phaseMeasureW W hW).coeFn_toLp

lemma cG_sE (hpos : ∀ v, 0 < W v) (f : SmoothCore) (j : Fin 3) :
    (cG hW j (sE W hW f) : Vec3 × Vec3 → ℝ) =ᵐ[phM]
      fun p => gradX (fun x v => f.fn (x, v)) j p.1 p.2 :=
  ae_of_phW hW hpos (f.gradX_memLp_phaseMeasureW W hW j).coeFn_toLp

end comps

/-! ### Commutation with shears and embeddings -/

lemma core_ext {f g : SmoothCore} (h : f.fn = g.fn) : f = g := by
  cases f; cases g; simp only at h; subst h; rfl

lemma hw1Embed_sE {W₁ W₂ : Vec3 → ℝ} {C : ℝ} (hW₁ : Continuous W₁) (hW₂ : Continuous W₂)
    (h1 : ∀ v, 0 < W₁ v) (h2 : ∀ v, 0 < W₂ v) (hC : 0 ≤ C) (hle : ∀ v, W₂ v ≤ C * W₁ v)
    (f : SmoothCore) : hw1Embed hW₁ hW₂ h1 h2 hC hle (sE W₁ hW₁ f) = sE W₂ hW₂ f :=
  Subtype.ext (hw1AmbientEmbed_smoothEmbed hW₁ hW₂ h1 h2 hC hle f)

lemma hw1Embed_sh {W₁ W₂ : Vec3 → ℝ} {C : ℝ} (hW₁ : Continuous W₁) (hW₂ : Continuous W₂)
    (h1 : ∀ v, 0 < W₁ v) (h2 : ∀ v, 0 < W₂ v) (hC : 0 ≤ C) (hle : ∀ v, W₂ v ≤ C * W₁ v)
    (c : ℝ) (u : HW1 W₁ hW₁) :
    hw1Embed hW₁ hW₂ h1 h2 hC hle (sh1L hW₁ c u) = sh1L hW₂ c (hw1Embed hW₁ hW₂ h1 h2 hC hle u) := by
  have h : (hw1Embed hW₁ hW₂ h1 h2 hC hle).comp (sh1L hW₁ c) =
      (sh1L hW₂ c).comp (hw1Embed hW₁ hW₂ h1 h2 hC hle) := by
    refine hw1_clm_ext _ _ fun f => ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, sh1L_sE, hw1Embed_sE,
      hw1Embed_sE, sh1L_sE]
  exact congrArg (fun T => T u) h

lemma lpEmbed_sh {W₁ W₂ : Vec3 → ℝ} {C : ℝ} (hW₁ : Continuous W₁) (hW₂ : Continuous W₂)
    (h1 : ∀ v, 0 < W₁ v) (h2 : ∀ v, 0 < W₂ v) (hC : 0 ≤ C) (hle : ∀ v, W₂ v ≤ C * W₁ v)
    (c : ℝ) (u : HW W₁) :
    lpEmbed hW₁ hW₂ h1 h2 hC hle (shL hW₁ c u) = shL hW₂ c (lpEmbed hW₁ hW₂ h1 h2 hC hle u) := by
  refine HW_ext ?_
  filter_upwards [lpEmbed_coe hW₁ hW₂ h1 h2 hC hle (shL hW₁ c u),
    ae_of_phW hW₁ h1 (shL_coe hW₁ c u), ae_of_phW hW₂ h2 (shL_coe hW₂ c (lpEmbed hW₁ hW₂ h1 h2 hC hle u)),
    (mp_shF_phM c).quasiMeasurePreserving.ae (lpEmbed_coe hW₁ hW₂ h1 h2 hC hle u)] with p e1 e2 e3 e4
  rw [e1, e2, e3]
  exact e4.symm

lemma ι_M_sh (c : ℝ) (u : VM1) : ι_M (sh1L continuous_freq_mul_unitMaxwellian c u) =
    sh1L continuous_unitMaxwellian c (ι_M u) := by
  unfold ι_M; exact hw1Embed_sh _ _ _ _ _ _ c u

lemma ι_varpi_sh (c : ℝ) (u : Vvarpi1) : ι_varpi (sh1L continuous_freq_mul_halfMaxwellian c u) =
    sh1L continuous_halfMaxwellian c (ι_varpi u) := by
  unfold ι_varpi; exact hw1Embed_sh _ _ _ _ _ _ c u

lemma ι0_sh (c : ℝ) (u : Vvarpi) : ι0_varpi (shL continuous_freq_mul_halfMaxwellian c u) =
    shL continuous_halfMaxwellian c (ι0_varpi u) := by
  unfold ι0_varpi; exact lpEmbed_sh _ _ _ _ _ _ c u

lemma jV_sh (c : ℝ) (u : Vvarpi1) : jV_varpi_to_M (sh1L continuous_freq_mul_halfMaxwellian c u) =
    sh1L continuous_freq_mul_unitMaxwellian c (jV_varpi_to_M u) := by
  unfold jV_varpi_to_M; exact hw1Embed_sh _ _ _ _ _ _ c u

lemma mulV1_sE (f : SmoothCore) : mulV1 (sE _ continuous_freq_mul_unitMaxwellian f) =
    sE _ continuous_freq_mul_halfMaxwellian (coreMul f) := mul1L_sE _ _ _ _ _ f

lemma mulV1_sh (c : ℝ) (w : VM1) : mulV1 (sh1L continuous_freq_mul_unitMaxwellian c w) =
    sh1L continuous_freq_mul_halfMaxwellian c (mulV1 w) := by
  have h : mulV1.comp (sh1L continuous_freq_mul_unitMaxwellian c) =
      (sh1L continuous_freq_mul_halfMaxwellian c).comp mulV1 := by
    refine hw1_clm_ext _ _ fun f => ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, sh1L_sE, mulV1_sE,
      mulV1_sE, sh1L_sE]
    exact congrArg _ (core_ext rfl)
  exact congrArg (fun T => T w) h

/-! ### The form on `V_W^1` -/

section form

variable {W : Vec3 → ℝ} (hW : CollW W) {G : ℝ} {g : Vec3 → Vec3 → ℝ} (κ : ℝ) (hg : GB G g)
    (hgj : ∀ j, GB G (gradX g j))

/-- `⟨(κ⁻² L - κ⁻¹ B_g) u, w⟩` in the `H_W^1` inner product (with the product rule for `∇_x B_g`). -/
noncomputable def form0 : HW1 (fun v => collisionFreq v * W v) hW.nice.cont →L[ℝ]
    HW1 (fun v => collisionFreq v * W v) hW.nice.cont →L[ℝ] ℝ :=
  (κ ^ 2)⁻¹ • ((lF hW).bilinearComp (c0 hW.nice.cont) (c0 hW.nice.cont) +
    ∑ j : Fin 3, (lF hW).bilinearComp (cG hW.nice.cont j) (cG hW.nice.cont j)) -
  κ⁻¹ • ((pF hW hg).bilinearComp (c0 hW.nice.cont) (c0 hW.nice.cont) +
    ∑ j : Fin 3, ((pF hW (hgj j)).bilinearComp (c0 hW.nice.cont) (cG hW.nice.cont j) +
      (pF hW hg).bilinearComp (cG hW.nice.cont j) (cG hW.nice.cont j)))

lemma form0_apply (u w : HW1 (fun v => collisionFreq v * W v) hW.nice.cont) :
    form0 hW κ hg hgj u w =
      (κ ^ 2)⁻¹ * (lF hW (c0 _ u) (c0 _ w) + ∑ j : Fin 3, lF hW (cG _ j u) (cG _ j w)) -
      κ⁻¹ * (pF hW hg (c0 _ u) (c0 _ w) + ∑ j : Fin 3,
        (pF hW (hgj j) (c0 _ u) (cG _ j w) + pF hW hg (cG _ j u) (cG _ j w))) := by
  unfold form0
  simp only [_root_.sub_apply, _root_.smul_apply, _root_.add_apply, _root_.sum_apply,
    ContinuousLinearMap.bilinearComp_apply, smul_eq_mul]

/-- Action of the form on the smooth core. -/
lemma form0_sE (f₁ f₂ : SmoothCore) :
    form0 hW κ hg hgj (sE _ hW.nice.cont f₁) (sE _ hW.nice.cont f₂) =
      (∫ p : Vec3 × Vec3, W p.2 *
        ((κ ^ 2)⁻¹ * linBoltzOpXV (fun x v => f₁.fn (x, v)) p.1 p.2 -
          κ⁻¹ * adjointPerturbXV g (fun x v => f₁.fn (x, v)) p.1 p.2) *
          (fun x v => f₂.fn (x, v)) p.1 p.2 ∂phM) +
      ∑ j : Fin 3, ∫ p : Vec3 × Vec3, W p.2 *
        ((κ ^ 2)⁻¹ * linBoltzOpXV (gradX (fun x v => f₁.fn (x, v)) j) p.1 p.2 -
          κ⁻¹ * (adjointPerturbXV (gradX g j) (fun x v => f₁.fn (x, v)) p.1 p.2 +
            adjointPerturbXV g (gradX (fun x v => f₁.fn (x, v)) j) p.1 p.2)) *
          gradX (fun x v => f₂.fn (x, v)) j p.1 p.2 ∂phM := by
  have hc := hW.nice.cont
  have hp := hW.nice.pos
  have a1 := c0_sE hc hp f₁
  have a2 := c0_sE hc hp f₂
  have b1 := cG_sE hc hp f₁
  have b2 := cG_sE hc hp f₂
  obtain ⟨iL, eL⟩ := lF_phase hW (U := fun x v => f₁.fn (x, v)) (V := fun x v => f₂.fn (x, v)) a1 a2
  obtain ⟨iB, eB⟩ := pF_phase hW hg (U := fun x v => f₁.fn (x, v)) (V := fun x v => f₂.fn (x, v)) a1 a2
  have h0 : ∫ p : Vec3 × Vec3, W p.2 *
        ((κ ^ 2)⁻¹ * linBoltzOpXV (fun x v => f₁.fn (x, v)) p.1 p.2 -
          κ⁻¹ * adjointPerturbXV g (fun x v => f₁.fn (x, v)) p.1 p.2) *
          (fun x v => f₂.fn (x, v)) p.1 p.2 ∂phM =
      (κ ^ 2)⁻¹ * lF hW (c0 hc (sE _ hc f₁)) (c0 hc (sE _ hc f₂)) -
        κ⁻¹ * pF hW hg (c0 hc (sE _ hc f₁)) (c0 hc (sE _ hc f₂)) := by
    rw [← eL, ← eB, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub (iL.const_mul _) (iB.const_mul _)]
    exact integral_congr_ae (ae_of_all _ fun p => by ring)
  have hj : ∀ j : Fin 3, ∫ p : Vec3 × Vec3, W p.2 *
        ((κ ^ 2)⁻¹ * linBoltzOpXV (gradX (fun x v => f₁.fn (x, v)) j) p.1 p.2 -
          κ⁻¹ * (adjointPerturbXV (gradX g j) (fun x v => f₁.fn (x, v)) p.1 p.2 +
            adjointPerturbXV g (gradX (fun x v => f₁.fn (x, v)) j) p.1 p.2)) *
          gradX (fun x v => f₂.fn (x, v)) j p.1 p.2 ∂phM =
      (κ ^ 2)⁻¹ * lF hW (cG hc j (sE _ hc f₁)) (cG hc j (sE _ hc f₂)) -
        κ⁻¹ * (pF hW (hgj j) (c0 hc (sE _ hc f₁)) (cG hc j (sE _ hc f₂)) +
          pF hW hg (cG hc j (sE _ hc f₁)) (cG hc j (sE _ hc f₂))) := fun j => by
    obtain ⟨jL, fL⟩ := lF_phase hW (U := gradX (fun x v => f₁.fn (x, v)) j)
      (V := gradX (fun x v => f₂.fn (x, v)) j) (b1 j) (b2 j)
    obtain ⟨jB, fB⟩ := pF_phase hW (hgj j) (U := fun x v => f₁.fn (x, v))
      (V := gradX (fun x v => f₂.fn (x, v)) j) a1 (b2 j)
    obtain ⟨jC, fC⟩ := pF_phase hW hg (U := gradX (fun x v => f₁.fn (x, v)) j)
      (V := gradX (fun x v => f₂.fn (x, v)) j) (b1 j) (b2 j)
    have jBC : Integrable (fun p : Vec3 × Vec3 =>
        W p.2 * adjointPerturbXV (gradX g j) (fun x v => f₁.fn (x, v)) p.1 p.2 *
          gradX (fun x v => f₂.fn (x, v)) j p.1 p.2 +
        W p.2 * adjointPerturbXV g (gradX (fun x v => f₁.fn (x, v)) j) p.1 p.2 *
          gradX (fun x v => f₂.fn (x, v)) j p.1 p.2) phM := jB.add jC
    rw [← fL, ← fB, ← fC, ← integral_add jB jC, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub (jL.const_mul _) (jBC.const_mul _)]
    exact integral_congr_ae (ae_of_all _ fun p => by ring)
  rw [form0_apply, h0, Finset.sum_congr rfl fun j _ => hj j]
  simp only [Fin.sum_univ_three]
  ring

omit hW in
lemma real_form_bd {a b N C D l₀ p₀ : ℝ} {l p q : Fin 3 → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hl₀ : |l₀| ≤ C * N) (hl : ∀ j, |l j| ≤ C * N) (hp₀ : |p₀| ≤ D * N) (hp : ∀ j, |p j| ≤ D * N)
    (hq : ∀ j, |q j| ≤ D * N) :
    |a * (l₀ + ∑ j, l j) - b * (p₀ + ∑ j, (p j + q j))| ≤ (a * (4 * C) + b * (7 * D)) * N := by
  have hX : |l₀ + ∑ j, l j| ≤ 4 * C * N := by
    have h0 := abs_le.mp hl₀
    have h1 := fun j => abs_le.mp (hl j)
    rw [abs_le]
    simp only [Fin.sum_univ_three]
    constructor
    · linarith [h0.1, (h1 0).1, (h1 1).1, (h1 2).1]
    · linarith [h0.2, (h1 0).2, (h1 1).2, (h1 2).2]
  have hY : |p₀ + ∑ j, (p j + q j)| ≤ 7 * D * N := by
    have h0 := abs_le.mp hp₀
    have h1 := fun j => abs_le.mp (hp j)
    have h2 := fun j => abs_le.mp (hq j)
    rw [abs_le]
    simp only [Fin.sum_univ_three]
    constructor
    · linarith [h0.1, (h1 0).1, (h1 1).1, (h1 2).1, (h2 0).1, (h2 1).1, (h2 2).1]
    · linarith [h0.2, (h1 0).2, (h1 1).2, (h1 2).2, (h2 0).2, (h2 1).2, (h2 2).2]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have m1 := mul_le_mul_of_nonneg_left hX ha
  have m2 := mul_le_mul_of_nonneg_left hY hb
  linarith

/-- Boundedness of the form. -/
lemma form0_le (hκ : 0 < κ) (u w : HW1 (fun v => collisionFreq v * W v) hW.nice.cont) :
    |form0 hW κ hg hgj u w| ≤ ((κ ^ 2)⁻¹ * (4 * CL) + κ⁻¹ * (7 * (Cb * G))) * (‖u‖ * ‖w‖) := by
  have hc := hW.nice.cont
  have hG := hg.nn
  have hCL := CL_nn
  have hCb := Cb_nn
  have hl : ∀ a b : VW W, ‖a‖ ≤ ‖u‖ → ‖b‖ ≤ ‖w‖ → |lF hW a b| ≤ CL * (‖u‖ * ‖w‖) := fun a b ha hb => by
    refine (lF_le hW a b).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul ha hb (norm_nonneg _) (norm_nonneg _)) hCL
  have hp : ∀ {g' : Vec3 → Vec3 → ℝ} (hg' : GB G g') (a b : VW W), ‖a‖ ≤ ‖u‖ → ‖b‖ ≤ ‖w‖ →
      |pF hW hg' a b| ≤ Cb * G * (‖u‖ * ‖w‖) := fun hg' a b ha hb => by
    refine (pF_le hW hg' a b).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul ha hb (norm_nonneg _) (norm_nonneg _)) (by positivity)
  rw [form0_apply]
  exact real_form_bd (by positivity) (inv_pos.mpr hκ).le
    (hl _ _ (c0_norm_le hc u) (c0_norm_le hc w))
    (fun j => hl _ _ (cG_norm_le hc j u) (cG_norm_le hc j w))
    (hp hg _ _ (c0_norm_le hc u) (c0_norm_le hc w))
    (fun j => hp (hgj j) _ _ (c0_norm_le hc u) (cG_norm_le hc j w))
    (fun j => hp hg _ _ (cG_norm_le hc j u) (cG_norm_le hc j w))

end form

/-! ### Compatibility of the two weights -/

lemma pF_compat {G : ℝ} {g : Vec3 → Vec3 → ℝ} (hg : GB G g) {u w : VW halfMaxwellian}
    {u' w' : VW unitMaxwellian} (hu : (u' : Vec3 × Vec3 → ℝ) =ᵐ[phM] u)
    (hw : (w : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => halfMaxwellian p.2 * (w' : Vec3 × Vec3 → ℝ) p) :
    pF collW_h hg u w = pF collW_M hg u' w' := by
  rw [(pF_eq collW_h hg (rep_self u)
      (V := fun x v => halfMaxwellian v * (w' : Vec3 × Vec3 → ℝ) (x, v)) hw).2,
    (pF_eq collW_M hg (u := u') (U := cur u) hu (rep_self w')).2]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [fW, cur]
  rw [← halfMaxwellian_sq t.1.2]; ring

lemma lF_compat {u w : VW halfMaxwellian}
    {u' w' : VW unitMaxwellian} (hu : (u' : Vec3 × Vec3 → ℝ) =ᵐ[phM] u)
    (hw : (w : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => halfMaxwellian p.2 * (w' : Vec3 × Vec3 → ℝ) p) :
    lF collW_h u w = lF collW_M u' w' := by
  rw [lF_apply, lF_apply, pF_compat _ hu hw]

lemma mulV1_comp0 (w : VM1) : (comp0 _ (mulV1 w).1 : Vec3 × Vec3 → ℝ) =ᵐ[phM]
    fun p => halfMaxwellian p.2 * (comp0 _ w.1 : Vec3 × Vec3 → ℝ) p := by
  unfold mulV1; exact mul1L_comp0 _ _ _ _ _ w

lemma mulV1_compG (w : VM1) (j : Fin 3) : (compG _ j (mulV1 w).1 : Vec3 × Vec3 → ℝ) =ᵐ[phM]
    fun p => halfMaxwellian p.2 * (compG _ j w.1 : Vec3 × Vec3 → ℝ) p := by
  unfold mulV1; exact mul1L_compG _ _ _ _ _ w j

lemma form0_compat {G : ℝ} {g : Vec3 → Vec3 → ℝ} (κ : ℝ) (hg : GB G g) (hgj : ∀ j, GB G (gradX g j))
    (u : Vvarpi1) (w : VM1) :
    form0 collW_h κ hg hgj u (mulV1 w) = form0 collW_M κ hg hgj (jV_varpi_to_M u) w := by
  have a := jV_comp0 u
  have b := jV_compG u
  have c : (c0 continuous_freq_mul_halfMaxwellian (mulV1 w) : Vec3 × Vec3 → ℝ) =ᵐ[phM]
      fun p => halfMaxwellian p.2 * (c0 continuous_freq_mul_unitMaxwellian w : Vec3 × Vec3 → ℝ) p :=
    mulV1_comp0 w
  have d : ∀ j, (cG continuous_freq_mul_halfMaxwellian j (mulV1 w) : Vec3 × Vec3 → ℝ) =ᵐ[phM]
      fun p => halfMaxwellian p.2 * (cG continuous_freq_mul_unitMaxwellian j w : Vec3 × Vec3 → ℝ) p :=
    fun j => mulV1_compG w j
  rw [form0_apply, form0_apply]
  congr 1
  · rw [lF_compat (u := c0 _ u) (u' := c0 _ (jV_varpi_to_M u)) a c]
    congr 2
    exact Finset.sum_congr rfl fun j _ => lF_compat (u := cG _ j u) (u' := cG _ j (jV_varpi_to_M u)) (b j) (d j)
  · rw [pF_compat hg (u := c0 _ u) (u' := c0 _ (jV_varpi_to_M u)) a c]
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pF_compat (hgj j) (u := c0 _ u) (u' := c0 _ (jV_varpi_to_M u)) a (d j),
      pF_compat hg (u := cG _ j u) (u' := cG _ j (jV_varpi_to_M u)) (b j) (d j)]

end HardSphereFluctuations.Lemma62.Operators
