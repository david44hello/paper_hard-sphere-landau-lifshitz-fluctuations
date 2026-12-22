-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.AdjointOperators_Time
import Mathlib.Tactic

@[expose] public section

/-!
The translating-frame forms `a_ϖ1`, `a_M1`, `a_ϖ0` with a clamped background, and
their properties (measurability, boundedness, Gårding, coercivity) for small `κ`.
-/

namespace HardSphereFluctuations.Lemma62.Operators

open scoped BigOperators
open MeasureTheory Set HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Spaces

/-- The sheared Sobolev form. -/
noncomputable def aW {W : Vec3 → ℝ} (hW : CollW W) {G : ℝ} {g : Vec3 → Vec3 → ℝ} (κ : ℝ) (hg : GB G g)
    (hgj : ∀ j, GB G (gradX g j)) (c : ℝ) : HW1 (fun v => collisionFreq v * W v) hW.nice.cont →L[ℝ]
      HW1 (fun v => collisionFreq v * W v) hW.nice.cont →L[ℝ] ℝ :=
  (form0 hW κ hg hgj).bilinearComp (sh1L hW.nice.cont c) (sh1L hW.nice.cont c)

lemma aW_apply {W : Vec3 → ℝ} (hW : CollW W) {G : ℝ} {g : Vec3 → Vec3 → ℝ} (κ : ℝ) (hg : GB G g)
    (hgj : ∀ j, GB G (gradX g j)) (c : ℝ) (u w : HW1 (fun v => collisionFreq v * W v) hW.nice.cont) :
    aW hW κ hg hgj c u w =
      form0 hW κ hg hgj (sh1L hW.nice.cont c u) (sh1L hW.nice.cont c w) := rfl

/-- The sheared projected form. -/
noncomputable def aP {G : ℝ} {g : Vec3 → Vec3 → ℝ} (κ : ℝ) (hg : GB G g) (c : ℝ) :
    Vvarpi →L[ℝ] Vvarpi →L[ℝ] ℝ :=
  (form2 κ hg).bilinearComp (shL continuous_freq_mul_halfMaxwellian c)
    (shL continuous_freq_mul_halfMaxwellian c)

lemma aP_apply {G : ℝ} {g : Vec3 → Vec3 → ℝ} (κ : ℝ) (hg : GB G g) (c : ℝ) (u w : Vvarpi) :
    aP κ hg c u w = form2 κ hg (shL continuous_freq_mul_halfMaxwellian c u)
      (shL continuous_freq_mul_halfMaxwellian c w) := rfl

/-! ### Properties at fixed time -/

lemma aW_le {W : Vec3 → ℝ} (hW : CollW W) {G : ℝ} {g : Vec3 → Vec3 → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hg : GB G g) (hgj : ∀ j, GB G (gradX g j)) (c : ℝ)
    (u w : HW1 (fun v => collisionFreq v * W v) hW.nice.cont) :
    |aW hW κ hg hgj c u w| ≤ ((κ ^ 2)⁻¹ * (4 * CL) + κ⁻¹ * (7 * (Cb * G))) * (‖u‖ * ‖w‖) := by
  have h := form0_le hW κ hg hgj hκ (sh1L hW.nice.cont c u) (sh1L hW.nice.cont c w)
  rwa [sh1L_norm, sh1L_norm] at h

lemma aP_le {G : ℝ} {g : Vec3 → Vec3 → ℝ} {κ : ℝ} (hκ : 0 < κ) (hg : GB G g) (c : ℝ) (u w : Vvarpi) :
    |aP κ hg c u w| ≤ ((κ ^ 2)⁻¹ * CL + κ⁻¹ * (Cb * G * Cs)) * (‖u‖ * ‖w‖) := by
  have h := form2_le hκ hg (shL continuous_freq_mul_halfMaxwellian c u)
    (shL continuous_freq_mul_halfMaxwellian c w)
  rwa [shL_norm, shL_norm] at h

lemma aW_h_lower {G : ℝ} {g : Vec3 → Vec3 → ℝ} {κ : ℝ} (hκ : 0 < κ) (hg : GB G g)
    (hgj : ∀ j, GB G (gradX g j)) (c : ℝ) (u : Vvarpi1) :
    (κ ^ 2)⁻¹ * (1 / 2 * ‖u‖ ^ 2 - Ch * ‖ι_varpi u‖ ^ 2) - κ⁻¹ * (7 * (Cb * G) * ‖u‖ ^ 2) ≤
      aW collW_h κ hg hgj c u u := by
  have h := form0_h_lower hκ hg hgj (sh1L continuous_freq_mul_halfMaxwellian c u)
  rwa [ι_varpi_sh, sh1L_norm, sh1L_norm] at h

lemma aW_M_lower {G : ℝ} {g : Vec3 → Vec3 → ℝ} {κ : ℝ} (hκ : 0 < κ) (hg : GB G g)
    (hgj : ∀ j, GB G (gradX g j)) (c : ℝ) (u : VM1) :
    (κ ^ 2)⁻¹ * (bM * ‖Q1L niceW_freqM (sh1L continuous_freq_mul_unitMaxwellian c u)‖ ^ 2) -
      κ⁻¹ * (7 * (Cb * G) * (1 + Cp) *
        (‖Q1L niceW_freqM (sh1L continuous_freq_mul_unitMaxwellian c u)‖ ^ 2 +
          ‖Q1L niceW_freqM (sh1L continuous_freq_mul_unitMaxwellian c u)‖ * ‖ι_M u‖)) ≤
      aW collW_M κ hg hgj c u u := by
  have h := form0_M_lower hκ hg hgj (sh1L continuous_freq_mul_unitMaxwellian c u)
  rwa [ι_M_sh, sh1L_norm] at h

lemma norm_le_Q_sh (c : ℝ) (u : VM1) :
    ‖u‖ ≤ ‖Q1L niceW_freqM (sh1L continuous_freq_mul_unitMaxwellian c u)‖ + Cp * ‖ι_M u‖ := by
  have h := norm_le_Q_ι (sh1L continuous_freq_mul_unitMaxwellian c u)
  rwa [ι_M_sh, sh1L_norm, sh1L_norm] at h

lemma aP_lower {G : ℝ} {g : Vec3 → Vec3 → ℝ} {κ : ℝ} (hκ : 0 < κ) (hg : GB G g) (c : ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hle : ∀ v, unitMaxwellian v ≤ C * (collisionFreq v * halfMaxwellian v))
    (q : Vvarpi) :
    (κ ^ 2)⁻¹ * (1 / 2 * ‖q‖ ^ 2 - Ch * ‖lpEmbed continuous_freq_mul_halfMaxwellian
        continuous_unitMaxwellian freqh_pos unitMaxwellian_pos hC hle q‖ ^ 2) -
      κ⁻¹ * (Cb * G * Cs * ‖q‖ ^ 2) ≤ aP κ hg c q q := by
  have h := form2_lower hκ hg (shL continuous_freq_mul_halfMaxwellian c q)
  rwa [int_M_eq hC hle, lpEmbed_sh, shL_norm, shL_norm] at h

lemma aP_lower_ι {G : ℝ} {g : Vec3 → Vec3 → ℝ} {κ : ℝ} (hκ : 0 < κ) (hg : GB G g) (c : ℝ)
    (q : Vvarpi) :
    (κ ^ 2)⁻¹ * (1 / 2 * ‖q‖ ^ 2 - Ch * ‖ι0_varpi q‖ ^ 2) - κ⁻¹ * (Cb * G * Cs * ‖q‖ ^ 2) ≤
      aP κ hg c q q := by
  have h := form2_lower hκ hg (shL continuous_freq_mul_halfMaxwellian c q)
  have h0 := int_M_le (q := shL continuous_freq_mul_halfMaxwellian c q)
    (q' := ι0_varpi (shL continuous_freq_mul_halfMaxwellian c q)) (ι0_coe _)
  rw [ι0_sh, shL_norm] at h0
  rw [shL_norm] at h
  refine le_trans (sub_le_sub_right (mul_le_mul_of_nonneg_left (sub_le_sub_left
    (mul_le_mul_of_nonneg_left h0 Ch_pos.le) _) ?_) _) h
  positivity

/-- Compatibility of the two weights. -/
lemma aW_compat {G : ℝ} {g : Vec3 → Vec3 → ℝ} (κ : ℝ) (hg : GB G g) (hgj : ∀ j, GB G (gradX g j))
    (c : ℝ) (u : Vvarpi1) (w : VM1) :
    aW collW_h κ hg hgj c u (mulV1 w) = aW collW_M κ hg hgj c (jV_varpi_to_M u) w := by
  calc aW collW_h κ hg hgj c u (mulV1 w)
      = form0 collW_h κ hg hgj (sh1L continuous_freq_mul_halfMaxwellian c u)
          (mulV1 (sh1L continuous_freq_mul_unitMaxwellian c w)) := by
        rw [mulV1_sh]
        exact aW_apply collW_h κ hg hgj c u (mulV1 w)
    _ = form0 collW_M κ hg hgj (jV_varpi_to_M (sh1L continuous_freq_mul_halfMaxwellian c u))
          (sh1L continuous_freq_mul_unitMaxwellian c w) := form0_compat κ hg hgj _ _
    _ = aW collW_M κ hg hgj c (jV_varpi_to_M u) w := by
        rw [jV_sh]
        exact (aW_apply collW_M κ hg hgj c (jV_varpi_to_M u) w).symm

/-! ### Action on the smooth core in terms of `transportConj` -/

lemma aW_core {W : Vec3 → ℝ} (hW : CollW W) {G : ℝ} {g : Vec3 → Vec3 → ℝ} (κ τ : ℝ) (hg : GB G g)
    (hgj : ∀ j, GB G (gradX g j)) (f₁ f₂ : SmoothCore) {h0 k0 : Vec3 → Vec3 → ℝ}
    (h1 : h0 = transportConj κ (-τ) (fun x v => f₁.fn (x, v)))
    (h2 : k0 = transportConj κ (-τ) (fun x v => f₂.fn (x, v))) :
    aW hW κ hg hgj (-τ / κ) (sE _ hW.nice.cont f₁) (sE _ hW.nice.cont f₂) =
      (∫ p : Vec3 × Vec3, W p.2 *
        ((κ ^ 2)⁻¹ * linBoltzOpXV h0 p.1 p.2 - κ⁻¹ * adjointPerturbXV g h0 p.1 p.2) * k0 p.1 p.2
          ∂phM) +
      ∑ j : Fin 3, ∫ p : Vec3 × Vec3, W p.2 *
        ((κ ^ 2)⁻¹ * linBoltzOpXV (gradX h0 j) p.1 p.2 -
          κ⁻¹ * (adjointPerturbXV (gradX g j) h0 p.1 p.2 +
            adjointPerturbXV g (gradX h0 j) p.1 p.2)) * gradX k0 j p.1 p.2 ∂phM := by
  have e1 : h0 = fun x v => (coreShift (-τ / κ) f₁).fn (x, v) := h1
  have e2 : k0 = fun x v => (coreShift (-τ / κ) f₂).fn (x, v) := h2
  rw [aW_apply, sh1L_sE, sh1L_sE, form0_sE, e1, e2]

lemma aP_core {G : ℝ} {g : Vec3 → Vec3 → ℝ} (κ τ : ℝ) (hg : GB G g) (f₁ f₂ : SmoothCore)
    {h0 k0 : Vec3 → Vec3 → ℝ} (h1 : h0 = transportConj κ (-τ) (fun x v => f₁.fn (x, v)))
    (h2 : k0 = transportConj κ (-τ) (fun x v => f₂.fn (x, v))) :
    aP κ hg (-τ / κ) ((f₁.memLp_phaseMeasureW _ continuous_freq_mul_halfMaxwellian).toLp f₁.fn)
      ((f₂.memLp_phaseMeasureW _ continuous_freq_mul_halfMaxwellian).toLp f₂.fn) =
      ∫ p : Vec3 × Vec3, halfMaxwellian p.2 *
        ((κ ^ 2)⁻¹ * linBoltzOpXV h0 p.1 p.2 -
          κ⁻¹ * projOrthXV (adjointPerturbXV g h0) p.1 p.2) * k0 p.1 p.2 ∂phM := by
  have e1 : h0 = fun x v => (coreShift (-τ / κ) f₁).fn (x, v) := h1
  have e2 : k0 = fun x v => (coreShift (-τ / κ) f₂).fn (x, v) := h2
  rw [aP_apply, form2_core κ hg (coreShift (-τ / κ) f₁) (coreShift (-τ / κ) f₂)
    (shL_core continuous_freq_mul_halfMaxwellian freqh_pos (-τ / κ) f₁)
    (shL_core continuous_freq_mul_halfMaxwellian freqh_pos (-τ / κ) f₂), e1, e2]

/-! ### Choice of constants -/

/-- The three smallness consequences of `κ ≤ κ₀`. -/
lemma small_kappa {X₁ X₃ D b κ : ℝ} (hX₁ : 0 ≤ X₁) (hX₃ : 0 ≤ X₃) (hD : 0 ≤ D) (hb : 0 < b)
    (hκ : 0 < κ) (hκ0 : κ ≤ (1 + 4 * X₁ + 4 * X₃ + 3 * D / b)⁻¹) :
    κ⁻¹ * X₁ ≤ (κ ^ 2)⁻¹ * (1 / 4) ∧ κ⁻¹ * X₃ ≤ (κ ^ 2)⁻¹ * (1 / 4) ∧
      κ⁻¹ * (3 * D) ≤ (κ ^ 2)⁻¹ * b := by
  have hsmall : κ * (1 + 4 * X₁ + 4 * X₃ + 3 * D / b) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hκ0
      (show 0 ≤ 1 + 4 * X₁ + 4 * X₃ + 3 * D / b by positivity)
    rwa [inv_mul_cancel₀ (by positivity)] at h
  have p1 : 0 ≤ κ * X₁ := by positivity
  have p3 : 0 ≤ κ * X₃ := by positivity
  have pD : 0 ≤ κ * (3 * D / b) := by positivity
  refine ⟨inv_absorb hκ (by nlinarith), inv_absorb hκ (by nlinarith), inv_absorb hκ ?_⟩
  have h1 : κ * (3 * D / b) ≤ 1 := by nlinarith
  have h2 : κ * (3 * D) = κ * (3 * D / b) * b := by field_simp
  rw [h2]
  exact mul_le_of_le_one_left hb.le h1

/-- Size of `B_g` on `V_W^1`. -/
noncomputable def X1 (G : ℝ) : ℝ := 7 * (Cb * G)

/-- Size of `Q B_g` on `V_ϖ`. -/
noncomputable def X3 (G : ℝ) : ℝ := Cb * G * Cs

/-- Size of `B_g` on `V_M^1` relative to the `Q`-part. -/
noncomputable def Dd (G : ℝ) : ℝ := 7 * (Cb * G) * (1 + Cp)

/-- The smallness threshold. -/
noncomputable def kap0 (G : ℝ) : ℝ := (1 + 4 * X1 G + 4 * X3 G + 3 * Dd G / bM)⁻¹

/-- Common bound of the three forms. -/
noncomputable def Mk (G κ : ℝ) : ℝ :=
  ((κ ^ 2)⁻¹ * (4 * CL) + κ⁻¹ * X1 G) + ((κ ^ 2)⁻¹ * CL + κ⁻¹ * X3 G)

/-- Common Gårding coercivity constant. -/
noncomputable def ak (κ : ℝ) : ℝ := (κ ^ 2)⁻¹ * min 1 bM / 4

/-- Common Gårding shift. -/
noncomputable def ok (G κ : ℝ) : ℝ :=
  (κ ^ 2)⁻¹ * Ch + (κ⁻¹ * Dd G / 2 + (κ ^ 2)⁻¹ * bM * Cp ^ 2 / 2)

section constants

variable {G κ : ℝ} (hG : 0 ≤ G)
include hG

lemma X1_nn : 0 ≤ X1 G := by have := Cb_nn; unfold X1; positivity

lemma X3_nn : 0 ≤ X3 G := by have := Cb_nn; have := Cs_nn; unfold X3; positivity

lemma Dd_nn : 0 ≤ Dd G := by have := Cb_nn; have := Cp_nn; unfold Dd; positivity

lemma kap0_pos : 0 < kap0 G := by
  have := X1_nn hG; have := X3_nn hG; have := Dd_nn hG; have := bM_pos
  unfold kap0; positivity

variable (hκ : 0 < κ)
include hκ

lemma Mk_parts : (κ ^ 2)⁻¹ * (4 * CL) + κ⁻¹ * X1 G ≤ Mk G κ ∧
    (κ ^ 2)⁻¹ * CL + κ⁻¹ * X3 G ≤ Mk G κ ∧ 0 ≤ Mk G κ := by
  have := X1_nn hG; have := X3_nn hG; have := CL_nn
  have m1 : 0 ≤ (κ ^ 2)⁻¹ * (4 * CL) + κ⁻¹ * X1 G := by positivity
  have m2 : 0 ≤ (κ ^ 2)⁻¹ * CL + κ⁻¹ * X3 G := by positivity
  unfold Mk
  exact ⟨le_add_of_nonneg_right m2, le_add_of_nonneg_left m1, add_nonneg m1 m2⟩

lemma ok_parts : (κ ^ 2)⁻¹ * Ch ≤ ok G κ ∧
    κ⁻¹ * Dd G / 2 + (κ ^ 2)⁻¹ * bM * Cp ^ 2 / 2 ≤ ok G κ := by
  have := Dd_nn hG; have := Ch_pos; have := bM_pos
  have o1 : 0 ≤ (κ ^ 2)⁻¹ * Ch := by positivity
  have o2 : 0 ≤ κ⁻¹ * Dd G / 2 + (κ ^ 2)⁻¹ * bM * Cp ^ 2 / 2 := by positivity
  unfold ok
  exact ⟨le_add_of_nonneg_right o2, le_add_of_nonneg_left o1⟩

omit hG in
lemma ak_parts : 0 < ak κ ∧ ak κ ≤ (κ ^ 2)⁻¹ * (1 / 4) ∧ ak κ ≤ (κ ^ 2)⁻¹ * bM / 4 := by
  have hb := bM_pos
  have k2 : 0 < (κ ^ 2)⁻¹ := by positivity
  have hmin0 : 0 < min 1 bM := lt_min one_pos hb
  have h1 := mul_le_mul_of_nonneg_left (min_le_left 1 bM) k2.le
  have h2 := mul_le_mul_of_nonneg_left (min_le_right 1 bM) k2.le
  unfold ak
  exact ⟨by positivity, by linarith, by linarith⟩

end constants

/-- Gårding inequality from a lower bound with an absorbed perturbation. -/
lemma garding_real {k k2 X C α ω x h a : ℝ} (hs : k * X ≤ k2 * (1 / 4)) (hα : α ≤ k2 * (1 / 4))
    (hω : k2 * C ≤ ω) (ha : k2 * (1 / 2 * x ^ 2 - C * h ^ 2) - k * (X * x ^ 2) ≤ a) :
    α * x ^ 2 ≤ a + ω * h ^ 2 := by
  have h1 := mul_le_mul_of_nonneg_right hs (sq_nonneg x)
  have h2 := mul_le_mul_of_nonneg_right hα (sq_nonneg x)
  have h3 := mul_le_mul_of_nonneg_right hω (sq_nonneg h)
  linarith

/-! ### Uniform boundedness and Gårding inequalities -/

lemma aW_bdd {W : Vec3 → ℝ} (hW : CollW W) {G : ℝ} {g : Vec3 → Vec3 → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hg : GB G g) (hgj : ∀ j, GB G (gradX g j)) (c : ℝ)
    (u w : HW1 (fun v => collisionFreq v * W v) hW.nice.cont) :
    |aW hW κ hg hgj c u w| ≤ Mk G κ * ‖u‖ * ‖w‖ := by
  rw [mul_assoc]
  exact (aW_le hW hκ hg hgj c u w).trans
    (mul_le_mul_of_nonneg_right (Mk_parts hg.nn hκ).1 (by positivity))

lemma aP_bdd {G : ℝ} {g : Vec3 → Vec3 → ℝ} {κ : ℝ} (hκ : 0 < κ) (hg : GB G g) (c : ℝ)
    (u w : Vvarpi) : |aP κ hg c u w| ≤ Mk G κ * ‖u‖ * ‖w‖ := by
  rw [mul_assoc]
  exact (aP_le hκ hg c u w).trans
    (mul_le_mul_of_nonneg_right (Mk_parts hg.nn hκ).2.1 (by positivity))

lemma kap0_small {G κ : ℝ} (hG : 0 ≤ G) (hκ : 0 < κ) (hκ0 : κ ≤ kap0 G) :
    κ⁻¹ * X1 G ≤ (κ ^ 2)⁻¹ * (1 / 4) ∧ κ⁻¹ * X3 G ≤ (κ ^ 2)⁻¹ * (1 / 4) ∧
      κ⁻¹ * (3 * Dd G) ≤ (κ ^ 2)⁻¹ * bM :=
  small_kappa (X1_nn hG) (X3_nn hG) (Dd_nn hG) bM_pos hκ hκ0

lemma aW_h_garding {G : ℝ} {g : Vec3 → Vec3 → ℝ} {κ : ℝ} (hκ : 0 < κ) (hκ0 : κ ≤ kap0 G)
    (hg : GB G g) (hgj : ∀ j, GB G (gradX g j)) (c : ℝ) (u : Vvarpi1) :
    ak κ * ‖u‖ ^ 2 ≤ aW collW_h κ hg hgj c u u + ok G κ * ‖ι_varpi u‖ ^ 2 :=
  garding_real (kap0_small hg.nn hκ hκ0).1 (ak_parts hκ).2.1 (ok_parts hg.nn hκ).1
    (aW_h_lower hκ hg hgj c u)

lemma aP_garding {G : ℝ} {g : Vec3 → Vec3 → ℝ} {κ : ℝ} (hκ : 0 < κ) (hκ0 : κ ≤ kap0 G)
    (hg : GB G g) (c : ℝ) (q : Vvarpi) :
    ak κ * ‖q‖ ^ 2 ≤ aP κ hg c q q + ok G κ * ‖ι0_varpi q‖ ^ 2 :=
  garding_real (kap0_small hg.nn hκ hκ0).2.1 (ak_parts hκ).2.1 (ok_parts hg.nn hκ).1
    (aP_lower_ι hκ hg c q)

lemma aW_M_garding {G : ℝ} {g : Vec3 → Vec3 → ℝ} {κ : ℝ} (hκ : 0 < κ) (hκ0 : κ ≤ kap0 G)
    (hg : GB G g) (hgj : ∀ j, GB G (gradX g j)) (c : ℝ) (u : VM1) :
    ak κ * ‖u‖ ^ 2 ≤ aW collW_M κ hg hgj c u u + ok G κ * ‖ι_M u‖ ^ 2 := by
  have k2 : 0 < (κ ^ 2)⁻¹ := by positivity
  have h := garding_M_real (inv_pos.mpr hκ).le k2.le bM_pos.le (Dd_nn hg.nn) (norm_nonneg u)
    (norm_le_Q_sh c u) (kap0_small hg.nn hκ hκ0).2.2 (aW_M_lower hκ hg hgj c u)
  have h2 := mul_le_mul_of_nonneg_right (ak_parts hκ).2.2 (sq_nonneg ‖u‖)
  have h3 := mul_le_mul_of_nonneg_right (ok_parts hg.nn hκ).2 (sq_nonneg ‖ι_M u‖)
  linarith

end HardSphereFluctuations.Lemma62.Operators
