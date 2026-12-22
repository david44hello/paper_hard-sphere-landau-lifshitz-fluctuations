-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.AdjointCommon
public import HardSphereFluctuations.Lemma62.AdjointSpaces
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import HardSphereFluctuations.Lemma62.H2_Basic
import Mathlib.Tactic

@[expose] public section

/-!
Bounded operators between the weighted phase spaces `HW W` (weighted composition
operators, fibrewise rank-one operators) and their componentwise lifts to `HW1`.
-/

namespace HardSphereFluctuations.Lemma62.Operators

open scoped BigOperators ENNReal
open MeasureTheory Set HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Spaces

/-- Lebesgue measure `dx dv` on phase space. -/
noncomputable abbrev phM : Measure (Vec3 × Vec3) :=
  (volume : Measure Vec3).prod (volume : Measure Vec3)

/-! ### Integrals against `phaseMeasureW` -/

section Weighted

variable {W : Vec3 → ℝ}

lemma measurable_weight (hW : Continuous W) : Measurable (fun p : Vec3 × Vec3 => W p.2) :=
  (hW.comp continuous_snd).measurable

lemma phM_ac (hW : Continuous W) (hWpos : ∀ v, 0 < W v) : phM ≪ phaseMeasureW W := by
  intro s hs
  have h1 : ∀ᵐ p ∂phaseMeasureW W, p ∉ s := measure_eq_zero_iff_ae_notMem.mp hs
  exact measure_eq_zero_iff_ae_notMem.mpr ((phaseMeasureW_ae_iff_prod hW hWpos).mp h1)

lemma phaseMeasureW_ac (W : Vec3 → ℝ) : phaseMeasureW W ≪ phM :=
  withDensity_absolutelyContinuous _ _

lemma lintegral_phW (hW : Continuous W) (f : Vec3 × Vec3 → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ p, f p ∂phaseMeasureW W = ∫⁻ p, ENNReal.ofReal (W p.2) * f p ∂phM := by
  unfold phaseMeasureW
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_weight hW).ennreal_ofReal hf]
  rfl

lemma integrable_phW (hW : Continuous W) (hWpos : ∀ v, 0 < W v) (f : Vec3 × Vec3 → ℝ) :
    Integrable f (phaseMeasureW W) ↔ Integrable (fun p => W p.2 * f p) phM := by
  unfold phaseMeasureW
  rw [integrable_withDensity_iff_integrable_smul' (measurable_weight hW).ennreal_ofReal
    (ae_of_all _ fun p => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hWpos _).le, smul_eq_mul]

lemma integral_phW (hW : Continuous W) (hWpos : ∀ v, 0 < W v) (f : Vec3 × Vec3 → ℝ) :
    ∫ p, f p ∂phaseMeasureW W = ∫ p, W p.2 * f p ∂phM := by
  unfold phaseMeasureW
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_weight hW).ennreal_ofReal
    (ae_of_all _ fun p => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hWpos _).le, smul_eq_mul]

lemma memLp_phW (hW : Continuous W) (hWpos : ∀ v, 0 < W v) {f : Vec3 × Vec3 → ℝ}
    (hf : Measurable f) :
    MemLp f 2 (phaseMeasureW W) ↔ Integrable (fun p => W p.2 * f p ^ 2) phM := by
  rw [memLp_two_iff_integrable_sq hf.aestronglyMeasurable, integrable_phW hW hWpos]

lemma measurable_rep (u : HW W) : Measurable (u : Vec3 × Vec3 → ℝ) :=
  (Lp.stronglyMeasurable u).measurable

lemma integrable_sq_rep (hW : Continuous W) (hWpos : ∀ v, 0 < W v) (u : HW W) :
    Integrable (fun p => W p.2 * (u : Vec3 × Vec3 → ℝ) p ^ 2) phM :=
  (memLp_phW hW hWpos (measurable_rep u)).mp (Lp.memLp u)

lemma ae_of_phW (hW : Continuous W) (hWpos : ∀ v, 0 < W v) {P : Vec3 × Vec3 → Prop}
    (h : ∀ᵐ p ∂phaseMeasureW W, P p) : ∀ᵐ p ∂phM, P p :=
  (phaseMeasureW_ae_iff_prod hW hWpos).mp h

lemma ae_to_phW (W : Vec3 → ℝ) {P : Vec3 × Vec3 → Prop}
    (h : ∀ᵐ p ∂phM, P p) : ∀ᵐ p ∂phaseMeasureW W, P p :=
  (phaseMeasureW_ac W).ae_le h

lemma inner_HW (hW : Continuous W) (hWpos : ∀ v, 0 < W v) (u w : HW W) :
    inner ℝ u w = ∫ p, W p.2 * ((u : Vec3 × Vec3 → ℝ) p * (w : Vec3 × Vec3 → ℝ) p) ∂phM := by
  rw [L2.inner_def, ← integral_phW hW hWpos]
  exact integral_congr_ae (ae_of_all _ fun p => by simp [mul_comm])

lemma norm_sq_HW (hW : Continuous W) (hWpos : ∀ v, 0 < W v) (u : HW W) :
    ‖u‖ ^ 2 = ∫ p, W p.2 * (u : Vec3 × Vec3 → ℝ) p ^ 2 ∂phM := by
  rw [← real_inner_self_eq_norm_sq, inner_HW hW hWpos]
  simp only [sq]

end Weighted

/-! ### `L²` norms as `lintegral`s -/

lemma eLpNorm_two_sq {β : Type*} [MeasurableSpace β] {ν : Measure β} {f : β → ℝ}
    (hf : AEStronglyMeasurable f ν) :
    eLpNorm f 2 ν ^ 2 = ∫⁻ t, ENNReal.ofReal (f t ^ 2) ∂ν := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := ν) (p := 2) (by norm_num) hf
  simp only [NNReal.coe_ofNat, ENNReal.coe_ofNat] at h
  have h2 : eLpNorm f 2 ν ^ 2 = eLpNorm f 2 ν ^ (2 : ℝ) := by norm_cast
  rw [h2, h]
  refine lintegral_congr fun t => ?_
  rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg _), ← Real.enorm_eq_ofReal_abs]
  norm_cast

lemma eLpNorm_two_le {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ] {ν : Measure β}
    {μ : Measure γ} {f : β → ℝ} {g : γ → ℝ} {C : ℝ}
    (hf : AEStronglyMeasurable f ν) (hg : AEStronglyMeasurable g μ)
    (h : ∫⁻ t, ENNReal.ofReal (f t ^ 2) ∂ν ≤ ENNReal.ofReal C * ∫⁻ t, ENNReal.ofReal (g t ^ 2) ∂μ) :
    eLpNorm f 2 ν ≤ ENNReal.ofReal (Real.sqrt C) * eLpNorm g 2 μ := by
  rw [← eLpNorm_two_sq hf, ← eLpNorm_two_sq hg] at h
  rw [← ENNReal.pow_le_pow_left_iff (n := 2) (by norm_num), mul_pow]
  refine h.trans (le_of_eq ?_)
  congr 1
  rcases le_or_gt 0 C with hC | hC
  · rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hC]
  · rw [Real.sqrt_eq_zero_of_nonpos hC.le, ENNReal.ofReal_of_nonpos hC.le]; simp

/-- Bounded operator into an `L²` space given by a function-level formula. -/
noncomputable def mkL {W : Vec3 → ℝ} {β : Type*} [MeasurableSpace β] {ν : Measure β}
    (T : (Vec3 × Vec3 → ℝ) → β → ℝ) (C : ℝ)
    (hmeas : ∀ u : HW W, AEStronglyMeasurable (T u) ν)
    (hadd : ∀ u w : HW W, T (u + w : HW W) =ᵐ[ν] fun t => T u t + T w t)
    (hsmul : ∀ (c : ℝ) (u : HW W), T (c • u : HW W) =ᵐ[ν] fun t => c * T u t)
    (hbd : ∀ u : HW W, ∫⁻ t, ENNReal.ofReal (T u t ^ 2) ∂ν ≤
      ENNReal.ofReal C * ∫⁻ p, ENNReal.ofReal ((u : Vec3 × Vec3 → ℝ) p ^ 2) ∂phaseMeasureW W) :
    HW W →L[ℝ] Lp ℝ 2 ν :=
  have hle : ∀ u : HW W, eLpNorm (T u) 2 ν ≤
      ENNReal.ofReal (Real.sqrt C) * eLpNorm (u : Vec3 × Vec3 → ℝ) 2 (phaseMeasureW W) := fun u =>
    eLpNorm_two_le (hmeas u) (Lp.aestronglyMeasurable u) (hbd u)
  have hmem : ∀ u : HW W, MemLp (T u) 2 ν := fun u =>
    (hle u).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.memLp u).eLpNorm_lt_top)
  LinearMap.mkContinuous
    { toFun := fun u => (hmem u).toLp (T u)
      map_add' := fun u w => by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (hadd u w)
      map_smul' := fun c u => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (hsmul c u) }
    (Real.sqrt C)
    (fun u => by
      change ‖(hmem u).toLp (T u)‖ ≤ _
      rw [Lp.norm_toLp, Lp.norm_def]
      have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp u).eLpNorm_lt_top.ne)
        (hle u)
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at h)

section mkL

variable {W : Vec3 → ℝ} {β : Type*} [MeasurableSpace β] {ν : Measure β}
    {T : (Vec3 × Vec3 → ℝ) → β → ℝ} {C : ℝ}
    {hmeas : ∀ u : HW W, AEStronglyMeasurable (T u) ν}
    {hadd : ∀ u w : HW W, T (u + w : HW W) =ᵐ[ν] fun t => T u t + T w t}
    {hsmul : ∀ (c : ℝ) (u : HW W), T (c • u : HW W) =ᵐ[ν] fun t => c * T u t}
    {hbd : ∀ u : HW W, ∫⁻ t, ENNReal.ofReal (T u t ^ 2) ∂ν ≤
      ENNReal.ofReal C * ∫⁻ p, ENNReal.ofReal ((u : Vec3 × Vec3 → ℝ) p ^ 2) ∂phaseMeasureW W}

lemma mkL_coe (u : HW W) : (mkL T C hmeas hadd hsmul hbd u : β → ℝ) =ᵐ[ν] T u := by
  have hmem : MemLp (T u) 2 ν :=
    (eLpNorm_two_le (hmeas u) (Lp.aestronglyMeasurable u) (hbd u)).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.memLp u).eLpNorm_lt_top)
  exact MemLp.coeFn_toLp hmem

lemma mkL_norm_le (u : HW W) : ‖mkL T C hmeas hadd hsmul hbd u‖ ≤ Real.sqrt C * ‖u‖ := by
  refine ContinuousLinearMap.le_of_opNorm_le _ ?_ u
  unfold mkL
  exact LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg C) _

end mkL

/-! ### Weighted composition operators -/

/-- Data for the operator `u ↦ ρ · (u ∘ Θ)` from `HW W` to `L²(ν)`. -/
structure WComp {β : Type*} [MeasurableSpace β] (W : Vec3 → ℝ) (ν : Measure β) (ρ : β → ℝ)
    (Θ : β → Vec3 × Vec3) (C : ℝ) : Prop where
  hρ : Measurable ρ
  hΘ : QuasiMeasurePreserving Θ ν (phaseMeasureW W)
  bound : ∀ f : Vec3 × Vec3 → ℝ≥0∞, Measurable f →
    ∫⁻ t, ENNReal.ofReal (ρ t ^ 2) * f (Θ t) ∂ν ≤ ENNReal.ofReal C * ∫⁻ p, f p ∂phaseMeasureW W

/-- The weighted composition operator `u ↦ ρ · (u ∘ Θ)`. -/
noncomputable def wcompL {β : Type*} [MeasurableSpace β] {W : Vec3 → ℝ} {ν : Measure β} {ρ : β → ℝ}
    {Θ : β → Vec3 × Vec3} {C : ℝ} (h : WComp W ν ρ Θ C) : HW W →L[ℝ] Lp ℝ 2 ν :=
  mkL (fun u t => ρ t * u (Θ t)) C
    (fun u => (h.hρ.mul ((measurable_rep u).comp h.hΘ.measurable)).aestronglyMeasurable)
    (fun u w => by
      filter_upwards [h.hΘ.ae (Lp.coeFn_add u w)] with t ht
      rw [ht, Pi.add_apply, mul_add])
    (fun c u => by
      filter_upwards [h.hΘ.ae (Lp.coeFn_smul c u)] with t ht
      rw [ht, Pi.smul_apply, smul_eq_mul]; ring)
    (fun u => by
      refine le_trans (le_of_eq ?_) (h.bound _ ((measurable_rep u).pow_const 2).ennreal_ofReal)
      refine lintegral_congr fun t => ?_
      rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _)])

section wcomp

variable {β : Type*} [MeasurableSpace β] {W : Vec3 → ℝ} {ν : Measure β} {ρ : β → ℝ}
    {Θ : β → Vec3 × Vec3} {C : ℝ}

lemma wcompL_coe (h : WComp W ν ρ Θ C) (u : HW W) :
    (wcompL h u : β → ℝ) =ᵐ[ν] fun t => ρ t * (u : Vec3 × Vec3 → ℝ) (Θ t) := mkL_coe u

lemma wcompL_norm_le (h : WComp W ν ρ Θ C) (u : HW W) :
    ‖wcompL h u‖ ≤ Real.sqrt C * ‖u‖ := mkL_norm_le u

/-- Representative of `wcompL` for any representative of the argument. -/
lemma wcompL_coe_of (h : WComp W ν ρ Θ C) {u : HW W} {U : Vec3 × Vec3 → ℝ}
    (hU : (u : Vec3 × Vec3 → ℝ) =ᵐ[phaseMeasureW W] U) :
    (wcompL h u : β → ℝ) =ᵐ[ν] fun t => ρ t * U (Θ t) := by
  filter_upwards [wcompL_coe h u, h.hΘ.ae hU] with t h1 h2
  rw [h1, h2]

end wcomp

/-! ### Fibrewise rank-one operators `u ↦ (∫ u(x, w) a(w) dw) b(v)` -/

/-- Fibre coefficient `∫ u(x, w) a(w) dw`. -/
noncomputable def fcoef (a : Vec3 → ℝ) (u : Vec3 × Vec3 → ℝ) (x : Vec3) : ℝ :=
  ∫ w : Vec3, u (x, w) * a w

section rank

variable {W₁ W₂ a b : Vec3 → ℝ}

lemma measurable_fcoef (ha : Measurable a) {u : Vec3 × Vec3 → ℝ} (hu : Measurable u) :
    Measurable (fcoef a u) :=
  (hu.mul (ha.comp measurable_snd)).stronglyMeasurable.integral_prod_right.measurable

lemma fcoef_congr {u w : Vec3 × Vec3 → ℝ} (h : u =ᵐ[phM] w) :
    ∀ᵐ x ∂(volume : Measure Vec3), fcoef a u x = fcoef a w x := by
  filter_upwards [Measure.ae_ae_of_ae_prod h] with x hx
  refine integral_congr_ae ?_
  filter_upwards [hx] with w' hw'
  rw [hw']

/-- For a.e. `x`, the fibre of an `HW W₁` function is integrable against `a`. -/
lemma fibre_integrable (h1 : ∀ v, 0 < W₁ v) (ha : Measurable a)
    (hIa : Integrable (fun v => a v ^ 2 / W₁ v) volume) {u : Vec3 × Vec3 → ℝ} (hu : Measurable u)
    (hI : Integrable (fun p => W₁ p.2 * u p ^ 2) phM) :
    ∀ᵐ x ∂(volume : Measure Vec3), Integrable (fun w => u (x, w) * a w) volume := by
  filter_upwards [hI.prod_right_ae] with x hx
  refine (hx.add hIa).mono' ((hu.comp measurable_prodMk_left).mul ha).aestronglyMeasurable
    (ae_of_all _ fun w => ?_)
  have hw := h1 w
  have hs := Real.sqrt_pos.mpr hw
  rw [Real.norm_eq_abs, Pi.add_apply]
  have e1 : W₁ w * u (x, w) ^ 2 = (Real.sqrt (W₁ w) * u (x, w)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hw.le]
  have e2 : a w ^ 2 / W₁ w = (a w / Real.sqrt (W₁ w)) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hw.le]
  have e3 : u (x, w) * a w = (Real.sqrt (W₁ w) * u (x, w)) * (a w / Real.sqrt (W₁ w)) := by
    field_simp
  rw [e1, e2, e3, abs_le]
  constructor <;> nlinarith [sq_nonneg (Real.sqrt (W₁ w) * u (x, w) + a w / Real.sqrt (W₁ w)),
    sq_nonneg (Real.sqrt (W₁ w) * u (x, w) - a w / Real.sqrt (W₁ w)),
    sq_nonneg (Real.sqrt (W₁ w) * u (x, w)), sq_nonneg (a w / Real.sqrt (W₁ w))]

lemma fcoef_sq_le (hW₁ : Continuous W₁) (h1 : ∀ v, 0 < W₁ v) (ha : Measurable a)
    (hIa : Integrable (fun v => a v ^ 2 / W₁ v) volume) {u : Vec3 × Vec3 → ℝ} (hu : Measurable u)
    (hI : Integrable (fun p => W₁ p.2 * u p ^ 2) phM) :
    ∀ᵐ x ∂(volume : Measure Vec3), fcoef a u x ^ 2 ≤
      (∫ v, a v ^ 2 / W₁ v) * ∫ v, W₁ v * u (x, v) ^ 2 := by
  filter_upwards [hI.prod_right_ae] with x hx
  have hs : ∀ v, 0 < Real.sqrt (W₁ v) := fun v => Real.sqrt_pos.mpr (h1 v)
  have e1 : ∀ v, (Real.sqrt (W₁ v) * u (x, v)) ^ 2 = W₁ v * u (x, v) ^ 2 := fun v => by
    rw [mul_pow, Real.sq_sqrt (h1 v).le]
  have e2 : ∀ v, (a v / Real.sqrt (W₁ v)) ^ 2 = a v ^ 2 / W₁ v := fun v => by
    rw [div_pow, Real.sq_sqrt (h1 v).le]
  have hsm : Measurable fun v => Real.sqrt (W₁ v) := hW₁.measurable.sqrt
  have hcs := H2.sq_integral_mul_le (μ := (volume : Measure Vec3))
    (f := fun v => Real.sqrt (W₁ v) * u (x, v)) (g := fun v => a v / Real.sqrt (W₁ v))
    (hsm.mul (hu.comp measurable_prodMk_left)).aestronglyMeasurable
    (ha.div hsm).aestronglyMeasurable
    (hx.congr (ae_of_all _ fun v => (e1 v).symm)) (hIa.congr (ae_of_all _ fun v => (e2 v).symm))
  simp only [e1, e2] at hcs
  have e3 : ∫ v, Real.sqrt (W₁ v) * u (x, v) * (a v / Real.sqrt (W₁ v)) = fcoef a u x := by
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    have := (hs v).ne'
    simp only
    field_simp
  rw [e3] at hcs
  linarith

/-- Data for the fibrewise rank-one operator. -/
structure RankOne (W₁ W₂ a b : Vec3 → ℝ) : Prop where
  hW₁ : Continuous W₁
  h1 : ∀ v, 0 < W₁ v
  hW₂ : Continuous W₂
  h2 : ∀ v, 0 < W₂ v
  ha : Measurable a
  hb : Measurable b
  hIa : Integrable (fun v => a v ^ 2 / W₁ v) volume
  hIb : Integrable (fun v => W₂ v * b v ^ 2) volume

/-- The fibrewise rank-one operator `u ↦ (∫ u(x, w) a(w) dw) b(v)`. -/
noncomputable def rankL (h : RankOne W₁ W₂ a b) : HW W₁ →L[ℝ] HW W₂ :=
  mkL (fun u p => fcoef a u p.1 * b p.2) ((∫ v, a v ^ 2 / W₁ v) * ∫ v, W₂ v * b v ^ 2)
    (fun u => (((measurable_fcoef h.ha (measurable_rep u)).comp measurable_fst).mul
      (h.hb.comp measurable_snd)).aestronglyMeasurable)
    (fun u w => by
      refine ae_to_phW W₂ ?_
      have h1 := fcoef_congr (a := a) (ae_of_phW h.hW₁ h.h1 (Lp.coeFn_add u w))
      have h2 := fibre_integrable h.h1 h.ha h.hIa (measurable_rep u)
        (integrable_sq_rep h.hW₁ h.h1 u)
      have h3 := fibre_integrable h.h1 h.ha h.hIa (measurable_rep w)
        (integrable_sq_rep h.hW₁ h.h1 w)
      have h4 : ∀ᵐ x ∂(volume : Measure Vec3),
          fcoef a (u + w : HW W₁) x = fcoef a u x + fcoef a w x := by
        filter_upwards [h1, h2, h3] with x e1 e2 e3
        rw [e1]
        unfold fcoef
        rw [← integral_add e2 e3]
        exact integral_congr_ae (ae_of_all _ fun v => by simp [add_mul])
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae h4] with p hp
      rw [hp, add_mul])
    (fun c u => by
      refine ae_to_phW W₂ ?_
      have h1 := fcoef_congr (a := a) (ae_of_phW h.hW₁ h.h1 (Lp.coeFn_smul c u))
      have h4 : ∀ᵐ x ∂(volume : Measure Vec3), fcoef a (c • u : HW W₁) x = c * fcoef a u x := by
        filter_upwards [h1] with x e1
        rw [e1]
        unfold fcoef
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun v => by simp [mul_assoc])
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae h4] with p hp
      rw [hp, mul_assoc])
    (fun u => by
      have hum := measurable_rep u
      have huI := integrable_sq_rep h.hW₁ h.h1 u
      have hA : 0 ≤ ∫ v, a v ^ 2 / W₁ v :=
        integral_nonneg fun v => div_nonneg (sq_nonneg _) (h.h1 v).le
      have hB : ∀ v, 0 ≤ W₂ v * b v ^ 2 := fun v => mul_nonneg (h.h2 v).le (sq_nonneg _)
      have hcm := measurable_fcoef h.ha hum
      have hm1 : Measurable fun p : Vec3 × Vec3 =>
          ENNReal.ofReal ((fcoef a (u : Vec3 × Vec3 → ℝ) p.1 * b p.2) ^ 2) :=
        (((hcm.comp measurable_fst).mul (h.hb.comp measurable_snd)).pow_const 2).ennreal_ofReal
      rw [lintegral_phW h.hW₂ _ hm1,
        lintegral_phW h.hW₁ _ (hum.pow_const 2).ennreal_ofReal]
      have e1 : ∀ p : Vec3 × Vec3, ENNReal.ofReal (W₂ p.2) *
          ENNReal.ofReal ((fcoef a (u : Vec3 × Vec3 → ℝ) p.1 * b p.2) ^ 2) =
          ENNReal.ofReal (fcoef a (u : Vec3 × Vec3 → ℝ) p.1 ^ 2) *
            ENNReal.ofReal (W₂ p.2 * b p.2 ^ 2) := fun p => by
        rw [← ENNReal.ofReal_mul (h.h2 _).le, ← ENNReal.ofReal_mul (sq_nonneg _)]
        congr 1; ring
      simp only [e1]
      have hm2 : Measurable fun x => ENNReal.ofReal (fcoef a (u : Vec3 × Vec3 → ℝ) x ^ 2) :=
        (hcm.pow_const 2).ennreal_ofReal
      have hm3 : Measurable fun v => ENNReal.ofReal (W₂ v * b v ^ 2) :=
        (h.hW₂.measurable.mul (h.hb.pow_const 2)).ennreal_ofReal
      rw [lintegral_prod_mul hm2.aemeasurable hm3.aemeasurable,
        ← ofReal_integral_eq_lintegral_ofReal h.hIb (ae_of_all _ hB)]
      have hm4 : Measurable fun p : Vec3 × Vec3 =>
          ENNReal.ofReal (W₁ p.2) * ENNReal.ofReal ((u : Vec3 × Vec3 → ℝ) p ^ 2) :=
        (measurable_weight h.hW₁).ennreal_ofReal.mul (hum.pow_const 2).ennreal_ofReal
      have e2 : ∫⁻ x, ENNReal.ofReal (fcoef a (u : Vec3 × Vec3 → ℝ) x ^ 2) ≤
          ENNReal.ofReal (∫ v, a v ^ 2 / W₁ v) *
            ∫⁻ p, ENNReal.ofReal (W₁ p.2) * ENNReal.ofReal ((u : Vec3 × Vec3 → ℝ) p ^ 2) ∂phM := by
        rw [lintegral_prod _ hm4.aemeasurable, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono_ae ?_
        filter_upwards [fcoef_sq_le h.hW₁ h.h1 h.ha h.hIa hum huI, huI.prod_right_ae] with x hx hx2
        refine (ENNReal.ofReal_le_ofReal hx).trans ?_
        rw [ENNReal.ofReal_mul hA, ofReal_integral_eq_lintegral_ofReal hx2
          (ae_of_all _ fun v => mul_nonneg (h.h1 v).le (sq_nonneg _))]
        gcongr with v
        rw [ENNReal.ofReal_mul (h.h1 v).le]
      calc _ ≤ _ := mul_le_mul_left e2 _
        _ = _ := by rw [ENNReal.ofReal_mul hA]; ring)

lemma rankL_coe (h : RankOne W₁ W₂ a b) (u : HW W₁) :
    (rankL h u : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => fcoef a u p.1 * b p.2 :=
  ae_of_phW h.hW₂ h.h2 (mkL_coe u)

lemma rankL_coe_of (h : RankOne W₁ W₂ a b) {u : HW W₁} {U : Vec3 × Vec3 → ℝ}
    (hU : (u : Vec3 × Vec3 → ℝ) =ᵐ[phM] U) :
    (rankL h u : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => fcoef a U p.1 * b p.2 := by
  filter_upwards [rankL_coe h u,
    Measure.quasiMeasurePreserving_fst.ae (fcoef_congr (a := a) hU)] with p h1 h2
  rw [h1, h2]

end rank

/-! ### Componentwise lifts to `HW1` -/

section lift

variable {W W₁ W₂ : Vec3 → ℝ}

/-- Zeroth component of `HW1Ambient`. -/
noncomputable def comp0 (W : Vec3 → ℝ) : HW1Ambient W →L[ℝ] HW W :=
  LinearMap.mkContinuous
    { toFun := fun x => (WithLp.ofLp x).1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1
    (fun x => by
      rw [one_mul]
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [WithLp.prod_norm_sq_eq_of_L2 x]
      exact le_add_of_nonneg_right (sq_nonneg _))

/-- Gradient component of `HW1Ambient`. -/
noncomputable def compG (W : Vec3 → ℝ) (j : Fin 3) : HW1Ambient W →L[ℝ] HW W :=
  LinearMap.mkContinuous
    { toFun := fun x => (WithLp.ofLp x).2 j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1
    (fun x => by
      rw [one_mul]
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [WithLp.prod_norm_sq_eq_of_L2 x, PiLp.norm_sq_eq_of_L2]
      have h := Finset.single_le_sum (f := fun j : Fin 3 => ‖(WithLp.ofLp x).2 j‖ ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ j)
      exact h.trans (le_add_of_nonneg_left (sq_nonneg _)))

lemma amb_norm_sq (x : HW1Ambient W) :
    ‖x‖ ^ 2 = ‖comp0 W x‖ ^ 2 + ∑ j : Fin 3, ‖compG W j x‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2 x, PiLp.norm_sq_eq_of_L2]
  rfl

lemma amb_inner (x y : HW1Ambient W) :
    inner ℝ x y = inner ℝ (comp0 W x) (comp0 W y) +
      ∑ j : Fin 3, inner ℝ (compG W j x) (compG W j y) := by
  rw [WithLp.prod_inner_apply, PiLp.inner_apply]
  rfl

lemma amb_ext {x y : HW1Ambient W} (h0 : comp0 W x = comp0 W y)
    (hj : ∀ j, compG W j x = compG W j y) : x = y := by
  apply (WithLp.equiv 2 _).injective
  exact Prod.ext h0 (PiLp.ext hj)

/-- Componentwise action of an operator on `HW1Ambient`. -/
noncomputable def ambL (L : HW W₁ →L[ℝ] HW W₂) : HW1Ambient W₁ →L[ℝ] HW1Ambient W₂ :=
  LinearMap.mkContinuous
    { toFun := fun x =>
        WithLp.toLp 2 (L (comp0 W₁ x), WithLp.toLp 2 fun j => L (compG W₁ j x))
      map_add' := fun x y => by
        refine amb_ext ?_ fun j => ?_
        · change L (comp0 W₁ (x + y)) = L (comp0 W₁ x) + L (comp0 W₁ y)
          rw [map_add, map_add]
        · change L (compG W₁ j (x + y)) = L (compG W₁ j x) + L (compG W₁ j y)
          rw [map_add, map_add]
      map_smul' := fun c x => by
        refine amb_ext ?_ fun j => ?_
        · change L (comp0 W₁ (c • x)) = c • L (comp0 W₁ x)
          rw [map_smul, map_smul]
        · change L (compG W₁ j (c • x)) = c • L (compG W₁ j x)
          rw [map_smul, map_smul] }
    ‖L‖
    (fun x => by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, amb_norm_sq x, amb_norm_sq, mul_add, Finset.mul_sum]
      have h : ∀ u, ‖L u‖ ^ 2 ≤ ‖L‖ ^ 2 * ‖u‖ ^ 2 := fun u => by
        rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm u) 2
      exact add_le_add (h _) (Finset.sum_le_sum fun j _ => h _))

@[simp] lemma comp0_ambL (L : HW W₁ →L[ℝ] HW W₂) (x : HW1Ambient W₁) :
    comp0 W₂ (ambL L x) = L (comp0 W₁ x) := rfl

@[simp] lemma compG_ambL (L : HW W₁ →L[ℝ] HW W₂) (j : Fin 3) (x : HW1Ambient W₁) :
    compG W₂ j (ambL L x) = L (compG W₁ j x) := rfl

/-- The class of a smooth compactly supported function in `HW1`. -/
noncomputable def sE (W : Vec3 → ℝ) (hW : Continuous W) (f : SmoothCore) : HW1 W hW :=
  ⟨smoothEmbed W hW f, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨f, rfl⟩)⟩

lemma comp0_smoothEmbed (hW : Continuous W) (f : SmoothCore) :
    comp0 W (smoothEmbed W hW f) = (f.memLp_phaseMeasureW W hW).toLp f.fn := rfl

lemma compG_smoothEmbed (hW : Continuous W) (f : SmoothCore) (j : Fin 3) :
    compG W j (smoothEmbed W hW f) = (f.gradX_memLp_phaseMeasureW W hW j).toLp
      (fun p : Vec3 × Vec3 => gradX (fun x v => f.fn (x, v)) j p.1 p.2) := rfl

/-- A continuous linear map into `F` that sends the smooth core into a closed subspace sends all of
`HW1` into it. -/
lemma mapsTo_of_core {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {hW : Continuous W}
    (T : HW1Ambient W →L[ℝ] F) (S : Submodule ℝ F) (hS : IsClosed (S : Set F))
    (h : ∀ f, T (smoothEmbed W hW f) ∈ S) (x : HW1 W hW) : T x.1 ∈ S := by
  have hc : IsClosed ((S.comap (T : HW1Ambient W →ₗ[ℝ] F) : Submodule ℝ (HW1Ambient W)) :
      Set (HW1Ambient W)) := hS.preimage T.continuous
  have hle : HW1Submodule W hW ≤ S.comap (T : HW1Ambient W →ₗ[ℝ] F) := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hc
    rintro _ ⟨f, rfl⟩
    exact h f
  exact hle x.2

/-- Restriction of an ambient operator to `HW1`. -/
noncomputable def hw1L {hW₁ : Continuous W₁} {hW₂ : Continuous W₂}
    (T : HW1Ambient W₁ →L[ℝ] HW1Ambient W₂)
    (h : ∀ f, T (smoothEmbed W₁ hW₁ f) ∈ HW1Submodule W₂ hW₂) : HW1 W₁ hW₁ →L[ℝ] HW1 W₂ hW₂ :=
  (T.comp (HW1Submodule W₁ hW₁).subtypeL).codRestrict (HW1Submodule W₂ hW₂)
    (mapsTo_of_core T _ (Submodule.isClosed_topologicalClosure _) h)

lemma hw1L_val {hW₁ : Continuous W₁} {hW₂ : Continuous W₂}
    (T : HW1Ambient W₁ →L[ℝ] HW1Ambient W₂)
    (h : ∀ f, T (smoothEmbed W₁ hW₁ f) ∈ HW1Submodule W₂ hW₂) (x : HW1 W₁ hW₁) :
    (hw1L T h x).1 = T x.1 := rfl

/-- Two continuous linear maps on `HW1` that agree on the smooth core agree. -/
lemma hw1_clm_ext {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {hW : Continuous W}
    (A B : HW1 W hW →L[ℝ] F) (h : ∀ f, A (sE W hW f) = B (sE W hW f)) : A = B := by
  have hd : Dense (Submodule.span ℝ (Set.range (sE W hW)) : Set (HW1 W hW)) := by
    rw [dense_iff_closure_eq]
    ext ⟨y, hy⟩
    simp only [Set.mem_univ, iff_true]
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, Set.mem_preimage]
    refine closure_mono ?_ hy
    intro z hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨f, rfl⟩
      exact ⟨sE W hW f, Submodule.subset_span ⟨f, rfl⟩, rfl⟩
    · exact ⟨0, Submodule.zero_mem _, rfl⟩
    · rintro a b _ _ ⟨a', ha', rfl⟩ ⟨b', hb', rfl⟩
      exact ⟨a' + b', Submodule.add_mem _ ha' hb', rfl⟩
    · rintro c a _ ⟨a', ha', rfl⟩
      exact ⟨c • a', Submodule.smul_mem _ c ha', rfl⟩
  refine ContinuousLinearMap.ext_on hd ?_
  rintro _ ⟨f, rfl⟩
  exact h f

end lift

end HardSphereFluctuations.Lemma62.Operators
