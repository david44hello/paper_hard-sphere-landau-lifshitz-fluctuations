-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.BulkField.Covariance.Abstract
public import HardSphereFluctuations.Proofs.BulkField.Covariance.Heat
import HardSphereFluctuations.Proofs.BulkField.Limits
import HardSphereFluctuations.Proofs.EquilibriumFluidField
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The sources of the backward velocity test

The initial test `w` at time `t` and the source `-(e^{D (t - r) Δ} φ) ∇θ(r)` at times `r < t` are put
together into one source on `[0, t]` with the measure `dr + δ_t`. The backward velocity test of the paper is
the backward evolution of this source.
-/

namespace HardSphereFluctuations.Proofs.BulkField.Cov

open scoped BigOperators NNReal ENNReal
open MeasureTheory Filter Topology Set
open HardSphereFluctuations.Proofs.BulkVelHeat

/-! ### The measure `dr + δ_t` -/

/-- Lebesgue measure on `(0, t)` plus a unit mass at `t`. -/
noncomputable def timeMeas (t : ℝ) : Measure ℝ := volume.restrict (Ioo 0 t) + Measure.dirac t

instance timeMeas_isFinite (t : ℝ) : IsFiniteMeasure (timeMeas t) := by
  unfold timeMeas; infer_instance

lemma timeMeas_ae {t : ℝ} (ht : 0 ≤ t) : ∀ᵐ r ∂(timeMeas t), r ∈ Icc 0 t := by
  unfold timeMeas
  rw [ae_add_measure_iff]
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr using ⟨hr.1.le, hr.2.le⟩
  · rw [ae_dirac_eq]; exact ⟨ht, le_rfl⟩

lemma timeMeas_integrable {E : Type*} [NormedAddCommGroup E] {t : ℝ} {f : ℝ → E}
    (hf : IntegrableOn f (Ioo 0 t)) : Integrable f (timeMeas t) :=
  integrable_add_measure.mpr ⟨hf, integrable_dirac enorm_lt_top⟩

lemma timeMeas_integrableOn {E : Type*} [NormedAddCommGroup E] {t : ℝ} {f : ℝ → E}
    (hf : Integrable f (timeMeas t)) : IntegrableOn f (Ioo 0 t) :=
  (integrable_add_measure.mp hf).1

lemma timeMeas_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {t : ℝ}
    {f : ℝ → E} (hf : IntegrableOn f (Ioo 0 t)) :
    ∫ r, f r ∂(timeMeas t) = (∫ r in Ioo 0 t, f r) + f t := by
  unfold timeMeas
  rw [integral_add_measure hf (integrable_dirac enorm_lt_top), integral_dirac]

lemma Ioo_inter_Ici_ae {s t : ℝ} (hs : 0 ≤ s) : (Ioo 0 t ∩ Ici s : Set ℝ) =ᵐ[volume] Ioo s t := by
  have h1 : (Ioo 0 t ∩ Ici s : Set ℝ) =ᵐ[volume] (Ioo 0 t ∩ Ioi s : Set ℝ) :=
    Filter.EventuallyEqSet.inter (Filter.EventuallyEq.refl _ _) Ioi_ae_eq_Ici.symm
  refine h1.trans (Eq.eventuallyEq ?_)
  ext r; simp only [mem_inter_iff, mem_Ioo, mem_Ioi]
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hs.trans_lt h.1, h.2⟩, h.1⟩⟩

/-- An integral over `[s, ∞)` for `dr + δ_t`. -/
lemma timeMeas_setIntegral_Ici {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) {f : ℝ → ℂ}
    (hf : IntegrableOn f (Ioo s t)) :
    ∫ r in Ici s, f r ∂(timeMeas t) = f t + ∫ r in Ioo s t, f r := by
  have hsets := Ioo_inter_Ici_ae (t := t) hs
  have h1 : IntegrableOn ((Ici s).indicator f) (Ioo 0 t) := by
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Ici, IntegrableOn,
      Measure.restrict_restrict measurableSet_Ici, inter_comm]
    exact hf.congr_set_ae hsets
  rw [← integral_indicator measurableSet_Ici, timeMeas_integral h1,
    setIntegral_indicator measurableSet_Ici, setIntegral_congr_set hsets,
    indicator_of_mem (mem_Ici.mpr hst), add_comm]

/-! ### Measurability -/

lemma heatEvol_apply (a : ℝ) (f : Vec3 → ℝ) (x : Vec3) :
    heatEvol a f x = if a ≤ 0 then f x else ∫ y : Vec3, heatKernel3D a (sub3 x y) * f y := by
  unfold heatEvol; split_ifs <;> rfl

lemma heatKernel3D_measurable : Measurable (fun q : ℝ × Vec3 => heatKernel3D q.1 q.2) := by
  unfold heatKernel3D
  have h : Measurable (fun q : ℝ × Vec3 => normSq3 q.2) := normSq3_continuous.measurable.comp measurable_snd
  exact ((measurable_fst.const_mul (4 * Real.pi)).pow_const _).mul
    (Real.measurable_exp.comp (h.neg.div (measurable_fst.const_mul 4)))

lemma sub3_measurable : Measurable (fun q : Vec3 × Vec3 => sub3 q.1 q.2) :=
  measurable_fst.sub measurable_snd

lemma heatEvol_measurable {f : Vec3 → ℝ} (hf : Measurable f) :
    Measurable (fun q : ℝ × Vec3 => heatEvol q.1 f q.2) := by
  simp_rw [heatEvol_apply]
  refine Measurable.ite (measurableSet_le measurable_fst measurable_const)
    (hf.comp measurable_snd) ?_
  have h : Measurable (fun p : (ℝ × Vec3) × Vec3 =>
      heatKernel3D p.1.1 (sub3 p.1.2 p.2) * f p.2) :=
    (heatKernel3D_measurable.comp ((measurable_fst.comp measurable_fst).prodMk
      (sub3_measurable.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))).mul
      (hf.comp measurable_snd)
  exact h.stronglyMeasurable.integral_prod_right'.measurable

lemma restGrad_measurable (D : ℝ) (b : Vec3 → ℝ) (R : ℝ) (i : Fin 3) :
    Measurable (fun q : ℝ × Vec3 => restGrad D b R q.1 q.2 i) := by
  have hg := gradScalar3D_measurable b i
  have hsm : Measurable (fun q : ℝ × Vec3 => smul3 R⁻¹ q.2) := measurable_snd.const_smul R⁻¹
  have hτ : Measurable (fun q : ℝ × Vec3 => q.1 / R ^ 2) := measurable_fst.div_const _
  have hEq : (fun q : ℝ × Vec3 => restGrad D b R q.1 q.2 i) = fun q =>
      if q.1 / R ^ 2 ≤ 0 then gradScalar3D b (smul3 R⁻¹ q.2) i
      else ∫ y : Vec3, heatKernel3D (D * (q.1 / R ^ 2)) y *
        gradScalar3D b (sub3 (smul3 R⁻¹ q.2) y) i := by
    funext q; unfold restGrad heatEvolvedGradAt; split_ifs <;> rfl
  rw [hEq]
  refine Measurable.ite (measurableSet_le hτ measurable_const) (hg.comp hsm) ?_
  have h : Measurable (fun p : (ℝ × Vec3) × Vec3 => heatKernel3D (D * (p.1.1 / R ^ 2)) p.2 *
      gradScalar3D b (sub3 (smul3 R⁻¹ p.1.2) p.2) i) :=
    (heatKernel3D_measurable.comp (((hτ.comp measurable_fst).const_mul D).prodMk measurable_snd)).mul
      (hg.comp (sub3_measurable.comp ((hsm.comp measurable_fst).prodMk measurable_snd)))
  exact h.stronglyMeasurable.integral_prod_right'.measurable

lemma fourier_param_measurable {F : ℝ × Vec3 → ℝ} (hF : Measurable F) :
    Measurable (fun p : ℝ × Vec3 => fourierTransform3D (fun x => F (p.1, x)) p.2) := by
  unfold fourierTransform3D
  have hdot : Measurable (fun p : (ℝ × Vec3) × Vec3 => dot3 p.1.2 p.2) := by
    have h : Continuous (fun p : (ℝ × Vec3) × Vec3 => dot3 p.1.2 p.2) := by
      unfold dot3; fun_prop
    exact h.measurable
  have h : Measurable (fun p : (ℝ × Vec3) × Vec3 =>
      Complex.exp (-(Complex.I * (dot3 p.1.2 p.2 : ℂ))) * ((F (p.1.1, p.2) : ℝ) : ℂ)) :=
    (Complex.measurable_exp.comp
      ((Complex.measurable_ofReal.comp hdot).const_mul Complex.I).neg).mul
      (Complex.measurable_ofReal.comp
        (hF.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
  exact h.stronglyMeasurable.integral_prod_right'.measurable

lemma transverseProjC_param_measurable {v : Fin 3 → ℝ × Vec3 → ℂ} (hv : ∀ j, Measurable (v j))
    (i : Fin 3) : Measurable (fun p : ℝ × Vec3 => transverseProjC p.2 (fun j => v j p) i) := by
  unfold transverseProjC
  have hk : ∀ j : Fin 3, Measurable (fun p : ℝ × Vec3 => ((p.2 j : ℝ) : ℂ)) := fun j =>
    Complex.measurable_ofReal.comp ((measurable_pi_apply j).comp measurable_snd)
  have hn : Measurable (fun p : ℝ × Vec3 => ((normSq3 p.2 : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp (normSq3_continuous.measurable.comp measurable_snd)
  exact (hv i).sub (((Finset.measurable_sum _ fun j _ => (hk j).mul (hv j)).div hn).mul (hk i))

/-! ### The source -/

/-- The probe at time `r`: `(e^{D (t - r) Δ} φ) G(r)` for `r < t` and `w` for `r ≥ t`. -/
noncomputable def srcProbe (D : ℝ) (G : ℝ → Vec3 → Vec3) (t : ℝ) (f : FluidTest) (r : ℝ) :
    Vec3 → Vec3 :=
  if r < t then gradProbe (G r) (D * (t - r)) f.φ else f.w

/-- The sign of the source: `-1` for `r < t` and `1` for `r ≥ t`. -/
noncomputable def srcSign (t r : ℝ) : ℝ := if r < t then -1 else 1

lemma srcSign_sq (t r : ℝ) : srcSign t r ^ 2 = 1 := by unfold srcSign; split_ifs <;> norm_num

/-- The transverse Fourier transform of the source. -/
noncomputable def srcHat (D : ℝ) (G : ℝ → Vec3 → Vec3) (t : ℝ) (f : FluidTest) (i : Fin 3)
    (p : ℝ × Vec3) : ℂ :=
  (srcSign t p.1 : ℂ) * transverseProjC p.2 (vecFourierTransform3D (srcProbe D G t f p.1) p.2) i

lemma schwartz_measurable (φ : SchwartzMap Vec3 ℝ) : Measurable (fun x => φ x) :=
  φ.continuous.measurable

lemma srcProbe_measurable (D : ℝ) (b : Vec3 → ℝ) (R t : ℝ) (f : FluidTest) (j : Fin 3) :
    Measurable (fun q : ℝ × Vec3 => srcProbe D (restGrad D b R) t f q.1 q.2 j) := by
  have hEq : (fun q : ℝ × Vec3 => srcProbe D (restGrad D b R) t f q.1 q.2 j) = fun q =>
      if q.1 < t then heatEvol (D * (t - q.1)) f.φ q.2 * restGrad D b R q.1 q.2 j
      else f.vel j q.2 := by
    funext q; unfold srcProbe; split_ifs <;> rfl
  rw [hEq]
  refine Measurable.ite (measurableSet_lt measurable_fst measurable_const) ?_
    ((schwartz_measurable _).comp measurable_snd)
  exact ((heatEvol_measurable (schwartz_measurable f.temp)).comp
    (((measurable_const.sub measurable_fst).const_mul D).prodMk measurable_snd)).mul
    (restGrad_measurable D b R j)

lemma srcHat_measurable (D : ℝ) (b : Vec3 → ℝ) (R t : ℝ) (f : FluidTest) (i : Fin 3) :
    Measurable (srcHat D (restGrad D b R) t f i) := by
  have hs : Measurable (fun p : ℝ × Vec3 => ((srcSign t p.1 : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp ((Measurable.ite (measurableSet_lt measurable_id measurable_const)
      measurable_const measurable_const).comp measurable_fst)
  exact hs.mul (transverseProjC_param_measurable
    (fun j => fourier_param_measurable (srcProbe_measurable D b R t f j)) i)

/-- Bounds of the probes that are uniform in the time. -/
lemma srcProbe_bounds {D M : ℝ} {G : ℝ → Vec3 → Vec3} (hG : IsGradField M G) (t : ℝ)
    (f : FluidTest) :
    ∃ C : ℝ, ∀ r ∈ Icc 0 t, ∀ j : Fin 3, Integrable (fun x => srcProbe D G t f r x j) ∧
      MemLp (fun x => srcProbe D G t f r x j) 2 ∧ ∫ x, (srcProbe D G t f r x j) ^ 2 ≤ C := by
  set C₁ : ℝ := M ^ 2 * ∫ x, (f.temp x) ^ 2 with hC₁
  set C₂ : ℝ := ∑ j : Fin 3, ∫ x, (f.vel j x) ^ 2 with hC₂
  have h1 : 0 ≤ C₁ := mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
  have h2 : 0 ≤ C₂ := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  refine ⟨C₁ + C₂, fun r hr j => ?_⟩
  by_cases hrt : r < t
  · have hP : (fun x => srcProbe D G t f r x j) = fun x => heatEvol (D * (t - r)) f.φ x * G r x j := by
      funext x; unfold srcProbe; rw [ite_eq_left hrt]; rfl
    have hGc : Continuous (G r) := by
      have h := hG.cont.comp (f := fun x : Vec3 => (r, x)) (s := univ) (by fun_prop)
        (fun x _ => ⟨hr.1, mem_univ _⟩)
      exact continuousOn_univ.mp h
    have hGj : AEStronglyMeasurable (fun x => G r x j) volume :=
      ((continuous_apply j).comp hGc).aestronglyMeasurable
    have hGb : ∀ x, |G r x j| ≤ M := fun x => hG.bound r hr.1 x j
    have hψ := heatEvol_integrable f.temp.integrable (D * (t - r))
    have hψ2 := heatEvol_norm_le (D * (t - r)) f.temp
    have hint : Integrable (fun x => heatEvol (D * (t - r)) f.φ x * G r x j) := by
      simp_rw [mul_comm (heatEvol _ _ _)]
      exact hψ.bdd_mul hGj (ae_of_all _ hGb)
    have hle : ∀ x, (heatEvol (D * (t - r)) f.φ x * G r x j) ^ 2 ≤
        M ^ 2 * (heatEvol (D * (t - r)) (fun x => f.temp x) x) ^ 2 := by
      intro x
      rw [mul_pow, mul_comm]
      exact mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.mp (hGb x)).1 (abs_le.mp (hGb x)).2)
        (sq_nonneg _)
    have hsq : Integrable (fun x => (heatEvol (D * (t - r)) f.φ x * G r x j) ^ 2) :=
      (hψ2.1.const_mul (M ^ 2)).mono' (hint.aestronglyMeasurable.pow 2)
        (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle x)
    rw [hP]
    refine ⟨hint, (memLp_two_iff_integrable_sq hint.aestronglyMeasurable).mpr hsq, ?_⟩
    have h3 : ∫ x, (heatEvol (D * (t - r)) f.φ x * G r x j) ^ 2 ≤ C₁ := by
      refine (integral_mono hsq (hψ2.1.const_mul (M ^ 2)) hle).trans ?_
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hψ2.2 (sq_nonneg _)
    have hrw : ∀ x, srcProbe D G t f r x j = heatEvol (D * (t - r)) f.φ x * G r x j := fun x =>
      congrFun hP x
    simp_rw [hrw]
    linarith
  · have hP : ∀ x, srcProbe D G t f r x j = f.vel j x := by
      intro x; unfold srcProbe; rw [ite_eq_right hrt]; rfl
    simp_rw [hP]
    refine ⟨(f.vel j).integrable, (f.vel j).memLp 2, ?_⟩
    have h3 : ∫ x, (f.vel j x) ^ 2 ≤ C₂ :=
      Finset.single_le_sum (f := fun j : Fin 3 => ∫ x, (f.vel j x) ^ 2)
        (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ j)
    linarith

lemma srcHat_norm_sq_le (D : ℝ) (G : ℝ → Vec3 → Vec3) (t : ℝ) (f : FluidTest) (i : Fin 3)
    (p : ℝ × Vec3) :
    ‖srcHat D G t f i p‖ ^ 2 ≤
      ∑ j : Fin 3, ‖fourierTransform3D (fun x => srcProbe D G t f p.1 x j) p.2‖ ^ 2 := by
  unfold srcHat
  have hs : ‖((srcSign t p.1 : ℝ) : ℂ)‖ ^ 2 = 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, srcSign_sq]
  rw [norm_mul, mul_pow, hs, one_mul]
  exact (Finset.single_le_sum (f := fun j : Fin 3 => ‖transverseProjC p.2
    (vecFourierTransform3D (srcProbe D G t f p.1) p.2) j‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)).trans (transverseProjC_norm_sq_le _ _)

/-- The source is square integrable on time × wave vectors. -/
lemma srcHat_memLp {D : ℝ} (hD : 0 < D) {b : Vec3 → ℝ} (hb : IsSmoothScalar3D b)
    (hbc : HasCompactSupport b) {R : ℝ} (hR : 0 < R) {t : ℝ} (ht : 0 ≤ t) (f : FluidTest)
    (i : Fin 3) :
    MemLp (srcHat D (restGrad D b R) t f i) 2 ((timeMeas t).prod volume) := by
  obtain ⟨M, _, hGM⟩ := isGradField_restGrad hD hb hbc
  obtain ⟨C, hC⟩ := srcProbe_bounds (D := D) (hGM R hR) t f
  have hmeas := srcHat_measurable D b R t f i
  have hsqm : Measurable (fun p => ‖srcHat D (restGrad D b R) t f i p‖ ^ 2) := hmeas.norm.pow_const 2
  rw [memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable,
    integrable_prod_iff hsqm.aestronglyMeasurable]
  set c₀ : ℝ := (2 * Real.pi) ^ (-(3 : ℝ)) with hc₀
  have hc₀pos : 0 < c₀ := Real.rpow_pos_of_pos (by positivity) _
  have hkey : ∀ r ∈ Icc 0 t,
      Integrable (fun k : Vec3 => ‖srcHat D (restGrad D b R) t f i (r, k)‖ ^ 2) ∧
      ∫ k : Vec3, ‖srcHat D (restGrad D b R) t f i (r, k)‖ ^ 2 ≤ 3 * (c₀⁻¹ * C) := by
    intro r hr
    have hP := fun j : Fin 3 => EqFluidField.fourierTransform3D_plancherel_L1_L2 (hC r hr j).1
      (hC r hr j).2.1
    have hsum : Integrable (fun k : Vec3 => ∑ j : Fin 3,
        ‖fourierTransform3D (fun x => srcProbe D (restGrad D b R) t f r x j) k‖ ^ 2) :=
      integrable_finsetSum _ fun j _ => (hP j).2.1
    have hint : Integrable (fun k : Vec3 => ‖srcHat D (restGrad D b R) t f i (r, k)‖ ^ 2) :=
      hsum.mono' (hsqm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (ae_of_all _ fun k => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact srcHat_norm_sq_le D (restGrad D b R) t f i (r, k))
    refine ⟨hint, (integral_mono hint hsum fun k =>
      srcHat_norm_sq_le D (restGrad D b R) t f i (r, k)).trans ?_⟩
    rw [integral_finsetSum _ fun j _ => (hP j).2.1]
    have hj : ∀ j : Fin 3, ∫ k : Vec3,
        ‖fourierTransform3D (fun x => srcProbe D (restGrad D b R) t f r x j) k‖ ^ 2 ≤ c₀⁻¹ * C := by
      intro j
      have h1 := (hP j).2.2
      have h2 := (hC r hr j).2.2
      rw [← h1] at h2
      rwa [← div_eq_inv_mul, le_div_iff₀ hc₀pos, mul_comm]
    exact (Finset.sum_le_sum fun j _ => hj j).trans (by simp)
  constructor
  · filter_upwards [timeMeas_ae ht] with r hr using (hkey r hr).1
  · refine (integrable_const (3 * (c₀⁻¹ * C))).mono'
      hsqm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards [timeMeas_ae ht] with r hr
    simp_rw [norm_pow, norm_norm]
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    exact (hkey r hr).2

/-- For almost every wave vector the source is integrable in time. -/
lemma memLp_ae_integrable {μ : Measure ℝ} [IsFiniteMeasure μ] {B : ℝ × Vec3 → ℂ} (hBm : Measurable B)
    (hB : MemLp B 2 (μ.prod volume)) : ∀ᵐ k : Vec3, Integrable (fun r => B (r, k)) μ := by
  have h := ((memLp_two_iff_integrable_sq_norm hBm.aestronglyMeasurable).mp hB).prod_left_ae
  filter_upwards [h] with k hk
  have hm : Measurable (fun r => B (r, k)) := hBm.comp (measurable_id.prodMk measurable_const)
  exact ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr hk).integrable one_le_two

/-! ### The backward tests are backward evolutions -/

lemma ae_ne_zero : ∀ᵐ k : Vec3, k ≠ 0 := by rw [ae_iff]; simp

lemma exp_mul_integrableOn {lam s : ℝ} (hlam : 0 ≤ lam) {μ : Measure ℝ} {B : ℝ → ℂ} (hB : Integrable B μ) :
    IntegrableOn (fun r => (Real.exp (-(lam * (r - s))) : ℂ) * B r) (Ici s) μ := by
  have hm : Measurable (fun r : ℝ => ((Real.exp (-(lam * (r - s))) : ℝ) : ℂ)) := by fun_prop
  refine hB.integrableOn.norm.mono' (hm.aestronglyMeasurable.mul
    hB.integrableOn.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with r hr
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg hlam (sub_nonneg.mpr hr))))

/-- The rate `ν |k|²`. -/
noncomputable def rate (ν : ℝ) (k : Vec3) : ℝ := ν * normSq3 k

lemma normSq3_nonneg (k : Vec3) : 0 ≤ normSq3 k := by
  unfold normSq3 dot3
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (k i)

lemma rate_measurable (ν : ℝ) : Measurable (rate ν) := normSq3_continuous.measurable.const_mul ν

lemma rate_nonneg {ν : ℝ} (hν : 0 < ν) (k : Vec3) : 0 ≤ rate ν k := mul_nonneg hν.le (normSq3_nonneg k)

/-- The backward velocity test of the paper is the backward evolution of the source. -/
lemma backwardVelHat_eq_bwd {D ν : ℝ} (hD : 0 < D) (hν : 0 < ν) {b : Vec3 → ℝ}
    (hb : IsSmoothScalar3D b) (hbc : HasCompactSupport b) {R : ℝ} (hR : 0 < R) {t : ℝ} (f : FluidTest)
    {k : Vec3} (hk : k ≠ 0) (i : Fin 3)
    (hint : Integrable (fun r => srcHat D (restGrad D b R) t f i (r, k)) (timeMeas t))
    {s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    backwardVelHat D ν (restTemperature D b R) t f s k i =
      bwd (rate ν) (timeMeas t) (srcHat D (restGrad D b R) t f i) s k := by
  have h1 := exp_mul_integrableOn (s := s) (rate_nonneg hν k) (timeMeas_integrableOn hint)
  have h2 : IntegrableOn (fun r => (Real.exp (-(rate ν k * (r - s))) : ℂ) *
      srcHat D (restGrad D b R) t f i (r, k)) (Ioo s t) := by
    have h3 := h1
    rw [IntegrableOn, Measure.restrict_restrict measurableSet_Ici, inter_comm] at h3
    exact IntegrableOn.congr_set_ae h3 (Ioo_inter_Ici_ae hs).symm
  unfold bwd
  rw [timeMeas_setIntegral_Ici hs hst h2]
  unfold backwardVelHat
  congr 1
  · simp [srcHat, srcSign, srcProbe, rate]
  · refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    have h4 := transverse_source_eq' hD hb hbc hR (hs.trans hr.1.le) (D * (t - r)) f.temp hk i
    have h5 : srcHat D (restGrad D b R) t f i (r, k) = transverseProjC k (vecFourierTransform3D
        (fun x => smul3 (restTemperature D b R r x) (gradScalar3D (backwardTemp D t f.φ r) x)) k) i := by
      refine Eq.trans ?_ h4.symm
      unfold srcHat srcSign srcProbe
      simp only [ite_eq_left hr.2]
      push_cast
      rw [neg_one_mul]; rfl
    rw [h5]; rfl

/-- The temperature source: the transform of the test, at time `t`. -/
noncomputable def tempHat (φ : Vec3 → ℝ) (_ : Unit) (p : ℝ × Vec3) : ℂ := fourierTransform3D φ p.2

lemma tempHat_memLp (φ : SchwartzMap Vec3 ℝ) (t : ℝ) (u : Unit) :
    MemLp (tempHat (fun x => φ x) u) 2 ((Measure.dirac t).prod volume) := by
  have hm : Measurable (fourierTransform3D (fun x => φ x)) :=
    (fourier_param_measurable (F := fun q => φ q.2) ((schwartz_measurable φ).comp measurable_snd)).comp
      (measurable_const (a := (0 : ℝ)).prodMk measurable_id)
  have h : MemLp (fourierTransform3D (fun x => φ x)) 2 volume :=
    (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr (schwartz_admissible φ).2.1
  exact h.comp_snd (Measure.dirac t)

/-- The backward temperature test is the backward evolution of a unit mass at `t`. -/
lemma backwardTemp_eq_bwd {D : ℝ} (hD : 0 < D) (φ : SchwartzMap Vec3 ℝ) {s t : ℝ} (hst : s ≤ t)
    (k : Vec3) (u : Unit) :
    fourierTransform3D (backwardTemp D t (fun x => φ x) s) k =
      bwd (rate D) (Measure.dirac t) (tempHat (fun x => φ x) u) s k := by
  unfold bwd backwardTemp
  rw [← integral_indicator measurableSet_Ici, integral_dirac, indicator_of_mem (mem_Ici.mpr hst),
    fourierTransform3D_heatEvol φ.integrable (mul_nonneg hD.le (sub_nonneg.mpr hst))]
  unfold tempHat rate
  rw [mul_comm]
  congr 4; ring

lemma dirac_ae {t : ℝ} (ht : 0 ≤ t) : ∀ᵐ r ∂(Measure.dirac t), r ∈ Icc 0 t := by
  rw [ae_dirac_eq]; exact ⟨ht, le_rfl⟩

/-! ### Transversality and the contraction with the stress -/

lemma dot_transverseProjC {k : Vec3} (hk : k ≠ 0) (v : Fin 3 → ℂ) :
    ∑ i : Fin 3, (k i : ℂ) * transverseProjC k v i = 0 := by
  have hq : (normSq3 k : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    intro h
    apply hk
    funext i
    unfold normSq3 dot3 at h
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (k i)).mp h i
      (Finset.mem_univ i)
    simpa using h1
  have hn : (normSq3 k : ℂ) = ∑ i : Fin 3, (k i : ℂ) * (k i : ℂ) := by
    unfold normSq3 dot3; push_cast; rfl
  unfold transverseProjC
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  have h2 : ∑ i : Fin 3, (k i : ℂ) * ((∑ j : Fin 3, (k j : ℂ) * v j) / (normSq3 k : ℂ) * (k i : ℂ)) =
      (∑ j : Fin 3, (k j : ℂ) * v j) / (normSq3 k : ℂ) * (normSq3 k : ℂ) := by
    conv_rhs => rw [hn, Finset.mul_sum]
    rw [← hn]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h2, div_mul_cancel₀ _ hq, sub_self]

lemma dot_bwd {D ν : ℝ} (hν : 0 < ν) {G : ℝ → Vec3 → Vec3} {t : ℝ} {f : FluidTest} {k : Vec3}
    (hk : k ≠ 0) (hint : ∀ i, Integrable (fun r => srcHat D G t f i (r, k)) (timeMeas t)) (s : ℝ) :
    ∑ i : Fin 3, (k i : ℂ) * bwd (rate ν) (timeMeas t) (srcHat D G t f i) s k = 0 := by
  unfold bwd
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ fun i _ =>
    (exp_mul_integrableOn (s := s) (rate_nonneg hν k) (hint i)).const_mul _]
  refine integral_eq_zero_of_ae (ae_of_all _ fun r => ?_)
  have h : ∑ i : Fin 3, (k i : ℂ) * ((Real.exp (-(rate ν k * (r - s))) : ℂ) * srcHat D G t f i (r, k)) =
      (Real.exp (-(rate ν k * (r - s))) : ℂ) * (srcSign t r : ℂ) *
        ∑ i : Fin 3, (k i : ℂ) * transverseProjC k (vecFourierTransform3D (srcProbe D G t f r) k) i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold srcHat; ring
  refine h.trans ?_
  rw [dot_transverseProjC hk, mul_zero]; rfl

/-- Contraction of the stress covariance with two transverse vectors. -/
lemma stress_contraction (ν : ℝ) (k : Vec3) (u v : Fin 3 → ℂ) (hu : ∑ i : Fin 3, (k i : ℂ) * u i = 0) :
    (∑ i : Fin 3, ∑ j : Fin 3, ∑ i' : Fin 3, ∑ j' : Fin 3,
      ((2 * ν * isotropicRank4 i j i' j' : ℝ) : ℂ) * ((k j : ℂ) * u i) *
        starRingEnd ℂ ((k j' : ℂ) * v i')) =
      ((2 * rate ν k : ℝ) : ℂ) * ∑ i : Fin 3, u i * starRingEnd ℂ (v i) := by
  simp only [Fin.sum_univ_three] at hu ⊢
  simp only [isotropicRank4, kroneckerDelta, rate, normSq3, dot3, Fin.sum_univ_three, map_mul,
    Complex.conj_ofReal, Fin.isValue, ite_true, ite_false, zero_ne_one, one_ne_zero, Fin.reduceEq]
  push_cast
  linear_combination ((2 : ℂ) * ν / 3) * ((k 0 : ℂ) * starRingEnd ℂ (v 0) +
    (k 1 : ℂ) * starRingEnd ℂ (v 1) + (k 2 : ℂ) * starRingEnd ℂ (v 2)) * hu

/-- Contraction of the heat-flux covariance. -/
lemma heatFlux_contraction (D : ℝ) (k : Vec3) (u v : ℂ) :
    (∑ i : Fin 3, ∑ j : Fin 3,
      ((2 * D / thermalHeatCapacity * kroneckerDelta i j : ℝ) : ℂ) * ((k i : ℂ) * u) *
        starRingEnd ℂ ((k j : ℂ) * v)) =
      ((1 / thermalHeatCapacity * (2 * rate D k) : ℝ) : ℂ) * (u * starRingEnd ℂ v) := by
  simp only [kroneckerDelta, rate, normSq3, dot3, Fin.sum_univ_three, map_mul, Complex.conj_ofReal,
    Fin.isValue, ite_true, ite_false, zero_ne_one, one_ne_zero, Fin.reduceEq]
  push_cast
  ring

end HardSphereFluctuations.Proofs.BulkField.Cov
