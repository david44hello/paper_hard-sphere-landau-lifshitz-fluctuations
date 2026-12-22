-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.BulkField.Features
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Gradients of heat evolutions and the transverse source

The gradient commutes with the heat evolution, and the Fourier transform of a gradient is parallel to
the wave vector.
-/

namespace HardSphereFluctuations.Proofs.BulkField.Cov

open scoped BigOperators NNReal
open MeasureTheory Filter Topology Set
open HardSphereFluctuations.Proofs.BulkVelHeat

lemma normSq3_continuous : Continuous normSq3 := by
  unfold normSq3 dot3; fun_prop

lemma heatKernel3D_continuous (a : ℝ) : Continuous (heatKernel3D a) := by
  unfold heatKernel3D
  exact continuous_const.mul (Real.continuous_exp.comp (normSq3_continuous.neg.div_const _))

lemma heatKernel3D_nonneg {a : ℝ} (ha : 0 < a) (y : Vec3) : 0 ≤ heatKernel3D a y := by
  unfold heatKernel3D; positivity

lemma heatConv3D_eq_sub (a : ℝ) (f : Vec3 → ℝ) (x : Vec3) :
    heatConv3D a f x = ∫ y : Vec3, heatKernel3D a y * f (x - y) := by
  have hsub : ∀ y : Vec3, sub3 x y = x - y := fun _ => rfl
  unfold heatConv3D
  simp_rw [hsub]
  simpa only [sub_sub_cancel] using
    (integral_sub_left_eq_self (fun y : Vec3 => heatKernel3D a (x - y) * f y) volume x).symm

/-- `C¹` functions that are bounded together with their derivative. -/
structure IsC1Bdd (f : Vec3 → ℝ) : Prop where
  smooth : ContDiff ℝ 1 f
  bdd : ∃ C : ℝ, ∀ x, |f x| ≤ C
  bdd' : ∃ C : ℝ, ∀ x, ‖fderiv ℝ f x‖ ≤ C

lemma IsC1Bdd.differentiable {f : Vec3 → ℝ} (hf : IsC1Bdd f) : Differentiable ℝ f :=
  hf.smooth.differentiable one_ne_zero

lemma IsC1Bdd.continuous_fderiv {f : Vec3 → ℝ} (hf : IsC1Bdd f) : Continuous (fderiv ℝ f) :=
  hf.smooth.continuous_fderiv one_ne_zero

lemma IsC1Bdd.fderiv_kernel_integrable {f : Vec3 → ℝ} (hf : IsC1Bdd f) {a : ℝ} (ha : 0 < a)
    (x : Vec3) : Integrable (fun y : Vec3 => heatKernel3D a y • fderiv ℝ f (x - y)) := by
  obtain ⟨C, hC⟩ := hf.bdd'
  refine ((heatKernel3D_integrable_vh ha).mul_const C).mono'
    ((heatKernel3D_continuous a).smul
      (hf.continuous_fderiv.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  rw [norm_smul, Real.norm_of_nonneg (heatKernel3D_nonneg ha y)]
  exact mul_le_mul_of_nonneg_left (hC _) (heatKernel3D_nonneg ha y)

lemma IsC1Bdd.kernel_integrable {f : Vec3 → ℝ} (hf : IsC1Bdd f) {a : ℝ} (ha : 0 < a)
    (x : Vec3) : Integrable (fun y : Vec3 => heatKernel3D a y * f (x - y)) := by
  obtain ⟨C, hC⟩ := hf.bdd
  refine ((heatKernel3D_integrable_vh ha).mul_const C).mono'
    ((heatKernel3D_continuous a).mul
      (hf.smooth.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  rw [norm_mul, Real.norm_of_nonneg (heatKernel3D_nonneg ha y), Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hC _) (heatKernel3D_nonneg ha y)

lemma IsC1Bdd.hasFDerivAt_heatConv {f : Vec3 → ℝ} (hf : IsC1Bdd f) {a : ℝ} (ha : 0 < a) (x : Vec3) :
    HasFDerivAt (heatConv3D a f) (∫ y : Vec3, heatKernel3D a y • fderiv ℝ f (x - y)) x := by
  obtain ⟨C, hC⟩ := hf.bdd'
  have hEq : heatConv3D a f = fun x => ∫ y : Vec3, heatKernel3D a y * f (x - y) :=
    funext (heatConv3D_eq_sub a f)
  rw [hEq]
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := univ)
    (F' := fun x y => heatKernel3D a y • fderiv ℝ f (x - y))
    (bound := fun y => heatKernel3D a y * C) univ_mem
    (Eventually.of_forall fun z => (hf.kernel_integrable ha z).aestronglyMeasurable)
    (hf.kernel_integrable ha x) (hf.fderiv_kernel_integrable ha x).aestronglyMeasurable
    (ae_of_all _ fun y z _ => ?_) ((heatKernel3D_integrable_vh ha).mul_const C)
    (ae_of_all _ fun y z _ => ?_)
  · rw [norm_smul, Real.norm_of_nonneg (heatKernel3D_nonneg ha y)]
    exact mul_le_mul_of_nonneg_left (hC _) (heatKernel3D_nonneg ha y)
  · have h1 : HasFDerivAt (fun z : Vec3 => f (z - y)) (fderiv ℝ f (z - y)) z := by
      have h := (hf.differentiable (z - y)).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const y)
      exact h.congr_fderiv (ContinuousLinearMap.comp_id _)
    exact h1.const_mul (heatKernel3D a y)

/-- The heat evolution commutes with the gradient. -/
lemma IsC1Bdd.gradScalar3D_heatEvol {f : Vec3 → ℝ} (hf : IsC1Bdd f) (a : ℝ) (x : Vec3) (i : Fin 3) :
    gradScalar3D (heatEvol a f) x i = heatEvol a (fun z => gradScalar3D f z i) x := by
  unfold heatEvol
  split_ifs with ha
  · rfl
  · have ha' : 0 < a := not_le.mp ha
    unfold gradScalar3D
    rw [(hf.hasFDerivAt_heatConv ha' x).fderiv, heatConv3D_eq_sub,
      ContinuousLinearMap.integral_apply (hf.fderiv_kernel_integrable ha' x)]
    rfl

lemma IsC1Bdd.differentiable_heatEvol {f : Vec3 → ℝ} (hf : IsC1Bdd f) (a : ℝ) :
    Differentiable ℝ (heatEvol a f) := by
  unfold heatEvol
  split_ifs with ha
  · exact hf.differentiable
  · exact fun x => (hf.hasFDerivAt_heatConv (not_le.mp ha) x).differentiableAt

/-- The heat evolution of a bounded function is bounded. -/
lemma heatEvol_bdd {f : Vec3 → ℝ} (hf : ∃ C : ℝ, ∀ x, |f x| ≤ C) (a : ℝ) :
    ∃ C : ℝ, ∀ x, |heatEvol a f x| ≤ C := by
  obtain ⟨C, hC⟩ := hf
  unfold heatEvol
  split_ifs with ha
  · exact ⟨C, hC⟩
  · have ha' : 0 < a := not_le.mp ha
    refine ⟨∫ y : Vec3, heatKernel3D a y * C, fun x => ?_⟩
    rw [heatConv3D_eq_sub, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((heatKernel3D_integrable_vh ha').mul_const C)
      (ae_of_all _ fun y => ?_)
    rw [norm_mul, Real.norm_of_nonneg (heatKernel3D_nonneg ha' y), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hC _) (heatKernel3D_nonneg ha' y)

lemma heatEvol_integrable {f : Vec3 → ℝ} (hf : Integrable f) (a : ℝ) : Integrable (heatEvol a f) := by
  unfold heatEvol
  split_ifs with ha
  · exact hf
  · exact (fourierTransform3D_heatConv3D (not_le.mp ha) f hf 0).1

/-- The heat evolution multiplies the Fourier transform by `e^{-a |k|²}`. -/
lemma fourierTransform3D_heatEvol {f : Vec3 → ℝ} (hf : Integrable f) {a : ℝ} (ha : 0 ≤ a) (k : Vec3) :
    fourierTransform3D (heatEvol a f) k =
      fourierTransform3D f k * ((Real.exp (-(a * normSq3 k)) : ℝ) : ℂ) := by
  unfold heatEvol
  split_ifs with h
  · obtain rfl : a = 0 := le_antisymm h ha
    simp
  · exact (fourierTransform3D_heatConv3D (not_le.mp h) f hf k).2

/-! ### Schwartz tests and the background -/

lemma isC1Bdd_schwartz (φ : SchwartzMap Vec3 ℝ) : IsC1Bdd (fun x => φ x) := by
  refine ⟨φ.smooth 1, ?_, ?_⟩
  · obtain ⟨C, _, hC⟩ := φ.decay 0 0
    exact ⟨C, fun x => by simpa using hC x⟩
  · obtain ⟨C, _, hC⟩ := φ.decay 0 1
    refine ⟨C, fun x => ?_⟩
    have h := hC x
    rwa [pow_zero, one_mul, norm_iteratedFDeriv_one] at h

lemma schwartz_grad_integrable (φ : SchwartzMap Vec3 ℝ) (i : Fin 3) :
    Integrable (fun x => gradScalar3D (fun x => φ x) x i) :=
  (LineDeriv.lineDerivOp (Pi.single i (1 : ℝ) : Vec3) φ).integrable.congr
    (ae_of_all _ fun x => SchwartzMap.lineDerivOp_apply_eq_fderiv _ φ x)

/-- The initial background `x ↦ R b(x / R)`. -/
noncomputable def initTemp (b : Vec3 → ℝ) (R : ℝ) : Vec3 → ℝ := fun x => R * b (smul3 R⁻¹ x)

lemma initTemp_hasFDerivAt {b : Vec3 → ℝ} (hb : IsSmoothScalar3D b) {R : ℝ} (hR : 0 < R) (x : Vec3) :
    HasFDerivAt (initTemp b R) (fderiv ℝ b (smul3 R⁻¹ x)) x := by
  have hbd : Differentiable ℝ b := ContDiff.differentiable hb (by simp)
  have h1 : HasFDerivAt (fun z : Vec3 => smul3 R⁻¹ z) (R⁻¹ • ContinuousLinearMap.id ℝ Vec3) x :=
    (hasFDerivAt_id x).const_smul R⁻¹
  have h2 := ((hbd (smul3 R⁻¹ x)).hasFDerivAt.comp x h1).const_mul R
  refine h2.congr_fderiv ?_
  ext v
  simp [hR.ne']

lemma isC1Bdd_initTemp {b : Vec3 → ℝ} (hb : IsSmoothScalar3D b) (hbc : HasCompactSupport b)
    {R : ℝ} (hR : 0 < R) : IsC1Bdd (initTemp b R) := by
  have hbC1 : ContDiff ℝ 1 b := ContDiff.of_le hb (by exact_mod_cast le_top)
  refine ⟨?_, ?_, ?_⟩
  · unfold initTemp smul3
    have h : ContDiff ℝ 1 (fun x : Vec3 => fun i : Fin 3 => R⁻¹ * x i) := by fun_prop
    exact contDiff_const.mul (hbC1.comp h)
  · obtain ⟨C, hC⟩ := hbc.exists_bound_of_continuous hbC1.continuous
    refine ⟨R * C, fun x => ?_⟩
    unfold initTemp
    rw [abs_mul, abs_of_pos hR]
    exact mul_le_mul_of_nonneg_left (hC _) hR.le
  · obtain ⟨C, hC⟩ := (hbc.fderiv ℝ).exists_bound_of_continuous (hbC1.continuous_fderiv one_ne_zero)
    exact ⟨C, fun x => by rw [(initTemp_hasFDerivAt hb hR x).fderiv]; exact hC _⟩

lemma gradScalar3D_initTemp {b : Vec3 → ℝ} (hb : IsSmoothScalar3D b) {R : ℝ} (hR : 0 < R) (x : Vec3) :
    gradScalar3D (initTemp b R) x = gradScalar3D b (smul3 R⁻¹ x) := by
  funext i
  unfold gradScalar3D
  rw [(initTemp_hasFDerivAt hb hR x).fderiv]

/-- Parabolic scaling of the heat kernel. -/
lemma heatKernel3D_scale {a R : ℝ} (ha : 0 < a) (hR : 0 < R) (y : Vec3) :
    R ^ 3 * heatKernel3D a (R • y) = heatKernel3D (a / R ^ 2) y := by
  unfold heatKernel3D
  have hn : normSq3 (R • y) = R ^ 2 * normSq3 y := by
    simp only [normSq3, dot3, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]; ring
  have hexp : -(R ^ 2 * normSq3 y) / (4 * a) = -normSq3 y / (4 * (a / R ^ 2)) := by
    field_simp
  have hpow : (4 * Real.pi * (a / R ^ 2)) ^ (-((3 : ℝ) / 2)) =
      R ^ 3 * (4 * Real.pi * a) ^ (-((3 : ℝ) / 2)) := by
    rw [show 4 * Real.pi * (a / R ^ 2) = (4 * Real.pi * a) * (R ^ 2)⁻¹ by ring,
      Real.mul_rpow (by positivity) (by positivity), mul_comm (R ^ 3)]
    congr 1
    rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_neg,
      ← Real.rpow_natCast R 2, ← Real.rpow_mul hR.le, ← Real.rpow_natCast R 3]
    congr 1; norm_num
  rw [hn, hexp, hpow]; ring

lemma heatConv3D_rescale {a R : ℝ} (ha : 0 < a) (hR : 0 < R) (g : Vec3 → ℝ) (x : Vec3) :
    heatConv3D a (fun z => g (smul3 R⁻¹ z)) x =
      ∫ y : Vec3, heatKernel3D (a / R ^ 2) y * g (sub3 (smul3 R⁻¹ x) y) := by
  rw [heatConv3D_eq_sub]
  have h := Measure.integral_comp_smul (volume : Measure Vec3)
    (fun y : Vec3 => heatKernel3D a y * g (smul3 R⁻¹ (x - y))) R
  simp only [Module.finrank_fin_fun, abs_inv, abs_pow, abs_of_pos hR, smul_eq_mul] at h
  have h2 : ∫ y : Vec3, heatKernel3D a y * g (smul3 R⁻¹ (x - y)) =
      R ^ 3 * ∫ y : Vec3, heatKernel3D a (R • y) * g (smul3 R⁻¹ (x - R • y)) := by
    rw [h, ← mul_assoc, mul_inv_cancel₀ (pow_pos hR 3).ne', one_mul]
  rw [h2, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [← mul_assoc, heatKernel3D_scale ha hR]
  congr 2
  funext i
  simp only [smul3, sub3, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp

theorem gradScalar3D_restTemperature' {D : ℝ} (hD : 0 < D) {b : Vec3 → ℝ} (hb : IsSmoothScalar3D b)
    (hbc : HasCompactSupport b) {R : ℝ} (hR : 0 < R) {s : ℝ} (hs : 0 ≤ s) (x : Vec3) :
    gradScalar3D (restTemperature D b R s) x = restGrad D b R s x := by
  funext i
  have h := (isC1Bdd_initTemp hb hbc hR).gradScalar3D_heatEvol (D * s) x i
  have h0 : restTemperature D b R s = heatEvol (D * s) (initTemp b R) := rfl
  rw [h0, h]
  simp_rw [gradScalar3D_initTemp hb hR]
  unfold restGrad heatEvolvedGradAt heatEvol
  rcases hs.eq_or_lt with rfl | hs
  · simp
  · rw [ite_eq_right (not_le.mpr (mul_pos hD hs)),
      ite_eq_right (not_le.mpr (div_pos hs (pow_pos hR 2)))]
    have h1 := heatConv3D_rescale (mul_pos hD hs) hR (fun z => gradScalar3D b z i) x
    rw [h1, mul_div_assoc]

/-! ### The Fourier transform of a gradient -/

/-- `x ↦ k · x` as a continuous linear map. -/
noncomputable def dotCLM (k : Vec3) : Vec3 →L[ℝ] ℝ :=
  ∑ j : Fin 3, k j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j

lemma dotCLM_apply (k x : Vec3) : dotCLM k x = dot3 k x := by
  simp [dotCLM, dot3]

lemma dotCLM_single (k : Vec3) (i : Fin 3) : dotCLM k (Pi.single i (1 : ℝ)) = k i := by
  rw [dotCLM_apply, dot3, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · simp

/-- The Fourier character. -/
noncomputable def character (k x : Vec3) : ℂ := Complex.exp (-(Complex.I * (dot3 k x : ℂ)))

lemma character_norm (k x : Vec3) : ‖character k x‖ = 1 := by
  unfold character
  rw [show -(Complex.I * (dot3 k x : ℂ)) = ((-dot3 k x : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma character_hasFDerivAt (k x : Vec3) :
    HasFDerivAt (character k)
      (character k x • (-(Complex.I • (Complex.ofRealCLM.comp (dotCLM k))))) x := by
  have h1 : HasFDerivAt (fun x : Vec3 => ((dot3 k x : ℝ) : ℂ)) (Complex.ofRealCLM.comp (dotCLM k)) x := by
    have h := (Complex.ofRealCLM.comp (dotCLM k)).hasFDerivAt (x := x)
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    simp [dotCLM_apply]
  exact ((h1.const_mul Complex.I).neg).cexp

lemma character_fderiv (k x : Vec3) (i : Fin 3) :
    fderiv ℝ (character k) x (Pi.single i (1 : ℝ)) = -(Complex.I * (k i : ℂ)) * character k x := by
  rw [(character_hasFDerivAt k x).fderiv]
  simp only [smul_neg, neg_apply, smul_apply, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, dotCLM_single, smul_eq_mul]
  ring

lemma character_continuous (k : Vec3) : Continuous (character k) :=
  continuous_iff_continuousAt.mpr fun x => (character_hasFDerivAt k x).continuousAt

lemma character_mul_integrable (k : Vec3) {F : Vec3 → ℝ} (hF : Integrable F) :
    Integrable (fun x => character k x * (F x : ℂ)) := by
  refine hF.norm.mono' ((character_continuous k).aestronglyMeasurable.mul
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hF.aestronglyMeasurable))
    (ae_of_all _ fun x => ?_)
  rw [norm_mul, character_norm, one_mul, Complex.norm_real]

/-- `(∂_i F)^(k) = i k_i F̂(k)`. -/
lemma fourierTransform3D_grad {F : Vec3 → ℝ} (hd : Differentiable ℝ F) (hF : Integrable F) (i : Fin 3)
    (hF' : Integrable (fun x => gradScalar3D F x i)) (k : Vec3) :
    fourierTransform3D (fun x => gradScalar3D F x i) k =
      Complex.I * (k i : ℂ) * fourierTransform3D F k := by
  have hg : ∀ x, HasFDerivAt (fun x => ((F x : ℝ) : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ F x)) x :=
    fun x => Complex.ofRealCLM.hasFDerivAt.comp x (hd x).hasFDerivAt
  have hg' : ∀ x, fderiv ℝ (fun x => ((F x : ℝ) : ℂ)) x (Pi.single i (1 : ℝ)) =
      ((gradScalar3D F x i : ℝ) : ℂ) := fun x => by rw [(hg x).fderiv]; rfl
  have h1 : Integrable (fun x => fderiv ℝ (character k) x (Pi.single i (1 : ℝ)) * ((F x : ℝ) : ℂ)) := by
    simp_rw [character_fderiv, mul_assoc]
    exact (character_mul_integrable k hF).const_mul _
  have h2 : Integrable (fun x => character k x *
      fderiv ℝ (fun x => ((F x : ℝ) : ℂ)) x (Pi.single i (1 : ℝ))) := by
    simp_rw [hg']; exact character_mul_integrable k hF'
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 (character_mul_integrable k hF)
    (fun x _ => (character_hasFDerivAt k x).differentiableAt) (fun x _ => (hg x).differentiableAt)
  simp_rw [hg', character_fderiv, mul_assoc] at h
  rw [integral_const_mul] at h
  unfold fourierTransform3D
  refine h.trans ?_
  simp only [character]
  ring

/-- Products of a bounded and an integrable differentiable function. -/
lemma vecFourier_grad_mul {θ ψ : Vec3 → ℝ} (hθd : Differentiable ℝ θ) (hψd : Differentiable ℝ ψ)
    (hθ : ∃ C : ℝ, ∀ x, |θ x| ≤ C) (hψ : Integrable ψ) (i : Fin 3)
    (hθ' : ∃ C : ℝ, ∀ x, |gradScalar3D θ x i| ≤ C)
    (hθm : Measurable (fun x => gradScalar3D θ x i))
    (hψ' : Integrable (fun x => gradScalar3D ψ x i)) (k : Vec3) :
    fourierTransform3D (fun x => θ x * gradScalar3D ψ x i) k =
      Complex.I * (k i : ℂ) * fourierTransform3D (fun x => θ x * ψ x) k -
        fourierTransform3D (fun x => ψ x * gradScalar3D θ x i) k := by
  obtain ⟨C, hC⟩ := hθ
  obtain ⟨C', hC'⟩ := hθ'
  have hI : Integrable (fun x => θ x * ψ x) :=
    hψ.bdd_mul hθd.continuous.aestronglyMeasurable (ae_of_all _ hC)
  have hI1 : Integrable (fun x => θ x * gradScalar3D ψ x i) :=
    hψ'.bdd_mul hθd.continuous.aestronglyMeasurable (ae_of_all _ hC)
  have hI2 : Integrable (fun x => ψ x * gradScalar3D θ x i) := by
    simp_rw [mul_comm (ψ _)]
    exact hψ.bdd_mul hθm.aestronglyMeasurable (ae_of_all _ hC')
  have hgrad : ∀ x, gradScalar3D (fun x => θ x * ψ x) x i =
      θ x * gradScalar3D ψ x i + ψ x * gradScalar3D θ x i := by
    intro x
    unfold gradScalar3D
    have h := ((hθd x).hasFDerivAt.mul (hψd x).hasFDerivAt).fderiv
    have h' : fderiv ℝ (fun x => θ x * ψ x) x = θ x • fderiv ℝ ψ x + ψ x • fderiv ℝ θ x := h
    rw [h']; rfl
  have h : fourierTransform3D (fun x => gradScalar3D (fun x => θ x * ψ x) x i) k =
      Complex.I * (k i : ℂ) * fourierTransform3D (fun x => θ x * ψ x) k :=
    fourierTransform3D_grad (hθd.mul hψd) hI i
      ((hI1.add hI2).congr (ae_of_all _ fun x => (hgrad x).symm)) k
  have hsum : fourierTransform3D (fun x => gradScalar3D (fun x => θ x * ψ x) x i) k =
      fourierTransform3D (fun x => θ x * gradScalar3D ψ x i) k +
        fourierTransform3D (fun x => ψ x * gradScalar3D θ x i) k := by
    simp_rw [hgrad]
    unfold fourierTransform3D
    refine (integral_congr_ae (ae_of_all _ fun x => ?_)).trans
      (integral_add (character_mul_integrable k hI1) (character_mul_integrable k hI2))
    push_cast; ring
  rw [← h]
  exact eq_sub_of_add_eq hsum.symm

lemma transverseProjC_parallel_sub {k : Vec3} (hk : k ≠ 0) (c : ℂ) (v : Fin 3 → ℂ) (i : Fin 3) :
    transverseProjC k (fun j => c * (k j : ℂ) - v j) i = -transverseProjC k v i := by
  have h := transverseProjC_parallel_eq_zero hk c i
  unfold transverseProjC at h ⊢
  simp_rw [mul_sub, Finset.sum_sub_distrib, sub_div]
  linear_combination h

lemma gradScalar3D_measurable (f : Vec3 → ℝ) (i : Fin 3) : Measurable (fun x => gradScalar3D f x i) :=
  measurable_fderiv_apply_const ℝ f _

theorem transverse_source_eq' {D : ℝ} (hD : 0 < D) {b : Vec3 → ℝ} (hb : IsSmoothScalar3D b)
    (hbc : HasCompactSupport b) {R : ℝ} (hR : 0 < R) {s : ℝ} (hs : 0 ≤ s) (a : ℝ)
    (φ : SchwartzMap Vec3 ℝ) {k : Vec3} (hk : k ≠ 0) (i : Fin 3) :
    transverseProjC k (vecFourierTransform3D
        (fun x => smul3 (restTemperature D b R s x) (gradScalar3D (heatEvol a (fun x => φ x)) x)) k) i =
      -transverseProjC k (vecFourierTransform3D (gradProbe (restGrad D b R s) a (fun x => φ x)) k) i := by
  have hθ := isC1Bdd_initTemp hb hbc hR
  have hφ := isC1Bdd_schwartz φ
  set θ : Vec3 → ℝ := restTemperature D b R s with hθdef
  have hθe : θ = heatEvol (D * s) (initTemp b R) := rfl
  set ψ : Vec3 → ℝ := heatEvol a (fun x => φ x) with hψdef
  have hθgrad : ∀ j : Fin 3, ∃ C : ℝ, ∀ x, |gradScalar3D θ x j| ≤ C := by
    intro j
    have h : ∃ C : ℝ, ∀ x, |gradScalar3D (initTemp b R) x j| ≤ C := by
      obtain ⟨C, hC⟩ := hθ.bdd'
      refine ⟨C * ‖(Pi.single j (1 : ℝ) : Vec3)‖, fun x => ?_⟩
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))
    obtain ⟨C, hC⟩ := heatEvol_bdd h (D * s)
    exact ⟨C, fun x => by rw [hθe, hθ.gradScalar3D_heatEvol]; exact hC x⟩
  have hψgrad : ∀ j : Fin 3, Integrable (fun x => gradScalar3D ψ x j) := by
    intro j
    have h : (fun x => gradScalar3D ψ x j) = heatEvol a (fun z => gradScalar3D (fun x => φ x) z j) :=
      funext fun x => hφ.gradScalar3D_heatEvol a x j
    rw [h]; exact heatEvol_integrable (schwartz_grad_integrable φ j) a
  have hvec : vecFourierTransform3D (fun x => smul3 (θ x) (gradScalar3D ψ x)) k =
      fun j => (Complex.I * fourierTransform3D (fun x => θ x * ψ x) k) * (k j : ℂ) -
        vecFourierTransform3D (gradProbe (restGrad D b R s) a (fun x => φ x)) k j := by
    funext j
    have h := vecFourier_grad_mul (θ := θ) (ψ := ψ) (hθ.differentiable_heatEvol _)
      (hφ.differentiable_heatEvol _) (heatEvol_bdd hθ.bdd _) (heatEvol_integrable φ.integrable a) j
      (hθgrad j) (gradScalar3D_measurable θ j) (hψgrad j) k
    have h2 : (fun x => ψ x * gradScalar3D θ x j) =
        fun x => gradProbe (restGrad D b R s) a (fun x => φ x) x j := by
      funext x
      rw [hθdef, gradScalar3D_restTemperature' hD hb hbc hR hs]; rfl
    rw [h2] at h
    refine h.trans ?_
    unfold vecFourierTransform3D
    ring
  rw [hvec, transverseProjC_parallel_sub hk]

end HardSphereFluctuations.Proofs.BulkField.Cov
