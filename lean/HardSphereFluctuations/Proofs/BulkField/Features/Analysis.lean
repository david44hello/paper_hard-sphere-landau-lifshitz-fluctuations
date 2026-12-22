-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.RestFluid
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Function.L2Space
import HardSphereFluctuations.Proofs.BulkHeatAndPath
import HardSphereFluctuations.Proofs.BulkSpatialFourier
import HardSphereFluctuations.Proofs.BulkVelocityHeatIntegral
import HardSphereFluctuations.Proofs.EquilibriumFluidField
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

/-!
# Fourier transform and heat evolution on tests

Facts about `fourierTransform3D` and `heatEvol` on `L¹ ∩ L²` and on Schwartz functions, and two
facts on Bochner integrals with values in a Hilbert space.
-/

namespace HardSphereFluctuations.Proofs.BulkField.FeatureAux

open scoped BigOperators NNReal LineDeriv SchwartzMap
open MeasureTheory Filter Topology Set

/-! ### Bochner integrals in a Hilbert space -/

/-- The integral of a function with values in a closed subspace is in that subspace. -/
lemma integral_mem_of_isClosed {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {K : Submodule ℝ E}
    (hK : IsClosed (K : Set E)) {f : α → E} (hf : ∀ x, f x ∈ K) : ∫ x, f x ∂μ ∈ K := by
  by_cases hi : Integrable f μ
  · have : CompleteSpace K := hK.completeSpace_coe
    rw [← K.orthogonal_orthogonal, Submodule.mem_orthogonal]
    intro u hu
    rw [← integral_inner hi]
    have h0 : ∀ x, inner ℝ u (f x) = 0 := fun x =>
      Submodule.inner_left_of_mem_orthogonal (hf x) hu
    simp [h0]
  · rw [integral_undef hi]
    exact K.zero_mem

/-- An element orthogonal to all values of `f` is orthogonal to the integral of `f`. -/
lemma inner_integral_eq_zero {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {f : α → E} {z : E}
    (hf : ∀ x, inner ℝ z (f x) = 0) : inner ℝ z (∫ x, f x ∂μ) = 0 := by
  by_cases hi : Integrable f μ
  · rw [← integral_inner hi]
    simp [hf]
  · rw [integral_undef hi, inner_zero_right]

/-- The inner product of two integrals depends only on the inner products of the integrands. -/
lemma inner_integral_congr {α β E F : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {f : α → E} {g : β → E} {f' : α → F} {g' : β → F}
    (hf : Integrable f μ) (hg : Integrable g ν) (hf' : Integrable f' μ) (hg' : Integrable g' ν)
    (h : ∀ x y, inner ℝ (f x) (g y) = inner ℝ (f' x) (g' y)) :
    inner ℝ (∫ x, f x ∂μ) (∫ y, g y ∂ν) = inner ℝ (∫ x, f' x ∂μ) (∫ y, g' y ∂ν) := by
  rw [← integral_inner hg, ← integral_inner hg']
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [real_inner_comm, real_inner_comm (g' y), ← integral_inner hf, ← integral_inner hf']
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [real_inner_comm, h, real_inner_comm]

/-! ### The Euclidean square -/

lemma normSq3_eq_sum_bf (x : Vec3) : normSq3 x = ∑ i : Fin 3, (x i) ^ 2 := by
  unfold normSq3 dot3
  exact Finset.sum_congr rfl fun i _ => (sq (x i)).symm

lemma normSq3_nonneg_bf (x : Vec3) : 0 ≤ normSq3 x := by
  rw [normSq3_eq_sum_bf]
  exact Finset.sum_nonneg fun i _ => sq_nonneg (x i)

lemma normSq3_continuous_bf : Continuous (fun k : Vec3 => normSq3 k) := by
  have hEq : (fun k : Vec3 => normSq3 k) = fun k => ∑ i : Fin 3, (k i) ^ 2 :=
    funext normSq3_eq_sum_bf
  rw [hEq]
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2

/-! ### Linearity of the Fourier transform -/

lemma fourierKernel_continuous (k : Vec3) :
    Continuous (fun x : Vec3 => Complex.exp (-(Complex.I * (dot3 k x : ℂ)))) := by
  unfold dot3
  simp only [Fin.sum_univ_three]
  fun_prop

lemma fourierKernel_norm (k x : Vec3) : ‖Complex.exp (-(Complex.I * (dot3 k x : ℂ)))‖ = 1 := by
  rw [show -(Complex.I * (dot3 k x : ℂ)) = ((-dot3 k x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

lemma fourierIntegrand_integrable {f : Vec3 → ℝ} (hf : Integrable f) (k : Vec3) :
    Integrable (fun x : Vec3 => Complex.exp (-(Complex.I * (dot3 k x : ℂ))) * (f x : ℂ)) := by
  refine hf.norm.mono' ((fourierKernel_continuous k).aestronglyMeasurable.mul
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable))
    (ae_of_all _ fun x => ?_)
  rw [norm_mul, fourierKernel_norm, one_mul, Complex.norm_real]

lemma ft_sub {f g : Vec3 → ℝ} (hf : Integrable f) (hg : Integrable g) (k : Vec3) :
    fourierTransform3D (fun x => f x - g x) k = fourierTransform3D f k - fourierTransform3D g k := by
  unfold fourierTransform3D
  rw [← integral_sub (fourierIntegrand_integrable hf k) (fourierIntegrand_integrable hg k)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  push_cast
  ring

lemma ft_continuous {f : Vec3 → ℝ} (hf : Integrable f) : Continuous (fourierTransform3D f) := by
  refine continuous_of_dominated (bound := fun x => ‖f x‖)
    (fun k => (fourierIntegrand_integrable hf k).aestronglyMeasurable) (fun k => ae_of_all _ fun x => ?_)
    hf.norm (ae_of_all _ fun x => ?_)
  · rw [norm_mul, fourierKernel_norm, one_mul, Complex.norm_real]
  · unfold dot3
    simp only [Fin.sum_univ_three]
    fun_prop

/-- The square of the transform of an `L¹ ∩ L²` function is integrable. -/
lemma ft_sq_integrable {f : Vec3 → ℝ} (hf : Integrable f) (hf2 : MemLp f 2) :
    Integrable (fun k => ‖fourierTransform3D f k‖ ^ 2) :=
  (EqFluidField.fourierTransform3D_plancherel_L1_L2 hf hf2).2.1

/-- Plancherel for `L¹ ∩ L²`. -/
lemma ft_plancherel {f : Vec3 → ℝ} (hf : Integrable f) (hf2 : MemLp f 2) :
    (2 * Real.pi) ^ (-(3 : ℝ)) * ∫ k, ‖fourierTransform3D f k‖ ^ 2 = ∫ x, (f x) ^ 2 :=
  (EqFluidField.fourierTransform3D_plancherel_L1_L2 hf hf2).2.2

/-! ### Schwartz functions -/

/-- The transform of a partial derivative. -/
lemma ft_partial (φ : SchwartzMap Vec3 ℝ) (i : Fin 3) (k : Vec3) :
    fourierTransform3D (fun x => (∂_{(Pi.single i 1 : Vec3)} φ) x) k =
      Complex.I * (k i : ℂ) * fourierTransform3D (fun x => φ x) k := by
  set v : Vec3 := Pi.single i 1 with hv
  have hdot : ∀ x : Vec3, HasFDerivAt (fun x : Vec3 => dot3 k x)
      (∑ j : Fin 3, k j • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j)) x := by
    intro x
    unfold dot3
    refine HasFDerivAt.fun_sum fun j _ => ?_
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).hasFDerivAt).const_mul (k j)
  have hker : ∀ x : Vec3, HasFDerivAt (fun x : Vec3 => Complex.exp (-(Complex.I * (dot3 k x : ℂ))))
      (Complex.exp (-(Complex.I * (dot3 k x : ℂ))) • -(Complex.I • (Complex.ofRealCLM.comp
        (∑ j : Fin 3, k j • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j))))) x := by
    intro x
    have h1 := (Complex.ofRealCLM.hasFDerivAt.comp x (hdot x))
    exact ((h1.const_mul Complex.I).neg).cexp
  have hkerv : ∀ x : Vec3, fderiv ℝ (fun x : Vec3 => Complex.exp (-(Complex.I * (dot3 k x : ℂ)))) x v =
      -(Complex.I * (k i : ℂ)) * Complex.exp (-(Complex.I * (dot3 k x : ℂ))) := by
    intro x
    rw [(hker x).fderiv]
    simp [hv, Pi.single_apply]
    ring
  have hφd : ∀ x : Vec3, HasFDerivAt (fun x : Vec3 => (φ x : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ φ x)) x :=
    fun x => Complex.ofRealCLM.hasFDerivAt.comp x (φ.differentiableAt.hasFDerivAt)
  have hφv : ∀ x : Vec3, fderiv ℝ (fun x : Vec3 => (φ x : ℂ)) x v = (((∂_{v} φ) x : ℝ) : ℂ) := by
    intro x
    rw [(hφd x).fderiv, SchwartzMap.lineDerivOp_apply_eq_fderiv]
    rfl
  have hφi := fourierIntegrand_integrable (φ.integrable (μ := volume)) k
  have hφi' := fourierIntegrand_integrable ((∂_{v} φ).integrable (μ := volume)) k
  have hparts := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (𝕜 := ℂ) (μ := (volume : Measure Vec3))
    (f := fun x : Vec3 => Complex.exp (-(Complex.I * (dot3 k x : ℂ)))) (g := fun x : Vec3 => (φ x : ℂ)) (v := v)
    (by
      simp_rw [hkerv, mul_assoc]
      exact hφi.const_mul (-(Complex.I * (k i : ℂ))))
    (by simp_rw [hφv]; exact hφi') hφi (fun x _ => (hker x).differentiableAt)
    (fun x _ => (hφd x).differentiableAt)
  simp_rw [hφv, hkerv] at hparts
  unfold fourierTransform3D
  rw [hparts, ← integral_const_mul, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  ring

/-- Schwartz functions are admissible scalar tests. -/
lemma schwartz_scalar_admissible (φ : SchwartzMap Vec3 ℝ) : AdmissibleScalarProbe (fun x => φ x) := by
  have h1 : Integrable (fun x => φ x) := φ.integrable
  have h2 := ft_sq_integrable h1 (φ.memLp 2)
  have hc := ft_continuous h1
  refine ⟨h1, h2, ?_⟩
  have h3 : Integrable (fun k : Vec3 => ∑ i : Fin 3,
      ‖fourierTransform3D (fun x => (∂_{(Pi.single i 1 : Vec3)} φ) x) k‖ ^ 2) :=
    integrable_finsetSum _ fun i _ => ft_sq_integrable (∂_{(Pi.single i 1 : Vec3)} φ).integrable
      ((∂_{(Pi.single i 1 : Vec3)} φ).memLp 2)
  refine (h2.add h3).mono' ((normSq3_continuous_bf.sqrt.mul (hc.norm.pow 2)).aestronglyMeasurable)
    (ae_of_all _ fun k => ?_)
  have h4 : ∑ i : Fin 3, ‖fourierTransform3D (fun x => (∂_{(Pi.single i 1 : Vec3)} φ) x) k‖ ^ 2 =
      normSq3 k * ‖fourierTransform3D (fun x => φ x) k‖ ^ 2 := by
    rw [normSq3_eq_sum_bf, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ft_partial, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, mul_pow,
      Real.norm_eq_abs, sq_abs]
  have h5 : Real.sqrt (normSq3 k) ≤ 1 + normSq3 k := by
    have := Real.sq_sqrt (normSq3_nonneg_bf k)
    nlinarith [sq_nonneg (Real.sqrt (normSq3 k) - 1), Real.sqrt_nonneg (normSq3 k)]
  rw [Pi.add_apply, h4, Real.norm_of_nonneg (by positivity)]
  nlinarith [sq_nonneg ‖fourierTransform3D (fun x => φ x) k‖]

/-! ### Heat evolution -/

lemma heatEvol_of_nonpos {a : ℝ} (ha : a ≤ 0) (f : Vec3 → ℝ) : heatEvol a f = f := by
  unfold heatEvol
  exact ite_eq_left ha

lemma heatEvol_of_pos {a : ℝ} (ha : 0 < a) (f : Vec3 → ℝ) : heatEvol a f = heatConv3D a f := by
  unfold heatEvol
  exact ite_eq_right (not_le.mpr ha)

lemma heatEvol_integrable (a : ℝ) {f : Vec3 → ℝ} (hf : Integrable f) : Integrable (heatEvol a f) := by
  rcases le_or_gt a 0 with ha | ha
  · rwa [heatEvol_of_nonpos ha]
  · rw [heatEvol_of_pos ha]
    exact (BulkVelHeat.fourierTransform3D_heatConv3D ha f hf 0).1

/-- The heat evolution multiplies the transform by `e^{-a |k|²}`. -/
lemma heatEvol_ft (a : ℝ) {f : Vec3 → ℝ} (hf : Integrable f) (k : Vec3) :
    fourierTransform3D (heatEvol a f) k =
      fourierTransform3D f k * ((Real.exp (-(max a 0 * normSq3 k)) : ℝ) : ℂ) := by
  rcases le_or_gt a 0 with ha | ha
  · rw [heatEvol_of_nonpos ha, max_eq_right ha]
    simp
  · rw [heatEvol_of_pos ha, max_eq_left ha.le]
    exact (BulkVelHeat.fourierTransform3D_heatConv3D ha f hf k).2

/-- Heat evolution contracts `L²`. -/
lemma heatEvol_sq (a : ℝ) {f : Vec3 → ℝ} (hf : Integrable f) (hf2 : MemLp f 2) :
    Integrable (fun x : Vec3 => (heatEvol a f x) ^ 2) ∧
      ∫ x : Vec3, (heatEvol a f x) ^ 2 ≤ ∫ x : Vec3, (f x) ^ 2 := by
  rcases le_or_gt a 0 with ha | ha
  · rw [heatEvol_of_nonpos ha]
    exact ⟨hf2.integrable_sq, le_rfl⟩
  · rw [heatEvol_of_pos ha]
    exact EqFluidField.heatConv3D_L2_contraction ha hf hf2

lemma heatEvol_memLp (a : ℝ) {f : Vec3 → ℝ} (hf : Integrable f) (hf2 : MemLp f 2) :
    MemLp (heatEvol a f) 2 :=
  (memLp_two_iff_integrable_sq (heatEvol_integrable a hf).aestronglyMeasurable).mpr
    (heatEvol_sq a hf hf2).1

/-- Strong continuity of the heat evolution in `L²`. -/
lemma heatEvol_L2_tendsto {f : Vec3 → ℝ} (hf : Integrable f) (hf2 : MemLp f 2) (b : ℝ) :
    Tendsto (fun a => ∫ x : Vec3, (heatEvol a f x - heatEvol b f x) ^ 2) (𝓝 b) (𝓝 0) := by
  have hEq : ∀ a : ℝ, ∫ x : Vec3, (heatEvol a f x - heatEvol b f x) ^ 2 =
      (2 * Real.pi) ^ (-(3 : ℝ)) * ∫ k : Vec3, ‖fourierTransform3D f k‖ ^ 2 *
        (Real.exp (-(max a 0 * normSq3 k)) - Real.exp (-(max b 0 * normSq3 k))) ^ 2 := by
    intro a
    have h1 : Integrable (fun x => heatEvol a f x - heatEvol b f x) :=
      (heatEvol_integrable a hf).sub (heatEvol_integrable b hf)
    have h2 : MemLp (fun x => heatEvol a f x - heatEvol b f x) 2 :=
      (heatEvol_memLp a hf hf2).sub (heatEvol_memLp b hf hf2)
    rw [← ft_plancherel h1 h2]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    dsimp only
    rw [ft_sub (heatEvol_integrable a hf) (heatEvol_integrable b hf), heatEvol_ft a hf,
      heatEvol_ft b hf, ← mul_sub, norm_mul, mul_pow, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
  simp_rw [hEq]
  have hLim : Tendsto (fun a => ∫ k : Vec3, ‖fourierTransform3D f k‖ ^ 2 *
      (Real.exp (-(max a 0 * normSq3 k)) - Real.exp (-(max b 0 * normSq3 k))) ^ 2) (𝓝 b)
      (𝓝 (∫ _k : Vec3, (0 : ℝ))) := by
    have hcont : ∀ a : ℝ, Continuous (fun k : Vec3 => Real.exp (-(max a 0 * normSq3 k))) := fun a =>
      Real.continuous_exp.comp (continuous_const.mul normSq3_continuous_bf).neg
    have hle : ∀ (a : ℝ) (k : Vec3), Real.exp (-(max a 0 * normSq3 k)) ≤ 1 := fun a k =>
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (le_max_right _ _) (normSq3_nonneg_bf k)))
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun k => ‖fourierTransform3D f k‖ ^ 2) ?_ ?_ (ft_sq_integrable hf hf2) ?_
    · exact Eventually.of_forall fun a => (((ft_continuous hf).norm.pow 2).mul
        (((hcont a).sub (hcont b)).pow 2)).aestronglyMeasurable
    · refine Eventually.of_forall fun a => ae_of_all _ fun k => ?_
      rw [Real.norm_of_nonneg (by positivity)]
      refine mul_le_of_le_one_right (sq_nonneg _) ?_
      rw [sq_le_one_iff_abs_le_one, abs_le]
      constructor <;> nlinarith [hle a k, hle b k, Real.exp_pos (-(max a 0 * normSq3 k)),
        Real.exp_pos (-(max b 0 * normSq3 k))]
    · refine ae_of_all _ fun k => ?_
      have hc : Continuous (fun a : ℝ => ‖fourierTransform3D f k‖ ^ 2 *
          (Real.exp (-(max a 0 * normSq3 k)) - Real.exp (-(max b 0 * normSq3 k))) ^ 2) := by fun_prop
      have := hc.tendsto b
      simpa using this
  simpa using hLim.const_mul ((2 * Real.pi) ^ (-(3 : ℝ)))

/-- The first moment of a Schwartz function is finite. -/
lemma schwartz_first_moment (φ : SchwartzMap Vec3 ℝ) : Integrable (fun x : Vec3 => norm3 x * |φ x|) := by
  have h1 := φ.integrable_pow_mul (volume : Measure Vec3) 1
  have hn : Continuous (fun x : Vec3 => norm3 x) := normSq3_continuous_bf.sqrt
  refine (h1.const_mul 2).mono' ((hn.mul φ.continuous.abs).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  have h3 : norm3 x ≤ 2 * ‖x‖ := by
    unfold norm3
    rw [Real.sqrt_le_left (by positivity), normSq3_eq_sum_bf]
    have hx : ∀ i : Fin 3, (x i) ^ 2 ≤ ‖x‖ ^ 2 := fun i => by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm x i) 2
    rw [Fin.sum_univ_three]
    nlinarith [hx 0, hx 1, hx 2, sq_nonneg ‖x‖]
  have h4 : 0 ≤ norm3 x := Real.sqrt_nonneg _
  rw [Real.norm_of_nonneg (mul_nonneg h4 (abs_nonneg _)), pow_one, Real.norm_eq_abs]
  nlinarith [abs_nonneg (φ x)]

lemma one_add_rpow_integrableOn {p : ℝ} (hp : 1 < p) :
    IntegrableOn (fun r : ℝ => (1 + r) ^ (-p)) (Ioi 0) := by
  have h1 : IntegrableOn (fun u : ℝ => u ^ (-p)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have hind : Integrable (indicator (Ioi (1 : ℝ)) (fun u : ℝ => u ^ (-p))) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr h1
  have hcomp := hind.comp_add_left (1 : ℝ)
  rw [← integrable_indicator_iff measurableSet_Ioi]
  refine hcomp.congr (Eventually.of_forall fun r => ?_)
  by_cases hr : r ∈ Ioi (0 : ℝ)
  · have h1r : 1 + r ∈ Ioi (1 : ℝ) := by simp only [mem_Ioi] at hr ⊢; linarith
    simp [indicator_of_mem hr, indicator_of_mem h1r]
  · have h1r : 1 + r ∉ Ioi (1 : ℝ) := by simp only [mem_Ioi] at hr ⊢; linarith
    simp [indicator_of_notMem hr, indicator_of_notMem h1r]

end HardSphereFluctuations.Proofs.BulkField.FeatureAux
