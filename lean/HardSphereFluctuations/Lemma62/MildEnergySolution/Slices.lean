-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.EnergySolution
public import HardSphereFluctuations.Lemma62.AdjointQProjection_Rank
import HardSphereFluctuations.Lemma62.H2_Basic
import HardSphereFluctuations.Lemma62.H2_Proj
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic

@[expose] public section

/-!
# The energy of a function with a classical gradient in `x`

For a function that is `C¹` in `x`, energy and dissipation are at most a constant times
`∫ λ ϖ (‖h(·, v)‖² + ‖∇ₓ h(·, v)‖²) dv` with norms in `L²(dx)`.
-/

namespace HardSphereFluctuations.Lemma62.MildEvolution.MildEnergySolutionAux

open scoped BigOperators ENNReal
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62

/-! ### Slices at a fixed velocity -/

/-- The squared norm of `h(·, v)` in `L²(dx)`. -/
noncomputable def sliceSq (h : Vec3 → Vec3 → ℝ) (v : Vec3) : ℝ≥0∞ :=
  ∫⁻ x : Vec3, ENNReal.ofReal (h x v ^ 2)

/-- The squared norm of `h(·, v)` in `H¹(dx)`. -/
noncomputable def sliceH1 (h : Vec3 → Vec3 → ℝ) (v : Vec3) : ℝ≥0∞ :=
  sliceSq h v + ∑ j : Fin 3, sliceSq (gradX h j) v

/-- Continuous in `(x, v)`, and `C¹` in `x` with a continuous gradient. -/
structure IsC1X (h : Vec3 → Vec3 → ℝ) : Prop where
  continuous : Continuous (Function.uncurry h)
  contDiff : ∀ v : Vec3, ContDiff ℝ 1 fun x : Vec3 => h x v
  continuous_grad : ∀ j : Fin 3, Continuous (Function.uncurry (gradX h j))

lemma isC1X_of_growth {b C : ℝ} {h : Vec3 → Vec3 → ℝ} (hh : HasGaussianGrowth b C h) : IsC1X h :=
  ⟨hh.continuous, hh.contDiff, hh.continuous_grad⟩

lemma measurable_sliceSq {h : Vec3 → Vec3 → ℝ} (hm : Measurable (Function.uncurry h)) :
    Measurable (sliceSq h) := by
  have h1 : Measurable fun p : Vec3 × Vec3 => ENNReal.ofReal (h p.1 p.2 ^ 2) :=
    (hm.pow_const 2).ennreal_ofReal
  exact h1.lintegral_prod_left'

lemma measurable_sliceH1 {h : Vec3 → Vec3 → ℝ} (hh : IsC1X h) : Measurable (sliceH1 h) :=
  (measurable_sliceSq hh.continuous.measurable).add
    (Finset.measurable_sum _ fun j _ => measurable_sliceSq (hh.continuous_grad j).measurable)

/-- Tonelli for the weighted norm. -/
lemma weightedSqNorm_eq_slice {W : Vec3 → ℝ} (hW : Measurable W) (h0 : ∀ v, 0 ≤ W v)
    {h : Vec3 → Vec3 → ℝ} (hm : Measurable (Function.uncurry h)) :
    weightedSqNorm W h = ∫⁻ v : Vec3, ENNReal.ofReal (W v) * sliceSq h v := by
  have hm1 : Measurable fun p : Vec3 × Vec3 => ENNReal.ofReal (W p.2 * h p.1 p.2 ^ 2) :=
    ((hW.comp measurable_snd).mul (hm.pow_const 2)).ennreal_ofReal
  unfold weightedSqNorm
  rw [lintegral_prod_symm' _ hm1]
  refine lintegral_congr fun v => ?_
  have hmv : Measurable fun x : Vec3 => ENNReal.ofReal (h x v ^ 2) :=
    ((hm.comp (measurable_id.prodMk measurable_const)).pow_const 2).ennreal_ofReal
  unfold sliceSq
  rw [← lintegral_const_mul _ hmv]
  exact lintegral_congr fun x => ENNReal.ofReal_mul (h0 v)

/-- The weighted norms of `h` and of its gradient add up to an integral of the slices. -/
lemma weighted_sum_eq_slice {W : Vec3 → ℝ} (hW : Measurable W) (h0 : ∀ v, 0 ≤ W v)
    {h : Vec3 → Vec3 → ℝ} (hh : IsC1X h) :
    weightedSqNorm W h + ∑ j : Fin 3, weightedSqNorm W (gradX h j) =
      ∫⁻ v : Vec3, ENNReal.ofReal (W v) * sliceH1 h v := by
  have hWm : Measurable fun v => ENNReal.ofReal (W v) := hW.ennreal_ofReal
  have hs := measurable_sliceSq hh.continuous.measurable
  have hsj := fun j => measurable_sliceSq (hh.continuous_grad j).measurable
  rw [weightedSqNorm_eq_slice hW h0 hh.continuous.measurable,
    Finset.sum_congr rfl fun j _ =>
      weightedSqNorm_eq_slice hW h0 (hh.continuous_grad j).measurable,
    ← lintegral_finsetSum (f := fun (j : Fin 3) v => ENNReal.ofReal (W v) * sliceSq (gradX h j) v) _
      fun j _ => hWm.mul (hsj j),
    ← lintegral_add_left (f := fun v => ENNReal.ofReal (W v) * sliceSq h v) (hWm.mul hs)]
  refine lintegral_congr fun v => ?_
  unfold sliceH1
  rw [mul_add, Finset.mul_sum]

/-! ### The classical gradient is the weak gradient -/

lemma isWeakGradX_gradX {h : Vec3 → Vec3 → ℝ} (hh : IsC1X h) : IsWeakGradX h (gradX h) where
  measurable j := (hh.continuous_grad j).measurable
  locallyIntegrable := hh.continuous.locallyIntegrable
  locallyIntegrable_grad j := (hh.continuous_grad j).locallyIntegrable
  integral_eq φ hφ j := by
    let c : Spaces.SmoothCore := ⟨Function.uncurry φ, hφ.1, hφ.2⟩
    have hgc : Continuous fun p : Vec3 × Vec3 => gradX φ j p.1 p.2 := c.gradX_continuous j
    have hgs : HasCompactSupport fun p : Vec3 × Vec3 => gradX φ j p.1 p.2 :=
      c.gradX_hasCompactSupport j
    have hc1 : Continuous fun p : Vec3 × Vec3 => h p.1 p.2 := hh.continuous
    have hc2 : Continuous fun p : Vec3 × Vec3 => gradX h j p.1 p.2 := hh.continuous_grad j
    have hφc : Continuous fun p : Vec3 × Vec3 => φ p.1 p.2 := hφ.1.continuous
    have hφs : HasCompactSupport fun p : Vec3 × Vec3 => φ p.1 p.2 := hφ.2
    have i1 : Integrable (fun p : Vec3 × Vec3 => h p.1 p.2 * gradX φ j p.1 p.2) phaseVol :=
      (hc1.mul hgc).integrable_of_hasCompactSupport hgs.mul_left
    have i2 : Integrable (fun p : Vec3 × Vec3 => gradX h j p.1 p.2 * φ p.1 p.2) phaseVol :=
      (hc2.mul hφc).integrable_of_hasCompactSupport hφs.mul_left
    rw [integral_prod_symm _ i1, integral_prod_symm _ i2, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    have hsl : ContDiff ℝ 1 fun x : Vec3 => φ x v :=
      hφ.1.comp (contDiff_id.prodMk (contDiff_const (c := v)))
    have hsc : HasCompactSupport fun x : Vec3 => φ x v := by
      refine HasCompactSupport.intro (hφ.2.isCompact.image continuous_fst) fun x hx => ?_
      exact image_eq_zero_of_notMem_tsupport (f := Function.uncurry φ) (x := (x, v))
        fun hu => hx ⟨(x, v), hu, rfl⟩
    exact QProjection.ibp_x (hh.contDiff v) hsl hsc (Pi.single j 1)

lemma weightedH1SqNorm_le_sum {W : Vec3 → ℝ} {h : Vec3 → Vec3 → ℝ} (hh : IsC1X h) :
    weightedH1SqNorm W h ≤ weightedSqNorm W h + ∑ j : Fin 3, weightedSqNorm W (gradX h j) :=
  iInf₂_le _ (isWeakGradX_gradX hh)

/-! ### Moments in `v` of a function with Gaussian growth -/

/-- The differential in `x`, written with the partial derivatives. -/
noncomputable def diffX (h : Vec3 → Vec3 → ℝ) (x v : Vec3) : Vec3 →L[ℝ] ℝ :=
  ∑ j : Fin 3, gradX h j x v • (ContinuousLinearMap.proj j : Vec3 →L[ℝ] ℝ)

lemma hasFDerivAt_slice {h : Vec3 → Vec3 → ℝ} (hh : IsC1X h) (x v : Vec3) :
    HasFDerivAt (fun y : Vec3 => h y v) (diffX h x v) x := by
  have h1 := ((hh.contDiff v).differentiable (by simp) x).hasFDerivAt
  rwa [Operators.clm_eq_sum (fderiv ℝ (fun y : Vec3 => h y v) x)] at h1

lemma continuous_diffX {h : Vec3 → Vec3 → ℝ} (hh : IsC1X h) :
    Continuous fun p : Vec3 × Vec3 => diffX h p.1 p.2 := by
  unfold diffX
  refine continuous_finsetSum _ fun j _ => ?_
  have h1 : Continuous fun p : Vec3 × Vec3 => gradX h j p.1 p.2 := hh.continuous_grad j
  exact h1.smul continuous_const

lemma diffX_apply (h : Vec3 → Vec3 → ℝ) (x v : Vec3) (j : Fin 3) :
    diffX h x v (Pi.single j 1) = gradX h j x v := by
  unfold diffX
  rw [_root_.sum_apply]
  simp [Pi.single_apply]

lemma norm_diffX_le {b C : ℝ} {h : Vec3 → Vec3 → ℝ} (hh : HasGaussianGrowth b C h) (x v : Vec3) :
    ‖diffX h x v‖ ≤ 3 * (C * Real.exp (b * normSq3 v)) := by
  unfold diffX
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ j ∈ (Finset.univ : Finset (Fin 3)),
      ‖gradX h j x v • (ContinuousLinearMap.proj j : Vec3 →L[ℝ] ℝ)‖ ≤
        C * Real.exp (b * normSq3 v) := fun j _ => by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Operators.norm_proj_le j)).trans
      (hh.bound_grad j x v)
  refine (Finset.sum_le_sum h1).trans_eq ?_
  simp

section Moments

variable {b C : ℝ} {h : Vec3 → Vec3 → ℝ} (hh : HasGaussianGrowth b C h) {ψ : Vec3 → ℝ}
  (hψ : Continuous ψ) (hψI : Integrable (fun u : Vec3 => Real.exp (b * normSq3 u) * |ψ u|))

include hh hψ hψI

lemma hasFDerivAt_moment (x : Vec3) :
    HasFDerivAt (fun y : Vec3 => ∫ u : Vec3, h y u * ψ u) (∫ u : Vec3, ψ u • diffX h x u) x := by
  have hC1 := isC1X_of_growth hh
  have hcy : ∀ y : Vec3, Continuous fun u : Vec3 => h y u := fun y =>
    hh.continuous.comp (continuous_const.prodMk continuous_id)
  have hdy : Continuous fun u : Vec3 => diffX h x u :=
    (continuous_diffX hC1).comp (continuous_const.prodMk continuous_id)
  have hbd : ∀ y u : Vec3, ‖h y u * ψ u‖ ≤ C * (Real.exp (b * normSq3 u) * |ψ u|) := fun y u => by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hh.bound y u) (abs_nonneg _)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun y u => h y u * ψ u)
    (F' := fun y u => ψ u • diffX h y u) (s := univ)
    (bound := fun u => 3 * C * (Real.exp (b * normSq3 u) * |ψ u|)) univ_mem
    (Eventually.of_forall fun y => ((hcy y).mul hψ).aestronglyMeasurable)
    ((hψI.const_mul C).mono' ((hcy x).mul hψ).aestronglyMeasurable (ae_of_all _ (hbd x)))
    (hψ.smul hdy).aestronglyMeasurable (ae_of_all _ fun u y _ => ?_) (hψI.const_mul (3 * C))
    (ae_of_all _ fun u y _ => (hasFDerivAt_slice hC1 y u).mul_const (ψ u))
  rw [norm_smul, Real.norm_eq_abs]
  calc |ψ u| * ‖diffX h y u‖ ≤ |ψ u| * (3 * (C * Real.exp (b * normSq3 u))) :=
        mul_le_mul_of_nonneg_left (norm_diffX_le hh y u) (abs_nonneg _)
    _ = _ := by ring

lemma integrable_smul_diffX (x : Vec3) : Integrable fun u : Vec3 => ψ u • diffX h x u := by
  have hdy : Continuous fun u : Vec3 => diffX h x u :=
    (continuous_diffX (isC1X_of_growth hh)).comp (continuous_const.prodMk continuous_id)
  refine (hψI.const_mul (3 * C)).mono' (hψ.smul hdy).aestronglyMeasurable (ae_of_all _ fun u => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  calc |ψ u| * ‖diffX h x u‖ ≤ |ψ u| * (3 * (C * Real.exp (b * normSq3 u))) :=
        mul_le_mul_of_nonneg_left (norm_diffX_le hh x u) (abs_nonneg _)
    _ = _ := by ring

lemma contDiff_moment : ContDiff ℝ 1 fun y : Vec3 => ∫ u : Vec3, h y u * ψ u := by
  refine contDiff_one_iff_hasFDerivAt.mpr
    ⟨fun x => ∫ u : Vec3, ψ u • diffX h x u, ?_, hasFDerivAt_moment hh hψ hψI⟩
  have hd := continuous_diffX (isC1X_of_growth hh)
  refine continuous_of_dominated (bound := fun u => 3 * C * (Real.exp (b * normSq3 u) * |ψ u|))
    (fun x => (integrable_smul_diffX hh hψ hψI x).aestronglyMeasurable)
    (fun x => ae_of_all _ fun u => ?_) (hψI.const_mul (3 * C)) (ae_of_all _ fun u => ?_)
  · rw [norm_smul, Real.norm_eq_abs]
    calc |ψ u| * ‖diffX h x u‖ ≤ |ψ u| * (3 * (C * Real.exp (b * normSq3 u))) :=
          mul_le_mul_of_nonneg_left (norm_diffX_le hh x u) (abs_nonneg _)
      _ = _ := by ring
  · exact (hd.comp (continuous_id.prodMk continuous_const)).const_smul (ψ u)

lemma fderiv_moment (j : Fin 3) (x : Vec3) :
    fderiv ℝ (fun y : Vec3 => ∫ u : Vec3, h y u * ψ u) x (Pi.single j 1) =
      ∫ u : Vec3, gradX h j x u * ψ u := by
  rw [(hasFDerivAt_moment hh hψ hψI x).fderiv,
    ContinuousLinearMap.integral_apply (integrable_smul_diffX hh hψ hψI x)]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  change ψ u • diffX h x u (Pi.single j 1) = _
  rw [diffX_apply, smul_eq_mul, mul_comm]

end Moments

/-! ### The projection of a function with Gaussian growth -/

/-- The weight `eᵢ M` of the `i`-th moment. -/
noncomputable def momW (i : Fin 5) (u : Vec3) : ℝ := invBasis i u * unitMaxwellian u

lemma continuous_momW (i : Fin 5) : Continuous (momW i) :=
  (H2.continuous_invBasis i).mul H2.continuous_M

lemma integrable_exp_momW {b : ℝ} (hb : b < 1 / 8) (i : Fin 5) :
    Integrable fun u : Vec3 => Real.exp (b * normSq3 u) * |momW i u| := by
  have hc : Continuous fun u : Vec3 => Real.exp (b * normSq3 u) * |momW i u| :=
    (Real.continuous_exp.comp (continuous_const.mul H2.continuous_normSq3)).mul
      (continuous_momW i).abs
  refine ((H2.integrable_poly_exp 1 (show 0 < 1 / 4 - b by linarith)).const_mul 3).mono'
    hc.aestronglyMeasurable (ae_of_all _ fun u => ?_)
  have h0 := H2.normSq3_nn u
  have h2 : |invBasis i u| ≤ 3 * (1 + normSq3 u) := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    nlinarith [H2.invBasis_sq_le i u]
  have h3 : unitMaxwellian u ≤ Real.exp (-(1 / 4 * normSq3 u)) :=
    (H2.M_le_hM u).trans (H2.hM_le_exp u)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)), momW, abs_mul,
    abs_of_pos (H2.M_pos u)]
  calc Real.exp (b * normSq3 u) * (|invBasis i u| * unitMaxwellian u)
      ≤ Real.exp (b * normSq3 u) *
          (3 * (1 + normSq3 u) * Real.exp (-(1 / 4 * normSq3 u))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h2 h3 (H2.M_pos u).le (by positivity))
          (Real.exp_pos _).le
    _ = 3 * ((1 + normSq3 u) ^ 1 *
          (Real.exp (b * normSq3 u) * Real.exp (-(1 / 4 * normSq3 u)))) := by ring
    _ = _ := by rw [← Real.exp_add]; congr 3; ring

lemma projOrthXV_eq (h : Vec3 → Vec3 → ℝ) (x v : Vec3) :
    projOrthXV h x v = h x v - ∑ i : Fin 5, (∫ u, h x u * momW i u) * invBasis i v := by
  change h x v - projInvariants (h x) v = _
  rw [H2.projInvariants_eq]
  rfl

/-- A `C¹` function minus a finite sum of products. -/
lemma isC1X_sub_sum {h : Vec3 → Vec3 → ℝ} (hh : IsC1X h) {m : Fin 5 → Vec3 → ℝ}
    (hm : ∀ i, ContDiff ℝ 1 (m i)) :
    IsC1X (fun x v => h x v - ∑ i : Fin 5, m i x * invBasis i v) ∧
      ∀ j x v, gradX (fun x v => h x v - ∑ i : Fin 5, m i x * invBasis i v) j x v =
        gradX h j x v - ∑ i : Fin 5, fderiv ℝ (m i) x (Pi.single j 1) * invBasis i v := by
  have hg : ∀ j x v, gradX (fun x v => h x v - ∑ i : Fin 5, m i x * invBasis i v) j x v =
      gradX h j x v - ∑ i : Fin 5, fderiv ℝ (m i) x (Pi.single j 1) * invBasis i v := by
    intro j x v
    have h1 : HasFDerivAt (fun y : Vec3 => h y v - ∑ i : Fin 5, m i y * invBasis i v)
        (diffX h x v - ∑ i : Fin 5, invBasis i v • fderiv ℝ (m i) x) x := by
      refine (hasFDerivAt_slice hh x v).sub (HasFDerivAt.fun_sum fun i _ => ?_)
      exact (((hm i).differentiable (by simp) x).hasFDerivAt).mul_const (invBasis i v)
    rw [Operators.gradX_eq_of_hasFDerivAt
      (h := fun x v => h x v - ∑ i : Fin 5, m i x * invBasis i v) h1 j]
    rw [_root_.sub_apply, diffX_apply, _root_.sum_apply]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [_root_.smul_apply, smul_eq_mul, mul_comm]
  refine ⟨⟨?_, fun v => ?_, fun j => ?_⟩, hg⟩
  · have h1 : Continuous fun p : Vec3 × Vec3 => h p.1 p.2 := hh.continuous
    exact h1.sub (continuous_finsetSum _ fun i _ =>
      ((hm i).continuous.comp continuous_fst).mul ((H2.continuous_invBasis i).comp continuous_snd))
  · exact (hh.contDiff v).sub (ContDiff.sum fun i _ => (hm i).mul contDiff_const)
  · have h1 : Continuous fun p : Vec3 × Vec3 => gradX h j p.1 p.2 := hh.continuous_grad j
    have h2 : Continuous fun p : Vec3 × Vec3 => gradX h j p.1 p.2 -
        ∑ i : Fin 5, fderiv ℝ (m i) p.1 (Pi.single j 1) * invBasis i p.2 :=
      h1.sub (continuous_finsetSum _ fun i _ =>
        ((((hm i).continuous_fderiv (by simp)).clm_apply continuous_const).comp
          continuous_fst).mul ((H2.continuous_invBasis i).comp continuous_snd))
    exact h2.congr fun p => (hg j p.1 p.2).symm

/-- `Q h` is `C¹` in `x`, and `Q` commutes with the gradient in `x`. -/
lemma isC1X_projOrthXV {b C : ℝ} (hb : b < 1 / 8) {h : Vec3 → Vec3 → ℝ}
    (hh : HasGaussianGrowth b C h) :
    IsC1X (projOrthXV h) ∧ ∀ j, gradX (projOrthXV h) j = projOrthXV (gradX h j) := by
  have he : projOrthXV h =
      fun x v => h x v - ∑ i : Fin 5, (∫ u, h x u * momW i u) * invBasis i v :=
    funext fun x => funext fun v => projOrthXV_eq h x v
  obtain ⟨h1, h2⟩ := isC1X_sub_sum (isC1X_of_growth hh) (m := fun i x => ∫ u, h x u * momW i u)
    fun i => contDiff_moment hh (continuous_momW i) (integrable_exp_momW hb i)
  rw [he]
  refine ⟨h1, fun j => funext fun x => funext fun v => ?_⟩
  rw [h2, projOrthXV_eq]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [fderiv_moment hh (continuous_momW i) (integrable_exp_momW hb i)]

/-! ### Weighted bounds in the strongest weight `λ ϖ` -/

/-- The weight `λ ϖ` of `V_ϖ`, which dominates the other three. -/
noncomputable def topW (v : Vec3) : ℝ := collisionFreq v * halfMaxwellian v

lemma topW_pos (v : Vec3) : 0 < topW v := mul_pos (H2.freq_pos v) (H2.hM_pos v)

lemma measurable_topW : Measurable topW := H2.measurable_freq.mul H2.continuous_hM.measurable

/-- `λ ϖ e^{2 b |v|²}` is integrable for `b < 1/8`. -/
lemma integrable_topW_exp {b : ℝ} (hb : b < 1 / 8) :
    Integrable fun v : Vec3 => topW v * Real.exp (b * normSq3 v) ^ 2 := by
  obtain ⟨c₁, c₂, _, hc₂, hf⟩ := H2.freq_bounds
  have hm : Measurable fun v : Vec3 => topW v * Real.exp (b * normSq3 v) ^ 2 :=
    measurable_topW.mul (((Real.continuous_exp.comp
      (continuous_const.mul H2.continuous_normSq3)).pow 2).measurable)
  refine ((H2.integrable_poly_exp 1 (show 0 < 1 / 4 - 2 * b by linarith)).const_mul c₂).mono'
    hm.aestronglyMeasurable (ae_of_all _ fun v => ?_)
  have h0 := H2.normSq3_nn v
  rw [Real.norm_of_nonneg (mul_nonneg (topW_pos v).le (sq_nonneg _))]
  calc topW v * Real.exp (b * normSq3 v) ^ 2
      ≤ (c₂ * (1 + normSq3 v) * Real.exp (-(1 / 4 * normSq3 v))) *
          Real.exp (b * normSq3 v) ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul (hf v).2 (H2.hM_le_exp v) (H2.hM_pos v).le
          (by positivity)) (sq_nonneg _)
    _ = c₂ * ((1 + normSq3 v) ^ 1 *
          (Real.exp (-(1 / 4 * normSq3 v)) * Real.exp (b * normSq3 v) ^ 2)) := by ring
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 3; push_cast; ring

/-- The four weights of the energy and of the dissipation are at most `c λ ϖ`. -/
lemma weights_le_topW : ∃ c : ℝ, 0 ≤ c ∧ ∀ v : Vec3, unitMaxwellian v ≤ c * topW v ∧
    halfMaxwellian v ≤ c * topW v ∧ collisionFreq v * unitMaxwellian v ≤ c * topW v ∧
    topW v ≤ c * topW v := by
  obtain ⟨c₁, c₂, hc₁, _, hf⟩ := H2.freq_bounds
  refine ⟨1 + c₁⁻¹, by positivity, fun v => ?_⟩
  have hi : 0 ≤ c₁⁻¹ := (inv_pos.mpr hc₁).le
  have ht := (topW_pos v).le
  have h1 : halfMaxwellian v ≤ c₁⁻¹ * topW v := by
    rw [inv_mul_eq_div, le_div_iff₀ hc₁, mul_comm]
    exact mul_le_mul_of_nonneg_right (hf v).1 (H2.hM_pos v).le
  have h2 : collisionFreq v * unitMaxwellian v ≤ topW v :=
    mul_le_mul_of_nonneg_left (H2.M_le_hM v) (H2.freq_pos v).le
  have h3 := H2.M_le_hM v
  have h4 := mul_nonneg hi ht
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [add_mul, one_mul] <;> linarith

lemma weightedSqNorm_le_mul {W W' : Vec3 → ℝ} {c : ℝ} (hc : 0 ≤ c) (hW : ∀ v, W v ≤ c * W' v)
    (h : Vec3 → Vec3 → ℝ) :
    weightedSqNorm W h ≤ ENNReal.ofReal c * weightedSqNorm W' h := by
  unfold weightedSqNorm
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun p => ?_
  rw [← ENNReal.ofReal_mul hc, ← mul_assoc]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hW p.2) (sq_nonneg _))

/-- `P` is bounded in `L²(λ ϖ dx dv)`. -/
lemma weightedSqNorm_projInvariants_le : ∃ K : ℝ, 0 < K ∧ ∀ g : Vec3 → Vec3 → ℝ,
    Measurable (Function.uncurry g) →
      weightedSqNorm topW (projInvariantsXV g) ≤ ENNReal.ofReal K * weightedSqNorm topW g := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hf⟩ := H2.freq_bounds
  have hI1 : Integrable (fun v => (1 + normSq3 v) ^ 2 * topW v) volume := by
    have hm : Measurable fun v : Vec3 => (1 + normSq3 v) ^ 2 * topW v :=
      ((measurable_const.add H2.continuous_normSq3.measurable).pow_const 2).mul measurable_topW
    refine ((H2.integrable_poly_hM 3).const_mul c₂).mono' hm.aestronglyMeasurable
      (ae_of_all _ fun v => ?_)
    have h0 := H2.normSq3_nn v
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (topW_pos v).le)]
    calc (1 + normSq3 v) ^ 2 * topW v
        ≤ (1 + normSq3 v) ^ 2 * (c₂ * (1 + normSq3 v) * halfMaxwellian v) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hf v).2 (H2.hM_pos v).le)
            (by positivity)
      _ = _ := by ring
  have hI2 : Integrable (fun v => (1 + normSq3 v) ^ 2 * (unitMaxwellian v ^ 2 / topW v)) volume := by
    have hm : Measurable fun v : Vec3 => (1 + normSq3 v) ^ 2 * (unitMaxwellian v ^ 2 / topW v) :=
      ((measurable_const.add H2.continuous_normSq3.measurable).pow_const 2).mul
        ((H2.continuous_M.measurable.pow_const 2).div measurable_topW)
    refine ((H2.hM_cube_integrable 2).const_mul c₁⁻¹).mono' hm.aestronglyMeasurable
      (ae_of_all _ fun v => ?_)
    have h0 := H2.normSq3_nn v
    have h1 : unitMaxwellian v ^ 2 / topW v ≤ c₁⁻¹ * halfMaxwellian v ^ 3 := by
      rw [← H2.M_sq_div_hM, topW, mul_comm (collisionFreq v), ← div_div, inv_mul_eq_div]
      exact div_le_div_of_nonneg_left (div_nonneg (sq_nonneg _) (H2.hM_pos v).le) hc₁ (hf v).1
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity)
      (div_nonneg (sq_nonneg _) (topW_pos v).le))]
    calc (1 + normSq3 v) ^ 2 * (unitMaxwellian v ^ 2 / topW v)
        ≤ (1 + normSq3 v) ^ 2 * (c₁⁻¹ * halfMaxwellian v ^ 3) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  obtain ⟨C, hC, hP⟩ := H2.proj_weighted_bound measurable_topW measurable_topW
    (fun v => (topW_pos v).le) topW_pos hI1 hI2
  refine ⟨C + 1, by positivity, fun g hg => ?_⟩
  rcases eq_or_ne (weightedSqNorm topW g) ⊤ with htop | htop
  · rw [htop, ENNReal.mul_top (by simpa using by positivity)]
    exact le_top
  have hgm : Measurable fun p : Vec3 × Vec3 => topW p.2 * g p.1 p.2 ^ 2 :=
    (measurable_topW.comp measurable_snd).mul (hg.pow_const 2)
  have hnn : ∀ (k : Vec3 → Vec3 → ℝ) (p : Vec3 × Vec3), 0 ≤ topW p.2 * k p.1 p.2 ^ 2 :=
    fun k p => mul_nonneg (topW_pos _).le (sq_nonneg _)
  have hgI : Integrable (fun p : Vec3 × Vec3 => topW p.2 * g p.1 p.2 ^ 2)
      ((volume : Measure Vec3).prod (volume : Measure Vec3)) := by
    refine ⟨hgm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (hnn g))]
    exact lt_top_iff_ne_top.mpr htop
  obtain ⟨hI, hle⟩ := H2.proj_phase_bound measurable_topW (fun v => (topW_pos v).le) hP hg hgI
  have e1 : weightedSqNorm topW (projInvariantsXV g) = ENNReal.ofReal
      (∫ p : Vec3 × Vec3, topW p.2 * projInvariants (g p.1) p.2 ^ 2 ∂phaseVol) :=
    (ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ (hnn (projInvariantsXV g)))).symm
  have e2 : weightedSqNorm topW g = ENNReal.ofReal
      (∫ p : Vec3 × Vec3, topW p.2 * g p.1 p.2 ^ 2 ∂phaseVol) :=
    (ofReal_integral_eq_lintegral_ofReal hgI (ae_of_all _ (hnn g))).symm
  rw [e1, e2, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (hle.trans ?_)
  exact mul_le_mul_of_nonneg_right (by linarith) (integral_nonneg (hnn g))

/-- `Q` is bounded in `L²(λ ϖ dx dv)`. -/
lemma weightedSqNorm_projOrth_le : ∃ K : ℝ, 0 < K ∧ ∀ g : Vec3 → Vec3 → ℝ,
    Measurable (Function.uncurry g) →
      weightedSqNorm topW (projOrthXV g) ≤ ENNReal.ofReal K * weightedSqNorm topW g := by
  obtain ⟨K, hK, hP⟩ := weightedSqNorm_projInvariants_le
  refine ⟨2 + 2 * K, by positivity, fun g hg => ?_⟩
  have hgm : Measurable fun p : Vec3 × Vec3 => ENNReal.ofReal (topW p.2 * g p.1 p.2 ^ 2) :=
    ((measurable_topW.comp measurable_snd).mul (hg.pow_const 2)).ennreal_ofReal
  have hle : weightedSqNorm topW (projOrthXV g) ≤
      ENNReal.ofReal 2 * weightedSqNorm topW g +
        ENNReal.ofReal 2 * weightedSqNorm topW (projInvariantsXV g) := by
    unfold weightedSqNorm
    rw [← lintegral_const_mul _ hgm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_add_left (hgm.const_mul _)]
    refine lintegral_mono fun p => ?_
    have ht := (topW_pos p.2).le
    rw [← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul zero_le_two,
      ← ENNReal.ofReal_add (mul_nonneg zero_le_two (mul_nonneg ht (sq_nonneg _)))
        (mul_nonneg zero_le_two (mul_nonneg ht (sq_nonneg _)))]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : projOrthXV g p.1 p.2 = g p.1 p.2 - projInvariantsXV g p.1 p.2 := rfl
    have h2 : projOrthXV g p.1 p.2 ^ 2 ≤
        2 * g p.1 p.2 ^ 2 + 2 * projInvariantsXV g p.1 p.2 ^ 2 := by
      rw [h1]; nlinarith [sq_nonneg (g p.1 p.2 + projInvariantsXV g p.1 p.2)]
    have h3 := mul_le_mul_of_nonneg_left h2 ht
    linarith
  refine hle.trans ?_
  rw [ENNReal.ofReal_add zero_le_two (by positivity), add_mul, ENNReal.ofReal_mul zero_le_two,
    mul_assoc]
  gcongr
  exact hP g hg

/-! ### Energy and dissipation in terms of the slices -/

/-- `∫ λ ϖ ‖h(·, v)‖²_{H¹(dx)} dv`. -/
noncomputable def topNorm (h : Vec3 → Vec3 → ℝ) : ℝ≥0∞ :=
  ∫⁻ v : Vec3, ENNReal.ofReal (topW v) * sliceH1 h v

/-- Energy and dissipation are at most a constant times `topNorm`. -/
theorem energy_le_topNorm (δ : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (b C : ℝ) (h : Vec3 → Vec3 → ℝ), b < 1 / 8 →
    HasGaussianGrowth b C h →
      adjointEnergy δ h ≤ ENNReal.ofReal K * topNorm h ∧
        adjointDissipation δ h ≤ ENNReal.ofReal K * topNorm h := by
  obtain ⟨c, hc, hw⟩ := weights_le_topW
  obtain ⟨K, hK, hQ⟩ := weightedSqNorm_projOrth_le
  refine ⟨c + c * K + max δ 0 * (c * K), by positivity, fun b C h hb hh => ?_⟩
  have hC1 := isC1X_of_growth hh
  obtain ⟨hQ1, hQg⟩ := isC1X_projOrthXV hb hh
  have hm := hC1.continuous.measurable
  have hmj := fun j => (hC1.continuous_grad j).measurable
  have hN : topNorm h = weightedSqNorm topW h + ∑ j : Fin 3, weightedSqNorm topW (gradX h j) :=
    (weighted_sum_eq_slice measurable_topW (fun v => (topW_pos v).le) hC1).symm
  have hδ : ENNReal.ofReal δ = ENNReal.ofReal (max δ 0) := by
    rcases le_total δ 0 with h0 | h0
    · rw [max_eq_right h0, ENNReal.ofReal_of_nonpos h0, ENNReal.ofReal_zero]
    · rw [max_eq_left h0]
  have e1 : ENNReal.ofReal (c + c * K + max δ 0 * (c * K)) = ENNReal.ofReal c +
      ENNReal.ofReal c * ENNReal.ofReal K +
        ENNReal.ofReal (max δ 0) * (ENNReal.ofReal c * ENNReal.ofReal K) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add hc (by positivity),
      ENNReal.ofReal_mul (le_max_right _ _), ENNReal.ofReal_mul hc]
  -- a weighted norm of `Q h`
  have q0 : ∀ W : Vec3 → ℝ, (∀ v, W v ≤ c * topW v) → ∀ g : Vec3 → Vec3 → ℝ,
      Measurable (Function.uncurry g) → weightedSqNorm W (projOrthXV g) ≤
        ENNReal.ofReal c * ENNReal.ofReal K * weightedSqNorm topW g := fun W hW g hg => by
    rw [mul_assoc]
    exact (weightedSqNorm_le_mul hc hW _).trans (mul_le_mul_right (hQ g hg) _)
  have hle0 : weightedSqNorm topW h ≤ topNorm h := by rw [hN]; exact le_self_add
  have p1 : weightedH1SqNorm unitMaxwellian h ≤ ENNReal.ofReal c * topNorm h := by
    refine (weightedH1SqNorm_le_sum hC1).trans ?_
    rw [hN, mul_add, Finset.mul_sum]
    exact add_le_add (weightedSqNorm_le_mul hc (fun v => (hw v).1) h)
      (Finset.sum_le_sum fun j _ => weightedSqNorm_le_mul hc (fun v => (hw v).1) _)
  have p2 : weightedH1SqNorm (fun v => collisionFreq v * unitMaxwellian v) (projOrthXV h) ≤
      ENNReal.ofReal c * ENNReal.ofReal K * topNorm h := by
    refine (weightedH1SqNorm_le_sum hQ1).trans ?_
    rw [hN, mul_add, Finset.mul_sum]
    refine add_le_add (q0 _ (fun v => (hw v).2.2.1) h hm) (Finset.sum_le_sum fun j _ => ?_)
    rw [hQg]
    exact q0 _ (fun v => (hw v).2.2.1) _ (hmj j)
  have p3 : ∀ W : Vec3 → ℝ, (∀ v, W v ≤ c * topW v) →
      ENNReal.ofReal δ * weightedSqNorm W (projOrthXV h) ≤
        ENNReal.ofReal (max δ 0) * (ENNReal.ofReal c * ENNReal.ofReal K) * topNorm h :=
    fun W hW => by
      rw [hδ, mul_assoc]
      exact mul_le_mul_right ((q0 W hW h hm).trans (mul_le_mul_right hle0 _)) _
  constructor
  · unfold adjointEnergy
    rw [e1, add_mul, add_mul]
    exact add_le_add (p1.trans le_self_add) (p3 _ fun v => (hw v).2.1)
  · unfold adjointDissipation
    rw [e1, add_mul, add_mul]
    exact add_le_add (p2.trans le_add_self) (p3 _ fun v => (hw v).2.2.2)

/-! ### Slices of a function with Gaussian growth -/

lemma sliceH1_le_of_growth {b C : ℝ} {h : Vec3 → Vec3 → ℝ} (hh : HasGaussianGrowth b C h)
    (v : Vec3) : sliceH1 h v ≤ ENNReal.ofReal ((C * Real.exp (b * normSq3 v)) ^ 2) := by
  have e0 : sliceSq h v = ENNReal.ofReal (∫ x : Vec3, h x v ^ 2) :=
    (ofReal_integral_eq_lintegral_ofReal (hh.integrable_sq v) (ae_of_all _ fun _ => sq_nonneg _)).symm
  have ej : ∀ j, sliceSq (gradX h j) v = ENNReal.ofReal (∫ x : Vec3, gradX h j x v ^ 2) := fun j =>
    (ofReal_integral_eq_lintegral_ofReal (hh.integrable_sq_grad j v)
      (ae_of_all _ fun _ => sq_nonneg _)).symm
  have hnn : ∀ g : Vec3 → ℝ, 0 ≤ ∫ x : Vec3, g x ^ 2 := fun g => integral_nonneg fun _ => sq_nonneg _
  unfold sliceH1
  rw [e0, Finset.sum_congr rfl fun j _ => ej j,
    ← ENNReal.ofReal_sum_of_nonneg fun j _ => hnn fun x => gradX h j x v,
    ← ENNReal.ofReal_add (hnn fun x => h x v) (Finset.sum_nonneg fun j _ => hnn fun x => gradX h j x v)]
  exact ENNReal.ofReal_le_ofReal (hh.bound_sq v)

/-- The integrable majorant of the slices. -/
lemma lintegral_topW_exp {b : ℝ} (hb : b < 1 / 8) (C : ℝ) :
    ∫⁻ v : Vec3, ENNReal.ofReal (topW v) * ENNReal.ofReal ((C * Real.exp (b * normSq3 v)) ^ 2) =
      ENNReal.ofReal (C ^ 2 * ∫ v : Vec3, topW v * Real.exp (b * normSq3 v) ^ 2) := by
  rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal
    ((integrable_topW_exp hb).const_mul _) (ae_of_all _ fun v => mul_nonneg (sq_nonneg _)
      (mul_nonneg (topW_pos v).le (sq_nonneg _)))]
  refine lintegral_congr fun v => ?_
  rw [← ENNReal.ofReal_mul (topW_pos v).le]
  congr 1
  ring

lemma topNorm_le_of_growth {b C : ℝ} (hb : b < 1 / 8) {h : Vec3 → Vec3 → ℝ}
    (hh : HasGaussianGrowth b C h) :
    topNorm h ≤ ENNReal.ofReal (C ^ 2 * ∫ v : Vec3, topW v * Real.exp (b * normSq3 v) ^ 2) := by
  rw [← lintegral_topW_exp hb]
  exact lintegral_mono fun v => mul_le_mul_right (sliceH1_le_of_growth hh v) _

end HardSphereFluctuations.Lemma62.MildEvolution.MildEnergySolutionAux
