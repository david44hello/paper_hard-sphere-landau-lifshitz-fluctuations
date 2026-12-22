-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Cutoff.PairFields
import HardSphereFluctuations.Lemma62.H2_Basic
import HardSphereFluctuations.Proofs.Background.FluidFields
import HardSphereFluctuations.Proofs.Cutoff.Fields
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The residual of the cutoff background

`ρ_R F` solves (4.1) up to `S = κ⁻² (ρ_R² - ρ_R) 𝒞(F, F) - κ⁻¹ (v · ∇ρ_R) F`. The first term lives in the annulus
`R ≤ |x| ≤ 2R`, where `F` is close to `M` and `𝒞(M, M) = 0`. The second one has the factor `1/R`. Both have a
Gaussian bound with the exponent `1/5 < 1/4`, and the space derivatives stay bounded.
-/

namespace HardSphereFluctuations.Proofs.Cutoff

open scoped BigOperators ContDiff
open MeasureTheory Set

/-- The space derivatives of `χ F`. -/
noncomputable def cutGrad (χ : Vec3 → ℝ) (F : Field) (i : Fin 3) : Field := fun t x v =>
  gradScalar3D χ x i * F t x v + χ x * gradScalar3D (fun y => F t y v) x i

/-! ### The derivatives of the cutoff -/

/-- The derivative of a rescaled function. -/
lemma gradScalar3D_cutoffAt {b : Vec3 → ℝ} (hb : Differentiable ℝ b) (R : ℝ) (x : Vec3) (i : Fin 3) :
    gradScalar3D (cutoffAt b R) x i = R⁻¹ * cutoffAt (fun y => gradScalar3D b y i) R x := by
  have h1 : HasFDerivAt (fun y : Vec3 => R⁻¹ • y) (R⁻¹ • ContinuousLinearMap.id ℝ Vec3) x :=
    (hasFDerivAt_id x).const_smul R⁻¹
  have h2 : HasFDerivAt (cutoffAt b R) ((fderiv ℝ b (R⁻¹ • x)).comp (R⁻¹ • ContinuousLinearMap.id ℝ Vec3)) x :=
    HasFDerivAt.comp x (f := fun y : Vec3 => R⁻¹ • y) (hb (R⁻¹ • x)).hasFDerivAt h1
  rw [gradScalar3D, h2.fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply, map_smul, smul_eq_mul,
    cutoffAt, gradScalar3D]

lemma contDiff_cutoffAt {n : WithTop ℕ∞} {b : Vec3 → ℝ} (hb : ContDiff ℝ n b) (R : ℝ) :
    ContDiff ℝ n (cutoffAt b R) :=
  hb.comp (contDiff_id.const_smul R⁻¹)

lemma contDiff_gradScalar3D {b : Vec3 → ℝ} (hb : ContDiff ℝ ∞ b) (i : Fin 3) :
    ContDiff ℝ ∞ (fun x => gradScalar3D b x i) :=
  (hb.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma hasCompactSupport_profile {ρ : Vec3 → ℝ} (hρ : IsCutoffProfile ρ) : HasCompactSupport ρ := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Vec3) 2) fun x hx => hρ.eq_zero x ?_
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  refine hx.le.trans ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_)
  refine Real.abs_le_sqrt ?_
  have h := Finset.single_le_sum (f := fun j : Fin 3 => x j * x j) (fun j _ => mul_self_nonneg (x j))
    (Finset.mem_univ i)
  rw [sq]
  exact h

/-- The first derivatives of `ρ_R` are at most `K / R`, the second ones at most `K`, for `R ≥ 1`. -/
lemma cutoff_derivatives {ρ : Vec3 → ℝ} (hρ : IsCutoffProfile ρ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ R : ℝ, 1 ≤ R →
    ContDiff ℝ 1 (cutoffAt ρ R) ∧ (∀ i, ContDiff ℝ 1 (fun x => gradScalar3D (cutoffAt ρ R) x i)) ∧
    ∀ x i, |gradScalar3D (cutoffAt ρ R) x i| ≤ K * R⁻¹ ∧
      ∀ j, |gradScalar3D (fun y => gradScalar3D (cutoffAt ρ R) y i) x j| ≤ K := by
  have hsm := hρ.smooth
  have hsm1 := fun i => contDiff_gradScalar3D hsm i
  have hc := hasCompactSupport_profile hρ
  have hc1 : ∀ i, HasCompactSupport (fun x => gradScalar3D ρ x i) := fun i => hc.fderiv_apply ℝ _
  have hc2 : ∀ i j, HasCompactSupport (fun x => gradScalar3D (fun y => gradScalar3D ρ y i) x j) := fun i j =>
    (hc1 i).fderiv_apply ℝ _
  choose K₁ hK₁ using fun i => (hsm1 i).continuous.bounded_above_of_compact_support (hc1 i)
  choose K₂ hK₂ using fun i j => (contDiff_gradScalar3D (hsm1 i) j).continuous.bounded_above_of_compact_support
    (hc2 i j)
  have hS1 : 0 ≤ ∑ i, |K₁ i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hS2 : 0 ≤ ∑ i, ∑ j, |K₂ i j| := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hb1 : ∀ i x, |gradScalar3D ρ x i| ≤ ∑ i, |K₁ i| + ∑ i, ∑ j, |K₂ i j| := fun i x => by
    have h1 := Finset.single_le_sum (f := fun i => |K₁ i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have h2 := (hK₁ i x).trans (le_abs_self _)
    rw [Real.norm_eq_abs] at h2
    linarith
  have hb2 : ∀ i j x, |gradScalar3D (fun y => gradScalar3D ρ y i) x j| ≤ ∑ i, |K₁ i| + ∑ i, ∑ j, |K₂ i j| :=
    fun i j x => by
      have h1 := Finset.single_le_sum (f := fun j => |K₂ i j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
      have h3 := Finset.single_le_sum (f := fun i => ∑ j, |K₂ i j|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
      have h2 := (hK₂ i j x).trans (le_abs_self _)
      rw [Real.norm_eq_abs] at h2
      linarith
  refine ⟨∑ i, |K₁ i| + ∑ i, ∑ j, |K₂ i j|, add_nonneg hS1 hS2, fun R hR => ?_⟩
  have hR0 : 0 < R⁻¹ := inv_pos.mpr (one_pos.trans_le hR)
  have hR1 : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
  have hd := hsm.differentiable (by simp)
  have hgrad : ∀ i, (fun x => gradScalar3D (cutoffAt ρ R) x i) =
      fun x => R⁻¹ * cutoffAt (fun y => gradScalar3D ρ y i) R x := fun i =>
    funext fun x => gradScalar3D_cutoffAt hd R x i
  refine ⟨(contDiff_cutoffAt hsm R).of_le (by simp), fun i => ?_, fun x i => ⟨?_, fun j => ?_⟩⟩
  · rw [hgrad]
    exact contDiff_const.mul ((contDiff_cutoffAt (hsm1 i) R).of_le (by simp))
  · rw [gradScalar3D_cutoffAt hd, abs_mul, abs_of_pos hR0, mul_comm]
    exact mul_le_mul_of_nonneg_right (hb1 i _) hR0.le
  · have hd1 : Differentiable ℝ (fun y => gradScalar3D ρ y i) := (hsm1 i).differentiable (by simp)
    have h1 : gradScalar3D (fun x => R⁻¹ * cutoffAt (fun y => gradScalar3D ρ y i) R x) x j =
        R⁻¹ * (R⁻¹ * cutoffAt (fun y => gradScalar3D (fun z => gradScalar3D ρ z i) y j) R x) := by
      rw [← gradScalar3D_cutoffAt hd1]
      have h2 : DifferentiableAt ℝ (cutoffAt (fun y => gradScalar3D ρ y i) R) x :=
        (contDiff_cutoffAt (hsm1 i) R).differentiable (by simp) x
      rw [gradScalar3D, (h2.hasFDerivAt.const_mul R⁻¹).fderiv]
      simp only [smul_apply, smul_eq_mul, gradScalar3D]
    rw [hgrad, h1, abs_mul, abs_mul, abs_of_pos hR0]
    have h3 := hb2 i j (R⁻¹ • x)
    have h4 : R⁻¹ * |cutoffAt (fun y => gradScalar3D (fun z => gradScalar3D ρ z i) y j) R x| ≤ 1 * _ :=
      mul_le_mul hR1 h3 (abs_nonneg _) zero_le_one
    exact (mul_le_mul hR1 h4 (mul_nonneg hR0.le (abs_nonneg _)) zero_le_one).trans (by linarith)

/-! ### The background as a field -/

section Fields

variable {κ T A : ℝ} {F : Field}

lemma background_spaceC1 (hF : IsDecayingBackground κ T A F) :
    IsSpaceC1 T F (fun i t x v => gradScalar3D (fun y => F t y v) x i) := by
  obtain ⟨Ft, Fx, -, hFx, heq⟩ := hF.solution.equation
  have hg : ∀ t ∈ Icc 0 T, ∀ x v : Vec3, ∀ i, gradScalar3D (fun y => F t y v) x i = Fx t x v i :=
    fun t ht x v i => Background.FluidFieldsAux.gradScalar3D_eq (c := Fx t x v) (heq t ht x v).2.1 i
  refine ⟨hF.solution.continuousOn, fun i => ?_, fun t ht x v => ?_⟩
  · exact ((continuous_apply i).comp_continuousOn hFx).congr fun q hq => hg q.1 hq.1 q.2.1 q.2.2 i
  · simp only [hg t ht]
    exact (heq t ht x v).2.1

lemma sqrtM_mul_le (B : ℝ) {α : ℝ} (hα : α ≤ 1 / 4) (v : Vec3) :
    B * Real.sqrt (unitMaxwellian v) ≤ |B| * gauss α v :=
  mul_le_mul (le_abs_self B) ((Lemma62.H2.hM_le_exp v).trans (gauss_anti hα v)) (Real.sqrt_nonneg _) (abs_nonneg _)

lemma cutoff_abs_le {ρ : Vec3 → ℝ} (hρ : IsCutoffProfile ρ) (R : ℝ) (x : Vec3) : |cutoffAt ρ R x| ≤ 1 :=
  abs_le.mpr ⟨by linarith [hρ.nonneg (R⁻¹ • x), show cutoffAt ρ R x = ρ (R⁻¹ • x) from rfl], hρ.le_one _⟩

end Fields

/-- `ρ_R F` and its space derivatives are continuous with a bound `A₁ e^{-|v|²/4}` for all `R ≥ 1`. -/
theorem cutoff_spaceC1 {κ T A : ℝ} {F : Field} (hF : IsDecayingBackground κ T A F) {ρ : Vec3 → ℝ}
    (hρ : IsCutoffProfile ρ) : ∃ A₁ : ℝ, 0 ≤ A₁ ∧ ∀ R : ℝ, 1 ≤ R →
      IsSpaceC1 T (fun t x v => cutoffAt ρ R x * F t x v) (cutGrad (cutoffAt ρ R) F) ∧
      ∀ t ∈ Icc 0 T, ∀ x v : Vec3, |cutoffAt ρ R x * F t x v| ≤ A₁ * gauss (1 / 4) v ∧
        ∀ i, |cutGrad (cutoffAt ρ R) F i t x v| ≤ A₁ * gauss (1 / 4) v := by
  obtain ⟨K, hK, hcut⟩ := cutoff_derivatives hρ
  refine ⟨(K + 1) * |A|, by positivity, fun R hR => ?_⟩
  obtain ⟨h1, -, h3⟩ := hcut R hR
  refine ⟨(isSpaceC1_space T h1).mul (background_spaceC1 hF), fun t ht x v => ?_⟩
  have hF0 := (hF.bound t ht x v).trans (sqrtM_mul_le A le_rfl v)
  have hF1 := fun i => (hF.grad_bound t ht x v i).trans (sqrtM_mul_le A le_rfl v)
  have hχ := cutoff_abs_le hρ R x
  have hg := (mul_nonneg (abs_nonneg A) (gauss_pos (1 / 4) v).le)
  have hp : ∀ {b : ℝ}, |b| ≤ |A| * gauss (1 / 4) v → |cutoffAt ρ R x * b| ≤ |A| * gauss (1 / 4) v :=
    fun {b} hb => by rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hχ).trans hb
  have hKR : K * R⁻¹ ≤ K := mul_le_of_le_one_right hK (inv_le_one_of_one_le₀ hR)
  refine ⟨(hp hF0).trans ?_, fun i => ?_⟩
  · nlinarith [mul_nonneg hK hg]
  · unfold cutGrad
    refine (abs_add_le _ _).trans ?_
    have h4 : |gradScalar3D (cutoffAt ρ R) x i * F t x v| ≤ K * (|A| * gauss (1 / 4) v) := by
      rw [abs_mul]
      exact mul_le_mul ((h3 x i).1.trans hKR) hF0 (abs_nonneg _) hK
    linarith [hp (hF1 i)]

/-- The equation of `ρ_R F`. -/
theorem cutoff_equation {κ T A : ℝ} {F : Field} (hF : IsDecayingBackground κ T A F) {ρ : Vec3 → ℝ}
    (hρ : IsCutoffProfile ρ) (R : ℝ) :
    ∃ Ht : Field, JointCont T Ht ∧ ∀ t ∈ Icc 0 T, ∀ x v : Vec3,
      HasDerivWithinAt (fun r => cutoffAt ρ R x * F r x v) (Ht t x v) (Icc 0 T) t ∧
      Ht t x v + κ⁻¹ * dot3 v (fun i => cutGrad (cutoffAt ρ R) F i t x v) =
        (κ ^ 2)⁻¹ * collisionIntegral (fun w => cutoffAt ρ R x * F t x w) v -
          cutResidual κ (cutoffAt ρ R) F t x v := by
  obtain ⟨Ft, Fx, hFt, hFx, heq⟩ := hF.solution.equation
  refine ⟨fun t x v => cutoffAt ρ R x * Ft t x v, ?_, fun t ht x v =>
    ⟨(heq t ht x v).1.const_mul _, ?_⟩⟩
  · exact ((contDiff_cutoffAt hρ.smooth R).continuous.comp
      (continuous_fst.comp continuous_snd)).continuousOn.mul hFt
  · have h1 := (heq t ht x v).2.2
    have hg : (fun i => gradScalar3D (fun y => F t y v) x i) = Fx t x v := funext fun i =>
      Background.FluidFieldsAux.gradScalar3D_eq (c := Fx t x v) (heq t ht x v).2.1 i
    have h2 : dot3 v (fun i => cutGrad (cutoffAt ρ R) F i t x v) =
        dot3 v (gradScalar3D (cutoffAt ρ R) x) * F t x v + cutoffAt ρ R x * dot3 v (Fx t x v) := by
      rw [← hg]
      simp only [dot3, cutGrad, Fin.sum_univ_three]
      ring
    have h3 : collisionIntegral (fun w => cutoffAt ρ R x * F t x w) v =
        cutoffAt ρ R x * cutoffAt ρ R x * collisionIntegral (F t x) v :=
      pairIntegral_mul_mul _ _ (F t x) (F t x) v
    rw [h2, h3]
    unfold cutResidual
    linear_combination cutoffAt ρ R x * h1

/-- `𝒞(F, F)` is small where `F` is close to `M`. -/
lemma collision_near_maxwellian {Cc : ℝ}
    (hCc : ∀ α : ℝ, 1 / 10 ≤ α → ∀ f g : Vec3 → ℝ, ∀ B₁ B₂ : ℝ,
      (∀ w, |f w| ≤ B₁ * gauss α w) → (∀ w, |g w| ≤ B₂ * gauss α w) → ∀ v : Vec3,
        |pairIntegral f g v| ≤ Cc * (B₁ * B₂) * (weightM v * gauss α v)) (hCc0 : 0 ≤ Cc)
    {f : Vec3 → ℝ} (hf : Continuous f) {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (h : ∀ w, |f w - unitMaxwellian w| ≤ δ * Real.sqrt (unitMaxwellian w)) (v : Vec3) :
    |collisionIntegral f v| ≤ 3 * Cc * δ * (weightM v * gauss (1 / 4) v) := by
  have hM : ∀ w, |unitMaxwellian w| ≤ 1 * gauss (1 / 4) w := fun w => by
    rw [abs_of_pos (Lemma62.H2.M_pos w), one_mul]
    exact (Lemma62.H2.M_le_hM w).trans (Lemma62.H2.hM_le_exp w)
  have hd : ∀ w, |f w - unitMaxwellian w| ≤ δ * gauss (1 / 4) w := fun w =>
    (h w).trans (mul_le_mul_of_nonneg_left (Lemma62.H2.hM_le_exp w) hδ)
  have hα : (1 : ℝ) / 10 ≤ 1 / 4 := by norm_num
  have hdG : IsGauss (fun w => f w - unitMaxwellian w) := IsGauss.of_le hα (hf.sub Lemma62.H2.continuous_M) hd
  have h1 := collisionIntegral_add (IsGauss.of_le hα Lemma62.H2.continuous_M hM) hdG v
  have e : (fun w => unitMaxwellian w + (f w - unitMaxwellian w)) = f := funext fun w => by ring
  rw [e] at h1
  rw [h1, collisionIntegral_maxwellian, zero_add]
  have h2 := hCc _ hα _ _ _ _ hM hd v
  have h3 := hCc _ hα _ _ _ _ hd hM v
  have h4 := hCc _ hα _ _ _ _ hd hd v
  have hw : 0 ≤ Cc * (weightM v * gauss (1 / 4) v) :=
    mul_nonneg hCc0 (mul_pos (weightM_pos v) (gauss_pos _ v)).le
  have h5 : Cc * (δ * δ) * (weightM v * gauss (1 / 4) v) ≤ Cc * (weightM v * gauss (1 / 4) v) * δ := by
    nlinarith [mul_le_mul_of_nonneg_left hδ1 (mul_nonneg hw hδ)]
  refine (abs_add_three _ _ _).trans ?_
  linarith

/-- The residual tends to zero with the weight `m(v) e^{-|v|²/5}`, and its space derivatives are bounded. -/
theorem residual_small {κ T A : ℝ} {F : Field} (hF : IsDecayingBackground κ T A F) {ρ : Vec3 → ℝ}
    (hρ : IsCutoffProfile ρ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      ∃ dS : Fin 3 → Field, IsSpaceC1 T (cutResidual κ (cutoffAt ρ R) F) dS ∧
        ∀ t ∈ Icc 0 T, ∀ x v : Vec3,
          |cutResidual κ (cutoffAt ρ R) F t x v| ≤ ε * (weightM v * gauss (1 / 5) v) ∧
          ∀ i, |dS i t x v| ≤ D * (weightM v * gauss (1 / 5) v) := by
  obtain ⟨K, hK, hcut⟩ := cutoff_derivatives hρ
  obtain ⟨Cc, hCc0, hCc⟩ := pair_bound
  have hα : (1 : ℝ) / 10 ≤ 1 / 4 := by norm_num
  have hFC := background_spaceC1 hF
  have hF4 : ∀ t ∈ Icc 0 T, ∀ x v : Vec3, |F t x v| ≤ |A| * gauss (1 / 4) v := fun t ht x v =>
    (hF.bound t ht x v).trans (sqrtM_mul_le A le_rfl v)
  have hG4 : ∀ i, ∀ t ∈ Icc 0 T, ∀ x v : Vec3, |gradScalar3D (fun y => F t y v) x i| ≤ |A| * gauss (1 / 4) v :=
    fun i t ht x v => (hF.grad_bound t ht x v i).trans (sqrtM_mul_le A le_rfl v)
  have hto : ∀ {a : ℝ} (v : Vec3), a ≤ |A| * gauss (1 / 4) v → a ≤ |A| * gauss (1 / 10) v := fun v h =>
    h.trans (mul_le_mul_of_nonneg_left (gauss_anti hα v) (abs_nonneg _))
  have hQC := isSpaceC1_pair hFC hFC (fun t ht x v => hto v (hF4 t ht x v)) (fun t ht x v => hto v (hF4 t ht x v))
    (fun i t ht x v => hto v (hG4 i t ht x v)) (fun i t ht x v => hto v (hG4 i t ht x v))
  -- the weight
  have hw4 : ∀ v : Vec3, weightM v * gauss (1 / 4) v ≤ weightM v * gauss (1 / 5) v := fun v =>
    mul_le_mul_of_nonneg_left (gauss_anti (by norm_num) v) (weightM_pos v).le
  have hw0 : ∀ v : Vec3, 0 ≤ weightM v * gauss (1 / 5) v := fun v => (mul_pos (weightM_pos v) (gauss_pos _ v)).le
  have hQ : ∀ t ∈ Icc 0 T, ∀ x v : Vec3, |pairIntegral (F t x) (F t x) v| ≤
      Cc * (|A| * |A|) * (weightM v * gauss (1 / 5) v) := fun t ht x v =>
    (hCc _ hα _ _ _ _ (hF4 t ht x) (hF4 t ht x) v).trans (mul_le_mul_of_nonneg_left (hw4 v) (by positivity))
  have hdQ : ∀ i, ∀ t ∈ Icc 0 T, ∀ x v : Vec3,
      |pairIntegral (fun w => gradScalar3D (fun y => F t y w) x i) (F t x) v +
        pairIntegral (F t x) (fun w => gradScalar3D (fun y => F t y w) x i) v| ≤
      2 * (Cc * (|A| * |A|)) * (weightM v * gauss (1 / 5) v) := fun i t ht x v => by
    have h1 := (hCc _ hα _ _ _ _ (hG4 i t ht x) (hF4 t ht x) v).trans
      (mul_le_mul_of_nonneg_left (hw4 v) (by positivity))
    have h2 := (hCc _ hα _ _ _ _ (hF4 t ht x) (hG4 i t ht x) v).trans
      (mul_le_mul_of_nonneg_left (hw4 v) (by positivity))
    refine (abs_add_le _ _).trans ?_
    linarith
  -- a product with `v · c`
  have hdotF : ∀ {c : Vec3} {k b : ℝ} (v : Vec3), 0 ≤ k → (∀ i, |c i| ≤ k) → |b| ≤ |A| * gauss (1 / 4) v →
      |dot3 v c * b| ≤ 3 * k * |A| * (weightM v * gauss (1 / 5) v) := fun {c k b} v hk hc hb => by
    rw [abs_mul]
    refine (mul_le_mul (abs_dot3_le hc v) hb (abs_nonneg _) (mul_nonneg (by positivity) (weightM_pos v).le)).trans ?_
    have h1 := mul_le_mul_of_nonneg_left (hw4 v) (show 0 ≤ 3 * k * |A| by positivity)
    linarith
  set P := |(κ ^ 2)⁻¹| with hP
  set q := |κ⁻¹| with hq
  have hP0 : 0 ≤ P := abs_nonneg _
  have hq0 : 0 ≤ q := abs_nonneg _
  refine ⟨P * (K * (Cc * (|A| * |A|)) + 2 * (Cc * (|A| * |A|))) + q * (3 * K * |A| + 3 * K * |A|), by positivity,
    fun ε hε => ?_⟩
  set δ : ℝ := min 1 (ε / (2 * (3 * P * Cc + 1))) with hδdef
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  have hδε : P * (3 * Cc * δ) ≤ ε / 2 := by
    have h1 : δ * (2 * (3 * P * Cc + 1)) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    nlinarith
  obtain ⟨R₁, hR₁⟩ := hF.decay δ hδ0
  refine ⟨max 1 (max R₁ (6 * q * K * |A| / ε)), le_max_left _ _, fun R hR => ?_⟩
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
  have hRR₁ : R₁ ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hR
  have hRε : 6 * q * K * |A| ≤ R * ε := (div_le_iff₀ hε).mp (((le_max_right _ _).trans (le_max_right _ _)).trans hR)
  have hR0 : 0 < R := one_pos.trans_le hR1
  obtain ⟨hχ, hdχ, hbχ⟩ := hcut R hR1
  set χ := cutoffAt ρ R with hχdef
  have hKR : K * R⁻¹ ≤ K := mul_le_of_le_one_right hK (inv_le_one_of_one_le₀ hR1)
  have hb : ContDiff ℝ 1 (fun x => χ x ^ 2 - χ x) := (hχ.pow 2).sub hχ
  have hχ01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1 := fun x => ⟨hρ.nonneg _, hρ.le_one _⟩
  have hb1 : ∀ x, |χ x ^ 2 - χ x| ≤ 1 := fun x => by
    obtain ⟨h1, h2⟩ := hχ01 x
    rw [abs_le]; constructor <;> nlinarith
  have hdb : ∀ x j, |gradScalar3D (fun x => χ x ^ 2 - χ x) x j| ≤ K := fun x j => by
    have h1 := (hχ.differentiable one_ne_zero x).hasFDerivAt
    have h2 : gradScalar3D (fun x => χ x ^ 2 - χ x) x j = (2 * χ x - 1) * gradScalar3D χ x j := by
      have h3 : (fun x => χ x ^ 2 - χ x) = fun x => χ x * χ x - χ x := funext fun y => by ring
      rw [h3, gradScalar3D, ((h1.fun_mul h1).fun_sub h1).fderiv]
      simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, gradScalar3D]
      ring
    have h4 : |2 * χ x - 1| ≤ 1 := by
      obtain ⟨h5, h6⟩ := hχ01 x
      rw [abs_le]; constructor <;> linarith
    rw [h2, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) h4).trans ((hbχ x j).1.trans hKR)
  have hS := (((isSpaceC1_space T hb).mul hQC).const_mul (κ ^ 2)⁻¹).add
    (((isSpaceC1_dot T hdχ).mul hFC).const_mul (-κ⁻¹))
  have hfun : cutResidual κ χ F = fun t x v => (κ ^ 2)⁻¹ * ((χ x ^ 2 - χ x) * pairIntegral (F t x) (F t x) v) +
      -κ⁻¹ * (dot3 v (fun i => gradScalar3D χ x i) * F t x v) := by
    funext t x v
    simp only [cutResidual, collisionIntegral_eq]
    ring
  rw [hfun]
  refine ⟨_, hS, fun t ht x v => ⟨?_, fun i => ?_⟩⟩
  · -- the size of the residual
    have h1 : |(χ x ^ 2 - χ x) * pairIntegral (F t x) (F t x) v| ≤
        3 * Cc * δ * (weightM v * gauss (1 / 5) v) := by
      rcases le_total (norm3 x) R with hx | hx
      · have h2 : χ x = 1 := by
          refine hρ.eq_one _ ?_
          have h3 : normSq3 (R⁻¹ • x) = (R⁻¹) ^ 2 * normSq3 x := by
            simp only [normSq3, dot3, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]; ring
          unfold norm3
          rw [h3, Real.sqrt_mul (by positivity), Real.sqrt_sq (inv_pos.mpr hR0).le, inv_mul_le_iff₀ hR0, mul_one]
          exact hx
        rw [h2]
        simp only [one_pow, sub_self, zero_mul, abs_zero]
        exact mul_nonneg (by positivity) (hw0 v)
      · rw [abs_mul]
        refine (mul_le_of_le_one_left (abs_nonneg _) (hb1 x)).trans ?_
        have h2 := collision_near_maxwellian hCc hCc0 (hFC.cont.continuous_velocity ht x) hδ0.le (min_le_left _ _)
          (hR₁ t ht x (hRR₁.trans hx)) v
        rw [collisionIntegral_eq] at h2
        exact h2.trans (mul_le_mul_of_nonneg_left (hw4 v) (by positivity))
    have h2 := hdotF v (by positivity) (fun i => (hbχ x i).1) (hF4 t ht x v)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul (-κ⁻¹), abs_neg, ← hP, ← hq]
    have h3 := mul_le_mul_of_nonneg_left h1 hP0
    have h4 := mul_le_mul_of_nonneg_left h2 hq0
    have h5 : q * (3 * (K * R⁻¹) * |A|) ≤ ε / 2 := by
      have h6 : q * (3 * (K * R⁻¹) * |A|) = 6 * q * K * |A| / R / 2 := by field_simp; ring
      rw [h6]
      have h7 := (div_le_iff₀ hR0).mpr (hRε.trans (le_of_eq (mul_comm R ε)))
      linarith
    have h8 := mul_le_mul_of_nonneg_right hδε (hw0 v)
    have h9 := mul_le_mul_of_nonneg_right h5 (hw0 v)
    linarith
  · -- the derivatives
    have h1 : |gradScalar3D (fun x => χ x ^ 2 - χ x) x i * pairIntegral (F t x) (F t x) v| ≤
        K * (Cc * (|A| * |A|) * (weightM v * gauss (1 / 5) v)) := by
      rw [abs_mul]; exact mul_le_mul (hdb x i) (hQ t ht x v) (abs_nonneg _) hK
    have h2 : |(χ x ^ 2 - χ x) * (pairIntegral (fun w => gradScalar3D (fun y => F t y w) x i) (F t x) v +
        pairIntegral (F t x) (fun w => gradScalar3D (fun y => F t y w) x i) v)| ≤
        2 * (Cc * (|A| * |A|)) * (weightM v * gauss (1 / 5) v) := by
      rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (hb1 x)).trans (hdQ i t ht x v)
    have h3 := hdotF v hK (fun j => (hbχ x j).2 i) (hF4 t ht x v)
    have h4 := hdotF v hK (fun j => (hbχ x j).1.trans hKR) (hG4 i t ht x v)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul (-κ⁻¹), abs_neg, ← hP, ← hq]
    have h5 := mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h1 h2)) hP0
    have h6 := mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h3 h4)) hq0
    refine (add_le_add h5 h6).trans (le_of_eq ?_)
    ring

end HardSphereFluctuations.Proofs.Cutoff
