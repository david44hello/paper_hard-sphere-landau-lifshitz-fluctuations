-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Volume.Setting
import HardSphereFluctuations.Proofs.CarlemanCollisionIdentity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

@[expose] public section

/-!
# One collision with the majorant density

The density `A e^{-γ |v_*|²}` absorbs a growth `e^{b |v_*|²}` with `b < γ`. By energy conservation each of the four
values in the integrand is at most `M e^{b (|v|² + |v_*|²)}`, pointwise and in the norm of `L²(dx)`. One factor of the
relative speed costs `1 + Δ^{-1/2}` and the exponent loss `Δ`.
-/

namespace HardSphereFluctuations.Proofs.Volume.MajorantAux

open scoped BigOperators
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.MildEvolution.MildEstimatesAux

attribute [local instance] H3.sphere_finite

/-! ### The weight in the velocity of the partner -/

/-- The dominating function `(1 + |w|) e^{-c |w|²}` in the velocity of the partner. -/
noncomputable def partnerWeight (c : ℝ) (w : Vec3) : ℝ := (1 + norm3 w) * Real.exp (-(c * normSq3 w))

lemma partnerWeight_nonneg (c : ℝ) (w : Vec3) : 0 ≤ partnerWeight c w :=
  mul_nonneg (by linarith [nrm_nonneg w]) (Real.exp_pos _).le

lemma continuous_partnerWeight (c : ℝ) : Continuous (partnerWeight c) :=
  (continuous_const.add continuous_nrm).mul
    (Real.continuous_exp.comp (continuous_const.mul continuous_nsq).neg)

lemma integrable_partnerWeight {c : ℝ} (hc : 0 < c) : Integrable (partnerWeight c) volume := by
  refine ((integrable_gauss (half_pos hc)).const_mul (1 + (Real.sqrt (c / 2))⁻¹)).mono'
    (continuous_partnerWeight c).aestronglyMeasurable (ae_of_all _ fun w => ?_)
  rw [Real.norm_of_nonneg (partnerWeight_nonneg c w)]
  have h1 := mul_le_mul_of_nonneg_right (one_add_nrm_le (half_pos hc) w)
    (Real.exp_pos (-(c * normSq3 w))).le
  refine h1.trans (le_of_eq ?_)
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-! ### The bound of the integrand and its integral over the directions -/

/-- The bound of the collision integrand without the kernel. -/
noncomputable def pairBound (γ A b M : ℝ) (v w : Vec3) : ℝ :=
  A * Real.exp (-(γ * normSq3 w)) * (4 * (M * Real.exp (b * (normSq3 v + normSq3 w))))

/-- The velocity factor in the bound of one collision. -/
noncomputable def collisionSize (A b M : ℝ) (v : Vec3) : ℝ :=
  8 * Real.pi * A * M * Real.exp (b * normSq3 v) * (1 + norm3 v)

section Bounds

variable {γ A b c M : ℝ}

lemma pairBound_nonneg (hA : 0 ≤ A) (hM : 0 ≤ M) (v w : Vec3) : 0 ≤ pairBound γ A b M v w := by
  unfold pairBound
  positivity

lemma collisionSize_nonneg (hA : 0 ≤ A) (hM : 0 ≤ M) (v : Vec3) : 0 ≤ collisionSize A b M v := by
  have := nrm_nonneg v
  have := Real.pi_pos
  unfold collisionSize
  positivity

lemma pairBound_le (hA : 0 ≤ A) (hM : 0 ≤ M) (hbc : b + c ≤ γ) (v w : Vec3) :
    pairBound γ A b M v w ≤ 4 * A * M * Real.exp (b * normSq3 v) * Real.exp (-(c * normSq3 w)) := by
  have hg : Real.exp (-(γ * normSq3 w)) * Real.exp (b * normSq3 w) ≤ Real.exp (-(c * normSq3 w)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    nlinarith [mul_le_mul_of_nonneg_right hbc (nsq_nonneg w)]
  calc pairBound γ A b M v w = 4 * A * M * Real.exp (b * normSq3 v) *
        (Real.exp (-(γ * normSq3 w)) * Real.exp (b * normSq3 w)) := by
        unfold pairBound
        rw [mul_add, Real.exp_add]
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hg (by positivity)

lemma integral_kernelB_mul_pairBound_le (hA : 0 ≤ A) (hM : 0 ≤ M) (hbc : b + c ≤ γ) (v w : Vec3) :
    ∫ ω : UnitSphere3, collisionKernelB v w (WithLp.ofLp ω.1) * pairBound γ A b M v w ∂sphereMeasure3 ≤
      collisionSize A b M v * partnerWeight c w := by
  have hv := nrm_nonneg v
  have hw := nrm_nonneg w
  have hpi := Real.pi_pos
  have h1 : ∫ ω : UnitSphere3, collisionKernelB v w (WithLp.ofLp ω.1) ∂sphereMeasure3 =
      Real.pi * norm3 (sub3 v w) := HardSphereFluctuations.Proofs.sphere_pos_dot_integral (sub3 v w)
  rw [integral_mul_const, h1]
  calc _ ≤ Real.pi * (2 * ((1 + norm3 v) * (1 + norm3 w))) *
        (4 * A * M * Real.exp (b * normSq3 v) * Real.exp (-(c * normSq3 w))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (nrm_sub_le v w) hpi.le) (pairBound_le hA hM hbc v w)
          (pairBound_nonneg hA hM v w) (by positivity)
    _ = _ := by unfold collisionSize partnerWeight; ring

lemma collisionSize_le {Δ : ℝ} (hA : 0 ≤ A) (hM : 0 ≤ M) (hΔ : 0 < Δ) (v : Vec3) :
    collisionSize A b M v ≤
      8 * Real.pi * A * (1 + (Real.sqrt Δ)⁻¹) * M * Real.exp ((b + Δ) * normSq3 v) := by
  have hpi := Real.pi_pos
  calc collisionSize A b M v
      ≤ 8 * Real.pi * A * M * Real.exp (b * normSq3 v) *
        ((1 + (Real.sqrt Δ)⁻¹) * Real.exp (Δ * normSq3 v)) :=
        mul_le_mul_of_nonneg_left (one_add_nrm_le hΔ v) (by positivity)
    _ = _ := by
        rw [add_mul b Δ, Real.exp_add]
        ring

end Bounds

/-! ### Continuity in a parameter for a dominated integrand -/

section Parameter

variable {Z : Type*} [TopologicalSpace Z] [FirstCountableTopology Z] [LocallyCompactSpace Z]
  {γ A b c : ℝ} {M : Z → ℝ} {V : Z → Vec3} {I : Z → Vec3 → UnitSphere3 → ℝ}

lemma continuous_sphereIntegral (hI : Continuous fun q : (Z × Vec3) × UnitSphere3 => I q.1.1 q.1.2 q.2) :
    Continuous fun q : Z × Vec3 => ∫ ω, I q.1 q.2 ω ∂sphereMeasure3 := by
  have h1 := continuous_parametric_integral_of_continuous (μ := sphereMeasure3)
    (f := fun (q : Z × Vec3) (ω : UnitSphere3) => I q.1 q.2 ω) hI
    (isCompact_univ : IsCompact (univ : Set UnitSphere3))
  rw [Measure.restrict_univ] at h1
  exact h1

omit [TopologicalSpace Z] [FirstCountableTopology Z] [LocallyCompactSpace Z] in
lemma abs_sphereIntegral_le (hA : 0 ≤ A) (hM0 : ∀ z, 0 ≤ M z) (hbc : b + c ≤ γ)
    (hbd : ∀ z w (ω : UnitSphere3), |I z w ω| ≤
      collisionKernelB (V z) w (WithLp.ofLp ω.1) * pairBound γ A b (M z) (V z) w) (z : Z) (w : Vec3) :
    |∫ ω, I z w ω ∂sphereMeasure3| ≤ collisionSize A b (M z) (V z) * partnerWeight c w :=
  (abs_integral_le_of_le ((integrable_kernelB (V z) w).mul_const _) fun ω => hbd z w ω).trans
    (integral_kernelB_mul_pairBound_le hA (hM0 z) hbc (V z) w)

lemma continuous_collisionIntegral (hA : 0 ≤ A) (hM0 : ∀ z, 0 ≤ M z) (hc : 0 < c) (hbc : b + c ≤ γ)
    (hM : Continuous M) (hV : Continuous V)
    (hI : Continuous fun q : (Z × Vec3) × UnitSphere3 => I q.1.1 q.1.2 q.2)
    (hbd : ∀ z w (ω : UnitSphere3), |I z w ω| ≤
      collisionKernelB (V z) w (WithLp.ofLp ω.1) * pairBound γ A b (M z) (V z) w) :
    Continuous fun z => ∫ w : Vec3, ∫ ω, I z w ω ∂sphereMeasure3 := by
  have hJ := continuous_sphereIntegral hI
  have hN : Continuous fun z => collisionSize A b (M z) (V z) := by
    have h1 : Continuous fun z => normSq3 (V z) := continuous_nsq.comp hV
    have h2 : Continuous fun z => norm3 (V z) := continuous_nrm.comp hV
    unfold collisionSize
    fun_prop
  refine continuous_iff_continuousAt.mpr fun z₀ => ?_
  refine continuousAt_of_dominated (F := fun z w => ∫ ω, I z w ω ∂sphereMeasure3)
    (bound := fun w => (collisionSize A b (M z₀) (V z₀) + 1) * partnerWeight c w)
    (Eventually.of_forall fun z => ?_) ?_ ((integrable_partnerWeight hc).const_mul _)
    (ae_of_all _ fun w => ?_)
  · exact (hJ.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [hN.continuousAt.eventually_lt_const (lt_add_one _)] with z hz
    exact ae_of_all _ fun w => (abs_sphereIntegral_le hA hM0 hbc hbd z w).trans
      (mul_le_mul_of_nonneg_right hz.le (partnerWeight_nonneg c w))
  · exact (hJ.comp (continuous_id.prodMk continuous_const)).continuousAt

end Parameter

/-! ### The majorant integrand -/

/-- The integrand of `majorantCollision`. -/
noncomputable def majI (γ A : ℝ) (g : Vec3 → Vec3 → ℝ) (x v w : Vec3) (ω : UnitSphere3) : ℝ :=
  collisionKernelB v w (WithLp.ofLp ω.1) * (A * Real.exp (-(γ * normSq3 w))) *
    (|g x (postCollisionV v w (WithLp.ofLp ω.1))| + |g x (postCollisionVStar v w (WithLp.ofLp ω.1))| +
      |g x v| + |g x w|)

lemma majorantCollision_eq (γ A : ℝ) (g : Vec3 → Vec3 → ℝ) (x v : Vec3) :
    majorantCollision γ A g x v = ∫ w : Vec3, ∫ ω, majI γ A g x v w ω ∂sphereMeasure3 := rfl

lemma kernelB_nonneg (v w ω : Vec3) : 0 ≤ collisionKernelB v w ω := le_max_left 0 _

lemma normSq3_postV_le (v w : Vec3) (ω : UnitSphere3) :
    normSq3 (postCollisionV v w (WithLp.ofLp ω.1)) ≤ normSq3 v + normSq3 w := by
  linarith [energy_conserved v w _ (H3.sphere_normSq ω),
    nsq_nonneg (postCollisionVStar v w (WithLp.ofLp ω.1))]

lemma normSq3_postVStar_le (v w : Vec3) (ω : UnitSphere3) :
    normSq3 (postCollisionVStar v w (WithLp.ofLp ω.1)) ≤ normSq3 v + normSq3 w := by
  linarith [energy_conserved v w _ (H3.sphere_normSq ω),
    nsq_nonneg (postCollisionV v w (WithLp.ofLp ω.1))]

section Integrand

variable {γ A b M : ℝ} {g : Vec3 → Vec3 → ℝ}

lemma majI_nonneg (hA : 0 ≤ A) (x v w : Vec3) (ω : UnitSphere3) : 0 ≤ majI γ A g x v w ω := by
  have := kernelB_nonneg v w (WithLp.ofLp ω.1)
  unfold majI
  positivity

lemma growth_le_pair (hb : 0 ≤ b) (hM : 0 ≤ M) {E : ℝ} {u : Vec3} (hu : normSq3 u ≤ E) :
    M * Real.exp (b * normSq3 u) ≤ M * Real.exp (b * E) :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu hb)) hM

lemma majI_le (hA : 0 ≤ A) (hb : 0 ≤ b) (hM : 0 ≤ M) (x : Vec3)
    (hg : ∀ u, |g x u| ≤ M * Real.exp (b * normSq3 u)) (v w : Vec3) (ω : UnitSphere3) :
    majI γ A g x v w ω ≤ collisionKernelB v w (WithLp.ofLp ω.1) * pairBound γ A b M v w := by
  have hterm : ∀ u : Vec3, normSq3 u ≤ normSq3 v + normSq3 w →
      |g x u| ≤ M * Real.exp (b * (normSq3 v + normSq3 w)) := fun u hu =>
    (hg u).trans (growth_le_pair hb hM hu)
  have h1 := hterm _ (normSq3_postV_le v w ω)
  have h2 := hterm _ (normSq3_postVStar_le v w ω)
  have h3 := hterm v (by linarith [nsq_nonneg w])
  have h4 := hterm w (by linarith [nsq_nonneg v])
  unfold majI pairBound
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    (kernelB_nonneg _ _ _)

lemma continuous_majI {Z : Type*} [TopologicalSpace Z] {g : Z → Vec3 → Vec3 → ℝ} {X V W : Z → Vec3}
    {O : Z → UnitSphere3} (hg : Continuous fun q : Z × Vec3 × Vec3 => g q.1 q.2.1 q.2.2)
    (hX : Continuous X) (hV : Continuous V) (hW : Continuous W) (hO : Continuous O) :
    Continuous fun z => majI γ A (g z) (X z) (V z) (W z) (O z) := by
  have hω : Continuous fun z => (WithLp.ofLp (O z).1 : Vec3) := continuous_sphere_coe.comp hO
  have hval : ∀ {u : Z → Vec3}, Continuous u → Continuous fun z => |g z (X z) (u z)| := fun hu =>
    (hg.comp (continuous_id.prodMk (hX.prodMk hu))).abs
  have hE : Continuous fun z => Real.exp (-(γ * normSq3 (W z))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_nsq.comp hW)).neg
  exact ((continuous_kernelB hV hW hω).mul (continuous_const.mul hE)).mul
    ((((hval (continuous_postV hV hW hω)).add (hval (continuous_postVStar hV hW hω))).add
      (hval hV)).add (hval hW))

/-- The square of a sum of four functions with the same bound in `L²`. -/
lemma integral_sq_four_le {μ : Measure Vec3} {f₁ f₂ f₃ f₄ : Vec3 → ℝ} {m : ℝ}
    (hc₁ : Continuous f₁) (hc₂ : Continuous f₂) (hc₃ : Continuous f₃) (hc₄ : Continuous f₄)
    (h₁ : Integrable (fun x => f₁ x ^ 2) μ) (h₂ : Integrable (fun x => f₂ x ^ 2) μ)
    (h₃ : Integrable (fun x => f₃ x ^ 2) μ) (h₄ : Integrable (fun x => f₄ x ^ 2) μ)
    (b₁ : ∫ x, f₁ x ^ 2 ∂μ ≤ m ^ 2) (b₂ : ∫ x, f₂ x ^ 2 ∂μ ≤ m ^ 2)
    (b₃ : ∫ x, f₃ x ^ 2 ∂μ ≤ m ^ 2) (b₄ : ∫ x, f₄ x ^ 2 ∂μ ≤ m ^ 2) :
    Integrable (fun x => (|f₁ x| + |f₂ x| + |f₃ x| + |f₄ x|) ^ 2) μ ∧
      ∫ x, (|f₁ x| + |f₂ x| + |f₃ x| + |f₄ x|) ^ 2 ∂μ ≤ (4 * m) ^ 2 := by
  have hle : ∀ x, (|f₁ x| + |f₂ x| + |f₃ x| + |f₄ x|) ^ 2 ≤
      4 * (f₁ x ^ 2 + f₂ x ^ 2 + f₃ x ^ 2 + f₄ x ^ 2) := fun x => by
    rw [← sq_abs (f₁ x), ← sq_abs (f₂ x), ← sq_abs (f₃ x), ← sq_abs (f₄ x)]
    nlinarith [sq_nonneg (|f₁ x| - |f₂ x|), sq_nonneg (|f₁ x| - |f₃ x|), sq_nonneg (|f₁ x| - |f₄ x|),
      sq_nonneg (|f₂ x| - |f₃ x|), sq_nonneg (|f₂ x| - |f₄ x|), sq_nonneg (|f₃ x| - |f₄ x|)]
  have hsum := (((h₁.add h₂).add h₃).add h₄).const_mul 4
  have hint : Integrable (fun x => (|f₁ x| + |f₂ x| + |f₃ x| + |f₄ x|) ^ 2) μ := by
    refine hsum.mono' ?_ (ae_of_all _ fun x => ?_)
    · exact ((((hc₁.abs.add hc₂.abs).add hc₃.abs).add hc₄.abs).pow 2).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hle x
  refine ⟨hint, (integral_mono hint hsum hle).trans ?_⟩
  have e : ∫ x, 4 * (f₁ x ^ 2 + f₂ x ^ 2 + f₃ x ^ 2 + f₄ x ^ 2) ∂μ =
      4 * (∫ x, f₁ x ^ 2 ∂μ + ∫ x, f₂ x ^ 2 ∂μ + ∫ x, f₃ x ^ 2 ∂μ + ∫ x, f₄ x ^ 2 ∂μ) := by
    have h12 : Integrable (fun x => f₁ x ^ 2 + f₂ x ^ 2) μ := h₁.add h₂
    have h123 : Integrable (fun x => f₁ x ^ 2 + f₂ x ^ 2 + f₃ x ^ 2) μ := h12.add h₃
    rw [integral_const_mul, integral_add h123 h₄, integral_add h12 h₃, integral_add h₁ h₂]
  refine (le_of_eq e).trans ?_
  nlinarith

lemma majI_sq (hb : 0 ≤ b) (hg : HasSlowGrowth b M g) (v w : Vec3) (ω : UnitSphere3) :
    Integrable (fun x => majI γ A g x v w ω ^ 2) ∧ ∫ x, majI γ A g x v w ω ^ 2 ≤
      (collisionKernelB v w (WithLp.ofLp ω.1) * pairBound γ A b M v w) ^ 2 := by
  have hM := hg.nonneg
  have hcont : ∀ u, Continuous fun x => g x u := fun u =>
    hg.continuous.comp (continuous_id.prodMk continuous_const)
  have hb2 : ∀ u, normSq3 u ≤ normSq3 v + normSq3 w →
      ∫ x, g x u ^ 2 ≤ (M * Real.exp (b * (normSq3 v + normSq3 w))) ^ 2 := fun u hu =>
    (hg.bound_sq u).trans (pow_le_pow_left₀ (by positivity) (growth_le_pair hb hM hu) 2)
  have h := integral_sq_four_le (hcont _) (hcont _) (hcont _) (hcont _) (hg.integrable_sq _)
    (hg.integrable_sq _) (hg.integrable_sq _) (hg.integrable_sq _) (hb2 _ (normSq3_postV_le v w ω))
    (hb2 _ (normSq3_postVStar_le v w ω)) (hb2 v (by linarith [nsq_nonneg w]))
    (hb2 w (by linarith [nsq_nonneg v]))
  unfold majI pairBound
  simp only [mul_pow _ (_ + _ : ℝ)]
  refine ⟨h.1.const_mul _, ?_⟩
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left h.2 (sq_nonneg _)).trans (le_of_eq ?_)
  ring

end Integrand

/-! ### One collision keeps slow growth -/

/-- The factor of one collision without the exponent loss. -/
noncomputable def majorantConst (c A : ℝ) : ℝ := 8 * Real.pi * A * ∫ w, partnerWeight c w

lemma majorantConst_nonneg {c A : ℝ} (hA : 0 ≤ A) : 0 ≤ majorantConst c A :=
  mul_nonneg (by have := Real.pi_pos; positivity) (integral_nonneg (partnerWeight_nonneg c))

section Growth

variable {γ A b c M Δ : ℝ} {g : Vec3 → Vec3 → ℝ}

lemma collisionSize_mul_le (hA : 0 ≤ A) (hM : 0 ≤ M) (hΔ : 0 < Δ) (v : Vec3) :
    collisionSize A b M v * ∫ w, partnerWeight c w ≤
      majorantConst c A * (1 + (Real.sqrt Δ)⁻¹) * M * Real.exp ((b + Δ) * normSq3 v) := by
  refine (mul_le_mul_of_nonneg_right (collisionSize_le hA hM hΔ v)
    (integral_nonneg (partnerWeight_nonneg c))).trans (le_of_eq ?_)
  unfold majorantConst
  ring

/-- Joint continuity of the majorant collision in a parameter and in `(x, v)`. -/
lemma continuous_majorantCollision_param {P : Type*} [TopologicalSpace P] [FirstCountableTopology P]
    [LocallyCompactSpace P] {g : P → Vec3 → Vec3 → ℝ} {M : P → ℝ} (hA : 0 ≤ A) (hb : 0 ≤ b) (hc : 0 < c)
    (hbc : b + c ≤ γ) (hM : Continuous M) (hg : Continuous fun q : P × Vec3 × Vec3 => g q.1 q.2.1 q.2.2)
    (H : ∀ p x v, |g p x v| ≤ M p * Real.exp (b * normSq3 v)) :
    Continuous fun q : P × Vec3 × Vec3 => majorantCollision γ A (g q.1) q.2.1 q.2.2 := by
  have hM0 : ∀ p, 0 ≤ M p := fun p =>
    nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (H p 0 0)) (Real.exp_pos _)
  refine continuous_collisionIntegral (Z := P × Vec3 × Vec3) (M := fun q => M q.1) (V := fun q => q.2.2)
    (I := fun q w ω => majI γ A (g q.1) q.2.1 q.2.2 w ω) hA (fun q => hM0 q.1) hc hbc (by fun_prop)
    (by fun_prop) ?_ fun q w ω => ?_
  · exact continuous_majI (Z := ((P × Vec3 × Vec3) × Vec3) × UnitSphere3) (g := fun z => g z.1.1.1)
      (X := fun z => z.1.1.2.1) (V := fun z => z.1.1.2.2) (W := fun z => z.1.2) (O := fun z => z.2)
      (hg.comp (f := fun q : (((P × Vec3 × Vec3) × Vec3) × UnitSphere3) × Vec3 × Vec3 =>
        (q.1.1.1.1, q.2)) (by fun_prop)) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  · rw [abs_of_nonneg (majI_nonneg hA _ _ _ _)]
    exact majI_le hA hb (hM0 q.1) q.2.1 (H q.1 q.2.1) q.2.2 w ω

lemma continuous_majI_of_growth (hg : HasSlowGrowth b M g) :
    Continuous fun q : (((Vec3 × Vec3) × Vec3) × UnitSphere3) =>
      majI γ A g q.1.1.1 q.1.1.2 q.1.2 q.2 :=
  continuous_majI (Z := ((Vec3 × Vec3) × Vec3) × UnitSphere3) (g := fun _ => g)
    (X := fun z => z.1.1.1) (V := fun z => z.1.1.2) (W := fun z => z.1.2) (O := fun z => z.2)
    (hg.continuous.comp continuous_snd) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)

lemma integrable_majI (hg : HasSlowGrowth b M g) (x v w : Vec3) :
    Integrable (majI γ A g x v w) sphereMeasure3 :=
  ((continuous_majI_of_growth hg).comp (f := fun ω : UnitSphere3 => (((x, v), w), ω))
    (by fun_prop)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma continuous_majJ (hg : HasSlowGrowth b M g) : Continuous fun q : (Vec3 × Vec3) × Vec3 =>
    ∫ ω, majI γ A g q.1.1 q.1.2 q.2 ω ∂sphereMeasure3 :=
  continuous_sphereIntegral (Z := Vec3 × Vec3) (I := fun z w ω => majI γ A g z.1 z.2 w ω)
    (continuous_majI_of_growth hg)

lemma abs_majJ_le (hA : 0 ≤ A) (hb : 0 ≤ b) (hbc : b + c ≤ γ) (hg : HasSlowGrowth b M g)
    (x v w : Vec3) : |∫ ω, majI γ A g x v w ω ∂sphereMeasure3| ≤
      collisionSize A b M v * partnerWeight c w :=
  abs_sphereIntegral_le (Z := Vec3 × Vec3) (M := fun _ => M) (V := fun z => z.2)
    (I := fun z w ω => majI γ A g z.1 z.2 w ω) hA (fun _ => hg.nonneg) hbc (fun z w ω => by
      rw [abs_of_nonneg (majI_nonneg hA _ _ _ _)]
      exact majI_le hA hb hg.nonneg z.1 (hg.bound z.1) z.2 w ω) (x, v) w

lemma integrable_majJ (hA : 0 ≤ A) (hb : 0 ≤ b) (hc : 0 < c) (hbc : b + c ≤ γ)
    (hg : HasSlowGrowth b M g) (x v : Vec3) :
    Integrable fun w => ∫ ω, majI γ A g x v w ω ∂sphereMeasure3 :=
  ((integrable_partnerWeight hc).const_mul _).mono'
    ((continuous_majJ hg).comp (f := fun w : Vec3 => ((x, v), w)) (by fun_prop)).aestronglyMeasurable
    (ae_of_all _ fun w => abs_majJ_le hA hb hbc hg x v w)

/-- The square of the direction integral, integrated over the positions. -/
lemma majJ_sq (hA : 0 ≤ A) (hb : 0 ≤ b) (hbc : b + c ≤ γ) (hg : HasSlowGrowth b M g) (v w : Vec3) :
    Integrable (fun x => (∫ ω, majI γ A g x v w ω ∂sphereMeasure3) ^ 2) ∧
      ∫ x, (∫ ω, majI γ A g x v w ω ∂sphereMeasure3) ^ 2 ≤
        (collisionSize A b M v * partnerWeight c w) ^ 2 := by
  have hK := pairBound_nonneg (γ := γ) (b := b) hA hg.nonneg v w
  have hm0 : ∀ ω : UnitSphere3, 0 ≤ collisionKernelB v w (WithLp.ofLp ω.1) * pairBound γ A b M v w :=
    fun ω => mul_nonneg (kernelB_nonneg _ _ _) hK
  have h := integrable_sq_integral (ν := sphereMeasure3) (μ := (volume : Measure Vec3))
    (φ := fun ω x => majI γ A g x v w ω)
    (m := fun ω => collisionKernelB v w (WithLp.ofLp ω.1) * pairBound γ A b M v w)
    ((continuous_majI_of_growth hg).comp (f := fun q : UnitSphere3 × Vec3 => (((q.2, v), w), q.1))
      (by fun_prop)).measurable hm0
    ((continuous_kernelB continuous_const continuous_const continuous_sphere_coe).mul
      continuous_const).measurable ((integrable_kernelB v w).mul_const _)
    (fun ω => (majI_sq hb hg v w ω).1) fun ω => (majI_sq hb hg v w ω).2
  exact ⟨h.1, h.2.trans (pow_le_pow_left₀ (integral_nonneg hm0)
    (integral_kernelB_mul_pairBound_le hA hg.nonneg hbc v w) 2)⟩

lemma majorantCollision_sq (hA : 0 ≤ A) (hb : 0 ≤ b) (hc : 0 < c) (hbc : b + c ≤ γ)
    (hg : HasSlowGrowth b M g) (v : Vec3) :
    Integrable (fun x => majorantCollision γ A g x v ^ 2) ∧ ∫ x, majorantCollision γ A g x v ^ 2 ≤
      (collisionSize A b M v * ∫ w, partnerWeight c w) ^ 2 := by
  have hN := collisionSize_nonneg (b := b) hA hg.nonneg v
  have h := integrable_sq_integral (ν := (volume : Measure Vec3)) (μ := (volume : Measure Vec3))
    (φ := fun w x => ∫ ω, majI γ A g x v w ω ∂sphereMeasure3)
    (m := fun w => collisionSize A b M v * partnerWeight c w)
    ((continuous_majJ hg).comp (f := fun q : Vec3 × Vec3 => ((q.2, v), q.1)) (by fun_prop)).measurable
    (fun w => mul_nonneg hN (partnerWeight_nonneg c w))
    (continuous_const.mul (continuous_partnerWeight c)).measurable
    ((integrable_partnerWeight hc).const_mul _) (fun w => (majJ_sq hA hb hbc hg v w).1)
    fun w => (majJ_sq hA hb hbc hg v w).2
  rw [integral_const_mul] at h
  exact h

/-- One collision keeps the class of slowly growing functions. -/
theorem slowGrowth_majorantCollision (hA : 0 ≤ A) (hb : 0 ≤ b) (hc : 0 < c) (hbc : b + c ≤ γ)
    (hΔ : 0 < Δ) (hg : HasSlowGrowth b M g) :
    HasSlowGrowth (b + Δ) (majorantConst c A * (1 + (Real.sqrt Δ)⁻¹) * M) (majorantCollision γ A g) := by
  have hM := hg.nonneg
  have hle := collisionSize_mul_le (b := b) (c := c) hA hM hΔ
  have hI : 0 ≤ ∫ w, partnerWeight c w := integral_nonneg (partnerWeight_nonneg c)
  refine ⟨?_, fun x v => ?_, fun v => (majorantCollision_sq hA hb hc hbc hg v).1, fun v => ?_⟩
  · exact (continuous_majorantCollision_param (P := Unit) (g := fun _ => g) (M := fun _ => M) hA hb hc hbc
      continuous_const (hg.continuous.comp continuous_snd) fun _ => hg.bound).comp
        (f := fun q : Vec3 × Vec3 => ((), q)) (by fun_prop)
  · refine le_trans ?_ (hle v)
    rw [majorantCollision_eq, ← integral_const_mul]
    exact abs_integral_le_of_le ((integrable_partnerWeight hc).const_mul _) fun w =>
      abs_majJ_le hA hb hbc hg x v w
  · exact (majorantCollision_sq hA hb hc hbc hg v).2.trans
      (pow_le_pow_left₀ (mul_nonneg (collisionSize_nonneg hA hM v) hI) (hle v) 2)

end Growth

/-! ### Comparison with the collision operator of a density -/

section Comparison

variable {γ A b c M : ℝ} {F h g : Vec3 → Vec3 → ℝ}

lemma abs_colI_le_majI (x v w : Vec3) (ω : UnitSphere3) (hF0 : 0 ≤ F x w)
    (hF : F x w ≤ A * Real.exp (-(γ * normSq3 w))) (hh : ∀ u, |h x u| ≤ |g x u|) :
    |colI F h x v w ω| ≤ majI γ A g x v w ω := by
  have hB := kernelB_nonneg v w (WithLp.ofLp ω.1)
  have hP : |pairDiff (h x) v w (WithLp.ofLp ω.1)| ≤
      |g x (postCollisionV v w (WithLp.ofLp ω.1))| + |g x (postCollisionVStar v w (WithLp.ofLp ω.1))| +
        |g x v| + |g x w| := by
    have h1 := abs_le.mp (hh (postCollisionV v w (WithLp.ofLp ω.1)))
    have h2 := abs_le.mp (hh (postCollisionVStar v w (WithLp.ofLp ω.1)))
    have h3 := abs_le.mp (hh v)
    have h4 := abs_le.mp (hh w)
    unfold pairDiff
    exact abs_le.mpr ⟨by linarith [h1.1, h2.1, h3.2, h4.2], by linarith [h1.2, h2.2, h3.1, h4.1]⟩
  unfold colI majI
  rw [abs_mul, abs_mul, abs_of_nonneg hB, abs_of_nonneg hF0]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hF hB) hP (abs_nonneg _)
    (mul_nonneg hB (hF0.trans hF))

/-- The collision operator of a density with a Gaussian bound is at most the majorant. -/
lemma abs_adjointCollision_le_majorant (hA : 0 ≤ A) (hb : 0 ≤ b) (hc : 0 < c) (hbc : b + c ≤ γ)
    (hg : HasSlowGrowth b M g) (x v : Vec3) (hF0 : ∀ w, 0 ≤ F x w)
    (hF : ∀ w, F x w ≤ A * Real.exp (-(γ * normSq3 w))) (hh : ∀ u, |h x u| ≤ |g x u|) :
    |adjointCollision F h x v| ≤ majorantCollision γ A g x v := by
  rw [adjointCollision_eq, majorantCollision_eq]
  exact abs_integral_le_of_le (integrable_majJ hA hb hc hbc hg x v) fun w =>
    abs_integral_le_of_le (integrable_majI hg x v w) fun ω =>
      abs_colI_le_majI x v w ω (hF0 w) (hF w) hh

/-- Joint continuity of the collision operator for densities with a Gaussian bound. -/
lemma continuous_adjointCollision_gauss {P : Type*} [TopologicalSpace P] [FirstCountableTopology P]
    [LocallyCompactSpace P] {F h : P → Vec3 → Vec3 → ℝ} {M : P → ℝ} (hA : 0 ≤ A) (hb : 0 ≤ b) (hc : 0 < c)
    (hbc : b + c ≤ γ) (hM : Continuous M) (hF : Continuous fun q : P × Vec3 × Vec3 => F q.1 q.2.1 q.2.2)
    (hh : Continuous fun q : P × Vec3 × Vec3 => h q.1 q.2.1 q.2.2) (hF0 : ∀ p x v, 0 ≤ F p x v)
    (hFb : ∀ p x v, F p x v ≤ A * Real.exp (-(γ * normSq3 v)))
    (H : ∀ p x v, |h p x v| ≤ M p * Real.exp (b * normSq3 v)) :
    Continuous fun q : P × Vec3 × Vec3 => adjointCollision (F q.1) (h q.1) q.2.1 q.2.2 := by
  have hM0 : ∀ p, 0 ≤ M p := fun p =>
    nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (H p 0 0)) (Real.exp_pos _)
  refine continuous_collisionIntegral (Z := P × Vec3 × Vec3) (M := fun q => M q.1) (V := fun q => q.2.2)
    (I := fun q w ω => colI (F q.1) (h q.1) q.2.1 q.2.2 w ω) hA (fun q => hM0 q.1) hc hbc (by fun_prop)
    (by fun_prop) ?_ fun q w ω => ?_
  · have hv : Continuous fun z : ((P × Vec3 × Vec3) × Vec3) × UnitSphere3 => z.1.1.2.2 := by fun_prop
    have hw : Continuous fun z : ((P × Vec3 × Vec3) × Vec3) × UnitSphere3 => z.1.2 := by fun_prop
    have hω : Continuous fun z : ((P × Vec3 × Vec3) × Vec3) × UnitSphere3 =>
        (WithLp.ofLp z.2.1 : Vec3) := continuous_sphere_coe.comp continuous_snd
    have hF' : Continuous fun z : ((P × Vec3 × Vec3) × Vec3) × UnitSphere3 =>
        F z.1.1.1 z.1.1.2.1 z.1.2 :=
      hF.comp (f := fun z : ((P × Vec3 × Vec3) × Vec3) × UnitSphere3 =>
        (z.1.1.1, z.1.1.2.1, z.1.2)) (by fun_prop)
    have hh' : Continuous (Function.uncurry fun (z : ((P × Vec3 × Vec3) × Vec3) × UnitSphere3)
        (u : Vec3) => h z.1.1.1 z.1.1.2.1 u) :=
      hh.comp (f := fun y : (((P × Vec3 × Vec3) × Vec3) × UnitSphere3) × Vec3 =>
        (y.1.1.1.1, y.1.1.1.2.1, y.2)) (by fun_prop)
    exact ((continuous_kernelB hv hw hω).mul hF').mul (continuous_pairDiff hh' hv hw hω)
  · exact (abs_colI_le_majI q.2.1 q.2.2 w ω (hF0 _ _ _) (hFb _ _ _) fun u => le_rfl).trans
      (majI_le hA hb (hM0 q.1) q.2.1 (H q.1 q.2.1) q.2.2 w ω)

end Comparison

end HardSphereFluctuations.Proofs.Volume.MajorantAux
