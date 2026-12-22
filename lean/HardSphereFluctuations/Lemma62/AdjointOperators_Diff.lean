-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.AdjointCommon
public import HardSphereFluctuations.Lemma62.AdjointSpaces
public import HardSphereFluctuations.Lemma62.H3_Collision
import HardSphereFluctuations.Lemma62.H2_Basic
import HardSphereFluctuations.Lemma62.H2_Proj
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic

@[expose] public section

/-!
Differentiation under the integral sign in the space variable for the smooth core
(velocity moments and the collision integral `B_g`).
-/

namespace HardSphereFluctuations.Lemma62.Operators

open scoped BigOperators Topology
open MeasureTheory Set HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Spaces

/-! ### The space derivative of a smooth-core function -/

/-- Space derivative `∇_x f(x, v)` as a continuous linear functional. -/
noncomputable def dX (f : SmoothCore) (x v : Vec3) : Vec3 →L[ℝ] ℝ :=
  (fderiv ℝ f.fn (x, v)).comp (ContinuousLinearMap.inl ℝ Vec3 Vec3)

lemma hasFDerivAt_core (f : SmoothCore) (x v : Vec3) :
    HasFDerivAt (fun y : Vec3 => f.fn (y, v)) (dX f x v) x := by
  have hf1 : DifferentiableAt ℝ f.fn (x, v) := f.contDiff.differentiable (by simp) (x, v)
  have hf2 : HasFDerivAt (fun y : Vec3 => (y, v)) (ContinuousLinearMap.inl ℝ Vec3 Vec3) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const v x)
  exact hf1.hasFDerivAt.comp x hf2

lemma gradX_eq_of_hasFDerivAt {h : Vec3 → Vec3 → ℝ} {x v : Vec3} {L : Vec3 →L[ℝ] ℝ}
    (hL : HasFDerivAt (fun y : Vec3 => h y v) L x) (j : Fin 3) :
    gradX h j x v = L (Pi.single j 1) := by
  unfold gradX; rw [hL.fderiv]

lemma gradX_core (f : SmoothCore) (j : Fin 3) (x v : Vec3) :
    gradX (fun y u => f.fn (y, u)) j x v = dX f x v (Pi.single j 1) :=
  gradX_eq_of_hasFDerivAt (h := fun y u => f.fn (y, u)) (hasFDerivAt_core f x v) j

lemma continuous_dX (f : SmoothCore) : Continuous (fun p : Vec3 × Vec3 => dX f p.1 p.2) := by
  have h : Continuous (fderiv ℝ f.fn) := f.contDiff.continuous_fderiv (by simp)
  exact (h.clm_comp continuous_const)

lemma core_bounds (f : SmoothCore) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ p, |f.fn p| ≤ C) ∧ (∀ x v, ‖dX f x v‖ ≤ C) := by
  obtain ⟨C₀, h0⟩ := f.contDiff.continuous.bounded_above_of_compact_support f.compactSupport
  have hcs : HasCompactSupport (fun p : Vec3 × Vec3 => dX f p.1 p.2) := by
    refine HasCompactSupport.of_support_subset_isCompact (f.compactSupport.fderiv (𝕜 := ℝ)) ?_
    intro p hp
    refine subset_tsupport _ ?_
    intro h0
    refine hp ?_
    change (fderiv ℝ f.fn (p.1, p.2)).comp _ = 0
    rw [show fderiv ℝ f.fn (p.1, p.2) = 0 from h0, ContinuousLinearMap.zero_comp]
  obtain ⟨C₁, h1⟩ := (continuous_dX f).bounded_above_of_compact_support hcs
  refine ⟨max C₀ C₁, (norm_nonneg _).trans ((h0 0).trans (le_max_left _ _)), fun p => ?_, fun x v => ?_⟩
  · exact (h0 p).trans (le_max_left _ _)
  · exact (h1 (x, v)).trans (le_max_right _ _)

/-! ### Velocity moments -/

lemma hasFDerivAt_moment (f : SmoothCore) {φ : Vec3 → ℝ} (hφ : Integrable φ volume) (x : Vec3) :
    HasFDerivAt (fun y : Vec3 => ∫ u, f.fn (y, u) * φ u) (∫ u, φ u • dX f x u) x := by
  obtain ⟨C, _, h0, h1⟩ := core_bounds f
  have hmeas : ∀ y : Vec3, AEStronglyMeasurable (fun u => f.fn (y, u) * φ u) volume := fun y =>
    (f.contDiff.continuous.comp (Continuous.prodMk_right y)).aestronglyMeasurable.mul
      hφ.aestronglyMeasurable
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun y u => f.fn (y, u) * φ u)
    (F' := fun y u => φ u • dX f y u) (bound := fun u => C * ‖φ u‖) Filter.univ_mem
    (Filter.Eventually.of_forall hmeas) ?_ ?_ ?_ (hφ.norm.const_mul C) ?_
  · refine (hφ.norm.const_mul C).mono' (hmeas x) (ae_of_all _ fun u => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (h0 _) (norm_nonneg _)
  · exact hφ.aestronglyMeasurable.smul
      ((continuous_dX f).comp (Continuous.prodMk_right x)).aestronglyMeasurable
  · refine ae_of_all _ fun u y _ => ?_
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (h1 _ _) (norm_nonneg _)
  · refine ae_of_all _ fun u y _ => ?_
    exact (hasFDerivAt_core f y u).mul_const (φ u)

lemma integrable_core_deriv (f : SmoothCore) {φ : Vec3 → ℝ} (hφ : Integrable φ volume) (x : Vec3) :
    Integrable (fun u => φ u • dX f x u) volume := by
  obtain ⟨C, _, _, h1⟩ := core_bounds f
  refine (hφ.norm.const_mul C).mono' (hφ.aestronglyMeasurable.smul
      ((continuous_dX f).comp (Continuous.prodMk_right x)).aestronglyMeasurable)
      (ae_of_all _ fun u => ?_)
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right (h1 _ _) (norm_nonneg _)

lemma moment_deriv_apply (f : SmoothCore) {φ : Vec3 → ℝ} (hφ : Integrable φ volume) (x : Vec3)
    (j : Fin 3) : (∫ u, φ u • dX f x u) (Pi.single j 1) =
      ∫ u, gradX (fun y u => f.fn (y, u)) j x u * φ u := by
  rw [ContinuousLinearMap.integral_apply (integrable_core_deriv f hφ x)]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only [gradX_core, _root_.smul_apply, smul_eq_mul]
  ring

lemma integrable_invBasis_M (i : Fin 5) :
    Integrable (fun u => invBasis i u * unitMaxwellian u) volume := by
  refine ((H2.M_poly_integrable 1).const_mul 3).mono'
    ((H2.continuous_invBasis i).mul H2.continuous_M).aestronglyMeasurable (ae_of_all _ fun u => ?_)
  have h1 := H2.invBasis_sq_le i u
  have h0 := H2.normSq3_nn u
  have h2 : |invBasis i u| ≤ 3 * (1 + normSq3 u) := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    nlinarith
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (H2.M_pos u)]
  have := mul_le_mul_of_nonneg_right h2 (H2.M_pos u).le
  linarith

lemma hasFDerivAt_projInvariants (f : SmoothCore) (x v : Vec3) :
    HasFDerivAt (fun y : Vec3 => projInvariants (fun u => f.fn (y, u)) v)
      (∑ i : Fin 5, invBasis i v • ∫ u, (invBasis i u * unitMaxwellian u) • dX f x u) x := by
  simp only [H2.projInvariants_eq]
  refine HasFDerivAt.fun_sum fun i _ => ?_
  exact (hasFDerivAt_moment f (integrable_invBasis_M i) x).mul_const (invBasis i v)

lemma gradX_proj (f : SmoothCore) (j : Fin 3) (x v : Vec3) :
    gradX (projInvariantsXV (fun y u => f.fn (y, u))) j x v =
      projInvariantsXV (gradX (fun y u => f.fn (y, u)) j) x v := by
  rw [gradX_eq_of_hasFDerivAt (h := projInvariantsXV (fun y u => f.fn (y, u)))
    (hasFDerivAt_projInvariants f x v) j]
  change _ = projInvariants _ v
  rw [H2.projInvariants_eq, _root_.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [_root_.smul_apply, moment_deriv_apply f (integrable_invBasis_M i), smul_eq_mul]
  exact mul_comm _ _

lemma gradX_projOrth (f : SmoothCore) (j : Fin 3) (x v : Vec3) :
    gradX (projOrthXV (fun y u => f.fn (y, u))) j x v =
      projOrthXV (gradX (fun y u => f.fn (y, u)) j) x v := by
  have h1 := (hasFDerivAt_core f x v).sub (hasFDerivAt_projInvariants f x v)
  rw [gradX_eq_of_hasFDerivAt (h := projOrthXV (fun y u => f.fn (y, u))) h1 j]
  change _ = gradX (fun y u => f.fn (y, u)) j x v -
    projInvariantsXV (gradX (fun y u => f.fn (y, u)) j) x v
  rw [← gradX_proj, gradX_eq_of_hasFDerivAt (h := projInvariantsXV (fun y u => f.fn (y, u)))
    (hasFDerivAt_projInvariants f x v) j, gradX_core]
  rfl

/-! ### The collision integral -/

/-- The measure `dv_* dσ(ω)`. -/
noncomputable abbrev vsM : Measure (Vec3 × UnitSphere3) :=
  (volume : Measure Vec3).prod sphereMeasure3

lemma sfinite_sphere : SFinite sphereMeasure3 := by
  have := H3.sphere_finite
  infer_instance

/-- Kernel `B(v, v_*, ω) ϖ(v_*)`. -/
noncomputable def kerB (v : Vec3) (q : Vec3 × UnitSphere3) : ℝ :=
  collisionKernelB v q.1 (WithLp.ofLp q.2.1) * halfMaxwellian q.1

lemma kerB_nn (v : Vec3) (q : Vec3 × UnitSphere3) : 0 ≤ kerB v q :=
  mul_nonneg (le_max_left _ _) (H3.halfMaxwellian_nn _)

lemma continuous_sph (v : Vec3) : Continuous (fun q : Vec3 × UnitSphere3 =>
    (((0, v), q) : H3.CollT)) := by fun_prop

lemma continuous_kerB (v : Vec3) : Continuous (kerB v) := by
  have h := (continuous_const (y := (0 : ℝ))).max (H3.continuous_dotω.comp (continuous_sph v))
  exact h.mul (H3.continuous_halfMaxwellian.comp continuous_fst)

lemma integrable_kerB (v : Vec3) : Integrable (kerB v) vsM := by
  have := H3.sphere_finite
  have hJ : Integrable (fun q : Vec3 × UnitSphere3 => H3.absKer ((0, v), q)) vsM := by
    have h := H3.integrable_weightM_mul_halfMaxwellian.mul_prod
      (integrable_const (μ := sphereMeasure3) (1 : ℝ))
    refine (h.const_mul (2 * (weightM v * halfMaxwellian v))).mono'
      (H3.continuous_absKer.comp (continuous_sph v)).aestronglyMeasurable (ae_of_all _ fun q => ?_)
    rw [Real.norm_of_nonneg (H3.absKer_nn _)]
    refine (H3.absKer_le _).trans (le_of_eq ?_)
    simp only [mul_one]
  have hp : 0 < halfMaxwellian v := halfMaxwellian_pos v
  refine (hJ.const_mul (halfMaxwellian v)⁻¹).mono' (continuous_kerB v).aestronglyMeasurable
    (ae_of_all _ fun q => ?_)
  rw [Real.norm_of_nonneg (kerB_nn v q), inv_mul_eq_div, le_div_iff₀ hp]
  have h1 : collisionKernelB v q.1 (WithLp.ofLp q.2.1) ≤
      |dot3 (sub3 v q.1) (WithLp.ofLp q.2.1)| := max_le (abs_nonneg _) (le_abs_self _)
  have h2 := mul_le_mul_of_nonneg_right h1
    (mul_nonneg hp.le (H3.halfMaxwellian_nn q.1))
  calc kerB v q * halfMaxwellian v
      = collisionKernelB v q.1 (WithLp.ofLp q.2.1) * (halfMaxwellian v * halfMaxwellian q.1) := by
        unfold kerB; ring
    _ ≤ _ := h2

lemma continuous_postV (v : Vec3) : Continuous (fun q : Vec3 × UnitSphere3 =>
    postCollisionV v q.1 (WithLp.ofLp q.2.1)) :=
  continuous_snd.comp (continuous_fst.comp (H3.continuous_swapT.comp (continuous_sph v)))

lemma continuous_postVStar (v : Vec3) : Continuous (fun q : Vec3 × UnitSphere3 =>
    postCollisionVStar v q.1 (WithLp.ofLp q.2.1)) :=
  continuous_fst.comp (continuous_snd.comp (H3.continuous_swapT.comp (continuous_sph v)))

/-- For a continuous bounded test the collision integrand is integrable and `B_g h` is a single
integral over `ℝ³ × S²`. -/
lemma adjointPerturb_eq {G C : ℝ} {g h : Vec3 → ℝ} (hg : Measurable g) (hgG : ∀ v, |g v| ≤ G)
    (hh : Continuous h) (hC : ∀ v, |h v| ≤ C) (v : Vec3) :
    Integrable (fun q : Vec3 × UnitSphere3 =>
      kerB v q * (g q.1 * pairDiff h v q.1 (WithLp.ofLp q.2.1))) vsM ∧
    adjointPerturbVel g h v = ∫ q, kerB v q * (g q.1 * pairDiff h v q.1 (WithLp.ofLp q.2.1)) ∂vsM := by
  have := H3.sphere_finite
  have hG : 0 ≤ G := (abs_nonneg _).trans (hgG 0)
  have hpd : Continuous (fun q : Vec3 × UnitSphere3 => pairDiff h v q.1 (WithLp.ofLp q.2.1)) :=
    (((hh.comp (continuous_postV v)).add (hh.comp (continuous_postVStar v))).sub
      continuous_const).sub (hh.comp continuous_fst)
  have hpb : ∀ q : Vec3 × UnitSphere3, |pairDiff h v q.1 (WithLp.ofLp q.2.1)| ≤ 4 * C := fun q => by
    have e1 := abs_le.mp (hC (postCollisionV v q.1 (WithLp.ofLp q.2.1)))
    have e2 := abs_le.mp (hC (postCollisionVStar v q.1 (WithLp.ofLp q.2.1)))
    have e3 := abs_le.mp (hC v)
    have e4 := abs_le.mp (hC q.1)
    unfold pairDiff
    rw [abs_le]
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, e4.1, e4.2]
  have hI : Integrable (fun q : Vec3 × UnitSphere3 =>
      kerB v q * (g q.1 * pairDiff h v q.1 (WithLp.ofLp q.2.1))) vsM := by
    refine ((integrable_kerB v).const_mul (G * (4 * C))).mono'
      ((continuous_kerB v).measurable.mul
        ((hg.comp measurable_fst).mul hpd.measurable)).aestronglyMeasurable (ae_of_all _ fun q => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (kerB_nn v q), mul_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hgG _) (hpb q) (abs_nonneg _) hG) (kerB_nn v q)
  refine ⟨hI, ?_⟩
  rw [integral_prod _ hI]
  unfold adjointPerturbVel kerB
  simp only [mul_assoc]

lemma abs_le_of_weight4 {G a : ℝ} {v : Vec3} (h : (1 + norm3 v) ^ 4 * |a| ≤ G) : |a| ≤ G := by
  have h1 : (1 : ℝ) ≤ (1 + norm3 v) ^ 4 :=
    one_le_pow₀ (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  exact (le_mul_of_one_le_left (abs_nonneg a) h1).trans h

/-- A functional on `ℝ³` in terms of its values on the basis. -/
lemma clm_eq_sum (L : Vec3 →L[ℝ] ℝ) :
    L = ∑ j : Fin 3, L (Pi.single j 1) • (ContinuousLinearMap.proj j : Vec3 →L[ℝ] ℝ) := by
  ext y
  have hv : y = ∑ j : Fin 3, y j • (Pi.single j (1 : ℝ) : Vec3) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum, _root_.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, _root_.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
  rfl

lemma norm_proj_le (j : Fin 3) : ‖(ContinuousLinearMap.proj j : Vec3 →L[ℝ] ℝ)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
  rw [one_mul]
  exact norm_le_pi_norm y j

/-- The pair difference of `∇_x f`. -/
noncomputable def pdX (f : SmoothCore) (x v : Vec3) (q : Vec3 × UnitSphere3) : Vec3 →L[ℝ] ℝ :=
  dX f x (postCollisionV v q.1 (WithLp.ofLp q.2.1)) +
    dX f x (postCollisionVStar v q.1 (WithLp.ofLp q.2.1)) - dX f x v - dX f x q.1

theorem gradX_adjointPerturb {G : ℝ} (hG : 0 ≤ G) (g : Vec3 → Vec3 → ℝ)
    (hgContDiff : ∀ v : Vec3, ContDiff ℝ 1 (fun x : Vec3 => g x v))
    (hgMeas : Measurable (Function.uncurry g))
    (hgGradMeas : ∀ j : Fin 3, Measurable (Function.uncurry (gradX g j)))
    (hgG : ∀ x v : Vec3, |g x v| ≤ G) (hgG' : ∀ j : Fin 3, ∀ x v : Vec3, |gradX g j x v| ≤ G)
    (f : SmoothCore) (j : Fin 3) (x v : Vec3) :
    gradX (adjointPerturbXV g (fun y u => f.fn (y, u))) j x v =
      adjointPerturbXV (gradX g j) (fun y u => f.fn (y, u)) x v +
      adjointPerturbXV g (gradX (fun y u => f.fn (y, u)) j) x v := by
  obtain ⟨C, hC, h0, h1⟩ := core_bounds f
  have hgx : ∀ y, Measurable (g y) := fun y => hgMeas.comp measurable_prodMk_left
  have hgjx : ∀ j y, Measurable (gradX g j y) := fun j y =>
    (hgGradMeas j).comp measurable_prodMk_left
  have hfc : ∀ y, Continuous (fun u => f.fn (y, u)) := fun y =>
    f.contDiff.continuous.comp (Continuous.prodMk_right y)
  have hdc : ∀ y, Continuous (fun u => dX f y u) := fun y =>
    (continuous_dX f).comp (Continuous.prodMk_right y)
  have hA := fun y => adjointPerturb_eq (hgx y) (hgG y) (hfc y) (fun u => h0 (y, u)) v
  -- the derivative of `g` in `x`
  let Dg : Vec3 → Vec3 → Vec3 →L[ℝ] ℝ := fun y w => fderiv ℝ (fun z => g z w) y
  have hDg : ∀ y w, HasFDerivAt (fun z => g z w) (Dg y w) y := fun y w =>
    ((hgContDiff w).differentiable (by simp) y).hasFDerivAt
  have hDgs : ∀ y w, Dg y w =
      ∑ j : Fin 3, gradX g j y w • (ContinuousLinearMap.proj j : Vec3 →L[ℝ] ℝ) := fun y w =>
    clm_eq_sum (Dg y w)
  have hDgn : ∀ y w, ‖Dg y w‖ ≤ 3 * G := fun y w => by
    rw [hDgs]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j : Fin 3, ‖gradX g j y w • (ContinuousLinearMap.proj j : Vec3 →L[ℝ] ℝ)‖
        ≤ ∑ _j : Fin 3, G := Finset.sum_le_sum fun j _ => by
          rw [norm_smul]
          exact (mul_le_mul (hgG' j y w) (norm_proj_le j) (norm_nonneg _) hG).trans (mul_one G).le
      _ = 3 * G := by simp
  have hDgm : ∀ y, Measurable (Dg y) := fun y => by
    have : Dg y = fun w => ∑ j : Fin 3, gradX g j y w •
      (ContinuousLinearMap.proj j : Vec3 →L[ℝ] ℝ) := funext (hDgs y)
    rw [this]
    exact Finset.measurable_sum _ fun j _ => (hgjx j y).smul_const _
  let pd : Vec3 → Vec3 × UnitSphere3 → ℝ := fun y q =>
    pairDiff (fun u => f.fn (y, u)) v q.1 (WithLp.ofLp q.2.1)
  have hpdb : ∀ y q, |pd y q| ≤ 4 * C := fun y q => by
    have e1 := abs_le.mp (h0 (y, postCollisionV v q.1 (WithLp.ofLp q.2.1)))
    have e2 := abs_le.mp (h0 (y, postCollisionVStar v q.1 (WithLp.ofLp q.2.1)))
    have e3 := abs_le.mp (h0 (y, v))
    have e4 := abs_le.mp (h0 (y, q.1))
    simp only [pd, pairDiff]
    rw [abs_le]
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, e4.1, e4.2]
  have hpdc : ∀ y, Continuous (pd y) := fun y =>
    ((((hfc y).comp (continuous_postV v)).add ((hfc y).comp (continuous_postVStar v))).sub
      continuous_const).sub ((hfc y).comp continuous_fst)
  have hpdXc : ∀ y, Continuous (pdX f y v) := fun y =>
    ((((hdc y).comp (continuous_postV v)).add ((hdc y).comp (continuous_postVStar v))).sub
      continuous_const).sub ((hdc y).comp continuous_fst)
  have hpdXb : ∀ y q, ‖pdX f y v q‖ ≤ 4 * C := fun y q => by
    unfold pdX
    refine (norm_sub_le _ _).trans ?_
    have e1 := norm_sub_le (dX f y (postCollisionV v q.1 (WithLp.ofLp q.2.1)) +
      dX f y (postCollisionVStar v q.1 (WithLp.ofLp q.2.1))) (dX f y v)
    have e2 := norm_add_le (dX f y (postCollisionV v q.1 (WithLp.ofLp q.2.1)))
      (dX f y (postCollisionVStar v q.1 (WithLp.ofLp q.2.1)))
    linarith [h1 y (postCollisionV v q.1 (WithLp.ofLp q.2.1)),
      h1 y (postCollisionVStar v q.1 (WithLp.ofLp q.2.1)), h1 y v, h1 y q.1]
  have hpdD : ∀ y q, HasFDerivAt (fun z => pd z q) (pdX f y v q) y := fun y q =>
    (((hasFDerivAt_core f y _).add (hasFDerivAt_core f y _)).sub (hasFDerivAt_core f y _)).sub
      (hasFDerivAt_core f y _)
  let F' : Vec3 → Vec3 × UnitSphere3 → Vec3 →L[ℝ] ℝ := fun y q =>
    kerB v q • (g y q.1 • pdX f y v q + pd y q • Dg y q.1)
  have hF'm : ∀ y, AEStronglyMeasurable (F' y) vsM := fun y =>
    ((continuous_kerB v).measurable.smul
      ((((hgx y).comp measurable_fst).smul (hpdXc y).measurable).add
        ((hpdc y).measurable.smul ((hDgm y).comp measurable_fst)))).aestronglyMeasurable
  have hF'b : ∀ y q, ‖F' y q‖ ≤ (16 * G * C) * kerB v q := fun y q => by
    simp only [F']
    rw [norm_smul, Real.norm_of_nonneg (kerB_nn v q), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (kerB_nn v q)
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul]
    have e1 := mul_le_mul (hgG y q.1) (hpdXb y q) (norm_nonneg _) hG
    have e2 := mul_le_mul (hpdb y q) (hDgn y q.1) (norm_nonneg _) (by positivity)
    simp only [Real.norm_eq_abs]
    linarith
  have hmain : HasFDerivAt (fun y => adjointPerturbVel (g y) (fun u => f.fn (y, u)) v)
      (∫ q, F' x q ∂vsM) x := by
    have e : (fun y => adjointPerturbVel (g y) (fun u => f.fn (y, u)) v) =
        fun y => ∫ q, kerB v q * (g y q.1 * pd y q) ∂vsM := funext fun y => (hA y).2
    rw [e]
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun y q => kerB v q * (g y q.1 * pd y q)) (F' := F')
      (bound := fun q => (16 * G * C) * kerB v q) Filter.univ_mem
      (Filter.Eventually.of_forall fun y => (hA y).1.aestronglyMeasurable) (hA x).1 (hF'm x)
      (ae_of_all _ fun q y _ => hF'b y q) ((integrable_kerB v).const_mul _)
      (ae_of_all _ fun q y _ => ?_)
    exact ((hDg y q.1).mul (hpdD y q)).const_mul (kerB v q)
  have hF'I : Integrable (F' x) vsM :=
    ((integrable_kerB v).const_mul (16 * G * C)).mono' (hF'm x) (ae_of_all _ (hF'b x))
  rw [gradX_eq_of_hasFDerivAt (h := adjointPerturbXV g (fun y u => f.fn (y, u))) hmain j,
    ContinuousLinearMap.integral_apply hF'I]
  have hgradc : Continuous (fun u => gradX (fun y u => f.fn (y, u)) j x u) :=
    (f.gradX_continuous j).comp (Continuous.prodMk_right x)
  have hgradb : ∀ u, |gradX (fun y u => f.fn (y, u)) j x u| ≤ C := fun u => by
    rw [gradX_core]
    refine ((dX f x u).le_opNorm _).trans ?_
    have : ‖(Pi.single j (1 : ℝ) : Vec3)‖ = 1 := by rw [Pi.norm_single, norm_one]
    rw [this, mul_one]
    exact h1 x u
  have hB1 := adjointPerturb_eq (hgjx j x) (hgG' j x) (hfc x) (fun u => h0 (x, u)) v
  have hB2 := adjointPerturb_eq (hgx x) (hgG x) hgradc hgradb v
  change _ = adjointPerturbVel (gradX g j x) (fun u => f.fn (x, u)) v +
    adjointPerturbVel (g x) (gradX (fun y u => f.fn (y, u)) j x) v
  rw [hB1.2, hB2.2, ← integral_add hB1.1 hB2.1]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  have e1 : Dg x q.1 (Pi.single j 1) = gradX g j x q.1 := rfl
  have e2 : pdX f x v q (Pi.single j 1) =
      pairDiff (gradX (fun y u => f.fn (y, u)) j x) v q.1 (WithLp.ofLp q.2.1) := by
    simp only [pdX, pairDiff, gradX_core]
    rfl
  change kerB v q * (g x q.1 * pdX f x v q (Pi.single j 1) + pd x q * Dg x q.1 (Pi.single j 1)) = _
  rw [e1, e2]
  simp only [pd]
  ring

end HardSphereFluctuations.Lemma62.Operators
