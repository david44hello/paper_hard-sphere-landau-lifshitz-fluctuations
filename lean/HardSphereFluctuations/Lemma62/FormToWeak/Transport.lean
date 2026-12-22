-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.EnergySolution
public import HardSphereFluctuations.Lemma62.AdjointQProjection_Dense
public import HardSphereFluctuations.Lemma62.AdjointQProjection_Deriv
import Mathlib.Tactic

@[expose] public section

/-!
# The free flight of a test function in `L²(W dx dv)`

For `k` in the smooth core the curve `c ↦ k(x - c v, v)` is continuously differentiable into `HW W`, with
derivative `-(v · ∇ₓ k)(x - c v, v)`.
-/

namespace HardSphereFluctuations.Lemma62.FunctionSolutions.FormToWeakAux

open scoped BigOperators ENNReal
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Spaces
open HardSphereFluctuations.Lemma62.Operators HardSphereFluctuations.Lemma62.QProjection

lemma freeTransport_core (k : SmoothCore) (x v : Vec3) :
    freeTransport (fun y u => k.fn (y, u)) x v = dX k x v v := by
  rw [clm_vec_sum (dX k x v) v]
  exact Finset.sum_congr rfl fun j _ => congrArg (v j * ·) (gradX_core k j x v)

lemma continuous_transport (k : SmoothCore) :
    Continuous fun p : Vec3 × Vec3 => dX k p.1 p.2 p.2 :=
  (continuous_dX k).clm_apply continuous_snd

lemma hasCompactSupport_transport (k : SmoothCore) :
    HasCompactSupport fun p : Vec3 × Vec3 => dX k p.1 p.2 p.2 := by
  obtain ⟨R, _, hz⟩ := core_radius k
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Vec3 × Vec3) R) fun p hp => ?_
  rw [mem_closedBall_zero_iff, not_le, Prod.norm_def, lt_max_iff] at hp
  rw [(hz p.1 p.2 hp).2, _root_.zero_apply]

section
variable {W : Vec3 → ℝ} (hW : Continuous W) (hpos : ∀ v, 0 < W v)

include hW in
lemma memLp_transport (k : SmoothCore) :
    MemLp (fun p : Vec3 × Vec3 => dX k p.1 p.2 p.2) 2 (phaseMeasureW W) := by
  have : IsFiniteMeasureOnCompacts (phaseMeasureW W) := isFiniteMeasureOnCompacts_phaseMeasureW W hW
  exact (continuous_transport k).memLp_of_hasCompactSupport (hasCompactSupport_transport k)

/-- The class of `v · ∇ₓ k`. -/
noncomputable def trL (k : SmoothCore) : HW W := (memLp_transport hW k).toLp _

include hpos in
lemma trL_coe (k : SmoothCore) :
    (trL hW k : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => dX k p.1 p.2 p.2 :=
  ae_of_phW hW hpos (memLp_transport hW k).coeFn_toLp

include hpos in
/-- Representatives of a sheared class. -/
lemma shL_coe_of (c : ℝ) {u : HW W} {U : Vec3 × Vec3 → ℝ}
    (hU : (u : Vec3 × Vec3 → ℝ) =ᵐ[phM] U) :
    (shL hW c u : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => U (p.1 - c • p.2, p.2) := by
  filter_upwards [ae_of_phW hW hpos (shL_coe hW c u),
    (mp_shF_phM c).quasiMeasurePreserving.ae hU] with p h1 h2
  exact h1.trans h2

lemma norm_shear_le {c c₀ : ℝ} (hc : c ∈ Metric.ball c₀ 1) (p : Vec3 × Vec3) :
    ‖p.1‖ ≤ ‖p.1 - c • p.2‖ + (|c₀| + 1) * ‖p.2‖ := by
  have h1 : |c| ≤ |c₀| + 1 := by
    have h3 : |c - c₀| < 1 := by simpa [Real.dist_eq] using hc
    have h4 := abs_sub_abs_le_abs_sub c c₀
    linarith
  have h2 : ‖p.1‖ ≤ ‖p.1 - c • p.2‖ + ‖c • p.2‖ := by
    have := norm_add_le (p.1 - c • p.2) (c • p.2)
    rwa [sub_add_cancel] at this
  rw [norm_smul, Real.norm_eq_abs] at h2
  have h5 := mul_le_mul_of_nonneg_right h1 (norm_nonneg p.2)
  linarith

include hpos in
/-- The free flight of `k` is differentiable into `HW W`. -/
lemma shear_hasDerivAt (k : SmoothCore) (c₀ : ℝ) :
    HasDerivAt (fun c : ℝ => shL hW c (c0 hW (sE W hW k))) (-shL hW c₀ (trL hW k)) c₀ := by
  obtain ⟨C, hC, _, hb⟩ := core_bounds k
  obtain ⟨R, hR, hz⟩ := core_radius k
  refine hasDerivAt_HW hW hpos (Φ := fun c p => k.fn (p.1 - c • p.2, p.2))
    (Φ' := fun c p => -dX k (p.1 - c • p.2) p.2 p.2)
    (b := Set.indicator (Metric.closedBall (0 : Vec3 × Vec3) (R + (|c₀| + 1) * R)) (fun _ => C * R))
    (fun c => shL_coe_of hW hpos c (c0_sE hW hpos k)) ?_ (fun c _ p => ?_) (fun c hc p => ?_)
    (int_box hW _ _)
  · rw [← (shL hW c₀).map_neg]
    have h : ((-trL hW k : HW W) : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => -dX k p.1 p.2 p.2 := by
      filter_upwards [ae_of_phW hW hpos (Lp.coeFn_neg (trL hW k)), trL_coe hW hpos k] with p h1 h2
      rw [h1, Pi.neg_apply, h2]
    exact shL_coe_of hW hpos c₀ h
  · have h1 : HasDerivAt (fun c : ℝ => p.1 - c • p.2) (-p.2) c := by
      simpa using ((hasDerivAt_id c).smul_const p.2).const_sub p.1
    have h2 := (hasFDerivAt_core k (p.1 - c • p.2) p.2).comp_hasDerivAt c h1
    rw [(dX k (p.1 - c • p.2) p.2).map_neg] at h2
    exact h2
  · have hK : 0 ≤ C * R := mul_nonneg hC hR
    by_cases h0 : R < ‖p.1 - c • p.2‖ ∨ R < ‖p.2‖
    · rw [(hz _ _ h0).2]
      simpa using Set.indicator_nonneg (s := Metric.closedBall (0 : Vec3 × Vec3) (R + (|c₀| + 1) * R))
        (f := fun _ => C * R) (fun _ _ => hK) p
    · rw [not_or, not_lt, not_lt] at h0
      have h1 := norm_shear_le hc p
      have h2 : (|c₀| + 1) * ‖p.2‖ ≤ (|c₀| + 1) * R :=
        mul_le_mul_of_nonneg_left h0.2 (by positivity)
      have h3 : 0 ≤ (|c₀| + 1) * R := by positivity
      have hp : p ∈ Metric.closedBall (0 : Vec3 × Vec3) (R + (|c₀| + 1) * R) := by
        rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
        constructor <;> linarith [h0.1, h0.2]
      rw [Set.indicator_of_mem hp, abs_neg]
      refine ((dX k (p.1 - c • p.2) p.2).le_opNorm p.2).trans ?_
      exact mul_le_mul (hb _ _) h0.2 (norm_nonneg _) hC

include hpos in
/-- The free flight with speed `κ⁻¹`. -/
lemma flight_hasDerivAt (k : SmoothCore) (κ r : ℝ) :
    HasDerivAt (fun r : ℝ => shL hW (r / κ) (c0 hW (sE W hW k)))
      (-(κ⁻¹ • shL hW (r / κ) (trL hW k))) r := by
  have h1 : HasDerivAt (fun r : ℝ => r / κ) κ⁻¹ r := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id r).mul_const κ⁻¹
  have h2 := (shear_hasDerivAt hW hpos k (r / κ)).scomp r h1
  rw [smul_neg] at h2
  exact h2

lemma flight_deriv_continuous (k : SmoothCore) (κ : ℝ) :
    Continuous fun r : ℝ => -(κ⁻¹ • shL hW (r / κ) (trL hW k)) :=
  (((shL_continuous hW (trL hW k)).comp (continuous_id.div_const κ)).const_smul κ⁻¹).neg

end

/-! ### The test function `M⁻¹ φ` -/

lemma contDiff_unitMaxwellian : ContDiff ℝ 1 unitMaxwellian := by
  unfold unitMaxwellian normSq3 dot3
  fun_prop

/-- A test function as an element of the smooth core. -/
noncomputable def testCore {φ : Vec3 → Vec3 → ℝ} (hφ : IsTestFunction φ) : SmoothCore where
  fn := Function.uncurry φ
  contDiff := hφ.1
  compactSupport := hφ.2

/-- `M⁻¹ φ` in the smooth core. -/
noncomputable def divCore {φ : Vec3 → Vec3 → ℝ} (hφ : IsTestFunction φ) : SmoothCore where
  fn := fun p => (unitMaxwellian p.2)⁻¹ * φ p.1 p.2
  contDiff := ((contDiff_unitMaxwellian.comp contDiff_snd).inv fun p =>
    (unitMaxwellian_pos p.2).ne').mul hφ.1
  compactSupport := hφ.2.mul_left

lemma transport_divCore {φ : Vec3 → Vec3 → ℝ} (hφ : IsTestFunction φ) (x v : Vec3) :
    dX (divCore hφ) x v v = (unitMaxwellian v)⁻¹ * freeTransport φ x v := by
  have h1 := freeTransport_core (testCore hφ) x v
  have h2 : dX (divCore hφ) x v = (unitMaxwellian v)⁻¹ • dX (testCore hφ) x v :=
    (hasFDerivAt_core (divCore hφ) x v).unique
      ((hasFDerivAt_core (testCore hφ) x v).const_mul (unitMaxwellian v)⁻¹)
  rw [h2]
  exact congrArg ((unitMaxwellian v)⁻¹ * ·) h1.symm

end HardSphereFluctuations.Lemma62.FunctionSolutions.FormToWeakAux
