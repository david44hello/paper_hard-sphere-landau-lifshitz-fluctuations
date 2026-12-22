-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.BulkField.Features
public import HardSphereFluctuations.Proofs.BulkField.Growth.GaussClosure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The heat response of a stationary velocity

The inner products of a stationary velocity `U` are those of the concrete field `velG`. So the heat
integral of `U` exists, lies in the closed Gaussian span of `U`, and has the covariance of the
concrete heat integral.
-/

namespace HardSphereFluctuations.Proofs.BulkField.Growth

open scoped BigOperators NNReal
open MeasureTheory ProbabilityTheory Filter Topology Set
open HardSphereFluctuations.Proofs.BulkVelHeat

lemma velG_eq_iso8 {ν : ℝ} (hν : 0 < ν) {w : Vec3 → Vec3} (hw : AdmissibleVecProbe w) (s : ℝ) :
    velG ν w s = iso8 (velFeature8 ν hν w hw s) := by
  unfold velG
  exact dite_eq_left ⟨hν, hw⟩

/-- The concrete velocity tested with the heat kernel of age `r`. -/
lemma velG_heatKernel_eq {D ν : ℝ} (hD : 0 < D) (hν : 0 < ν) (g : Vec3) (t : ℝ) {r : ℝ}
    (hr : 0 < r) :
    velG ν (fun x a => heatKernel3D (D * r) x * g a) (t - r) =
      if hr : 0 < r then
        iso8 (velFeature8 ν hν (heatGradProbe (D * r) g)
          (heatGradProbe_admissible (mul_pos hD hr) g) (t - r))
      else 0 := by
  rw [dite_eq_left hr]
  exact velG_eq_iso8 hν (heatGradProbe_admissible (mul_pos hD hr) g) (t - r)

/-- The heat integral of the concrete velocity exists, for every gradient and every time. -/
lemma velG_heat_integrableOn {D ν : ℝ} (hD : 0 < D) (hν : 0 < ν) (g : Vec3) (t : ℝ) :
    IntegrableOn (fun r : ℝ => velG ν (fun x a => heatKernel3D (D * r) x * g a) (t - r))
      (Ioo (0 : ℝ) t) := by
  have h : IntegrableOn (fun r : ℝ => iso8 (if hr : 0 < r then
      velFeature8 ν hν (heatGradProbe (D * r) g) (heatGradProbe_admissible (mul_pos hD hr) g) (t - r)
      else 0)) (Ioo (0 : ℝ) t) :=
    iso8.integrable_comp (velFeature8_heatGrad_integrableOn (g := g) hD hν t)
  refine h.congr_fun (fun r hr => ?_) measurableSet_Ioo
  dsimp only
  rw [velG_heatKernel_eq hD hν g t hr.1, dite_eq_left hr.1, dite_eq_left hr.1]

/-- The heat integral of the concrete velocity is the response feature of the library. -/
lemma velG_heat_integral {D ν : ℝ} (hD : 0 < D) (hν : 0 < ν) {g : Vec3} (hg : normSq3 g ≠ 0)
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ r in Ioo (0 : ℝ) t, velG ν (fun x a => heatKernel3D (D * r) x * g a) (t - r)) =
      iso8 (respFeature8 D ν g hD hν hg t) := by
  rw [← (iso8_vel_heatGrad_integral_eq_resp hD hν hg ht).2]
  exact setIntegral_congr_fun measurableSet_Ioo fun r hr => velG_heatKernel_eq hD hν g t hr.1

lemma velG_heat_continuousOn {D ν : ℝ} (hD : 0 < D) (hν : 0 < ν) (g : Vec3) (t : ℝ) :
    ContinuousOn (fun r : ℝ => velG ν (fun x a => heatKernel3D (D * r) x * g a) (t - r))
      (Ioi (0 : ℝ)) := by
  have h := iso8.continuous.comp_continuousOn (velFeature8_heatGrad_continuousOn (g := g) hD hν t)
  refine h.congr fun r hr => ?_
  have hr0 : 0 < r := hr
  rw [velG_heatKernel_eq hD hν g t hr0, dite_eq_left hr0]
  simp only [Function.comp_apply, dite_eq_left hr0]

section Stationary

variable {ν : ℝ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {U : ℝ → (Vec3 → Vec3) → Lp ℝ 2 μ}

/-- A stationary velocity has the inner products of the concrete one. -/
lemma stationaryVelocity_inner (hν : 0 < ν) (hU : IsStationaryVelocity ν μ U) {w w' : Vec3 → Vec3}
    (hw : AdmissibleVecProbe w) (hw' : AdmissibleVecProbe w') (s s' : ℝ) :
    inner ℝ (U s w) (U s' w') = inner ℝ (velG ν w s) (velG ν w' s') := by
  rw [velG_inner hν hw hw']
  refine gaussianFamily_inner_eq (F := fun p : ℝ × (Vec3 → Vec3) => U p.1 p.2) hU
    (p := (s, w)) (q := (s', w')) hw hw' ?_
  dsimp only
  rw [← velG_inner hν hw hw', ← velG_inner hν hw' hw, real_inner_comm]

lemma stationaryVelocity_norm (hν : 0 < ν) (hU : IsStationaryVelocity ν μ U) {w : Vec3 → Vec3}
    (hw : AdmissibleVecProbe w) (s : ℝ) : ‖U s w‖ = ‖velG ν w s‖ := by
  have h := stationaryVelocity_inner hν hU hw hw s s
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

lemma stationaryVelocity_dist (hν : 0 < ν) (hU : IsStationaryVelocity ν μ U) {w w' : Vec3 → Vec3}
    (hw : AdmissibleVecProbe w) (hw' : AdmissibleVecProbe w') (s s' : ℝ) :
    dist (U s w) (U s' w') = dist (velG ν w s) (velG ν w' s') := by
  rw [dist_eq_norm, dist_eq_norm]
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
  rw [norm_sub_sq_real, norm_sub_sq_real, stationaryVelocity_inner hν hU hw hw',
    stationaryVelocity_norm hν hU hw, stationaryVelocity_norm hν hU hw']

/-- The heat integral of a stationary velocity exists in `L²`. -/
lemma stationaryVelocity_heat_integrableOn {D : ℝ} (hD : 0 < D) (hν : 0 < ν) (g : Vec3)
    (hU : IsStationaryVelocity ν μ U) (t : ℝ) :
    IntegrableOn (fun r : ℝ => U (t - r) (fun x a => heatKernel3D (D * r) x * g a))
      (Ioo (0 : ℝ) t) := by
  have hadm : ∀ r : ℝ, 0 < r → AdmissibleVecProbe (fun x a => heatKernel3D (D * r) x * g a) :=
    fun r hr => heatGradProbe_admissible (mul_pos hD hr) g
  have hcont : ContinuousOn (fun r : ℝ => U (t - r) (fun x a => heatKernel3D (D * r) x * g a))
      (Ioi (0 : ℝ)) := by
    have h := velG_heat_continuousOn hD hν g t
    rw [Metric.continuousOn_iff] at h ⊢
    intro b hb ε hε
    obtain ⟨δ, hδ, hb'⟩ := h b hb ε hε
    refine ⟨δ, hδ, fun a ha hab => ?_⟩
    rw [stationaryVelocity_dist hν hU (hadm a ha) (hadm b hb)]
    exact hb' a ha hab
  refine Integrable.mono (velG_heat_integrableOn hD hν g t)
    ((hcont.mono fun r hr => hr.1).aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  exact (stationaryVelocity_norm hν hU (hadm r hr.1) _).le

/-- The covariance of the heat integral. -/
lemma stationaryVelocity_heat_inner {D : ℝ} (hD : 0 < D) (hν : 0 < ν) {g : Vec3}
    (hg : normSq3 g ≠ 0) (hU : IsStationaryVelocity ν μ U) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    inner ℝ (∫ r in Ioo (0 : ℝ) t, U (t - r) (fun x a => heatKernel3D (D * r) x * g a))
      (∫ r in Ioo (0 : ℝ) s, U (s - r) (fun x a => heatKernel3D (D * r) x * g a)) =
      bulkTwoTimeCov D ν g t s := by
  have hadm : ∀ r : ℝ, 0 < r → AdmissibleVecProbe (fun x a => heatKernel3D (D * r) x * g a) :=
    fun r hr => heatGradProbe_admissible (mul_pos hD hr) g
  rw [← respFeature8_inner hD hν hg ht hs, ← iso8_inner, ← velG_heat_integral hD hν hg ht,
    ← velG_heat_integral hD hν hg hs,
    inner_integral_integral (velG_heat_integrableOn hD hν g t) (velG_heat_integrableOn hD hν g s),
    inner_integral_integral (stationaryVelocity_heat_integrableOn hD hν g hU t)
      (stationaryVelocity_heat_integrableOn hD hν g hU s)]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  refine setIntegral_congr_fun measurableSet_Ioo fun r' hr' => ?_
  exact stationaryVelocity_inner hν hU (hadm r hr.1) (hadm r' hr'.1) _ _

end Stationary

end HardSphereFluctuations.Proofs.BulkField.Growth
