-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Fluctuation.FluidFeatures
public import HardSphereFluctuations.Proofs.Fluctuation.FluidRest.Solution

@[expose] public section

/-!
# The fluid at rest

For the background at rest the Gaussian solution is the one of Section 7.
-/

namespace HardSphereFluctuations.Proofs.Fluctuation

open scoped BigOperators ENNReal
open MeasureTheory Set

namespace FluidRestAux

section

variable {ν D T : ℝ} {θ p : ℝ → Vec3 → ℝ}

/-- The chosen solution of the backward equations solves them. -/
lemma backwardFluid_rest_spec (hν : 0 < ν) (hD : 0 < D) (hfluid : IsStrongFluidSolution ν D T (fun _ _ => 0) θ p)
    {t : ℝ} (ht : t ∈ Icc 0 T) (f : FluidTest) :
    IsBackwardFluid ν D (fun _ _ => 0) θ t (lerayField f.w) f.φ (backwardFluid ν D (fun _ _ => 0) θ t f) := by
  have h := backward_exists hν hD hfluid ht (lerayField_smooth f)
  rw [backwardFluid, dite_eq_left h]
  exact h.choose_spec

/-- The transforms of the backward solution are the ones of Section 7. -/
lemma backwardFluid_rest_hat (hν : 0 < ν) (hD : 0 < D) (hfluid : IsStrongFluidSolution ν D T (fun _ _ => 0) θ p)
    {t : ℝ} (ht : t ∈ Icc 0 T) (f : FluidTest) {s : ℝ} (hs : s ∈ Icc 0 t) :
    (∀ i : Fin 3, HasHat 4 (fun x => (backwardFluid ν D (fun _ _ => 0) θ t f).w s x i)
      fun k => backwardVelHat D ν θ t f s k i) ∧
    HasHat 4 ((backwardFluid ν D (fun _ _ => 0) θ t f).φ s) (fourierTransform3D (backwardTemp D t f.φ s)) := by
  have hz := backwardFluid_rest_spec hν hD hfluid ht f
  have hθ : IsSobolevCurve t θ := fun n => by
    obtain ⟨U, hU, he⟩ := hfluid.sobolev_temperature n
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    exact ⟨U, hU.mono hsub, fun r hr => he r (hsub hr)⟩
  exact ⟨fun i => vel_hasHat hν hD hθ f hz i hs, temp_hasHat hD hz f.temp.integrable hs⟩

end

end FluidRestAux

open FluidRestAux in
/-- For the background at rest the covariance is the one of Section 7, written there with Fourier transforms. -/
theorem fluidCov_rest_proof {ν D T : ℝ} (hν : 0 < ν) (hD : 0 < D) {θ p : ℝ → Vec3 → ℝ}
    (hfluid : IsStrongFluidSolution ν D T (fun _ _ => 0) θ p) {q q' : ℝ × FluidTest} (hq : q.1 ∈ Icc 0 T)
    (hq' : q'.1 ∈ Icc 0 T) :
    fluidCov ν D (fun _ _ => 0) θ q q' = restFluidCov D ν θ q q' := by
  have h0 : (0 : ℝ) ∈ Icc 0 q.1 := ⟨le_rfl, hq.1⟩
  have h0' : (0 : ℝ) ∈ Icc 0 q'.1 := ⟨le_rfl, hq'.1⟩
  obtain ⟨hw, hφ⟩ := backwardFluid_rest_hat hν hD hfluid hq q.2 h0
  obtain ⟨hw', hφ'⟩ := backwardFluid_rest_hat hν hD hfluid hq' q'.2 h0'
  rw [fluidCov, restFluidCov]
  congr 1
  · exact initial_sameIntegral hw hw' hφ hφ'
  · refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    have h1 : s ∈ Icc 0 q.1 := ⟨hs.1.le, (hs.2.trans_le (min_le_left _ _)).le⟩
    have h1' : s ∈ Icc 0 q'.1 := ⟨hs.1.le, (hs.2.trans_le (min_le_right _ _)).le⟩
    obtain ⟨kw, kφ⟩ := backwardFluid_rest_hat hν hD hfluid hq q.2 h1
    obtain ⟨kw', kφ'⟩ := backwardFluid_rest_hat hν hD hfluid hq' q'.2 h1'
    exact noise_sameIntegral ν D s kw kw' kφ kφ'

end HardSphereFluctuations.Proofs.Fluctuation
