-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.Background
public import HardSphereFluctuations.Defs.FluctuatingFluid
public import HardSphereFluctuations.Defs.RestFluid
import HardSphereFluctuations.Proofs.Fluctuation.FluidRest

@[expose] public section

/-!
# The gas at rest is a strong solution of the fluid system

For `u = 0` the system (4.2) is the heat equation. The heat flow of a smooth function with compact support is a continuously
differentiable curve in every `H^n(ℝ³)`.
-/

namespace HardSphereFluctuations.Proofs.FluidLimit

open scoped BigOperators ContDiff ENNReal Topology
open MeasureTheory ProbabilityTheory Set Filter

namespace RestAux

/-! ### The initial temperature as a Schwartz function -/

lemma contDiff_scaled {b : Vec3 → ℝ} (hb : IsSmoothScalar3D b) (L : ℝ) :
    ContDiff ℝ ∞ (fun x : Vec3 => L * b (smul3 L⁻¹ x)) := by
  have h1 : ContDiff ℝ ∞ (fun x : Vec3 => L⁻¹ • x) := contDiff_const_smul L⁻¹
  exact contDiff_const.mul (ContDiff.comp hb h1)

lemma hasCompactSupport_scaled {b : Vec3 → ℝ} (hbc : HasCompactSupport b) {L : ℝ} (hL : 0 < L) :
    HasCompactSupport (fun x : Vec3 => L * b (smul3 L⁻¹ x)) :=
  (hbc.comp_smul (inv_ne_zero hL.ne')).mul_left

/-- The function `x ↦ L b(x / L)` as a Schwartz function. -/
lemma exists_schwartz_scaled {b : Vec3 → ℝ} (hb : IsSmoothScalar3D b) (hbc : HasCompactSupport b) {L : ℝ}
    (hL : 0 < L) : ∃ φ : SchwartzMap Vec3 ℝ, (fun x => φ x) = fun x => L * b (smul3 L⁻¹ x) :=
  ⟨(hasCompactSupport_scaled hbc hL).toSchwartzMap (contDiff_scaled hb L), rfl⟩

/-! ### The zero solution -/

lemma gradScalar3D_zero (x : Vec3) (i : Fin 3) : gradScalar3D (fun _ => (0 : ℝ)) x i = 0 := by
  simp [gradScalar3D]

lemma laplacian3D_zero (x : Vec3) : laplacian3D (fun _ => (0 : ℝ)) x = 0 := by
  simp [laplacian3D, gradScalar3D_zero]

lemma dot3_zero (v : Vec3) : dot3 (0 : Vec3) v = 0 := by simp [dot3]

lemma isSobolevCurve_zero (T : ℝ) : IsSobolevCurve T (fun _ _ => (0 : ℝ)) := fun n =>
  ⟨fun _ => 0, contDiffOn_const, fun _ _ x => by
    simpa using Background.SobolevAlgebraAux.eval_smul (0 : ℝ) (0 : Hs n) x⟩

/-- The momentum equation for `u = 0` and `p = 0`. -/
lemma momentum_zero (ν : ℝ) (s : Set ℝ) (t : ℝ) (x : Vec3) (i : Fin 3) :
    HasDerivWithinAt (fun _ : ℝ => (0 : Vec3) i)
      (ν * laplacian3D (fun _ => (0 : Vec3) i) x -
        dot3 (0 : Vec3) (gradScalar3D (fun _ => (0 : Vec3) i) x) - gradScalar3D (fun _ => (0 : ℝ)) x i) s t := by
  have h : ν * laplacian3D (fun _ => (0 : Vec3) i) x -
      dot3 (0 : Vec3) (gradScalar3D (fun _ => (0 : Vec3) i) x) - gradScalar3D (fun _ => (0 : ℝ)) x i = 0 := by
    simp only [Pi.zero_apply]
    rw [laplacian3D_zero, dot3_zero, gradScalar3D_zero]
    ring
  rw [h]
  exact hasDerivWithinAt_const t s _

/-- A solution of the heat equation gives a strong solution at rest. -/
lemma strong_of_heat (ν : ℝ) {D T : ℝ} {θ : ℝ → Vec3 → ℝ} (h0 : ContDiff ℝ ∞ (θ 0)) (hc : HasCompactSupport (θ 0))
    (hθ : IsSobolevCurve T θ)
    (heat : ∀ t ∈ Icc 0 T, ∀ x : Vec3, HasDerivWithinAt (fun r => θ r x) (D * laplacian3D (θ t) x) (Icc 0 T) t) :
    IsStrongFluidSolution ν D T (fun _ _ => 0) θ (fun _ _ => 0) where
  smooth_velocity := contDiff_const
  compact_velocity := HasCompactSupport.zero
  smooth_temperature := h0
  compact_temperature := hc
  sobolev_velocity _ := isSobolevCurve_zero T
  sobolev_temperature := hθ
  sobolev_pressure := isSobolevCurve_zero T
  divergence_free _ _ x := Finset.sum_eq_zero fun i _ => gradScalar3D_zero x i
  momentum t _ x i := momentum_zero ν (Icc 0 T) t x i
  heat t ht x := by
    have h : D * laplacian3D (θ t) x - dot3 (0 : Vec3) (gradScalar3D (θ t) x) = D * laplacian3D (θ t) x := by
      rw [dot3_zero, sub_zero]
    exact (heat t ht x).congr_deriv h.symm

lemma strong_zero (ν D T : ℝ) : IsStrongFluidSolution ν D T (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) :=
  strong_of_heat ν contDiff_const HasCompactSupport.zero (isSobolevCurve_zero T) fun t _ x => by
    rw [laplacian3D_zero, mul_zero]
    exact hasDerivWithinAt_const t _ _

/-! ### Reflection of the time -/

lemma reflect_mapsTo (T : ℝ) : MapsTo (fun r : ℝ => T - r) (Icc 0 T) (Icc 0 T) := fun _ hr =>
  ⟨sub_nonneg.mpr hr.2, sub_le_self _ hr.1⟩

lemma isSobolevCurve_reflect {T : ℝ} {f : ℝ → Vec3 → ℝ} (hf : IsSobolevCurve T f) :
    IsSobolevCurve T (fun r => f (T - r)) := fun n => by
  obtain ⟨U, hU, he⟩ := hf n
  exact ⟨fun r => U (T - r), hU.comp (contDiff_const.sub contDiff_id).contDiffOn (reflect_mapsTo T),
    fun t ht x => he (T - t) (reflect_mapsTo T ht) x⟩

lemma hasDerivWithinAt_reflect {T : ℝ} {f : ℝ → ℝ} {f' t : ℝ}
    (h : HasDerivWithinAt f (-f') (Icc 0 T) (T - t)) :
    HasDerivWithinAt (fun r => f (T - r)) f' (Icc 0 T) t := by
  have h1 : HasDerivWithinAt (fun r : ℝ => T - r) (-1) (Icc 0 T) t :=
    ((hasDerivAt_id t).const_sub T).hasDerivWithinAt
  have h2 := HasDerivWithinAt.comp t h h1 (reflect_mapsTo T)
  rwa [neg_mul_neg, mul_one] at h2

/-! ### The heat flow of a Schwartz function -/

/-- The backward heat equation for a Schwartz test. -/
lemma exists_backward_heat {D T : ℝ} (hD : 0 < D) (hT : 0 < T) (φ : SchwartzMap Vec3 ℝ) :
    ∃ z : ℝ → Vec3 → ℝ, IsSobolevCurve T z ∧ (∀ s ∈ Icc 0 T, z s = heatEvol (D * (T - s)) (fun x => φ x)) ∧
      ∀ s ∈ Icc 0 T, ∀ x : Vec3,
        HasDerivWithinAt (fun r => z r x) (-(D * laplacian3D (z s) x)) (Icc 0 T) s := by
  have hz := Fluctuation.FluidRestAux.backwardFluid_rest_spec one_pos hD (strong_zero 1 D T)
    ⟨hT.le, le_rfl⟩ (FluidTest.ofTemp φ)
  refine ⟨_, hz.sobolev_φ, fun s hs => Fluctuation.FluidRestAux.temp_eq hD hz hs, fun s hs x => ?_⟩
  have h := hz.temperature s hs x
  have h0 : dot3 (0 : Vec3) (gradScalar3D
      ((backwardFluid 1 D (fun _ _ => 0) (fun _ _ => 0) T (FluidTest.ofTemp φ)).φ s) x) = 0 := dot3_zero _
  rwa [h0, add_zero] at h

lemma heatEvol_reflect {D T : ℝ} {φ : Vec3 → ℝ} {z : ℝ → Vec3 → ℝ}
    (hz : ∀ s ∈ Icc 0 T, z s = heatEvol (D * (T - s)) φ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    z (T - t) = heatEvol (D * t) φ := by
  rw [hz _ (reflect_mapsTo T ht), sub_sub_cancel]

/-- The heat flow of a Schwartz function is a curve in every `H^n(ℝ³)` and solves the heat equation up to `t = 0`. -/
theorem heatEvol_solves {D T : ℝ} (hD : 0 < D) (hT : 0 < T) (φ : SchwartzMap Vec3 ℝ) :
    IsSobolevCurve T (fun t => heatEvol (D * t) (fun x => φ x)) ∧ ∀ t ∈ Icc 0 T, ∀ x : Vec3,
      HasDerivWithinAt (fun r => heatEvol (D * r) (fun x => φ x) x)
        (D * laplacian3D (heatEvol (D * t) (fun x => φ x)) x) (Icc 0 T) t := by
  obtain ⟨z, hz, he, hd⟩ := exists_backward_heat hD hT φ
  refine ⟨fun n => ?_, fun t ht x => ?_⟩
  · obtain ⟨U, hU, hUe⟩ := isSobolevCurve_reflect hz n
    exact ⟨U, hU, fun t ht x => (hUe t ht x).trans (congrFun (heatEvol_reflect he ht) x)⟩
  · have h := hasDerivWithinAt_reflect (f := fun r => z r x) (hd (T - t) (reflect_mapsTo T ht) x)
    rw [heatEvol_reflect he ht] at h
    exact h.congr (fun r hr => (congrFun (heatEvol_reflect he hr) x).symm)
      (congrFun (heatEvol_reflect he ht) x).symm

lemma restTemperature_zero (D : ℝ) (b : Vec3 → ℝ) (L : ℝ) :
    restTemperature D b L 0 = fun x => L * b (smul3 L⁻¹ x) := by
  simp [restTemperature, heatEvol]

end RestAux

/-- `u = 0`, `θ(t) = e^{D t Δ} θ₀` with `θ₀(x) = L b(x / L)` is a strong solution of (4.2). -/
theorem rest_isStrongFluidSolution_proof {ν D : ℝ} (hD : 0 < D) {b : Vec3 → ℝ} (hb : IsSmoothScalar3D b)
    (hbc : HasCompactSupport b) {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    IsStrongFluidSolution ν D T (fun _ _ => 0) (restTemperature D b L) (fun _ _ => 0) := by
  obtain ⟨φ, hφ⟩ := RestAux.exists_schwartz_scaled hb hbc hL
  obtain ⟨hs, hd⟩ := RestAux.heatEvol_solves hD hT φ
  rw [hφ] at hs hd
  refine RestAux.strong_of_heat ν ?_ ?_ hs hd
  · rw [RestAux.restTemperature_zero]
    exact RestAux.contDiff_scaled hb L
  · rw [RestAux.restTemperature_zero]
    exact RestAux.hasCompactSupport_scaled hbc hL

/-- For this background the covariance of Theorem 6.1 is the covariance with which Section 7 starts. -/
theorem rest_fluidCov_proof {ν D : ℝ} (hν : 0 < ν) (hD : 0 < D) {b : Vec3 → ℝ} (hb : IsSmoothScalar3D b)
    (hbc : HasCompactSupport b) {L T : ℝ} (hL : 0 < L) (hT : 0 < T) {q q' : ℝ × FluidTest} (hq : q.1 ∈ Icc 0 T)
    (hq' : q'.1 ∈ Icc 0 T) :
    fluidCov ν D (fun _ _ => 0) (restTemperature D b L) q q' = restFluidCov D ν (restTemperature D b L) q q' :=
  Fluctuation.fluidCov_rest_proof hν hD (rest_isStrongFluidSolution_proof hD hb hbc hL hT) hq hq'

end HardSphereFluctuations.Proofs.FluidLimit
