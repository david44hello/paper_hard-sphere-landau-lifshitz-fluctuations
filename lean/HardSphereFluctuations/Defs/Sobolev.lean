-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.CoreSpaces
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

@[expose] public section

/-!
# The Sobolev space `H^s(ℝ³)` of real functions

An element of `Hs s` is a function `φ ∈ L²(ℝ³; ℂ)` with `φ(-k) = conj φ(k)`. It stands for the real function
`f` whose unitary Fourier transform is `f̂(k) = (1 + |k|²)^{-s/2} φ(k)`. The norm of `φ` in `L²` is the
norm `‖(1 - Δ)^{s/2} f‖_{L²}`. For `s ≥ 2` the transform `f̂` is integrable, and `Hs.eval` gives the
continuous function `f` itself at every point.
-/

namespace HardSphereFluctuations

open MeasureTheory

/-- The functions `φ ∈ L²(ℝ³; ℂ)` with `φ(-k) = conj φ(k)`: the Fourier transforms of real functions. -/
noncomputable def hermitianL2 : Submodule ℝ (Lp ℂ 2 (volume : Measure Vec3)) where
  carrier := {φ | ∀ᵐ k : Vec3, φ (-k) = starRingEnd ℂ (φ k)}
  zero_mem' := by
    have h := Lp.coeFn_zero ℂ 2 (volume : Measure Vec3)
    have h' := (Measure.measurePreserving_neg (volume : Measure Vec3)).quasiMeasurePreserving.ae h
    filter_upwards [h, h'] with k h1 h2
    rw [h1, h2]; simp
  add_mem' := by
    intro φ ψ hφ hψ
    have h := Lp.coeFn_add φ ψ
    have h' := (Measure.measurePreserving_neg (volume : Measure Vec3)).quasiMeasurePreserving.ae h
    change ∀ᵐ k : Vec3, (φ + ψ) (-k) = starRingEnd ℂ ((φ + ψ) k)
    filter_upwards [h, h', hφ, hψ] with k h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, Pi.add_apply, h3, h4, map_add]
  smul_mem' := by
    intro c φ hφ
    have h := Lp.coeFn_smul c φ
    have h' := (Measure.measurePreserving_neg (volume : Measure Vec3)).quasiMeasurePreserving.ae h
    change ∀ᵐ k : Vec3, (c • φ) (-k) = starRingEnd ℂ ((c • φ) k)
    filter_upwards [h, h', hφ] with k h1 h2 h3
    rw [h1, h2, Pi.smul_apply, Pi.smul_apply, h3]
    simp

/-- The Sobolev space `H^s(ℝ³)` of real functions, a real Hilbert space. -/
def Hs (_s : ℕ) : Type := hermitianL2

noncomputable instance (s : ℕ) : NormedAddCommGroup (Hs s) :=
  inferInstanceAs (NormedAddCommGroup hermitianL2)

noncomputable instance (s : ℕ) : InnerProductSpace ℝ (Hs s) :=
  inferInstanceAs (InnerProductSpace ℝ hermitianL2)

/-- The function `φ ∈ L²(ℝ³; ℂ)` that represents an element of `H^s`. -/
noncomputable def Hs.symbol {s : ℕ} (f : Hs s) : Vec3 → ℂ := (Subtype.val f : Lp ℂ 2 (volume : Measure Vec3))

/-- The value at `x` of an element of `H^s(ℝ³)`, by Fourier inversion:
`f(x) = (2π)^{-3/2} ∫ e^{i k·x} (1 + |k|²)^{-s/2} φ(k) dk`. For `s ≥ 2` the integral converges.
The values are meaningful for `s ≥ 2`, and every use has `s ≥ 2` or quantifies over all orders. -/
noncomputable def Hs.eval {s : ℕ} (f : Hs s) (x : Vec3) : ℝ :=
  (2 * Real.pi) ^ (-((3 : ℝ) / 2)) *
    (∫ k : Vec3, Complex.exp (Complex.I * (dot3 k x : ℂ)) *
      (((1 + normSq3 k) ^ (-((s : ℝ) / 2)) : ℝ) : ℂ) * f.symbol k).re

end HardSphereFluctuations
