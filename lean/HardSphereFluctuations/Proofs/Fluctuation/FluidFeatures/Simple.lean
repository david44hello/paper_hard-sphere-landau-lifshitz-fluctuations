-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Fluctuation.FluidFeatures.Pairs

@[expose] public section

/-!
# The covariance of the noises for solenoidal tests

The traces vanish, and the product of `∇w` with the transposed gradient integrates to zero.
-/

namespace HardSphereFluctuations.Proofs.Fluctuation.FluidFeaturesAux

open scoped BigOperators ENNReal
open MeasureTheory Set

/-- `ν ∇w : ∇w' + (D / c) ∇φ · ∇φ'`. -/
noncomputable def simpleNoise (ν D : ℝ) (z z' : BackwardPair) (r : ℝ) (x : Vec3) : ℝ :=
  ν * ∑ i : Fin 3, dot3 (gradScalar3D (fun y => z.w r y i) x) (gradScalar3D (fun y => z'.w r y i) x) +
    D / thermalHeatCapacity * dot3 (gradScalar3D (z.φ r) x) (gradScalar3D (z'.φ r) x)

lemma fluxNoise_eq_simple (ν D : ℝ) (z z' : BackwardPair) (r : ℝ) (x : Vec3)
    (hd : ∑ i : Fin 3, gradScalar3D (fun y => z.w r y i) x i = 0) :
    fluxNoiseIntegrand ν D z z' r x = 2 * simpleNoise ν D z z' r x +
      2 * ν * ∑ i : Fin 3, ∑ j : Fin 3,
        gradScalar3D (fun y => z.w r y i) x j * gradScalar3D (fun y => z'.w r y j) x i := by
  have h := noiseForm_eq ν D (gradW z r x) (gradT z r x) (gradW z' r x) (gradT z' r x)
  have h0 : ∑ i : Fin 3, gradW z r x i i = 0 := hd
  rw [h0, zero_mul, mul_zero, sub_zero] at h
  refine (show fluxNoiseIntegrand ν D z z' r x = _ from h).trans ?_
  unfold simpleNoise gradW gradT dot3
  ring

theorem integral_fluxNoise_eq {t s : ℝ} {z z' : BackwardPair} (h : PairCurve t z) (h' : PairCurve s z') {r : ℝ}
    (hr : r ∈ Icc 0 t) (hr' : r ∈ Icc 0 s) (hd : ∀ x, ∑ i : Fin 3, gradScalar3D (fun y => z.w r y i) x i = 0)
    (hd' : ∀ x, ∑ i : Fin 3, gradScalar3D (fun y => z'.w r y i) x i = 0) (ν D : ℝ) :
    ∫ x : Vec3, fluxNoiseIntegrand ν D z z' r x = 2 * ∫ x : Vec3, simpleNoise ν D z z' r x := by
  have hw := fun i => curve_smooth (h.w i) hr
  have hw' := fun i => curve_smooth (h'.w i) hr'
  have hφ := curve_smooth h.φ hr
  have hφ' := curve_smooth h'.φ hr'
  have i1 : Integrable (fun x : Vec3 => simpleNoise ν D z z' r x) := by
    unfold simpleNoise dot3
    exact ((integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      ((hw i).grad j).integrable_mul ((hw' i).grad j)).const_mul ν).add
        ((integrable_finsetSum _ fun j _ => (hφ.grad j).integrable_mul (hφ'.grad j)).const_mul _)
  have i2 : Integrable (fun x : Vec3 => ∑ i : Fin 3, ∑ j : Fin 3,
      gradScalar3D (fun y => z.w r y i) x j * gradScalar3D (fun y => z'.w r y j) x i) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      ((hw i).grad j).integrable_mul ((hw' j).grad i)
  simp only [fun x => fluxNoise_eq_simple ν D z z' r x (hd x)]
  rw [integral_add (i1.const_mul 2) (i2.const_mul (2 * ν)), integral_const_mul, integral_const_mul,
    integral_transpose_eq_zero hw hw' hd', mul_zero, add_zero]

end HardSphereFluctuations.Proofs.Fluctuation.FluidFeaturesAux
