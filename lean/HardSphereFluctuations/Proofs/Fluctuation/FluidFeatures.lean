-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Fluctuation.Hermite
public import HardSphereFluctuations.Proofs.Fluctuation.StrongError
import HardSphereFluctuations.Proofs.Fluctuation.FluidFeatures.Evolution
import HardSphereFluctuations.Proofs.Fluctuation.FluidFeatures.Simple

@[expose] public section

/-!
# The features of the fluctuating fluid

The covariance of the Gaussian solution is the inner product of the features, by the limit bracket (6.18). The bounds
of the backward equations give the size and the increments. For the ground mode of the temperature the increments have
an independent part of variance `(2 D / c) ‖∇ψ₀‖² (t - s)`, which is the second relation of (6.21).
-/

namespace HardSphereFluctuations.Proofs.Fluctuation

open scoped BigOperators ENNReal
open MeasureTheory Set

/-! ### The ground mode is not constant -/

namespace FluidFeaturesAux

lemma hermiteFn_zero (y : ℝ) :
    hermiteFn 0 y = (Real.sqrt (Real.sqrt Real.pi))⁻¹ * Real.exp (-(y ^ 2) / 2) := by
  simp [hermiteFn]

lemma groundTest_ne : (modeTest groundMode).φ (fun _ => 1) ≠ (modeTest groundMode).φ (fun _ => 0) := by
  have h : ∀ x, (modeTest groundMode).φ x = hermiteFn3 0 x := fun x => by
    change (if (3 : Fin 4) = 3 then hermiteTest 0 else 0 : SchwartzMap Vec3 ℝ) x = _
    rw [ite_eq_left rfl, hermiteTest_apply]
  have hc : 0 < (Real.sqrt (Real.sqrt Real.pi))⁻¹ := by positivity
  have he : Real.exp (-((1 : ℝ) ^ 2) / 2) < Real.exp (-((0 : ℝ) ^ 2) / 2) := Real.exp_lt_exp.mpr (by norm_num)
  rw [h, h]
  unfold hermiteFn3
  simp only [Pi.zero_apply, hermiteFn_zero, Finset.prod_const]
  refine (pow_lt_pow_left₀ (mul_lt_mul_of_pos_left he hc) (by positivity) ?_).ne
  simp

section

variable {ν D T : ℝ} {u : ℝ → Vec3 → Vec3} {θ p : ℝ → Vec3 → ℝ} {χA : Fin 3 → Fin 3 → Vec3 → ℝ}
  {χJ : Fin 3 → Vec3 → ℝ}

/-- The feature is linear in the test. -/
theorem fluidFeature_comb (hν : 0 < ν) (hD : 0 < D) (hfluid : IsStrongFluidSolution ν D T u θ p)
    (hχ : IsWeightedCorrector ν D χA χJ) {t : ℝ} (ht : t ∈ Icc 0 T) (f g : FluidTest) (a b : ℝ) :
    fluidFeature χA χJ ν D u θ t (a • f + b • g) =
      a • fluidFeature χA χJ ν D u θ t f + b • fluidFeature χA χJ ν D u θ t g := by
  have h1 := backwardFluid_spec hν hD hfluid ht f
  have h2 := backwardFluid_spec hν hD hfluid ht g
  have h3 := backwardFluid_spec hν hD hfluid ht (a • f + b • g)
  have h4 := backward_combination h1 h2 a b
  have e1 : lerayField (a • f + b • g).w = fun x i => a * lerayField f.w x i + b * lerayField g.w x i := by
    funext x i
    rw [lerayField_add, lerayField_smul, lerayField_smul]
    rfl
  have e2 : (a • f + b • g).φ = fun x => a * f.φ x + b * g.φ x := rfl
  rw [e1, e2] at h3
  have h5 := backward_unique hν hD hfluid ht h3 h4
  exact (pairFeature_congr (z' := pairComb a b (backwardFluid ν D u θ t f) (backwardFluid ν D u θ t g)) ht.1
    fun r hr => ⟨(h5 r hr).1, (h5 r hr).2.1⟩).trans (pairFeature_comb hχ ht.1 (.of_backward h1) (.of_backward h2) a b)

/-- The increments of the features for `s ≤ t`. -/
theorem fluidFeature_increment (hν : 0 < ν) (hD : 0 < D) (hT : 0 < T) (hfluid : IsStrongFluidSolution ν D T u θ p)
    (hχ : IsWeightedCorrector ν D χA χJ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 t, ∀ f : FluidTest,
      ‖fluidFeature χA χJ ν D u θ t f - fluidFeature χA χJ ν D u θ s f‖ ≤ C * testNorm5 f * Real.sqrt (t - s) := by
  obtain ⟨C₁, hC₁, h₁⟩ := feature_restart hν hD hfluid hχ hT.le
  obtain ⟨C₂, hC₂, h₂⟩ := tail_norm_le hν hD hfluid hχ
  refine ⟨C₁ * Real.sqrt T + C₂, by positivity, fun t ht s hs f => ?_⟩
  have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2
  have hN := testNorm5_nonneg f
  have h3 : t - s ≤ Real.sqrt T * Real.sqrt (t - s) := by
    calc t - s = Real.sqrt (t - s) * Real.sqrt (t - s) := (Real.mul_self_sqrt hts).symm
      _ ≤ Real.sqrt T * Real.sqrt (t - s) :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith [ht.2, hs.1])) (Real.sqrt_nonneg _)
  rw [fluidFeature_sub hν hD hfluid hχ ht hs f]
  refine (norm_add_le _ _).trans ?_
  rw [norm_inNoise]
  have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hC₁ hN)
  have h5 := h₁ t ht s hs f
  have h6 := h₂ t ht s hs f
  linarith

end

end FluidFeaturesAux

open FluidFeaturesAux

section

variable {ν D T : ℝ} {u : ℝ → Vec3 → Vec3} {θ p : ℝ → Vec3 → ℝ} {χA : Fin 3 → Fin 3 → Vec3 → ℝ}
  {χJ : Fin 3 → Vec3 → ℝ}

theorem pairFeature_memLp (hχ : IsWeightedCorrector ν D χA χJ) {t : ℝ} (ht : 0 ≤ t) {w₁ : Vec3 → Vec3}
    {φ₁ : Vec3 → ℝ} {z : BackwardPair} (hz : IsBackwardFluid ν D u θ t w₁ φ₁ z) :
    MemLp (initialIntegrand (fun _ v => unitMaxwellian v) (leadingTerm z 0)) 2 phaseVol ∧
      MemLp (noiseIntegrand (fun _ _ v => unitMaxwellian v) (microTerm χA χJ z) t) 2 noiseVol := by
  have h := PairCurve.of_backward hz
  have h0 := h.initial_memLp ht
  rw [initialIntegrand_pair, noiseIntegrand_pair]
  exact ⟨hydroIntegrand_memLp h0.1 h0.2, h.noise_memLp hχ measurableSet_Ioo Ioo_subset_Icc_self⟩

/-- The size of a feature from bounds of the backward solution in `H²`. -/
theorem pairFeature_norm_le (hχ : IsWeightedCorrector ν D χA χJ) (hT : 0 < T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ (w₁ : Vec3 → Vec3) (φ₁ : Vec3 → ℝ) (z : BackwardPair) (N : ℝ),
      IsBackwardFluid ν D u θ t w₁ φ₁ z → (∀ s ∈ Icc 0 t, PairSize 2 (z.w s) (z.φ s) N) →
        ‖pairFeature χA χJ z t‖ ≤ C * N := by
  obtain ⟨C, hC, h⟩ := pairFeature_norm_le_of_size hχ hT.le
  exact ⟨C, hC, fun t ht _ _ z N hz hN => h t ht z N (.of_backward hz) hN⟩

theorem fluidCov_eq_inner (hν : 0 < ν) (hD : 0 < D) (hfluid : IsStrongFluidSolution ν D T u θ p)
    (hχ : IsWeightedCorrector ν D χA χJ) {t s : ℝ} (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T) (f k : FluidTest) :
    fluidCov ν D u θ (t, f) (s, k) =
      inner ℝ (fluidFeature χA χJ ν D u θ t f) (fluidFeature χA χJ ν D u θ s k) :=
  (inner_pairFeature hχ ht.1 hs.1 (backwardFluid_curve hν hD hfluid ht f) (backwardFluid_curve hν hD hfluid hs k)).symm

theorem fluidFeature_isHermiteFeature (hν : 0 < ν) (hD : 0 < D) (hT : 0 < T)
    (hfluid : IsStrongFluidSolution ν D T u θ p) (hχ : IsWeightedCorrector ν D χA χJ) :
    ∃ A : ℝ, 0 ≤ A ∧ IsHermiteFeature T A (fluidFeature χA χJ ν D u θ) := by
  obtain ⟨C₁, hC₁, h₁⟩ := pairFeature_norm_le_of_size (T := T) hχ hT.le
  obtain ⟨C₂, hC₂, h₂⟩ := backwardFluid_size hν hD hfluid
  obtain ⟨C₃, hC₃, h₃⟩ := fluidFeature_increment hν hD hT hfluid hχ
  have hinc : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t → ∀ f : FluidTest,
      ‖fluidFeature χA χJ ν D u θ t f - fluidFeature χA χJ ν D u θ s f‖ ≤
        (C₁ * C₂ + C₃) * testNorm5 f * Real.sqrt (t - s) := fun s hs t ht hst f => by
    refine (h₃ t ht s ⟨hs.1, hst⟩ f).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (testNorm5_nonneg f)) (Real.sqrt_nonneg _)
    linarith [mul_nonneg hC₁ hC₂]
  refine ⟨C₁ * C₂ + C₃, by positivity, fun t ht f g => ?_, fun t ht a f => ?_, fun t ht f => ?_, fun s hs t ht f => ?_⟩
  · have h := fluidFeature_comb hν hD hfluid hχ ht f g 1 1
    simpa only [one_smul] using h
  · have h := fluidFeature_comb hν hD hfluid hχ ht f f a 0
    simpa only [zero_smul, add_zero] using h
  · refine (h₁ t ht _ _ (backwardFluid_curve hν hD hfluid ht f) (h₂ t ht f)).trans ?_
    linarith [mul_nonneg hC₃ (testNorm5_nonneg f)]
  · rcases le_total s t with hst | hst
    · rw [abs_of_nonneg (sub_nonneg.mpr hst)]
      exact hinc s hs t ht hst f
    · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
      exact hinc t ht s hs hst f

theorem fluidFeature_brownianPart (hν : 0 < ν) (hD : 0 < D) (hT : 0 < T)
    (hfluid : IsStrongFluidSolution ν D T u θ p) (hχ : IsWeightedCorrector ν D χA χJ) :
    ∃ σ A : ℝ, 0 < σ ∧ 0 ≤ A ∧
      HasBrownianPart T σ A (fun t => fluidFeature χA χJ ν D u θ t (modeTest groundMode)) := by
  obtain ⟨C₁, hC₁, h₁⟩ := feature_restart hν hD hfluid hχ hT.le
  obtain ⟨C₂, hC₂, h₂⟩ := tail_sub_terminal_le hν hD hfluid hχ hT.le
  have hvar := terminalVar_pos hν hD groundTest_ne
  set f := modeTest groundMode
  refine ⟨Real.sqrt (terminalVar ν D f), (C₁ + C₂) * testNorm5 f, Real.sqrt_pos.mpr hvar,
    mul_nonneg (by positivity) (testNorm5_nonneg f),
    fun s t => inNoise (noisePart χA χJ (tailSet s t) (terminalPair f)), fun s t hs hst htT => ⟨?_, ?_, ?_⟩⟩
  · have ht : t ∈ Icc 0 T := ⟨hs.trans hst, htT⟩
    have hs' : s ∈ Icc 0 t := ⟨hs, hst⟩
    change ‖fluidFeature χA χJ ν D u θ t f - fluidFeature χA χJ ν D u θ s f - _‖ ≤ _
    rw [fluidFeature_sub hν hD hfluid hχ ht hs' f, add_sub_assoc, inNoise_sub]
    refine (norm_add_le _ _).trans ?_
    rw [norm_inNoise]
    linarith [h₁ t ht s hs' f, h₂ t ht s hs' f]
  · rw [norm_inNoise, terminal_norm_sq hχ f hs hst, Real.sq_sqrt hvar.le]
  · intro s' t' _ _ ht's
    rw [inner_inNoise]
    exact inner_terminal_eq_zero hχ f ht's

/-- The integrals in the covariance of the Gaussian solution converge. -/
theorem fluidCov_integrable_proof (hν : 0 < ν) (hD : 0 < D) (hfluid : IsStrongFluidSolution ν D T u θ p)
    {q q' : ℝ × FluidTest} (hq : q.1 ∈ Icc 0 T) (hq' : q'.1 ∈ Icc 0 T) :
    Integrable (fun x : Vec3 => dot3 ((backwardFluid ν D u θ q.1 q.2).w 0 x) ((backwardFluid ν D u θ q'.1 q'.2).w 0 x) +
      1 / thermalHeatCapacity * ((backwardFluid ν D u θ q.1 q.2).φ 0 x * (backwardFluid ν D u θ q'.1 q'.2).φ 0 x)) ∧
    Integrable (fun y : ℝ × Vec3 =>
        fluxNoiseIntegrand ν D (backwardFluid ν D u θ q.1 q.2) (backwardFluid ν D u θ q'.1 q'.2) y.1 y.2)
      ((volume.restrict (Ioo (0 : ℝ) (min q.1 q'.1))).prod volume) := by
  have h := backwardFluid_curve hν hD hfluid hq q.2
  have h' := backwardFluid_curve hν hD hfluid hq' q'.2
  have h0 := h.initial_memLp hq.1
  have h0' := h'.initial_memLp hq'.1
  exact ⟨integrable_initialCov h0.1 h0.2 h0'.1 h0'.2, integrable_fluxNoise h h' measurableSet_Ioo
    (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right (min_le_left _ _)))
    (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right (min_le_right _ _))) ν D⟩

/-- The transposed gradient integrates to zero, so the noise covariance is `2 ∫∫ (ν ∇w : ∇w' + (D/c) ∇φ · ∇φ')`. -/
theorem fluidCov_simple_proof (hν : 0 < ν) (hD : 0 < D) (hfluid : IsStrongFluidSolution ν D T u θ p)
    {q q' : ℝ × FluidTest} (hq : q.1 ∈ Icc 0 T) (hq' : q'.1 ∈ Icc 0 T) :
    fluidCov ν D u θ q q' =
      fluidInitialCov (backwardFluid ν D u θ q.1 q.2) (backwardFluid ν D u θ q'.1 q'.2) +
        2 * ∫ s in Ioo (0 : ℝ) (min q.1 q'.1), ∫ x : Vec3,
          (ν * ∑ i : Fin 3, dot3 (gradScalar3D (fun y => (backwardFluid ν D u θ q.1 q.2).w s y i) x)
              (gradScalar3D (fun y => (backwardFluid ν D u θ q'.1 q'.2).w s y i) x) +
            D / thermalHeatCapacity * dot3 (gradScalar3D ((backwardFluid ν D u θ q.1 q.2).φ s) x)
              (gradScalar3D ((backwardFluid ν D u θ q'.1 q'.2).φ s) x)) := by
  have hz := backwardFluid_spec hν hD hfluid hq q.2
  have hz' := backwardFluid_spec hν hD hfluid hq' q'.2
  unfold fluidCov
  rw [← integral_const_mul]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
  have h1 : s ∈ Icc 0 q.1 := ⟨hs.1.le, hs.2.le.trans (min_le_left _ _)⟩
  have h2 : s ∈ Icc 0 q'.1 := ⟨hs.1.le, hs.2.le.trans (min_le_right _ _)⟩
  exact integral_fluxNoise_eq (.of_backward hz) (.of_backward hz') h1 h2 (hz.divergence_free s h1)
    (hz'.divergence_free s h2) ν D

end

end HardSphereFluctuations.Proofs.Fluctuation
