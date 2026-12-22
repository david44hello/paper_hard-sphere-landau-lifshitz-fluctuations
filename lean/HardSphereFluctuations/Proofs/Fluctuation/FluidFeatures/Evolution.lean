-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Fluctuation.StrongError
public import HardSphereFluctuations.Proofs.Fluctuation.FluidFeatures.Pairs

@[expose] public section

/-!
# Features of solutions of the backward equations

The size of the feature of a solution, and the two parts of an increment from the time `s` to the time `t`. On `[0, s]`
the difference of the two solutions solves the backward equations with a terminal value of size `t - s`. On `[s, t]` the
noise has the size `(t - s)^{1/2}`, and it differs from the noise of the terminal value by `(t - s)^{3/2}`.
-/

namespace HardSphereFluctuations.Proofs.Fluctuation.FluidFeaturesAux

open scoped BigOperators ENNReal
open MeasureTheory Set

lemma norm_le_of_sq_le {E : Type*} [SeminormedAddCommGroup E] {y : E} {a N : ℝ} (ha : 0 ≤ a) (hN : 0 ≤ N)
    (h : ‖y‖ ^ 2 ≤ a * N ^ 2) : ‖y‖ ≤ Real.sqrt a * N := by
  refine (sq_le_sq₀ (norm_nonneg y) (mul_nonneg (Real.sqrt_nonneg a) hN)).mp ?_
  rwa [mul_pow, Real.sq_sqrt ha]

section

variable {ν D T : ℝ} {u : ℝ → Vec3 → Vec3} {θ p : ℝ → Vec3 → ℝ} {χA : Fin 3 → Fin 3 → Vec3 → ℝ}
  {χJ : Fin 3 → Vec3 → ℝ}

/-- The size of a feature from bounds in `H²`. -/
theorem pairFeature_norm_le_of_size (hχ : IsWeightedCorrector ν D χA χJ) (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ (z : BackwardPair) (N : ℝ), PairCurve t z →
      (∀ s ∈ Icc 0 t, PairSize 2 (z.w s) (z.φ s) N) → ‖pairFeature χA χJ z t‖ ≤ C * N := by
  have hK := noiseConst_nonneg ν D
  have ha : 0 ≤ 8 + noiseConst ν D * T := by positivity
  refine ⟨Real.sqrt (8 + noiseConst ν D * T), Real.sqrt_nonneg _, fun t ht z N hz hN => ?_⟩
  refine norm_le_of_sq_le ha (PairSize.nonneg (hN 0 ⟨le_rfl, ht.1⟩)) ?_
  refine (pairFeature_norm_sq_le hχ ht.1 hz hN).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg N))
  linarith [mul_le_mul_of_nonneg_left ht.2 hK]

/-- The chosen solution is a pair of Sobolev curves. -/
lemma backwardFluid_curve (hν : 0 < ν) (hD : 0 < D) (hfluid : IsStrongFluidSolution ν D T u θ p) {t : ℝ}
    (ht : t ∈ Icc 0 T) (f : FluidTest) : PairCurve t (backwardFluid ν D u θ t f) :=
  .of_backward (backwardFluid_spec hν hD hfluid ht f)

lemma terminal_size5 (f : FluidTest) : PairSize 5 (lerayField f.w) f.φ (testNorm5 f) := lerayField_size5 f

lemma terminal_size4 (f : FluidTest) : PairSize 4 (lerayField f.w) f.φ (testNorm5 f) :=
  PairSize.lower (terminal_size5 f)

lemma terminal_size2 (f : FluidTest) : PairSize 2 (lerayField f.w) f.φ (testNorm5 f) :=
  PairSize.lower (PairSize.lower (terminal_size4 f))

/-- The bound in `H²` of the solutions. -/
theorem backwardFluid_size (hν : 0 < ν) (hD : 0 < D) (hfluid : IsStrongFluidSolution ν D T u θ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ f : FluidTest, ∀ s ∈ Icc 0 t,
      PairSize 2 ((backwardFluid ν D u θ t f).w s) ((backwardFluid ν D u θ t f).φ s) (C * testNorm5 f) := by
  obtain ⟨C, hC, h⟩ := backward_size hν hD hfluid le_rfl
  exact ⟨C, hC, fun t ht f s hs =>
    (h t ht _ _ _ _ (backwardFluid_spec hν hD hfluid ht f) (terminal_size2 f) s hs).1⟩

/-- The distance in `H²` to the terminal value. -/
theorem backwardFluid_dist_terminal (hν : 0 < ν) (hD : 0 < D) (hfluid : IsStrongFluidSolution ν D T u θ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ f : FluidTest, ∀ s ∈ Icc 0 t,
      PairSize 2 (fun x i => 1 * (backwardFluid ν D u θ t f).w s x i + (-1) * lerayField f.w x i)
        (fun x => 1 * (backwardFluid ν D u θ t f).φ s x + (-1) * f.φ x) (C * (t - s) * testNorm5 f) := by
  obtain ⟨C, hC, h⟩ := backward_lipschitz hν hD hfluid (n := 2) le_rfl
  refine ⟨C, hC, fun t ht f s hs => ?_⟩
  have hz := backwardFluid_spec hν hD hfluid ht f
  have h1 := h t ht _ _ _ _ hz (terminal_size4 f) s hs t ⟨ht.1, le_rfl⟩
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs.2)] at h1
  have e1 : (fun x i => (backwardFluid ν D u θ t f).w s x i - (backwardFluid ν D u θ t f).w t x i) =
      fun x i => 1 * (backwardFluid ν D u θ t f).w s x i + (-1) * lerayField f.w x i := by
    funext x i; rw [hz.terminal_w x]; ring
  have e2 : (fun x => (backwardFluid ν D u θ t f).φ s x - (backwardFluid ν D u θ t f).φ t x) =
      fun x => 1 * (backwardFluid ν D u θ t f).φ s x + (-1) * f.φ x := by
    funext x; rw [hz.terminal_φ x]; ring
  rwa [e1, e2] at h1

/-- On `[0, s]` the solutions with terminal times `t` and `s` have features that differ by `C (t - s) N₅`. -/
theorem feature_restart (hν : 0 < ν) (hD : 0 < D) (hfluid : IsStrongFluidSolution ν D T u θ p)
    (hχ : IsWeightedCorrector ν D χA χJ) (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 t, ∀ f : FluidTest,
      ‖pairFeature χA χJ (backwardFluid ν D u θ t f) s - fluidFeature χA χJ ν D u θ s f‖ ≤
        C * (t - s) * testNorm5 f := by
  obtain ⟨C₁, hC₁, h₁⟩ := pairFeature_norm_le_of_size (T := T) hχ hT
  obtain ⟨C₂, hC₂, h₂⟩ := backward_size hν hD hfluid le_rfl
  obtain ⟨C₃, hC₃, h₃⟩ := backwardFluid_dist_terminal hν hD hfluid
  refine ⟨C₁ * (C₂ * C₃), by positivity, fun t ht s hs f => ?_⟩
  have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
  have hzt := backwardFluid_spec hν hD hfluid ht f
  have hzs := backwardFluid_spec hν hD hfluid hsT f
  have hd := backward_combination (backward_restrict hs hzt) hzs 1 (-1)
  have hsize := fun r hr => (h₂ s hsT _ _ _ _ hd (h₃ t ht f s hs) r hr).1
  have hnorm := h₁ s hsT (pairComb 1 (-1) (backwardFluid ν D u θ t f) (backwardFluid ν D u θ s f)) _
    (.of_backward hd) hsize
  rw [pairFeature_comb hχ hs.1 ((backwardFluid_curve hν hD hfluid ht f).mono hs.2)
    (backwardFluid_curve hν hD hfluid hsT f), one_smul, neg_one_smul, ← sub_eq_add_neg] at hnorm
  exact hnorm.trans (le_of_eq (by ring))

/-- The noise on `[s, t]` has the size `(t - s)^{1/2}`. -/
theorem tail_norm_le (hν : 0 < ν) (hD : 0 < D) (hfluid : IsStrongFluidSolution ν D T u θ p)
    (hχ : IsWeightedCorrector ν D χA χJ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 t, ∀ f : FluidTest,
      ‖noisePart χA χJ (tailSet s t) (backwardFluid ν D u θ t f)‖ ≤ C * testNorm5 f * Real.sqrt (t - s) := by
  obtain ⟨C, hC, h⟩ := backwardFluid_size hν hD hfluid
  have hK := noiseConst_nonneg ν D
  refine ⟨Real.sqrt (noiseConst ν D) * C, by positivity, fun t ht s hs f => ?_⟩
  have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2
  have h1 := noisePart_norm_sq_le hχ (backwardFluid_curve hν hD hfluid ht f) (measurableSet_tailSet s t)
    tailSet_subset_zero fun r hr => h t ht f r (tailSet_subset_zero hr)
  rw [volume_tailSet hs.1 hs.2] at h1
  refine (norm_le_of_sq_le (N := C * testNorm5 f * Real.sqrt (t - s)) hK
    (mul_nonneg (mul_nonneg hC (testNorm5_nonneg f)) (Real.sqrt_nonneg _)) ?_).trans (le_of_eq (by ring))
  rw [mul_pow, Real.sq_sqrt hts]
  exact h1.trans (le_of_eq (by ring))

lemma isSmoothFn_terminal (f : FluidTest) :
    (∀ i, IsSmoothFn fun x => lerayField f.w x i) ∧ IsSmoothFn f.φ := by
  have h := (lerayField_smooth f).1
  refine ⟨fun i n => ?_, fun n => ?_⟩
  · obtain ⟨C, hC⟩ := h n
    obtain ⟨r, hr, -⟩ := hC.1 i
    exact ⟨r, funext hr⟩
  · obtain ⟨C, hC⟩ := h n
    obtain ⟨r, hr, -⟩ := hC.2
    exact ⟨r, funext hr⟩

/-- The terminal value as a pair that does not depend on the time. -/
noncomputable def terminalPair (f : FluidTest) : BackwardPair := constPair (lerayField f.w) f.φ

lemma terminalPair_curve (t : ℝ) (f : FluidTest) : PairCurve t (terminalPair f) :=
  .const t (isSmoothFn_terminal f).1 (isSmoothFn_terminal f).2

/-- The noise on `[s, t]` differs from the one of the terminal value by `C (t - s) N₅`. -/
theorem tail_sub_terminal_le (hν : 0 < ν) (hD : 0 < D) (hfluid : IsStrongFluidSolution ν D T u θ p)
    (hχ : IsWeightedCorrector ν D χA χJ) (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 t, ∀ f : FluidTest,
      ‖noisePart χA χJ (tailSet s t) (backwardFluid ν D u θ t f) - noisePart χA χJ (tailSet s t) (terminalPair f)‖ ≤
        C * (t - s) * testNorm5 f := by
  obtain ⟨C, hC, h⟩ := backwardFluid_dist_terminal hν hD hfluid
  have hK := noiseConst_nonneg ν D
  refine ⟨Real.sqrt (noiseConst ν D * T) * C, by positivity, fun t ht s hs f => ?_⟩
  have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2
  have hN := testNorm5_nonneg f
  have hz := backwardFluid_curve hν hD hfluid ht f
  have hc := terminalPair_curve t f
  have hsize : ∀ r ∈ tailSet s t, PairSize 2 ((pairComb 1 (-1) (backwardFluid ν D u θ t f) (terminalPair f)).w r)
      ((pairComb 1 (-1) (backwardFluid ν D u θ t f) (terminalPair f)).φ r) (C * (t - s) * testNorm5 f) := fun r hr => by
    refine PairSize.mono (h t ht f r (tailSet_subset_zero hr)) (mul_le_mul_of_nonneg_right ?_ hN)
    exact mul_le_mul_of_nonneg_left (by linarith [(tailSet_subset hr).1]) hC
  have h1 := noisePart_norm_sq_le hχ (hz.comb hc 1 (-1)) (measurableSet_tailSet s t) tailSet_subset_zero hsize
  rw [volume_tailSet hs.1 hs.2, noisePart_comb hχ hz hc 1 (-1) (measurableSet_tailSet s t) tailSet_subset_zero,
    one_smul, neg_one_smul, ← sub_eq_add_neg] at h1
  refine (norm_le_of_sq_le (N := C * (t - s) * testNorm5 f) (mul_nonneg hK hT) (by positivity) ?_).trans
    (le_of_eq (by ring))
  refine h1.trans ?_
  have h2 : t - s ≤ T := by linarith [ht.2, hs.1]
  have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hK (sq_nonneg (C * (t - s) * testNorm5 f)))
  linarith

/-- The increment of the feature in its two parts. -/
theorem fluidFeature_sub (hν : 0 < ν) (hD : 0 < D) (hfluid : IsStrongFluidSolution ν D T u θ p)
    (hχ : IsWeightedCorrector ν D χA χJ) {t s : ℝ} (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 t) (f : FluidTest) :
    fluidFeature χA χJ ν D u θ t f - fluidFeature χA χJ ν D u θ s f =
      (pairFeature χA χJ (backwardFluid ν D u θ t f) s - fluidFeature χA χJ ν D u θ s f) +
        inNoise (noisePart χA χJ (tailSet s t) (backwardFluid ν D u θ t f)) := by
  have h := pairFeature_split hχ hs.2 (backwardFluid_curve hν hD hfluid ht f)
  rw [show fluidFeature χA χJ ν D u θ t f = pairFeature χA χJ (backwardFluid ν D u θ t f) t from rfl, h]
  abel

/-! ### The noise of the terminal value -/

lemma stVol_empty : stVol ∅ = 0 := by rw [stVol, Measure.restrict_empty, Measure.zero_prod]

/-- The noises of the terminal value on disjoint intervals are orthogonal. -/
lemma inner_terminal_eq_zero (hχ : IsWeightedCorrector ν D χA χJ) (f : FluidTest) {s t s' t' : ℝ} (h : t' ≤ s) :
    inner ℝ (noisePart χA χJ (tailSet s' t') (terminalPair f)) (noisePart χA χJ (tailSet s t) (terminalPair f)) =
      0 := by
  rw [inner_noisePart hχ (terminalPair_curve t' f) (terminalPair_curve t f) (measurableSet_tailSet s' t')
    tailSet_subset_zero (measurableSet_tailSet s t) tailSet_subset_zero, tailSet_disjoint h, stVol_empty,
    integral_zero_measure]

/-- The variance of the noise of the terminal value per unit of time. -/
noncomputable def terminalVar (ν D : ℝ) (f : FluidTest) : ℝ :=
  ∫ x : Vec3, fluxNoiseIntegrand ν D (terminalPair f) (terminalPair f) 0 x

lemma terminal_norm_sq (hχ : IsWeightedCorrector ν D χA χJ) (f : FluidTest) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ‖noisePart χA χJ (tailSet s t) (terminalPair f)‖ ^ 2 = terminalVar ν D f * (t - s) := by
  have hc := terminalPair_curve t f
  have hm := measurableSet_tailSet s t
  rw [← real_inner_self_eq_norm_sq, inner_noisePart hχ hc hc hm tailSet_subset_zero hm tailSet_subset_zero, inter_self,
    integral_prod _ (integrable_fluxNoise hc hc hm tailSet_subset_zero tailSet_subset_zero ν D)]
  change ∫ _ : ℝ, terminalVar ν D f ∂(volume.restrict (tailSet s t)) = _
  rw [integral_const, measureReal_def, Measure.restrict_apply_univ, volume_tailSet hs hst, smul_eq_mul, mul_comm]

lemma terminalVar_pos (hν : 0 < ν) (hD : 0 < D) {f : FluidTest} {a b : Vec3} (hab : f.φ a ≠ f.φ b) :
    0 < terminalVar ν D f := by
  have hφ := (isSmoothFn_terminal f).2
  have hc : 0 < 2 * D / thermalHeatCapacity := by unfold thermalHeatCapacity; positivity
  have h1 := mul_pos hc (hφ.integral_grad_pos hab)
  rw [← integral_const_mul] at h1
  refine h1.trans_le (integral_mono ?_ ?_ fun x => noiseForm_self_ge hν.le D _ _)
  · exact (integrable_finsetSum _ fun j _ => (hφ.grad j).memLp.integrable_sq).const_mul _
  · have hG : ∀ i j, IsSmoothFn fun x => gradScalar3D (fun y => lerayField f.w y i) x j := fun i j =>
      ((isSmoothFn_terminal f).1 i).grad j
    change Integrable fun x => noiseForm ν D (gradW (terminalPair f) 0 x) (gradT (terminalPair f) 0 x)
      (gradW (terminalPair f) 0 x) (gradT (terminalPair f) 0 x)
    unfold noiseForm
    refine Integrable.add (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => ?_)
      (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_)
    · refine (((hG i j).integrable_mul (hG k l)).const_mul (2 * ν * isotropicRank4 i j k l)).congr
        (Filter.Eventually.of_forall fun x => ?_)
      exact (mul_assoc _ _ _).symm
    · refine (((hφ.grad i).integrable_mul (hφ.grad j)).const_mul
        (2 * D / thermalHeatCapacity * kroneckerDelta i j)).congr (Filter.Eventually.of_forall fun x => ?_)
      exact (mul_assoc _ _ _).symm

end

end HardSphereFluctuations.Proofs.Fluctuation.FluidFeaturesAux
