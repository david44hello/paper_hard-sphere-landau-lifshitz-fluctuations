-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.BulkField.Features
public import HardSphereFluctuations.Proofs.BulkField.Growth.Variance
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The rescaled temperature as an element of the Gaussian Hilbert space

`parabolicG φ A t` is the rescaled temperature `A^{-1/4} Θ_{A t}(φ)`. It converges in norm to the
common response as `A → ∞`, and its increments are bounded uniformly in `A`.
-/

namespace HardSphereFluctuations.Proofs.BulkField.Growth

open scoped BigOperators NNReal
open MeasureTheory ProbabilityTheory Filter Topology Set
open HardSphereFluctuations.Proofs.BulkVelHeat

section Features

variable {D ν : ℝ} {g : Vec3} (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0)
  (φ ψ : SchwartzMap Vec3 ℝ)

/-- The equilibrium part of the rescaled temperature. -/
noncomputable def parabolicEq (A : ℝ) (hA : 0 < A) (t : ℝ) : GL2 :=
  iso8 (tempEqFeature8 D hD (fun x => φ x) (schwartz_admissible φ).1 (schwartz_admissible φ).2.1
    A hA t)

/-- The excess part of the rescaled temperature. -/
noncomputable def parabolicEx (A t : ℝ) : GL2 :=
  iso8 (tempExFeature8 D ν g hD hν hg (fun x => φ x) (schwartz_admissible φ).1 A t)

/-- The rescaled temperature `A^{-1/4} Θ_{A t}(φ)`. -/
noncomputable def parabolicG (A : ℝ) (hA : 0 < A) (t : ℝ) : GL2 :=
  parabolicEq hD φ A hA t + parabolicEx hD hν hg φ A t

/-- The common response `∫_0^t U_{t-r}(g p_{D r}) dr`. -/
noncomputable def responseG (t : ℝ) : GL2 := iso8 (respFeature8 D ν g hD hν hg t)

lemma parabolicG_mem (A : ℝ) (hA : 0 < A) (t : ℝ) :
    parabolicG hD hν hg φ A hA t ∈ gaussSpace :=
  gaussSpace.add_mem ⟨_, rfl⟩ ⟨_, rfl⟩

lemma responseG_mem (t : ℝ) : responseG hD hν hg t ∈ gaussSpace := ⟨_, rfl⟩

lemma responseG_inner {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    inner ℝ (responseG hD hν hg t) (responseG hD hν hg s) = bulkTwoTimeCov D ν g t s := by
  unfold responseG
  rw [iso8_inner, respFeature8_inner hD hν hg ht hs]

lemma parabolicEq_inner {A : ℝ} (hA : 0 < A) (t s : ℝ) :
    inner ℝ (parabolicEq hD φ A hA t) (parabolicEq hD ψ A hA s) =
      A ^ (-((1 : ℝ) / 2)) *
        eqCrossCovFourier D (testPairHat (fun x => φ x) fun x => ψ x) (A * t) (A * s) := by
  unfold parabolicEq
  rw [iso8_inner]
  exact tempEqFeature8_inner hD _ _ _ _ _ _ hA t s

lemma parabolicEx_inner {A t s : ℝ} (hA : 0 < A) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    inner ℝ (parabolicEx hD hν hg φ A t) (parabolicEx hD hν hg ψ A s) =
      A ^ (-((1 : ℝ) / 2)) *
        excessCrossCovFourier D ν g (testPairHat (fun x => φ x) fun x => ψ x) (A * t) (A * s) := by
  unfold parabolicEx
  rw [iso8_inner]
  exact tempExFeature8_inner hD hν hg _ _ _ _ hA ht hs

lemma parabolicEq_inner_parabolicEx {A : ℝ} (hA : 0 < A) (t s : ℝ) :
    inner ℝ (parabolicEq hD φ A hA t) (parabolicEx hD hν hg ψ A s) = 0 := by
  unfold parabolicEq parabolicEx
  rw [iso8_inner]
  exact tempEqFeature8_orthog_tempEx hD hν hg _ _ _ _ _ hA t s

/-- The covariance of the rescaled temperature. -/
lemma parabolicG_inner {A t s : ℝ} (hA : 0 < A) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    inner ℝ (parabolicG hD hν hg φ A hA t) (parabolicG hD hν hg ψ A hA s) =
      A ^ (-((1 : ℝ) / 2)) *
        transientCov D ν g (A * t, FluidTest.ofTemp φ) (A * s, FluidTest.ofTemp ψ) := by
  unfold parabolicG
  rw [inner_add_left, inner_add_right, inner_add_right, parabolicEq_inner,
    parabolicEx_inner _ _ _ _ _ hA ht hs, parabolicEq_inner_parabolicEx, real_inner_comm,
    parabolicEq_inner_parabolicEx, transientCov_ofTemp]
  ring

/-! ### Increments -/

lemma parabolicEq_inc {A : ℝ} (hA : 0 < A) (t s : ℝ) :
    ‖parabolicEq hD φ A hA t - parabolicEq hD φ A hA s‖ ^ 2 ≤
      (2 * (1 / thermalHeatCapacity) * (2 * Real.pi) ^ (-(3 : ℝ)) * Real.sqrt D *
        ∫ k : Vec3, Real.sqrt (normSq3 k) * ‖fourierTransform3D (fun x => φ x) k‖ ^ 2) *
        Real.sqrt |t - s| := by
  have hφ := schwartz_admissible φ
  refine le_trans (le_of_eq ?_) (eq_inc_bound hD (fun x => φ x) hφ.1 hφ.2.1 hφ.2.2 hA t s)
  unfold parabolicEq
  rw [← map_sub, iso8_norm_sq, Fin.sum_univ_eight]
  simp [tempEqFeature8]

lemma parabolicEx_inc : ∃ C : ℝ, 0 < C ∧ ∀ A t s : ℝ, 0 ≤ t → 0 ≤ s →
    ‖parabolicEx hD hν hg φ A t - parabolicEx hD hν hg φ A s‖ ^ 2 ≤ C * Real.sqrt |t - s| := by
  obtain ⟨C, hC, h⟩ := tempExFeature8_and_err_inc_bound hD hν hg (fun x => φ x)
    (schwartz_admissible φ).1
  refine ⟨C, hC, fun A t s ht hs => ?_⟩
  unfold parabolicEx
  rw [← map_sub, iso8_norm_sq]
  exact (h A t s ht hs).1

lemma responseG_inc : ∃ C : ℝ, 0 < C ∧ ∀ t s : ℝ, 0 ≤ t → 0 ≤ s →
    ‖responseG hD hν hg t - responseG hD hν hg s‖ ^ 2 ≤ C * Real.sqrt |t - s| := by
  obtain ⟨C, hC, h⟩ := respFeature8_inc_bound hD hν hg
  refine ⟨C, hC, fun t s ht hs => ?_⟩
  unfold responseG
  rw [← map_sub, iso8_norm_sq]
  exact h t s ht hs

/-- Uniform increments of the rescaled temperature. -/
lemma parabolicG_inc : ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : ℝ) (hA : 0 < A) (t s : ℝ), 0 ≤ t → 0 ≤ s →
    ‖parabolicG hD hν hg φ A hA t - parabolicG hD hν hg φ A hA s‖ ^ 2 ≤ C * Real.sqrt |t - s| := by
  obtain ⟨C, hC, h⟩ := parabolicEx_inc hD hν hg φ
  set K : ℝ := 2 * (1 / thermalHeatCapacity) * (2 * Real.pi) ^ (-(3 : ℝ)) * Real.sqrt D *
    ∫ k : Vec3, Real.sqrt (normSq3 k) * ‖fourierTransform3D (fun x => φ x) k‖ ^ 2 with hK
  have hK0 : 0 ≤ K := by
    have hc : 0 < thermalHeatCapacity := by unfold thermalHeatCapacity; norm_num
    exact mul_nonneg (by positivity)
      (integral_nonneg fun k => mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))
  refine ⟨2 * K + 2 * C, by positivity, fun A hA t s ht hs => ?_⟩
  have h1 := parabolicEq_inc hD φ hA t s
  have h2 := h A t s ht hs
  rw [← hK] at h1
  have hsplit : parabolicG hD hν hg φ A hA t - parabolicG hD hν hg φ A hA s =
      (parabolicEq hD φ A hA t - parabolicEq hD φ A hA s) +
        (parabolicEx hD hν hg φ A t - parabolicEx hD hν hg φ A s) := by
    unfold parabolicG; abel
  have h3 := norm_add_le (parabolicEq hD φ A hA t - parabolicEq hD φ A hA s)
    (parabolicEx hD hν hg φ A t - parabolicEx hD hν hg φ A s)
  rw [hsplit]
  nlinarith [norm_nonneg ((parabolicEq hD φ A hA t - parabolicEq hD φ A hA s) +
      (parabolicEx hD hν hg φ A t - parabolicEx hD hν hg φ A s)),
    sq_nonneg (‖parabolicEq hD φ A hA t - parabolicEq hD φ A hA s‖ -
      ‖parabolicEx hD hν hg φ A t - parabolicEx hD hν hg φ A s‖),
    norm_nonneg (parabolicEq hD φ A hA t - parabolicEq hD φ A hA s),
    norm_nonneg (parabolicEx hD hν hg φ A t - parabolicEx hD hν hg φ A s)]

/-! ### The limit -/

section Limit

variable {ι : Type*} {l : Filter ι} {A : ι → ℝ}

lemma tendsto_zero_of_norm_sq {E : Type*} [NormedAddCommGroup E] {f : ι → E}
    (h : Tendsto (fun i => ‖f i‖ ^ 2) l (𝓝 0)) : Tendsto f l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h' := (Real.continuous_sqrt.tendsto 0).comp h
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using h'

lemma parabolicEq_tendsto (hApos : ∀ i, 0 < A i) (hA : Tendsto A l atTop) (t : ℝ) :
    Tendsto (fun i => parabolicEq hD φ (A i) (hApos i) t) l (𝓝 0) := by
  refine tendsto_zero_of_norm_sq ?_
  have h : ∀ i, ‖parabolicEq hD φ (A i) (hApos i) t‖ ^ 2 =
      A i ^ (-((1 : ℝ) / 2)) * eqVarianceFourier (testPairHat (fun x => φ x) fun x => φ x) := by
    intro i
    rw [← real_inner_self_eq_norm_sq, parabolicEq_inner, eqCrossCovFourier_diag]
  simp_rw [h]
  simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hA).mul_const
    (eqVarianceFourier (testPairHat (fun x => φ x) fun x => φ x))

lemma parabolicEx_tendsto (hA : Tendsto A l atTop) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun i => parabolicEx hD hν hg φ (A i) t + (∫ x : Vec3, φ x) • responseG hD hν hg t) l
      (𝓝 0) := by
  refine tendsto_zero_of_norm_sq ?_
  have hφ := (schwartz_admissible φ).1
  refine ((excess_err_norm_sq_tendsto_zero hD hν hg (fun x => φ x) hφ ht).comp hA).congr fun i => ?_
  rw [Function.comp_apply, ← tempExFeature8_err_norm_sq_eq hD hν hg (fun x => φ x) hφ (A i) ht]
  unfold parabolicEx responseG
  rw [← map_smul, ← map_add, iso8_norm_sq]
  rfl

/-- The rescaled temperature converges in norm to the common response. -/
lemma parabolicG_tendsto (hApos : ∀ i, 0 < A i) (hA : Tendsto A l atTop) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun i => parabolicG hD hν hg φ (A i) (hApos i) t) l
      (𝓝 ((-(∫ x : Vec3, φ x)) • responseG hD hν hg t)) := by
  have h := ((parabolicEq_tendsto hD φ hApos hA t).add (parabolicEx_tendsto hD hν hg φ hA ht)).add
    (tendsto_const_nhds (x := (-(∫ x : Vec3, φ x)) • responseG hD hν hg t))
  rw [add_zero, zero_add] at h
  refine h.congr fun i => ?_
  unfold parabolicG
  rw [neg_smul]
  abel

end Limit

end Features

end HardSphereFluctuations.Proofs.BulkField.Growth
