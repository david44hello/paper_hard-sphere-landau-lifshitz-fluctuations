-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.MildEnergySolution.Translates
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Tactic

@[expose] public section

/-!
# The weak equation from the integrated equation along free flights

Along a free flight the solution is absolutely continuous and the test function is `C¹`. The product
rule on each flight, integrated over all flights, is the weak equation.
-/

namespace HardSphereFluctuations.Lemma62.MildEvolution.MildEnergySolutionAux

open scoped BigOperators ENNReal
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62

/-- Product rule on one flight. -/
lemma product_rule_flight {s₁ s₂ c : ℝ} {H Φ Φ' A : ℝ → ℝ}
    (hΦ : ∀ s, HasDerivAt Φ (Φ' s) s) (hΦ' : Continuous Φ') (hA : IntervalIntegrable A volume s₁ s₂)
    (hH : ∀ s ∈ uIcc s₁ s₂, H s = H s₂ + c * ∫ r in s..s₂, A r) :
    H s₂ * Φ s₂ - H s₁ * Φ s₁ = ∫ s in s₁..s₂, (H s * Φ' s - c * A s * Φ s) := by
  set J : ℝ → ℝ := fun s => ∫ r in s₁..s, A r with hJ
  have hJac : AbsolutelyContinuousOnInterval J s₁ s₂ :=
    hA.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hd : deriv Φ = Φ' := funext fun s => (hΦ s).deriv
  have hΦc : Continuous Φ := continuous_iff_continuousAt.mpr fun s => (hΦ s).continuousAt
  have hΦac : AbsolutelyContinuousOnInterval Φ s₁ s₂ := by
    have h1 : ContDiff ℝ 1 Φ := contDiff_one_iff_deriv.mpr
      ⟨fun s => (hΦ s).differentiableAt, by rw [hd]; exact hΦ'⟩
    exact h1.contDiffOn.absolutelyContinuousOnInterval
  have h1 := hJac.integral_deriv_mul_eq_sub hΦac
  have h2 : ∫ s in s₁..s₂, (deriv J s * Φ s + J s * deriv Φ s) =
      ∫ s in s₁..s₂, (A s * Φ s + J s * Φ' s) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hA.ae_hasDerivAt_integral] with s hs hsI
    rw [hd, (hs (uIoc_subset_uIcc hsI) s₁ left_mem_uIcc).deriv]
  have hJ1 : J s₁ = 0 := intervalIntegral.integral_same
  rw [h2, hJ1, zero_mul, sub_zero] at h1
  have hHJ : ∀ s ∈ uIcc s₁ s₂, H s = H s₂ + c * J s₂ - c * J s := fun s hs => by
    have h3 : J s + ∫ r in s..s₂, A r = J s₂ := intervalIntegral.integral_add_adjacent_intervals
      (hA.mono_set (uIcc_subset_uIcc_left hs)) (hA.mono_set (uIcc_subset_uIcc_right hs))
    rw [hH s hs, ← h3]
    ring
  have hiJ : IntervalIntegrable (fun s => A s * Φ s + J s * Φ' s) volume s₁ s₂ :=
    (hA.mul_continuousOn hΦc.continuousOn).add
      ((hJac.continuousOn.mul hΦ'.continuousOn).intervalIntegrable)
  have h4 : ∫ s in s₁..s₂, (H s * Φ' s - c * A s * Φ s) =
      ∫ s in s₁..s₂, ((H s₂ + c * J s₂) * Φ' s - c * (A s * Φ s + J s * Φ' s)) :=
    intervalIntegral.integral_congr fun s hs => by
      simp only [hHJ s hs]
      ring
  have h5 : ∫ s in s₁..s₂, Φ' s = Φ s₂ - Φ s₁ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hΦ s) (hΦ'.intervalIntegrable _ _)
  rw [h4, intervalIntegral.integral_sub ((hΦ'.intervalIntegrable _ _).const_mul _) (hiJ.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, h1, h5,
    hHJ s₁ left_mem_uIcc, hJ1]
  ring

/-! ### Test functions -/

lemma isC1X_test {φ : Vec3 → Vec3 → ℝ} (hφ : IsTestFunction φ) : IsC1X φ where
  continuous := hφ.1.continuous
  contDiff v := hφ.1.comp (contDiff_id.prodMk (contDiff_const (c := v)))
  continuous_grad j := (⟨Function.uncurry φ, hφ.1, hφ.2⟩ : Spaces.SmoothCore).gradX_continuous j

lemma continuous_freeTransport {φ : Vec3 → Vec3 → ℝ} (hφ : IsTestFunction φ) :
    Continuous (Function.uncurry (freeTransport φ)) := by
  have h1 : Continuous fun p : Vec3 × Vec3 => ∑ j : Fin 3, p.2 j * gradX φ j p.1 p.2 :=
    continuous_finsetSum _ fun j _ => by
      have h2 : Continuous fun p : Vec3 × Vec3 => gradX φ j p.1 p.2 := (isC1X_test hφ).continuous_grad j
      fun_prop
  exact h1

lemma hasCompactSupport_freeTransport {φ : Vec3 → Vec3 → ℝ} (hφ : IsTestFunction φ) :
    HasCompactSupport (Function.uncurry (freeTransport φ)) := by
  have hj : ∀ j, HasCompactSupport fun p : Vec3 × Vec3 => gradX φ j p.1 p.2 := fun j =>
    (⟨Function.uncurry φ, hφ.1, hφ.2⟩ : Spaces.SmoothCore).gradX_hasCompactSupport j
  have h1 : HasCompactSupport fun p : Vec3 × Vec3 => p.2 0 * gradX φ 0 p.1 p.2 +
      p.2 1 * gradX φ 1 p.1 p.2 + p.2 2 * gradX φ 2 p.1 p.2 :=
    (((hj 0).mul_left).add ((hj 1).mul_left)).add ((hj 2).mul_left)
  have h2 : Function.uncurry (freeTransport φ) = fun p : Vec3 × Vec3 => p.2 0 * gradX φ 0 p.1 p.2 +
      p.2 1 * gradX φ 1 p.1 p.2 + p.2 2 * gradX φ 2 p.1 p.2 := funext fun p => by
    change ∑ j : Fin 3, p.2 j * gradX φ j p.1 p.2 = _
    rw [Fin.sum_univ_three]
  rw [h2]
  exact h1

/-- The derivative of a test function along a free flight. -/
lemma hasDerivAt_flight {φ : Vec3 → Vec3 → ℝ} (hφ : IsTestFunction φ) (κ : ℝ) (y v : Vec3) (s : ℝ) :
    HasDerivAt (fun r : ℝ => φ (y + (r / κ) • v) v)
      (κ⁻¹ * freeTransport φ (y + (s / κ) • v) v) s := by
  have h1 : HasDerivAt (fun r : ℝ => y + (r / κ) • v) (κ⁻¹ • v) s := by
    have h2 := (((hasDerivAt_id s).div_const κ).smul_const v).const_add y
    simpa [one_div] using h2
  have h3 := (hasFDerivAt_slice (isC1X_test hφ) (y + (s / κ) • v) v).comp_hasDerivAt s h1
  refine h3.congr_deriv ?_
  rw [map_smul, smul_eq_mul]
  unfold diffX freeTransport
  rw [_root_.sum_apply]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  rw [_root_.smul_apply, smul_eq_mul, mul_comm]
  rfl

/-! ### Integration over all flights -/

/-- The position at time `s` on the flight that starts at `(y, v)`. -/
lemma mp_flight (c : ℝ) :
    MeasurePreserving (fun p : Vec3 × Vec3 => (p.1 + c • p.2, p.2)) phaseVol phaseVol := by
  have h1 := Operators.mp_shF_phM (-c)
  have h2 : (Operators.shF (-c) : Vec3 × Vec3 → Vec3 × Vec3) = fun p => (p.1 + c • p.2, p.2) :=
    funext fun p => by simp [Operators.shF_apply]
  rwa [h2] at h1

lemma integral_flight (c : ℝ) {k : Vec3 → Vec3 → ℝ} (hk : Continuous (Function.uncurry k)) :
    ∫ p : Vec3 × Vec3, k (p.1 + c • p.2) p.2 ∂phaseVol = ∫ p : Vec3 × Vec3, k p.1 p.2 ∂phaseVol := by
  have h1 := mp_flight c
  have h2 := integral_map (μ := phaseVol) (f := Function.uncurry k) h1.measurable.aemeasurable
    hk.aestronglyMeasurable
  rw [h1.map_eq] at h2
  exact h2.symm

section Flights

variable {b C : ℝ} {k : ℝ → Vec3 → Vec3 → ℝ} (hk : ∀ r, HasGaussianGrowth b C (k r))
  {ψ : Vec3 → Vec3 → ℝ} (hψ : Continuous (Function.uncurry ψ))
  (hψs : HasCompactSupport (Function.uncurry ψ))

include hk hψ hψs

lemma integrable_growth_mul (r : ℝ) :
    Integrable (fun p : Vec3 × Vec3 => k r p.1 p.2 * ψ p.1 p.2) phaseVol := by
  have h1 : Continuous fun p : Vec3 × Vec3 => k r p.1 p.2 := (hk r).continuous
  have h2 : Continuous fun p : Vec3 × Vec3 => ψ p.1 p.2 := hψ
  have h3 : HasCompactSupport fun p : Vec3 × Vec3 => ψ p.1 p.2 := hψs
  exact (h1.mul h2).integrable_of_hasCompactSupport h3.mul_left

/-- Joint integrability in the time and in the starting point of the flight. -/
lemma integrable_flights (hm : Measurable fun q : ℝ × Vec3 × Vec3 => k q.1 q.2.1 q.2.2)
    (κ s₁ s₂ : ℝ) :
    Integrable (fun q : ℝ × Vec3 × Vec3 => k q.1 (q.2.1 + (q.1 / κ) • q.2.2) q.2.2 *
      ψ (q.2.1 + (q.1 / κ) • q.2.2) q.2.2) ((volume.restrict (uIoc s₁ s₂)).prod phaseVol) := by
  have hfin : IsFiniteMeasure (volume.restrict (uIoc s₁ s₂)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_uIoc]; exact ENNReal.ofReal_lt_top⟩
  have hsh : Measurable fun q : ℝ × Vec3 × Vec3 => (q.1, q.2.1 + (q.1 / κ) • q.2.2, q.2.2) := by
    fun_prop
  have hψm : Measurable fun q : ℝ × Vec3 × Vec3 => ψ q.2.1 q.2.2 := hψ.measurable.comp measurable_snd
  have hmeas := (hm.comp hsh).mul (hψm.comp hsh)
  have hD : Integrable (fun p : Vec3 × Vec3 =>
      C * Real.exp (b * normSq3 p.2) * |ψ p.1 p.2|) phaseVol := by
    have h2 : Continuous fun p : Vec3 × Vec3 => ψ p.1 p.2 := hψ
    have h3 : HasCompactSupport fun p : Vec3 × Vec3 => |ψ p.1 p.2| := HasCompactSupport.abs hψs
    have h4 : Continuous fun p : Vec3 × Vec3 => C * Real.exp (b * normSq3 p.2) := by
      unfold normSq3 dot3
      fun_prop
    exact (h4.mul h2.abs).integrable_of_hasCompactSupport h3.mul_left
  refine (integrable_prod_iff hmeas.aestronglyMeasurable).mpr ⟨ae_of_all _ fun s => ?_, ?_⟩
  · exact (mp_flight (s / κ)).integrable_comp_of_integrable (integrable_growth_mul hk hψ hψs s)
  · refine (integrable_const (∫ p : Vec3 × Vec3,
      C * Real.exp (b * normSq3 p.2) * |ψ p.1 p.2| ∂phaseVol)).mono'
      hmeas.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable
      (ae_of_all _ fun s => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have hc : Continuous (Function.uncurry fun x v : Vec3 => ‖k s x v * ψ x v‖) :=
      ((hk s).continuous.mul hψ).norm
    have h1 := integral_flight (s / κ) hc
    refine (le_of_eq h1).trans (integral_mono (integrable_growth_mul hk hψ hψs s).norm hD fun p => ?_)
    simp only [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right ((hk s).bound p.1 p.2) (abs_nonneg _)

end Flights

/-- The weak equation of a solution of the integrated equation. -/
theorem IsDuhamel.weak {κ t b C b' C' : ℝ} {h a : ℝ → Vec3 → Vec3 → ℝ}
    (H : IsDuhamel κ t b C b' C' h a) {φ : Vec3 → Vec3 → ℝ} (hφ : IsTestFunction φ) {s₁ s₂ : ℝ}
    (h1 : 0 ≤ s₁) (h12 : s₁ ≤ s₂) (h2 : s₂ ≤ t) :
    (∫ p : Vec3 × Vec3, h s₂ p.1 p.2 * φ p.1 p.2 ∂phaseVol) -
        ∫ p : Vec3 × Vec3, h s₁ p.1 p.2 * φ p.1 p.2 ∂phaseVol =
      ∫ s in Icc s₁ s₂,
        (κ⁻¹ * (∫ p : Vec3 × Vec3, h s p.1 p.2 * freeTransport φ p.1 p.2 ∂phaseVol) -
          (κ ^ 2)⁻¹ * ∫ p : Vec3 × Vec3, a s p.1 p.2 * φ p.1 p.2 ∂phaseVol) := by
  have hφc : Continuous (Function.uncurry φ) := hφ.1.continuous
  have hθc := continuous_freeTransport hφ
  have hθs := hasCompactSupport_freeTransport hφ
  have hI := fun s => integrable_growth_mul H.growth hφc hφ.2 s
  have hIθ := fun s => integrable_growth_mul H.growth hθc hθs s
  have hIa := fun s => integrable_growth_mul H.growth_src hφc hφ.2 s
  have hsub : uIcc s₁ s₂ ⊆ Icc (0 : ℝ) t := by
    rw [uIcc_of_le h12]; exact Icc_subset_Icc h1 h2
  -- the product along the flights at a fixed time
  have hF : ∀ s, ∫ p : Vec3 × Vec3, h s p.1 p.2 * φ p.1 p.2 ∂phaseVol =
      ∫ p : Vec3 × Vec3, h s (p.1 + (s / κ) • p.2) p.2 * φ (p.1 + (s / κ) • p.2) p.2 ∂phaseVol :=
    fun s => (integral_flight (s / κ) (k := fun x v => h s x v * φ x v)
      ((H.growth s).continuous.mul hφc)).symm
  have hFI : ∀ s, Integrable (fun p : Vec3 × Vec3 =>
      h s (p.1 + (s / κ) • p.2) p.2 * φ (p.1 + (s / κ) • p.2) p.2) phaseVol := fun s =>
    (mp_flight (s / κ)).integrable_comp_of_integrable (hI s)
  let g : ℝ → Vec3 × Vec3 → ℝ := fun s p =>
    h s (p.1 + (s / κ) • p.2) p.2 * (κ⁻¹ * freeTransport φ (p.1 + (s / κ) • p.2) p.2) -
      (κ ^ 2)⁻¹ * a s (p.1 + (s / κ) • p.2) p.2 * φ (p.1 + (s / κ) • p.2) p.2
  have hg : ∀ s, ∫ p, g s p ∂phaseVol =
      κ⁻¹ * (∫ p : Vec3 × Vec3, h s p.1 p.2 * freeTransport φ p.1 p.2 ∂phaseVol) -
        (κ ^ 2)⁻¹ * ∫ p : Vec3 × Vec3, a s p.1 p.2 * φ p.1 p.2 ∂phaseVol := fun s => by
    have hc : Continuous (Function.uncurry fun x v : Vec3 =>
        κ⁻¹ * (h s x v * freeTransport φ x v) - (κ ^ 2)⁻¹ * (a s x v * φ x v)) :=
      (((H.growth s).continuous.mul hθc).const_mul _).sub
        (((H.growth_src s).continuous.mul hφc).const_mul _)
    have e1 := integral_flight (s / κ) hc
    rw [integral_sub ((hIθ s).const_mul _) ((hIa s).const_mul _), integral_const_mul,
      integral_const_mul] at e1
    rw [← e1]
    exact integral_congr_ae (ae_of_all _ fun p => by simp only [g]; ring)
  have hgI : Integrable (Function.uncurry g) ((volume.restrict (uIoc s₁ s₂)).prod phaseVol) := by
    have i1 := (integrable_flights H.growth hθc hθs H.measurable κ s₁ s₂).const_mul κ⁻¹
    have i2 := (integrable_flights H.growth_src hφc hφ.2 H.measurable_src κ s₁ s₂).const_mul
      (κ ^ 2)⁻¹
    refine (i1.sub i2).congr (ae_of_all _ fun q => ?_)
    simp only [g, Function.uncurry, Pi.sub_apply]
    ring
  have hflight : ∀ p : Vec3 × Vec3,
      h s₂ (p.1 + (s₂ / κ) • p.2) p.2 * φ (p.1 + (s₂ / κ) • p.2) p.2 -
        h s₁ (p.1 + (s₁ / κ) • p.2) p.2 * φ (p.1 + (s₁ / κ) • p.2) p.2 =
      ∫ s in s₁..s₂, g s p := fun p => by
    have hline : Continuous fun s : ℝ => (p.1 + (s / κ) • p.2, p.2) := by fun_prop
    refine product_rule_flight (H := fun s => h s (p.1 + (s / κ) • p.2) p.2)
      (Φ := fun s => φ (p.1 + (s / κ) • p.2) p.2) (A := fun s => a s (p.1 + (s / κ) • p.2) p.2)
      (Φ' := fun s => κ⁻¹ * freeTransport φ (p.1 + (s / κ) • p.2) p.2) (c := (κ ^ 2)⁻¹)
      (fun s => hasDerivAt_flight hφ κ p.1 p.2 s) ((hθc.comp hline).const_mul κ⁻¹) ?_ fun s hs => ?_
    · have hm : Measurable fun s : ℝ => (s, p.1 + (s / κ) • p.2, p.2) := by fun_prop
      refine (intervalIntegrable_const (c := C' * Real.exp (b' * normSq3 p.2))).mono_fun
        (H.measurable_src.comp hm).aestronglyMeasurable (ae_of_all _ fun r => ?_)
      simp only [Real.norm_eq_abs]
      exact ((H.growth_src r).bound _ p.2).trans (le_abs_self _)
    · have e1 := H.eq s (hsub hs) s₂ (hsub right_mem_uIcc) (p.1 + (s / κ) • p.2) p.2
      have e2 : ∀ r : ℝ, p.1 + (s / κ) • p.2 + ((r - s) / κ) • p.2 = p.1 + (r / κ) • p.2 := fun r => by
        rw [add_assoc, ← add_smul]
        congr 2
        ring
      simpa only [e2] using e1
  rw [hF s₂, hF s₁, ← integral_sub (hFI s₂) (hFI s₁), integral_congr_ae (ae_of_all _ hflight),
    ← intervalIntegral_integral_swap hgI, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le h12]
  exact intervalIntegral.integral_congr fun s _ => hg s

end HardSphereFluctuations.Lemma62.MildEvolution.MildEnergySolutionAux
