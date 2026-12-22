-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Background.Setting
import HardSphereFluctuations.Proofs.Background.FluxCorrectors.Solution
import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

/-!
# `L⁻¹` on the fluxes `A` and `J`, with all polynomial weights
-/

namespace HardSphereFluctuations.Proofs.Background

open scoped BigOperators
open MeasureTheory Set FluxCorrectorsAux

/-- `L h = λ h - M^{-1/2} 𝒦 (√M h)` for `h` with `√M h ∈ L²(dv)`: the collision integral converges at every
`v` and agrees with the kernel form. -/
theorem linearizedCollision_eq_kernel {h : Vec3 → ℝ} (hm : Measurable h)
    (hL2 : MemLp (fun v => Real.sqrt (unitMaxwellian v) * h v) 2 volume) (v : Vec3) :
    Integrable (linearizedIntegrand h v) ((volume : Measure Vec3).prod sphereMeasure3) ∧
      Real.sqrt (unitMaxwellian v) * linearizedCollision h v =
        collisionFreq v * (Real.sqrt (unitMaxwellian v) * h v) -
          kernelOp (fun w => Real.sqrt (unitMaxwellian w) * h w) v := by
  exact linearizedCollision_kernel_form hm hL2 v

/-- Two solutions of `L χ = f` orthogonal to the invariants agree almost everywhere. -/
theorem linearizedInverse_unique {f χ₁ χ₂ : Vec3 → ℝ} (h₁ : IsLinearizedInverse χ₁ f)
    (h₂ : IsLinearizedInverse χ₂ f) : χ₁ =ᵐ[volume] χ₂ := by
  obtain ⟨hu₁, ho₁, hs₁⟩ := solves_of_isLinearizedInverse h₁
  obtain ⟨hu₂, ho₂, hs₂⟩ := solves_of_isLinearizedInverse h₂
  filter_upwards [solvesL_unique hu₁ hu₂ ho₁ ho₂ hs₁ hs₂] with v hv
  exact mul_left_cancel₀ (sqrtM_pos v).ne' hv

theorem tracelessStress_inverse_exists (i j : Fin 3) :
    ∃ χ, IsLinearizedInverse χ (fun v => tracelessStress v i j) := by
  exact exists_inverse_of_tame (isTame_tracelessStress i j) (isOrth_tracelessStress i j)

theorem heatFluxMode_inverse_exists (i : Fin 3) :
    ∃ χ, IsLinearizedInverse χ (fun v => heatFluxMode v i) := by
  exact exists_inverse_of_tame (isTame_heatFluxMode i) (isOrth_heatFluxMode i)

/-- A solution of `L χ = f` with a polynomially bounded continuous `f` has a continuous version with
`√M χ` bounded by every inverse power of `m`. The equation `λ χ = K χ + f` then holds at every `v`. -/
theorem linearizedInverse_regular {f χ : Vec3 → ℝ} (hf : Continuous f)
    (hfb : ∃ (C : ℝ) (n : ℕ), ∀ v, |f v| ≤ C * weightM v ^ n) (hχ : IsLinearizedInverse χ f) :
    ∃ g : Vec3 → ℝ, Continuous g ∧ (fun v => Real.sqrt (unitMaxwellian v) * χ v) =ᵐ[volume] g ∧
      (∀ n : ℕ, ∃ C : ℝ, ∀ v, weightM v ^ n * |g v| ≤ C) ∧
      ∀ v, collisionFreq v * g v - ∫ w : Vec3, carlemanKernel 1 v w * g w =
        Real.sqrt (unitMaxwellian v) * f v := by
  obtain ⟨C, n, h⟩ := hfb
  have ht : IsTame f := ⟨hf, |C|, n, abs_nonneg C, fun v => (h v).trans
    (mul_le_mul (le_abs_self C) (weightM_pow_le n v) (pow_nonneg (weightM_pos v).le n) (abs_nonneg C))⟩
  obtain ⟨hu, ho, hs⟩ := solves_of_isLinearizedInverse hχ
  exact exists_regular_version ht hu ho hs

/-- The fluxes have continuous correctors with all weights, and their products with the fluxes are given by
the hard-sphere coefficients, (3.2). -/
theorem exists_fluxCorrector :
    ∃ (χA : Fin 3 → Fin 3 → Vec3 → ℝ) (χJ : Fin 3 → Vec3 → ℝ),
      IsFluxCorrector hardSphereViscosity hardSphereDiffusivity χA χJ := by
  obtain ⟨R, FA, FJ, hR, hFA, hFJ, hprod⟩ := exists_flux_products
  choose χA cA wA eA mA oA using fun i j =>
    exists_corrector (isTame_tracelessStress i j) (isOrth_tracelessStress i j)
  choose χJ cJ wJ eJ mJ oJ using fun i => exists_corrector (isTame_heatFluxMode i) (isOrth_heatFluxMode i)
  -- the correctors represent `𝓛⁻¹` of the fluxes
  have key : ∀ (f g : Vec3 → ℝ) (F : L2Vec3) (hg : MemLp g 2 volume), IsTame f → IsOrthToInvariants f →
      OrthModes g → (∀ v, collisionFreq v * g v - ∫ w : Vec3, carlemanKernel 1 v w * g w =
        Real.sqrt (unitMaxwellian v) * f v) →
      (F : Vec3 → ℝ) =ᵐ[volume] (fun v => Real.sqrt (unitMaxwellian v) * f v) → hg.toLp g = R F := by
    intro f g F hg tf hof hog he hF
    have hG := hg.coeFn_toLp
    have hs : SolvesL g (fun v => Real.sqrt (unitMaxwellian v) * f v) := ae_of_all _ he
    exact hR.unique F _ (tf.orthModes hof hF) (hog.congr hG.symm)
      (hs.congr hG.symm hF.symm)
  have hA : ∀ i j, (mA i j).toLp (χA i j) = R (FA i j) := fun i j =>
    key _ _ _ _ (isTame_tracelessStress i j) (isOrth_tracelessStress i j) (oA i j) (eA i j) (hFA i j)
  have hJ : ∀ i, (mJ i).toLp (χJ i) = R (FJ i) := fun i =>
    key _ _ _ _ (isTame_heatFluxMode i) (isOrth_heatFluxMode i) (oJ i) (eJ i) (hFJ i)
  have pair : ∀ (f g : Vec3 → ℝ) (F : L2Vec3) (hg : MemLp g 2 volume),
      (F : Vec3 → ℝ) =ᵐ[volume] (fun v => Real.sqrt (unitMaxwellian v) * f v) →
      ∫ v : Vec3, Real.sqrt (unitMaxwellian v) * f v * g v = inner ℝ F (hg.toLp g) := by
    intro f g F hg hF
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hF, hg.coeFn_toLp] with v h1 h2
    simp only [RCLike.inner_apply, conj_trivial]
    rw [h1, h2, mul_comm]
  refine ⟨χA, χJ, cA, cJ, fun n => ?_, fun n => ?_, eA, eJ, oA, oJ, fun i j k l => ?_, fun i j => ?_,
    fun i j k => ?_, fun i j k => ?_⟩
  · choose C hC using fun i j => wA i j n
    refine ⟨∑ i, ∑ j, |C i j|, fun i j v => (hC i j v).trans ((le_abs_self _).trans ?_)⟩
    exact (Finset.single_le_sum (f := fun j => |C i j|) (fun j _ => abs_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, |C i j|)
        (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i))
  · choose C hC using fun i => wJ i n
    refine ⟨∑ i, |C i|, fun i v => (hC i v).trans ((le_abs_self _).trans ?_)⟩
    exact Finset.single_le_sum (f := fun i => |C i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
  · rw [pair _ _ _ (mA k l) (hFA i j), hA, hprod.AA]
  · rw [pair _ _ _ (mJ j) (hFJ i), hJ, hprod.JJ]
  · rw [pair _ _ _ (mJ k) (hFA i j), hJ, hprod.AJ]
  · rw [pair _ _ _ (mA i j) (hFJ k), hA, hprod.JA]

theorem coefficients_pos : 0 < hardSphereViscosity ∧ 0 < hardSphereDiffusivity := by
  obtain ⟨_, _, _, _, _, _, h⟩ := exists_flux_products
  exact ⟨h.pos_ν, h.pos_D⟩

theorem hard_sphere_coefficients_proof :
    (∀ i j : Fin 3, ∃ χ, IsLinearizedInverse χ (fun v => tracelessStress v i j)) ∧
    (∀ i : Fin 3, ∃ χ, IsLinearizedInverse χ (fun v => heatFluxMode v i)) ∧
    (∀ f χ₁ χ₂ : Vec3 → ℝ, IsLinearizedInverse χ₁ f → IsLinearizedInverse χ₂ f →
      χ₁ =ᵐ[volume] χ₂) ∧
    0 < hardSphereViscosity ∧ 0 < hardSphereDiffusivity :=
  ⟨tracelessStress_inverse_exists, heatFluxMode_inverse_exists,
    fun _ _ _ h₁ h₂ => linearizedInverse_unique h₁ h₂, coefficients_pos⟩

end HardSphereFluctuations.Proofs.Background
