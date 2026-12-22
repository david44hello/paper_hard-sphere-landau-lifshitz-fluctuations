-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Fluctuation.Setting
public import HardSphereFluctuations.Proofs.Fluctuation.Corrector.Symmetry
import HardSphereFluctuations.Lemma62.H2_Basic
import HardSphereFluctuations.Lemma62.H2_LinBoltz
import HardSphereFluctuations.Proofs.Background.FluxCorrectors
import HardSphereFluctuations.Proofs.Background.FluxCorrectors.Collision
import HardSphereFluctuations.Proofs.Background.FluxCorrectors.Continuity
import HardSphereFluctuations.Proofs.Fluctuation.Corrector.Decay
import HardSphereFluctuations.Proofs.OperatorAndBackground
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The corrector for given gradients against the fluxes and the invariants

`rootCorrector = √M χ` is a finite sum of the flux correctors, and `fluxSum = G : A + J · ψ / c = L χ`.
-/

namespace HardSphereFluctuations.Proofs.Fluctuation.CorrectorAux

open scoped BigOperators
open MeasureTheory Set HardSphereFluctuations.Lemma62.H2
open HardSphereFluctuations.Proofs.Background
open HardSphereFluctuations.Proofs.Background.FluxCorrectorsAux

/-! ### Finite sums -/

/-- `√M χ = ∑ G_{ij} χA_{ij} + ∑ ψ_i χJ_i / c`. -/
noncomputable def rootCorrector (χA : Fin 3 → Fin 3 → Vec3 → ℝ) (χJ : Fin 3 → Vec3 → ℝ)
    (G : Fin 3 → Fin 3 → ℝ) (ψ : Vec3) (v : Vec3) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, G i j * χA i j v + ∑ i : Fin 3, ψ i / thermalHeatCapacity * χJ i v

/-- `G : A + J · ψ / c`. -/
noncomputable def fluxSum (G : Fin 3 → Fin 3 → ℝ) (ψ : Vec3) (v : Vec3) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, G i j * tracelessStress v i j +
    ∑ i : Fin 3, ψ i / thermalHeatCapacity * heatFluxMode v i

section Sums

variable {χA : Fin 3 → Fin 3 → Vec3 → ℝ} {χJ : Fin 3 → Vec3 → ℝ}

lemma root_eq (G : Fin 3 → Fin 3 → ℝ) (ψ v : Vec3) :
    Real.sqrt (unitMaxwellian v) * correctorVel χA χJ G ψ v = rootCorrector χA χJ G ψ v :=
  mul_inv_cancel_left₀ (sqrtM_pos v).ne' _

/-- The integral of a function against a finite sum of correctors. -/
lemma integral_mul_rootCorrector {p : Vec3 → ℝ} (hA : ∀ i j, Integrable (fun v => p v * χA i j v) volume)
    (hJ : ∀ i, Integrable (fun v => p v * χJ i v) volume) (G : Fin 3 → Fin 3 → ℝ) (ψ : Vec3) :
    ∫ v : Vec3, p v * rootCorrector χA χJ G ψ v =
      ∑ i : Fin 3, ∑ j : Fin 3, G i j * (∫ v : Vec3, p v * χA i j v) +
        ∑ i : Fin 3, ψ i / thermalHeatCapacity * (∫ v : Vec3, p v * χJ i v) := by
  have e : ∀ v, p v * rootCorrector χA χJ G ψ v = ∑ i : Fin 3, ∑ j : Fin 3, G i j * (p v * χA i j v) +
      ∑ i : Fin 3, ψ i / thermalHeatCapacity * (p v * χJ i v) := fun v => by
    simp only [rootCorrector, Fin.sum_univ_three]; ring
  have iA : ∀ i j, Integrable (fun v => G i j * (p v * χA i j v)) volume := fun i j => (hA i j).const_mul _
  have iJ : ∀ i, Integrable (fun v => ψ i / thermalHeatCapacity * (p v * χJ i v)) volume := fun i =>
    (hJ i).const_mul _
  have iS : ∀ i, Integrable (fun v => ∑ j : Fin 3, G i j * (p v * χA i j v)) volume := fun i =>
    integrable_finsetSum _ fun j _ => iA i j
  simp only [e]
  rw [integral_add (integrable_finsetSum _ fun i _ => iS i) (integrable_finsetSum _ fun i _ => iJ i),
    integral_finsetSum _ fun i _ => iS i, integral_finsetSum _ fun i _ => iJ i]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => iA i j]
    exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
  · exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _

lemma continuous_rootCorrector (hA : ∀ i j, Continuous (χA i j)) (hJ : ∀ i, Continuous (χJ i))
    (G : Fin 3 → Fin 3 → ℝ) (ψ : Vec3) : Continuous (rootCorrector χA χJ G ψ) :=
  (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => continuous_const.mul (hA i j)).add
    (continuous_finsetSum _ fun i _ => continuous_const.mul (hJ i))

lemma memLp_rootCorrector (hA : ∀ i j, MemLp (χA i j) 2 volume) (hJ : ∀ i, MemLp (χJ i) 2 volume)
    (G : Fin 3 → Fin 3 → ℝ) (ψ : Vec3) : MemLp (rootCorrector χA χJ G ψ) 2 volume :=
  (memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun j _ => (hA i j).const_mul (G i j)).add
    (memLp_finsetSum _ fun i _ => (hJ i).const_mul (ψ i / thermalHeatCapacity))

lemma isTame_sum {ι : Type*} (s : Finset ι) {f : ι → Vec3 → ℝ} (h : ∀ i, IsTame (f i)) :
    IsTame (fun v => ∑ i ∈ s, f i v) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (IsTame.const 0).congr fun v => by simp
  | insert i s hi ih => exact ((h i).add ih).congr fun v => by rw [Finset.sum_insert hi]

lemma isTame_fluxSum (G : Fin 3 → Fin 3 → ℝ) (ψ : Vec3) : IsTame (fluxSum G ψ) :=
  (isTame_sum _ fun i => isTame_sum _ fun j => (isTame_tracelessStress i j).const_mul (G i j)).add
    (isTame_sum _ fun i => (isTame_heatFluxMode i).const_mul (ψ i / thermalHeatCapacity))

lemma sqrtM_mul_fluxSum (G : Fin 3 → Fin 3 → ℝ) (ψ v : Vec3) :
    Real.sqrt (unitMaxwellian v) * fluxSum G ψ v =
      rootCorrector (fun i j w => Real.sqrt (unitMaxwellian w) * tracelessStress w i j)
        (fun i w => Real.sqrt (unitMaxwellian w) * heatFluxMode w i) G ψ v := by
  simp only [rootCorrector, fluxSum, Fin.sum_univ_three]; ring

/-- `M^{-1/2} M^{1/4} = C e^{|v|²/8}`. -/
lemma inv_sqrtM_mul_quarter : ∃ C : ℝ, 0 ≤ C ∧ ∀ v : Vec3,
    (Real.sqrt (unitMaxwellian v))⁻¹ * unitMaxwellian v ^ ((1 : ℝ) / 4) = C * Real.exp (normSq3 v / 8) := by
  refine ⟨((2 * Real.pi) ^ (-(3 : ℝ) / 2)) ^ (-(1 : ℝ) / 4), by positivity, fun v => ?_⟩
  have e : (Real.sqrt (unitMaxwellian v))⁻¹ * unitMaxwellian v ^ ((1 : ℝ) / 4) =
      unitMaxwellian v ^ (-(1 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (M_pos v).le, ← Real.rpow_add (M_pos v)]; norm_num
  rw [e, M_rpow]
  congr 2; ring

/-- The corrector grows at most as `e^{|v|²/8}`. -/
theorem slow_correctorVel (cA : ∀ i j, Continuous (χA i j)) (cJ : ∀ i, Continuous (χJ i))
    (hA : ∃ C : ℝ, ∀ i j v, |χA i j v| ≤ C * unitMaxwellian v ^ ((1 : ℝ) / 4))
    (hJ : ∃ C : ℝ, ∀ i v, |χJ i v| ≤ C * unitMaxwellian v ^ ((1 : ℝ) / 4))
    (G : Fin 3 → Fin 3 → ℝ) (ψ : Vec3) : Slow (correctorVel χA χJ G ψ) := by
  obtain ⟨CA, hA⟩ := hA
  obtain ⟨CJ, hJ⟩ := hJ
  obtain ⟨C, hC, hM⟩ := inv_sqrtM_mul_quarter
  have hq : ∀ v, 0 < unitMaxwellian v ^ ((1 : ℝ) / 4) := quarterM_pos
  set K : ℝ := ∑ i : Fin 3, ∑ j : Fin 3, |G i j| * |CA| + ∑ i : Fin 3, |ψ i / thermalHeatCapacity| * |CJ|
    with hK
  have hK0 : 0 ≤ K := by positivity
  have hr : ∀ v, |rootCorrector χA χJ G ψ v| ≤ K * unitMaxwellian v ^ ((1 : ℝ) / 4) := fun v => by
    have hA' : ∀ i j, |G i j * χA i j v| ≤ |G i j| * |CA| * unitMaxwellian v ^ ((1 : ℝ) / 4) := fun i j => by
      rw [abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((hA i j v).trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) (hq v).le)) (abs_nonneg _)
    have hJ' : ∀ i, |ψ i / thermalHeatCapacity * χJ i v| ≤
        |ψ i / thermalHeatCapacity| * |CJ| * unitMaxwellian v ^ ((1 : ℝ) / 4) := fun i => by
      rw [abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((hJ i v).trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) (hq v).le)) (abs_nonneg _)
    rw [hK, add_mul, Finset.sum_mul, Finset.sum_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [Finset.sum_mul]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hA' i j)
    · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hJ' i)
  refine ⟨(continuous_sqrtM.inv₀ fun v => (sqrtM_pos v).ne').mul (continuous_rootCorrector cA cJ G ψ),
    K * C, mul_nonneg hK0 hC, fun v => ?_⟩
  change |(Real.sqrt (unitMaxwellian v))⁻¹ * rootCorrector χA χJ G ψ v| ≤ _
  rw [abs_mul, abs_of_pos (inv_pos.mpr (sqrtM_pos v)), mul_assoc, ← hM v]
  calc (Real.sqrt (unitMaxwellian v))⁻¹ * |rootCorrector χA χJ G ψ v|
      ≤ (Real.sqrt (unitMaxwellian v))⁻¹ * (K * unitMaxwellian v ^ ((1 : ℝ) / 4)) :=
        mul_le_mul_of_nonneg_left (hr v) (inv_pos.mpr (sqrtM_pos v)).le
    _ = _ := by ring

end Sums

/-! ### Flux correctors -/

section Flux

variable {ν D : ℝ} {χA : Fin 3 → Fin 3 → Vec3 → ℝ} {χJ : Fin 3 → Vec3 → ℝ}

lemma memLp_A (h : IsFluxCorrector ν D χA χJ) (i j : Fin 3) : MemLp (χA i j) 2 volume := by
  obtain ⟨C, hC⟩ := h.weight_A 2
  exact memLp_of_weight (h.continuous_A i j) fun v => hC i j v

lemma memLp_J (h : IsFluxCorrector ν D χA χJ) (i : Fin 3) : MemLp (χJ i) 2 volume := by
  obtain ⟨C, hC⟩ := h.weight_J 2
  exact memLp_of_weight (h.continuous_J i) fun v => hC i v

lemma memLp_root (h : IsFluxCorrector ν D χA χJ) (G : Fin 3 → Fin 3 → ℝ) (ψ : Vec3) :
    MemLp (rootCorrector χA χJ G ψ) 2 volume := memLp_rootCorrector (memLp_A h) (memLp_J h) G ψ

/-- `L χ = G : A + J · ψ / c` at every `v`. -/
theorem linearizedCollision_eq_fluxSum (h : IsFluxCorrector ν D χA χJ) (G : Fin 3 → Fin 3 → ℝ) (ψ v : Vec3) :
    Integrable (linearizedIntegrand (correctorVel χA χJ G ψ) v) ((volume : Measure Vec3).prod sphereMeasure3) ∧
      linearizedCollision (correctorVel χA χJ G ψ) v = fluxSum G ψ v := by
  have hr : (fun w => Real.sqrt (unitMaxwellian w) * correctorVel χA χJ G ψ w) = rootCorrector χA χJ G ψ :=
    funext fun w => root_eq G ψ w
  have hm : Measurable (correctorVel χA χJ G ψ) := ((continuous_sqrtM.inv₀ fun v => (sqrtM_pos v).ne').mul
    (continuous_rootCorrector h.continuous_A h.continuous_J G ψ)).measurable
  obtain ⟨_, _, hrow⟩ := kernel_row_L2 zero_lt_one one_lt_two
  obtain ⟨hi, hk⟩ := linearizedCollision_eq_kernel hm (by rw [hr]; exact memLp_root h G ψ) v
  refine ⟨hi, mul_left_cancel₀ (sqrtM_pos v).ne' ?_⟩
  have eA : ∀ i j, ∫ w : Vec3, carlemanKernel 1 v w * χA i j w =
      collisionFreq v * χA i j v - Real.sqrt (unitMaxwellian v) * tracelessStress v i j := fun i j => by
    linarith [h.equation_A i j v]
  have eJ : ∀ i, ∫ w : Vec3, carlemanKernel 1 v w * χJ i w =
      collisionFreq v * χJ i v - Real.sqrt (unitMaxwellian v) * heatFluxMode v i := fun i => by
    linarith [h.equation_J i v]
  rw [hk, hr, root_eq]
  unfold kernelOp
  simp only [smul_eq_mul]
  rw [integral_mul_rootCorrector (fun i j => (hrow v _ (memLp_A h i j)).1)
    (fun i => (hrow v _ (memLp_J h i)).1) G ψ]
  simp only [eA, eJ, rootCorrector, fluxSum, Fin.sum_univ_three]
  ring

/-- `⟨f χ⟩ = ∫ √M f √M χ dv`. -/
lemma integral_M_mul_corrector (f : Vec3 → ℝ) (G : Fin 3 → Fin 3 → ℝ) (ψ : Vec3) :
    ∫ v : Vec3, unitMaxwellian v * (f v * correctorVel χA χJ G ψ v) =
      ∫ v : Vec3, Real.sqrt (unitMaxwellian v) * f v * rootCorrector χA χJ G ψ v :=
  integral_congr_ae (ae_of_all _ fun v => by
    simp only
    rw [← root_eq]
    linear_combination -(f v * correctorVel χA χJ G ψ v) * sqrtM_mul_self v)

lemma integral_stress_root (h : IsFluxCorrector ν D χA χJ) (G : Fin 3 → Fin 3 → ℝ) (ψ : Vec3) (k l : Fin 3) :
    ∫ v : Vec3, Real.sqrt (unitMaxwellian v) * tracelessStress v k l * rootCorrector χA χJ G ψ v =
      ν * ∑ i : Fin 3, ∑ j : Fin 3, isotropicRank4 k l i j * G i j := by
  have hp := (isTame_tracelessStress k l).memLp
  rw [integral_mul_rootCorrector (fun i j => integrable_mul_of_memLp hp (memLp_A h i j))
    (fun i => integrable_mul_of_memLp hp (memLp_J h i))]
  simp only [h.flux_AA, h.flux_AJ, mul_zero, Finset.sum_const_zero, add_zero, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma integral_heat_root (h : IsFluxCorrector ν D χA χJ) (G : Fin 3 → Fin 3 → ℝ) (ψ : Vec3) (l : Fin 3) :
    ∫ v : Vec3, Real.sqrt (unitMaxwellian v) * heatFluxMode v l * rootCorrector χA χJ G ψ v = D * ψ l := by
  have hp := (isTame_heatFluxMode l).memLp
  rw [integral_mul_rootCorrector (fun i j => integrable_mul_of_memLp hp (memLp_A h i j))
    (fun i => integrable_mul_of_memLp hp (memLp_J h i))]
  simp only [h.flux_JA, h.flux_JJ, mul_zero, Finset.sum_const_zero, zero_add, Fin.sum_univ_three]
  fin_cases l <;> simp [kroneckerDelta, thermalHeatCapacity] <;> ring

/-- A function orthogonal to the modes is orthogonal to `√M` times every collision invariant. -/
lemma integral_invariant_of_orth {g : Vec3 → ℝ} (hg : MemLp g 2 volume)
    (ho : ∀ n : Fin 5, ∫ v : Vec3, invMode n v * g v = 0) (α d : ℝ) (b : Vec3) :
    ∫ v : Vec3, Real.sqrt (unitMaxwellian v) * collisionInvariant α b d v * g v = 0 := by
  obtain ⟨c, hc⟩ := collisionInvariant_eq_sum α d b
  have e : ∀ v : Vec3, Real.sqrt (unitMaxwellian v) * collisionInvariant α b d v * g v =
      ∑ n : Fin 5, c n * (invMode n v * g v) := fun v => by
    rw [hc]; simp only [invMode, Fin.sum_univ_five]; ring
  simp only [e]
  rw [integral_finsetSum _ fun n _ =>
    (integrable_mul_of_memLp (F := invMode n) (isTame_invBasis n).memLp hg).const_mul (c n)]
  exact Finset.sum_eq_zero fun n _ => by rw [integral_const_mul, ho n, mul_zero]

lemma integral_invariant_root (h : IsFluxCorrector ν D χA χJ) (G : Fin 3 → Fin 3 → ℝ) (ψ : Vec3)
    (α d : ℝ) (b : Vec3) :
    ∫ v : Vec3, Real.sqrt (unitMaxwellian v) * collisionInvariant α b d v * rootCorrector χA χJ G ψ v = 0 := by
  have hp := (isTame_collisionInvariant α d b).memLp
  rw [integral_mul_rootCorrector (fun i j => integrable_mul_of_memLp hp (memLp_A h i j))
    (fun i => integrable_mul_of_memLp hp (memLp_J h i))]
  simp only [fun i j => integral_invariant_of_orth (memLp_A h i j) (h.orth_A i j) α d b,
    fun i => integral_invariant_of_orth (memLp_J h i) (h.orth_J i) α d b, mul_zero, Finset.sum_const_zero,
    add_zero]

/-- `⟨χ₂ (G₁ : A + J · ψ₁ / c)⟩` by the flux products (3.2). -/
theorem integral_corrector_mul_fluxSum (h : IsFluxCorrector ν D χA χJ) (G₁ G₂ : Fin 3 → Fin 3 → ℝ)
    (ψ₁ ψ₂ : Vec3) :
    ∫ v : Vec3, unitMaxwellian v * (correctorVel χA χJ G₂ ψ₂ v * fluxSum G₁ ψ₁ v) =
      ∑ i : Fin 3, ∑ j : Fin 3, G₁ i j * (ν * ∑ k : Fin 3, ∑ l : Fin 3, isotropicRank4 i j k l * G₂ k l) +
        ∑ i : Fin 3, ψ₁ i / thermalHeatCapacity * (D * ψ₂ i) := by
  have e : ∀ v, unitMaxwellian v * (correctorVel χA χJ G₂ ψ₂ v * fluxSum G₁ ψ₁ v) =
      rootCorrector χA χJ G₂ ψ₂ v * rootCorrector
        (fun i j w => Real.sqrt (unitMaxwellian w) * tracelessStress w i j)
        (fun i w => Real.sqrt (unitMaxwellian w) * heatFluxMode w i) G₁ ψ₁ v := fun v => by
    rw [← sqrtM_mul_fluxSum, ← root_eq]
    linear_combination -(correctorVel χA χJ G₂ ψ₂ v * fluxSum G₁ ψ₁ v) * sqrtM_mul_self v
  have hq := memLp_root h G₂ ψ₂
  simp only [e]
  rw [integral_mul_rootCorrector
    (fun i j => integrable_mul_of_memLp hq (isTame_tracelessStress i j).memLp)
    (fun i => integrable_mul_of_memLp hq (isTame_heatFluxMode i).memLp)]
  simp only [mul_comm (rootCorrector χA χJ G₂ ψ₂ _), integral_stress_root h, integral_heat_root h]

/-- The stress moment, the momentum moment and the heat-flux moment of the corrector. -/
theorem integral_transport_moments (h : IsFluxCorrector ν D χA χJ) (G : Fin 3 → Fin 3 → ℝ) (ψ : Vec3)
    (k l : Fin 3) :
    ∫ v : Vec3, unitMaxwellian v * (v k * v l * correctorVel χA χJ G ψ v) =
        ν * ∑ i : Fin 3, ∑ j : Fin 3, isotropicRank4 k l i j * G i j ∧
      ∫ v : Vec3, unitMaxwellian v * (v l * correctorVel χA χJ G ψ v) = 0 ∧
      ∫ v : Vec3, unitMaxwellian v * (energyMode v * v l * correctorVel χA χJ G ψ v) = D * ψ l := by
  have hq := memLp_root h G ψ
  refine ⟨?_, ?_, ?_⟩
  · rw [integral_M_mul_corrector (fun v => v k * v l)]
    have e : ∀ v : Vec3, Real.sqrt (unitMaxwellian v) * (v k * v l) * rootCorrector χA χJ G ψ v =
        Real.sqrt (unitMaxwellian v) * tracelessStress v k l * rootCorrector χA χJ G ψ v +
          Real.sqrt (unitMaxwellian v) * collisionInvariant (5 / 3 * kroneckerDelta k l) 0
            (2 / 3 * kroneckerDelta k l) v * rootCorrector χA χJ G ψ v := fun v => by
      simp only [tracelessStress, collisionInvariant, energyMode, dot3, Pi.zero_apply, zero_mul,
        Finset.sum_const_zero]
      ring
    simp only [e]
    rw [integral_add (integrable_mul_of_memLp (isTame_tracelessStress k l).memLp hq)
      (integrable_mul_of_memLp (isTame_collisionInvariant _ _ _).memLp hq), integral_stress_root h,
      integral_invariant_root h, add_zero]
  · rw [integral_M_mul_corrector (fun v => v l), ← integral_invariant_root h G ψ 0 0 (Pi.single l 1)]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp [collisionInvariant, dot3, Pi.single_apply]
  · rw [integral_M_mul_corrector (fun v => energyMode v * v l), ← integral_heat_root h G ψ l]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only [heatFluxMode]; ring

end Flux

end HardSphereFluctuations.Proofs.Fluctuation.CorrectorAux
