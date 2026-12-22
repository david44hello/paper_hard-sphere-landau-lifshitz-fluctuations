-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Fluctuation.Residual
public import HardSphereFluctuations.Proofs.Fluctuation.Tests
public import HardSphereFluctuations.Lemma62.MildEnergySolution
public import HardSphereFluctuations.Proofs.Fluctuation.StrongError.Difference
public import HardSphereFluctuations.Proofs.Fluctuation.StrongError.Estimate
import HardSphereFluctuations.Paper.EnergyTheorem

@[expose] public section

/-!
# The strong error (6.17)

Lemma 6.2 for the difference of the exact and the approximate backward solution.
-/

namespace HardSphereFluctuations.Proofs.Fluctuation

open scoped BigOperators ENNReal
open MeasureTheory Set
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Assembly

/-- The chosen backward solution solves the backward equations. -/
theorem backwardFluid_spec {ν D T : ℝ} {u : ℝ → Vec3 → Vec3} {θ p : ℝ → Vec3 → ℝ} (hν : 0 < ν) (hD : 0 < D)
    (hfluid : IsStrongFluidSolution ν D T u θ p) {t : ℝ} (ht : t ∈ Icc 0 T) (f : FluidTest) :
    IsBackwardFluid ν D u θ t (lerayField f.w) f.φ (backwardFluid ν D u θ t f) := by
  have h := backward_exists hν hD hfluid ht (lerayField_smooth f)
  unfold backwardFluid
  rw [dite_eq_left h]
  exact h.choose_spec

/-- The estimate of Lemma 6.2 holds with some constants. -/
theorem exists_energyEstimate {T B : ℝ} (hT : 0 < T) (hB : 0 ≤ B) (hLions : LionsTripleInput) :
    ∃ δ κ₀ C : ℝ, 0 < δ ∧ 0 < κ₀ ∧ 0 < C ∧ EnergyEstimate T B δ κ₀ C := by
  obtain ⟨δ, κ₀, C, hδ, hκ₀, hC, h⟩ := adjoint_two_weight_energy.{0} hT hB hB hLions
  exact ⟨δ, κ₀, C, hδ, hκ₀, hC, fun κ hκ hκle F g hF t ht htT f R k hf hR hk =>
    (((h κ hκ hκle F g hF).1 t ht htT f R hf hR).2 k hk)⟩

/-- The difference of two energy solutions is an energy solution. -/
theorem isEnergySolution_sub {κ t δ T B : ℝ} (hκ : 0 < κ) (htT : t ≤ T) {F g : ℝ → Vec3 → Vec3 → ℝ}
    (hF : IsTheorem41Background T B B κ F g) {f₁ f₂ : Vec3 → Vec3 → ℝ} {R₁ R₂ h₁ h₂ : ℝ → Vec3 → Vec3 → ℝ}
    (hδ : 0 < δ) (hR₁ : adjointSourceCost κ t R₁ < ⊤) (hR₂ : adjointSourceCost κ t R₂ < ⊤)
    (hm₁ : IsMeasurableOn t R₁) (hm₂ : IsMeasurableOn t R₂)
    (hs₁ : IsEnergySolution κ t δ F f₁ R₁ h₁) (hs₂ : IsEnergySolution κ t δ F f₂ R₂ h₂) :
    IsEnergySolution κ t δ F (fun x v => f₁ x v - f₂ x v) (fun s x v => R₁ s x v - R₂ s x v)
      (fun s x v => h₁ s x v - h₂ s x v) :=
  StrongErrorAux.energySolution_sub hκ hδ htT hF hm₁ hm₂ hR₁ hR₂ hs₁ hs₂

section

variable {ν D T : ℝ} {u : ℝ → Vec3 → Vec3} {θ p : ℝ → Vec3 → ℝ} {χA : Fin 3 → Fin 3 → Vec3 → ℝ}
  {χJ : Fin 3 → Vec3 → ℝ}

namespace StrongErrorAux

/-- The leading term starts from the test `H(ℙ w, φ)`. -/
theorem leadingTerm_terminal {t : ℝ} {f : FluidTest} {z : BackwardPair}
    (hz : IsBackwardFluid ν D u θ t (lerayField f.w) f.φ z) : leadingTerm z t = hydroKineticTest f := by
  funext x v
  unfold leadingTerm hydroKineticTest
  rw [funext (hz.terminal_w), hz.terminal_φ]

/-- At the terminal time the exact solution is the leading term. -/
theorem terminal_error {B δ κ t : ℝ} (hκ : 0 < κ) {F g : ℝ → Vec3 → Vec3 → ℝ}
    (hF : IsTheorem41Background T B B κ F g) (ht : t ∈ Icc 0 T) {f : FluidTest} {z : BackwardPair}
    (hz : IsBackwardFluid ν D u θ t (lerayField f.w) f.φ z) :
    adjointEnergy δ (fun x v => mildEvolution κ F t (hydroKineticTest f) t x v - leadingTerm z t x v) = 0 := by
  obtain ⟨b, C, -, -, hspec⟩ := MildEvolution.mildEvolution_spec hκ hF (hydroKineticTest_isKineticTest f)
  have e : (fun x v => mildEvolution κ F t (hydroKineticTest f) t x v - leadingTerm z t x v) = 0 := by
    funext x v
    rw [(hspec t ht).2.2.1, leadingTerm_terminal hz]
    exact sub_self _
  rw [e]
  exact FunctionSolutions.adjointEnergy_zero δ

/-- The constant of (6.17). -/
theorem const_sq {C₀ δ : ℝ} (hC₀ : 0 < C₀) (hδ : 0 < δ) (C₁ κ N : ℝ) :
    (Real.sqrt (2 + 4 * C₀ + 2 * C₀ * δ⁻¹) * C₁ * κ * N) ^ 2 =
      (2 + 4 * C₀ + 2 * C₀ * δ⁻¹) * (C₁ * κ * N) ^ 2 := by
  have h : Real.sqrt (2 + 4 * C₀ + 2 * C₀ * δ⁻¹) ^ 2 = 2 + 4 * C₀ + 2 * C₀ * δ⁻¹ :=
    Real.sq_sqrt (by positivity)
  calc _ = Real.sqrt (2 + 4 * C₀ + 2 * C₀ * δ⁻¹) ^ 2 * (C₁ * κ * N) ^ 2 := by ring
    _ = _ := by rw [h]

end StrongErrorAux

/-- (6.17): `sup_s ‖h^κ(s) - h₀(s)‖_𝖷 + ‖κ⁻¹ Q h^κ - χ‖_{L²([0, t], V_ϖ)} ≤ C κ N₅`. -/
theorem strong_error (hν : 0 < ν) (hD : 0 < D) (hT : 0 < T) (hfluid : IsStrongFluidSolution ν D T u θ p)
    (hχ : IsWeightedCorrector ν D χA χJ) {B δ κ₀ C₀ : ℝ} (hB : 0 ≤ B) (hδ : 0 < δ) (hκ₀ : 0 < κ₀) (hC₀ : 0 < C₀)
    (hE : EnergyEstimate T B δ κ₀ C₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ κ : ℝ, 0 < κ → κ ≤ min κ₀ 1 → ∀ F g : ℝ → Vec3 → Vec3 → ℝ,
      IsCloseBackground T B κ u θ F g → ∀ t ∈ Icc 0 T, ∀ f : FluidTest,
        (∀ s ∈ Icc 0 t, adjointEnergy δ (fun x v => mildEvolution κ F t (hydroKineticTest f) s x v -
            leadingTerm (backwardFluid ν D u θ t f) s x v) ≤ ENNReal.ofReal ((C * κ * testNorm5 f) ^ 2)) ∧
        ∫⁻ s in Icc 0 t, weightedSqNorm (fun v => collisionFreq v * halfMaxwellian v)
            (projOrthXV fun x v => κ⁻¹ * mildEvolution κ F t (hydroKineticTest f) s x v -
              microTerm χA χJ (backwardFluid ν D u θ t f) s x v) ≤
          ENNReal.ofReal ((C * κ * testNorm5 f) ^ 2) := by
  obtain ⟨C₁, hC₁, H⟩ := approxTerm_isEnergySolution hν hD hT hfluid hχ hB hδ
  refine ⟨Real.sqrt (2 + 4 * C₀ + 2 * C₀ * δ⁻¹) * C₁, by positivity, fun κ hκ hκle F g hF t ht f => ?_⟩
  have hz := backwardFluid_spec hν hD hfluid ht f
  rcases ht.1.eq_or_lt with h0 | h0
  · subst h0
    refine ⟨fun s hs => ?_, ?_⟩
    · obtain rfl : s = 0 := le_antisymm hs.2 hs.1
      rw [StrongErrorAux.terminal_error hκ hF.1 ht hz]
      exact zero_le
    · rw [Icc_self, Measure.restrict_singleton]
      simp
  · obtain ⟨⟨R, hR, ha, hcost⟩, happ⟩ := H κ hκ (hκle.trans (min_le_right _ _)) F g hF t h0 ht.2 _ _ _ _ hz
      (lerayField_size5 f)
    have hh := MildEvolution.mildEvolution_isEnergySolution (δ := δ) hκ hF.1
      (hydroKineticTest_isKineticTest f) ht
    obtain ⟨r1, r2⟩ := StrongErrorAux.compare_solutions (h₀ := leadingTerm (backwardFluid ν D u θ t f)) hκ
      (hκle.trans (min_le_left _ _)) hδ hC₀ hE hF.1 h0 ht.2 (sq_nonneg _) ha hh hR hcost
      (fun s hs => StrongErrorAux.measurable_leadingTerm hz hs) (StrongErrorAux.leadingTerm_terminal hz) happ
      (fun s hs => projOrth_approxTerm hχ hz κ hs)
    have hsq := sq_nonneg (C₁ * κ * testNorm5 f)
    have hd : 0 ≤ 2 * C₀ * δ⁻¹ := by positivity
    rw [StrongErrorAux.const_sq hC₀ hδ]
    exact ⟨fun s hs => (r1 s hs).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (by linarith) hsq)),
      r2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) hsq))⟩

end

end HardSphereFluctuations.Proofs.Fluctuation
