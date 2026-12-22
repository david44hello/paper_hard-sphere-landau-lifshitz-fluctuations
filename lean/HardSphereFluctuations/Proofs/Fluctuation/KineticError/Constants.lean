-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Fluctuation.KineticError.Bounds
public import HardSphereFluctuations.Lemma62.MildEnergySolution

@[expose] public section

/-!
# The energy of the exact solution and the constants
-/

namespace HardSphereFluctuations.Proofs.Fluctuation.KineticErrorAux

open scoped BigOperators ENNReal
open MeasureTheory Set
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Assembly
open HardSphereFluctuations.Lemma62.FunctionSolutions
open HardSphereFluctuations.Lemma62.FunctionSolutions.FieldFeaturesAux
open HardSphereFluctuations.Lemma62.MildEvolution

/-- The energy at time `0` and the noise norm of the exact solution, from (6.8) without source. -/
lemma mild_energy_bounds {T B δ κ₀ C₀ κ t E : ℝ} (hκ : 0 < κ) (hκκ : κ ≤ κ₀) (hδ : 0 < δ) (hC₀ : 0 < C₀)
    (hE : EnergyEstimate T B δ κ₀ C₀) {F g : ℝ → Vec3 → Vec3 → ℝ} (hF : IsTheorem41Background T B B κ F g)
    (ht : t ∈ Icc 0 T) {f : Vec3 → Vec3 → ℝ} (hf : IsKineticTest f) (hE0 : 0 ≤ E)
    (hfE : adjointEnergy δ f ≤ ENNReal.ofReal E) :
    adjointEnergy δ (mildEvolution κ F t f 0) ≤ ENNReal.ofReal ((C₀ + 1) * E) ∧
      ENNReal.ofReal (κ ^ 2)⁻¹ * ∫⁻ s in Icc (0 : ℝ) t, orthNorm (mildEvolution κ F t f s) ≤
        ENNReal.ofReal (δ⁻¹ * (C₀ * E)) := by
  rcases ht.1.eq_or_lt with h0 | h0
  · subst h0
    refine ⟨?_, ?_⟩
    · rw [MildEstimatesAux.evolution_terminal]
      exact hfE.trans (ENNReal.ofReal_le_ofReal (by nlinarith))
    · simp
  · have hsol := mildEvolution_isEnergySolution (δ := δ) hκ hF hf ht
    have hm : Measurable (Function.uncurry f) := by
      obtain ⟨b, C, _, h⟩ := hf
      exact h.continuous.measurable
    have h1 := hE κ hκ hκκ F g hF t h0 ht.2 f 0 _ hm measurable_const hsol
    rw [adjointSourceCost_zero, add_zero] at h1
    have h2 : ENNReal.ofReal C₀ * adjointEnergy δ f ≤ ENNReal.ofReal (C₀ * E) := by
      rw [ENNReal.ofReal_mul hC₀.le]
      exact mul_le_mul_right hfE _
    have h3 := h1.trans h2
    refine ⟨?_, ?_⟩
    · have h4 : adjointEnergy δ (mildEvolution κ F t f 0) ≤ ENNReal.ofReal (C₀ * E) :=
        ((le_iSup₂ (f := fun s (_ : s ∈ Icc (0 : ℝ) t) => adjointEnergy δ (mildEvolution κ F t f s))
          0 ⟨le_rfl, h0.le⟩).trans (le_add_of_nonneg_right zero_le)).trans h3
      exact h4.trans (ENNReal.ofReal_le_ofReal (by nlinarith))
    · have h4 := (le_add_of_nonneg_left zero_le).trans h3
      rw [ENNReal.ofReal_mul (inv_nonneg.mpr hδ.le)]
      calc ENNReal.ofReal (κ ^ 2)⁻¹ * ∫⁻ s in Icc (0 : ℝ) t, orthNorm (mildEvolution κ F t f s)
          ≤ ENNReal.ofReal (κ ^ 2)⁻¹ * (ENNReal.ofReal δ⁻¹ *
              ∫⁻ s in Icc (0 : ℝ) t, adjointDissipation δ (mildEvolution κ F t f s)) :=
            mul_le_mul_right (lintegral_orthNorm_le hδ _) _
        _ = ENNReal.ofReal δ⁻¹ * (ENNReal.ofReal (κ ^ 2)⁻¹ *
              ∫⁻ s in Icc (0 : ℝ) t, adjointDissipation δ (mildEvolution κ F t f s)) := by ring
        _ ≤ _ := mul_le_mul_right h4 _

/-- The sum of two contributions of order `κ²`, for `κ ≤ 1`. -/
lemma order_two_le {a b c d C₁ N κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hb : 0 ≤ b) :
    2 * (a * (C₁ * κ * N) ^ 2) + 2 * ((c * κ) ^ 2 * (2 * (d * N ^ 2) + 2 * (b * (C₁ * κ * N) ^ 2))) ≤
      (2 * a * C₁ ^ 2 + 2 * c ^ 2 * (2 * d + 2 * b * C₁ ^ 2)) * (κ * N) ^ 2 := by
  have h1 : κ ^ 2 ≤ 1 := pow_le_one₀ hκ.le hκ1
  have h2 : 0 ≤ 4 * c ^ 2 * b * C₁ ^ 2 * (κ * N) ^ 2 := by positivity
  have h3 := mul_le_mul_of_nonneg_left h1 h2
  linarith [show 2 * (a * (C₁ * κ * N) ^ 2) +
      2 * ((c * κ) ^ 2 * (2 * (d * N ^ 2) + 2 * (b * (C₁ * κ * N) ^ 2))) =
      2 * a * C₁ ^ 2 * (κ * N) ^ 2 + 4 * c ^ 2 * d * (κ * N) ^ 2 +
        4 * c ^ 2 * b * C₁ ^ 2 * (κ * N) ^ 2 * κ ^ 2 by ring,
    show (2 * a * C₁ ^ 2 + 2 * c ^ 2 * (2 * d + 2 * b * C₁ ^ 2)) * (κ * N) ^ 2 =
      2 * a * C₁ ^ 2 * (κ * N) ^ 2 + 4 * c ^ 2 * d * (κ * N) ^ 2 +
        4 * c ^ 2 * b * C₁ ^ 2 * (κ * N) ^ 2 * 1 by ring]

end HardSphereFluctuations.Proofs.Fluctuation.KineticErrorAux
