-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.Background
import HardSphereFluctuations.Proofs.Background.Main
import HardSphereFluctuations.Proofs.Background.Positivity

@[expose] public section

/-!
# One solution for all Sobolev orders

The solutions that Theorem 4.1 gives for different orders `s` agree by uniqueness.
-/

namespace HardSphereFluctuations.Proofs.Background

open scoped BigOperators ZeroAtInfty
open MeasureTheory Set

/-- A path `m⁴ g` in `C₀(ℝ³_v, H^s_x)` gives the bound `|M + κ √M g| ≤ C √M`. -/
theorem abs_density_le_of_path {s : ℕ} (hs : 2 ≤ s) {κ T : ℝ} (hκ : 0 < κ) {F g : ℝ → Vec3 → Vec3 → ℝ}
    (hF : ∀ t ∈ Icc 0 T, ∀ x v : Vec3,
      F t x v = unitMaxwellian v + κ * Real.sqrt (unitMaxwellian v) * g t x v)
    (G : C(Icc (0 : ℝ) T, C₀(Vec3, Hs s)))
    (hG : ∀ (t : Icc (0 : ℝ) T) (x v : Vec3), (G t v).eval x = weightM v ^ 4 * g t x v) :
    ∃ C : ℝ, ∀ t ∈ Icc 0 T, ∀ x v : Vec3, |F t x v| ≤ C * Real.sqrt (unitMaxwellian v) := by
  obtain ⟨Cev, E, hCev, hE, hEb⟩ := exists_evalCLM hs
  refine ⟨1 + κ * (Cev * ‖G‖), fun t ht x v => ?_⟩
  have hsq := Real.sqrt_nonneg (unitMaxwellian v)
  have hM := Real.mul_self_sqrt (maxwellian_pos v).le
  have hsq1 : Real.sqrt (unitMaxwellian v) ≤ 1 := Real.sqrt_le_one.mpr (maxwellian_le_one v)
  have hm : 1 ≤ weightM v ^ 4 := by
    have h0 : 0 ≤ normSq3 v := by
      unfold normSq3 dot3
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
    exact one_le_pow₀ (Real.one_le_sqrt.mpr (by linarith))
  have hg : |g t x v| ≤ Cev * ‖G‖ := by
    have h1 : |weightM v ^ 4 * g t x v| ≤ Cev * ‖G‖ := by
      rw [← hG ⟨t, ht⟩ x v, ← hE]
      calc |E x (G ⟨t, ht⟩ v)| ≤ ‖E x‖ * ‖G ⟨t, ht⟩ v‖ := (E x).le_opNorm _
        _ ≤ Cev * ‖G‖ := mul_le_mul (hEb x)
            (((G ⟨t, ht⟩).toBCF.norm_coe_le_norm v).trans (G.norm_coe_le_norm ⟨t, ht⟩))
            (norm_nonneg _) hCev
    rw [abs_mul, abs_of_nonneg (by linarith)] at h1
    nlinarith [abs_nonneg (g t x v)]
  have h1 : |κ * Real.sqrt (unitMaxwellian v) * g t x v| ≤
      κ * Real.sqrt (unitMaxwellian v) * (Cev * ‖G‖) := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hκ.le hsq)]
    exact mul_le_mul_of_nonneg_left hg (mul_nonneg hκ.le hsq)
  have h2 : |unitMaxwellian v| ≤ Real.sqrt (unitMaxwellian v) := by
    rw [abs_of_pos (maxwellian_pos v)]
    nlinarith
  rw [hF t ht x v]
  calc |unitMaxwellian v + κ * Real.sqrt (unitMaxwellian v) * g t x v| ≤ |unitMaxwellian v| +
        |κ * Real.sqrt (unitMaxwellian v) * g t x v| := abs_add_le _ _
    _ ≤ (1 + κ * (Cev * ‖G‖)) * Real.sqrt (unitMaxwellian v) := by linarith

theorem background_theorem_uniform_proof {T : ℝ} (hT : 0 < T) {u : ℝ → Vec3 → Vec3}
    {θ p : ℝ → Vec3 → ℝ}
    (hfluid : IsStrongFluidSolution hardSphereViscosity hardSphereDiffusivity T u θ p) :
    ∃ (κ₁ : ℝ) (F g : ℝ → ℝ → Vec3 → Vec3 → ℝ), 0 < κ₁ ∧
      (∀ κ : ℝ, 0 < κ → κ ≤ κ₁ →
        IsClassicalBoltzmannSolution κ T (F κ) ∧
        (∀ t ∈ Icc 0 T, ∀ x v : Vec3, 0 ≤ F κ t x v) ∧
        (∀ x v : Vec3, F κ 0 x v =
          unitMaxwellian v * secondOrderFactor κ (hydroAmplitude (u 0 x) (θ 0 x) v)) ∧
        (∀ t ∈ Icc 0 T, ∀ x v : Vec3,
          F κ t x v = unitMaxwellian v + κ * Real.sqrt (unitMaxwellian v) * g κ t x v)) ∧
      ∀ s : ℕ, 5 ≤ s → ∃ κ₀ C : ℝ, 0 < κ₀ ∧ κ₀ ≤ κ₁ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        (∀ t ∈ Icc 0 T, ∀ v : Vec3, ∃ r : Hs s,
          (∀ x : Vec3, r.eval x =
            g κ t x v - Real.sqrt (unitMaxwellian v) * hydroAmplitude (u t x) (θ t x) v) ∧
          weightM v ^ 4 * ‖r‖ ≤ C * κ) ∧
        ∃ G : C(Icc (0 : ℝ) T, C₀(Vec3, Hs s)), ∀ (t : Icc (0 : ℝ) T) (x v : Vec3),
          (G t v).eval x = weightM v ^ 4 * g κ t x v := by
  obtain ⟨κ₁, C₁, hκ₁, h₁⟩ := background_theorem_proof hT hfluid (s := 5) le_rfl
  choose! F g hFg using h₁
  refine ⟨κ₁, F, g, hκ₁, fun κ hκ hle => ?_, fun s hs => ?_⟩
  · obtain ⟨ha, hb, hc, hd, -⟩ := hFg κ hκ hle
    exact ⟨ha, hb, hc, hd⟩
  obtain ⟨κ₂, C₂, hκ₂, h₂⟩ := background_theorem_proof hT hfluid hs
  refine ⟨min κ₁ κ₂, C₂, lt_min hκ₁ hκ₂, min_le_left _ _, fun κ hκ hle => ?_⟩
  obtain ⟨hcl, -, hini, hdec, -, G, hG⟩ := hFg κ hκ (hle.trans (min_le_left _ _))
  obtain ⟨F', g', hcl', -, hini', hdec', herr', G', hG'⟩ := h₂ κ hκ (hle.trans (min_le_right _ _))
  obtain ⟨B, hB⟩ := abs_density_le_of_path (by norm_num) hκ hdec G hG
  obtain ⟨B', hB'⟩ := abs_density_le_of_path (by omega) hκ hdec' G' hG'
  have hsq0 : ∀ v : Vec3, 0 ≤ Real.sqrt (unitMaxwellian v) := fun v => Real.sqrt_nonneg _
  have hFF := background_unique_proof (C := max B B') hκ hT hcl hcl'
    (fun t ht x v => (hB t ht x v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hsq0 v)))
    (fun t ht x v => (hB' t ht x v).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hsq0 v)))
    (fun x v => (hini x v).trans (hini' x v).symm)
  have hgg : ∀ t ∈ Icc 0 T, ∀ x v : Vec3, g κ t x v = g' t x v := fun t ht x v => by
    have h := hFF t ht x v
    rw [hdec t ht x v, hdec' t ht x v] at h
    have hne : κ * Real.sqrt (unitMaxwellian v) ≠ 0 :=
      mul_ne_zero hκ.ne' (Real.sqrt_pos.mpr (maxwellian_pos v)).ne'
    exact mul_left_cancel₀ hne (add_left_cancel h)
  refine ⟨fun t ht v => ?_, G', fun t x v => ?_⟩
  · obtain ⟨r, hr, hle'⟩ := herr' t ht v
    exact ⟨r, fun x => by rw [hr x, hgg t ht x v], hle'⟩
  · rw [hG' t x v, hgg t t.2 x v]

end HardSphereFluctuations.Proofs.Background
