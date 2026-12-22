-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Background.Apriori
public import HardSphereFluctuations.Proofs.Background.Approximate
public import HardSphereFluctuations.Proofs.Background.Classical
public import HardSphereFluctuations.Proofs.Background.FluidFields
public import HardSphereFluctuations.Proofs.Background.FluxCorrectors
public import HardSphereFluctuations.Proofs.Background.Positivity

@[expose] public section

/-!
# Theorem 4.1 from the pieces
-/

namespace HardSphereFluctuations.Proofs.Background

open scoped BigOperators ZeroAtInfty
open MeasureTheory Set

lemma maxwellian_pos (v : Vec3) : 0 < unitMaxwellian v := by
  unfold unitMaxwellian; positivity

lemma maxwellian_le_one (v : Vec3) : unitMaxwellian v ≤ 1 := by
  have h1 : (2 * Real.pi) ^ (-(3 : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.two_le_pi]) (by norm_num)
  have h2 : Real.exp (-(normSq3 v) / 2) ≤ 1 := by
    have h : 0 ≤ normSq3 v := by
      unfold normSq3 dot3
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
    exact Real.exp_le_one_iff.mpr (by linarith)
  exact (mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one).trans (mul_one 1).le

/-- The datum (4.3) is nonnegative. -/
lemma secondOrderFactor_nonneg (κ a : ℝ) : 0 ≤ secondOrderFactor κ a := by
  unfold secondOrderFactor
  nlinarith [sq_nonneg (κ * a + 1)]

/-- The values of the `H`-valued amplitude. -/
lemma eval_amp {s : ℕ} (hs : 2 ≤ s) {A : SpaceAlgebra (Hs s)} {ν D T : ℝ} (Φ : FluidCurves A ν D T)
    {t : ℝ} {x : Vec3} {u : Vec3} {θ : ℝ} (hU : ∀ i, (Φ.U i t).eval x = u i) (hΘ : (Φ.Θ t).eval x = θ)
    (v : Vec3) : (Φ.amp t v).eval x = hydroAmplitude u θ v := by
  obtain ⟨_, E, _, hE, _⟩ := exists_evalCLM hs
  rw [← hE, FluidCurves.amp, map_add, map_sum]
  simp only [map_smul, smul_eq_mul]
  simp only [hE, hU, hΘ, hydroAmplitude, dot3]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  · exact mul_comm _ _

/-- A mild solution takes its initial value. -/
lemma IsMild.initial {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {A : SpaceAlgebra H}
    {κ T : ℝ} (hT : 0 ≤ T) {G₀ : VelY H} {G : ℝ → VelY H} (h : IsMild A κ T G₀ G) (v : Vec3) :
    velFn (G 0) v = velFn G₀ v := by
  have h0 := h.duhamel 0 ⟨le_rfl, hT⟩ v
  simpa [A.shift_zero] using h0

theorem background_theorem_proof {T : ℝ} (hT : 0 < T) {u : ℝ → Vec3 → Vec3} {θ p : ℝ → Vec3 → ℝ}
    (hfluid : IsStrongFluidSolution hardSphereViscosity hardSphereDiffusivity T u θ p)
    {s : ℕ} (hs : 5 ≤ s) :
    ∃ κ₀ C : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∃ F g : ℝ → Vec3 → Vec3 → ℝ,
      IsClassicalBoltzmannSolution κ T F ∧
      (∀ t ∈ Icc 0 T, ∀ x v : Vec3, 0 ≤ F t x v) ∧
      (∀ x v : Vec3, F 0 x v =
        unitMaxwellian v * secondOrderFactor κ (hydroAmplitude (u 0 x) (θ 0 x) v)) ∧
      (∀ t ∈ Icc 0 T, ∀ x v : Vec3,
        F t x v = unitMaxwellian v + κ * Real.sqrt (unitMaxwellian v) * g t x v) ∧
      (∀ t ∈ Icc 0 T, ∀ v : Vec3, ∃ r : Hs s,
        (∀ x : Vec3, r.eval x =
          g t x v - Real.sqrt (unitMaxwellian v) * hydroAmplitude (u t x) (θ t x) v) ∧
        weightM v ^ 4 * ‖r‖ ≤ C * κ) ∧
      ∃ G : C(Icc (0 : ℝ) T, C₀(Vec3, Hs s)), ∀ (t : Icc (0 : ℝ) T) (x v : Vec3),
        (G t v).eval x = weightM v ^ 4 * g t x v := by
  obtain ⟨n, rfl⟩ : ∃ n, s = n + 1 := ⟨s - 1, by omega⟩
  have hs2 : 2 ≤ n + 1 := by omega
  -- the pieces
  obtain ⟨A, hA⟩ := exists_pointwiseAlgebra hs2
  obtain ⟨Cev, E, hCev, hE, hEb⟩ := exists_evalCLM hs2
  obtain ⟨Φ, hΦ⟩ := exists_fluidCurves hs2 hA hT hfluid
  obtain ⟨χA, χJ, hχ⟩ := exists_fluxCorrector
  obtain ⟨Ca, Aa, hCa, hAa, happ⟩ := exists_approxSolution hT Φ hχ
  obtain ⟨c₁, hc₁, hglob⟩ := global_of_apriori A
  set R : ℝ := 2 * Ca + 1 with hR
  have hR1 : 1 ≤ R := by linarith
  obtain ⟨κ₁, C₁, hκ₁, hC₁, herr⟩ := error_normY A T Ca (2 * R) hT
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  refine ⟨min (min 1 κ₁) (min (c₁ / R) (1 / (C₁ + 1))), C₁ + Ca,
    lt_min (lt_min one_pos hκ₁) (lt_min (by positivity) (by positivity)), fun κ hκ hκle => ?_⟩
  have hκ1 : κ ≤ 1 := hκle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hκκ₁ : κ ≤ κ₁ := hκle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hκR : κ * R ≤ c₁ :=
    (le_div_iff₀ (by linarith)).mp (hκle.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hκC : C₁ * κ ≤ 1 := by
    have h := (le_div_iff₀ (by linarith)).mp (hκle.trans ((min_le_right _ _).trans (min_le_right _ _)))
    nlinarith
  obtain ⟨G₀, Ga, S₀, S₁, hG₀, ha, hGa⟩ := happ κ hκ hκ1
  -- the mild solution on `[0, T]`
  have hG₀R : ‖G₀‖ ≤ R := by
    have h1 : ‖G₀‖ ≤ ‖G₀ - Ga 0‖ + ‖Ga 0‖ := by simpa using norm_add_le (G₀ - Ga 0) (Ga 0)
    have h2 := ha.initial
    have h3 := (ha.norm_le 0 h0T).1
    nlinarith
  obtain ⟨G, hG, hGR⟩ := hglob R κ T hR1 hκ hκR hT.le G₀ hG₀R fun t₁ ht₁ G hG hGb t ht => by
    have h1 := herr κ hκ hκκ₁ G₀ Ga S₀ S₁ ha t₁ ht₁ G hG hGb t ht
    have h2 := (ha.norm_le t ⟨ht.1, ht.2.trans ht₁.2⟩).1
    have h3 : ‖G t‖ ≤ ‖G t - Ga t‖ + ‖Ga t‖ := by simpa using norm_add_le (G t - Ga t) (Ga t)
    linarith
  have hGerr : ∀ t ∈ Icc 0 T, ‖G t - Aa t‖ ≤ (C₁ + Ca) * κ := fun t ht => by
    have h1 := herr κ hκ hκκ₁ G₀ Ga S₀ S₁ ha T ⟨hT.le, le_rfl⟩ G hG
      (fun r hr => (hGR r hr).trans (by linarith)) t ht
    have h2 := hGa t ht
    have h3 : ‖G t - Aa t‖ ≤ ‖G t - Ga t‖ + ‖Ga t - Aa t‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    linarith
  -- the density
  have hclass := classical_of_mild (by omega) hA hκ hT hG
  have hinit : ∀ x v : Vec3, densityOf κ G 0 x v =
      unitMaxwellian v * secondOrderFactor κ (hydroAmplitude (u 0 x) (θ 0 x) v) := fun x v => by
    have hamp := eval_amp hs2 Φ (hΦ 0 h0T x).1 (hΦ 0 h0T x).2 v
    have hM := Real.mul_self_sqrt (maxwellian_pos v).le
    have hval : (velFn (G 0) v).eval x = Real.sqrt (unitMaxwellian v) *
        (hydroAmplitude (u 0 x) (θ 0 x) v + κ / 2 * hydroAmplitude (u 0 x) (θ 0 x) v ^ 2) := by
      rw [hG.initial hT.le v, hG₀ v, ← hE, map_smul, map_add, map_smul, hE, hE, hA.1, hamp]
      simp only [smul_eq_mul]
      ring
    rw [densityOf, hval, secondOrderFactor]
    linear_combination (κ * (hydroAmplitude (u 0 x) (θ 0 x) v +
      κ / 2 * hydroAmplitude (u 0 x) (θ 0 x) v ^ 2)) * hM
  have hbound : ∀ t ∈ Icc 0 T, ∀ x v : Vec3, |densityOf κ G t x v| ≤
      (1 + κ * (Cev * R)) * Real.sqrt (unitMaxwellian v) := fun t ht x v => by
    have hsq := Real.sqrt_nonneg (unitMaxwellian v)
    have hM := Real.mul_self_sqrt (maxwellian_pos v).le
    have hsq1 : Real.sqrt (unitMaxwellian v) ≤ 1 := Real.sqrt_le_one.mpr (maxwellian_le_one v)
    have hev : |(velFn (G t) v).eval x| ≤ Cev * R := by
      rw [← hE]
      calc |E x (velFn (G t) v)| ≤ ‖E x‖ * ‖velFn (G t) v‖ := (E x).le_opNorm _
        _ ≤ Cev * R := mul_le_mul (hEb x) ((norm_velFn_le _ _).trans (hGR t ht)) (norm_nonneg _) hCev
    have h1 : |κ * Real.sqrt (unitMaxwellian v) * (velFn (G t) v).eval x| ≤
        κ * Real.sqrt (unitMaxwellian v) * (Cev * R) := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg hκ.le hsq)]
      exact mul_le_mul_of_nonneg_left hev (mul_nonneg hκ.le hsq)
    have h2 : |unitMaxwellian v| ≤ Real.sqrt (unitMaxwellian v) := by
      rw [abs_of_pos (maxwellian_pos v)]
      nlinarith
    calc |densityOf κ G t x v| ≤ |unitMaxwellian v| +
          |κ * Real.sqrt (unitMaxwellian v) * (velFn (G t) v).eval x| := abs_add_le _ _
      _ ≤ (1 + κ * (Cev * R)) * Real.sqrt (unitMaxwellian v) := by linarith
  refine ⟨densityOf κ G, fun t x v => (velFn (G t) v).eval x, hclass,
    classical_nonneg hκ hT hclass hbound fun x v => ?_, hinit, fun _ _ _ _ => rfl, fun t ht v => ?_, ?_⟩
  · rw [hinit]
    exact mul_nonneg (maxwellian_pos v).le (secondOrderFactor_nonneg _ _)
  · refine ⟨velFn (G t - Aa t) v, fun x => ?_, (weight_mul_norm_velFn_le _ _).trans (hGerr t ht)⟩
    rw [velFn_sub, hAa t ht v, ← hE, map_sub, map_smul, hE, hE,
      eval_amp hs2 Φ (hΦ t ht x).1 (hΦ t ht x).2 v, smul_eq_mul]
  · refine ⟨⟨fun t => G t, hG.continuousOn.domRestrict⟩, fun t x v => ?_⟩
    change ((G t) v).eval x = _
    rw [← weight_smul_velFn (G t) v, ← hE, map_smul, hE, smul_eq_mul]

end HardSphereFluctuations.Proofs.Background
