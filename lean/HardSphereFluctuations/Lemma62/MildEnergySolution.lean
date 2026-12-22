-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.EnergySolution
public import HardSphereFluctuations.Lemma62.MildEstimates
public import HardSphereFluctuations.Lemma62.WeakGradient
public import HardSphereFluctuations.Lemma62.MildEnergySolution.Slices
public import HardSphereFluctuations.Lemma62.MildEnergySolution.Translates
public import HardSphereFluctuations.Lemma62.MildEnergySolution.WeakForm
public import HardSphereFluctuations.Lemma62.MildEnergySolution.Evolution

@[expose] public section

/-!
# The mild evolution is an energy solution
-/

namespace HardSphereFluctuations.Lemma62.MildEvolution

open scoped BigOperators ENNReal
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Assembly

/-- Gaussian growth with an exponent below `1/8` gives finite energy and dissipation, with bounds that
depend only on the growth constants. -/
theorem energy_le_of_growth {b δ : ℝ} (hb : b < 1 / 8) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (C : ℝ) (h : Vec3 → Vec3 → ℝ), HasGaussianGrowth b C h →
      adjointEnergy δ h ≤ ENNReal.ofReal (K * C ^ 2) ∧
        adjointDissipation δ h ≤ ENNReal.ofReal (K * C ^ 2) := by
  obtain ⟨K, hK, hE⟩ := MildEnergySolutionAux.energy_le_topNorm δ
  set J : ℝ := ∫ v : Vec3, MildEnergySolutionAux.topW v * Real.exp (b * normSq3 v) ^ 2 with hJ
  have hJ0 : 0 ≤ J := integral_nonneg fun v =>
    mul_nonneg (MildEnergySolutionAux.topW_pos v).le (sq_nonneg _)
  refine ⟨K * J, mul_nonneg hK hJ0, fun C h hh => ?_⟩
  have h1 : ENNReal.ofReal K * MildEnergySolutionAux.topNorm h ≤
      ENNReal.ofReal (K * J * C ^ 2) := by
    refine (mul_le_mul_right (MildEnergySolutionAux.topNorm_le_of_growth hb hh) _).trans_eq ?_
    rw [← ENNReal.ofReal_mul hK]
    congr 1
    ring
  obtain ⟨h2, h3⟩ := hE b C h hb hh
  exact ⟨h2.trans h1, h3.trans h1⟩

/-- The mild evolution is continuous in time for the energy norm. -/
theorem mildEvolution_energy_continuous {T G C_F κ δ : ℝ} (hκ : 0 < κ)
    {F g : ℝ → Vec3 → Vec3 → ℝ} (hBG : IsTheorem41Background T G C_F κ F g)
    {f : Vec3 → Vec3 → ℝ} (hf : IsKineticTest f) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ∀ s₀ ∈ Set.Icc (0 : ℝ) t,
      Tendsto (fun s => adjointEnergy δ fun x v =>
        mildEvolution κ F t f s x v - mildEvolution κ F t f s₀ x v)
        (𝓝[Set.Icc (0 : ℝ) t] s₀) (𝓝 0) := by
  intro s₀ hs₀
  obtain ⟨b, C, b', C', hb, H⟩ := MildEnergySolutionAux.exists_isDuhamel hκ hBG hf ht
  refine (H.energy_tendsto hb δ hs₀).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [MildEnergySolutionAux.evoC_of_mem hs, MildEnergySolutionAux.evoC_of_mem hs₀]

/-- The integrated equation along free flights gives the weak equation. -/
theorem mildEvolution_weak {T G C_F κ : ℝ} (hκ : 0 < κ) {F g : ℝ → Vec3 → Vec3 → ℝ}
    (hBG : IsTheorem41Background T G C_F κ F g) {f : Vec3 → Vec3 → ℝ} (hf : IsKineticTest f)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) {φ : Vec3 → Vec3 → ℝ} (hφ : IsTestFunction φ)
    {s₁ s₂ : ℝ} (h1 : 0 ≤ s₁) (h12 : s₁ ≤ s₂) (h2 : s₂ ≤ t) :
    (∫ p : Vec3 × Vec3, mildEvolution κ F t f s₂ p.1 p.2 * φ p.1 p.2 ∂phaseVol) -
        ∫ p : Vec3 × Vec3, mildEvolution κ F t f s₁ p.1 p.2 * φ p.1 p.2 ∂phaseVol =
      ∫ s in Set.Icc s₁ s₂,
        (κ⁻¹ * (∫ p : Vec3 × Vec3,
            mildEvolution κ F t f s p.1 p.2 * freeTransport φ p.1 p.2 ∂phaseVol) -
          (κ ^ 2)⁻¹ * (∫ p : Vec3 × Vec3,
            adjointCollision (F s) (mildEvolution κ F t f s) p.1 p.2 * φ p.1 p.2 ∂phaseVol)) := by
  obtain ⟨b, C, b', C', -, H⟩ := MildEnergySolutionAux.exists_isDuhamel hκ hBG hf ht
  have h := H.weak hφ h1 h12 h2
  rw [MildEnergySolutionAux.evoC_of_mem ⟨h1.trans h12, h2⟩,
    MildEnergySolutionAux.evoC_of_mem ⟨h1, h12.trans h2⟩] at h
  rw [h]
  refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
  have hs' : s ∈ Set.Icc (0 : ℝ) t := ⟨h1.trans hs.1, hs.2.trans h2⟩
  simp only [MildEnergySolutionAux.evoC_of_mem hs', MildEnergySolutionAux.srcC_of_mem hs']

/-- For a test of the kinetic field the mild evolution is the energy solution without source. -/
theorem mildEvolution_isEnergySolution {T G C_F κ δ : ℝ} (hκ : 0 < κ)
    {F g : ℝ → Vec3 → Vec3 → ℝ} (hBG : IsTheorem41Background T G C_F κ F g)
    {f : Vec3 → Vec3 → ℝ} (hf : IsKineticTest f) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    IsEnergySolution κ t δ F f 0 (mildEvolution κ F t f) := by
  obtain ⟨b, C, _, hb, hspec⟩ := mildEvolution_spec hκ hBG hf
  obtain ⟨hgr, hcont, hterm, -⟩ := hspec t ht
  obtain ⟨K, hK, hE⟩ := energy_le_of_growth (δ := δ) hb
  refine ⟨?_, fun s hs => ((hE C _ (hgr s hs)).1).trans_lt ENNReal.ofReal_lt_top,
    mildEvolution_energy_continuous hκ hBG hf ht, ?_, ?_, ?_⟩
  · have h : Continuous fun q : Set.Icc (0 : ℝ) t × Vec3 × Vec3 =>
        mildEvolution κ F t f q.1 q.2.1 q.2.2 :=
      hcont.comp_continuous (f := fun q : Set.Icc (0 : ℝ) t × Vec3 × Vec3 => ((q.1 : ℝ), q.2))
        (by fun_prop) fun q => ⟨q.1.2, Set.mem_univ _⟩
    exact h.measurable
  · calc ∫⁻ s in Set.Icc (0 : ℝ) t, adjointDissipation δ (mildEvolution κ F t f s)
        ≤ ∫⁻ _ in Set.Icc (0 : ℝ) t, ENNReal.ofReal (K * C ^ 2) :=
          setLIntegral_mono' measurableSet_Icc fun s hs => (hE C _ (hgr s hs)).2
      _ < ⊤ := by
          rw [setLIntegral_const]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Icc_lt_top
  · rw [hterm]
  · intro φ hφ s₁ s₂ h1 h12 h2
    rw [mildEvolution_weak hκ hBG hf ht hφ h1 h12 h2]
    simp

end HardSphereFluctuations.Lemma62.MildEvolution
