-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.BulkField.Features
public import HardSphereFluctuations.Proofs.BulkField.PathLimit
public import HardSphereFluctuations.Proofs.BulkField.Limits
public import HardSphereFluctuations.Proofs.BulkField.Covariance
public import HardSphereFluctuations.Proofs.BulkField.Stationary

@[expose] public section

/-!
# Theorem 7.1 from the features
-/

namespace HardSphereFluctuations.Proofs.BulkField

open scoped BigOperators NNReal
open MeasureTheory ProbabilityTheory Filter Topology Set

instance gaussSeqLaw_isProbabilityMeasure : IsProbabilityMeasure gaussSeqLaw := by
  unfold gaussSeqLaw; infer_instance

/-- The heat-evolved gradient at diffusive age zero is the gradient at the origin. -/
lemma heatEvolvedGrad_zero (D : ℝ) (G : Vec3 → Vec3) : heatEvolvedGrad D 0 G = G 0 := by
  simp [heatEvolvedGrad]

/-- The tested fields converge when the gradients do. -/
theorem fluidG_tendsto {D ν M : ℝ} (hD : 0 < D) (hν : 0 < ν) {ι : Type} {l : Filter ι}
    [l.IsCountablyGenerated] {G : ι → ℝ → Vec3 → Vec3} (hG : ∀ i, IsGradField M (G i)) (g : Vec3)
    (hlim : ∀ s : ℝ, 0 ≤ s → ∀ (x : Vec3) (a : Fin 3), Tendsto (fun i => G i s x a) l (𝓝 (g a)))
    (f : FluidTest) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun i => fluidG D ν (G i) 0 (t, f)) l (𝓝 (fluidG D ν (fun _ _ => g) 0 (t, f))) :=
  tendsto_const_nhds.add (driftG_tendsto hD hν hG g hlim f.temp ht)

theorem fluidG_tendsto_stationary {D ν M : ℝ} (hD : 0 < D) (hν : 0 < ν) {ι : Type} {l : Filter ι}
    [l.IsCountablyGenerated] {G : ι → ℝ → Vec3 → Vec3} (hG : ∀ i, IsGradField M (G i)) (g : Vec3)
    {t₀ : ι → ℝ} (ht₀pos : ∀ i, 0 ≤ t₀ i) (ht₀ : Tendsto t₀ l atTop)
    (hlim : ∀ (u : ℝ) (x : Vec3) (a : Fin 3), Tendsto (fun i => G i (t₀ i + u) x a) l (𝓝 (g a)))
    (f : FluidTest) (hf : f.MeanZero) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun i => fluidG D ν (G i) (t₀ i) (t, f)) l (𝓝 (statG D ν g (t, f))) :=
  tendsto_const_nhds.add (driftG_tendsto_stationary hD hν hG g ht₀pos ht₀ hlim f.temp hf ht)

/-- Increments of the stationary field on `[0, T]`. -/
theorem statG_increment_le {D ν T : ℝ} (hD : 0 < D) (hν : 0 < ν) (hT : 0 < T) (g : Vec3) {m : ℕ}
    (f : Fin m → FluidTest) (hf : ∀ j, (f j).MeanZero) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, ∀ j,
      ‖statG D ν g (t, f j) - statG D ν g (s, f j)‖ ^ 2 ≤ C * Real.sqrt |t - s| := by
  have hG := isGradField_const g
  obtain ⟨C, hC, hinc⟩ := fluidG_increment_le (M := ∑ i : Fin 3, |g i|) hD hν
    (Finset.sum_nonneg fun _ _ => abs_nonneg _) hT f
  refine ⟨C, hC, fun s hs t ht j => ?_⟩
  have hlim : ∀ u ∈ Icc (0 : ℝ) T,
      Tendsto (fun n : ℕ => fluidG D ν (fun _ _ => g) (n : ℝ) (u, f j)) atTop
        (𝓝 (statG D ν g (u, f j))) := fun u hu =>
    fluidG_tendsto_stationary hD hν (fun _ => hG) g (fun n => Nat.cast_nonneg n)
      tendsto_natCast_atTop_atTop (fun _ _ _ => tendsto_const_nhds) (f j) (hf j) hu.1
  exact le_of_tendsto (((hlim t ht).sub (hlim s hs)).norm.pow 2)
    (Eventually.of_forall fun n => hinc _ hG n (Nat.cast_nonneg n) s hs t ht j)

theorem bulk_transient_limit_proof {D ν : ℝ} (hD : 0 < D) (hν : 0 < ν) {b : Vec3 → ℝ}
    (hb : IsSmoothScalar3D b) (hbc : HasCompactSupport b)
    {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {R : ι → ℝ} (hRpos : ∀ i, 0 < R i)
    (hR : Tendsto R l atTop)
    {Ω : ι → Type} [∀ i, MeasurableSpace (Ω i)] (μ : ∀ i, Measure (Ω i))
    [∀ i, IsProbabilityMeasure (μ i)] (Y : ∀ i, ℝ × FluidTest → Ω i → ℝ)
    (hY : ∀ i, IsRestFluidSolution D ν (restTemperature D b (R i)) (μ i) (Y i))
    {Ω' : Type} [MeasurableSpace Ω'] (μ' : Measure Ω') [IsProbabilityMeasure μ']
    (Y' : ℝ × FluidTest → Ω' → ℝ)
    (hY' : IsCenteredGaussianFamily μ' {p | 0 ≤ p.1} (transientCov D ν (gradScalar3D b 0)) Y')
    {m : ℕ} (f : Fin m → FluidTest) {T : ℝ} (hT : 0 < T)
    [MeasurableSpace (C(Icc (0 : ℝ) T, Fin m → ℝ))] [BorelSpace (C(Icc (0 : ℝ) T, Fin m → ℝ))]
    (X : ∀ i, Ω i → C(Icc (0 : ℝ) T, Fin m → ℝ))
    (hX : ∀ i, IsPathVersion (μ i) T (fun j t => Y i (t, f j)) (X i))
    (X' : Ω' → C(Icc (0 : ℝ) T, Fin m → ℝ))
    (hX' : IsPathVersion μ' T (fun j t => Y' (t, f j)) X') :
    TendstoInDistribution X l X' μ μ' := by
  obtain ⟨M, hM0, hGM⟩ := isGradField_restGrad hD hb hbc
  set g : Vec3 := gradScalar3D b 0 with hgdef
  obtain ⟨C₁, hC₁, hinc₁⟩ := fluidG_increment_le (ν := ν) hD hν hM0 hT f
  obtain ⟨C₂, hC₂, hinc₂⟩ := fluidG_increment_le (ν := ν) (M := ∑ i : Fin 3, |g i|) hD hν
    (Finset.sum_nonneg fun _ _ => abs_nonneg _) hT f
  have hlimG : ∀ s : ℝ, 0 ≤ s → ∀ (x : Vec3) (a : Fin 3),
      Tendsto (fun i => restGrad D b (R i) s x a) l (𝓝 (g a)) := by
    intro s _ x a
    have h := restGrad_tendsto hD hb hbc (t₀ := fun _ => (0 : ℝ)) hR le_rfl
      (by simpa using tendsto_const_nhds) s x a
    simpa [heatEvolvedGrad_zero, hgdef] using h
  refine tendstoInDistribution_of_features (C := max C₁ C₂) hT
    (fun i t j => fluidG D ν (restGrad D b (R i)) 0 (t, f j))
    (fun t j => fluidG D ν (fun _ _ => g) 0 (t, f j))
    (fun _ _ _ => fluidG_mem _ _ _ _ _) (fun _ _ => fluidG_mem _ _ _ _ _)
    (fun t ht j => fluidG_tendsto hD hν (fun i => hGM (R i) (hRpos i)) g hlimG (f j) ht.1)
    (fun i s hs t ht j => (hinc₁ _ (hGM (R i) (hRpos i)) 0 le_rfl s hs t ht j).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)))
    (fun s hs t ht j => (hinc₂ _ (isGradField_const g) 0 le_rfl s hs t ht j).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)))
    μ (fun i j t => Y i (t, f j)) (fun i => ?_) μ' (fun j t => Y' (t, f j)) ?_ X hX X' hX'
  · exact IsCenteredGaussianFamily.reindex (hY i) (fun p : ℝ × Fin m => (p.1, f p.2))
      (fun p hp => hp.1)
      (fun p hp q hq => (fluidG_restGrad_inner hD hν hb hbc (hRpos i) (p := (p.1, f p.2))
        (q := (q.1, f q.2)) hp.1 hq.1).symm)
  · exact IsCenteredGaussianFamily.reindex hY' (fun p : ℝ × Fin m => (p.1, f p.2))
      (fun p hp => hp.1)
      (fun p hp q hq => (fluidG_const_inner hD hν g (p := (p.1, f p.2))
        (q := (q.1, f q.2)) hp.1 hq.1).symm)

theorem bulk_stationary_limit_proof {D ν : ℝ} (hD : 0 < D) (hν : 0 < ν) (g : Vec3)
    {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {t₀ : ι → ℝ} (ht₀pos : ∀ i, 0 ≤ t₀ i)
    (ht₀ : Tendsto t₀ l atTop)
    {Ω : ι → Type} [∀ i, MeasurableSpace (Ω i)] (μ : ∀ i, Measure (Ω i))
    [∀ i, IsProbabilityMeasure (μ i)] (Y : ∀ i, ℝ × FluidTest → Ω i → ℝ)
    (hY : ∀ i, IsCenteredGaussianFamily (μ i) {p | 0 ≤ p.1} (transientCov D ν g) (Y i))
    {Ω' : Type} [MeasurableSpace Ω'] (μ' : Measure Ω') [IsProbabilityMeasure μ']
    (Y' : ℝ × FluidTest → Ω' → ℝ)
    (hY' : IsCenteredGaussianFamily μ' {p | p.2.MeanZero} (stationaryCov D ν g) Y')
    {m : ℕ} (f : Fin m → FluidTest) (hf : ∀ j, (f j).MeanZero) {T : ℝ} (hT : 0 < T)
    [MeasurableSpace (C(Icc (0 : ℝ) T, Fin m → ℝ))] [BorelSpace (C(Icc (0 : ℝ) T, Fin m → ℝ))]
    (X : ∀ i, Ω i → C(Icc (0 : ℝ) T, Fin m → ℝ))
    (hX : ∀ i, IsPathVersion (μ i) T (fun j t => Y i (t₀ i + t, f j)) (X i))
    (X' : Ω' → C(Icc (0 : ℝ) T, Fin m → ℝ))
    (hX' : IsPathVersion μ' T (fun j t => Y' (t, f j)) X') :
    TendstoInDistribution X l X' μ μ' := by
  have hG := isGradField_const g
  obtain ⟨C₁, hC₁, hinc₁⟩ := fluidG_increment_le (ν := ν) (M := ∑ i : Fin 3, |g i|) hD hν
    (Finset.sum_nonneg fun _ _ => abs_nonneg _) hT f
  obtain ⟨C₂, hC₂, hinc₂⟩ := statG_increment_le hD hν hT g f hf
  refine tendstoInDistribution_of_features (C := max C₁ C₂) hT
    (fun i t j => fluidG D ν (fun _ _ => g) (t₀ i) (t, f j))
    (fun t j => statG D ν g (t, f j))
    (fun _ _ _ => fluidG_mem _ _ _ _ _) (fun _ _ => statG_mem _ _ _ _)
    (fun t ht j => fluidG_tendsto_stationary hD hν (fun _ => hG) g ht₀pos ht₀
      (fun _ _ _ => tendsto_const_nhds) (f j) (hf j) ht.1)
    (fun i s hs t ht j => (hinc₁ _ hG (t₀ i) (ht₀pos i) s hs t ht j).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)))
    (fun s hs t ht j => (hinc₂ s hs t ht j).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)))
    μ (fun i j t => Y i (t₀ i + t, f j)) (fun i => ?_) μ' (fun j t => Y' (t, f j)) ?_ X hX X' hX'
  · refine IsCenteredGaussianFamily.reindex (hY i) (fun p : ℝ × Fin m => (t₀ i + p.1, f p.2))
      (fun p hp => add_nonneg (ht₀pos i) hp.1) (fun p hp q hq => ?_)
    rw [fluidG_inner_shift hD hν hG (ht₀pos i) hp.1 hq.1]
    exact (fluidG_const_inner hD hν g (p := (t₀ i + p.1, f p.2)) (q := (t₀ i + q.1, f q.2))
      (add_nonneg (ht₀pos i) hp.1) (add_nonneg (ht₀pos i) hq.1)).symm
  · exact IsCenteredGaussianFamily.reindex hY' (fun p : ℝ × Fin m => (p.1, f p.2))
      (fun p _ => hf p.2)
      (fun p _ q _ => (statG_inner hD hν g (p := (p.1, f p.2)) (q := (q.1, f q.2))
        (hf p.2) (hf q.2)).symm)

theorem bulk_diagonal_limit_proof {D ν : ℝ} (hD : 0 < D) (hν : 0 < ν) {b : Vec3 → ℝ}
    (hb : IsSmoothScalar3D b) (hbc : HasCompactSupport b) {α : ℝ} (hα : 0 ≤ α)
    {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {R t₀ : ι → ℝ} (hRpos : ∀ i, 0 < R i)
    (ht₀pos : ∀ i, 0 ≤ t₀ i) (hR : Tendsto R l atTop) (ht₀ : Tendsto t₀ l atTop)
    (hrat : Tendsto (fun i => t₀ i / R i ^ 2) l (𝓝 α))
    {Ω : ι → Type} [∀ i, MeasurableSpace (Ω i)] (μ : ∀ i, Measure (Ω i))
    [∀ i, IsProbabilityMeasure (μ i)] (Y : ∀ i, ℝ × FluidTest → Ω i → ℝ)
    (hY : ∀ i, IsRestFluidSolution D ν (restTemperature D b (R i)) (μ i) (Y i))
    {Ω' : Type} [MeasurableSpace Ω'] (μ' : Measure Ω') [IsProbabilityMeasure μ']
    (Y' : ℝ × FluidTest → Ω' → ℝ)
    (hY' : IsCenteredGaussianFamily μ' {p | p.2.MeanZero}
      (stationaryCov D ν (heatEvolvedGrad D α (gradScalar3D b))) Y')
    {m : ℕ} (f : Fin m → FluidTest) (hf : ∀ j, (f j).MeanZero) {T : ℝ} (hT : 0 < T)
    [MeasurableSpace (C(Icc (0 : ℝ) T, Fin m → ℝ))] [BorelSpace (C(Icc (0 : ℝ) T, Fin m → ℝ))]
    (X : ∀ i, Ω i → C(Icc (0 : ℝ) T, Fin m → ℝ))
    (hX : ∀ i, IsPathVersion (μ i) T (fun j t => Y i (t₀ i + t, f j)) (X i))
    (X' : Ω' → C(Icc (0 : ℝ) T, Fin m → ℝ))
    (hX' : IsPathVersion μ' T (fun j t => Y' (t, f j)) X') :
    TendstoInDistribution X l X' μ μ' := by
  obtain ⟨M, hM0, hGM⟩ := isGradField_restGrad hD hb hbc
  set g : Vec3 := heatEvolvedGrad D α (gradScalar3D b) with hgdef
  obtain ⟨C₁, hC₁, hinc₁⟩ := fluidG_increment_le (ν := ν) hD hν hM0 hT f
  obtain ⟨C₂, hC₂, hinc₂⟩ := statG_increment_le hD hν hT g f hf
  refine tendstoInDistribution_of_features (C := max C₁ C₂) hT
    (fun i t j => fluidG D ν (restGrad D b (R i)) (t₀ i) (t, f j))
    (fun t j => statG D ν g (t, f j))
    (fun _ _ _ => fluidG_mem _ _ _ _ _) (fun _ _ => statG_mem _ _ _ _)
    (fun t ht j => fluidG_tendsto_stationary hD hν (fun i => hGM (R i) (hRpos i)) g ht₀pos ht₀
      (fun u x a => restGrad_tendsto hD hb hbc hR hα hrat u x a) (f j) (hf j) ht.1)
    (fun i s hs t ht j => (hinc₁ _ (hGM (R i) (hRpos i)) (t₀ i) (ht₀pos i) s hs t ht j).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)))
    (fun s hs t ht j => (hinc₂ s hs t ht j).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)))
    μ (fun i j t => Y i (t₀ i + t, f j)) (fun i => ?_) μ' (fun j t => Y' (t, f j)) ?_ X hX X' hX'
  · refine IsCenteredGaussianFamily.reindex (hY i) (fun p : ℝ × Fin m => (t₀ i + p.1, f p.2))
      (fun p hp => add_nonneg (ht₀pos i) hp.1) (fun p hp q hq => ?_)
    rw [fluidG_inner_shift hD hν (hGM (R i) (hRpos i)) (ht₀pos i) hp.1 hq.1]
    exact (fluidG_restGrad_inner hD hν hb hbc (hRpos i) (p := (t₀ i + p.1, f p.2))
      (q := (t₀ i + q.1, f q.2)) (add_nonneg (ht₀pos i) hp.1) (add_nonneg (ht₀pos i) hq.1)).symm
  · exact IsCenteredGaussianFamily.reindex hY' (fun p : ℝ × Fin m => (p.1, f p.2))
      (fun p _ => hf p.2)
      (fun p _ q _ => (statG_inner hD hν g (p := (p.1, f p.2)) (q := (q.1, f q.2))
        (hf p.2) (hf q.2)).symm)

lemma heatEvol_zero (a : ℝ) : heatEvol a (fun _ => 0) = fun _ => 0 := by
  unfold heatEvol
  split_ifs
  · rfl
  · funext x; simp [heatConv3D]

lemma velG_zero (ν s : ℝ) : velG ν (fun _ _ => 0) s = 0 := by
  have h : AdmissibleVecProbe (fun _ _ => 0) := FluidTest_w_admissible ⟨fun _ => 0, 0⟩
  simpa using velG_sub ν h h s

lemma driftG_zero (D ν : ℝ) (G : ℝ → Vec3 → Vec3) (t₀ t : ℝ) :
    driftG D ν G (fun _ => 0) t₀ t = 0 := by
  have h : ∀ (H : Vec3 → Vec3) (a : ℝ), gradProbe H a (fun _ => 0) = fun _ _ => 0 := by
    intro H a; funext x i; simp [gradProbe, heatEvol_zero]
  simp [driftG, h, velG_zero]

lemma eqTempG_zero {D : ℝ} (hD : 0 < D) (t : ℝ) : eqTempG D (fun _ => 0) t = 0 := by
  have h : AdmissibleScalarProbe (fun _ => 0) := schwartz_admissible 0
  have h0 := eqTempG_inner hD h h t t
  rw [← inner_self_eq_zero (𝕜 := ℝ), h0]
  simp [eqCrossCovFourier, testPairHat, fourierTransform3D, integral3D]

/-- The velocity part of the Gaussian solution is the stationary solenoidal velocity. -/
theorem rest_fluid_velocity_cov_proof {D ν : ℝ} (hD : 0 < D) (hν : 0 < ν) {b : Vec3 → ℝ}
    (hb : IsSmoothScalar3D b) (hbc : HasCompactSupport b) {R : ℝ} (hR : 0 < R) {t s : ℝ}
    (ht : 0 ≤ t) (hs : 0 ≤ s) (w₁ w₂ : Fin 3 → SchwartzMap Vec3 ℝ) :
    restFluidCov D ν (restTemperature D b R) (t, ⟨w₁, 0⟩) (s, ⟨w₂, 0⟩) =
      solenoidalVelCrossCov ν (fun x a => w₁ a x) (fun x a => w₂ a x) t s := by
  have hφ : ∀ w : Fin 3 → SchwartzMap Vec3 ℝ, FluidTest.φ ⟨w, 0⟩ = fun _ => 0 := fun _ => rfl
  rw [← fluidG_restGrad_inner hD hν hb hbc hR (p := (t, ⟨w₁, 0⟩)) (q := (s, ⟨w₂, 0⟩)) ht hs]
  unfold fluidG
  simp only [hφ, driftG_zero, eqTempG_zero hD, add_zero]
  exact velG_inner hν (FluidTest_w_admissible ⟨w₁, 0⟩) (FluidTest_w_admissible ⟨w₂, 0⟩) t s

theorem bulk_fields_exist_proof {D ν : ℝ} (hD : 0 < D) (hν : 0 < ν) {b : Vec3 → ℝ}
    (hb : IsSmoothScalar3D b) (hbc : HasCompactSupport b) (g : Vec3) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (Y : ℝ → ℝ × FluidTest → Ω → ℝ) (Ytr Yst : ℝ × FluidTest → Ω → ℝ),
      (∀ R, 0 < R → IsRestFluidSolution D ν (restTemperature D b R) μ (Y R)) ∧
      IsCenteredGaussianFamily μ {p | 0 ≤ p.1} (transientCov D ν g) Ytr ∧
      IsCenteredGaussianFamily μ {p | p.2.MeanZero} (stationaryCov D ν g) Yst ∧
      ∀ (m : ℕ) (f : Fin m → FluidTest) (T : ℝ), 0 < T →
        ∀ [MeasurableSpace (C(Icc (0 : ℝ) T, Fin m → ℝ))]
          [BorelSpace (C(Icc (0 : ℝ) T, Fin m → ℝ))],
          (∀ R, 0 < R → ∃ X, IsPathVersion μ T (fun j t => Y R (t, f j)) X) ∧
          (∃ X, IsPathVersion μ T (fun j t => Ytr (t, f j)) X) ∧
          ((∀ j, (f j).MeanZero) → ∃ X, IsPathVersion μ T (fun j t => Yst (t, f j)) X) := by
  obtain ⟨M, hM0, hGM⟩ := isGradField_restGrad hD hb hbc
  refine ⟨ℕ → ℝ, inferInstance, gaussSeqLaw, inferInstance,
    fun R p ω => fluidG D ν (restGrad D b R) 0 p ω, fun p ω => fluidG D ν (fun _ _ => g) 0 p ω,
    fun p ω => statG D ν g p ω, fun R hR => ?_, ?_, ?_, fun m f T hT _ _ => ⟨fun R hR => ?_, ?_, ?_⟩⟩
  · exact IsCenteredGaussianFamily.reindex
      (isCenteredGaussianFamily_of_features _ fun p => fluidG_mem D ν (restGrad D b R) 0 p) id
      (fun _ _ => mem_univ _) (fun p hp q hq => fluidG_restGrad_inner hD hν hb hbc hR hp hq)
  · exact IsCenteredGaussianFamily.reindex
      (isCenteredGaussianFamily_of_features _ fun p => fluidG_mem D ν (fun _ _ => g) 0 p) id
      (fun _ _ => mem_univ _) (fun p hp q hq => fluidG_const_inner hD hν g hp hq)
  · exact IsCenteredGaussianFamily.reindex
      (isCenteredGaussianFamily_of_features _ fun p => statG_mem D ν g p) id
      (fun _ _ => mem_univ _) (fun p hp q hq => statG_inner hD hν g hp hq)
  · obtain ⟨C, _, hinc⟩ := fluidG_increment_le (ν := ν) hD hν hM0 hT f
    exact exists_pathVersion_of_features hT (fun t j => fluidG D ν (restGrad D b R) 0 (t, f j))
      (fun _ _ => fluidG_mem _ _ _ _ _)
      (fun s hs t ht j => hinc _ (hGM R hR) 0 le_rfl s hs t ht j)
  · obtain ⟨C, _, hinc⟩ := fluidG_increment_le (ν := ν) (M := ∑ i : Fin 3, |g i|) hD hν
      (Finset.sum_nonneg fun _ _ => abs_nonneg _) hT f
    exact exists_pathVersion_of_features hT (fun t j => fluidG D ν (fun _ _ => g) 0 (t, f j))
      (fun _ _ => fluidG_mem _ _ _ _ _)
      (fun s hs t ht j => hinc _ (isGradField_const g) 0 le_rfl s hs t ht j)
  · intro hf
    obtain ⟨C, _, hinc⟩ := statG_increment_le hD hν hT g f hf
    exact exists_pathVersion_of_features hT (fun t j => statG D ν g (t, f j))
      (fun _ _ => statG_mem _ _ _ _) hinc

end HardSphereFluctuations.Proofs.BulkField
