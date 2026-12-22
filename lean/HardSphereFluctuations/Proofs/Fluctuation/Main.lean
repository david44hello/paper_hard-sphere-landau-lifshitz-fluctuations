-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Fluctuation.KineticError
public import HardSphereFluctuations.Proofs.Fluctuation.KineticIncrement
public import HardSphereFluctuations.Proofs.Fluctuation.FluidRest
public import HardSphereFluctuations.Proofs.Fluctuation.FluidFeatures
public import HardSphereFluctuations.Proofs.Fluctuation.Paths
public import HardSphereFluctuations.Proofs.Fluctuation.Coupling
public import HardSphereFluctuations.Proofs.Fluctuation.LowerBound
import HardSphereFluctuations.Paper.FluctuationBackground
import HardSphereFluctuations.Paper.BackgroundTheorem
import HardSphereFluctuations.Proofs.BulkField.PathLimit
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

@[expose] public section

/-!
# Theorem 6.1 from the pieces
-/

namespace HardSphereFluctuations.Proofs.Fluctuation

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Set Filter Topology
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Assembly
open HardSphereFluctuations.Proofs.BulkField

/-! ### The background -/

lemma isTheorem41Background_mono {T G C_F B κ : ℝ} {F g : ℝ → Vec3 → Vec3 → ℝ}
    (h : IsTheorem41Background T G C_F κ F g) (hG : G ≤ B) (hC : C_F ≤ B) : IsTheorem41Background T B B κ F g := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨h1, h2, fun s hs x v => ⟨(h3 s hs x v).1,
    (h3 s hs x v).2.trans (mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg _))⟩, h4, h5, h6,
    fun s hs x v => (h7 s hs x v).trans hG, fun s hs j x v => (h8 s hs j x v).trans hG⟩

/-- The backward evolution depends on the background only on `[0, T]`. -/
lemma mildTerm_congr {κ T t : ℝ} {F F' : ℝ → Vec3 → Vec3 → ℝ} (h : ∀ s ∈ Icc 0 T, F s = F' s) (ht : t ≤ T)
    (f : Vec3 → Vec3 → ℝ) (n : ℕ) : ∀ r : ℝ, 0 ≤ r → mildTerm κ F t f n r = mildTerm κ F' t f n r := by
  induction n with
  | zero => intro r _; rfl
  | succ n ih =>
    intro r hr
    funext x v
    simp only [mildTerm]
    congr 1
    refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
    rw [h s ⟨hr.trans hs.1, hs.2.trans ht⟩, ih s (hr.trans hs.1)]

lemma kineticCov_congr {κ T : ℝ} (hT : 0 ≤ T) {F F' : ℝ → Vec3 → Vec3 → ℝ} (h : ∀ s ∈ Icc 0 T, F s = F' s)
    {a b : ℝ × (Vec3 → Vec3 → ℝ)} (ha : a.1 ∈ Icc 0 T) (hb : b.1 ∈ Icc 0 T) :
    kineticCov κ F a b = kineticCov κ F' a b := by
  have key : ∀ c : ℝ × (Vec3 → Vec3 → ℝ), c.1 ∈ Icc 0 T → ∀ r : ℝ, 0 ≤ r →
      mildEvolution κ F c.1 c.2 r = mildEvolution κ F' c.1 c.2 r := fun c hc r hr => by
    funext x v
    simp only [mildEvolution, mildTerm_congr h hc.2 c.2 _ r hr]
  unfold kineticCov evolutionCov
  simp only [key a ha 0 le_rfl, key b hb 0 le_rfl, h 0 ⟨le_rfl, hT⟩]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  rw [key a ha r hr.1.le, key b hb r hr.1.le, h r ⟨hr.1.le, (hr.2.le.trans (min_le_left _ _)).trans ha.2⟩]

/-! ### The features of both fields -/

lemma hydroKineticTest_combination (a b : ℝ) (f g : FluidTest) :
    hydroKineticTest (a • f + b • g) =
      fun x v => a * hydroKineticTest f x v + b * hydroKineticTest g x v := by
  funext x v
  have h1 : (a • f + b • g).φ x = a * f.φ x + b * g.φ x := rfl
  simp only [hydroKineticTest, hydroTest, lerayField_add, lerayField_smul, h1, dot3, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Fin.sum_univ_three]
  ring

/-- Short intervals use the terminal-time equation, longer ones the comparison with the fluid. -/
lemma isHermiteFeature_of_close {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℝ K] {T A₁ C₃ C₅ κ : ℝ}
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hC₃ : 0 ≤ C₃) (hC₅ : 0 ≤ C₅) (hA₁ : 0 ≤ A₁) {Φ Ψ : ℝ → FluidTest → K}
    (hadd : ∀ t ∈ Icc 0 T, ∀ f g : FluidTest, Φ t (f + g) = Φ t f + Φ t g)
    (hsmul : ∀ t ∈ Icc 0 T, ∀ (a : ℝ) (f : FluidTest), Φ t (a • f) = a • Φ t f) (hΨ : IsHermiteFeature T A₁ Ψ)
    (herr : ∀ t ∈ Icc 0 T, ∀ f : FluidTest, ‖Φ t f - Ψ t f‖ ≤ C₃ * κ * testNorm5 f)
    (hshort : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ∀ f : FluidTest,
      ‖Φ t f - Φ s f‖ ≤ C₅ * testNorm5 f * (|t - s| / κ)) :
    IsHermiteFeature T (A₁ + 2 * C₃ + C₅) Φ where
  add := hadd
  smul := hsmul
  bound t ht f := by
    have hN := testNorm5_nonneg f
    have h1 : ‖Φ t f‖ ≤ ‖Φ t f - Ψ t f‖ + ‖Ψ t f‖ := by simpa using norm_add_le (Φ t f - Ψ t f) (Ψ t f)
    have h2 := herr t ht f
    have h3 := hΨ.bound t ht f
    have h4 : C₃ * κ * testNorm5 f ≤ C₃ * testNorm5 f :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC₃ hκ1) hN
    nlinarith [mul_nonneg hC₃ hN, mul_nonneg hC₅ hN]
  increment s hs t ht f := by
    have hN := testNorm5_nonneg f
    set r := Real.sqrt |t - s| with hr
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have hrr : r * r = |t - s| := Real.mul_self_sqrt (abs_nonneg _)
    rcases le_total r κ with hle | hle
    · have h1 := hshort s hs t ht f
      have h2 : |t - s| / κ ≤ r := by
        rw [div_le_iff₀ hκ, ← hrr]
        exact mul_le_mul_of_nonneg_left hle hr0
      have h3 : C₅ * testNorm5 f * (|t - s| / κ) ≤ C₅ * testNorm5 f * r :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg hC₅ hN)
      nlinarith [mul_nonneg (mul_nonneg hC₃ hN) hr0, mul_nonneg (mul_nonneg hA₁ hN) hr0]
    · have h1 := herr t ht f
      have h2 := herr s hs f
      have h3 := hΨ.increment s hs t ht f
      have h4 : ‖Φ t f - Φ s f‖ ≤ ‖Φ t f - Ψ t f‖ + ‖Ψ t f - Ψ s f‖ + ‖Φ s f - Ψ s f‖ := by
        have e : Φ t f - Φ s f = (Φ t f - Ψ t f) + (Ψ t f - Ψ s f) - (Φ s f - Ψ s f) := by abel
        rw [e]
        exact (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      have h5 : C₃ * κ * testNorm5 f ≤ C₃ * testNorm5 f * r := by
        nlinarith [mul_nonneg hC₃ hN, mul_le_mul_of_nonneg_left hle (mul_nonneg hC₃ hN)]
      nlinarith [mul_nonneg (mul_nonneg hC₅ hN) hr0]

/-- Everything that the probabilistic part uses: features of both fields in one Hilbert space. -/
theorem exists_fluctuation_features {T : ℝ} (hT : 0 < T) {u : ℝ → Vec3 → Vec3} {θ p : ℝ → Vec3 → ℝ}
    (hfluid : IsStrongFluidSolution hardSphereViscosity hardSphereDiffusivity T u θ p) (hLions : LionsTripleInput) :
    ∃ (Ψ : ℝ → FluidTest → FieldSpace) (A σ κ₀ : ℝ), 0 ≤ A ∧ 0 < σ ∧ 0 < κ₀ ∧ κ₀ ≤ 1 / 2 ∧
      (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ f k : FluidTest,
        fluidCov hardSphereViscosity hardSphereDiffusivity u θ (t, f) (s, k) = inner ℝ (Ψ t f) (Ψ s k)) ∧
      IsHermiteFeature T A Ψ ∧ HasBrownianPart T σ A (fun t => Ψ t (modeTest groundMode)) ∧
      ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → (∃ F, IsFluidBackground κ T u θ F) ∧
        ∀ F : ℝ → Vec3 → Vec3 → ℝ, IsFluidBackground κ T u θ F →
          ∃ Φ : ℝ → (Vec3 → Vec3 → ℝ) → FieldSpace,
            (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ f k : Vec3 → Vec3 → ℝ, IsKineticTest f → IsKineticTest k →
              kineticCov κ F (t, f) (s, k) = inner ℝ (Φ t f) (Φ s k)) ∧
            IsHermiteFeature T A (fun t f => Φ t (hydroKineticTest f)) ∧
            (∀ t ∈ Icc 0 T, ∀ f : FluidTest, ‖Φ t (hydroKineticTest f) - Ψ t f‖ ≤ A * κ * testNorm5 f) ∧
            ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖Φ t (hydroKineticTest (modeTest groundMode)) -
              Φ s (hydroKineticTest (modeTest groundMode))‖ ≤ A * (|t - s| / κ) := by
  obtain ⟨-, -, -, hν, hD⟩ := hard_sphere_coefficients
  obtain ⟨χA, χJ, hχ⟩ := exists_weightedCorrector
  obtain ⟨κ₁, G, C_F, C₁, hκ₁, hG, hCF, hC₁, hbg⟩ := fluctuation_background hT hfluid
  set B : ℝ := max G (max C_F C₁) with hBdef
  have hGB : G ≤ B := le_max_left _ _
  have hCB : C_F ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have h1B : C₁ ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have hB : 0 ≤ B := hG.trans hGB
  obtain ⟨δ, κ₂, C₂, hδ, hκ₂, hC₂, hE⟩ := exists_energyEstimate hT hB hLions
  obtain ⟨C₃, hC₃, herr⟩ := kineticFeature_error hν hD hT hfluid hχ hB hδ hκ₂ hC₂ hE
  obtain ⟨C₅, hC₅, hshort⟩ := kineticFeature_short hT hB hδ hκ₂ hC₂ hE
  obtain ⟨A₁, hA₁, hΨ⟩ := fluidFeature_isHermiteFeature hν hD hT hfluid hχ
  obtain ⟨σ, A₂, hσ, hA₂, hbr⟩ := fluidFeature_brownianPart hν hD hT hfluid hχ
  set N₀ := testNorm5 (modeTest groundMode)
  have hN₀ : 0 ≤ N₀ := testNorm5_nonneg _
  have hCN : 0 ≤ C₅ * N₀ := mul_nonneg hC₅ hN₀
  set A : ℝ := (A₁ + 2 * C₃ + C₅) + A₂ + C₅ * N₀ with hAdef
  have hA0 : A₁ + 2 * C₃ + C₅ ≤ A := by linarith
  refine ⟨fluidFeature χA χJ hardSphereViscosity hardSphereDiffusivity u θ, A, σ, min (min κ₁ κ₂) (1 / 2),
    by positivity, hσ, lt_min (lt_min hκ₁ hκ₂) (by norm_num), min_le_right _ _,
    fun t ht s hs f k => fluidCov_eq_inner hν hD hfluid hχ ht hs f k, hΨ.mono (by linarith),
    hbr.mono (by linarith), fun κ hκ hκle => ?_⟩
  have hκκ₁ : κ ≤ κ₁ := hκle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hκκ₂ : κ ≤ κ₂ := hκle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hκ1 : κ ≤ 1 := hκle.trans ((min_le_right _ _).trans (by norm_num))
  obtain ⟨F', g, hclass, hinit, hBG, hclose⟩ := hbg κ hκ hκκ₁
  have hbd' : ∀ t ∈ Icc 0 T, ∀ x v : Vec3, |F' t x v| ≤ C_F * Real.sqrt (unitMaxwellian v) := fun t ht x v => by
    rw [abs_of_nonneg (hBG.2.2.1 t ht x v).1]
    exact (hBG.2.2.1 t ht x v).2
  have hBG' : IsTheorem41Background T B B κ F' g := isTheorem41Background_mono hBG hGB hCB
  have hcl : IsCloseBackground T B κ u θ F' g := ⟨hBG', fun t ht x v =>
    ⟨(hclose t ht x v).1.trans (mul_le_mul_of_nonneg_right h1B hκ.le),
      fun j => ((hclose t ht x v).2 j).trans (mul_le_mul_of_nonneg_right h1B hκ.le)⟩⟩
  refine ⟨⟨F', hclass, hinit, C_F, hbd'⟩, fun F hF => ?_⟩
  -- the background is unique
  obtain ⟨Cb, hCb⟩ := hF.bounded
  have hFF : ∀ s ∈ Icc 0 T, F s = F' s := fun s hs => by
    funext x v
    refine background_unique hκ hT hF.classical hclass (C := max Cb C_F) (fun t ht x v => ?_) (fun t ht x v => ?_)
      (fun x v => (hF.initial x v).trans (hinit x v).symm) s hs x v
    · exact (hCb t ht x v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
    · exact (hbd' t ht x v).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
  have hlin : ∀ t ∈ Icc 0 T, ∀ (a b : ℝ) (f k : FluidTest),
      kineticFeature κ F' t (hydroKineticTest (a • f + b • k)) =
        a • kineticFeature κ F' t (hydroKineticTest f) + b • kineticFeature κ F' t (hydroKineticTest k) :=
    fun t ht a b f k => by
      rw [hydroKineticTest_combination]
      exact kineticFeature_combination hκ hBG' ht (hydroKineticTest_isKineticTest f)
        (hydroKineticTest_isKineticTest k) a b
  refine ⟨kineticFeature κ F', fun t ht s hs f k hf hk => ?_, ?_, fun t ht f => ?_, fun s hs t ht => ?_⟩
  · rw [kineticCov_congr hT.le hFF ht hs]
    exact kineticCov_eq_inner hκ hBG' ht hs hf hk
  · refine (isHermiteFeature_of_close (Φ := fun t f => kineticFeature κ F' t (hydroKineticTest f)) hκ hκ1 hC₃ hC₅ hA₁
      (fun t ht f k => ?_) (fun t ht a f => ?_) hΨ
      (fun t ht f => herr κ hκ (le_min hκκ₂ hκ1) F' g hcl t ht f)
      fun s hs t ht f => hshort κ hκ hκκ₂ F' g hBG' s hs t ht f).mono hA0
    · simpa using hlin t ht 1 1 f k
    · simpa using hlin t ht a 0 f 0
  · refine (herr κ hκ (le_min hκκ₂ hκ1) F' g hcl t ht f).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hκ.le) (testNorm5_nonneg f)
  · refine (hshort κ hκ hκκ₂ F' g hBG' s hs t ht _).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (div_nonneg (abs_nonneg _) hκ.le)

/-! ### From features to laws -/

section Laws

variable {T : ℝ} {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℝ K]

/-- The covariance of the tested field as a function of the features. -/
lemma hydroField_family {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {κ : ℝ} {F : ℝ → Vec3 → Vec3 → ℝ}
    {Z : ℝ × (Vec3 → Vec3 → ℝ) → Ω → ℝ} (hZ : IsKineticField κ T F μ Z) {Φ : ℝ → (Vec3 → Vec3 → ℝ) → K}
    (hΦ : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ f k : Vec3 → Vec3 → ℝ, IsKineticTest f → IsKineticTest k →
      kineticCov κ F (t, f) (s, k) = inner ℝ (Φ t f) (Φ s k)) :
    IsCenteredGaussianFamily μ {q | q.1 ∈ Icc 0 T}
      (fun q q' => inner ℝ (Φ q.1 (hydroKineticTest q.2)) (Φ q'.1 (hydroKineticTest q'.2))) (hydroField Z) :=
  IsCenteredGaussianFamily.reindex hZ (fun q : ℝ × FluidTest => (q.1, hydroKineticTest q.2))
    (fun q hq => ⟨hq, hydroKineticTest_isKineticTest q.2⟩) fun q hq q' hq' =>
      hΦ q.1 hq q'.1 hq' _ _ (hydroKineticTest_isKineticTest q.2) (hydroKineticTest_isKineticTest q'.2)

/-- The ground mode of a path is a Gaussian process with the covariance of the features. -/
lemma groundMode_family {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {Y : ℝ × FluidTest → Ω → ℝ}
    {G : ℝ → FluidTest → K} (hY : IsCenteredGaussianFamily μ {q | q.1 ∈ Icc 0 T}
      (fun q q' => inner ℝ (G q.1 q.2) (G q'.1 q'.2)) Y)
    {X : Ω → C(Icc (0 : ℝ) T, HermiteNeg10)} (hX : IsFieldPath μ T Y X) :
    IsCenteredGaussianFamily μ univ (fun s t : Icc (0 : ℝ) T =>
      inner ℝ (G s (modeTest groundMode)) (G t (modeTest groundMode))) fun t ω => hermiteCoord (X ω t) groundMode := by
  refine IsCenteredGaussianFamily.congr_ae (IsCenteredGaussianFamily.reindex hY
    (fun t : Icc (0 : ℝ) T => ((t : ℝ), modeTest groundMode)) (S' := univ) (fun t _ => t.2) fun _ _ _ _ => rfl) ?_
  intro t _
  filter_upwards [hX.2 t (modeTest groundMode)] with ω hω
  rw [← hω, testPairing_modeTest]

/-- The field `W (G t f)` of an isonormal process. -/
lemma isonormal_family {W : K → (ℕ → ℝ) → ℝ}
    (hW : IsCenteredGaussianFamily normalSeq univ (fun x y => inner ℝ x y) W) (G : ℝ → FluidTest → K) :
    IsCenteredGaussianFamily normalSeq {q : ℝ × FluidTest | q.1 ∈ Icc 0 T}
      (fun q q' => inner ℝ (G q.1 q.2) (G q'.1 q'.2)) fun q => W (G q.1 q.2) :=
  IsCenteredGaussianFamily.reindex hW (fun q : ℝ × FluidTest => G q.1 q.2) (fun _ _ => mem_univ _)
    fun _ _ _ _ => rfl

end Laws

lemma fluid_family {T ν D : ℝ} {u : ℝ → Vec3 → Vec3} {θ : ℝ → Vec3 → ℝ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : ℝ × FluidTest → Ω → ℝ} (hY : IsFluctuatingFluid ν D T u θ μ Y) {Ψ : ℝ → FluidTest → FieldSpace}
    (hΨ : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ f k : FluidTest,
      fluidCov ν D u θ (t, f) (s, k) = inner ℝ (Ψ t f) (Ψ s k)) :
    IsCenteredGaussianFamily μ {q | q.1 ∈ Icc 0 T} (fun q q' => inner ℝ (Ψ q.1 q.2) (Ψ q'.1 q'.2)) Y :=
  IsCenteredGaussianFamily.reindex hY (fun q : ℝ × FluidTest => q) (fun _ h => h) fun q hq q' hq' =>
    hΨ q.1 hq q'.1 hq' q.2 q'.2

/-- `κ (log (1/κ))^{1/2} → 0`. -/
lemma tendsto_rate {ι : Type} {l : Filter ι} {κ : ι → ℝ} (hpos : ∀ i, 0 < κ i) (hκ : Tendsto κ l (𝓝 0)) (C : ℝ)
    (hC : 0 ≤ C) : Tendsto (fun i => ENNReal.ofReal (C * κ i * Real.sqrt (Real.log (1 / κ i)))) l (𝓝 0) := by
  have h1 : Tendsto (fun i => C * Real.sqrt (κ i)) l (𝓝 0) := by
    simpa using ((Real.continuous_sqrt.tendsto 0).comp hκ).const_mul C
  have h2 : Tendsto (fun i => C * κ i * Real.sqrt (Real.log (1 / κ i))) l (𝓝 0) := by
    refine squeeze_zero (fun i => mul_nonneg (mul_nonneg hC (hpos i).le) (Real.sqrt_nonneg _)) (fun i => ?_) h1
    have hk := hpos i
    have h3 : Real.log (1 / κ i) ≤ 1 / κ i :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have h4 : Real.sqrt (Real.log (1 / κ i)) ≤ (Real.sqrt (κ i))⁻¹ := by
      rw [← Real.sqrt_inv, ← one_div]
      exact Real.sqrt_le_sqrt h3
    have h5 : κ i * (Real.sqrt (κ i))⁻¹ = Real.sqrt (κ i) := by
      rw [← div_eq_mul_inv, Real.div_sqrt]
    calc C * κ i * Real.sqrt (Real.log (1 / κ i)) ≤ C * κ i * (Real.sqrt (κ i))⁻¹ :=
          mul_le_mul_of_nonneg_left h4 (mul_nonneg hC hk.le)
      _ = C * Real.sqrt (κ i) := by rw [mul_assoc, h5]
  simpa using ENNReal.tendsto_ofReal h2

section Theorem

variable {T : ℝ} {u : ℝ → Vec3 → Vec3} {θ p : ℝ → Vec3 → ℝ}

theorem fluctuation_coupling_rate_proof (hT : 0 < T)
    (hfluid : IsStrongFluidSolution hardSphereViscosity hardSphereDiffusivity T u θ p) (hLions : LionsTripleInput) :
    ∃ κ₀ c C : ℝ, 0 < κ₀ ∧ 0 < c ∧ 0 < C ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∀ F : ℝ → Vec3 → Vec3 → ℝ,
      IsFluidBackground κ T u θ F →
      ∀ {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] (μ : Measure Ω) (μ' : Measure Ω')
        [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] (Z : ℝ × (Vec3 → Vec3 → ℝ) → Ω → ℝ)
        (Y : ℝ × FluidTest → Ω' → ℝ) (X : Ω → C(Icc (0 : ℝ) T, HermiteNeg10))
        (X' : Ω' → C(Icc (0 : ℝ) T, HermiteNeg10)),
        IsKineticField κ T F μ Z → IsFluctuatingFluid hardSphereViscosity hardSphereDiffusivity T u θ μ' Y →
        IsFieldPath μ T (hydroField Z) X → IsFieldPath μ' T Y X' →
        ENNReal.ofReal (c * κ * Real.sqrt (Real.log (1 / κ))) ≤ couplingError (μ.map X) (μ'.map X') ∧
          couplingError (μ.map X) (μ'.map X') ≤ ENNReal.ofReal (C * κ * Real.sqrt (Real.log (1 / κ))) := by
  obtain ⟨Ψ, A, σ, κ₁, hA, hσ, hκ₁, hκhalf, hΨcov, hΨ, hbr, hkin⟩ := exists_fluctuation_features hT hfluid hLions
  obtain ⟨W, hW, C, hC, hpath⟩ := exists_isonormal_paths FieldSpace hT hA
  obtain ⟨c, κ₂, hc, hκ₂, hlow⟩ := couplingError_lower_bound (K := FieldSpace) hT hσ hA
  refine ⟨min κ₁ κ₂, c, C, lt_min hκ₁ hκ₂, hc, hC, ?_⟩
  intro κ hκ hκle F hF Ω Ω' _ _ μ μ' _ _ Z Y X X' hZ hY hX hX'
  have hκκ₁ := hκle.trans (min_le_left _ _)
  obtain ⟨Φ, hΦcov, hΦ, herr, hshort⟩ := (hkin κ hκ hκκ₁).2 F hF
  have hZ' := hydroField_family hZ hΦcov
  have hY' := fluid_family hY hΨcov
  constructor
  · exact hlow κ hκ (hκle.trans (min_le_right _ _)) (fun t => Φ t (hydroKineticTest (modeTest groundMode)))
      (fun t => Ψ t (modeTest groundMode)) hshort hbr μ μ' X X' hX.1 hX'.1
      (groundMode_family (G := fun t f => Φ t (hydroKineticTest f)) hZ' hX) (groundMode_family hY' hX')
  · obtain ⟨X₀, X₀', hX₀, hX₀', hdist⟩ := hpath κ hκ (hκκ₁.trans hκhalf) (fun t f => Φ t (hydroKineticTest f)) Ψ hΦ hΨ
      herr
    rw [fieldPath_law_eq hZ' (isonormal_family hW fun t f => Φ t (hydroKineticTest f)) hX hX₀,
      fieldPath_law_eq hY' (isonormal_family hW Ψ) hX' hX₀']
    exact (couplingError_map_le hX₀.1 hX₀'.1).trans hdist

theorem fluctuation_convergence_proof (hT : 0 < T)
    (hfluid : IsStrongFluidSolution hardSphereViscosity hardSphereDiffusivity T u θ p) (hLions : LionsTripleInput)
    {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {κ : ι → ℝ} (hκpos : ∀ i, 0 < κ i) (hκ : Tendsto κ l (𝓝 0))
    {F : ι → ℝ → Vec3 → Vec3 → ℝ} (hF : ∀ i, IsFluidBackground (κ i) T u θ (F i))
    {Ω : ι → Type} [∀ i, MeasurableSpace (Ω i)] (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (Z : ∀ i, ℝ × (Vec3 → Vec3 → ℝ) → Ω i → ℝ) (hZ : ∀ i, IsKineticField (κ i) T (F i) (μ i) (Z i))
    {Ω' : Type} [MeasurableSpace Ω'] (μ' : Measure Ω') [IsProbabilityMeasure μ'] (Y : ℝ × FluidTest → Ω' → ℝ)
    (hY : IsFluctuatingFluid hardSphereViscosity hardSphereDiffusivity T u θ μ' Y)
    (X : ∀ i, Ω i → C(Icc (0 : ℝ) T, HermiteNeg10)) (hX : ∀ i, IsFieldPath (μ i) T (hydroField (Z i)) (X i))
    (X' : Ω' → C(Icc (0 : ℝ) T, HermiteNeg10)) (hX' : IsFieldPath μ' T Y X') :
    TendstoInDistribution X l X' μ μ' := by
  obtain ⟨κ₀, c, C, hκ₀, -, hC, hrate⟩ := fluctuation_coupling_rate_proof hT hfluid hLions
  refine tendstoInDistribution_of_couplingError (fun i => (hX i).1) hX'.1 ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_rate hκpos hκ C hC.le)
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hκ.eventually (ge_mem_nhds hκ₀)] with i hi
  exact (hrate (κ i) (hκpos i) hi (F i) (hF i) (μ i) μ' (Z i) Y (X i) X' (hZ i) hY (hX i) hX').2

/-- The continuous linear map from paths in `𝓗₋₁₀` to the paths of finitely many tested fields. -/
lemma exists_testPath (T : ℝ) {m : ℕ} (f : Fin m → FluidTest) :
    ∃ L : C(Icc (0 : ℝ) T, HermiteNeg10) →L[ℝ] C(Icc (0 : ℝ) T, Fin m → ℝ),
      ∀ X t j, L X t j = testPairing (f j) (X t) := by
  choose L hL using fun j => exists_testPairingCLM (f j)
  exact ⟨ContinuousLinearMap.compLeftContinuous ℝ (Icc (0 : ℝ) T) (ContinuousLinearMap.pi L), fun X t j => hL j (X t)⟩

/-- A bounded linear map changes a root mean square distance by at most its norm. -/
lemma rms_clm_le {E E' Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [MeasurableSpace Ω] (μ : Measure Ω) (L : E →L[ℝ] E') (X X' : Ω → E) :
    (∫⁻ ω, ‖L (X ω) - L (X' ω)‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) ≤
      ‖L‖ₑ * (∫⁻ ω, ‖X ω - X' ω‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  have h3 : ∀ ω, ‖L (X ω) - L (X' ω)‖ₑ ^ 2 ≤ ‖L‖ₑ ^ 2 * ‖X ω - X' ω‖ₑ ^ 2 := fun ω => by
    rw [← map_sub, ← mul_pow]
    exact pow_le_pow_left₀ zero_le (L.le_opENorm _) 2
  calc (∫⁻ ω, ‖L (X ω) - L (X' ω)‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ)
      ≤ (‖L‖ₑ ^ 2 * ∫⁻ ω, ‖X ω - X' ω‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
        refine ENNReal.rpow_le_rpow ?_ (by norm_num)
        rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top enorm_ne_top)]
        exact lintegral_mono h3
    _ = ‖L‖ₑ * (∫⁻ ω, ‖X ω - X' ω‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num

/-- Tested with finitely many Schwartz tests, a path in `𝓗₋₁₀` gives continuous versions. -/
lemma pathVersion_of_fieldPath {T : ℝ} {m : ℕ} {f : Fin m → FluidTest} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : ℝ × FluidTest → Ω → ℝ} {X : Ω → C(Icc (0 : ℝ) T, HermiteNeg10)} (hX : IsFieldPath μ T Y X)
    {L : C(Icc (0 : ℝ) T, HermiteNeg10) →L[ℝ] C(Icc (0 : ℝ) T, Fin m → ℝ)}
    (hL : ∀ X t j, L X t j = testPairing (f j) (X t)) :
    IsPathVersion μ T (fun j t => Y (t, f j)) fun ω => L (X ω) :=
  ⟨L.continuous.measurable.comp_aemeasurable hX.1, fun j t => (hX.2 t (f j)).mono fun _ hω => (hL _ t j).trans hω⟩

lemma tests_family {T : ℝ} {m : ℕ} (f : Fin m → FluidTest) {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {G : ℝ → FluidTest → FieldSpace} {Y : ℝ × FluidTest → Ω → ℝ}
    (h : IsCenteredGaussianFamily μ {q | q.1 ∈ Icc 0 T} (fun q q' => inner ℝ (G q.1 q.2) (G q'.1 q'.2)) Y) :
    IsCenteredGaussianFamily μ {q : ℝ × Fin m | q.1 ∈ Icc 0 T}
      (fun q q' => inner ℝ (G q.1 (f q.2)) (G q'.1 (f q'.2))) fun q => Y (q.1, f q.2) :=
  IsCenteredGaussianFamily.reindex h (fun q : ℝ × Fin m => (q.1, f q.2)) (fun _ hq => hq) fun _ _ _ _ => rfl

/-- Continuous versions of the tested fields have the law of the tested path. -/
lemma tests_law_eq {T : ℝ} {m : ℕ} (f : Fin m → FluidTest) {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {μ' : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] {G : ℝ → FluidTest → FieldSpace}
    {Y : ℝ × FluidTest → Ω → ℝ} {Y' : ℝ × FluidTest → Ω' → ℝ}
    (h : IsCenteredGaussianFamily μ {q | q.1 ∈ Icc 0 T} (fun q q' => inner ℝ (G q.1 q.2) (G q'.1 q'.2)) Y)
    (h' : IsCenteredGaussianFamily μ' {q | q.1 ∈ Icc 0 T} (fun q q' => inner ℝ (G q.1 q.2) (G q'.1 q'.2)) Y')
    {V : Ω → C(Icc (0 : ℝ) T, Fin m → ℝ)} {V' : Ω' → C(Icc (0 : ℝ) T, Fin m → ℝ)}
    (hV : IsPathVersion μ T (fun j t => Y (t, f j)) V) (hV' : IsPathVersion μ' T (fun j t => Y' (t, f j)) V') :
    μ.map V = μ'.map V' :=
  law_eq_of_same_cov (Z := fun j t => Y (t, f j)) (Z' := fun j t => Y' (t, f j)) (tests_family f h)
    (tests_family f h') hV hV'

theorem fluctuation_convergence_tests_proof (hT : 0 < T)
    (hfluid : IsStrongFluidSolution hardSphereViscosity hardSphereDiffusivity T u θ p) (hLions : LionsTripleInput)
    {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {κ : ι → ℝ} (hκpos : ∀ i, 0 < κ i) (hκ : Tendsto κ l (𝓝 0))
    {F : ι → ℝ → Vec3 → Vec3 → ℝ} (hF : ∀ i, IsFluidBackground (κ i) T u θ (F i))
    {Ω : ι → Type} [∀ i, MeasurableSpace (Ω i)] (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (Z : ∀ i, ℝ × (Vec3 → Vec3 → ℝ) → Ω i → ℝ) (hZ : ∀ i, IsKineticField (κ i) T (F i) (μ i) (Z i))
    {Ω' : Type} [MeasurableSpace Ω'] (μ' : Measure Ω') [IsProbabilityMeasure μ'] (Y : ℝ × FluidTest → Ω' → ℝ)
    (hY : IsFluctuatingFluid hardSphereViscosity hardSphereDiffusivity T u θ μ' Y) {m : ℕ} (f : Fin m → FluidTest)
    (V : ∀ i, Ω i → C(Icc (0 : ℝ) T, Fin m → ℝ))
    (hV : ∀ i, IsPathVersion (μ i) T (fun j t => hydroField (Z i) (t, f j)) (V i))
    (V' : Ω' → C(Icc (0 : ℝ) T, Fin m → ℝ)) (hV' : IsPathVersion μ' T (fun j t => Y (t, f j)) V') :
    TendstoInDistribution V l V' μ μ' := by
  obtain ⟨Ψ, A, σ, κ₁, hA, -, hκ₁, hκhalf, hΨcov, hΨ, -, hkin⟩ := exists_fluctuation_features hT hfluid hLions
  obtain ⟨W, hW, C, hC, hpath⟩ := exists_isonormal_paths FieldSpace hT hA
  obtain ⟨L, hL⟩ := exists_testPath T f
  refine tendstoInDistribution_of_couplingError (fun i => (hV i).1) hV'.1 ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h := fun i => ‖L‖ₑ * ENNReal.ofReal (C * κ i * Real.sqrt (Real.log (1 / κ i)))) ?_
    (Eventually.of_forall fun _ => zero_le) ?_
  · simpa using ENNReal.Tendsto.const_mul (tendsto_rate hκpos hκ C hC.le) (Or.inr enorm_ne_top)
  filter_upwards [hκ.eventually (ge_mem_nhds hκ₁)] with i hi
  obtain ⟨Φ, hΦcov, hΦ, herr, -⟩ := (hkin (κ i) (hκpos i) hi).2 (F i) (hF i)
  obtain ⟨X₀, X₀', hX₀, hX₀', hdist⟩ := hpath (κ i) (hκpos i) (hi.trans hκhalf)
    (fun t f => Φ t (hydroKineticTest f)) Ψ hΦ hΨ herr
  have hV₀ := pathVersion_of_fieldPath hX₀ hL
  have hV₀' := pathVersion_of_fieldPath hX₀' hL
  have e1 : (μ i).map (V i) = normalSeq.map fun ω => L (X₀ ω) :=
    tests_law_eq f (G := fun t f => Φ t (hydroKineticTest f)) (hydroField_family (hZ i) hΦcov)
      (isonormal_family hW fun t f => Φ t (hydroKineticTest f)) (hV i) hV₀
  have e2 : μ'.map V' = normalSeq.map fun ω => L (X₀' ω) :=
    tests_law_eq f (G := Ψ) (fluid_family hY hΨcov) (isonormal_family hW Ψ) hV' hV₀'
  have e3 := couplingError_map_le hV₀.1 hV₀'.1
  have e4 := rms_clm_le normalSeq L X₀ X₀'
  rw [e1, e2]
  exact e3.trans (e4.trans (mul_le_mul_right hdist _))

theorem fluctuation_fields_exist_proof (hT : 0 < T)
    (hfluid : IsStrongFluidSolution hardSphereViscosity hardSphereDiffusivity T u θ p) (hLions : LionsTripleInput) :
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (Y : ℝ × FluidTest → Ω → ℝ) (X : Ω → C(Icc (0 : ℝ) T, HermiteNeg10)),
      IsFluctuatingFluid hardSphereViscosity hardSphereDiffusivity T u θ μ Y ∧ IsFieldPath μ T Y X) ∧
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → (∃ F, IsFluidBackground κ T u θ F) ∧
      ∀ F, IsFluidBackground κ T u θ F →
        ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
          (Z : ℝ × (Vec3 → Vec3 → ℝ) → Ω → ℝ) (X : Ω → C(Icc (0 : ℝ) T, HermiteNeg10)),
          IsKineticField κ T F μ Z ∧ IsFieldPath μ T (hydroField Z) X := by
  obtain ⟨Ψ, A, σ, κ₁, hA, -, hκ₁, -, hΨcov, hΨ, -, hkin⟩ := exists_fluctuation_features hT hfluid hLions
  obtain ⟨W, hW, C, hC, hpath⟩ := exists_isonormal_paths FieldSpace hT hA
  have hself : ∀ G : ℝ → FluidTest → FieldSpace, IsHermiteFeature T A G →
      ∃ X, IsFieldPath normalSeq T (fun q => W (G q.1 q.2)) X := fun G hG => by
    obtain ⟨X, -, hX, -⟩ := hpath (1 / 2) (by norm_num) le_rfl G G hG hG fun t _ f => by
      rw [sub_self, norm_zero]
      have := testNorm5_nonneg f
      positivity
    exact ⟨X, hX⟩
  constructor
  · obtain ⟨X, hX⟩ := hself Ψ hΨ
    refine ⟨_, _, normalSeq, inferInstance, _, X, ?_, hX⟩
    exact IsCenteredGaussianFamily.reindex hW (fun q : ℝ × FluidTest => Ψ q.1 q.2) (fun _ _ => mem_univ _)
      fun q hq q' hq' => (hΨcov q.1 hq q'.1 hq' q.2 q'.2).symm
  · refine ⟨κ₁, hκ₁, fun κ hκ hκle => ⟨(hkin κ hκ hκle).1, fun F hF => ?_⟩⟩
    obtain ⟨Φ, hΦcov, hΦ, -, -⟩ := (hkin κ hκ hκle).2 F hF
    obtain ⟨X, hX⟩ := hself _ hΦ
    refine ⟨_, _, normalSeq, inferInstance, fun q => W (Φ q.1 q.2), X, ?_, hX⟩
    exact IsCenteredGaussianFamily.reindex hW (fun q : ℝ × (Vec3 → Vec3 → ℝ) => Φ q.1 q.2) (fun _ _ => mem_univ _)
      fun q hq q' hq' => (hΦcov q.1 hq.1 q'.1 hq'.1 q.2 q'.2 hq.2 hq'.2).symm

end Theorem

end HardSphereFluctuations.Proofs.Fluctuation
