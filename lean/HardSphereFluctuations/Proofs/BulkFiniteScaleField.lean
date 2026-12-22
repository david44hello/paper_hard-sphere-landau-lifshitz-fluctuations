-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.CoreSpaces
public import HardSphereFluctuations.Defs.AnalysisCore
public import HardSphereFluctuations.Defs.PaperInterfaces
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import HardSphereFluctuations.Proofs.BulkGaussianResponse
public import Mathlib.MeasureTheory.Function.L2Space
import HardSphereFluctuations.Proofs.BulkHeatAndPath
import HardSphereFluctuations.Proofs.BulkSpatialFourier
import HardSphereFluctuations.Proofs.BulkSpectra
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace HardSphereFluctuations.Proofs

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Filter Topology Set

/-! ### An orthogonal embedding of four copies of `L²(ℝ³ × ℝ)` over `(ℕ → ℝ, gaussSeqLaw)` -/

/-- The real Hilbert space `L²(ℝ³ × ℝ, ℝ)`. The noise has four orthogonal slots with values in it: the real and the imaginary
part of the excess, and the real and the imaginary part of the equilibrium field. -/
noncomputable abbrev BulkL2 := Lp ℝ 2 ((volume : Measure Vec3).prod (volume : Measure ℝ))

private lemma normSq3_nonneg_fs (x : Vec3) : 0 ≤ normSq3 x := by
  unfold normSq3 dot3
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

private lemma normSq3_eq_sum_fs (x : Vec3) : normSq3 x = ∑ i : Fin 3, (x i) ^ 2 := by
  unfold normSq3 dot3
  exact Finset.sum_congr rfl fun i _ => (sq (x i)).symm

private lemma normSq3_pos_of_ne_zero_fs {k : Vec3} (hk : k ≠ 0) : 0 < normSq3 k := by
  refine lt_of_le_of_ne (normSq3_nonneg_fs k) (Ne.symm fun h0 => hk ?_)
  rw [normSq3_eq_sum_fs, Fin.sum_univ_three] at h0
  funext i; fin_cases i <;> simp <;>
    nlinarith [sq_nonneg (k 0), sq_nonneg (k 1), sq_nonneg (k 2)]

private lemma normSq3_smul_fs (c : ℝ) (k : Vec3) : normSq3 (c • k) = c ^ 2 * normSq3 k := by
  rw [normSq3_eq_sum_fs, normSq3_eq_sum_fs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow]

private lemma normSq3_continuous_fs : Continuous (fun k : Vec3 => normSq3 k) := by
  have hEq : (fun k : Vec3 => normSq3 k) = fun k => ∑ i : Fin 3, (k i) ^ 2 :=
    funext normSq3_eq_sum_fs
  rw [hEq]
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2

private lemma continuous_smul_vec3_fst (c : ℝ) : Continuous (fun p : Vec3 × ℝ => c • p.1) :=
  continuous_pi fun i => continuous_const.mul ((continuous_apply i).comp continuous_fst)

private lemma continuous_smul_vec3 (c : ℝ) : Continuous (fun k : Vec3 => c • k) :=
  continuous_pi fun i => continuous_const.mul (continuous_apply i)

private lemma transverseProj_smul_fs {c : ℝ} (hc : c ≠ 0) (k g : Vec3) :
    transverseProj (c • k) g = transverseProj k g := by
  have hdot : dot3 (c • k) g = c * dot3 k g := by
    unfold dot3; simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
  have hns : normSq3 (c • k) = c ^ 2 * normSq3 k := normSq3_smul_fs c k
  funext i
  unfold transverseProj
  rw [hdot, hns, Pi.smul_apply, smul_eq_mul]
  by_cases hq : normSq3 k = 0
  · simp [hq]
  · field_simp [hc, hq]

private lemma fourierTransform3D_bound_fs (φ : Vec3 → ℝ) (k : Vec3) :
    ‖fourierTransform3D φ k‖ ≤ ∫ x : Vec3, |φ x| := by
  unfold fourierTransform3D
  calc ‖∫ x : Vec3, Complex.exp (-(Complex.I * (dot3 k x : ℂ))) * (φ x : ℂ)‖
      ≤ ∫ x : Vec3, ‖Complex.exp (-(Complex.I * (dot3 k x : ℂ))) * (φ x : ℂ)‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ x : Vec3, |φ x| := by
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        dsimp only
        rw [norm_mul, show -(Complex.I * (dot3 k x : ℂ)) = ((-dot3 k x : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

private lemma fourierTransform3D_continuous_fs (φ : Vec3 → ℝ) (hφ : Integrable φ volume) :
    Continuous (fourierTransform3D φ) := by
  rw [continuous_iff_continuousAt]
  intro k₀
  refine tendsto_integral_filter_of_dominated_convergence (bound := fun x : Vec3 => |φ x|) ?_ ?_ hφ.norm ?_
  · exact Eventually.of_forall fun k =>
      ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (by unfold dot3; simp only [Fin.sum_univ_three]; fun_prop : Continuous fun x : Vec3 => dot3 k x))).neg).aestronglyMeasurable).mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hφ.aestronglyMeasurable)
  · exact Eventually.of_forall fun k => ae_of_all _ fun x => by
      rw [norm_mul, show -(Complex.I * (dot3 k x : ℂ)) = ((-dot3 k x : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  · exact ae_of_all _ fun x => by
      have hc : Continuous fun k : Vec3 => Complex.exp (-(Complex.I * (dot3 k x : ℂ))) * (φ x : ℂ) := by
        refine (Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp ?_)).neg).mul continuous_const
        unfold dot3; simp only [Fin.sum_univ_three]; fun_prop
      exact hc.continuousAt

private lemma fourierTransform3D_zero_fs (φ : Vec3 → ℝ) :
    fourierTransform3D φ 0 = ((∫ x : Vec3, φ x : ℝ) : ℂ) := by
  unfold fourierTransform3D
  have hdot : ∀ x : Vec3, dot3 0 x = 0 := fun x => by
    unfold dot3; simp
  simp_rw [hdot, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, one_mul]
  exact integral_ofReal

lemma exists_bulkL2_canonical_coords :
    ∃ coord : BulkL2 → ℕ → ℝ,
      (∀ x y : BulkL2, HasSum (fun n : ℕ => coord x n * coord y n) (inner ℝ x y)) ∧
      (∀ x y : BulkL2, ∀ n : ℕ, coord (x + y) n = coord x n + coord y n) ∧
      (∀ (c : ℝ) (x : BulkL2) (n : ℕ), coord (c • x) n = c * coord x n) ∧
      (∀ n : ℕ, coord 0 n = 0) := by
  classical
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  have : SecondCountableTopology BulkL2 := inferInstance
  obtain ⟨w, b, _hb⟩ := exists_hilbertBasis ℝ BulkL2
  have : Countable w := countable_of_hilbertBasis_secondCountable b
  let : Encodable w := Encodable.ofCountable w
  let coord : BulkL2 → ℕ → ℝ := fun x n =>
    match Encodable.decode₂ w n with
    | some i => inner ℝ (b i) x
    | none => 0
  refine ⟨coord, ?_, ?_, ?_, ?_⟩
  · intro x y
    have hBase : HasSum (fun i : w => inner ℝ (b i) x * inner ℝ (b i) y) (inner ℝ x y) := by
      have h := b.hasSum_inner_mul_inner x y
      refine h.congr_fun fun i => ?_
      rw [real_inner_comm (b i) x]
    have hComp : (fun i : w => coord x (Encodable.encode i) * coord y (Encodable.encode i)) =
        fun i : w => inner ℝ (b i) x * inner ℝ (b i) y := by
      funext i; simp [coord, Encodable.decode₂_encode]
    rw [← hComp] at hBase
    refine (Function.Injective.hasSum_iff Encodable.encode_injective ?_).mp hBase
    intro n hn
    cases hdec : Encodable.decode₂ w n with
    | none => simp [coord, hdec]
    | some i =>
      exfalso; apply hn
      exact ⟨i, Encodable.decode₂_eq_some.mp hdec⟩
  · intro x y n
    dsimp [coord]
    cases Encodable.decode₂ w n with
    | none => simp
    | some i => exact inner_add_right _ _ _
  · intro c x n
    dsimp [coord]
    cases Encodable.decode₂ w n with
    | none => simp
    | some i => exact inner_smul_right _ _ _
  · intro n
    dsimp [coord]
    cases Encodable.decode₂ w n with
    | none => rfl
    | some i => exact inner_zero_right _

/-- A fixed choice of coordinates `BulkL2 → ℕ → ℝ`, linear and with `⟪x, y⟫ = ∑ₙ xₙ yₙ`. All four slots of
`bulkCoupledCommonResponse` and of `bulkCoupledParabolicField` use it. -/
noncomputable def bulkL2Coord : BulkL2 → ℕ → ℝ :=
  Classical.choose exists_bulkL2_canonical_coords

lemma bulkL2Coord_hasSum (x y : BulkL2) :
    HasSum (fun n : ℕ => bulkL2Coord x n * bulkL2Coord y n) (inner ℝ x y) :=
  (Classical.choose_spec exists_bulkL2_canonical_coords).1 x y

lemma bulkL2Coord_add (x y : BulkL2) (n : ℕ) :
    bulkL2Coord (x + y) n = bulkL2Coord x n + bulkL2Coord y n :=
  (Classical.choose_spec exists_bulkL2_canonical_coords).2.1 x y n

lemma bulkL2Coord_smul (c : ℝ) (x : BulkL2) (n : ℕ) :
    bulkL2Coord (c • x) n = c * bulkL2Coord x n :=
  (Classical.choose_spec exists_bulkL2_canonical_coords).2.2.1 c x n

lemma bulkL2Coord_zero (n : ℕ) : bulkL2Coord 0 n = 0 :=
  (Classical.choose_spec exists_bulkL2_canonical_coords).2.2.2 n

lemma bulkL2Coord_sub (x y : BulkL2) (n : ℕ) :
    bulkL2Coord (x - y) n = bulkL2Coord x n - bulkL2Coord y n := by
  rw [sub_eq_add_neg, bulkL2Coord_add, show -y = (-1 : ℝ) • y by simp,
    bulkL2Coord_smul]; ring

lemma bulkL2Coord_sum {ι : Type*} (s : Finset ι) (f : ι → BulkL2) (n : ℕ) :
    bulkL2Coord (∑ i ∈ s, f i) n = ∑ i ∈ s, bulkL2Coord (f i) n := by
  classical
  induction s using Finset.induction with
  | empty => simp [bulkL2Coord_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, bulkL2Coord_add, ih, Finset.sum_insert ha]

/-- Interleaves four elements `x₀, x₁, x₂, x₃` of `BulkL2` into one sequence in `ℓ²(ℕ)`:
- slot `0` (`4n + 0`): excess, real part
- slot `1` (`4n + 1`): excess, imaginary part
- slot `2` (`4n + 2`): equilibrium, real part
- slot `3` (`4n + 3`): equilibrium, imaginary part. -/
noncomputable def interleave4 (x₀ x₁ x₂ x₃ : BulkL2) (m : ℕ) : ℝ :=
  match m % 4 with
  | 0 => bulkL2Coord x₀ (m / 4)
  | 1 => bulkL2Coord x₁ (m / 4)
  | 2 => bulkL2Coord x₂ (m / 4)
  | _ => bulkL2Coord x₃ (m / 4)

lemma interleave4_add (x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ : BulkL2) (m : ℕ) :
    interleave4 (x₀ + y₀) (x₁ + y₁) (x₂ + y₂) (x₃ + y₃) m =
      interleave4 x₀ x₁ x₂ x₃ m + interleave4 y₀ y₁ y₂ y₃ m := by
  unfold interleave4
  have h4 : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  rcases h4 with h | h | h | h <;> simp [h, bulkL2Coord_add]

lemma interleave4_sub (x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ : BulkL2) (m : ℕ) :
    interleave4 (x₀ - y₀) (x₁ - y₁) (x₂ - y₂) (x₃ - y₃) m =
      interleave4 x₀ x₁ x₂ x₃ m - interleave4 y₀ y₁ y₂ y₃ m := by
  unfold interleave4
  have h4 : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  rcases h4 with h | h | h | h <;> simp [h, bulkL2Coord_sub]

lemma interleave4_smul (c : ℝ) (x₀ x₁ x₂ x₃ : BulkL2) (m : ℕ) :
    interleave4 (c • x₀) (c • x₁) (c • x₂) (c • x₃) m =
      c * interleave4 x₀ x₁ x₂ x₃ m := by
  unfold interleave4
  have h4 : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  rcases h4 with h | h | h | h <;> simp [h, bulkL2Coord_smul]

lemma interleave4_zero (m : ℕ) : interleave4 0 0 0 0 m = 0 := by
  unfold interleave4
  have h4 : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  rcases h4 with h | h | h | h <;> simp [h, bulkL2Coord_zero]

lemma interleave4_sum {ι : Type*} (s : Finset ι) (x₀ x₁ x₂ x₃ : ι → BulkL2) (m : ℕ) :
    interleave4 (∑ i ∈ s, x₀ i) (∑ i ∈ s, x₁ i) (∑ i ∈ s, x₂ i) (∑ i ∈ s, x₃ i) m =
      ∑ i ∈ s, interleave4 (x₀ i) (x₁ i) (x₂ i) (x₃ i) m := by
  unfold interleave4
  have h4 : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  rcases h4 with h | h | h | h <;> simp [h, bulkL2Coord_sum]

private lemma hasSum_slot4 (r : ℕ) (hr : r < 4) (x y : BulkL2) :
    HasSum (fun m : ℕ => if m % 4 = r then bulkL2Coord x (m / 4) * bulkL2Coord y (m / 4) else 0)
      (inner ℝ x y) := by
  let emb : ℕ → ℕ := fun n => 4 * n + r
  have hinj : Function.Injective emb := fun a b h => by dsimp [emb] at h; omega
  have hBase := bulkL2Coord_hasSum x y
  have hComp : (fun n : ℕ => if emb n % 4 = r then bulkL2Coord x (emb n / 4) * bulkL2Coord y (emb n / 4) else 0) =
      fun n => bulkL2Coord x n * bulkL2Coord y n := by
    funext n
    have h1 : emb n % 4 = r := by dsimp [emb]; omega
    have h2 : emb n / 4 = n := by dsimp [emb]; omega
    simp [h1, h2]
  rw [← hComp] at hBase
  refine (Function.Injective.hasSum_iff hinj ?_).mp hBase
  intro m hm
  have hne : m % 4 ≠ r := by
    intro heq
    apply hm
    refine ⟨m / 4, ?_⟩
    dsimp [emb]; omega
  simp [hne]

/-- Parseval identity for four slots:
`∑' m, interleave4 x₀ x₁ x₂ x₃ m * interleave4 y₀ y₁ y₂ y₃ m = ⟪x₀, y₀⟫ + ⟪x₁, y₁⟫ + ⟪x₂, y₂⟫ + ⟪x₃, y₃⟫`. -/
lemma interleave4_hasSum (x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ : BulkL2) :
    HasSum (fun m : ℕ => interleave4 x₀ x₁ x₂ x₃ m * interleave4 y₀ y₁ y₂ y₃ m)
      (inner ℝ x₀ y₀ + inner ℝ x₁ y₁ + inner ℝ x₂ y₂ + inner ℝ x₃ y₃) := by
  have h0 := hasSum_slot4 0 (by norm_num) x₀ y₀
  have h1 := hasSum_slot4 1 (by norm_num) x₁ y₁
  have h2 := hasSum_slot4 2 (by norm_num) x₂ y₂
  have h3 := hasSum_slot4 3 (by norm_num) x₃ y₃
  have hAll := ((h0.add h1).add h2).add h3
  refine hAll.congr_fun fun m => ?_
  unfold interleave4
  have h4 : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  rcases h4 with h | h | h | h <;> simp [h]

lemma interleave4_summable_sq (x₀ x₁ x₂ x₃ : BulkL2) :
    Summable (fun m : ℕ => (interleave4 x₀ x₁ x₂ x₃ m) ^ 2) := by
  have h := (interleave4_hasSum x₀ x₁ x₂ x₃ x₀ x₁ x₂ x₃).summable
  simpa [sq] using h

lemma interleave4_tsum_sq (x₀ x₁ x₂ x₃ : BulkL2) :
    (∑' m : ℕ, (interleave4 x₀ x₁ x₂ x₃ m) ^ 2) =
      ‖x₀‖ ^ 2 + ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 + ‖x₃‖ ^ 2 := by
  have h := (interleave4_hasSum x₀ x₁ x₂ x₃ x₀ x₁ x₂ x₃).tsum_eq
  simpa [sq, real_inner_self_eq_norm_sq] using h

/-! ### Excess features at finite scale (real and imaginary part) -/

/-- Real part of the excess feature: `-Re(φ̂(k / √A)) * Φ_t(k, τ)`. -/
noncomputable def excessReFn (D ν : ℝ) (g : Vec3) (φ : Vec3 → ℝ) (A t : ℝ) (p : Vec3 × ℝ) : ℝ :=
  -((fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).re) * bulkFeatureFn D ν g t p

/-- Imaginary part of the excess feature: `-Im(φ̂(k / √A)) * Φ_t(k, τ)`. -/
noncomputable def excessImFn (D ν : ℝ) (g : Vec3) (φ : Vec3 → ℝ) (A t : ℝ) (p : Vec3 × ℝ) : ℝ :=
  -((fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).im) * bulkFeatureFn D ν g t p

lemma excessReFn_memLp
    {D ν : ℝ} {g : Vec3} (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0)
    (φ : Vec3 → ℝ) (hφ : Integrable φ volume) (A : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    MemLp (excessReFn D ν g φ A t) 2 (volume.prod volume) := by
  have hCont : Continuous (fun p : Vec3 × ℝ =>
      -((fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).re)) :=
    (Complex.continuous_re.comp ((fourierTransform3D_continuous_fs φ hφ).comp
      (continuous_smul_vec3_fst _))).neg
  have hMeas : AEStronglyMeasurable (excessReFn D ν g φ A t) (volume.prod volume) :=
    hCont.aestronglyMeasurable.mul (bulkFeatureFn_aestronglyMeasurable D ν g t)
  rw [memLp_two_iff_integrable_sq hMeas]
  have hBase : Integrable (fun p : Vec3 × ℝ => (bulkFeatureFn D ν g t p) ^ 2) (volume.prod volume) := by
    simpa [sq] using (bulkFeatureFn_mul_integral hD hν hg ht ht).1
  refine (hBase.const_mul ((∫ x : Vec3, |φ x|) ^ 2)).mono' (hMeas.pow 2) (ae_of_all _ fun p => ?_)
  dsimp [excessReFn]
  rw [abs_of_nonneg (sq_nonneg _), mul_pow, neg_sq]
  have h1 : |((fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).re)| ≤ ∫ x : Vec3, |φ x| :=
    (Complex.abs_re_le_norm _).trans (fourierTransform3D_bound_fs φ _)
  have h2 : ((fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).re) ^ 2 ≤ (∫ x : Vec3, |φ x|) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)

lemma excessImFn_memLp
    {D ν : ℝ} {g : Vec3} (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0)
    (φ : Vec3 → ℝ) (hφ : Integrable φ volume) (A : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    MemLp (excessImFn D ν g φ A t) 2 (volume.prod volume) := by
  have hCont : Continuous (fun p : Vec3 × ℝ =>
      -((fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).im)) :=
    (Complex.continuous_im.comp ((fourierTransform3D_continuous_fs φ hφ).comp
      (continuous_smul_vec3_fst _))).neg
  have hMeas : AEStronglyMeasurable (excessImFn D ν g φ A t) (volume.prod volume) :=
    hCont.aestronglyMeasurable.mul (bulkFeatureFn_aestronglyMeasurable D ν g t)
  rw [memLp_two_iff_integrable_sq hMeas]
  have hBase : Integrable (fun p : Vec3 × ℝ => (bulkFeatureFn D ν g t p) ^ 2) (volume.prod volume) := by
    simpa [sq] using (bulkFeatureFn_mul_integral hD hν hg ht ht).1
  refine (hBase.const_mul ((∫ x : Vec3, |φ x|) ^ 2)).mono' (hMeas.pow 2) (ae_of_all _ fun p => ?_)
  dsimp [excessImFn]
  rw [abs_of_nonneg (sq_nonneg _), mul_pow, neg_sq]
  have h1 : |((fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).im)| ≤ ∫ x : Vec3, |φ x| :=
    (Complex.abs_im_le_norm _).trans (fourierTransform3D_bound_fs φ _)
  have h2 : ((fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).im) ^ 2 ≤ (∫ x : Vec3, |φ x|) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)

noncomputable def excessReL2
    (D ν : ℝ) (g : Vec3) (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0)
    (φ : Vec3 → ℝ) (hφ : Integrable φ volume) (A t : ℝ) : BulkL2 :=
  if ht : 0 ≤ t then (excessReFn_memLp hD hν hg φ hφ A ht).toLp (excessReFn D ν g φ A t) else 0

noncomputable def excessImL2
    (D ν : ℝ) (g : Vec3) (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0)
    (φ : Vec3 → ℝ) (hφ : Integrable φ volume) (A t : ℝ) : BulkL2 :=
  if ht : 0 ≤ t then (excessImFn_memLp hD hν hg φ hφ A ht).toLp (excessImFn D ν g φ A t) else 0

private lemma setIntegral_Icc_comp_mul_pos {A b : ℝ} (hA : 0 < A) (f : ℝ → ℝ) :
    (∫ x in Set.Icc (0 : ℝ) b, f (A * x)) = A⁻¹ * ∫ u in Set.Icc (0 : ℝ) (A * b), f u := by
  rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc]
  have hCh := Measure.integral_comp_mul_left (fun u => (Set.Icc (0 : ℝ) (A * b)).indicator f u) A
  rw [abs_of_pos (inv_pos.mpr hA), smul_eq_mul] at hCh
  rw [← hCh]
  congr 1; funext x
  by_cases hx : x ∈ Set.Icc (0 : ℝ) b
  · have hAx : A * x ∈ Set.Icc (0 : ℝ) (A * b) :=
      ⟨mul_nonneg hA.le hx.1, mul_le_mul_of_nonneg_left hx.2 hA.le⟩
    rw [Set.indicator_of_mem hx, Set.indicator_of_mem hAx]
  · have hAx : A * x ∉ Set.Icc (0 : ℝ) (A * b) := fun h => hx
      ⟨nonneg_of_mul_nonneg_right h.1 hA, le_of_mul_le_mul_left h.2 hA⟩
    rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hAx]

/-- Parabolic scaling of `transientExcessSpectrum`:
`S^{ex}_{t,s}(√A p) = A^{-2} S^{ex}_{At, As}(p)` for `A > 0`, `t ≥ 0`, `s ≥ 0`. -/
lemma transientExcessSpectrum_scale
    (D ν : ℝ) (p g : Vec3) {A t s : ℝ} (hA : 0 < A) (_ht : 0 ≤ t) (_hs : 0 ≤ s) :
    transientExcessSpectrum D ν (Real.sqrt A • p) g t s =
      A ^ (-(2 : ℝ)) * transientExcessSpectrum D ν p g (A * t) (A * s) := by
  unfold transientExcessSpectrum transientExcessKernel
  rw [transverseProj_smul_fs (Real.sqrt_pos.mpr hA).ne' p g, normSq3_smul_fs, Real.sq_sqrt hA.le]
  have hInner : ∀ r : ℝ,
      (∫ r' in Set.Icc (0 : ℝ) s,
        Real.exp (-(D * (A * normSq3 p) * (r + r') + ν * (A * normSq3 p) * |(t - r) - (s - r')|))) =
      A⁻¹ * ∫ u' in Set.Icc (0 : ℝ) (A * s),
        Real.exp (-(D * normSq3 p * (A * r + u') + ν * normSq3 p * |(A * t - A * r) - (A * s - u')|)) := by
    intro r
    rw [← setIntegral_Icc_comp_mul_pos hA (b := s) (f := fun u' : ℝ =>
      Real.exp (-(D * normSq3 p * (A * r + u') + ν * normSq3 p * |(A * t - A * r) - (A * s - u')|)))]
    refine setIntegral_congr_fun measurableSet_Icc fun r' _ => ?_
    congr 1; congr 1
    have hAbs : |(A * t - A * r) - (A * s - A * r')| = A * |(t - r) - (s - r')| := by
      rw [show (A * t - A * r) - (A * s - A * r') = A * ((t - r) - (s - r')) by ring,
        abs_mul, abs_of_pos hA]
    rw [hAbs]; ring
  simp_rw [hInner, integral_const_mul]
  rw [setIntegral_Icc_comp_mul_pos hA (b := t) (f := fun u : ℝ => ∫ u' in Set.Icc (0 : ℝ) (A * s),
    Real.exp (-(D * normSq3 p * (u + u') + ν * normSq3 p * |(A * t - u) - (A * s - u')|)))]
  rw [show A ^ (-(2 : ℝ)) = A⁻¹ * A⁻¹ by
    rw [Real.rpow_neg hA.le, Real.rpow_two, sq, mul_inv_rev]]
  ring

/-- Inner product of the two excess slots `(excessReL2, excessImL2)` for two test functions `φ, ψ ∈ L¹(ℝ³)`, `A > 0` and
`t, s ≥ 0`. It equals `A^{-1/2} excessCrossCovFourier` at the times `A t`, `A s`. -/
lemma excess_inner_sum_eq
    {D ν : ℝ} {g : Vec3} (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0)
    (φ ψ : Vec3 → ℝ) (hφ : Integrable φ volume) (hψ : Integrable ψ volume)
    {A t s : ℝ} (hA : 0 < A) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    inner ℝ (excessReL2 D ν g hD hν hg φ hφ A t) (excessReL2 D ν g hD hν hg ψ hψ A s) +
    inner ℝ (excessImL2 D ν g hD hν hg φ hφ A t) (excessImL2 D ν g hD hν hg ψ hψ A s) =
      A ^ (-((1 : ℝ) / 2)) *
        excessCrossCovFourier D ν g
          (fun p => (fourierTransform3D φ p * starRingEnd ℂ (fourierTransform3D ψ p)).re)
          (A * t) (A * s) := by
  unfold excessReL2 excessImL2
  simp only [dite_eq_left ht, dite_eq_left hs]
  rw [L2.inner_def, L2.inner_def]
  have hAeRe : (fun p : Vec3 × ℝ =>
      inner ℝ ((excessReFn_memLp hD hν hg φ hφ A ht).toLp (excessReFn D ν g φ A t) p)
        ((excessReFn_memLp hD hν hg ψ hψ A hs).toLp (excessReFn D ν g ψ A s) p)) =ᵐ[volume.prod volume]
      fun p => excessReFn D ν g φ A t p * excessReFn D ν g ψ A s p := by
    filter_upwards [(excessReFn_memLp hD hν hg φ hφ A ht).coeFn_toLp,
      (excessReFn_memLp hD hν hg ψ hψ A hs).coeFn_toLp] with p h1 h2
    rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
  have hAeIm : (fun p : Vec3 × ℝ =>
      inner ℝ ((excessImFn_memLp hD hν hg φ hφ A ht).toLp (excessImFn D ν g φ A t) p)
        ((excessImFn_memLp hD hν hg ψ hψ A hs).toLp (excessImFn D ν g ψ A s) p)) =ᵐ[volume.prod volume]
      fun p => excessImFn D ν g φ A t p * excessImFn D ν g ψ A s p := by
    filter_upwards [(excessImFn_memLp hD hν hg φ hφ A ht).coeFn_toLp,
      (excessImFn_memLp hD hν hg ψ hψ A hs).coeFn_toLp] with p h1 h2
    rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [integral_congr_ae hAeRe, integral_congr_ae hAeIm]
  have hBase := bulkFeatureFn_mul_integral hD hν hg ht hs
  have hContRe : Continuous (fun p : Vec3 × ℝ =>
      (fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).re *
      (fourierTransform3D ψ (A ^ (-((1 : ℝ) / 2)) • p.1)).re) :=
    (Complex.continuous_re.comp ((fourierTransform3D_continuous_fs φ hφ).comp
      (continuous_smul_vec3_fst _))).mul
    (Complex.continuous_re.comp ((fourierTransform3D_continuous_fs ψ hψ).comp
      (continuous_smul_vec3_fst _)))
  have hContIm : Continuous (fun p : Vec3 × ℝ =>
      (fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).im *
      (fourierTransform3D ψ (A ^ (-((1 : ℝ) / 2)) • p.1)).im) :=
    (Complex.continuous_im.comp ((fourierTransform3D_continuous_fs φ hφ).comp
      (continuous_smul_vec3_fst _))).mul
    (Complex.continuous_im.comp ((fourierTransform3D_continuous_fs ψ hψ).comp
      (continuous_smul_vec3_fst _)))
  have hIntRe : Integrable (fun p : Vec3 × ℝ => excessReFn D ν g φ A t p * excessReFn D ν g ψ A s p)
      (volume.prod volume) := by
    have hEq : (fun p : Vec3 × ℝ => excessReFn D ν g φ A t p * excessReFn D ν g ψ A s p) =
        fun p => ((fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).re *
          (fourierTransform3D ψ (A ^ (-((1 : ℝ) / 2)) • p.1)).re) *
          (bulkFeatureFn D ν g t p * bulkFeatureFn D ν g s p) := by
      funext p; dsimp [excessReFn]; ring
    rw [hEq]
    refine (hBase.1.norm.const_mul ((∫ x : Vec3, |φ x|) * (∫ x : Vec3, |ψ x|))).mono'
      (hContRe.aestronglyMeasurable.mul
        ((bulkFeatureFn_aestronglyMeasurable D ν g t).mul (bulkFeatureFn_aestronglyMeasurable D ν g s)))
      (ae_of_all _ fun p => ?_)
    rw [norm_mul, norm_mul]
    have h1 := (Complex.abs_re_le_norm _).trans (fourierTransform3D_bound_fs φ (A ^ (-((1 : ℝ) / 2)) • p.1))
    have h2 := (Complex.abs_re_le_norm _).trans (fourierTransform3D_bound_fs ψ (A ^ (-((1 : ℝ) / 2)) • p.1))
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul h1 h2 (abs_nonneg _) (integral_nonneg fun _ => abs_nonneg _)) (norm_nonneg _)
  have hIntIm : Integrable (fun p : Vec3 × ℝ => excessImFn D ν g φ A t p * excessImFn D ν g ψ A s p)
      (volume.prod volume) := by
    have hEq : (fun p : Vec3 × ℝ => excessImFn D ν g φ A t p * excessImFn D ν g ψ A s p) =
        fun p => ((fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).im *
          (fourierTransform3D ψ (A ^ (-((1 : ℝ) / 2)) • p.1)).im) *
          (bulkFeatureFn D ν g t p * bulkFeatureFn D ν g s p) := by
      funext p; dsimp [excessImFn]; ring
    rw [hEq]
    refine (hBase.1.norm.const_mul ((∫ x : Vec3, |φ x|) * (∫ x : Vec3, |ψ x|))).mono'
      (hContIm.aestronglyMeasurable.mul
        ((bulkFeatureFn_aestronglyMeasurable D ν g t).mul (bulkFeatureFn_aestronglyMeasurable D ν g s)))
      (ae_of_all _ fun p => ?_)
    rw [norm_mul, norm_mul]
    have h1 := (Complex.abs_im_le_norm _).trans (fourierTransform3D_bound_fs φ (A ^ (-((1 : ℝ) / 2)) • p.1))
    have h2 := (Complex.abs_im_le_norm _).trans (fourierTransform3D_bound_fs ψ (A ^ (-((1 : ℝ) / 2)) • p.1))
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul h1 h2 (abs_nonneg _) (integral_nonneg fun _ => abs_nonneg _)) (norm_nonneg _)
  rw [← integral_add hIntRe hIntIm]
  rw [MeasureTheory.integral_prod
    (f := fun p : Vec3 × ℝ =>
      excessReFn D ν g φ A t p * excessReFn D ν g ψ A s p +
      excessImFn D ν g φ A t p * excessImFn D ν g ψ A s p)
    (hIntRe.add hIntIm)]
  have hAE_ne : ∀ᵐ k : Vec3 ∂volume, k ≠ 0 := by rw [ae_iff]; simp
  have hPow2 : ((2 * Real.pi) ^ (-((3 : ℝ) / 2))) ^ 2 = (2 * Real.pi) ^ (-(3 : ℝ)) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; congr 1; norm_num
  have hOuter : (fun k : Vec3 => ∫ τ : ℝ,
      excessReFn D ν g φ A t (k, τ) * excessReFn D ν g ψ A s (k, τ) +
      excessImFn D ν g φ A t (k, τ) * excessImFn D ν g ψ A s (k, τ)) =ᵐ[volume]
      fun k => (2 * Real.pi) ^ (-(3 : ℝ)) *
        ((fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • k) *
          starRingEnd ℂ (fourierTransform3D ψ (A ^ (-((1 : ℝ) / 2)) • k))).re *
         transientExcessSpectrum D ν k g t s) := by
    filter_upwards [hAE_ne] with k hk
    have hOU := causalOUKernel_inner_eq_transient hD hν (normSq3_pos_of_ne_zero_fs hk) ht hs
    have hns : (norm3 (transverseProj k g)) ^ 2 = normSq3 (transverseProj k g) :=
      Real.sq_sqrt (normSq3_nonneg_fs _)
    have hSlice : (fun τ : ℝ =>
        excessReFn D ν g φ A t (k, τ) * excessReFn D ν g ψ A s (k, τ) +
        excessImFn D ν g φ A t (k, τ) * excessImFn D ν g ψ A s (k, τ)) =
        fun τ => ((2 * Real.pi) ^ (-(3 : ℝ)) *
          (fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • k) *
            starRingEnd ℂ (fourierTransform3D ψ (A ^ (-((1 : ℝ) / 2)) • k))).re *
          normSq3 (transverseProj k g)) *
          (causalOUKernel D ν (normSq3 k) τ t * causalOUKernel D ν (normSq3 k) τ s) := by
      funext τ
      dsimp only [excessReFn, excessImFn, bulkFeatureFn]
      simp only [ite_eq_right hk, Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add]
      set z := fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • k)
      set w := fourierTransform3D ψ (A ^ (-((1 : ℝ) / 2)) • k)
      calc -z.re * ((2 * Real.pi) ^ (-((3 : ℝ) / 2)) * norm3 (transverseProj k g) *
              causalOUKernel D ν (normSq3 k) τ t) *
            (-w.re * ((2 * Real.pi) ^ (-((3 : ℝ) / 2)) * norm3 (transverseProj k g) *
              causalOUKernel D ν (normSq3 k) τ s)) +
            -z.im * ((2 * Real.pi) ^ (-((3 : ℝ) / 2)) * norm3 (transverseProj k g) *
              causalOUKernel D ν (normSq3 k) τ t) *
            (-w.im * ((2 * Real.pi) ^ (-((3 : ℝ) / 2)) * norm3 (transverseProj k g) *
              causalOUKernel D ν (normSq3 k) τ s))
          = ((2 * Real.pi) ^ (-((3 : ℝ) / 2))) ^ 2 * (z.re * w.re + z.im * w.im) *
              (norm3 (transverseProj k g)) ^ 2 *
              (causalOUKernel D ν (normSq3 k) τ t * causalOUKernel D ν (normSq3 k) τ s) := by ring
        _ = _ := by rw [hPow2, hns]
    rw [hSlice, integral_const_mul, hOU.2]
    unfold transientExcessSpectrum; ring
  rw [integral_congr_ae hOuter, integral_const_mul]
  -- Rescale k = √A • p via Measure.integral_comp_smul
  have hScale := Measure.integral_comp_smul (volume : Measure Vec3)
    (fun k : Vec3 =>
      (fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • k) *
        starRingEnd ℂ (fourierTransform3D ψ (A ^ (-((1 : ℝ) / 2)) • k))).re *
      transientExcessSpectrum D ν k g t s) (Real.sqrt A)
  have hSqrtPos : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
  simp only [Module.finrank_fin_fun, abs_inv, abs_pow, abs_of_pos hSqrtPos, smul_eq_mul] at hScale
  have hCancel : ∀ p : Vec3, A ^ (-((1 : ℝ) / 2)) • (Real.sqrt A • p) = p := fun p => by
    rw [smul_smul, Real.sqrt_eq_rpow, ← Real.rpow_add hA]; norm_num
  have hIntegrandEq : (fun p : Vec3 =>
      (fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • (Real.sqrt A • p)) *
        starRingEnd ℂ (fourierTransform3D ψ (A ^ (-((1 : ℝ) / 2)) • (Real.sqrt A • p)))).re *
      transientExcessSpectrum D ν (Real.sqrt A • p) g t s) =
      fun p => A ^ (-(2 : ℝ)) *
        ((fourierTransform3D φ p * starRingEnd ℂ (fourierTransform3D ψ p)).re *
         transientExcessSpectrum D ν p g (A * t) (A * s)) := by
    funext p
    rw [hCancel p, transientExcessSpectrum_scale D ν p g hA ht hs]
    ring
  rw [hIntegrandEq, integral_const_mul] at hScale
  have hInvScale : (∫ k : Vec3,
      (fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • k) *
        starRingEnd ℂ (fourierTransform3D ψ (A ^ (-((1 : ℝ) / 2)) • k))).re *
      transientExcessSpectrum D ν k g t s) =
      (Real.sqrt A) ^ 3 * (A ^ (-(2 : ℝ)) * ∫ p : Vec3,
        (fourierTransform3D φ p * starRingEnd ℂ (fourierTransform3D ψ p)).re *
        transientExcessSpectrum D ν p g (A * t) (A * s)) := by
    have hpow_ne : ((Real.sqrt A) ^ 3) ≠ 0 := (pow_pos hSqrtPos 3).ne'
    have hmul := congrArg (fun x => (Real.sqrt A) ^ 3 * x) hScale
    rw [← mul_assoc ((Real.sqrt A) ^ 3) (((Real.sqrt A) ^ 3)⁻¹), mul_inv_cancel₀ hpow_ne, one_mul] at hmul
    exact hmul.symm
  rw [hInvScale]
  unfold excessCrossCovFourier integral3D
  have hAexp : (Real.sqrt A) ^ 3 * A ^ (-(2 : ℝ)) = A ^ (-((1 : ℝ) / 2)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (A ^ ((1 : ℝ) / 2)) 3, ← Real.rpow_mul hA.le,
      ← Real.rpow_add hA]
    congr 1; norm_num
  calc (2 * Real.pi) ^ (-(3 : ℝ)) *
        ((Real.sqrt A) ^ 3 * (A ^ (-(2 : ℝ)) *
          ∫ p : Vec3, (fourierTransform3D φ p * starRingEnd ℂ (fourierTransform3D ψ p)).re *
            transientExcessSpectrum D ν p g (A * t) (A * s)))
      = ((Real.sqrt A) ^ 3 * A ^ (-(2 : ℝ))) *
        ((2 * Real.pi) ^ (-(3 : ℝ)) *
          ∫ p : Vec3, (fourierTransform3D φ p * starRingEnd ℂ (fourierTransform3D ψ p)).re *
            transientExcessSpectrum D ν p g (A * t) (A * s)) := by ring
    _ = _ := by rw [hAexp]

/-- Squared `L²` norm of the error of the excess part,
`(excessReL2 φ A t + (∫ φ) • F_t, excessImL2 φ A t)`, as an integral over `k`. -/
lemma excess_err_norm_sq_eq
    {D ν : ℝ} {g : Vec3} (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0)
    (φ : Vec3 → ℝ) (hφ : Integrable φ volume) (A : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ‖excessReL2 D ν g hD hν hg φ hφ A t +
        (∫ x : Vec3, φ x) • bulkFeatureL2 D ν g hD hν hg t‖ ^ 2 +
    ‖excessImL2 D ν g hD hν hg φ hφ A t‖ ^ 2 =
      (2 * Real.pi) ^ (-(3 : ℝ)) *
        ∫ k : Vec3,
          ‖fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • k) - ((∫ x : Vec3, φ x : ℝ) : ℂ)‖ ^ 2 *
          transientExcessSpectrum D ν k g t t := by
  set m : ℝ := ∫ x : Vec3, φ x
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  unfold excessReL2 excessImL2 bulkFeatureL2
  simp only [dite_eq_left ht]
  rw [L2.inner_def, L2.inner_def]
  have hAe1 : (fun p : Vec3 × ℝ =>
      inner ℝ (((excessReFn_memLp hD hν hg φ hφ A ht).toLp (excessReFn D ν g φ A t) +
          m • (bulkFeatureFn_memLp hD hν hg ht).toLp (bulkFeatureFn D ν g t)) p)
        (((excessReFn_memLp hD hν hg φ hφ A ht).toLp (excessReFn D ν g φ A t) +
          m • (bulkFeatureFn_memLp hD hν hg ht).toLp (bulkFeatureFn D ν g t)) p)) =ᵐ[volume.prod volume]
      fun p => (m - (fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).re) ^ 2 *
        (bulkFeatureFn D ν g t p) ^ 2 := by
    have hAdd := Lp.coeFn_add ((excessReFn_memLp hD hν hg φ hφ A ht).toLp (excessReFn D ν g φ A t))
      (m • (bulkFeatureFn_memLp hD hν hg ht).toLp (bulkFeatureFn D ν g t))
    have hSmul := Lp.coeFn_smul m ((bulkFeatureFn_memLp hD hν hg ht).toLp (bulkFeatureFn D ν g t))
    filter_upwards [hAdd, hSmul, (excessReFn_memLp hD hν hg φ hφ A ht).coeFn_toLp,
      (bulkFeatureFn_memLp hD hν hg ht).coeFn_toLp] with p h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, h4, RCLike.inner_apply, conj_trivial]
    dsimp [excessReFn]; ring
  have hAe2 : (fun p : Vec3 × ℝ =>
      inner ℝ ((excessImFn_memLp hD hν hg φ hφ A ht).toLp (excessImFn D ν g φ A t) p)
        ((excessImFn_memLp hD hν hg φ hφ A ht).toLp (excessImFn D ν g φ A t) p)) =ᵐ[volume.prod volume]
      fun p => ((fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).im) ^ 2 *
        (bulkFeatureFn D ν g t p) ^ 2 := by
    filter_upwards [(excessImFn_memLp hD hν hg φ hφ A ht).coeFn_toLp] with p h1
    rw [h1, RCLike.inner_apply, conj_trivial]; dsimp [excessImFn]; ring
  rw [integral_congr_ae hAe1, integral_congr_ae hAe2]
  have hBase : Integrable (fun p : Vec3 × ℝ => (bulkFeatureFn D ν g t p) ^ 2) (volume.prod volume) := by
    simpa [sq] using (bulkFeatureFn_mul_integral hD hν hg ht ht).1
  have hm_le : |m| ≤ ∫ x : Vec3, |φ x| := abs_integral_le_integral_abs
  have hInt1 : Integrable (fun p : Vec3 × ℝ =>
      (m - (fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).re) ^ 2 *
        (bulkFeatureFn D ν g t p) ^ 2) (volume.prod volume) := by
    have hCont : Continuous (fun p : Vec3 × ℝ =>
        (m - (fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).re) ^ 2) :=
      (continuous_const.sub (Complex.continuous_re.comp
        ((fourierTransform3D_continuous_fs φ hφ).comp (continuous_smul_vec3_fst _)))).pow 2
    refine (hBase.const_mul ((2 * ∫ x : Vec3, |φ x|) ^ 2)).mono'
      (hCont.aestronglyMeasurable.mul ((bulkFeatureFn_aestronglyMeasurable D ν g t).pow 2))
      (ae_of_all _ fun p => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    have hre := (Complex.abs_re_le_norm _).trans (fourierTransform3D_bound_fs φ (A ^ (-((1 : ℝ) / 2)) • p.1))
    have hdiff : |m - (fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).re| ≤ 2 * ∫ x : Vec3, |φ x| := by
      calc |m - (fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).re|
          ≤ |m| + |(fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).re| := abs_sub _ _
        _ ≤ 2 * ∫ x : Vec3, |φ x| := by linarith
    have hsq : (m - (fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).re) ^ 2 ≤ (2 * ∫ x : Vec3, |φ x|) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  have hInt2 : Integrable (fun p : Vec3 × ℝ =>
      ((fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).im) ^ 2 *
        (bulkFeatureFn D ν g t p) ^ 2) (volume.prod volume) := by
    have hCont : Continuous (fun p : Vec3 × ℝ =>
        ((fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).im) ^ 2) :=
      (Complex.continuous_im.comp ((fourierTransform3D_continuous_fs φ hφ).comp
        (continuous_smul_vec3_fst _))).pow 2
    refine (hBase.const_mul ((∫ x : Vec3, |φ x|) ^ 2)).mono'
      (hCont.aestronglyMeasurable.mul ((bulkFeatureFn_aestronglyMeasurable D ν g t).pow 2))
      (ae_of_all _ fun p => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    have him := (Complex.abs_im_le_norm _).trans (fourierTransform3D_bound_fs φ (A ^ (-((1 : ℝ) / 2)) • p.1))
    have hsq : ((fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).im) ^ 2 ≤ (∫ x : Vec3, |φ x|) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) him 2
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  rw [← integral_add hInt1 hInt2]
  rw [MeasureTheory.integral_prod
    (f := fun p : Vec3 × ℝ =>
      (m - (fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).re) ^ 2 * (bulkFeatureFn D ν g t p) ^ 2 +
      ((fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).im) ^ 2 * (bulkFeatureFn D ν g t p) ^ 2)
    (hInt1.add hInt2)]
  have hAE_ne : ∀ᵐ k : Vec3 ∂volume, k ≠ 0 := by rw [ae_iff]; simp
  have hPow2 : ((2 * Real.pi) ^ (-((3 : ℝ) / 2))) ^ 2 = (2 * Real.pi) ^ (-(3 : ℝ)) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; congr 1; norm_num
  have hOuter : (fun k : Vec3 => ∫ τ : ℝ,
      (m - (fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • k)).re) ^ 2 *
        (bulkFeatureFn D ν g t (k, τ)) ^ 2 +
      ((fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • k)).im) ^ 2 *
        (bulkFeatureFn D ν g t (k, τ)) ^ 2) =ᵐ[volume]
      fun k => (2 * Real.pi) ^ (-(3 : ℝ)) *
        (‖fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • k) - (m : ℂ)‖ ^ 2 *
         transientExcessSpectrum D ν k g t t) := by
    filter_upwards [hAE_ne] with k hk
    have hOU := causalOUKernel_inner_eq_transient hD hν (normSq3_pos_of_ne_zero_fs hk) ht ht
    have hns : (norm3 (transverseProj k g)) ^ 2 = normSq3 (transverseProj k g) :=
      Real.sq_sqrt (normSq3_nonneg_fs _)
    have hNormEq : (m - (fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • k)).re) ^ 2 +
        ((fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • k)).im) ^ 2 =
        ‖fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • k) - (m : ℂ)‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
      ring
    have hSlice : (fun τ : ℝ =>
        (m - (fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • k)).re) ^ 2 *
          (bulkFeatureFn D ν g t (k, τ)) ^ 2 +
        ((fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • k)).im) ^ 2 *
          (bulkFeatureFn D ν g t (k, τ)) ^ 2) =
        fun τ => ((2 * Real.pi) ^ (-(3 : ℝ)) *
          ‖fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • k) - (m : ℂ)‖ ^ 2 *
          normSq3 (transverseProj k g)) *
          (causalOUKernel D ν (normSq3 k) τ t * causalOUKernel D ν (normSq3 k) τ t) := by
      funext τ
      dsimp only [bulkFeatureFn]
      simp only [ite_eq_right hk]
      calc (m - (fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • k)).re) ^ 2 *
              ((2 * Real.pi) ^ (-((3 : ℝ) / 2)) * norm3 (transverseProj k g) *
                causalOUKernel D ν (normSq3 k) τ t) ^ 2 +
            ((fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • k)).im) ^ 2 *
              ((2 * Real.pi) ^ (-((3 : ℝ) / 2)) * norm3 (transverseProj k g) *
                causalOUKernel D ν (normSq3 k) τ t) ^ 2
          = ((m - (fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • k)).re) ^ 2 +
              ((fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • k)).im) ^ 2) *
            ((2 * Real.pi) ^ (-((3 : ℝ) / 2))) ^ 2 * (norm3 (transverseProj k g)) ^ 2 *
            (causalOUKernel D ν (normSq3 k) τ t * causalOUKernel D ν (normSq3 k) τ t) := by ring
        _ = _ := by rw [hNormEq, hPow2, hns]; ring
    rw [hSlice, integral_const_mul, hOU.2]
    unfold transientExcessSpectrum; ring
  rw [integral_congr_ae hOuter, integral_const_mul]

/-- The error of the excess part tends to zero in `L²` as `A → ∞`, for every fixed `t ≥ 0` (dominated convergence). -/
lemma excess_err_norm_sq_tendsto_zero
    {D ν : ℝ} {g : Vec3} (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0)
    (φ : Vec3 → ℝ) (hφ : Integrable φ volume) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun A : ℝ =>
      ‖excessReL2 D ν g hD hν hg φ hφ A t +
          (∫ x : Vec3, φ x) • bulkFeatureL2 D ν g hD hν hg t‖ ^ 2 +
      ‖excessImL2 D ν g hD hν hg φ hφ A t‖ ^ 2) atTop (𝓝 0) := by
  simp_rw [excess_err_norm_sq_eq hD hν hg φ hφ _ ht]
  have hSpecInt : Integrable (fun k : Vec3 => transientExcessSpectrum D ν k g t t) volume :=
    ((bulk_two_time_parabolic_covariance_scaling_proof D ν g hD hν hg).1 t t ht ht).1
  have hSpecNN : ∀ k : Vec3, 0 ≤ transientExcessSpectrum D ν k g t t := fun k => by
    unfold transientExcessSpectrum transientExcessKernel
    exact mul_nonneg (normSq3_nonneg_fs _) (setIntegral_nonneg measurableSet_Icc fun _ _ =>
      setIntegral_nonneg measurableSet_Icc fun _ _ => (Real.exp_pos _).le)
  have hLim : Tendsto (fun A : ℝ =>
      ∫ k : Vec3,
        ‖fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • k) - ((∫ x : Vec3, φ x : ℝ) : ℂ)‖ ^ 2 *
        transientExcessSpectrum D ν k g t t) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ : Vec3, (0 : ℝ) by simp]
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun k : Vec3 => (2 * ∫ x : Vec3, |φ x|) ^ 2 * transientExcessSpectrum D ν k g t t)
      ?_ ?_ (hSpecInt.const_mul _) ?_
    · exact Eventually.of_forall fun A =>
        (((fourierTransform3D_continuous_fs φ hφ).comp (continuous_smul_vec3 _)).sub
          continuous_const).norm.pow 2 |>.aestronglyMeasurable.mul hSpecInt.aestronglyMeasurable
    · exact Eventually.of_forall fun A => ae_of_all _ fun k => by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hSpecNN k))]
        have h1 : ‖fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • k) - ((∫ x : Vec3, φ x : ℝ) : ℂ)‖ ≤
            2 * ∫ x : Vec3, |φ x| := by
          calc ‖fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • k) - ((∫ x : Vec3, φ x : ℝ) : ℂ)‖
              ≤ ‖fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • k)‖ + ‖((∫ x : Vec3, φ x : ℝ) : ℂ)‖ :=
                norm_sub_le _ _
            _ ≤ (∫ x : Vec3, |φ x|) + |∫ x : Vec3, φ x| := by
                rw [Complex.norm_real, Real.norm_eq_abs]
                linarith [fourierTransform3D_bound_fs φ (A ^ (-((1 : ℝ) / 2)) • k)]
            _ ≤ 2 * ∫ x : Vec3, |φ x| := by linarith [abs_integral_le_integral_abs (f := φ) (μ := volume)]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h1 2) (hSpecNN k)
    · refine ae_of_all _ fun k => ?_
      have hA0 : Tendsto (fun A : ℝ => A ^ (-((1 : ℝ) / 2))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by norm_num)
      have hk0 : Tendsto (fun A : ℝ => A ^ (-((1 : ℝ) / 2)) • k) atTop (𝓝 (0 : Vec3)) := by
        simpa [zero_smul] using hA0.smul_const k
      have hFT := ((fourierTransform3D_continuous_fs φ hφ).tendsto 0).comp hk0
      rw [fourierTransform3D_zero_fs φ] at hFT
      have hSub : Tendsto (fun A : ℝ =>
          ‖fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • k) - ((∫ x : Vec3, φ x : ℝ) : ℂ)‖ ^ 2)
          atTop (𝓝 0) := by
        have h := ((hFT.sub (tendsto_const_nhds (x := ((∫ x : Vec3, φ x : ℝ) : ℂ)))).norm).pow 2
        simpa [sub_self, norm_zero] using h
      simpa [zero_mul] using hSub.mul_const (transientExcessSpectrum D ν k g t t)
  simpa [mul_zero] using hLim.const_mul ((2 * Real.pi) ^ (-(3 : ℝ)))

/-- Bounds of order `√|t - s|` for the squared increments of the excess feature `(excessReL2, excessImL2)` and of the error
`(excessReL2 + (∫ φ) • F, excessImL2)`. The constant does not depend on `A`. -/
lemma excess_and_err_inc_bound
    {D ν : ℝ} {g : Vec3} (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0)
    (φ : Vec3 → ℝ) (hφ : Integrable φ volume) :
    ∃ C_ex : ℝ, 0 < C_ex ∧ ∀ (A t s : ℝ), 0 ≤ t → 0 ≤ s →
      (‖excessReL2 D ν g hD hν hg φ hφ A t - excessReL2 D ν g hD hν hg φ hφ A s‖ ^ 2 +
       ‖excessImL2 D ν g hD hν hg φ hφ A t - excessImL2 D ν g hD hν hg φ hφ A s‖ ^ 2 ≤
         C_ex * Real.sqrt |t - s|) ∧
      (‖(excessReL2 D ν g hD hν hg φ hφ A t + (∫ x : Vec3, φ x) • bulkFeatureL2 D ν g hD hν hg t) -
        (excessReL2 D ν g hD hν hg φ hφ A s + (∫ x : Vec3, φ x) • bulkFeatureL2 D ν g hD hν hg s)‖ ^ 2 +
       ‖excessImL2 D ν g hD hν hg φ hφ A t - excessImL2 D ν g hD hν hg φ hφ A s‖ ^ 2 ≤
         4 * C_ex * Real.sqrt |t - s|) := by
  obtain ⟨C0, hC0, hInc0⟩ := bulkFeatureL2_increment_bound hD hν hg
  set M1 : ℝ := ∫ x : Vec3, |φ x|
  have hM1_nn : 0 ≤ M1 := integral_nonneg fun _ => abs_nonneg _
  set C_ex : ℝ := (M1 ^ 2 + 1) * C0
  have hCex_pos : 0 < C_ex := by positivity
  refine ⟨C_ex, hCex_pos, fun A t s ht hs => ?_⟩
  -- Express ‖F_t - F_s‖² as integral of (bulkFeatureFn t - bulkFeatureFn s)²
  have hF_norm : ‖bulkFeatureL2 D ν g hD hν hg t - bulkFeatureL2 D ν g hD hν hg s‖ ^ 2 =
      ∫ p : Vec3 × ℝ, (bulkFeatureFn D ν g t p - bulkFeatureFn D ν g s p) ^ 2 ∂(volume.prod volume) := by
    rw [← real_inner_self_eq_norm_sq]
    unfold bulkFeatureL2
    rw [dite_eq_left ht, dite_eq_left hs, L2.inner_def]
    refine integral_congr_ae ?_
    have hSub := Lp.coeFn_sub ((bulkFeatureFn_memLp hD hν hg ht).toLp (bulkFeatureFn D ν g t))
      ((bulkFeatureFn_memLp hD hν hg hs).toLp (bulkFeatureFn D ν g s))
    filter_upwards [hSub, (bulkFeatureFn_memLp hD hν hg ht).coeFn_toLp,
      (bulkFeatureFn_memLp hD hν hg hs).coeFn_toLp] with p h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3, RCLike.inner_apply, conj_trivial, sq]
  have hDiffInt : Integrable
      (fun p : Vec3 × ℝ => (bulkFeatureFn D ν g t p - bulkFeatureFn D ν g s p) ^ 2)
      (volume.prod volume) := by
    have htt := (bulkFeatureFn_mul_integral hD hν hg ht ht).1
    have hts := (bulkFeatureFn_mul_integral hD hν hg ht hs).1
    have hst := (bulkFeatureFn_mul_integral hD hν hg hs ht).1
    have hss := (bulkFeatureFn_mul_integral hD hν hg hs hs).1
    have hEq : (fun p : Vec3 × ℝ => (bulkFeatureFn D ν g t p - bulkFeatureFn D ν g s p) ^ 2) =
        fun p => bulkFeatureFn D ν g t p * bulkFeatureFn D ν g t p -
          bulkFeatureFn D ν g t p * bulkFeatureFn D ν g s p -
          (bulkFeatureFn D ν g s p * bulkFeatureFn D ν g t p -
           bulkFeatureFn D ν g s p * bulkFeatureFn D ν g s p) := by funext p; ring
    rw [hEq]; exact (htt.sub hts).sub (hst.sub hss)
  have hF_le : (∫ p : Vec3 × ℝ, (bulkFeatureFn D ν g t p - bulkFeatureFn D ν g s p) ^ 2
      ∂(volume.prod volume)) ≤ C0 * Real.sqrt |t - s| := by
    rw [← hF_norm]; exact hInc0 t s ht hs
  have hIm_eq : ‖excessImL2 D ν g hD hν hg φ hφ A t - excessImL2 D ν g hD hν hg φ hφ A s‖ ^ 2 =
      ∫ p : Vec3 × ℝ, ((fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).im) ^ 2 *
        (bulkFeatureFn D ν g t p - bulkFeatureFn D ν g s p) ^ 2 ∂(volume.prod volume) := by
    rw [← real_inner_self_eq_norm_sq]
    unfold excessImL2
    rw [dite_eq_left ht, dite_eq_left hs, L2.inner_def]
    refine integral_congr_ae ?_
    have hSub := Lp.coeFn_sub ((excessImFn_memLp hD hν hg φ hφ A ht).toLp (excessImFn D ν g φ A t))
      ((excessImFn_memLp hD hν hg φ hφ A hs).toLp (excessImFn D ν g φ A s))
    filter_upwards [hSub, (excessImFn_memLp hD hν hg φ hφ A ht).coeFn_toLp,
      (excessImFn_memLp hD hν hg φ hφ A hs).coeFn_toLp] with p h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3, RCLike.inner_apply, conj_trivial]; dsimp [excessImFn]; ring
  have hIm_int : Integrable (fun p : Vec3 × ℝ =>
      ((fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).im) ^ 2 *
        (bulkFeatureFn D ν g t p - bulkFeatureFn D ν g s p) ^ 2) (volume.prod volume) := by
    have hCont : Continuous (fun p : Vec3 × ℝ =>
        ((fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).im) ^ 2) :=
      (Complex.continuous_im.comp ((fourierTransform3D_continuous_fs φ hφ).comp
        (continuous_smul_vec3_fst _))).pow 2
    refine (hDiffInt.const_mul (M1 ^ 2)).mono'
      (hCont.aestronglyMeasurable.mul
        (((bulkFeatureFn_aestronglyMeasurable D ν g t).sub (bulkFeatureFn_aestronglyMeasurable D ν g s)).pow 2))
      (ae_of_all _ fun p => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    have h1 := (Complex.abs_im_le_norm _).trans (fourierTransform3D_bound_fs φ (A ^ (-((1 : ℝ) / 2)) • p.1))
    have h2 : ((fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).im) ^ 2 ≤ M1 ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  constructor
  · have hRe_eq : ‖excessReL2 D ν g hD hν hg φ hφ A t - excessReL2 D ν g hD hν hg φ hφ A s‖ ^ 2 =
        ∫ p : Vec3 × ℝ, ((fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).re) ^ 2 *
          (bulkFeatureFn D ν g t p - bulkFeatureFn D ν g s p) ^ 2 ∂(volume.prod volume) := by
      rw [← real_inner_self_eq_norm_sq]
      unfold excessReL2
      rw [dite_eq_left ht, dite_eq_left hs, L2.inner_def]
      refine integral_congr_ae ?_
      have hSub := Lp.coeFn_sub ((excessReFn_memLp hD hν hg φ hφ A ht).toLp (excessReFn D ν g φ A t))
        ((excessReFn_memLp hD hν hg φ hφ A hs).toLp (excessReFn D ν g φ A s))
      filter_upwards [hSub, (excessReFn_memLp hD hν hg φ hφ A ht).coeFn_toLp,
        (excessReFn_memLp hD hν hg φ hφ A hs).coeFn_toLp] with p h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3, RCLike.inner_apply, conj_trivial]; dsimp [excessReFn]; ring
    have hRe_int : Integrable (fun p : Vec3 × ℝ =>
        ((fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).re) ^ 2 *
          (bulkFeatureFn D ν g t p - bulkFeatureFn D ν g s p) ^ 2) (volume.prod volume) := by
      have hCont : Continuous (fun p : Vec3 × ℝ =>
          ((fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).re) ^ 2) :=
        (Complex.continuous_re.comp ((fourierTransform3D_continuous_fs φ hφ).comp
          (continuous_smul_vec3_fst _))).pow 2
      refine (hDiffInt.const_mul (M1 ^ 2)).mono'
        (hCont.aestronglyMeasurable.mul
          (((bulkFeatureFn_aestronglyMeasurable D ν g t).sub (bulkFeatureFn_aestronglyMeasurable D ν g s)).pow 2))
        (ae_of_all _ fun p => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      have h1 := (Complex.abs_re_le_norm _).trans (fourierTransform3D_bound_fs φ (A ^ (-((1 : ℝ) / 2)) • p.1))
      have h2 : ((fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).re) ^ 2 ≤ M1 ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    rw [hRe_eq, hIm_eq, ← integral_add hRe_int hIm_int]
    have hMono := integral_mono (hRe_int.add hIm_int) (hDiffInt.const_mul (M1 ^ 2)) fun p => by
      have hnorm : ((fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).re) ^ 2 +
          ((fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).im) ^ 2 =
          ‖fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have hbd : ‖fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)‖ ^ 2 ≤ M1 ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (fourierTransform3D_bound_fs φ _) 2
      calc ((fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).re) ^ 2 *
              (bulkFeatureFn D ν g t p - bulkFeatureFn D ν g s p) ^ 2 +
            ((fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).im) ^ 2 *
              (bulkFeatureFn D ν g t p - bulkFeatureFn D ν g s p) ^ 2
          = ‖fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)‖ ^ 2 *
              (bulkFeatureFn D ν g t p - bulkFeatureFn D ν g s p) ^ 2 := by rw [← add_mul, hnorm]
        _ ≤ M1 ^ 2 * (bulkFeatureFn D ν g t p - bulkFeatureFn D ν g s p) ^ 2 :=
            mul_le_mul_of_nonneg_right hbd (sq_nonneg _)
    rw [integral_const_mul] at hMono
    have h1 := hMono.trans (mul_le_mul_of_nonneg_left hF_le (sq_nonneg M1))
    dsimp only [Pi.add_apply] at h1
    nlinarith [mul_nonneg hC0.le (Real.sqrt_nonneg |t - s|)]
  · set m : ℝ := ∫ x : Vec3, φ x
    have hRe_eq : ‖(excessReL2 D ν g hD hν hg φ hφ A t + m • bulkFeatureL2 D ν g hD hν hg t) -
        (excessReL2 D ν g hD hν hg φ hφ A s + m • bulkFeatureL2 D ν g hD hν hg s)‖ ^ 2 =
        ∫ p : Vec3 × ℝ, (m - (fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).re) ^ 2 *
          (bulkFeatureFn D ν g t p - bulkFeatureFn D ν g s p) ^ 2 ∂(volume.prod volume) := by
      rw [← real_inner_self_eq_norm_sq]
      unfold excessReL2 bulkFeatureL2
      simp only [dite_eq_left ht, dite_eq_left hs]
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      have hSub := Lp.coeFn_sub
        ((excessReFn_memLp hD hν hg φ hφ A ht).toLp (excessReFn D ν g φ A t) +
          m • (bulkFeatureFn_memLp hD hν hg ht).toLp (bulkFeatureFn D ν g t))
        ((excessReFn_memLp hD hν hg φ hφ A hs).toLp (excessReFn D ν g φ A s) +
          m • (bulkFeatureFn_memLp hD hν hg hs).toLp (bulkFeatureFn D ν g s))
      have hAdd1 := Lp.coeFn_add ((excessReFn_memLp hD hν hg φ hφ A ht).toLp (excessReFn D ν g φ A t))
        (m • (bulkFeatureFn_memLp hD hν hg ht).toLp (bulkFeatureFn D ν g t))
      have hAdd2 := Lp.coeFn_add ((excessReFn_memLp hD hν hg φ hφ A hs).toLp (excessReFn D ν g φ A s))
        (m • (bulkFeatureFn_memLp hD hν hg hs).toLp (bulkFeatureFn D ν g s))
      have hSmul1 := Lp.coeFn_smul m ((bulkFeatureFn_memLp hD hν hg ht).toLp (bulkFeatureFn D ν g t))
      have hSmul2 := Lp.coeFn_smul m ((bulkFeatureFn_memLp hD hν hg hs).toLp (bulkFeatureFn D ν g s))
      filter_upwards [hSub, hAdd1, hAdd2, hSmul1, hSmul2,
        (excessReFn_memLp hD hν hg φ hφ A ht).coeFn_toLp,
        (excessReFn_memLp hD hν hg φ hφ A hs).coeFn_toLp,
        (bulkFeatureFn_memLp hD hν hg ht).coeFn_toLp,
        (bulkFeatureFn_memLp hD hν hg hs).coeFn_toLp] with p h1 h2 h3 h4 h5 h6 h7 h8 h9
      rw [h1, Pi.sub_apply, h2, h3, Pi.add_apply, Pi.add_apply, h4, h5, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul, h6, h7, h8, h9, RCLike.inner_apply, conj_trivial]
      dsimp [excessReFn]; ring
    have hRe_int : Integrable (fun p : Vec3 × ℝ =>
        (m - (fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).re) ^ 2 *
          (bulkFeatureFn D ν g t p - bulkFeatureFn D ν g s p) ^ 2) (volume.prod volume) := by
      have hCont : Continuous (fun p : Vec3 × ℝ =>
          (m - (fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).re) ^ 2) :=
        (continuous_const.sub (Complex.continuous_re.comp
          ((fourierTransform3D_continuous_fs φ hφ).comp (continuous_smul_vec3_fst _)))).pow 2
      refine (hDiffInt.const_mul ((2 * M1) ^ 2)).mono'
        (hCont.aestronglyMeasurable.mul
          (((bulkFeatureFn_aestronglyMeasurable D ν g t).sub (bulkFeatureFn_aestronglyMeasurable D ν g s)).pow 2))
        (ae_of_all _ fun p => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      have h1 := (Complex.abs_re_le_norm _).trans (fourierTransform3D_bound_fs φ (A ^ (-((1 : ℝ) / 2)) • p.1))
      have hm_le : |m| ≤ M1 := abs_integral_le_integral_abs
      have hdiff : |m - (fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).re| ≤ 2 * M1 :=
        (abs_sub _ _).trans (by linarith)
      have h2 : (m - (fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).re) ^ 2 ≤ (2 * M1) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
      exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    rw [hRe_eq, hIm_eq, ← integral_add hRe_int hIm_int]
    have hMono := integral_mono (hRe_int.add hIm_int) (hDiffInt.const_mul (4 * M1 ^ 2)) fun p => by
      have hNormEq : (m - (fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).re) ^ 2 +
          ((fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).im) ^ 2 =
          ‖fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1) - (m : ℂ)‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
        ring
      have hm_le : |m| ≤ M1 := abs_integral_le_integral_abs
      have hbd1 : ‖fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1) - (m : ℂ)‖ ≤ 2 * M1 := by
        calc ‖fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1) - (m : ℂ)‖
            ≤ ‖fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)‖ + ‖(m : ℂ)‖ := norm_sub_le _ _
          _ ≤ M1 + |m| := by
              rw [Complex.norm_real, Real.norm_eq_abs]
              linarith [fourierTransform3D_bound_fs φ (A ^ (-((1 : ℝ) / 2)) • p.1)]
          _ ≤ 2 * M1 := by linarith
      have hbd : ‖fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1) - (m : ℂ)‖ ^ 2 ≤ 4 * M1 ^ 2 := by
        have h := pow_le_pow_left₀ (norm_nonneg _) hbd1 2
        linarith [show (2 * M1) ^ 2 = 4 * M1 ^ 2 by ring]
      calc (m - (fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).re) ^ 2 *
              (bulkFeatureFn D ν g t p - bulkFeatureFn D ν g s p) ^ 2 +
            ((fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).im) ^ 2 *
              (bulkFeatureFn D ν g t p - bulkFeatureFn D ν g s p) ^ 2
          = ‖fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1) - (m : ℂ)‖ ^ 2 *
              (bulkFeatureFn D ν g t p - bulkFeatureFn D ν g s p) ^ 2 := by rw [← add_mul, hNormEq]
        _ ≤ 4 * M1 ^ 2 * (bulkFeatureFn D ν g t p - bulkFeatureFn D ν g s p) ^ 2 :=
            mul_le_mul_of_nonneg_right hbd (sq_nonneg _)
    rw [integral_const_mul] at hMono
    have h1 := hMono.trans (mul_le_mul_of_nonneg_left hF_le (by positivity))
    dsimp only [Pi.add_apply] at h1
    nlinarith [mul_nonneg hC0.le (Real.sqrt_nonneg |t - s|)]

/-! ### Equilibrium features from causal Ornstein-Uhlenbeck kernels (real and imaginary part) -/

/-- Causal Ornstein-Uhlenbeck kernel `V_a(u, τ) = √(2a) exp(-a (u - τ)) 1_{τ ≤ u}` for `a > 0`. As a function of `τ` it has norm
one, and `∫_ℝ V_a(u, τ) V_a(v, τ) dτ = exp(-a |u - v|)`. For `a ≤ 0` it is set to zero. -/
noncomputable def eqOUKernel (a u τ : ℝ) : ℝ :=
  if 0 < a ∧ τ ≤ u then Real.sqrt (2 * a) * Real.exp (-(a * (u - τ))) else 0

lemma eqOUKernel_nonneg (a u τ : ℝ) : 0 ≤ eqOUKernel a u τ := by
  unfold eqOUKernel; split_ifs
  · positivity
  · exact le_rfl

lemma eqOUKernel_inner_eq {a : ℝ} (ha : 0 < a) (u v : ℝ) :
    Integrable (fun τ : ℝ => eqOUKernel a u τ * eqOUKernel a v τ) volume ∧
    (∫ τ : ℝ, eqOUKernel a u τ * eqOUKernel a v τ) = Real.exp (-(a * |u - v|)) := by
  have hBase := integral_Iic_exp_two_rate ha (u := u) (v := v)
  have hEq : (fun τ : ℝ => eqOUKernel a u τ * eqOUKernel a v τ) =
      (Set.Iic (min u v)).indicator (fun τ => (2 * a) * Real.exp (-(a * (u + v - 2 * τ)))) := by
    funext τ
    unfold eqOUKernel
    by_cases hτ : τ ≤ min u v
    · have hu : τ ≤ u := hτ.trans (min_le_left u v)
      have hv : τ ≤ v := hτ.trans (min_le_right u v)
      rw [Set.indicator_of_mem (Set.mem_Iic.mpr hτ), ite_eq_left ⟨ha, hu⟩, ite_eq_left ⟨ha, hv⟩]
      have hsq : Real.sqrt (2 * a) * Real.sqrt (2 * a) = 2 * a :=
        Real.mul_self_sqrt (by positivity)
      calc Real.sqrt (2 * a) * Real.exp (-(a * (u - τ))) *
            (Real.sqrt (2 * a) * Real.exp (-(a * (v - τ))))
          = (Real.sqrt (2 * a) * Real.sqrt (2 * a)) *
            (Real.exp (-(a * (u - τ))) * Real.exp (-(a * (v - τ)))) := by ring
        _ = (2 * a) * Real.exp (-(a * (u + v - 2 * τ))) := by
            rw [hsq, ← Real.exp_add]; congr 2; ring
    · rw [Set.indicator_of_notMem (mt Set.mem_Iic.mp hτ)]
      have hnot : ¬ (τ ≤ u ∧ τ ≤ v) := fun h => hτ (le_min h.1 h.2)
      by_cases hu : τ ≤ u
      · have hv : ¬ τ ≤ v := fun hv => hnot ⟨hu, hv⟩
        rw [ite_eq_left ⟨ha, hu⟩, ite_eq_right (fun h => hv h.2), mul_zero]
      · rw [ite_eq_right (fun h => hu h.2), zero_mul]
  rw [hEq]
  refine ⟨(integrable_indicator_iff measurableSet_Iic).mpr hBase.1, ?_⟩
  rw [integral_indicator measurableSet_Iic, hBase.2]

noncomputable def eqScale (A : ℝ) : ℝ :=
  A ^ (-((1 : ℝ) / 4)) * (2 * Real.pi) ^ (-((3 : ℝ) / 2)) * (Real.sqrt thermalHeatCapacity)⁻¹

private lemma eqScale_sq {A : ℝ} (hA : 0 < A) :
    (eqScale A) ^ 2 =
      A ^ (-((1 : ℝ) / 2)) * (1 / thermalHeatCapacity) * (2 * Real.pi) ^ (-(3 : ℝ)) := by
  unfold eqScale
  have hc_pos : 0 < thermalHeatCapacity := by unfold thermalHeatCapacity; norm_num
  have h1 : (A ^ (-((1 : ℝ) / 4))) ^ 2 = A ^ (-((1 : ℝ) / 2)) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hA.le]; congr 1; norm_num
  have h2 : ((2 * Real.pi) ^ (-((3 : ℝ) / 2))) ^ 2 = (2 * Real.pi) ^ (-(3 : ℝ)) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; congr 1; norm_num
  have h3 : ((Real.sqrt thermalHeatCapacity)⁻¹) ^ 2 = 1 / thermalHeatCapacity := by
    rw [inv_pow, Real.sq_sqrt hc_pos.le, one_div]
  rw [mul_pow, mul_pow, h1, h2, h3]; ring

/-- Real part of the equilibrium feature: `A^{-1/4} (2π)^{-3/2} c^{-1/2} Re(φ̂(k)) V_{D|k|²}(A t, τ)`. -/
noncomputable def eqReFn (D : ℝ) (φ : Vec3 → ℝ) (A t : ℝ) (p : Vec3 × ℝ) : ℝ :=
  if p.1 = 0 then 0
  else eqScale A * (fourierTransform3D φ p.1).re * eqOUKernel (D * normSq3 p.1) (A * t) p.2

/-- Imaginary part of the equilibrium feature: `A^{-1/4} (2π)^{-3/2} c^{-1/2} Im(φ̂(k)) V_{D|k|²}(A t, τ)`. -/
noncomputable def eqImFn (D : ℝ) (φ : Vec3 → ℝ) (A t : ℝ) (p : Vec3 × ℝ) : ℝ :=
  if p.1 = 0 then 0
  else eqScale A * (fourierTransform3D φ p.1).im * eqOUKernel (D * normSq3 p.1) (A * t) p.2

private lemma eqOUKernel_measurable_prod (D A t : ℝ) :
    Measurable (fun p : Vec3 × ℝ => eqOUKernel (D * normSq3 p.1) (A * t) p.2) := by
  unfold eqOUKernel
  have hq : Measurable (fun p : Vec3 × ℝ => D * normSq3 p.1) :=
    measurable_const.mul (normSq3_continuous_fs.measurable.comp measurable_fst)
  have hSet : MeasurableSet {p : Vec3 × ℝ | 0 < D * normSq3 p.1 ∧ p.2 ≤ A * t} :=
    (measurableSet_lt measurable_const hq).inter (measurableSet_le measurable_snd measurable_const)
  refine Measurable.ite hSet ?_ measurable_const
  exact (Real.continuous_sqrt.measurable.comp (measurable_const.mul hq)).mul
    (Real.continuous_exp.measurable.comp ((hq.mul (measurable_const.sub measurable_snd)).neg))

private lemma eqReFn_aestronglyMeasurable (D : ℝ) (φ : Vec3 → ℝ) (hφ : Integrable φ volume) (A t : ℝ) :
    AEStronglyMeasurable (eqReFn D φ A t) (volume.prod volume) := by
  unfold eqReFn
  have hSet : MeasurableSet {p : Vec3 × ℝ | p.1 = 0} :=
    measurableSet_eq_fun measurable_fst measurable_const
  have hRe : Measurable (fun p : Vec3 × ℝ => (fourierTransform3D φ p.1).re) :=
    (Complex.continuous_re.comp ((fourierTransform3D_continuous_fs φ hφ).comp continuous_fst)).measurable
  exact (Measurable.ite hSet measurable_const
    ((measurable_const.mul hRe).mul (eqOUKernel_measurable_prod D A t))).aestronglyMeasurable

private lemma eqImFn_aestronglyMeasurable (D : ℝ) (φ : Vec3 → ℝ) (hφ : Integrable φ volume) (A t : ℝ) :
    AEStronglyMeasurable (eqImFn D φ A t) (volume.prod volume) := by
  unfold eqImFn
  have hSet : MeasurableSet {p : Vec3 × ℝ | p.1 = 0} :=
    measurableSet_eq_fun measurable_fst measurable_const
  have hIm : Measurable (fun p : Vec3 × ℝ => (fourierTransform3D φ p.1).im) :=
    (Complex.continuous_im.comp ((fourierTransform3D_continuous_fs φ hφ).comp continuous_fst)).measurable
  exact (Measurable.ite hSet measurable_const
    ((measurable_const.mul hIm).mul (eqOUKernel_measurable_prod D A t))).aestronglyMeasurable

lemma eqReFn_memLp
    {D : ℝ} (hD : 0 < D) (φ : Vec3 → ℝ) (hφ : Integrable φ volume)
    (hφ2 : Integrable (fun k : Vec3 => ‖fourierTransform3D φ k‖ ^ 2) volume)
    {A : ℝ} (_hA : 0 < A) (t : ℝ) :
    MemLp (eqReFn D φ A t) 2 (volume.prod volume) := by
  have hMeas := eqReFn_aestronglyMeasurable D φ hφ A t
  have hMeas2 : AEStronglyMeasurable (fun x : Vec3 × ℝ => (eqReFn D φ A t x) ^ 2) (volume.prod volume) :=
    hMeas.pow 2
  rw [memLp_two_iff_integrable_sq hMeas, integrable_prod_iff hMeas2]
  have hAE_ne : ∀ᵐ k : Vec3 ∂volume, k ≠ 0 := by rw [ae_iff]; simp
  refine ⟨?_, ?_⟩
  · filter_upwards [hAE_ne] with k hk
    have hOU := (eqOUKernel_inner_eq (mul_pos hD (normSq3_pos_of_ne_zero_fs hk)) (A * t) (A * t)).1
    have hEq : (fun τ : ℝ => (eqReFn D φ A t (k, τ)) ^ 2) =
        fun τ => ((eqScale A) ^ 2 * ((fourierTransform3D φ k).re) ^ 2) *
          (eqOUKernel (D * normSq3 k) (A * t) τ * eqOUKernel (D * normSq3 k) (A * t) τ) := by
      funext τ; dsimp [eqReFn]; simp only [ite_eq_right hk]; ring
    rw [hEq]; exact hOU.const_mul _
  · have hSlice : (fun k : Vec3 => ∫ τ : ℝ, ‖(eqReFn D φ A t (k, τ)) ^ 2‖) =ᵐ[volume]
        fun k => (eqScale A) ^ 2 * ((fourierTransform3D φ k).re) ^ 2 := by
      filter_upwards [hAE_ne] with k hk
      have hOU := eqOUKernel_inner_eq (mul_pos hD (normSq3_pos_of_ne_zero_fs hk)) (A * t) (A * t)
      have hEq : (fun τ : ℝ => ‖(eqReFn D φ A t (k, τ)) ^ 2‖) =
          fun τ => ((eqScale A) ^ 2 * ((fourierTransform3D φ k).re) ^ 2) *
            (eqOUKernel (D * normSq3 k) (A * t) τ * eqOUKernel (D * normSq3 k) (A * t) τ) := by
        funext τ; rw [Real.norm_of_nonneg (sq_nonneg _)]
        dsimp [eqReFn]; simp only [ite_eq_right hk]; ring
      rw [hEq, integral_const_mul, hOU.2, sub_self, abs_zero, mul_zero, neg_zero, Real.exp_zero, mul_one]
    refine Integrable.congr ?_ hSlice.symm
    refine (hφ2.const_mul ((eqScale A) ^ 2)).mono'
      ((continuous_const.mul ((Complex.continuous_re.comp (fourierTransform3D_continuous_fs φ hφ)).pow 2)).aestronglyMeasurable)
      (ae_of_all _ fun k => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    have h1 : ((fourierTransform3D φ k).re) ^ 2 ≤ ‖fourierTransform3D φ k‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
    exact mul_le_mul_of_nonneg_left h1 (sq_nonneg _)

lemma eqImFn_memLp
    {D : ℝ} (hD : 0 < D) (φ : Vec3 → ℝ) (hφ : Integrable φ volume)
    (hφ2 : Integrable (fun k : Vec3 => ‖fourierTransform3D φ k‖ ^ 2) volume)
    {A : ℝ} (_hA : 0 < A) (t : ℝ) :
    MemLp (eqImFn D φ A t) 2 (volume.prod volume) := by
  have hMeas := eqImFn_aestronglyMeasurable D φ hφ A t
  have hMeas2 : AEStronglyMeasurable (fun x : Vec3 × ℝ => (eqImFn D φ A t x) ^ 2) (volume.prod volume) :=
    hMeas.pow 2
  rw [memLp_two_iff_integrable_sq hMeas, integrable_prod_iff hMeas2]
  have hAE_ne : ∀ᵐ k : Vec3 ∂volume, k ≠ 0 := by rw [ae_iff]; simp
  refine ⟨?_, ?_⟩
  · filter_upwards [hAE_ne] with k hk
    have hOU := (eqOUKernel_inner_eq (mul_pos hD (normSq3_pos_of_ne_zero_fs hk)) (A * t) (A * t)).1
    have hEq : (fun τ : ℝ => (eqImFn D φ A t (k, τ)) ^ 2) =
        fun τ => ((eqScale A) ^ 2 * ((fourierTransform3D φ k).im) ^ 2) *
          (eqOUKernel (D * normSq3 k) (A * t) τ * eqOUKernel (D * normSq3 k) (A * t) τ) := by
      funext τ; dsimp [eqImFn]; simp only [ite_eq_right hk]; ring
    rw [hEq]; exact hOU.const_mul _
  · have hSlice : (fun k : Vec3 => ∫ τ : ℝ, ‖(eqImFn D φ A t (k, τ)) ^ 2‖) =ᵐ[volume]
        fun k => (eqScale A) ^ 2 * ((fourierTransform3D φ k).im) ^ 2 := by
      filter_upwards [hAE_ne] with k hk
      have hOU := eqOUKernel_inner_eq (mul_pos hD (normSq3_pos_of_ne_zero_fs hk)) (A * t) (A * t)
      have hEq : (fun τ : ℝ => ‖(eqImFn D φ A t (k, τ)) ^ 2‖) =
          fun τ => ((eqScale A) ^ 2 * ((fourierTransform3D φ k).im) ^ 2) *
            (eqOUKernel (D * normSq3 k) (A * t) τ * eqOUKernel (D * normSq3 k) (A * t) τ) := by
        funext τ; rw [Real.norm_of_nonneg (sq_nonneg _)]
        dsimp [eqImFn]; simp only [ite_eq_right hk]; ring
      rw [hEq, integral_const_mul, hOU.2, sub_self, abs_zero, mul_zero, neg_zero, Real.exp_zero, mul_one]
    refine Integrable.congr ?_ hSlice.symm
    refine (hφ2.const_mul ((eqScale A) ^ 2)).mono'
      ((continuous_const.mul ((Complex.continuous_im.comp (fourierTransform3D_continuous_fs φ hφ)).pow 2)).aestronglyMeasurable)
      (ae_of_all _ fun k => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    have h1 : ((fourierTransform3D φ k).im) ^ 2 ≤ ‖fourierTransform3D φ k‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2
    exact mul_le_mul_of_nonneg_left h1 (sq_nonneg _)

noncomputable def eqReL2
    (D : ℝ) (hD : 0 < D) (φ : Vec3 → ℝ) (hφ : Integrable φ volume)
    (hφ2 : Integrable (fun k : Vec3 => ‖fourierTransform3D φ k‖ ^ 2) volume)
    (A : ℝ) (hA : 0 < A) (t : ℝ) : BulkL2 :=
  (eqReFn_memLp hD φ hφ hφ2 hA t).toLp (eqReFn D φ A t)

noncomputable def eqImL2
    (D : ℝ) (hD : 0 < D) (φ : Vec3 → ℝ) (hφ : Integrable φ volume)
    (hφ2 : Integrable (fun k : Vec3 => ‖fourierTransform3D φ k‖ ^ 2) volume)
    (A : ℝ) (hA : 0 < A) (t : ℝ) : BulkL2 :=
  (eqImFn_memLp hD φ hφ hφ2 hA t).toLp (eqImFn D φ A t)

/-- Inner product of the two equilibrium slots `(eqReL2, eqImL2)` for two test functions `φ, ψ`, `A > 0` and all real `t, s`.
It equals `A^{-1/2} eqCrossCovFourier` at the times `A t`, `A s`. -/
lemma eq_inner_sum_eq
    {D : ℝ} (hD : 0 < D)
    (φ ψ : Vec3 → ℝ) (hφ : Integrable φ volume) (hψ : Integrable ψ volume)
    (hφ2 : Integrable (fun k : Vec3 => ‖fourierTransform3D φ k‖ ^ 2) volume)
    (hψ2 : Integrable (fun k : Vec3 => ‖fourierTransform3D ψ k‖ ^ 2) volume)
    {A : ℝ} (hA : 0 < A) (t s : ℝ) :
    inner ℝ (eqReL2 D hD φ hφ hφ2 A hA t) (eqReL2 D hD ψ hψ hψ2 A hA s) +
    inner ℝ (eqImL2 D hD φ hφ hφ2 A hA t) (eqImL2 D hD ψ hψ hψ2 A hA s) =
      A ^ (-((1 : ℝ) / 2)) *
        eqCrossCovFourier D
          (fun k => (fourierTransform3D φ k * starRingEnd ℂ (fourierTransform3D ψ k)).re)
          (A * t) (A * s) := by
  unfold eqReL2 eqImL2
  rw [L2.inner_def, L2.inner_def]
  have hAeRe : (fun p : Vec3 × ℝ =>
      inner ℝ ((eqReFn_memLp hD φ hφ hφ2 hA t).toLp (eqReFn D φ A t) p)
        ((eqReFn_memLp hD ψ hψ hψ2 hA s).toLp (eqReFn D ψ A s) p)) =ᵐ[volume.prod volume]
      fun p => eqReFn D φ A t p * eqReFn D ψ A s p := by
    filter_upwards [(eqReFn_memLp hD φ hφ hφ2 hA t).coeFn_toLp,
      (eqReFn_memLp hD ψ hψ hψ2 hA s).coeFn_toLp] with p h1 h2
    rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
  have hAeIm : (fun p : Vec3 × ℝ =>
      inner ℝ ((eqImFn_memLp hD φ hφ hφ2 hA t).toLp (eqImFn D φ A t) p)
        ((eqImFn_memLp hD ψ hψ hψ2 hA s).toLp (eqImFn D ψ A s) p)) =ᵐ[volume.prod volume]
      fun p => eqImFn D φ A t p * eqImFn D ψ A s p := by
    filter_upwards [(eqImFn_memLp hD φ hφ hφ2 hA t).coeFn_toLp,
      (eqImFn_memLp hD ψ hψ hψ2 hA s).coeFn_toLp] with p h1 h2
    rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [integral_congr_ae hAeRe, integral_congr_ae hAeIm]
  have hIntRe : Integrable (fun p : Vec3 × ℝ => eqReFn D φ A t p * eqReFn D ψ A s p)
      (volume.prod volume) :=
    (eqReFn_memLp hD φ hφ hφ2 hA t).integrable_mul (eqReFn_memLp hD ψ hψ hψ2 hA s)
  have hIntIm : Integrable (fun p : Vec3 × ℝ => eqImFn D φ A t p * eqImFn D ψ A s p)
      (volume.prod volume) :=
    (eqImFn_memLp hD φ hφ hφ2 hA t).integrable_mul (eqImFn_memLp hD ψ hψ hψ2 hA s)
  rw [← integral_add hIntRe hIntIm]
  rw [MeasureTheory.integral_prod
    (f := fun p : Vec3 × ℝ =>
      eqReFn D φ A t p * eqReFn D ψ A s p + eqImFn D φ A t p * eqImFn D ψ A s p)
    (hIntRe.add hIntIm)]
  have hAE_ne : ∀ᵐ k : Vec3 ∂volume, k ≠ 0 := by rw [ae_iff]; simp
  have hOuter : (fun k : Vec3 => ∫ τ : ℝ,
      eqReFn D φ A t (k, τ) * eqReFn D ψ A s (k, τ) +
      eqImFn D φ A t (k, τ) * eqImFn D ψ A s (k, τ)) =ᵐ[volume]
      fun k => (eqScale A) ^ 2 *
        ((fourierTransform3D φ k * starRingEnd ℂ (fourierTransform3D ψ k)).re *
         Real.exp (-(D * normSq3 k * |A * t - A * s|))) := by
    filter_upwards [hAE_ne] with k hk
    have hOU := eqOUKernel_inner_eq (mul_pos hD (normSq3_pos_of_ne_zero_fs hk)) (A * t) (A * s)
    have hSlice : (fun τ : ℝ =>
        eqReFn D φ A t (k, τ) * eqReFn D ψ A s (k, τ) +
        eqImFn D φ A t (k, τ) * eqImFn D ψ A s (k, τ)) =
        fun τ => ((eqScale A) ^ 2 *
          (fourierTransform3D φ k * starRingEnd ℂ (fourierTransform3D ψ k)).re) *
          (eqOUKernel (D * normSq3 k) (A * t) τ * eqOUKernel (D * normSq3 k) (A * s) τ) := by
      funext τ
      dsimp only [eqReFn, eqImFn]
      simp only [ite_eq_right hk, Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add]
      ring
    rw [hSlice, integral_const_mul, hOU.2]; ring
  rw [integral_congr_ae hOuter, integral_const_mul, eqScale_sq hA]
  unfold eqCrossCovFourier integral3D; ring

/-- `1 - e^{-x} ≤ √x` for `x ≥ 0`. This gives the bound of order `√|t - s|` for the equilibrium increments. -/
lemma one_sub_exp_neg_le_sqrt {x : ℝ} (hx : 0 ≤ x) : 1 - Real.exp (-x) ≤ Real.sqrt x := by
  rcases le_or_gt 1 x with h1 | h1
  · calc 1 - Real.exp (-x) ≤ 1 := by linarith [Real.exp_pos (-x)]
      _ = Real.sqrt 1 := by simp
      _ ≤ Real.sqrt x := Real.sqrt_le_sqrt h1
  · have hlin : 1 - Real.exp (-x) ≤ x := by linarith [Real.add_one_le_exp (-x)]
    have hsq : x ≤ Real.sqrt x := by
      have hrt : Real.sqrt x ≤ 1 := by
        rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt h1.le
      calc x = Real.sqrt x * Real.sqrt x := (Real.mul_self_sqrt hx).symm
        _ ≤ 1 * Real.sqrt x := mul_le_mul_of_nonneg_right hrt (Real.sqrt_nonneg x)
        _ = Real.sqrt x := one_mul _
    exact hlin.trans hsq

/-- Bound of order `√|t - s|` for the squared increments of the equilibrium feature `(eqReL2, eqImL2)`. It is uniform in
`A > 0`, because the factor `A^{-1/2}` cancels the factor `√A`. -/
lemma eq_inc_bound
    {D : ℝ} (hD : 0 < D) (φ : Vec3 → ℝ) (hφ : Integrable φ volume)
    (hφ2 : Integrable (fun k : Vec3 => ‖fourierTransform3D φ k‖ ^ 2) volume)
    (hφ1m : Integrable (fun k : Vec3 => Real.sqrt (normSq3 k) * ‖fourierTransform3D φ k‖ ^ 2) volume)
    {A : ℝ} (hA : 0 < A) (t s : ℝ) :
    ‖eqReL2 D hD φ hφ hφ2 A hA t - eqReL2 D hD φ hφ hφ2 A hA s‖ ^ 2 +
    ‖eqImL2 D hD φ hφ hφ2 A hA t - eqImL2 D hD φ hφ hφ2 A hA s‖ ^ 2 ≤
      (2 * (1 / thermalHeatCapacity) * (2 * Real.pi) ^ (-(3 : ℝ)) * Real.sqrt D *
        ∫ k : Vec3, Real.sqrt (normSq3 k) * ‖fourierTransform3D φ k‖ ^ 2) * Real.sqrt |t - s| := by
  have hExp : ‖eqReL2 D hD φ hφ hφ2 A hA t - eqReL2 D hD φ hφ hφ2 A hA s‖ ^ 2 +
      ‖eqImL2 D hD φ hφ hφ2 A hA t - eqImL2 D hD φ hφ hφ2 A hA s‖ ^ 2 =
      (inner ℝ (eqReL2 D hD φ hφ hφ2 A hA t) (eqReL2 D hD φ hφ hφ2 A hA t) +
       inner ℝ (eqImL2 D hD φ hφ hφ2 A hA t) (eqImL2 D hD φ hφ hφ2 A hA t)) +
      (inner ℝ (eqReL2 D hD φ hφ hφ2 A hA s) (eqReL2 D hD φ hφ hφ2 A hA s) +
       inner ℝ (eqImL2 D hD φ hφ hφ2 A hA s) (eqImL2 D hD φ hφ hφ2 A hA s)) -
      2 * (inner ℝ (eqReL2 D hD φ hφ hφ2 A hA t) (eqReL2 D hD φ hφ hφ2 A hA s) +
       inner ℝ (eqImL2 D hD φ hφ hφ2 A hA t) (eqImL2 D hD φ hφ hφ2 A hA s)) := by
    rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  rw [hExp, eq_inner_sum_eq hD φ φ hφ hφ hφ2 hφ2 hA t t,
    eq_inner_sum_eq hD φ φ hφ hφ hφ2 hφ2 hA s s,
    eq_inner_sum_eq hD φ φ hφ hφ hφ2 hφ2 hA t s]
  unfold eqCrossCovFourier integral3D
  have hReSelf : ∀ k : Vec3,
      (fourierTransform3D φ k * starRingEnd ℂ (fourierTransform3D φ k)).re =
        ‖fourierTransform3D φ k‖ ^ 2 := fun k => by
    rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  simp_rw [hReSelf, sub_self, abs_zero, mul_zero, neg_zero, Real.exp_zero, mul_one]
  have hIntExp : Integrable (fun k : Vec3 =>
      ‖fourierTransform3D φ k‖ ^ 2 * Real.exp (-(D * normSq3 k * |A * t - A * s|))) volume := by
    refine hφ2.mono' (((fourierTransform3D_continuous_fs φ hφ).norm.pow 2).mul
      (Real.continuous_exp.comp (((continuous_const.mul normSq3_continuous_fs).mul continuous_const).neg))).aestronglyMeasurable
      (ae_of_all _ fun k => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
    have hle : Real.exp (-(D * normSq3 k * |A * t - A * s|)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (mul_nonneg hD.le (normSq3_nonneg_fs k)) (abs_nonneg _)))
    nlinarith [sq_nonneg ‖fourierTransform3D φ k‖]
  have hSubInt : (∫ k : Vec3, ‖fourierTransform3D φ k‖ ^ 2) -
      (∫ k : Vec3, ‖fourierTransform3D φ k‖ ^ 2 * Real.exp (-(D * normSq3 k * |A * t - A * s|))) =
      ∫ k : Vec3, ‖fourierTransform3D φ k‖ ^ 2 * (1 - Real.exp (-(D * normSq3 k * |A * t - A * s|))) := by
    rw [← integral_sub hφ2 hIntExp]
    refine integral_congr_ae (ae_of_all _ fun k => by ring)
  have hAlg : A ^ (-((1 : ℝ) / 2)) * ((1 / thermalHeatCapacity) * (2 * Real.pi) ^ (-(3 : ℝ)) *
        ∫ k : Vec3, ‖fourierTransform3D φ k‖ ^ 2) +
      A ^ (-((1 : ℝ) / 2)) * ((1 / thermalHeatCapacity) * (2 * Real.pi) ^ (-(3 : ℝ)) *
        ∫ k : Vec3, ‖fourierTransform3D φ k‖ ^ 2) -
      2 * (A ^ (-((1 : ℝ) / 2)) * ((1 / thermalHeatCapacity) * (2 * Real.pi) ^ (-(3 : ℝ)) *
        ∫ k : Vec3, ‖fourierTransform3D φ k‖ ^ 2 * Real.exp (-(D * normSq3 k * |A * t - A * s|)))) =
      2 * A ^ (-((1 : ℝ) / 2)) * (1 / thermalHeatCapacity) * (2 * Real.pi) ^ (-(3 : ℝ)) *
        ((∫ k : Vec3, ‖fourierTransform3D φ k‖ ^ 2) -
         ∫ k : Vec3, ‖fourierTransform3D φ k‖ ^ 2 * Real.exp (-(D * normSq3 k * |A * t - A * s|))) := by
    ring
  rw [hAlg, hSubInt]
  have hAbsAt : |A * t - A * s| = A * |t - s| := by
    rw [show A * t - A * s = A * (t - s) by ring, abs_mul, abs_of_pos hA]
  have hDomInt : Integrable (fun k : Vec3 =>
      (Real.sqrt D * Real.sqrt A * Real.sqrt |t - s|) *
        (Real.sqrt (normSq3 k) * ‖fourierTransform3D φ k‖ ^ 2)) volume :=
    hφ1m.const_mul _
  have hPt : ∀ k : Vec3,
      ‖fourierTransform3D φ k‖ ^ 2 * (1 - Real.exp (-(D * normSq3 k * |A * t - A * s|))) ≤
      (Real.sqrt D * Real.sqrt A * Real.sqrt |t - s|) *
        (Real.sqrt (normSq3 k) * ‖fourierTransform3D φ k‖ ^ 2) := by
    intro k
    rw [hAbsAt]
    have hnn : 0 ≤ D * normSq3 k * (A * |t - s|) :=
      mul_nonneg (mul_nonneg hD.le (normSq3_nonneg_fs k)) (mul_nonneg hA.le (abs_nonneg _))
    have h1 := one_sub_exp_neg_le_sqrt hnn
    have hsq : Real.sqrt (D * normSq3 k * (A * |t - s|)) =
        Real.sqrt D * Real.sqrt (normSq3 k) * (Real.sqrt A * Real.sqrt |t - s|) := by
      rw [Real.sqrt_mul (mul_nonneg hD.le (normSq3_nonneg_fs k)),
        Real.sqrt_mul hD.le, Real.sqrt_mul hA.le]
    rw [hsq] at h1
    calc ‖fourierTransform3D φ k‖ ^ 2 * (1 - Real.exp (-(D * normSq3 k * (A * |t - s|))))
        ≤ ‖fourierTransform3D φ k‖ ^ 2 *
          (Real.sqrt D * Real.sqrt (normSq3 k) * (Real.sqrt A * Real.sqrt |t - s|)) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = _ := by ring
  have hIntSub : Integrable (fun k : Vec3 =>
      ‖fourierTransform3D φ k‖ ^ 2 * (1 - Real.exp (-(D * normSq3 k * |A * t - A * s|)))) volume := by
    have hEq : (fun k : Vec3 =>
        ‖fourierTransform3D φ k‖ ^ 2 * (1 - Real.exp (-(D * normSq3 k * |A * t - A * s|)))) =
        fun k => ‖fourierTransform3D φ k‖ ^ 2 -
          ‖fourierTransform3D φ k‖ ^ 2 * Real.exp (-(D * normSq3 k * |A * t - A * s|)) := by
      funext k; ring
    rw [hEq]; exact hφ2.sub hIntExp
  have hMono := integral_mono hIntSub hDomInt hPt
  rw [integral_const_mul] at hMono
  have hc_pos : 0 < thermalHeatCapacity := by unfold thermalHeatCapacity; norm_num
  have hCancelA : A ^ (-((1 : ℝ) / 2)) * Real.sqrt A = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hA]; norm_num
  calc 2 * A ^ (-((1 : ℝ) / 2)) * (1 / thermalHeatCapacity) * (2 * Real.pi) ^ (-(3 : ℝ)) *
        ∫ k : Vec3, ‖fourierTransform3D φ k‖ ^ 2 * (1 - Real.exp (-(D * normSq3 k * |A * t - A * s|)))
      ≤ 2 * A ^ (-((1 : ℝ) / 2)) * (1 / thermalHeatCapacity) * (2 * Real.pi) ^ (-(3 : ℝ)) *
        ((Real.sqrt D * Real.sqrt A * Real.sqrt |t - s|) *
          ∫ k : Vec3, Real.sqrt (normSq3 k) * ‖fourierTransform3D φ k‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hMono (by positivity)
    _ = (A ^ (-((1 : ℝ) / 2)) * Real.sqrt A) *
        ((2 * (1 / thermalHeatCapacity) * (2 * Real.pi) ^ (-(3 : ℝ)) * Real.sqrt D *
          ∫ k : Vec3, Real.sqrt (normSq3 k) * ‖fourierTransform3D φ k‖ ^ 2) * Real.sqrt |t - s|) := by
        ring
    _ = _ := by rw [hCancelA, one_mul]

/-! ### The coupled Gaussian fields `(R, X_A)` with continuous paths -/

/-- `effA A = A` for `A > 0` and `effA A = 1` for `A ≤ 0`. With it `bulkCoupledParabolicField` is defined for every real `A`, and
nothing changes for `A > 0`. -/
noncomputable def effA (A : ℝ) : ℝ := if 0 < A then A else 1

lemma effA_pos (A : ℝ) : 0 < effA A := by
  unfold effA; split_ifs with hA
  · exact hA
  · exact zero_lt_one

lemma effA_eq_self {A : ℝ} (hA : 0 < A) : effA A = A := by
  unfold effA; exact ite_eq_left hA

/-- The sequence of `(F_t, 0, 0, 0)` for the common response `R_t`, which uses slot `0` only. -/
noncomputable def respSeq
    (D ν : ℝ) (g : Vec3) (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0)
    (t : ℝ) : ℕ → ℝ :=
  interleave4 (bulkFeatureL2 D ν g hD hν hg t) 0 0 0

lemma respSeq_summable_sq
    {D ν : ℝ} {g : Vec3} (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0) (t : ℝ) :
    Summable (fun m => (respSeq D ν g hD hν hg t m) ^ 2) :=
  interleave4_summable_sq _ _ _ _

lemma exists_bulkCoupledCommonResponse_core
    {D ν : ℝ} {g : Vec3} (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0)
    {T₀ : ℝ} (hT₀ : 0 < T₀) :
    ∃ R : (ℕ → ℝ) → C(Set.Icc (0 : ℝ) T₀, ℝ),
      (∀ [MeasurableSpace (C(Set.Icc (0 : ℝ) T₀, ℝ))]
         [BorelSpace (C(Set.Icc (0 : ℝ) T₀, ℝ))],
        AEMeasurable R gaussSeqLaw) ∧
      (∀ t : Set.Icc (0 : ℝ) T₀,
        (fun ω => R ω t) =ᵐ[gaussSeqLaw]
          gaussSeqSum (respSeq D ν g hD hν hg (t : ℝ)) (respSeq_summable_sq hD hν hg (t : ℝ))) := by
  obtain ⟨C_inc, hC_pos, hInc⟩ := bulkFeatureL2_increment_bound hD hν hg
  refine exists_continuous_gaussian_of_seq_family hT₀
    (fun t => respSeq D ν g hD hν hg (t : ℝ))
    (fun t => respSeq_summable_sq hD hν hg (t : ℝ))
    C_inc hC_pos (fun t s => ?_)
  have hSub : (fun m => (respSeq D ν g hD hν hg (t : ℝ) m - respSeq D ν g hD hν hg (s : ℝ) m) ^ 2) =
      fun m => (interleave4 (bulkFeatureL2 D ν g hD hν hg (t : ℝ) - bulkFeatureL2 D ν g hD hν hg (s : ℝ)) 0 0 0 m) ^ 2 := by
    funext m; unfold respSeq; rw [← interleave4_sub, sub_self]
  rw [hSub]
  refine ⟨interleave4_summable_sq _ _ _ _, ?_⟩
  rw [interleave4_tsum_sq, norm_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, add_zero, add_zero]
  exact hInc (t : ℝ) (s : ℝ) t.2.1 s.2.1

/-- The common response `R : (ℕ → ℝ) → C(Set.Icc 0 T₀, ℝ)`. For `T₀ > 0` it has continuous paths, and at every fixed time it
agrees almost surely with the Gaussian series of `respSeq`. For `T₀ ≤ 0` it is zero. -/
noncomputable def bulkCoupledCommonResponse
    (D ν : ℝ) (g : Vec3) (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0)
    (T₀ : ℝ) : (ℕ → ℝ) → C(Set.Icc (0 : ℝ) T₀, ℝ) :=
  if hT₀ : 0 < T₀ then
    Classical.choose (exists_bulkCoupledCommonResponse_core hD hν hg hT₀)
  else fun _ => 0

lemma bulkCoupledCommonResponse_aemeasurable
    {D ν : ℝ} {g : Vec3} (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0)
    {T₀ : ℝ} (hT₀ : 0 < T₀)
    [MeasurableSpace (C(Set.Icc (0 : ℝ) T₀, ℝ))]
    [BorelSpace (C(Set.Icc (0 : ℝ) T₀, ℝ))] :
    AEMeasurable (bulkCoupledCommonResponse D ν g hD hν hg T₀) gaussSeqLaw := by
  unfold bulkCoupledCommonResponse
  rw [dite_eq_left hT₀]
  exact (Classical.choose_spec (exists_bulkCoupledCommonResponse_core hD hν hg hT₀)).1

lemma bulkCoupledCommonResponse_ae_eq_raw
    {D ν : ℝ} {g : Vec3} (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0)
    {T₀ : ℝ} (hT₀ : 0 < T₀) (t : Set.Icc (0 : ℝ) T₀) :
    (fun ω => bulkCoupledCommonResponse D ν g hD hν hg T₀ ω t) =ᵐ[gaussSeqLaw]
      gaussSeqSum (respSeq D ν g hD hν hg (t : ℝ)) (respSeq_summable_sq hD hν hg (t : ℝ)) := by
  unfold bulkCoupledCommonResponse
  rw [dite_eq_left hT₀]
  exact (Classical.choose_spec (exists_bulkCoupledCommonResponse_core hD hν hg hT₀)).2 t

lemma bulkCoupledCommonResponse_hasLaw_linearComb
    {D ν : ℝ} {g : Vec3} (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0)
    {T₀ : ℝ} (hT₀ : 0 < T₀)
    (m : ℕ) (ts : Fin m → Set.Icc (0 : ℝ) T₀) (cs : Fin m → ℝ) :
    ∃ v : NNReal,
      (v : ℝ) = ∑ i : Fin m, ∑ j : Fin m,
        cs i * cs j * bulkTwoTimeCov D ν g (ts i : ℝ) (ts j : ℝ) ∧
      HasLaw (fun ω => ∑ i : Fin m, cs i * bulkCoupledCommonResponse D ν g hD hν hg T₀ ω (ts i))
        (gaussianReal 0 v) gaussSeqLaw := by
  let vec : BulkL2 := ∑ i : Fin m, cs i • bulkFeatureL2 D ν g hD hν hg (ts i : ℝ)
  have hSeqEq : (fun n : ℕ => ∑ i : Fin m, cs i * respSeq D ν g hD hν hg (ts i : ℝ) n) =
      interleave4 vec 0 0 0 := by
    funext n
    unfold respSeq
    have h0 : (0 : BulkL2) = ∑ _i : Fin m, (0 : BulkL2) := by simp
    calc ∑ i : Fin m, cs i * interleave4 (bulkFeatureL2 D ν g hD hν hg (ts i : ℝ)) 0 0 0 n
        = ∑ i : Fin m, interleave4 (cs i • bulkFeatureL2 D ν g hD hν hg (ts i : ℝ)) 0 0 0 n := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← interleave4_smul, smul_zero]
      _ = interleave4 vec (∑ _i : Fin m, (0 : BulkL2)) (∑ _i : Fin m, (0 : BulkL2))
            (∑ _i : Fin m, (0 : BulkL2)) n := (interleave4_sum Finset.univ _ _ _ _ n).symm
      _ = interleave4 vec 0 0 0 n := by simp
  have hSeqEqPt : ∀ n : ℕ, (∑ i : Fin m, cs i * respSeq D ν g hD hν hg (ts i : ℝ) n) =
      interleave4 vec 0 0 0 n := congrFun hSeqEq
  have hSum : Summable (fun n => (∑ i : Fin m, cs i * respSeq D ν g hD hν hg (ts i : ℝ) n) ^ 2) := by
    simp_rw [hSeqEqPt]; exact interleave4_summable_sq _ _ _ _
  set v : NNReal := NNReal.mk (∑' n, (∑ i : Fin m, cs i * respSeq D ν g hD hν hg (ts i : ℝ) n) ^ 2)
    (tsum_nonneg fun _ => sq_nonneg _)
  have hvEq : (v : ℝ) = ∑ i : Fin m, ∑ j : Fin m,
      cs i * cs j * bulkTwoTimeCov D ν g (ts i : ℝ) (ts j : ℝ) := by
    change (∑' n, (∑ i : Fin m, cs i * respSeq D ν g hD hν hg (ts i : ℝ) n) ^ 2) = _
    simp_rw [hSeqEqPt]
    rw [interleave4_tsum_sq, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
      add_zero, add_zero, add_zero, ← real_inner_self_eq_norm_sq]
    dsimp only [vec]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_left, inner_smul_right, conj_trivial,
      bulkFeatureL2_inner hD hν hg (ts i).2.1 (ts j).2.1]
    ring
  have hAeRaw := gaussSeqSum_finset_sum cs
    (fun i => respSeq D ν g hD hν hg (ts i : ℝ))
    (fun i => respSeq_summable_sq hD hν hg (ts i : ℝ)) hSum
  have hLawRaw := (gaussSeqSum_hasLaw hSum).congr hAeRaw.symm
  refine ⟨v, hvEq, hLawRaw.congr ?_⟩
  have hAll : ∀ᵐ ω ∂gaussSeqLaw, ∀ i : Fin m,
      bulkCoupledCommonResponse D ν g hD hν hg T₀ ω (ts i) =
        gaussSeqSum (respSeq D ν g hD hν hg (ts i : ℝ)) (respSeq_summable_sq hD hν hg (ts i : ℝ)) ω :=
    ae_all_iff.mpr fun i => bulkCoupledCommonResponse_ae_eq_raw hD hν hg hT₀ (ts i)
  filter_upwards [hAll] with ω hω
  exact Finset.sum_congr rfl fun i _ => by rw [hω i]

/-- The sequence of the four slots (excess and equilibrium, real and imaginary part) for one test function `φ`, at the scale
`effA A` and the time `t`. -/
noncomputable def fieldSeq
    (D ν : ℝ) (g : Vec3) (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0)
    (φ : Vec3 → ℝ) (hφ : Integrable φ volume)
    (hφ2 : Integrable (fun k : Vec3 => ‖fourierTransform3D φ k‖ ^ 2) volume)
    (A t : ℝ) : ℕ → ℝ :=
  interleave4
    (excessReL2 D ν g hD hν hg φ hφ (effA A) t)
    (excessImL2 D ν g hD hν hg φ hφ (effA A) t)
    (eqReL2 D hD φ hφ hφ2 (effA A) (effA_pos A) t)
    (eqImL2 D hD φ hφ hφ2 (effA A) (effA_pos A) t)

lemma fieldSeq_summable_sq
    {D ν : ℝ} {g : Vec3} (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0)
    (φ : Vec3 → ℝ) (hφ : Integrable φ volume)
    (hφ2 : Integrable (fun k : Vec3 => ‖fourierTransform3D φ k‖ ^ 2) volume)
    (A t : ℝ) :
    Summable (fun m => (fieldSeq D ν g hD hν hg φ hφ hφ2 A t m) ^ 2) :=
  interleave4_summable_sq _ _ _ _

lemma exists_bulkCoupledFieldCoord_core
    {D ν : ℝ} {g : Vec3} (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0)
    (φ : Vec3 → ℝ) (hφ : Integrable φ volume)
    (hφ2 : Integrable (fun k : Vec3 => ‖fourierTransform3D φ k‖ ^ 2) volume)
    (hφ1m : Integrable (fun k : Vec3 => Real.sqrt (normSq3 k) * ‖fourierTransform3D φ k‖ ^ 2) volume)
    {T₀ : ℝ} (hT₀ : 0 < T₀) (A : ℝ) :
    ∃ Y : (ℕ → ℝ) → C(Set.Icc (0 : ℝ) T₀, ℝ),
      (∀ [MeasurableSpace (C(Set.Icc (0 : ℝ) T₀, ℝ))]
         [BorelSpace (C(Set.Icc (0 : ℝ) T₀, ℝ))],
        AEMeasurable Y gaussSeqLaw) ∧
      (∀ t : Set.Icc (0 : ℝ) T₀,
        (fun ω => Y ω t) =ᵐ[gaussSeqLaw]
          gaussSeqSum (fieldSeq D ν g hD hν hg φ hφ hφ2 A (t : ℝ))
            (fieldSeq_summable_sq hD hν hg φ hφ hφ2 A (t : ℝ))) := by
  obtain ⟨C_ex, hCex, hIncEx⟩ := excess_and_err_inc_bound hD hν hg φ hφ
  set C_eq : ℝ := 2 * (1 / thermalHeatCapacity) * (2 * Real.pi) ^ (-(3 : ℝ)) * Real.sqrt D *
    ∫ k : Vec3, Real.sqrt (normSq3 k) * ‖fourierTransform3D φ k‖ ^ 2
  have hc_pos : 0 < thermalHeatCapacity := by unfold thermalHeatCapacity; norm_num
  have hCeq_nn : 0 ≤ C_eq :=
    mul_nonneg (by positivity) (integral_nonneg fun _ => mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))
  refine exists_continuous_gaussian_of_seq_family hT₀
    (fun t => fieldSeq D ν g hD hν hg φ hφ hφ2 A (t : ℝ))
    (fun t => fieldSeq_summable_sq hD hν hg φ hφ hφ2 A (t : ℝ))
    (C_ex + C_eq) (by linarith) (fun t s => ?_)
  have hSub : (fun m => (fieldSeq D ν g hD hν hg φ hφ hφ2 A (t : ℝ) m -
      fieldSeq D ν g hD hν hg φ hφ hφ2 A (s : ℝ) m) ^ 2) =
      fun m => (interleave4
        (excessReL2 D ν g hD hν hg φ hφ (effA A) (t : ℝ) - excessReL2 D ν g hD hν hg φ hφ (effA A) (s : ℝ))
        (excessImL2 D ν g hD hν hg φ hφ (effA A) (t : ℝ) - excessImL2 D ν g hD hν hg φ hφ (effA A) (s : ℝ))
        (eqReL2 D hD φ hφ hφ2 (effA A) (effA_pos A) (t : ℝ) - eqReL2 D hD φ hφ hφ2 (effA A) (effA_pos A) (s : ℝ))
        (eqImL2 D hD φ hφ hφ2 (effA A) (effA_pos A) (t : ℝ) - eqImL2 D hD φ hφ hφ2 (effA A) (effA_pos A) (s : ℝ))
        m) ^ 2 := by
    funext m; unfold fieldSeq; rw [← interleave4_sub]
  rw [hSub]
  refine ⟨interleave4_summable_sq _ _ _ _, ?_⟩
  rw [interleave4_tsum_sq]
  have h1 := (hIncEx (effA A) (t : ℝ) (s : ℝ) t.2.1 s.2.1).1
  have h2 := eq_inc_bound hD φ hφ hφ2 hφ1m (effA_pos A) (t : ℝ) (s : ℝ)
  linarith

/-- The scaled field `X_A(φ, ·)` for one test function, with continuous paths, on `(ℕ → ℝ, gaussSeqLaw)`. -/
noncomputable def bulkCoupledFieldCoord
    (D ν : ℝ) (g : Vec3) (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0)
    (φ : Vec3 → ℝ) (hφ : Integrable φ volume)
    (hφ2 : Integrable (fun k : Vec3 => ‖fourierTransform3D φ k‖ ^ 2) volume)
    (hφ1m : Integrable (fun k : Vec3 => Real.sqrt (normSq3 k) * ‖fourierTransform3D φ k‖ ^ 2) volume)
    (T₀ A : ℝ) : (ℕ → ℝ) → C(Set.Icc (0 : ℝ) T₀, ℝ) :=
  if hT₀ : 0 < T₀ then
    Classical.choose (exists_bulkCoupledFieldCoord_core hD hν hg φ hφ hφ2 hφ1m hT₀ A)
  else fun _ => 0

lemma bulkCoupledFieldCoord_aemeasurable
    {D ν : ℝ} {g : Vec3} (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0)
    (φ : Vec3 → ℝ) (hφ : Integrable φ volume)
    (hφ2 : Integrable (fun k : Vec3 => ‖fourierTransform3D φ k‖ ^ 2) volume)
    (hφ1m : Integrable (fun k : Vec3 => Real.sqrt (normSq3 k) * ‖fourierTransform3D φ k‖ ^ 2) volume)
    {T₀ : ℝ} (hT₀ : 0 < T₀) (A : ℝ)
    [MeasurableSpace (C(Set.Icc (0 : ℝ) T₀, ℝ))]
    [BorelSpace (C(Set.Icc (0 : ℝ) T₀, ℝ))] :
    AEMeasurable (bulkCoupledFieldCoord D ν g hD hν hg φ hφ hφ2 hφ1m T₀ A) gaussSeqLaw := by
  unfold bulkCoupledFieldCoord
  rw [dite_eq_left hT₀]
  exact (Classical.choose_spec (exists_bulkCoupledFieldCoord_core hD hν hg φ hφ hφ2 hφ1m hT₀ A)).1

lemma bulkCoupledFieldCoord_ae_eq_raw
    {D ν : ℝ} {g : Vec3} (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0)
    (φ : Vec3 → ℝ) (hφ : Integrable φ volume)
    (hφ2 : Integrable (fun k : Vec3 => ‖fourierTransform3D φ k‖ ^ 2) volume)
    (hφ1m : Integrable (fun k : Vec3 => Real.sqrt (normSq3 k) * ‖fourierTransform3D φ k‖ ^ 2) volume)
    {T₀ : ℝ} (hT₀ : 0 < T₀) (A : ℝ) (t : Set.Icc (0 : ℝ) T₀) :
    (fun ω => bulkCoupledFieldCoord D ν g hD hν hg φ hφ hφ2 hφ1m T₀ A ω t) =ᵐ[gaussSeqLaw]
      gaussSeqSum (fieldSeq D ν g hD hν hg φ hφ hφ2 A (t : ℝ))
        (fieldSeq_summable_sq hD hν hg φ hφ hφ2 A (t : ℝ)) := by
  unfold bulkCoupledFieldCoord
  rw [dite_eq_left hT₀]
  exact (Classical.choose_spec (exists_bulkCoupledFieldCoord_core hD hν hg φ hφ hφ2 hφ1m hT₀ A)).2 t

/-- Condition on a finite list of test functions: `φ ∈ L¹(ℝ³)`, and `∫ |φ̂(k)|² dk` and `∫ |k| |φ̂(k)|² dk` are finite. Schwartz
functions satisfy it. -/
def BulkProbeListAdmissible (L : List (Vec3 → ℝ)) : Prop :=
  ∀ φ ∈ L, Integrable φ volume ∧
    Integrable (fun k : Vec3 => ‖fourierTransform3D φ k‖ ^ 2) volume ∧
    Integrable (fun k : Vec3 => Real.sqrt (normSq3 k) * ‖fourierTransform3D φ k‖ ^ 2) volume

/-- The scaled field for a finite list of test functions, `X_A : (ℕ → ℝ) → C(Set.Icc 0 T₀, Fin L.length → ℝ)`. It lives on the
same space as `bulkCoupledCommonResponse` and uses the same coordinates. -/
noncomputable def bulkCoupledParabolicField
    (D ν : ℝ) (g : Vec3) (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0)
    (L : List (Vec3 → ℝ)) (hL : BulkProbeListAdmissible L)
    (T₀ A : ℝ) (ω : ℕ → ℝ) : C(Set.Icc (0 : ℝ) T₀, Fin L.length → ℝ) :=
  ⟨fun t j =>
    bulkCoupledFieldCoord D ν g hD hν hg (L.get j)
      (hL (L.get j) (List.get_mem L j)).1
      (hL (L.get j) (List.get_mem L j)).2.1
      (hL (L.get j) (List.get_mem L j)).2.2 T₀ A ω t,
    continuous_pi fun j =>
      (bulkCoupledFieldCoord D ν g hD hν hg (L.get j)
        (hL (L.get j) (List.get_mem L j)).1
        (hL (L.get j) (List.get_mem L j)).2.1
        (hL (L.get j) (List.get_mem L j)).2.2 T₀ A ω).continuous⟩

lemma bulkCoupledParabolicField_aemeasurable
    {D ν : ℝ} {g : Vec3} (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0)
    (L : List (Vec3 → ℝ)) (hL : BulkProbeListAdmissible L)
    {T₀ : ℝ} (hT₀ : 0 < T₀) (A : ℝ)
    [MeasurableSpace (C(Set.Icc (0 : ℝ) T₀, Fin L.length → ℝ))]
    [BorelSpace (C(Set.Icc (0 : ℝ) T₀, Fin L.length → ℝ))] :
    AEMeasurable (bulkCoupledParabolicField D ν g hD hν hg L hL T₀ A) gaussSeqLaw := by
  let : MeasurableSpace (C(Set.Icc (0 : ℝ) T₀, ℝ)) := borel _
  have : BorelSpace (C(Set.Icc (0 : ℝ) T₀, ℝ)) := ⟨rfl⟩
  have : SecondCountableTopology (C(Set.Icc (0 : ℝ) T₀, ℝ)) := inferInstance
  have : BorelSpace (Fin L.length → C(Set.Icc (0 : ℝ) T₀, ℝ)) := Pi.borelSpace
  let Φ : (Fin L.length → C(Set.Icc (0 : ℝ) T₀, ℝ)) → C(Set.Icc (0 : ℝ) T₀, Fin L.length → ℝ) :=
    fun fs => ⟨fun t j => fs j t, continuous_pi fun j => (fs j).continuous⟩
  have hLipΦ : LipschitzWith 1 Φ := by
    refine LipschitzWith.of_dist_le_mul fun f g => ?_
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun t => ?_
    rw [ContinuousMap.sub_apply, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro j
    have h1 : ‖f j t - g j t‖ ≤ ‖f j - g j‖ := by
      simpa [ContinuousMap.sub_apply] using ContinuousMap.norm_coe_le_norm (f j - g j) t
    have h2 : ‖f j - g j‖ ≤ ‖f - g‖ := norm_le_pi_norm (f - g) j
    exact h1.trans h2
  have hPiAEM : AEMeasurable (fun ω j =>
      bulkCoupledFieldCoord D ν g hD hν hg (L.get j)
        (hL (L.get j) (List.get_mem L j)).1
        (hL (L.get j) (List.get_mem L j)).2.1
        (hL (L.get j) (List.get_mem L j)).2.2 T₀ A ω) gaussSeqLaw :=
    aemeasurable_pi_iff.mpr fun j =>
      bulkCoupledFieldCoord_aemeasurable hD hν hg (L.get j)
        (hL (L.get j) (List.get_mem L j)).1
        (hL (L.get j) (List.get_mem L j)).2.1
        (hL (L.get j) (List.get_mem L j)).2.2 hT₀ A
  exact hLipΦ.continuous.measurable.comp_aemeasurable hPiAEM

/-- Every finite linear combination of values of `X_A` and of the common response `R` is centered Gaussian. Its variance is the
sum of the squared norms in the four slots. -/
lemma bulkCoupledParabolicField_joint_linearComb_hasLaw
    {D ν : ℝ} {g : Vec3} (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0)
    (L : List (Vec3 → ℝ)) (hL : BulkProbeListAdmissible L)
    {T₀ : ℝ} (hT₀ : 0 < T₀) (A : ℝ)
    (m r : ℕ) (ts : Fin m → Set.Icc (0 : ℝ) T₀) (js : Fin m → Fin L.length) (cs : Fin m → ℝ)
    (ss : Fin r → Set.Icc (0 : ℝ) T₀) (ds : Fin r → ℝ) :
    let v0 : BulkL2 :=
      (∑ i : Fin m, cs i • excessReL2 D ν g hD hν hg (L.get (js i))
        (hL (L.get (js i)) (List.get_mem L (js i))).1 (effA A) (ts i : ℝ)) +
      (∑ k : Fin r, ds k • bulkFeatureL2 D ν g hD hν hg (ss k : ℝ))
    let v1 : BulkL2 :=
      ∑ i : Fin m, cs i • excessImL2 D ν g hD hν hg (L.get (js i))
        (hL (L.get (js i)) (List.get_mem L (js i))).1 (effA A) (ts i : ℝ)
    let v2 : BulkL2 :=
      ∑ i : Fin m, cs i • eqReL2 D hD (L.get (js i))
        (hL (L.get (js i)) (List.get_mem L (js i))).1
        (hL (L.get (js i)) (List.get_mem L (js i))).2.1 (effA A) (effA_pos A) (ts i : ℝ)
    let v3 : BulkL2 :=
      ∑ i : Fin m, cs i • eqImL2 D hD (L.get (js i))
        (hL (L.get (js i)) (List.get_mem L (js i))).1
        (hL (L.get (js i)) (List.get_mem L (js i))).2.1 (effA A) (effA_pos A) (ts i : ℝ)
    ∃ v : NNReal,
      (v : ℝ) = ‖v0‖ ^ 2 + ‖v1‖ ^ 2 + ‖v2‖ ^ 2 + ‖v3‖ ^ 2 ∧
      HasLaw (fun ω =>
          (∑ i : Fin m, cs i * bulkCoupledParabolicField D ν g hD hν hg L hL T₀ A ω (ts i) (js i)) +
          (∑ k : Fin r, ds k * bulkCoupledCommonResponse D ν g hD hν hg T₀ ω (ss k)))
        (gaussianReal 0 v) gaussSeqLaw := by
  intro v0 v1 v2 v3
  let coeffs : Fin (m + r) → ℝ := Fin.append cs ds
  let seqs : Fin (m + r) → ℕ → ℝ :=
    Fin.append
      (fun i => fieldSeq D ν g hD hν hg (L.get (js i))
        (hL (L.get (js i)) (List.get_mem L (js i))).1
        (hL (L.get (js i)) (List.get_mem L (js i))).2.1 A (ts i : ℝ))
      (fun k => respSeq D ν g hD hν hg (ss k : ℝ))
  have hSeqsSumm : ∀ idx : Fin (m + r), Summable (fun n => (seqs idx n) ^ 2) := fun idx => by
    refine Fin.addCases (fun i => ?_) (fun k => ?_) idx
    · simp only [seqs, Fin.append_left]
      exact fieldSeq_summable_sq hD hν hg _ _ _ A (ts i : ℝ)
    · simp only [seqs, Fin.append_right]
      exact respSeq_summable_sq hD hν hg (ss k : ℝ)
  have hCombEq : (fun n : ℕ => ∑ idx : Fin (m + r), coeffs idx * seqs idx n) =
      interleave4 v0 v1 v2 v3 := by
    funext n
    rw [Fin.sum_univ_add]
    have hL1 : (∑ i : Fin m, coeffs (Fin.castAdd r i) * seqs (Fin.castAdd r i) n) =
        interleave4
          (∑ i : Fin m, cs i • excessReL2 D ν g hD hν hg (L.get (js i))
            (hL (L.get (js i)) (List.get_mem L (js i))).1 (effA A) (ts i : ℝ))
          v1 v2 v3 n := by
      simp only [coeffs, seqs, Fin.append_left]
      rw [interleave4_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold fieldSeq
      rw [← interleave4_smul]
    have hR1 : (∑ k : Fin r, coeffs (Fin.natAdd m k) * seqs (Fin.natAdd m k) n) =
        interleave4 (∑ k : Fin r, ds k • bulkFeatureL2 D ν g hD hν hg (ss k : ℝ)) 0 0 0 n := by
      simp only [coeffs, seqs, Fin.append_right]
      have h0 : (0 : BulkL2) = ∑ _k : Fin r, (0 : BulkL2) := by simp
      calc ∑ k : Fin r, ds k * respSeq D ν g hD hν hg (ss k : ℝ) n
          = ∑ k : Fin r, interleave4 (ds k • bulkFeatureL2 D ν g hD hν hg (ss k : ℝ)) 0 0 0 n := by
              refine Finset.sum_congr rfl fun k _ => ?_
              unfold respSeq; rw [← interleave4_smul, smul_zero]
        _ = interleave4 (∑ k : Fin r, ds k • bulkFeatureL2 D ν g hD hν hg (ss k : ℝ))
              (∑ _k : Fin r, (0 : BulkL2)) (∑ _k : Fin r, (0 : BulkL2))
              (∑ _k : Fin r, (0 : BulkL2)) n := (interleave4_sum Finset.univ _ _ _ _ n).symm
        _ = _ := by simp
    rw [hL1, hR1, ← interleave4_add, add_zero, add_zero, add_zero]
  have hCombEqPt : ∀ n : ℕ, (∑ idx : Fin (m + r), coeffs idx * seqs idx n) =
      interleave4 v0 v1 v2 v3 n := congrFun hCombEq
  have hSumComb : Summable (fun n => (∑ idx : Fin (m + r), coeffs idx * seqs idx n) ^ 2) := by
    simp_rw [hCombEqPt]; exact interleave4_summable_sq _ _ _ _
  set v : NNReal := NNReal.mk (∑' n, (∑ idx : Fin (m + r), coeffs idx * seqs idx n) ^ 2)
    (tsum_nonneg fun _ => sq_nonneg _)
  have hvEq : (v : ℝ) = ‖v0‖ ^ 2 + ‖v1‖ ^ 2 + ‖v2‖ ^ 2 + ‖v3‖ ^ 2 := by
    change (∑' n, (∑ idx : Fin (m + r), coeffs idx * seqs idx n) ^ 2) = _
    simp_rw [hCombEqPt]
    rw [interleave4_tsum_sq]
  have hAeLin := gaussSeqSum_finset_sum coeffs seqs hSeqsSumm hSumComb
  have hLawRaw := (gaussSeqSum_hasLaw hSumComb).congr hAeLin.symm
  refine ⟨v, hvEq, hLawRaw.congr ?_⟩
  have hAllX : ∀ᵐ ω ∂gaussSeqLaw, ∀ i : Fin m,
      bulkCoupledParabolicField D ν g hD hν hg L hL T₀ A ω (ts i) (js i) =
        gaussSeqSum (seqs (Fin.castAdd r i)) (hSeqsSumm (Fin.castAdd r i)) ω :=
    ae_all_iff.mpr fun i => by
      have hRaw := bulkCoupledFieldCoord_ae_eq_raw hD hν hg (L.get (js i))
        (hL (L.get (js i)) (List.get_mem L (js i))).1
        (hL (L.get (js i)) (List.get_mem L (js i))).2.1
        (hL (L.get (js i)) (List.get_mem L (js i))).2.2 hT₀ A (ts i)
      filter_upwards [hRaw] with ω hω
      simpa only [bulkCoupledParabolicField, ContinuousMap.coe_mk, seqs, Fin.append_left] using hω
  have hAllR : ∀ᵐ ω ∂gaussSeqLaw, ∀ k : Fin r,
      bulkCoupledCommonResponse D ν g hD hν hg T₀ ω (ss k) =
        gaussSeqSum (seqs (Fin.natAdd m k)) (hSeqsSumm (Fin.natAdd m k)) ω :=
    ae_all_iff.mpr fun k => by
      have hRaw := bulkCoupledCommonResponse_ae_eq_raw hD hν hg hT₀ (ss k)
      filter_upwards [hRaw] with ω hω
      simpa only [seqs, Fin.append_right] using hω
  filter_upwards [hAllX, hAllR] with ω hX hR
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [coeffs, Fin.append_left, hX i]
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp only [coeffs, Fin.append_right, hR k]

/-- Moments of a centered real Gaussian `Z` with variance `v`: `Z` and `Z²` are integrable with the integrals `0` and `v`. -/
private lemma centered_gaussian_moments
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Z : Ω → ℝ} {v : NNReal} (hL : HasLaw Z (gaussianReal 0 v) μ) :
    Integrable Z μ ∧ (∫ ω, Z ω ∂μ) = 0 ∧
    Integrable (fun ω => (Z ω) ^ 2) μ ∧ (∫ ω, (Z ω) ^ 2 ∂μ) = (v : ℝ) := by
  have h1 : Integrable Z μ := by
    have h := (memLp_id_gaussianReal (μ := 0) (v := v) 1).integrable le_rfl
    rw [← hL.map_eq] at h
    exact h.comp_aemeasurable hL.aemeasurable
  have hMean : (∫ ω, Z ω ∂μ) = 0 := by
    have hEq := integral_map hL.aemeasurable measurable_id.aestronglyMeasurable
    simp only [id_eq] at hEq
    rw [hL.map_eq, integral_id_gaussianReal] at hEq
    exact hEq.symm
  have h2 : Integrable (fun ω => (Z ω) ^ 2) μ := by
    have h := (memLp_id_gaussianReal (μ := 0) (v := v) 2).integrable_sq
    rw [← hL.map_eq] at h
    exact h.comp_aemeasurable hL.aemeasurable
  have hVar : (∫ ω, (Z ω) ^ 2 ∂μ) = (v : ℝ) := by
    have hEq := integral_map hL.aemeasurable
      (by fun_prop : Continuous fun x : ℝ => x ^ 2).aestronglyMeasurable
    rw [hL.map_eq] at hEq
    have hV := variance_id_gaussianReal (μ := 0) (v := v)
    rw [variance_eq_integral measurable_id.aemeasurable] at hV
    simp only [integral_id_gaussianReal, id_eq, sub_zero] at hV
    rw [← hEq, hV]
  exact ⟨h1, hMean, h2, hVar⟩

/-- `X_A` is a Gaussian process in the sense of Mathlib (`IsGaussianProcess`), for every real `A`. -/
lemma bulkCoupledParabolicField_isGaussianProcess
    {D ν : ℝ} {g : Vec3} (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0)
    (L : List (Vec3 → ℝ)) (hL : BulkProbeListAdmissible L)
    {T₀ : ℝ} (hT₀ : 0 < T₀) (A : ℝ) :
    IsGaussianProcess (fun (p : Set.Icc (0 : ℝ) T₀ × Fin L.length) ω =>
      bulkCoupledParabolicField D ν g hD hν hg L hL T₀ A ω p.1 p.2) gaussSeqLaw := by
  have hSingle : ∀ p : Set.Icc (0 : ℝ) T₀ × Fin L.length,
      AEMeasurable (fun ω => bulkCoupledParabolicField D ν g hD hν hg L hL T₀ A ω p.1 p.2) gaussSeqLaw := by
    intro p
    obtain ⟨_, _, hLaw⟩ := bulkCoupledParabolicField_joint_linearComb_hasLaw
      hD hν hg L hL hT₀ A 1 0 (fun _ => p.1) (fun _ => p.2) (fun _ => 1) Fin.elim0 Fin.elim0
    have hEq : (fun ω => (∑ i : Fin 1, (1 : ℝ) * bulkCoupledParabolicField D ν g hD hν hg L hL T₀ A ω p.1 p.2) +
        ∑ k : Fin 0, Fin.elim0 k * bulkCoupledCommonResponse D ν g hD hν hg T₀ ω (Fin.elim0 k)) =
        fun ω => bulkCoupledParabolicField D ν g hD hν hg L hL T₀ A ω p.1 p.2 := by
      funext ω; simp
    rw [hEq] at hLaw
    exact hLaw.aemeasurable
  refine ⟨fun I => ?_⟩
  have hAEM_I : AEMeasurable (fun ω => I.restrict (fun p =>
      bulkCoupledParabolicField D ν g hD hν hg L hL T₀ A ω p.1 p.2)) gaussSeqLaw :=
    aemeasurable_pi_iff.mpr fun i => hSingle i.1
  refine ⟨hAEM_I, isGaussian_of_map_eq_gaussianReal fun Λ => ?_⟩
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let ts : Fin (Fintype.card I) → Set.Icc (0 : ℝ) T₀ := fun i => (e i).1.1
  let js : Fin (Fintype.card I) → Fin L.length := fun i => (e i).1.2
  let cs : Fin (Fintype.card I) → ℝ := fun i => Λ (Pi.single (e i) 1)
  obtain ⟨v, _, hLaw⟩ := bulkCoupledParabolicField_joint_linearComb_hasLaw
    hD hν hg L hL hT₀ A (Fintype.card I) 0 ts js cs Fin.elim0 Fin.elim0
  refine ⟨0, v, ?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable Λ.continuous.measurable.aemeasurable hAEM_I]
  have hComp : Λ ∘ (fun ω => I.restrict (fun p =>
      bulkCoupledParabolicField D ν g hD hν hg L hL T₀ A ω p.1 p.2)) =
      fun ω => (∑ i : Fin (Fintype.card I),
        cs i * bulkCoupledParabolicField D ν g hD hν hg L hL T₀ A ω (ts i) (js i)) +
        ∑ k : Fin 0, Fin.elim0 k * bulkCoupledCommonResponse D ν g hD hν hg T₀ ω (Fin.elim0 k) := by
    funext ω
    simp only [Function.comp_def, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    have hx : I.restrict (fun p => bulkCoupledParabolicField D ν g hD hν hg L hL T₀ A ω p.1 p.2) =
        ∑ q : I, bulkCoupledParabolicField D ν g hD hν hg L hL T₀ A ω q.1.1 q.1.2 • Pi.single q (1 : ℝ) := by
      ext q; simp [Finset.sum_apply, Pi.single_apply]
    rw [hx, map_sum]
    have h1 : (∑ q : I, Λ (bulkCoupledParabolicField D ν g hD hν hg L hL T₀ A ω q.1.1 q.1.2 •
        Pi.single q (1 : ℝ))) =
        ∑ q : I, Λ (Pi.single q (1 : ℝ)) *
          bulkCoupledParabolicField D ν g hD hν hg L hL T₀ A ω q.1.1 q.1.2 := by
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    rw [h1]
    exact (Equiv.sum_comp e (fun q : I => Λ (Pi.single q (1 : ℝ)) *
      bulkCoupledParabolicField D ν g hD hν hg L hL T₀ A ω q.1.1 q.1.2)).symm
  rw [hComp]
  exact hLaw.map_eq

/-- Covariance of `bulkCoupledParabolicField` for two test functions and two times `t, s ∈ [0, T₀]`, for every `A > 0`. The case
`t = s = 0` is included. -/
lemma bulkCoupledParabolicField_finiteScaleCov
    {D ν : ℝ} {g : Vec3} (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0)
    (L : List (Vec3 → ℝ)) (hL : BulkProbeListAdmissible L)
    {T₀ : ℝ} (hT₀ : 0 < T₀) {A : ℝ} (hA : 0 < A)
    (i j : Fin L.length) (t s : Set.Icc (0 : ℝ) T₀) :
    Integrable (fun ω =>
      bulkCoupledParabolicField D ν g hD hν hg L hL T₀ A ω t i *
      bulkCoupledParabolicField D ν g hD hν hg L hL T₀ A ω s j) gaussSeqLaw ∧
    (∫ ω, bulkCoupledParabolicField D ν g hD hν hg L hL T₀ A ω t i *
      bulkCoupledParabolicField D ν g hD hν hg L hL T₀ A ω s j ∂gaussSeqLaw) =
      A ^ (-((1 : ℝ) / 2)) *
        (eqCrossCovFourier D
          (fun k => (fourierTransform3D (L.get i) k *
            starRingEnd ℂ (fourierTransform3D (L.get j) k)).re)
          (A * (t : ℝ)) (A * (s : ℝ)) +
         excessCrossCovFourier D ν g
          (fun k => (fourierTransform3D (L.get i) k *
            starRingEnd ℂ (fourierTransform3D (L.get j) k)).re)
          (A * (t : ℝ)) (A * (s : ℝ))) := by
  let φ := L.get i
  let ψ := L.get j
  have hφ := (hL φ (List.get_mem L i)).1
  have hφ2 := (hL φ (List.get_mem L i)).2.1
  have hψ := (hL ψ (List.get_mem L j)).1
  have hψ2 := (hL ψ (List.get_mem L j)).2.1
  -- Get laws of X(t,i), X(s,j), and X(t,i) + X(s,j)
  obtain ⟨v1, hv1, hL1⟩ := bulkCoupledParabolicField_joint_linearComb_hasLaw
    hD hν hg L hL hT₀ A 1 0 (fun _ => t) (fun _ => i) (fun _ => 1) Fin.elim0 Fin.elim0
  obtain ⟨v2, hv2, hL2⟩ := bulkCoupledParabolicField_joint_linearComb_hasLaw
    hD hν hg L hL hT₀ A 1 0 (fun _ => s) (fun _ => j) (fun _ => 1) Fin.elim0 Fin.elim0
  obtain ⟨vP, hvP, hLP⟩ := bulkCoupledParabolicField_joint_linearComb_hasLaw
    hD hν hg L hL hT₀ A 2 0 ![t, s] ![i, j] ![1, 1] Fin.elim0 Fin.elim0
  have hEq1 : (fun ω => (∑ _a : Fin 1, (1 : ℝ) * bulkCoupledParabolicField D ν g hD hν hg L hL T₀ A ω t i) +
      ∑ k : Fin 0, Fin.elim0 k * bulkCoupledCommonResponse D ν g hD hν hg T₀ ω (Fin.elim0 k)) =
      fun ω => bulkCoupledParabolicField D ν g hD hν hg L hL T₀ A ω t i := by funext ω; simp
  have hEq2 : (fun ω => (∑ _a : Fin 1, (1 : ℝ) * bulkCoupledParabolicField D ν g hD hν hg L hL T₀ A ω s j) +
      ∑ k : Fin 0, Fin.elim0 k * bulkCoupledCommonResponse D ν g hD hν hg T₀ ω (Fin.elim0 k)) =
      fun ω => bulkCoupledParabolicField D ν g hD hν hg L hL T₀ A ω s j := by funext ω; simp
  have hEqP : (fun ω => (∑ a : Fin 2, (![1, 1] : Fin 2 → ℝ) a *
      bulkCoupledParabolicField D ν g hD hν hg L hL T₀ A ω ((![t, s] : Fin 2 → _) a) ((![i, j] : Fin 2 → _) a)) +
      ∑ k : Fin 0, Fin.elim0 k * bulkCoupledCommonResponse D ν g hD hν hg T₀ ω (Fin.elim0 k)) =
      fun ω => bulkCoupledParabolicField D ν g hD hν hg L hL T₀ A ω t i +
        bulkCoupledParabolicField D ν g hD hν hg L hL T₀ A ω s j := by
    funext ω; simp [Fin.sum_univ_two]
  rw [hEq1] at hL1; rw [hEq2] at hL2; rw [hEqP] at hLP
  have hM1 := centered_gaussian_moments gaussSeqLaw hL1
  have hM2 := centered_gaussian_moments gaussSeqLaw hL2
  have hMP := centered_gaussian_moments gaussSeqLaw hLP
  have hMulEq : (fun ω =>
      bulkCoupledParabolicField D ν g hD hν hg L hL T₀ A ω t i *
      bulkCoupledParabolicField D ν g hD hν hg L hL T₀ A ω s j) =
      fun ω => (1 / 2 : ℝ) *
        ((bulkCoupledParabolicField D ν g hD hν hg L hL T₀ A ω t i +
          bulkCoupledParabolicField D ν g hD hν hg L hL T₀ A ω s j) ^ 2 -
         (bulkCoupledParabolicField D ν g hD hν hg L hL T₀ A ω t i) ^ 2 -
         (bulkCoupledParabolicField D ν g hD hν hg L hL T₀ A ω s j) ^ 2) := by
    funext ω; ring
  have h12Int : Integrable (fun ω =>
      (bulkCoupledParabolicField D ν g hD hν hg L hL T₀ A ω t i +
        bulkCoupledParabolicField D ν g hD hν hg L hL T₀ A ω s j) ^ 2 -
       (bulkCoupledParabolicField D ν g hD hν hg L hL T₀ A ω t i) ^ 2) gaussSeqLaw :=
    hMP.2.2.1.sub hM1.2.2.1
  have hInt : Integrable (fun ω =>
      bulkCoupledParabolicField D ν g hD hν hg L hL T₀ A ω t i *
      bulkCoupledParabolicField D ν g hD hν hg L hL T₀ A ω s j) gaussSeqLaw := by
    rw [hMulEq]; exact (h12Int.sub hM2.2.2.1).const_mul (1 / 2)
  refine ⟨hInt, ?_⟩
  rw [hMulEq, integral_const_mul, integral_sub h12Int hM2.2.2.1,
    integral_sub hMP.2.2.1 hM1.2.2.1, hMP.2.2.2, hM1.2.2.2, hM2.2.2.2, hvP, hv1, hv2]
  simp only [Fin.sum_univ_one, Fin.sum_univ_two, Finset.univ_eq_empty, Finset.sum_empty,
    Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, add_zero]
  rw [norm_add_sq_real, norm_add_sq_real, norm_add_sq_real, norm_add_sq_real]
  have hPol : (1 / 2 : ℝ) *
      ((‖excessReL2 D ν g hD hν hg φ hφ (effA A) (t : ℝ)‖ ^ 2 +
          2 * inner ℝ (excessReL2 D ν g hD hν hg φ hφ (effA A) (t : ℝ))
            (excessReL2 D ν g hD hν hg ψ hψ (effA A) (s : ℝ)) +
          ‖excessReL2 D ν g hD hν hg ψ hψ (effA A) (s : ℝ)‖ ^ 2 +
        (‖excessImL2 D ν g hD hν hg φ hφ (effA A) (t : ℝ)‖ ^ 2 +
          2 * inner ℝ (excessImL2 D ν g hD hν hg φ hφ (effA A) (t : ℝ))
            (excessImL2 D ν g hD hν hg ψ hψ (effA A) (s : ℝ)) +
          ‖excessImL2 D ν g hD hν hg ψ hψ (effA A) (s : ℝ)‖ ^ 2) +
        (‖eqReL2 D hD φ hφ hφ2 (effA A) (effA_pos A) (t : ℝ)‖ ^ 2 +
          2 * inner ℝ (eqReL2 D hD φ hφ hφ2 (effA A) (effA_pos A) (t : ℝ))
            (eqReL2 D hD ψ hψ hψ2 (effA A) (effA_pos A) (s : ℝ)) +
          ‖eqReL2 D hD ψ hψ hψ2 (effA A) (effA_pos A) (s : ℝ)‖ ^ 2) +
        (‖eqImL2 D hD φ hφ hφ2 (effA A) (effA_pos A) (t : ℝ)‖ ^ 2 +
          2 * inner ℝ (eqImL2 D hD φ hφ hφ2 (effA A) (effA_pos A) (t : ℝ))
            (eqImL2 D hD ψ hψ hψ2 (effA A) (effA_pos A) (s : ℝ)) +
          ‖eqImL2 D hD ψ hψ hψ2 (effA A) (effA_pos A) (s : ℝ)‖ ^ 2)) -
        (‖excessReL2 D ν g hD hν hg φ hφ (effA A) (t : ℝ)‖ ^ 2 +
          ‖excessImL2 D ν g hD hν hg φ hφ (effA A) (t : ℝ)‖ ^ 2 +
          ‖eqReL2 D hD φ hφ hφ2 (effA A) (effA_pos A) (t : ℝ)‖ ^ 2 +
          ‖eqImL2 D hD φ hφ hφ2 (effA A) (effA_pos A) (t : ℝ)‖ ^ 2) -
        (‖excessReL2 D ν g hD hν hg ψ hψ (effA A) (s : ℝ)‖ ^ 2 +
          ‖excessImL2 D ν g hD hν hg ψ hψ (effA A) (s : ℝ)‖ ^ 2 +
          ‖eqReL2 D hD ψ hψ hψ2 (effA A) (effA_pos A) (s : ℝ)‖ ^ 2 +
          ‖eqImL2 D hD ψ hψ hψ2 (effA A) (effA_pos A) (s : ℝ)‖ ^ 2)) =
      (inner ℝ (excessReL2 D ν g hD hν hg φ hφ (effA A) (t : ℝ))
          (excessReL2 D ν g hD hν hg ψ hψ (effA A) (s : ℝ)) +
       inner ℝ (excessImL2 D ν g hD hν hg φ hφ (effA A) (t : ℝ))
          (excessImL2 D ν g hD hν hg ψ hψ (effA A) (s : ℝ))) +
      (inner ℝ (eqReL2 D hD φ hφ hφ2 (effA A) (effA_pos A) (t : ℝ))
          (eqReL2 D hD ψ hψ hψ2 (effA A) (effA_pos A) (s : ℝ)) +
       inner ℝ (eqImL2 D hD φ hφ hφ2 (effA A) (effA_pos A) (t : ℝ))
          (eqImL2 D hD ψ hψ hψ2 (effA A) (effA_pos A) (s : ℝ))) := by ring
  change (1 / 2 : ℝ) * _ = _
  rw [hPol, excess_inner_sum_eq hD hν hg φ ψ hφ hψ (effA_pos A) t.2.1 s.2.1,
    eq_inner_sum_eq hD φ ψ hφ hψ hφ2 hψ2 (effA_pos A) (t : ℝ) (s : ℝ),
    effA_eq_self hA]
  ring

/-- Variance of `X_A(t, j)` for `A > 0` and `t ∈ [0, T₀]`: it is
`A^{-1/2} (eqVarianceFourier + excessVarianceFourier)`, with the excess variance at the time `A t`. -/
lemma bulkCoupledParabolicField_finiteScaleDiag
    {D ν : ℝ} {g : Vec3} (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0)
    (L : List (Vec3 → ℝ)) (hL : BulkProbeListAdmissible L)
    {T₀ : ℝ} (hT₀ : 0 < T₀) {A : ℝ} (hA : 0 < A) (j : Fin L.length) (t : Set.Icc (0 : ℝ) T₀) :
    (∫ ω, (bulkCoupledParabolicField D ν g hD hν hg L hL T₀ A ω t j) ^ 2 ∂gaussSeqLaw) =
      A ^ (-((1 : ℝ) / 2)) *
        (eqVarianceFourier (fun k => ‖fourierTransform3D (L.get j) k‖ ^ 2) +
         excessVarianceFourier D ν g (fun k => ‖fourierTransform3D (L.get j) k‖ ^ 2) (A * (t : ℝ))) := by
  have hCov := (bulkCoupledParabolicField_finiteScaleCov hD hν hg L hL hT₀ hA j j t t).2
  have hSq : (fun ω => (bulkCoupledParabolicField D ν g hD hν hg L hL T₀ A ω t j) ^ 2) =
      fun ω => bulkCoupledParabolicField D ν g hD hν hg L hL T₀ A ω t j *
        bulkCoupledParabolicField D ν g hD hν hg L hL T₀ A ω t j := by funext ω; ring
  rw [hSq, hCov]
  have hReSelf : (fun k : Vec3 =>
      (fourierTransform3D (L.get j) k * starRingEnd ℂ (fourierTransform3D (L.get j) k)).re) =
      fun k => ‖fourierTransform3D (L.get j) k‖ ^ 2 := by
    funext k; rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hReSelf]
  congr 1; congr 1
  unfold eqCrossCovFourier eqVarianceFourier integral3D
  simp [sub_self, abs_zero, mul_zero, neg_zero, Real.exp_zero, mul_one]

/-- Variance of `X_A(0, j)` for `A > 0`: it is `A^{-1/2} eqVarianceFourier`. -/
lemma bulkCoupledParabolicField_zero_var
    {D ν : ℝ} {g : Vec3} (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0)
    (L : List (Vec3 → ℝ)) (hL : BulkProbeListAdmissible L)
    {T₀ : ℝ} (hT₀ : 0 < T₀) {A : ℝ} (hA : 0 < A) (j : Fin L.length) :
    (∫ ω, (bulkCoupledParabolicField D ν g hD hν hg L hL T₀ A ω ⟨0, ⟨le_rfl, hT₀.le⟩⟩ j) ^ 2
      ∂gaussSeqLaw) =
      A ^ (-((1 : ℝ) / 2)) *
        eqVarianceFourier (fun k => ‖fourierTransform3D (L.get j) k‖ ^ 2) := by
  rw [bulkCoupledParabolicField_finiteScaleDiag hD hν hg L hL hT₀ hA j ⟨0, ⟨le_rfl, hT₀.le⟩⟩]
  simp only [mul_zero]
  have hEx0 : excessVarianceFourier D ν g (fun k => ‖fourierTransform3D (L.get j) k‖ ^ 2) 0 = 0 := by
    unfold excessVarianceFourier transientExcessSpectrum transientExcessKernel integral3D
    have hZero : ∀ k : Vec3,
        (∫ r in Set.Icc (0 : ℝ) 0, ∫ r' in Set.Icc (0 : ℝ) 0,
          Real.exp (-(D * normSq3 k * (r + r') + ν * normSq3 k * |(0 - r) - (0 - r')|))) = 0 := by
      intro k
      rw [Set.Icc_self, Measure.restrict_singleton, Real.volume_singleton, zero_smul, integral_zero_measure]
    simp
  rw [hEx0, add_zero]

/-- Second moment of the error `E_A(t, j) := X_A(t, j) + (∫ φ_j) R(t)` for every real `A`, written with the scale `effA A`. -/
lemma bulkCoupledParabolicField_err_moments
    {D ν : ℝ} {g : Vec3} (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0)
    (L : List (Vec3 → ℝ)) (hL : BulkProbeListAdmissible L)
    {T₀ : ℝ} (hT₀ : 0 < T₀) (A : ℝ) (j : Fin L.length) (t : Set.Icc (0 : ℝ) T₀) :
    let φ := L.get j
    let hφ := (hL φ (List.get_mem L j)).1
    let m : ℝ := ∫ x : Vec3, φ x
    Integrable (fun ω =>
      (bulkCoupledParabolicField D ν g hD hν hg L hL T₀ A ω t j +
        m * bulkCoupledCommonResponse D ν g hD hν hg T₀ ω t) ^ 2) gaussSeqLaw ∧
    (∫ ω, (bulkCoupledParabolicField D ν g hD hν hg L hL T₀ A ω t j +
        m * bulkCoupledCommonResponse D ν g hD hν hg T₀ ω t) ^ 2 ∂gaussSeqLaw) =
      (‖excessReL2 D ν g hD hν hg φ hφ (effA A) (t : ℝ) +
          m • bulkFeatureL2 D ν g hD hν hg (t : ℝ)‖ ^ 2 +
       ‖excessImL2 D ν g hD hν hg φ hφ (effA A) (t : ℝ)‖ ^ 2) +
      (effA A) ^ (-((1 : ℝ) / 2)) * eqVarianceFourier (fun k => ‖fourierTransform3D φ k‖ ^ 2) := by
  intro φ hφ m
  have hφ2 := (hL φ (List.get_mem L j)).2.1
  obtain ⟨v, hv, hLaw⟩ := bulkCoupledParabolicField_joint_linearComb_hasLaw
    hD hν hg L hL hT₀ A 1 1 (fun _ => t) (fun _ => j) (fun _ => 1) (fun _ => t) (fun _ => m)
  have hEq : (fun ω => (∑ _i : Fin 1, (1 : ℝ) * bulkCoupledParabolicField D ν g hD hν hg L hL T₀ A ω t j) +
      ∑ _k : Fin 1, m * bulkCoupledCommonResponse D ν g hD hν hg T₀ ω t) =
      fun ω => bulkCoupledParabolicField D ν g hD hν hg L hL T₀ A ω t j +
        m * bulkCoupledCommonResponse D ν g hD hν hg T₀ ω t := by funext ω; simp
  rw [hEq] at hLaw
  have hM := centered_gaussian_moments gaussSeqLaw hLaw
  refine ⟨hM.2.2.1, ?_⟩
  rw [hM.2.2.2, hv]
  simp only [Fin.sum_univ_one, one_smul]
  have hEqNorm : ‖eqReL2 D hD φ hφ hφ2 (effA A) (effA_pos A) (t : ℝ)‖ ^ 2 +
      ‖eqImL2 D hD φ hφ hφ2 (effA A) (effA_pos A) (t : ℝ)‖ ^ 2 =
      (effA A) ^ (-((1 : ℝ) / 2)) * eqVarianceFourier (fun k => ‖fourierTransform3D φ k‖ ^ 2) := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      eq_inner_sum_eq hD φ φ hφ hφ hφ2 hφ2 (effA_pos A) (t : ℝ) (t : ℝ)]
    congr 1
    unfold eqCrossCovFourier eqVarianceFourier integral3D
    have hReSelf : ∀ k : Vec3,
        (fourierTransform3D φ k * starRingEnd ℂ (fourierTransform3D φ k)).re =
          ‖fourierTransform3D φ k‖ ^ 2 := fun k => by
      rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    simp [hReSelf]
  linarith

/-- The error tends to zero in mean square: `E[(X_A(t, j) + (∫ φ_j) R(t))²] → 0` as `A → ∞`. -/
lemma bulkCoupledParabolicField_ptL2_tendsto
    {D ν : ℝ} {g : Vec3} (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0)
    (L : List (Vec3 → ℝ)) (hL : BulkProbeListAdmissible L)
    {T₀ : ℝ} (hT₀ : 0 < T₀) (j : Fin L.length) (t : Set.Icc (0 : ℝ) T₀) :
    Tendsto (fun A : ℝ =>
      ∫ ω, (bulkCoupledParabolicField D ν g hD hν hg L hL T₀ A ω t j +
        (∫ x : Vec3, L.get j x) * bulkCoupledCommonResponse D ν g hD hν hg T₀ ω t) ^ 2
        ∂gaussSeqLaw) atTop (𝓝 0) := by
  let φ := L.get j
  have hφ := (hL φ (List.get_mem L j)).1
  have hLim1 := excess_err_norm_sq_tendsto_zero hD hν hg φ hφ t.2.1
  have hLim2 : Tendsto (fun A : ℝ =>
      A ^ (-((1 : ℝ) / 2)) * eqVarianceFourier (fun k => ‖fourierTransform3D φ k‖ ^ 2)) atTop (𝓝 0) := by
    simpa [zero_mul] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).mul_const
      (eqVarianceFourier (fun k => ‖fourierTransform3D φ k‖ ^ 2))
  have hSum := hLim1.add hLim2
  rw [add_zero] at hSum
  refine hSum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with A hA
  rw [(bulkCoupledParabolicField_err_moments hD hν hg L hL hT₀ A j t).2, effA_eq_self hA]

/-- The increments of `X_A(t, j) + (∫ φ_j) R(t)` in `t` are centered Gaussian with variance at most `C² √|t - s|`. The constant
does not depend on `A`. -/
lemma bulkCoupledParabolicField_err_inc_hasLaw
    {D ν : ℝ} {g : Vec3} (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0)
    (L : List (Vec3 → ℝ)) (hL : BulkProbeListAdmissible L)
    {T₀ : ℝ} (hT₀ : 0 < T₀) :
    ∃ C_inc : ℝ, 0 < C_inc ∧ ∀ (A : ℝ) (j : Fin L.length) (s t : Set.Icc (0 : ℝ) T₀),
      ∃ v : NNReal,
        (v : ℝ) ≤ C_inc ^ 2 * Real.sqrt |(t : ℝ) - (s : ℝ)| ∧
        HasLaw (fun ω =>
          (bulkCoupledParabolicField D ν g hD hν hg L hL T₀ A ω t j +
            (∫ x : Vec3, L.get j x) * bulkCoupledCommonResponse D ν g hD hν hg T₀ ω t) -
          (bulkCoupledParabolicField D ν g hD hν hg L hL T₀ A ω s j +
            (∫ x : Vec3, L.get j x) * bulkCoupledCommonResponse D ν g hD hν hg T₀ ω s))
          (gaussianReal 0 v) gaussSeqLaw := by
  have hExEach : ∀ j : Fin L.length, ∃ C_j : ℝ, 0 < C_j ∧
      ∀ (A t s : ℝ), 0 ≤ t → 0 ≤ s →
        ‖(excessReL2 D ν g hD hν hg (L.get j) (hL (L.get j) (List.get_mem L j)).1 A t +
            (∫ x : Vec3, L.get j x) • bulkFeatureL2 D ν g hD hν hg t) -
          (excessReL2 D ν g hD hν hg (L.get j) (hL (L.get j) (List.get_mem L j)).1 A s +
            (∫ x : Vec3, L.get j x) • bulkFeatureL2 D ν g hD hν hg s)‖ ^ 2 +
        ‖excessImL2 D ν g hD hν hg (L.get j) (hL (L.get j) (List.get_mem L j)).1 A t -
          excessImL2 D ν g hD hν hg (L.get j) (hL (L.get j) (List.get_mem L j)).1 A s‖ ^ 2 ≤
          C_j * Real.sqrt |t - s| := fun j => by
    obtain ⟨C_ex, hCex, hB⟩ := excess_and_err_inc_bound hD hν hg (L.get j) (hL (L.get j) (List.get_mem L j)).1
    exact ⟨4 * C_ex, by positivity, fun A t s ht hs => (hB A t s ht hs).2⟩
  choose C_exJ hCexJ_pos hCexJ_bd using hExEach
  let C_eqJ : Fin L.length → ℝ := fun j =>
    2 * (1 / thermalHeatCapacity) * (2 * Real.pi) ^ (-(3 : ℝ)) * Real.sqrt D *
      ∫ k : Vec3, Real.sqrt (normSq3 k) * ‖fourierTransform3D (L.get j) k‖ ^ 2
  have hc_pos : 0 < thermalHeatCapacity := by unfold thermalHeatCapacity; norm_num
  have hCeqJ_nn : ∀ j : Fin L.length, 0 ≤ C_eqJ j := fun j =>
    mul_nonneg (by positivity) (integral_nonneg fun _ => mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))
  set M_tot : ℝ := 1 + ∑ j : Fin L.length, (C_exJ j + C_eqJ j)
  have hM_pos : 0 < M_tot := by
    have hsum : 0 ≤ ∑ j : Fin L.length, (C_exJ j + C_eqJ j) :=
      Finset.sum_nonneg fun j _ => add_nonneg (hCexJ_pos j).le (hCeqJ_nn j)
    linarith
  refine ⟨Real.sqrt M_tot, Real.sqrt_pos.mpr hM_pos, fun A j s t => ?_⟩
  set m : ℝ := ∫ x : Vec3, L.get j x
  obtain ⟨v, hv, hLaw⟩ := bulkCoupledParabolicField_joint_linearComb_hasLaw
    hD hν hg L hL hT₀ A 2 2 ![t, s] ![j, j] ![1, -1] ![t, s] ![m, -m]
  have hEq : (fun ω =>
      (∑ i : Fin 2, (![1, -1] : Fin 2 → ℝ) i *
        bulkCoupledParabolicField D ν g hD hν hg L hL T₀ A ω ((![t, s] : Fin 2 → _) i) ((![j, j] : Fin 2 → _) i)) +
      (∑ k : Fin 2, (![m, -m] : Fin 2 → ℝ) k *
        bulkCoupledCommonResponse D ν g hD hν hg T₀ ω ((![t, s] : Fin 2 → _) k))) =
      fun ω =>
        (bulkCoupledParabolicField D ν g hD hν hg L hL T₀ A ω t j +
          m * bulkCoupledCommonResponse D ν g hD hν hg T₀ ω t) -
        (bulkCoupledParabolicField D ν g hD hν hg L hL T₀ A ω s j +
          m * bulkCoupledCommonResponse D ν g hD hν hg T₀ ω s) := by
    funext ω; simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  rw [hEq] at hLaw
  refine ⟨v, ?_, hLaw⟩
  rw [Real.sq_sqrt hM_pos.le, hv]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, neg_smul,
    ← sub_eq_add_neg]
  have hV0Eq : (excessReL2 D ν g hD hν hg (L.get j) (hL (L.get j) (List.get_mem L j)).1 (effA A) (t : ℝ) -
      excessReL2 D ν g hD hν hg (L.get j) (hL (L.get j) (List.get_mem L j)).1 (effA A) (s : ℝ)) +
      (m • bulkFeatureL2 D ν g hD hν hg (t : ℝ) - m • bulkFeatureL2 D ν g hD hν hg (s : ℝ)) =
      (excessReL2 D ν g hD hν hg (L.get j) (hL (L.get j) (List.get_mem L j)).1 (effA A) (t : ℝ) +
        m • bulkFeatureL2 D ν g hD hν hg (t : ℝ)) -
      (excessReL2 D ν g hD hν hg (L.get j) (hL (L.get j) (List.get_mem L j)).1 (effA A) (s : ℝ) +
        m • bulkFeatureL2 D ν g hD hν hg (s : ℝ)) := by abel
  rw [hV0Eq]
  have h1 := hCexJ_bd j (effA A) (t : ℝ) (s : ℝ) t.2.1 s.2.1
  have h2 := eq_inc_bound hD (L.get j)
    (hL (L.get j) (List.get_mem L j)).1
    (hL (L.get j) (List.get_mem L j)).2.1
    (hL (L.get j) (List.get_mem L j)).2.2 (effA_pos A) (t : ℝ) (s : ℝ)
  have hLeM : C_exJ j + C_eqJ j ≤ M_tot := by
    have hSingle := Finset.single_le_sum (f := fun i : Fin L.length => C_exJ i + C_eqJ i)
      (fun i _ => add_nonneg (hCexJ_pos i).le (hCeqJ_nn i)) (Finset.mem_univ j)
    linarith
  have hTot : (C_exJ j + C_eqJ j) * Real.sqrt |(t : ℝ) - (s : ℝ)| ≤
      M_tot * Real.sqrt |(t : ℝ) - (s : ℝ)| :=
    mul_le_mul_of_nonneg_right hLeM (Real.sqrt_nonneg _)
  linarith

/-- The eighth moment of these increments is at most `C₈ |t - s|²`, with a constant that does not depend on `A`. This follows from
`gaussianReal_eighth_moment_bound`. -/
lemma bulkCoupledParabolicField_mom8
    {D ν : ℝ} {g : Vec3} (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0)
    (L : List (Vec3 → ℝ)) (hL : BulkProbeListAdmissible L)
    {T₀ : ℝ} (hT₀ : 0 < T₀) :
    ∃ C₈ : ℝ, 0 ≤ C₈ ∧ ∀ (A : ℝ) (j : Fin L.length) (s t : Set.Icc (0 : ℝ) T₀),
      Integrable (fun ω =>
        ((bulkCoupledParabolicField D ν g hD hν hg L hL T₀ A ω t j +
          (∫ x : Vec3, L.get j x) * bulkCoupledCommonResponse D ν g hD hν hg T₀ ω t) -
         (bulkCoupledParabolicField D ν g hD hν hg L hL T₀ A ω s j +
          (∫ x : Vec3, L.get j x) * bulkCoupledCommonResponse D ν g hD hν hg T₀ ω s)) ^ 8)
        gaussSeqLaw ∧
      (∫ ω,
        ((bulkCoupledParabolicField D ν g hD hν hg L hL T₀ A ω t j +
          (∫ x : Vec3, L.get j x) * bulkCoupledCommonResponse D ν g hD hν hg T₀ ω t) -
         (bulkCoupledParabolicField D ν g hD hν hg L hL T₀ A ω s j +
          (∫ x : Vec3, L.get j x) * bulkCoupledCommonResponse D ν g hD hν hg T₀ ω s)) ^ 8
        ∂gaussSeqLaw) ≤ C₈ * |(t : ℝ) - (s : ℝ)| ^ 2 := by
  obtain ⟨C_inc, hCinc, hGI⟩ := bulkCoupledParabolicField_err_inc_hasLaw hD hν hg L hL hT₀
  set C₈ : ℝ := 2 * (8 : ℝ) ^ 8 * Real.exp (1 / 2 : ℝ) * C_inc ^ 8
  refine ⟨C₈, by positivity, fun A j s t => ?_⟩
  obtain ⟨v, hv, hLaw⟩ := hGI A j s t
  rcases eq_or_lt_of_le (abs_nonneg ((t : ℝ) - (s : ℝ))) with h0 | hpos
  · have hEqts : t = s := by
      ext; exact sub_eq_zero.mp (abs_eq_zero.mp h0.symm)
    subst hEqts
    simp only [sub_self, zero_pow (by norm_num : 8 ≠ 0), abs_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero]
    exact ⟨integrable_zero _ _ _, by simp⟩
  · set σ : ℝ := C_inc * |(t : ℝ) - (s : ℝ)| ^ ((1 : ℝ) / 4)
    have hσ_pos : 0 < σ := by positivity
    have hσ_sq : σ ^ 2 = C_inc ^ 2 * Real.sqrt |(t : ℝ) - (s : ℝ)| := by
      dsimp only [σ]
      rw [mul_pow, ← Real.rpow_natCast (_ ^ _) 2, ← Real.rpow_mul hpos.le, Real.sqrt_eq_rpow]
      congr 2; norm_num
    have hσ_8 : σ ^ 8 = C_inc ^ 8 * |(t : ℝ) - (s : ℝ)| ^ 2 := by
      dsimp only [σ]
      rw [mul_pow, ← Real.rpow_natCast (_ ^ _) 8, ← Real.rpow_mul hpos.le]
      congr 1; norm_num
    have hM8 := gaussianReal_eighth_moment_bound gaussSeqLaw hσ_pos (hv.trans_eq hσ_sq.symm) _ hLaw
    refine ⟨hM8.1, ?_⟩
    rw [hσ_8] at hM8
    linarith [hM8.2, show 2 * (8 : ℝ) ^ 8 * Real.exp (1 / 2 : ℝ) * (C_inc ^ 8 * |(t : ℝ) - (s : ℝ)| ^ 2) =
      C₈ * |(t : ℝ) - (s : ℝ)| ^ 2 by dsimp [C₈]; ring]

/-! ### Plancherel's formula for `p_a * φ_A - m p_a`, and the bound of the error by the heat flow -/

private lemma integrable_exp_neg_const_normSq3 {c : ℝ} (hc : 0 < c) :
    Integrable (fun k : Vec3 => Real.exp (-(c * normSq3 k))) volume := by
  let fn : Fin 3 → ℝ → ℝ := fun _ u => Real.exp (-(c * u ^ 2))
  have hEq : (fun k : Vec3 => Real.exp (-(c * normSq3 k))) = fun k => ∏ i : Fin 3, fn i (k i) := by
    funext k; dsimp only [fn]
    rw [normSq3_eq_sum_fs, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
  rw [hEq]
  have h1D : Integrable (fun u : ℝ => Real.exp (-(c * u ^ 2))) volume := by
    simpa [neg_mul] using integrable_exp_neg_mul_sq hc
  exact Integrable.fintype_prod fun _ => h1D

/-- Fourier transform of `φ_A = phiRescaled3D A φ`: `(φ_A)^∧(k) = φ̂(A^{-1/2} k)` for `A > 0`. -/
lemma fourierTransform3D_phiRescaled3D {A : ℝ} (hA : 0 < A) (φ : Vec3 → ℝ) (k : Vec3) :
    fourierTransform3D (phiRescaled3D A φ) k =
      fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • k) := by
  unfold fourierTransform3D phiRescaled3D
  have hSqrtPos : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
  have hCh := Measure.integral_comp_smul (volume : Measure Vec3)
    (fun y : Vec3 => Complex.exp (-(Complex.I * (dot3 (A ^ (-((1 : ℝ) / 2)) • k) y : ℂ))) * (φ y : ℂ))
    (Real.sqrt A)
  simp only [Module.finrank_fin_fun, abs_inv, abs_pow, abs_of_pos hSqrtPos, Complex.real_smul] at hCh
  have hDotEq : ∀ x : Vec3, dot3 (A ^ (-((1 : ℝ) / 2)) • k) (Real.sqrt A • x) = dot3 k x := fun x => by
    unfold dot3
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    have hcancel : A ^ (-((1 : ℝ) / 2)) * Real.sqrt A = 1 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hA]; norm_num
    calc A ^ (-((1 : ℝ) / 2)) * k i * (Real.sqrt A * x i)
        = (A ^ (-((1 : ℝ) / 2)) * Real.sqrt A) * (k i * x i) := by ring
      _ = k i * x i := by rw [hcancel, one_mul]
  have hScale : ((A ^ ((3 : ℝ) / 2) : ℝ) : ℂ) * (((Real.sqrt A) ^ 3)⁻¹ : ℝ) = 1 := by
    rw [← Complex.ofReal_mul]
    have hReal : A ^ ((3 : ℝ) / 2) * ((Real.sqrt A) ^ 3)⁻¹ = 1 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (A ^ ((1 : ℝ) / 2)) 3, ← Real.rpow_mul hA.le,
        show ((1 : ℝ) / 2) * (3 : ℕ) = (3 : ℝ) / 2 by norm_num]
      exact mul_inv_cancel₀ (Real.rpow_pos_of_pos hA _).ne'
    rw [hReal, Complex.ofReal_one]
  have hsmul : ∀ x : Vec3, smul3 (Real.sqrt A) x = Real.sqrt A • x := fun _ => rfl
  simp_rw [hsmul]
  have hPull : (∫ x : Vec3, Complex.exp (-(Complex.I * (dot3 k x : ℂ))) *
      ((A ^ ((3 : ℝ) / 2) * φ (Real.sqrt A • x) : ℝ) : ℂ)) =
      ((A ^ ((3 : ℝ) / 2) : ℝ) : ℂ) *
        ∫ x : Vec3, Complex.exp (-(Complex.I * (dot3 (A ^ (-((1 : ℝ) / 2)) • k) (Real.sqrt A • x) : ℂ))) *
          (φ (Real.sqrt A • x) : ℂ) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [hDotEq x]; push_cast; ring
  rw [hPull, hCh, ← mul_assoc, hScale, one_mul]

/-- Plancherel's formula for `p_a * φ_A - m p_a` with `m = ∫ φ`, for `a > 0`, `A > 0` and `φ ∈ L¹(ℝ³)`:
`∫ (p_a * φ_A - m p_a)² = (2π)^{-3} ∫ ‖φ̂(A^{-1/2} k) - m‖² e^{-2 a |k|²} dk`. -/
lemma heatConv3D_rescaled_sub_heatKernel_L2_eq_fourier
    {a A : ℝ} (ha : 0 < a) (hA : 0 < A) (φ : Vec3 → ℝ) (hφ : Integrable φ volume) :
    (∫ x : Vec3, (heatConv3D a (phiRescaled3D A φ) x - (∫ z : Vec3, φ z) * heatKernel3D a x) ^ 2) =
      (2 * Real.pi) ^ (-(3 : ℝ)) *
        ∫ k : Vec3,
          ‖fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • k) - ((∫ z : Vec3, φ z : ℝ) : ℂ)‖ ^ 2 *
          Real.exp (-(2 * a * normSq3 k)) := by
  set m : ℝ := ∫ z : Vec3, φ z
  set φA : Vec3 → ℝ := phiRescaled3D A φ
  have h2a : 0 < 2 * a := by positivity
  have hSqrtPos : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
  have hφA_int : Integrable φA volume := by
    unfold φA phiRescaled3D
    have hsmul : (fun x : Vec3 => A ^ ((3 : ℝ) / 2) * φ (smul3 (Real.sqrt A) x)) =
        fun x => A ^ ((3 : ℝ) / 2) * φ (Real.sqrt A • x) := rfl
    rw [hsmul]
    exact (hφ.comp_smul hSqrtPos.ne').const_mul _
  -- First term: ∫ (p_a * φ_A)², by heatConv3D_L2_eq_fourier_plancherel
  have hT1 := heatConv3D_L2_eq_fourier_plancherel ha φA hφA_int
  have hFT_φA : ∀ k : Vec3, fourierTransform3D φA k = fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • k) :=
    fourierTransform3D_phiRescaled3D hA φ
  -- Third term: ∫ p_a(x)² = p_{2a}(0) = (2π)^{-3} ∫ exp(-2a|k|²) dk
  have hT3_ker := heatKernel3D_inner_shift ha (0 : Vec3)
  have hT3_int : Integrable (fun x : Vec3 => (heatKernel3D a x) ^ 2) volume := by
    simpa [sub_zero, sq] using hT3_ker.1
  have hGauss3D : Integrable (fun k : Vec3 => Real.exp (-(2 * a * normSq3 k))) volume :=
    integrable_exp_neg_const_normSq3 h2a
  have hT3_val : (∫ x : Vec3, (heatKernel3D a x) ^ 2) =
      (2 * Real.pi) ^ (-(3 : ℝ)) * ∫ k : Vec3, Real.exp (-(2 * a * normSq3 k)) := by
    have h1 : (∫ x : Vec3, (heatKernel3D a x) ^ 2) = heatKernel3D (2 * a) 0 := by
      have h := hT3_ker.2
      simp only [sub_zero] at h
      have hSqEq : (fun x : Vec3 => (heatKernel3D a x) ^ 2) =
          fun x => heatKernel3D a x * heatKernel3D a x := by funext x; ring
      rw [hSqEq, h]
      unfold heatKernel3D
      simp only [show normSq3 (0 : Vec3) = 0 by unfold normSq3 dot3; simp,
        show 4 * Real.pi * (2 * a) = 8 * Real.pi * a by ring,
        show 4 * (2 * a) = 8 * a by ring, neg_zero, zero_div, Real.exp_zero, mul_one]
    rw [h1]
    have hInv := heatKernel3D_eq_fourier_inversion h2a (0 : Vec3)
    have hdot0 : ∀ k : Vec3, dot3 k 0 = 0 := fun k => by unfold dot3; simp
    simp_rw [hdot0, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one] at hInv
    have hOfR := ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM hGauss3D
    simp only [Complex.ofRealCLM_apply] at hOfR
    rw [hOfR, ← Complex.ofReal_mul] at hInv
    exact Complex.ofReal_injective hInv
  -- Second term: ∫ (p_a * φ_A)(x) p_a(x) dx = ∫ φ_A(y) p_{2a}(y) dy = (2π)^{-3} ∫ Re(φ̂_A(k)) e^{-2a|k|²} dk
  have hKerCont : Continuous (heatKernel3D a) := by
    unfold heatKernel3D
    exact continuous_const.mul (Real.continuous_exp.comp (normSq3_continuous_fs.neg.div_const _))
  have hKerNN : ∀ u : Vec3, 0 ≤ heatKernel3D a u := fun u => by unfold heatKernel3D; positivity
  have hKer2NN : ∀ u : Vec3, 0 ≤ heatKernel3D (2 * a) u := fun u => by unfold heatKernel3D; positivity
  have hKer2Le : ∀ u : Vec3, heatKernel3D (2 * a) u ≤ (4 * Real.pi * (2 * a)) ^ (-((3 : ℝ) / 2)) := fun u => by
    unfold heatKernel3D
    have hexp : Real.exp (-normSq3 u / (4 * (2 * a))) ≤ 1 := by
      rw [neg_div]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (normSq3_nonneg_fs u) (by positivity)))
    nlinarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 4 * Real.pi * (2 * a)) (-((3 : ℝ) / 2))]
  have hOverlap : ∀ y : Vec3,
      Integrable (fun x : Vec3 => heatKernel3D a (sub3 x y) * heatKernel3D a x) volume ∧
      (∫ x : Vec3, heatKernel3D a (sub3 x y) * heatKernel3D a x) = heatKernel3D (2 * a) y := by
    intro y
    have hsh := heatKernel3D_inner_shift ha y
    refine ⟨hsh.1, ?_⟩
    change (∫ x : Vec3, heatKernel3D a (x - y) * heatKernel3D a x) = heatKernel3D (2 * a) y
    rw [hsh.2]
    unfold heatKernel3D
    rw [show 4 * Real.pi * (2 * a) = 8 * Real.pi * a by ring, show 4 * (2 * a) = 8 * a by ring]
  let G : Vec3 × Vec3 → ℝ := fun p => heatKernel3D a (sub3 p.1 p.2) * φA p.2 * heatKernel3D a p.1
  have hG_meas : AEStronglyMeasurable G (volume.prod volume) := by
    have hm1 : AEStronglyMeasurable (fun p : Vec3 × Vec3 => heatKernel3D a (sub3 p.1 p.2)) (volume.prod volume) :=
      (hKerCont.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
    have hm2 : AEStronglyMeasurable (fun p : Vec3 × Vec3 => φA p.2) (volume.prod volume) :=
      hφA_int.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    have hm3 : AEStronglyMeasurable (fun p : Vec3 × Vec3 => heatKernel3D a p.1) (volume.prod volume) :=
      (hKerCont.comp continuous_fst).aestronglyMeasurable
    exact (hm1.mul hm2).mul hm3
  have hG_int : Integrable G (volume.prod volume) := by
    rw [integrable_prod_iff' hG_meas]
    refine ⟨ae_of_all _ fun y => ?_, ?_⟩
    · have hEq : (fun x : Vec3 => G (x, y)) =
          fun x => φA y * (heatKernel3D a (sub3 x y) * heatKernel3D a x) := by
        funext x; dsimp [G]; ring
      rw [hEq]; exact (hOverlap y).1.const_mul _
    · have hOuter : (fun y : Vec3 => ∫ x : Vec3, ‖G (x, y)‖) =
          fun y => |φA y| * heatKernel3D (2 * a) y := by
        funext y
        have hEq : (fun x : Vec3 => ‖G (x, y)‖) =
            fun x => |φA y| * (heatKernel3D a (sub3 x y) * heatKernel3D a x) := by
          funext x; dsimp [G]
          rw [abs_mul, abs_mul, abs_of_nonneg (hKerNN _), abs_of_nonneg (hKerNN _)]
          ring
        rw [hEq, integral_const_mul, (hOverlap y).2]
      rw [hOuter]
      refine (hφA_int.norm.const_mul ((4 * Real.pi * (2 * a)) ^ (-((3 : ℝ) / 2)))).mono'
        (hφA_int.norm.aestronglyMeasurable.mul
          (by unfold heatKernel3D
              exact (continuous_const.mul (Real.continuous_exp.comp
                (normSq3_continuous_fs.neg.div_const _))).aestronglyMeasurable))
        (ae_of_all _ fun y => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (hKer2NN y)), Real.norm_eq_abs]
      calc |φA y| * heatKernel3D (2 * a) y
          ≤ |φA y| * (4 * Real.pi * (2 * a)) ^ (-((3 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left (hKer2Le y) (abs_nonneg _)
        _ = (4 * Real.pi * (2 * a)) ^ (-((3 : ℝ) / 2)) * |φA y| := mul_comm _ _
  have hT2_int : Integrable (fun x : Vec3 => heatConv3D a φA x * heatKernel3D a x) volume := by
    have hL := hG_int.integral_prod_left
    refine hL.congr (ae_of_all _ fun x => ?_)
    dsimp [G, heatConv3D]; rw [integral_mul_const]
  have hT2_val : (∫ x : Vec3, heatConv3D a φA x * heatKernel3D a x) =
      (2 * Real.pi) ^ (-(3 : ℝ)) *
        ∫ k : Vec3, (fourierTransform3D φA k).re * Real.exp (-(2 * a * normSq3 k)) := by
    have hStep1 : (∫ x : Vec3, heatConv3D a φA x * heatKernel3D a x) =
        ∫ y : Vec3, φA y * heatKernel3D (2 * a) y := by
      have hL : (∫ x : Vec3, heatConv3D a φA x * heatKernel3D a x) = ∫ x : Vec3, ∫ y : Vec3, G (x, y) := by
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        dsimp [G, heatConv3D]; rw [integral_mul_const]
      rw [hL, MeasureTheory.integral_integral_swap hG_int]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only
      have hEq : (fun x : Vec3 => G (x, y)) =
          fun x => φA y * (heatKernel3D a (sub3 x y) * heatKernel3D a x) := by
        funext x; dsimp [G]; ring
      rw [hEq, integral_const_mul, (hOverlap y).2]
    rw [hStep1]
    -- Substitute Fourier inversion for heatKernel3D (2 * a) y and swap integrals via Fubini on ℂ
    let H : Vec3 × Vec3 → ℂ := fun p =>
      (φA p.1 : ℂ) * ((Real.exp (-(2 * a * normSq3 p.2)) : ℂ) *
        Complex.exp (-(Complex.I * (dot3 p.2 p.1 : ℂ))))
    have hH_meas : AEStronglyMeasurable H (volume.prod volume) := by
      have hdot : Continuous (fun p : Vec3 × Vec3 => dot3 p.2 p.1) := by
        unfold dot3; simp only [Fin.sum_univ_three]; fun_prop
      exact (Complex.continuous_ofReal.comp_aestronglyMeasurable
        (hφA_int.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)).mul
        ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
          ((continuous_const.mul (normSq3_continuous_fs.comp continuous_snd)).neg))).aestronglyMeasurable.mul
          (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hdot)).neg).aestronglyMeasurable)
    have hH_int : Integrable H (volume.prod volume) := by
      have hDom : Integrable (fun p : Vec3 × Vec3 => |φA p.1| * Real.exp (-(2 * a * normSq3 p.2)))
          (volume.prod volume) := hφA_int.norm.mul_prod hGauss3D
      refine hDom.mono' hH_meas (ae_of_all _ fun p => ?_)
      dsimp [H]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        show -(Complex.I * (dot3 p.2 p.1 : ℂ)) = ((-dot3 p.2 p.1 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hφA_ker2_int : Integrable (fun y : Vec3 => φA y * heatKernel3D (2 * a) y) volume := by
      refine (hφA_int.norm.const_mul ((4 * Real.pi * (2 * a)) ^ (-((3 : ℝ) / 2)))).mono'
        (hφA_int.aestronglyMeasurable.mul
          (by unfold heatKernel3D
              exact (continuous_const.mul (Real.continuous_exp.comp
                (normSq3_continuous_fs.neg.div_const _))).aestronglyMeasurable))
        (ae_of_all _ fun y => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hKer2NN y), Real.norm_eq_abs]
      calc |φA y| * heatKernel3D (2 * a) y
          ≤ |φA y| * (4 * Real.pi * (2 * a)) ^ (-((3 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left (hKer2Le y) (abs_nonneg _)
        _ = (4 * Real.pi * (2 * a)) ^ (-((3 : ℝ) / 2)) * |φA y| := mul_comm _ _
    have hCeq : (((∫ y : Vec3, φA y * heatKernel3D (2 * a) y : ℝ) : ℂ)) =
        (((2 * Real.pi) ^ (-(3 : ℝ)) : ℝ) : ℂ) *
          ∫ k : Vec3, fourierTransform3D φA k * (Real.exp (-(2 * a * normSq3 k)) : ℂ) := by
      have hOfR := ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM hφA_ker2_int
      simp only [Complex.ofRealCLM_apply] at hOfR
      rw [← hOfR]
      have hSub : (∫ y : Vec3, ((φA y * heatKernel3D (2 * a) y : ℝ) : ℂ)) =
          (((2 * Real.pi) ^ (-(3 : ℝ)) : ℝ) : ℂ) * ∫ y : Vec3, ∫ k : Vec3, H (y, k) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        dsimp only
        rw [Complex.ofReal_mul, heatKernel3D_eq_fourier_inversion h2a y, ← mul_assoc,
          mul_comm (φA y : ℂ), mul_assoc, ← integral_const_mul]
      rw [hSub, MeasureTheory.integral_integral_swap hH_int]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun k => ?_)
      dsimp only
      unfold fourierTransform3D
      rw [← integral_mul_const]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp [H]; ring
    have hRe := congrArg Complex.re hCeq
    rw [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hRe
    have hIntC : Integrable (fun k : Vec3 =>
        fourierTransform3D φA k * (Real.exp (-(2 * a * normSq3 k)) : ℂ)) volume := by
      refine (hGauss3D.const_mul (∫ x : Vec3, |φA x|)).mono'
        (((fourierTransform3D_continuous_fs φA hφA_int).mul
          (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
            ((continuous_const.mul normSq3_continuous_fs).neg)))).aestronglyMeasurable)
        (ae_of_all _ fun k => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_right (fourierTransform3D_bound_fs φA k) (Real.exp_pos _).le
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hIntC] at hRe
    rw [hRe]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    change (fourierTransform3D φA k * (Real.exp (-(2 * a * normSq3 k)) : ℂ)).re = _
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  -- Combine the three terms
  have hExp : (fun x : Vec3 => (heatConv3D a φA x - m * heatKernel3D a x) ^ 2) =
      fun x => ((heatConv3D a φA x) ^ 2 - (2 * m) * (heatConv3D a φA x * heatKernel3D a x)) +
        m ^ 2 * (heatKernel3D a x) ^ 2 := by funext x; ring
  have h12 : Integrable (fun x : Vec3 =>
      (heatConv3D a φA x) ^ 2 - (2 * m) * (heatConv3D a φA x * heatKernel3D a x)) volume :=
    hT1.1.sub (hT2_int.const_mul (2 * m))
  rw [hExp, integral_add h12 (hT3_int.const_mul (m ^ 2)),
    integral_sub hT1.1 (hT2_int.const_mul (2 * m)),
    integral_const_mul, integral_const_mul, hT1.2.2, hT2_val, hT3_val]
  have hReInt : Integrable (fun k : Vec3 =>
      (fourierTransform3D φA k).re * Real.exp (-(2 * a * normSq3 k))) volume := by
    refine (hGauss3D.const_mul (∫ x : Vec3, |φA x|)).mono'
      (((Complex.continuous_re.comp (fourierTransform3D_continuous_fs φA hφA_int)).mul
        (Real.continuous_exp.comp ((continuous_const.mul normSq3_continuous_fs).neg))).aestronglyMeasurable)
      (ae_of_all _ fun k => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right
      ((Complex.abs_re_le_norm _).trans (fourierTransform3D_bound_fs φA k)) (Real.exp_pos _).le
  have h12F : Integrable (fun k : Vec3 =>
      ‖fourierTransform3D φA k‖ ^ 2 * Real.exp (-(2 * a * normSq3 k)) -
      (2 * m) * ((fourierTransform3D φA k).re * Real.exp (-(2 * a * normSq3 k)))) volume :=
    hT1.2.1.sub (hReInt.const_mul (2 * m))
  have hCombF :
      (2 * Real.pi) ^ (-(3 : ℝ)) * (∫ k : Vec3, ‖fourierTransform3D φA k‖ ^ 2 * Real.exp (-(2 * a * normSq3 k))) -
      2 * m * ((2 * Real.pi) ^ (-(3 : ℝ)) * ∫ k : Vec3, (fourierTransform3D φA k).re * Real.exp (-(2 * a * normSq3 k))) +
      m ^ 2 * ((2 * Real.pi) ^ (-(3 : ℝ)) * ∫ k : Vec3, Real.exp (-(2 * a * normSq3 k))) =
      (2 * Real.pi) ^ (-(3 : ℝ)) *
        ((∫ k : Vec3, ‖fourierTransform3D φA k‖ ^ 2 * Real.exp (-(2 * a * normSq3 k))) -
         (∫ k : Vec3, (2 * m) * ((fourierTransform3D φA k).re * Real.exp (-(2 * a * normSq3 k)))) +
         (∫ k : Vec3, m ^ 2 * Real.exp (-(2 * a * normSq3 k)))) := by
    rw [integral_const_mul, integral_const_mul]; ring
  rw [hCombF, ← integral_sub hT1.2.1 (hReInt.const_mul (2 * m)),
    ← integral_add h12F (hGauss3D.const_mul (m ^ 2))]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  dsimp only
  rw [← hFT_φA k, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
  ring

/-- Cauchy-Schwarz inequality in `k` for weighted Fourier integrals of the heat kernel. -/
private lemma fourier_heat_cauchy_schwarz
    {D M : ℝ} (hD : 0 < D) (_hM : 0 ≤ M)
    (ψk : Vec3 → ℝ) (hψk_cont : Continuous ψk)
    (hψk_nn : ∀ k, 0 ≤ ψk k) (hψk_le : ∀ k, ψk k ≤ M)
    {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') :
    (2 * Real.pi) ^ (-(3 : ℝ)) *
      (∫ k : Vec3, ψk k * Real.exp (-(D * normSq3 k * (r + r')))) ≤
      Real.sqrt ((2 * Real.pi) ^ (-(3 : ℝ)) * ∫ k : Vec3, ψk k * Real.exp (-(2 * D * r * normSq3 k))) *
      Real.sqrt ((2 * Real.pi) ^ (-(3 : ℝ)) * ∫ k : Vec3, ψk k * Real.exp (-(2 * D * r' * normSq3 k))) := by
  have hIntA : Integrable (fun k : Vec3 => ψk k * Real.exp (-(2 * D * r * normSq3 k))) volume := by
    have hG := integrable_exp_neg_const_normSq3 (c := 2 * D * r) (by positivity)
    refine (hG.const_mul M).mono'
      ((hψk_cont.mul (Real.continuous_exp.comp ((continuous_const.mul normSq3_continuous_fs).neg))).aestronglyMeasurable)
      (ae_of_all _ fun k => by
        rw [Real.norm_of_nonneg (mul_nonneg (hψk_nn k) (Real.exp_pos _).le)]
        exact mul_le_mul_of_nonneg_right (hψk_le k) (Real.exp_pos _).le)
  have hIntB : Integrable (fun k : Vec3 => ψk k * Real.exp (-(2 * D * r' * normSq3 k))) volume := by
    have hG := integrable_exp_neg_const_normSq3 (c := 2 * D * r') (by positivity)
    refine (hG.const_mul M).mono'
      ((hψk_cont.mul (Real.continuous_exp.comp ((continuous_const.mul normSq3_continuous_fs).neg))).aestronglyMeasurable)
      (ae_of_all _ fun k => by
        rw [Real.norm_of_nonneg (mul_nonneg (hψk_nn k) (Real.exp_pos _).le)]
        exact mul_le_mul_of_nonneg_right (hψk_le k) (Real.exp_pos _).le)
  have hIntAB : Integrable (fun k : Vec3 => ψk k * Real.exp (-(D * normSq3 k * (r + r')))) volume := by
    refine (hIntA.add hIntB).mono'
      ((hψk_cont.mul (Real.continuous_exp.comp (((continuous_const.mul normSq3_continuous_fs).mul continuous_const).neg))).aestronglyMeasurable)
      (ae_of_all _ fun k => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hψk_nn k) (Real.exp_pos _).le)]
    dsimp only [Pi.add_apply]
    have hAMGM : Real.exp (-(D * normSq3 k * (r + r'))) ≤
        Real.exp (-(2 * D * r * normSq3 k)) + Real.exp (-(2 * D * r' * normSq3 k)) := by
      have h1 : Real.exp (-(D * normSq3 k * r)) * Real.exp (-(D * normSq3 k * r')) =
          Real.exp (-(D * normSq3 k * (r + r'))) := by rw [← Real.exp_add]; congr 1; ring
      have h2 : Real.exp (-(D * normSq3 k * r)) ^ 2 = Real.exp (-(2 * D * r * normSq3 k)) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have h3 : Real.exp (-(D * normSq3 k * r')) ^ 2 = Real.exp (-(2 * D * r' * normSq3 k)) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      nlinarith [sq_nonneg (Real.exp (-(D * normSq3 k * r)) - Real.exp (-(D * normSq3 k * r')))]
    have := mul_le_mul_of_nonneg_left hAMGM (hψk_nn k)
    linarith
  set IA := ∫ k : Vec3, ψk k * Real.exp (-(2 * D * r * normSq3 k))
  set IB := ∫ k : Vec3, ψk k * Real.exp (-(2 * D * r' * normSq3 k))
  set IAB := ∫ k : Vec3, ψk k * Real.exp (-(D * normSq3 k * (r + r')))
  have hIA_nn : 0 ≤ IA := integral_nonneg fun k => mul_nonneg (hψk_nn k) (Real.exp_pos _).le
  have hIB_nn : 0 ≤ IB := integral_nonneg fun k => mul_nonneg (hψk_nn k) (Real.exp_pos _).le
  have hIAB_nn : 0 ≤ IAB := integral_nonneg fun k => mul_nonneg (hψk_nn k) (Real.exp_pos _).le
  have hQuad : ∀ lam : ℝ, 0 ≤ lam → 2 * lam * IAB ≤ lam ^ 2 * IA + IB := fun lam _ => by
    have hnn : 0 ≤ ∫ k : Vec3,
        (lam ^ 2 * (ψk k * Real.exp (-(2 * D * r * normSq3 k))) +
         ψk k * Real.exp (-(2 * D * r' * normSq3 k)) -
         (2 * lam) * (ψk k * Real.exp (-(D * normSq3 k * (r + r'))))) := by
      refine integral_nonneg fun k => ?_
      have h1 : Real.exp (-(D * normSq3 k * r)) * Real.exp (-(D * normSq3 k * r')) =
          Real.exp (-(D * normSq3 k * (r + r'))) := by rw [← Real.exp_add]; congr 1; ring
      have h2 : Real.exp (-(D * normSq3 k * r)) ^ 2 = Real.exp (-(2 * D * r * normSq3 k)) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have h3 : Real.exp (-(D * normSq3 k * r')) ^ 2 = Real.exp (-(2 * D * r' * normSq3 k)) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have hsq : 0 ≤ ψk k * (lam * Real.exp (-(D * normSq3 k * r)) - Real.exp (-(D * normSq3 k * r'))) ^ 2 :=
        mul_nonneg (hψk_nn k) (sq_nonneg _)
      dsimp only [Pi.zero_apply]
      rw [← h1, ← h2, ← h3]
      linarith [show ψk k * (lam * Real.exp (-(D * normSq3 k * r)) - Real.exp (-(D * normSq3 k * r'))) ^ 2 =
        lam ^ 2 * (ψk k * Real.exp (-(D * normSq3 k * r)) ^ 2) +
          ψk k * Real.exp (-(D * normSq3 k * r')) ^ 2 -
        2 * lam * (ψk k * (Real.exp (-(D * normSq3 k * r)) * Real.exp (-(D * normSq3 k * r')))) by ring]
    have h12k : Integrable (fun k : Vec3 =>
        lam ^ 2 * (ψk k * Real.exp (-(2 * D * r * normSq3 k))) +
        ψk k * Real.exp (-(2 * D * r' * normSq3 k))) volume :=
      (hIntA.const_mul (lam ^ 2)).add hIntB
    rw [integral_sub h12k (hIntAB.const_mul (2 * lam)),
      integral_add (hIntA.const_mul (lam ^ 2)) hIntB,
      integral_const_mul, integral_const_mul] at hnn
    linarith
  have hIAB_sq : IAB ^ 2 ≤ IA * IB := by
    rcases eq_or_lt_of_le hIA_nn with hIA0 | hIA_pos
    · rw [← hIA0, zero_mul]
      by_contra hgt; push Not at hgt
      have hIAB_pos : 0 < IAB := lt_of_le_of_ne hIAB_nn (fun h0 => by rw [← h0] at hgt; norm_num at hgt)
      have h := hQuad ((IB + 1) / (2 * IAB)) (by positivity)
      rw [← hIA0, mul_zero, zero_add] at h
      have hEq : 2 * ((IB + 1) / (2 * IAB)) * IAB = IB + 1 := by field_simp [hIAB_pos.ne']
      linarith
    · have h := hQuad (IAB / IA) (div_nonneg hIAB_nn hIA_pos.le)
      have hmul := mul_le_mul_of_nonneg_left h hIA_pos.le
      have hLHS : IA * (2 * (IAB / IA) * IAB) = 2 * IAB ^ 2 := by field_simp [hIA_pos.ne']
      have hRHS : IA * ((IAB / IA) ^ 2 * IA + IB) = IAB ^ 2 + IA * IB := by field_simp [hIA_pos.ne']
      linarith
  have hIAB_le : IAB ≤ Real.sqrt IA * Real.sqrt IB := by
    rw [← Real.sqrt_mul hIA_nn]
    exact (Real.le_sqrt hIAB_nn (mul_nonneg hIA_nn hIB_nn)).mpr hIAB_sq
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
  have hPow : Real.sqrt ((2 * Real.pi) ^ (-(3 : ℝ))) * Real.sqrt ((2 * Real.pi) ^ (-(3 : ℝ))) =
      (2 * Real.pi) ^ (-(3 : ℝ)) := Real.mul_self_sqrt (by positivity)
  calc (2 * Real.pi) ^ (-(3 : ℝ)) * IAB
      ≤ (2 * Real.pi) ^ (-(3 : ℝ)) * (Real.sqrt IA * Real.sqrt IB) :=
        mul_le_mul_of_nonneg_left hIAB_le (by positivity)
    _ = (Real.sqrt ((2 * Real.pi) ^ (-(3 : ℝ))) * Real.sqrt ((2 * Real.pi) ^ (-(3 : ℝ)))) *
        (Real.sqrt IA * Real.sqrt IB) := by rw [hPow]
    _ = (Real.sqrt ((2 * Real.pi) ^ (-(3 : ℝ))) * Real.sqrt IA) *
        (Real.sqrt ((2 * Real.pi) ^ (-(3 : ℝ))) * Real.sqrt IB) := by ring

/-- Bound of the excess part in Fourier space by the square of a time integral (Tonelli and Cauchy-Schwarz). -/
private lemma excess_fourier_sq_le_time_int_sq
    {D ν : ℝ} {g : Vec3} (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0)
    {t M : ℝ} (ht : 0 ≤ t) (hM : 0 ≤ M)
    (ψk : Vec3 → ℝ) (hψk_cont : Continuous ψk)
    (hψk_nn : ∀ k, 0 ≤ ψk k) (hψk_le : ∀ k, ψk k ≤ M) :
    (2 * Real.pi) ^ (-(3 : ℝ)) *
      (∫ k : Vec3, ψk k * transientExcessSpectrum D ν k g t t) ≤
    normSq3 g *
      (∫ r in Set.Ioo (0 : ℝ) t,
        Real.sqrt ((2 * Real.pi) ^ (-(3 : ℝ)) *
          ∫ k : Vec3, ψk k * Real.exp (-(2 * D * r * normSq3 k)))) ^ 2 := by
  let hFn : ℝ → ℝ := fun r =>
    Real.sqrt ((2 * Real.pi) ^ (-(3 : ℝ)) * ∫ k : Vec3, ψk k * Real.exp (-(2 * D * r * normSq3 k)))
  have hH_nn : ∀ r : ℝ, 0 ≤ hFn r := fun r => Real.sqrt_nonneg _
  have hH_int : IntegrableOn hFn (Set.Ioo (0 : ℝ) t) volume := by
    have hrpow_int : IntegrableOn (fun r : ℝ => r ^ (-((3 : ℝ) / 4))) (Set.Ioo (0 : ℝ) t) volume := by
      rw [← integrableOn_Ioc_iff_integrableOn_Ioo]
      exact (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(3 / 4 : ℝ))).1
    set C0 : ℝ := Real.sqrt M * (8 * Real.pi * D) ^ (-((3 : ℝ) / 4))
    refine (hrpow_int.const_mul C0).mono' ?_ ?_
    · have hMeas : AEStronglyMeasurable (fun r : ℝ => ∫ k : Vec3, ψk k * Real.exp (-(2 * D * r * normSq3 k)))
          (volume.restrict (Set.Ioo (0 : ℝ) t)) := by
        have hJ : StronglyMeasurable (fun p : ℝ × Vec3 => ψk p.2 * Real.exp (-(2 * D * p.1 * normSq3 p.2))) :=
          ((hψk_cont.comp continuous_snd).mul
            (Real.continuous_exp.comp (((continuous_const.mul continuous_fst).mul
              (normSq3_continuous_fs.comp continuous_snd)).neg))).stronglyMeasurable
        exact hJ.integral_prod_right.aestronglyMeasurable
      exact Real.continuous_sqrt.comp_aestronglyMeasurable (hMeas.const_mul _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      rw [Real.norm_of_nonneg (hH_nn r)]
      dsimp [hFn]
      have hrpos : 0 < r := hr.1
      have hG_int : Integrable (fun k : Vec3 => Real.exp (-(2 * D * r * normSq3 k))) volume :=
        integrable_exp_neg_const_normSq3 (c := 2 * D * r) (by positivity)
      have hG_val : (∫ k : Vec3, Real.exp (-(2 * D * r * normSq3 k))) = (Real.pi / (2 * D * r)) ^ ((3 : ℝ) / 2) := by
        let fn : Fin 3 → ℝ → ℝ := fun _ u => Real.exp (-(2 * D * r) * u ^ 2)
        have hFac : (fun k : Vec3 => Real.exp (-(2 * D * r * normSq3 k))) =
            fun k => ∏ i : Fin 3, fn i (k i) := by
          funext k; dsimp only [fn]
          rw [normSq3_eq_sum_fs, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
          refine Finset.prod_congr rfl fun i _ => by congr 1; ring
        rw [hFac]
        have hVol : (volume : Measure Vec3) = Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ)) := rfl
        rw [hVol, MeasureTheory.integral_fintype_prod_eq_prod]
        have h1D : (∫ x : ℝ, Real.exp (-(2 * D * r) * x ^ 2)) = Real.sqrt (Real.pi / (2 * D * r)) := by
          simpa [neg_mul] using integral_gaussian (2 * D * r)
        dsimp only [fn]
        simp_rw [h1D]
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.sqrt_eq_rpow,
          ← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]
        congr 1; norm_num
      have hψInt : Integrable (fun k : Vec3 => ψk k * Real.exp (-(2 * D * r * normSq3 k))) volume :=
        (hG_int.const_mul M).mono'
          ((hψk_cont.mul (Real.continuous_exp.comp ((continuous_const.mul normSq3_continuous_fs).neg))).aestronglyMeasurable)
          (ae_of_all _ fun k => by
            rw [Real.norm_of_nonneg (mul_nonneg (hψk_nn k) (Real.exp_pos _).le)]
            exact mul_le_mul_of_nonneg_right (hψk_le k) (Real.exp_pos _).le)
      have hMono := integral_mono hψInt (hG_int.const_mul M) fun k =>
        mul_le_mul_of_nonneg_right (hψk_le k) (Real.exp_pos _).le
      rw [integral_const_mul, hG_val] at hMono
      have hRHS : (2 * Real.pi) ^ (-(3 : ℝ)) * (M * (Real.pi / (2 * D * r)) ^ ((3 : ℝ) / 2)) =
          (C0 * r ^ (-((3 : ℝ) / 4))) ^ 2 := by
        dsimp [C0]
        rw [mul_pow, mul_pow, Real.sq_sqrt hM,
          ← Real.rpow_natCast ((8 * Real.pi * D) ^ (-((3 : ℝ) / 4))) 2,
          ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 8 * Real.pi * D),
          ← Real.rpow_natCast (r ^ (-((3 : ℝ) / 4))) 2, ← Real.rpow_mul hrpos.le]
        have h32 : (-((3 : ℝ) / 4)) * (2 : ℕ) = -((3 : ℝ) / 2) := by norm_num
        rw [h32, Real.div_rpow Real.pi_pos.le (by positivity),
          Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2 * D) hrpos.le,
          mul_assoc M ((8 * Real.pi * D) ^ (-((3 : ℝ) / 2))),
          ← Real.mul_rpow (by positivity : (0 : ℝ) ≤ 8 * Real.pi * D) hrpos.le]
        have hSimpl : (2 * Real.pi) ^ (-(3 : ℝ)) * (Real.pi ^ ((3 : ℝ) / 2) / ((2 * D) ^ ((3 : ℝ) / 2) * r ^ ((3 : ℝ) / 2))) =
            (8 * Real.pi * D * r) ^ (-((3 : ℝ) / 2)) := by
          rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
            show 8 * Real.pi * D * r = 4 * Real.pi * (2 * D) * r by ring,
            Real.mul_rpow (by positivity : (0 : ℝ) ≤ 4 * Real.pi * (2 * D)) hrpos.le,
            Real.mul_rpow (by positivity : (0 : ℝ) ≤ 4 * Real.pi) (by positivity : (0 : ℝ) ≤ 2 * D),
            show (4 * Real.pi) ^ ((3 : ℝ) / 2) = (2 * Real.pi) ^ (3 : ℝ) / Real.pi ^ ((3 : ℝ) / 2) by
              have hpi : Real.pi ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
              rw [eq_div_iff hpi, ← Real.mul_rpow (by positivity) Real.pi_pos.le,
                show 4 * Real.pi * Real.pi = (2 * Real.pi) ^ (2 : ℝ) by rw [Real.rpow_two]; ring,
                ← Real.rpow_mul (by positivity)]
              congr 1; norm_num]
          have h1 : (2 * Real.pi) ^ (3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
          have h2 : Real.pi ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
          have h3 : (2 * D) ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
          have h4 : r ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hrpos _).ne'
          field_simp [h1, h2, h3, h4]
        calc (2 * Real.pi) ^ (-(3 : ℝ)) * (M *
              (Real.pi ^ ((3 : ℝ) / 2) / ((2 * D) ^ ((3 : ℝ) / 2) * r ^ ((3 : ℝ) / 2))))
            = M * ((2 * Real.pi) ^ (-(3 : ℝ)) *
              (Real.pi ^ ((3 : ℝ) / 2) / ((2 * D) ^ ((3 : ℝ) / 2) * r ^ ((3 : ℝ) / 2)))) := by ring
          _ = M * (8 * Real.pi * D * r) ^ (-((3 : ℝ) / 2)) := by rw [hSimpl]
      have hLe := mul_le_mul_of_nonneg_left hMono (by positivity : (0 : ℝ) ≤ (2 * Real.pi) ^ (-(3 : ℝ)))
      rw [hRHS] at hLe
      exact (Real.sqrt_le_sqrt hLe).trans_eq (Real.sqrt_sq (by positivity))
  set μI : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) t)
  have hProdH : Integrable (fun p : ℝ × ℝ => hFn p.1 * hFn p.2) (μI.prod μI) :=
    hH_int.mul_prod hH_int
  have hIntProdH : (∫ p : ℝ × ℝ, hFn p.1 * hFn p.2 ∂(μI.prod μI)) =
      (∫ r in Set.Ioo (0 : ℝ) t, hFn r) ^ 2 := by
    rw [MeasureTheory.integral_prod_mul, sq]
  have hAE_q : ∀ᵐ q : ℝ × ℝ ∂(μI.prod μI), q ∈ Set.Ioo (0 : ℝ) t ×ˢ Set.Ioo (0 : ℝ) t := by
    dsimp [μI]
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
  let F3 : Vec3 × (ℝ × ℝ) → ℝ := fun p =>
    normSq3 g * (2 * Real.pi) ^ (-(3 : ℝ)) * ψk p.1 * Real.exp (-(D * normSq3 p.1 * (p.2.1 + p.2.2)))
  have hF3_nn : ∀ p, 0 ≤ F3 p := fun p =>
    mul_nonneg (mul_nonneg (mul_nonneg (normSq3_nonneg_fs g) (by positivity)) (hψk_nn p.1)) (Real.exp_pos _).le
  have hF3_meas : AEStronglyMeasurable F3 (volume.prod (μI.prod μI)) :=
    (((continuous_const.mul (hψk_cont.comp continuous_fst)).mul
      (Real.continuous_exp.comp (((continuous_const.mul (normSq3_continuous_fs.comp continuous_fst)).mul
        ((continuous_fst.comp continuous_snd).add (continuous_snd.comp continuous_snd))).neg)))).aestronglyMeasurable
  have hF3_int : Integrable F3 (volume.prod (μI.prod μI)) := by
    rw [integrable_prod_iff' hF3_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [hAE_q] with q hq
      have hG : Integrable (fun k : Vec3 => Real.exp (-(D * (q.1 + q.2) * normSq3 k))) volume :=
        integrable_exp_neg_const_normSq3 (c := D * (q.1 + q.2)) (mul_pos hD (add_pos hq.1.1 hq.2.1))
      have hSliceCont : Continuous (fun k : Vec3 => F3 (k, q)) := by
        dsimp only [F3]
        exact ((continuous_const.mul hψk_cont).mul
          (Real.continuous_exp.comp (((continuous_const.mul normSq3_continuous_fs).mul continuous_const).neg)))
      refine (hG.const_mul (normSq3 g * (2 * Real.pi) ^ (-(3 : ℝ)) * M)).mono'
        hSliceCont.aestronglyMeasurable (ae_of_all _ fun k => ?_)
      rw [Real.norm_of_nonneg (hF3_nn (k, q))]
      dsimp [F3]
      have hExpEq : Real.exp (-(D * normSq3 k * (q.1 + q.2))) = Real.exp (-(D * (q.1 + q.2) * normSq3 k)) := by
        congr 1; ring
      rw [hExpEq]
      have hnn1 : 0 ≤ normSq3 g * (2 * Real.pi) ^ (-(3 : ℝ)) := mul_nonneg (normSq3_nonneg_fs g) (by positivity)
      have := mul_le_mul_of_nonneg_left (hψk_le k) hnn1
      have := mul_le_mul_of_nonneg_right this (Real.exp_pos (-(D * (q.1 + q.2) * normSq3 k))).le
      linarith
    · refine (hProdH.const_mul (normSq3 g)).mono' ?_ ?_
      · have hJ : StronglyMeasurable (fun q : (ℝ × ℝ) × Vec3 => ‖F3 (q.2, q.1)‖) :=
          ((continuous_const.mul (hψk_cont.comp continuous_snd)).mul
            (Real.continuous_exp.comp (((continuous_const.mul (normSq3_continuous_fs.comp continuous_snd)).mul
              ((continuous_fst.comp continuous_fst).add (continuous_snd.comp continuous_fst))).neg))).norm.stronglyMeasurable
        exact hJ.integral_prod_right.aestronglyMeasurable
      · filter_upwards [hAE_q] with q hq
        have hEq : (fun k : Vec3 => ‖F3 (k, q)‖) =
            fun k => (normSq3 g * (2 * Real.pi) ^ (-(3 : ℝ))) *
              (ψk k * Real.exp (-(D * normSq3 k * (q.1 + q.2)))) := by
          funext k; rw [Real.norm_of_nonneg (hF3_nn (k, q))]; dsimp [F3]; ring
        rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), hEq, integral_const_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (fourier_heat_cauchy_schwarz hD hM ψk hψk_cont hψk_nn hψk_le hq.1.1 hq.2.1) (normSq3_nonneg_fs g)
  have hEx_le_F3 : (2 * Real.pi) ^ (-(3 : ℝ)) *
      (∫ k : Vec3, ψk k * transientExcessSpectrum D ν k g t t) ≤
      ∫ k : Vec3, ∫ q : ℝ × ℝ, F3 (k, q) ∂(μI.prod μI) := by
    have hSpecInt : Integrable (fun k : Vec3 => transientExcessSpectrum D ν k g t t) volume :=
      ((bulk_two_time_parabolic_covariance_scaling_proof D ν g hD hν hg).1 t t ht ht).1
    have hExInt : Integrable (fun k : Vec3 =>
        (2 * Real.pi) ^ (-(3 : ℝ)) * (ψk k * transientExcessSpectrum D ν k g t t)) volume := by
      refine (hSpecInt.const_mul ((2 * Real.pi) ^ (-(3 : ℝ)) * M)).mono'
        ((hψk_cont.aestronglyMeasurable.mul hSpecInt.aestronglyMeasurable).const_mul _)
        (ae_of_all _ fun k => ?_)
      have hSnn : 0 ≤ transientExcessSpectrum D ν k g t t := by
        unfold transientExcessSpectrum transientExcessKernel
        exact mul_nonneg (normSq3_nonneg_fs _) (setIntegral_nonneg measurableSet_Icc fun _ _ =>
          setIntegral_nonneg measurableSet_Icc fun _ _ => (Real.exp_pos _).le)
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (mul_nonneg (hψk_nn k) hSnn))]
      have h1 := mul_le_mul_of_nonneg_right (hψk_le k) hSnn
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (2 * Real.pi) ^ (-(3 : ℝ)))
      linarith
    rw [← integral_const_mul]
    refine integral_mono hExInt hF3_int.integral_prod_left fun k => ?_
    have hProjLe : normSq3 (transverseProj k g) ≤ normSq3 g := by
      by_cases hk : normSq3 k = 0
      · unfold transverseProj
        have h0 : (fun i : Fin 3 => g i - dot3 k g / normSq3 k * k i) = g :=
          funext fun i => by simp [hk]
        rw [h0]
      · have hEq := (bulk_angular_and_wavelength_scaling_proof 1 1 k g
          zero_lt_one zero_lt_one hk).1
        have hpos : 0 < normSq3 k := lt_of_le_of_ne (normSq3_nonneg_fs k) (Ne.symm hk)
        linarith [div_nonneg (sq_nonneg (dot3 k g)) hpos.le]
    have hF3_slice : (∫ q : ℝ × ℝ, F3 (k, q) ∂(μI.prod μI)) =
        normSq3 g * (2 * Real.pi) ^ (-(3 : ℝ)) * ψk k *
          ∫ r in Set.Icc (0 : ℝ) t, ∫ r' in Set.Icc (0 : ℝ) t,
            Real.exp (-(D * normSq3 k * (r + r'))) := by
      have hPull : (fun q : ℝ × ℝ => F3 (k, q)) =
          fun q => (normSq3 g * (2 * Real.pi) ^ (-(3 : ℝ)) * ψk k) *
            Real.exp (-(D * normSq3 k * (q.1 + q.2))) := by funext q; dsimp [F3]
      rw [hPull, integral_const_mul]
      congr 1
      have hProdInt : Integrable (fun q : ℝ × ℝ => Real.exp (-(D * normSq3 k * (q.1 + q.2)))) (μI.prod μI) := by
        dsimp [μI]; rw [Measure.prod_restrict]
        exact ((Continuous.continuousOn (by fun_prop)).integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
      rw [MeasureTheory.integral_prod _ hProdInt]
      change (∫ r in Set.Ioo (0 : ℝ) t, ∫ r' in Set.Ioo (0 : ℝ) t,
          Real.exp (-(D * normSq3 k * (r + r')))) = _
      rw [setIntegral_congr_set Ioo_ae_eq_Icc]
      refine setIntegral_congr_fun measurableSet_Icc fun r _ => setIntegral_congr_set Ioo_ae_eq_Icc
    rw [hF3_slice]
    unfold transientExcessSpectrum transientExcessKernel
    have hKerLe : (∫ r in Set.Icc (0 : ℝ) t, ∫ r' in Set.Icc (0 : ℝ) t,
        Real.exp (-(D * normSq3 k * (r + r') + ν * normSq3 k * |(t - r) - (t - r')|))) ≤
        ∫ r in Set.Icc (0 : ℝ) t, ∫ r' in Set.Icc (0 : ℝ) t,
          Real.exp (-(D * normSq3 k * (r + r'))) := by
      have hIntL : IntegrableOn (fun r : ℝ => ∫ r' in Set.Icc (0 : ℝ) t,
          Real.exp (-(D * normSq3 k * (r + r') + ν * normSq3 k * |(t - r) - (t - r')|)))
          (Set.Icc (0 : ℝ) t) volume := by
        have hP : Integrable (fun q : ℝ × ℝ =>
            Real.exp (-(D * normSq3 k * (q.1 + q.2) + ν * normSq3 k * |(t - q.1) - (t - q.2)|)))
            ((volume.restrict (Set.Icc (0 : ℝ) t)).prod (volume.restrict (Set.Icc (0 : ℝ) t))) := by
          rw [Measure.prod_restrict]
          exact (Continuous.continuousOn (by fun_prop)).integrableOn_compact
            (isCompact_Icc.prod isCompact_Icc)
        exact hP.integral_prod_left
      have hIntR : IntegrableOn (fun r : ℝ => ∫ r' in Set.Icc (0 : ℝ) t,
          Real.exp (-(D * normSq3 k * (r + r'))))
          (Set.Icc (0 : ℝ) t) volume := by
        have hP : Integrable (fun q : ℝ × ℝ => Real.exp (-(D * normSq3 k * (q.1 + q.2))))
            ((volume.restrict (Set.Icc (0 : ℝ) t)).prod (volume.restrict (Set.Icc (0 : ℝ) t))) := by
          rw [Measure.prod_restrict]
          exact (Continuous.continuousOn (by fun_prop)).integrableOn_compact
            (isCompact_Icc.prod isCompact_Icc)
        exact hP.integral_prod_left
      refine setIntegral_mono_on hIntL hIntR measurableSet_Icc fun r _ => ?_
      refine setIntegral_mono_on
        ((Continuous.continuousOn (by fun_prop)).integrableOn_compact isCompact_Icc)
        ((Continuous.continuousOn (by fun_prop)).integrableOn_compact isCompact_Icc)
        measurableSet_Icc fun r' _ => ?_
      apply Real.exp_le_exp.mpr
      have hnn : 0 ≤ ν * normSq3 k * |(t - r) - (t - r')| :=
        mul_nonneg (mul_nonneg hν.le (normSq3_nonneg_fs k)) (abs_nonneg _)
      linarith
    have hKerNN : 0 ≤ ∫ r in Set.Icc (0 : ℝ) t, ∫ r' in Set.Icc (0 : ℝ) t,
        Real.exp (-(D * normSq3 k * (r + r') + ν * normSq3 k * |(t - r) - (t - r')|)) :=
      setIntegral_nonneg measurableSet_Icc fun _ _ =>
        setIntegral_nonneg measurableSet_Icc fun _ _ => (Real.exp_pos _).le
    have hStepA := le_trans (mul_le_mul_of_nonneg_right hProjLe hKerNN)
      (mul_le_mul_of_nonneg_left hKerLe (normSq3_nonneg_fs g))
    have hStepB := mul_le_mul_of_nonneg_left hStepA
      (mul_nonneg (by positivity : (0 : ℝ) ≤ (2 * Real.pi) ^ (-(3 : ℝ))) (hψk_nn k))
    linarith [show (2 * Real.pi) ^ (-(3 : ℝ)) * ψk k *
        (normSq3 (transverseProj k g) *
          ∫ r in Set.Icc (0 : ℝ) t, ∫ r' in Set.Icc (0 : ℝ) t,
            Real.exp (-(D * normSq3 k * (r + r') + ν * normSq3 k * |(t - r) - (t - r')|))) =
        (2 * Real.pi) ^ (-(3 : ℝ)) * (ψk k * (normSq3 (transverseProj k g) *
          ∫ r in Set.Icc (0 : ℝ) t, ∫ r' in Set.Icc (0 : ℝ) t,
            Real.exp (-(D * normSq3 k * (r + r') + ν * normSq3 k * |(t - r) - (t - r')|)))) by ring,
      show (2 * Real.pi) ^ (-(3 : ℝ)) * ψk k *
        (normSq3 g *
          ∫ r in Set.Icc (0 : ℝ) t, ∫ r' in Set.Icc (0 : ℝ) t,
            Real.exp (-(D * normSq3 k * (r + r')))) =
        normSq3 g * (2 * Real.pi) ^ (-(3 : ℝ)) * ψk k *
          ∫ r in Set.Icc (0 : ℝ) t, ∫ r' in Set.Icc (0 : ℝ) t,
            Real.exp (-(D * normSq3 k * (r + r'))) by ring]
  have hSwap := MeasureTheory.integral_integral_swap (f := fun k q => F3 (k, q)) hF3_int
  have hF3_le_H : (∫ q : ℝ × ℝ, ∫ k : Vec3, F3 (k, q) ∂volume ∂(μI.prod μI)) ≤
      normSq3 g * (∫ r in Set.Ioo (0 : ℝ) t, hFn r) ^ 2 := by
    rw [← hIntProdH, ← integral_const_mul]
    refine integral_mono_ae hF3_int.integral_prod_right (hProdH.const_mul (normSq3 g)) ?_
    filter_upwards [hAE_q] with q hq
    have hEq : (fun k : Vec3 => F3 (k, q)) =
        fun k => (normSq3 g * (2 * Real.pi) ^ (-(3 : ℝ))) *
          (ψk k * Real.exp (-(D * normSq3 k * (q.1 + q.2)))) := by
      funext k; dsimp [F3]; ring
    rw [hEq, integral_const_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (fourier_heat_cauchy_schwarz hD hM ψk hψk_cont hψk_nn hψk_le hq.1.1 hq.2.1) (normSq3_nonneg_fs g)
  linarith

/-- Bound of the error `X_A(t, j) + (∫ φ_j) R(t)` in `L²(Ω)` for `A > 0`. With `φ = φ_j` it is at most
`A^{-1/4} √(eqVarianceFourier) + |g| ∫_0^t ‖p_{Dr} * φ_A - (∫ φ) p_{Dr}‖_{L²} dr`. -/
lemma bulkCoupledParabolicField_heat_contraction
    {D ν : ℝ} {g : Vec3} (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0)
    (L : List (Vec3 → ℝ)) (hL : BulkProbeListAdmissible L)
    {T₀ : ℝ} (hT₀ : 0 < T₀) (j : Fin L.length) (t : Set.Icc (0 : ℝ) T₀) {A : ℝ} (hA : 0 < A) :
    let φ := L.get j
    Real.sqrt (∫ ω, (bulkCoupledParabolicField D ν g hD hν hg L hL T₀ A ω t j +
        (∫ z : Vec3, φ z) * bulkCoupledCommonResponse D ν g hD hν hg T₀ ω t) ^ 2 ∂gaussSeqLaw) ≤
      A ^ (-((1 : ℝ) / 4)) * Real.sqrt (eqVarianceFourier (fun k => ‖fourierTransform3D φ k‖ ^ 2)) +
      norm3 g * ∫ r in Set.Ioo (0 : ℝ) (t : ℝ),
        Real.sqrt (∫ x : Vec3,
          (heatConv3D (D * r) (phiRescaled3D A φ) x -
           (∫ z : Vec3, φ z) * heatKernel3D (D * r) x) ^ 2) := by
  intro φ
  have hφ := (hL φ (List.get_mem L j)).1
  set m : ℝ := ∫ z : Vec3, φ z
  rw [(bulkCoupledParabolicField_err_moments hD hν hg L hL hT₀ A j t).2, effA_eq_self hA,
    excess_err_norm_sq_eq hD hν hg φ hφ A t.2.1]
  set EqTerm : ℝ := A ^ (-((1 : ℝ) / 2)) * eqVarianceFourier (fun k => ‖fourierTransform3D φ k‖ ^ 2)
  set ExTerm : ℝ := (2 * Real.pi) ^ (-(3 : ℝ)) *
    ∫ k : Vec3, ‖fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • k) - (m : ℂ)‖ ^ 2 *
      transientExcessSpectrum D ν k g (t : ℝ) (t : ℝ)
  have hEqNN : 0 ≤ EqTerm := by
    dsimp [EqTerm, eqVarianceFourier, integral3D]
    have hc : 0 < thermalHeatCapacity := by unfold thermalHeatCapacity; norm_num
    exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _))
  have hExNN : 0 ≤ ExTerm := by
    dsimp [ExTerm]
    refine mul_nonneg (by positivity) (integral_nonneg fun k => mul_nonneg (sq_nonneg _) ?_)
    unfold transientExcessSpectrum transientExcessKernel
    exact mul_nonneg (normSq3_nonneg_fs _) (setIntegral_nonneg measurableSet_Icc fun _ _ =>
      setIntegral_nonneg measurableSet_Icc fun _ _ => (Real.exp_pos _).le)
  have hSqrtSplit : Real.sqrt (ExTerm + EqTerm) ≤ Real.sqrt EqTerm + Real.sqrt ExTerm := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [add_sq, Real.sq_sqrt hEqNN, Real.sq_sqrt hExNN]
    linarith [mul_nonneg (Real.sqrt_nonneg EqTerm) (Real.sqrt_nonneg ExTerm)]
  have hEqSqrt : Real.sqrt EqTerm =
      A ^ (-((1 : ℝ) / 4)) * Real.sqrt (eqVarianceFourier (fun k => ‖fourierTransform3D φ k‖ ^ 2)) := by
    dsimp [EqTerm]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_mul hA.le]
    congr 2; norm_num
  let ψk : Vec3 → ℝ := fun k => ‖fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • k) - (m : ℂ)‖ ^ 2
  have hψk_cont : Continuous ψk :=
    (((fourierTransform3D_continuous_fs φ hφ).comp (continuous_smul_vec3 _)).sub continuous_const).norm.pow 2
  have hψk_le : ∀ k : Vec3, ψk k ≤ (2 * ∫ x : Vec3, |φ x|) ^ 2 := fun k => by
    dsimp [ψk]
    have h1 : ‖fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • k) - (m : ℂ)‖ ≤ 2 * ∫ x : Vec3, |φ x| := by
      calc ‖fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • k) - (m : ℂ)‖
          ≤ ‖fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • k)‖ + ‖(m : ℂ)‖ := norm_sub_le _ _
        _ ≤ (∫ x : Vec3, |φ x|) + |m| := by
            rw [Complex.norm_real, Real.norm_eq_abs]
            linarith [fourierTransform3D_bound_fs φ (A ^ (-((1 : ℝ) / 2)) • k)]
        _ ≤ 2 * ∫ x : Vec3, |φ x| := by linarith [abs_integral_le_integral_abs (f := φ) (μ := volume)]
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hH_eq : ∀ r ∈ Set.Ioo (0 : ℝ) (t : ℝ),
      Real.sqrt ((2 * Real.pi) ^ (-(3 : ℝ)) * ∫ k : Vec3, ψk k * Real.exp (-(2 * D * r * normSq3 k))) =
      Real.sqrt (∫ x : Vec3,
        (heatConv3D (D * r) (phiRescaled3D A φ) x - m * heatKernel3D (D * r) x) ^ 2) := fun r hr => by
    rw [heatConv3D_rescaled_sub_heatKernel_L2_eq_fourier (mul_pos hD hr.1) hA φ hφ]
    congr 2; refine integral_congr_ae (ae_of_all _ fun k => ?_); dsimp [ψk, m]; congr 2; ring
  have hSqLe := excess_fourier_sq_le_time_int_sq hD hν hg t.2.1 (sq_nonneg _) ψk hψk_cont
    (fun _ => sq_nonneg _) hψk_le
  have hExBound : Real.sqrt ExTerm ≤
      norm3 g * ∫ r in Set.Ioo (0 : ℝ) (t : ℝ),
        Real.sqrt (∫ x : Vec3,
          (heatConv3D (D * r) (phiRescaled3D A φ) x - m * heatKernel3D (D * r) x) ^ 2) := by
    rw [← setIntegral_congr_fun measurableSet_Ioo hH_eq]
    have hIntNN : 0 ≤ ∫ r in Set.Ioo (0 : ℝ) (t : ℝ),
        Real.sqrt ((2 * Real.pi) ^ (-(3 : ℝ)) * ∫ k : Vec3, ψk k * Real.exp (-(2 * D * r * normSq3 k))) :=
      setIntegral_nonneg measurableSet_Ioo fun _ _ => Real.sqrt_nonneg _
    have hSqEq : (norm3 g * ∫ r in Set.Ioo (0 : ℝ) (t : ℝ),
        Real.sqrt ((2 * Real.pi) ^ (-(3 : ℝ)) * ∫ k : Vec3, ψk k * Real.exp (-(2 * D * r * normSq3 k)))) ^ 2 =
        normSq3 g * (∫ r in Set.Ioo (0 : ℝ) (t : ℝ),
          Real.sqrt ((2 * Real.pi) ^ (-(3 : ℝ)) * ∫ k : Vec3, ψk k * Real.exp (-(2 * D * r * normSq3 k)))) ^ 2 := by
      unfold norm3; rw [mul_pow, Real.sq_sqrt (normSq3_nonneg_fs g)]
    exact (Real.sqrt_le_sqrt (hSqLe.trans_eq hSqEq.symm)).trans_eq
      (Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hIntNN))
  linarith [hSqrtSplit, hEqSqrt, hExBound]

/-! ### The scaled temperature and its limit on one probability space -/

/-- Corollary 7.2, the scaled temperature and its limit on one probability space, for `D, ν, T₀ > 0` and `g ≠ 0`. Let `L` be a
finite list of tests with `φ`, `|φ̂|²` and `|k| |φ̂|²` integrable. On `(ℕ → ℝ, N(0, 1)^ℕ)` there are `R` and `X_A` with
continuous paths on `[0, T₀]` and the following properties.
1. `R` is the centered Gaussian process of `bulk_gaussian_common_response_exists_proof`.
2. For every `A > 0`, `X_A` is centered Gaussian, also jointly with `R`. Its covariance is `A^{-1/2}` times the sum of the
   equilibrium and the excess covariance at the times `A t`, `A s`. At `t = 0` its variance is `A^{-1/2}` times the
   equilibrium variance.
3. The `L²(Ω)` norm of `X_A(t, j) + (∫ φ_j) R(t)` is at most `A^{-1/4}` times the root of the equilibrium variance plus
   `|g| ∫_0^t ‖p_{Dr} * φ_A - (∫ φ) p_{Dr}‖_{L²} dr` with `φ = φ_j`. It tends to zero as `A → ∞`.
4. The increments of this sum are centered Gaussian with variance at most `C² √|t - s|` and eighth moment at most
   `C₈ |t - s|²`, uniformly in `A`.
5. `X_A` converges in distribution in `C([0, T₀])` to `-(∫ φ_j) R`, jointly for the list. -/
theorem bulk_finite_scale_coupled_gaussian_exists_proof
    {D ν : ℝ} {g : Vec3} (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0)
    {T₀ : ℝ} (hT₀ : 0 < T₀)
    (L : List (Vec3 → ℝ))
    (hL : ∀ φ ∈ L, Integrable φ volume ∧
      Integrable (fun k : Vec3 => ‖fourierTransform3D φ k‖ ^ 2) volume ∧
      Integrable (fun k : Vec3 => Real.sqrt (normSq3 k) * ‖fourierTransform3D φ k‖ ^ 2) volume) :
    let R := bulkCoupledCommonResponse D ν g hD hν hg T₀
    let X := bulkCoupledParabolicField D ν g hD hν hg L hL T₀
    (∀ [MeasurableSpace (C(Set.Icc (0 : ℝ) T₀, ℝ))]
       [BorelSpace (C(Set.Icc (0 : ℝ) T₀, ℝ))],
      AEMeasurable R gaussSeqLaw) ∧
    IsGaussianProcess (fun (t : Set.Icc (0 : ℝ) T₀) ω => R ω t) gaussSeqLaw ∧
    (∀ (m : ℕ) (ts : Fin m → Set.Icc (0 : ℝ) T₀) (cs : Fin m → ℝ),
      ∃ v : NNReal,
        (v : ℝ) = ∑ i : Fin m, ∑ j : Fin m,
          cs i * cs j * bulkTwoTimeCov D ν g (ts i : ℝ) (ts j : ℝ) ∧
        HasLaw (fun ω => ∑ i : Fin m, cs i * R ω (ts i)) (gaussianReal 0 v) gaussSeqLaw) ∧
    (∀ᵐ ω ∂gaussSeqLaw, R ω ⟨0, ⟨le_rfl, hT₀.le⟩⟩ = 0) ∧
    (∀ A : ℝ, 0 < A →
      (∀ [MeasurableSpace (C(Set.Icc (0 : ℝ) T₀, Fin L.length → ℝ))]
         [BorelSpace (C(Set.Icc (0 : ℝ) T₀, Fin L.length → ℝ))],
        AEMeasurable (X A) gaussSeqLaw) ∧
      IsGaussianProcess (fun (p : Set.Icc (0 : ℝ) T₀ × Fin L.length) ω => X A ω p.1 p.2) gaussSeqLaw ∧
      (∀ (m r : ℕ) (ts : Fin m → Set.Icc (0 : ℝ) T₀) (js : Fin m → Fin L.length) (cs : Fin m → ℝ)
         (ss : Fin r → Set.Icc (0 : ℝ) T₀) (ds : Fin r → ℝ),
        ∃ v : NNReal,
          HasLaw (fun ω => (∑ i : Fin m, cs i * X A ω (ts i) (js i)) +
              (∑ k : Fin r, ds k * R ω (ss k)))
            (gaussianReal 0 v) gaussSeqLaw) ∧
      (∀ (i j : Fin L.length) (t s : Set.Icc (0 : ℝ) T₀),
        Integrable (fun ω => X A ω t i) gaussSeqLaw ∧
        (∫ ω, X A ω t i ∂gaussSeqLaw) = 0 ∧
        Integrable (fun ω => X A ω t i * X A ω s j) gaussSeqLaw ∧
        (∫ ω, X A ω t i * X A ω s j ∂gaussSeqLaw) =
          A ^ (-((1 : ℝ) / 2)) *
            (eqCrossCovFourier D
              (fun k => (fourierTransform3D (L.get i) k *
                starRingEnd ℂ (fourierTransform3D (L.get j) k)).re)
              (A * (t : ℝ)) (A * (s : ℝ)) +
             excessCrossCovFourier D ν g
              (fun k => (fourierTransform3D (L.get i) k *
                starRingEnd ℂ (fourierTransform3D (L.get j) k)).re)
              (A * (t : ℝ)) (A * (s : ℝ)))) ∧
      (∀ (j : Fin L.length) (t : Set.Icc (0 : ℝ) T₀),
        (∫ ω, (X A ω t j) ^ 2 ∂gaussSeqLaw) =
          A ^ (-((1 : ℝ) / 2)) *
            (eqVarianceFourier (fun k => ‖fourierTransform3D (L.get j) k‖ ^ 2) +
             excessVarianceFourier D ν g (fun k => ‖fourierTransform3D (L.get j) k‖ ^ 2) (A * (t : ℝ)))) ∧
      (∀ (j : Fin L.length),
        (∫ ω, (X A ω ⟨0, ⟨le_rfl, hT₀.le⟩⟩ j) ^ 2 ∂gaussSeqLaw) =
          A ^ (-((1 : ℝ) / 2)) * eqVarianceFourier (fun k => ‖fourierTransform3D (L.get j) k‖ ^ 2) ∧
        (0 < eqVarianceFourier (fun k => ‖fourierTransform3D (L.get j) k‖ ^ 2) →
          0 < ∫ ω, (X A ω ⟨0, ⟨le_rfl, hT₀.le⟩⟩ j) ^ 2 ∂gaussSeqLaw)) ∧
      (∀ (j : Fin L.length) (t : Set.Icc (0 : ℝ) T₀),
        Real.sqrt (∫ ω, (X A ω t j + (∫ z : Vec3, L.get j z) * R ω t) ^ 2 ∂gaussSeqLaw) ≤
          A ^ (-((1 : ℝ) / 4)) * Real.sqrt (eqVarianceFourier (fun k => ‖fourierTransform3D (L.get j) k‖ ^ 2)) +
          norm3 g * ∫ r in Set.Ioo (0 : ℝ) (t : ℝ),
            Real.sqrt (∫ x : Vec3,
              (heatConv3D (D * r) (phiRescaled3D A (L.get j)) x -
               (∫ z : Vec3, L.get j z) * heatKernel3D (D * r) x) ^ 2))) ∧
    (∀ (j : Fin L.length) (t : Set.Icc (0 : ℝ) T₀),
      Tendsto (fun A : ℝ =>
        ∫ ω, (X A ω t j + (∫ x : Vec3, L.get j x) * R ω t) ^ 2 ∂gaussSeqLaw) atTop (𝓝 0)) ∧
    (∃ C_inc : ℝ, 0 < C_inc ∧ ∀ (A : ℝ), 0 < A → ∀ (j : Fin L.length) (s t : Set.Icc (0 : ℝ) T₀),
      ∃ v : NNReal,
        (v : ℝ) ≤ C_inc ^ 2 * Real.sqrt |(t : ℝ) - (s : ℝ)| ∧
        HasLaw (fun ω =>
          (X A ω t j + (∫ x : Vec3, L.get j x) * R ω t) -
          (X A ω s j + (∫ x : Vec3, L.get j x) * R ω s))
          (gaussianReal 0 v) gaussSeqLaw) ∧
    (∃ C₈ : ℝ, 0 ≤ C₈ ∧ ∀ (A : ℝ), 0 < A → ∀ (j : Fin L.length) (s t : Set.Icc (0 : ℝ) T₀),
      Integrable (fun ω =>
        ((X A ω t j + (∫ x : Vec3, L.get j x) * R ω t) -
         (X A ω s j + (∫ x : Vec3, L.get j x) * R ω s)) ^ 8) gaussSeqLaw ∧
      (∫ ω, ((X A ω t j + (∫ x : Vec3, L.get j x) * R ω t) -
         (X A ω s j + (∫ x : Vec3, L.get j x) * R ω s)) ^ 8 ∂gaussSeqLaw) ≤
        C₈ * |(t : ℝ) - (s : ℝ)| ^ 2) ∧
    (∀ [MeasurableSpace (C(Set.Icc (0 : ℝ) T₀, Fin L.length → ℝ))]
       [BorelSpace (C(Set.Icc (0 : ℝ) T₀, Fin L.length → ℝ))],
      let Xlim_C : (ℕ → ℝ) → C(Set.Icc (0 : ℝ) T₀, Fin L.length → ℝ) := fun ω =>
        ⟨fun t j => -(∫ x : Vec3, L.get j x) * R ω t,
          continuous_pi fun _j => continuous_const.mul (R ω).continuous⟩
      TendstoInDistribution X atTop Xlim_C (fun _ => gaussSeqLaw) gaussSeqLaw) := by
  intro R X
  have hR_lin := bulkCoupledCommonResponse_hasLaw_linearComb hD hν hg hT₀
  obtain ⟨hR_GP, _, _⟩ :=
    isGaussianProcess_centered_and_cov_of_linearComb gaussSeqLaw hD hν hg R hR_lin
  have hR0 : ∀ᵐ ω ∂gaussSeqLaw, R ω ⟨0, ⟨le_rfl, hT₀.le⟩⟩ = 0 := by
    obtain ⟨v0, hv0, hL0⟩ := hR_lin 1 (fun _ => ⟨0, ⟨le_rfl, hT₀.le⟩⟩) (fun _ => 1)
    simp only [Fin.sum_univ_one, one_mul] at hv0 hL0
    have hDiag := (bulk_two_time_parabolic_covariance_scaling_proof D ν g hD hν hg).2.1 0 le_rfl
    have hv0_zero : v0 = 0 := by
      ext; rw [hv0, hDiag, Real.sqrt_zero, mul_zero]; rfl
    rw [hv0_zero, gaussianReal_zero_var] at hL0
    exact hL0.ae_eq_of_dirac
  obtain ⟨C_inc, hCinc, hGI⟩ := bulkCoupledParabolicField_err_inc_hasLaw hD hν hg L hL hT₀
  obtain ⟨C₈, hC8_nn, hM8⟩ := bulkCoupledParabolicField_mom8 hD hν hg L hL hT₀
  refine ⟨?_, hR_GP, hR_lin, hR0, ?_, ?_, ⟨C_inc, hCinc, fun A _ j s t => hGI A j s t⟩,
    ⟨C₈, hC8_nn, fun A _ j s t => hM8 A j s t⟩, ?_⟩
  · intro _ _
    exact bulkCoupledCommonResponse_aemeasurable hD hν hg hT₀
  · intro A hA
    refine ⟨?_,
      bulkCoupledParabolicField_isGaussianProcess hD hν hg L hL hT₀ A,
      fun m r ts js cs ss ds => ?_,
      fun i j t s => ?_,
      fun j t => bulkCoupledParabolicField_finiteScaleDiag hD hν hg L hL hT₀ hA j t,
      fun j => ?_,
      fun j t => bulkCoupledParabolicField_heat_contraction hD hν hg L hL hT₀ j t hA⟩
    · intro _ _
      exact bulkCoupledParabolicField_aemeasurable hD hν hg L hL hT₀ A
    · obtain ⟨v, _, hLaw⟩ :=
        bulkCoupledParabolicField_joint_linearComb_hasLaw hD hν hg L hL hT₀ A m r ts js cs ss ds
      exact ⟨v, hLaw⟩
    · obtain ⟨v1, _, hL1⟩ := bulkCoupledParabolicField_joint_linearComb_hasLaw
        hD hν hg L hL hT₀ A 1 0 (fun _ => t) (fun _ => i) (fun _ => 1) Fin.elim0 Fin.elim0
      have hEq1 : (fun ω => (∑ _a : Fin 1, (1 : ℝ) * X A ω t i) +
          ∑ k : Fin 0, Fin.elim0 k * R ω (Fin.elim0 k)) = fun ω => X A ω t i := by funext ω; simp
      rw [hEq1] at hL1
      have hM1 := centered_gaussian_moments gaussSeqLaw hL1
      have hCov := bulkCoupledParabolicField_finiteScaleCov hD hν hg L hL hT₀ hA i j t s
      exact ⟨hM1.1, hM1.2.1, hCov.1, hCov.2⟩
    · have h0 := bulkCoupledParabolicField_zero_var hD hν hg L hL hT₀ hA j
      exact ⟨h0, fun hpos => by rw [h0]; exact mul_pos (Real.rpow_pos_of_pos hA _) hpos⟩
  · exact fun j t => bulkCoupledParabolicField_ptL2_tendsto hD hν hg L hL hT₀ j t
  · intro _ _
    exact bulk_parabolic_common_response_tendstoInDistribution_proof
      gaussSeqLaw hT₀ L (fun φ => ∫ x : Vec3, φ x) X R
      (fun A => bulkCoupledParabolicField_aemeasurable hD hν hg L hL hT₀ A)
      (fun A j t => (bulkCoupledParabolicField_err_moments hD hν hg L hL hT₀ A j t).1)
      (fun j t => bulkCoupledParabolicField_ptL2_tendsto hD hν hg L hL hT₀ j t)
      (bulkCoupledParabolicField_mom8 hD hν hg L hL hT₀)

end HardSphereFluctuations.Proofs
