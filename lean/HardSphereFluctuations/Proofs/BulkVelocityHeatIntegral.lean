-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.CoreSpaces
public import HardSphereFluctuations.Defs.AnalysisCore
public import HardSphereFluctuations.Defs.PaperInterfaces
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import HardSphereFluctuations.Proofs.BulkGaussianResponse
public import HardSphereFluctuations.Proofs.BulkFiniteScaleField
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

namespace BulkVelHeat

/-! ### Eight orthogonal slots and the Gaussian map `iso8` -/

/-- The feature space `Fin 8 → BulkL2`:
- slots `0, 1, 2`: real part of the velocity components `α = 0, 1, 2`
- slots `3, 4, 5`: imaginary part of the velocity components `α = 0, 1, 2`
- slots `6, 7`: real and imaginary part of the equilibrium temperature. -/
noncomputable abbrev BulkVelL2 := Fin 8 → BulkL2

private lemma integrable_exp_neg_const_normSq3_vh {c : ℝ} (hc : 0 < c) :
    Integrable (fun k : Vec3 => Real.exp (-(c * normSq3 k))) volume := by
  have hFac : (fun k : Vec3 => Real.exp (-(c * normSq3 k))) =
      fun k => ∏ i : Fin 3, Real.exp (-(c * (k i) ^ 2)) := by
    funext k
    unfold normSq3 dot3
    simp_rw [← sq]
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
  rw [hFac]
  have h1D : Integrable (fun u : ℝ => Real.exp (-(c * u ^ 2))) volume := by
    simpa [neg_mul] using integrable_exp_neg_mul_sq hc
  have hVol : (volume : Measure Vec3) = Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ)) := rfl
  rw [hVol]
  exact Integrable.fintype_prod fun _ : Fin 3 => h1D

private lemma memLp_integrable_mul_fun {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => f x * g x) μ :=
  hf.integrable_mul hg

private lemma fin8_norm_sq_split_eq_ex (e x : BulkVelL2)
    (he : ∀ r : Fin 8, r.1 < 6 → e r = 0)
    (hx : ∀ r : Fin 8, 6 ≤ r.1 → x r = 0) :
    (∑ r : Fin 8, ‖(e + x) r‖ ^ 2) = (∑ r : Fin 8, ‖x r‖ ^ 2) + (‖e 6‖ ^ 2 + ‖e 7‖ ^ 2) := by
  have h1 : ∀ r : Fin 8, ‖(e + x) r‖ ^ 2 = ‖x r‖ ^ 2 + ‖e r‖ ^ 2 := fun r => by
    by_cases hr : r.1 < 6
    · rw [Pi.add_apply, he r hr, zero_add, norm_zero, zero_pow two_ne_zero, add_zero]
    · rw [Pi.add_apply, hx r (by omega), add_zero, norm_zero, zero_pow two_ne_zero, zero_add]
  simp_rw [h1, Finset.sum_add_distrib]
  congr 1
  rw [Fin.sum_univ_eight]
  simp only [he 0 (by decide), he 1 (by decide), he 2 (by decide), he 3 (by decide),
    he 4 (by decide), he 5 (by decide), norm_zero, zero_pow two_ne_zero, zero_add]

private lemma integrable_add_fun {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x => f x + g x) μ :=
  hf.add hg

private lemma lp_finset_sum_smul_coeFn {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m : ℕ} (cs : Fin m → ℝ) (fs : Fin m → Lp ℝ 2 μ) :
    ((∑ i : Fin m, cs i • fs i : Lp ℝ 2 μ) : Ω → ℝ) =ᵐ[μ]
      fun ω => ∑ i : Fin m, cs i * (fs i : Ω → ℝ) ω := by
  induction m with
  | zero =>
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with ω hω
    simpa using hω
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    filter_upwards [Lp.coeFn_add (∑ i : Fin k, cs i.castSucc • fs i.castSucc)
        (cs (Fin.last k) • fs (Fin.last k)),
      Lp.coeFn_smul (cs (Fin.last k)) (fs (Fin.last k)),
      ih (fun i => cs i.castSucc) (fun i => fs i.castSucc)] with ω h1 h2 h3
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, Fin.sum_univ_castSucc]

private lemma normSq3_nonneg_vh (x : Vec3) : 0 ≤ normSq3 x := by
  unfold normSq3 dot3
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

private lemma normSq3_eq_sum_vh (x : Vec3) : normSq3 x = ∑ i : Fin 3, (x i) ^ 2 := by
  unfold normSq3 dot3
  exact Finset.sum_congr rfl fun i _ => (sq (x i)).symm

private lemma normSq3_pos_of_ne_zero_vh {k : Vec3} (hk : k ≠ 0) : 0 < normSq3 k := by
  refine lt_of_le_of_ne (normSq3_nonneg_vh k) (Ne.symm fun h0 => hk ?_)
  rw [normSq3_eq_sum_vh, Fin.sum_univ_three] at h0
  funext i; fin_cases i <;> simp <;>
    nlinarith [sq_nonneg (k 0), sq_nonneg (k 1), sq_nonneg (k 2)]

private lemma normSq3_smul_vh (c : ℝ) (k : Vec3) : normSq3 (c • k) = c ^ 2 * normSq3 k := by
  rw [normSq3_eq_sum_vh, normSq3_eq_sum_vh, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow]

private lemma normSq3_continuous_vh : Continuous (fun k : Vec3 => normSq3 k) := by
  have hEq : (fun k : Vec3 => normSq3 k) = fun k => ∑ i : Fin 3, (k i) ^ 2 :=
    funext normSq3_eq_sum_vh
  rw [hEq]
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2

private lemma continuous_smul_vec3_vh (c : ℝ) : Continuous (fun k : Vec3 => c • k) :=
  continuous_pi fun i => continuous_const.mul (continuous_apply i)

private lemma continuous_smul_vec3_fst_vh (c : ℝ) : Continuous (fun p : Vec3 × ℝ => c • p.1) :=
  continuous_pi fun i => continuous_const.mul ((continuous_apply i).comp continuous_fst)

private lemma normSq3_transverseProj_le_vh (k g : Vec3) :
    normSq3 (transverseProj k g) ≤ normSq3 g := by
  by_cases hk : normSq3 k = 0
  · unfold transverseProj
    have h0 : (fun i : Fin 3 => g i - dot3 k g / normSq3 k * k i) = g :=
      funext fun i => by simp [hk]
    rw [h0]
  · have hEq := (bulk_angular_and_wavelength_scaling_proof 1 1 k g
      zero_lt_one zero_lt_one hk).1
    have hpos : 0 < normSq3 k := lt_of_le_of_ne (normSq3_nonneg_vh k) (Ne.symm hk)
    have hsq : 0 ≤ (dot3 k g) ^ 2 / normSq3 k := div_nonneg (sq_nonneg _) hpos.le
    linarith

private lemma transverseProj_smul_vh {c : ℝ} (hc : c ≠ 0) (k g : Vec3) :
    transverseProj (c • k) g = transverseProj k g := by
  have hdot : dot3 (c • k) g = c * dot3 k g := by
    unfold dot3; simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
  have hns : normSq3 (c • k) = c ^ 2 * normSq3 k := normSq3_smul_vh c k
  funext i
  unfold transverseProj
  rw [hdot, hns, Pi.smul_apply, smul_eq_mul]
  by_cases hq : normSq3 k = 0
  · simp [hq]
  · field_simp [hc, hq]

private lemma fourierTransform3D_bound_vh (φ : Vec3 → ℝ) (k : Vec3) :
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

private lemma fourierTransform3D_continuous_vh (φ : Vec3 → ℝ) (hφ : Integrable φ volume) :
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

private lemma fourierTransform3D_zero_vh (φ : Vec3 → ℝ) :
    fourierTransform3D φ 0 = ((∫ x : Vec3, φ x : ℝ) : ℂ) := by
  unfold fourierTransform3D
  have hdot : ∀ x : Vec3, dot3 0 x = 0 := fun x => by unfold dot3; simp
  simp_rw [hdot, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, one_mul]
  exact integral_ofReal

/-- Interleaves the eight slots of `BulkVelL2` into one sequence in `ℓ²(ℕ)`. -/
noncomputable def interleave8 (v : BulkVelL2) (m : ℕ) : ℝ :=
  bulkL2Coord (v ⟨m % 8, Nat.mod_lt m (by norm_num)⟩) (m / 8)

lemma interleave8_add (v w : BulkVelL2) (m : ℕ) :
    interleave8 (v + w) m = interleave8 v m + interleave8 w m := by
  unfold interleave8
  exact bulkL2Coord_add _ _ _

lemma interleave8_sub (v w : BulkVelL2) (m : ℕ) :
    interleave8 (v - w) m = interleave8 v m - interleave8 w m := by
  unfold interleave8
  exact bulkL2Coord_sub _ _ _

lemma interleave8_smul (c : ℝ) (v : BulkVelL2) (m : ℕ) :
    interleave8 (c • v) m = c * interleave8 v m := by
  unfold interleave8
  exact bulkL2Coord_smul c _ _

lemma interleave8_zero (m : ℕ) : interleave8 0 m = 0 := by
  unfold interleave8
  exact bulkL2Coord_zero _

lemma interleave8_sum {ι : Type*} (s : Finset ι) (v : ι → BulkVelL2) (m : ℕ) :
    interleave8 (∑ i ∈ s, v i) m = ∑ i ∈ s, interleave8 (v i) m := by
  unfold interleave8
  rw [Finset.sum_apply, bulkL2Coord_sum]

private lemma hasSum_slot8 (r : Fin 8) (x y : BulkL2) :
    HasSum (fun m : ℕ => if m % 8 = r.1 then bulkL2Coord x (m / 8) * bulkL2Coord y (m / 8) else 0)
      (inner ℝ x y) := by
  let emb : ℕ → ℕ := fun n => 8 * n + r.1
  have hr : r.1 < 8 := r.2
  have hinj : Function.Injective emb := fun a b h => by dsimp [emb] at h; omega
  have hBase := bulkL2Coord_hasSum x y
  have hComp : (fun n : ℕ => if emb n % 8 = r.1 then
      bulkL2Coord x (emb n / 8) * bulkL2Coord y (emb n / 8) else 0) =
      fun n => bulkL2Coord x n * bulkL2Coord y n := by
    funext n
    have h1 : emb n % 8 = r.1 := by dsimp [emb]; omega
    have h2 : emb n / 8 = n := by dsimp [emb]; omega
    simp [h1, h2]
  rw [← hComp] at hBase
  refine (Function.Injective.hasSum_iff hinj ?_).mp hBase
  intro m hm
  have hne : m % 8 ≠ r.1 := by
    intro heq
    apply hm
    refine ⟨m / 8, ?_⟩
    dsimp [emb]; omega
  simp [hne]

/-- Parseval identity for eight slots:
`∑' m, interleave8 v m * interleave8 w m = ∑ r : Fin 8, inner ℝ (v r) (w r)`. -/
lemma interleave8_hasSum (v w : BulkVelL2) :
    HasSum (fun m : ℕ => interleave8 v m * interleave8 w m)
      (∑ r : Fin 8, inner ℝ (v r) (w r)) := by
  have hSum : HasSum (fun m : ℕ => ∑ r : Fin 8,
      if m % 8 = r.1 then bulkL2Coord (v r) (m / 8) * bulkL2Coord (w r) (m / 8) else 0)
      (∑ r : Fin 8, inner ℝ (v r) (w r)) :=
    hasSum_sum fun r _ => hasSum_slot8 r (v r) (w r)
  refine hSum.congr_fun fun m => ?_
  let r₀ : Fin 8 := ⟨m % 8, Nat.mod_lt m (by norm_num)⟩
  rw [Finset.sum_eq_single r₀]
  · simp [r₀, interleave8]
  · intro r _ hne
    have hval : m % 8 ≠ r.1 := fun h => hne (Fin.ext h.symm)
    simp [hval]
  · intro h; exact absurd (Finset.mem_univ r₀) h

lemma interleave8_summable_sq (v : BulkVelL2) :
    Summable (fun m : ℕ => (interleave8 v m) ^ 2) := by
  simpa [sq] using (interleave8_hasSum v v).summable

lemma interleave8_tsum_sq (v : BulkVelL2) :
    (∑' m : ℕ, (interleave8 v m) ^ 2) = ∑ r : Fin 8, ‖v r‖ ^ 2 := by
  have h := (interleave8_hasSum v v).tsum_eq
  simpa [sq, real_inner_self_eq_norm_sq] using h

/-- The Gaussian series `∑_m interleave8 v m * ω m` on `(ℕ → ℝ, gaussSeqLaw)`. -/
noncomputable def iso8Raw (v : BulkVelL2) : (ℕ → ℝ) → ℝ :=
  gaussSeqSum (interleave8 v) (interleave8_summable_sq v)

lemma iso8Raw_hasLaw (v : BulkVelL2) :
    HasLaw (iso8Raw v)
      (gaussianReal 0 (NNReal.mk (∑ r : Fin 8, ‖v r‖ ^ 2)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
      gaussSeqLaw := by
  have h := gaussSeqSum_hasLaw (interleave8_summable_sq v)
  have hEq : NNReal.mk (∑' m, (interleave8 v m) ^ 2) (tsum_nonneg fun _ => sq_nonneg _) =
      NNReal.mk (∑ r : Fin 8, ‖v r‖ ^ 2) (Finset.sum_nonneg fun _ _ => sq_nonneg _) := by
    ext; exact interleave8_tsum_sq v
  rwa [hEq] at h

lemma iso8Raw_memLp (v : BulkVelL2) : MemLp (iso8Raw v) 2 gaussSeqLaw := by
  have hL := iso8Raw_hasLaw v
  have hSq : Integrable (fun ω => (iso8Raw v ω) ^ 2) gaussSeqLaw := by
    have h1 : Integrable (fun x : ℝ => x ^ 2)
        (gaussianReal 0 (NNReal.mk (∑ r : Fin 8, ‖v r‖ ^ 2)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _))) :=
      (memLp_id_gaussianReal 2).integrable_sq
    rw [← hL.map_eq] at h1
    exact h1.comp_aemeasurable hL.aemeasurable
  exact (memLp_two_iff_integrable_sq hL.aemeasurable.aestronglyMeasurable).mpr hSq

lemma iso8Raw_integral_sq (v : BulkVelL2) :
    (∫ ω, (iso8Raw v ω) ^ 2 ∂gaussSeqLaw) = ∑ r : Fin 8, ‖v r‖ ^ 2 := by
  have hL := iso8Raw_hasLaw v
  have hEq := integral_map hL.aemeasurable
    (by fun_prop : Continuous fun x : ℝ => x ^ 2).aestronglyMeasurable
  rw [hL.map_eq] at hEq
  have hVar := variance_id_gaussianReal (μ := 0)
    (v := NNReal.mk (∑ r : Fin 8, ‖v r‖ ^ 2) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  rw [variance_eq_integral measurable_id.aemeasurable] at hVar
  simp only [integral_id_gaussianReal, id_eq, sub_zero, NNReal.coe_mk] at hVar
  rw [← hEq, hVar]

noncomputable def iso8Fun (v : BulkVelL2) : Lp ℝ 2 gaussSeqLaw :=
  (iso8Raw_memLp v).toLp (iso8Raw v)

lemma iso8Fun_coeFn (v : BulkVelL2) :
    (iso8Fun v : (ℕ → ℝ) → ℝ) =ᵐ[gaussSeqLaw] iso8Raw v :=
  (iso8Raw_memLp v).coeFn_toLp

lemma iso8Fun_norm_sq (v : BulkVelL2) :
    ‖iso8Fun v‖ ^ 2 = ∑ r : Fin 8, ‖v r‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have hAe : (fun ω => inner ℝ ((iso8Fun v : (ℕ → ℝ) → ℝ) ω) ((iso8Fun v : (ℕ → ℝ) → ℝ) ω)) =ᵐ[gaussSeqLaw]
      fun ω => (iso8Raw v ω) ^ 2 := by
    filter_upwards [iso8Fun_coeFn v] with ω hω
    rw [hω, RCLike.inner_apply, conj_trivial, sq]
  rw [integral_congr_ae hAe, iso8Raw_integral_sq v]

lemma iso8Fun_add (v w : BulkVelL2) :
    iso8Fun (v + w) = iso8Fun v + iso8Fun w := by
  apply Lp.ext
  have hSum2 : Summable (fun m => (∑ i : Fin 2, (![1, 1] : Fin 2 → ℝ) i *
      (![interleave8 v, interleave8 w] : Fin 2 → ℕ → ℝ) i m) ^ 2) := by
    refine (interleave8_summable_sq (v + w)).congr fun m => ?_
    simp [Fin.sum_univ_two, interleave8_add]
  have hAeSum := gaussSeqSum_finset_sum (![1, 1] : Fin 2 → ℝ)
    (![interleave8 v, interleave8 w])
    (fun i => by fin_cases i <;> [exact interleave8_summable_sq v; exact interleave8_summable_sq w])
    hSum2
  have hEqU : (fun m => ∑ i : Fin 2, (![1, 1] : Fin 2 → ℝ) i *
      (![interleave8 v, interleave8 w] : Fin 2 → ℕ → ℝ) i m) = interleave8 (v + w) := by
    funext m; simp [Fin.sum_univ_two, interleave8_add]
  have hRawAdd : iso8Raw (v + w) =ᵐ[gaussSeqLaw] fun ω => iso8Raw v ω + iso8Raw w ω := by
    have hCon : gaussSeqSum (fun m => ∑ i : Fin 2, (![1, 1] : Fin 2 → ℝ) i *
        (![interleave8 v, interleave8 w] : Fin 2 → ℕ → ℝ) i m) hSum2 = iso8Raw (v + w) := by
      unfold iso8Raw; congr 1
    rw [hCon] at hAeSum
    filter_upwards [hAeSum] with ω hω
    simpa [Fin.sum_univ_two, iso8Raw] using hω
  filter_upwards [iso8Fun_coeFn (v + w), Lp.coeFn_add (iso8Fun v) (iso8Fun w),
    iso8Fun_coeFn v, iso8Fun_coeFn w, hRawAdd] with ω h1 h2 h3 h4 h5
  rw [h1, h2, Pi.add_apply, h3, h4, h5]

lemma iso8Fun_smul (c : ℝ) (v : BulkVelL2) :
    iso8Fun (c • v) = c • iso8Fun v := by
  apply Lp.ext
  have hSum1 : Summable (fun m => (∑ i : Fin 1, (fun _ => c) i *
      (fun _ => interleave8 v) i m) ^ 2) := by
    refine (interleave8_summable_sq (c • v)).congr fun m => ?_
    simp [interleave8_smul]
  have hAeSum := gaussSeqSum_finset_sum (fun _ : Fin 1 => c) (fun _ : Fin 1 => interleave8 v)
    (fun _ => interleave8_summable_sq v) hSum1
  have hEqU : (fun m => ∑ i : Fin 1, (fun _ => c) i * (fun _ => interleave8 v) i m) =
      interleave8 (c • v) := by
    funext m; simp [interleave8_smul]
  have hRawSmul : iso8Raw (c • v) =ᵐ[gaussSeqLaw] fun ω => c * iso8Raw v ω := by
    have hCon : gaussSeqSum (fun m => ∑ i : Fin 1, (fun _ => c) i *
        (fun _ => interleave8 v) i m) hSum1 = iso8Raw (c • v) := by
      unfold iso8Raw; congr 1
    rw [hCon] at hAeSum
    filter_upwards [hAeSum] with ω hω
    simpa [Fin.sum_univ_one, iso8Raw] using hω
  filter_upwards [iso8Fun_coeFn (c • v), Lp.coeFn_smul c (iso8Fun v),
    iso8Fun_coeFn v, hRawSmul] with ω h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, h4]

/-- The Gaussian map `iso8 : BulkVelL2 →L[ℝ] Lp ℝ 2 gaussSeqLaw`. It is linear and continuous, and its values are centered
Gaussian variables on `(ℕ → ℝ, gaussSeqLaw)`. The fields below, for all tests, times and scales, are images under this map. -/
noncomputable def iso8 : BulkVelL2 →L[ℝ] Lp ℝ 2 gaussSeqLaw :=
  LinearMap.mkContinuous
    { toFun := iso8Fun
      map_add' := iso8Fun_add
      map_smul' := iso8Fun_smul }
    (Real.sqrt 8)
    (fun v => by
      have hSq : ‖iso8Fun v‖ ^ 2 ≤ (Real.sqrt 8 * ‖v‖) ^ 2 := by
        rw [iso8Fun_norm_sq v, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)]
        calc ∑ r : Fin 8, ‖v r‖ ^ 2
            ≤ ∑ _r : Fin 8, ‖v‖ ^ 2 :=
              Finset.sum_le_sum fun r _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v r) 2
          _ = 8 * ‖v‖ ^ 2 := by simp [Finset.sum_const, Fintype.card_fin]
      change ‖iso8Fun v‖ ≤ Real.sqrt 8 * ‖v‖
      nlinarith [norm_nonneg (iso8Fun v), mul_nonneg (Real.sqrt_nonneg 8) (norm_nonneg v)])

lemma iso8_coeFn (v : BulkVelL2) :
    ((iso8 v : Lp ℝ 2 gaussSeqLaw) : (ℕ → ℝ) → ℝ) =ᵐ[gaussSeqLaw] iso8Raw v :=
  iso8Fun_coeFn v

lemma iso8_norm_sq (v : BulkVelL2) :
    ‖iso8 v‖ ^ 2 = ∑ r : Fin 8, ‖v r‖ ^ 2 :=
  iso8Fun_norm_sq v

lemma iso8_inner (v w : BulkVelL2) :
    inner ℝ (iso8 v) (iso8 w) = ∑ r : Fin 8, inner ℝ (v r) (w r) := by
  have h1 := iso8_norm_sq (v + w)
  have h2 := iso8_norm_sq v
  have h3 := iso8_norm_sq w
  rw [map_add, norm_add_sq_real] at h1
  have hRhs : (∑ r : Fin 8, ‖(v + w) r‖ ^ 2) =
      (∑ r : Fin 8, ‖v r‖ ^ 2) + 2 * (∑ r : Fin 8, inner ℝ (v r) (w r)) +
      (∑ r : Fin 8, ‖w r‖ ^ 2) := by
    have hpt : ∀ r : Fin 8, ‖(v + w) r‖ ^ 2 = ‖v r‖ ^ 2 + 2 * inner ℝ (v r) (w r) + ‖w r‖ ^ 2 :=
      fun r => by rw [Pi.add_apply, norm_add_sq_real]
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hRhs] at h1
  linarith

lemma iso8_hasLaw (v : BulkVelL2) :
    HasLaw ((iso8 v : Lp ℝ 2 gaussSeqLaw) : (ℕ → ℝ) → ℝ)
      (gaussianReal 0 (NNReal.mk (∑ r : Fin 8, ‖v r‖ ^ 2)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
      gaussSeqLaw :=
  (iso8Raw_hasLaw v).congr (iso8_coeFn v)

lemma iso8_centered (v : BulkVelL2) :
    Integrable ((iso8 v : Lp ℝ 2 gaussSeqLaw) : (ℕ → ℝ) → ℝ) gaussSeqLaw ∧
    (∫ ω, ((iso8 v : Lp ℝ 2 gaussSeqLaw) : (ℕ → ℝ) → ℝ) ω ∂gaussSeqLaw) = 0 := by
  have hL := iso8_hasLaw v
  have hInt : Integrable ((iso8 v : Lp ℝ 2 gaussSeqLaw) : (ℕ → ℝ) → ℝ) gaussSeqLaw := by
    have h1 : Integrable (fun x : ℝ => x)
        (gaussianReal 0 (NNReal.mk (∑ r : Fin 8, ‖v r‖ ^ 2)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _))) :=
      (memLp_id_gaussianReal 1).integrable le_rfl
    rw [← hL.map_eq] at h1
    exact h1.comp_aemeasurable hL.aemeasurable
  have hVal : (∫ ω, ((iso8 v : Lp ℝ 2 gaussSeqLaw) : (ℕ → ℝ) → ℝ) ω ∂gaussSeqLaw) = 0 := by
    have hEq := integral_map hL.aemeasurable measurable_id.aestronglyMeasurable
    simp only [id_eq] at hEq
    rw [hL.map_eq, integral_id_gaussianReal] at hEq
    exact hEq.symm
  exact ⟨hInt, hVal⟩

/-! ### Projection orthogonal to `k` on complex vectors, and the kernel `velRespKernel` -/

lemma transverseProjC_re (k : Vec3) (v : Fin 3 → ℂ) (α : Fin 3) :
    (transverseProjC k v α).re = transverseProj k (fun j => (v j).re) α := by
  unfold transverseProjC transverseProj dot3
  have hSumRe : (∑ j : Fin 3, (k j : ℂ) * v j).re = ∑ j : Fin 3, k j * (v j).re := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => by simp
  have hDivRe : ((∑ j : Fin 3, (k j : ℂ) * v j) / (normSq3 k : ℂ)).re =
      (∑ j : Fin 3, k j * (v j).re) / normSq3 k := by
    rw [Complex.div_ofReal_re, hSumRe]
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero, hDivRe]

lemma transverseProjC_im (k : Vec3) (v : Fin 3 → ℂ) (α : Fin 3) :
    (transverseProjC k v α).im = transverseProj k (fun j => (v j).im) α := by
  unfold transverseProjC transverseProj dot3
  have hSumIm : (∑ j : Fin 3, (k j : ℂ) * v j).im = ∑ j : Fin 3, k j * (v j).im := by
    rw [Complex.im_sum]
    refine Finset.sum_congr rfl fun j _ => by simp
  have hDivIm : ((∑ j : Fin 3, (k j : ℂ) * v j) / (normSq3 k : ℂ)).im =
      (∑ j : Fin 3, k j * (v j).im) / normSq3 k := by
    rw [Complex.div_ofReal_im, hSumIm]
  simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    zero_add, hDivIm]

lemma transverseProjC_smul {c : ℝ} (hc : c ≠ 0) (k : Vec3) (v : Fin 3 → ℂ) :
    transverseProjC (c • k) v = transverseProjC k v := by
  funext α
  apply Complex.ext
  · rw [transverseProjC_re, transverseProjC_re, transverseProj_smul_vh hc]
  · rw [transverseProjC_im, transverseProjC_im, transverseProj_smul_vh hc]

lemma transverseProjC_scale_vec (k : Vec3) (z : ℂ) (g : Vec3) (α : Fin 3) :
    transverseProjC k (fun j => z * (g j : ℂ)) α = z * (transverseProj k g α : ℂ) := by
  unfold transverseProjC transverseProj dot3
  have hSum : (∑ j : Fin 3, (k j : ℂ) * (z * (g j : ℂ))) =
      z * ((∑ j : Fin 3, k j * g j : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by push_cast; ring
  rw [hSum, mul_div_assoc, mul_assoc, ← mul_sub]
  push_cast; rfl

lemma transverseProjC_parallel_eq_zero {k : Vec3} (hk : k ≠ 0) (c : ℂ) (α : Fin 3) :
    transverseProjC k (fun j => c * (k j : ℂ)) α = 0 := by
  unfold transverseProjC
  have hq : (normSq3 k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (normSq3_pos_of_ne_zero_vh hk).ne'
  have hSum : (∑ j : Fin 3, (k j : ℂ) * (c * (k j : ℂ))) = c * (normSq3 k : ℂ) := by
    rw [normSq3_eq_sum_vh, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by push_cast; ring
  rw [hSum, mul_div_cancel_right₀ c hq, sub_self]

lemma transverseProjC_norm_sq_le (k : Vec3) (v : Fin 3 → ℂ) :
    (∑ α : Fin 3, ‖transverseProjC k v α‖ ^ 2) ≤ ∑ α : Fin 3, ‖v α‖ ^ 2 := by
  have hLhs : (∑ α : Fin 3, ‖transverseProjC k v α‖ ^ 2) =
      normSq3 (transverseProj k (fun j => (v j).re)) +
      normSq3 (transverseProj k (fun j => (v j).im)) := by
    rw [normSq3_eq_sum_vh, normSq3_eq_sum_vh, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply, transverseProjC_re, transverseProjC_im]; ring
  have hRhs : (∑ α : Fin 3, ‖v α‖ ^ 2) =
      normSq3 (fun j => (v j).re) + normSq3 (fun j => (v j).im) := by
    rw [normSq3_eq_sum_vh, normSq3_eq_sum_vh, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [hLhs, hRhs]
  exact add_le_add (normSq3_transverseProj_le_vh k _) (normSq3_transverseProj_le_vh k _)

lemma velRespKernel_zero_left (D ν q s : ℝ) : velRespKernel D ν q 0 s = 0 := by
  unfold velRespKernel
  rw [Set.Icc_self, Measure.restrict_singleton, Real.volume_singleton, zero_smul,
    integral_zero_measure]

lemma velRespKernel_nonneg (D ν q t s : ℝ) : 0 ≤ velRespKernel D ν q t s := by
  unfold velRespKernel
  exact setIntegral_nonneg measurableSet_Icc fun _ _ => (Real.exp_pos _).le

lemma velRespKernel_pos {D ν q t : ℝ} (ht : 0 < t) (s : ℝ) : 0 < velRespKernel D ν q t s := by
  unfold velRespKernel
  set m : ℝ := Real.exp (-(|D * q| * t + |ν * q| * (t + |s|)))
  have hm_pos : 0 < m := Real.exp_pos _
  have hCont : Continuous (fun r : ℝ => Real.exp (-(D * q * r + ν * q * |(t - r) - s|))) := by
    fun_prop
  have hInt : IntegrableOn (fun r : ℝ => Real.exp (-(D * q * r + ν * q * |(t - r) - s|)))
      (Set.Icc 0 t) := hCont.continuousOn.integrableOn_Icc
  have hConstInt : IntegrableOn (fun _ : ℝ => m) (Set.Icc 0 t) :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hLe : ∀ r ∈ Set.Icc (0 : ℝ) t, m ≤ Real.exp (-(D * q * r + ν * q * |(t - r) - s|)) := by
    intro r hr
    refine Real.exp_le_exp.mpr ?_
    have h1 : D * q * r ≤ |D * q| * t := by
      calc D * q * r ≤ |D * q * r| := le_abs_self _
        _ = |D * q| * |r| := abs_mul _ _
        _ = |D * q| * r := by rw [abs_of_nonneg hr.1]
        _ ≤ |D * q| * t := mul_le_mul_of_nonneg_left hr.2 (abs_nonneg _)
    have h2 : |(t - r) - s| ≤ t + |s| := by
      calc |(t - r) - s| ≤ |t - r| + |s| := abs_sub _ _
        _ = (t - r) + |s| := by rw [abs_of_nonneg (by linarith [hr.2])]
        _ ≤ t + |s| := by linarith [hr.1]
    have h3 : ν * q * |(t - r) - s| ≤ |ν * q| * (t + |s|) := by
      calc ν * q * |(t - r) - s| ≤ |ν * q| * |(t - r) - s| :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)
        _ ≤ |ν * q| * (t + |s|) := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    linarith
  have hMono := setIntegral_mono_on hConstInt hInt measurableSet_Icc hLe
  rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
    ENNReal.toReal_ofReal (by linarith), sub_zero] at hMono
  exact lt_of_lt_of_le (mul_pos ht hm_pos) hMono

private lemma setIntegral_Icc_comp_mul_pos_vh {A b : ℝ} (hA : 0 < A) (f : ℝ → ℝ) :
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

/-- Scaling of `velRespKernel` in time:
`velRespKernel D ν (A * q) t s = A⁻¹ * velRespKernel D ν q (A * t) (A * s)` for `A > 0`. -/
lemma velRespKernel_scale (D ν q : ℝ) {A : ℝ} (hA : 0 < A) (t s : ℝ) :
    velRespKernel D ν (A * q) t s = A⁻¹ * velRespKernel D ν q (A * t) (A * s) := by
  unfold velRespKernel
  rw [← setIntegral_Icc_comp_mul_pos_vh hA (b := t) (f := fun u : ℝ =>
    Real.exp (-(D * q * u + ν * q * |(A * t - u) - A * s|)))]
  refine setIntegral_congr_fun measurableSet_Icc fun r _ => ?_
  congr 1; congr 1
  have hAbs : |(A * t - A * r) - A * s| = A * |(t - r) - s| := by
    rw [show (A * t - A * r) - A * s = A * ((t - r) - s) by ring, abs_mul, abs_of_pos hA]
  rw [hAbs]; ring

private lemma setIntegral_Icc_sub_left_vh {t : ℝ} (f : ℝ → ℝ) :
    (∫ u in Set.Icc (0 : ℝ) t, f (t - u)) = ∫ r in Set.Icc (0 : ℝ) t, f r := by
  rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc]
  have hCh := integral_sub_left_eq_self (fun r => (Set.Icc (0 : ℝ) t).indicator f r) volume t
  rw [← hCh]
  congr 1; funext u
  by_cases hu : u ∈ Set.Icc (0 : ℝ) t
  · have htu : t - u ∈ Set.Icc (0 : ℝ) t := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    rw [Set.indicator_of_mem hu, Set.indicator_of_mem htu]
  · have htu : t - u ∉ Set.Icc (0 : ℝ) t := fun h => hu ⟨by linarith [h.2], by linarith [h.1]⟩
    rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem htu]

/-- The inner product in `τ` of `causalOUKernel D ν q τ t` and `eqOUKernel (ν * q) s τ` equals
`velRespKernel D ν q t s = ∫_{r ∈ [0, t]} exp(-(D q r + ν q |(t - r) - s|)) dr`
for `D > 0`, `ν > 0`, `q > 0`, `t ≥ 0` and every real `s`. -/
lemma causalOUKernel_eqOUKernel_inner_eq
    {D ν q t : ℝ} (_hD : 0 < D) (hν : 0 < ν) (hq : 0 < q) (_ht : 0 ≤ t) (s : ℝ) :
    Integrable (fun τ : ℝ => causalOUKernel D ν q τ t * eqOUKernel (ν * q) s τ) volume ∧
    (∫ τ : ℝ, causalOUKernel D ν q τ t * eqOUKernel (ν * q) s τ) =
      velRespKernel D ν q t s := by
  have hνq : 0 < ν * q := mul_pos hν hq
  let μI : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) t)
  have : SigmaFinite μI := inferInstance
  let F : ℝ × ℝ → ℝ := fun p =>
    if p.2 ≤ p.1 ∧ p.2 ≤ s then
      (2 * (ν * q)) * Real.exp (-(D * q * (t - p.1) + ν * q * (p.1 - p.2) + ν * q * (s - p.2)))
    else 0
  have hF_nn : ∀ p : ℝ × ℝ, 0 ≤ F p := fun p => by
    dsimp [F]; split_ifs
    · positivity
    · exact le_rfl
  have hF_meas : AEStronglyMeasurable F (μI.prod volume) := by
    have hSet : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1 ∧ p.2 ≤ s} :=
      (measurableSet_le measurable_snd measurable_fst).inter
        (measurableSet_le measurable_snd measurable_const)
    have hExpr : Measurable (fun p : ℝ × ℝ =>
        (2 * (ν * q)) * Real.exp (-(D * q * (t - p.1) + ν * q * (p.1 - p.2) + ν * q * (s - p.2)))) := by
      fun_prop
    exact (Measurable.ite hSet hExpr measurable_const).aestronglyMeasurable
  -- Inner integral over τ for fixed u ∈ [0, t]
  have hInner_tau : ∀ u : ℝ,
      Integrable (fun τ : ℝ => F (u, τ)) volume ∧
      (∫ τ : ℝ, F (u, τ)) = Real.exp (-(D * q * (t - u) + ν * q * |u - s|)) := by
    intro u
    have hBase := integral_Iic_exp_two_rate hνq (u := u) (v := s)
    have hEq : (fun τ : ℝ => F (u, τ)) =
        (Set.Iic (min u s)).indicator (fun τ =>
          Real.exp (-(D * q * (t - u))) * ((2 * (ν * q)) * Real.exp (-(ν * q * (u + s - 2 * τ))))) := by
      funext τ
      dsimp only [F]
      by_cases hτ : τ ≤ min u s
      · have h1 : τ ≤ u ∧ τ ≤ s := ⟨hτ.trans (min_le_left u s), hτ.trans (min_le_right u s)⟩
        rw [Set.indicator_of_mem (Set.mem_Iic.mpr hτ), ite_eq_left h1]
        rw [show Real.exp (-(D * q * (t - u))) * ((2 * (ν * q)) * Real.exp (-(ν * q * (u + s - 2 * τ)))) =
            (2 * (ν * q)) * (Real.exp (-(D * q * (t - u))) * Real.exp (-(ν * q * (u + s - 2 * τ)))) by ring,
          ← Real.exp_add]
        congr 2; ring
      · have hnot : ¬ (τ ≤ u ∧ τ ≤ s) := fun h => hτ (le_min h.1 h.2)
        rw [Set.indicator_of_notMem (mt Set.mem_Iic.mp hτ), ite_eq_right hnot]
    rw [hEq]
    refine ⟨(integrable_indicator_iff measurableSet_Iic).mpr (hBase.1.const_mul _), ?_⟩
    rw [integral_indicator measurableSet_Iic, integral_const_mul, hBase.2, ← Real.exp_add]
    congr 1; ring
  -- Product integrability of F on μI.prod volume
  have hF_int : Integrable F (μI.prod volume) := by
    rw [integrable_prod_iff hF_meas]
    refine ⟨ae_of_all _ fun u => (hInner_tau u).1, ?_⟩
    have hEqNorm : (fun u : ℝ => ∫ τ : ℝ, ‖F (u, τ)‖) =
        fun u => Real.exp (-(D * q * (t - u) + ν * q * |u - s|)) := by
      funext u
      have hnn : (fun τ : ℝ => ‖F (u, τ)‖) = fun τ => F (u, τ) :=
        funext fun τ => Real.norm_of_nonneg (hF_nn (u, τ))
      rw [hnn, (hInner_tau u).2]
    rw [hEqNorm]
    exact (by fun_prop : Continuous fun u : ℝ =>
      Real.exp (-(D * q * (t - u) + ν * q * |u - s|))).continuousOn.integrableOn_Icc
  -- Inner integral over u ∈ [0, t] for fixed τ equals causalOUKernel * eqOUKernel
  have hInner_u : ∀ τ : ℝ,
      (∫ u : ℝ, F (u, τ) ∂μI) = causalOUKernel D ν q τ t * eqOUKernel (ν * q) s τ := by
    intro τ
    unfold causalOUKernel eqOUKernel
    by_cases hτs : τ ≤ s
    · rw [ite_eq_left ⟨hνq, hτs⟩]
      have hsq : Real.sqrt (2 * ν * q) * Real.sqrt (2 * (ν * q)) = 2 * (ν * q) := by
        rw [mul_assoc 2 ν q, Real.mul_self_sqrt (by positivity)]
      have hPull : (∫ u in Set.Icc (0 : ℝ) t, F (u, τ)) =
          (Real.sqrt (2 * ν * q) * Real.sqrt (2 * (ν * q)) * Real.exp (-(ν * q * (s - τ)))) *
            ∫ u in Set.Icc (0 : ℝ) t,
              if τ ≤ u then Real.exp (-(D * q * (t - u) + ν * q * (u - τ))) else 0 := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Icc fun u _ => ?_
        dsimp only [F]
        by_cases hτu : τ ≤ u
        · rw [ite_eq_left ⟨hτu, hτs⟩, ite_eq_left hτu, hsq]
          calc (2 * (ν * q)) * Real.exp (-(D * q * (t - u) + ν * q * (u - τ) + ν * q * (s - τ)))
              = (2 * (ν * q)) * (Real.exp (-(ν * q * (s - τ))) *
                  Real.exp (-(D * q * (t - u) + ν * q * (u - τ)))) := by
                rw [← Real.exp_add]; congr 2; ring
            _ = (2 * (ν * q) * Real.exp (-(ν * q * (s - τ)))) *
                  Real.exp (-(D * q * (t - u) + ν * q * (u - τ))) := by ring
        · rw [ite_eq_right (fun h => hτu h.1), ite_eq_right hτu, mul_zero]
      dsimp only [μI]
      rw [hPull]; ring
    · rw [ite_eq_right (fun h => hτs h.2), mul_zero]
      have h0 : ∀ u : ℝ, F (u, τ) = 0 := fun u => ite_eq_right (fun h => hτs h.2)
      simp_rw [h0, integral_zero]
  -- Exchange the integrals by Fubini
  have hIntTau : Integrable (fun τ : ℝ => ∫ u : ℝ, F (u, τ) ∂μI) volume :=
    hF_int.integral_prod_right
  have hFub := integral_prod_symm F hF_int
  have hFub1 := integral_prod F hF_int
  have hEqFun : (fun τ : ℝ => ∫ u : ℝ, F (u, τ) ∂μI) =
      fun τ => causalOUKernel D ν q τ t * eqOUKernel (ν * q) s τ :=
    funext hInner_u
  refine ⟨hEqFun ▸ hIntTau, ?_⟩
  rw [← hEqFun, ← hFub, hFub1]
  have h1 : (∫ u : ℝ, (∫ τ : ℝ, F (u, τ)) ∂μI) =
      ∫ u in Set.Icc (0 : ℝ) t, Real.exp (-(D * q * (t - u) + ν * q * |u - s|)) := by
    refine setIntegral_congr_fun measurableSet_Icc fun u _ => (hInner_tau u).2
  rw [h1]
  unfold velRespKernel
  have hSub := setIntegral_Icc_sub_left_vh (t := t)
    (f := fun r : ℝ => Real.exp (-(D * q * r + ν * q * |(t - r) - s|)))
  rw [← hSub]
  refine setIntegral_congr_fun measurableSet_Icc fun u _ => ?_
  congr 2; congr 1
  rw [sub_sub_cancel]

/-! ### Stationary velocity features `velFeature8` and `velFeature8Phys` -/

noncomputable def velScale (A : ℝ) : ℝ :=
  A ^ (-((3 : ℝ) / 4)) * (2 * Real.pi) ^ (-((3 : ℝ) / 2))

private lemma velScale_sq {A : ℝ} (hA : 0 < A) :
    (velScale A) ^ 2 = A ^ (-((3 : ℝ) / 2)) * (2 * Real.pi) ^ (-(3 : ℝ)) := by
  unfold velScale
  have h1 : (A ^ (-((3 : ℝ) / 4))) ^ 2 = A ^ (-((3 : ℝ) / 2)) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hA.le]; congr 1; norm_num
  have h2 : ((2 * Real.pi) ^ (-((3 : ℝ) / 2))) ^ 2 = (2 * Real.pi) ^ (-(3 : ℝ)) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; congr 1; norm_num
  rw [mul_pow, h1, h2]

private lemma velScale_one : velScale 1 = (2 * Real.pi) ^ (-((3 : ℝ) / 2)) := by
  unfold velScale; simp

/-- Real part of the velocity feature for the component `α` at the scale `A > 0`. The velocity `U(w, s)` itself has `A = 1`. -/
noncomputable def velReFn (ν : ℝ) (w : Vec3 → Vec3) (A s : ℝ) (α : Fin 3) (p : Vec3 × ℝ) : ℝ :=
  if p.1 = 0 then 0
  else velScale A *
    (transverseProjC p.1 (vecFourierTransform3D w (A ^ (-((1 : ℝ) / 2)) • p.1)) α).re *
    eqOUKernel (ν * normSq3 p.1) s p.2

/-- Imaginary part of the velocity feature for the component `α` at the scale `A > 0`. -/
noncomputable def velImFn (ν : ℝ) (w : Vec3 → Vec3) (A s : ℝ) (α : Fin 3) (p : Vec3 × ℝ) : ℝ :=
  if p.1 = 0 then 0
  else velScale A *
    (transverseProjC p.1 (vecFourierTransform3D w (A ^ (-((1 : ℝ) / 2)) • p.1)) α).im *
    eqOUKernel (ν * normSq3 p.1) s p.2

private lemma eqOUKernel_measurable_vel (ν s : ℝ) :
    Measurable (fun p : Vec3 × ℝ => eqOUKernel (ν * normSq3 p.1) s p.2) := by
  unfold eqOUKernel
  have hq : Measurable (fun p : Vec3 × ℝ => ν * normSq3 p.1) :=
    measurable_const.mul (normSq3_continuous_vh.measurable.comp measurable_fst)
  have hSet : MeasurableSet {p : Vec3 × ℝ | 0 < ν * normSq3 p.1 ∧ p.2 ≤ s} :=
    (measurableSet_lt measurable_const hq).inter (measurableSet_le measurable_snd measurable_const)
  refine Measurable.ite hSet ?_ measurable_const
  exact (Real.continuous_sqrt.measurable.comp (measurable_const.mul hq)).mul
    (Real.continuous_exp.measurable.comp ((hq.mul (measurable_const.sub measurable_snd)).neg))

private lemma transverseProj_vec_measurable (w : Vec3 → Vec3) (hw : AdmissibleVecProbe w)
    (A : ℝ) (α : Fin 3) :
    Measurable (fun k : Vec3 =>
      (transverseProjC k (vecFourierTransform3D w (A ^ (-((1 : ℝ) / 2)) • k)) α).re) ∧
    Measurable (fun k : Vec3 =>
      (transverseProjC k (vecFourierTransform3D w (A ^ (-((1 : ℝ) / 2)) • k)) α).im) := by
  have hVecRe : ∀ j : Fin 3, Measurable (fun k : Vec3 =>
      (vecFourierTransform3D w (A ^ (-((1 : ℝ) / 2)) • k) j).re) := fun j =>
    (Complex.continuous_re.comp ((fourierTransform3D_continuous_vh _ (hw j).1).comp
      (continuous_smul_vec3_vh _))).measurable
  have hVecIm : ∀ j : Fin 3, Measurable (fun k : Vec3 =>
      (vecFourierTransform3D w (A ^ (-((1 : ℝ) / 2)) • k) j).im) := fun j =>
    (Complex.continuous_im.comp ((fourierTransform3D_continuous_vh _ (hw j).1).comp
      (continuous_smul_vec3_vh _))).measurable
  have hDotRe : Measurable (fun k : Vec3 =>
      dot3 k (fun j => (vecFourierTransform3D w (A ^ (-((1 : ℝ) / 2)) • k) j).re)) := by
    unfold dot3
    exact Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).mul (hVecRe j)
  have hDotIm : Measurable (fun k : Vec3 =>
      dot3 k (fun j => (vecFourierTransform3D w (A ^ (-((1 : ℝ) / 2)) • k) j).im)) := by
    unfold dot3
    exact Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).mul (hVecIm j)
  constructor
  · have hEq : (fun k : Vec3 =>
        (transverseProjC k (vecFourierTransform3D w (A ^ (-((1 : ℝ) / 2)) • k)) α).re) =
        fun k => (vecFourierTransform3D w (A ^ (-((1 : ℝ) / 2)) • k) α).re -
          dot3 k (fun j => (vecFourierTransform3D w (A ^ (-((1 : ℝ) / 2)) • k) j).re) /
            normSq3 k * k α := funext fun k => transverseProjC_re k _ α
    rw [hEq]
    exact (hVecRe α).sub ((hDotRe.div normSq3_continuous_vh.measurable).mul (measurable_pi_apply α))
  · have hEq : (fun k : Vec3 =>
        (transverseProjC k (vecFourierTransform3D w (A ^ (-((1 : ℝ) / 2)) • k)) α).im) =
        fun k => (vecFourierTransform3D w (A ^ (-((1 : ℝ) / 2)) • k) α).im -
          dot3 k (fun j => (vecFourierTransform3D w (A ^ (-((1 : ℝ) / 2)) • k) j).im) /
            normSq3 k * k α := funext fun k => transverseProjC_im k _ α
    rw [hEq]
    exact (hVecIm α).sub ((hDotIm.div normSq3_continuous_vh.measurable).mul (measurable_pi_apply α))

lemma velReFn_memLp
    {ν : ℝ} (hν : 0 < ν) (w : Vec3 → Vec3) (hw : AdmissibleVecProbe w)
    {A : ℝ} (hA : 0 < A) (s : ℝ) (α : Fin 3) :
    MemLp (velReFn ν w A s α) 2 (volume.prod volume) := by
  have hSet : MeasurableSet {p : Vec3 × ℝ | p.1 = 0} :=
    measurableSet_eq_fun measurable_fst measurable_const
  have hMeas : AEStronglyMeasurable (velReFn ν w A s α) (volume.prod volume) :=
    (Measurable.ite hSet measurable_const
      ((measurable_const.mul ((transverseProj_vec_measurable w hw A α).1.comp measurable_fst)).mul
        (eqOUKernel_measurable_vel ν s))).aestronglyMeasurable
  have hMeas2 : AEStronglyMeasurable (fun x : Vec3 × ℝ => (velReFn ν w A s α x) ^ 2) (volume.prod volume) :=
    hMeas.pow 2
  rw [memLp_two_iff_integrable_sq hMeas, integrable_prod_iff hMeas2]
  have hAE_ne : ∀ᵐ k : Vec3 ∂volume, k ≠ 0 := by rw [ae_iff]; simp
  refine ⟨?_, ?_⟩
  · filter_upwards [hAE_ne] with k hk
    have hOU := (eqOUKernel_inner_eq (mul_pos hν (normSq3_pos_of_ne_zero_vh hk)) s s).1
    have hEq : (fun τ : ℝ => (velReFn ν w A s α (k, τ)) ^ 2) =
        fun τ => ((velScale A) ^ 2 *
          ((transverseProjC k (vecFourierTransform3D w (A ^ (-((1 : ℝ) / 2)) • k)) α).re) ^ 2) *
          (eqOUKernel (ν * normSq3 k) s τ * eqOUKernel (ν * normSq3 k) s τ) := by
      funext τ; dsimp [velReFn]; simp only [ite_eq_right hk]; ring
    rw [hEq]; exact hOU.const_mul _
  · have hSlice : (fun k : Vec3 => ∫ τ : ℝ, ‖(velReFn ν w A s α (k, τ)) ^ 2‖) =ᵐ[volume]
        fun k => (velScale A) ^ 2 *
          ((transverseProjC k (vecFourierTransform3D w (A ^ (-((1 : ℝ) / 2)) • k)) α).re) ^ 2 := by
      filter_upwards [hAE_ne] with k hk
      have hOU := eqOUKernel_inner_eq (mul_pos hν (normSq3_pos_of_ne_zero_vh hk)) s s
      have hEq : (fun τ : ℝ => ‖(velReFn ν w A s α (k, τ)) ^ 2‖) =
          fun τ => ((velScale A) ^ 2 *
            ((transverseProjC k (vecFourierTransform3D w (A ^ (-((1 : ℝ) / 2)) • k)) α).re) ^ 2) *
            (eqOUKernel (ν * normSq3 k) s τ * eqOUKernel (ν * normSq3 k) s τ) := by
        funext τ; rw [Real.norm_of_nonneg (sq_nonneg _)]
        dsimp [velReFn]; simp only [ite_eq_right hk]; ring
      rw [hEq, integral_const_mul, hOU.2, sub_self, abs_zero, mul_zero, neg_zero, Real.exp_zero, mul_one]
    refine Integrable.congr ?_ hSlice.symm
    have hDom : Integrable (fun k : Vec3 => (velScale A) ^ 2 *
        ∑ β : Fin 3, ‖fourierTransform3D (fun x => w x β) (A ^ (-((1 : ℝ) / 2)) • k)‖ ^ 2) volume := by
      refine (integrable_finsetSum _ fun β _ => ?_).const_mul _
      exact (hw β).2.comp_smul (Real.rpow_pos_of_pos hA _).ne'
    refine hDom.mono'
      ((measurable_const.mul ((transverseProj_vec_measurable w hw A α).1.pow_const 2)).aestronglyMeasurable)
      (ae_of_all _ fun k => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have h1 : ((transverseProjC k (vecFourierTransform3D w (A ^ (-((1 : ℝ) / 2)) • k)) α).re) ^ 2 ≤
        ‖transverseProjC k (vecFourierTransform3D w (A ^ (-((1 : ℝ) / 2)) • k)) α‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
    have h2 : ‖transverseProjC k (vecFourierTransform3D w (A ^ (-((1 : ℝ) / 2)) • k)) α‖ ^ 2 ≤
        ∑ β : Fin 3, ‖transverseProjC k (vecFourierTransform3D w (A ^ (-((1 : ℝ) / 2)) • k)) β‖ ^ 2 :=
      Finset.single_le_sum
        (f := fun β : Fin 3 => ‖transverseProjC k (vecFourierTransform3D w (A ^ (-((1 : ℝ) / 2)) • k)) β‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ α)
    exact (h1.trans h2).trans (transverseProjC_norm_sq_le k _)

lemma velImFn_memLp
    {ν : ℝ} (hν : 0 < ν) (w : Vec3 → Vec3) (hw : AdmissibleVecProbe w)
    {A : ℝ} (hA : 0 < A) (s : ℝ) (α : Fin 3) :
    MemLp (velImFn ν w A s α) 2 (volume.prod volume) := by
  have hSet : MeasurableSet {p : Vec3 × ℝ | p.1 = 0} :=
    measurableSet_eq_fun measurable_fst measurable_const
  have hMeas : AEStronglyMeasurable (velImFn ν w A s α) (volume.prod volume) :=
    (Measurable.ite hSet measurable_const
      ((measurable_const.mul ((transverseProj_vec_measurable w hw A α).2.comp measurable_fst)).mul
        (eqOUKernel_measurable_vel ν s))).aestronglyMeasurable
  have hMeas2 : AEStronglyMeasurable (fun x : Vec3 × ℝ => (velImFn ν w A s α x) ^ 2) (volume.prod volume) :=
    hMeas.pow 2
  rw [memLp_two_iff_integrable_sq hMeas, integrable_prod_iff hMeas2]
  have hAE_ne : ∀ᵐ k : Vec3 ∂volume, k ≠ 0 := by rw [ae_iff]; simp
  refine ⟨?_, ?_⟩
  · filter_upwards [hAE_ne] with k hk
    have hOU := (eqOUKernel_inner_eq (mul_pos hν (normSq3_pos_of_ne_zero_vh hk)) s s).1
    have hEq : (fun τ : ℝ => (velImFn ν w A s α (k, τ)) ^ 2) =
        fun τ => ((velScale A) ^ 2 *
          ((transverseProjC k (vecFourierTransform3D w (A ^ (-((1 : ℝ) / 2)) • k)) α).im) ^ 2) *
          (eqOUKernel (ν * normSq3 k) s τ * eqOUKernel (ν * normSq3 k) s τ) := by
      funext τ; dsimp [velImFn]; simp only [ite_eq_right hk]; ring
    rw [hEq]; exact hOU.const_mul _
  · have hSlice : (fun k : Vec3 => ∫ τ : ℝ, ‖(velImFn ν w A s α (k, τ)) ^ 2‖) =ᵐ[volume]
        fun k => (velScale A) ^ 2 *
          ((transverseProjC k (vecFourierTransform3D w (A ^ (-((1 : ℝ) / 2)) • k)) α).im) ^ 2 := by
      filter_upwards [hAE_ne] with k hk
      have hOU := eqOUKernel_inner_eq (mul_pos hν (normSq3_pos_of_ne_zero_vh hk)) s s
      have hEq : (fun τ : ℝ => ‖(velImFn ν w A s α (k, τ)) ^ 2‖) =
          fun τ => ((velScale A) ^ 2 *
            ((transverseProjC k (vecFourierTransform3D w (A ^ (-((1 : ℝ) / 2)) • k)) α).im) ^ 2) *
            (eqOUKernel (ν * normSq3 k) s τ * eqOUKernel (ν * normSq3 k) s τ) := by
        funext τ; rw [Real.norm_of_nonneg (sq_nonneg _)]
        dsimp [velImFn]; simp only [ite_eq_right hk]; ring
      rw [hEq, integral_const_mul, hOU.2, sub_self, abs_zero, mul_zero, neg_zero, Real.exp_zero, mul_one]
    refine Integrable.congr ?_ hSlice.symm
    have hDom : Integrable (fun k : Vec3 => (velScale A) ^ 2 *
        ∑ β : Fin 3, ‖fourierTransform3D (fun x => w x β) (A ^ (-((1 : ℝ) / 2)) • k)‖ ^ 2) volume := by
      refine (integrable_finsetSum _ fun β _ => ?_).const_mul _
      exact (hw β).2.comp_smul (Real.rpow_pos_of_pos hA _).ne'
    refine hDom.mono'
      ((measurable_const.mul ((transverseProj_vec_measurable w hw A α).2.pow_const 2)).aestronglyMeasurable)
      (ae_of_all _ fun k => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have h1 : ((transverseProjC k (vecFourierTransform3D w (A ^ (-((1 : ℝ) / 2)) • k)) α).im) ^ 2 ≤
        ‖transverseProjC k (vecFourierTransform3D w (A ^ (-((1 : ℝ) / 2)) • k)) α‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2
    have h2 : ‖transverseProjC k (vecFourierTransform3D w (A ^ (-((1 : ℝ) / 2)) • k)) α‖ ^ 2 ≤
        ∑ β : Fin 3, ‖transverseProjC k (vecFourierTransform3D w (A ^ (-((1 : ℝ) / 2)) • k)) β‖ ^ 2 :=
      Finset.single_le_sum
        (f := fun β : Fin 3 => ‖transverseProjC k (vecFourierTransform3D w (A ^ (-((1 : ℝ) / 2)) • k)) β‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ α)
    exact (h1.trans h2).trans (transverseProjC_norm_sq_le k _)

/-- The velocity feature `U_A(w, s)` at the scale `A > 0`. Slots `0..2` hold the real parts and slots `3..5` the imaginary parts.
Slots `6, 7` are `0`. -/
noncomputable def velFeature8Phys
    (ν : ℝ) (hν : 0 < ν) (w : Vec3 → Vec3) (hw : AdmissibleVecProbe w)
    (A : ℝ) (hA : 0 < A) (s : ℝ) : BulkVelL2 :=
  fun r =>
    match r.1 with
    | 0 => (velReFn_memLp hν w hw hA s 0).toLp (velReFn ν w A s 0)
    | 1 => (velReFn_memLp hν w hw hA s 1).toLp (velReFn ν w A s 1)
    | 2 => (velReFn_memLp hν w hw hA s 2).toLp (velReFn ν w A s 2)
    | 3 => (velImFn_memLp hν w hw hA s 0).toLp (velImFn ν w A s 0)
    | 4 => (velImFn_memLp hν w hw hA s 1).toLp (velImFn ν w A s 1)
    | 5 => (velImFn_memLp hν w hw hA s 2).toLp (velImFn ν w A s 2)
    | _ => 0

/-- The velocity feature `U(w, s)`, which is the case `A = 1`. -/
noncomputable def velFeature8
    (ν : ℝ) (hν : 0 < ν) (w : Vec3 → Vec3) (hw : AdmissibleVecProbe w) (s : ℝ) : BulkVelL2 :=
  velFeature8Phys ν hν w hw 1 one_pos s

lemma velFeature8Phys_one (ν : ℝ) (hν : 0 < ν) (w : Vec3 → Vec3) (hw : AdmissibleVecProbe w) (s : ℝ) :
    velFeature8Phys ν hν w hw 1 one_pos s = velFeature8 ν hν w hw s := rfl

private lemma fin8_sum_vel_eq (f : Fin 8 → ℝ) :
    (∑ r : Fin 8, f r) =
      (∑ α : Fin 3, (f ⟨α.1, by omega⟩ + f ⟨3 + α.1, by omega⟩)) + f 6 + f 7 := by
  simp only [Fin.sum_univ_eight, Fin.sum_univ_three]
  change f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 =
    (f 0 + f 3) + (f 1 + f 4) + (f 2 + f 5) + f 6 + f 7
  ring

/-- Inner product of two velocity features:
`⟪velFeature8Phys A w₁ t, velFeature8Phys A w₂ s⟫ = solenoidalVelCrossCov ν w₁ w₂ (A t) (A s)`
for `A > 0`, admissible `w₁, w₂` and all real `t, s`. The case `A = 1` is `velFeature8`. -/
lemma velFeature8Phys_inner
    {ν : ℝ} (hν : 0 < ν)
    (w₁ w₂ : Vec3 → Vec3) (hw₁ : AdmissibleVecProbe w₁) (hw₂ : AdmissibleVecProbe w₂)
    {A : ℝ} (hA : 0 < A) (t s : ℝ) :
    (∑ r : Fin 8, inner ℝ (velFeature8Phys ν hν w₁ hw₁ A hA t r)
        (velFeature8Phys ν hν w₂ hw₂ A hA s r)) =
      solenoidalVelCrossCov ν w₁ w₂ (A * t) (A * s) := by
  rw [fin8_sum_vel_eq]
  have h6 : velFeature8Phys ν hν w₁ hw₁ A hA t 6 = 0 := rfl
  have h7 : velFeature8Phys ν hν w₁ hw₁ A hA t 7 = 0 := rfl
  rw [h6, h7, inner_zero_left, inner_zero_left, add_zero, add_zero]
  have hComp : ∀ α : Fin 3,
      inner ℝ (velFeature8Phys ν hν w₁ hw₁ A hA t ⟨α.1, by omega⟩)
        (velFeature8Phys ν hν w₂ hw₂ A hA s ⟨α.1, by omega⟩) +
      inner ℝ (velFeature8Phys ν hν w₁ hw₁ A hA t ⟨3 + α.1, by omega⟩)
        (velFeature8Phys ν hν w₂ hw₂ A hA s ⟨3 + α.1, by omega⟩) =
      ∫ p : Vec3 × ℝ, (velReFn ν w₁ A t α p * velReFn ν w₂ A s α p +
        velImFn ν w₁ A t α p * velImFn ν w₂ A s α p) ∂(volume.prod volume) := by
    intro α
    have hR : velFeature8Phys ν hν w₁ hw₁ A hA t ⟨α.1, by omega⟩ =
        (velReFn_memLp hν w₁ hw₁ hA t α).toLp (velReFn ν w₁ A t α) := by fin_cases α <;> rfl
    have hR2 : velFeature8Phys ν hν w₂ hw₂ A hA s ⟨α.1, by omega⟩ =
        (velReFn_memLp hν w₂ hw₂ hA s α).toLp (velReFn ν w₂ A s α) := by fin_cases α <;> rfl
    have hI : velFeature8Phys ν hν w₁ hw₁ A hA t ⟨3 + α.1, by omega⟩ =
        (velImFn_memLp hν w₁ hw₁ hA t α).toLp (velImFn ν w₁ A t α) := by fin_cases α <;> rfl
    have hI2 : velFeature8Phys ν hν w₂ hw₂ A hA s ⟨3 + α.1, by omega⟩ =
        (velImFn_memLp hν w₂ hw₂ hA s α).toLp (velImFn ν w₂ A s α) := by fin_cases α <;> rfl
    rw [hR, hR2, hI, hI2, L2.inner_def, L2.inner_def]
    have hAeR : (fun p : Vec3 × ℝ =>
        inner ℝ ((velReFn_memLp hν w₁ hw₁ hA t α).toLp _ p)
          ((velReFn_memLp hν w₂ hw₂ hA s α).toLp _ p)) =ᵐ[volume.prod volume]
        fun p => velReFn ν w₁ A t α p * velReFn ν w₂ A s α p := by
      filter_upwards [(velReFn_memLp hν w₁ hw₁ hA t α).coeFn_toLp,
        (velReFn_memLp hν w₂ hw₂ hA s α).coeFn_toLp] with p h1 h2
      rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
    have hAeI : (fun p : Vec3 × ℝ =>
        inner ℝ ((velImFn_memLp hν w₁ hw₁ hA t α).toLp _ p)
          ((velImFn_memLp hν w₂ hw₂ hA s α).toLp _ p)) =ᵐ[volume.prod volume]
        fun p => velImFn ν w₁ A t α p * velImFn ν w₂ A s α p := by
      filter_upwards [(velImFn_memLp hν w₁ hw₁ hA t α).coeFn_toLp,
        (velImFn_memLp hν w₂ hw₂ hA s α).coeFn_toLp] with p h1 h2
      rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [integral_congr_ae hAeR, integral_congr_ae hAeI,
      ← integral_add (memLp_integrable_mul_fun (velReFn_memLp hν w₁ hw₁ hA t α) (velReFn_memLp hν w₂ hw₂ hA s α))
        (memLp_integrable_mul_fun (velImFn_memLp hν w₁ hw₁ hA t α) (velImFn_memLp hν w₂ hw₂ hA s α))]
  simp_rw [hComp]
  have hIntEach : ∀ α : Fin 3, Integrable (fun p : Vec3 × ℝ =>
      velReFn ν w₁ A t α p * velReFn ν w₂ A s α p +
      velImFn ν w₁ A t α p * velImFn ν w₂ A s α p) (volume.prod volume) := fun α =>
    (memLp_integrable_mul_fun (velReFn_memLp hν w₁ hw₁ hA t α) (velReFn_memLp hν w₂ hw₂ hA s α)).add
      (memLp_integrable_mul_fun (velImFn_memLp hν w₁ hw₁ hA t α) (velImFn_memLp hν w₂ hw₂ hA s α))
  rw [← integral_finsetSum Finset.univ (fun α _ => hIntEach α)]
  rw [MeasureTheory.integral_prod _ (integrable_finsetSum _ fun α _ => hIntEach α)]
  have hAE_ne : ∀ᵐ k : Vec3 ∂volume, k ≠ 0 := by rw [ae_iff]; simp
  have hOuter : (fun k : Vec3 => ∫ τ : ℝ, ∑ α : Fin 3,
      (velReFn ν w₁ A t α (k, τ) * velReFn ν w₂ A s α (k, τ) +
       velImFn ν w₁ A t α (k, τ) * velImFn ν w₂ A s α (k, τ))) =ᵐ[volume]
      fun k => (velScale A) ^ 2 *
        ((∑ α : Fin 3,
          transverseProjC k (vecFourierTransform3D w₁ (A ^ (-((1 : ℝ) / 2)) • k)) α *
          starRingEnd ℂ (transverseProjC k (vecFourierTransform3D w₂ (A ^ (-((1 : ℝ) / 2)) • k)) α)).re *
         Real.exp (-(ν * normSq3 k * |t - s|))) := by
    filter_upwards [hAE_ne] with k hk
    have hOU := eqOUKernel_inner_eq (mul_pos hν (normSq3_pos_of_ne_zero_vh hk)) t s
    have hSlice : (fun τ : ℝ => ∑ α : Fin 3,
        (velReFn ν w₁ A t α (k, τ) * velReFn ν w₂ A s α (k, τ) +
         velImFn ν w₁ A t α (k, τ) * velImFn ν w₂ A s α (k, τ))) =
        fun τ => ((velScale A) ^ 2 *
          (∑ α : Fin 3,
            transverseProjC k (vecFourierTransform3D w₁ (A ^ (-((1 : ℝ) / 2)) • k)) α *
            starRingEnd ℂ (transverseProjC k (vecFourierTransform3D w₂ (A ^ (-((1 : ℝ) / 2)) • k)) α)).re) *
          (eqOUKernel (ν * normSq3 k) t τ * eqOUKernel (ν * normSq3 k) s τ) := by
      funext τ
      rw [Complex.re_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ => ?_
      dsimp only [velReFn, velImFn]
      simp only [ite_eq_right hk, Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add]
      ring
    rw [hSlice, integral_const_mul, hOU.2]; ring
  rw [integral_congr_ae hOuter, integral_const_mul, velScale_sq hA]
  -- Change of variables k = √A • p
  have hSqrtPos : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
  have hCh := Measure.integral_comp_smul (volume : Measure Vec3)
    (fun k : Vec3 =>
      (∑ α : Fin 3,
        transverseProjC k (vecFourierTransform3D w₁ (A ^ (-((1 : ℝ) / 2)) • k)) α *
        starRingEnd ℂ (transverseProjC k (vecFourierTransform3D w₂ (A ^ (-((1 : ℝ) / 2)) • k)) α)).re *
      Real.exp (-(ν * normSq3 k * |t - s|)))
    (Real.sqrt A)
  simp only [Module.finrank_fin_fun, abs_inv, abs_pow, abs_of_pos hSqrtPos, smul_eq_mul] at hCh
  have hInvScale : A ^ (-((3 : ℝ) / 2)) * ((Real.sqrt A) ^ 3) = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (A ^ ((1 : ℝ) / 2)) 3, ← Real.rpow_mul hA.le,
      ← Real.rpow_add hA]
    norm_num
  have hSubInt : (∫ k : Vec3,
      (∑ α : Fin 3,
        transverseProjC k (vecFourierTransform3D w₁ (A ^ (-((1 : ℝ) / 2)) • k)) α *
        starRingEnd ℂ (transverseProjC k (vecFourierTransform3D w₂ (A ^ (-((1 : ℝ) / 2)) • k)) α)).re *
      Real.exp (-(ν * normSq3 k * |t - s|))) =
      ((Real.sqrt A) ^ 3) * ∫ p : Vec3,
        (∑ α : Fin 3,
          transverseProjC p (vecFourierTransform3D w₁ p) α *
          starRingEnd ℂ (transverseProjC p (vecFourierTransform3D w₂ p) α)).re *
        Real.exp (-(ν * normSq3 p * |A * t - A * s|)) := by
    have hMul : ((Real.sqrt A) ^ 3) *
        (((Real.sqrt A) ^ 3)⁻¹ * ∫ k : Vec3,
          (∑ α : Fin 3,
            transverseProjC k (vecFourierTransform3D w₁ (A ^ (-((1 : ℝ) / 2)) • k)) α *
            starRingEnd ℂ (transverseProjC k (vecFourierTransform3D w₂ (A ^ (-((1 : ℝ) / 2)) • k)) α)).re *
          Real.exp (-(ν * normSq3 k * |t - s|))) =
        ∫ k : Vec3,
          (∑ α : Fin 3,
            transverseProjC k (vecFourierTransform3D w₁ (A ^ (-((1 : ℝ) / 2)) • k)) α *
            starRingEnd ℂ (transverseProjC k (vecFourierTransform3D w₂ (A ^ (-((1 : ℝ) / 2)) • k)) α)).re *
          Real.exp (-(ν * normSq3 k * |t - s|)) := by
      rw [← mul_assoc, mul_inv_cancel₀ (pow_pos hSqrtPos 3).ne', one_mul]
    rw [← hMul, ← hCh]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    have hCancel : A ^ (-((1 : ℝ) / 2)) • (Real.sqrt A • p) = p := by
      rw [smul_smul, Real.sqrt_eq_rpow, ← Real.rpow_add hA]
      norm_num
    have hAbs : |A * t - A * s| = A * |t - s| := by
      rw [show A * t - A * s = A * (t - s) by ring, abs_mul, abs_of_pos hA]
    dsimp only
    rw [hCancel, transverseProjC_smul hSqrtPos.ne', transverseProjC_smul hSqrtPos.ne',
      normSq3_smul_vh, Real.sq_sqrt hA.le, hAbs]
    congr 2; congr 1; ring
  rw [hSubInt]
  unfold solenoidalVelCrossCov integral3D
  calc A ^ (-((3 : ℝ) / 2)) * (2 * Real.pi) ^ (-(3 : ℝ)) *
        (Real.sqrt A ^ 3 * ∫ p : Vec3,
          (∑ α : Fin 3,
            transverseProjC p (vecFourierTransform3D w₁ p) α *
            starRingEnd ℂ (transverseProjC p (vecFourierTransform3D w₂ p) α)).re *
          Real.exp (-(ν * normSq3 p * |A * t - A * s|)))
      = (A ^ (-((3 : ℝ) / 2)) * Real.sqrt A ^ 3) * (2 * Real.pi) ^ (-(3 : ℝ)) *
        ∫ p : Vec3,
          (∑ α : Fin 3,
            transverseProjC p (vecFourierTransform3D w₁ p) α *
            starRingEnd ℂ (transverseProjC p (vecFourierTransform3D w₂ p) α)).re *
          Real.exp (-(ν * normSq3 p * |A * t - A * s|)) := by ring
    _ = (2 * Real.pi) ^ (-(3 : ℝ)) *
        ∫ p : Vec3,
          (∑ α : Fin 3,
            transverseProjC p (vecFourierTransform3D w₁ p) α *
            starRingEnd ℂ (transverseProjC p (vecFourierTransform3D w₂ p) α)).re *
          Real.exp (-(ν * normSq3 p * |A * t - A * s|)) := by rw [hInvScale, one_mul]

lemma velFeature8_inner
    {ν : ℝ} (hν : 0 < ν)
    (w₁ w₂ : Vec3 → Vec3) (hw₁ : AdmissibleVecProbe w₁) (hw₂ : AdmissibleVecProbe w₂)
    (t s : ℝ) :
    (∑ r : Fin 8, inner ℝ (velFeature8 ν hν w₁ hw₁ t r) (velFeature8 ν hν w₂ hw₂ s r)) =
      solenoidalVelCrossCov ν w₁ w₂ t s := by
  simpa [velFeature8, one_mul] using velFeature8Phys_inner hν w₁ w₂ hw₁ hw₂ one_pos t s

/-- If the Fourier transform `ŵ(k)` is parallel to `k` for every `k` (a gradient), then `velFeature8Phys` is zero on `w`. For
`A = 1` this is the same statement for `velFeature8`. -/
lemma velFeature8Phys_eq_zero_of_longitudinal
    {ν : ℝ} (hν : 0 < ν) (w : Vec3 → Vec3) (hw : AdmissibleVecProbe w)
    (hLong : ∀ k : Vec3, ∃ c : ℂ, ∀ α : Fin 3, fourierTransform3D (fun x => w x α) k = c * (k α : ℂ))
    {A : ℝ} (hA : 0 < A) (s : ℝ) :
    velFeature8Phys ν hν w hw A hA s = 0 := by
  have hProj0 : ∀ (k : Vec3) (α : Fin 3), k ≠ 0 →
      transverseProjC k (vecFourierTransform3D w (A ^ (-((1 : ℝ) / 2)) • k)) α = 0 := by
    intro k α hk
    obtain ⟨c, hc⟩ := hLong (A ^ (-((1 : ℝ) / 2)) • k)
    have hVec : vecFourierTransform3D w (A ^ (-((1 : ℝ) / 2)) • k) =
        fun j => (c * (A ^ (-((1 : ℝ) / 2)) : ℝ)) * (k j : ℂ) := by
      funext j
      change fourierTransform3D (fun x => w x j) (A ^ (-((1 : ℝ) / 2)) • k) = _
      rw [hc j]; simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]; ring
    rw [hVec]
    exact transverseProjC_parallel_eq_zero hk _ α
  funext r
  fin_cases r
  · change (velReFn_memLp hν w hw hA s 0).toLp (velReFn ν w A s 0) = 0
    apply Lp.ext
    filter_upwards [(velReFn_memLp hν w hw hA s 0).coeFn_toLp, Lp.coeFn_zero ℝ 2 (volume.prod volume)] with p h1 h2
    rw [h1, h2, Pi.zero_apply]; dsimp [velReFn]
    by_cases hk : p.1 = 0
    · simp [hk]
    · simp only [ite_eq_right hk, hProj0 p.1 0 hk, Complex.zero_re, mul_zero, zero_mul]
  · change (velReFn_memLp hν w hw hA s 1).toLp (velReFn ν w A s 1) = 0
    apply Lp.ext
    filter_upwards [(velReFn_memLp hν w hw hA s 1).coeFn_toLp, Lp.coeFn_zero ℝ 2 (volume.prod volume)] with p h1 h2
    rw [h1, h2, Pi.zero_apply]; dsimp [velReFn]
    by_cases hk : p.1 = 0
    · simp [hk]
    · simp only [ite_eq_right hk, hProj0 p.1 1 hk, Complex.zero_re, mul_zero, zero_mul]
  · change (velReFn_memLp hν w hw hA s 2).toLp (velReFn ν w A s 2) = 0
    apply Lp.ext
    filter_upwards [(velReFn_memLp hν w hw hA s 2).coeFn_toLp, Lp.coeFn_zero ℝ 2 (volume.prod volume)] with p h1 h2
    rw [h1, h2, Pi.zero_apply]; dsimp [velReFn]
    by_cases hk : p.1 = 0
    · simp [hk]
    · simp only [ite_eq_right hk, hProj0 p.1 2 hk, Complex.zero_re, mul_zero, zero_mul]
  · change (velImFn_memLp hν w hw hA s 0).toLp (velImFn ν w A s 0) = 0
    apply Lp.ext
    filter_upwards [(velImFn_memLp hν w hw hA s 0).coeFn_toLp, Lp.coeFn_zero ℝ 2 (volume.prod volume)] with p h1 h2
    rw [h1, h2, Pi.zero_apply]; dsimp [velImFn]
    by_cases hk : p.1 = 0
    · simp [hk]
    · simp only [ite_eq_right hk, hProj0 p.1 0 hk, Complex.zero_im, mul_zero, zero_mul]
  · change (velImFn_memLp hν w hw hA s 1).toLp (velImFn ν w A s 1) = 0
    apply Lp.ext
    filter_upwards [(velImFn_memLp hν w hw hA s 1).coeFn_toLp, Lp.coeFn_zero ℝ 2 (volume.prod volume)] with p h1 h2
    rw [h1, h2, Pi.zero_apply]; dsimp [velImFn]
    by_cases hk : p.1 = 0
    · simp [hk]
    · simp only [ite_eq_right hk, hProj0 p.1 1 hk, Complex.zero_im, mul_zero, zero_mul]
  · change (velImFn_memLp hν w hw hA s 2).toLp (velImFn ν w A s 2) = 0
    apply Lp.ext
    filter_upwards [(velImFn_memLp hν w hw hA s 2).coeFn_toLp, Lp.coeFn_zero ℝ 2 (volume.prod volume)] with p h1 h2
    rw [h1, h2, Pi.zero_apply]; dsimp [velImFn]
    by_cases hk : p.1 = 0
    · simp [hk]
    · simp only [ite_eq_right hk, hProj0 p.1 2 hk, Complex.zero_im, mul_zero, zero_mul]
  · rfl
  · rfl

/-! ### The feature `respFeature8` of the common response, and its heat integral -/

/-- Component `α` of the feature of the common response, `+(2π)^{-3/2} (P_k g)_α Ψ_t(k, τ)`. The sign is that of
`R_t = +∫_0^t U(p_{Dr} g, t - r) dr`. -/
noncomputable def respCompFn (D ν : ℝ) (g : Vec3) (t : ℝ) (α : Fin 3) (p : Vec3 × ℝ) : ℝ :=
  if p.1 = 0 then 0
  else (2 * Real.pi) ^ (-((3 : ℝ) / 2)) * transverseProj p.1 g α *
    causalOUKernel D ν (normSq3 p.1) p.2 t

private lemma respCompFn_aestronglyMeasurable (D ν : ℝ) (g : Vec3) (t : ℝ) (α : Fin 3) :
    AEStronglyMeasurable (respCompFn D ν g t α) (volume.prod volume) := by
  have hP_meas : Measurable (fun k : Vec3 => transverseProj k g α) := by
    unfold transverseProj dot3
    have hdot : Measurable (fun k : Vec3 => ∑ i : Fin 3, k i * g i) :=
      Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).mul measurable_const
    exact measurable_const.sub ((hdot.div normSq3_continuous_vh.measurable).mul (measurable_pi_apply α))
  -- Measurability of causalOUKernel follows from that of bulkFeatureFn
  have hPsi_meas : AEStronglyMeasurable (fun p : Vec3 × ℝ =>
      if p.1 = 0 then 0
      else (2 * Real.pi) ^ (-((3 : ℝ) / 2)) * Real.sqrt (normSq3 (transverseProj p.1 g)) *
        causalOUKernel D ν (normSq3 p.1) p.2 t) (volume.prod volume) :=
    bulkFeatureFn_aestronglyMeasurable D ν g t
  -- Express respCompFn as (transverseProj / sqrt (normSq3 transverseProj)) * bulkFeatureFn (where nonzero)
  have hEq : respCompFn D ν g t α =
      fun p =>
        (if normSq3 (transverseProj p.1 g) = 0 then 0
         else transverseProj p.1 g α / Real.sqrt (normSq3 (transverseProj p.1 g))) *
        bulkFeatureFn D ν g t p := by
    funext p
    dsimp only [respCompFn, bulkFeatureFn]
    by_cases hk : p.1 = 0
    · simp [hk]
    · simp only [ite_eq_right hk]
      by_cases hpg : normSq3 (transverseProj p.1 g) = 0
      · simp only [ite_eq_left hpg, zero_mul]
        have h0 : transverseProj p.1 g α = 0 := by
          rw [normSq3_eq_sum_vh, Fin.sum_univ_three] at hpg
          fin_cases α
          · change transverseProj p.1 g 0 = 0
            nlinarith [sq_nonneg (transverseProj p.1 g 0), sq_nonneg (transverseProj p.1 g 1), sq_nonneg (transverseProj p.1 g 2)]
          · change transverseProj p.1 g 1 = 0
            nlinarith [sq_nonneg (transverseProj p.1 g 0), sq_nonneg (transverseProj p.1 g 1), sq_nonneg (transverseProj p.1 g 2)]
          · change transverseProj p.1 g 2 = 0
            nlinarith [sq_nonneg (transverseProj p.1 g 0), sq_nonneg (transverseProj p.1 g 1), sq_nonneg (transverseProj p.1 g 2)]
        rw [h0, mul_zero, zero_mul]
      · simp only [ite_eq_right hpg]
        have hpos : 0 < Real.sqrt (normSq3 (transverseProj p.1 g)) :=
          Real.sqrt_pos.mpr (lt_of_le_of_ne (normSq3_nonneg_vh _) (Ne.symm hpg))
        have hdiv : transverseProj p.1 g α / Real.sqrt (normSq3 (transverseProj p.1 g)) *
            Real.sqrt (normSq3 (transverseProj p.1 g)) = transverseProj p.1 g α :=
          div_mul_cancel₀ _ hpos.ne'
        calc (2 * Real.pi) ^ (-((3 : ℝ) / 2)) * transverseProj p.1 g α *
              causalOUKernel D ν (normSq3 p.1) p.2 t
            = (2 * Real.pi) ^ (-((3 : ℝ) / 2)) *
              (transverseProj p.1 g α / Real.sqrt (normSq3 (transverseProj p.1 g)) *
                Real.sqrt (normSq3 (transverseProj p.1 g))) *
              causalOUKernel D ν (normSq3 p.1) p.2 t := by rw [hdiv]
          _ = transverseProj p.1 g α / Real.sqrt (normSq3 (transverseProj p.1 g)) *
              ((2 * Real.pi) ^ (-((3 : ℝ) / 2)) * Real.sqrt (normSq3 (transverseProj p.1 g)) *
                causalOUKernel D ν (normSq3 p.1) p.2 t) := by ring
  rw [hEq]
  have hNormMeas : Measurable (fun p : Vec3 × ℝ => normSq3 (transverseProj p.1 g)) := by
    have hE : (fun p : Vec3 × ℝ => normSq3 (transverseProj p.1 g)) =
        fun p => ∑ i : Fin 3, (transverseProj p.1 g i) ^ 2 := funext fun p => normSq3_eq_sum_vh _
    rw [hE]
    refine Finset.measurable_sum _ fun i _ => ?_
    have hi : Measurable (fun k : Vec3 => transverseProj k g i) := by
      unfold transverseProj dot3
      exact measurable_const.sub
        (((Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).mul measurable_const).div
          normSq3_continuous_vh.measurable).mul (measurable_pi_apply i))
    exact (hi.comp measurable_fst).pow_const 2
  have hCoeff : Measurable (fun p : Vec3 × ℝ =>
      if normSq3 (transverseProj p.1 g) = 0 then 0
      else transverseProj p.1 g α / Real.sqrt (normSq3 (transverseProj p.1 g))) :=
    Measurable.ite (measurableSet_eq_fun hNormMeas measurable_const) measurable_const
      ((hP_meas.comp measurable_fst).div (Real.continuous_sqrt.measurable.comp hNormMeas))
  exact hCoeff.aestronglyMeasurable.mul hPsi_meas

lemma respCompFn_memLp
    {D ν : ℝ} {g : Vec3} (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0)
    {t : ℝ} (ht : 0 ≤ t) (α : Fin 3) :
    MemLp (respCompFn D ν g t α) 2 (volume.prod volume) := by
  have hMeas := respCompFn_aestronglyMeasurable D ν g t α
  rw [memLp_two_iff_integrable_sq hMeas]
  have hBase : Integrable (fun p : Vec3 × ℝ => (bulkFeatureFn D ν g t p) ^ 2) (volume.prod volume) := by
    simpa [sq] using (bulkFeatureFn_mul_integral hD hν hg ht ht).1
  refine hBase.mono' (hMeas.pow 2) (ae_of_all _ fun p => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  dsimp only [respCompFn, bulkFeatureFn]
  by_cases hk : p.1 = 0
  · simp [hk]
  · simp only [ite_eq_right hk, mul_pow]
    have hcomp : (transverseProj p.1 g α) ^ 2 ≤ (Real.sqrt (normSq3 (transverseProj p.1 g))) ^ 2 := by
      rw [Real.sq_sqrt (normSq3_nonneg_vh _), normSq3_eq_sum_vh]
      exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ α)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcomp (sq_nonneg _)) (sq_nonneg _)

/-- The feature `respFeature8` of the common response for `t ≥ 0`. Slots `0, 1, 2` hold `respCompFn`, and slots `3..7` are `0`.
For `t < 0` it is zero. -/
noncomputable def respFeature8
    (D ν : ℝ) (g : Vec3) (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0) (t : ℝ) : BulkVelL2 :=
  fun r =>
    if ht : 0 ≤ t then
      match r.1 with
      | 0 => (respCompFn_memLp hD hν hg ht 0).toLp (respCompFn D ν g t 0)
      | 1 => (respCompFn_memLp hD hν hg ht 1).toLp (respCompFn D ν g t 1)
      | 2 => (respCompFn_memLp hD hν hg ht 2).toLp (respCompFn D ν g t 2)
      | _ => 0
    else 0

lemma respFeature8_inner
    {D ν : ℝ} {g : Vec3} (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    (∑ r : Fin 8, inner ℝ (respFeature8 D ν g hD hν hg t r) (respFeature8 D ν g hD hν hg s r)) =
      bulkTwoTimeCov D ν g t s := by
  have hSum : (∑ r : Fin 8, inner ℝ (respFeature8 D ν g hD hν hg t r) (respFeature8 D ν g hD hν hg s r)) =
      ∑ α : Fin 3, ∫ p : Vec3 × ℝ, respCompFn D ν g t α p * respCompFn D ν g s α p ∂(volume.prod volume) := by
    rw [fin8_sum_vel_eq]
    have hZero : ∀ r : Fin 8, 3 ≤ r.1 → respFeature8 D ν g hD hν hg t r = 0 := by
      intro r hr; fin_cases r <;> simp at hr <;> simp [respFeature8, ht]
    rw [hZero 6 (by decide), hZero 7 (by decide), inner_zero_left, inner_zero_left, add_zero, add_zero]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [hZero ⟨3 + α.1, by omega⟩ (by simp), inner_zero_left, add_zero]
    have hT : respFeature8 D ν g hD hν hg t ⟨α.1, by omega⟩ =
        (respCompFn_memLp hD hν hg ht α).toLp (respCompFn D ν g t α) := by
      fin_cases α <;> simp [respFeature8, ht]
    have hS : respFeature8 D ν g hD hν hg s ⟨α.1, by omega⟩ =
        (respCompFn_memLp hD hν hg hs α).toLp (respCompFn D ν g s α) := by
      fin_cases α <;> simp [respFeature8, hs]
    rw [hT, hS, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(respCompFn_memLp hD hν hg ht α).coeFn_toLp,
      (respCompFn_memLp hD hν hg hs α).coeFn_toLp] with p h1 h2
    rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hSum, ← integral_finsetSum Finset.univ (fun α _ =>
    memLp_integrable_mul_fun (respCompFn_memLp hD hν hg ht α) (respCompFn_memLp hD hν hg hs α))]
  have hPt : (fun p : Vec3 × ℝ => ∑ α : Fin 3, respCompFn D ν g t α p * respCompFn D ν g s α p) =
      fun p => bulkFeatureFn D ν g t p * bulkFeatureFn D ν g s p := by
    funext p
    dsimp only [respCompFn, bulkFeatureFn]
    by_cases hk : p.1 = 0
    · simp [hk]
    · simp only [ite_eq_right hk]
      have hSq : Real.sqrt (normSq3 (transverseProj p.1 g)) * Real.sqrt (normSq3 (transverseProj p.1 g)) = normSq3 (transverseProj p.1 g) :=
        Real.mul_self_sqrt (normSq3_nonneg_vh _)
      calc ∑ α : Fin 3,
            ((2 * Real.pi) ^ (-((3 : ℝ) / 2)) * transverseProj p.1 g α * causalOUKernel D ν (normSq3 p.1) p.2 t) *
            ((2 * Real.pi) ^ (-((3 : ℝ) / 2)) * transverseProj p.1 g α * causalOUKernel D ν (normSq3 p.1) p.2 s)
          = (∑ α : Fin 3, (transverseProj p.1 g α) ^ 2) *
            (((2 * Real.pi) ^ (-((3 : ℝ) / 2))) ^ 2 *
              causalOUKernel D ν (normSq3 p.1) p.2 t * causalOUKernel D ν (normSq3 p.1) p.2 s) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun α _ => by ring
        _ = normSq3 (transverseProj p.1 g) *
            (((2 * Real.pi) ^ (-((3 : ℝ) / 2))) ^ 2 *
              causalOUKernel D ν (normSq3 p.1) p.2 t * causalOUKernel D ν (normSq3 p.1) p.2 s) := by
            rw [normSq3_eq_sum_vh (transverseProj p.1 g)]
        _ = ((2 * Real.pi) ^ (-((3 : ℝ) / 2)) * Real.sqrt (normSq3 (transverseProj p.1 g)) *
              causalOUKernel D ν (normSq3 p.1) p.2 t) *
            ((2 * Real.pi) ^ (-((3 : ℝ) / 2)) * Real.sqrt (normSq3 (transverseProj p.1 g)) *
              causalOUKernel D ν (normSq3 p.1) p.2 s) := by
            (conv_lhs => rw [← hSq]); ring
  rw [hPt]
  exact (bulkFeatureFn_mul_integral hD hν hg ht hs).2

/-- Covariance of `R_t` and `U(w, s)` for `t ≥ 0`:
`⟪respFeature8 t, velFeature8 w s⟫ = +velRespCrossCov D ν g w t s`. -/
lemma respFeature8_vel_inner
    {D ν : ℝ} {g : Vec3} (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0)
    (w : Vec3 → Vec3) (hw : AdmissibleVecProbe w) {t : ℝ} (ht : 0 ≤ t) (s : ℝ) :
    (∑ r : Fin 8, inner ℝ (respFeature8 D ν g hD hν hg t r) (velFeature8 ν hν w hw s r)) =
      velRespCrossCov D ν g w t s := by
  have hSum : (∑ r : Fin 8, inner ℝ (respFeature8 D ν g hD hν hg t r) (velFeature8 ν hν w hw s r)) =
      ∑ α : Fin 3, ∫ p : Vec3 × ℝ, respCompFn D ν g t α p * velReFn ν w 1 s α p ∂(volume.prod volume) := by
    rw [fin8_sum_vel_eq]
    have hZero : ∀ r : Fin 8, 3 ≤ r.1 → respFeature8 D ν g hD hν hg t r = 0 := by
      intro r hr; fin_cases r <;> simp at hr <;> simp [respFeature8, ht]
    rw [hZero 6 (by decide), hZero 7 (by decide), inner_zero_left, inner_zero_left, add_zero, add_zero]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [hZero ⟨3 + α.1, by omega⟩ (by simp), inner_zero_left, add_zero]
    have hT : respFeature8 D ν g hD hν hg t ⟨α.1, by omega⟩ =
        (respCompFn_memLp hD hν hg ht α).toLp (respCompFn D ν g t α) := by
      fin_cases α <;> simp [respFeature8, ht]
    have hV : velFeature8 ν hν w hw s ⟨α.1, by omega⟩ =
        (velReFn_memLp hν w hw one_pos s α).toLp (velReFn ν w 1 s α) := by
      fin_cases α <;> rfl
    rw [hT, hV, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(respCompFn_memLp hD hν hg ht α).coeFn_toLp,
      (velReFn_memLp hν w hw one_pos s α).coeFn_toLp] with p h1 h2
    rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hSum, ← integral_finsetSum Finset.univ (fun α _ =>
    memLp_integrable_mul_fun (respCompFn_memLp hD hν hg ht α) (velReFn_memLp hν w hw one_pos s α))]
  rw [MeasureTheory.integral_prod _ (integrable_finsetSum _ fun α _ =>
    memLp_integrable_mul_fun (respCompFn_memLp hD hν hg ht α) (velReFn_memLp hν w hw one_pos s α))]
  have hAE_ne : ∀ᵐ k : Vec3 ∂volume, k ≠ 0 := by rw [ae_iff]; simp
  have hOuter : (fun k : Vec3 => ∫ τ : ℝ, ∑ α : Fin 3,
      respCompFn D ν g t α (k, τ) * velReFn ν w 1 s α (k, τ)) =ᵐ[volume]
      fun k => (2 * Real.pi) ^ (-(3 : ℝ)) *
        ((∑ α : Fin 3, (transverseProj k g α : ℂ) *
          starRingEnd ℂ (transverseProjC k (vecFourierTransform3D w k) α)).re *
         velRespKernel D ν (normSq3 k) t s) := by
    filter_upwards [hAE_ne] with k hk
    have hKer := causalOUKernel_eqOUKernel_inner_eq hD hν (normSq3_pos_of_ne_zero_vh hk) ht s
    have h2pi : ((2 * Real.pi) ^ (-((3 : ℝ) / 2))) ^ 2 = (2 * Real.pi) ^ (-(3 : ℝ)) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; congr 1; norm_num
    have hSlice : (fun τ : ℝ => ∑ α : Fin 3, respCompFn D ν g t α (k, τ) * velReFn ν w 1 s α (k, τ)) =
        fun τ => ((2 * Real.pi) ^ (-(3 : ℝ)) *
          (∑ α : Fin 3, (transverseProj k g α : ℂ) *
            starRingEnd ℂ (transverseProjC k (vecFourierTransform3D w k) α)).re) *
          (causalOUKernel D ν (normSq3 k) τ t * eqOUKernel (ν * normSq3 k) s τ) := by
      funext τ
      rw [Complex.re_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ => ?_
      dsimp only [respCompFn, velReFn]
      simp only [ite_eq_right hk, velScale_one, Real.one_rpow, one_smul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im,
        zero_mul, sub_zero]
      rw [← h2pi]; ring
    rw [hSlice, integral_const_mul, hKer.2]; ring
  rw [integral_congr_ae hOuter, integral_const_mul]
  rfl

/-- Fourier transform of the heat kernel `heatKernel3D b`:
`fourierTransform3D (heatKernel3D b) k = exp(-b * |k|²)` for `b > 0` and `k ∈ ℝ³`. -/
lemma fourierTransform3D_heatKernel3D {b : ℝ} (hb : 0 < b) (k : Vec3) :
    fourierTransform3D (heatKernel3D b) k = ((Real.exp (-(b * normSq3 k)) : ℝ) : ℂ) := by
  have ha : 0 < 1 / (4 * b) := by positivity
  have hInv := heatKernel3D_eq_fourier_inversion ha k
  have hDotSym : ∀ x : Vec3, dot3 x k = dot3 k x := fun x => by
    unfold dot3; refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hLhs : ((heatKernel3D (1 / (4 * b)) k : ℝ) : ℂ) =
      (((Real.pi / b) ^ (-((3 : ℝ) / 2)) : ℝ) : ℂ) * ((Real.exp (-(b * normSq3 k)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]; congr 1
    unfold heatKernel3D
    have h4 : 4 * Real.pi * (1 / (4 * b)) = Real.pi / b := by field_simp [hb.ne']
    have hExp : -normSq3 k / (4 * (1 / (4 * b))) = -(b * normSq3 k) := by field_simp [hb.ne']
    rw [h4, hExp]
  have hRhs : (((2 * Real.pi) ^ (-(3 : ℝ)) : ℝ) : ℂ) *
      (∫ x : Vec3, (Real.exp (-(1 / (4 * b) * normSq3 x)) : ℂ) *
        Complex.exp (-(Complex.I * (dot3 x k : ℂ)))) =
      ((((2 * Real.pi) ^ (-(3 : ℝ)) * (4 * Real.pi * b) ^ ((3 : ℝ) / 2) : ℝ) : ℂ)) *
        fourierTransform3D (heatKernel3D b) k := by
    unfold fourierTransform3D heatKernel3D
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [hDotSym x]
    have hExp : -(1 / (4 * b) * normSq3 x) = -normSq3 x / (4 * b) := by ring
    have hCan : (4 * Real.pi * b) ^ ((3 : ℝ) / 2) * (4 * Real.pi * b) ^ (-((3 : ℝ) / 2)) = 1 := by
      rw [← Real.rpow_add (by positivity)]; norm_num
    rw [hExp]
    have hMul : (((2 * Real.pi) ^ (-(3 : ℝ)) * (4 * Real.pi * b) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) *
        (Complex.exp (-(Complex.I * (dot3 k x : ℂ))) *
          (((4 * Real.pi * b) ^ (-((3 : ℝ) / 2)) * Real.exp (-normSq3 x / (4 * b)) : ℝ) : ℂ)) =
        (((2 * Real.pi) ^ (-(3 : ℝ)) * ((4 * Real.pi * b) ^ ((3 : ℝ) / 2) *
          (4 * Real.pi * b) ^ (-((3 : ℝ) / 2))) : ℝ) : ℂ) *
        ((Real.exp (-normSq3 x / (4 * b)) : ℂ) * Complex.exp (-(Complex.I * (dot3 k x : ℂ)))) := by
      push_cast; ring
    rw [hMul, hCan, mul_one]
  rw [hLhs, hRhs] at hInv
  have hConstEq : (2 * Real.pi) ^ (-(3 : ℝ)) * (4 * Real.pi * b) ^ ((3 : ℝ) / 2) =
      (Real.pi / b) ^ (-((3 : ℝ) / 2)) := by
    have hpi : 0 < Real.pi := Real.pi_pos
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
      Real.div_rpow hpi.le hb.le, inv_div,
      show 4 * Real.pi * b = (4 * Real.pi) * b by ring,
      Real.mul_rpow (by positivity) hb.le,
      show (2 * Real.pi) ^ (3 : ℝ) = (4 * Real.pi) ^ ((3 : ℝ) / 2) * Real.pi ^ ((3 : ℝ) / 2) by
        rw [← Real.mul_rpow (by positivity) hpi.le,
          show 4 * Real.pi * Real.pi = (2 * Real.pi) ^ (2 : ℝ) by rw [Real.rpow_two]; ring,
          ← Real.rpow_mul (by positivity)]
        congr 1; norm_num]
    have h1 : (4 * Real.pi) ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
    have h2 : Real.pi ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hpi _).ne'
    field_simp [h1, h2]
  have hCne : (((Real.pi / b) ^ (-((3 : ℝ) / 2)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by positivity) _).ne'
  rw [hConstEq] at hInv
  exact mul_left_cancel₀ hCne hInv.symm

/-- The vector test `x ↦ heatKernel3D b x • g`, used for `b > 0`. -/
noncomputable def heatGradProbe (b : ℝ) (g : Vec3) : Vec3 → Vec3 :=
  fun x α => heatKernel3D b x * g α

lemma heatKernel3D_integrable_vh {b : ℝ} (hb : 0 < b) :
    Integrable (heatKernel3D b) volume := by
  unfold heatKernel3D
  have h1 : (fun x : Vec3 => (4 * Real.pi * b) ^ (-((3 : ℝ) / 2)) * Real.exp (-normSq3 x / (4 * b))) =
      fun x => (4 * Real.pi * b) ^ (-((3 : ℝ) / 2)) * Real.exp (-((1 / (4 * b)) * normSq3 x)) := by
    funext x; congr 2; ring
  rw [h1]
  exact (integrable_exp_neg_const_normSq3_vh (by positivity : 0 < 1 / (4 * b))).const_mul _

lemma heatGradProbe_ft {b : ℝ} (hb : 0 < b) (g : Vec3) (k : Vec3) (α : Fin 3) :
    fourierTransform3D (fun x => heatGradProbe b g x α) k =
      ((g α : ℝ) : ℂ) * ((Real.exp (-(b * normSq3 k)) : ℝ) : ℂ) := by
  unfold fourierTransform3D heatGradProbe
  have hEq : (fun x : Vec3 => Complex.exp (-(Complex.I * (dot3 k x : ℂ))) *
      ((heatKernel3D b x * g α : ℝ) : ℂ)) =
      fun x => ((g α : ℝ) : ℂ) *
        (Complex.exp (-(Complex.I * (dot3 k x : ℂ))) * (heatKernel3D b x : ℂ)) := by
    funext x; push_cast; ring
  rw [hEq, integral_const_mul]
  exact congrArg (((g α : ℝ) : ℂ) * ·) (fourierTransform3D_heatKernel3D hb k)

lemma heatGradProbe_admissible {b : ℝ} (hb : 0 < b) (g : Vec3) :
    AdmissibleVecProbe (heatGradProbe b g) := by
  intro α
  refine ⟨(heatKernel3D_integrable_vh hb).mul_const (g α), ?_⟩
  have hEq : (fun k : Vec3 => ‖fourierTransform3D (fun x => heatGradProbe b g x α) k‖ ^ 2) =
      fun k => (g α) ^ 2 * Real.exp (-(2 * b * normSq3 k)) := by
    funext k
    rw [heatGradProbe_ft hb g k α, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, sq_abs,
      ← Real.exp_nat_mul]
    congr 2; ring
  rw [hEq]
  exact (integrable_exp_neg_const_normSq3_vh (by positivity : 0 < 2 * b)).const_mul _

/-- The covariance of `R_t` and `U(w, s)` is positive for a heat-kernel test:
`0 < velRespCrossCov D ν g w t s` for `w = p_b g`, `b > 0`, `t > 0`, `g ≠ 0` and every real `s`. -/
lemma velRespCrossCov_heatKernel_pos
    {D ν b t : ℝ} {g : Vec3} (hD : 0 < D) (hν : 0 < ν) (hb : 0 < b) (ht : 0 < t)
    (hg : normSq3 g ≠ 0) (s : ℝ) :
    0 < velRespCrossCov D ν g (heatGradProbe b g) t s := by
  unfold velRespCrossCov integral3D
  refine mul_pos (Real.rpow_pos_of_pos (by positivity) _) ?_
  have hSimp : ∀ k : Vec3,
      (∑ α : Fin 3, (transverseProj k g α : ℂ) *
        starRingEnd ℂ (transverseProjC k (vecFourierTransform3D (heatGradProbe b g) k) α)).re *
      velRespKernel D ν (normSq3 k) t s =
      normSq3 (transverseProj k g) * Real.exp (-(b * normSq3 k)) *
        velRespKernel D ν (normSq3 k) t s := by
    intro k
    have hVec : vecFourierTransform3D (heatGradProbe b g) k =
        fun α => ((Real.exp (-(b * normSq3 k)) : ℝ) : ℂ) * (g α : ℂ) := by
      funext α
      change fourierTransform3D (fun x => heatGradProbe b g x α) k = _
      rw [heatGradProbe_ft hb g k α]; ring
    rw [hVec]
    have hProj : ∀ α : Fin 3,
        transverseProjC k (fun j => ((Real.exp (-(b * normSq3 k)) : ℝ) : ℂ) * (g j : ℂ)) α =
          ((Real.exp (-(b * normSq3 k)) : ℝ) : ℂ) * (transverseProj k g α : ℂ) :=
      fun α => transverseProjC_scale_vec k _ g α
    simp_rw [hProj, map_mul, Complex.conj_ofReal]
    congr 1
    rw [Complex.re_sum, normSq3_eq_sum_vh (transverseProj k g), Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [show (transverseProj k g α : ℂ) * (((Real.exp (-(b * normSq3 k)) : ℝ) : ℂ) * (transverseProj k g α : ℂ)) =
        (((transverseProj k g α) ^ 2 * Real.exp (-(b * normSq3 k)) : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_re]
  simp_rw [hSimp]
  -- Pick a unit vector e₀ orthogonal to g, build a small open ball around e₀ where |P_k g|² ≥ |g|²/4
  have hg_pos : 0 < normSq3 g := lt_of_le_of_ne (normSq3_nonneg_vh g) (Ne.symm hg)
  have hExOrt : ∃ k₀ : Vec3, normSq3 k₀ ≠ 0 ∧ dot3 k₀ g = 0 := by
    by_cases h0 : g 0 = 0
    · refine ⟨![1, 0, 0], ?_, ?_⟩
      · unfold normSq3 dot3; simp [Fin.sum_univ_three]
      · unfold dot3; simp [Fin.sum_univ_three, h0]
    · refine ⟨![-g 1, g 0, 0], ?_, ?_⟩
      · unfold normSq3 dot3; simp only [Fin.sum_univ_three, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        nlinarith [sq_pos_of_ne_zero h0]
      · unfold dot3; simp only [Fin.sum_univ_three, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
  obtain ⟨k₀, hk₀_ne, hk₀_dot⟩ := hExOrt
  have hk₀_pos : 0 < normSq3 k₀ := lt_of_le_of_ne (normSq3_nonneg_vh k₀) (Ne.symm hk₀_ne)
  have hKerCont : Continuous (fun q : ℝ => velRespKernel D ν q t s) := by
      rw [continuous_iff_continuousAt]
      intro q₀
      unfold velRespKernel
      refine tendsto_integral_filter_of_dominated_convergence
        (bound := fun _ : ℝ => Real.exp (|D| * (|q₀| + 1) * t + |ν| * (|q₀| + 1) * (t + |s|))) ?_ ?_
        (integrableOn_const (hs := measure_Icc_lt_top.ne)) ?_
      · exact Eventually.of_forall fun q =>
          (by fun_prop : Continuous fun r : ℝ =>
            Real.exp (-(D * q * r + ν * q * |(t - r) - s|))).aestronglyMeasurable
      · filter_upwards [Metric.ball_mem_nhds q₀ zero_lt_one] with q hq
        filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        refine Real.exp_le_exp.mpr ?_
        have hq_le : |q| ≤ |q₀| + 1 := by
          have := Metric.mem_ball.mp hq; rw [Real.dist_eq] at this
          linarith [abs_sub_abs_le_abs_sub q q₀]
        have h1 : -(D * q * r) ≤ |D| * (|q₀| + 1) * t := by
          calc -(D * q * r) ≤ |D * q * r| := neg_le_abs _
            _ = |D| * |q| * r := by rw [abs_mul, abs_mul, abs_of_nonneg hr.1]
            _ ≤ |D| * (|q₀| + 1) * t :=
              mul_le_mul (mul_le_mul_of_nonneg_left hq_le (abs_nonneg _)) hr.2 hr.1 (by positivity)
        have h2 : |(t - r) - s| ≤ t + |s| := by
          calc |(t - r) - s| ≤ |t - r| + |s| := abs_sub _ _
            _ = (t - r) + |s| := by rw [abs_of_nonneg (by linarith [hr.2])]
            _ ≤ t + |s| := by linarith [hr.1]
        have h3 : -(ν * q * |(t - r) - s|) ≤ |ν| * (|q₀| + 1) * (t + |s|) := by
          calc -(ν * q * |(t - r) - s|) ≤ abs (ν * q * |(t - r) - s|) := neg_le_abs _
            _ = |ν| * |q| * |(t - r) - s| := by rw [abs_mul, abs_mul, abs_abs]
            _ ≤ |ν| * (|q₀| + 1) * (t + |s|) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hq_le (abs_nonneg _)) h2 (abs_nonneg _) (by positivity)
        linarith
      · exact ae_of_all _ fun r =>
          (by fun_prop : Continuous fun q : ℝ =>
            Real.exp (-(D * q * r + ν * q * |(t - r) - s|))).continuousAt
  have hCont_f : ContinuousAt (fun k : Vec3 =>
      normSq3 (transverseProj k g) * Real.exp (-(b * normSq3 k)) *
        velRespKernel D ν (normSq3 k) t s) k₀ := by
    have hP_cont : ∀ α : Fin 3, ContinuousAt (fun k : Vec3 => transverseProj k g α) k₀ := fun α => by
      unfold transverseProj dot3
      exact continuousAt_const.sub
        (((continuous_finsetSum _ fun j _ => (continuous_apply j).mul continuous_const).continuousAt.div
          normSq3_continuous_vh.continuousAt hk₀_ne).mul (continuous_apply α).continuousAt)
    have hNP : ContinuousAt (fun k : Vec3 => normSq3 (transverseProj k g)) k₀ := by
      have hE : (fun k : Vec3 => normSq3 (transverseProj k g)) =
          fun k => (transverseProj k g 0) ^ 2 + (transverseProj k g 1) ^ 2 + (transverseProj k g 2) ^ 2 :=
        funext fun k => by rw [normSq3_eq_sum_vh, Fin.sum_univ_three]
      rw [hE]
      exact (((hP_cont 0).pow 2).add ((hP_cont 1).pow 2)).add ((hP_cont 2).pow 2)
    exact (hNP.mul (Real.continuous_exp.comp (continuous_const.mul normSq3_continuous_vh).neg).continuousAt).mul
      (hKerCont.comp normSq3_continuous_vh).continuousAt
  have hf_k₀_pos : 0 < normSq3 (transverseProj k₀ g) * Real.exp (-(b * normSq3 k₀)) *
      velRespKernel D ν (normSq3 k₀) t s := by
    have hP : transverseProj k₀ g = g := by
      funext α; unfold transverseProj; simp [hk₀_dot]
    rw [hP]
    exact mul_pos (mul_pos hg_pos (Real.exp_pos _)) (velRespKernel_pos ht s)
  have hInt : Integrable (fun k : Vec3 =>
      normSq3 (transverseProj k g) * Real.exp (-(b * normSq3 k)) *
        velRespKernel D ν (normSq3 k) t s) volume := by
    have hMeas : AEStronglyMeasurable (fun k : Vec3 =>
        normSq3 (transverseProj k g) * Real.exp (-(b * normSq3 k)) *
          velRespKernel D ν (normSq3 k) t s) volume := by
      have hV : Measurable (fun k : Vec3 => velRespKernel D ν (normSq3 k) t s) :=
        hKerCont.measurable.comp normSq3_continuous_vh.measurable
      have hNPm : Measurable (fun k : Vec3 => normSq3 (transverseProj k g)) := by
        have hE : (fun k : Vec3 => normSq3 (transverseProj k g)) =
            fun k => ∑ α : Fin 3, (transverseProj k g α) ^ 2 := funext fun k => normSq3_eq_sum_vh _
        rw [hE]
        refine Finset.measurable_sum _ fun α _ => ?_
        unfold transverseProj dot3
        exact (measurable_const.sub
          (((Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).mul measurable_const).div
            normSq3_continuous_vh.measurable).mul (measurable_pi_apply α))).pow_const 2
      exact ((hNPm.mul (Real.continuous_exp.comp
        (continuous_const.mul normSq3_continuous_vh).neg).measurable).mul hV).aestronglyMeasurable
    refine ((integrable_exp_neg_const_normSq3_vh hb).const_mul (normSq3 g * t)).mono' hMeas
      (ae_of_all _ fun k => ?_)
    have hKerLe : velRespKernel D ν (normSq3 k) t s ≤ t := by
      unfold velRespKernel
      calc ∫ r in Set.Icc (0 : ℝ) t, Real.exp (-(D * normSq3 k * r + ν * normSq3 k * |(t - r) - s|))
          ≤ ∫ _r in Set.Icc (0 : ℝ) t, (1 : ℝ) := by
            refine setIntegral_mono_on
              ((by fun_prop : Continuous fun r : ℝ =>
                Real.exp (-(D * normSq3 k * r + ν * normSq3 k * |(t - r) - s|))).continuousOn.integrableOn_Icc)
              (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc fun r hr => ?_
            exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr
              (add_nonneg (mul_nonneg (mul_nonneg hD.le (normSq3_nonneg_vh k)) hr.1)
                (mul_nonneg (mul_nonneg hν.le (normSq3_nonneg_vh k)) (abs_nonneg _))))
        _ = t := by
            rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Icc,
              sub_zero, ENNReal.toReal_ofReal ht.le]
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (normSq3_nonneg_vh _) (Real.exp_pos _).le)
      (velRespKernel_nonneg _ _ _ _ _))]
    calc normSq3 (transverseProj k g) * Real.exp (-(b * normSq3 k)) * velRespKernel D ν (normSq3 k) t s
        ≤ normSq3 g * Real.exp (-(b * normSq3 k)) * t :=
          mul_le_mul (mul_le_mul_of_nonneg_right (normSq3_transverseProj_le_vh k g) (Real.exp_pos _).le)
            hKerLe (velRespKernel_nonneg _ _ _ _ _) (by positivity)
      _ = normSq3 g * t * Real.exp (-(b * normSq3 k)) := by ring
  -- Positive on a neighborhood of k₀, hence a positive integral
  obtain ⟨ε, hε, hBall⟩ := Metric.continuousAt_iff.mp hCont_f
    ((normSq3 (transverseProj k₀ g) * Real.exp (-(b * normSq3 k₀)) *
      velRespKernel D ν (normSq3 k₀) t s) / 2) (half_pos hf_k₀_pos)
  set c := (normSq3 (transverseProj k₀ g) * Real.exp (-(b * normSq3 k₀)) *
    velRespKernel D ν (normSq3 k₀) t s) / 2
  have hc_pos : 0 < c := half_pos hf_k₀_pos
  have hIndInt : Integrable ((Metric.ball k₀ ε).indicator (fun _ : Vec3 => c)) volume :=
    (integrableOn_const (hs := measure_ball_lt_top.ne)).integrable_indicator measurableSet_ball
  have hMono : (∫ k : Vec3, (Metric.ball k₀ ε).indicator (fun _ : Vec3 => c) k) ≤
      ∫ k : Vec3, normSq3 (transverseProj k g) * Real.exp (-(b * normSq3 k)) *
        velRespKernel D ν (normSq3 k) t s := by
    refine integral_mono hIndInt hInt fun k => ?_
    by_cases hk : k ∈ Metric.ball k₀ ε
    · rw [Set.indicator_of_mem hk]
      have hdist := hBall (Metric.mem_ball.mp hk)
      rw [Real.dist_eq] at hdist
      have hfk0 : normSq3 (transverseProj k₀ g) * Real.exp (-(b * normSq3 k₀)) *
          velRespKernel D ν (normSq3 k₀) t s = 2 * c := by dsimp [c]; ring
      linarith [(abs_lt.mp hdist).1, hfk0]
    · rw [Set.indicator_of_notMem hk]
      exact mul_nonneg (mul_nonneg (normSq3_nonneg_vh _) (Real.exp_pos _).le)
        (velRespKernel_nonneg _ _ _ _ _)
  rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, Measure.real] at hMono
  have hBallPos : 0 < (volume (Metric.ball k₀ ε)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume k₀ hε).ne' measure_ball_lt_top.ne
  exact lt_of_lt_of_le (mul_pos hBallPos hc_pos) hMono

/-- The norm of `velFeature8 ν (heatGradProbe (D * r) g) s` is at most `C r^{-3/4}` for `r > 0`, uniformly in `s`. -/
lemma velFeature8_heatGrad_norm_le
    {D ν : ℝ} {g : Vec3} (hD : 0 < D) (hν : 0 < ν) {r : ℝ} (hr : 0 < r) (s : ℝ) :
    ‖velFeature8 ν hν (heatGradProbe (D * r) g) (heatGradProbe_admissible (mul_pos hD hr) g) s‖ ≤
      norm3 g * (8 * Real.pi * D) ^ (-((3 : ℝ) / 4)) * r ^ (-((3 : ℝ) / 4)) := by
  have hDr : 0 < D * r := mul_pos hD hr
  have hNormSq : (∑ j : Fin 8,
      ‖velFeature8 ν hν (heatGradProbe (D * r) g) (heatGradProbe_admissible hDr g) s j‖ ^ 2) ≤
      normSq3 g * (8 * Real.pi * D) ^ (-((3 : ℝ) / 2)) * r ^ (-((3 : ℝ) / 2)) := by
    have hEq := velFeature8_inner hν (heatGradProbe (D * r) g) (heatGradProbe (D * r) g)
      (heatGradProbe_admissible hDr g) (heatGradProbe_admissible hDr g) s s
    simp_rw [real_inner_self_eq_norm_sq] at hEq
    rw [hEq]
    unfold solenoidalVelCrossCov integral3D
    simp only [sub_self, abs_zero, mul_zero, neg_zero, Real.exp_zero, mul_one]
    have hSimp : ∀ k : Vec3,
        (∑ α : Fin 3,
          transverseProjC k (vecFourierTransform3D (heatGradProbe (D * r) g) k) α *
          starRingEnd ℂ (transverseProjC k (vecFourierTransform3D (heatGradProbe (D * r) g) k) α)).re =
        normSq3 (transverseProj k g) * Real.exp (-(2 * D * r * normSq3 k)) := by
      intro k
      have hVec : vecFourierTransform3D (heatGradProbe (D * r) g) k =
          fun α => ((Real.exp (-(D * r * normSq3 k)) : ℝ) : ℂ) * (g α : ℂ) := by
        funext α
        change fourierTransform3D (fun x => heatGradProbe (D * r) g x α) k = _
        rw [heatGradProbe_ft hDr g k α]; ring
      rw [hVec]
      have hProj : ∀ α : Fin 3,
          transverseProjC k (fun j => ((Real.exp (-(D * r * normSq3 k)) : ℝ) : ℂ) * (g j : ℂ)) α =
            ((Real.exp (-(D * r * normSq3 k)) : ℝ) : ℂ) * (transverseProj k g α : ℂ) :=
        fun α => transverseProjC_scale_vec k _ g α
      simp_rw [hProj, map_mul, Complex.conj_ofReal]
      rw [Complex.re_sum, normSq3_eq_sum_vh (transverseProj k g), Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ => ?_
      have hexp : Real.exp (-(D * r * normSq3 k)) * Real.exp (-(D * r * normSq3 k)) =
          Real.exp (-(2 * D * r * normSq3 k)) := by rw [← Real.exp_add]; congr 1; ring
      rw [show ((Real.exp (-(D * r * normSq3 k)) : ℝ) : ℂ) * (transverseProj k g α : ℂ) *
            (((Real.exp (-(D * r * normSq3 k)) : ℝ) : ℂ) * (transverseProj k g α : ℂ)) =
          (((transverseProj k g α) ^ 2 * (Real.exp (-(D * r * normSq3 k)) *
            Real.exp (-(D * r * normSq3 k))) : ℝ) : ℂ) by push_cast; ring,
        hexp, Complex.ofReal_re]
    simp_rw [hSimp]
    have hGauss : Integrable (fun k : Vec3 => Real.exp (-(2 * D * r * normSq3 k))) volume :=
      integrable_exp_neg_const_normSq3_vh (by positivity : 0 < 2 * D * r)
    have hGaussVal : (2 * Real.pi) ^ (-(3 : ℝ)) *
        ∫ k : Vec3, Real.exp (-(2 * D * r * normSq3 k)) =
        (8 * Real.pi * D) ^ (-((3 : ℝ) / 2)) * r ^ (-((3 : ℝ) / 2)) := by
      have hInv := heatKernel3D_eq_fourier_inversion (by positivity : 0 < 2 * D * r) (0 : Vec3)
      have hdot0 : ∀ k : Vec3, dot3 k 0 = 0 := fun k => by unfold dot3; simp
      simp_rw [hdot0, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one] at hInv
      have hOfR := ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM hGauss
      simp only [Complex.ofRealCLM_apply] at hOfR
      rw [hOfR, ← Complex.ofReal_mul] at hInv
      have hEqR := Complex.ofReal_injective hInv
      rw [← hEqR]
      unfold heatKernel3D
      simp only [show normSq3 (0 : Vec3) = 0 by unfold normSq3 dot3; simp,
        neg_zero, zero_div, Real.exp_zero, mul_one]
      rw [show 4 * Real.pi * (2 * D * r) = (8 * Real.pi * D) * r by ring,
        Real.mul_rpow (by positivity) hr.le]
    have hIntL : Integrable (fun k : Vec3 => normSq3 (transverseProj k g) *
        Real.exp (-(2 * D * r * normSq3 k))) volume := by
      have hNPm : Measurable (fun k : Vec3 => normSq3 (transverseProj k g)) := by
        have hE : (fun k : Vec3 => normSq3 (transverseProj k g)) =
            fun k => ∑ α : Fin 3, (transverseProj k g α) ^ 2 := funext fun k => normSq3_eq_sum_vh _
        rw [hE]
        refine Finset.measurable_sum _ fun α _ => ?_
        unfold transverseProj dot3
        exact (measurable_const.sub
          (((Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).mul measurable_const).div
            normSq3_continuous_vh.measurable).mul (measurable_pi_apply α))).pow_const 2
      refine (hGauss.const_mul (normSq3 g)).mono'
        (hNPm.mul (Real.continuous_exp.comp
          (continuous_const.mul normSq3_continuous_vh).neg).measurable).aestronglyMeasurable
        (ae_of_all _ fun k => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (normSq3_nonneg_vh _) (Real.exp_pos _).le)]
      exact mul_le_mul_of_nonneg_right (normSq3_transverseProj_le_vh k g) (Real.exp_pos _).le
    have hMono := integral_mono hIntL (hGauss.const_mul (normSq3 g)) fun k =>
      mul_le_mul_of_nonneg_right (normSq3_transverseProj_le_vh k g) (Real.exp_pos _).le
    rw [integral_const_mul] at hMono
    calc (2 * Real.pi) ^ (-(3 : ℝ)) *
          ∫ k : Vec3, normSq3 (transverseProj k g) * Real.exp (-(2 * D * r * normSq3 k))
        ≤ (2 * Real.pi) ^ (-(3 : ℝ)) * (normSq3 g * ∫ k : Vec3, Real.exp (-(2 * D * r * normSq3 k))) :=
          mul_le_mul_of_nonneg_left hMono (Real.rpow_nonneg (by positivity) _)
      _ = normSq3 g * ((2 * Real.pi) ^ (-(3 : ℝ)) * ∫ k : Vec3, Real.exp (-(2 * D * r * normSq3 k))) := by
          ring
      _ = normSq3 g * ((8 * Real.pi * D) ^ (-((3 : ℝ) / 2)) * r ^ (-((3 : ℝ) / 2))) := by
          rw [hGaussVal]
      _ = normSq3 g * (8 * Real.pi * D) ^ (-((3 : ℝ) / 2)) * r ^ (-((3 : ℝ) / 2)) := by ring
  -- Sup norm ≤ √(sum of squares)
  rw [pi_norm_le_iff_of_nonneg (by unfold norm3; positivity)]
  intro j
  have hj_sq : ‖velFeature8 ν hν (heatGradProbe (D * r) g) (heatGradProbe_admissible hDr g) s j‖ ^ 2 ≤
      (norm3 g * (8 * Real.pi * D) ^ (-((3 : ℝ) / 4)) * r ^ (-((3 : ℝ) / 4))) ^ 2 := by
    have h1 := (Finset.single_le_sum (f := fun j : Fin 8 =>
      ‖velFeature8 ν hν (heatGradProbe (D * r) g) (heatGradProbe_admissible hDr g) s j‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans hNormSq
    have hRhs : (norm3 g * (8 * Real.pi * D) ^ (-((3 : ℝ) / 4)) * r ^ (-((3 : ℝ) / 4))) ^ 2 =
        normSq3 g * (8 * Real.pi * D) ^ (-((3 : ℝ) / 2)) * r ^ (-((3 : ℝ) / 2)) := by
      unfold norm3
      rw [mul_pow, mul_pow, Real.sq_sqrt (normSq3_nonneg_vh g),
        ← Real.rpow_natCast ((8 * Real.pi * D) ^ _) 2, ← Real.rpow_mul (by positivity),
        ← Real.rpow_natCast (r ^ _) 2, ← Real.rpow_mul hr.le]
      norm_num
    linarith
  nlinarith [norm_nonneg (velFeature8 ν hν (heatGradProbe (D * r) g) (heatGradProbe_admissible hDr g) s j),
    show 0 ≤ norm3 g * (8 * Real.pi * D) ^ (-((3 : ℝ) / 4)) * r ^ (-((3 : ℝ) / 4)) by unfold norm3; positivity]

/-- The integrand `r ↦ velFeature8 ν (heatGradProbe (D * r) g) (t - r)` is continuous in `r > 0` with values in `BulkVelL2`. -/
lemma velFeature8_heatGrad_continuousOn
    {D ν : ℝ} {g : Vec3} (hD : 0 < D) (hν : 0 < ν) (t : ℝ) :
    ContinuousOn
      (fun r : ℝ =>
        if hr : 0 < r then
          velFeature8 ν hν (heatGradProbe (D * r) g) (heatGradProbe_admissible (mul_pos hD hr) g) (t - r)
        else 0)
      (Set.Ioi (0 : ℝ)) := by
  intro r₀ hr₀
  have hr₀_pos : 0 < r₀ := Set.mem_Ioi.mp hr₀
  rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  -- Distance squared between f(r) and f(r₀) is bounded by ∑_j ‖f(r) j - f(r₀) j‖²
  have hDiffTendsto : Tendsto (fun r : ℝ =>
      (2 * Real.pi) ^ (-(3 : ℝ)) * ∫ k : Vec3,
        normSq3 (transverseProj k g) *
          (Real.exp (-(2 * D * r * normSq3 k)) + Real.exp (-(2 * D * r₀ * normSq3 k)) -
           2 * Real.exp (-(D * (r + r₀) * normSq3 k)) * Real.exp (-(ν * normSq3 k * |r₀ - r|))))
      (𝓝[Set.Ioi 0] r₀) (𝓝 0) := by
    have hIntLim : Tendsto (fun r : ℝ =>
        ∫ k : Vec3, normSq3 (transverseProj k g) *
          (Real.exp (-(2 * D * r * normSq3 k)) + Real.exp (-(2 * D * r₀ * normSq3 k)) -
           2 * Real.exp (-(D * (r + r₀) * normSq3 k)) * Real.exp (-(ν * normSq3 k * |r₀ - r|))))
        (𝓝[Set.Ioi 0] r₀) (𝓝 (∫ k : Vec3, (0 : ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (bound := fun k : Vec3 => 4 * normSq3 g * Real.exp (-(D * r₀ * normSq3 k))) ?_ ?_
        ((integrable_exp_neg_const_normSq3_vh (by positivity : 0 < D * r₀)).const_mul _) ?_
      · exact Eventually.of_forall fun r => by
          have hNPm : Measurable (fun k : Vec3 => normSq3 (transverseProj k g)) := by
            have hE : (fun k : Vec3 => normSq3 (transverseProj k g)) =
                fun k => ∑ α : Fin 3, (transverseProj k g α) ^ 2 := funext fun k => normSq3_eq_sum_vh _
            rw [hE]
            refine Finset.measurable_sum _ fun α _ => ?_
            unfold transverseProj dot3
            exact (measurable_const.sub
              (((Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).mul measurable_const).div
                normSq3_continuous_vh.measurable).mul (measurable_pi_apply α))).pow_const 2
          exact (hNPm.mul ((Real.continuous_exp.comp
            (continuous_const.mul normSq3_continuous_vh).neg).add
            (Real.continuous_exp.comp (continuous_const.mul normSq3_continuous_vh).neg) |>.sub
            ((continuous_const.mul (Real.continuous_exp.comp
              (continuous_const.mul normSq3_continuous_vh).neg)).mul
              (Real.continuous_exp.comp
                ((continuous_const.mul normSq3_continuous_vh).mul continuous_const).neg))).measurable).aestronglyMeasurable
      · have hMem : Set.Ioi (r₀ / 2) ∈ 𝓝[Set.Ioi (0 : ℝ)] r₀ :=
          nhdsWithin_le_nhds (Ioi_mem_nhds (by linarith))
        filter_upwards [hMem] with r hr
        have hr_half : r₀ / 2 < r := Set.mem_Ioi.mp hr
        refine ae_of_all _ fun k => ?_
        have hq := normSq3_nonneg_vh k
        have h1 : Real.exp (-(2 * D * r * normSq3 k)) ≤ Real.exp (-(D * r₀ * normSq3 k)) :=
          Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hD.le hq])
        have h2 : Real.exp (-(2 * D * r₀ * normSq3 k)) ≤ Real.exp (-(D * r₀ * normSq3 k)) :=
          Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hD.le hq])
        have h3 : Real.exp (-(D * (r + r₀) * normSq3 k)) ≤ Real.exp (-(D * r₀ * normSq3 k)) :=
          Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hD.le hq])
        have h4 : Real.exp (-(ν * normSq3 k * |r₀ - r|)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (mul_nonneg hν.le hq) (abs_nonneg _)))
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (normSq3_nonneg_vh _)]
        have hAbs : |Real.exp (-(2 * D * r * normSq3 k)) + Real.exp (-(2 * D * r₀ * normSq3 k)) -
            2 * Real.exp (-(D * (r + r₀) * normSq3 k)) * Real.exp (-(ν * normSq3 k * |r₀ - r|))| ≤
            4 * Real.exp (-(D * r₀ * normSq3 k)) := by
          rw [abs_le]
          constructor <;> nlinarith [Real.exp_pos (-(2 * D * r * normSq3 k)),
            Real.exp_pos (-(2 * D * r₀ * normSq3 k)),
            Real.exp_pos (-(D * (r + r₀) * normSq3 k)),
            Real.exp_pos (-(ν * normSq3 k * |r₀ - r|))]
        calc normSq3 (transverseProj k g) *
              |Real.exp (-(2 * D * r * normSq3 k)) + Real.exp (-(2 * D * r₀ * normSq3 k)) -
               2 * Real.exp (-(D * (r + r₀) * normSq3 k)) * Real.exp (-(ν * normSq3 k * |r₀ - r|))|
            ≤ normSq3 g * (4 * Real.exp (-(D * r₀ * normSq3 k))) :=
              mul_le_mul (normSq3_transverseProj_le_vh k g) hAbs (abs_nonneg _) (normSq3_nonneg_vh g)
          _ = 4 * normSq3 g * Real.exp (-(D * r₀ * normSq3 k)) := by ring
      · refine ae_of_all _ fun k => ?_
        have hc : Continuous (fun r : ℝ =>
            normSq3 (transverseProj k g) *
              (Real.exp (-(2 * D * r * normSq3 k)) + Real.exp (-(2 * D * r₀ * normSq3 k)) -
               2 * Real.exp (-(D * (r + r₀) * normSq3 k)) * Real.exp (-(ν * normSq3 k * |r₀ - r|)))) := by
          fun_prop
        have h0 : normSq3 (transverseProj k g) *
            (Real.exp (-(2 * D * r₀ * normSq3 k)) + Real.exp (-(2 * D * r₀ * normSq3 k)) -
             2 * Real.exp (-(D * (r₀ + r₀) * normSq3 k)) * Real.exp (-(ν * normSq3 k * |r₀ - r₀|))) = 0 := by
          simp only [sub_self, abs_zero, mul_zero, neg_zero, Real.exp_zero, mul_one]
          have h2r : D * (r₀ + r₀) * normSq3 k = 2 * D * r₀ * normSq3 k := by ring
          rw [h2r]; ring
        rw [← h0]
        exact hc.continuousWithinAt
    rw [integral_zero] at hIntLim
    simpa [mul_zero] using hIntLim.const_mul ((2 * Real.pi) ^ (-(3 : ℝ)))
  obtain ⟨δ, hδ, hBall⟩ := Metric.tendsto_nhdsWithin_nhds.mp hDiffTendsto (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨δ, hδ, fun r hr hdist => ?_⟩
  have hr_pos : 0 < r := Set.mem_Ioi.mp hr
  have hDiffLt := hBall hr hdist
  rw [Real.dist_eq, sub_zero] at hDiffLt
  -- Compute ∑ j, ‖f(r) j - f(r₀) j‖² explicitly via velFeature8_inner
  let fr : BulkVelL2 :=
    velFeature8 ν hν (heatGradProbe (D * r) g) (heatGradProbe_admissible (mul_pos hD hr_pos) g) (t - r)
  let fr₀ : BulkVelL2 :=
    velFeature8 ν hν (heatGradProbe (D * r₀) g) (heatGradProbe_admissible (mul_pos hD hr₀_pos) g) (t - r₀)
  have hSumSq : (∑ j : Fin 8, ‖fr j - fr₀ j‖ ^ 2) =
      (2 * Real.pi) ^ (-(3 : ℝ)) * ∫ k : Vec3,
        normSq3 (transverseProj k g) *
          (Real.exp (-(2 * D * r * normSq3 k)) + Real.exp (-(2 * D * r₀ * normSq3 k)) -
           2 * Real.exp (-(D * (r + r₀) * normSq3 k)) * Real.exp (-(ν * normSq3 k * |r₀ - r|))) := by
    have hExp : (∑ j : Fin 8, ‖fr j - fr₀ j‖ ^ 2) =
        (∑ j : Fin 8, inner ℝ (fr j) (fr j)) + (∑ j : Fin 8, inner ℝ (fr₀ j) (fr₀ j)) -
        2 * (∑ j : Fin 8, inner ℝ (fr j) (fr₀ j)) := by
      have hpt : ∀ j : Fin 8, ‖fr j - fr₀ j‖ ^ 2 =
          inner ℝ (fr j) (fr j) + inner ℝ (fr₀ j) (fr₀ j) - 2 * inner ℝ (fr j) (fr₀ j) := fun j => by
        rw [norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]; ring
      simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hExp, velFeature8_inner, velFeature8_inner, velFeature8_inner]
    unfold solenoidalVelCrossCov integral3D
    have hSimpPair : ∀ (b₁ b₂ : ℝ) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (u₁ u₂ : ℝ) (k : Vec3),
        (∑ α : Fin 3,
          transverseProjC k (vecFourierTransform3D (heatGradProbe b₁ g) k) α *
          starRingEnd ℂ (transverseProjC k (vecFourierTransform3D (heatGradProbe b₂ g) k) α)).re *
        Real.exp (-(ν * normSq3 k * |u₁ - u₂|)) =
        normSq3 (transverseProj k g) * Real.exp (-((b₁ + b₂) * normSq3 k)) *
          Real.exp (-(ν * normSq3 k * |u₁ - u₂|)) := by
      intro b₁ b₂ hb₁ hb₂ u₁ u₂ k
      have hV1 : vecFourierTransform3D (heatGradProbe b₁ g) k =
          fun α => ((Real.exp (-(b₁ * normSq3 k)) : ℝ) : ℂ) * (g α : ℂ) := by
        funext α; change fourierTransform3D (fun x => heatGradProbe b₁ g x α) k = _
        rw [heatGradProbe_ft hb₁ g k α]; ring
      have hV2 : vecFourierTransform3D (heatGradProbe b₂ g) k =
          fun α => ((Real.exp (-(b₂ * normSq3 k)) : ℝ) : ℂ) * (g α : ℂ) := by
        funext α; change fourierTransform3D (fun x => heatGradProbe b₂ g x α) k = _
        rw [heatGradProbe_ft hb₂ g k α]; ring
      rw [hV1, hV2]
      have hP1 : ∀ α : Fin 3,
          transverseProjC k (fun j => ((Real.exp (-(b₁ * normSq3 k)) : ℝ) : ℂ) * (g j : ℂ)) α =
            ((Real.exp (-(b₁ * normSq3 k)) : ℝ) : ℂ) * (transverseProj k g α : ℂ) :=
        fun α => transverseProjC_scale_vec k _ g α
      have hP2 : ∀ α : Fin 3,
          transverseProjC k (fun j => ((Real.exp (-(b₂ * normSq3 k)) : ℝ) : ℂ) * (g j : ℂ)) α =
            ((Real.exp (-(b₂ * normSq3 k)) : ℝ) : ℂ) * (transverseProj k g α : ℂ) :=
        fun α => transverseProjC_scale_vec k _ g α
      simp_rw [hP1, hP2, map_mul, Complex.conj_ofReal]
      congr 1
      rw [Complex.re_sum, normSq3_eq_sum_vh (transverseProj k g), Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ => ?_
      have hexp : Real.exp (-(b₁ * normSq3 k)) * Real.exp (-(b₂ * normSq3 k)) =
          Real.exp (-((b₁ + b₂) * normSq3 k)) := by rw [← Real.exp_add]; congr 1; ring
      rw [show ((Real.exp (-(b₁ * normSq3 k)) : ℝ) : ℂ) * (transverseProj k g α : ℂ) *
            (((Real.exp (-(b₂ * normSq3 k)) : ℝ) : ℂ) * (transverseProj k g α : ℂ)) =
          (((transverseProj k g α) ^ 2 * (Real.exp (-(b₁ * normSq3 k)) *
            Real.exp (-(b₂ * normSq3 k))) : ℝ) : ℂ) by push_cast; ring,
        hexp, Complex.ofReal_re]
    simp_rw [hSimpPair (D * r) (D * r) (mul_pos hD hr_pos) (mul_pos hD hr_pos),
      hSimpPair (D * r₀) (D * r₀) (mul_pos hD hr₀_pos) (mul_pos hD hr₀_pos),
      hSimpPair (D * r) (D * r₀) (mul_pos hD hr_pos) (mul_pos hD hr₀_pos),
      sub_self, abs_zero, mul_zero, neg_zero, Real.exp_zero, mul_one]
    have hIntTerm : ∀ (c : ℝ), 0 < c → ∀ (u : ℝ), 0 ≤ u →
        Integrable (fun k : Vec3 => normSq3 (transverseProj k g) * Real.exp (-(c * normSq3 k)) *
          Real.exp (-(ν * normSq3 k * u))) volume := fun c hc u hu => by
      have hNPm : Measurable (fun k : Vec3 => normSq3 (transverseProj k g)) := by
        have hE : (fun k : Vec3 => normSq3 (transverseProj k g)) =
            fun k => ∑ α : Fin 3, (transverseProj k g α) ^ 2 := funext fun k => normSq3_eq_sum_vh _
        rw [hE]
        refine Finset.measurable_sum _ fun α _ => ?_
        unfold transverseProj dot3
        exact (measurable_const.sub
          (((Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).mul measurable_const).div
            normSq3_continuous_vh.measurable).mul (measurable_pi_apply α))).pow_const 2
      have hM : AEStronglyMeasurable (fun k : Vec3 =>
          normSq3 (transverseProj k g) * Real.exp (-(c * normSq3 k)) *
            Real.exp (-(ν * normSq3 k * u))) volume :=
        ((hNPm.mul (Real.continuous_exp.comp
          (continuous_const.mul normSq3_continuous_vh).neg).measurable).mul
          (Real.continuous_exp.comp
            ((continuous_const.mul normSq3_continuous_vh).mul continuous_const).neg).measurable).aestronglyMeasurable
      refine ((integrable_exp_neg_const_normSq3_vh hc).const_mul (normSq3 g)).mono' hM
        (ae_of_all _ fun k => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (normSq3_nonneg_vh _) (Real.exp_pos _).le)
        (Real.exp_pos _).le)]
      have hle : Real.exp (-(ν * normSq3 k * u)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (mul_nonneg hν.le (normSq3_nonneg_vh k)) hu))
      calc normSq3 (transverseProj k g) * Real.exp (-(c * normSq3 k)) * Real.exp (-(ν * normSq3 k * u))
          ≤ normSq3 g * Real.exp (-(c * normSq3 k)) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_right (normSq3_transverseProj_le_vh k g) (Real.exp_pos _).le)
              hle (Real.exp_pos _).le (mul_nonneg (normSq3_nonneg_vh g) (Real.exp_pos _).le)
        _ = normSq3 g * Real.exp (-(c * normSq3 k)) := mul_one _
    have hI1 : Integrable (fun k : Vec3 => normSq3 (transverseProj k g) *
        Real.exp (-((D * r + D * r) * normSq3 k))) volume := by
      simpa [mul_one] using hIntTerm (D * r + D * r) (by positivity) 0 le_rfl
    have hI2 : Integrable (fun k : Vec3 => normSq3 (transverseProj k g) *
        Real.exp (-((D * r₀ + D * r₀) * normSq3 k))) volume := by
      simpa [mul_one] using hIntTerm (D * r₀ + D * r₀) (by positivity) 0 le_rfl
    have hI3 : Integrable (fun k : Vec3 => normSq3 (transverseProj k g) *
        Real.exp (-((D * r + D * r₀) * normSq3 k)) *
        Real.exp (-(ν * normSq3 k * |(t - r) - (t - r₀)|))) volume :=
      hIntTerm (D * r + D * r₀) (by positivity) |(t - r) - (t - r₀)| (abs_nonneg _)
    have hAlg : ∀ a x y z : ℝ, a * x + a * y - 2 * (a * z) = a * (x + y - 2 * z) := fun _ _ _ _ => by ring
    rw [hAlg]
    congr 1
    rw [← integral_add hI1 hI2, ← integral_const_mul, ← integral_sub (integrable_add_fun hI1 hI2) (hI3.const_mul 2)]
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    have hAbsEq : |(t - r) - (t - r₀)| = |r₀ - r| := by congr 1; ring
    have h1 : D * r + D * r = 2 * D * r := by ring
    have h2 : D * r₀ + D * r₀ = 2 * D * r₀ := by ring
    have h3 : D * r + D * r₀ = D * (r + r₀) := by ring
    rw [hAbsEq, h1, h2, h3]; ring
  rw [dite_eq_left hr_pos, dite_eq_left hr₀_pos, dist_eq_norm]
  change ‖fr - fr₀‖ < ε
  rw [pi_norm_lt_iff hε]
  intro j
  have hj_sq : ‖(fr - fr₀) j‖ ^ 2 < ε ^ 2 := by
    have h1 : ‖(fr - fr₀) j‖ ^ 2 ≤ ∑ i : Fin 8, ‖fr i - fr₀ i‖ ^ 2 := by
      rw [Pi.sub_apply]
      exact Finset.single_le_sum (f := fun i : Fin 8 => ‖fr i - fr₀ i‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    have h2 : ∑ i : Fin 8, ‖fr i - fr₀ i‖ ^ 2 < ε ^ 2 := by
      rw [hSumSq]
      exact (le_abs_self _).trans_lt hDiffLt
    exact h1.trans_lt h2
  nlinarith [norm_nonneg ((fr - fr₀) j)]

/-- The integrand `r ↦ velFeature8 ν (heatGradProbe (D * r) g) (t - r)` is Bochner integrable on `Set.Ioo 0 t`. -/
lemma velFeature8_heatGrad_integrableOn
    {D ν : ℝ} {g : Vec3} (hD : 0 < D) (hν : 0 < ν) (t : ℝ) :
    IntegrableOn
      (fun r : ℝ =>
        if hr : 0 < r then
          velFeature8 ν hν (heatGradProbe (D * r) g) (heatGradProbe_admissible (mul_pos hD hr) g) (t - r)
        else 0)
      (Set.Ioo (0 : ℝ) t) := by
  have hMeas : AEStronglyMeasurable
      (fun r : ℝ =>
        if hr : 0 < r then
          velFeature8 ν hν (heatGradProbe (D * r) g) (heatGradProbe_admissible (mul_pos hD hr) g) (t - r)
        else 0)
      (volume.restrict (Set.Ioo (0 : ℝ) t)) :=
    ((velFeature8_heatGrad_continuousOn (g := g) hD hν t).mono (fun _ hr => hr.1)).aestronglyMeasurable
      measurableSet_Ioo
  by_cases ht : 0 < t
  · have hRpowInt : IntegrableOn (fun r : ℝ => r ^ (-((3 : ℝ) / 4))) (Set.Ioo (0 : ℝ) t) :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num : -1 < -((3 : ℝ) / 4))).1.mono_set
        Set.Ioo_subset_Ioc_self
    refine (hRpowInt.const_mul (norm3 g * (8 * Real.pi * D) ^ (-((3 : ℝ) / 4)))).mono' hMeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [dite_eq_left hr.1]
    exact velFeature8_heatGrad_norm_le hD hν hr.1 (t - r)
  · have hEmp : Set.Ioo (0 : ℝ) t = ∅ := Set.Ioo_eq_empty ht
    rw [hEmp]
    exact integrableOn_empty

/-- The heat integral in `BulkVelL2` for `t ≥ 0`:
`(∫ r in Set.Ioo 0 t, velFeature8 ν (heatGradProbe (D * r) g) (t - r)) = respFeature8 D ν g t`. -/
lemma velFeature8_heatGrad_integral_eq_respFeature8
    {D ν : ℝ} {g : Vec3} (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0)
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ r in Set.Ioo (0 : ℝ) t,
      if hr : 0 < r then
        velFeature8 ν hν (heatGradProbe (D * r) g) (heatGradProbe_admissible (mul_pos hD hr) g) (t - r)
      else 0) =
      respFeature8 D ν g hD hν hg t := by
  have hIntAll := velFeature8_heatGrad_integrableOn (g := g) hD hν t
  -- Compare coordinate-by-coordinate in Fin 8 using ContinuousLinearMap.proj j
  funext j
  have hProj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 8 => BulkL2) j).integral_comp_comm hIntAll
  simp only [ContinuousLinearMap.proj_apply] at hProj
  rw [← hProj]
  have hIntJ : IntegrableOn
      (fun r : ℝ =>
        (if hr : 0 < r then
          velFeature8 ν hν (heatGradProbe (D * r) g) (heatGradProbe_admissible (mul_pos hD hr) g) (t - r)
        else 0) j)
      (Set.Ioo (0 : ℝ) t) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 8 => BulkL2) j).integrable_comp hIntAll
  -- For the slots j ≥ 3 both sides are 0
  by_cases hj3 : 3 ≤ j.1
  · have hLhs0 : ∀ r ∈ Set.Ioo (0 : ℝ) t,
        (if hr : 0 < r then
          velFeature8 ν hν (heatGradProbe (D * r) g) (heatGradProbe_admissible (mul_pos hD hr) g) (t - r)
        else 0) j = 0 := by
      intro r hr
      rw [dite_eq_left hr.1]
      fin_cases j
      · simp at hj3
      · simp at hj3
      · simp at hj3
      · change (velImFn_memLp hν (heatGradProbe (D * r) g)
          (heatGradProbe_admissible (mul_pos hD hr.1) g) one_pos (t - r) 0).toLp _ = 0
        apply Lp.ext
        filter_upwards [(velImFn_memLp hν (heatGradProbe (D * r) g)
          (heatGradProbe_admissible (mul_pos hD hr.1) g) one_pos (t - r) 0).coeFn_toLp,
          Lp.coeFn_zero ℝ 2 (volume.prod volume)] with p h1 h2
        rw [h1, h2, Pi.zero_apply]; dsimp [velImFn]
        by_cases hk : p.1 = 0
        · simp [hk]
        · simp only [ite_eq_right hk, Real.one_rpow, one_smul]
          have hIm0 : (transverseProjC p.1 (vecFourierTransform3D (heatGradProbe (D * r) g) p.1) 0).im = 0 := by
            have hV : vecFourierTransform3D (heatGradProbe (D * r) g) p.1 =
                fun α => ((Real.exp (-(D * r * normSq3 p.1)) : ℝ) : ℂ) * (g α : ℂ) := by
              funext α; change fourierTransform3D (fun x => heatGradProbe (D * r) g x α) p.1 = _
              rw [heatGradProbe_ft (mul_pos hD hr.1) g p.1 α]; ring
            rw [hV, transverseProjC_scale_vec, ← Complex.ofReal_mul, Complex.ofReal_im]
          simp [hIm0]
      · change (velImFn_memLp hν (heatGradProbe (D * r) g)
          (heatGradProbe_admissible (mul_pos hD hr.1) g) one_pos (t - r) 1).toLp _ = 0
        apply Lp.ext
        filter_upwards [(velImFn_memLp hν (heatGradProbe (D * r) g)
          (heatGradProbe_admissible (mul_pos hD hr.1) g) one_pos (t - r) 1).coeFn_toLp,
          Lp.coeFn_zero ℝ 2 (volume.prod volume)] with p h1 h2
        rw [h1, h2, Pi.zero_apply]; dsimp [velImFn]
        by_cases hk : p.1 = 0
        · simp [hk]
        · simp only [ite_eq_right hk, Real.one_rpow, one_smul]
          have hIm0 : (transverseProjC p.1 (vecFourierTransform3D (heatGradProbe (D * r) g) p.1) 1).im = 0 := by
            have hV : vecFourierTransform3D (heatGradProbe (D * r) g) p.1 =
                fun α => ((Real.exp (-(D * r * normSq3 p.1)) : ℝ) : ℂ) * (g α : ℂ) := by
              funext α; change fourierTransform3D (fun x => heatGradProbe (D * r) g x α) p.1 = _
              rw [heatGradProbe_ft (mul_pos hD hr.1) g p.1 α]; ring
            rw [hV, transverseProjC_scale_vec, ← Complex.ofReal_mul, Complex.ofReal_im]
          simp [hIm0]
      · change (velImFn_memLp hν (heatGradProbe (D * r) g)
          (heatGradProbe_admissible (mul_pos hD hr.1) g) one_pos (t - r) 2).toLp _ = 0
        apply Lp.ext
        filter_upwards [(velImFn_memLp hν (heatGradProbe (D * r) g)
          (heatGradProbe_admissible (mul_pos hD hr.1) g) one_pos (t - r) 2).coeFn_toLp,
          Lp.coeFn_zero ℝ 2 (volume.prod volume)] with p h1 h2
        rw [h1, h2, Pi.zero_apply]; dsimp [velImFn]
        by_cases hk : p.1 = 0
        · simp [hk]
        · simp only [ite_eq_right hk, Real.one_rpow, one_smul]
          have hIm0 : (transverseProjC p.1 (vecFourierTransform3D (heatGradProbe (D * r) g) p.1) 2).im = 0 := by
            have hV : vecFourierTransform3D (heatGradProbe (D * r) g) p.1 =
                fun α => ((Real.exp (-(D * r * normSq3 p.1)) : ℝ) : ℂ) * (g α : ℂ) := by
              funext α; change fourierTransform3D (fun x => heatGradProbe (D * r) g x α) p.1 = _
              rw [heatGradProbe_ft (mul_pos hD hr.1) g p.1 α]; ring
            rw [hV, transverseProjC_scale_vec, ← Complex.ofReal_mul, Complex.ofReal_im]
          simp [hIm0]
      · rfl
      · rfl
    have hRhs0 : respFeature8 D ν g hD hν hg t j = 0 := by
      fin_cases j <;> simp at hj3 <;> simp [respFeature8, ht]
    rw [setIntegral_eq_zero_of_forall_eq_zero hLhs0, hRhs0]
  -- Slots j = α ∈ {0, 1, 2}: compare the inner products with every z : BulkL2
  · let α : Fin 3 := ⟨j.1, by omega⟩
    refine ext_inner_left ℝ fun z => ?_
    rw [← innerSL_apply_apply ℝ z, ← (innerSL ℝ z).integral_comp_comm hIntJ]
    simp only [innerSL_apply_apply]
    -- Represent z by an L² function on Vec3 × ℝ and use Fubini
    let zf : Vec3 × ℝ → ℝ := (z : Vec3 × ℝ → ℝ)
    have hz_mem : MemLp zf 2 (volume.prod volume) := Lp.memLp z
    let μI : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) t)
    let μP : Measure (Vec3 × ℝ) := volume.prod volume
    have : SigmaFinite μI := inferInstance
    have : SigmaFinite μP := inferInstance
    -- The kernel H(r, (k, τ)) = velReFn(r, k, τ) for r ∈ (0, t)
    let H : ℝ → Vec3 × ℝ → ℝ := fun r p =>
      if p.1 = 0 then 0
      else (2 * Real.pi) ^ (-((3 : ℝ) / 2)) * transverseProj p.1 g α *
        Real.exp (-(D * r * normSq3 p.1)) * eqOUKernel (ν * normSq3 p.1) (t - r) p.2
    have hSlice_eq : ∀ r ∈ Set.Ioo (0 : ℝ) t,
        inner ℝ z ((if hr : 0 < r then
          velFeature8 ν hν (heatGradProbe (D * r) g) (heatGradProbe_admissible (mul_pos hD hr) g) (t - r)
        else 0) j) =
        ∫ p : Vec3 × ℝ, zf p * H r p ∂μP := by
      intro r hr
      rw [dite_eq_left hr.1]
      have hJeq : velFeature8 ν hν (heatGradProbe (D * r) g) (heatGradProbe_admissible (mul_pos hD hr.1) g) (t - r) j =
          (velReFn_memLp hν (heatGradProbe (D * r) g) (heatGradProbe_admissible (mul_pos hD hr.1) g) one_pos (t - r) α).toLp
            (velReFn ν (heatGradProbe (D * r) g) 1 (t - r) α) := by
        fin_cases j <;> simp at hj3 <;> rfl
      rw [hJeq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(velReFn_memLp hν (heatGradProbe (D * r) g)
        (heatGradProbe_admissible (mul_pos hD hr.1) g) one_pos (t - r) α).coeFn_toLp] with p hp
      rw [hp, RCLike.inner_apply, conj_trivial, mul_comm]
      congr 1
      dsimp only [velReFn, H]
      by_cases hk : p.1 = 0
      · simp [hk]
      · simp only [ite_eq_right hk, velScale_one, Real.one_rpow, one_smul]
        have hRe : (transverseProjC p.1 (vecFourierTransform3D (heatGradProbe (D * r) g) p.1) α).re =
            transverseProj p.1 g α * Real.exp (-(D * r * normSq3 p.1)) := by
          have hV : vecFourierTransform3D (heatGradProbe (D * r) g) p.1 =
              fun β => ((Real.exp (-(D * r * normSq3 p.1)) : ℝ) : ℂ) * (g β : ℂ) := by
            funext β; change fourierTransform3D (fun x => heatGradProbe (D * r) g x β) p.1 = _
            rw [heatGradProbe_ft (mul_pos hD hr.1) g p.1 β]; ring
          rw [hV, transverseProjC_scale_vec, ← Complex.ofReal_mul, Complex.ofReal_re]; ring
        rw [hRe]; ring
    rw [setIntegral_congr_fun measurableSet_Ioo hSlice_eq]
    -- Product integrability of (r, p) ↦ zf p * H r p on μI.prod μP by Cauchy-Schwarz
    have hH_meas : Measurable (fun rp : ℝ × (Vec3 × ℝ) => H rp.1 rp.2) := by
      have hSet : MeasurableSet {rp : ℝ × (Vec3 × ℝ) | rp.2.1 = 0} :=
        measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_const
      have hPm : Measurable (fun k : Vec3 => transverseProj k g α) := by
        unfold transverseProj dot3
        exact measurable_const.sub
          (((Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).mul measurable_const).div
            normSq3_continuous_vh.measurable).mul (measurable_pi_apply α))
      have hOUm : Measurable (fun rp : ℝ × (Vec3 × ℝ) =>
          eqOUKernel (ν * normSq3 rp.2.1) (t - rp.1) rp.2.2) := by
        unfold eqOUKernel
        have hq : Measurable (fun rp : ℝ × (Vec3 × ℝ) => ν * normSq3 rp.2.1) :=
          measurable_const.mul (normSq3_continuous_vh.measurable.comp (measurable_fst.comp measurable_snd))
        have hS : MeasurableSet {rp : ℝ × (Vec3 × ℝ) |
            0 < ν * normSq3 rp.2.1 ∧ rp.2.2 ≤ t - rp.1} :=
          (measurableSet_lt measurable_const hq).inter
            (measurableSet_le (measurable_snd.comp measurable_snd) (measurable_const.sub measurable_fst))
        refine Measurable.ite hS ?_ measurable_const
        exact (Real.continuous_sqrt.measurable.comp (measurable_const.mul hq)).mul
          (Real.continuous_exp.measurable.comp
            ((hq.mul ((measurable_const.sub measurable_fst).sub (measurable_snd.comp measurable_snd))).neg))
      refine Measurable.ite hSet measurable_const ?_
      exact (((measurable_const.mul (hPm.comp (measurable_fst.comp measurable_snd))).mul
        (Real.continuous_exp.measurable.comp
          (((measurable_const.mul measurable_fst).mul
            (normSq3_continuous_vh.measurable.comp (measurable_fst.comp measurable_snd))).neg))).mul hOUm)
    have hProd_meas : AEStronglyMeasurable (fun rp : ℝ × (Vec3 × ℝ) => zf rp.2 * H rp.1 rp.2) (μI.prod μP) :=
      (hz_mem.aestronglyMeasurable.comp_snd).mul hH_meas.aestronglyMeasurable
    have hH_ae : ∀ r ∈ Set.Ioo (0 : ℝ) t, H r = velReFn ν (heatGradProbe (D * r) g) 1 (t - r) α := by
      intro r hr; funext p; dsimp only [H, velReFn]
      by_cases hk : p.1 = 0
      · simp [hk]
      · simp only [ite_eq_right hk, velScale_one, Real.one_rpow, one_smul]
        have hV : vecFourierTransform3D (heatGradProbe (D * r) g) p.1 =
            fun β => ((Real.exp (-(D * r * normSq3 p.1)) : ℝ) : ℂ) * (g β : ℂ) := by
          funext β; change fourierTransform3D (fun x => heatGradProbe (D * r) g x β) p.1 = _
          rw [heatGradProbe_ft (mul_pos hD hr.1) g p.1 β]; ring
        rw [hV, transverseProjC_scale_vec, ← Complex.ofReal_mul, Complex.ofReal_re]; ring
    have hProd_int : Integrable (fun rp : ℝ × (Vec3 × ℝ) => zf rp.2 * H rp.1 rp.2) (μI.prod μP) := by
      rw [integrable_prod_iff hProd_meas]
      refine ⟨?_, ?_⟩
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
        rw [hH_ae r hr]
        exact hz_mem.integrable_mul
          (velReFn_memLp hν (heatGradProbe (D * r) g) (heatGradProbe_admissible (mul_pos hD hr.1) g) one_pos (t - r) α)
      · have hNormBound : Integrable (fun r : ℝ =>
            ‖z‖ * ‖(if hr : 0 < r then
              velFeature8 ν hν (heatGradProbe (D * r) g) (heatGradProbe_admissible (mul_pos hD hr) g) (t - r)
            else 0) j‖) μI := hIntJ.norm.const_mul ‖z‖
        refine hNormBound.mono'
          ((hProd_meas.norm).integral_prod_right') ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
        rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), dite_eq_left hr.1]
        have hJeq : velFeature8 ν hν (heatGradProbe (D * r) g) (heatGradProbe_admissible (mul_pos hD hr.1) g) (t - r) j =
            (velReFn_memLp hν (heatGradProbe (D * r) g) (heatGradProbe_admissible (mul_pos hD hr.1) g) one_pos (t - r) α).toLp
              (velReFn ν (heatGradProbe (D * r) g) 1 (t - r) α) := by
          fin_cases j <;> simp at hj3 <;> rfl
        rw [hJeq]
        have hCS : (∫ p : Vec3 × ℝ, ‖zf p * H r p‖ ∂μP) ≤
            ‖z‖ * ‖(velReFn_memLp hν (heatGradProbe (D * r) g)
              (heatGradProbe_admissible (mul_pos hD hr.1) g) one_pos (t - r) α).toLp
                (velReFn ν (heatGradProbe (D * r) g) 1 (t - r) α)‖ := by
          let vLp : BulkL2 := (velReFn_memLp hν (heatGradProbe (D * r) g)
            (heatGradProbe_admissible (mul_pos hD hr.1) g) one_pos (t - r) α).toLp
              (velReFn ν (heatGradProbe (D * r) g) 1 (t - r) α)
          have hAeAbs : (fun p : Vec3 × ℝ => ‖zf p * H r p‖) =ᵐ[μP]
              fun p => |zf p| * |(vLp : Vec3 × ℝ → ℝ) p| := by
            filter_upwards [(velReFn_memLp hν (heatGradProbe (D * r) g)
              (heatGradProbe_admissible (mul_pos hD hr.1) g) one_pos (t - r) α).coeFn_toLp] with p hp
            rw [Real.norm_eq_abs, abs_mul, hH_ae r hr, hp]
          rw [integral_congr_ae hAeAbs]
          have hZabs : MemLp (fun p => |zf p|) 2 μP := hz_mem.abs
          have hVabs : MemLp (fun p => |(vLp : Vec3 × ℝ → ℝ) p|) 2 μP := (Lp.memLp vLp).abs
          have hIn : (∫ p : Vec3 × ℝ, |zf p| * |(vLp : Vec3 × ℝ → ℝ) p| ∂μP) =
              inner ℝ (hZabs.toLp (fun p => |zf p|)) (hVabs.toLp (fun p => |(vLp : Vec3 × ℝ → ℝ) p|)) := by
            rw [L2.inner_def]
            refine integral_congr_ae ?_
            filter_upwards [hZabs.coeFn_toLp, hVabs.coeFn_toLp] with p h1 h2
            rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
          rw [hIn]
          have hNZ : ‖hZabs.toLp (fun p => |zf p|)‖ = ‖z‖ := by
            have hEq2 : ‖hZabs.toLp (fun p => |zf p|)‖ ^ 2 = ‖z‖ ^ 2 := by
              rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
              refine integral_congr_ae ?_
              filter_upwards [hZabs.coeFn_toLp] with p hp
              rw [hp, RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial,
                ← sq, sq_abs, ← sq]
            nlinarith [norm_nonneg (hZabs.toLp (fun p => |zf p|)), norm_nonneg z]
          have hNV : ‖hVabs.toLp (fun p => |(vLp : Vec3 × ℝ → ℝ) p|)‖ = ‖vLp‖ := by
            have hEq2 : ‖hVabs.toLp (fun p => |(vLp : Vec3 × ℝ → ℝ) p|)‖ ^ 2 = ‖vLp‖ ^ 2 := by
              rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
              refine integral_congr_ae ?_
              filter_upwards [hVabs.coeFn_toLp] with p hp
              rw [hp, RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial,
                ← sq, sq_abs, ← sq]
            nlinarith [norm_nonneg (hVabs.toLp (fun p => |(vLp : Vec3 × ℝ → ℝ) p|)), norm_nonneg vLp]
          calc inner ℝ (hZabs.toLp (fun p => |zf p|)) (hVabs.toLp (fun p => |(vLp : Vec3 × ℝ → ℝ) p|))
              ≤ ‖hZabs.toLp (fun p => |zf p|)‖ * ‖hVabs.toLp (fun p => |(vLp : Vec3 × ℝ → ℝ) p|)‖ :=
                real_inner_le_norm _ _
            _ = ‖z‖ * ‖vLp‖ := by rw [hNZ, hNV]
        exact hCS
    -- Exchange the integrals by Fubini
    have hFub := integral_prod_symm (fun rp : ℝ × (Vec3 × ℝ) => zf rp.2 * H rp.1 rp.2) hProd_int
    have hFub1 := integral_prod (fun rp : ℝ × (Vec3 × ℝ) => zf rp.2 * H rp.1 rp.2) hProd_int
    change (∫ r : ℝ, (∫ p : Vec3 × ℝ, zf p * H r p ∂μP) ∂μI) = _
    rw [← hFub1, hFub]
    -- For fixed p, ∫_{r ∈ (0, t)} H r p = respCompFn D ν g t α p
    have hInner_r : ∀ p : Vec3 × ℝ, (∫ r : ℝ, zf p * H r p ∂μI) = zf p * respCompFn D ν g t α p := by
      intro p
      rw [integral_const_mul]
      congr 1
      dsimp only [H, respCompFn, μI]
      by_cases hk : p.1 = 0
      · simp [hk]
      · simp only [ite_eq_right hk]
        rw [MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Icc]
        have hPull : (∫ r in Set.Icc (0 : ℝ) t,
            (2 * Real.pi) ^ (-((3 : ℝ) / 2)) * transverseProj p.1 g α *
              Real.exp (-(D * r * normSq3 p.1)) * eqOUKernel (ν * normSq3 p.1) (t - r) p.2) =
            ((2 * Real.pi) ^ (-((3 : ℝ) / 2)) * transverseProj p.1 g α) *
              ∫ r in Set.Icc (0 : ℝ) t,
                Real.exp (-(D * r * normSq3 p.1)) * eqOUKernel (ν * normSq3 p.1) (t - r) p.2 := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Icc fun r _ => by ring
        rw [hPull]
        congr 1
        rw [← setIntegral_Icc_sub_left_vh (t := t) (f := fun r : ℝ =>
          Real.exp (-(D * r * normSq3 p.1)) * eqOUKernel (ν * normSq3 p.1) (t - r) p.2)]
        unfold causalOUKernel eqOUKernel
        have hνq : 0 < ν * normSq3 p.1 := mul_pos hν (normSq3_pos_of_ne_zero_vh hk)
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Icc fun u _ => ?_
        rw [sub_sub_cancel]
        by_cases hτu : p.2 ≤ u
        · rw [ite_eq_left ⟨hνq, hτu⟩, ite_eq_left hτu]
          have h2νq : Real.sqrt (2 * (ν * normSq3 p.1)) = Real.sqrt (2 * ν * normSq3 p.1) := by
            congr 1; ring
          rw [h2νq]
          calc Real.exp (-(D * (t - u) * normSq3 p.1)) *
                (Real.sqrt (2 * ν * normSq3 p.1) * Real.exp (-(ν * normSq3 p.1 * (u - p.2))))
              = Real.sqrt (2 * ν * normSq3 p.1) *
                (Real.exp (-(D * (t - u) * normSq3 p.1)) * Real.exp (-(ν * normSq3 p.1 * (u - p.2)))) := by
                ring
            _ = Real.sqrt (2 * ν * normSq3 p.1) *
                Real.exp (-(D * normSq3 p.1 * (t - u) + ν * normSq3 p.1 * (u - p.2))) := by
                rw [← Real.exp_add]; congr 2; ring
        · rw [ite_eq_right (fun h => hτu h.2), ite_eq_right hτu, mul_zero, mul_zero]
    simp_rw [hInner_r]
    have hRhsJ : respFeature8 D ν g hD hν hg t j =
        (respCompFn_memLp hD hν hg ht α).toLp (respCompFn D ν g t α) := by
      fin_cases j <;> simp at hj3 <;> simp [respFeature8, ht, α]
    rw [hRhsJ, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(respCompFn_memLp hD hν hg ht α).coeFn_toLp] with p hp
    rw [hp, RCLike.inner_apply, conj_trivial, mul_comm]

/-- Corollary 7.2, the common response as a Bochner integral in `L²(Ω)`. For `t ≥ 0` the integrand is integrable on `(0, t)`, and
`(∫ r in Set.Ioo 0 t, iso8 (velFeature8 ν (p_{Dr} g) (t - r))) = iso8 (respFeature8 D ν g t)`
in `Lp ℝ 2 gaussSeqLaw`. -/
theorem iso8_vel_heatGrad_integral_eq_resp
    {D ν : ℝ} {g : Vec3} (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0)
    {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn
      (fun r : ℝ =>
        if hr : 0 < r then
          iso8 (velFeature8 ν hν (heatGradProbe (D * r) g) (heatGradProbe_admissible (mul_pos hD hr) g) (t - r))
        else 0)
      (Set.Ioo (0 : ℝ) t) ∧
    (∫ r in Set.Ioo (0 : ℝ) t,
      if hr : 0 < r then
        iso8 (velFeature8 ν hν (heatGradProbe (D * r) g) (heatGradProbe_admissible (mul_pos hD hr) g) (t - r))
      else 0) =
      iso8 (respFeature8 D ν g hD hν hg t) := by
  have hInt := velFeature8_heatGrad_integrableOn (g := g) hD hν t
  have hMapEq : (fun r : ℝ =>
      if hr : 0 < r then
        iso8 (velFeature8 ν hν (heatGradProbe (D * r) g) (heatGradProbe_admissible (mul_pos hD hr) g) (t - r))
      else 0) =
      fun r => iso8 (if hr : 0 < r then
        velFeature8 ν hν (heatGradProbe (D * r) g) (heatGradProbe_admissible (mul_pos hD hr) g) (t - r)
      else 0) := by
    funext r; split_ifs <;> simp
  rw [hMapEq]
  refine ⟨iso8.integrable_comp hInt, ?_⟩
  rw [iso8.integral_comp_comm hInt, velFeature8_heatGrad_integral_eq_respFeature8 hD hν hg ht]

/-! ### Temperature features `tempEqFeature8` (equilibrium) and `tempExFeature8` (excess) -/

/-- Real part of the excess temperature feature, component `α`: `-(2π)^{-3/2} Re(φ̂(k / √A)) (P_k g)_α Ψ_t(k, τ)`. -/
noncomputable def tempExReFn (D ν : ℝ) (g : Vec3) (φ : Vec3 → ℝ) (A t : ℝ) (α : Fin 3) (p : Vec3 × ℝ) : ℝ :=
  -((fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).re) * respCompFn D ν g t α p

/-- Imaginary part of the excess temperature feature, component `α`: `-(2π)^{-3/2} Im(φ̂(k / √A)) (P_k g)_α Ψ_t(k, τ)`. -/
noncomputable def tempExImFn (D ν : ℝ) (g : Vec3) (φ : Vec3 → ℝ) (A t : ℝ) (α : Fin 3) (p : Vec3 × ℝ) : ℝ :=
  -((fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).im) * respCompFn D ν g t α p

lemma tempExReFn_memLp
    {D ν : ℝ} {g : Vec3} (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0)
    (φ : Vec3 → ℝ) (hφ : Integrable φ volume) (A : ℝ) {t : ℝ} (ht : 0 ≤ t) (α : Fin 3) :
    MemLp (tempExReFn D ν g φ A t α) 2 (volume.prod volume) := by
  have hCont : Continuous (fun p : Vec3 × ℝ =>
      -((fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).re)) :=
    (Complex.continuous_re.comp ((fourierTransform3D_continuous_vh φ hφ).comp
      (continuous_smul_vec3_fst_vh _))).neg
  have hMeas : AEStronglyMeasurable (tempExReFn D ν g φ A t α) (volume.prod volume) :=
    hCont.aestronglyMeasurable.mul (respCompFn_aestronglyMeasurable D ν g t α)
  rw [memLp_two_iff_integrable_sq hMeas]
  have hBase := (respCompFn_memLp hD hν hg ht α).integrable_sq
  refine (hBase.const_mul ((∫ x : Vec3, |φ x|) ^ 2)).mono' (hMeas.pow 2) (ae_of_all _ fun p => ?_)
  dsimp [tempExReFn]
  rw [abs_of_nonneg (sq_nonneg _), mul_pow, neg_sq]
  have h1 : |((fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).re)| ≤ ∫ x : Vec3, |φ x| :=
    (Complex.abs_re_le_norm _).trans (fourierTransform3D_bound_vh φ _)
  have h2 : ((fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).re) ^ 2 ≤ (∫ x : Vec3, |φ x|) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)

lemma tempExImFn_memLp
    {D ν : ℝ} {g : Vec3} (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0)
    (φ : Vec3 → ℝ) (hφ : Integrable φ volume) (A : ℝ) {t : ℝ} (ht : 0 ≤ t) (α : Fin 3) :
    MemLp (tempExImFn D ν g φ A t α) 2 (volume.prod volume) := by
  have hCont : Continuous (fun p : Vec3 × ℝ =>
      -((fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).im)) :=
    (Complex.continuous_im.comp ((fourierTransform3D_continuous_vh φ hφ).comp
      (continuous_smul_vec3_fst_vh _))).neg
  have hMeas : AEStronglyMeasurable (tempExImFn D ν g φ A t α) (volume.prod volume) :=
    hCont.aestronglyMeasurable.mul (respCompFn_aestronglyMeasurable D ν g t α)
  rw [memLp_two_iff_integrable_sq hMeas]
  have hBase := (respCompFn_memLp hD hν hg ht α).integrable_sq
  refine (hBase.const_mul ((∫ x : Vec3, |φ x|) ^ 2)).mono' (hMeas.pow 2) (ae_of_all _ fun p => ?_)
  dsimp [tempExImFn]
  rw [abs_of_nonneg (sq_nonneg _), mul_pow, neg_sq]
  have h1 : |((fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).im)| ≤ ∫ x : Vec3, |φ x| :=
    (Complex.abs_im_le_norm _).trans (fourierTransform3D_bound_vh φ _)
  have h2 : ((fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).im) ^ 2 ≤ (∫ x : Vec3, |φ x|) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)

/-- The equilibrium temperature feature `Θ_eq(φ, t)` in the slots `6, 7`. The slots `0..5` are `0`. -/
noncomputable def tempEqFeature8
    (D : ℝ) (hD : 0 < D) (φ : Vec3 → ℝ) (hφ : Integrable φ volume)
    (hφ2 : Integrable (fun k : Vec3 => ‖fourierTransform3D φ k‖ ^ 2) volume)
    (A : ℝ) (hA : 0 < A) (t : ℝ) : BulkVelL2 :=
  fun r =>
    match r.1 with
    | 6 => eqReL2 D hD φ hφ hφ2 A hA t
    | 7 => eqImL2 D hD φ hφ hφ2 A hA t
    | _ => 0

/-- The excess temperature feature `Θ_ex(φ, t)` for `t ≥ 0`, in the slots `0..5` and with a minus sign. The slots `6, 7` are `0`,
so it is orthogonal to `tempEqFeature8`. For `t < 0` it is zero. -/
noncomputable def tempExFeature8
    (D ν : ℝ) (g : Vec3) (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0)
    (φ : Vec3 → ℝ) (hφ : Integrable φ volume) (A t : ℝ) : BulkVelL2 :=
  fun r =>
    if ht : 0 ≤ t then
      match r.1 with
      | 0 => (tempExReFn_memLp hD hν hg φ hφ A ht 0).toLp (tempExReFn D ν g φ A t 0)
      | 1 => (tempExReFn_memLp hD hν hg φ hφ A ht 1).toLp (tempExReFn D ν g φ A t 1)
      | 2 => (tempExReFn_memLp hD hν hg φ hφ A ht 2).toLp (tempExReFn D ν g φ A t 2)
      | 3 => (tempExImFn_memLp hD hν hg φ hφ A ht 0).toLp (tempExImFn D ν g φ A t 0)
      | 4 => (tempExImFn_memLp hD hν hg φ hφ A ht 1).toLp (tempExImFn D ν g φ A t 1)
      | 5 => (tempExImFn_memLp hD hν hg φ hφ A ht 2).toLp (tempExImFn D ν g φ A t 2)
      | _ => 0
    else 0

lemma tempEqFeature8_orthog_velPhys
    {D ν : ℝ} (hD : 0 < D) (hν : 0 < ν)
    (φ : Vec3 → ℝ) (hφ : Integrable φ volume)
    (hφ2 : Integrable (fun k : Vec3 => ‖fourierTransform3D φ k‖ ^ 2) volume)
    (w : Vec3 → Vec3) (hw : AdmissibleVecProbe w)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (t s : ℝ) :
    (∑ r : Fin 8, inner ℝ (tempEqFeature8 D hD φ hφ hφ2 A hA t r)
      (velFeature8Phys ν hν w hw B hB s r)) = 0 := by
  simp only [Fin.sum_univ_eight, tempEqFeature8, velFeature8Phys, inner_zero_left, inner_zero_right, add_zero]

lemma tempEqFeature8_orthog_resp
    {D ν : ℝ} {g : Vec3} (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0)
    (φ : Vec3 → ℝ) (hφ : Integrable φ volume)
    (hφ2 : Integrable (fun k : Vec3 => ‖fourierTransform3D φ k‖ ^ 2) volume)
    {A : ℝ} (hA : 0 < A) (t s : ℝ) :
    (∑ r : Fin 8, inner ℝ (tempEqFeature8 D hD φ hφ hφ2 A hA t r)
      (respFeature8 D ν g hD hν hg s r)) = 0 := by
  simp only [Fin.sum_univ_eight, tempEqFeature8, respFeature8, inner_zero_left]
  split_ifs <;> simp

lemma tempEqFeature8_orthog_tempEx
    {D ν : ℝ} {g : Vec3} (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0)
    (φ ψ : Vec3 → ℝ) (hφ : Integrable φ volume) (hψ : Integrable ψ volume)
    (hφ2 : Integrable (fun k : Vec3 => ‖fourierTransform3D φ k‖ ^ 2) volume)
    {A B : ℝ} (hA : 0 < A) (t s : ℝ) :
    (∑ r : Fin 8, inner ℝ (tempEqFeature8 D hD φ hφ hφ2 A hA t r)
      (tempExFeature8 D ν g hD hν hg ψ hψ B s r)) = 0 := by
  simp only [Fin.sum_univ_eight, tempEqFeature8, tempExFeature8, inner_zero_left]
  split_ifs <;> simp

lemma tempEqFeature8_inner
    {D : ℝ} (hD : 0 < D)
    (φ ψ : Vec3 → ℝ) (hφ : Integrable φ volume) (hψ : Integrable ψ volume)
    (hφ2 : Integrable (fun k : Vec3 => ‖fourierTransform3D φ k‖ ^ 2) volume)
    (hψ2 : Integrable (fun k : Vec3 => ‖fourierTransform3D ψ k‖ ^ 2) volume)
    {A : ℝ} (hA : 0 < A) (t s : ℝ) :
    (∑ r : Fin 8, inner ℝ (tempEqFeature8 D hD φ hφ hφ2 A hA t r)
      (tempEqFeature8 D hD ψ hψ hψ2 A hA s r)) =
      A ^ (-((1 : ℝ) / 2)) *
        eqCrossCovFourier D
          (fun k => (fourierTransform3D φ k * starRingEnd ℂ (fourierTransform3D ψ k)).re)
          (A * t) (A * s) := by
  simp only [Fin.sum_univ_eight, tempEqFeature8, inner_zero_left, zero_add]
  exact eq_inner_sum_eq hD φ ψ hφ hψ hφ2 hψ2 hA t s

/-- Inner product of two excess temperature features `tempExFeature8` for `A > 0` and `t, s ≥ 0`. It equals
`A^{-1/2} excessCrossCovFourier` at the times `A t`, `A s`. -/
lemma tempExFeature8_inner
    {D ν : ℝ} {g : Vec3} (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0)
    (φ ψ : Vec3 → ℝ) (hφ : Integrable φ volume) (hψ : Integrable ψ volume)
    {A t s : ℝ} (hA : 0 < A) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    (∑ r : Fin 8, inner ℝ (tempExFeature8 D ν g hD hν hg φ hφ A t r)
      (tempExFeature8 D ν g hD hν hg ψ hψ A s r)) =
      A ^ (-((1 : ℝ) / 2)) *
        excessCrossCovFourier D ν g
          (fun k => (fourierTransform3D φ k * starRingEnd ℂ (fourierTransform3D ψ k)).re)
          (A * t) (A * s) := by
  rw [fin8_sum_vel_eq]
  have h6 : tempExFeature8 D ν g hD hν hg φ hφ A t 6 = 0 := by simp [tempExFeature8, ht]
  have h7 : tempExFeature8 D ν g hD hν hg φ hφ A t 7 = 0 := by simp [tempExFeature8, ht]
  rw [h6, h7, inner_zero_left, inner_zero_left, add_zero, add_zero]
  have hComp : ∀ α : Fin 3,
      inner ℝ (tempExFeature8 D ν g hD hν hg φ hφ A t ⟨α.1, by omega⟩)
        (tempExFeature8 D ν g hD hν hg ψ hψ A s ⟨α.1, by omega⟩) +
      inner ℝ (tempExFeature8 D ν g hD hν hg φ hφ A t ⟨3 + α.1, by omega⟩)
        (tempExFeature8 D ν g hD hν hg ψ hψ A s ⟨3 + α.1, by omega⟩) =
      ∫ p : Vec3 × ℝ, (tempExReFn D ν g φ A t α p * tempExReFn D ν g ψ A s α p +
        tempExImFn D ν g φ A t α p * tempExImFn D ν g ψ A s α p) ∂(volume.prod volume) := by
    intro α
    have hR1 : tempExFeature8 D ν g hD hν hg φ hφ A t ⟨α.1, by omega⟩ =
        (tempExReFn_memLp hD hν hg φ hφ A ht α).toLp _ := by fin_cases α <;> simp [tempExFeature8, ht]
    have hR2 : tempExFeature8 D ν g hD hν hg ψ hψ A s ⟨α.1, by omega⟩ =
        (tempExReFn_memLp hD hν hg ψ hψ A hs α).toLp _ := by fin_cases α <;> simp [tempExFeature8, hs]
    have hI1 : tempExFeature8 D ν g hD hν hg φ hφ A t ⟨3 + α.1, by omega⟩ =
        (tempExImFn_memLp hD hν hg φ hφ A ht α).toLp _ := by fin_cases α <;> simp [tempExFeature8, ht]
    have hI2 : tempExFeature8 D ν g hD hν hg ψ hψ A s ⟨3 + α.1, by omega⟩ =
        (tempExImFn_memLp hD hν hg ψ hψ A hs α).toLp _ := by fin_cases α <;> simp [tempExFeature8, hs]
    rw [hR1, hR2, hI1, hI2, L2.inner_def, L2.inner_def]
    have hAeR : (fun p : Vec3 × ℝ =>
        inner ℝ ((tempExReFn_memLp hD hν hg φ hφ A ht α).toLp _ p)
          ((tempExReFn_memLp hD hν hg ψ hψ A hs α).toLp _ p)) =ᵐ[volume.prod volume]
        fun p => tempExReFn D ν g φ A t α p * tempExReFn D ν g ψ A s α p := by
      filter_upwards [(tempExReFn_memLp hD hν hg φ hφ A ht α).coeFn_toLp,
        (tempExReFn_memLp hD hν hg ψ hψ A hs α).coeFn_toLp] with p h1 h2
      rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
    have hAeI : (fun p : Vec3 × ℝ =>
        inner ℝ ((tempExImFn_memLp hD hν hg φ hφ A ht α).toLp _ p)
          ((tempExImFn_memLp hD hν hg ψ hψ A hs α).toLp _ p)) =ᵐ[volume.prod volume]
        fun p => tempExImFn D ν g φ A t α p * tempExImFn D ν g ψ A s α p := by
      filter_upwards [(tempExImFn_memLp hD hν hg φ hφ A ht α).coeFn_toLp,
        (tempExImFn_memLp hD hν hg ψ hψ A hs α).coeFn_toLp] with p h1 h2
      rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [integral_congr_ae hAeR, integral_congr_ae hAeI,
      ← integral_add (memLp_integrable_mul_fun (tempExReFn_memLp hD hν hg φ hφ A ht α)
          (tempExReFn_memLp hD hν hg ψ hψ A hs α))
        (memLp_integrable_mul_fun (tempExImFn_memLp hD hν hg φ hφ A ht α)
          (tempExImFn_memLp hD hν hg ψ hψ A hs α))]
  simp_rw [hComp]
  rw [← integral_finsetSum Finset.univ (fun α _ =>
    integrable_add_fun
      (memLp_integrable_mul_fun (tempExReFn_memLp hD hν hg φ hφ A ht α) (tempExReFn_memLp hD hν hg ψ hψ A hs α))
      (memLp_integrable_mul_fun (tempExImFn_memLp hD hν hg φ hφ A ht α) (tempExImFn_memLp hD hν hg ψ hψ A hs α)))]
  -- Compare pointwise with excessReFn * excessReFn + excessImFn * excessImFn from BulkFiniteScaleField
  have hPt : (fun p : Vec3 × ℝ => ∑ α : Fin 3,
      (tempExReFn D ν g φ A t α p * tempExReFn D ν g ψ A s α p +
       tempExImFn D ν g φ A t α p * tempExImFn D ν g ψ A s α p)) =
      fun p => excessReFn D ν g φ A t p * excessReFn D ν g ψ A s p +
        excessImFn D ν g φ A t p * excessImFn D ν g ψ A s p := by
    funext p
    dsimp only [tempExReFn, tempExImFn, respCompFn, excessReFn, excessImFn, bulkFeatureFn]
    by_cases hk : p.1 = 0
    · simp [hk]
    · simp only [ite_eq_right hk]
      have hSq : Real.sqrt (normSq3 (transverseProj p.1 g)) * Real.sqrt (normSq3 (transverseProj p.1 g)) = normSq3 (transverseProj p.1 g) :=
        Real.mul_self_sqrt (normSq3_nonneg_vh _)
      calc ∑ α : Fin 3,
            (-((fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).re) *
              ((2 * Real.pi) ^ (-((3 : ℝ) / 2)) * transverseProj p.1 g α *
                causalOUKernel D ν (normSq3 p.1) p.2 t) *
             (-((fourierTransform3D ψ (A ^ (-((1 : ℝ) / 2)) • p.1)).re) *
              ((2 * Real.pi) ^ (-((3 : ℝ) / 2)) * transverseProj p.1 g α *
                causalOUKernel D ν (normSq3 p.1) p.2 s)) +
             -((fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).im) *
              ((2 * Real.pi) ^ (-((3 : ℝ) / 2)) * transverseProj p.1 g α *
                causalOUKernel D ν (normSq3 p.1) p.2 t) *
             (-((fourierTransform3D ψ (A ^ (-((1 : ℝ) / 2)) • p.1)).im) *
              ((2 * Real.pi) ^ (-((3 : ℝ) / 2)) * transverseProj p.1 g α *
                causalOUKernel D ν (normSq3 p.1) p.2 s)))
          = (∑ α : Fin 3, (transverseProj p.1 g α) ^ 2) *
            ((((fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).re *
               (fourierTransform3D ψ (A ^ (-((1 : ℝ) / 2)) • p.1)).re +
               (fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).im *
               (fourierTransform3D ψ (A ^ (-((1 : ℝ) / 2)) • p.1)).im) *
              ((2 * Real.pi) ^ (-((3 : ℝ) / 2))) ^ 2 *
              causalOUKernel D ν (normSq3 p.1) p.2 t * causalOUKernel D ν (normSq3 p.1) p.2 s)) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun α _ => by ring
        _ = normSq3 (transverseProj p.1 g) * _ := by rw [normSq3_eq_sum_vh (transverseProj p.1 g)]
        _ = _ := by unfold norm3; (conv_lhs => rw [← hSq]); ring
  rw [hPt]
  have hBase := excess_inner_sum_eq hD hν hg φ ψ hφ hψ hA ht hs
  rw [← hBase]
  unfold excessReL2 excessImL2
  simp only [dite_eq_left ht, dite_eq_left hs, L2.inner_def]
  have hAeR : (fun p : Vec3 × ℝ =>
      inner ℝ ((excessReFn_memLp hD hν hg φ hφ A ht).toLp _ p)
        ((excessReFn_memLp hD hν hg ψ hψ A hs).toLp _ p)) =ᵐ[volume.prod volume]
      fun p => excessReFn D ν g φ A t p * excessReFn D ν g ψ A s p := by
    filter_upwards [(excessReFn_memLp hD hν hg φ hφ A ht).coeFn_toLp,
      (excessReFn_memLp hD hν hg ψ hψ A hs).coeFn_toLp] with p h1 h2
    rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
  have hAeI : (fun p : Vec3 × ℝ =>
      inner ℝ ((excessImFn_memLp hD hν hg φ hφ A ht).toLp _ p)
        ((excessImFn_memLp hD hν hg ψ hψ A hs).toLp _ p)) =ᵐ[volume.prod volume]
      fun p => excessImFn D ν g φ A t p * excessImFn D ν g ψ A s p := by
    filter_upwards [(excessImFn_memLp hD hν hg φ hφ A ht).coeFn_toLp,
      (excessImFn_memLp hD hν hg ψ hψ A hs).coeFn_toLp] with p h1 h2
    rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [integral_congr_ae hAeR, integral_congr_ae hAeI,
    integral_add (memLp_integrable_mul_fun (excessReFn_memLp hD hν hg φ hφ A ht) (excessReFn_memLp hD hν hg ψ hψ A hs))
      (memLp_integrable_mul_fun (excessImFn_memLp hD hν hg φ hφ A ht) (excessImFn_memLp hD hν hg ψ hψ A hs))]

/-- Covariance of the excess temperature `Θ_A(φ, t)` and the velocity `U_A(w, s)`, for `A > 0`, `t ≥ 0` and every real `s`:
`⟪tempExFeature8 φ A t, velFeature8Phys w A s⟫ = -A^{-1/4} velTempMixedCrossCov D ν g φ w (A t) (A s)`. -/
lemma tempExFeature8_velPhys_inner
    {D ν : ℝ} {g : Vec3} (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0)
    (φ : Vec3 → ℝ) (hφ : Integrable φ volume)
    (w : Vec3 → Vec3) (hw : AdmissibleVecProbe w)
    {A t : ℝ} (hA : 0 < A) (ht : 0 ≤ t) (s : ℝ) :
    (∑ r : Fin 8, inner ℝ (tempExFeature8 D ν g hD hν hg φ hφ A t r)
      (velFeature8Phys ν hν w hw A hA s r)) =
      -(A ^ (-((1 : ℝ) / 4))) * velTempMixedCrossCov D ν g φ w (A * t) (A * s) := by
  rw [fin8_sum_vel_eq]
  have h6 : tempExFeature8 D ν g hD hν hg φ hφ A t 6 = 0 := by simp [tempExFeature8, ht]
  have h7 : tempExFeature8 D ν g hD hν hg φ hφ A t 7 = 0 := by simp [tempExFeature8, ht]
  rw [h6, h7, inner_zero_left, inner_zero_left, add_zero, add_zero]
  have hComp : ∀ α : Fin 3,
      inner ℝ (tempExFeature8 D ν g hD hν hg φ hφ A t ⟨α.1, by omega⟩)
        (velFeature8Phys ν hν w hw A hA s ⟨α.1, by omega⟩) +
      inner ℝ (tempExFeature8 D ν g hD hν hg φ hφ A t ⟨3 + α.1, by omega⟩)
        (velFeature8Phys ν hν w hw A hA s ⟨3 + α.1, by omega⟩) =
      ∫ p : Vec3 × ℝ, (tempExReFn D ν g φ A t α p * velReFn ν w A s α p +
        tempExImFn D ν g φ A t α p * velImFn ν w A s α p) ∂(volume.prod volume) := by
    intro α
    have hR1 : tempExFeature8 D ν g hD hν hg φ hφ A t ⟨α.1, by omega⟩ =
        (tempExReFn_memLp hD hν hg φ hφ A ht α).toLp _ := by fin_cases α <;> simp [tempExFeature8, ht]
    have hR2 : velFeature8Phys ν hν w hw A hA s ⟨α.1, by omega⟩ =
        (velReFn_memLp hν w hw hA s α).toLp _ := by fin_cases α <;> rfl
    have hI1 : tempExFeature8 D ν g hD hν hg φ hφ A t ⟨3 + α.1, by omega⟩ =
        (tempExImFn_memLp hD hν hg φ hφ A ht α).toLp _ := by fin_cases α <;> simp [tempExFeature8, ht]
    have hI2 : velFeature8Phys ν hν w hw A hA s ⟨3 + α.1, by omega⟩ =
        (velImFn_memLp hν w hw hA s α).toLp _ := by fin_cases α <;> rfl
    rw [hR1, hR2, hI1, hI2, L2.inner_def, L2.inner_def]
    have hAeR : (fun p : Vec3 × ℝ =>
        inner ℝ ((tempExReFn_memLp hD hν hg φ hφ A ht α).toLp _ p)
          ((velReFn_memLp hν w hw hA s α).toLp _ p)) =ᵐ[volume.prod volume]
        fun p => tempExReFn D ν g φ A t α p * velReFn ν w A s α p := by
      filter_upwards [(tempExReFn_memLp hD hν hg φ hφ A ht α).coeFn_toLp,
        (velReFn_memLp hν w hw hA s α).coeFn_toLp] with p h1 h2
      rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
    have hAeI : (fun p : Vec3 × ℝ =>
        inner ℝ ((tempExImFn_memLp hD hν hg φ hφ A ht α).toLp _ p)
          ((velImFn_memLp hν w hw hA s α).toLp _ p)) =ᵐ[volume.prod volume]
        fun p => tempExImFn D ν g φ A t α p * velImFn ν w A s α p := by
      filter_upwards [(tempExImFn_memLp hD hν hg φ hφ A ht α).coeFn_toLp,
        (velImFn_memLp hν w hw hA s α).coeFn_toLp] with p h1 h2
      rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [integral_congr_ae hAeR, integral_congr_ae hAeI,
      ← integral_add (memLp_integrable_mul_fun (tempExReFn_memLp hD hν hg φ hφ A ht α) (velReFn_memLp hν w hw hA s α))
        (memLp_integrable_mul_fun (tempExImFn_memLp hD hν hg φ hφ A ht α) (velImFn_memLp hν w hw hA s α))]
  simp_rw [hComp]
  rw [← integral_finsetSum Finset.univ (fun α _ =>
    integrable_add_fun
      (memLp_integrable_mul_fun (tempExReFn_memLp hD hν hg φ hφ A ht α) (velReFn_memLp hν w hw hA s α))
      (memLp_integrable_mul_fun (tempExImFn_memLp hD hν hg φ hφ A ht α) (velImFn_memLp hν w hw hA s α)))]
  rw [MeasureTheory.integral_prod _ (integrable_finsetSum _ fun α _ =>
    integrable_add_fun
      (memLp_integrable_mul_fun (tempExReFn_memLp hD hν hg φ hφ A ht α) (velReFn_memLp hν w hw hA s α))
      (memLp_integrable_mul_fun (tempExImFn_memLp hD hν hg φ hφ A ht α) (velImFn_memLp hν w hw hA s α)))]
  have hAE_ne : ∀ᵐ k : Vec3 ∂volume, k ≠ 0 := by rw [ae_iff]; simp
  have hOuter : (fun k : Vec3 => ∫ τ : ℝ, ∑ α : Fin 3,
      (tempExReFn D ν g φ A t α (k, τ) * velReFn ν w A s α (k, τ) +
       tempExImFn D ν g φ A t α (k, τ) * velImFn ν w A s α (k, τ))) =ᵐ[volume]
      fun k => -(A ^ (-((3 : ℝ) / 4)) * (2 * Real.pi) ^ (-(3 : ℝ))) *
        ((fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • k) *
          ∑ α : Fin 3, (transverseProj k g α : ℂ) *
            starRingEnd ℂ (transverseProjC k (vecFourierTransform3D w (A ^ (-((1 : ℝ) / 2)) • k)) α)).re *
         velRespKernel D ν (normSq3 k) t s) := by
    filter_upwards [hAE_ne] with k hk
    have hKer := causalOUKernel_eqOUKernel_inner_eq hD hν (normSq3_pos_of_ne_zero_vh hk) ht s
    have h2pi : (2 * Real.pi) ^ (-((3 : ℝ) / 2)) * velScale A =
        A ^ (-((3 : ℝ) / 4)) * (2 * Real.pi) ^ (-(3 : ℝ)) := by
      unfold velScale
      have hsq : (2 * Real.pi) ^ (-((3 : ℝ) / 2)) * (2 * Real.pi) ^ (-((3 : ℝ) / 2)) =
          (2 * Real.pi) ^ (-(3 : ℝ)) := by
        rw [← Real.rpow_add (by positivity)]; congr 1; norm_num
      rw [← hsq]; ring
    have hSlice : (fun τ : ℝ => ∑ α : Fin 3,
        (tempExReFn D ν g φ A t α (k, τ) * velReFn ν w A s α (k, τ) +
         tempExImFn D ν g φ A t α (k, τ) * velImFn ν w A s α (k, τ))) =
        fun τ => (-(A ^ (-((3 : ℝ) / 4)) * (2 * Real.pi) ^ (-(3 : ℝ))) *
          (fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • k) *
            ∑ α : Fin 3, (transverseProj k g α : ℂ) *
              starRingEnd ℂ (transverseProjC k (vecFourierTransform3D w (A ^ (-((1 : ℝ) / 2)) • k)) α)).re) *
          (causalOUKernel D ν (normSq3 k) τ t * eqOUKernel (ν * normSq3 k) s τ) := by
      funext τ
      rw [Finset.mul_sum, Complex.re_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ => ?_
      dsimp only [tempExReFn, tempExImFn, respCompFn, velReFn, velImFn]
      simp only [ite_eq_right hk, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.conj_re, Complex.conj_im, zero_mul, add_zero, mul_neg]
      calc -((fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • k)).re) *
            ((2 * Real.pi) ^ (-((3 : ℝ) / 2)) * transverseProj k g α *
              causalOUKernel D ν (normSq3 k) τ t) *
            (velScale A *
              (transverseProjC k (vecFourierTransform3D w (A ^ (-((1 : ℝ) / 2)) • k)) α).re *
              eqOUKernel (ν * normSq3 k) s τ) +
            -((fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • k)).im) *
            ((2 * Real.pi) ^ (-((3 : ℝ) / 2)) * transverseProj k g α *
              causalOUKernel D ν (normSq3 k) τ t) *
            (velScale A *
              (transverseProjC k (vecFourierTransform3D w (A ^ (-((1 : ℝ) / 2)) • k)) α).im *
              eqOUKernel (ν * normSq3 k) s τ)
          = -((2 * Real.pi) ^ (-((3 : ℝ) / 2)) * velScale A) *
            ((fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • k)).re *
              (transverseProj k g α *
                (transverseProjC k (vecFourierTransform3D w (A ^ (-((1 : ℝ) / 2)) • k)) α).re) -
             (fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • k)).im *
              -(transverseProj k g α *
                (transverseProjC k (vecFourierTransform3D w (A ^ (-((1 : ℝ) / 2)) • k)) α).im)) *
            (causalOUKernel D ν (normSq3 k) τ t * eqOUKernel (ν * normSq3 k) s τ) := by ring
        _ = _ := by rw [h2pi]; ring
    rw [hSlice, integral_const_mul, hKer.2]; ring
  rw [integral_congr_ae hOuter, integral_const_mul]
  -- Change of variables k = √A • p
  have hSqrtPos : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
  have hCh := Measure.integral_comp_smul (volume : Measure Vec3)
    (fun k : Vec3 =>
      (fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • k) *
        ∑ α : Fin 3, (transverseProj k g α : ℂ) *
          starRingEnd ℂ (transverseProjC k (vecFourierTransform3D w (A ^ (-((1 : ℝ) / 2)) • k)) α)).re *
       velRespKernel D ν (normSq3 k) t s)
    (Real.sqrt A)
  simp only [Module.finrank_fin_fun, abs_inv, abs_pow, abs_of_pos hSqrtPos, smul_eq_mul] at hCh
  have hSubInt : (∫ k : Vec3,
      (fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • k) *
        ∑ α : Fin 3, (transverseProj k g α : ℂ) *
          starRingEnd ℂ (transverseProjC k (vecFourierTransform3D w (A ^ (-((1 : ℝ) / 2)) • k)) α)).re *
       velRespKernel D ν (normSq3 k) t s) =
      ((Real.sqrt A) ^ 3 * A⁻¹) * ∫ p : Vec3,
        (fourierTransform3D φ p *
          ∑ α : Fin 3, (transverseProj p g α : ℂ) *
            starRingEnd ℂ (transverseProjC p (vecFourierTransform3D w p) α)).re *
         velRespKernel D ν (normSq3 p) (A * t) (A * s) := by
    have hMul : ((Real.sqrt A) ^ 3) *
        (((Real.sqrt A) ^ 3)⁻¹ * ∫ k : Vec3,
          (fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • k) *
            ∑ α : Fin 3, (transverseProj k g α : ℂ) *
              starRingEnd ℂ (transverseProjC k (vecFourierTransform3D w (A ^ (-((1 : ℝ) / 2)) • k)) α)).re *
           velRespKernel D ν (normSq3 k) t s) =
        ∫ k : Vec3,
          (fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • k) *
            ∑ α : Fin 3, (transverseProj k g α : ℂ) *
              starRingEnd ℂ (transverseProjC k (vecFourierTransform3D w (A ^ (-((1 : ℝ) / 2)) • k)) α)).re *
           velRespKernel D ν (normSq3 k) t s := by
      rw [← mul_assoc, mul_inv_cancel₀ (pow_pos hSqrtPos 3).ne', one_mul]
    rw [← hMul, ← hCh, mul_assoc]
    congr 1
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    dsimp only
    have hCancel : A ^ (-((1 : ℝ) / 2)) • (Real.sqrt A • p) = p := by
      rw [smul_smul, Real.sqrt_eq_rpow, ← Real.rpow_add hA]; norm_num
    rw [hCancel, transverseProj_smul_vh hSqrtPos.ne', transverseProjC_smul hSqrtPos.ne',
      normSq3_smul_vh, Real.sq_sqrt hA.le, velRespKernel_scale D ν (normSq3 p) hA t s]
    ring
  rw [hSubInt]
  have hPowA : A ^ (-((3 : ℝ) / 4)) * ((Real.sqrt A) ^ 3 * A⁻¹) = A ^ (-((1 : ℝ) / 4)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (A ^ ((1 : ℝ) / 2)) 3, ← Real.rpow_mul hA.le,
      ← Real.rpow_neg_one A, ← Real.rpow_add hA, ← Real.rpow_add hA]
    congr 1; norm_num
  unfold velTempMixedCrossCov integral3D
  calc -(A ^ (-((3 : ℝ) / 4)) * (2 * Real.pi) ^ (-(3 : ℝ))) *
        ((Real.sqrt A ^ 3 * A⁻¹) * ∫ p : Vec3,
          (fourierTransform3D φ p *
            ∑ α : Fin 3, (transverseProj p g α : ℂ) *
              starRingEnd ℂ (transverseProjC p (vecFourierTransform3D w p) α)).re *
           velRespKernel D ν (normSq3 p) (A * t) (A * s))
      = -(A ^ (-((3 : ℝ) / 4)) * (Real.sqrt A ^ 3 * A⁻¹)) *
        ((2 * Real.pi) ^ (-(3 : ℝ)) * ∫ p : Vec3,
          (fourierTransform3D φ p *
            ∑ α : Fin 3, (transverseProj p g α : ℂ) *
              starRingEnd ℂ (transverseProjC p (vecFourierTransform3D w p) α)).re *
           velRespKernel D ν (normSq3 p) (A * t) (A * s)) := by ring
    _ = -(A ^ (-((1 : ℝ) / 4))) *
        ((2 * Real.pi) ^ (-(3 : ℝ)) * ∫ p : Vec3,
          (fourierTransform3D φ p *
            ∑ α : Fin 3, (transverseProj p g α : ℂ) *
              starRingEnd ℂ (transverseProjC p (vecFourierTransform3D w p) α)).re *
           velRespKernel D ν (normSq3 p) (A * t) (A * s)) := by rw [hPowA]

/-- Fourier transform of `heatConv3D b φ`, for `b > 0` and `φ ∈ L¹(ℝ³)`:
`fourierTransform3D (heatConv3D b φ) k = fourierTransform3D φ k * exp(-b * |k|²)`. -/
lemma fourierTransform3D_heatConv3D
    {b : ℝ} (hb : 0 < b) (φ : Vec3 → ℝ) (hφ : Integrable φ volume) (k : Vec3) :
    Integrable (heatConv3D b φ) volume ∧
    fourierTransform3D (heatConv3D b φ) k =
      fourierTransform3D φ k * ((Real.exp (-(b * normSq3 k)) : ℝ) : ℂ) := by
  have hKerInt : Integrable (heatKernel3D b) volume := heatKernel3D_integrable_vh hb
  have hKerNN : ∀ u : Vec3, 0 ≤ heatKernel3D b u := fun u => by unfold heatKernel3D; positivity
  have hKerCont : Continuous (heatKernel3D b) := by
    unfold heatKernel3D
    exact continuous_const.mul (Real.continuous_exp.comp (normSq3_continuous_vh.neg.div_const _))
  -- Product integrability of (x, y) ↦ heatKernel3D b (x - y) * φ y
  let F : Vec3 × Vec3 → ℝ := fun p => heatKernel3D b (sub3 p.1 p.2) * φ p.2
  have hF_meas : AEStronglyMeasurable F (volume.prod volume) :=
    (hKerCont.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable.mul
      hφ.aestronglyMeasurable.comp_snd
  have hF_int : Integrable F (volume.prod volume) := by
    rw [integrable_prod_iff' hF_meas]
    refine ⟨ae_of_all _ fun y => ?_, ?_⟩
    · have hEq : (fun x : Vec3 => F (x, y)) = fun x => heatKernel3D b (x - y) * φ y := rfl
      rw [hEq]; exact (hKerInt.comp_sub_right y).mul_const (φ y)
    · have hNorm : (fun y : Vec3 => ∫ x : Vec3, ‖F (x, y)‖) =
          fun y => (∫ u : Vec3, heatKernel3D b u) * |φ y| := by
        funext y
        have h1 : (fun x : Vec3 => ‖F (x, y)‖) = fun x => heatKernel3D b (x - y) * |φ y| :=
          funext fun x => by dsimp [F]; rw [abs_mul, abs_of_nonneg (hKerNN _)]; rfl
        rw [h1, integral_mul_const, integral_sub_right_eq_self (heatKernel3D b) y]
      rw [hNorm]; exact hφ.norm.const_mul _
  have hConvInt : Integrable (heatConv3D b φ) volume := hF_int.integral_prod_left
  refine ⟨hConvInt, ?_⟩
  -- Complex Fubini for fourierTransform3D (heatConv3D b φ) k
  let G : Vec3 × Vec3 → ℂ := fun p =>
    Complex.exp (-(Complex.I * (dot3 k p.1 : ℂ))) * ((F p : ℝ) : ℂ)
  have hG_meas : AEStronglyMeasurable G (volume.prod volume) :=
    ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (by unfold dot3; simp only [Fin.sum_univ_three]; fun_prop : Continuous fun x : Vec3 => dot3 k x))).neg).comp
      continuous_fst).aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hF_meas)
  have hG_int : Integrable G (volume.prod volume) := by
    refine hF_int.norm.mono' hG_meas (ae_of_all _ fun p => ?_)
    dsimp only [G]
    rw [norm_mul, show -(Complex.I * (dot3 k p.1 : ℂ)) = ((-dot3 k p.1 : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
  have hLhs : fourierTransform3D (heatConv3D b φ) k =
      ∫ x : Vec3, ∫ y : Vec3, G (x, y) := by
    unfold fourierTransform3D heatConv3D
    refine integral_congr_ae ?_
    filter_upwards [(integrable_prod_iff hF_meas).mp hF_int |>.1] with x hx
    have hOfR := ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM hx
    simp only [Complex.ofRealCLM_apply] at hOfR
    dsimp only [G, F]
    rw [← hOfR, ← integral_const_mul]
  rw [hLhs, ← integral_prod G hG_int, integral_prod_symm G hG_int]
  have hInner_x : ∀ y : Vec3,
      (∫ x : Vec3, G (x, y)) =
        (Complex.exp (-(Complex.I * (dot3 k y : ℂ))) * (φ y : ℂ)) *
          ((Real.exp (-(b * normSq3 k)) : ℝ) : ℂ) := by
    intro y
    have hSplit : ∀ x : Vec3, G (x, y) =
        (Complex.exp (-(Complex.I * (dot3 k y : ℂ))) * (φ y : ℂ)) *
        (Complex.exp (-(Complex.I * (dot3 k (x - y) : ℂ))) * (heatKernel3D b (x - y) : ℂ)) := by
      intro x
      dsimp only [G, F]
      have hdot : dot3 k x = dot3 k y + dot3 k (x - y) := by
        unfold dot3; simp only [Fin.sum_univ_three, Pi.sub_apply]; ring
      have hsub : sub3 x y = x - y := rfl
      rw [hsub, hdot, Complex.ofReal_add, mul_add, neg_add, Complex.exp_add, Complex.ofReal_mul]
      ring
    simp_rw [hSplit, integral_const_mul]
    rw [integral_sub_right_eq_self (fun u : Vec3 =>
      Complex.exp (-(Complex.I * (dot3 k u : ℂ))) * (heatKernel3D b u : ℂ)) y]
    exact congrArg _ (fourierTransform3D_heatKernel3D hb k)
  simp_rw [hInner_x, integral_mul_const]
  rfl

/-- The vector test `x ↦ heatConv3D b (phiRescaled3D A φ) x • g`, used with `b = D * r`. -/
noncomputable def heatConvProbe (b A : ℝ) (φ : Vec3 → ℝ) (g : Vec3) : Vec3 → Vec3 :=
  fun x α => heatConv3D b (phiRescaled3D A φ) x * g α

lemma phiRescaled3D_integrable_vh {A : ℝ} (hA : 0 < A) (φ : Vec3 → ℝ) (hφ : Integrable φ volume) :
    Integrable (phiRescaled3D A φ) volume := by
  unfold phiRescaled3D
  have hEq : (fun x : Vec3 => A ^ ((3 : ℝ) / 2) * φ (smul3 (Real.sqrt A) x)) =
      fun x => A ^ ((3 : ℝ) / 2) * φ (Real.sqrt A • x) := rfl
  rw [hEq]
  exact (hφ.comp_smul (Real.sqrt_pos.mpr hA).ne').const_mul _

lemma heatConvProbe_ft
    {b A : ℝ} (hb : 0 < b) (hA : 0 < A) (φ : Vec3 → ℝ) (hφ : Integrable φ volume)
    (g : Vec3) (k : Vec3) (α : Fin 3) :
    fourierTransform3D (fun x => heatConvProbe b A φ g x α) k =
      ((g α : ℝ) : ℂ) * (fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • k) *
        ((Real.exp (-(b * normSq3 k)) : ℝ) : ℂ)) := by
  unfold fourierTransform3D heatConvProbe
  have hEq : (fun x : Vec3 => Complex.exp (-(Complex.I * (dot3 k x : ℂ))) *
      ((heatConv3D b (phiRescaled3D A φ) x * g α : ℝ) : ℂ)) =
      fun x => ((g α : ℝ) : ℂ) *
        (Complex.exp (-(Complex.I * (dot3 k x : ℂ))) * (heatConv3D b (phiRescaled3D A φ) x : ℂ)) := by
    funext x; push_cast; ring
  rw [hEq, integral_const_mul]
  have hConvFT := (fourierTransform3D_heatConv3D hb (phiRescaled3D A φ)
    (phiRescaled3D_integrable_vh hA φ hφ) k).2
  rw [fourierTransform3D_phiRescaled3D hA φ k] at hConvFT
  exact congrArg (((g α : ℝ) : ℂ) * ·) hConvFT

lemma heatConvProbe_admissible
    {b A : ℝ} (hb : 0 < b) (hA : 0 < A) (φ : Vec3 → ℝ) (hφ : Integrable φ volume) (g : Vec3) :
    AdmissibleVecProbe (heatConvProbe b A φ g) := by
  intro α
  have hConvInt := (fourierTransform3D_heatConv3D hb (phiRescaled3D A φ)
    (phiRescaled3D_integrable_vh hA φ hφ) 0).1
  refine ⟨hConvInt.mul_const (g α), ?_⟩
  have hEq : (fun k : Vec3 => ‖fourierTransform3D (fun x => heatConvProbe b A φ g x α) k‖ ^ 2) =
      fun k => (g α) ^ 2 * ‖fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • k)‖ ^ 2 *
        Real.exp (-(2 * b * normSq3 k)) := by
    funext k
    rw [heatConvProbe_ft hb hA φ hφ g k α, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, mul_pow, sq_abs,
      ← Real.exp_nat_mul]
    have h2b : (2 : ℕ) * -(b * normSq3 k) = -(2 * b * normSq3 k) := by push_cast; ring
    rw [h2b]; ring
  rw [hEq]
  refine ((integrable_exp_neg_const_normSq3_vh (by positivity : 0 < 2 * b)).const_mul
    ((g α) ^ 2 * (∫ x : Vec3, |φ x|) ^ 2)).mono'
    ((((continuous_const.mul ((((fourierTransform3D_continuous_vh φ hφ).comp
      (continuous_smul_vec3_vh _)).norm).pow 2))).mul
      (Real.continuous_exp.comp (continuous_const.mul normSq3_continuous_vh).neg)).aestronglyMeasurable)
    (ae_of_all _ fun k => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Real.exp_pos _).le)]
  have hbd : ‖fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • k)‖ ^ 2 ≤ (∫ x : Vec3, |φ x|) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (fourierTransform3D_bound_vh φ _) 2
  have h1 : (g α) ^ 2 * ‖fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • k)‖ ^ 2 ≤
      (g α) ^ 2 * (∫ x : Vec3, |φ x|) ^ 2 :=
    mul_le_mul_of_nonneg_left hbd (sq_nonneg _)
  exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le

/-- The norm of `velFeature8 ν (heatConvProbe (D * r) A φ g) s` is at most `C r^{-3/4}` for `r > 0`, uniformly in `s` and `A`. -/
lemma velFeature8_heatConv_norm_le
    {D ν A : ℝ} {g : Vec3} (hD : 0 < D) (hν : 0 < ν) (hA : 0 < A)
    (φ : Vec3 → ℝ) (hφ : Integrable φ volume) {r : ℝ} (hr : 0 < r) (s : ℝ) :
    ‖velFeature8 ν hν (heatConvProbe (D * r) A φ g)
      (heatConvProbe_admissible (mul_pos hD hr) hA φ hφ g) s‖ ≤
      (∫ x : Vec3, |φ x|) * norm3 g * (8 * Real.pi * D) ^ (-((3 : ℝ) / 4)) * r ^ (-((3 : ℝ) / 4)) := by
  have hDr : 0 < D * r := mul_pos hD hr
  set M1 : ℝ := ∫ x : Vec3, |φ x|
  have hM1_nn : 0 ≤ M1 := integral_nonneg fun _ => abs_nonneg _
  have hNormSq : (∑ j : Fin 8,
      ‖velFeature8 ν hν (heatConvProbe (D * r) A φ g)
        (heatConvProbe_admissible hDr hA φ hφ g) s j‖ ^ 2) ≤
      M1 ^ 2 * normSq3 g * (8 * Real.pi * D) ^ (-((3 : ℝ) / 2)) * r ^ (-((3 : ℝ) / 2)) := by
    have hEq := velFeature8_inner hν (heatConvProbe (D * r) A φ g) (heatConvProbe (D * r) A φ g)
      (heatConvProbe_admissible hDr hA φ hφ g) (heatConvProbe_admissible hDr hA φ hφ g) s s
    simp_rw [real_inner_self_eq_norm_sq] at hEq
    rw [hEq]
    unfold solenoidalVelCrossCov integral3D
    simp only [sub_self, abs_zero, mul_zero, neg_zero, Real.exp_zero, mul_one]
    have hSimp : ∀ k : Vec3,
        (∑ α : Fin 3,
          transverseProjC k (vecFourierTransform3D (heatConvProbe (D * r) A φ g) k) α *
          starRingEnd ℂ (transverseProjC k (vecFourierTransform3D (heatConvProbe (D * r) A φ g) k) α)).re =
        ‖fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • k)‖ ^ 2 *
          normSq3 (transverseProj k g) * Real.exp (-(2 * D * r * normSq3 k)) := by
      intro k
      set z : ℂ := fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • k) *
        ((Real.exp (-(D * r * normSq3 k)) : ℝ) : ℂ)
      have hVec : vecFourierTransform3D (heatConvProbe (D * r) A φ g) k =
          fun α => z * (g α : ℂ) := by
        funext α; change fourierTransform3D (fun x => heatConvProbe (D * r) A φ g x α) k = _
        rw [heatConvProbe_ft hDr hA φ hφ g k α]; dsimp [z]; ring
      rw [hVec]
      have hProj : ∀ α : Fin 3,
          transverseProjC k (fun j => z * (g j : ℂ)) α = z * (transverseProj k g α : ℂ) :=
        fun α => transverseProjC_scale_vec k z g α
      simp_rw [hProj, map_mul, Complex.conj_ofReal]
      rw [Complex.re_sum, normSq3_eq_sum_vh (transverseProj k g), Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ => ?_
      have hz2 : (z * starRingEnd ℂ z).re =
          ‖fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • k)‖ ^ 2 * Real.exp (-(2 * D * r * normSq3 k)) := by
        rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
        dsimp [z]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
          ← Real.exp_nat_mul]
        congr 2; push_cast; ring
      have hFact : (z * (transverseProj k g α : ℂ) * (starRingEnd ℂ z * (transverseProj k g α : ℂ))).re =
          (z * starRingEnd ℂ z).re * (transverseProj k g α) ^ 2 := by
        have hEqC : z * (transverseProj k g α : ℂ) * (starRingEnd ℂ z * (transverseProj k g α : ℂ)) =
            (z * starRingEnd ℂ z) * (((transverseProj k g α) ^ 2 : ℝ) : ℂ) := by push_cast; ring
        rw [hEqC]; simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      rw [hFact, hz2]; ring
    simp_rw [hSimp]
    have hGauss : Integrable (fun k : Vec3 => Real.exp (-(2 * D * r * normSq3 k))) volume :=
      integrable_exp_neg_const_normSq3_vh (by positivity : 0 < 2 * D * r)
    have hGaussVal : (2 * Real.pi) ^ (-(3 : ℝ)) *
        ∫ k : Vec3, Real.exp (-(2 * D * r * normSq3 k)) =
        (8 * Real.pi * D) ^ (-((3 : ℝ) / 2)) * r ^ (-((3 : ℝ) / 2)) := by
      have hInv := heatKernel3D_eq_fourier_inversion (by positivity : 0 < 2 * D * r) (0 : Vec3)
      have hdot0 : ∀ k : Vec3, dot3 k 0 = 0 := fun k => by unfold dot3; simp
      simp_rw [hdot0, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one] at hInv
      have hOfR := ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM hGauss
      simp only [Complex.ofRealCLM_apply] at hOfR
      rw [hOfR, ← Complex.ofReal_mul] at hInv
      have hEqR := Complex.ofReal_injective hInv
      rw [← hEqR]
      unfold heatKernel3D
      simp only [show normSq3 (0 : Vec3) = 0 by unfold normSq3 dot3; simp,
        neg_zero, zero_div, Real.exp_zero, mul_one]
      rw [show 4 * Real.pi * (2 * D * r) = (8 * Real.pi * D) * r by ring,
        Real.mul_rpow (by positivity) hr.le]
    have hNPm : Measurable (fun k : Vec3 => normSq3 (transverseProj k g)) := by
      have hE : (fun k : Vec3 => normSq3 (transverseProj k g)) =
          fun k => ∑ α : Fin 3, (transverseProj k g α) ^ 2 := funext fun k => normSq3_eq_sum_vh _
      rw [hE]
      refine Finset.measurable_sum _ fun α _ => ?_
      unfold transverseProj dot3
      exact (measurable_const.sub
        (((Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).mul measurable_const).div
          normSq3_continuous_vh.measurable).mul (measurable_pi_apply α))).pow_const 2
    have hIntL : Integrable (fun k : Vec3 =>
        ‖fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • k)‖ ^ 2 *
          normSq3 (transverseProj k g) * Real.exp (-(2 * D * r * normSq3 k))) volume := by
      refine (hGauss.const_mul (M1 ^ 2 * normSq3 g)).mono'
        (((((fourierTransform3D_continuous_vh φ hφ).comp (continuous_smul_vec3_vh _)).norm.pow 2).measurable.mul
          hNPm).mul (Real.continuous_exp.comp
          (continuous_const.mul normSq3_continuous_vh).neg).measurable).aestronglyMeasurable
        (ae_of_all _ fun k => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (normSq3_nonneg_vh _)) (Real.exp_pos _).le)]
      have hbd : ‖fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • k)‖ ^ 2 ≤ M1 ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (fourierTransform3D_bound_vh φ _) 2
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hbd (normSq3_transverseProj_le_vh k g) (normSq3_nonneg_vh _) (sq_nonneg _))
        (Real.exp_pos _).le
    have hMono := integral_mono hIntL (hGauss.const_mul (M1 ^ 2 * normSq3 g)) fun k =>
      mul_le_mul_of_nonneg_right
        (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (fourierTransform3D_bound_vh φ _) 2)
          (normSq3_transverseProj_le_vh k g) (normSq3_nonneg_vh _) (sq_nonneg _))
        (Real.exp_pos _).le
    rw [integral_const_mul] at hMono
    calc (2 * Real.pi) ^ (-(3 : ℝ)) *
          ∫ k : Vec3, ‖fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • k)‖ ^ 2 *
            normSq3 (transverseProj k g) * Real.exp (-(2 * D * r * normSq3 k))
        ≤ (2 * Real.pi) ^ (-(3 : ℝ)) * ((M1 ^ 2 * normSq3 g) *
            ∫ k : Vec3, Real.exp (-(2 * D * r * normSq3 k))) :=
          mul_le_mul_of_nonneg_left hMono (Real.rpow_nonneg (by positivity) _)
      _ = (M1 ^ 2 * normSq3 g) * ((2 * Real.pi) ^ (-(3 : ℝ)) *
            ∫ k : Vec3, Real.exp (-(2 * D * r * normSq3 k))) := by ring
      _ = (M1 ^ 2 * normSq3 g) * ((8 * Real.pi * D) ^ (-((3 : ℝ) / 2)) * r ^ (-((3 : ℝ) / 2))) := by
          rw [hGaussVal]
      _ = M1 ^ 2 * normSq3 g * (8 * Real.pi * D) ^ (-((3 : ℝ) / 2)) * r ^ (-((3 : ℝ) / 2)) := by ring
  rw [pi_norm_le_iff_of_nonneg (by unfold norm3; positivity)]
  intro j
  have hj_sq : ‖velFeature8 ν hν (heatConvProbe (D * r) A φ g)
      (heatConvProbe_admissible hDr hA φ hφ g) s j‖ ^ 2 ≤
      (M1 * norm3 g * (8 * Real.pi * D) ^ (-((3 : ℝ) / 4)) * r ^ (-((3 : ℝ) / 4))) ^ 2 := by
    have h1 := (Finset.single_le_sum (f := fun j : Fin 8 =>
      ‖velFeature8 ν hν (heatConvProbe (D * r) A φ g)
        (heatConvProbe_admissible hDr hA φ hφ g) s j‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans hNormSq
    have hRhs : (M1 * norm3 g * (8 * Real.pi * D) ^ (-((3 : ℝ) / 4)) * r ^ (-((3 : ℝ) / 4))) ^ 2 =
        M1 ^ 2 * normSq3 g * (8 * Real.pi * D) ^ (-((3 : ℝ) / 2)) * r ^ (-((3 : ℝ) / 2)) := by
      unfold norm3
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (normSq3_nonneg_vh g),
        ← Real.rpow_natCast ((8 * Real.pi * D) ^ _) 2, ← Real.rpow_mul (by positivity),
        ← Real.rpow_natCast (r ^ _) 2, ← Real.rpow_mul hr.le]
      norm_num
    linarith
  nlinarith [norm_nonneg (velFeature8 ν hν (heatConvProbe (D * r) A φ g)
      (heatConvProbe_admissible hDr hA φ hφ g) s j),
    show 0 ≤ M1 * norm3 g * (8 * Real.pi * D) ^ (-((3 : ℝ) / 4)) * r ^ (-((3 : ℝ) / 4)) by unfold norm3; positivity]

/-- The function `r ↦ velFeature8 ν (heatConvProbe (D * r) A φ g) (t - r)` is continuous in `r > 0`. -/
lemma velFeature8_heatConv_continuousOn
    {D ν A : ℝ} {g : Vec3} (hD : 0 < D) (hν : 0 < ν) (hA : 0 < A)
    (φ : Vec3 → ℝ) (hφ : Integrable φ volume) (t : ℝ) :
    ContinuousOn
      (fun r : ℝ =>
        if hr : 0 < r then
          velFeature8 ν hν (heatConvProbe (D * r) A φ g)
            (heatConvProbe_admissible (mul_pos hD hr) hA φ hφ g) (t - r)
        else 0)
      (Set.Ioi (0 : ℝ)) := by
  intro r₀ hr₀
  have hr₀_pos : 0 < r₀ := Set.mem_Ioi.mp hr₀
  rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  set M1 : ℝ := ∫ x : Vec3, |φ x|
  have hM1_nn : 0 ≤ M1 := integral_nonneg fun _ => abs_nonneg _
  have hDiffTendsto : Tendsto (fun r : ℝ =>
      (2 * Real.pi) ^ (-(3 : ℝ)) * ∫ k : Vec3,
        ‖fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • k)‖ ^ 2 * normSq3 (transverseProj k g) *
          (Real.exp (-(2 * D * r * normSq3 k)) + Real.exp (-(2 * D * r₀ * normSq3 k)) -
           2 * Real.exp (-(D * (r + r₀) * normSq3 k)) * Real.exp (-(ν * normSq3 k * |r₀ - r|))))
      (𝓝[Set.Ioi 0] r₀) (𝓝 0) := by
    have hNPm : Measurable (fun k : Vec3 => normSq3 (transverseProj k g)) := by
      have hE : (fun k : Vec3 => normSq3 (transverseProj k g)) =
          fun k => ∑ α : Fin 3, (transverseProj k g α) ^ 2 := funext fun k => normSq3_eq_sum_vh _
      rw [hE]
      refine Finset.measurable_sum _ fun α _ => ?_
      unfold transverseProj dot3
      exact (measurable_const.sub
        (((Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).mul measurable_const).div
          normSq3_continuous_vh.measurable).mul (measurable_pi_apply α))).pow_const 2
    have hIntLim : Tendsto (fun r : ℝ =>
        ∫ k : Vec3, ‖fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • k)‖ ^ 2 * normSq3 (transverseProj k g) *
          (Real.exp (-(2 * D * r * normSq3 k)) + Real.exp (-(2 * D * r₀ * normSq3 k)) -
           2 * Real.exp (-(D * (r + r₀) * normSq3 k)) * Real.exp (-(ν * normSq3 k * |r₀ - r|))))
        (𝓝[Set.Ioi 0] r₀) (𝓝 (∫ k : Vec3, (0 : ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (bound := fun k : Vec3 => 4 * M1 ^ 2 * normSq3 g * Real.exp (-(D * r₀ * normSq3 k))) ?_ ?_
        ((integrable_exp_neg_const_normSq3_vh (by positivity : 0 < D * r₀)).const_mul _) ?_
      · exact Eventually.of_forall fun r =>
          (((((fourierTransform3D_continuous_vh φ hφ).comp (continuous_smul_vec3_vh _)).norm.pow 2).measurable.mul
            hNPm).mul ((Real.continuous_exp.comp
            (continuous_const.mul normSq3_continuous_vh).neg).add
            (Real.continuous_exp.comp (continuous_const.mul normSq3_continuous_vh).neg) |>.sub
            ((continuous_const.mul (Real.continuous_exp.comp
              (continuous_const.mul normSq3_continuous_vh).neg)).mul
              (Real.continuous_exp.comp
                ((continuous_const.mul normSq3_continuous_vh).mul continuous_const).neg))).measurable).aestronglyMeasurable
      · have hMem : Set.Ioi (r₀ / 2) ∈ 𝓝[Set.Ioi (0 : ℝ)] r₀ :=
          nhdsWithin_le_nhds (Ioi_mem_nhds (by linarith))
        filter_upwards [hMem] with r hr
        have hr_half : r₀ / 2 < r := Set.mem_Ioi.mp hr
        refine ae_of_all _ fun k => ?_
        have hq := normSq3_nonneg_vh k
        have h1 : Real.exp (-(2 * D * r * normSq3 k)) ≤ Real.exp (-(D * r₀ * normSq3 k)) :=
          Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hD.le hq])
        have h2 : Real.exp (-(2 * D * r₀ * normSq3 k)) ≤ Real.exp (-(D * r₀ * normSq3 k)) :=
          Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hD.le hq])
        have h3 : Real.exp (-(D * (r + r₀) * normSq3 k)) ≤ Real.exp (-(D * r₀ * normSq3 k)) :=
          Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hD.le hq])
        have h4 : Real.exp (-(ν * normSq3 k * |r₀ - r|)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (mul_nonneg hν.le hq) (abs_nonneg _)))
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) (normSq3_nonneg_vh _))]
        have hAbs : |Real.exp (-(2 * D * r * normSq3 k)) + Real.exp (-(2 * D * r₀ * normSq3 k)) -
            2 * Real.exp (-(D * (r + r₀) * normSq3 k)) * Real.exp (-(ν * normSq3 k * |r₀ - r|))| ≤
            4 * Real.exp (-(D * r₀ * normSq3 k)) := by
          rw [abs_le]
          constructor <;> nlinarith [Real.exp_pos (-(2 * D * r * normSq3 k)),
            Real.exp_pos (-(2 * D * r₀ * normSq3 k)),
            Real.exp_pos (-(D * (r + r₀) * normSq3 k)),
            Real.exp_pos (-(ν * normSq3 k * |r₀ - r|))]
        have hCoeff : ‖fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • k)‖ ^ 2 * normSq3 (transverseProj k g) ≤
            M1 ^ 2 * normSq3 g :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (fourierTransform3D_bound_vh φ _) 2)
            (normSq3_transverseProj_le_vh k g) (normSq3_nonneg_vh _) (sq_nonneg _)
        calc ‖fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • k)‖ ^ 2 * normSq3 (transverseProj k g) *
              |Real.exp (-(2 * D * r * normSq3 k)) + Real.exp (-(2 * D * r₀ * normSq3 k)) -
               2 * Real.exp (-(D * (r + r₀) * normSq3 k)) * Real.exp (-(ν * normSq3 k * |r₀ - r|))|
            ≤ (M1 ^ 2 * normSq3 g) * (4 * Real.exp (-(D * r₀ * normSq3 k))) :=
              mul_le_mul hCoeff hAbs (abs_nonneg _) (mul_nonneg (sq_nonneg _) (normSq3_nonneg_vh g))
          _ = 4 * M1 ^ 2 * normSq3 g * Real.exp (-(D * r₀ * normSq3 k)) := by ring
      · refine ae_of_all _ fun k => ?_
        have hc : Continuous (fun r : ℝ =>
            ‖fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • k)‖ ^ 2 * normSq3 (transverseProj k g) *
              (Real.exp (-(2 * D * r * normSq3 k)) + Real.exp (-(2 * D * r₀ * normSq3 k)) -
               2 * Real.exp (-(D * (r + r₀) * normSq3 k)) * Real.exp (-(ν * normSq3 k * |r₀ - r|)))) := by
          fun_prop
        have h0 : ‖fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • k)‖ ^ 2 * normSq3 (transverseProj k g) *
            (Real.exp (-(2 * D * r₀ * normSq3 k)) + Real.exp (-(2 * D * r₀ * normSq3 k)) -
             2 * Real.exp (-(D * (r₀ + r₀) * normSq3 k)) * Real.exp (-(ν * normSq3 k * |r₀ - r₀|))) = 0 := by
          simp only [sub_self, abs_zero, mul_zero, neg_zero, Real.exp_zero, mul_one]
          have h2r : D * (r₀ + r₀) * normSq3 k = 2 * D * r₀ * normSq3 k := by ring
          rw [h2r]; ring
        rw [← h0]; exact hc.continuousWithinAt
    rw [integral_zero] at hIntLim
    simpa [mul_zero] using hIntLim.const_mul ((2 * Real.pi) ^ (-(3 : ℝ)))
  obtain ⟨δ, hδ, hBall⟩ := Metric.tendsto_nhdsWithin_nhds.mp hDiffTendsto (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨δ, hδ, fun r hr hdist => ?_⟩
  have hr_pos : 0 < r := Set.mem_Ioi.mp hr
  have hDiffLt := hBall hr hdist
  rw [Real.dist_eq, sub_zero] at hDiffLt
  let fr : BulkVelL2 :=
    velFeature8 ν hν (heatConvProbe (D * r) A φ g)
      (heatConvProbe_admissible (mul_pos hD hr_pos) hA φ hφ g) (t - r)
  let fr₀ : BulkVelL2 :=
    velFeature8 ν hν (heatConvProbe (D * r₀) A φ g)
      (heatConvProbe_admissible (mul_pos hD hr₀_pos) hA φ hφ g) (t - r₀)
  have hSumSq : (∑ j : Fin 8, ‖fr j - fr₀ j‖ ^ 2) =
      (2 * Real.pi) ^ (-(3 : ℝ)) * ∫ k : Vec3,
        ‖fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • k)‖ ^ 2 * normSq3 (transverseProj k g) *
          (Real.exp (-(2 * D * r * normSq3 k)) + Real.exp (-(2 * D * r₀ * normSq3 k)) -
           2 * Real.exp (-(D * (r + r₀) * normSq3 k)) * Real.exp (-(ν * normSq3 k * |r₀ - r|))) := by
    have hExp : (∑ j : Fin 8, ‖fr j - fr₀ j‖ ^ 2) =
        (∑ j : Fin 8, inner ℝ (fr j) (fr j)) + (∑ j : Fin 8, inner ℝ (fr₀ j) (fr₀ j)) -
        2 * (∑ j : Fin 8, inner ℝ (fr j) (fr₀ j)) := by
      have hpt : ∀ j : Fin 8, ‖fr j - fr₀ j‖ ^ 2 =
          inner ℝ (fr j) (fr j) + inner ℝ (fr₀ j) (fr₀ j) - 2 * inner ℝ (fr j) (fr₀ j) := fun j => by
        rw [norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]; ring
      simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hExp, velFeature8_inner, velFeature8_inner, velFeature8_inner]
    unfold solenoidalVelCrossCov integral3D
    have hSimpPair : ∀ (b₁ b₂ : ℝ) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (u₁ u₂ : ℝ) (k : Vec3),
        (∑ α : Fin 3,
          transverseProjC k (vecFourierTransform3D (heatConvProbe b₁ A φ g) k) α *
          starRingEnd ℂ (transverseProjC k (vecFourierTransform3D (heatConvProbe b₂ A φ g) k) α)).re *
        Real.exp (-(ν * normSq3 k * |u₁ - u₂|)) =
        ‖fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • k)‖ ^ 2 * normSq3 (transverseProj k g) *
          Real.exp (-((b₁ + b₂) * normSq3 k)) * Real.exp (-(ν * normSq3 k * |u₁ - u₂|)) := by
      intro b₁ b₂ hb₁ hb₂ u₁ u₂ k
      set z₁ : ℂ := fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • k) * ((Real.exp (-(b₁ * normSq3 k)) : ℝ) : ℂ)
      set z₂ : ℂ := fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • k) * ((Real.exp (-(b₂ * normSq3 k)) : ℝ) : ℂ)
      have hV1 : vecFourierTransform3D (heatConvProbe b₁ A φ g) k = fun α => z₁ * (g α : ℂ) := by
        funext α; change fourierTransform3D (fun x => heatConvProbe b₁ A φ g x α) k = _
        rw [heatConvProbe_ft hb₁ hA φ hφ g k α]; dsimp [z₁]; ring
      have hV2 : vecFourierTransform3D (heatConvProbe b₂ A φ g) k = fun α => z₂ * (g α : ℂ) := by
        funext α; change fourierTransform3D (fun x => heatConvProbe b₂ A φ g x α) k = _
        rw [heatConvProbe_ft hb₂ hA φ hφ g k α]; dsimp [z₂]; ring
      rw [hV1, hV2]
      have hP1 : ∀ α : Fin 3, transverseProjC k (fun j => z₁ * (g j : ℂ)) α = z₁ * (transverseProj k g α : ℂ) :=
        fun α => transverseProjC_scale_vec k z₁ g α
      have hP2 : ∀ α : Fin 3, transverseProjC k (fun j => z₂ * (g j : ℂ)) α = z₂ * (transverseProj k g α : ℂ) :=
        fun α => transverseProjC_scale_vec k z₂ g α
      simp_rw [hP1, hP2, map_mul, Complex.conj_ofReal]
      congr 1
      rw [Complex.re_sum, normSq3_eq_sum_vh (transverseProj k g), Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ => ?_
      have hz12 : (z₁ * starRingEnd ℂ z₂).re =
          ‖fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • k)‖ ^ 2 * Real.exp (-((b₁ + b₂) * normSq3 k)) := by
        dsimp [z₁, z₂]
        rw [map_mul, Complex.conj_ofReal]
        have hEqC : fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • k) *
              ((Real.exp (-(b₁ * normSq3 k)) : ℝ) : ℂ) *
              (starRingEnd ℂ (fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • k)) *
                ((Real.exp (-(b₂ * normSq3 k)) : ℝ) : ℂ)) =
            (fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • k) *
              starRingEnd ℂ (fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • k))) *
              ((Real.exp (-((b₁ + b₂) * normSq3 k)) : ℝ) : ℂ) := by
          have hexp : Real.exp (-(b₁ * normSq3 k)) * Real.exp (-(b₂ * normSq3 k)) =
              Real.exp (-((b₁ + b₂) * normSq3 k)) := by rw [← Real.exp_add]; congr 1; ring
          rw [← hexp]; push_cast; ring
        rw [hEqC, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
      have hFact : (z₁ * (transverseProj k g α : ℂ) * (starRingEnd ℂ z₂ * (transverseProj k g α : ℂ))).re =
          (z₁ * starRingEnd ℂ z₂).re * (transverseProj k g α) ^ 2 := by
        have hEqC : z₁ * (transverseProj k g α : ℂ) * (starRingEnd ℂ z₂ * (transverseProj k g α : ℂ)) =
            (z₁ * starRingEnd ℂ z₂) * (((transverseProj k g α) ^ 2 : ℝ) : ℂ) := by push_cast; ring
        rw [hEqC]; simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      rw [hFact, hz12]; ring
    simp_rw [hSimpPair (D * r) (D * r) (mul_pos hD hr_pos) (mul_pos hD hr_pos),
      hSimpPair (D * r₀) (D * r₀) (mul_pos hD hr₀_pos) (mul_pos hD hr₀_pos),
      hSimpPair (D * r) (D * r₀) (mul_pos hD hr_pos) (mul_pos hD hr₀_pos),
      sub_self, abs_zero, mul_zero, neg_zero, Real.exp_zero, mul_one]
    have hNPm : Measurable (fun k : Vec3 => normSq3 (transverseProj k g)) := by
      have hE : (fun k : Vec3 => normSq3 (transverseProj k g)) =
          fun k => ∑ α : Fin 3, (transverseProj k g α) ^ 2 := funext fun k => normSq3_eq_sum_vh _
      rw [hE]
      refine Finset.measurable_sum _ fun α _ => ?_
      unfold transverseProj dot3
      exact (measurable_const.sub
        (((Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).mul measurable_const).div
          normSq3_continuous_vh.measurable).mul (measurable_pi_apply α))).pow_const 2
    have hIntTerm : ∀ (c : ℝ), 0 < c → ∀ (u : ℝ), 0 ≤ u →
        Integrable (fun k : Vec3 =>
          ‖fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • k)‖ ^ 2 * normSq3 (transverseProj k g) *
            Real.exp (-(c * normSq3 k)) * Real.exp (-(ν * normSq3 k * u))) volume := fun c hc u hu => by
      refine ((integrable_exp_neg_const_normSq3_vh hc).const_mul (M1 ^ 2 * normSq3 g)).mono'
        ((((((fourierTransform3D_continuous_vh φ hφ).comp (continuous_smul_vec3_vh _)).norm.pow 2).measurable.mul
          hNPm).mul (Real.continuous_exp.comp
          (continuous_const.mul normSq3_continuous_vh).neg).measurable).mul
          (Real.continuous_exp.comp
            ((continuous_const.mul normSq3_continuous_vh).mul continuous_const).neg).measurable).aestronglyMeasurable
        (ae_of_all _ fun k => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (normSq3_nonneg_vh _))
        (Real.exp_pos _).le) (Real.exp_pos _).le)]
      have hle : Real.exp (-(ν * normSq3 k * u)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (mul_nonneg hν.le (normSq3_nonneg_vh k)) hu))
      have hC : ‖fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • k)‖ ^ 2 * normSq3 (transverseProj k g) ≤
          M1 ^ 2 * normSq3 g :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (fourierTransform3D_bound_vh φ _) 2)
          (normSq3_transverseProj_le_vh k g) (normSq3_nonneg_vh _) (sq_nonneg _)
      calc ‖fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • k)‖ ^ 2 * normSq3 (transverseProj k g) *
            Real.exp (-(c * normSq3 k)) * Real.exp (-(ν * normSq3 k * u))
          ≤ (M1 ^ 2 * normSq3 g) * Real.exp (-(c * normSq3 k)) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le)
              hle (Real.exp_pos _).le (mul_nonneg (mul_nonneg (sq_nonneg _) (normSq3_nonneg_vh g)) (Real.exp_pos _).le)
        _ = M1 ^ 2 * normSq3 g * Real.exp (-(c * normSq3 k)) := mul_one _
    have hI1 : Integrable (fun k : Vec3 =>
        ‖fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • k)‖ ^ 2 * normSq3 (transverseProj k g) *
          Real.exp (-((D * r + D * r) * normSq3 k))) volume := by
      simpa [mul_one] using hIntTerm (D * r + D * r) (by positivity) 0 le_rfl
    have hI2 : Integrable (fun k : Vec3 =>
        ‖fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • k)‖ ^ 2 * normSq3 (transverseProj k g) *
          Real.exp (-((D * r₀ + D * r₀) * normSq3 k))) volume := by
      simpa [mul_one] using hIntTerm (D * r₀ + D * r₀) (by positivity) 0 le_rfl
    have hI3 : Integrable (fun k : Vec3 =>
        ‖fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • k)‖ ^ 2 * normSq3 (transverseProj k g) *
          Real.exp (-((D * r + D * r₀) * normSq3 k)) *
          Real.exp (-(ν * normSq3 k * |(t - r) - (t - r₀)|))) volume :=
      hIntTerm (D * r + D * r₀) (by positivity) |(t - r) - (t - r₀)| (abs_nonneg _)
    have hAlg : ∀ a x y z : ℝ, a * x + a * y - 2 * (a * z) = a * (x + y - 2 * z) := fun _ _ _ _ => by ring
    rw [hAlg]
    congr 1
    rw [← integral_add hI1 hI2, ← integral_const_mul, ← integral_sub (integrable_add_fun hI1 hI2) (hI3.const_mul 2)]
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    have hAbsEq : |(t - r) - (t - r₀)| = |r₀ - r| := by congr 1; ring
    have h1 : D * r + D * r = 2 * D * r := by ring
    have h2 : D * r₀ + D * r₀ = 2 * D * r₀ := by ring
    have h3 : D * r + D * r₀ = D * (r + r₀) := by ring
    rw [hAbsEq, h1, h2, h3]; ring
  rw [dite_eq_left hr_pos, dite_eq_left hr₀_pos, dist_eq_norm]
  change ‖fr - fr₀‖ < ε
  rw [pi_norm_lt_iff hε]
  intro j
  have hj_sq : ‖(fr - fr₀) j‖ ^ 2 < ε ^ 2 := by
    have h1 : ‖(fr - fr₀) j‖ ^ 2 ≤ ∑ i : Fin 8, ‖fr i - fr₀ i‖ ^ 2 := by
      rw [Pi.sub_apply]
      exact Finset.single_le_sum (f := fun i : Fin 8 => ‖fr i - fr₀ i‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    have h2 : ∑ i : Fin 8, ‖fr i - fr₀ i‖ ^ 2 < ε ^ 2 := by
      rw [hSumSq]
      exact (le_abs_self _).trans_lt hDiffLt
    exact h1.trans_lt h2
  nlinarith [norm_nonneg ((fr - fr₀) j)]

lemma velFeature8_heatConv_integrableOn
    {D ν A : ℝ} {g : Vec3} (hD : 0 < D) (hν : 0 < ν) (hA : 0 < A)
    (φ : Vec3 → ℝ) (hφ : Integrable φ volume) (t : ℝ) :
    IntegrableOn
      (fun r : ℝ =>
        if hr : 0 < r then
          velFeature8 ν hν (heatConvProbe (D * r) A φ g)
            (heatConvProbe_admissible (mul_pos hD hr) hA φ hφ g) (t - r)
        else 0)
      (Set.Ioo (0 : ℝ) t) := by
  have hMeas : AEStronglyMeasurable
      (fun r : ℝ =>
        if hr : 0 < r then
          velFeature8 ν hν (heatConvProbe (D * r) A φ g)
            (heatConvProbe_admissible (mul_pos hD hr) hA φ hφ g) (t - r)
        else 0)
      (volume.restrict (Set.Ioo (0 : ℝ) t)) :=
    ((velFeature8_heatConv_continuousOn (g := g) hD hν hA φ hφ t).mono (fun _ hr => hr.1)).aestronglyMeasurable
      measurableSet_Ioo
  by_cases ht : 0 < t
  · have hRpowInt : IntegrableOn (fun r : ℝ => r ^ (-((3 : ℝ) / 4))) (Set.Ioo (0 : ℝ) t) :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num : -1 < -((3 : ℝ) / 4))).1.mono_set
        Set.Ioo_subset_Ioc_self
    refine (hRpowInt.const_mul ((∫ x : Vec3, |φ x|) * norm3 g *
      (8 * Real.pi * D) ^ (-((3 : ℝ) / 4)))).mono' hMeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [dite_eq_left hr.1]
    exact velFeature8_heatConv_norm_le hD hν hA φ hφ hr.1 (t - r)
  · rw [Set.Ioo_eq_empty ht]
    exact integrableOn_empty

/-- Corollary 7.2, the excess temperature as a Bochner integral in `L²(Ω)`, for `A > 0` and `t ≥ 0`. The integrand is integrable
on `(0, t)`, and
`iso8 (tempExFeature8 φ A t) = -(∫ r in Set.Ioo 0 t, iso8 (velFeature8 ν ((p_{Dr} * φ_A) g) (t - r)))`. -/
theorem iso8_vel_heatConv_integral_eq_neg_tempEx
    {D ν A : ℝ} {g : Vec3} (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0) (hA : 0 < A)
    (φ : Vec3 → ℝ) (hφ : Integrable φ volume) {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn
      (fun r : ℝ =>
        if hr : 0 < r then
          iso8 (velFeature8 ν hν (heatConvProbe (D * r) A φ g)
            (heatConvProbe_admissible (mul_pos hD hr) hA φ hφ g) (t - r))
        else 0)
      (Set.Ioo (0 : ℝ) t) ∧
    iso8 (tempExFeature8 D ν g hD hν hg φ hφ A t) =
      -(∫ r in Set.Ioo (0 : ℝ) t,
        if hr : 0 < r then
          iso8 (velFeature8 ν hν (heatConvProbe (D * r) A φ g)
            (heatConvProbe_admissible (mul_pos hD hr) hA φ hφ g) (t - r))
        else 0) := by
  have hInt := velFeature8_heatConv_integrableOn (g := g) hD hν hA φ hφ t
  have hMapEq : (fun r : ℝ =>
      if hr : 0 < r then
        iso8 (velFeature8 ν hν (heatConvProbe (D * r) A φ g)
          (heatConvProbe_admissible (mul_pos hD hr) hA φ hφ g) (t - r))
      else 0) =
      fun r => iso8 (if hr : 0 < r then
        velFeature8 ν hν (heatConvProbe (D * r) A φ g)
          (heatConvProbe_admissible (mul_pos hD hr) hA φ hφ g) (t - r)
      else 0) := by
    funext r; split_ifs <;> simp
  rw [hMapEq]
  refine ⟨iso8.integrable_comp hInt, ?_⟩
  rw [iso8.integral_comp_comm hInt, ← map_neg]
  congr 1
  -- Prove -(∫ r in Set.Ioo 0 t, velFeature8 (heatConvProbe ...)) = tempExFeature8 coordinatewise
  funext j
  rw [Pi.neg_apply]
  have hProj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 8 => BulkL2) j).integral_comp_comm hInt
  simp only [ContinuousLinearMap.proj_apply] at hProj
  rw [← hProj]
  have hIntJ : IntegrableOn
      (fun r : ℝ =>
        (if hr : 0 < r then
          velFeature8 ν hν (heatConvProbe (D * r) A φ g)
            (heatConvProbe_admissible (mul_pos hD hr) hA φ hφ g) (t - r)
        else 0) j)
      (Set.Ioo (0 : ℝ) t) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 8 => BulkL2) j).integrable_comp hInt
  by_cases hj6 : 6 ≤ j.1
  · have hLhs0 : ∀ r ∈ Set.Ioo (0 : ℝ) t,
        (if hr : 0 < r then
          velFeature8 ν hν (heatConvProbe (D * r) A φ g)
            (heatConvProbe_admissible (mul_pos hD hr) hA φ hφ g) (t - r)
        else 0) j = 0 := by
      intro r hr; rw [dite_eq_left hr.1]
      fin_cases j <;> simp at hj6 <;> rfl
    have hRhs0 : tempExFeature8 D ν g hD hν hg φ hφ A t j = 0 := by
      fin_cases j <;> simp at hj6 <;> simp [tempExFeature8, ht]
    rw [setIntegral_eq_zero_of_forall_eq_zero hLhs0, neg_zero, hRhs0]
  -- Slots j ∈ {0..5}: compare the inner products with every z : BulkL2
  · refine ext_inner_left ℝ fun z => ?_
    rw [inner_neg_right]
    have hComm := (innerSL ℝ z).integral_comp_comm hIntJ
    simp only [innerSL_apply_apply] at hComm
    rw [← hComm]
    let zf : Vec3 × ℝ → ℝ := (z : Vec3 × ℝ → ℝ)
    have hz_mem : MemLp zf 2 (volume.prod volume) := Lp.memLp z
    let μI : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) t)
    let μP : Measure (Vec3 × ℝ) := volume.prod volume
    have : SigmaFinite μI := inferInstance
    have : SigmaFinite μP := inferInstance
    -- Unified slot helper: isIm := (3 ≤ j.1), α := ⟨j.1 % 3, ...⟩
    let α : Fin 3 := ⟨j.1 % 3, Nat.mod_lt _ (by norm_num)⟩
    let coeffPhi : Vec3 → ℝ := fun k =>
      if j.1 < 3 then (fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • k)).re
      else (fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • k)).im
    let H : ℝ → Vec3 × ℝ → ℝ := fun r p =>
      if p.1 = 0 then 0
      else (2 * Real.pi) ^ (-((3 : ℝ) / 2)) * coeffPhi p.1 * transverseProj p.1 g α *
        Real.exp (-(D * r * normSq3 p.1)) * eqOUKernel (ν * normSq3 p.1) (t - r) p.2
    have hH_eq_vel : ∀ r ∈ Set.Ioo (0 : ℝ) t,
        (if j.1 < 3 then velReFn ν (heatConvProbe (D * r) A φ g) 1 (t - r) α
         else velImFn ν (heatConvProbe (D * r) A φ g) 1 (t - r) α) = H r := by
      intro r hr; funext p
      have hV : vecFourierTransform3D (heatConvProbe (D * r) A φ g) p.1 =
          fun β => (fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1) *
            ((Real.exp (-(D * r * normSq3 p.1)) : ℝ) : ℂ)) * (g β : ℂ) := by
        funext β; change fourierTransform3D (fun x => heatConvProbe (D * r) A φ g x β) p.1 = _
        rw [heatConvProbe_ft (mul_pos hD hr.1) hA φ hφ g p.1 β]; ring
      by_cases hlt : j.1 < 3
      · simp only [ite_eq_left hlt, velReFn, H, coeffPhi]
        by_cases hk : p.1 = 0
        · simp [hk]
        · simp only [ite_eq_right hk, velScale_one, Real.one_rpow, one_smul]
          rw [hV, transverseProjC_scale_vec]; simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
          ring
      · simp only [ite_eq_right hlt, velImFn, H, coeffPhi]
        by_cases hk : p.1 = 0
        · simp [hk]
        · simp only [ite_eq_right hk, velScale_one, Real.one_rpow, one_smul]
          rw [hV, transverseProjC_scale_vec]; simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero]
          ring
    have hJ_coeFn : ∀ r (hr : 0 < r),
        ((velFeature8 ν hν (heatConvProbe (D * r) A φ g)
          (heatConvProbe_admissible (mul_pos hD hr) hA φ hφ g) (t - r) j : BulkL2) : Vec3 × ℝ → ℝ)
          =ᵐ[μP]
        (if j.1 < 3 then velReFn ν (heatConvProbe (D * r) A φ g) 1 (t - r) α
         else velImFn ν (heatConvProbe (D * r) A φ g) 1 (t - r) α) := by
      intro r hr
      fin_cases j <;> simp at hj6
      · exact (velReFn_memLp hν _ (heatConvProbe_admissible (mul_pos hD hr) hA φ hφ g) one_pos (t - r) 0).coeFn_toLp
      · exact (velReFn_memLp hν _ (heatConvProbe_admissible (mul_pos hD hr) hA φ hφ g) one_pos (t - r) 1).coeFn_toLp
      · exact (velReFn_memLp hν _ (heatConvProbe_admissible (mul_pos hD hr) hA φ hφ g) one_pos (t - r) 2).coeFn_toLp
      · exact (velImFn_memLp hν _ (heatConvProbe_admissible (mul_pos hD hr) hA φ hφ g) one_pos (t - r) 0).coeFn_toLp
      · exact (velImFn_memLp hν _ (heatConvProbe_admissible (mul_pos hD hr) hA φ hφ g) one_pos (t - r) 1).coeFn_toLp
      · exact (velImFn_memLp hν _ (heatConvProbe_admissible (mul_pos hD hr) hA φ hφ g) one_pos (t - r) 2).coeFn_toLp
    have hSlice_eq : ∀ r ∈ Set.Ioo (0 : ℝ) t,
        inner ℝ z ((if hr : 0 < r then
          velFeature8 ν hν (heatConvProbe (D * r) A φ g)
            (heatConvProbe_admissible (mul_pos hD hr) hA φ hφ g) (t - r)
        else 0) j) =
        ∫ p : Vec3 × ℝ, zf p * H r p ∂μP := by
      intro r hr
      rw [dite_eq_left hr.1, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hJ_coeFn r hr.1] with p hp
      rw [hp, hH_eq_vel r hr, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [setIntegral_congr_fun measurableSet_Ioo hSlice_eq]
    -- Product integrability of (r, p) ↦ zf p * H r p on μI.prod μP
    have hH_meas : Measurable (fun rp : ℝ × (Vec3 × ℝ) => H rp.1 rp.2) := by
      have hSet : MeasurableSet {rp : ℝ × (Vec3 × ℝ) | rp.2.1 = 0} :=
        measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_const
      have hPm : Measurable (fun k : Vec3 => transverseProj k g α) := by
        unfold transverseProj dot3
        exact measurable_const.sub
          (((Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).mul measurable_const).div
            normSq3_continuous_vh.measurable).mul (measurable_pi_apply α))
      have hCm : Measurable coeffPhi := by
        dsimp only [coeffPhi]
        split_ifs
        · exact (Complex.continuous_re.comp ((fourierTransform3D_continuous_vh φ hφ).comp
            (continuous_smul_vec3_vh _))).measurable
        · exact (Complex.continuous_im.comp ((fourierTransform3D_continuous_vh φ hφ).comp
            (continuous_smul_vec3_vh _))).measurable
      have hOUm : Measurable (fun rp : ℝ × (Vec3 × ℝ) =>
          eqOUKernel (ν * normSq3 rp.2.1) (t - rp.1) rp.2.2) := by
        unfold eqOUKernel
        have hq : Measurable (fun rp : ℝ × (Vec3 × ℝ) => ν * normSq3 rp.2.1) :=
          measurable_const.mul (normSq3_continuous_vh.measurable.comp (measurable_fst.comp measurable_snd))
        have hS : MeasurableSet {rp : ℝ × (Vec3 × ℝ) |
            0 < ν * normSq3 rp.2.1 ∧ rp.2.2 ≤ t - rp.1} :=
          (measurableSet_lt measurable_const hq).inter
            (measurableSet_le (measurable_snd.comp measurable_snd) (measurable_const.sub measurable_fst))
        refine Measurable.ite hS ?_ measurable_const
        exact (Real.continuous_sqrt.measurable.comp (measurable_const.mul hq)).mul
          (Real.continuous_exp.measurable.comp
            ((hq.mul ((measurable_const.sub measurable_fst).sub (measurable_snd.comp measurable_snd))).neg))
      refine Measurable.ite hSet measurable_const ?_
      exact ((((measurable_const.mul (hCm.comp (measurable_fst.comp measurable_snd))).mul
        (hPm.comp (measurable_fst.comp measurable_snd))).mul
        (Real.continuous_exp.measurable.comp
          (((measurable_const.mul measurable_fst).mul
            (normSq3_continuous_vh.measurable.comp (measurable_fst.comp measurable_snd))).neg))).mul hOUm)
    have hProd_meas : AEStronglyMeasurable (fun rp : ℝ × (Vec3 × ℝ) => zf rp.2 * H rp.1 rp.2) (μI.prod μP) :=
      (hz_mem.aestronglyMeasurable.comp_snd).mul hH_meas.aestronglyMeasurable
    have hProd_int : Integrable (fun rp : ℝ × (Vec3 × ℝ) => zf rp.2 * H rp.1 rp.2) (μI.prod μP) := by
      rw [integrable_prod_iff hProd_meas]
      refine ⟨?_, ?_⟩
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
        have hH_mem : MemLp (H r) 2 μP := by
          rw [← hH_eq_vel r hr]
          split_ifs
          · exact velReFn_memLp hν _ (heatConvProbe_admissible (mul_pos hD hr.1) hA φ hφ g) one_pos (t - r) α
          · exact velImFn_memLp hν _ (heatConvProbe_admissible (mul_pos hD hr.1) hA φ hφ g) one_pos (t - r) α
        exact hz_mem.integrable_mul hH_mem
      · have hNormBound : Integrable (fun r : ℝ =>
            ‖z‖ * ‖(if hr : 0 < r then
              velFeature8 ν hν (heatConvProbe (D * r) A φ g)
                (heatConvProbe_admissible (mul_pos hD hr) hA φ hφ g) (t - r)
            else 0) j‖) μI := hIntJ.norm.const_mul ‖z‖
        refine hNormBound.mono' ((hProd_meas.norm).integral_prod_right') ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
        rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), dite_eq_left hr.1]
        let vLp : BulkL2 := velFeature8 ν hν (heatConvProbe (D * r) A φ g)
          (heatConvProbe_admissible (mul_pos hD hr.1) hA φ hφ g) (t - r) j
        have hAeAbs : (fun p : Vec3 × ℝ => ‖zf p * H r p‖) =ᵐ[μP]
            fun p => |zf p| * |(vLp : Vec3 × ℝ → ℝ) p| := by
          filter_upwards [hJ_coeFn r hr.1] with p hp
          rw [Real.norm_eq_abs, abs_mul, ← hH_eq_vel r hr, hp]
        rw [integral_congr_ae hAeAbs]
        have hZabs : MemLp (fun p => |zf p|) 2 μP := hz_mem.abs
        have hVabs : MemLp (fun p => |(vLp : Vec3 × ℝ → ℝ) p|) 2 μP := (Lp.memLp vLp).abs
        have hIn : (∫ p : Vec3 × ℝ, |zf p| * |(vLp : Vec3 × ℝ → ℝ) p| ∂μP) =
            inner ℝ (hZabs.toLp (fun p => |zf p|)) (hVabs.toLp (fun p => |(vLp : Vec3 × ℝ → ℝ) p|)) := by
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [hZabs.coeFn_toLp, hVabs.coeFn_toLp] with p h1 h2
          rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
        rw [hIn]
        have hNZ : ‖hZabs.toLp (fun p => |zf p|)‖ = ‖z‖ := by
          have hEq2 : ‖hZabs.toLp (fun p => |zf p|)‖ ^ 2 = ‖z‖ ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
            refine integral_congr_ae ?_
            filter_upwards [hZabs.coeFn_toLp] with p hp
            rw [hp, RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial, ← sq, sq_abs, ← sq]
          nlinarith [norm_nonneg (hZabs.toLp (fun p => |zf p|)), norm_nonneg z]
        have hNV : ‖hVabs.toLp (fun p => |(vLp : Vec3 × ℝ → ℝ) p|)‖ = ‖vLp‖ := by
          have hEq2 : ‖hVabs.toLp (fun p => |(vLp : Vec3 × ℝ → ℝ) p|)‖ ^ 2 = ‖vLp‖ ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
            refine integral_congr_ae ?_
            filter_upwards [hVabs.coeFn_toLp] with p hp
            rw [hp, RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial, ← sq, sq_abs, ← sq]
          nlinarith [norm_nonneg (hVabs.toLp (fun p => |(vLp : Vec3 × ℝ → ℝ) p|)), norm_nonneg vLp]
        calc inner ℝ (hZabs.toLp (fun p => |zf p|)) (hVabs.toLp (fun p => |(vLp : Vec3 × ℝ → ℝ) p|))
            ≤ ‖hZabs.toLp (fun p => |zf p|)‖ * ‖hVabs.toLp (fun p => |(vLp : Vec3 × ℝ → ℝ) p|)‖ :=
              real_inner_le_norm _ _
          _ = ‖z‖ * ‖vLp‖ := by rw [hNZ, hNV]
    have hFub := integral_prod_symm (fun rp : ℝ × (Vec3 × ℝ) => zf rp.2 * H rp.1 rp.2) hProd_int
    have hFub1 := integral_prod (fun rp : ℝ × (Vec3 × ℝ) => zf rp.2 * H rp.1 rp.2) hProd_int
    change _ = -(∫ r : ℝ, (∫ p : Vec3 × ℝ, zf p * H r p ∂μP) ∂μI)
    rw [← hFub1, hFub, ← integral_neg]
    have hInner_r : ∀ p : Vec3 × ℝ,
        -(∫ r : ℝ, zf p * H r p ∂μI) =
          zf p * (-(coeffPhi p.1) * respCompFn D ν g t α p) := by
      intro p
      rw [integral_const_mul, ← mul_neg]
      congr 1
      dsimp only [H, respCompFn, μI]
      by_cases hk : p.1 = 0
      · simp [hk]
      · simp only [ite_eq_right hk]
        rw [MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Icc]
        have hPull : (∫ r in Set.Icc (0 : ℝ) t,
            (2 * Real.pi) ^ (-((3 : ℝ) / 2)) * coeffPhi p.1 * transverseProj p.1 g α *
              Real.exp (-(D * r * normSq3 p.1)) * eqOUKernel (ν * normSq3 p.1) (t - r) p.2) =
            ((2 * Real.pi) ^ (-((3 : ℝ) / 2)) * coeffPhi p.1 * transverseProj p.1 g α) *
              ∫ r in Set.Icc (0 : ℝ) t,
                Real.exp (-(D * r * normSq3 p.1)) * eqOUKernel (ν * normSq3 p.1) (t - r) p.2 := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Icc fun r _ => by ring
        rw [hPull]
        have hKerEq : (∫ r in Set.Icc (0 : ℝ) t,
            Real.exp (-(D * r * normSq3 p.1)) * eqOUKernel (ν * normSq3 p.1) (t - r) p.2) =
            causalOUKernel D ν (normSq3 p.1) p.2 t := by
          rw [← setIntegral_Icc_sub_left_vh (t := t) (f := fun r : ℝ =>
            Real.exp (-(D * r * normSq3 p.1)) * eqOUKernel (ν * normSq3 p.1) (t - r) p.2)]
          unfold causalOUKernel eqOUKernel
          have hνq : 0 < ν * normSq3 p.1 := mul_pos hν (normSq3_pos_of_ne_zero_vh hk)
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Icc fun u _ => ?_
          rw [sub_sub_cancel]
          by_cases hτu : p.2 ≤ u
          · rw [ite_eq_left ⟨hνq, hτu⟩, ite_eq_left hτu]
            have h2νq : Real.sqrt (2 * (ν * normSq3 p.1)) = Real.sqrt (2 * ν * normSq3 p.1) := by
              congr 1; ring
            rw [h2νq]
            calc Real.exp (-(D * (t - u) * normSq3 p.1)) *
                  (Real.sqrt (2 * ν * normSq3 p.1) * Real.exp (-(ν * normSq3 p.1 * (u - p.2))))
                = Real.sqrt (2 * ν * normSq3 p.1) *
                  (Real.exp (-(D * (t - u) * normSq3 p.1)) * Real.exp (-(ν * normSq3 p.1 * (u - p.2)))) := by ring
              _ = Real.sqrt (2 * ν * normSq3 p.1) *
                  Real.exp (-(D * normSq3 p.1 * (t - u) + ν * normSq3 p.1 * (u - p.2))) := by
                  rw [← Real.exp_add]; congr 2; ring
          · rw [ite_eq_right (fun h => hτu h.2), ite_eq_right hτu, mul_zero, mul_zero]
        rw [hKerEq]; ring
    simp_rw [hInner_r]
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    have hLhs_coe : ((tempExFeature8 D ν g hD hν hg φ hφ A t j : BulkL2) : Vec3 × ℝ → ℝ) =ᵐ[μP]
        fun p => -(coeffPhi p.1) * respCompFn D ν g t α p := by
      fin_cases j <;> simp at hj6
      · simp only [tempExFeature8, dite_eq_left ht]
        exact (tempExReFn_memLp hD hν hg φ hφ A ht 0).coeFn_toLp.trans
          (ae_of_all _ fun p => by simp [tempExReFn, coeffPhi, α])
      · simp only [tempExFeature8, dite_eq_left ht]
        exact (tempExReFn_memLp hD hν hg φ hφ A ht 1).coeFn_toLp.trans
          (ae_of_all _ fun p => by simp [tempExReFn, coeffPhi, α])
      · simp only [tempExFeature8, dite_eq_left ht]
        exact (tempExReFn_memLp hD hν hg φ hφ A ht 2).coeFn_toLp.trans
          (ae_of_all _ fun p => by simp [tempExReFn, coeffPhi, α])
      · simp only [tempExFeature8, dite_eq_left ht]
        exact (tempExImFn_memLp hD hν hg φ hφ A ht 0).coeFn_toLp.trans
          (ae_of_all _ fun p => by simp [tempExImFn, coeffPhi, α])
      · simp only [tempExFeature8, dite_eq_left ht]
        exact (tempExImFn_memLp hD hν hg φ hφ A ht 1).coeFn_toLp.trans
          (ae_of_all _ fun p => by simp [tempExImFn, coeffPhi, α])
      · simp only [tempExFeature8, dite_eq_left ht]
        exact (tempExImFn_memLp hD hν hg φ hφ A ht 2).coeFn_toLp.trans
          (ae_of_all _ fun p => by simp [tempExImFn, coeffPhi, α])
    filter_upwards [hLhs_coe] with p hp
    rw [hp, RCLike.inner_apply, conj_trivial, mul_comm]

/-! ### Versions with continuous paths, and convergence in distribution -/

lemma respFeature8_inc_bound
    {D ν : ℝ} {g : Vec3} (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0) :
    ∃ C0 : ℝ, 0 < C0 ∧ ∀ t s : ℝ, 0 ≤ t → 0 ≤ s →
      (∑ r : Fin 8, ‖respFeature8 D ν g hD hν hg t r - respFeature8 D ν g hD hν hg s r‖ ^ 2) ≤
        C0 * Real.sqrt |t - s| := by
  obtain ⟨C0, hC0, hInc⟩ := bulkFeatureL2_increment_bound hD hν hg
  refine ⟨C0, hC0, fun t s ht hs => ?_⟩
  have hEq : (∑ r : Fin 8, ‖respFeature8 D ν g hD hν hg t r - respFeature8 D ν g hD hν hg s r‖ ^ 2) =
      ‖bulkFeatureL2 D ν g hD hν hg t - bulkFeatureL2 D ν g hD hν hg s‖ ^ 2 := by
    have hL : (∑ r : Fin 8, ‖respFeature8 D ν g hD hν hg t r - respFeature8 D ν g hD hν hg s r‖ ^ 2) =
        (∑ r : Fin 8, inner ℝ (respFeature8 D ν g hD hν hg t r) (respFeature8 D ν g hD hν hg t r)) +
        (∑ r : Fin 8, inner ℝ (respFeature8 D ν g hD hν hg s r) (respFeature8 D ν g hD hν hg s r)) -
        2 * (∑ r : Fin 8, inner ℝ (respFeature8 D ν g hD hν hg t r) (respFeature8 D ν g hD hν hg s r)) := by
      have hpt : ∀ r : Fin 8, ‖respFeature8 D ν g hD hν hg t r - respFeature8 D ν g hD hν hg s r‖ ^ 2 =
          inner ℝ (respFeature8 D ν g hD hν hg t r) (respFeature8 D ν g hD hν hg t r) +
          inner ℝ (respFeature8 D ν g hD hν hg s r) (respFeature8 D ν g hD hν hg s r) -
          2 * inner ℝ (respFeature8 D ν g hD hν hg t r) (respFeature8 D ν g hD hν hg s r) := fun r => by
        rw [norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]; ring
      simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hR : ‖bulkFeatureL2 D ν g hD hν hg t - bulkFeatureL2 D ν g hD hν hg s‖ ^ 2 =
        inner ℝ (bulkFeatureL2 D ν g hD hν hg t) (bulkFeatureL2 D ν g hD hν hg t) +
        inner ℝ (bulkFeatureL2 D ν g hD hν hg s) (bulkFeatureL2 D ν g hD hν hg s) -
        2 * inner ℝ (bulkFeatureL2 D ν g hD hν hg t) (bulkFeatureL2 D ν g hD hν hg s) := by
      rw [norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]; ring
    rw [hL, hR, respFeature8_inner hD hν hg ht ht, respFeature8_inner hD hν hg hs hs,
      respFeature8_inner hD hν hg ht hs,
      bulkFeatureL2_inner hD hν hg ht ht, bulkFeatureL2_inner hD hν hg hs hs,
      bulkFeatureL2_inner hD hν hg ht hs]
  rw [hEq]
  exact hInc t s ht hs

/-- There is a version of the common response with continuous paths on `[0, T₀]`, on the space `(ℕ → ℝ, gaussSeqLaw)`. -/
lemma exists_velHeatCommonResponse_core
    {D ν : ℝ} {g : Vec3} (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0)
    {T₀ : ℝ} (hT₀ : 0 < T₀) :
    ∃ R : (ℕ → ℝ) → C(Set.Icc (0 : ℝ) T₀, ℝ),
      (∀ [MeasurableSpace (C(Set.Icc (0 : ℝ) T₀, ℝ))]
         [BorelSpace (C(Set.Icc (0 : ℝ) T₀, ℝ))],
        AEMeasurable R gaussSeqLaw) ∧
      (∀ t : Set.Icc (0 : ℝ) T₀,
        (fun ω => R ω t) =ᵐ[gaussSeqLaw]
          ((iso8 (respFeature8 D ν g hD hν hg (t : ℝ)) : Lp ℝ 2 gaussSeqLaw) : (ℕ → ℝ) → ℝ)) := by
  obtain ⟨C0, hC0, hInc⟩ := respFeature8_inc_bound hD hν hg
  let u : Set.Icc (0 : ℝ) T₀ → ℕ → ℝ := fun t => interleave8 (respFeature8 D ν g hD hν hg (t : ℝ))
  have hu : ∀ t : Set.Icc (0 : ℝ) T₀, Summable (fun n => (u t n) ^ 2) := fun t =>
    interleave8_summable_sq _
  have hIncSeq : ∀ t s : Set.Icc (0 : ℝ) T₀,
      Summable (fun n => (u t n - u s n) ^ 2) ∧
      (∑' n, (u t n - u s n) ^ 2) ≤ C0 * Real.sqrt |(t : ℝ) - (s : ℝ)| := by
    intro t s
    have hEq : (fun n : ℕ => (u t n - u s n) ^ 2) =
        fun n => (interleave8 (respFeature8 D ν g hD hν hg (t : ℝ) -
          respFeature8 D ν g hD hν hg (s : ℝ)) n) ^ 2 := by
      funext n; dsimp [u]; rw [interleave8_sub]
    rw [hEq]
    refine ⟨interleave8_summable_sq _, ?_⟩
    rw [interleave8_tsum_sq]
    exact hInc (t : ℝ) (s : ℝ) t.2.1 s.2.1
  obtain ⟨R, hAEM, hMod⟩ := exists_continuous_gaussian_of_seq_family hT₀ u hu C0 hC0 hIncSeq
  exact ⟨R, hAEM, fun t => (hMod t).trans (iso8_coeFn _).symm⟩

/-- The common response with continuous paths on `(ℕ → ℝ, gaussSeqLaw)`. For `T₀ > 0` it is almost surely equal to
`iso8 (respFeature8 t)` at every `t ∈ [0, T₀]`, and so to `∫_0^t U(p_{Dr} g, t - r) dr`. For `T₀ ≤ 0` it is zero. -/
noncomputable def velHeatCommonResponse
    (D ν : ℝ) (g : Vec3) (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0) (T₀ : ℝ) :
    (ℕ → ℝ) → C(Set.Icc (0 : ℝ) T₀, ℝ) :=
  if hT₀ : 0 < T₀ then Classical.choose (exists_velHeatCommonResponse_core hD hν hg hT₀) else 0

lemma velHeatCommonResponse_aemeasurable
    {D ν : ℝ} {g : Vec3} (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0)
    {T₀ : ℝ} (hT₀ : 0 < T₀)
    [MeasurableSpace (C(Set.Icc (0 : ℝ) T₀, ℝ))]
    [BorelSpace (C(Set.Icc (0 : ℝ) T₀, ℝ))] :
    AEMeasurable (velHeatCommonResponse D ν g hD hν hg T₀) gaussSeqLaw := by
  unfold velHeatCommonResponse; rw [dite_eq_left hT₀]
  exact (Classical.choose_spec (exists_velHeatCommonResponse_core hD hν hg hT₀)).1

lemma velHeatCommonResponse_ae_eq_iso8
    {D ν : ℝ} {g : Vec3} (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0)
    {T₀ : ℝ} (hT₀ : 0 < T₀) (t : Set.Icc (0 : ℝ) T₀) :
    (fun ω => velHeatCommonResponse D ν g hD hν hg T₀ ω t) =ᵐ[gaussSeqLaw]
      ((iso8 (respFeature8 D ν g hD hν hg (t : ℝ)) : Lp ℝ 2 gaussSeqLaw) : (ℕ → ℝ) → ℝ) := by
  unfold velHeatCommonResponse; rw [dite_eq_left hT₀]
  exact (Classical.choose_spec (exists_velHeatCommonResponse_core hD hν hg hT₀)).2 t

lemma velHeatCommonResponse_hasLaw_linearComb
    {D ν : ℝ} {g : Vec3} (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0)
    {T₀ : ℝ} (hT₀ : 0 < T₀)
    (m : ℕ) (ts : Fin m → Set.Icc (0 : ℝ) T₀) (cs : Fin m → ℝ) :
    ∃ v : NNReal,
      (v : ℝ) = ∑ i : Fin m, ∑ j : Fin m,
        cs i * cs j * bulkTwoTimeCov D ν g (ts i : ℝ) (ts j : ℝ) ∧
      HasLaw (fun ω => ∑ i : Fin m, cs i * velHeatCommonResponse D ν g hD hν hg T₀ ω (ts i))
        (gaussianReal 0 v) gaussSeqLaw := by
  let V : BulkVelL2 := ∑ i : Fin m, cs i • respFeature8 D ν g hD hν hg (ts i : ℝ)
  have hVar : (∑ r : Fin 8, ‖V r‖ ^ 2) =
      ∑ i : Fin m, ∑ j : Fin m, cs i * cs j * bulkTwoTimeCov D ν g (ts i : ℝ) (ts j : ℝ) := by
    rw [← iso8_norm_sq V, ← real_inner_self_eq_norm_sq, map_sum]
    simp_rw [map_smul, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, iso8_inner]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [respFeature8_inner hD hν hg (ts i).2.1 (ts j).2.1]; ring
  set v : NNReal := NNReal.mk (∑ r : Fin 8, ‖V r‖ ^ 2) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  refine ⟨v, hVar, ?_⟩
  have hL := iso8_hasLaw V
  have hAe : ((iso8 V : Lp ℝ 2 gaussSeqLaw) : (ℕ → ℝ) → ℝ) =ᵐ[gaussSeqLaw]
      fun ω => ∑ i : Fin m, cs i * velHeatCommonResponse D ν g hD hν hg T₀ ω (ts i) := by
    have hMap : iso8 V = ∑ i : Fin m, cs i • iso8 (respFeature8 D ν g hD hν hg (ts i : ℝ)) := by
      dsimp [V]; rw [map_sum]; refine Finset.sum_congr rfl fun i _ => map_smul _ _ _
    rw [hMap]
    have hSumCoe := lp_finset_sum_smul_coeFn cs
      (fun i : Fin m => iso8 (respFeature8 D ν g hD hν hg (ts i : ℝ)))
    filter_upwards [hSumCoe, ae_all_iff.mpr fun i : Fin m =>
      velHeatCommonResponse_ae_eq_iso8 hD hν hg hT₀ (ts i)] with ω h1 h2
    rw [h1]
    exact Finset.sum_congr rfl fun i _ => by rw [h2 i]
  exact hL.congr hAe.symm

/-- The squared norm of the error of the excess part is the same with eight slots as with four. -/
lemma tempExFeature8_err_norm_sq_eq
    {D ν : ℝ} {g : Vec3} (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0)
    (φ : Vec3 → ℝ) (hφ : Integrable φ volume) (A : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (∑ r : Fin 8, ‖tempExFeature8 D ν g hD hν hg φ hφ A t r +
        (∫ x : Vec3, φ x) • respFeature8 D ν g hD hν hg t r‖ ^ 2) =
      ‖excessReL2 D ν g hD hν hg φ hφ A t + (∫ x : Vec3, φ x) • bulkFeatureL2 D ν g hD hν hg t‖ ^ 2 +
      ‖excessImL2 D ν g hD hν hg φ hφ A t‖ ^ 2 := by
  set m : ℝ := ∫ x : Vec3, φ x
  rw [fin8_sum_vel_eq]
  have h6 : tempExFeature8 D ν g hD hν hg φ hφ A t 6 + m • respFeature8 D ν g hD hν hg t 6 = 0 := by
    simp [tempExFeature8, respFeature8, ht]
  have h7 : tempExFeature8 D ν g hD hν hg φ hφ A t 7 + m • respFeature8 D ν g hD hν hg t 7 = 0 := by
    simp [tempExFeature8, respFeature8, ht]
  rw [h6, h7, norm_zero, zero_pow two_ne_zero, add_zero, add_zero]
  have hComp : ∀ α : Fin 3,
      ‖tempExFeature8 D ν g hD hν hg φ hφ A t ⟨α.1, by omega⟩ +
        m • respFeature8 D ν g hD hν hg t ⟨α.1, by omega⟩‖ ^ 2 +
      ‖tempExFeature8 D ν g hD hν hg φ hφ A t ⟨3 + α.1, by omega⟩ +
        m • respFeature8 D ν g hD hν hg t ⟨3 + α.1, by omega⟩‖ ^ 2 =
      ∫ p : Vec3 × ℝ,
        ((m - (fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).re) ^ 2 +
         ((fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).im) ^ 2) *
        (respCompFn D ν g t α p) ^ 2 ∂(volume.prod volume) := by
    intro α
    have hR : tempExFeature8 D ν g hD hν hg φ hφ A t ⟨α.1, by omega⟩ =
        (tempExReFn_memLp hD hν hg φ hφ A ht α).toLp _ := by fin_cases α <;> simp [tempExFeature8, ht]
    have hF : respFeature8 D ν g hD hν hg t ⟨α.1, by omega⟩ =
        (respCompFn_memLp hD hν hg ht α).toLp _ := by fin_cases α <;> simp [respFeature8, ht]
    have hI : tempExFeature8 D ν g hD hν hg φ hφ A t ⟨3 + α.1, by omega⟩ =
        (tempExImFn_memLp hD hν hg φ hφ A ht α).toLp _ := by fin_cases α <;> simp [tempExFeature8, ht]
    have hF0 : respFeature8 D ν g hD hν hg t ⟨3 + α.1, by omega⟩ = 0 := by
      fin_cases α <;> simp [respFeature8, ht]
    rw [hR, hF, hI, hF0, smul_zero, add_zero, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      L2.inner_def, L2.inner_def]
    have hAeR : (fun p : Vec3 × ℝ =>
        inner ℝ (((tempExReFn_memLp hD hν hg φ hφ A ht α).toLp _ +
            m • (respCompFn_memLp hD hν hg ht α).toLp _ : BulkL2) p)
          (((tempExReFn_memLp hD hν hg φ hφ A ht α).toLp _ +
            m • (respCompFn_memLp hD hν hg ht α).toLp _ : BulkL2) p)) =ᵐ[volume.prod volume]
        fun p => (m - (fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).re) ^ 2 *
          (respCompFn D ν g t α p) ^ 2 := by
      filter_upwards [Lp.coeFn_add ((tempExReFn_memLp hD hν hg φ hφ A ht α).toLp _)
          (m • (respCompFn_memLp hD hν hg ht α).toLp _),
        Lp.coeFn_smul m ((respCompFn_memLp hD hν hg ht α).toLp _),
        (tempExReFn_memLp hD hν hg φ hφ A ht α).coeFn_toLp,
        (respCompFn_memLp hD hν hg ht α).coeFn_toLp] with p h1 h2 h3 h4
      rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, h4, RCLike.inner_apply, conj_trivial]
      dsimp [tempExReFn]; ring
    have hAeI : (fun p : Vec3 × ℝ =>
        inner ℝ (((tempExImFn_memLp hD hν hg φ hφ A ht α).toLp _ : BulkL2) p)
          (((tempExImFn_memLp hD hν hg φ hφ A ht α).toLp _ : BulkL2) p)) =ᵐ[volume.prod volume]
        fun p => ((fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).im) ^ 2 *
          (respCompFn D ν g t α p) ^ 2 := by
      filter_upwards [(tempExImFn_memLp hD hν hg φ hφ A ht α).coeFn_toLp] with p h1
      rw [h1, RCLike.inner_apply, conj_trivial]; dsimp [tempExImFn]; ring
    have hIntR : Integrable (fun p : Vec3 × ℝ =>
        (m - (fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).re) ^ 2 *
          (respCompFn D ν g t α p) ^ 2) (volume.prod volume) := by
      have hMem := (tempExReFn_memLp hD hν hg φ hφ A ht α).add ((respCompFn_memLp hD hν hg ht α).const_mul m)
      exact hMem.integrable_sq.congr (ae_of_all _ fun p => by dsimp [tempExReFn]; ring)
    have hIntI : Integrable (fun p : Vec3 × ℝ =>
        ((fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).im) ^ 2 *
          (respCompFn D ν g t α p) ^ 2) (volume.prod volume) :=
      (tempExImFn_memLp hD hν hg φ hφ A ht α).integrable_sq.congr (ae_of_all _ fun p => by
        dsimp [tempExImFn]; ring)
    rw [integral_congr_ae hAeR, integral_congr_ae hAeI, ← integral_add hIntR hIntI]
    refine integral_congr_ae (ae_of_all _ fun p => by ring)
  simp_rw [hComp]
  have hIntA : ∀ α : Fin 3, Integrable (fun p : Vec3 × ℝ =>
      ((m - (fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).re) ^ 2 +
       ((fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).im) ^ 2) *
      (respCompFn D ν g t α p) ^ 2) (volume.prod volume) := fun α => by
    have h1 := ((tempExReFn_memLp hD hν hg φ hφ A ht α).add
      ((respCompFn_memLp hD hν hg ht α).const_mul m)).integrable_sq
    have h2 := (tempExImFn_memLp hD hν hg φ hφ A ht α).integrable_sq
    exact (h1.add h2).congr (ae_of_all _ fun p => by dsimp [tempExReFn, tempExImFn]; ring)
  rw [← integral_finsetSum Finset.univ (fun α _ => hIntA α)]
  -- Compare with excessReL2 + m • bulkFeatureL2 and excessImL2
  have hRhs : ‖excessReL2 D ν g hD hν hg φ hφ A t + m • bulkFeatureL2 D ν g hD hν hg t‖ ^ 2 +
      ‖excessImL2 D ν g hD hν hg φ hφ A t‖ ^ 2 =
      ∫ p : Vec3 × ℝ,
        ((m - (fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).re) ^ 2 +
         ((fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).im) ^ 2) *
        (bulkFeatureFn D ν g t p) ^ 2 ∂(volume.prod volume) := by
    unfold excessReL2 excessImL2 bulkFeatureL2
    simp only [dite_eq_left ht, ← real_inner_self_eq_norm_sq, L2.inner_def]
    have hAeR : (fun p : Vec3 × ℝ =>
        inner ℝ (((excessReFn_memLp hD hν hg φ hφ A ht).toLp _ +
            m • (bulkFeatureFn_memLp hD hν hg ht).toLp _ : BulkL2) p)
          (((excessReFn_memLp hD hν hg φ hφ A ht).toLp _ +
            m • (bulkFeatureFn_memLp hD hν hg ht).toLp _ : BulkL2) p)) =ᵐ[volume.prod volume]
        fun p => (m - (fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).re) ^ 2 *
          (bulkFeatureFn D ν g t p) ^ 2 := by
      filter_upwards [Lp.coeFn_add ((excessReFn_memLp hD hν hg φ hφ A ht).toLp _)
          (m • (bulkFeatureFn_memLp hD hν hg ht).toLp _),
        Lp.coeFn_smul m ((bulkFeatureFn_memLp hD hν hg ht).toLp _),
        (excessReFn_memLp hD hν hg φ hφ A ht).coeFn_toLp,
        (bulkFeatureFn_memLp hD hν hg ht).coeFn_toLp] with p h1 h2 h3 h4
      rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, h4, RCLike.inner_apply, conj_trivial]
      dsimp [excessReFn]; ring
    have hAeI : (fun p : Vec3 × ℝ =>
        inner ℝ (((excessImFn_memLp hD hν hg φ hφ A ht).toLp _ : BulkL2) p)
          (((excessImFn_memLp hD hν hg φ hφ A ht).toLp _ : BulkL2) p)) =ᵐ[volume.prod volume]
        fun p => ((fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).im) ^ 2 *
          (bulkFeatureFn D ν g t p) ^ 2 := by
      filter_upwards [(excessImFn_memLp hD hν hg φ hφ A ht).coeFn_toLp] with p h1
      rw [h1, RCLike.inner_apply, conj_trivial]; dsimp [excessImFn]; ring
    have hIntR : Integrable (fun p : Vec3 × ℝ =>
        (m - (fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).re) ^ 2 *
          (bulkFeatureFn D ν g t p) ^ 2) (volume.prod volume) :=
      ((excessReFn_memLp hD hν hg φ hφ A ht).add
        ((bulkFeatureFn_memLp hD hν hg ht).const_mul m)).integrable_sq.congr
        (ae_of_all _ fun p => by dsimp [excessReFn]; ring)
    have hIntI : Integrable (fun p : Vec3 × ℝ =>
        ((fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).im) ^ 2 *
          (bulkFeatureFn D ν g t p) ^ 2) (volume.prod volume) :=
      (excessImFn_memLp hD hν hg φ hφ A ht).integrable_sq.congr
        (ae_of_all _ fun p => by dsimp [excessImFn]; ring)
    rw [integral_congr_ae hAeR, integral_congr_ae hAeI, ← integral_add hIntR hIntI]
    refine integral_congr_ae (ae_of_all _ fun p => by ring)
  rw [hRhs]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  dsimp only
  rw [← Finset.mul_sum]
  congr 1
  dsimp only [respCompFn, bulkFeatureFn]
  by_cases hk : p.1 = 0
  · simp [hk]
  · simp only [ite_eq_right hk]
    have hSq : Real.sqrt (normSq3 (transverseProj p.1 g)) * Real.sqrt (normSq3 (transverseProj p.1 g)) = normSq3 (transverseProj p.1 g) :=
      Real.mul_self_sqrt (normSq3_nonneg_vh _)
    calc ∑ α : Fin 3,
          ((2 * Real.pi) ^ (-((3 : ℝ) / 2)) * transverseProj p.1 g α *
            causalOUKernel D ν (normSq3 p.1) p.2 t) ^ 2
        = (∑ α : Fin 3, (transverseProj p.1 g α) ^ 2) *
          (((2 * Real.pi) ^ (-((3 : ℝ) / 2))) ^ 2 * (causalOUKernel D ν (normSq3 p.1) p.2 t) ^ 2) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun α _ => by ring
      _ = normSq3 (transverseProj p.1 g) * _ := by rw [normSq3_eq_sum_vh (transverseProj p.1 g)]
      _ = _ := by unfold norm3; (conv_lhs => rw [← hSq]); ring

/-- Bounds of order `√|t - s|` for the squared increments of `tempExFeature8` and of `tempExFeature8 + (∫ φ) • respFeature8`. The
constant does not depend on `A`. -/
lemma tempExFeature8_and_err_inc_bound
    {D ν : ℝ} {g : Vec3} (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0)
    (φ : Vec3 → ℝ) (hφ : Integrable φ volume) :
    ∃ C_ex : ℝ, 0 < C_ex ∧ ∀ (A t s : ℝ), 0 ≤ t → 0 ≤ s →
      (∑ r : Fin 8, ‖tempExFeature8 D ν g hD hν hg φ hφ A t r -
          tempExFeature8 D ν g hD hν hg φ hφ A s r‖ ^ 2 ≤ C_ex * Real.sqrt |t - s|) ∧
      (∑ r : Fin 8, ‖(tempExFeature8 D ν g hD hν hg φ hφ A t r +
            (∫ x : Vec3, φ x) • respFeature8 D ν g hD hν hg t r) -
          (tempExFeature8 D ν g hD hν hg φ hφ A s r +
            (∫ x : Vec3, φ x) • respFeature8 D ν g hD hν hg s r)‖ ^ 2 ≤
        4 * C_ex * Real.sqrt |t - s|) := by
  obtain ⟨C_ex, hCex, hBase⟩ := excess_and_err_inc_bound hD hν hg φ hφ
  refine ⟨C_ex, hCex, fun A t s ht hs => ?_⟩
  -- The squared increments with eight slots equal those with four slots from BulkFiniteScaleField
  have hEq1 : (∑ r : Fin 8, ‖tempExFeature8 D ν g hD hν hg φ hφ A t r -
        tempExFeature8 D ν g hD hν hg φ hφ A s r‖ ^ 2) =
      ‖excessReL2 D ν g hD hν hg φ hφ A t - excessReL2 D ν g hD hν hg φ hφ A s‖ ^ 2 +
      ‖excessImL2 D ν g hD hν hg φ hφ A t - excessImL2 D ν g hD hν hg φ hφ A s‖ ^ 2 := by
    have hL : (∑ r : Fin 8, ‖tempExFeature8 D ν g hD hν hg φ hφ A t r -
          tempExFeature8 D ν g hD hν hg φ hφ A s r‖ ^ 2) =
        (∑ r : Fin 8, inner ℝ (tempExFeature8 D ν g hD hν hg φ hφ A t r) (tempExFeature8 D ν g hD hν hg φ hφ A t r)) +
        (∑ r : Fin 8, inner ℝ (tempExFeature8 D ν g hD hν hg φ hφ A s r) (tempExFeature8 D ν g hD hν hg φ hφ A s r)) -
        2 * (∑ r : Fin 8, inner ℝ (tempExFeature8 D ν g hD hν hg φ hφ A t r) (tempExFeature8 D ν g hD hν hg φ hφ A s r)) := by
      have hpt : ∀ r : Fin 8, ‖tempExFeature8 D ν g hD hν hg φ hφ A t r -
            tempExFeature8 D ν g hD hν hg φ hφ A s r‖ ^ 2 =
          inner ℝ (tempExFeature8 D ν g hD hν hg φ hφ A t r) (tempExFeature8 D ν g hD hν hg φ hφ A t r) +
          inner ℝ (tempExFeature8 D ν g hD hν hg φ hφ A s r) (tempExFeature8 D ν g hD hν hg φ hφ A s r) -
          2 * inner ℝ (tempExFeature8 D ν g hD hν hg φ hφ A t r) (tempExFeature8 D ν g hD hν hg φ hφ A s r) := fun r => by
        rw [norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]; ring
      simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    -- The inner products of the eight-slot features equal those of the four-slot features
    have hDirect : ∀ (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v),
        (∑ r : Fin 8, inner ℝ (tempExFeature8 D ν g hD hν hg φ hφ A u r) (tempExFeature8 D ν g hD hν hg φ hφ A v r)) =
        inner ℝ (excessReL2 D ν g hD hν hg φ hφ A u) (excessReL2 D ν g hD hν hg φ hφ A v) +
        inner ℝ (excessImL2 D ν g hD hν hg φ hφ A u) (excessImL2 D ν g hD hν hg φ hφ A v) := by
      intro u v hu hv
      rw [fin8_sum_vel_eq]
      have h6 : tempExFeature8 D ν g hD hν hg φ hφ A u 6 = 0 := by simp [tempExFeature8, hu]
      have h7 : tempExFeature8 D ν g hD hν hg φ hφ A u 7 = 0 := by simp [tempExFeature8, hu]
      rw [h6, h7, inner_zero_left, inner_zero_left, add_zero, add_zero]
      have hC : ∀ α : Fin 3,
          inner ℝ (tempExFeature8 D ν g hD hν hg φ hφ A u ⟨α.1, by omega⟩)
            (tempExFeature8 D ν g hD hν hg φ hφ A v ⟨α.1, by omega⟩) +
          inner ℝ (tempExFeature8 D ν g hD hν hg φ hφ A u ⟨3 + α.1, by omega⟩)
            (tempExFeature8 D ν g hD hν hg φ hφ A v ⟨3 + α.1, by omega⟩) =
          ∫ p : Vec3 × ℝ, (tempExReFn D ν g φ A u α p * tempExReFn D ν g φ A v α p +
            tempExImFn D ν g φ A u α p * tempExImFn D ν g φ A v α p) ∂(volume.prod volume) := by
        intro α
        have hR1 : tempExFeature8 D ν g hD hν hg φ hφ A u ⟨α.1, by omega⟩ =
            (tempExReFn_memLp hD hν hg φ hφ A hu α).toLp _ := by fin_cases α <;> simp [tempExFeature8, hu]
        have hR2 : tempExFeature8 D ν g hD hν hg φ hφ A v ⟨α.1, by omega⟩ =
            (tempExReFn_memLp hD hν hg φ hφ A hv α).toLp _ := by fin_cases α <;> simp [tempExFeature8, hv]
        have hI1 : tempExFeature8 D ν g hD hν hg φ hφ A u ⟨3 + α.1, by omega⟩ =
            (tempExImFn_memLp hD hν hg φ hφ A hu α).toLp _ := by fin_cases α <;> simp [tempExFeature8, hu]
        have hI2 : tempExFeature8 D ν g hD hν hg φ hφ A v ⟨3 + α.1, by omega⟩ =
            (tempExImFn_memLp hD hν hg φ hφ A hv α).toLp _ := by fin_cases α <;> simp [tempExFeature8, hv]
        rw [hR1, hR2, hI1, hI2, L2.inner_def, L2.inner_def]
        have hAeR : (fun p : Vec3 × ℝ =>
            inner ℝ ((tempExReFn_memLp hD hν hg φ hφ A hu α).toLp _ p)
              ((tempExReFn_memLp hD hν hg φ hφ A hv α).toLp _ p)) =ᵐ[volume.prod volume]
            fun p => tempExReFn D ν g φ A u α p * tempExReFn D ν g φ A v α p := by
          filter_upwards [(tempExReFn_memLp hD hν hg φ hφ A hu α).coeFn_toLp,
            (tempExReFn_memLp hD hν hg φ hφ A hv α).coeFn_toLp] with p h1 h2
          rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
        have hAeI : (fun p : Vec3 × ℝ =>
            inner ℝ ((tempExImFn_memLp hD hν hg φ hφ A hu α).toLp _ p)
              ((tempExImFn_memLp hD hν hg φ hφ A hv α).toLp _ p)) =ᵐ[volume.prod volume]
            fun p => tempExImFn D ν g φ A u α p * tempExImFn D ν g φ A v α p := by
          filter_upwards [(tempExImFn_memLp hD hν hg φ hφ A hu α).coeFn_toLp,
            (tempExImFn_memLp hD hν hg φ hφ A hv α).coeFn_toLp] with p h1 h2
          rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
        rw [integral_congr_ae hAeR, integral_congr_ae hAeI,
          ← integral_add (memLp_integrable_mul_fun (tempExReFn_memLp hD hν hg φ hφ A hu α) (tempExReFn_memLp hD hν hg φ hφ A hv α))
            (memLp_integrable_mul_fun (tempExImFn_memLp hD hν hg φ hφ A hu α) (tempExImFn_memLp hD hν hg φ hφ A hv α))]
      simp_rw [hC]
      rw [← integral_finsetSum Finset.univ (fun α _ =>
        integrable_add_fun
          (memLp_integrable_mul_fun (tempExReFn_memLp hD hν hg φ hφ A hu α) (tempExReFn_memLp hD hν hg φ hφ A hv α))
          (memLp_integrable_mul_fun (tempExImFn_memLp hD hν hg φ hφ A hu α) (tempExImFn_memLp hD hν hg φ hφ A hv α)))]
      unfold excessReL2 excessImL2
      simp only [dite_eq_left hu, dite_eq_left hv, L2.inner_def]
      have hAeR : (fun p : Vec3 × ℝ =>
          inner ℝ ((excessReFn_memLp hD hν hg φ hφ A hu).toLp _ p)
            ((excessReFn_memLp hD hν hg φ hφ A hv).toLp _ p)) =ᵐ[volume.prod volume]
          fun p => excessReFn D ν g φ A u p * excessReFn D ν g φ A v p := by
        filter_upwards [(excessReFn_memLp hD hν hg φ hφ A hu).coeFn_toLp,
          (excessReFn_memLp hD hν hg φ hφ A hv).coeFn_toLp] with p h1 h2
        rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
      have hAeI : (fun p : Vec3 × ℝ =>
          inner ℝ ((excessImFn_memLp hD hν hg φ hφ A hu).toLp _ p)
            ((excessImFn_memLp hD hν hg φ hφ A hv).toLp _ p)) =ᵐ[volume.prod volume]
          fun p => excessImFn D ν g φ A u p * excessImFn D ν g φ A v p := by
        filter_upwards [(excessImFn_memLp hD hν hg φ hφ A hu).coeFn_toLp,
          (excessImFn_memLp hD hν hg φ hφ A hv).coeFn_toLp] with p h1 h2
        rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
      rw [integral_congr_ae hAeR, integral_congr_ae hAeI,
        ← integral_add (memLp_integrable_mul_fun (excessReFn_memLp hD hν hg φ hφ A hu) (excessReFn_memLp hD hν hg φ hφ A hv))
          (memLp_integrable_mul_fun (excessImFn_memLp hD hν hg φ hφ A hu) (excessImFn_memLp hD hν hg φ hφ A hv))]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      dsimp only [tempExReFn, tempExImFn, respCompFn, excessReFn, excessImFn, bulkFeatureFn]
      by_cases hk : p.1 = 0
      · simp [hk]
      · simp only [ite_eq_right hk]
        have hSq : Real.sqrt (normSq3 (transverseProj p.1 g)) * Real.sqrt (normSq3 (transverseProj p.1 g)) = normSq3 (transverseProj p.1 g) :=
          Real.mul_self_sqrt (normSq3_nonneg_vh _)
        calc ∑ α : Fin 3,
              (-((fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).re) *
                ((2 * Real.pi) ^ (-((3 : ℝ) / 2)) * transverseProj p.1 g α *
                  causalOUKernel D ν (normSq3 p.1) p.2 u) *
               (-((fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).re) *
                ((2 * Real.pi) ^ (-((3 : ℝ) / 2)) * transverseProj p.1 g α *
                  causalOUKernel D ν (normSq3 p.1) p.2 v)) +
               -((fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).im) *
                ((2 * Real.pi) ^ (-((3 : ℝ) / 2)) * transverseProj p.1 g α *
                  causalOUKernel D ν (normSq3 p.1) p.2 u) *
               (-((fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).im) *
                ((2 * Real.pi) ^ (-((3 : ℝ) / 2)) * transverseProj p.1 g α *
                  causalOUKernel D ν (normSq3 p.1) p.2 v)))
            = (∑ α : Fin 3, (transverseProj p.1 g α) ^ 2) *
              (((((fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).re) ^ 2 +
                 ((fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).im) ^ 2) *
                ((2 * Real.pi) ^ (-((3 : ℝ) / 2))) ^ 2 *
                causalOUKernel D ν (normSq3 p.1) p.2 u * causalOUKernel D ν (normSq3 p.1) p.2 v)) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun α _ => by ring
          _ = normSq3 (transverseProj p.1 g) * _ := by rw [normSq3_eq_sum_vh (transverseProj p.1 g)]
          _ = _ := by unfold norm3; (conv_lhs => rw [← hSq]); ring
    rw [hL, hDirect t t ht ht, hDirect s s hs hs, hDirect t s ht hs,
      norm_sub_sq_real, norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  have hEq2 : (∑ r : Fin 8, ‖(tempExFeature8 D ν g hD hν hg φ hφ A t r +
          (∫ x : Vec3, φ x) • respFeature8 D ν g hD hν hg t r) -
        (tempExFeature8 D ν g hD hν hg φ hφ A s r +
          (∫ x : Vec3, φ x) • respFeature8 D ν g hD hν hg s r)‖ ^ 2) =
      ‖(excessReL2 D ν g hD hν hg φ hφ A t + (∫ x : Vec3, φ x) • bulkFeatureL2 D ν g hD hν hg t) -
       (excessReL2 D ν g hD hν hg φ hφ A s + (∫ x : Vec3, φ x) • bulkFeatureL2 D ν g hD hν hg s)‖ ^ 2 +
      ‖excessImL2 D ν g hD hν hg φ hφ A t - excessImL2 D ν g hD hν hg φ hφ A s‖ ^ 2 := by
    set m : ℝ := ∫ x : Vec3, φ x
    have hCross : ∀ (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v),
        (∑ r : Fin 8, inner ℝ (tempExFeature8 D ν g hD hν hg φ hφ A u r + m • respFeature8 D ν g hD hν hg u r)
          (tempExFeature8 D ν g hD hν hg φ hφ A v r + m • respFeature8 D ν g hD hν hg v r)) =
        inner ℝ (excessReL2 D ν g hD hν hg φ hφ A u + m • bulkFeatureL2 D ν g hD hν hg u)
          (excessReL2 D ν g hD hν hg φ hφ A v + m • bulkFeatureL2 D ν g hD hν hg v) +
        inner ℝ (excessImL2 D ν g hD hν hg φ hφ A u) (excessImL2 D ν g hD hν hg φ hφ A v) := by
      intro u v hu hv
      rw [fin8_sum_vel_eq]
      have h6 : tempExFeature8 D ν g hD hν hg φ hφ A u 6 + m • respFeature8 D ν g hD hν hg u 6 = 0 := by
        simp [tempExFeature8, respFeature8, hu]
      have h7 : tempExFeature8 D ν g hD hν hg φ hφ A u 7 + m • respFeature8 D ν g hD hν hg u 7 = 0 := by
        simp [tempExFeature8, respFeature8, hu]
      rw [h6, h7, inner_zero_left, inner_zero_left, add_zero, add_zero]
      have hC : ∀ α : Fin 3,
          inner ℝ (tempExFeature8 D ν g hD hν hg φ hφ A u ⟨α.1, by omega⟩ +
              m • respFeature8 D ν g hD hν hg u ⟨α.1, by omega⟩)
            (tempExFeature8 D ν g hD hν hg φ hφ A v ⟨α.1, by omega⟩ +
              m • respFeature8 D ν g hD hν hg v ⟨α.1, by omega⟩) +
          inner ℝ (tempExFeature8 D ν g hD hν hg φ hφ A u ⟨3 + α.1, by omega⟩ +
              m • respFeature8 D ν g hD hν hg u ⟨3 + α.1, by omega⟩)
            (tempExFeature8 D ν g hD hν hg φ hφ A v ⟨3 + α.1, by omega⟩ +
              m • respFeature8 D ν g hD hν hg v ⟨3 + α.1, by omega⟩) =
          ∫ p : Vec3 × ℝ,
            ((m - (fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).re) ^ 2 +
             ((fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).im) ^ 2) *
            (respCompFn D ν g u α p * respCompFn D ν g v α p) ∂(volume.prod volume) := by
        intro α
        have hR1 : tempExFeature8 D ν g hD hν hg φ hφ A u ⟨α.1, by omega⟩ =
            (tempExReFn_memLp hD hν hg φ hφ A hu α).toLp _ := by fin_cases α <;> simp [tempExFeature8, hu]
        have hR2 : tempExFeature8 D ν g hD hν hg φ hφ A v ⟨α.1, by omega⟩ =
            (tempExReFn_memLp hD hν hg φ hφ A hv α).toLp _ := by fin_cases α <;> simp [tempExFeature8, hv]
        have hF1 : respFeature8 D ν g hD hν hg u ⟨α.1, by omega⟩ =
            (respCompFn_memLp hD hν hg hu α).toLp _ := by fin_cases α <;> simp [respFeature8, hu]
        have hF2 : respFeature8 D ν g hD hν hg v ⟨α.1, by omega⟩ =
            (respCompFn_memLp hD hν hg hv α).toLp _ := by fin_cases α <;> simp [respFeature8, hv]
        have hI1 : tempExFeature8 D ν g hD hν hg φ hφ A u ⟨3 + α.1, by omega⟩ =
            (tempExImFn_memLp hD hν hg φ hφ A hu α).toLp _ := by fin_cases α <;> simp [tempExFeature8, hu]
        have hI2 : tempExFeature8 D ν g hD hν hg φ hφ A v ⟨3 + α.1, by omega⟩ =
            (tempExImFn_memLp hD hν hg φ hφ A hv α).toLp _ := by fin_cases α <;> simp [tempExFeature8, hv]
        have hF01 : respFeature8 D ν g hD hν hg u ⟨3 + α.1, by omega⟩ = 0 := by
          fin_cases α <;> simp [respFeature8, hu]
        have hF02 : respFeature8 D ν g hD hν hg v ⟨3 + α.1, by omega⟩ = 0 := by
          fin_cases α <;> simp [respFeature8, hv]
        rw [hR1, hR2, hF1, hF2, hI1, hI2, hF01, hF02]
        simp only [smul_zero, add_zero]
        rw [L2.inner_def, L2.inner_def]
        have hAeR : (fun p : Vec3 × ℝ =>
            inner ℝ (((tempExReFn_memLp hD hν hg φ hφ A hu α).toLp _ +
                m • (respCompFn_memLp hD hν hg hu α).toLp _ : BulkL2) p)
              (((tempExReFn_memLp hD hν hg φ hφ A hv α).toLp _ +
                m • (respCompFn_memLp hD hν hg hv α).toLp _ : BulkL2) p)) =ᵐ[volume.prod volume]
            fun p => (m - (fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).re) ^ 2 *
              (respCompFn D ν g u α p * respCompFn D ν g v α p) := by
          filter_upwards [Lp.coeFn_add ((tempExReFn_memLp hD hν hg φ hφ A hu α).toLp _)
              (m • (respCompFn_memLp hD hν hg hu α).toLp _),
            Lp.coeFn_add ((tempExReFn_memLp hD hν hg φ hφ A hv α).toLp _)
              (m • (respCompFn_memLp hD hν hg hv α).toLp _),
            Lp.coeFn_smul m ((respCompFn_memLp hD hν hg hu α).toLp _),
            Lp.coeFn_smul m ((respCompFn_memLp hD hν hg hv α).toLp _),
            (tempExReFn_memLp hD hν hg φ hφ A hu α).coeFn_toLp,
            (tempExReFn_memLp hD hν hg φ hφ A hv α).coeFn_toLp,
            (respCompFn_memLp hD hν hg hu α).coeFn_toLp,
            (respCompFn_memLp hD hν hg hv α).coeFn_toLp] with p h1 h2 h3 h4 h5 h6 h7 h8
          rw [h1, h2, Pi.add_apply, Pi.add_apply, h3, h4, Pi.smul_apply, Pi.smul_apply,
            smul_eq_mul, smul_eq_mul, h5, h6, h7, h8, RCLike.inner_apply, conj_trivial]
          dsimp [tempExReFn]; ring
        have hAeI : (fun p : Vec3 × ℝ =>
            inner ℝ (((tempExImFn_memLp hD hν hg φ hφ A hu α).toLp _ : BulkL2) p)
              (((tempExImFn_memLp hD hν hg φ hφ A hv α).toLp _ : BulkL2) p)) =ᵐ[volume.prod volume]
            fun p => ((fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).im) ^ 2 *
              (respCompFn D ν g u α p * respCompFn D ν g v α p) := by
          filter_upwards [(tempExImFn_memLp hD hν hg φ hφ A hu α).coeFn_toLp,
            (tempExImFn_memLp hD hν hg φ hφ A hv α).coeFn_toLp] with p h1 h2
          rw [h1, h2, RCLike.inner_apply, conj_trivial]; dsimp [tempExImFn]; ring
        have hIntR : Integrable (fun p : Vec3 × ℝ =>
            (m - (fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).re) ^ 2 *
              (respCompFn D ν g u α p * respCompFn D ν g v α p)) (volume.prod volume) :=
          (memLp_integrable_mul_fun
            ((tempExReFn_memLp hD hν hg φ hφ A hu α).add ((respCompFn_memLp hD hν hg hu α).const_mul m))
            ((tempExReFn_memLp hD hν hg φ hφ A hv α).add ((respCompFn_memLp hD hν hg hv α).const_mul m))).congr
            (ae_of_all _ fun p => by dsimp [tempExReFn]; ring)
        have hIntI : Integrable (fun p : Vec3 × ℝ =>
            ((fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).im) ^ 2 *
              (respCompFn D ν g u α p * respCompFn D ν g v α p)) (volume.prod volume) :=
          (memLp_integrable_mul_fun (tempExImFn_memLp hD hν hg φ hφ A hu α)
            (tempExImFn_memLp hD hν hg φ hφ A hv α)).congr
            (ae_of_all _ fun p => by dsimp [tempExImFn]; ring)
        rw [integral_congr_ae hAeR, integral_congr_ae hAeI, ← integral_add hIntR hIntI]
        refine integral_congr_ae (ae_of_all _ fun p => by ring)
      simp_rw [hC]
      have hIntA : ∀ α : Fin 3, Integrable (fun p : Vec3 × ℝ =>
          ((m - (fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).re) ^ 2 +
           ((fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).im) ^ 2) *
          (respCompFn D ν g u α p * respCompFn D ν g v α p)) (volume.prod volume) := fun α => by
        have h1 := ((tempExReFn_memLp hD hν hg φ hφ A hu α).add
          ((respCompFn_memLp hD hν hg hu α).const_mul m)).integrable_mul
          ((tempExReFn_memLp hD hν hg φ hφ A hv α).add
            ((respCompFn_memLp hD hν hg hv α).const_mul m))
        have h2 := (tempExImFn_memLp hD hν hg φ hφ A hu α).integrable_mul
          (tempExImFn_memLp hD hν hg φ hφ A hv α)
        exact (h1.add h2).congr (ae_of_all _ fun p => by dsimp [tempExReFn, tempExImFn]; ring)
      rw [← integral_finsetSum Finset.univ (fun α _ => hIntA α)]
      unfold excessReL2 excessImL2 bulkFeatureL2
      simp only [dite_eq_left hu, dite_eq_left hv, L2.inner_def]
      have hAeR : (fun p : Vec3 × ℝ =>
          inner ℝ (((excessReFn_memLp hD hν hg φ hφ A hu).toLp _ +
              m • (bulkFeatureFn_memLp hD hν hg hu).toLp _ : BulkL2) p)
            (((excessReFn_memLp hD hν hg φ hφ A hv).toLp _ +
              m • (bulkFeatureFn_memLp hD hν hg hv).toLp _ : BulkL2) p)) =ᵐ[volume.prod volume]
          fun p => (m - (fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).re) ^ 2 *
            (bulkFeatureFn D ν g u p * bulkFeatureFn D ν g v p) := by
        filter_upwards [Lp.coeFn_add ((excessReFn_memLp hD hν hg φ hφ A hu).toLp _)
            (m • (bulkFeatureFn_memLp hD hν hg hu).toLp _),
          Lp.coeFn_add ((excessReFn_memLp hD hν hg φ hφ A hv).toLp _)
            (m • (bulkFeatureFn_memLp hD hν hg hv).toLp _),
          Lp.coeFn_smul m ((bulkFeatureFn_memLp hD hν hg hu).toLp _),
          Lp.coeFn_smul m ((bulkFeatureFn_memLp hD hν hg hv).toLp _),
          (excessReFn_memLp hD hν hg φ hφ A hu).coeFn_toLp,
          (excessReFn_memLp hD hν hg φ hφ A hv).coeFn_toLp,
          (bulkFeatureFn_memLp hD hν hg hu).coeFn_toLp,
          (bulkFeatureFn_memLp hD hν hg hv).coeFn_toLp] with p h1 h2 h3 h4 h5 h6 h7 h8
        rw [h1, h2, Pi.add_apply, Pi.add_apply, h3, h4, Pi.smul_apply, Pi.smul_apply,
          smul_eq_mul, smul_eq_mul, h5, h6, h7, h8, RCLike.inner_apply, conj_trivial]
        dsimp [excessReFn]; ring
      have hAeI : (fun p : Vec3 × ℝ =>
          inner ℝ (((excessImFn_memLp hD hν hg φ hφ A hu).toLp _ : BulkL2) p)
            (((excessImFn_memLp hD hν hg φ hφ A hv).toLp _ : BulkL2) p)) =ᵐ[volume.prod volume]
          fun p => ((fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).im) ^ 2 *
            (bulkFeatureFn D ν g u p * bulkFeatureFn D ν g v p) := by
        filter_upwards [(excessImFn_memLp hD hν hg φ hφ A hu).coeFn_toLp,
          (excessImFn_memLp hD hν hg φ hφ A hv).coeFn_toLp] with p h1 h2
        rw [h1, h2, RCLike.inner_apply, conj_trivial]; dsimp [excessImFn]; ring
      have hIntR : Integrable (fun p : Vec3 × ℝ =>
          (m - (fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).re) ^ 2 *
            (bulkFeatureFn D ν g u p * bulkFeatureFn D ν g v p)) (volume.prod volume) :=
        (memLp_integrable_mul_fun
          ((excessReFn_memLp hD hν hg φ hφ A hu).add ((bulkFeatureFn_memLp hD hν hg hu).const_mul m))
          ((excessReFn_memLp hD hν hg φ hφ A hv).add ((bulkFeatureFn_memLp hD hν hg hv).const_mul m))).congr
          (ae_of_all _ fun p => by dsimp [excessReFn]; ring)
      have hIntI : Integrable (fun p : Vec3 × ℝ =>
          ((fourierTransform3D φ (A ^ (-((1 : ℝ) / 2)) • p.1)).im) ^ 2 *
            (bulkFeatureFn D ν g u p * bulkFeatureFn D ν g v p)) (volume.prod volume) :=
        (memLp_integrable_mul_fun (excessImFn_memLp hD hν hg φ hφ A hu)
          (excessImFn_memLp hD hν hg φ hφ A hv)).congr
          (ae_of_all _ fun p => by dsimp [excessImFn]; ring)
      rw [integral_congr_ae hAeR, integral_congr_ae hAeI, ← integral_add hIntR hIntI]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      dsimp only
      rw [← Finset.mul_sum]
      have hSumP : (∑ α : Fin 3, respCompFn D ν g u α p * respCompFn D ν g v α p) =
          bulkFeatureFn D ν g u p * bulkFeatureFn D ν g v p := by
        dsimp only [respCompFn, bulkFeatureFn]
        by_cases hk : p.1 = 0
        · simp [hk]
        · simp only [ite_eq_right hk]
          have hSq : Real.sqrt (normSq3 (transverseProj p.1 g)) * Real.sqrt (normSq3 (transverseProj p.1 g)) = normSq3 (transverseProj p.1 g) :=
            Real.mul_self_sqrt (normSq3_nonneg_vh _)
          calc ∑ α : Fin 3,
                ((2 * Real.pi) ^ (-((3 : ℝ) / 2)) * transverseProj p.1 g α *
                  causalOUKernel D ν (normSq3 p.1) p.2 u) *
                ((2 * Real.pi) ^ (-((3 : ℝ) / 2)) * transverseProj p.1 g α *
                  causalOUKernel D ν (normSq3 p.1) p.2 v)
              = (∑ α : Fin 3, (transverseProj p.1 g α) ^ 2) *
                (((2 * Real.pi) ^ (-((3 : ℝ) / 2))) ^ 2 *
                  causalOUKernel D ν (normSq3 p.1) p.2 u * causalOUKernel D ν (normSq3 p.1) p.2 v) := by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun α _ => by ring
            _ = normSq3 (transverseProj p.1 g) * _ := by rw [normSq3_eq_sum_vh (transverseProj p.1 g)]
            _ = _ := by unfold norm3; (conv_lhs => rw [← hSq]); ring
      rw [hSumP]; ring
    have hL : (∑ r : Fin 8, ‖(tempExFeature8 D ν g hD hν hg φ hφ A t r + m • respFeature8 D ν g hD hν hg t r) -
          (tempExFeature8 D ν g hD hν hg φ hφ A s r + m • respFeature8 D ν g hD hν hg s r)‖ ^ 2) =
        (∑ r : Fin 8, inner ℝ (tempExFeature8 D ν g hD hν hg φ hφ A t r + m • respFeature8 D ν g hD hν hg t r)
          (tempExFeature8 D ν g hD hν hg φ hφ A t r + m • respFeature8 D ν g hD hν hg t r)) +
        (∑ r : Fin 8, inner ℝ (tempExFeature8 D ν g hD hν hg φ hφ A s r + m • respFeature8 D ν g hD hν hg s r)
          (tempExFeature8 D ν g hD hν hg φ hφ A s r + m • respFeature8 D ν g hD hν hg s r)) -
        2 * (∑ r : Fin 8, inner ℝ (tempExFeature8 D ν g hD hν hg φ hφ A t r + m • respFeature8 D ν g hD hν hg t r)
          (tempExFeature8 D ν g hD hν hg φ hφ A s r + m • respFeature8 D ν g hD hν hg s r)) := by
      have hpt : ∀ r : Fin 8, ‖(tempExFeature8 D ν g hD hν hg φ hφ A t r + m • respFeature8 D ν g hD hν hg t r) -
            (tempExFeature8 D ν g hD hν hg φ hφ A s r + m • respFeature8 D ν g hD hν hg s r)‖ ^ 2 =
          inner ℝ (tempExFeature8 D ν g hD hν hg φ hφ A t r + m • respFeature8 D ν g hD hν hg t r)
            (tempExFeature8 D ν g hD hν hg φ hφ A t r + m • respFeature8 D ν g hD hν hg t r) +
          inner ℝ (tempExFeature8 D ν g hD hν hg φ hφ A s r + m • respFeature8 D ν g hD hν hg s r)
            (tempExFeature8 D ν g hD hν hg φ hφ A s r + m • respFeature8 D ν g hD hν hg s r) -
          2 * inner ℝ (tempExFeature8 D ν g hD hν hg φ hφ A t r + m • respFeature8 D ν g hD hν hg t r)
            (tempExFeature8 D ν g hD hν hg φ hφ A s r + m • respFeature8 D ν g hD hν hg s r) := fun r => by
        rw [norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]; ring
      simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hL, hCross t t ht ht, hCross s s hs hs, hCross t s ht hs,
      norm_sub_sq_real, norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  rw [hEq1, hEq2]
  exact hBase A t s ht hs

/-- There is a version of `Θ_A(φ, ·)` with continuous paths on `[0, T₀]`, for one test function `φ` and `A > 0`. -/
lemma exists_velHeatCoord_core
    {D ν : ℝ} {g : Vec3} (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0)
    (φ : Vec3 → ℝ) (hφ : AdmissibleScalarProbe φ)
    {T₀ A : ℝ} (hT₀ : 0 < T₀) (hA : 0 < A) :
    ∃ Y : (ℕ → ℝ) → C(Set.Icc (0 : ℝ) T₀, ℝ),
      (∀ [MeasurableSpace (C(Set.Icc (0 : ℝ) T₀, ℝ))]
         [BorelSpace (C(Set.Icc (0 : ℝ) T₀, ℝ))],
        AEMeasurable Y gaussSeqLaw) ∧
      (∀ t : Set.Icc (0 : ℝ) T₀,
        (fun ω => Y ω t) =ᵐ[gaussSeqLaw]
          ((iso8 (tempEqFeature8 D hD φ hφ.1 hφ.2.1 A hA (t : ℝ) +
            tempExFeature8 D ν g hD hν hg φ hφ.1 A (t : ℝ)) : Lp ℝ 2 gaussSeqLaw) : (ℕ → ℝ) → ℝ)) := by
  obtain ⟨C_ex, hCex, hExInc⟩ := tempExFeature8_and_err_inc_bound hD hν hg φ hφ.1
  set C_eq : ℝ := 2 * (1 / thermalHeatCapacity) * (2 * Real.pi) ^ (-(3 : ℝ)) * Real.sqrt D *
    ∫ k : Vec3, Real.sqrt (normSq3 k) * ‖fourierTransform3D φ k‖ ^ 2
  have hCeq_nn : 0 ≤ C_eq := by
    dsimp [C_eq]
    have hc : 0 < thermalHeatCapacity := by unfold thermalHeatCapacity; norm_num
    exact mul_nonneg (by positivity)
      (integral_nonneg fun k => mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))
  let F : Set.Icc (0 : ℝ) T₀ → BulkVelL2 := fun t =>
    tempEqFeature8 D hD φ hφ.1 hφ.2.1 A hA (t : ℝ) +
    tempExFeature8 D ν g hD hν hg φ hφ.1 A (t : ℝ)
  let u : Set.Icc (0 : ℝ) T₀ → ℕ → ℝ := fun t => interleave8 (F t)
  have hu : ∀ t : Set.Icc (0 : ℝ) T₀, Summable (fun n => (u t n) ^ 2) := fun t =>
    interleave8_summable_sq _
  have hInc : ∀ t s : Set.Icc (0 : ℝ) T₀,
      Summable (fun n => (u t n - u s n) ^ 2) ∧
      (∑' n, (u t n - u s n) ^ 2) ≤ (C_ex + C_eq) * Real.sqrt |(t : ℝ) - (s : ℝ)| := by
    intro t s
    have hEq : (fun n : ℕ => (u t n - u s n) ^ 2) = fun n => (interleave8 (F t - F s) n) ^ 2 := by
      funext n; dsimp [u]; rw [interleave8_sub]
    rw [hEq]
    refine ⟨interleave8_summable_sq _, ?_⟩
    rw [interleave8_tsum_sq]
    have hSplit : (∑ r : Fin 8, ‖(F t - F s) r‖ ^ 2) =
        (∑ r : Fin 8, ‖tempExFeature8 D ν g hD hν hg φ hφ.1 A (t : ℝ) r -
            tempExFeature8 D ν g hD hν hg φ hφ.1 A (s : ℝ) r‖ ^ 2) +
        (‖eqReL2 D hD φ hφ.1 hφ.2.1 A hA (t : ℝ) - eqReL2 D hD φ hφ.1 hφ.2.1 A hA (s : ℝ)‖ ^ 2 +
         ‖eqImL2 D hD φ hφ.1 hφ.2.1 A hA (t : ℝ) - eqImL2 D hD φ hφ.1 hφ.2.1 A hA (s : ℝ)‖ ^ 2) := by
      let eD : BulkVelL2 := tempEqFeature8 D hD φ hφ.1 hφ.2.1 A hA (t : ℝ) -
        tempEqFeature8 D hD φ hφ.1 hφ.2.1 A hA (s : ℝ)
      let xD : BulkVelL2 := tempExFeature8 D ν g hD hν hg φ hφ.1 A (t : ℝ) -
        tempExFeature8 D ν g hD hν hg φ hφ.1 A (s : ℝ)
      have hFD : F t - F s = eD + xD := by dsimp [F, eD, xD]; abel
      rw [hFD, fin8_norm_sq_split_eq_ex eD xD
        (fun r hr => by fin_cases r <;> simp at hr <;> simp [eD, tempEqFeature8])
        (fun r hr => by fin_cases r <;> simp at hr <;> simp [xD, tempExFeature8, t.2.1, s.2.1])]
      rfl
    rw [hSplit]
    have h1 := (hExInc A (t : ℝ) (s : ℝ) t.2.1 s.2.1).1
    have h2 := eq_inc_bound hD φ hφ.1 hφ.2.1 hφ.2.2 hA (t : ℝ) (s : ℝ)
    linarith
  obtain ⟨Y, hAEM, hMod⟩ := exists_continuous_gaussian_of_seq_family hT₀ u hu (C_ex + C_eq) (by linarith) hInc
  exact ⟨Y, hAEM, fun t => (hMod t).trans (iso8_coeFn _).symm⟩

/-- The scaled temperature `Θ_A = Θ_eq + Θ_ex` with continuous paths, for a finite list `L` of admissible tests, on the same space
`(ℕ → ℝ, gaussSeqLaw)`. It is used for `T₀ > 0` and `A > 0`, and is zero otherwise. -/
noncomputable def velHeatParabolicField
    (D ν : ℝ) (g : Vec3) (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0)
    (T₀ : ℝ) (L : List (Vec3 → ℝ)) (hL : ∀ φ ∈ L, AdmissibleScalarProbe φ) (A : ℝ) :
    (ℕ → ℝ) → C(Set.Icc (0 : ℝ) T₀, Fin L.length → ℝ) :=
  fun ω =>
    if h : 0 < T₀ ∧ 0 < A then
      ⟨fun t j =>
        Classical.choose (exists_velHeatCoord_core hD hν hg (L.get j)
          (hL _ (List.get_mem L j)) h.1 h.2) ω t,
       continuous_pi fun j =>
        (Classical.choose (exists_velHeatCoord_core hD hν hg (L.get j)
          (hL _ (List.get_mem L j)) h.1 h.2) ω).continuous⟩
    else 0

lemma velHeatParabolicField_ae_eq_iso8
    {D ν : ℝ} {g : Vec3} (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0)
    {T₀ : ℝ} (hT₀ : 0 < T₀) (L : List (Vec3 → ℝ)) (hL : ∀ φ ∈ L, AdmissibleScalarProbe φ)
    {A : ℝ} (hA : 0 < A) (j : Fin L.length) (t : Set.Icc (0 : ℝ) T₀) :
    (fun ω => velHeatParabolicField D ν g hD hν hg T₀ L hL A ω t j) =ᵐ[gaussSeqLaw]
      ((iso8 (tempEqFeature8 D hD (L.get j) (hL _ (List.get_mem L j)).1 (hL _ (List.get_mem L j)).2.1 A hA (t : ℝ)) +
        iso8 (tempExFeature8 D ν g hD hν hg (L.get j) (hL _ (List.get_mem L j)).1 A (t : ℝ)) :
          Lp ℝ 2 gaussSeqLaw) : (ℕ → ℝ) → ℝ) := by
  have h1 := (Classical.choose_spec (exists_velHeatCoord_core hD hν hg (L.get j)
    (hL _ (List.get_mem L j)) hT₀ hA)).2 t
  rw [map_add] at h1
  refine Filter.EventuallyEq.trans ?_ h1
  exact Filter.EventuallyEq.of_eq (funext fun ω => by
    unfold velHeatParabolicField; rw [dite_eq_left ⟨hT₀, hA⟩]; rfl)

lemma velHeatParabolicField_aemeasurable
    {D ν : ℝ} {g : Vec3} (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0)
    {T₀ : ℝ} (hT₀ : 0 < T₀) (L : List (Vec3 → ℝ)) (hL : ∀ φ ∈ L, AdmissibleScalarProbe φ)
    (A : ℝ)
    [MeasurableSpace (C(Set.Icc (0 : ℝ) T₀, Fin L.length → ℝ))]
    [BorelSpace (C(Set.Icc (0 : ℝ) T₀, Fin L.length → ℝ))] :
    AEMeasurable (velHeatParabolicField D ν g hD hν hg T₀ L hL A) gaussSeqLaw := by
  by_cases hA : 0 < A
  · let _ : MeasurableSpace (C(Set.Icc (0 : ℝ) T₀, ℝ)) := borel _
    have _ : BorelSpace (C(Set.Icc (0 : ℝ) T₀, ℝ)) := ⟨rfl⟩
    let pack : (Fin L.length → C(Set.Icc (0 : ℝ) T₀, ℝ)) → C(Set.Icc (0 : ℝ) T₀, Fin L.length → ℝ) :=
      fun fs => ⟨fun t j => fs j t, continuous_pi fun j => (fs j).continuous⟩
    have hPackCont : Continuous pack := by
      refine (LipschitzWith.of_dist_le_mul (K := 1) fun f g => ?_).continuous
      simp only [NNReal.coe_one, one_mul, dist_eq_norm]
      rw [ContinuousMap.norm_le _ (norm_nonneg _)]
      intro t
      rw [ContinuousMap.coe_sub, Pi.sub_apply, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro j
      calc ‖f j t - g j t‖
          = ‖(f j - g j) t‖ := rfl
        _ ≤ ‖f j - g j‖ := ContinuousMap.norm_coe_le_norm (f j - g j) t
        _ ≤ ‖f - g‖ := norm_le_pi_norm (f - g) j
    have hEach : ∀ j : Fin L.length,
        AEMeasurable (Classical.choose (exists_velHeatCoord_core hD hν hg (L.get j)
          (hL _ (List.get_mem L j)) hT₀ hA)) gaussSeqLaw := fun j =>
      (Classical.choose_spec (exists_velHeatCoord_core hD hν hg (L.get j)
        (hL _ (List.get_mem L j)) hT₀ hA)).1
    have hTuple : AEMeasurable (fun ω j =>
        Classical.choose (exists_velHeatCoord_core hD hν hg (L.get j)
          (hL _ (List.get_mem L j)) hT₀ hA) ω) gaussSeqLaw :=
      aemeasurable_pi_iff.mpr hEach
    have hEq : velHeatParabolicField D ν g hD hν hg T₀ L hL A =
        pack ∘ fun ω j =>
          Classical.choose (exists_velHeatCoord_core hD hν hg (L.get j)
            (hL _ (List.get_mem L j)) hT₀ hA) ω := by
      funext ω; unfold velHeatParabolicField; rw [dite_eq_left ⟨hT₀, hA⟩]; rfl
    rw [hEq]
    exact hPackCont.measurable.comp_aemeasurable hTuple
  · have hEq : velHeatParabolicField D ν g hD hν hg T₀ L hL A = fun _ => 0 := by
      funext ω; unfold velHeatParabolicField; rw [dite_eq_right (fun h => hA h.2)]
    rw [hEq]
    exact aemeasurable_const

private lemma centered_gaussian_moments_vh
    {X : (ℕ → ℝ) → ℝ} {v : NNReal} (hL : HasLaw X (gaussianReal 0 v) gaussSeqLaw) :
    Integrable X gaussSeqLaw ∧
    (∫ ω, X ω ∂gaussSeqLaw) = 0 ∧
    Integrable (fun ω => (X ω) ^ 2) gaussSeqLaw ∧
    (∫ ω, (X ω) ^ 2 ∂gaussSeqLaw) = (v : ℝ) := by
  have hInt1 : Integrable X gaussSeqLaw := by
    have h1 : Integrable (fun x : ℝ => x) (gaussianReal 0 v) :=
      (memLp_id_gaussianReal 1).integrable le_rfl
    rw [← hL.map_eq] at h1
    exact h1.comp_aemeasurable hL.aemeasurable
  have hMean : (∫ ω, X ω ∂gaussSeqLaw) = 0 := by
    have hEq := integral_map hL.aemeasurable measurable_id.aestronglyMeasurable
    simp only [id_eq] at hEq
    rw [hL.map_eq, integral_id_gaussianReal] at hEq
    exact hEq.symm
  have hInt2 : Integrable (fun ω => (X ω) ^ 2) gaussSeqLaw := by
    have h1 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 v) :=
      (memLp_id_gaussianReal 2).integrable_sq
    rw [← hL.map_eq] at h1
    exact h1.comp_aemeasurable hL.aemeasurable
  have hVar : (∫ ω, (X ω) ^ 2 ∂gaussSeqLaw) = (v : ℝ) := by
    have hEq := integral_map hL.aemeasurable
      (by fun_prop : Continuous fun x : ℝ => x ^ 2).aestronglyMeasurable
    rw [hL.map_eq] at hEq
    have hV := variance_id_gaussianReal (μ := 0) (v := v)
    rw [variance_eq_integral measurable_id.aemeasurable] at hV
    simp only [integral_id_gaussianReal, id_eq, sub_zero] at hV
    rw [← hEq, hV]
  exact ⟨hInt1, hMean, hInt2, hVar⟩

/-- `velHeatParabolicField` converges in distribution in `C([0, T₀], Fin L.length → ℝ)` to `-(∫ φ_j) R` as `A → ∞`. -/
lemma velHeatParabolicField_tendstoInDistribution
    {D ν : ℝ} {g : Vec3} (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0)
    {T₀ : ℝ} (hT₀ : 0 < T₀)
    (L : List (Vec3 → ℝ)) (hL : ∀ φ ∈ L, AdmissibleScalarProbe φ)
    [MeasurableSpace (C(Set.Icc (0 : ℝ) T₀, Fin L.length → ℝ))]
    [BorelSpace (C(Set.Icc (0 : ℝ) T₀, Fin L.length → ℝ))] :
    let R := velHeatCommonResponse D ν g hD hν hg T₀
    let X := velHeatParabolicField D ν g hD hν hg T₀ L hL
    let Xlim_C : (ℕ → ℝ) → C(Set.Icc (0 : ℝ) T₀, Fin L.length → ℝ) := fun ω =>
      ⟨fun t j => -(∫ x : Vec3, L.get j x) * R ω t,
        continuous_pi fun _j => continuous_const.mul (R ω).continuous⟩
    TendstoInDistribution X atTop Xlim_C (fun _ => gaussSeqLaw) gaussSeqLaw := by
  intro R X Xlim_C
  -- 1. Pointwise L² integrability and convergence of X A t j + (∫ φ_j) R t → 0
  have hErrLaw : ∀ (A : ℝ), 0 < A → ∀ (j : Fin L.length) (t : Set.Icc (0 : ℝ) T₀),
      let φ := L.get j
      let hφ := hL φ (List.get_mem L j)
      let vR : ℝ :=
        A ^ (-((1 : ℝ) / 2)) * eqVarianceFourier (fun k => ‖fourierTransform3D φ k‖ ^ 2) +
        (‖excessReL2 D ν g hD hν hg φ hφ.1 A (t : ℝ) +
            (∫ x : Vec3, φ x) • bulkFeatureL2 D ν g hD hν hg (t : ℝ)‖ ^ 2 +
         ‖excessImL2 D ν g hD hν hg φ hφ.1 A (t : ℝ)‖ ^ 2)
      ∃ v : NNReal, (v : ℝ) = vR ∧
        HasLaw (fun ω => X A ω t j + (∫ x : Vec3, φ x) * R ω t) (gaussianReal 0 v) gaussSeqLaw := by
    intro A hA j t
    set φ := L.get j
    have hφ := hL φ (List.get_mem L j)
    let V : BulkVelL2 :=
      tempEqFeature8 D hD φ hφ.1 hφ.2.1 A hA (t : ℝ) +
      (tempExFeature8 D ν g hD hν hg φ hφ.1 A (t : ℝ) +
        (∫ x : Vec3, φ x) • respFeature8 D ν g hD hν hg (t : ℝ))
    have hVnorm : (∑ r : Fin 8, ‖V r‖ ^ 2) =
        A ^ (-((1 : ℝ) / 2)) * eqVarianceFourier (fun k => ‖fourierTransform3D φ k‖ ^ 2) +
        (‖excessReL2 D ν g hD hν hg φ hφ.1 A (t : ℝ) +
            (∫ x : Vec3, φ x) • bulkFeatureL2 D ν g hD hν hg (t : ℝ)‖ ^ 2 +
         ‖excessImL2 D ν g hD hν hg φ hφ.1 A (t : ℝ)‖ ^ 2) := by
      have hSplit : (∑ r : Fin 8, ‖V r‖ ^ 2) =
          (∑ r : Fin 8, inner ℝ (tempEqFeature8 D hD φ hφ.1 hφ.2.1 A hA (t : ℝ) r)
            (tempEqFeature8 D hD φ hφ.1 hφ.2.1 A hA (t : ℝ) r)) +
          (∑ r : Fin 8, ‖tempExFeature8 D ν g hD hν hg φ hφ.1 A (t : ℝ) r +
            (∫ x : Vec3, φ x) • respFeature8 D ν g hD hν hg (t : ℝ) r‖ ^ 2) := by
        rw [fin8_norm_sq_split_eq_ex (tempEqFeature8 D hD φ hφ.1 hφ.2.1 A hA (t : ℝ))
            (tempExFeature8 D ν g hD hν hg φ hφ.1 A (t : ℝ) +
              (∫ x : Vec3, φ x) • respFeature8 D ν g hD hν hg (t : ℝ))
          (fun r hr => by fin_cases r <;> simp at hr <;> rfl)
          (fun r hr => by fin_cases r <;> simp at hr <;> simp [tempExFeature8, respFeature8, t.2.1])]
        have hEqSum : (∑ r : Fin 8, inner ℝ (tempEqFeature8 D hD φ hφ.1 hφ.2.1 A hA (t : ℝ) r)
            (tempEqFeature8 D hD φ hφ.1 hφ.2.1 A hA (t : ℝ) r)) =
            ‖tempEqFeature8 D hD φ hφ.1 hφ.2.1 A hA (t : ℝ) 6‖ ^ 2 +
            ‖tempEqFeature8 D hD φ hφ.1 hφ.2.1 A hA (t : ℝ) 7‖ ^ 2 := by
          simp_rw [real_inner_self_eq_norm_sq]
          rw [Fin.sum_univ_eight]
          have h0 : ∀ r : Fin 8, r.1 < 6 → tempEqFeature8 D hD φ hφ.1 hφ.2.1 A hA (t : ℝ) r = 0 := by
            intro r hr; fin_cases r <;> simp at hr <;> rfl
          simp only [h0 0 (by decide), h0 1 (by decide), h0 2 (by decide), h0 3 (by decide),
            h0 4 (by decide), h0 5 (by decide), norm_zero, zero_pow two_ne_zero, zero_add]
        rw [hEqSum, add_comm]
        rfl
      rw [hSplit, tempEqFeature8_inner hD φ φ hφ.1 hφ.1 hφ.2.1 hφ.2.1 hA (t : ℝ) (t : ℝ),
        tempExFeature8_err_norm_sq_eq hD hν hg φ hφ.1 A t.2.1]
      congr 2
      unfold eqCrossCovFourier eqVarianceFourier integral3D
      simp only [sub_self, abs_zero, mul_zero, neg_zero, Real.exp_zero, mul_one]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun k => ?_)
      dsimp only
      rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    set v : NNReal := NNReal.mk (∑ r : Fin 8, ‖V r‖ ^ 2) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    refine ⟨v, hVnorm, ?_⟩
    have hAe : ((iso8 V : Lp ℝ 2 gaussSeqLaw) : (ℕ → ℝ) → ℝ) =ᵐ[gaussSeqLaw]
        fun ω => X A ω t j + (∫ x : Vec3, φ x) * R ω t := by
      have hVmap : iso8 V =
          (iso8 (tempEqFeature8 D hD φ hφ.1 hφ.2.1 A hA (t : ℝ)) +
           iso8 (tempExFeature8 D ν g hD hν hg φ hφ.1 A (t : ℝ))) +
          (∫ x : Vec3, φ x) • iso8 (respFeature8 D ν g hD hν hg (t : ℝ)) := by
        dsimp [V]; rw [map_add, map_add, map_smul, add_assoc]
      rw [hVmap]
      filter_upwards [Lp.coeFn_add
          (iso8 (tempEqFeature8 D hD φ hφ.1 hφ.2.1 A hA (t : ℝ)) +
           iso8 (tempExFeature8 D ν g hD hν hg φ hφ.1 A (t : ℝ)))
          ((∫ x : Vec3, φ x) • iso8 (respFeature8 D ν g hD hν hg (t : ℝ))),
        Lp.coeFn_smul (∫ x : Vec3, φ x) (iso8 (respFeature8 D ν g hD hν hg (t : ℝ))),
        velHeatParabolicField_ae_eq_iso8 hD hν hg hT₀ L hL hA j t,
        velHeatCommonResponse_ae_eq_iso8 hD hν hg hT₀ t] with ω h1 h2 h3 h4
      rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, ← h3, ← h4]
    exact (iso8_hasLaw V).congr hAe.symm
  have hPtL2Int : ∀ A : ℝ, ∀ j : Fin L.length, ∀ t : Set.Icc (0 : ℝ) T₀,
      Integrable (fun ω => (X A ω t j + (∫ x : Vec3, L.get j x) * R ω t) ^ 2) gaussSeqLaw := by
    intro A j t
    by_cases hA : 0 < A
    · obtain ⟨v, _, hLaw⟩ := hErrLaw A hA j t
      exact (centered_gaussian_moments_vh hLaw).2.2.1
    · have hX0 : ∀ ω, X A ω t j = 0 := fun ω => by
        dsimp [X]; unfold velHeatParabolicField; rw [dite_eq_right (fun h => hA h.2)]; rfl
      simp_rw [hX0, zero_add]
      obtain ⟨v, _, hLaw⟩ := velHeatCommonResponse_hasLaw_linearComb hD hν hg hT₀
        1 (fun _ => t) (fun _ => ∫ x : Vec3, L.get j x)
      simp only [Fin.sum_univ_one] at hLaw
      exact (centered_gaussian_moments_vh hLaw).2.2.1
  have hPtL2 : ∀ j : Fin L.length, ∀ t : Set.Icc (0 : ℝ) T₀,
      Tendsto (fun A : ℝ => ∫ ω, (X A ω t j + (∫ x : Vec3, L.get j x) * R ω t) ^ 2 ∂gaussSeqLaw)
        atTop (𝓝 0) := by
    intro j t
    set φ := L.get j
    have hφ := hL φ (List.get_mem L j)
    have hEqEv : ∀ᶠ A : ℝ in atTop,
        (∫ ω, (X A ω t j + (∫ x : Vec3, φ x) * R ω t) ^ 2 ∂gaussSeqLaw) =
        A ^ (-((1 : ℝ) / 2)) * eqVarianceFourier (fun k => ‖fourierTransform3D φ k‖ ^ 2) +
        (‖excessReL2 D ν g hD hν hg φ hφ.1 A (t : ℝ) +
            (∫ x : Vec3, φ x) • bulkFeatureL2 D ν g hD hν hg (t : ℝ)‖ ^ 2 +
         ‖excessImL2 D ν g hD hν hg φ hφ.1 A (t : ℝ)‖ ^ 2) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with A hA
      obtain ⟨v, hv, hLaw⟩ := hErrLaw A hA j t
      rw [(centered_gaussian_moments_vh hLaw).2.2.2, hv]
    have hLimEq : Tendsto (fun A : ℝ =>
        A ^ (-((1 : ℝ) / 2)) * eqVarianceFourier (fun k => ‖fourierTransform3D φ k‖ ^ 2)) atTop (𝓝 0) := by
      simpa [zero_mul] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 2)).mul_const _
    have hLimEx := excess_err_norm_sq_tendsto_zero hD hν hg φ hφ.1 t.2.1
    have hLim0 : Tendsto (fun A : ℝ =>
        A ^ (-((1 : ℝ) / 2)) * eqVarianceFourier (fun k => ‖fourierTransform3D φ k‖ ^ 2) +
        (‖excessReL2 D ν g hD hν hg φ hφ.1 A (t : ℝ) +
            (∫ x : Vec3, φ x) • bulkFeatureL2 D ν g hD hν hg (t : ℝ)‖ ^ 2 +
         ‖excessImL2 D ν g hD hν hg φ hφ.1 A (t : ℝ)‖ ^ 2)) atTop (𝓝 0) := by
      simpa using hLimEq.add hLimEx
    exact hLim0.congr' (hEqEv.mono fun _ h => h.symm)
  -- 2. Uniform 8th-moment bound on increments of X A t j + (∫ φ_j) R t
  have hMom8 : ∃ C₈ : ℝ, 0 ≤ C₈ ∧ ∀ A : ℝ, ∀ j : Fin L.length, ∀ s t : Set.Icc (0 : ℝ) T₀,
      Integrable (fun ω =>
        ((X A ω t j + (∫ x : Vec3, L.get j x) * R ω t) -
         (X A ω s j + (∫ x : Vec3, L.get j x) * R ω s)) ^ 8) gaussSeqLaw ∧
      (∫ ω, ((X A ω t j + (∫ x : Vec3, L.get j x) * R ω t) -
         (X A ω s j + (∫ x : Vec3, L.get j x) * R ω s)) ^ 8 ∂gaussSeqLaw) ≤
        C₈ * |(t : ℝ) - (s : ℝ)| ^ 2 := by
    obtain ⟨C0, hC0, hRinc⟩ := respFeature8_inc_bound hD hν hg
    let C_of : Fin L.length → ℝ := fun j =>
      let φ := L.get j
      let hφ := hL φ (List.get_mem L j)
      4 * Classical.choose (tempExFeature8_and_err_inc_bound hD hν hg φ hφ.1) +
      2 * (1 / thermalHeatCapacity) * (2 * Real.pi) ^ (-(3 : ℝ)) * Real.sqrt D *
        (∫ k : Vec3, Real.sqrt (normSq3 k) * ‖fourierTransform3D φ k‖ ^ 2) +
      (∫ x : Vec3, φ x) ^ 2 * C0
    set C_inc : ℝ := 1 + ∑ j : Fin L.length, C_of j
    have hCof_nn : ∀ j : Fin L.length, 0 ≤ C_of j := fun j => by
      dsimp only [C_of]
      have h1 := (Classical.choose_spec (tempExFeature8_and_err_inc_bound hD hν hg (L.get j)
        (hL (L.get j) (List.get_mem L j)).1)).1
      have hc : 0 < thermalHeatCapacity := by unfold thermalHeatCapacity; norm_num
      have h2 : 0 ≤ 2 * (1 / thermalHeatCapacity) * (2 * Real.pi) ^ (-(3 : ℝ)) * Real.sqrt D *
          (∫ k : Vec3, Real.sqrt (normSq3 k) * ‖fourierTransform3D (L.get j) k‖ ^ 2) :=
        mul_nonneg (by positivity)
          (integral_nonneg fun k => mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))
      have h3 : 0 ≤ (∫ x : Vec3, L.get j x) ^ 2 * C0 := mul_nonneg (sq_nonneg _) hC0.le
      linarith
    have hCinc_pos : 0 < C_inc := by
      dsimp [C_inc]; linarith [Finset.sum_nonneg (s := (Finset.univ : Finset (Fin L.length))) fun j _ => hCof_nn j]
    set C₈ : ℝ := 2 * (8 : ℝ) ^ 8 * Real.exp (1 / 2 : ℝ) * C_inc ^ 4
    refine ⟨C₈, by positivity, fun A j s t => ?_⟩
    set φ := L.get j
    have hφ := hL φ (List.get_mem L j)
    have hCof_le : C_of j ≤ C_inc := by
      dsimp [C_inc]
      linarith [Finset.single_le_sum (f := C_of) (fun i _ => hCof_nn i) (Finset.mem_univ j)]
    have hIncLaw : ∃ v : NNReal, (v : ℝ) ≤ C_inc * Real.sqrt |(t : ℝ) - (s : ℝ)| ∧
        HasLaw (fun ω =>
          (X A ω t j + (∫ x : Vec3, φ x) * R ω t) -
          (X A ω s j + (∫ x : Vec3, φ x) * R ω s)) (gaussianReal 0 v) gaussSeqLaw := by
      by_cases hA : 0 < A
      · let Vt : BulkVelL2 :=
          tempEqFeature8 D hD φ hφ.1 hφ.2.1 A hA (t : ℝ) +
          (tempExFeature8 D ν g hD hν hg φ hφ.1 A (t : ℝ) +
            (∫ x : Vec3, φ x) • respFeature8 D ν g hD hν hg (t : ℝ))
        let Vs : BulkVelL2 :=
          tempEqFeature8 D hD φ hφ.1 hφ.2.1 A hA (s : ℝ) +
          (tempExFeature8 D ν g hD hν hg φ hφ.1 A (s : ℝ) +
            (∫ x : Vec3, φ x) • respFeature8 D ν g hD hν hg (s : ℝ))
        set v : NNReal := NNReal.mk (∑ r : Fin 8, ‖(Vt - Vs) r‖ ^ 2)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        refine ⟨v, ?_, ?_⟩
        · have hSplit : (∑ r : Fin 8, ‖(Vt - Vs) r‖ ^ 2) =
              (∑ r : Fin 8, ‖(tempExFeature8 D ν g hD hν hg φ hφ.1 A (t : ℝ) r +
                    (∫ x : Vec3, φ x) • respFeature8 D ν g hD hν hg (t : ℝ) r) -
                  (tempExFeature8 D ν g hD hν hg φ hφ.1 A (s : ℝ) r +
                    (∫ x : Vec3, φ x) • respFeature8 D ν g hD hν hg (s : ℝ) r)‖ ^ 2) +
              (‖eqReL2 D hD φ hφ.1 hφ.2.1 A hA (t : ℝ) - eqReL2 D hD φ hφ.1 hφ.2.1 A hA (s : ℝ)‖ ^ 2 +
               ‖eqImL2 D hD φ hφ.1 hφ.2.1 A hA (t : ℝ) - eqImL2 D hD φ hφ.1 hφ.2.1 A hA (s : ℝ)‖ ^ 2) := by
            let eD : BulkVelL2 := tempEqFeature8 D hD φ hφ.1 hφ.2.1 A hA (t : ℝ) -
              tempEqFeature8 D hD φ hφ.1 hφ.2.1 A hA (s : ℝ)
            let xD : BulkVelL2 := (tempExFeature8 D ν g hD hν hg φ hφ.1 A (t : ℝ) +
                (∫ x : Vec3, φ x) • respFeature8 D ν g hD hν hg (t : ℝ)) -
              (tempExFeature8 D ν g hD hν hg φ hφ.1 A (s : ℝ) +
                (∫ x : Vec3, φ x) • respFeature8 D ν g hD hν hg (s : ℝ))
            have hVD : Vt - Vs = eD + xD := by dsimp [Vt, Vs, eD, xD]; abel
            rw [hVD, fin8_norm_sq_split_eq_ex eD xD
              (fun r hr => by fin_cases r <;> simp at hr <;> simp [eD, tempEqFeature8])
              (fun r hr => by fin_cases r <;> simp at hr <;> simp [xD, tempExFeature8, respFeature8, t.2.1, s.2.1])]
            rfl
          change (∑ r : Fin 8, ‖(Vt - Vs) r‖ ^ 2) ≤ C_inc * Real.sqrt |(t : ℝ) - (s : ℝ)|
          rw [hSplit]
          have h1 := ((Classical.choose_spec (tempExFeature8_and_err_inc_bound hD hν hg φ hφ.1)).2
            A (t : ℝ) (s : ℝ) t.2.1 s.2.1).2
          have h2 := eq_inc_bound hD φ hφ.1 hφ.2.1 hφ.2.2 hA (t : ℝ) (s : ℝ)
          have h3 : 0 ≤ (∫ x : Vec3, φ x) ^ 2 * C0 * Real.sqrt |(t : ℝ) - (s : ℝ)| :=
            mul_nonneg (mul_nonneg (sq_nonneg _) hC0.le) (Real.sqrt_nonneg _)
          have hLe : (∑ r : Fin 8, ‖(tempExFeature8 D ν g hD hν hg φ hφ.1 A (t : ℝ) r +
                (∫ x : Vec3, φ x) • respFeature8 D ν g hD hν hg (t : ℝ) r) -
              (tempExFeature8 D ν g hD hν hg φ hφ.1 A (s : ℝ) r +
                (∫ x : Vec3, φ x) • respFeature8 D ν g hD hν hg (s : ℝ) r)‖ ^ 2) +
              (‖eqReL2 D hD φ hφ.1 hφ.2.1 A hA (t : ℝ) - eqReL2 D hD φ hφ.1 hφ.2.1 A hA (s : ℝ)‖ ^ 2 +
               ‖eqImL2 D hD φ hφ.1 hφ.2.1 A hA (t : ℝ) - eqImL2 D hD φ hφ.1 hφ.2.1 A hA (s : ℝ)‖ ^ 2) ≤
              C_of j * Real.sqrt |(t : ℝ) - (s : ℝ)| := by
            change _ ≤ (4 * Classical.choose (tempExFeature8_and_err_inc_bound hD hν hg φ hφ.1) +
              2 * (1 / thermalHeatCapacity) * (2 * Real.pi) ^ (-(3 : ℝ)) * Real.sqrt D *
                (∫ k : Vec3, Real.sqrt (normSq3 k) * ‖fourierTransform3D φ k‖ ^ 2) +
              (∫ x : Vec3, φ x) ^ 2 * C0) * Real.sqrt |(t : ℝ) - (s : ℝ)|
            linarith
          exact hLe.trans (mul_le_mul_of_nonneg_right hCof_le (Real.sqrt_nonneg _))
        · have hAe : ((iso8 (Vt - Vs) : Lp ℝ 2 gaussSeqLaw) : (ℕ → ℝ) → ℝ) =ᵐ[gaussSeqLaw]
              fun ω => (X A ω t j + (∫ x : Vec3, φ x) * R ω t) -
                (X A ω s j + (∫ x : Vec3, φ x) * R ω s) := by
            have hMap : iso8 (Vt - Vs) =
                ((iso8 (tempEqFeature8 D hD φ hφ.1 hφ.2.1 A hA (t : ℝ)) +
                  iso8 (tempExFeature8 D ν g hD hν hg φ hφ.1 A (t : ℝ))) +
                 (∫ x : Vec3, φ x) • iso8 (respFeature8 D ν g hD hν hg (t : ℝ))) -
                ((iso8 (tempEqFeature8 D hD φ hφ.1 hφ.2.1 A hA (s : ℝ)) +
                  iso8 (tempExFeature8 D ν g hD hν hg φ hφ.1 A (s : ℝ))) +
                 (∫ x : Vec3, φ x) • iso8 (respFeature8 D ν g hD hν hg (s : ℝ))) := by
              dsimp [Vt, Vs]; rw [map_sub, map_add, map_add, map_smul, map_add, map_add, map_smul,
                add_assoc, add_assoc]
            rw [hMap]
            filter_upwards [Lp.coeFn_sub
                ((iso8 (tempEqFeature8 D hD φ hφ.1 hφ.2.1 A hA (t : ℝ)) +
                  iso8 (tempExFeature8 D ν g hD hν hg φ hφ.1 A (t : ℝ))) +
                 (∫ x : Vec3, φ x) • iso8 (respFeature8 D ν g hD hν hg (t : ℝ)))
                ((iso8 (tempEqFeature8 D hD φ hφ.1 hφ.2.1 A hA (s : ℝ)) +
                  iso8 (tempExFeature8 D ν g hD hν hg φ hφ.1 A (s : ℝ))) +
                 (∫ x : Vec3, φ x) • iso8 (respFeature8 D ν g hD hν hg (s : ℝ))),
              Lp.coeFn_add
                (iso8 (tempEqFeature8 D hD φ hφ.1 hφ.2.1 A hA (t : ℝ)) +
                 iso8 (tempExFeature8 D ν g hD hν hg φ hφ.1 A (t : ℝ)))
                ((∫ x : Vec3, φ x) • iso8 (respFeature8 D ν g hD hν hg (t : ℝ))),
              Lp.coeFn_add
                (iso8 (tempEqFeature8 D hD φ hφ.1 hφ.2.1 A hA (s : ℝ)) +
                 iso8 (tempExFeature8 D ν g hD hν hg φ hφ.1 A (s : ℝ)))
                ((∫ x : Vec3, φ x) • iso8 (respFeature8 D ν g hD hν hg (s : ℝ))),
              Lp.coeFn_smul (∫ x : Vec3, φ x) (iso8 (respFeature8 D ν g hD hν hg (t : ℝ))),
              Lp.coeFn_smul (∫ x : Vec3, φ x) (iso8 (respFeature8 D ν g hD hν hg (s : ℝ))),
              velHeatParabolicField_ae_eq_iso8 hD hν hg hT₀ L hL hA j t,
              velHeatParabolicField_ae_eq_iso8 hD hν hg hT₀ L hL hA j s,
              velHeatCommonResponse_ae_eq_iso8 hD hν hg hT₀ t,
              velHeatCommonResponse_ae_eq_iso8 hD hν hg hT₀ s] with ω h1 h2 h3 h4 h5 h6 h7 h8 h9
            rw [h1, Pi.sub_apply, h2, h3, Pi.add_apply, Pi.add_apply, h4, h5, Pi.smul_apply,
              Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← h6, ← h7, ← h8, ← h9]
          exact (iso8_hasLaw (Vt - Vs)).congr hAe.symm
      · have hX0 : ∀ u ω, X A ω u j = 0 := fun u ω => by
          dsimp [X]; unfold velHeatParabolicField; rw [dite_eq_right (fun h => hA h.2)]; rfl
        let Vd : BulkVelL2 := (∫ x : Vec3, φ x) • (respFeature8 D ν g hD hν hg (t : ℝ) -
          respFeature8 D ν g hD hν hg (s : ℝ))
        set v : NNReal := NNReal.mk (∑ r : Fin 8, ‖Vd r‖ ^ 2)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        refine ⟨v, ?_, ?_⟩
        · change (∑ r : Fin 8, ‖Vd r‖ ^ 2) ≤ C_inc * Real.sqrt |(t : ℝ) - (s : ℝ)|
          have hNorm : (∑ r : Fin 8, ‖Vd r‖ ^ 2) =
              (∫ x : Vec3, φ x) ^ 2 * ∑ r : Fin 8,
                ‖respFeature8 D ν g hD hν hg (t : ℝ) r - respFeature8 D ν g hD hν hg (s : ℝ) r‖ ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => ?_
            simp only [Vd, Pi.smul_apply, Pi.sub_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
          rw [hNorm]
          have h1 := mul_le_mul_of_nonneg_left (hRinc (t : ℝ) (s : ℝ) t.2.1 s.2.1) (sq_nonneg (∫ x : Vec3, φ x))
          have h2 : (∫ x : Vec3, φ x) ^ 2 * C0 ≤ C_of j := by
            change (∫ x : Vec3, φ x) ^ 2 * C0 ≤
              4 * Classical.choose (tempExFeature8_and_err_inc_bound hD hν hg φ hφ.1) +
              2 * (1 / thermalHeatCapacity) * (2 * Real.pi) ^ (-(3 : ℝ)) * Real.sqrt D *
                (∫ k : Vec3, Real.sqrt (normSq3 k) * ‖fourierTransform3D φ k‖ ^ 2) +
              (∫ x : Vec3, φ x) ^ 2 * C0
            have ha := (Classical.choose_spec (tempExFeature8_and_err_inc_bound hD hν hg φ hφ.1)).1
            have hc : 0 < thermalHeatCapacity := by unfold thermalHeatCapacity; norm_num
            have hb : 0 ≤ 2 * (1 / thermalHeatCapacity) * (2 * Real.pi) ^ (-(3 : ℝ)) * Real.sqrt D *
                (∫ k : Vec3, Real.sqrt (normSq3 k) * ‖fourierTransform3D φ k‖ ^ 2) :=
              mul_nonneg (by positivity)
                (integral_nonneg fun k => mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))
            linarith
          calc (∫ x : Vec3, φ x) ^ 2 * ∑ r : Fin 8,
                ‖respFeature8 D ν g hD hν hg (t : ℝ) r - respFeature8 D ν g hD hν hg (s : ℝ) r‖ ^ 2
              ≤ (∫ x : Vec3, φ x) ^ 2 * (C0 * Real.sqrt |(t : ℝ) - (s : ℝ)|) := h1
            _ = ((∫ x : Vec3, φ x) ^ 2 * C0) * Real.sqrt |(t : ℝ) - (s : ℝ)| := by ring
            _ ≤ C_of j * Real.sqrt |(t : ℝ) - (s : ℝ)| :=
                mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
            _ ≤ C_inc * Real.sqrt |(t : ℝ) - (s : ℝ)| :=
                mul_le_mul_of_nonneg_right hCof_le (Real.sqrt_nonneg _)
        · have hAe : ((iso8 Vd : Lp ℝ 2 gaussSeqLaw) : (ℕ → ℝ) → ℝ) =ᵐ[gaussSeqLaw]
              fun ω => (X A ω t j + (∫ x : Vec3, φ x) * R ω t) -
                (X A ω s j + (∫ x : Vec3, φ x) * R ω s) := by
            have hMap : iso8 Vd = (∫ x : Vec3, φ x) •
                (iso8 (respFeature8 D ν g hD hν hg (t : ℝ)) -
                 iso8 (respFeature8 D ν g hD hν hg (s : ℝ))) := by
              dsimp [Vd]; rw [map_smul, map_sub]
            rw [hMap]
            filter_upwards [Lp.coeFn_smul (∫ x : Vec3, φ x)
                (iso8 (respFeature8 D ν g hD hν hg (t : ℝ)) -
                 iso8 (respFeature8 D ν g hD hν hg (s : ℝ))),
              Lp.coeFn_sub (iso8 (respFeature8 D ν g hD hν hg (t : ℝ)))
                (iso8 (respFeature8 D ν g hD hν hg (s : ℝ))),
              velHeatCommonResponse_ae_eq_iso8 hD hν hg hT₀ t,
              velHeatCommonResponse_ae_eq_iso8 hD hν hg hT₀ s] with ω h1 h2 h3 h4
            rw [h1, Pi.smul_apply, smul_eq_mul, h2, Pi.sub_apply, ← h3, ← h4, hX0 t ω, hX0 s ω]
            ring
          exact (iso8_hasLaw Vd).congr hAe.symm
    obtain ⟨v, hv, hLaw⟩ := hIncLaw
    rcases eq_or_lt_of_le (abs_nonneg ((t : ℝ) - (s : ℝ))) with h0 | hpos
    · have hEqts : t = s := by ext; exact sub_eq_zero.mp (abs_eq_zero.mp h0.symm)
      subst hEqts
      simp only [sub_self, zero_pow (by norm_num : 8 ≠ 0), abs_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero]
      exact ⟨integrable_zero _ _ _, by simp⟩
    · set σ : ℝ := Real.sqrt C_inc * |(t : ℝ) - (s : ℝ)| ^ ((1 : ℝ) / 4)
      have hσ_pos : 0 < σ := by positivity
      have hσ_sq : σ ^ 2 = C_inc * Real.sqrt |(t : ℝ) - (s : ℝ)| := by
        dsimp only [σ]
        rw [mul_pow, Real.sq_sqrt hCinc_pos.le, ← Real.rpow_natCast (_ ^ _) 2,
          ← Real.rpow_mul hpos.le, Real.sqrt_eq_rpow]
        congr 2; norm_num
      have hσ_8 : σ ^ 8 = C_inc ^ 4 * |(t : ℝ) - (s : ℝ)| ^ 2 := by
        dsimp only [σ]
        rw [mul_pow, show (Real.sqrt C_inc) ^ 8 = ((Real.sqrt C_inc) ^ 2) ^ 4 by ring,
          Real.sq_sqrt hCinc_pos.le, ← Real.rpow_natCast (_ ^ _) 8, ← Real.rpow_mul hpos.le]
        congr 1; norm_num
      have hM8 := gaussianReal_eighth_moment_bound gaussSeqLaw hσ_pos (hv.trans_eq hσ_sq.symm) _ hLaw
      refine ⟨hM8.1, ?_⟩
      rw [hσ_8] at hM8
      linarith [hM8.2, show 2 * (8 : ℝ) ^ 8 * Real.exp (1 / 2 : ℝ) * (C_inc ^ 4 * |(t : ℝ) - (s : ℝ)| ^ 2) =
        C₈ * |(t : ℝ) - (s : ℝ)| ^ 2 by dsimp [C₈]; ring]
  exact bulk_parabolic_common_response_tendstoInDistribution_proof
    gaussSeqLaw hT₀ L (fun φ => ∫ x : Vec3, φ x) X R
    (fun A => velHeatParabolicField_aemeasurable hD hν hg hT₀ L hL A)
    hPtL2Int hPtL2 hMom8

end BulkVelHeat

open BulkVelHeat

/-! ### The velocity, the temperature and the limit process on one probability space -/

/-- Theorem 7.1 and Corollary 7.2, the velocity, the temperature and the limit process on one probability space, for
`D, ν, T₀ > 0` and `g ≠ 0`. The space is `(ℕ → ℝ, N(0, 1)^ℕ)`, and all finite linear combinations of the fields below are
centered Gaussian.
1. `U(w, s)` is the stationary velocity with the covariance `solenoidalVelCrossCov`. `U_phys A` is the velocity with this
   covariance at the times `A t`, `A s`, and `U_phys 1 = U`. Both vanish on tests whose Fourier transform is parallel to `k`.
2. `R` is the process of `bulk_gaussian_common_response_exists_proof`, and `R_t = ∫_0^t U(p_{Dr} g, t - r) dr` almost surely, as a
   Bochner integral in `L²(Ω)`. Its covariance with `U(w, s)` is `velRespCrossCov`, which is zero at `t = 0` and positive for
   `w = p_b g`, `b > 0`, `t > 0`.
3. `Θ_eq` is the equilibrium part of the scaled temperature. It is orthogonal to `U`, `U_phys` and `Θ_ex`. The excess part is
   `Θ_ex(φ, t) = -∫_0^t U((p_{Dr} * φ_A) g, t - r) dr`. The covariance of `Θ_eq + Θ_ex` with `U_phys` is
   `-A^{-1/4} velTempMixedCrossCov` at the times `A t`, `A u`, and that of two tests is `A^{-1/2}` times the sum of the
   equilibrium and the excess covariance at the times `A t`, `A s`.
4. For every finite list of admissible tests, `Θ_eq + Θ_ex` has a version with continuous paths on `[0, T₀]`, and it converges
   in distribution to `-(∫ φ_j) R` as `A → ∞`. -/
theorem bulk_stationary_velocity_heat_integral_exists_proof
    {D ν : ℝ} {g : Vec3} (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0)
    {T₀ : ℝ} (hT₀ : 0 < T₀) :
    let μ := gaussSeqLaw
    ∃ (U : (Vec3 → Vec3) → ℝ → Lp ℝ 2 μ)
      (U_phys : ℝ → (Vec3 → Vec3) → ℝ → Lp ℝ 2 μ)
      (R : (ℕ → ℝ) → C(Set.Icc (0 : ℝ) T₀, ℝ))
      (Θ_eq : ℝ → (Vec3 → ℝ) → ℝ → Lp ℝ 2 μ)
      (Θ_ex : ℝ → (Vec3 → ℝ) → ℝ → Lp ℝ 2 μ)
      (X_path : ∀ (L : List (Vec3 → ℝ)), (∀ φ ∈ L, AdmissibleScalarProbe φ) →
        ℝ → (ℕ → ℝ) → C(Set.Icc (0 : ℝ) T₀, Fin L.length → ℝ)),
      -- (1) Every finite linear combination of the fields is centered Gaussian
      (∀ (nU nP nEq nEx nR : ℕ)
         (cU : Fin nU → ℝ) (wU : Fin nU → Vec3 → Vec3) (sU : Fin nU → ℝ)
         (cP : Fin nP → ℝ) (AP : Fin nP → ℝ) (wP : Fin nP → Vec3 → Vec3) (sP : Fin nP → ℝ)
         (cEq : Fin nEq → ℝ) (AEq : Fin nEq → ℝ) (φEq : Fin nEq → Vec3 → ℝ) (tEq : Fin nEq → ℝ)
         (cEx : Fin nEx → ℝ) (AEx : Fin nEx → ℝ) (φEx : Fin nEx → Vec3 → ℝ) (tEx : Fin nEx → ℝ)
         (cR : Fin nR → ℝ) (tR : Fin nR → Set.Icc (0 : ℝ) T₀),
        let S : Lp ℝ 2 μ :=
          (∑ i : Fin nU, cU i • U (wU i) (sU i)) +
          (∑ i : Fin nP, cP i • U_phys (AP i) (wP i) (sP i)) +
          (∑ i : Fin nEq, cEq i • Θ_eq (AEq i) (φEq i) (tEq i)) +
          (∑ i : Fin nEx, cEx i • Θ_ex (AEx i) (φEx i) (tEx i)) +
          (∑ i : Fin nR, cR i • (∫ r in Set.Ioo (0 : ℝ) (tR i : ℝ),
            U (fun x α => heatKernel3D (D * r) x * g α) ((tR i : ℝ) - r)))
        HasLaw (S : (ℕ → ℝ) → ℝ)
          (gaussianReal 0 ⟨‖S‖ ^ 2, sq_nonneg _⟩) μ) ∧
      -- (2) The stationary velocity U and the velocity U_phys at the scale A
      (∀ (w₁ w₂ : Vec3 → Vec3), AdmissibleVecProbe w₁ → AdmissibleVecProbe w₂ → ∀ t s : ℝ,
        inner ℝ (U w₁ t) (U w₂ s) = solenoidalVelCrossCov ν w₁ w₂ t s) ∧
      (∀ (w : Vec3 → Vec3) (s : ℝ), U_phys 1 w s = U w s) ∧
      (∀ (A : ℝ), 0 < A → ∀ (w₁ w₂ : Vec3 → Vec3), AdmissibleVecProbe w₁ → AdmissibleVecProbe w₂ →
        ∀ t s : ℝ,
          inner ℝ (U_phys A w₁ t) (U_phys A w₂ s) = solenoidalVelCrossCov ν w₁ w₂ (A * t) (A * s)) ∧
      (∀ (w : Vec3 → Vec3), AdmissibleVecProbe w →
        (∀ k : Vec3, ∃ c : ℂ, ∀ α : Fin 3, fourierTransform3D (fun x => w x α) k = c * (k α : ℂ)) →
        (∀ s : ℝ, U w s = 0) ∧ (∀ A : ℝ, 0 < A → ∀ s : ℝ, U_phys A w s = 0)) ∧
      -- (3) The common response R_t = ∫_0^t U(p_{Dr} g, t - r) dr, and its covariance with U
      (∀ [MeasurableSpace (C(Set.Icc (0 : ℝ) T₀, ℝ))]
         [BorelSpace (C(Set.Icc (0 : ℝ) T₀, ℝ))],
        AEMeasurable R μ) ∧
      IsGaussianProcess (fun (t : Set.Icc (0 : ℝ) T₀) ω => R ω t) μ ∧
      (∀ (m : ℕ) (ts : Fin m → Set.Icc (0 : ℝ) T₀) (cs : Fin m → ℝ),
        ∃ v : NNReal,
          (v : ℝ) = ∑ i : Fin m, ∑ j : Fin m,
            cs i * cs j * bulkTwoTimeCov D ν g (ts i : ℝ) (ts j : ℝ) ∧
          HasLaw (fun ω => ∑ i : Fin m, cs i * R ω (ts i)) (gaussianReal 0 v) μ) ∧
      (∀ᵐ ω ∂μ, R ω ⟨0, ⟨le_rfl, hT₀.le⟩⟩ = 0) ∧
      (∀ t : Set.Icc (0 : ℝ) T₀,
        IntegrableOn (fun r : ℝ => U (fun x α => heatKernel3D (D * r) x * g α) ((t : ℝ) - r))
          (Set.Ioo (0 : ℝ) (t : ℝ)) ∧
        ((∫ r in Set.Ioo (0 : ℝ) (t : ℝ),
            U (fun x α => heatKernel3D (D * r) x * g α) ((t : ℝ) - r) : Lp ℝ 2 μ) : (ℕ → ℝ) → ℝ)
          =ᵐ[μ] (fun ω => R ω t)) ∧
      (∀ (w : Vec3 → Vec3), AdmissibleVecProbe w → ∀ (t : Set.Icc (0 : ℝ) T₀) (s : ℝ),
        Integrable (fun ω => R ω t * (U w s : (ℕ → ℝ) → ℝ) ω) μ ∧
        (∫ ω, R ω t * (U w s : (ℕ → ℝ) → ℝ) ω ∂μ) = velRespCrossCov D ν g w (t : ℝ) s ∧
        (∫ ω, R ω ⟨0, ⟨le_rfl, hT₀.le⟩⟩ * (U w s : (ℕ → ℝ) → ℝ) ω ∂μ) = 0) ∧
      (∀ (b : ℝ), 0 < b → ∀ (t : Set.Icc (0 : ℝ) T₀), 0 < (t : ℝ) → ∀ s : ℝ,
        0 < ∫ ω, R ω t * (U (fun x α => heatKernel3D b x * g α) s : (ℕ → ℝ) → ℝ) ω ∂μ) ∧
      -- (4) Θ_eq and Θ_ex = -∫_0^t U((p_{Dr} * φ_A) g, t - r) dr, and their covariances
      (∀ (A : ℝ), 0 < A → ∀ (φ ψ : Vec3 → ℝ), AdmissibleScalarProbe φ → AdmissibleScalarProbe ψ →
        ∀ (w : Vec3 → Vec3), AdmissibleVecProbe w →
        ∀ (t s : Set.Icc (0 : ℝ) T₀) (u : ℝ),
          inner ℝ (Θ_eq A φ (t : ℝ)) (U w u) = 0 ∧
          inner ℝ (Θ_eq A φ (t : ℝ)) (U_phys A w u) = 0 ∧
          inner ℝ (Θ_eq A φ (t : ℝ)) (Θ_ex A ψ (s : ℝ)) = 0 ∧
          IntegrableOn (fun r : ℝ =>
            U (fun x α => heatConv3D (D * r) (phiRescaled3D A φ) x * g α) ((t : ℝ) - r))
            (Set.Ioo (0 : ℝ) (t : ℝ)) ∧
          Θ_ex A φ (t : ℝ) = -(∫ r in Set.Ioo (0 : ℝ) (t : ℝ),
            U (fun x α => heatConv3D (D * r) (phiRescaled3D A φ) x * g α) ((t : ℝ) - r)) ∧
          inner ℝ (Θ_eq A φ (t : ℝ) + Θ_ex A φ (t : ℝ)) (U_phys A w u) =
            -(A ^ (-((1 : ℝ) / 4))) * velTempMixedCrossCov D ν g φ w (A * (t : ℝ)) (A * u) ∧
          inner ℝ (Θ_eq A φ 0 + Θ_ex A φ 0) (U_phys A w u) = 0 ∧
          inner ℝ (Θ_eq A φ (t : ℝ) + Θ_ex A φ (t : ℝ)) (Θ_eq A ψ (s : ℝ) + Θ_ex A ψ (s : ℝ)) =
            A ^ (-((1 : ℝ) / 2)) *
              (eqCrossCovFourier D
                (fun k => (fourierTransform3D φ k * starRingEnd ℂ (fourierTransform3D ψ k)).re)
                (A * (t : ℝ)) (A * (s : ℝ)) +
               excessCrossCovFourier D ν g
                (fun k => (fourierTransform3D φ k * starRingEnd ℂ (fourierTransform3D ψ k)).re)
                (A * (t : ℝ)) (A * (s : ℝ)))) ∧
      -- (5) Versions with continuous paths, and convergence in distribution for every finite list L
      (∀ (L : List (Vec3 → ℝ)) (hL : ∀ φ ∈ L, AdmissibleScalarProbe φ),
        (∀ (A : ℝ), 0 < A →
          (∀ [MeasurableSpace (C(Set.Icc (0 : ℝ) T₀, Fin L.length → ℝ))]
             [BorelSpace (C(Set.Icc (0 : ℝ) T₀, Fin L.length → ℝ))],
            AEMeasurable (X_path L hL A) μ) ∧
          (∀ (j : Fin L.length) (t : Set.Icc (0 : ℝ) T₀),
            (fun ω => X_path L hL A ω t j) =ᵐ[μ]
              ((Θ_eq A (L.get j) (t : ℝ) + Θ_ex A (L.get j) (t : ℝ) : Lp ℝ 2 μ) : (ℕ → ℝ) → ℝ))) ∧
        (∀ [MeasurableSpace (C(Set.Icc (0 : ℝ) T₀, Fin L.length → ℝ))]
           [BorelSpace (C(Set.Icc (0 : ℝ) T₀, Fin L.length → ℝ))],
          let Xlim_C : (ℕ → ℝ) → C(Set.Icc (0 : ℝ) T₀, Fin L.length → ℝ) := fun ω =>
            ⟨fun t j => -(∫ x : Vec3, L.get j x) * R ω t,
              continuous_pi fun _j => continuous_const.mul (R ω).continuous⟩
          TendstoInDistribution (X_path L hL) atTop Xlim_C (fun _ => μ) μ)) := by
  classical
  -- The feature functions are set to 0 for tests that are not admissible. So U, U_phys, Θ_eq, Θ_ex are
  -- images under iso8 for every input.
  let uFeat : (Vec3 → Vec3) → ℝ → BulkVelL2 := fun w s =>
    if hw : AdmissibleVecProbe w then velFeature8 ν hν w hw s else 0
  let uPhysFeat : ℝ → (Vec3 → Vec3) → ℝ → BulkVelL2 := fun A w s =>
    if h : 0 < A ∧ AdmissibleVecProbe w then velFeature8Phys ν hν w h.2 A h.1 s else 0
  let eqFeat : ℝ → (Vec3 → ℝ) → ℝ → BulkVelL2 := fun A φ t =>
    if h : 0 < A ∧ AdmissibleScalarProbe φ then
      tempEqFeature8 D hD φ h.2.1 h.2.2.1 A h.1 t else 0
  let exFeat : ℝ → (Vec3 → ℝ) → ℝ → BulkVelL2 := fun A φ t =>
    if h : AdmissibleScalarProbe φ then
      tempExFeature8 D ν g hD hν hg φ h.1 A t else 0
  let U : (Vec3 → Vec3) → ℝ → Lp ℝ 2 gaussSeqLaw := fun w s => iso8 (uFeat w s)
  let U_phys : ℝ → (Vec3 → Vec3) → ℝ → Lp ℝ 2 gaussSeqLaw := fun A w s => iso8 (uPhysFeat A w s)
  let R := velHeatCommonResponse D ν g hD hν hg T₀
  let Θ_eq : ℝ → (Vec3 → ℝ) → ℝ → Lp ℝ 2 gaussSeqLaw := fun A φ t => iso8 (eqFeat A φ t)
  let Θ_ex : ℝ → (Vec3 → ℝ) → ℝ → Lp ℝ 2 gaussSeqLaw := fun A φ t => iso8 (exFeat A φ t)
  let X_path := velHeatParabolicField D ν g hD hν hg T₀
  -- Helper: on r > 0, U (heatGradProbe (D * r) g) (t - r) agrees with the guarded iso8 integrand
  have hHeatGradEq : ∀ (t r : ℝ), r ∈ Set.Ioo (0 : ℝ) t →
      U (fun x α => heatKernel3D (D * r) x * g α) (t - r) =
      (if hr : 0 < r then
        iso8 (velFeature8 ν hν (heatGradProbe (D * r) g)
          (heatGradProbe_admissible (mul_pos hD hr) g) (t - r))
      else 0) := by
    intro t r hr
    rw [dite_eq_left hr.1]
    dsimp only [U, uFeat]
    change iso8 (if hw : AdmissibleVecProbe (heatGradProbe (D * r) g) then
      velFeature8 ν hν (heatGradProbe (D * r) g) hw (t - r) else 0) = _
    rw [dite_eq_left (heatGradProbe_admissible (mul_pos hD hr.1) g)]
  have hHeatGradInt : ∀ t : Set.Icc (0 : ℝ) T₀,
      IntegrableOn (fun r : ℝ => U (fun x α => heatKernel3D (D * r) x * g α) ((t : ℝ) - r))
        (Set.Ioo (0 : ℝ) (t : ℝ)) ∧
      (∫ r in Set.Ioo (0 : ℝ) (t : ℝ),
        U (fun x α => heatKernel3D (D * r) x * g α) ((t : ℝ) - r)) =
        iso8 (respFeature8 D ν g hD hν hg (t : ℝ)) := by
    intro t
    have hBase := iso8_vel_heatGrad_integral_eq_resp hD hν hg t.2.1
    have hAe : (fun r : ℝ => U (fun x α => heatKernel3D (D * r) x * g α) ((t : ℝ) - r))
        =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) (t : ℝ))]
        fun r => if hr : 0 < r then
          iso8 (velFeature8 ν hν (heatGradProbe (D * r) g)
            (heatGradProbe_admissible (mul_pos hD hr) g) ((t : ℝ) - r))
        else 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      exact hHeatGradEq (t : ℝ) r hr
    refine ⟨hBase.1.congr hAe.symm, ?_⟩
    rw [integral_congr_ae hAe, hBase.2]
  have hR_lin := velHeatCommonResponse_hasLaw_linearComb hD hν hg hT₀
  obtain ⟨hR_GP, _, _⟩ :=
    isGaussianProcess_centered_and_cov_of_linearComb gaussSeqLaw hD hν hg R hR_lin
  have hR0 : ∀ᵐ ω ∂gaussSeqLaw, R ω ⟨0, ⟨le_rfl, hT₀.le⟩⟩ = 0 := by
    obtain ⟨v0, hv0, hL0⟩ := hR_lin 1 (fun _ => ⟨0, ⟨le_rfl, hT₀.le⟩⟩) (fun _ => 1)
    simp only [Fin.sum_univ_one, one_mul] at hv0 hL0
    have hDiag := (bulk_two_time_parabolic_covariance_scaling_proof D ν g hD hν hg).2.1 0 le_rfl
    have hv0_zero : v0 = 0 := by ext; rw [hv0, hDiag, Real.sqrt_zero, mul_zero]; rfl
    rw [hv0_zero, gaussianReal_zero_var] at hL0
    exact hL0.ae_eq_of_dirac
  refine ⟨U, U_phys, R, Θ_eq, Θ_ex, X_path, ?_, ?_, ?_, ?_, ?_, ?_, hR_GP, hR_lin, hR0, ?_, ?_, ?_, ?_, ?_⟩
  -- (1) Every finite linear combination S is iso8 V for some V
  · intro nU nP nEq nEx nR cU wU sU cP AP wP sP cEq AEq φEq tEq cEx AEx φEx tEx cR tR
    dsimp only
    let V : BulkVelL2 :=
      (∑ i : Fin nU, cU i • uFeat (wU i) (sU i)) +
      (∑ i : Fin nP, cP i • uPhysFeat (AP i) (wP i) (sP i)) +
      (∑ i : Fin nEq, cEq i • eqFeat (AEq i) (φEq i) (tEq i)) +
      (∑ i : Fin nEx, cEx i • exFeat (AEx i) (φEx i) (tEx i)) +
      (∑ i : Fin nR, cR i • respFeature8 D ν g hD hν hg (tR i : ℝ))
    have hSeq : (∑ i : Fin nU, cU i • U (wU i) (sU i)) +
        (∑ i : Fin nP, cP i • U_phys (AP i) (wP i) (sP i)) +
        (∑ i : Fin nEq, cEq i • Θ_eq (AEq i) (φEq i) (tEq i)) +
        (∑ i : Fin nEx, cEx i • Θ_ex (AEx i) (φEx i) (tEx i)) +
        (∑ i : Fin nR, cR i • (∫ r in Set.Ioo (0 : ℝ) (tR i : ℝ),
          U (fun x α => heatKernel3D (D * r) x * g α) ((tR i : ℝ) - r))) = iso8 V := by
      simp_rw [(hHeatGradInt _).2]
      dsimp only [V, U, U_phys, Θ_eq, Θ_ex]
      simp only [map_add, map_sum, map_smul]
    rw [hSeq]
    have hVarEq : (⟨‖iso8 V‖ ^ 2, sq_nonneg _⟩ : NNReal) =
        NNReal.mk (∑ r : Fin 8, ‖V r‖ ^ 2) (Finset.sum_nonneg fun _ _ => sq_nonneg _) := by
      ext; exact iso8_norm_sq V
    rw [hVarEq]
    exact iso8_hasLaw V
  -- (2a) Covariance of the stationary velocity
  · intro w₁ w₂ hw₁ hw₂ t s
    dsimp [U, uFeat]
    rw [dite_eq_left hw₁, dite_eq_left hw₂, iso8_inner, velFeature8_inner]
  -- (2b) U_phys 1 = U
  · intro w s
    dsimp [U_phys, U, uPhysFeat, uFeat]
    by_cases hw : AdmissibleVecProbe w
    · rw [dite_eq_left ⟨one_pos, hw⟩, dite_eq_left hw, velFeature8Phys_one]
    · rw [dite_eq_right (fun h => hw h.2), dite_eq_right hw]
  -- (2c) Covariance of U_phys
  · intro A hA w₁ w₂ hw₁ hw₂ t s
    dsimp [U_phys, uPhysFeat]
    rw [dite_eq_left ⟨hA, hw₁⟩, dite_eq_left ⟨hA, hw₂⟩, iso8_inner, velFeature8Phys_inner]
  -- (2d) The velocity vanishes on gradient tests
  · intro w hw hLong
    refine ⟨fun s => ?_, fun A hA s => ?_⟩
    · dsimp [U, uFeat]; rw [dite_eq_left hw]
      have h0 := velFeature8Phys_eq_zero_of_longitudinal hν w hw hLong one_pos s
      change iso8 (velFeature8Phys ν hν w hw 1 one_pos s) = 0
      rw [h0, map_zero]
    · dsimp [U_phys, uPhysFeat]; rw [dite_eq_left ⟨hA, hw⟩,
        velFeature8Phys_eq_zero_of_longitudinal hν w hw hLong hA s, map_zero]
  -- (3a) AEMeasurable R
  · intro _ _
    exact velHeatCommonResponse_aemeasurable hD hν hg hT₀
  -- (3b) Bochner integral R_t = +∫_0^t U(p_{Dr} g, t - r) dr
  · intro t
    refine ⟨(hHeatGradInt t).1, ?_⟩
    rw [(hHeatGradInt t).2]
    exact (velHeatCommonResponse_ae_eq_iso8 hD hν hg hT₀ t).symm
  -- (3c) Covariance of R and U, which is zero at t = 0
  · intro w hw t s
    have hCov : ∀ u : Set.Icc (0 : ℝ) T₀,
        Integrable (fun ω => R ω u * (U w s : (ℕ → ℝ) → ℝ) ω) gaussSeqLaw ∧
        (∫ ω, R ω u * (U w s : (ℕ → ℝ) → ℝ) ω ∂gaussSeqLaw) = velRespCrossCov D ν g w (u : ℝ) s := by
      intro u
      have hAe : (fun ω => R ω u * (U w s : (ℕ → ℝ) → ℝ) ω) =ᵐ[gaussSeqLaw]
          fun ω => ((iso8 (respFeature8 D ν g hD hν hg (u : ℝ)) : Lp ℝ 2 gaussSeqLaw) : (ℕ → ℝ) → ℝ) ω *
            ((U w s : Lp ℝ 2 gaussSeqLaw) : (ℕ → ℝ) → ℝ) ω := by
        filter_upwards [velHeatCommonResponse_ae_eq_iso8 hD hν hg hT₀ u] with ω hω
        rw [hω]
      have hIntLp : Integrable (fun ω =>
          ((iso8 (respFeature8 D ν g hD hν hg (u : ℝ)) : Lp ℝ 2 gaussSeqLaw) : (ℕ → ℝ) → ℝ) ω *
          ((U w s : Lp ℝ 2 gaussSeqLaw) : (ℕ → ℝ) → ℝ) ω) gaussSeqLaw :=
        (Lp.memLp _).integrable_mul (Lp.memLp _)
      refine ⟨hIntLp.congr hAe.symm, ?_⟩
      rw [integral_congr_ae hAe]
      have hInner : (∫ ω, ((iso8 (respFeature8 D ν g hD hν hg (u : ℝ)) : Lp ℝ 2 gaussSeqLaw) : (ℕ → ℝ) → ℝ) ω *
            ((U w s : Lp ℝ 2 gaussSeqLaw) : (ℕ → ℝ) → ℝ) ω ∂gaussSeqLaw) =
          inner ℝ (iso8 (respFeature8 D ν g hD hν hg (u : ℝ))) (U w s) := by
        rw [L2.inner_def]
        refine integral_congr_ae (ae_of_all _ fun ω => by dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm])
      rw [hInner]
      dsimp [U, uFeat]
      rw [dite_eq_left hw, iso8_inner, respFeature8_vel_inner hD hν hg w hw u.2.1 s]
    have h0 : velRespCrossCov D ν g w 0 s = 0 := by
      unfold velRespCrossCov integral3D
      simp [velRespKernel_zero_left]
    exact ⟨(hCov t).1, (hCov t).2, (hCov ⟨0, ⟨le_rfl, hT₀.le⟩⟩).2.trans h0⟩
  -- (3d) This covariance is positive for w = p_b g
  · intro b hb t ht s
    have hAe : (fun ω => R ω t * (U (fun x α => heatKernel3D b x * g α) s : (ℕ → ℝ) → ℝ) ω) =ᵐ[gaussSeqLaw]
        fun ω => ((iso8 (respFeature8 D ν g hD hν hg (t : ℝ)) : Lp ℝ 2 gaussSeqLaw) : (ℕ → ℝ) → ℝ) ω *
          ((U (heatGradProbe b g) s : Lp ℝ 2 gaussSeqLaw) : (ℕ → ℝ) → ℝ) ω := by
      filter_upwards [velHeatCommonResponse_ae_eq_iso8 hD hν hg hT₀ t] with ω hω
      rw [hω]; rfl
    rw [integral_congr_ae hAe]
    have hInner : (∫ ω, ((iso8 (respFeature8 D ν g hD hν hg (t : ℝ)) : Lp ℝ 2 gaussSeqLaw) : (ℕ → ℝ) → ℝ) ω *
          ((U (heatGradProbe b g) s : Lp ℝ 2 gaussSeqLaw) : (ℕ → ℝ) → ℝ) ω ∂gaussSeqLaw) =
        inner ℝ (iso8 (respFeature8 D ν g hD hν hg (t : ℝ))) (U (heatGradProbe b g) s) := by
      rw [L2.inner_def]
      refine integral_congr_ae (ae_of_all _ fun ω => by dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm])
    rw [hInner]
    dsimp [U, uFeat]
    rw [dite_eq_left (heatGradProbe_admissible hb g), iso8_inner,
      respFeature8_vel_inner hD hν hg (heatGradProbe b g) (heatGradProbe_admissible hb g) t.2.1 s]
    exact velRespCrossCov_heatKernel_pos hD hν hb ht hg s
  -- (4) Θ_eq and Θ_ex = -∫_0^t U((p_{Dr} * φ_A) g, t - r) dr, and their covariances
  · intro A hA φ ψ hφ hψ w hw t s u
    have hEqAt : ∀ τ : ℝ, Θ_eq A φ τ = iso8 (tempEqFeature8 D hD φ hφ.1 hφ.2.1 A hA τ) := fun τ => by
      dsimp [Θ_eq, eqFeat]; rw [dite_eq_left ⟨hA, hφ⟩]
    have hExAt : ∀ τ : ℝ, Θ_ex A φ τ = iso8 (tempExFeature8 D ν g hD hν hg φ hφ.1 A τ) := fun τ => by
      dsimp [Θ_ex, exFeat]; rw [dite_eq_left hφ]
    have hEqPsi : Θ_eq A ψ (s : ℝ) = iso8 (tempEqFeature8 D hD ψ hψ.1 hψ.2.1 A hA (s : ℝ)) := by
      dsimp [Θ_eq, eqFeat]; rw [dite_eq_left ⟨hA, hψ⟩]
    have hExPsi : Θ_ex A ψ (s : ℝ) = iso8 (tempExFeature8 D ν g hD hν hg ψ hψ.1 A (s : ℝ)) := by
      dsimp [Θ_ex, exFeat]; rw [dite_eq_left hψ]
    have hU : U w u = iso8 (velFeature8 ν hν w hw u) := by
      dsimp [U, uFeat]; rw [dite_eq_left hw]
    have hUphys : U_phys A w u = iso8 (velFeature8Phys ν hν w hw A hA u) := by
      dsimp [U_phys, uPhysFeat]; rw [dite_eq_left ⟨hA, hw⟩]
    have hHeatConvAe : (fun r : ℝ =>
        U (fun x α => heatConv3D (D * r) (phiRescaled3D A φ) x * g α) ((t : ℝ) - r))
        =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) (t : ℝ))]
        fun r => if hr : 0 < r then
          iso8 (velFeature8 ν hν (heatConvProbe (D * r) A φ g)
            (heatConvProbe_admissible (mul_pos hD hr) hA φ hφ.1 g) ((t : ℝ) - r))
        else 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      rw [dite_eq_left hr.1]
      dsimp only [U, uFeat]
      change iso8 (if hw : AdmissibleVecProbe (heatConvProbe (D * r) A φ g) then
        velFeature8 ν hν (heatConvProbe (D * r) A φ g) hw ((t : ℝ) - r) else 0) = _
      rw [dite_eq_left (heatConvProbe_admissible (mul_pos hD hr.1) hA φ hφ.1 g)]
    have hConvBoch := iso8_vel_heatConv_integral_eq_neg_tempEx hD hν hg hA φ hφ.1 t.2.1
    refine ⟨?_, ?_, ?_, hConvBoch.1.congr hHeatConvAe.symm, ?_, ?_, ?_, ?_⟩
    · rw [hEqAt (t : ℝ), hU, iso8_inner]
      exact tempEqFeature8_orthog_velPhys hD hν φ hφ.1 hφ.2.1 w hw hA one_pos (t : ℝ) u
    · rw [hEqAt (t : ℝ), hUphys, iso8_inner]
      exact tempEqFeature8_orthog_velPhys hD hν φ hφ.1 hφ.2.1 w hw hA hA (t : ℝ) u
    · rw [hEqAt (t : ℝ), hExPsi, iso8_inner]
      exact tempEqFeature8_orthog_tempEx hD hν hg φ ψ hφ.1 hψ.1 hφ.2.1 hA (t : ℝ) (s : ℝ)
    · rw [hExAt (t : ℝ), integral_congr_ae hHeatConvAe, hConvBoch.2]
    · rw [hEqAt (t : ℝ), hExAt (t : ℝ), hUphys, inner_add_left, iso8_inner, iso8_inner,
        tempEqFeature8_orthog_velPhys hD hν φ hφ.1 hφ.2.1 w hw hA hA (t : ℝ) u, zero_add,
        tempExFeature8_velPhys_inner hD hν hg φ hφ.1 w hw hA t.2.1 u]
    · rw [hEqAt 0, hExAt 0, hUphys, inner_add_left, iso8_inner, iso8_inner,
        tempEqFeature8_orthog_velPhys hD hν φ hφ.1 hφ.2.1 w hw hA hA 0 u, zero_add,
        tempExFeature8_velPhys_inner hD hν hg φ hφ.1 w hw hA le_rfl u, mul_zero]
      unfold velTempMixedCrossCov integral3D
      simp [velRespKernel_zero_left]
    · rw [hEqAt (t : ℝ), hExAt (t : ℝ), hEqPsi, hExPsi,
        inner_add_left, inner_add_right, inner_add_right,
        iso8_inner, iso8_inner, iso8_inner, iso8_inner,
        tempEqFeature8_orthog_tempEx hD hν hg φ ψ hφ.1 hψ.1 hφ.2.1 hA (t : ℝ) (s : ℝ)]
      have hOrth2 : (∑ r : Fin 8, inner ℝ (tempExFeature8 D ν g hD hν hg φ hφ.1 A (t : ℝ) r)
          (tempEqFeature8 D hD ψ hψ.1 hψ.2.1 A hA (s : ℝ) r)) = 0 :=
        (Finset.sum_congr rfl fun r _ => real_inner_comm _ _).trans
          (tempEqFeature8_orthog_tempEx (B := A) hD hν hg ψ φ hψ.1 hφ.1 hψ.2.1 hA (s : ℝ) (t : ℝ))
      rw [hOrth2, add_zero, zero_add,
        tempEqFeature8_inner hD φ ψ hφ.1 hψ.1 hφ.2.1 hψ.2.1 hA (t : ℝ) (s : ℝ),
        tempExFeature8_inner hD hν hg φ ψ hφ.1 hψ.1 hA t.2.1 s.2.1, ← mul_add]
  -- (5) Versions with continuous paths, and convergence in distribution for every finite list L
  · intro L hL
    refine ⟨fun A hA => ⟨velHeatParabolicField_aemeasurable hD hν hg hT₀ L hL A, fun j t => ?_⟩,
      velHeatParabolicField_tendstoInDistribution hD hν hg hT₀ L hL⟩
    have hMod := velHeatParabolicField_ae_eq_iso8 hD hν hg hT₀ L hL hA j t
    have hEqAt : Θ_eq A (L.get j) (t : ℝ) =
        iso8 (tempEqFeature8 D hD (L.get j) (hL _ (List.get_mem L j)).1
          (hL _ (List.get_mem L j)).2.1 A hA (t : ℝ)) := by
      dsimp [Θ_eq, eqFeat]; rw [dite_eq_left ⟨hA, hL _ (List.get_mem L j)⟩]
    have hExAt : Θ_ex A (L.get j) (t : ℝ) =
        iso8 (tempExFeature8 D ν g hD hν hg (L.get j) (hL _ (List.get_mem L j)).1 A (t : ℝ)) := by
      dsimp only [Θ_ex, exFeat]; rw [dite_eq_left (hL _ (List.get_mem L j))]
    rw [hEqAt, hExAt]
    exact hMod

end HardSphereFluctuations.Proofs
