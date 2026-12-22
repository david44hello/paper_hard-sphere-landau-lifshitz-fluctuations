-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Background.Setting
import HardSphereFluctuations.Lemma62.H2_Basic
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Rapidly decreasing velocity profiles and paths in `Y`

A product `φ(v) c(t)` with `φ` continuous and rapidly decreasing and `c` a continuous curve in `H` is a
continuous path in `Y`. Paths in `Y` are stable under finite sums.
-/

namespace HardSphereFluctuations.Proofs.Background.ApproximateAux

open scoped BigOperators ZeroAtInfty
open MeasureTheory Set Filter

/-! ### The weight -/

lemma normSq3_nonneg (v : Vec3) : 0 ≤ normSq3 v := by
  unfold normSq3 dot3
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

lemma weightM_sq (v : Vec3) : weightM v ^ 2 = 1 + normSq3 v :=
  Real.sq_sqrt (by linarith [normSq3_nonneg v])

lemma continuous_normSq3 : Continuous normSq3 := by unfold normSq3 dot3; fun_prop

lemma continuous_weightM : Continuous weightM :=
  Real.continuous_sqrt.comp (continuous_const.add continuous_normSq3)

lemma continuous_maxwellian : Continuous unitMaxwellian :=
  continuous_const.mul (Real.continuous_exp.comp ((continuous_normSq3.neg).div_const 2))

lemma abs_coord_le_weightM (v : Vec3) (i : Fin 3) : |v i| ≤ weightM v := by
  refine Real.abs_le_sqrt ?_
  have h : v i * v i ≤ normSq3 v :=
    Finset.single_le_sum (f := fun i => v i * v i) (fun i _ => mul_self_nonneg (v i)) (Finset.mem_univ i)
  nlinarith

lemma norm_le_weightM (v : Vec3) : ‖v‖ ≤ weightM v :=
  (pi_norm_le_iff_of_nonneg (weightM_pos v).le).mpr fun i => abs_coord_le_weightM v i

lemma tendsto_weightM : Tendsto weightM (cocompact Vec3) atTop :=
  tendsto_atTop_mono norm_le_weightM (tendsto_norm_cocompact_atTop (E := Vec3))

lemma integrable_weightM_inv : Integrable (fun v : Vec3 => (weightM v ^ 4)⁻¹) := by
  have h := integrable_one_add_norm (E := Vec3) (μ := volume) (r := 4) (by simp; norm_num)
  refine (h.const_mul (2 ^ 4)).mono' ?_ (Eventually.of_forall fun v => ?_)
  · exact ((continuous_weightM.pow 4).inv₀ fun v => (pow_pos (weightM_pos v) 4).ne').aestronglyMeasurable
  · have h1 : 1 + ‖v‖ ≤ 2 * weightM v := by linarith [one_le_weightM v, norm_le_weightM v]
    have h0 : 0 < 1 + ‖v‖ := by positivity
    have hm := weightM_pos v
    rw [Real.norm_of_nonneg (by positivity), show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg h0.le, Real.rpow_natCast]
    have h2 := pow_le_pow_left₀ h0.le h1 4
    rw [mul_pow] at h2
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
    linarith

/-! ### Profiles of polynomial growth and rapid decay -/

/-- `p` is continuous and `|p| ≤ C mⁿ` for some `C`, `n`. -/
structure PolyGrowth (p : Vec3 → ℝ) : Prop where
  continuous : Continuous p
  bound : ∃ (C : ℝ) (n : ℕ), ∀ v, |p v| ≤ C * weightM v ^ n

/-- `φ` is continuous and `mⁿ |φ|` is bounded for every `n`. -/
structure RapidDecay (φ : Vec3 → ℝ) : Prop where
  continuous : Continuous φ
  bound : ∀ n : ℕ, ∃ C : ℝ, ∀ v, weightM v ^ n * |φ v| ≤ C

lemma PolyGrowth.mul {p q : Vec3 → ℝ} (hp : PolyGrowth p) (hq : PolyGrowth q) :
    PolyGrowth (fun v => p v * q v) := by
  obtain ⟨C, n, h⟩ := hp.bound
  obtain ⟨C', n', h'⟩ := hq.bound
  refine ⟨hp.continuous.mul hq.continuous, C * C', n + n', fun v => ?_⟩
  rw [abs_mul]
  calc |p v| * |q v| ≤ (C * weightM v ^ n) * (C' * weightM v ^ n') :=
        mul_le_mul (h v) (h' v) (abs_nonneg _) ((abs_nonneg _).trans (h v))
    _ = C * C' * weightM v ^ (n + n') := by ring

lemma polyGrowth_const (c : ℝ) : PolyGrowth (fun _ => c) :=
  ⟨continuous_const, |c|, 0, fun v => by simp⟩

lemma polyGrowth_coord (i : Fin 3) : PolyGrowth (fun v => v i) :=
  ⟨continuous_apply i, 1, 1, fun v => by simpa using abs_coord_le_weightM v i⟩

lemma continuous_energyMode : Continuous energyMode :=
  (continuous_normSq3.sub continuous_const).div_const 2

lemma polyGrowth_energyMode : PolyGrowth energyMode := by
  refine ⟨continuous_energyMode, 3, 2, fun v => ?_⟩
  have h0 := normSq3_nonneg v
  rw [weightM_sq, abs_le]
  unfold energyMode
  constructor <;> linarith

lemma RapidDecay.mul_poly {p φ : Vec3 → ℝ} (hp : PolyGrowth p) (hφ : RapidDecay φ) :
    RapidDecay (fun v => p v * φ v) := by
  obtain ⟨C, k, h⟩ := hp.bound
  refine ⟨hp.continuous.mul hφ.continuous, fun n => ?_⟩
  obtain ⟨C', h'⟩ := hφ.bound (n + k)
  have hC : 0 ≤ C := by
    have h1 := (abs_nonneg _).trans (h 0)
    exact nonneg_of_mul_nonneg_left h1 (pow_pos (weightM_pos 0) k)
  refine ⟨C * C', fun v => ?_⟩
  have hm := weightM_pos v
  rw [abs_mul]
  calc weightM v ^ n * (|p v| * |φ v|) ≤ weightM v ^ n * ((C * weightM v ^ k) * |φ v|) := by
        gcongr; exact h v
    _ = C * (weightM v ^ (n + k) * |φ v|) := by ring
    _ ≤ C * C' := by gcongr; exact h' v

lemma RapidDecay.integrable {φ : Vec3 → ℝ} (hφ : RapidDecay φ) : Integrable φ := by
  obtain ⟨C, h⟩ := hφ.bound 4
  refine (integrable_weightM_inv.const_mul C).mono' hφ.continuous.aestronglyMeasurable
    (Eventually.of_forall fun v => ?_)
  rw [Real.norm_eq_abs, ← div_eq_mul_inv, le_div_iff₀ (pow_pos (weightM_pos v) 4), mul_comm]
  exact h v

lemma RapidDecay.bounded {φ : Vec3 → ℝ} (hφ : RapidDecay φ) : ∃ C : ℝ, ∀ v, |φ v| ≤ C := by
  obtain ⟨C, h⟩ := hφ.bound 0
  exact ⟨C, fun v => by simpa using h v⟩

/-- `√M` decreases rapidly. -/
lemma rapidDecay_sqrtM : RapidDecay (fun v => Real.sqrt (unitMaxwellian v)) := by
  refine ⟨Real.continuous_sqrt.comp continuous_maxwellian, fun n => ?_⟩
  obtain ⟨C, _, h⟩ := HardSphereFluctuations.Lemma62.H2.one_add_pow_le_exp n (show (0 : ℝ) < 1 / 4 by norm_num)
  refine ⟨C, fun v => ?_⟩
  have h0 := normSq3_nonneg v
  have h1 : weightM v ≤ 1 + normSq3 v := by
    rw [← weightM_sq]; nlinarith [one_le_weightM v]
  have h2 : Real.sqrt (unitMaxwellian v) ≤ Real.exp (-(1 / 4 * normSq3 v)) :=
    HardSphereFluctuations.Lemma62.H2.hM_le_exp v
  have hm := weightM_pos v
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  calc weightM v ^ n * Real.sqrt (unitMaxwellian v)
      ≤ (1 + normSq3 v) ^ n * Real.exp (-(1 / 4 * normSq3 v)) := by gcongr
    _ ≤ C * Real.exp (1 / 4 * normSq3 v) * Real.exp (-(1 / 4 * normSq3 v)) := by
        gcongr; exact h _ h0
    _ = C := by rw [mul_assoc, ← Real.exp_add]; simp

/-! ### Paths in `Y` -/

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : ℝ}

/-- `f(t, v)` is a continuous path in `Y` on `[0, T]`. -/
def PathY (T : ℝ) (f : ℝ → Vec3 → H) : Prop :=
  ∃ F : ℝ → VelY H, ContinuousOn F (Icc 0 T) ∧ ∀ t ∈ Icc 0 T, ∀ v : Vec3, velFn (F t) v = f t v

lemma tendsto_weight_smul {φ : Vec3 → ℝ} {C : ℝ} (hC : ∀ v, weightM v ^ 5 * |φ v| ≤ C) (x : H) :
    Tendsto (fun v => (weightM v ^ 4 * φ v) • x) (cocompact Vec3) (nhds 0) := by
  have h1 : Tendsto (fun v => C * ‖x‖ * (weightM v)⁻¹) (cocompact Vec3) (nhds 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_weightM).const_mul (C * ‖x‖)
  refine squeeze_zero_norm (fun v => ?_) h1
  have hm := weightM_pos v
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hm 4), ← div_eq_mul_inv, le_div_iff₀ hm]
  calc weightM v ^ 4 * |φ v| * ‖x‖ * weightM v = weightM v ^ 5 * |φ v| * ‖x‖ := by ring
    _ ≤ C * ‖x‖ := mul_le_mul_of_nonneg_right (hC v) (norm_nonneg x)

/-- `x ↦ φ x` as a bounded linear map from `H` to `Y`. -/
noncomputable def smulY {φ : Vec3 → ℝ} (hφ : Continuous φ) {C : ℝ}
    (hC : ∀ v, weightM v ^ 5 * |φ v| ≤ C) : H →L[ℝ] VelY H :=
  LinearMap.mkContinuous
    { toFun := fun x => VelY.mk (fun v => (weightM v ^ 4 * φ v) • x)
        (((continuous_weightM.pow 4).mul hφ).smul continuous_const) (tendsto_weight_smul hC x)
      map_add' := fun x y => DFunLike.ext _ _ fun v => by simp [smul_add]
      map_smul' := fun c x => DFunLike.ext _ _ fun v => by simp [smul_comm c] } C fun x => by
    have hm := weightM_pos
    have hC0 : 0 ≤ C := le_trans (mul_nonneg (pow_pos (hm 0) 5).le (abs_nonneg _)) (hC 0)
    refine (VelY.norm_le (mul_nonneg hC0 (norm_nonneg x))).mpr fun v => ?_
    change ‖(weightM v ^ 4 * φ v) • x‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos (hm v) 4)]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (hC v)) (norm_nonneg x)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_weightM v) (by norm_num)) (abs_nonneg _)

lemma velFn_smulY {φ : Vec3 → ℝ} (hφ : Continuous φ) {C : ℝ} (hC : ∀ v, weightM v ^ 5 * |φ v| ≤ C)
    (x : H) (v : Vec3) : velFn (smulY hφ hC x) v = φ v • x := by
  change (weightM v ^ 4)⁻¹ • ((weightM v ^ 4 * φ v) • x) = _
  rw [mul_smul, inv_smul_smul₀ (pow_pos (weightM_pos v) 4).ne']

lemma path_smul_of_bound {φ : Vec3 → ℝ} (hφ : Continuous φ) {C : ℝ}
    (hC : ∀ v, weightM v ^ 5 * |φ v| ≤ C) {c : ℝ → H} (hc : ContinuousOn c (Icc 0 T)) :
    PathY T (fun t v => φ v • c t) :=
  ⟨fun t => smulY hφ hC (c t), (smulY hφ hC).continuous.comp_continuousOn hc,
    fun t _ v => velFn_smulY hφ hC (c t) v⟩

lemma path_smul {φ : Vec3 → ℝ} (hφ : RapidDecay φ) {c : ℝ → H} (hc : ContinuousOn c (Icc 0 T)) :
    PathY T (fun t v => φ v • c t) := by
  obtain ⟨C, hC⟩ := hφ.bound 5
  exact path_smul_of_bound hφ.continuous hC hc

lemma PathY.add {f g : ℝ → Vec3 → H} (hf : PathY T f) (hg : PathY T g) :
    PathY T (fun t v => f t v + g t v) := by
  obtain ⟨F, hF, hF'⟩ := hf
  obtain ⟨G, hG, hG'⟩ := hg
  exact ⟨fun t => F t + G t, hF.add hG, fun t ht v => by rw [velFn_add, hF' t ht, hG' t ht]⟩

lemma PathY.sub {f g : ℝ → Vec3 → H} (hf : PathY T f) (hg : PathY T g) :
    PathY T (fun t v => f t v - g t v) := by
  obtain ⟨F, hF, hF'⟩ := hf
  obtain ⟨G, hG, hG'⟩ := hg
  exact ⟨fun t => F t - G t, hF.sub hG, fun t ht v => by rw [velFn_sub, hF' t ht, hG' t ht]⟩

lemma PathY.congr {f g : ℝ → Vec3 → H} (hf : PathY T f) (h : ∀ t ∈ Icc 0 T, ∀ v, g t v = f t v) :
    PathY T g := by
  obtain ⟨F, hF, hF'⟩ := hf
  exact ⟨F, hF, fun t ht v => by rw [hF' t ht, h t ht]⟩

lemma path_sum {ι : Type} (s : Finset ι) {f : ι → ℝ → Vec3 → H} (h : ∀ i, PathY T (f i)) :
    PathY T (fun t v => ∑ i ∈ s, f i t v) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0, continuousOn_const, fun t _ v => ?_⟩
    have h0 := velFn_smul (0 : ℝ) (0 : VelY H) v
    simpa using h0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a).add ih

end HardSphereFluctuations.Proofs.Background.ApproximateAux
