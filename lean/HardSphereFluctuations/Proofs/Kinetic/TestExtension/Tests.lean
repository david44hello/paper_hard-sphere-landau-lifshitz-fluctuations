-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Setting
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Geometry.Manifold.SmoothApprox

@[expose] public section

/-!
# Tame tests

Velocity weights, the class `IsTameTest`, its smooth approximation, and its place in the test spaces `E⁰_a`.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.TestExtensionAux

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace
open MeasureTheory Set Filter

/-! ### Velocity weights -/

lemma normSq3_nonneg (v : Vec3) : 0 ≤ normSq3 v := by
  unfold normSq3 dot3
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

lemma norm3_nonneg (v : Vec3) : 0 ≤ norm3 v := Real.sqrt_nonneg _

lemma norm3_sq (v : Vec3) : norm3 v ^ 2 = normSq3 v := Real.sq_sqrt (normSq3_nonneg v)

lemma continuous_normSq3 : Continuous normSq3 := by unfold normSq3 dot3; fun_prop

lemma continuous_norm3 : Continuous norm3 := Real.continuous_sqrt.comp continuous_normSq3

lemma norm_le_norm3 (v : Vec3) : ‖v‖ ≤ norm3 v := by
  refine (pi_norm_le_iff_of_nonneg (norm3_nonneg v)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  refine Real.abs_le_sqrt ?_
  rw [sq]
  exact Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ i)

lemma one_le_weight (v : Vec3) : 1 ≤ 1 + norm3 v := by linarith [norm3_nonneg v]

lemma one_le_weight_cube (v : Vec3) : 1 ≤ (1 + norm3 v) ^ 3 := one_le_pow₀ (one_le_weight v)

lemma weight_sq_le_cube (v : Vec3) : (1 + norm3 v) ^ 2 ≤ (1 + norm3 v) ^ 3 :=
  pow_le_pow_right₀ (one_le_weight v) (by norm_num)

/-- `(1 + |v|)³ ≤ 4 (1 + |v|²)²`. -/
lemma weight_cube_le (v : Vec3) : (1 + norm3 v) ^ 3 ≤ 4 * (1 + normSq3 v) ^ 2 := by
  have h1 : (1 + norm3 v) ^ 3 ≤ (1 + norm3 v) ^ 4 := pow_le_pow_right₀ (one_le_weight v) (by norm_num)
  have h2 : (1 + norm3 v) ^ 2 ≤ 2 * (1 + normSq3 v) := by nlinarith [norm3_sq v, sq_nonneg (norm3 v - 1)]
  calc (1 + norm3 v) ^ 3 ≤ ((1 + norm3 v) ^ 2) ^ 2 := h1.trans_eq (by ring)
    _ ≤ (2 * (1 + normSq3 v)) ^ 2 := by gcongr
    _ = 4 * (1 + normSq3 v) ^ 2 := by ring

/-- The constant in `(1 + |v|)³ ≤ C_a e^{a|v|²}`. -/
noncomputable def cubeConst (a : ℝ) : ℝ := 4 * (1 + 2 / a) ^ 2

lemma cubeConst_nonneg (a : ℝ) : 0 ≤ cubeConst a := by unfold cubeConst; positivity

lemma exp_mul_weight_cube_le {a : ℝ} (ha : 0 < a) (v : Vec3) :
    Real.exp (-(a * normSq3 v)) * (1 + norm3 v) ^ 3 ≤ cubeConst a := by
  have hv := normSq3_nonneg v
  have h1 : 1 + normSq3 v ≤ (1 + 2 / a) * Real.exp (a / 2 * normSq3 v) := by
    have h2 : a / 2 * normSq3 v + 1 ≤ Real.exp (a / 2 * normSq3 v) := Real.add_one_le_exp _
    have h3 : (1 + 2 / a) * (a / 2 * normSq3 v + 1) = 1 + normSq3 v + (a / 2 * normSq3 v + 2 / a) := by
      field_simp; ring
    have h4 : 0 ≤ a / 2 * normSq3 v + 2 / a := by positivity
    calc 1 + normSq3 v ≤ (1 + 2 / a) * (a / 2 * normSq3 v + 1) := by rw [h3]; linarith
      _ ≤ _ := by gcongr
  have h5 : (1 + norm3 v) ^ 3 ≤ cubeConst a * Real.exp (a * normSq3 v) := by
    calc (1 + norm3 v) ^ 3 ≤ 4 * (1 + normSq3 v) ^ 2 := weight_cube_le v
      _ ≤ 4 * ((1 + 2 / a) * Real.exp (a / 2 * normSq3 v)) ^ 2 := by gcongr
      _ = cubeConst a * Real.exp (a * normSq3 v) := by
        rw [mul_pow, ← Real.exp_nat_mul, cubeConst]
        have h6 : ((2 : ℕ) : ℝ) * (a / 2 * normSq3 v) = a * normSq3 v := by push_cast; ring
        rw [h6]; ring
  calc Real.exp (-(a * normSq3 v)) * (1 + norm3 v) ^ 3
      ≤ Real.exp (-(a * normSq3 v)) * (cubeConst a * Real.exp (a * normSq3 v)) := by gcongr
    _ = cubeConst a * (Real.exp (-(a * normSq3 v)) * Real.exp (a * normSq3 v)) := by ring
    _ = cubeConst a := by rw [← Real.exp_add]; simp

/-! ### The class of tame tests -/

/-- The scalar tests of a kinetic observable are tame. -/
lemma observable_tame {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Ψ : Phase → E}
    (hΨ : IsKineticObservable Ψ) (e : E) : IsTameTest fun z => ⟪Ψ z, e⟫_ℝ := by
  refine ⟨hΨ.continuous.inner continuous_const, fun δ hδ => ?_⟩
  obtain ⟨C, hC⟩ := hΨ.growth
  obtain ⟨R, hR⟩ := hΨ.decay e δ hδ
  refine ⟨max R (|C| * ‖e‖ / δ), fun z hz => ?_⟩
  have hw := one_le_weight z.2
  by_cases hx : R < norm3 z.1
  · exact (hR z.1 z.2 hx).trans (by gcongr; norm_num)
  have h1 : ‖z.1‖ ≤ max R (|C| * ‖e‖ / δ) := ((norm_le_norm3 z.1).trans (not_lt.1 hx)).trans (le_max_left _ _)
  have h2 : |C| * ‖e‖ / δ < norm3 z.2 := by
    rw [Prod.norm_def, lt_max_iff] at hz
    exact (le_max_right _ _).trans_lt ((hz.resolve_left (not_lt.2 h1)).trans_le (norm_le_norm3 z.2))
  have h3 : |C| * ‖e‖ ≤ δ * (1 + norm3 z.2) := by
    rw [div_lt_iff₀ hδ] at h2
    nlinarith
  calc |⟪Ψ z, e⟫_ℝ| ≤ ‖Ψ z‖ * ‖e‖ := abs_real_inner_le_norm _ _
    _ ≤ (|C| * (1 + norm3 z.2) ^ 2) * ‖e‖ := by
      gcongr
      exact (hC z.1 z.2).trans (by gcongr; exact le_abs_self C)
    _ = (|C| * ‖e‖) * (1 + norm3 z.2) ^ 2 := by ring
    _ ≤ (δ * (1 + norm3 z.2)) * (1 + norm3 z.2) ^ 2 := by gcongr
    _ = δ * (1 + norm3 z.2) ^ 3 := by ring

lemma tame_sub {q q' : Phase → ℝ} (hq : IsTameTest q) (hq' : IsTameTest q') : IsTameTest (q - q') := by
  refine ⟨hq.continuous.sub hq'.continuous, fun δ hδ => ?_⟩
  obtain ⟨R, hR⟩ := hq.decay (δ / 2) (half_pos hδ)
  obtain ⟨R', hR'⟩ := hq'.decay (δ / 2) (half_pos hδ)
  refine ⟨max R R', fun z hz => ?_⟩
  have h1 := hR z ((le_max_left _ _).trans_lt hz)
  have h2 := hR' z ((le_max_right _ _).trans_lt hz)
  calc |(q - q') z| ≤ |q z| + |q' z| := abs_sub _ _
    _ ≤ δ * (1 + norm3 z.2) ^ 3 := by linarith

/-- A continuous function with compact support is tame. -/
lemma tame_of_hasCompactSupport {g : Phase → ℝ} (hg : Continuous g) (hs : HasCompactSupport g) :
    IsTameTest g := by
  refine ⟨hg, fun δ hδ => ?_⟩
  obtain ⟨R, hR⟩ := hs.isCompact.isBounded.subset_closedBall 0
  refine ⟨R, fun z hz => ?_⟩
  have h0 : g z = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun hmem => ?_
    have := hR hmem
    rw [mem_closedBall_zero_iff] at this
    exact absurd hz (not_lt.2 this)
  have := one_le_weight_cube z.2
  rw [h0, abs_zero]
  positivity

/-- A tame test has cubic velocity growth. -/
lemma tame_bound {q : Phase → ℝ} (hq : IsTameTest q) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z, |q z| ≤ K * (1 + norm3 z.2) ^ 3 := by
  obtain ⟨R, hR⟩ := hq.decay 1 one_pos
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Phase) R).exists_bound_of_continuousOn hq.continuous.continuousOn
  refine ⟨1 + |M|, by positivity, fun z => ?_⟩
  have hw := one_le_weight_cube z.2
  have hM0 := abs_nonneg M
  by_cases hz : R < ‖z‖
  · refine (hR z hz).trans ?_
    gcongr
    linarith
  · have h1 : |q z| ≤ M := by simpa using hM z (mem_closedBall_zero_iff.2 (not_lt.1 hz))
    nlinarith [le_abs_self M]

/-! ### Smooth approximation -/

/-- A continuous cutoff: one on the ball of radius `R`, zero outside the ball of radius `R + 1`. -/
noncomputable def ballCutoff (R : ℝ) (z : Phase) : ℝ := max 0 (min 1 (R + 1 - ‖z‖))

lemma continuous_ballCutoff (R : ℝ) : Continuous (ballCutoff R) := by unfold ballCutoff; fun_prop

lemma ballCutoff_mem (R : ℝ) (z : Phase) : ballCutoff R z ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma ballCutoff_eq_one {R : ℝ} {z : Phase} (hz : ‖z‖ ≤ R) : ballCutoff R z = 1 := by
  unfold ballCutoff
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

lemma ballCutoff_eq_zero {R : ℝ} {z : Phase} (hz : R + 1 < ‖z‖) : ballCutoff R z = 0 := by
  unfold ballCutoff
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

lemma hasCompactSupport_cutoff_mul (R : ℝ) (q : Phase → ℝ) :
    HasCompactSupport fun z => ballCutoff R z * q z := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Phase) (R + 1)) fun z hz => ?_
  rw [mem_closedBall_zero_iff, not_le] at hz
  rw [ballCutoff_eq_zero hz, zero_mul]

open scoped ContDiff in
lemma tame_exists_approx {q : Phase → ℝ} (hq : IsTameTest q) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : Phase → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ ∀ z, |q z - g z| ≤ δ * (1 + norm3 z.2) ^ 3 := by
  obtain ⟨R, hR⟩ := hq.decay (δ / 2) (half_pos hδ)
  have hc : Continuous fun z => ballCutoff R z * q z := (continuous_ballCutoff R).mul hq.continuous
  obtain ⟨g, hg, happ, hsupp⟩ := hc.exists_contDiff_approx ⊤ (ε := fun _ => δ / 2) continuous_const
    fun _ => half_pos hδ
  refine ⟨g, hg, (hasCompactSupport_cutoff_mul R q).mono hsupp, fun z => ?_⟩
  have hw := one_le_weight_cube z.2
  have h1 : |ballCutoff R z * q z - g z| ≤ δ / 2 := by
    have := (happ z).le
    rwa [dist_comm, Real.dist_eq] at this
  have h2 : |q z - ballCutoff R z * q z| ≤ δ / 2 * (1 + norm3 z.2) ^ 3 := by
    by_cases hz : R < ‖z‖
    · have hmem := ballCutoff_mem R z
      have h3 : |1 - ballCutoff R z| ≤ 1 := abs_le.2 ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
      calc |q z - ballCutoff R z * q z| = |1 - ballCutoff R z| * |q z| := by rw [← abs_mul]; ring_nf
        _ ≤ 1 * |q z| := by gcongr
        _ ≤ _ := by rw [one_mul]; exact hR z hz
    · rw [ballCutoff_eq_one (not_lt.1 hz), one_mul, sub_self, abs_zero]
      positivity
  calc |q z - g z| ≤ |q z - ballCutoff R z * q z| + |ballCutoff R z * q z - g z| := abs_sub_le _ _ _
    _ ≤ δ / 2 * (1 + norm3 z.2) ^ 3 + δ / 2 * (1 + norm3 z.2) ^ 3 := by
      refine add_le_add h2 (h1.trans ?_)
      nlinarith
    _ = δ * (1 + norm3 z.2) ^ 3 := by ring

/-! ### Tame tests in the spaces `E⁰_a` -/

lemma exp_mul_abs_le {a : ℝ} (ha : 0 < a) {δ y : ℝ} (hδ : 0 ≤ δ) {v : Vec3} (h : |y| ≤ δ * (1 + norm3 v) ^ 3) :
    Real.exp (-(a * normSq3 v)) * |y| ≤ δ * cubeConst a :=
  calc Real.exp (-(a * normSq3 v)) * |y| ≤ Real.exp (-(a * normSq3 v)) * (δ * (1 + norm3 v) ^ 3) := by gcongr
    _ = δ * (Real.exp (-(a * normSq3 v)) * (1 + norm3 v) ^ 3) := by ring
    _ ≤ δ * cubeConst a := by gcongr; exact exp_mul_weight_cube_le ha v

/-- A tame test lies in `E⁰_a` for every `a > 0`. -/
lemma tame_isGrowthTest {a : ℝ} (ha : 0 < a) {q : Phase → ℝ} (hq : IsTameTest q) : IsGrowthTest a q := by
  refine ⟨hq.continuous, Metric.tendsto_nhds.2 fun η hη => ?_⟩
  have hK := cubeConst_nonneg a
  obtain ⟨R, hR⟩ := hq.decay (η / (cubeConst a + 1)) (by positivity)
  filter_upwards [(tendsto_norm_cocompact_atTop (E := Phase)).eventually_gt_atTop R] with z hz
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine (exp_mul_abs_le ha (by positivity) (hR z hz)).trans_lt ?_
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  nlinarith

lemma growthNorm_nonneg (a : ℝ) (h : Phase → ℝ) : 0 ≤ growthNorm a h :=
  Real.iSup_nonneg fun _ => by positivity

lemma growthNorm_le {a : ℝ} (ha : 0 < a) {δ : ℝ} (hδ : 0 ≤ δ) {h : Phase → ℝ}
    (hh : ∀ z, |h z| ≤ δ * (1 + norm3 z.2) ^ 3) : growthNorm a h ≤ δ * cubeConst a :=
  ciSup_le fun z => exp_mul_abs_le ha hδ (hh z)

end HardSphereFluctuations.Proofs.Kinetic.TestExtensionAux
