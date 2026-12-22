-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Background.Setting
import HardSphereFluctuations.Lemma62.H2_Basic
import HardSphereFluctuations.Lemma62.H2_LinBoltz
import HardSphereFluctuations.Proofs.CarlemanAndSpeed
import HardSphereFluctuations.Proofs.CarlemanCollisionIdentity
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Topology.UniformSpace.UniformApproximation

@[expose] public section

/-!
# Continuity of `λ` and of `𝒦 u` for `u ∈ L²(dv)`

For `u ∈ C_c` the integral `∫ k(v, v + z) u(v + z) dz` is continuous by dominated convergence. The rows of the
kernel are bounded in `L²`, uniformly in `v`, so `𝒦 u` is a uniform limit of such functions.
-/

namespace HardSphereFluctuations.Proofs.Background.FluxCorrectorsAux

open scoped BigOperators Topology Uniformity
open MeasureTheory Set Filter HardSphereFluctuations.Lemma62.H2

lemma normSq3_sub_le (v w : Vec3) : normSq3 (sub3 v w) ≤ 2 * (1 + normSq3 v) * (1 + normSq3 w) := by
  have h0 := mul_nonneg (normSq3_nn v) (normSq3_nn w)
  simp only [normSq3_eq, sub3] at h0 ⊢
  nlinarith [sq_nonneg (v 0 + w 0), sq_nonneg (v 1 + w 1), sq_nonneg (v 2 + w 2)]

lemma norm3_le_one_add (v : Vec3) : norm3 v ≤ 1 + normSq3 v := by
  have h := norm3_sq_eq v
  nlinarith [norm3_nn v, sq_nonneg (norm3 v - 1)]

lemma continuous_norm3 : Continuous norm3 := Real.continuous_sqrt.comp continuous_normSq3

lemma eventually_normSq3_lt (v₀ : Vec3) : ∀ᶠ v in 𝓝 v₀, normSq3 v < normSq3 v₀ + 1 :=
  continuous_normSq3.continuousAt.eventually_lt continuousAt_const (lt_add_one _)

/-- The collision frequency is continuous. -/
lemma continuous_freq : Continuous collisionFreq := by
  rw [funext collisionFreq_eq_integral, continuous_iff_continuousAt]
  intro v₀
  have hc : ∀ v : Vec3, Continuous (fun w : Vec3 => Real.pi * norm3 (sub3 v w) * unitMaxwellian w) :=
    fun v => (continuous_const.mul (continuous_norm3.comp
      (continuous_pi fun i => continuous_const.sub (continuous_apply i)))).mul continuous_M
  refine continuousAt_of_dominated (bound := fun w => (Real.pi * (1 + 2 * (2 + normSq3 v₀))) *
    ((1 + normSq3 w) ^ 1 * Real.exp (-(1 / 4 * normSq3 w)))) (Eventually.of_forall fun v => (hc v).aestronglyMeasurable) ?_
    ((integrable_poly_exp 1 (by norm_num)).const_mul _) (ae_of_all _ fun w => ?_)
  · filter_upwards [eventually_normSq3_lt v₀] with v hv
    refine ae_of_all _ fun w => ?_
    have hw := normSq3_nn w
    have hv0 := normSq3_nn v
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg Real.pi_pos.le (norm3_nn _)) (M_pos w).le)]
    have h1 : norm3 (sub3 v w) ≤ (1 + 2 * (2 + normSq3 v₀)) * (1 + normSq3 w) := by
      have h2 := norm3_le_one_add (sub3 v w)
      have h3 := normSq3_sub_le v w
      nlinarith
    have h4 : unitMaxwellian w ≤ Real.exp (-(1 / 4 * normSq3 w)) := (M_le_hM w).trans (hM_le_exp w)
    calc Real.pi * norm3 (sub3 v w) * unitMaxwellian w
        ≤ Real.pi * ((1 + 2 * (2 + normSq3 v₀)) * (1 + normSq3 w)) * Real.exp (-(1 / 4 * normSq3 w)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 Real.pi_pos.le) h4 (M_pos w).le
            (mul_nonneg Real.pi_pos.le ((norm3_nn _).trans h1))
      _ = _ := by ring
  · exact ((continuous_const.mul (continuous_norm3.comp (continuous_pi fun i =>
      (continuous_apply i).sub continuous_const))).mul continuous_const).continuousAt

/-! ### The kernel in the variable `z = w - v` -/

lemma sub3_add_right (v z : Vec3) : sub3 v (v + z) = -z := by
  funext i; simp [sub3]

lemma norm3_neg' (z : Vec3) : norm3 (-z) = norm3 z := by
  unfold norm3; rw [normSq3_eq, normSq3_eq]; simp only [Pi.neg_apply, neg_sq]

lemma carlemanKernel_shift {z : Vec3} (hz : z ≠ 0) (v : Vec3) : carlemanKernel 1 v (v + z) =
    (2 / (Real.sqrt (2 * Real.pi) * norm3 z)) * Real.exp (-((dot3 v (smul3 (norm3 z)⁻¹ (-z)) ^ 2 +
      dot3 (v + z) (smul3 (norm3 z)⁻¹ (-z)) ^ 2) / 4)) -
      Real.pi * norm3 z * Real.sqrt (unitMaxwellian v) * Real.sqrt (unitMaxwellian (v + z)) := by
  have hne : v ≠ v + z := fun h => hz (left_eq_add.mp h)
  unfold carlemanKernel
  rw [ite_eq_right hne]
  dsimp only
  rw [sub3_add_right, norm3_neg', Real.sqrt_eq_rpow (unitMaxwellian v),
    Real.sqrt_eq_rpow (unitMaxwellian (v + z)), show (2 : ℝ) - 1 = 1 by norm_num, one_mul, one_mul,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]

lemma carlemanKernel_shift_zero (v : Vec3) : carlemanKernel 1 v (v + 0) = 0 := by
  unfold carlemanKernel; simp

lemma continuous_carlemanKernel_shift (z : Vec3) : Continuous (fun v => carlemanKernel 1 v (v + z)) := by
  by_cases hz : z = 0
  · subst hz; simp only [carlemanKernel_shift_zero]; exact continuous_const
  · simp only [carlemanKernel_shift hz]
    have hd : ∀ n : Vec3, Continuous (fun v : Vec3 => dot3 v n) := fun n => by unfold dot3; fun_prop
    have ha : Continuous (fun v : Vec3 => v + z) := continuous_id.add continuous_const
    have hs : Continuous (fun v : Vec3 => Real.sqrt (unitMaxwellian v)) :=
      Real.continuous_sqrt.comp continuous_M
    exact (continuous_const.mul (Real.continuous_exp.comp
      ((((hd _).pow 2).add (((hd _).comp ha).pow 2)).div_const 4).neg)).sub
      ((continuous_const.mul hs).mul (hs.comp ha))

/-- `|k(v, v + z)| ≤ e^{S/4} (|k(0, z)| + 2π (1 + |z|²) e^{-|z|²/4})` for `|z|² ≤ S`. -/
lemma abs_carlemanKernel_shift_le {S : ℝ} (v : Vec3) {z : Vec3} (hzS : normSq3 z ≤ S) :
    |carlemanKernel 1 v (v + z)| ≤ Real.exp (S / 4) * (|carlemanKernel 1 0 z| +
      2 * Real.pi * ((1 + normSq3 z) ^ 1 * Real.exp (-(1 / 4 * normSq3 z)))) := by
  have hz0 := normSq3_nn z
  have hpi := Real.pi_pos
  by_cases hz : z = 0
  · subst hz; rw [carlemanKernel_shift_zero, abs_zero]; positivity
  have hr : 0 < norm3 z := by
    have h := norm3_sub_pos hz
    have e : sub3 z 0 = z := by funext i; simp [sub3]
    rwa [e] at h
  set r := norm3 z with hrdef
  set c := 2 / (Real.sqrt (2 * Real.pi) * r) with hcdef
  have hc : 0 ≤ c := by positivity
  set E := Real.exp (-(1 / 4 * normSq3 z)) with hEdef
  have hE : 0 < E := Real.exp_pos _
  have h1 : 1 ≤ Real.exp (S / 4) * E := by
    rw [hEdef, ← Real.exp_add]; exact Real.one_le_exp (by linarith)
  have hs : ∀ u : Vec3, 0 ≤ Real.sqrt (unitMaxwellian u) ∧ Real.sqrt (unitMaxwellian u) ≤ 1 :=
    fun u => ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr (M_le_one u)⟩
  have hr1 : r ≤ 1 + normSq3 z := norm3_le_one_add z
  -- the kernel at `v = 0`
  have h0 := carlemanKernel_shift hz 0
  have hd0 : dot3 0 (smul3 r⁻¹ (-z)) = 0 := by simp [dot3]
  have hdz : dot3 z (smul3 r⁻¹ (-z)) ^ 2 = normSq3 z := by
    have e : dot3 z (smul3 r⁻¹ (-z)) = -(r⁻¹ * normSq3 z) := by
      rw [normSq3_eq]; simp only [dot3, smul3, Fin.sum_univ_three, Pi.neg_apply]; ring
    rw [e, neg_sq, mul_pow, ← norm3_sq_eq z, ← hrdef]
    field_simp
  rw [zero_add, hd0, hdz] at h0
  have hexp : Real.exp (-(((0 : ℝ) ^ 2 + normSq3 z) / 4)) = E := by rw [hEdef]; congr 1; ring
  rw [hexp] at h0
  have h2 : c * E ≤ |carlemanKernel 1 0 z| + Real.pi * ((1 + normSq3 z) * E) := by
    have h3 : Real.pi * r * Real.sqrt (unitMaxwellian 0) * Real.sqrt (unitMaxwellian z) ≤
        Real.pi * ((1 + normSq3 z) * E) := by
      have h4 : Real.pi * r * Real.sqrt (unitMaxwellian 0) ≤ Real.pi * (1 + normSq3 z) :=
        (mul_le_of_le_one_right (by positivity) (hs 0).2).trans (mul_le_mul_of_nonneg_left hr1 hpi.le)
      calc _ ≤ Real.pi * (1 + normSq3 z) * E := mul_le_mul h4 (hM_le_exp z) (hs z).1 (by positivity)
        _ = _ := by ring
    have h5 := le_abs_self (carlemanKernel 1 0 z)
    rw [h0] at h5 ⊢
    linarith
  -- the kernel at `v`
  have h6 : |carlemanKernel 1 v (v + z)| ≤ c + Real.pi * (1 + normSq3 z) := by
    rw [carlemanKernel_shift hz v]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_of_nonneg (mul_nonneg hc (Real.exp_pos _).le)]
      exact mul_le_of_le_one_right hc (Real.exp_le_one_iff.mpr (by
        rw [neg_nonpos]; positivity))
    · rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by positivity) (hs v).1) (hs (v + z)).1)]
      exact (mul_le_of_le_one_right (mul_nonneg (by positivity) (hs v).1) (hs (v + z)).2).trans
        ((mul_le_of_le_one_right (by positivity) (hs v).2).trans (mul_le_mul_of_nonneg_left hr1 hpi.le))
  have h7 : 0 ≤ c + Real.pi * (1 + normSq3 z) := by positivity
  calc |carlemanKernel 1 v (v + z)| ≤ (Real.exp (S / 4) * E) * (c + Real.pi * (1 + normSq3 z)) :=
        h6.trans (le_mul_of_one_le_left h7 h1)
    _ = Real.exp (S / 4) * (c * E + Real.pi * ((1 + normSq3 z) * E)) := by ring
    _ ≤ Real.exp (S / 4) * ((|carlemanKernel 1 0 z| + Real.pi * ((1 + normSq3 z) * E)) +
          Real.pi * ((1 + normSq3 z) * E)) :=
        mul_le_mul_of_nonneg_left (add_le_add_left h2 _) (Real.exp_pos _).le
    _ = _ := by ring

/-! ### Continuity of `𝒦 u` -/

/-- The case `u ∈ C_c`. -/
lemma continuous_kernel_of_compact {u : Vec3 → ℝ} (hu : Continuous u) (hs : HasCompactSupport u) :
    Continuous (fun v => ∫ w : Vec3, carlemanKernel 1 v w * u w) := by
  obtain ⟨⟨_, _, hRow, _⟩, _, _⟩ := carleman_kernel_schur_and_local_hs_proof 1 zero_lt_one one_lt_two
  have hshift : ∀ v : Vec3, (∫ w : Vec3, carlemanKernel 1 v w * u w) =
      ∫ z : Vec3, carlemanKernel 1 v (v + z) * u (v + z) := fun v =>
    (integral_add_left_eq_self (fun w => carlemanKernel 1 v w * u w) v).symm
  rw [funext hshift, continuous_iff_continuousAt]
  intro v₀
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hu
  obtain ⟨R, hR⟩ := (hs.isCompact.image continuous_normSq3).bddAbove
  have hR' : ∀ w, u w ≠ 0 → normSq3 w ≤ R := fun w hw =>
    hR (mem_image_of_mem _ (subset_tsupport u hw))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  set S := 2 * R + 2 * (normSq3 v₀ + 1) with hS
  refine continuousAt_of_dominated (bound := fun z => C * (Real.exp (S / 4) * (|carlemanKernel 1 0 z| +
    2 * Real.pi * ((1 + normSq3 z) ^ 1 * Real.exp (-(1 / 4 * normSq3 z))))))
    (Eventually.of_forall fun v => ?_) ?_ ?_ (ae_of_all _ fun z => ?_)
  · have ha : Continuous (fun z : Vec3 => v + z) := continuous_const.add continuous_id
    exact (((measurable_carlemanKernel 1).comp (measurable_const.prodMk ha.measurable)).mul
      (hu.comp ha).measurable).aestronglyMeasurable
  · filter_upwards [eventually_normSq3_lt v₀] with v hv
    refine ae_of_all _ fun z => ?_
    have hz0 := normSq3_nn z
    have hpi := Real.pi_pos
    rw [norm_mul, Real.norm_eq_abs]
    by_cases h0 : u (v + z) = 0
    · rw [h0, norm_zero, mul_zero]; positivity
    · have h1 := hR' _ h0
      have h2 : normSq3 z ≤ S := by
        have h3 : normSq3 z ≤ 2 * normSq3 (v + z) + 2 * normSq3 v := by
          simp only [normSq3_eq, Pi.add_apply]
          nlinarith [sq_nonneg (2 * v 0 + z 0), sq_nonneg (2 * v 1 + z 1), sq_nonneg (2 * v 2 + z 2)]
        rw [hS]; linarith
      rw [mul_comm]
      exact mul_le_mul (hC _) (abs_carlemanKernel_shift_le v h2) (abs_nonneg _) hC0
  · exact (((hRow 0).1.add ((integrable_poly_exp 1 (by norm_num)).const_mul _)).const_mul _).const_mul _
  · exact ((continuous_carlemanKernel_shift z).mul
      (hu.comp (continuous_id.add continuous_const))).continuousAt

/-- The rows of `K_b` are in `L²`, uniformly in `v`. -/
lemma kernel_row_L2 {b : ℝ} (hb0 : 0 < b) (hb2 : b < 2) : ∃ C : ℝ, 0 < C ∧ ∀ (v : Vec3) (u : Vec3 → ℝ),
    MemLp u 2 volume → Integrable (fun w => carlemanKernel b v w * u w) volume ∧
      (∫ w : Vec3, carlemanKernel b v w * u w) ^ 2 ≤ C * ∫ w : Vec3, u w ^ 2 := by
  obtain ⟨_, _, C, hC, hRow, _⟩ := carleman_kernel_schur_and_local_hs_proof b hb0 hb2
  refine ⟨C, hC, fun v u hu => ?_⟩
  have hK : AEStronglyMeasurable (fun w => carlemanKernel b v w) volume :=
    ((measurable_carlemanKernel b).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  refine ⟨integrable_mul_of_sq hK hu.aestronglyMeasurable (hRow v).1 hu.integrable_sq, ?_⟩
  exact (sq_integral_mul_le hK hu.aestronglyMeasurable (hRow v).1 hu.integrable_sq).trans
    (mul_le_mul_of_nonneg_right (hRow v).2 (integral_nonneg fun w => sq_nonneg _))

/-- `𝒦 u` is continuous for `u ∈ L²(dv)`. -/
lemma continuous_kernel_of_memLp {u : Vec3 → ℝ} (hu : MemLp u 2 volume) :
    Continuous (fun v => ∫ w : Vec3, carlemanKernel 1 v w * u w) := by
  obtain ⟨C, hC, hrow⟩ := kernel_row_L2 zero_lt_one one_lt_two
  refine continuous_of_uniform_approx_of_continuous fun U hU => ?_
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_uniformity_dist.mp hU
  have h2 : ENNReal.ofReal 2 = 2 := by simp
  obtain ⟨g, hgs, hgi, hgc, hg2⟩ := MemLp.exists_hasCompactSupport_integral_rpow_sub_le
    (μ := (volume : Measure Vec3)) (p := 2) two_pos (f := u) (by rwa [h2])
    (ε := (ε / 2) ^ 2 / C) (by positivity)
  rw [h2] at hg2
  refine ⟨_, continuous_kernel_of_compact hgc hgs, fun v => hεU ?_⟩
  have hd := (hrow v _ (hu.sub hg2)).2
  have h3 : (∫ w : Vec3, (u - g) w ^ 2) ≤ (ε / 2) ^ 2 / C := by
    refine le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun w => ?_))) hgi
    simp only [Pi.sub_apply, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  have h4 : (∫ w : Vec3, carlemanKernel 1 v w * (u - g) w) =
      (∫ w : Vec3, carlemanKernel 1 v w * u w) - ∫ w : Vec3, carlemanKernel 1 v w * g w := by
    rw [← integral_sub (hrow v u hu).1 (hrow v g hg2).1]
    exact integral_congr_ae (ae_of_all _ fun w => by simp only [Pi.sub_apply]; ring)
  have h5 : (∫ w : Vec3, carlemanKernel 1 v w * (u - g) w) ^ 2 ≤ (ε / 2) ^ 2 := by
    refine hd.trans ((mul_le_mul_of_nonneg_left h3 hC.le).trans (le_of_eq ?_))
    field_simp
  rw [Real.dist_eq, ← h4]
  exact (abs_le_of_sq_le_sq h5 (by positivity)).trans_lt (by linarith)

end HardSphereFluctuations.Proofs.Background.FluxCorrectorsAux
