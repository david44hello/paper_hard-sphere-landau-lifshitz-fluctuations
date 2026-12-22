-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Fluctuation.Setting
public import HardSphereFluctuations.Proofs.Fluctuation.Tests.Symbols
public import HardSphereFluctuations.Proofs.Fluctuation.Tests.Growth
import HardSphereFluctuations.Lemma62.MildEnergySolution

@[expose] public section

/-!
# The tests `H(ℙ w, φ)`

The projection of a Schwartz field lies in the Sobolev spaces of all orders and is solenoidal. So `H(ℙ w, φ)` and
`v · ∇ₓ H(ℙ w, φ)` are tests of the kinetic field, with an energy of at most `C N₅²`.
-/

namespace HardSphereFluctuations.Proofs.Fluctuation

open scoped BigOperators ENNReal
open MeasureTheory Set
open HardSphereFluctuations.Lemma62

lemma transverseProjC_add (k : Vec3) (a b : Fin 3 → ℂ) : transverseProjC k (a + b) = transverseProjC k a + transverseProjC k b := by
  funext i
  simp only [transverseProjC, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

lemma transverseProjC_smul (k : Vec3) (c : ℂ) (a : Fin 3 → ℂ) : transverseProjC k (c • a) = c • transverseProjC k a := by
  funext i
  simp only [transverseProjC, Pi.smul_apply, smul_eq_mul]
  rw [show ∑ j : Fin 3, (k j : ℂ) * (c * a j) = c * ∑ j : Fin 3, (k j : ℂ) * a j from by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring]
  ring

namespace TestsAux

open HardSphereFluctuations.Proofs.Background.SobolevAlgebraAux

lemma gradScalar3D_lerayField (f : FluidTest) (x : Vec3) (i : Fin 3) :
    gradScalar3D (fun y => lerayField f.w y i) x i = (derivL 2 i (lerayElt f 3 i)).eval x := by
  rw [← fderiv_eval le_rfl, gradScalar3D, show (lerayElt f 3 i).eval = fun y => lerayField f.w y i from
    funext (eval_lerayElt f 3 i)]

/-- `∇ · ℙ w = 0`. -/
lemma lerayField_divergence (f : FluidTest) (x : Vec3) :
    ∑ i : Fin 3, gradScalar3D (fun y => lerayField f.w y i) x i = 0 := by
  have h := congrArg (evalL le_rfl x) (sum_derivL_lerayElt f 2)
  rw [map_add, map_add, map_zero] at h
  simp only [gradScalar3D_lerayField, Fin.sum_univ_three]
  exact h

/-! ### The tests as curves in `H⁴` -/

/-- The test `H(ℙ w, φ)` as a function of the velocity with values in `H⁴(ℝ³)`. -/
noncomputable def hydroCurve (f : FluidTest) (v : Vec3) : Hs 4 :=
  ∑ i : Fin 3, v i • lerayElt f 4 i + (energyMode v / thermalHeatCapacity) • tempElt f 4

lemma eval_hydroCurve (f : FluidTest) (x v : Vec3) : (hydroCurve f v).eval x = hydroKineticTest f x v := by
  have h4 : 2 ≤ 4 := by norm_num
  rw [hydroCurve, ← evalL_apply h4, map_add, map_sum, map_smul, evalL_apply, eval_tempElt, smul_eq_mul,
    hydroKineticTest, hydroTest, dot3]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by rw [map_smul, evalL_apply, eval_lerayElt, smul_eq_mul]
  · ring

lemma continuous_hydroCurve (f : FluidTest) : Continuous (hydroCurve f) := by
  have he : Continuous energyMode := (continuous_normSq3_sa.sub continuous_const).div_const 2
  exact (continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const).add
    ((he.div_const _).smul continuous_const)

lemma abs_coord_le (v : Vec3) (i : Fin 3) : |v i| ≤ 1 + normSq3 v := by
  have h1 := norm_sq_le_normSq3 v
  have h2 : |v i| ≤ ‖v‖ := norm_le_pi_norm v i
  nlinarith [sq_nonneg (‖v‖ - 1), norm_nonneg v]

lemma sum_abs_coord_le (v : Vec3) : ∑ i : Fin 3, |v i| ≤ 3 * (1 + normSq3 v) := by
  rw [Fin.sum_univ_three]
  linarith [abs_coord_le v 0, abs_coord_le v 1, abs_coord_le v 2]

lemma abs_energyMode_div_le (v : Vec3) : |energyMode v / thermalHeatCapacity| ≤ 1 + normSq3 v := by
  have h := normSq3_nonneg_sa v
  unfold energyMode thermalHeatCapacity
  rw [abs_le]
  constructor <;> linarith

lemma norm_hydroCurve_le (f : FluidTest) (v : Vec3) :
    ‖hydroCurve f v‖ ≤ 4 * (1 + normSq3 v) * testNorm5 f := by
  have hN := testNorm5_nonneg f
  have h45 : 4 ≤ 5 := by norm_num
  have h1 : ‖∑ i : Fin 3, v i • lerayElt f 4 i‖ ≤ (∑ i : Fin 3, |v i|) * testNorm5 f := by
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_lerayElt_le f h45 i) (abs_nonneg _)
  have h2 : ‖(energyMode v / thermalHeatCapacity) • tempElt f 4‖ ≤ (1 + normSq3 v) * testNorm5 f := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (abs_energyMode_div_le v) (norm_tempElt_le f h45) (norm_nonneg _)
      (one_add_normSq3_pos v).le
  have h3 := mul_le_mul_of_nonneg_right (sum_abs_coord_le v) hN
  calc ‖hydroCurve f v‖ ≤ _ := norm_add_le _ _
    _ ≤ (∑ i : Fin 3, |v i|) * testNorm5 f + (1 + normSq3 v) * testNorm5 f := add_le_add h1 h2
    _ ≤ _ := by linarith

/-- `(1 + |v|²)² ≤ 512 e^{|v|²/16}`. -/
lemma sq_weight_le_exp (v : Vec3) : (1 + normSq3 v) ^ 2 ≤ 512 * Real.exp (1 / 16 * normSq3 v) := by
  have h := normSq3_nonneg_sa v
  have h1 := Real.quadratic_le_exp_of_nonneg (x := 1 / 16 * normSq3 v) (by positivity)
  nlinarith

/-- The constant of the growth of `H(ℙ w, φ)` and `v · ∇ₓ H(ℙ w, φ)`. -/
noncomputable def testC : ℝ := growthC * 6144

/-- `H(ℙ w, φ)` has Gaussian growth with a constant that is a multiple of `N₅`. -/
lemma growth_hydro (f : FluidTest) :
    HasGaussianGrowth (1 / 16) (testC * testNorm5 f) (hydroKineticTest f) := by
  have hN := testNorm5_nonneg f
  have h := growth_of_curve (G := fun v => inclL 3 (hydroCurve f v)) (b := 1 / 16) (B := 6144 * testNorm5 f)
    ((inclL 3).continuous.comp (continuous_hydroCurve f)) fun v => by
      refine ((norm_inclL_le _).trans (norm_hydroCurve_le f v)).trans ?_
      have h0 := normSq3_nonneg_sa v
      have h1 : 4 * (1 + normSq3 v) ≤ 6144 * Real.exp (1 / 16 * normSq3 v) := by
        nlinarith [sq_weight_le_exp v, Real.exp_pos (1 / 16 * normSq3 v)]
      calc 4 * (1 + normSq3 v) * testNorm5 f ≤ 6144 * Real.exp (1 / 16 * normSq3 v) * testNorm5 f :=
            mul_le_mul_of_nonneg_right h1 hN
        _ = _ := by ring
  simp only [eval_inclL, eval_hydroCurve, ← mul_assoc] at h
  exact h

/-- `v · ∇ₓ H(ℙ w, φ)` has Gaussian growth with a constant that is a multiple of `N₅`. -/
lemma growth_transport (f : FluidTest) :
    HasGaussianGrowth (1 / 16) (testC * testNorm5 f) (freeTransport (hydroKineticTest f)) := by
  have hN := testNorm5_nonneg f
  have h := growth_of_curve (G := transportCurve (hydroCurve f)) (b := 1 / 16) (B := 6144 * testNorm5 f)
    (continuous_transportCurve (continuous_hydroCurve f)) fun v => by
      refine (norm_transportCurve_le _ v).trans ?_
      have h0 := (one_add_normSq3_pos v).le
      calc (∑ j : Fin 3, |v j|) * ‖hydroCurve f v‖
          ≤ 3 * (1 + normSq3 v) * (4 * (1 + normSq3 v) * testNorm5 f) :=
            mul_le_mul (sum_abs_coord_le v) (norm_hydroCurve_le f v) (norm_nonneg _) (by positivity)
        _ = 12 * (1 + normSq3 v) ^ 2 * testNorm5 f := by ring
        _ ≤ 12 * (512 * Real.exp (1 / 16 * normSq3 v)) * testNorm5 f :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sq_weight_le_exp v) (by norm_num)) hN
        _ = _ := by ring
  simp only [eval_transportCurve, eval_hydroCurve, ← mul_assoc] at h
  exact h

lemma lerayElt_add (f g : FluidTest) (n : ℕ) (i : Fin 3) :
    lerayElt (f + g) n i = lerayElt f n i + lerayElt g n i := by
  refine symbol_ext ?_
  filter_upwards [(isRapidHat_leray (f + g) i).symbol_elt n, symbol_add (lerayElt f n i) (lerayElt g n i),
    (isRapidHat_leray f i).symbol_elt n, (isRapidHat_leray g i).symbol_elt n] with k h1 h2 h3 h4
  have h5 : vecFourierTransform3D (f + g).w k = vecFourierTransform3D f.w k + vecFourierTransform3D g.w k :=
    funext fun j => ft_add_schwartz (f.vel j) (g.vel j) k
  rw [h2, lerayElt, h1, lerayElt, h3, lerayElt, h4]
  simp only [symFn, lerayHat, h5, transverseProjC_add, Pi.add_apply]
  ring

end TestsAux

open TestsAux

theorem lerayField_smooth (f : FluidTest) : IsSmoothPair (lerayField f.w) f.φ := by
  refine ⟨fun n => ⟨∑ i : Fin 3, ‖lerayElt f n i‖ + ‖tempElt f n‖, fun i => ?_, ?_⟩, lerayField_divergence f⟩
  · refine ⟨lerayElt f n i, eval_lerayElt f n i, ?_⟩
    exact (Finset.single_le_sum (f := fun i => ‖lerayElt f n i‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ i)).trans (le_add_of_nonneg_right (norm_nonneg _))
  · exact ⟨tempElt f n, eval_tempElt f n, le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => norm_nonneg _)⟩

/-- The projection does not increase the norm of `H⁵`. -/
theorem lerayField_size5 (f : FluidTest) : PairSize 5 (lerayField f.w) f.φ (testNorm5 f) :=
  ⟨fun i => ⟨lerayElt f 5 i, eval_lerayElt f 5 i, norm_lerayElt_le f le_rfl i⟩,
    tempElt f 5, eval_tempElt f 5, norm_tempElt_le f le_rfl⟩

theorem lerayField_add (f g : FluidTest) (x : Vec3) :
    lerayField (f + g).w x = lerayField f.w x + lerayField g.w x := by
  funext i
  rw [Pi.add_apply, ← eval_lerayElt (f + g) 2, ← eval_lerayElt f 2, ← eval_lerayElt g 2, lerayElt_add,
    Background.SobolevAlgebraAux.eval_add le_rfl]

theorem lerayField_smul (a : ℝ) (f : FluidTest) (x : Vec3) :
    lerayField (a • f).w x = a • lerayField f.w x := by
  have h : ∀ k, vecFourierTransform3D (a • f).w k = (a : ℂ) • vecFourierTransform3D f.w k := fun k => by
    funext i
    have e : ∀ y : Vec3, (a • f).w y i = a * f.w y i := fun y => rfl
    simp only [vecFourierTransform3D, fourierTransform3D, e, Pi.smul_apply, smul_eq_mul]
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    push_cast; ring
  funext i
  simp only [lerayField, h, transverseProjC_smul, Pi.smul_apply, smul_eq_mul]
  have e2 : (∫ k : Vec3, Complex.exp (Complex.I * (dot3 k x : ℂ)) * ((a : ℂ) * transverseProjC k (vecFourierTransform3D f.w k) i)) =
      (a : ℂ) * ∫ k : Vec3, Complex.exp (Complex.I * (dot3 k x : ℂ)) * transverseProjC k (vecFourierTransform3D f.w k) i := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun y => by simp only; ring)
  rw [e2, Complex.re_ofReal_mul]
  ring

theorem hydroKineticTest_isKineticTest (f : FluidTest) : IsKineticTest (hydroKineticTest f) :=
  ⟨1 / 16, _, by norm_num, growth_hydro f⟩

theorem transport_isKineticTest (f : FluidTest) : IsKineticTest (freeTransport (hydroKineticTest f)) :=
  ⟨1 / 16, _, by norm_num, growth_transport f⟩

theorem hydro_energy_le (δ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ f : FluidTest,
    adjointEnergy δ (hydroKineticTest f) ≤ ENNReal.ofReal (C * testNorm5 f ^ 2) ∧
      adjointEnergy δ (freeTransport (hydroKineticTest f)) ≤ ENNReal.ofReal (C * testNorm5 f ^ 2) := by
  obtain ⟨K, hK, h⟩ := MildEvolution.energy_le_of_growth (b := 1 / 16) (δ := δ) (by norm_num)
  refine ⟨K * testC ^ 2, by positivity, fun f => ?_⟩
  have h1 := (h _ _ (growth_hydro f)).1
  have h2 := (h _ _ (growth_transport f)).1
  rw [mul_pow, ← mul_assoc] at h1 h2
  exact ⟨h1, h2⟩

end HardSphereFluctuations.Proofs.Fluctuation
