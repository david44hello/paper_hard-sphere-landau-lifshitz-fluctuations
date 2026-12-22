-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Fluctuation.Residual.Phase
import HardSphereFluctuations.Lemma62.H2_Basic
import HardSphereFluctuations.Lemma62.H2_Proj

@[expose] public section

/-!
# Energy, dissipation and cost of a phase space function of size `C`
-/

namespace HardSphereFluctuations.Proofs.Fluctuation.ResidualAux

open scoped BigOperators ENNReal
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62
open HardSphereFluctuations.Lemma62.MildEvolution.MildEstimatesAux
open HardSphereFluctuations.Lemma62.MildEvolution.MildEnergySolutionAux
open HardSphereFluctuations.Proofs.Background.FluxCorrectorsAux (IsTame isTame_invBasis)

variable {C : ℝ} {h : Vec3 → Vec3 → ℝ}

/-! ### The projections -/

/-- A function of size `C` has Gaussian growth with the exponent `1/8`. -/
lemma PhaseSize.growth (hh : PhaseSize C h) : ∃ K : ℝ, HasGaussianGrowth (1 / 8) K h := by
  obtain ⟨K, hK⟩ := hh.bdd
  have hexp := fun v : Vec3 => Real.exp_pos (1 / 8 * normSq3 v)
  have hle : ∀ v, |K| * Real.exp (1 / 8 * normSq3 v) ≤ (|K| + |C|) * Real.exp (1 / 8 * normSq3 v) := fun v =>
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _)) (hexp v).le
  have hK' : ∀ y v, y ≤ K * Real.exp (1 / 8 * normSq3 v) → y ≤ (|K| + |C|) * Real.exp (1 / 8 * normSq3 v) :=
    fun y v hy => (hy.trans (mul_le_mul_of_nonneg_right (le_abs_self K) (hexp v).le)).trans (hle v)
  have hfin : ∀ v, sliceH1 h v < ⊤ := fun v => (hh.slice v).trans_lt ENNReal.ofReal_lt_top
  have hI : ∀ v (l : Vec3 → Vec3 → ℝ), Continuous (Function.uncurry l) → sliceSq l v ≤ sliceH1 h v →
      Integrable fun x : Vec3 => l x v ^ 2 := fun v l hl hs => by
    refine ⟨((continuous_slice hl v).pow 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => sq_nonneg _)]
    exact hs.trans_lt (hfin v)
  have h0 : ∀ v, Integrable fun x : Vec3 => h x v ^ 2 := fun v => hI v h hh.c1.continuous le_self_add
  have hj : ∀ j v, Integrable fun x : Vec3 => gradX h j x v ^ 2 := fun j v =>
    hI v _ (hh.c1.continuous_grad j) ((Finset.single_le_sum (f := fun j => sliceSq (gradX h j) v)
      (fun _ _ => zero_le) (Finset.mem_univ j)).trans le_add_self)
  refine ⟨|K| + |C|, hh.c1.continuous, hh.c1.contDiff, hh.c1.continuous_grad, fun x v => hK' _ v (hK x v).1,
    fun j x v => hK' _ v ((hK x v).2 j), h0, hj, fun v => ?_⟩
  have h1 : ENNReal.ofReal ((∫ x : Vec3, h x v ^ 2) + ∑ j : Fin 3, ∫ x : Vec3, gradX h j x v ^ 2) ≤
      ENNReal.ofReal ((C * ew 2 v) ^ 2) := by
    refine le_trans (le_of_eq ?_) (hh.slice v)
    rw [sliceH1_eq hh.c1, ← integral_finsetSum _ fun j _ => hj j v,
      ← integral_add (h0 v) (integrable_finsetSum _ fun j _ => hj j v)]
    exact ofReal_integral_eq_lintegral_ofReal ((h0 v).add (integrable_finsetSum _ fun j _ => hj j v))
      (ae_of_all _ fun x => add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun j _ => sq_nonneg _))
  refine ((ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp h1).trans ?_
  rw [← sq_abs (C * ew 2 v), abs_mul, abs_of_pos (ew_pos 2 v)]
  refine pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (ew_pos 2 v).le) ?_ 2
  exact mul_le_mul (le_add_of_nonneg_left (abs_nonneg _)) (ew_le_zero 2 v) (ew_pos 2 v).le (by positivity)

lemma integrable_exp_momW8 (i : Fin 5) :
    Integrable fun u : Vec3 => Real.exp (1 / 8 * normSq3 u) * |momW i u| := by
  have hc : Continuous fun u : Vec3 => Real.exp (1 / 8 * normSq3 u) :=
    Real.continuous_exp.comp (continuous_const.mul H2.continuous_normSq3)
  have h1 := integrable_of_growth (C := 1) hc.aestronglyMeasurable (isTame_invBasis i) fun v => by
    rw [one_mul, abs_of_pos (Real.exp_pos _)]
  refine h1.norm.congr (ae_of_all _ fun u => ?_)
  change ‖Real.exp (1 / 8 * normSq3 u) * (invBasis i u * unitMaxwellian u)‖ =
    Real.exp (1 / 8 * normSq3 u) * |invBasis i u * unitMaxwellian u|
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]

/-- `Q h` is `C¹` in `x`, and `Q` commutes with the gradient. -/
lemma PhaseSize.isC1X_projOrth (hh : PhaseSize C h) :
    IsC1X (projOrthXV h) ∧ ∀ j, gradX (projOrthXV h) j = projOrthXV (gradX h j) := by
  obtain ⟨K, hg⟩ := hh.growth
  have he : projOrthXV h = fun x v => h x v - ∑ i : Fin 5, (∫ u, h x u * momW i u) * invBasis i v :=
    funext fun x => funext fun v => projOrthXV_eq h x v
  obtain ⟨h1, h2⟩ := isC1X_sub_sum hh.c1 (m := fun i x => ∫ u, h x u * momW i u)
    fun i => contDiff_moment hg (continuous_momW i) (integrable_exp_momW8 i)
  rw [he]
  refine ⟨h1, fun j => funext fun x => funext fun v => ?_⟩
  rw [h2, projOrthXV_eq]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => by
    rw [fderiv_moment hg (continuous_momW i) (integrable_exp_momW8 i)])

lemma projInvariantsXV_eq_sub (h : Vec3 → Vec3 → ℝ) :
    projInvariantsXV h = fun x v => h x v + (-1) * projOrthXV h x v := by
  funext x v
  change projInvariants (h x) v = h x v + (-1) * (h x v - projInvariants (h x) v)
  ring

/-- `P h` is `C¹` in `x`, and `P` commutes with the gradient. -/
lemma PhaseSize.isC1X_projInvariants (hh : PhaseSize C h) :
    IsC1X (projInvariantsXV h) ∧ ∀ j, gradX (projInvariantsXV h) j = projInvariantsXV (gradX h j) := by
  obtain ⟨h1, h2⟩ := hh.isC1X_projOrth
  obtain ⟨h3, h4⟩ := isC1X_const_mul h1 (-1)
  obtain ⟨h5, h6⟩ := isC1X_add hh.c1 h3
  rw [projInvariantsXV_eq_sub]
  refine ⟨h5, fun j => funext fun x => funext fun v => ?_⟩
  rw [h6, h4, h2, projInvariantsXV_eq_sub]

/-! ### The weights -/

/-- The weights of the energy, of the dissipation and of the cost are at most `c λ √M`. -/
lemma weights_le_topW' : ∃ c : ℝ, 0 ≤ c ∧ ∀ v : Vec3, unitMaxwellian v ≤ c * topW v ∧
    halfMaxwellian v ≤ c * topW v ∧ collisionFreq v * unitMaxwellian v ≤ c * topW v ∧ topW v ≤ c * topW v ∧
    unitMaxwellian v / collisionFreq v ≤ c * topW v ∧ halfMaxwellian v / collisionFreq v ≤ c * topW v := by
  obtain ⟨c, hc, h⟩ := weights_le_topW
  obtain ⟨c₁, _, hc₁, _, hf⟩ := H2.freq_bounds
  have hi : 0 ≤ c₁⁻¹ := (inv_pos.mpr hc₁).le
  have hle : ∀ v, c * topW v ≤ (c + c₁⁻¹ * c) * topW v := fun v =>
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg hi hc)) (topW_pos v).le
  have hd : ∀ (y : ℝ) (v : Vec3), 0 ≤ y → y ≤ c * topW v → y / collisionFreq v ≤ (c + c₁⁻¹ * c) * topW v :=
    fun y v hy h => by
      have h1 : y / collisionFreq v ≤ c₁⁻¹ * y := by
        rw [div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ hc₁ (hf v).1) hy
      have h2 := mul_le_mul_of_nonneg_left h hi
      have h3 := mul_nonneg hc (topW_pos v).le
      calc y / collisionFreq v ≤ c₁⁻¹ * (c * topW v) := h1.trans h2
        _ ≤ (c + c₁⁻¹ * c) * topW v := by rw [add_mul, mul_assoc]; exact le_add_of_nonneg_left h3
  exact ⟨c + c₁⁻¹ * c, by positivity, fun v => ⟨(h v).1.trans (hle v), (h v).2.1.trans (hle v),
    (h v).2.2.1.trans (hle v), (h v).2.2.2.trans (hle v), hd _ v (H2.M_pos v).le (h v).1,
    hd _ v (H2.hM_pos v).le (h v).2.1⟩⟩

/-- `λ √M (1 + |v|²)^{-4} e^{|v|²/4}` is integrable. -/
lemma integrable_topW_ew : Integrable fun v : Vec3 => topW v * ew 2 v ^ 2 := by
  obtain ⟨_, c₂, _, hc₂, hf⟩ := H2.freq_bounds
  have h1 : Integrable fun v : Vec3 => ((1 : ℝ) + ‖v‖ ^ 2) ^ (-(4 : ℝ) / 2) :=
    integrable_rpow_neg_one_add_norm_sq (by simp; norm_num)
  refine (h1.const_mul c₂).mono' (measurable_topW.mul ((continuous_ew 2).pow 2).measurable).aestronglyMeasurable
    (ae_of_all _ fun v => ?_)
  have hp := one_add_pos v
  rw [Real.norm_of_nonneg (mul_nonneg (topW_pos v).le (sq_nonneg _))]
  have h2 : halfMaxwellian v * Real.exp (1 / 8 * normSq3 v) ^ 2 ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right (H2.hM_le_exp v) (sq_nonneg _)).trans (le_of_eq ?_)
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_zero]
    congr 1; push_cast; ring
  have h3 : topW v * ew 2 v ^ 2 ≤ c₂ * ((1 + normSq3 v) ^ 2)⁻¹ := by
    calc topW v * ew 2 v ^ 2 = collisionFreq v * ((1 + normSq3 v) ^ 4)⁻¹ *
          (halfMaxwellian v * Real.exp (1 / 8 * normSq3 v) ^ 2) := by
          rw [topW, ew, mul_pow, inv_pow, ← pow_mul]; ring
      _ ≤ (c₂ * (1 + normSq3 v)) * ((1 + normSq3 v) ^ 4)⁻¹ * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right (hf v).2 (by positivity)) h2
            (mul_nonneg (H2.hM_pos v).le (sq_nonneg _)) (by positivity)
      _ = c₂ * ((1 + normSq3 v) ^ 3)⁻¹ := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
          (pow_le_pow_right₀ (by linarith [H2.normSq3_nn v]) (by norm_num))) hc₂.le
  refine h3.trans (mul_le_mul_of_nonneg_left ?_ hc₂.le)
  have h4 : 1 + ‖v‖ ^ 2 ≤ 1 + normSq3 v :=
    add_le_add_right (Proofs.Background.SobolevAlgebraAux.norm_sq_le_normSq3 v) 1
  have h5 : (0 : ℝ) < 1 + ‖v‖ ^ 2 := by positivity
  rw [show (-(4 : ℝ) / 2) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg h5.le, Real.rpow_natCast]
  exact inv_anti₀ (pow_pos h5 2) (pow_le_pow_left₀ h5.le h4 2)

/-- `∫ λ √M ‖h(·, v)‖²_{H¹} dv ≤ K C²`. -/
lemma exists_topNorm_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ (C : ℝ) (h : Vec3 → Vec3 → ℝ), PhaseSize C h →
    topNorm h ≤ ENNReal.ofReal (K * C ^ 2) := by
  have h0 : ∀ v : Vec3, 0 ≤ topW v * ew 2 v ^ 2 := fun v => mul_nonneg (topW_pos v).le (sq_nonneg _)
  refine ⟨∫ v : Vec3, topW v * ew 2 v ^ 2, integral_nonneg h0, fun C h hh => ?_⟩
  rw [mul_comm, ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (integrable_topW_ew.const_mul _)
    (ae_of_all _ fun v => mul_nonneg (sq_nonneg _) (h0 v))]
  refine lintegral_mono fun v => (mul_le_mul_right (hh.slice v) _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (topW_pos v).le]
  congr 1
  ring

/-! ### All norms -/

/-- The energy, the dissipation and the terms of the cost are at most `K C²`. -/
theorem exists_energy_bounds (δ : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (C : ℝ) (h : Vec3 → Vec3 → ℝ), PhaseSize C h →
    adjointEnergy δ h ≤ ENNReal.ofReal (K * C ^ 2) ∧ adjointDissipation δ h ≤ ENNReal.ofReal (K * C ^ 2) ∧
    weightedH1SqNorm unitMaxwellian (projInvariantsXV h) ≤ ENNReal.ofReal (K * C ^ 2) ∧
    weightedH1SqNorm (fun v => unitMaxwellian v / collisionFreq v) (projOrthXV h) +
      weightedSqNorm (fun v => halfMaxwellian v / collisionFreq v) (projOrthXV h) ≤
        ENNReal.ofReal (K * C ^ 2) := by
  obtain ⟨c, hc, hw⟩ := weights_le_topW'
  obtain ⟨J, hJ, hN⟩ := exists_topNorm_le
  obtain ⟨k₁, hk₁, hQ⟩ := weightedSqNorm_projOrth_le
  obtain ⟨k₂, hk₂, hP⟩ := weightedSqNorm_projInvariants_le
  set m : ℝ := c * (1 + k₁ + k₂) * J with hm
  have hm0 : 0 ≤ m := by positivity
  have hδ : ENNReal.ofReal δ ≤ ENNReal.ofReal |δ| := ENNReal.ofReal_le_ofReal (le_abs_self δ)
  refine ⟨2 * m + |δ| * m, by positivity, fun C h hh => ?_⟩
  have hC1 := hh.c1
  obtain ⟨hQ1, hQg⟩ := hh.isC1X_projOrth
  obtain ⟨hP1, hPg⟩ := hh.isC1X_projInvariants
  have htop : weightedSqNorm topW h + ∑ j : Fin 3, weightedSqNorm topW (gradX h j) ≤ ENNReal.ofReal (J * C ^ 2) :=
    (weighted_sum_eq_slice measurable_topW (fun v => (topW_pos v).le) hC1).trans_le (hN C h hh)
  -- one bound for the operators `1`, `P` and `Q`
  have hE : ∀ (k : ℝ), 0 ≤ k → k ≤ 1 + k₁ + k₂ → ENNReal.ofReal c * (ENNReal.ofReal k * ENNReal.ofReal (J * C ^ 2)) ≤
      ENNReal.ofReal (m * C ^ 2) := fun k hk hk' => by
    rw [← ENNReal.ofReal_mul hk, ← ENNReal.ofReal_mul hc]
    refine ENNReal.ofReal_le_ofReal ?_
    calc c * (k * (J * C ^ 2)) = c * k * J * C ^ 2 := by ring
      _ ≤ m * C ^ 2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk' hc) hJ) (sq_nonneg _)
  have key : ∀ (W : Vec3 → ℝ) (_ : ∀ v, W v ≤ c * topW v) (S : (Vec3 → Vec3 → ℝ) → Vec3 → Vec3 → ℝ) (k : ℝ),
      0 ≤ k → k ≤ 1 + k₁ + k₂ → IsC1X (S h) → (∀ j, gradX (S h) j = S (gradX h j)) →
      (∀ g : Vec3 → Vec3 → ℝ, Measurable (Function.uncurry g) →
        weightedSqNorm topW (S g) ≤ ENNReal.ofReal k * weightedSqNorm topW g) →
      weightedH1SqNorm W (S h) ≤ ENNReal.ofReal (m * C ^ 2) ∧
        weightedSqNorm W (S h) ≤ ENNReal.ofReal (m * C ^ 2) := by
    intro W hW S k hk hk' h1 h2 h3
    have h4 : weightedSqNorm W (S h) + ∑ j : Fin 3, weightedSqNorm W (gradX (S h) j) ≤
        ENNReal.ofReal (m * C ^ 2) := by
      refine le_trans ?_ (hE k hk hk')
      refine le_trans ?_ (mul_le_mul_right (mul_le_mul_right htop _) _)
      rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
      refine add_le_add ((weightedSqNorm_le_mul hc hW _).trans (mul_le_mul_right (h3 h hC1.continuous.measurable) _))
        (Finset.sum_le_sum fun j _ => ?_)
      rw [h2]
      exact (weightedSqNorm_le_mul hc hW _).trans
        (mul_le_mul_right (h3 _ (hC1.continuous_grad j).measurable) _)
    exact ⟨(weightedH1SqNorm_le_sum h1).trans h4, le_self_add.trans h4⟩
  have kI := fun W hW => key W hW (fun g => g) 1 zero_le_one (by linarith) hC1 (fun _ => rfl)
    fun g _ => by rw [ENNReal.ofReal_one, one_mul]
  have kQ := fun W hW => key W hW projOrthXV k₁ hk₁.le (by linarith) hQ1 hQg hQ
  have kP := fun W hW => key W hW projInvariantsXV k₂ hk₂.le (by linarith) hP1 hPg hP
  have hsplit : ENNReal.ofReal ((2 * m + |δ| * m) * C ^ 2) = ENNReal.ofReal (m * C ^ 2) +
      ENNReal.ofReal (m * C ^ 2) + ENNReal.ofReal |δ| * ENNReal.ofReal (m * C ^ 2) := by
    have h1 : 0 ≤ m * C ^ 2 := by positivity
    rw [← ENNReal.ofReal_mul (abs_nonneg δ), ← ENNReal.ofReal_add h1 h1,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  rw [hsplit]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold adjointEnergy
    exact add_le_add ((kI _ fun v => (hw v).1).1.trans le_self_add)
      (mul_le_mul' hδ (kQ _ fun v => (hw v).2.1).2)
  · unfold adjointDissipation
    exact add_le_add ((kQ _ fun v => (hw v).2.2.1).1.trans le_self_add)
      (mul_le_mul' hδ (kQ _ fun v => (hw v).2.2.2.1).2)
  · exact ((kP _ fun v => (hw v).1).1.trans le_self_add).trans le_self_add
  · exact (add_le_add (kQ _ fun v => (hw v).2.2.2.2.1).1 (kQ _ fun v => (hw v).2.2.2.2.2).2).trans le_self_add

end HardSphereFluctuations.Proofs.Fluctuation.ResidualAux
