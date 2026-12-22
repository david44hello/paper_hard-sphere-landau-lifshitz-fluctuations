-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Background.CollisionBounds
import HardSphereFluctuations.Lemma62.H2_Basic
import HardSphereFluctuations.Proofs.OperatorAndBackground
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FunProp

@[expose] public section

/-!
# The energy identity in the translating frame
-/

namespace HardSphereFluctuations.Proofs.Background

open scoped BigOperators ZeroAtInfty
open MeasureTheory Set

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

namespace EnergyAux

/-! ### One-variable calculus -/

lemma hasDerivWithinAt_primitive {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} {T t : ℝ} (hT : 0 < T) (hf : ContinuousOn f (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun u => ∫ r in (0 : ℝ)..u, f r) (f t) (Icc 0 T) t := by
  have hF : Continuous (IccExtend hT.le (domRestrict (Icc 0 T) f)) := hf.domRestrict.Icc_extend'
  have heq : ∀ r ∈ Icc 0 T, IccExtend hT.le (domRestrict (Icc 0 T) f) r = f r := fun r hr => by
    rw [IccExtend_of_mem _ _ hr]; rfl
  have hint : ∀ u ∈ Icc 0 T, ∫ r in (0 : ℝ)..u, f r =
      ∫ r in (0 : ℝ)..u, IccExtend hT.le (domRestrict (Icc 0 T) f) r := fun u hu => by
    refine intervalIntegral.integral_congr fun r hr => (heq r ?_).symm
    rw [uIcc_of_le hu.1] at hr
    exact ⟨hr.1, hr.2.trans hu.2⟩
  have h := (hF.integral_hasStrictDerivAt 0 t).hasDerivAt.hasDerivWithinAt (s := Icc 0 T)
  rw [heq t ht] at h
  exact h.congr hint (hint t ht)

lemma shift_intervalIntegral (A : SpaceAlgebra H) (y : Vec3) (f : ℝ → H) (a b : ℝ) :
    A.shift y (∫ r in a..b, f r) = ∫ r in a..b, A.shift y (f r) := by
  simp only [intervalIntegral, map_sub, LinearIsometry.integral_comp_comm]

/-! ### Duhamel's formula in the translating frame -/

/-- In the translating frame the damped formula is `e^{-λ t / κ²}` times a primitive. -/
lemma duhamel_frame (A : SpaceAlgebra H) {κ T : ℝ} {G₀ : VelY H} {S : ℝ → Vec3 → H} {G : ℝ → VelY H}
    (h : IsDuhamel A κ T G₀ S G) (v : Vec3) {t : ℝ} (ht : t ∈ Icc 0 T) :
    A.shift ((-(t / κ)) • v) (velFn (G t) v) =
      Real.exp (-(collisionFreq v * t / κ ^ 2)) • (velFn G₀ v +
        ∫ r in (0 : ℝ)..t, Real.exp (collisionFreq v * r / κ ^ 2) • A.shift ((-(r / κ)) • v) (S r v)) := by
  rw [h t ht v, map_add, map_smul, ← A.shift_add, ← add_smul, neg_add_cancel, zero_smul, A.shift_zero,
    shift_intervalIntegral, smul_add, ← intervalIntegral.integral_smul]
  congr 1
  refine intervalIntegral.integral_congr fun r _ => ?_
  have hexp : Real.exp (-(collisionFreq v * (t - r) / κ ^ 2)) =
      Real.exp (-(collisionFreq v * t / κ ^ 2)) * Real.exp (collisionFreq v * r / κ ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hvec : -(t / κ) + (t - r) / κ = -(r / κ) := by ring
  simp only [map_smul]
  rw [← A.shift_add, ← add_smul, hvec, hexp, mul_smul]

omit [CompleteSpace H] in
lemma continuousOn_shift_path (A : SpaceAlgebra H) (κ : ℝ) (v : Vec3) {f : ℝ → H} {s : Set ℝ}
    (hf : ContinuousOn f s) : ContinuousOn (fun r => A.shift ((-(r / κ)) • v) (f r)) s :=
  (continuous_shift_uncurry A).comp_continuousOn
    (hf.prodMk ((by fun_prop : Continuous fun r : ℝ => (-(r / κ)) • v).continuousOn))

/-! ### The velocity weights -/

lemma continuous_weightM : Continuous weightM := by
  unfold weightM normSq3 dot3
  fun_prop

lemma continuous_weight_inv : Continuous fun v : Vec3 => (weightM v ^ 4)⁻¹ :=
  (continuous_weightM.pow 4).inv₀ fun v => (pow_pos (weightM_pos v) 4).ne'

lemma norm_sq_le_normSq3 (v : Vec3) : ‖v‖ ^ 2 ≤ normSq3 v := by
  have hnn : 0 ≤ normSq3 v := by
    unfold normSq3 dot3
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  refine (Real.le_sqrt (norm_nonneg v) hnn).mp ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_)
  rw [Real.norm_eq_abs]
  refine Real.abs_le_sqrt ?_
  unfold normSq3 dot3
  rw [pow_two]
  exact Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ i)

lemma weightM_sq (v : Vec3) : weightM v ^ 2 = 1 + normSq3 v :=
  Real.sq_sqrt (by linarith [norm_sq_le_normSq3 v, sq_nonneg ‖v‖])

lemma one_add_norm_pow_le (v : Vec3) : (1 + ‖v‖) ^ 4 ≤ 4 * weightM v ^ 4 := by
  have h1 : (1 + ‖v‖) ^ 2 ≤ 2 * weightM v ^ 2 := by
    rw [weightM_sq]; nlinarith [norm_sq_le_normSq3 v, sq_nonneg (1 - ‖v‖)]
  calc (1 + ‖v‖) ^ 4 = ((1 + ‖v‖) ^ 2) ^ 2 := by ring
    _ ≤ (2 * weightM v ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ = 4 * weightM v ^ 4 := by ring

lemma integrable_weight_four : Integrable (fun v : Vec3 => (weightM v ^ 4)⁻¹) := by
  have h := (integrable_one_add_norm (E := Vec3) (μ := volume) (r := 4) (by simp; norm_num)).const_mul 4
  refine h.mono' continuous_weight_inv.aestronglyMeasurable (ae_of_all _ fun v => ?_)
  have hv : 0 < (1 + ‖v‖) ^ 4 := by positivity
  have hrpow : (1 + ‖v‖) ^ (-(4 : ℝ)) = ((1 + ‖v‖) ^ 4)⁻¹ := by
    rw [Real.rpow_neg (by positivity)]; norm_cast
  rw [Real.norm_of_nonneg (inv_pos.mpr (pow_pos (weightM_pos v) 4)).le, hrpow, ← div_eq_mul_inv,
    inv_eq_one_div, div_le_div_iff₀ (pow_pos (weightM_pos v) 4) hv, one_mul]
  exact one_add_norm_pow_le v

/-- `∫ m⁻⁸ dv < ∞`. -/
lemma integrable_weight : Integrable (fun v : Vec3 => ((weightM v ^ 4)⁻¹) ^ 2) := by
  refine integrable_weight_four.mono' (continuous_weight_inv.pow 2).aestronglyMeasurable (ae_of_all _ fun v => ?_)
  have h0 : 0 ≤ (weightM v ^ 4)⁻¹ := (inv_pos.mpr (pow_pos (weightM_pos v) 4)).le
  have h1 : (weightM v ^ 4)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_weightM v))
  rw [Real.norm_of_nonneg (sq_nonneg _), pow_two]
  exact mul_le_of_le_one_left h0 h1

/-- `∫ λ m⁻⁸ dv < ∞`. -/
lemma integrable_freq_weight : Integrable (fun v : Vec3 => collisionFreq v * ((weightM v ^ 4)⁻¹) ^ 2) := by
  obtain ⟨_, C, _, hC, h⟩ := HardSphereFluctuations.Proofs.collision_freq_comparable_proof
  refine (integrable_weight_four.const_mul C).mono' (Lemma62.H2.measurable_freq.aestronglyMeasurable.mul
    integrable_weight.aestronglyMeasurable) (ae_of_all _ fun v => ?_)
  have hm := weightM_pos v
  have h0 : 0 ≤ (weightM v ^ 4)⁻¹ := (inv_pos.mpr (pow_pos hm 4)).le
  have h1 : weightM v * (weightM v ^ 4)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (pow_pos hm 4)]
    exact le_self_pow₀ (one_le_weightM v) (by norm_num)
  rw [Real.norm_of_nonneg (mul_nonneg (collisionFreq_pos v).le (sq_nonneg _))]
  calc collisionFreq v * ((weightM v ^ 4)⁻¹) ^ 2
      ≤ C * weightM v * ((weightM v ^ 4)⁻¹) ^ 2 := mul_le_mul_of_nonneg_right (h v).2 (sq_nonneg _)
    _ = C * (weightM v * (weightM v ^ 4)⁻¹) * (weightM v ^ 4)⁻¹ := by ring
    _ ≤ C * 1 * (weightM v ^ 4)⁻¹ := by gcongr
    _ = C * (weightM v ^ 4)⁻¹ := by ring

omit [CompleteSpace H] in
lemma norm_velFn_le_weight (F : VelY H) (v : Vec3) : ‖velFn F v‖ ≤ (weightM v ^ 4)⁻¹ * ‖F‖ := by
  rw [velFn, norm_smul, Real.norm_of_nonneg (inv_pos.mpr (pow_pos (weightM_pos v) 4)).le]
  exact mul_le_mul_of_nonneg_left (norm_apply_le F v) (inv_pos.mpr (pow_pos (weightM_pos v) 4)).le

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
lemma continuous_velY_apply : Continuous (fun q : VelY H × Vec3 => q.1 q.2) :=
  continuous_prod_of_continuous_lipschitzWith _ 1 (fun F => F.continuous) fun v =>
    LipschitzWith.of_dist_le_mul fun F G => by
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← VelY.sub_apply]
      exact norm_apply_le _ v

omit [CompleteSpace H] in
lemma continuous_velFn_uncurry : Continuous (fun q : VelY H × Vec3 => velFn q.1 q.2) :=
  (continuous_weight_inv.comp continuous_snd).smul continuous_velY_apply

omit [CompleteSpace H] in
lemma continuous_velFn_comp {X : Type} [TopologicalSpace X] {F : X → VelY H} {V : X → Vec3}
    (hF : Continuous F) (hV : Continuous V) : Continuous (fun x => velFn (F x) (V x)) := by
  have hp : Continuous fun x => (F x, V x) := hF.prodMk hV
  have h := (continuous_velFn_uncurry (H := H)).comp hp
  exact h

/-! ### The density of the dissipation -/

/-- `⟨f, n - κ⁻² f⟩` at the velocity `v`. -/
noncomputable def pairing (κ : ℝ) (F N : VelY H) (v : Vec3) : ℝ :=
  inner ℝ (velFn F v) (velFn N v - (κ ^ 2)⁻¹ • velFn F v)

omit [CompleteSpace H] in
lemma continuous_pairing {X : Type} [TopologicalSpace X] (κ : ℝ) {F N : X → VelY H} {V : X → Vec3}
    (hF : Continuous F) (hN : Continuous N) (hV : Continuous V) :
    Continuous (fun x => pairing κ (F x) (N x) (V x)) := by
  have h1 : Continuous fun x => velFn (F x) (V x) := continuous_velFn_comp hF hV
  have h2 : Continuous fun x => velFn (N x) (V x) := continuous_velFn_comp hN hV
  exact h1.inner (h2.sub (h1.const_smul _))

omit [CompleteSpace H] in
lemma abs_pairing_le (κ : ℝ) {F N : VelY H} {C : ℝ} (hF : ‖F‖ ≤ C) (hN : ‖N‖ ≤ C) (v : Vec3) :
    |pairing κ F N v| ≤ ((weightM v ^ 4)⁻¹) ^ 2 * (C * (C + (κ ^ 2)⁻¹ * C)) := by
  have hC : 0 ≤ C := (norm_nonneg F).trans hF
  have h0 : 0 ≤ (weightM v ^ 4)⁻¹ := (inv_pos.mpr (pow_pos (weightM_pos v) 4)).le
  have hk : 0 ≤ (κ ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg κ)
  have h1 : ‖velFn F v‖ ≤ (weightM v ^ 4)⁻¹ * C :=
    (norm_velFn_le_weight F v).trans (mul_le_mul_of_nonneg_left hF h0)
  have h2 : ‖velFn N v‖ ≤ (weightM v ^ 4)⁻¹ * C :=
    (norm_velFn_le_weight N v).trans (mul_le_mul_of_nonneg_left hN h0)
  have h3 : ‖velFn N v - (κ ^ 2)⁻¹ • velFn F v‖ ≤
      (weightM v ^ 4)⁻¹ * C + (κ ^ 2)⁻¹ * ((weightM v ^ 4)⁻¹ * C) := by
    refine (norm_sub_le _ _).trans (add_le_add h2 ?_)
    rw [norm_smul, Real.norm_of_nonneg hk]
    exact mul_le_mul_of_nonneg_left h1 hk
  calc |pairing κ F N v| ≤ ‖velFn F v‖ * ‖velFn N v - (κ ^ 2)⁻¹ • velFn F v‖ := abs_real_inner_le_norm _ _
    _ ≤ ((weightM v ^ 4)⁻¹ * C) * ((weightM v ^ 4)⁻¹ * C + (κ ^ 2)⁻¹ * ((weightM v ^ 4)⁻¹ * C)) :=
        mul_le_mul h1 h3 (norm_nonneg _) (mul_nonneg h0 hC)
    _ = ((weightM v ^ 4)⁻¹) ^ 2 * (C * (C + (κ ^ 2)⁻¹ * C)) := by ring

omit [CompleteSpace H] in
lemma integrable_norm_sq (F : VelY H) : Integrable (fun v => ‖velFn F v‖ ^ 2) := by
  have hcont : Continuous fun v => velFn F v := continuous_velFn_comp continuous_const continuous_id
  refine (integrable_weight.mul_const (‖F‖ ^ 2)).mono' (hcont.norm.pow 2).aestronglyMeasurable
    (ae_of_all _ fun v => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_velFn_le_weight F v) 2

end EnergyAux

open EnergyAux

set_option linter.unusedVariables false in
/-- In the translating frame a path given by Duhamel's formula is differentiable at every `v`:
`d/dt [g(t, · + t v / κ, v)] = (S - κ⁻² λ g)(t, · + t v / κ, v)`. -/
theorem duhamel_frame_deriv (A : SpaceAlgebra H) {κ T : ℝ} (hκ : 0 < κ) (hT : 0 < T) {G₀ : VelY H}
    {S : ℝ → Vec3 → H} {G : ℝ → VelY H} (hG : ContinuousOn G (Icc 0 T)) {v : Vec3}
    (hS : ContinuousOn (fun r => S r v) (Icc 0 T)) (h : IsDuhamel A κ T G₀ S G) :
    ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun r => A.shift ((-(r / κ)) • v) (velFn (G r) v))
      (A.shift ((-(t / κ)) • v) (S t v - ((κ ^ 2)⁻¹ * collisionFreq v) • velFn (G t) v)) (Icc 0 T) t := by
  intro t ht
  have hJ : ContinuousOn (fun r => Real.exp (collisionFreq v * r / κ ^ 2) •
      A.shift ((-(r / κ)) • v) (S r v)) (Icc 0 T) :=
    (by fun_prop : Continuous fun r : ℝ => Real.exp (collisionFreq v * r / κ ^ 2)).continuousOn.smul
      (continuousOn_shift_path A κ v hS)
  have hP := (hasDerivWithinAt_primitive hT hJ ht).const_add (velFn G₀ v)
  have hE : HasDerivWithinAt (fun r : ℝ => Real.exp (-(collisionFreq v * r / κ ^ 2)))
      (Real.exp (-(collisionFreq v * t / κ ^ 2)) * (-(collisionFreq v * 1 / κ ^ 2))) (Icc 0 T) t :=
    ((((hasDerivAt_id t).const_mul (collisionFreq v)).div_const (κ ^ 2)).neg.exp).hasDerivWithinAt
  have hprod := (hE.smul hP).congr (fun r hr => duhamel_frame A h v hr) (duhamel_frame A h v ht)
  refine hprod.congr_deriv ?_
  have hcancel : Real.exp (-(collisionFreq v * t / κ ^ 2)) * Real.exp (collisionFreq v * t / κ ^ 2) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hcoef : Real.exp (-(collisionFreq v * t / κ ^ 2)) * -(collisionFreq v * 1 / κ ^ 2) =
      -((κ ^ 2)⁻¹ * collisionFreq v) * Real.exp (-(collisionFreq v * t / κ ^ 2)) := by ring
  rw [map_sub, map_smul, duhamel_frame A h v ht, smul_smul, hcancel, one_smul, hcoef, mul_smul, sub_eq_add_neg]
  exact congrArg _ (neg_smul _ _)

namespace EnergyAux

/-- `d/dt ‖g(t, v)‖² = 2 λ ⟨g, N - κ⁻² g⟩` at every `v`. -/
lemma hasDerivWithinAt_norm_sq (A : SpaceAlgebra H) {κ T : ℝ} (hκ : 0 < κ) (hT : 0 < T) {G₀ : VelY H}
    {N G : ℝ → VelY H} (hG : ContinuousOn G (Icc 0 T)) (hN : ContinuousOn N (Icc 0 T))
    (h : IsDuhamel A κ T G₀ (fun r v => collisionFreq v • velFn (N r) v) G) (v : Vec3) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun r => ‖velFn (G r) v‖ ^ 2) (2 * collisionFreq v * pairing κ (G t) (N t) v)
      (Icc 0 T) t := by
  have hS : ContinuousOn (fun r => collisionFreq v • velFn (N r) v) (Icc 0 T) :=
    (continuousOn_velFn hN v).const_smul _
  have hd := (duhamel_frame_deriv A hκ hT hG hS h t ht).norm_sq
  simp only [LinearIsometry.norm_map, LinearIsometry.inner_map_map] at hd
  refine hd.congr_deriv ?_
  have hsplit : collisionFreq v • velFn (N t) v - ((κ ^ 2)⁻¹ * collisionFreq v) • velFn (G t) v =
      collisionFreq v • (velFn (N t) v - (κ ^ 2)⁻¹ • velFn (G t) v) := by
    rw [smul_sub, smul_smul, mul_comm (κ ^ 2)⁻¹]
  rw [hsplit, inner_smul_right, pairing, mul_assoc]

/-- The integrated form of the pointwise identity. -/
lemma norm_sq_eq_integral (A : SpaceAlgebra H) {κ T : ℝ} (hκ : 0 < κ) (hT : 0 < T) {G₀ : VelY H}
    {N G : ℝ → VelY H} (hG : ContinuousOn G (Icc 0 T)) (hN : ContinuousOn N (Icc 0 T))
    (h : IsDuhamel A κ T G₀ (fun r v => collisionFreq v • velFn (N r) v) G) {Ge Ne : ℝ → VelY H}
    (hGe : Continuous Ge) (hNe : Continuous Ne) (hGeq : ∀ r ∈ Icc 0 T, Ge r = G r)
    (hNeq : ∀ r ∈ Icc 0 T, Ne r = N r) (v : Vec3) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖velFn (G t) v‖ ^ 2 = ‖velFn (G 0) v‖ ^ 2 +
      2 * collisionFreq v * ∫ r in (0 : ℝ)..t, pairing κ (Ge r) (Ne r) v := by
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hderiv : ∀ r ∈ Icc 0 T, HasDerivWithinAt (fun r => ‖velFn (G r) v‖ ^ 2)
      (2 * collisionFreq v * pairing κ (Ge r) (Ne r) v) (Icc 0 T) r := fun r hr => by
    rw [hGeq r hr, hNeq r hr]
    exact hasDerivWithinAt_norm_sq A hκ hT hG hN h v hr
  have hcont : Continuous fun r => 2 * collisionFreq v * pairing κ (Ge r) (Ne r) v :=
    continuous_const.mul (continuous_pairing κ hGe hNe continuous_const)
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (fun r hr => ((hderiv r (hsub hr)).continuousWithinAt).mono hsub)
    (fun r hr => (hderiv r (hsub (Ioo_subset_Icc_self hr))).hasDerivAt
      (Icc_mem_nhds hr.1 (hr.2.trans_le ht.2))) (hcont.intervalIntegrable 0 t)
  rw [intervalIntegral.integral_const_mul] at key
  linarith

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- A path in `Y` on `[0, T]` extends to a bounded continuous path on `ℝ`. -/
lemma exists_extension {T : ℝ} (hT : 0 < T) {F : ℝ → VelY H} (hF : ContinuousOn F (Icc 0 T)) :
    ∃ (Fe : ℝ → VelY H) (C : ℝ), Continuous Fe ∧ (∀ r ∈ Icc 0 T, Fe r = F r) ∧ ∀ r, ‖Fe r‖ ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hF
  refine ⟨IccExtend hT.le (domRestrict (Icc 0 T) F), C, hF.domRestrict.Icc_extend', fun r hr => ?_, fun r => ?_⟩
  · rw [IccExtend_of_mem _ _ hr]; rfl
  · exact hC _ (projIcc 0 T hT.le r).2

omit [CompleteSpace H] in
/-- Differentiation under the integral over the velocities. -/
lemma hasDerivAt_integral_primitive {κ C t : ℝ} {Ge Ne : ℝ → VelY H} (hGe : Continuous Ge)
    (hNe : Continuous Ne) (hGC : ∀ r, ‖Ge r‖ ≤ C) (hNC : ∀ r, ‖Ne r‖ ≤ C) {f₀ : Vec3 → ℝ}
    (hf₀ : AEStronglyMeasurable f₀ volume)
    (hint : Integrable fun v => f₀ v + 2 * collisionFreq v * ∫ r in (0 : ℝ)..t, pairing κ (Ge r) (Ne r) v) :
    HasDerivAt (fun u => ∫ v : Vec3, f₀ v + 2 * collisionFreq v * ∫ r in (0 : ℝ)..u, pairing κ (Ge r) (Ne r) v)
      (∫ v : Vec3, 2 * collisionFreq v * pairing κ (Ge t) (Ne t) v) t := by
  have hfreq : AEStronglyMeasurable (fun v : Vec3 => 2 * collisionFreq v) volume :=
    (Lemma62.H2.measurable_freq.const_mul 2).aestronglyMeasurable
  have hunc : Continuous (Function.uncurry fun (v : Vec3) (r : ℝ) => pairing κ (Ge r) (Ne r) v) :=
    continuous_pairing κ (hGe.comp continuous_snd) (hNe.comp continuous_snd) continuous_fst
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ)
    (F' := fun u v => 2 * collisionFreq v * pairing κ (Ge u) (Ne u) v)
    (bound := fun v => collisionFreq v * ((weightM v ^ 4)⁻¹) ^ 2 * (2 * (C * (C + (κ ^ 2)⁻¹ * C))))
    Filter.univ_mem (Filter.Eventually.of_forall fun u => ?_) hint ?_ (ae_of_all _ fun v u _ => ?_)
    (integrable_freq_weight.mul_const _) (ae_of_all _ fun v u _ => ?_)).2
  · exact hf₀.add (hfreq.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      hunc 0 u).aestronglyMeasurable)
  · exact hfreq.mul (continuous_pairing κ continuous_const continuous_const
      continuous_id).aestronglyMeasurable
  · have hl := collisionFreq_pos v
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * collisionFreq v)]
    calc 2 * collisionFreq v * |pairing κ (Ge u) (Ne u) v|
        ≤ 2 * collisionFreq v * (((weightM v ^ 4)⁻¹) ^ 2 * (C * (C + (κ ^ 2)⁻¹ * C))) :=
          mul_le_mul_of_nonneg_left (abs_pairing_le κ (hGC u) (hNC u) v) (by positivity)
      _ = _ := by ring
  · have hc : Continuous fun r => pairing κ (Ge r) (Ne r) v := continuous_pairing κ hGe hNe continuous_const
    exact ((hc.integral_hasStrictDerivAt 0 u).hasDerivAt.const_mul (2 * collisionFreq v)).const_add (f₀ v)

end EnergyAux

/-- The energy identity `d/dt ‖g‖_X² = 2 ∫ λ ⟨g, N - κ⁻² g⟩ dv` for the source `λ N`. -/
theorem duhamel_energy (A : SpaceAlgebra H) {κ T : ℝ} (hκ : 0 < κ) (hT : 0 < T) {G₀ : VelY H}
    {N G : ℝ → VelY H} (hG : ContinuousOn G (Icc 0 T)) (hN : ContinuousOn N (Icc 0 T))
    (h : IsDuhamel A κ T G₀ (fun r v => collisionFreq v • velFn (N r) v) G) :
    ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun r => normXSq (velFn (G r)))
      (2 * ∫ v : Vec3, collisionFreq v * inner ℝ (velFn (G t) v)
        (velFn (N t) v - (κ ^ 2)⁻¹ • velFn (G t) v)) (Icc 0 T) t := by
  intro t ht
  obtain ⟨Ge, C₁, hGe, hGeq, hGC⟩ := exists_extension hT hG
  obtain ⟨Ne, C₂, hNe, hNeq, hNC⟩ := exists_extension hT hN
  have hrep : ∀ r ∈ Icc 0 T, ∀ v, ‖velFn (G r) v‖ ^ 2 = ‖velFn (G 0) v‖ ^ 2 +
      2 * collisionFreq v * ∫ u in (0 : ℝ)..r, pairing κ (Ge u) (Ne u) v := fun r hr v =>
    norm_sq_eq_integral A hκ hT hG hN h hGe hNe hGeq hNeq v hr
  have hX : ∀ r ∈ Icc 0 T, normXSq (velFn (G r)) = ∫ v : Vec3, ‖velFn (G 0) v‖ ^ 2 +
      2 * collisionFreq v * ∫ u in (0 : ℝ)..r, pairing κ (Ge u) (Ne u) v := fun r hr =>
    integral_congr_ae (ae_of_all _ (hrep r hr))
  have hd := hasDerivAt_integral_primitive (κ := κ) (C := max C₁ C₂) (t := t) hGe hNe
    (fun r => (hGC r).trans (le_max_left _ _)) (fun r => (hNC r).trans (le_max_right _ _))
    (integrable_norm_sq (G 0)).aestronglyMeasurable
    ((integrable_norm_sq (G t)).congr (ae_of_all _ (hrep t ht)))
  refine (hd.hasDerivWithinAt.congr hX (hX t ht)).congr_deriv ?_
  rw [← integral_const_mul, hGeq t ht, hNeq t ht]
  exact integral_congr_ae (ae_of_all _ fun v => mul_assoc _ _ _)

end HardSphereFluctuations.Proofs.Background
