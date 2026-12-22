-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.CoreSpaces
public import HardSphereFluctuations.Defs.AnalysisCore
public import HardSphereFluctuations.Defs.PaperInterfaces
import HardSphereFluctuations.Proofs.CarlemanAndSpeed
import HardSphereFluctuations.Proofs.CarlemanCompact
import HardSphereFluctuations.Proofs.CollisionInvariantsAndOperators
import HardSphereFluctuations.Proofs.ConcreteCollisionSystem
import HardSphereFluctuations.Proofs.OperatorAndBackground
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace HardSphereFluctuations.Proofs

open scoped BigOperators Matrix Pointwise
open Filter Topology MeasureTheory Set

/-! ### Polar coordinates, the map `ω ↦ -ω` on the sphere, and the loss integral

This file proves that the integral operator with the kernel (3.3) is the gain minus the exchange term of the hard-sphere
collision operator. It works with the definitions `carlemanKernel`, `collisionFreq`, `collisionMeasure3` and
`collisionDirichletIntegrand`. It also proves the three hypotheses of
`concrete_collision_operator_system_realization_proof`, which concern `b = 1`. -/

private instance : IsFiniteMeasure sphereMeasure3 := by
  refine ⟨?_⟩
  unfold sphereMeasure3
  rw [Measure.toSphere_apply_univ']
  exact ENNReal.mul_lt_top (by simp)
    (lt_of_le_of_lt (measure_mono Set.sdiff_subset) measure_ball_lt_top)

private instance : IsFiniteMeasure (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere := by
  refine ⟨?_⟩
  rw [Measure.toSphere_apply_univ']
  exact ENNReal.mul_lt_top (by simp)
    (lt_of_le_of_lt (measure_mono Set.sdiff_subset) measure_ball_lt_top)

private lemma measurable_slice {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {f : α × β → γ} (hf : Measurable f) (a : α) :
    Measurable (fun b => f (a, b)) :=
  hf.comp (measurable_const.prodMk measurable_id)

private lemma measurable_slice_right {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {f : α × β → γ} (hf : Measurable f) (b : β) :
    Measurable (fun a => f (a, b)) :=
  hf.comp (measurable_id.prodMk measurable_const)

private lemma measurable_reassoc_3 {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] {f : α × β × γ → δ} (hf : Measurable f) :
    Measurable (Function.uncurry fun (q : α × β) (c : γ) => f (q.1, q.2, c)) :=
  hf.comp ((measurable_fst.comp measurable_fst).prodMk
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd))

private lemma normSq3_nonneg_cci (v : Vec3) : 0 ≤ normSq3 v := by
  unfold normSq3 dot3
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

private lemma norm3_sq_cci (v : Vec3) : norm3 v ^ 2 = normSq3 v :=
  Real.sq_sqrt (normSq3_nonneg_cci v)

private lemma norm3_nonneg_cci (v : Vec3) : 0 ≤ norm3 v :=
  Real.sqrt_nonneg _

private lemma norm3_pos_of_ne_zero_cci {v : Vec3} (hv : v ≠ 0) : 0 < norm3 v := by
  have hpos : 0 < normSq3 v := by
    by_contra hle
    push Not at hle
    have h0 : normSq3 v = 0 := le_antisymm hle (normSq3_nonneg_cci v)
    apply hv; funext i
    have hsum : v 0 * v 0 + v 1 * v 1 + v 2 * v 2 = 0 := by
      simpa [normSq3, dot3, Fin.sum_univ_three] using h0
    match i with
    | 0 => change v 0 = 0; nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1), mul_self_nonneg (v 2)]
    | 1 => change v 1 = 0; nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1), mul_self_nonneg (v 2)]
    | 2 => change v 2 = 0; nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1), mul_self_nonneg (v 2)]
  exact Real.sqrt_pos.mpr hpos

private lemma collisionKernelB_nonneg (v w ω : Vec3) : 0 ≤ collisionKernelB v w ω :=
  le_max_left 0 _

private lemma unitMaxwellian_pos_cci (v : Vec3) : 0 < unitMaxwellian v := by
  unfold unitMaxwellian; positivity

private lemma unitMaxwellian_nonneg_cci (v : Vec3) : 0 ≤ unitMaxwellian v :=
  (unitMaxwellian_pos_cci v).le

private lemma norm_toLp_eq_norm3 (v : Vec3) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin 3))‖ = norm3 v := by
  rw [EuclideanSpace.norm_eq]
  unfold norm3 normSq3 dot3
  congr 1
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  ring

private lemma norm3_ofLp_eq_norm (x : EuclideanSpace ℝ (Fin 3)) :
    norm3 (WithLp.ofLp x) = ‖x‖ := by
  simpa using (norm_toLp_eq_norm3 (WithLp.ofLp x)).symm

private lemma norm3_unitSphere (ω : UnitSphere3) : norm3 (WithLp.ofLp ω.1) = 1 := by
  rw [norm3_ofLp_eq_norm]
  exact mem_sphere_zero_iff_norm.mp ω.2

private lemma normSq3_unitSphere (ω : UnitSphere3) : normSq3 (WithLp.ofLp ω.1) = 1 := by
  rw [← norm3_sq_cci, norm3_unitSphere]; norm_num

private lemma unitSphere_ne_zero (ω : UnitSphere3) : (WithLp.ofLp ω.1 : Vec3) ≠ 0 := by
  intro h0
  have h1 := norm3_unitSphere ω
  rw [h0] at h1
  have h2 : norm3 (0 : Vec3) = 0 := by simp [norm3, normSq3, dot3]
  linarith

private lemma collisionFreq_pos_cci (v : Vec3) : 0 < collisionFreq v := by
  obtain ⟨c₁, _, hc₁, _, hFreq⟩ := collision_freq_comparable_proof
  have hw : 1 ≤ weightM v := by
    unfold weightM
    rw [Real.le_sqrt (by norm_num) (by linarith [normSq3_nonneg_cci v])]
    linarith [normSq3_nonneg_cci v]
  nlinarith [(hFreq v).1]

/-- The unit vector `x / |x|` of a nonzero `x : Vec3`, as a point of the unit sphere. -/
private noncomputable def toUnitSphere3 {x : Vec3} (hx : x ≠ 0) : UnitSphere3 :=
  ⟨(norm3 x)⁻¹ • (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 3)), by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (norm3_pos_of_ne_zero_cci hx)),
      norm_toLp_eq_norm3, inv_mul_cancel₀ (norm3_pos_of_ne_zero_cci hx).ne']⟩

private lemma ofLp_toUnitSphere3 {x : Vec3} (hx : x ≠ 0) :
    WithLp.ofLp (toUnitSphere3 hx).1 = smul3 (norm3 x)⁻¹ x := by
  ext i; rfl

/-- Explicit 3×3 orthogonal matrix `R` whose first column is `v / |v|` for any `v ≠ 0`. -/
private noncomputable def orthMat3 (v : Vec3) : Fin 3 → Fin 3 → ℝ :=
  let nv := norm3 v
  let u0 : Vec3 := smul3 nv⁻¹ v
  let s := Real.sqrt ((u0 0) ^ 2 + (u0 1) ^ 2)
  let u1 : Vec3 :=
    fun i => match i with
    | 0 => if s = 0 then 1 else -(u0 1) / s
    | 1 => if s = 0 then 0 else u0 0 / s
    | 2 => 0
  let u2 : Vec3 :=
    fun i => match i with
    | 0 => u0 1 * u1 2 - u0 2 * u1 1
    | 1 => u0 2 * u1 0 - u0 0 * u1 2
    | 2 => u0 0 * u1 1 - u0 1 * u1 0
  fun i j =>
    match j with
    | 0 => u0 i
    | 1 => u1 i
    | 2 => u2 i

private lemma orthMat3_isOrthogonal (v : Vec3) (hv : v ≠ 0) :
    IsOrthogonal3 (orthMat3 v) := by
  have hnv : 0 < norm3 v := norm3_pos_of_ne_zero_cci hv
  set nv := norm3 v
  set u0 : Vec3 := smul3 nv⁻¹ v
  have hu0_norm : (u0 0) ^ 2 + (u0 1) ^ 2 + (u0 2) ^ 2 = 1 := by
    have hsq : (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 = nv ^ 2 := by
      have := norm3_sq_cci v; simp only [normSq3, dot3, Fin.sum_univ_three] at this; linarith
    simp only [u0, smul3]
    field_simp [hnv.ne']
    linarith
  set s := Real.sqrt ((u0 0) ^ 2 + (u0 1) ^ 2)
  have hs_sq : s ^ 2 = (u0 0) ^ 2 + (u0 1) ^ 2 := Real.sq_sqrt (by positivity)
  set u1 : Vec3 := fun i => match i with
    | 0 => if s = 0 then 1 else -(u0 1) / s
    | 1 => if s = 0 then 0 else u0 0 / s
    | 2 => 0
  have hu1_norm : (u1 0) ^ 2 + (u1 1) ^ 2 + (u1 2) ^ 2 = 1 := by
    by_cases hs : s = 0
    · simp [u1, hs]
    · simp only [u1, hs, ↓reduceIte]
      field_simp [hs]
      linarith
  have hu01 : u0 0 * u1 0 + u0 1 * u1 1 + u0 2 * u1 2 = 0 := by
    by_cases hs : s = 0
    · have h01 : (u0 0) ^ 2 + (u0 1) ^ 2 = 0 := by rw [← hs_sq, hs]; ring
      have h0 : u0 0 = 0 := by nlinarith [sq_nonneg (u0 0), sq_nonneg (u0 1)]
      simp [u1, hs, h0]
    · simp only [u1, hs, ↓reduceIte]
      field_simp [hs]; ring
  set u2 : Vec3 := fun i => match i with
    | 0 => u0 1 * u1 2 - u0 2 * u1 1
    | 1 => u0 2 * u1 0 - u0 0 * u1 2
    | 2 => u0 0 * u1 1 - u0 1 * u1 0
  have hu2_norm : (u2 0) ^ 2 + (u2 1) ^ 2 + (u2 2) ^ 2 = 1 := by
    change (u0 1 * u1 2 - u0 2 * u1 1) ^ 2 + (u0 2 * u1 0 - u0 0 * u1 2) ^ 2 +
      (u0 0 * u1 1 - u0 1 * u1 0) ^ 2 = 1
    nlinarith [hu0_norm, hu1_norm, hu01]
  have hu02 : u0 0 * u2 0 + u0 1 * u2 1 + u0 2 * u2 2 = 0 := by
    change u0 0 * (u0 1 * u1 2 - u0 2 * u1 1) + u0 1 * (u0 2 * u1 0 - u0 0 * u1 2) +
      u0 2 * (u0 0 * u1 1 - u0 1 * u1 0) = 0
    ring
  have hu12 : u1 0 * u2 0 + u1 1 * u2 1 + u1 2 * u2 2 = 0 := by
    change u1 0 * (u0 1 * u1 2 - u0 2 * u1 1) + u1 1 * (u0 2 * u1 0 - u0 0 * u1 2) +
      u1 2 * (u0 0 * u1 1 - u0 1 * u1 0) = 0
    ring
  intro a b
  simp only [dot3, applyMat3, orthMat3, Fin.sum_univ_three]
  change
    (u0 0 * a 0 + u1 0 * a 1 + u2 0 * a 2) * (u0 0 * b 0 + u1 0 * b 1 + u2 0 * b 2) +
    (u0 1 * a 0 + u1 1 * a 1 + u2 1 * a 2) * (u0 1 * b 0 + u1 1 * b 1 + u2 1 * b 2) +
    (u0 2 * a 0 + u1 2 * a 1 + u2 2 * a 2) * (u0 2 * b 0 + u1 2 * b 1 + u2 2 * b 2) =
    a 0 * b 0 + a 1 * b 1 + a 2 * b 2
  linear_combination
    (a 0 * b 0) * hu0_norm + (a 1 * b 1) * hu1_norm + (a 2 * b 2) * hu2_norm +
    (a 0 * b 1 + a 1 * b 0) * hu01 + (a 0 * b 2 + a 2 * b 0) * hu02 +
    (a 1 * b 2 + a 2 * b 1) * hu12

private lemma orthMat3_apply_e0 (v : Vec3) (hv : v ≠ 0) :
    applyMat3 (orthMat3 v) ![norm3 v, 0, 0] = v := by
  have hnv : 0 < norm3 v := norm3_pos_of_ne_zero_cci hv
  funext i
  have h0 : (![norm3 v, 0, 0] : Vec3) 0 = norm3 v := rfl
  have h1 : (![norm3 v, 0, 0] : Vec3) 1 = 0 := rfl
  have h2 : (![norm3 v, 0, 0] : Vec3) 2 = 0 := rfl
  simp only [applyMat3, Fin.sum_univ_three, h0, h1, h2, mul_zero, add_zero]
  change (norm3 v)⁻¹ * v i * norm3 v = v i
  field_simp [hnv.ne']

private lemma orthMat3_dot_v (v : Vec3) (hv : v ≠ 0) (z : Vec3) :
    dot3 v (applyMat3 (orthMat3 v) z) = norm3 v * z 0 := by
  calc dot3 v (applyMat3 (orthMat3 v) z)
      = dot3 (applyMat3 (orthMat3 v) ![norm3 v, 0, 0]) (applyMat3 (orthMat3 v) z) := by
          rw [orthMat3_apply_e0 v hv]
    _ = dot3 ![norm3 v, 0, 0] z := orthMat3_isOrthogonal v hv _ z
    _ = norm3 v * z 0 := by simp [dot3, Fin.sum_univ_three]

private lemma orthMat3_transpose_apply (R : Fin 3 → Fin 3 → ℝ) (hR : IsOrthogonal3 R) (v : Vec3) :
    applyMat3 R (applyMat3 (fun i j => R j i) v) = v := by
  have h1 : (Matrix.of R)ᵀ * Matrix.of R = 1 := by
    ext i j
    have hdot := hR (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ))
    have hL : dot3 (applyMat3 R (Pi.single i 1)) (applyMat3 R (Pi.single j 1)) =
        ((Matrix.of R)ᵀ * Matrix.of R) i j := by
      simp only [dot3, applyMat3, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hi : (∑ a : Fin 3, R k a * (Pi.single (M := fun _ => ℝ) i (1 : ℝ) a)) = R k i := by
        simp [Pi.single_apply]
      have hj : (∑ a : Fin 3, R k a * (Pi.single (M := fun _ => ℝ) j (1 : ℝ) a)) = R k j := by
        simp [Pi.single_apply]
      rw [hi, hj]
    have hR' : dot3 (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ)) =
        (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
      simp only [dot3, Pi.single_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    linarith
  have h2 : Matrix.of R * (Matrix.of R)ᵀ = 1 := mul_eq_one_comm.mp h1
  funext i
  have hrow : ∀ j : Fin 3, (∑ k : Fin 3, R i k * R j k) = if i = j then 1 else 0 := fun j => by
    have h := congrFun (congrFun h2 i) j
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply] using h
  simp only [applyMat3]
  calc ∑ k : Fin 3, R i k * ∑ j : Fin 3, R j k * v j
      = ∑ k : Fin 3, ∑ j : Fin 3, (R i k * R j k) * v j := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ j : Fin 3, (∑ k : Fin 3, R i k * R j k) * v j := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
    _ = ∑ j : Fin 3, (if i = j then (1 : ℝ) else 0) * v j := by
          refine Finset.sum_congr rfl fun j _ => by rw [hrow j]
    _ = v i := by simp

private lemma measurePreserving_applyMat3_cci
    (R : Fin 3 → Fin 3 → ℝ) (hR : IsOrthogonal3 R) :
    MeasurePreserving (applyMat3 R) volume volume := by
  let L : Vec3 →ₗ[ℝ] Vec3 :=
    { toFun := applyMat3 R
      map_add' := fun x y => by
        funext i; simp only [applyMat3, Pi.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      map_smul' := fun c x => by
        funext i; simp only [applyMat3, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring }
  let M : Matrix (Fin 3) (Fin 3) ℝ := fun i j => R i j
  have hMTM : M.transpose * M = 1 := by
    ext i j
    simp only [Matrix.one_apply, M]
    have h := hR (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ))
    have hL : dot3 (applyMat3 R (Pi.single i (1 : ℝ))) (applyMat3 R (Pi.single j (1 : ℝ))) =
        ∑ k : Fin 3, R k i * R k j := by
      simp only [dot3, applyMat3]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hi : (∑ m : Fin 3, R k m * (Pi.single (M := fun _ => ℝ) i (1 : ℝ) m)) = R k i := by
        simp [Pi.single_apply]
      have hj : (∑ m : Fin 3, R k m * (Pi.single (M := fun _ => ℝ) j (1 : ℝ) m)) = R k j := by
        simp [Pi.single_apply]
      rw [hi, hj]
    have hR' : dot3 (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ)) = if i = j then 1 else 0 := by
      simp only [dot3, Pi.single_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    change (∑ k : Fin 3, R k i * R k j) = if i = j then 1 else 0
    linarith
  have hdet_sq : M.det ^ 2 = 1 := by
    have h1 := congrArg Matrix.det hMTM
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
    nlinarith
  have habs_det : |LinearMap.det L| = 1 := by
    have hLeq : LinearMap.toMatrix' L = M := by
      ext i j; simp [LinearMap.toMatrix'_apply, L, applyMat3, M, Pi.single_apply]
    rw [← LinearMap.det_toMatrix', hLeq]
    have hpos : 0 ≤ |M.det| := abs_nonneg _
    nlinarith [sq_abs M.det, hdet_sq]
  have hdet_ne : LinearMap.det L ≠ 0 := by
    intro h0; rw [h0, abs_zero] at habs_det; norm_num at habs_det
  have hmp := Measure.addHaar_preimage_linearMap volume hdet_ne
  refine ⟨L.continuous_of_finiteDimensional.measurable, ?_⟩
  ext s hs
  change (Measure.map L volume) s = volume s
  rw [Measure.map_apply L.continuous_of_finiteDimensional.measurable hs]
  have hpre := hmp s
  rw [abs_inv, habs_det, inv_one, ENNReal.ofReal_one, one_mul] at hpre
  exact hpre

private noncomputable def vec3EquivC : Vec3 ≃ᵐ ℝ × (ℝ × ℝ) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
    ((MeasurableEquiv.refl ℝ).prodCongr
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).trans
        ((MeasurableEquiv.refl ℝ).prodCongr
          (MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)))))

private lemma vec3EquivC_mp :
    MeasurePreserving vec3EquivC (volume : Measure Vec3)
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) := by
  unfold vec3EquivC
  refine MeasurePreserving.trans (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0) ?_
  refine MeasurePreserving.prod (MeasurePreserving.id _) ?_
  refine MeasurePreserving.trans (volume_preserving_piFinSuccAbove (fun _ : Fin 2 => ℝ) 0) ?_
  refine MeasurePreserving.prod (MeasurePreserving.id _) ?_
  exact measurePreserving_piUnique (fun _ : Fin 1 => (volume : Measure ℝ))

private lemma vec3EquivC_symm_apply (a b c : ℝ) : vec3EquivC.symm (a, (b, c)) = ![a, b, c] := by
  funext i; fin_cases i <;> rfl

/-- Measure-preserving equivalence `Vec3 ≃ᵐ ℝ × EuclideanSpace ℝ (Fin 2)`. -/
private noncomputable def vec3ToProd2 : Vec3 ≃ᵐ ℝ × EuclideanSpace ℝ (Fin 2) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)))

private lemma vec3ToProd2_mp :
    MeasurePreserving vec3ToProd2 (volume : Measure Vec3)
      ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin 2)))) := by
  unfold vec3ToProd2
  refine MeasurePreserving.trans (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0) ?_
  exact MeasurePreserving.prod (MeasurePreserving.id _) (PiLp.volume_preserving_toLp (Fin 2))

private lemma vec3ToProd2_symm_apply (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    vec3ToProd2.symm (t, y) = ![t, y 0, y 1] := by
  funext i; fin_cases i <;> rfl

/-- Integrability of `exp(-|v|² / 4)` on `Vec3`. -/
private lemma integrable_exp_neg_normSq3_div_four :
    Integrable (fun w : Vec3 => Real.exp (-(normSq3 w) / 4)) volume := by
  have h1d : Integrable (fun x : ℝ => Real.exp (-(x ^ 2) / 4)) volume := by
    have h : Integrable (fun x : ℝ => Real.exp (-(1 / 4 : ℝ) * x ^ 2)) volume :=
      integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 4 by norm_num)
    exact h.congr (ae_of_all _ fun x => by ring_nf)
  have hp : Integrable (fun q : ℝ × (ℝ × ℝ) =>
      Real.exp (-(q.1 ^ 2) / 4) * (Real.exp (-(q.2.1 ^ 2) / 4) * Real.exp (-(q.2.2 ^ 2) / 4)))
      (volume.prod (volume.prod volume)) :=
    h1d.mul_prod (h1d.mul_prod h1d)
  have hcomp := (vec3EquivC_mp.integrable_comp_emb vec3EquivC.measurableEmbedding).mpr hp
  refine hcomp.congr (ae_of_all _ fun w => ?_)
  change Real.exp (-(w 0 ^ 2) / 4) * (Real.exp (-(w 1 ^ 2) / 4) * Real.exp (-(w 2 ^ 2) / 4)) =
    Real.exp (-(normSq3 w) / 4)
  rw [← Real.exp_add, ← Real.exp_add]; congr 1
  unfold normSq3 dot3; simp [Fin.sum_univ_three]; ring

/-- Polar coordinates for the `lintegral` on `EuclideanSpace ℝ (Fin n)`, `n ≥ 1`. -/
private lemma lintegral_polar_euclidean {n : ℕ} [NeZero n]
    {F : EuclideanSpace ℝ (Fin n) → ENNReal} (hF : Measurable F) :
    (∫⁻ x : EuclideanSpace ℝ (Fin n), F x ∂volume) =
      ∫⁻ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (n - 1)) * F (r • ω.1) ∂volume
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
  have hcompl :
      (∫⁻ x : EuclideanSpace ℝ (Fin n), F x ∂volume) =
        ∫⁻ x : ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set (EuclideanSpace ℝ (Fin n))),
          F x.1 ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).comap Subtype.val) := by
    calc (∫⁻ x : EuclideanSpace ℝ (Fin n), F x ∂volume)
        = ∫⁻ x in ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _), F x ∂volume := by
            rw [restrict_compl_singleton]
      _ = ∫⁻ x : ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _), F x.1 ∂(volume.comap Subtype.val) :=
            (lintegral_subtype_comap (measurableSet_singleton _).compl F).symm
  rw [hcompl]
  have hmp := (volume : Measure (EuclideanSpace ℝ (Fin n))).measurePreserving_homeomorphUnitSphereProd
  have hsymm := hmp.symm (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin n))).toMeasurableEquiv
  have h1 :
      (∫⁻ x : ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set (EuclideanSpace ℝ (Fin n))),
          F x.1 ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).comap Subtype.val)) =
        ∫⁻ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × Set.Ioi (0 : ℝ),
          F (p.2.1 • p.1.1)
          ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.prod
              (Measure.volumeIoiPow (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1))) := by
    have hcomp := hsymm.lintegral_comp
      (f := fun x : ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _) => F x.1)
      (hF.comp measurable_subtype_coe)
    rw [← hcomp]
    rfl
  rw [h1, hdim]
  have hmeas_prod : Measurable (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × Set.Ioi (0 : ℝ) =>
      F (p.2.1 • p.1.1)) :=
    hF.comp ((measurable_subtype_coe.comp measurable_snd).smul
      (measurable_subtype_coe.comp measurable_fst))
  rw [lintegral_prod _ hmeas_prod.aemeasurable]
  refine lintegral_congr fun ω => ?_
  change (∫⁻ r : Set.Ioi (0 : ℝ), F (r.1 • ω.1) ∂Measure.volumeIoiPow (n - 1)) = _
  have hwd : (∫⁻ r : Set.Ioi (0 : ℝ), F (r.1 • ω.1) ∂Measure.volumeIoiPow (n - 1)) =
      ∫⁻ r : Set.Ioi (0 : ℝ), ENNReal.ofReal (r.1 ^ (n - 1)) * F (r.1 • ω.1)
        ∂((volume : Measure ℝ).comap Subtype.val) := by
    unfold Measure.volumeIoiPow
    exact lintegral_withDensity_eq_lintegral_mul _
      (by fun_prop : Measurable fun r : Set.Ioi (0 : ℝ) => ENNReal.ofReal (r.1 ^ (n - 1)))
      (hF.comp (measurable_subtype_coe.smul measurable_const))
  rw [hwd]
  exact lintegral_subtype_comap measurableSet_Ioi
    (fun r : ℝ => ENNReal.ofReal (r ^ (n - 1)) * F (r • ω.1))

/-- `volume (-A) = volume A` for every set `A`, measurable or not. -/
private lemma measure_preimage_neg_eq (n : ℕ) (A : Set (EuclideanSpace ℝ (Fin n))) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))) (Neg.neg ⁻¹' A) = volume A := by
  have hmp := Measure.measurePreserving_neg (volume : Measure (EuclideanSpace ℝ (Fin n)))
  have h1 : (Measure.map (Homeomorph.neg (EuclideanSpace ℝ (Fin n))) volume) A =
      volume ((Homeomorph.neg (EuclideanSpace ℝ (Fin n))) ⁻¹' A) :=
    (Homeomorph.neg (EuclideanSpace ℝ (Fin n))).measurableEmbedding.map_apply volume A
  have h2 : Measure.map (Homeomorph.neg (EuclideanSpace ℝ (Fin n))) volume = volume := hmp.map_eq
  rw [h2] at h1
  exact h1.symm

/-- The map `ω ↦ -ω` on the unit sphere of `EuclideanSpace ℝ (Fin n)` preserves `volume.toSphere`. -/
private lemma measurePreserving_neg_toSphere' (n : ℕ) :
    MeasurePreserving
      (fun ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =>
        (⟨-ω.1, by simp [mem_sphere_zero_iff_norm.mp ω.2]⟩ :
          Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  set negS : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    fun ω => ⟨-ω.1, by simp [mem_sphere_zero_iff_norm.mp ω.2]⟩
  have hmeas : Measurable negS :=
    (measurable_neg.comp measurable_subtype_coe).subtype_mk
  refine ⟨hmeas, ?_⟩
  ext s hs
  rw [Measure.map_apply hmeas hs,
    Measure.toSphere_apply' _ (hmeas hs), Measure.toSphere_apply' _ hs]
  congr 1
  have hpre : Set.Ioo (0 : ℝ) 1 • (Subtype.val '' (negS ⁻¹' s)) =
      Neg.neg ⁻¹' (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
    ext x
    simp only [Set.mem_smul, Set.mem_image, Set.mem_preimage, negS]
    constructor
    · rintro ⟨r, hr, _, ⟨ω, hω, rfl⟩, rfl⟩
      exact ⟨r, hr, -ω.1, ⟨⟨-ω.1, by simp [mem_sphere_zero_iff_norm.mp ω.2]⟩,
        hω, rfl⟩, by simp [smul_neg]⟩
    · rintro ⟨r, hr, y, ⟨ω, hω, rfl⟩, hrx⟩
      refine ⟨r, hr, -ω.1, ⟨⟨-ω.1, by simp [mem_sphere_zero_iff_norm.mp ω.2]⟩,
        ?_, rfl⟩, ?_⟩
      · simpa using hω
      · rw [smul_neg, hrx, neg_neg]
  rw [hpre]
  exact measure_preimage_neg_eq n _

/-- 1D radial integral `∫_0^∞ r * exp(-r²/2) dr = 1`. -/
private lemma integral_Ioi_r_mul_exp_neg_sq_div_two :
    (∫ r in Set.Ioi (0 : ℝ), r * Real.exp (-(r ^ 2) / 2)) = 1 := by
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ => -Real.exp (-(t ^ 2) / 2)) (x * Real.exp (-(x ^ 2) / 2)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => -(t ^ 2) / 2) (-x) x := by
      have hp := (hasDerivAt_pow 2 x).neg.div_const 2
      convert hp using 1; ring
    have h2e : HasDerivAt (fun t : ℝ => Real.exp (-(t ^ 2) / 2)) (Real.exp (-(x ^ 2) / 2) * (-x)) x := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-(x ^ 2) / 2)).comp x h1
    have h2 : HasDerivAt (fun t : ℝ => -Real.exp (-(t ^ 2) / 2)) (-(Real.exp (-(x ^ 2) / 2) * (-x))) x :=
      h2e.neg
    convert h2 using 1; ring
  have hlim : Tendsto (fun t : ℝ => -Real.exp (-(t ^ 2) / 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => t ^ 2 / 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num : (0 : ℝ) < 2)
    have hsq : Tendsto (fun t : ℝ => -(t ^ 2) / 2) atTop atBot := by
      refine (tendsto_neg_atTop_atBot.comp h1).congr fun t => ?_
      simp [Function.comp_apply, neg_div]
    have h0 : Tendsto (fun t : ℝ => Real.exp (-(t ^ 2) / 2)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hsq
    simpa using h0.neg
  have hint : IntegrableOn (fun x : ℝ => x * Real.exp (-(x ^ 2) / 2)) (Set.Ioi 0) := by
    have h := integrable_rpow_mul_exp_neg_mul_sq (show (0 : ℝ) < 1 / 2 by norm_num)
      (show (-1 : ℝ) < 1 by norm_num)
    refine h.integrableOn.congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp only [Real.rpow_one]; ring_nf
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim
  have hval : (0 : ℝ) - (-Real.exp (-(0 ^ 2) / 2)) = 1 := by norm_num
  rw [hval] at hftc
  exact hftc

/-- 1D radial integral `∫_0^∞ r³ * exp(-r²/2) dr = 2`. -/
private lemma integral_Ioi_r_cube_mul_exp_neg_sq_div_two :
    (∫ r in Set.Ioi (0 : ℝ), r ^ 3 * Real.exp (-(r ^ 2) / 2)) = 2 := by
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ => -(t ^ 2 + 2) * Real.exp (-(t ^ 2) / 2))
        (x ^ 3 * Real.exp (-(x ^ 2) / 2)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => -(t ^ 2 + 2)) (-2 * x) x := by
      have hp := ((hasDerivAt_pow 2 x).add_const 2).neg
      convert hp using 1; ring
    have h2 : HasDerivAt (fun t : ℝ => -(t ^ 2) / 2) (-x) x := by
      have hp := (hasDerivAt_pow 2 x).neg.div_const 2
      convert hp using 1; ring
    have h2e : HasDerivAt (fun t : ℝ => Real.exp (-(t ^ 2) / 2)) (Real.exp (-(x ^ 2) / 2) * (-x)) x := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-(x ^ 2) / 2)).comp x h2
    have h3 : HasDerivAt (fun t : ℝ => -(t ^ 2 + 2) * Real.exp (-(t ^ 2) / 2))
        ((-2 * x) * Real.exp (-(x ^ 2) / 2) + -(x ^ 2 + 2) * (Real.exp (-(x ^ 2) / 2) * (-x))) x :=
      h1.mul h2e
    convert h3 using 1; ring
  have hlim : Tendsto (fun t : ℝ => -(t ^ 2 + 2) * Real.exp (-(t ^ 2) / 2)) atTop (𝓝 0) := by
    have hsub : Tendsto (fun t : ℝ => t ^ 2 / 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num : (0 : ℝ) < 2)
    have h1 : Tendsto (fun t : ℝ => t ^ 2 * Real.exp (-(t ^ 2) / 2)) atTop (𝓝 0) := by
      have hlimu : Tendsto (fun u : ℝ => u * Real.exp (-u)) atTop (𝓝 0) := by
        simpa [pow_one] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      have h2 := (hlimu.comp hsub).const_mul 2
      simp only [mul_zero] at h2
      refine h2.congr fun t => ?_
      simp only [Function.comp_apply, neg_div]; ring
    have h2 : Tendsto (fun t : ℝ => 2 * Real.exp (-(t ^ 2) / 2)) atTop (𝓝 0) := by
      have hsq : Tendsto (fun t : ℝ => -(t ^ 2) / 2) atTop atBot := by
        refine (tendsto_neg_atTop_atBot.comp hsub).congr fun t => ?_
        simp [Function.comp_apply, neg_div]
      simpa using (Real.tendsto_exp_atBot.comp hsq).const_mul 2
    have hsum := (h1.add h2).neg
    simp only [add_zero, neg_zero] at hsum
    exact hsum.congr fun t => by ring
  have hint : IntegrableOn (fun x : ℝ => x ^ 3 * Real.exp (-(x ^ 2) / 2)) (Set.Ioi 0) := by
    have h := integrable_rpow_mul_exp_neg_mul_sq (show (0 : ℝ) < 1 / 2 by norm_num)
      (show (-1 : ℝ) < 3 by norm_num)
    refine h.integrableOn.congr_fun (fun x _ => ?_) measurableSet_Ioi
    have hpow : x ^ (3 : ℝ) = x ^ (3 : ℕ) := Real.rpow_natCast x 3
    change x ^ (3 : ℝ) * Real.exp (-(1 / 2 : ℝ) * x ^ 2) = x ^ (3 : ℕ) * Real.exp (-(x ^ 2) / 2)
    rw [hpow]; ring_nf
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim
  have hval : (0 : ℝ) - (-(0 ^ 2 + 2) * Real.exp (-(0 ^ 2) / 2)) = 2 := by norm_num
  rw [hval] at hftc
  exact hftc

private lemma lintegral_Ioi_r_cube_mul_exp :
    (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ 3 * Real.exp (-(r ^ 2) / 2)) ∂volume) =
      ENNReal.ofReal 2 := by
  have hint : IntegrableOn (fun r : ℝ => r ^ 3 * Real.exp (-(r ^ 2) / 2)) (Set.Ioi 0) := by
    have h := integrable_rpow_mul_exp_neg_mul_sq (show (0 : ℝ) < 1 / 2 by norm_num)
      (show (-1 : ℝ) < 3 by norm_num)
    refine h.integrableOn.congr_fun (fun x _ => ?_) measurableSet_Ioi
    have hpow : x ^ (3 : ℝ) = x ^ (3 : ℕ) := Real.rpow_natCast x 3
    change x ^ (3 : ℝ) * Real.exp (-(1 / 2 : ℝ) * x ^ 2) = x ^ (3 : ℕ) * Real.exp (-(x ^ 2) / 2)
    rw [hpow]; ring_nf
  rw [← ofReal_integral_eq_lintegral_ofReal hint]
  · rw [integral_Ioi_r_cube_mul_exp_neg_sq_div_two]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact mul_nonneg (pow_nonneg hr.le 3) (Real.exp_pos _).le

private lemma lintegral_exp_neg_sq_div_two_shift (c : ℝ) :
    (∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-((c - y) ^ 2) / 2)) ∂volume) =
      ENNReal.ofReal (Real.sqrt (2 * Real.pi)) := by
  have hmp : MeasurePreserving (fun y : ℝ => c - y) volume volume :=
    Measure.measurePreserving_sub_left volume c
  have h1 :
      (∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-((c - y) ^ 2) / 2)) ∂volume) =
        ∫⁻ u : ℝ, ENNReal.ofReal (Real.exp (-(u ^ 2) / 2)) ∂volume :=
    hmp.lintegral_comp (f := fun u : ℝ => ENNReal.ofReal (Real.exp (-(u ^ 2) / 2)))
      (by fun_prop)
  rw [h1]
  have hint : Integrable (fun u : ℝ => Real.exp (-(u ^ 2) / 2)) := by
    have h : Integrable (fun u : ℝ => Real.exp (-(1 / 2 : ℝ) * u ^ 2)) volume :=
      integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 2 by norm_num)
    exact h.congr (ae_of_all _ fun u => by ring_nf)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  have hval : (∫ u : ℝ, Real.exp (-(u ^ 2) / 2)) = Real.sqrt (2 * Real.pi) := by
    have h := integral_gaussian (1 / 2 : ℝ)
    have heq : (∫ u : ℝ, Real.exp (-(u ^ 2) / 2)) = ∫ u : ℝ, Real.exp (-(1 / 2 : ℝ) * u ^ 2) :=
      integral_congr_ae (ae_of_all _ fun u => by ring_nf)
    rw [heq, h]; congr 1; ring
  rw [hval]

/-- An integral over the sphere as a Gaussian integral. For measurable `H : UnitSphere3 → ENNReal`,
`2 * ∫_{S²} H dσ = ∫_{ℝ³} |x| exp(-|x|²/2) H(x/|x|) dx`. -/
private lemma two_mul_lintegral_sphere3 {H : UnitSphere3 → ENNReal} (hH : Measurable H) :
    ENNReal.ofReal 2 * (∫⁻ ω : UnitSphere3, H ω ∂sphereMeasure3) =
      ∫⁻ x : Vec3,
        (if hx : x = 0 then (0 : ENNReal) else
          ENNReal.ofReal (norm3 x * Real.exp (-(normSq3 x) / 2)) *
            H (toUnitSphere3 hx)) ∂volume := by
  let F : EuclideanSpace ℝ (Fin 3) → ENNReal := fun x =>
    if hx : x = 0 then 0 else
      ENNReal.ofReal (‖x‖ * Real.exp (-(‖x‖ ^ 2) / 2)) *
        H (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin 3)) ⟨x, hx⟩).1
  have hFmeas : Measurable F := by
    have h0 : MeasurableSet ({(0 : EuclideanSpace ℝ (Fin 3))} : Set _) := measurableSet_singleton 0
    refine measurable_of_restrict_of_restrict_compl h0 ?_ ?_
    · have heq : ({(0 : EuclideanSpace ℝ (Fin 3))} : Set _).domRestrict F = fun _ => 0 := by
        ext ⟨x, hx⟩; simp [Set.domRestrict, Set.mem_singleton_iff.mp hx, F]
      rw [heq]; exact measurable_const
    · have heq : ({(0 : EuclideanSpace ℝ (Fin 3))}ᶜ : Set _).domRestrict F = fun x =>
          ENNReal.ofReal (‖x.1‖ * Real.exp (-(‖x.1‖ ^ 2) / 2)) *
            H (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin 3)) x).1 := by
        ext ⟨x, hx⟩
        have hx0 : x ≠ 0 := hx
        simp [Set.domRestrict, F, hx0]
      rw [heq]
      refine Measurable.mul (by fun_prop) (hH.comp (measurable_fst.comp
        (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin 3))).measurable))
  have hpol := lintegral_polar_euclidean (n := 3) hFmeas
  have hpol_rhs :
      (∫⁻ ω : UnitSphere3,
        ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (3 - 1)) * F (r • ω.1) ∂volume ∂sphereMeasure3) =
      ENNReal.ofReal 2 * ∫⁻ ω : UnitSphere3, H ω ∂sphereMeasure3 := by
    rw [← lintegral_const_mul _ hH]
    refine lintegral_congr fun ω => ?_
    have hinner :
        (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (3 - 1)) * F (r • ω.1) ∂volume) =
          ∫⁻ r in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (r ^ 3 * Real.exp (-(r ^ 2) / 2)) * H ω ∂volume := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      have hr0 : 0 < r := hr
      have hω1 : ‖ω.1‖ = 1 := mem_sphere_zero_iff_norm.mp ω.2
      have hne : r • ω.1 ≠ 0 :=
        smul_ne_zero hr0.ne' (by intro h0; rw [h0, norm_zero] at hω1; norm_num at hω1)
      have hnorm : ‖r • ω.1‖ = r := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0, hω1, mul_one]
      have hunit : (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin 3)) ⟨r • ω.1, hne⟩).1 = ω := by
        have h := (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin 3))).apply_symm_apply (ω, ⟨r, hr0⟩)
        exact congrArg Prod.fst h
      simp only [F, hne, ↓reduceDIte, hnorm, hunit, ← mul_assoc]
      rw [← ENNReal.ofReal_mul (pow_nonneg hr0.le _)]
      congr 2; ring
    rw [hinner, lintegral_mul_const _ (by fun_prop), lintegral_Ioi_r_cube_mul_exp]
  have hmp : MeasurePreserving (WithLp.toLp 2 : Vec3 → EuclideanSpace ℝ (Fin 3)) volume volume :=
    PiLp.volume_preserving_toLp (Fin 3)
  rw [← hpol_rhs]
  change (∫⁻ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (3 - 1)) * F (r • ω.1) ∂volume
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) = _
  rw [← hpol, ← hmp.lintegral_comp hFmeas]
  refine lintegral_congr fun x => ?_
  by_cases hx : x = 0
  · subst hx; simp [F]
  · have htx : (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 3)) ≠ 0 := fun h => hx (by
      have := congrArg WithLp.ofLp h; simpa using this)
    have hunit_eq : (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin 3))
        ⟨WithLp.toLp 2 x, htx⟩).1 = toUnitSphere3 hx := by
      have hnx : 0 < norm3 x := norm3_pos_of_ne_zero_cci hx
      have hsymm : (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin 3))).symm
          (toUnitSphere3 hx, ⟨norm3 x, hnx⟩) = ⟨WithLp.toLp 2 x, htx⟩ := by
        ext i
        change (norm3 x) * ((norm3 x)⁻¹ * x i) = x i
        rw [← mul_assoc, mul_inv_cancel₀ hnx.ne', one_mul]
      rw [← hsymm, Homeomorph.apply_symm_apply]
    simp only [F, hx, htx, ↓reduceDIte, norm_toLp_eq_norm3, norm3_sq_cci, hunit_eq]

/-- `∫_{S²} max 0 (a · ω) dσ(ω) = π |a|`. -/
public lemma sphere_pos_dot_lintegral (a : Vec3) :
    (∫⁻ ω : UnitSphere3, ENNReal.ofReal (max 0 (dot3 a (WithLp.ofLp ω.1))) ∂sphereMeasure3) =
      ENNReal.ofReal (Real.pi * norm3 a) := by
  by_cases ha : a = 0
  · subst ha
    have h0 : norm3 (0 : Vec3) = 0 := by simp [norm3, normSq3, dot3]
    simp [dot3, h0]
  · have hmeasH : Measurable (fun ω : UnitSphere3 =>
        ENNReal.ofReal (max 0 (dot3 a (WithLp.ofLp ω.1)))) := by
      have hω : Continuous (fun ω : UnitSphere3 => (WithLp.ofLp ω.1 : Vec3)) :=
        (PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).comp continuous_subtype_val
      have hdot : Continuous (fun ω : UnitSphere3 => dot3 a (WithLp.ofLp ω.1)) :=
        continuous_finsetSum _ fun i _ => continuous_const.mul ((continuous_apply i).comp hω)
      exact (continuous_const.max hdot).measurable.ennreal_ofReal
    have htwo := two_mul_lintegral_sphere3 hmeasH
    have hrhs1 :
        (∫⁻ x : Vec3,
          (if hx : x = 0 then (0 : ENNReal) else
            ENNReal.ofReal (norm3 x * Real.exp (-(normSq3 x) / 2)) *
              ENNReal.ofReal (max 0 (dot3 a (WithLp.ofLp (toUnitSphere3 hx).1)))) ∂volume) =
        ∫⁻ x : Vec3, ENNReal.ofReal (max 0 (dot3 a x) * Real.exp (-(normSq3 x) / 2)) ∂volume := by
      refine lintegral_congr fun x => ?_
      by_cases hx : x = 0
      · subst hx; simp [dot3]
      · simp only [hx, ↓reduceDIte, ofLp_toUnitSphere3 hx]
        have hnx : 0 < norm3 x := norm3_pos_of_ne_zero_cci hx
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hdot : dot3 a (smul3 (norm3 x)⁻¹ x) = (norm3 x)⁻¹ * dot3 a x := by
          unfold dot3 smul3; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        have hmax : norm3 x * max 0 ((norm3 x)⁻¹ * dot3 a x) = max 0 (dot3 a x) := by
          rw [mul_max_of_nonneg _ _ hnx.le, mul_zero, ← mul_assoc,
            mul_inv_cancel₀ hnx.ne', one_mul]
        rw [hdot]
        calc norm3 x * Real.exp (-(normSq3 x) / 2) * max 0 ((norm3 x)⁻¹ * dot3 a x)
            = (norm3 x * max 0 ((norm3 x)⁻¹ * dot3 a x)) * Real.exp (-(normSq3 x) / 2) := by ring
          _ = max 0 (dot3 a x) * Real.exp (-(normSq3 x) / 2) := by rw [hmax]
    rw [hrhs1] at htwo
    have hR := orthMat3_isOrthogonal a ha
    have hmpR := measurePreserving_applyMat3_cci (orthMat3 a) hR
    have hmeasF : Measurable (fun x : Vec3 =>
        ENNReal.ofReal (max 0 (dot3 a x) * Real.exp (-(normSq3 x) / 2))) := by
      have hdot : Continuous (fun x : Vec3 => dot3 a x) :=
        continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)
      have hns : Continuous (fun x : Vec3 => normSq3 x) := by unfold normSq3 dot3; fun_prop
      exact ((continuous_const.max hdot).mul
        (Real.continuous_exp.comp ((hns.neg).div_const 2))).measurable.ennreal_ofReal
    rw [← hmpR.lintegral_comp hmeasF] at htwo
    have hrot :
        (∫⁻ z : Vec3, ENNReal.ofReal (max 0 (dot3 a (applyMat3 (orthMat3 a) z)) *
          Real.exp (-(normSq3 (applyMat3 (orthMat3 a) z)) / 2)) ∂volume) =
        ENNReal.ofReal (2 * (Real.pi * norm3 a)) := by
      have hcongr :
          (∫⁻ z : Vec3, ENNReal.ofReal (max 0 (dot3 a (applyMat3 (orthMat3 a) z)) *
            Real.exp (-(normSq3 (applyMat3 (orthMat3 a) z)) / 2)) ∂volume) =
          ∫⁻ z : Vec3,
            ENNReal.ofReal (norm3 a) *
              (ENNReal.ofReal (max 0 (z 0) * Real.exp (-(z 0 ^ 2) / 2)) *
               (ENNReal.ofReal (Real.exp (-(z 1 ^ 2) / 2)) *
                ENNReal.ofReal (Real.exp (-(z 2 ^ 2) / 2)))) ∂volume := by
        refine lintegral_congr fun z => ?_
        have hdot := orthMat3_dot_v a ha z
        have hns : normSq3 (applyMat3 (orthMat3 a) z) = z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 := by
          unfold normSq3; rw [hR z z]; simp [dot3, Fin.sum_univ_three, sq]
        rw [hdot, hns]
        have hna : 0 ≤ norm3 a := norm3_nonneg_cci a
        have hmax : max 0 (norm3 a * z 0) = norm3 a * max 0 (z 0) := by
          rw [mul_max_of_nonneg _ _ hna, mul_zero]
        rw [hmax, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← ENNReal.ofReal_mul (mul_nonneg (le_max_left 0 _) (Real.exp_pos _).le),
          ← ENNReal.ofReal_mul hna]
        congr 1
        have hexp : Real.exp (-(z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) / 2) =
            Real.exp (-(z 0 ^ 2) / 2) * (Real.exp (-(z 1 ^ 2) / 2) * Real.exp (-(z 2 ^ 2) / 2)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        rw [hexp]; ring
      rw [hcongr, ← vec3EquivC_mp.symm.lintegral_comp (by fun_prop)]
      have hrew : (fun q : ℝ × (ℝ × ℝ) =>
          ENNReal.ofReal (norm3 a) *
            (ENNReal.ofReal (max 0 ((vec3EquivC.symm q) 0) * Real.exp (-(((vec3EquivC.symm q) 0) ^ 2) / 2)) *
             (ENNReal.ofReal (Real.exp (-(((vec3EquivC.symm q) 1) ^ 2) / 2)) *
              ENNReal.ofReal (Real.exp (-(((vec3EquivC.symm q) 2) ^ 2) / 2))))) =
          fun q => ENNReal.ofReal (norm3 a) *
            (ENNReal.ofReal (max 0 q.1 * Real.exp (-(q.1 ^ 2) / 2)) *
             (ENNReal.ofReal (Real.exp (-(q.2.1 ^ 2) / 2)) *
              ENNReal.ofReal (Real.exp (-(q.2.2 ^ 2) / 2)))) := by
        ext ⟨t, y1, y2⟩; simp [vec3EquivC_symm_apply]
      rw [hrew, lintegral_prod _ (by fun_prop)]
      have hG : (∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-(y ^ 2) / 2)) ∂volume) =
          ENNReal.ofReal (Real.sqrt (2 * Real.pi)) := by
        simpa using lintegral_exp_neg_sq_div_two_shift 0
      have hinner : ∀ t : ℝ,
          (∫⁻ p : ℝ × ℝ,
            ENNReal.ofReal (norm3 a) *
              (ENNReal.ofReal (max 0 t * Real.exp (-(t ^ 2) / 2)) *
               (ENNReal.ofReal (Real.exp (-(p.1 ^ 2) / 2)) *
                ENNReal.ofReal (Real.exp (-(p.2 ^ 2) / 2)))) ∂volume.prod volume) =
          ENNReal.ofReal (norm3 a) *
            (ENNReal.ofReal (max 0 t * Real.exp (-(t ^ 2) / 2)) *
              ENNReal.ofReal (2 * Real.pi)) := fun t => by
        rw [lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ (by fun_prop),
          lintegral_prod _ (by fun_prop)]
        simp_rw [lintegral_const_mul _ (by fun_prop : Measurable fun y : ℝ =>
          ENNReal.ofReal (Real.exp (-(y ^ 2) / 2))), hG]
        rw [lintegral_mul_const _ (by fun_prop), hG,
          ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.mul_self_sqrt (by positivity)]
      simp_rw [hinner]
      rw [lintegral_const_mul _ (by fun_prop), lintegral_mul_const _ (by fun_prop)]
      have ht1 : (∫⁻ t : ℝ, ENNReal.ofReal (max 0 t * Real.exp (-(t ^ 2) / 2)) ∂volume) = 1 := by
        have hcompl : (∫⁻ t : ℝ, ENNReal.ofReal (max 0 t * Real.exp (-(t ^ 2) / 2)) ∂volume) =
            ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t * Real.exp (-(t ^ 2) / 2)) ∂volume := by
          rw [← lintegral_indicator measurableSet_Ioi]
          refine lintegral_congr fun t => ?_
          by_cases ht : 0 < t
          · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr ht), max_eq_right ht.le]
          · push Not at ht
            rw [Set.indicator_of_notMem (show t ∉ Set.Ioi (0 : ℝ) from not_lt.mpr ht), max_eq_left ht]; simp
        rw [hcompl]
        have hint : IntegrableOn (fun t : ℝ => t * Real.exp (-(t ^ 2) / 2)) (Set.Ioi 0) := by
          have h := integrable_rpow_mul_exp_neg_mul_sq (show (0 : ℝ) < 1 / 2 by norm_num)
            (show (-1 : ℝ) < 1 by norm_num)
          refine h.integrableOn.congr_fun (fun t _ => ?_) measurableSet_Ioi
          change t ^ (1 : ℝ) * Real.exp (-(1 / 2 : ℝ) * t ^ 2) = t * Real.exp (-(t ^ 2) / 2)
          rw [Real.rpow_one]; ring_nf
        rw [← ofReal_integral_eq_lintegral_ofReal hint
          (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; exact mul_nonneg ht.le (Real.exp_pos _).le)]
        rw [integral_Ioi_r_mul_exp_neg_sq_div_two, ENNReal.ofReal_one]
      rw [ht1, one_mul, ← ENNReal.ofReal_mul (norm3_nonneg_cci a)]
      congr 1; ring
    rw [hrot, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)] at htwo
    exact (ENNReal.mul_right_inj (by simp) ENNReal.ofReal_ne_top).mp htwo

public lemma sphere_pos_dot_integral (a : Vec3) :
    (∫ ω : UnitSphere3, max 0 (dot3 a (WithLp.ofLp ω.1)) ∂sphereMeasure3) =
      Real.pi * norm3 a := by
  have hle := sphere_pos_dot_lintegral a
  have hmeas : AEStronglyMeasurable (fun ω : UnitSphere3 => max 0 (dot3 a (WithLp.ofLp ω.1)))
      sphereMeasure3 := by
    have hω : Continuous (fun ω : UnitSphere3 => (WithLp.ofLp ω.1 : Vec3)) :=
      (PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).comp continuous_subtype_val
    have hdot : Continuous (fun ω : UnitSphere3 => dot3 a (WithLp.ofLp ω.1)) :=
      continuous_finsetSum _ fun i _ => continuous_const.mul ((continuous_apply i).comp hω)
    exact (continuous_const.max hdot).aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => le_max_left 0 _) hmeas, hle,
    ENNReal.toReal_ofReal (mul_nonneg Real.pi_pos.le (norm3_nonneg_cci a))]

/-! ### The two gain terms and the exchange term as integrals with a kernel -/

/-- Change of variables `v_* = v - R z` for `carleman_gain_v'_lintegral`, at a fixed unit vector `ωv`. The matrix `R` is
orthogonal, and its first column is `ωv`. -/
private lemma carleman_gain_v'_inner_rot (v ωv : Vec3) (hω1 : norm3 ωv = 1) (hωsq : dot3 ωv ωv = 1)
    (R : Fin 3 → Fin 3 → ℝ) (hR : IsOrthogonal3 R)
    (hRdot : ∀ z : Vec3, dot3 ωv (applyMat3 R z) = norm3 ωv * z 0)
    {g : Vec3 → ENNReal} (hg : Measurable g) :
    (∫⁻ vStar : Vec3,
        ENNReal.ofReal (collisionKernelB v vStar ωv * unitMaxwellian vStar) *
          g (postCollisionV v vStar ωv) ∂volume) =
      ∫⁻ t in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (t ^ 2) *
          (ENNReal.ofReal ((Real.sqrt (2 * Real.pi) * t)⁻¹ *
            Real.exp (-((dot3 (sub3 v (smul3 t ωv)) ωv) ^ 2) / 2)) *
            g (sub3 v (smul3 t ωv))) ∂volume := by
  have hmpSub : MeasurePreserving (fun u : Vec3 => sub3 v u) volume volume := by
    have h : (fun u : Vec3 => sub3 v u) = fun u => v - u := by ext u i; rfl
    rw [h]; exact Measure.measurePreserving_sub_left volume v
  have hmpR : MeasurePreserving (applyMat3 R) volume volume := measurePreserving_applyMat3_cci R hR
  have hmeasV : Measurable (fun vStar : Vec3 =>
      ENNReal.ofReal (collisionKernelB v vStar ωv * unitMaxwellian vStar) *
        g (postCollisionV v vStar ωv)) := by
    have hsub : Continuous (fun vStar : Vec3 => sub3 v vStar) :=
      continuous_pi fun i => continuous_const.sub (continuous_apply i)
    have hdot : Continuous (fun vStar : Vec3 => dot3 (sub3 v vStar) ωv) :=
      continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hsub).mul continuous_const
    have hM : Continuous (fun vStar : Vec3 => unitMaxwellian vStar) := by
      have hns : Continuous (fun x : Vec3 => normSq3 x) := by unfold normSq3 dot3; fun_prop
      exact continuous_const.mul (Real.continuous_exp.comp ((hns.neg).div_const 2))
    have hv' : Continuous (fun vStar : Vec3 => postCollisionV v vStar ωv) :=
      continuous_pi fun i => continuous_const.sub (hdot.mul continuous_const)
    exact (((continuous_const.max hdot).mul hM).measurable.ennreal_ofReal).mul (hg.comp hv'.measurable)
  have hstep1 := hmpSub.lintegral_comp hmeasV
  have hstep2 := hmpR.lintegral_comp (hmeasV.comp hmpSub.measurable)
  dsimp only [Function.comp_def] at hstep1 hstep2
  rw [← hstep1, ← hstep2]
  set a : Vec3 := applyMat3 (fun i j => R j i) v
  have hva : applyMat3 R a = v := orthMat3_transpose_apply R hR v
  have ha0 : a 0 = dot3 v ωv := by
    have h := hRdot a
    rw [hva, hω1, one_mul] at h
    calc a 0 = dot3 ωv v := h.symm
      _ = dot3 v ωv := by unfold dot3; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hcongr :
      (∫⁻ z : Vec3,
        ENNReal.ofReal (collisionKernelB v (sub3 v (applyMat3 R z)) ωv *
          unitMaxwellian (sub3 v (applyMat3 R z))) *
          g (postCollisionV v (sub3 v (applyMat3 R z)) ωv) ∂volume) =
      ∫⁻ z : Vec3,
        (ENNReal.ofReal (max 0 (z 0) * (2 * Real.pi) ^ (-(3 : ℝ) / 2) *
            Real.exp (-((a 0 - z 0) ^ 2) / 2)) * g (sub3 v (smul3 (z 0) ωv))) *
          (ENNReal.ofReal (Real.exp (-((a 1 - z 1) ^ 2) / 2)) *
           ENNReal.ofReal (Real.exp (-((a 2 - z 2) ^ 2) / 2))) ∂volume := by
    refine lintegral_congr fun z => ?_
    have hsub_eq : sub3 v (sub3 v (applyMat3 R z)) = applyMat3 R z := by funext i; simp [sub3]
    have hdot_eq : dot3 (sub3 v (sub3 v (applyMat3 R z))) ωv = z 0 := by
      rw [hsub_eq]
      have h := hRdot z
      rw [hω1, one_mul] at h
      calc dot3 (applyMat3 R z) ωv = dot3 ωv (applyMat3 R z) := by
            unfold dot3; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
        _ = z 0 := h
    have hv'_eq : postCollisionV v (sub3 v (applyMat3 R z)) ωv = sub3 v (smul3 (z 0) ωv) := by
      funext i; simp [postCollisionV, hdot_eq, sub3, smul3]
    have hns_eq : normSq3 (sub3 v (applyMat3 R z)) =
        (a 0 - z 0) ^ 2 + (a 1 - z 1) ^ 2 + (a 2 - z 2) ^ 2 := by
      have hsubR : sub3 v (applyMat3 R z) = applyMat3 R (sub3 a z) := by
        rw [← hva]; funext i
        simp only [sub3, applyMat3, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hsubR]; unfold normSq3; rw [hR (sub3 a z) (sub3 a z)]
      simp [dot3, sub3, Fin.sum_univ_three, sq]
    rw [hv'_eq]
    unfold collisionKernelB unitMaxwellian
    rw [hdot_eq, hns_eq]
    have hexp : Real.exp (-((a 0 - z 0) ^ 2 + (a 1 - z 1) ^ 2 + (a 2 - z 2) ^ 2) / 2) =
        Real.exp (-((a 0 - z 0) ^ 2) / 2) *
          (Real.exp (-((a 1 - z 1) ^ 2) / 2) * Real.exp (-((a 2 - z 2) ^ 2) / 2)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hsplit : max 0 (z 0) * ((2 * Real.pi) ^ (-(3 : ℝ) / 2) *
          Real.exp (-((a 0 - z 0) ^ 2 + (a 1 - z 1) ^ 2 + (a 2 - z 2) ^ 2) / 2)) =
        (max 0 (z 0) * (2 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (-((a 0 - z 0) ^ 2) / 2)) *
          (Real.exp (-((a 1 - z 1) ^ 2) / 2) * Real.exp (-((a 2 - z 2) ^ 2) / 2)) := by
      rw [hexp]; ring
    rw [hsplit, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (Real.exp_pos _).le]
    ring
  rw [hcongr]
  have hg0 : Measurable (fun z : Vec3 => g (sub3 v (smul3 (z 0) ωv))) :=
    hg.comp (continuous_pi fun i => continuous_const.sub ((continuous_apply 0).mul continuous_const)).measurable
  have hmeasZ : Measurable (fun z : Vec3 =>
      (ENNReal.ofReal (max 0 (z 0) * (2 * Real.pi) ^ (-(3 : ℝ) / 2) *
          Real.exp (-((a 0 - z 0) ^ 2) / 2)) * g (sub3 v (smul3 (z 0) ωv))) *
        (ENNReal.ofReal (Real.exp (-((a 1 - z 1) ^ 2) / 2)) *
         ENNReal.ofReal (Real.exp (-((a 2 - z 2) ^ 2) / 2)))) :=
    (((by fun_prop : Measurable fun z : Vec3 =>
        ENNReal.ofReal (max 0 (z 0) * (2 * Real.pi) ^ (-(3 : ℝ) / 2) *
          Real.exp (-((a 0 - z 0) ^ 2) / 2))).mul hg0).mul (by fun_prop))
  rw [← vec3EquivC_mp.symm.lintegral_comp hmeasZ]
  have hg1 : Measurable (fun q : ℝ × (ℝ × ℝ) => g (sub3 v (smul3 q.1 ωv))) :=
    hg.comp (continuous_pi fun i => continuous_const.sub (continuous_fst.mul continuous_const)).measurable
  have hmeasP : Measurable (fun q : ℝ × (ℝ × ℝ) =>
      (ENNReal.ofReal (max 0 q.1 * (2 * Real.pi) ^ (-(3 : ℝ) / 2) *
          Real.exp (-((a 0 - q.1) ^ 2) / 2)) * g (sub3 v (smul3 q.1 ωv))) *
        (ENNReal.ofReal (Real.exp (-((a 1 - q.2.1) ^ 2) / 2)) *
         ENNReal.ofReal (Real.exp (-((a 2 - q.2.2) ^ 2) / 2)))) :=
    (((by fun_prop : Measurable fun q : ℝ × (ℝ × ℝ) =>
        ENNReal.ofReal (max 0 q.1 * (2 * Real.pi) ^ (-(3 : ℝ) / 2) *
          Real.exp (-((a 0 - q.1) ^ 2) / 2))).mul hg1).mul (by fun_prop))
  have hswapEq :
      (∫⁻ q : ℝ × (ℝ × ℝ),
        (ENNReal.ofReal (max 0 ((vec3EquivC.symm q) 0) * (2 * Real.pi) ^ (-(3 : ℝ) / 2) *
            Real.exp (-((a 0 - (vec3EquivC.symm q) 0) ^ 2) / 2)) *
          g (sub3 v (smul3 ((vec3EquivC.symm q) 0) ωv))) *
          (ENNReal.ofReal (Real.exp (-((a 1 - (vec3EquivC.symm q) 1) ^ 2) / 2)) *
           ENNReal.ofReal (Real.exp (-((a 2 - (vec3EquivC.symm q) 2) ^ 2) / 2)))
        ∂volume.prod (volume.prod volume)) =
      ∫⁻ t : ℝ,
        (ENNReal.ofReal (max 0 t * (2 * Real.pi) ^ (-(3 : ℝ) / 2) *
            Real.exp (-((a 0 - t) ^ 2) / 2)) * g (sub3 v (smul3 t ωv))) *
          ENNReal.ofReal (2 * Real.pi) ∂volume := by
    have h1 :
        (fun q : ℝ × (ℝ × ℝ) =>
          (ENNReal.ofReal (max 0 ((vec3EquivC.symm q) 0) * (2 * Real.pi) ^ (-(3 : ℝ) / 2) *
              Real.exp (-((a 0 - (vec3EquivC.symm q) 0) ^ 2) / 2)) *
            g (sub3 v (smul3 ((vec3EquivC.symm q) 0) ωv))) *
            (ENNReal.ofReal (Real.exp (-((a 1 - (vec3EquivC.symm q) 1) ^ 2) / 2)) *
             ENNReal.ofReal (Real.exp (-((a 2 - (vec3EquivC.symm q) 2) ^ 2) / 2)))) =
        fun q : ℝ × (ℝ × ℝ) =>
          (ENNReal.ofReal (max 0 q.1 * (2 * Real.pi) ^ (-(3 : ℝ) / 2) *
              Real.exp (-((a 0 - q.1) ^ 2) / 2)) * g (sub3 v (smul3 q.1 ωv))) *
            (ENNReal.ofReal (Real.exp (-((a 1 - q.2.1) ^ 2) / 2)) *
             ENNReal.ofReal (Real.exp (-((a 2 - q.2.2) ^ 2) / 2))) := by
      ext ⟨t, y1, y2⟩; simp [vec3EquivC_symm_apply]
    rw [h1, lintegral_prod _ hmeasP.aemeasurable]
    refine lintegral_congr fun t => ?_
    change (∫⁻ p : ℝ × ℝ,
      (ENNReal.ofReal (max 0 t * (2 * Real.pi) ^ (-(3 : ℝ) / 2) *
          Real.exp (-((a 0 - t) ^ 2) / 2)) * g (sub3 v (smul3 t ωv))) *
        (ENNReal.ofReal (Real.exp (-((a 1 - p.1) ^ 2) / 2)) *
         ENNReal.ofReal (Real.exp (-((a 2 - p.2) ^ 2) / 2))) ∂volume.prod volume) = _
    rw [lintegral_const_mul _ (by fun_prop), lintegral_prod _ (by fun_prop)]
    simp_rw [lintegral_const_mul _ (by fun_prop : Measurable fun y : ℝ =>
      ENNReal.ofReal (Real.exp (-((a 2 - y) ^ 2) / 2))),
      lintegral_exp_neg_sq_div_two_shift (a 2)]
    rw [lintegral_mul_const _ (by fun_prop),
      lintegral_exp_neg_sq_div_two_shift (a 1),
      ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
      Real.mul_self_sqrt (by positivity)]
  rw [hswapEq, ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun t => ?_
  by_cases ht : 0 < t
  · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr ht), max_eq_right ht.le]
    have hadot : a 0 - t = dot3 (sub3 v (smul3 t ωv)) ωv := by
      rw [ha0]; unfold dot3 sub3 smul3
      have h1 : ∑ i : Fin 3, (v i - t * ωv i) * ωv i =
          (∑ i : Fin 3, v i * ωv i) - t * ∑ i : Fin 3, ωv i * ωv i := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      have h2 : ∑ i : Fin 3, ωv i * ωv i = 1 := hωsq
      rw [h1, h2, mul_one]
    rw [hadot]
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hrpow : (2 * Real.pi) ^ (-(3 : ℝ) / 2) * (2 * Real.pi) = (Real.sqrt (2 * Real.pi))⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h2pi.le]
      calc (2 * Real.pi) ^ (-(3 : ℝ) / 2) * (2 * Real.pi)
          = (2 * Real.pi) ^ (-(3 : ℝ) / 2) * (2 * Real.pi) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (2 * Real.pi) ^ (-(3 : ℝ) / 2 + 1) := (Real.rpow_add h2pi _ _).symm
        _ = (2 * Real.pi) ^ (-(1 / 2 : ℝ)) := by congr 1; ring
    have hcalc : (t * (2 * Real.pi) ^ (-(3 : ℝ) / 2) *
          Real.exp (-((dot3 (sub3 v (smul3 t ωv)) ωv) ^ 2) / 2)) * (2 * Real.pi) =
        t ^ 2 * ((Real.sqrt (2 * Real.pi) * t)⁻¹ *
          Real.exp (-((dot3 (sub3 v (smul3 t ωv)) ωv) ^ 2) / 2)) := by
      rw [mul_inv]
      have h1 : (t * (2 * Real.pi) ^ (-(3 : ℝ) / 2) *
          Real.exp (-((dot3 (sub3 v (smul3 t ωv)) ωv) ^ 2) / 2)) * (2 * Real.pi) =
          t * ((2 * Real.pi) ^ (-(3 : ℝ) / 2) * (2 * Real.pi)) *
          Real.exp (-((dot3 (sub3 v (smul3 t ωv)) ωv) ^ 2) / 2) := by ring
      rw [h1, hrpow]; field_simp [ht.ne']
    calc (ENNReal.ofReal (t * (2 * Real.pi) ^ (-(3 : ℝ) / 2) *
            Real.exp (-((dot3 (sub3 v (smul3 t ωv)) ωv) ^ 2) / 2)) * g (sub3 v (smul3 t ωv))) *
          ENNReal.ofReal (2 * Real.pi)
        = (ENNReal.ofReal (t * (2 * Real.pi) ^ (-(3 : ℝ) / 2) *
            Real.exp (-((dot3 (sub3 v (smul3 t ωv)) ωv) ^ 2) / 2)) * ENNReal.ofReal (2 * Real.pi)) *
          g (sub3 v (smul3 t ωv)) := by ring
      _ = ENNReal.ofReal (t ^ 2 * ((Real.sqrt (2 * Real.pi) * t)⁻¹ *
            Real.exp (-((dot3 (sub3 v (smul3 t ωv)) ωv) ^ 2) / 2))) * g (sub3 v (smul3 t ωv)) := by
          rw [← ENNReal.ofReal_mul (by positivity), hcalc]
      _ = ENNReal.ofReal (t ^ 2) *
          (ENNReal.ofReal ((Real.sqrt (2 * Real.pi) * t)⁻¹ *
            Real.exp (-((dot3 (sub3 v (smul3 t ωv)) ωv) ^ 2) / 2)) * g (sub3 v (smul3 t ωv))) := by
          rw [ENNReal.ofReal_mul (sq_nonneg t), mul_assoc]
  · push Not at ht
    rw [Set.indicator_of_notMem (show t ∉ Set.Ioi (0 : ℝ) from not_lt.mpr ht), max_eq_left ht]
    simp

/-- The gain term with `v'` as an integral over `w` with an explicit kernel, for measurable `g : Vec3 → ENNReal`. -/
public lemma carleman_gain_v'_lintegral (v : Vec3) {g : Vec3 → ENNReal} (hg : Measurable g) :
    (∫⁻ vStar : Vec3, ∫⁻ ω : UnitSphere3,
        ENNReal.ofReal (collisionKernelB v vStar (WithLp.ofLp ω.1) * unitMaxwellian vStar) *
          g (postCollisionV v vStar (WithLp.ofLp ω.1))
        ∂sphereMeasure3 ∂volume) =
      ∫⁻ w : Vec3,
        ENNReal.ofReal (if v = w then 0 else
          (1 / (Real.sqrt (2 * Real.pi) * norm3 (sub3 v w))) *
            Real.exp (-((dot3 w (smul3 (norm3 (sub3 v w))⁻¹ (sub3 v w))) ^ 2) / 2)) * g w
        ∂volume := by
  have hmeasProd : Measurable (fun p : Vec3 × UnitSphere3 =>
      ENNReal.ofReal (collisionKernelB v p.1 (WithLp.ofLp p.2.1) * unitMaxwellian p.1) *
        g (postCollisionV v p.1 (WithLp.ofLp p.2.1))) := by
    have hω : Continuous (fun p : Vec3 × UnitSphere3 => (WithLp.ofLp p.2.1 : Vec3)) :=
      (PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_subtype_val.comp continuous_snd)
    have hsub : Continuous (fun p : Vec3 × UnitSphere3 => sub3 v p.1) :=
      continuous_pi fun i => continuous_const.sub ((continuous_apply i).comp continuous_fst)
    have hdot : Continuous (fun p : Vec3 × UnitSphere3 => dot3 (sub3 v p.1) (WithLp.ofLp p.2.1)) :=
      continuous_finsetSum _ fun i _ =>
        ((continuous_apply i).comp hsub).mul ((continuous_apply i).comp hω)
    have hM : Continuous (fun p : Vec3 × UnitSphere3 => unitMaxwellian p.1) := by
      have hns : Continuous (fun x : Vec3 => normSq3 x) := by unfold normSq3 dot3; fun_prop
      exact (continuous_const.mul (Real.continuous_exp.comp ((hns.neg).div_const 2))).comp continuous_fst
    have hv' : Continuous (fun p : Vec3 × UnitSphere3 => postCollisionV v p.1 (WithLp.ofLp p.2.1)) :=
      continuous_pi fun i => continuous_const.sub (hdot.mul ((continuous_apply i).comp hω))
    exact (((continuous_const.max hdot).mul hM).measurable.ennreal_ofReal).mul (hg.comp hv'.measurable)
  rw [lintegral_lintegral_swap hmeasProd.aemeasurable]
  have hinner : ∀ ω : UnitSphere3,
      (∫⁻ vStar : Vec3,
          ENNReal.ofReal (collisionKernelB v vStar (WithLp.ofLp ω.1) * unitMaxwellian vStar) *
            g (postCollisionV v vStar (WithLp.ofLp ω.1)) ∂volume) =
        ∫⁻ t in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ 2) *
            (ENNReal.ofReal ((Real.sqrt (2 * Real.pi) * t)⁻¹ *
              Real.exp (-((dot3 (sub3 v (smul3 t (WithLp.ofLp ω.1))) (WithLp.ofLp ω.1)) ^ 2) / 2)) *
              g (sub3 v (smul3 t (WithLp.ofLp ω.1)))) ∂volume := fun ω =>
    carleman_gain_v'_inner_rot v (WithLp.ofLp ω.1) (norm3_unitSphere ω) (normSq3_unitSphere ω)
      (orthMat3 (WithLp.ofLp ω.1)) (orthMat3_isOrthogonal _ (unitSphere_ne_zero ω))
      (orthMat3_dot_v _ (unitSphere_ne_zero ω)) hg
  simp_rw [hinner]
  let F : EuclideanSpace ℝ (Fin 3) → ENNReal := fun x =>
    if hx : x = 0 then 0 else
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi) * ‖x‖)⁻¹ *
        Real.exp (-((dot3 (sub3 v (WithLp.ofLp x)) (smul3 ‖x‖⁻¹ (WithLp.ofLp x))) ^ 2) / 2)) *
        g (sub3 v (WithLp.ofLp x))
  have hFmeas : Measurable F := by
    refine measurable_of_restrict_of_restrict_compl
      (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin 3))) ?_ ?_
    · have heq : ({(0 : EuclideanSpace ℝ (Fin 3))} : Set _).domRestrict F = fun _ => 0 := by
        ext ⟨x, hx⟩; simp [Set.domRestrict, Set.mem_singleton_iff.mp hx, F]
      rw [heq]; exact measurable_const
    · have heq : ({(0 : EuclideanSpace ℝ (Fin 3))}ᶜ : Set _).domRestrict F = fun x =>
          ENNReal.ofReal ((Real.sqrt (2 * Real.pi) * ‖x.1‖)⁻¹ *
            Real.exp (-((dot3 (sub3 v (WithLp.ofLp x.1)) (smul3 ‖x.1‖⁻¹ (WithLp.ofLp x.1))) ^ 2) / 2)) *
            g (sub3 v (WithLp.ofLp x.1)) := by
        ext ⟨x, hx⟩
        have hx0 : x ≠ 0 := hx
        simp [Set.domRestrict, F, hx0]
      rw [heq]
      have hof : Continuous (fun x : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) => (WithLp.ofLp x.1 : Vec3)) :=
        (PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).comp continuous_subtype_val
      have hsub : Continuous (fun x : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) => sub3 v (WithLp.ofLp x.1)) :=
        continuous_pi fun i => continuous_const.sub ((continuous_apply i).comp hof)
      have hnorm : Continuous (fun x : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) => ‖x.1‖) :=
        continuous_norm.comp continuous_subtype_val
      have hnorm_ne : ∀ x : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))), ‖x.1‖ ≠ 0 :=
        fun ⟨x, hx⟩ => norm_ne_zero_iff.mpr hx
      have hunit : Continuous (fun x : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) =>
          smul3 ‖x.1‖⁻¹ (WithLp.ofLp x.1)) :=
        continuous_pi fun i => (hnorm.inv₀ hnorm_ne).mul ((continuous_apply i).comp hof)
      have hdot : Continuous (fun x : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) =>
          dot3 (sub3 v (WithLp.ofLp x.1)) (smul3 ‖x.1‖⁻¹ (WithLp.ofLp x.1))) :=
        continuous_finsetSum _ fun i _ =>
          ((continuous_apply i).comp hsub).mul ((continuous_apply i).comp hunit)
      have hcoeff : Continuous (fun x : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) =>
          (Real.sqrt (2 * Real.pi) * ‖x.1‖)⁻¹ * Real.exp (-((dot3 (sub3 v (WithLp.ofLp x.1))
            (smul3 ‖x.1‖⁻¹ (WithLp.ofLp x.1))) ^ 2) / 2)) :=
        ((continuous_const.mul hnorm).inv₀ fun x =>
          mul_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne' (hnorm_ne x)).mul
          (Real.continuous_exp.comp (((hdot.pow 2).neg).div_const 2))
      exact hcoeff.measurable.ennreal_ofReal.mul (hg.comp hsub.measurable)
  have hpol_match :
      (∫⁻ ω : UnitSphere3,
        ∫⁻ t in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ 2) *
            (ENNReal.ofReal ((Real.sqrt (2 * Real.pi) * t)⁻¹ *
              Real.exp (-((dot3 (sub3 v (smul3 t (WithLp.ofLp ω.1))) (WithLp.ofLp ω.1)) ^ 2) / 2)) *
              g (sub3 v (smul3 t (WithLp.ofLp ω.1)))) ∂volume ∂sphereMeasure3) =
      ∫⁻ x : EuclideanSpace ℝ (Fin 3), F x ∂volume := by
    rw [lintegral_polar_euclidean (n := 3) hFmeas]
    refine lintegral_congr fun ω => setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := ht
    have hω1 : ‖ω.1‖ = 1 := mem_sphere_zero_iff_norm.mp ω.2
    have hne : t • ω.1 ≠ 0 :=
      smul_ne_zero ht0.ne' (by intro h0; rw [h0, norm_zero] at hω1; norm_num at hω1)
    have hnorm : ‖t • ω.1‖ = t := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0, hω1, mul_one]
    have hof : WithLp.ofLp (t • ω.1) = smul3 t (WithLp.ofLp ω.1) := by ext i; rfl
    have hsm : smul3 t⁻¹ (smul3 t (WithLp.ofLp ω.1)) = WithLp.ofLp ω.1 := by
      ext i; simp [smul3, ← mul_assoc, inv_mul_cancel₀ ht0.ne']
    simp only [F, hne, ↓reduceDIte, hnorm, hof, hsm]
  rw [hpol_match]
  have hmp1 := PiLp.volume_preserving_toLp (Fin 3)
  have hmp2 : MeasurePreserving (fun w : Vec3 => sub3 v w) volume volume := by
    have h : (fun w : Vec3 => sub3 v w) = fun w => v - w := by ext w i; rfl
    rw [h]; exact Measure.measurePreserving_sub_left volume v
  have hs1 := hmp1.lintegral_comp hFmeas
  have hs2 := hmp2.lintegral_comp (hFmeas.comp hmp1.measurable)
  dsimp only [Function.comp_def] at hs1 hs2
  rw [← hs1, ← hs2]
  refine lintegral_congr fun w => ?_
  by_cases hvw : v = w
  · subst hvw
    have h0 : (WithLp.toLp 2 (sub3 v v) : EuclideanSpace ℝ (Fin 3)) = 0 := by
      ext i; simp [sub3]
    simp [F, h0]
  · have hne : (WithLp.toLp 2 (sub3 v w) : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
      intro h0; apply hvw; funext i
      have hi := congrFun (congrArg WithLp.ofLp h0) i
      simp only [sub3, WithLp.ofLp_zero, Pi.zero_apply, sub_eq_zero] at hi
      exact hi
    have hsubw : sub3 v (sub3 v w) = w := by funext i; simp [sub3]
    simp only [F, hne, hvw, ↓reduceDIte, ↓reduceIte, norm_toLp_eq_norm3, hsubw, one_div]

/-- The two gain terms are equal for every pair `(v, v_*)`: the integrals of `B g(v_*')` and of `B g(v')` over `ω` agree. The
proof uses polar coordinates and the map `ω ↦ -ω` on `S¹`. -/
public lemma carleman_gain_symm_lintegral (v vStar : Vec3) {g : Vec3 → ENNReal} (hg : Measurable g) :
    (∫⁻ ω : UnitSphere3,
        ENNReal.ofReal (collisionKernelB v vStar (WithLp.ofLp ω.1)) *
          g (postCollisionVStar v vStar (WithLp.ofLp ω.1)) ∂sphereMeasure3) =
      ∫⁻ ω : UnitSphere3,
        ENNReal.ofReal (collisionKernelB v vStar (WithLp.ofLp ω.1)) *
          g (postCollisionV v vStar (WithLp.ofLp ω.1)) ∂sphereMeasure3 := by
  set u := sub3 v vStar
  by_cases hu : u = 0
  · have hsub0 : sub3 v vStar = 0 := hu
    simp [collisionKernelB, hsub0, dot3]
  · have hnu : 0 < norm3 u := norm3_pos_of_ne_zero_cci hu
    set R := orthMat3 u
    have hR : IsOrthogonal3 R := orthMat3_isOrthogonal u hu
    have hRe0 : applyMat3 R ![norm3 u, 0, 0] = u := orthMat3_apply_e0 u hu
    have hmeas1 : Measurable (fun ω : UnitSphere3 =>
        ENNReal.ofReal (collisionKernelB v vStar (WithLp.ofLp ω.1)) *
          g (postCollisionV v vStar (WithLp.ofLp ω.1))) := by
      have hω : Continuous (fun ω : UnitSphere3 => (WithLp.ofLp ω.1 : Vec3)) :=
        (PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).comp continuous_subtype_val
      have hdot : Continuous (fun ω : UnitSphere3 => dot3 u (WithLp.ofLp ω.1)) :=
        continuous_finsetSum _ fun i _ => continuous_const.mul ((continuous_apply i).comp hω)
      have hv' : Continuous (fun ω : UnitSphere3 => postCollisionV v vStar (WithLp.ofLp ω.1)) :=
        continuous_pi fun i => continuous_const.sub (hdot.mul ((continuous_apply i).comp hω))
      exact ((continuous_const.max hdot).measurable.ennreal_ofReal).mul (hg.comp hv'.measurable)
    have hmeas2 : Measurable (fun ω : UnitSphere3 =>
        ENNReal.ofReal (collisionKernelB v vStar (WithLp.ofLp ω.1)) *
          g (postCollisionVStar v vStar (WithLp.ofLp ω.1))) := by
      have hω : Continuous (fun ω : UnitSphere3 => (WithLp.ofLp ω.1 : Vec3)) :=
        (PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).comp continuous_subtype_val
      have hdot : Continuous (fun ω : UnitSphere3 => dot3 u (WithLp.ofLp ω.1)) :=
        continuous_finsetSum _ fun i _ => continuous_const.mul ((continuous_apply i).comp hω)
      have hvS' : Continuous (fun ω : UnitSphere3 => postCollisionVStar v vStar (WithLp.ofLp ω.1)) :=
        continuous_pi fun i => continuous_const.add (hdot.mul ((continuous_apply i).comp hω))
      exact ((continuous_const.max hdot).measurable.ennreal_ofReal).mul (hg.comp hvS'.measurable)
    refine (ENNReal.mul_right_inj
      (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne' ENNReal.ofReal_ne_top).mp ?_
    rw [two_mul_lintegral_sphere3 hmeas2, two_mul_lintegral_sphere3 hmeas1]
    let evalSide : (Vec3 → Vec3 → Vec3 → Vec3) → ENNReal := fun post =>
      ∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ∫⁻ ρ in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (norm3 u * t * ρ * Real.exp (-(t ^ 2 + ρ ^ 2) / 2)) *
            g (post v vStar (smul3 (Real.sqrt (t ^ 2 + ρ ^ 2))⁻¹
              (applyMat3 R ![t, ρ * η.1 0, ρ * η.1 1])))
        ∂volume ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere ∂volume
    have hReduce : ∀ (post : Vec3 → Vec3 → Vec3 → Vec3)
        (_hpostCont : Continuous (fun ω : Vec3 => post v vStar ω)),
        (∫⁻ x : Vec3,
          (if hx : x = 0 then (0 : ENNReal) else
            ENNReal.ofReal (norm3 x * Real.exp (-(normSq3 x) / 2)) *
              (ENNReal.ofReal (collisionKernelB v vStar (WithLp.ofLp (toUnitSphere3 hx).1)) *
                g (post v vStar (WithLp.ofLp (toUnitSphere3 hx).1)))) ∂volume) =
        evalSide post := by
      intro post hpostCont
      have hrewX :
          (fun x : Vec3 =>
            if hx : x = 0 then (0 : ENNReal) else
              ENNReal.ofReal (norm3 x * Real.exp (-(normSq3 x) / 2)) *
                (ENNReal.ofReal (collisionKernelB v vStar (WithLp.ofLp (toUnitSphere3 hx).1)) *
                  g (post v vStar (WithLp.ofLp (toUnitSphere3 hx).1)))) =
          fun x : Vec3 =>
            if x = 0 then (0 : ENNReal) else
              ENNReal.ofReal (norm3 x * Real.exp (-(normSq3 x) / 2)) *
                (ENNReal.ofReal (collisionKernelB v vStar (smul3 (norm3 x)⁻¹ x)) *
                  g (post v vStar (smul3 (norm3 x)⁻¹ x))) := by
        ext x; by_cases hx : x = 0
        · simp [hx]
        · simp [hx, ofLp_toUnitSphere3 hx]
      rw [hrewX]
      have hmpR := measurePreserving_applyMat3_cci R hR
      have hmeasX : Measurable (fun x : Vec3 =>
          if x = 0 then (0 : ENNReal) else
            ENNReal.ofReal (norm3 x * Real.exp (-(normSq3 x) / 2)) *
              (ENNReal.ofReal (collisionKernelB v vStar (smul3 (norm3 x)⁻¹ x)) *
                g (post v vStar (smul3 (norm3 x)⁻¹ x)))) := by
        refine measurable_of_restrict_of_restrict_compl (measurableSet_singleton (0 : Vec3)) ?_ ?_
        · have heq : ({(0 : Vec3)} : Set Vec3).domRestrict (fun x : Vec3 =>
              if x = 0 then (0 : ENNReal) else
                ENNReal.ofReal (norm3 x * Real.exp (-(normSq3 x) / 2)) *
                  (ENNReal.ofReal (collisionKernelB v vStar (smul3 (norm3 x)⁻¹ x)) *
                    g (post v vStar (smul3 (norm3 x)⁻¹ x)))) = fun _ => 0 := by
            ext ⟨x, hx⟩; simp [Set.domRestrict, Set.mem_singleton_iff.mp hx]
          rw [heq]; exact measurable_const
        · have heq : ({(0 : Vec3)}ᶜ : Set Vec3).domRestrict (fun x : Vec3 =>
              if x = 0 then (0 : ENNReal) else
                ENNReal.ofReal (norm3 x * Real.exp (-(normSq3 x) / 2)) *
                  (ENNReal.ofReal (collisionKernelB v vStar (smul3 (norm3 x)⁻¹ x)) *
                    g (post v vStar (smul3 (norm3 x)⁻¹ x)))) =
              fun x : ({0}ᶜ : Set Vec3) =>
                ENNReal.ofReal (norm3 x.1 * Real.exp (-(normSq3 x.1) / 2)) *
                  (ENNReal.ofReal (collisionKernelB v vStar (smul3 (norm3 x.1)⁻¹ x.1)) *
                    g (post v vStar (smul3 (norm3 x.1)⁻¹ x.1))) := by
            ext ⟨x, hx⟩
            have hx0 : x ≠ 0 := hx
            simp [Set.domRestrict, hx0]
          rw [heq]
          have hns : Continuous (fun x : ({0}ᶜ : Set Vec3) => normSq3 x.1) := by
            unfold normSq3 dot3
            exact continuous_finsetSum Finset.univ fun i _ =>
              ((continuous_apply i).comp continuous_subtype_val).mul
                ((continuous_apply i).comp continuous_subtype_val)
          have hn : Continuous (fun x : ({0}ᶜ : Set Vec3) => norm3 x.1) :=
            Real.continuous_sqrt.comp hns
          have hne : ∀ x : ({0}ᶜ : Set Vec3), norm3 x.1 ≠ 0 :=
            fun ⟨x, hx⟩ => (norm3_pos_of_ne_zero_cci hx).ne'
          have hunit : Continuous (fun x : ({0}ᶜ : Set Vec3) => smul3 (norm3 x.1)⁻¹ x.1) :=
            continuous_pi fun i => (hn.inv₀ hne).mul ((continuous_apply i).comp continuous_subtype_val)
          have hdot : Continuous (fun x : ({0}ᶜ : Set Vec3) => dot3 u (smul3 (norm3 x.1)⁻¹ x.1)) :=
            continuous_finsetSum _ fun i _ => continuous_const.mul ((continuous_apply i).comp hunit)
          have h1 : Continuous (fun x : ({0}ᶜ : Set Vec3) => norm3 x.1 * Real.exp (-(normSq3 x.1) / 2)) :=
            hn.mul (Real.continuous_exp.comp ((hns.neg).div_const 2))
          exact h1.measurable.ennreal_ofReal.mul
            (((continuous_const.max hdot).measurable.ennreal_ofReal).mul
              (hg.comp (hpostCont.comp hunit).measurable))
      have hst1 := hmpR.lintegral_comp hmeasX
      have hst2 := vec3ToProd2_mp.symm.lintegral_comp (hmeasX.comp hmpR.measurable)
      dsimp only [Function.comp_def] at hst1 hst2
      rw [← hst1, ← hst2]
      have hmeasProd : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin 2) =>
          (if applyMat3 R (vec3ToProd2.symm p) = 0 then (0 : ENNReal) else
            ENNReal.ofReal (norm3 (applyMat3 R (vec3ToProd2.symm p)) *
              Real.exp (-(normSq3 (applyMat3 R (vec3ToProd2.symm p))) / 2)) *
              (ENNReal.ofReal (collisionKernelB v vStar (smul3 (norm3 (applyMat3 R (vec3ToProd2.symm p)))⁻¹
                (applyMat3 R (vec3ToProd2.symm p)))) *
                g (post v vStar (smul3 (norm3 (applyMat3 R (vec3ToProd2.symm p)))⁻¹
                  (applyMat3 R (vec3ToProd2.symm p))))))) :=
        (hmeasX.comp hmpR.measurable).comp vec3ToProd2.symm.measurable
      rw [lintegral_prod _ hmeasProd.aemeasurable]
      dsimp only [evalSide]
      rw [← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun t => ?_
      by_cases ht : 0 < t
      · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr ht)]
        have hF2meas : Measurable (fun y : EuclideanSpace ℝ (Fin 2) =>
            ENNReal.ofReal (norm3 u * t * Real.exp (-(t ^ 2 + ‖y‖ ^ 2) / 2)) *
              g (post v vStar (smul3 (Real.sqrt (t ^ 2 + ‖y‖ ^ 2))⁻¹
                (applyMat3 R ![t, y 0, y 1])))) := by
          have hvec : Continuous (fun y : EuclideanSpace ℝ (Fin 2) => (![t, y 0, y 1] : Vec3)) := by
            refine continuous_pi fun i => ?_
            fin_cases i
            · exact continuous_const
            · exact PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0
            · exact PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1
          have hRv : Continuous (fun y : EuclideanSpace ℝ (Fin 2) => applyMat3 R ![t, y 0, y 1]) :=
            continuous_pi fun i => continuous_finsetSum _ fun j _ =>
              continuous_const.mul ((continuous_apply j).comp hvec)
          have hrad : Continuous (fun y : EuclideanSpace ℝ (Fin 2) => Real.sqrt (t ^ 2 + ‖y‖ ^ 2)) :=
            Real.continuous_sqrt.comp (continuous_const.add (continuous_norm.pow 2))
          have hrad_ne : ∀ y : EuclideanSpace ℝ (Fin 2), Real.sqrt (t ^ 2 + ‖y‖ ^ 2) ≠ 0 :=
            fun y => (Real.sqrt_pos.mpr (by positivity)).ne'
          have hunit : Continuous (fun y : EuclideanSpace ℝ (Fin 2) =>
              smul3 (Real.sqrt (t ^ 2 + ‖y‖ ^ 2))⁻¹ (applyMat3 R ![t, y 0, y 1])) :=
            continuous_pi fun i => (hrad.inv₀ hrad_ne).mul ((continuous_apply i).comp hRv)
          have hcoeff : Continuous (fun y : EuclideanSpace ℝ (Fin 2) =>
              norm3 u * t * Real.exp (-(t ^ 2 + ‖y‖ ^ 2) / 2)) :=
            continuous_const.mul (Real.continuous_exp.comp
              (((continuous_const.add (continuous_norm.pow 2)).neg).div_const 2))
          exact hcoeff.measurable.ennreal_ofReal.mul (hg.comp (hpostCont.comp hunit).measurable)
        have hEqY :
            (∫⁻ y : EuclideanSpace ℝ (Fin 2),
              (if applyMat3 R (vec3ToProd2.symm (t, y)) = 0 then (0 : ENNReal) else
                ENNReal.ofReal (norm3 (applyMat3 R (vec3ToProd2.symm (t, y))) *
                  Real.exp (-(normSq3 (applyMat3 R (vec3ToProd2.symm (t, y)))) / 2)) *
                  (ENNReal.ofReal (collisionKernelB v vStar
                    (smul3 (norm3 (applyMat3 R (vec3ToProd2.symm (t, y))))⁻¹
                      (applyMat3 R (vec3ToProd2.symm (t, y))))) *
                    g (post v vStar (smul3 (norm3 (applyMat3 R (vec3ToProd2.symm (t, y))))⁻¹
                      (applyMat3 R (vec3ToProd2.symm (t, y))))))) ∂volume) =
            ∫⁻ y : EuclideanSpace ℝ (Fin 2),
              ENNReal.ofReal (norm3 u * t * Real.exp (-(t ^ 2 + ‖y‖ ^ 2) / 2)) *
                g (post v vStar (smul3 (Real.sqrt (t ^ 2 + ‖y‖ ^ 2))⁻¹
                  (applyMat3 R ![t, y 0, y 1]))) ∂volume := by
          refine lintegral_congr fun y => ?_
          rw [vec3ToProd2_symm_apply]
          have hnsY : normSq3 (applyMat3 R ![t, y 0, y 1]) = t ^ 2 + ‖y‖ ^ 2 := by
            unfold normSq3; rw [hR _ _]
            have hny : ‖y‖ ^ 2 = (y 0) ^ 2 + (y 1) ^ 2 := by
              rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
              simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
            have h0 : (![t, y 0, y 1] : Vec3) 0 = t := rfl
            have h1 : (![t, y 0, y 1] : Vec3) 1 = y 0 := rfl
            have h2 : (![t, y 0, y 1] : Vec3) 2 = y 1 := rfl
            simp only [dot3, Fin.sum_univ_three, h0, h1, h2]
            linarith
          have hneR : applyMat3 R ![t, y 0, y 1] ≠ 0 := by
            intro h0
            have h1 : normSq3 (applyMat3 R ![t, y 0, y 1]) = 0 := by rw [h0]; simp [normSq3, dot3]
            rw [hnsY] at h1; nlinarith [sq_pos_of_pos ht, sq_nonneg ‖y‖]
          have hnR : norm3 (applyMat3 R ![t, y 0, y 1]) = Real.sqrt (t ^ 2 + ‖y‖ ^ 2) := by
            unfold norm3; rw [hnsY]
          have hposR : 0 < Real.sqrt (t ^ 2 + ‖y‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
          have hdotB : collisionKernelB v vStar
              (smul3 (Real.sqrt (t ^ 2 + ‖y‖ ^ 2))⁻¹ (applyMat3 R ![t, y 0, y 1])) =
              (Real.sqrt (t ^ 2 + ‖y‖ ^ 2))⁻¹ * (norm3 u * t) := by
            unfold collisionKernelB
            have hdot1 : dot3 u (smul3 (Real.sqrt (t ^ 2 + ‖y‖ ^ 2))⁻¹ (applyMat3 R ![t, y 0, y 1])) =
                (Real.sqrt (t ^ 2 + ‖y‖ ^ 2))⁻¹ * (norm3 u * t) := by
              have hsc : dot3 u (smul3 (Real.sqrt (t ^ 2 + ‖y‖ ^ 2))⁻¹ (applyMat3 R ![t, y 0, y 1])) =
                  (Real.sqrt (t ^ 2 + ‖y‖ ^ 2))⁻¹ * dot3 u (applyMat3 R ![t, y 0, y 1]) := by
                unfold dot3 smul3; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
              rw [hsc, orthMat3_dot_v u hu]; simp
            rw [hdot1, max_eq_right (by positivity)]
          simp only [hneR, ↓reduceIte, hnR, hnsY, hdotB, ← mul_assoc]
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 2; field_simp [hposR.ne']
        rw [hEqY, lintegral_polar_euclidean (n := 2) hF2meas]
        refine lintegral_congr fun η => setLIntegral_congr_fun measurableSet_Ioi fun ρ hρ => ?_
        have hρ0 : 0 < ρ := hρ
        have hη1 : ‖η.1‖ = 1 := mem_sphere_zero_iff_norm.mp η.2
        have hnρη : ‖ρ • η.1‖ = ρ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ0, hη1, mul_one]
        simp only [show (2 : ℕ) - 1 = 1 from rfl, pow_one, hnρη, PiLp.smul_apply, smul_eq_mul, ← mul_assoc]
        rw [← ENNReal.ofReal_mul hρ0.le]
        congr 2; ring
      · push Not at ht
        rw [Set.indicator_of_notMem (show t ∉ Set.Ioi (0 : ℝ) from not_lt.mpr ht)]
        have hzero : ∀ y : EuclideanSpace ℝ (Fin 2),
            (if applyMat3 R (vec3ToProd2.symm (t, y)) = 0 then (0 : ENNReal) else
              ENNReal.ofReal (norm3 (applyMat3 R (vec3ToProd2.symm (t, y))) *
                Real.exp (-(normSq3 (applyMat3 R (vec3ToProd2.symm (t, y)))) / 2)) *
                (ENNReal.ofReal (collisionKernelB v vStar
                  (smul3 (norm3 (applyMat3 R (vec3ToProd2.symm (t, y))))⁻¹
                    (applyMat3 R (vec3ToProd2.symm (t, y))))) *
                  g (post v vStar (smul3 (norm3 (applyMat3 R (vec3ToProd2.symm (t, y))))⁻¹
                    (applyMat3 R (vec3ToProd2.symm (t, y))))))) = 0 := by
          intro y
          by_cases h0 : applyMat3 R (vec3ToProd2.symm (t, y)) = 0
          · simp [h0]
          · simp only [h0, ↓reduceIte]
            have hdot_le : dot3 u (smul3 (norm3 (applyMat3 R (vec3ToProd2.symm (t, y))))⁻¹
                (applyMat3 R (vec3ToProd2.symm (t, y)))) ≤ 0 := by
              have hsc : dot3 u (smul3 (norm3 (applyMat3 R (vec3ToProd2.symm (t, y))))⁻¹
                  (applyMat3 R (vec3ToProd2.symm (t, y)))) =
                  (norm3 (applyMat3 R (vec3ToProd2.symm (t, y))))⁻¹ *
                    dot3 u (applyMat3 R (vec3ToProd2.symm (t, y))) := by
                unfold dot3 smul3; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
              have ht0 : (![t, y 0, y 1] : Vec3) 0 = t := rfl
              rw [hsc, orthMat3_dot_v u hu, vec3ToProd2_symm_apply, ht0]
              exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm3_nonneg_cci _))
                (mul_nonpos_of_nonneg_of_nonpos hnu.le ht)
            have hB0 : collisionKernelB v vStar (smul3 (norm3 (applyMat3 R (vec3ToProd2.symm (t, y))))⁻¹
                (applyMat3 R (vec3ToProd2.symm (t, y)))) = 0 := by
              unfold collisionKernelB; exact max_eq_left hdot_le
            rw [hB0]; simp
        simp [hzero]
    have hpostV_cont : Continuous (fun ω : Vec3 => postCollisionV v vStar ω) := by
      have hdot : Continuous (fun ω : Vec3 => dot3 u ω) :=
        continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)
      exact continuous_pi fun i => continuous_const.sub (hdot.mul (continuous_apply i))
    have hpostVS_cont : Continuous (fun ω : Vec3 => postCollisionVStar v vStar ω) := by
      have hdot : Continuous (fun ω : Vec3 => dot3 u ω) :=
        continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)
      exact continuous_pi fun i => continuous_const.add (hdot.mul (continuous_apply i))
    rw [hReduce postCollisionVStar hpostVS_cont, hReduce postCollisionV hpostV_cont]
    have hAlg : ∀ (t ρ : ℝ), 0 < t → 0 < ρ →
        ∀ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        postCollisionVStar v vStar
          (smul3 (Real.sqrt (t ^ 2 + ρ ^ 2))⁻¹ (applyMat3 R ![t, ρ * η.1 0, ρ * η.1 1])) =
        postCollisionV v vStar
          (smul3 (Real.sqrt (ρ ^ 2 + t ^ 2))⁻¹ (applyMat3 R ![ρ, -(t * η.1 0), -(t * η.1 1)])) := by
      intro t ρ ht hρ η
      set D := t ^ 2 + ρ ^ 2
      have hDpos : 0 < D := by positivity
      have hDcomm : ρ ^ 2 + t ^ 2 = D := by ring
      have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hDpos.le
      have hdot1 : dot3 u (smul3 (Real.sqrt D)⁻¹ (applyMat3 R ![t, ρ * η.1 0, ρ * η.1 1])) =
          (Real.sqrt D)⁻¹ * (norm3 u * t) := by
        have hsc : dot3 u (smul3 (Real.sqrt D)⁻¹ (applyMat3 R ![t, ρ * η.1 0, ρ * η.1 1])) =
            (Real.sqrt D)⁻¹ * dot3 u (applyMat3 R ![t, ρ * η.1 0, ρ * η.1 1]) := by
          unfold dot3 smul3; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [hsc, orthMat3_dot_v u hu]; simp
      have hdot2 : dot3 u (smul3 (Real.sqrt D)⁻¹ (applyMat3 R ![ρ, -(t * η.1 0), -(t * η.1 1)])) =
          (Real.sqrt D)⁻¹ * (norm3 u * ρ) := by
        have hsc : dot3 u (smul3 (Real.sqrt D)⁻¹ (applyMat3 R ![ρ, -(t * η.1 0), -(t * η.1 1)])) =
            (Real.sqrt D)⁻¹ * dot3 u (applyMat3 R ![ρ, -(t * η.1 0), -(t * η.1 1)]) := by
          unfold dot3 smul3; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [hsc, orthMat3_dot_v u hu]; simp
      funext i
      rw [hDcomm]
      unfold postCollisionVStar postCollisionV
      rw [hdot1, hdot2]
      have hui : u i = R i 0 * norm3 u := by
        have h := congrFun hRe0 i
        have hc0 : (![norm3 u, 0, 0] : Vec3) 0 = norm3 u := rfl
        have hc1 : (![norm3 u, 0, 0] : Vec3) 1 = 0 := rfl
        have hc2 : (![norm3 u, 0, 0] : Vec3) 2 = 0 := rfl
        simp only [applyMat3, Fin.sum_univ_three, hc0, hc1, hc2, mul_zero, add_zero] at h
        exact h.symm
      have hvSi : vStar i = v i - u i := by simp [u, sub3]
      have ha0 : (![t, ρ * η.1 0, ρ * η.1 1] : Vec3) 0 = t := rfl
      have ha1 : (![t, ρ * η.1 0, ρ * η.1 1] : Vec3) 1 = ρ * η.1 0 := rfl
      have ha2 : (![t, ρ * η.1 0, ρ * η.1 1] : Vec3) 2 = ρ * η.1 1 := rfl
      have hb0 : (![ρ, -(t * η.1 0), -(t * η.1 1)] : Vec3) 0 = ρ := rfl
      have hb1 : (![ρ, -(t * η.1 0), -(t * η.1 1)] : Vec3) 1 = -(t * η.1 0) := rfl
      have hb2 : (![ρ, -(t * η.1 0), -(t * η.1 1)] : Vec3) 2 = -(t * η.1 1) := rfl
      simp only [smul3, applyMat3, Fin.sum_univ_three, ha0, ha1, ha2, hb0, hb1, hb2, hvSi, hui]
      have hsne : Real.sqrt D ≠ 0 := (Real.sqrt_pos.mpr hDpos).ne'
      field_simp [hsne]
      rw [hsq]
      dsimp only [D]; ring
    set μS1 := (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere
    set μI := (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))
    have hmeas3 : Measurable (fun q : (ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) × ℝ =>
        ENNReal.ofReal (norm3 u * q.1.1 * q.2 * Real.exp (-(q.1.1 ^ 2 + q.2 ^ 2) / 2)) *
          g (postCollisionV v vStar (smul3 (Real.sqrt (q.1.1 ^ 2 + q.2 ^ 2))⁻¹
            (applyMat3 R ![q.1.1, q.2 * q.1.2.1 0, q.2 * q.1.2.1 1])))) := by
      have hvec : Continuous (fun q : (ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) × ℝ =>
          (![q.1.1, q.2 * q.1.2.1 0, q.2 * q.1.2.1 1] : Vec3)) := by
        refine continuous_pi fun i => ?_
        fin_cases i
        · exact continuous_fst.comp continuous_fst
        · exact continuous_snd.mul ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp
            (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)))
        · exact continuous_snd.mul ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).comp
            (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)))
      have hRv : Continuous (fun q : (ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) × ℝ =>
          applyMat3 R ![q.1.1, q.2 * q.1.2.1 0, q.2 * q.1.2.1 1]) :=
        continuous_pi fun i => continuous_finsetSum _ fun j _ =>
          continuous_const.mul ((continuous_apply j).comp hvec)
      have hrad : Measurable (fun q : (ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) × ℝ =>
          (Real.sqrt (q.1.1 ^ 2 + q.2 ^ 2))⁻¹) := by fun_prop
      have hunit : Measurable (fun q : (ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) × ℝ =>
          smul3 (Real.sqrt (q.1.1 ^ 2 + q.2 ^ 2))⁻¹
            (applyMat3 R ![q.1.1, q.2 * q.1.2.1 0, q.2 * q.1.2.1 1])) :=
        Measurable.of_eval fun i => hrad.mul ((measurable_pi_apply i).comp hRv.measurable)
      exact (by fun_prop : Measurable fun q : (ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) × ℝ =>
        ENNReal.ofReal (norm3 u * q.1.1 * q.2 * Real.exp (-(q.1.1 ^ 2 + q.2 ^ 2) / 2))).mul
        (hg.comp (hpostV_cont.measurable.comp hunit))
    have hstep1 : evalSide postCollisionVStar =
        ∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          ∫⁻ ρ in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (norm3 u * ρ * t * Real.exp (-(ρ ^ 2 + t ^ 2) / 2)) *
              g (postCollisionV v vStar (smul3 (Real.sqrt (ρ ^ 2 + t ^ 2))⁻¹
                (applyMat3 R ![ρ, t * (-η.1) 0, t * (-η.1) 1])))
          ∂volume ∂μS1 ∂volume := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht =>
        lintegral_congr fun η => setLIntegral_congr_fun measurableSet_Ioi fun ρ hρ => ?_
      rw [hAlg t ρ ht hρ η]
      have hring : norm3 u * t * ρ * Real.exp (-(t ^ 2 + ρ ^ 2) / 2) =
          norm3 u * ρ * t * Real.exp (-(ρ ^ 2 + t ^ 2) / 2) := by
        have he : -(t ^ 2 + ρ ^ 2) / 2 = -(ρ ^ 2 + t ^ 2) / 2 := by ring
        rw [he]; ring
      rw [hring]
      have hvecEq : (![ρ, -(t * η.1 0), -(t * η.1 1)] : Vec3) = ![ρ, t * (-η.1) 0, t * (-η.1) 1] := by
        funext i; fin_cases i <;> simp
      rw [hvecEq]
    rw [hstep1]
    have hstep2 :
        (∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          ∫⁻ ρ in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (norm3 u * ρ * t * Real.exp (-(ρ ^ 2 + t ^ 2) / 2)) *
              g (postCollisionV v vStar (smul3 (Real.sqrt (ρ ^ 2 + t ^ 2))⁻¹
                (applyMat3 R ![ρ, t * (-η.1) 0, t * (-η.1) 1])))
          ∂volume ∂μS1 ∂volume) =
        ∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          ∫⁻ ρ in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (norm3 u * ρ * t * Real.exp (-(ρ ^ 2 + t ^ 2) / 2)) *
              g (postCollisionV v vStar (smul3 (Real.sqrt (ρ ^ 2 + t ^ 2))⁻¹
                (applyMat3 R ![ρ, t * η.1 0, t * η.1 1])))
          ∂volume ∂μS1 ∂volume := by
      refine lintegral_congr fun t => ?_
      have hmpNeg := measurePreserving_neg_toSphere' 2
      have hmeasInner : Measurable (fun η : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 =>
          ∫⁻ ρ in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (norm3 u * ρ * t * Real.exp (-(ρ ^ 2 + t ^ 2) / 2)) *
              g (postCollisionV v vStar (smul3 (Real.sqrt (ρ ^ 2 + t ^ 2))⁻¹
                (applyMat3 R ![ρ, t * η.1 0, t * η.1 1]))) ∂volume) :=
        Measurable.lintegral_prod_right (by
          have hcomp : Measurable (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ =>
              ((p.2, p.1), t)) :=
            (measurable_snd.prodMk measurable_fst).prodMk measurable_const
          exact hmeas3.comp hcomp)
      exact hmpNeg.lintegral_comp hmeasInner
    rw [hstep2]
    have hmeas_tηρ : Measurable (fun p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ =>
        ENNReal.ofReal (norm3 u * p.2.2 * p.1 * Real.exp (-(p.2.2 ^ 2 + p.1 ^ 2) / 2)) *
          g (postCollisionV v vStar (smul3 (Real.sqrt (p.2.2 ^ 2 + p.1 ^ 2))⁻¹
            (applyMat3 R ![p.2.2, p.1 * p.2.1.1 0, p.1 * p.2.1.1 1])))) := by
      have hcomp : Measurable (fun p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ =>
          ((p.2.2, p.2.1), p.1)) :=
        ((measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd)).prodMk measurable_fst
      exact hmeas3.comp hcomp
    have hmeas_tη : Measurable (fun p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 =>
        ∫⁻ ρ : ℝ,
          ENNReal.ofReal (norm3 u * ρ * p.1 * Real.exp (-(ρ ^ 2 + p.1 ^ 2) / 2)) *
            g (postCollisionV v vStar (smul3 (Real.sqrt (ρ ^ 2 + p.1 ^ 2))⁻¹
              (applyMat3 R ![ρ, p.1 * p.2.1 0, p.1 * p.2.1 1]))) ∂μI) :=
      Measurable.lintegral_prod_right (by
        have hcomp : Measurable (fun q : (ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) × ℝ =>
            (q.1.1, q.1.2, q.2)) :=
          (measurable_fst.comp measurable_fst).prodMk
            ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
        exact hmeas_tηρ.comp hcomp)
    rw [lintegral_lintegral_swap hmeas_tη.aemeasurable]
    have hswap_tρ : ∀ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (∫⁻ t : ℝ, ∫⁻ ρ : ℝ,
          ENNReal.ofReal (norm3 u * ρ * t * Real.exp (-(ρ ^ 2 + t ^ 2) / 2)) *
            g (postCollisionV v vStar (smul3 (Real.sqrt (ρ ^ 2 + t ^ 2))⁻¹
              (applyMat3 R ![ρ, t * η.1 0, t * η.1 1]))) ∂μI ∂μI) =
        ∫⁻ ρ : ℝ, ∫⁻ t : ℝ,
          ENNReal.ofReal (norm3 u * ρ * t * Real.exp (-(ρ ^ 2 + t ^ 2) / 2)) *
            g (postCollisionV v vStar (smul3 (Real.sqrt (ρ ^ 2 + t ^ 2))⁻¹
              (applyMat3 R ![ρ, t * η.1 0, t * η.1 1]))) ∂μI ∂μI := fun η =>
      lintegral_lintegral_swap (by
        have hcomp : Measurable (fun p : ℝ × ℝ => (p.1, η, p.2)) :=
          measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
        exact (hmeas_tηρ.comp hcomp).aemeasurable)
    have hstep3 :
        (∫⁻ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ∫⁻ t : ℝ, ∫⁻ ρ : ℝ,
          ENNReal.ofReal (norm3 u * ρ * t * Real.exp (-(ρ ^ 2 + t ^ 2) / 2)) *
            g (postCollisionV v vStar (smul3 (Real.sqrt (ρ ^ 2 + t ^ 2))⁻¹
              (applyMat3 R ![ρ, t * η.1 0, t * η.1 1]))) ∂μI ∂μI ∂μS1) =
        ∫⁻ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ∫⁻ ρ : ℝ, ∫⁻ t : ℝ,
          ENNReal.ofReal (norm3 u * ρ * t * Real.exp (-(ρ ^ 2 + t ^ 2) / 2)) *
            g (postCollisionV v vStar (smul3 (Real.sqrt (ρ ^ 2 + t ^ 2))⁻¹
              (applyMat3 R ![ρ, t * η.1 0, t * η.1 1]))) ∂μI ∂μI ∂μS1 :=
      lintegral_congr hswap_tρ
    rw [hstep3]
    have hmeas_ηρ : Measurable (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ =>
        ∫⁻ t : ℝ,
          ENNReal.ofReal (norm3 u * p.2 * t * Real.exp (-(p.2 ^ 2 + t ^ 2) / 2)) *
            g (postCollisionV v vStar (smul3 (Real.sqrt (p.2 ^ 2 + t ^ 2))⁻¹
              (applyMat3 R ![p.2, t * p.1.1 0, t * p.1.1 1]))) ∂μI) :=
      Measurable.lintegral_prod_right (by
        have hcomp : Measurable (fun q : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ) × ℝ =>
            ((q.1.2, q.1.1), q.2)) :=
          ((measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp measurable_fst)).prodMk measurable_snd
        exact hmeas3.comp hcomp)
    rw [lintegral_lintegral_swap hmeas_ηρ.aemeasurable]

/-- The exchange term with `v_*` as an integral over `w` with the kernel `π |v - w| M(w)`, for measurable `g : Vec3 → ENNReal`. -/
public lemma carleman_exchange_lintegral (v : Vec3) {g : Vec3 → ENNReal} (_hg : Measurable g) :
    (∫⁻ vStar : Vec3, ∫⁻ ω : UnitSphere3,
        ENNReal.ofReal (collisionKernelB v vStar (WithLp.ofLp ω.1) * unitMaxwellian vStar) * g vStar
        ∂sphereMeasure3 ∂volume) =
      ∫⁻ w : Vec3,
        ENNReal.ofReal (Real.pi * norm3 (sub3 v w) * unitMaxwellian w) * g w ∂volume := by
  refine lintegral_congr fun w => ?_
  have h1 :
      (∫⁻ ω : UnitSphere3,
        ENNReal.ofReal (collisionKernelB v w (WithLp.ofLp ω.1) * unitMaxwellian w) * g w ∂sphereMeasure3) =
      (∫⁻ ω : UnitSphere3,
        ENNReal.ofReal (collisionKernelB v w (WithLp.ofLp ω.1)) ∂sphereMeasure3) *
        (ENNReal.ofReal (unitMaxwellian w) * g w) := by
    have hrew : ∀ ω : UnitSphere3,
        ENNReal.ofReal (collisionKernelB v w (WithLp.ofLp ω.1) * unitMaxwellian w) * g w =
          ENNReal.ofReal (collisionKernelB v w (WithLp.ofLp ω.1)) *
            (ENNReal.ofReal (unitMaxwellian w) * g w) := fun ω => by
      rw [ENNReal.ofReal_mul (collisionKernelB_nonneg _ _ _), mul_assoc]
    simp_rw [hrew]
    have hmeasB : Measurable (fun ω : UnitSphere3 =>
        ENNReal.ofReal (collisionKernelB v w (WithLp.ofLp ω.1))) := by
      have hω : Continuous (fun ω : UnitSphere3 => (WithLp.ofLp ω.1 : Vec3)) :=
        (PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).comp continuous_subtype_val
      have hdot : Continuous (fun ω : UnitSphere3 => dot3 (sub3 v w) (WithLp.ofLp ω.1)) :=
        continuous_finsetSum _ fun i _ => continuous_const.mul ((continuous_apply i).comp hω)
      exact (continuous_const.max hdot).measurable.ennreal_ofReal
    exact lintegral_mul_const _ hmeasB
  rw [h1, show (∫⁻ ω : UnitSphere3, ENNReal.ofReal (collisionKernelB v w (WithLp.ofLp ω.1)) ∂sphereMeasure3) =
      ENNReal.ofReal (Real.pi * norm3 (sub3 v w)) from sphere_pos_dot_lintegral (sub3 v w),
    ← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg Real.pi_pos.le (norm3_nonneg_cci _))]

/-! ### The kernel (3.3) and the collision integral at a point `v` -/

private lemma sub3_ne_zero_of_ne_cci {v w : Vec3} (h : v ≠ w) : sub3 v w ≠ 0 := by
  intro h0; apply h; funext i
  have hi := congrFun h0 i; simp [sub3, sub_eq_zero] at hi; exact hi

/-- Algebra for the exponent of the gain part of (3.3), from the factors `M(v)^{b/2}` and `M(w)^{-b/2}`. -/
private lemma carleman_gain_weight_algebra (b : ℝ) (v w : Vec3) (hvw : v ≠ w) :
    (unitMaxwellian v) ^ (b / 2) *
      ((1 / (Real.sqrt (2 * Real.pi) * norm3 (sub3 v w))) *
        Real.exp (-((dot3 w (smul3 (norm3 (sub3 v w))⁻¹ (sub3 v w))) ^ 2) / 2)) *
      (unitMaxwellian w) ^ (-(b / 2)) =
    (1 / (Real.sqrt (2 * Real.pi) * norm3 (sub3 v w))) *
      Real.exp (-((b * (dot3 v (smul3 (norm3 (sub3 v w))⁻¹ (sub3 v w))) ^ 2 +
        (2 - b) * (dot3 w (smul3 (norm3 (sub3 v w))⁻¹ (sub3 v w))) ^ 2) / 4)) := by
  set r := norm3 (sub3 v w)
  set n := smul3 r⁻¹ (sub3 v w)
  have hr : 0 < r := norm3_pos_of_ne_zero_cci (sub3_ne_zero_of_ne_cci hvw)
  have hdiff_sq : normSq3 v - normSq3 w = (dot3 v n) ^ 2 - (dot3 w n) ^ 2 := by
    have hvn_wn : dot3 v n - dot3 w n = r := by
      have hsub : dot3 v n - dot3 w n = dot3 (sub3 v w) n := by
        unfold dot3 sub3; rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hsub]
      have hsc : dot3 (sub3 v w) n = r⁻¹ * normSq3 (sub3 v w) := by
        unfold normSq3 dot3 n smul3; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hsc, ← norm3_sq_cci (sub3 v w)]
      change r⁻¹ * r ^ 2 = r
      field_simp [hr.ne']
    have hvn_add_wn : r * (dot3 v n + dot3 w n) = normSq3 v - normSq3 w := by
      have h1 : r * (dot3 v n + dot3 w n) = dot3 (sub3 v w) (fun i => v i + w i) := by
        unfold dot3 n smul3 sub3
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        field_simp [hr.ne']
      rw [h1]
      unfold normSq3 dot3 sub3
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    nlinarith [hvn_wn, hvn_add_wn]
  have hMv : (unitMaxwellian v) ^ (b / 2) =
      ((2 * Real.pi) ^ (-(3 : ℝ) / 2)) ^ (b / 2) * Real.exp (-(b * normSq3 v / 4)) := by
    unfold unitMaxwellian
    rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
    congr 2; ring
  have hMw : (unitMaxwellian w) ^ (-(b / 2)) =
      ((2 * Real.pi) ^ (-(3 : ℝ) / 2)) ^ (-(b / 2)) * Real.exp (b * normSq3 w / 4) := by
    unfold unitMaxwellian
    rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
    congr 2; ring
  have hcancel : ((2 * Real.pi) ^ (-(3 : ℝ) / 2)) ^ (b / 2) *
      ((2 * Real.pi) ^ (-(3 : ℝ) / 2)) ^ (-(b / 2)) = 1 := by
    rw [← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero]
  rw [hMv, hMw]
  calc ((2 * Real.pi) ^ (-(3 : ℝ) / 2)) ^ (b / 2) * Real.exp (-(b * normSq3 v / 4)) *
        ((1 / (Real.sqrt (2 * Real.pi) * r)) * Real.exp (-((dot3 w n) ^ 2) / 2)) *
        (((2 * Real.pi) ^ (-(3 : ℝ) / 2)) ^ (-(b / 2)) * Real.exp (b * normSq3 w / 4))
      = (((2 * Real.pi) ^ (-(3 : ℝ) / 2)) ^ (b / 2) * ((2 * Real.pi) ^ (-(3 : ℝ) / 2)) ^ (-(b / 2))) *
        (1 / (Real.sqrt (2 * Real.pi) * r)) *
        (Real.exp (-(b * normSq3 v / 4)) * Real.exp (b * normSq3 w / 4) * Real.exp (-((dot3 w n) ^ 2) / 2)) := by ring
    _ = (1 / (Real.sqrt (2 * Real.pi) * r)) *
        Real.exp (-(b * (normSq3 v - normSq3 w) / 4) - (dot3 w n) ^ 2 / 2) := by
        rw [hcancel, one_mul, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
    _ = (1 / (Real.sqrt (2 * Real.pi) * r)) *
        Real.exp (-((b * (dot3 v n) ^ 2 + (2 - b) * (dot3 w n) ^ 2) / 4)) := by
        rw [hdiff_sq]; congr 2; ring

private lemma gaussianExpect3D_eq_integral_vec3 {F : Vec3 → ℝ}
    (hInt : Integrable (fun v : Vec3 => F v * unitMaxwellian v) volume) :
    gaussianExpect3D F = ∫ v : Vec3, F v * unitMaxwellian v := by
  have hmp := vec3EquivC_mp.symm
  have hIntP : Integrable (fun q : ℝ × (ℝ × ℝ) =>
      F (vec3EquivC.symm q) * unitMaxwellian (vec3EquivC.symm q))
      (volume.prod (volume.prod volume)) :=
    (hmp.integrable_comp_emb vec3EquivC.symm.measurableEmbedding).mpr hInt
  rw [← hmp.integral_comp' (g := fun v : Vec3 => F v * unitMaxwellian v),
    integral_prod _ hIntP]
  unfold gaussianExpect3D
  refine integral_congr_ae ?_
  filter_upwards [hIntP.prod_right_ae] with x hx
  rw [integral_prod _ hx]
  refine integral_congr_ae (ae_of_all _ fun y => integral_congr_ae (ae_of_all _ fun z => ?_))
  simp [vec3EquivC_symm_apply]

private lemma integrable_norm3_sub_mul_unitMaxwellian (v : Vec3) :
    Integrable (fun w : Vec3 => norm3 (sub3 v w) * unitMaxwellian w) volume := by
  have hcont : Continuous (fun w : Vec3 => norm3 (sub3 v w) * unitMaxwellian w) := by
    have hsub : Continuous (fun w : Vec3 => sub3 v w) :=
      continuous_pi fun i => continuous_const.sub (continuous_apply i)
    have hns : Continuous (fun w : Vec3 => normSq3 w) := by unfold normSq3 dot3; fun_prop
    exact (Real.continuous_sqrt.comp (hns.comp hsub)).mul
      (continuous_const.mul (Real.continuous_exp.comp ((hns.neg).div_const 2)))
  have hdom : Integrable (fun w : Vec3 =>
      ((norm3 v + 1 + 4) * (2 * Real.pi) ^ (-(3 : ℝ) / 2)) * Real.exp (-(normSq3 w) / 4)) volume :=
    integrable_exp_neg_normSq3_div_four.const_mul ((norm3 v + 1 + 4) * (2 * Real.pi) ^ (-(3 : ℝ) / 2))
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun w => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (norm3_nonneg_cci _) (unitMaxwellian_nonneg_cci w))]
  have htri : norm3 (sub3 v w) ≤ norm3 v + norm3 w := by
    have h1 : norm3 (sub3 v w) = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin 3)) - WithLp.toLp 2 w‖ := by
      rw [← norm_toLp_eq_norm3]; rfl
    rw [h1, ← norm_toLp_eq_norm3 v, ← norm_toLp_eq_norm3 w]
    exact norm_sub_le _ _
  have hnw : norm3 w ≤ 1 + normSq3 w := by
    nlinarith [norm3_sq_cci w, Real.sqrt_nonneg (normSq3 w), sq_nonneg (norm3 w - 1)]
  have hexp_bound : normSq3 w * Real.exp (-(normSq3 w) / 4) ≤ 4 := by
    have h1 := Real.add_one_le_exp (normSq3 w / 4)
    have h3 : Real.exp (-(normSq3 w) / 4) = (Real.exp (normSq3 w / 4))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [h3, mul_inv_le_iff₀ (Real.exp_pos _)]; linarith
  have hexp_split : Real.exp (-(normSq3 w) / 2) =
      Real.exp (-(normSq3 w) / 4) * Real.exp (-(normSq3 w) / 4) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp_le1 : Real.exp (-(normSq3 w) / 4) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [normSq3_nonneg_cci w])
  unfold unitMaxwellian
  have hMpos : (0 : ℝ) < (2 * Real.pi) ^ (-(3 : ℝ) / 2) := by positivity
  have hstep : norm3 (sub3 v w) * Real.exp (-(normSq3 w) / 2) ≤
      (norm3 v + 1 + 4) * Real.exp (-(normSq3 w) / 4) := by
    rw [hexp_split]
    have h1 : norm3 (sub3 v w) * Real.exp (-(normSq3 w) / 4) ≤ norm3 v + 1 + 4 := by
      calc norm3 (sub3 v w) * Real.exp (-(normSq3 w) / 4)
          ≤ (norm3 v + 1 + normSq3 w) * Real.exp (-(normSq3 w) / 4) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
        _ = (norm3 v + 1) * Real.exp (-(normSq3 w) / 4) + normSq3 w * Real.exp (-(normSq3 w) / 4) := by ring
        _ ≤ (norm3 v + 1) * 1 + 4 := add_le_add
            (mul_le_mul_of_nonneg_left hexp_le1 (by linarith [norm3_nonneg_cci v])) hexp_bound
        _ = norm3 v + 1 + 4 := by ring
    nlinarith [Real.exp_pos (-(normSq3 w) / 4)]
  calc norm3 (sub3 v w) * ((2 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (-(normSq3 w) / 2))
      = (2 * Real.pi) ^ (-(3 : ℝ) / 2) * (norm3 (sub3 v w) * Real.exp (-(normSq3 w) / 2)) := by ring
    _ ≤ (2 * Real.pi) ^ (-(3 : ℝ) / 2) * ((norm3 v + 1 + 4) * Real.exp (-(normSq3 w) / 4)) :=
        mul_le_mul_of_nonneg_left hstep hMpos.le
    _ = ((norm3 v + 1 + 4) * (2 * Real.pi) ^ (-(3 : ℝ) / 2)) * Real.exp (-(normSq3 w) / 4) := by ring

/-- The collision frequency as an integral: `collisionFreq v = ∫ w : Vec3, π * |v - w| * M(w) dw`. -/
public lemma collisionFreq_eq_integral (v : Vec3) :
    collisionFreq v = ∫ w : Vec3, Real.pi * norm3 (sub3 v w) * unitMaxwellian w := by
  unfold collisionFreq
  rw [gaussianExpect3D_eq_integral_vec3 (integrable_norm3_sub_mul_unitMaxwellian v),
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun w => by ring)

private lemma measurable_collisionFreq_cci : Measurable collisionFreq := by
  have hcf_eq : collisionFreq = fun v =>
      ∫ w : Vec3, Real.pi * norm3 (sub3 v w) * unitMaxwellian w := funext collisionFreq_eq_integral
  rw [hcf_eq]
  have hcont : Continuous (fun p : Vec3 × Vec3 =>
      Real.pi * norm3 (sub3 p.1 p.2) * unitMaxwellian p.2) := by
    have hsub : Continuous (fun p : Vec3 × Vec3 => sub3 p.1 p.2) :=
      continuous_pi fun i => ((continuous_apply i).comp continuous_fst).sub
        ((continuous_apply i).comp continuous_snd)
    have hns : Continuous (fun x : Vec3 => normSq3 x) := by unfold normSq3 dot3; fun_prop
    exact (continuous_const.mul (Real.continuous_sqrt.comp (hns.comp hsub))).mul
      ((continuous_const.mul (Real.continuous_exp.comp ((hns.neg).div_const 2))).comp continuous_snd)
  exact hcont.stronglyMeasurable.integral_prod_right.measurable

private lemma integrable_collisionFreq_mul_unitMaxwellian :
    Integrable (fun v : Vec3 => collisionFreq v * unitMaxwellian v) volume := by
  obtain ⟨_, c₂, _, hc₂, hFr⟩ := collision_freq_comparable_proof
  have hdom : Integrable (fun v : Vec3 =>
      (c₂ * (1 + 4) * (2 * Real.pi) ^ (-(3 : ℝ) / 2)) * Real.exp (-(normSq3 v) / 4)) volume :=
    integrable_exp_neg_normSq3_div_four.const_mul (c₂ * (1 + 4) * (2 * Real.pi) ^ (-(3 : ℝ) / 2))
  have hMcont : Continuous unitMaxwellian := by
    have hns : Continuous (fun x : Vec3 => normSq3 x) := by unfold normSq3 dot3; fun_prop
    exact continuous_const.mul (Real.continuous_exp.comp ((hns.neg).div_const 2))
  refine hdom.mono' (measurable_collisionFreq_cci.mul hMcont.measurable).aestronglyMeasurable
    (ae_of_all _ fun v => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (collisionFreq_pos_cci v).le (unitMaxwellian_nonneg_cci v))]
  have hle := (hFr v).2
  have hwm : weightM v ≤ 1 + normSq3 v := by
    unfold weightM
    rw [Real.sqrt_le_left (by linarith [normSq3_nonneg_cci v])]
    nlinarith [normSq3_nonneg_cci v]
  have hexp_bound : normSq3 v * Real.exp (-(normSq3 v) / 4) ≤ 4 := by
    have h1 := Real.add_one_le_exp (normSq3 v / 4)
    have h3 : Real.exp (-(normSq3 v) / 4) = (Real.exp (normSq3 v / 4))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [h3, mul_inv_le_iff₀ (Real.exp_pos _)]; linarith
  have hexp_split : Real.exp (-(normSq3 v) / 2) =
      Real.exp (-(normSq3 v) / 4) * Real.exp (-(normSq3 v) / 4) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp_le1 : Real.exp (-(normSq3 v) / 4) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [normSq3_nonneg_cci v])
  unfold unitMaxwellian
  have hMpos : (0 : ℝ) < (2 * Real.pi) ^ (-(3 : ℝ) / 2) := by positivity
  have hstep : weightM v * Real.exp (-(normSq3 v) / 2) ≤ (1 + 4) * Real.exp (-(normSq3 v) / 4) := by
    rw [hexp_split]
    have h1' : weightM v * Real.exp (-(normSq3 v) / 4) ≤ 1 + 4 := by
      calc weightM v * Real.exp (-(normSq3 v) / 4)
          ≤ (1 + normSq3 v) * Real.exp (-(normSq3 v) / 4) :=
            mul_le_mul_of_nonneg_right hwm (Real.exp_pos _).le
        _ = 1 * Real.exp (-(normSq3 v) / 4) + normSq3 v * Real.exp (-(normSq3 v) / 4) := by ring
        _ ≤ 1 * 1 + 4 := add_le_add (mul_le_mul_of_nonneg_left hexp_le1 (by norm_num)) hexp_bound
        _ = 1 + 4 := by ring
    nlinarith [Real.exp_pos (-(normSq3 v) / 4)]
  calc collisionFreq v * ((2 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (-(normSq3 v) / 2))
      ≤ (c₂ * weightM v) * ((2 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (-(normSq3 v) / 2)) :=
        mul_le_mul_of_nonneg_right hle (by positivity)
    _ = c₂ * (2 * Real.pi) ^ (-(3 : ℝ) / 2) * (weightM v * Real.exp (-(normSq3 v) / 2)) := by ring
    _ ≤ c₂ * (2 * Real.pi) ^ (-(3 : ℝ) / 2) * ((1 + 4) * Real.exp (-(normSq3 v) / 4)) :=
        mul_le_mul_of_nonneg_left hstep (by positivity)
    _ = (c₂ * (1 + 4) * (2 * Real.pi) ^ (-(3 : ℝ) / 2)) * Real.exp (-(normSq3 v) / 4) := by ring

/-- Two integrable functions have the same integral if their positive parts and their negative parts have the same `lintegral`. -/
private lemma integral_eq_of_lintegral_pos_neg_eq
    {F : Vec3 → ℝ} {G : Vec3 × UnitSphere3 → ℝ}
    (hIF : Integrable F volume) (hIG : Integrable G (volume.prod sphereMeasure3))
    (hP : (∫⁻ a, ENNReal.ofReal (max 0 (F a)) ∂volume) =
          (∫⁻ b, ENNReal.ofReal (max 0 (G b)) ∂(volume.prod sphereMeasure3)))
    (hN : (∫⁻ a, ENNReal.ofReal (max 0 (-F a)) ∂volume) =
          (∫⁻ b, ENNReal.ofReal (max 0 (-G b)) ∂(volume.prod sphereMeasure3))) :
    (∫ a, F a ∂volume) = (∫ b, G b ∂(volume.prod sphereMeasure3)) := by
  have hFP : Integrable (fun a => max 0 (F a)) volume := by
    simpa [max_comm] using hIF.pos_part
  have hFN : Integrable (fun a => max 0 (-F a)) volume := by
    simpa [max_comm] using hIF.neg.pos_part
  have hGP : Integrable (fun b => max 0 (G b)) (volume.prod sphereMeasure3) := by
    simpa [max_comm] using hIG.pos_part
  have hGN : Integrable (fun b => max 0 (-G b)) (volume.prod sphereMeasure3) := by
    simpa [max_comm] using hIG.neg.pos_part
  have hFsplit : (∫ a, F a ∂volume) = (∫ a, max 0 (F a) ∂volume) - (∫ a, max 0 (-F a) ∂volume) := by
    rw [← integral_sub hFP hFN]
    refine integral_congr_ae (ae_of_all _ fun a => ?_)
    by_cases h0 : 0 ≤ F a
    · simp [max_eq_right h0, max_eq_left (neg_nonpos.mpr h0)]
    · push Not at h0; simp [max_eq_left h0.le, max_eq_right (neg_nonneg.mpr h0.le)]
  have hGsplit : (∫ b, G b ∂(volume.prod sphereMeasure3)) =
      (∫ b, max 0 (G b) ∂(volume.prod sphereMeasure3)) -
      (∫ b, max 0 (-G b) ∂(volume.prod sphereMeasure3)) := by
    rw [← integral_sub hGP hGN]
    refine integral_congr_ae (ae_of_all _ fun b => ?_)
    by_cases h0 : 0 ≤ G b
    · simp [max_eq_right h0, max_eq_left (neg_nonpos.mpr h0)]
    · push Not at h0; simp [max_eq_left h0.le, max_eq_right (neg_nonneg.mpr h0.le)]
  rw [hFsplit, hGsplit,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => le_max_left 0 _) hFP.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => le_max_left 0 _) hFN.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => le_max_left 0 _) hGP.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => le_max_left 0 _) hGN.aestronglyMeasurable,
    hP, hN]

/-- The identity behind (3.3), for every real `b`. Let `h` be measurable, and let the integrals of `B M(v_*) |h(v')|` and
`B M(v_*) |h(v_*)|` over `(v_*, ω)` be finite at `v`. Then the integral of `K_b(v, w) M(w)^{b/2} h(w)` over `w` is `M(v)^{b/2}`
times the integral of `B M(v_*) (h(v') + h(v_*') - h(v_*))` over `(v_*, ω)`. -/
public lemma carleman_pointwise_identity_of_lintegral_lt_top
    (b : ℝ) (v : Vec3) (h : Vec3 → ℝ) (hMeas : Measurable h)
    (hFinGain : (∫⁻ vStar : Vec3, ∫⁻ ω : UnitSphere3,
      ENNReal.ofReal (collisionKernelB v vStar (WithLp.ofLp ω.1) * unitMaxwellian vStar *
        |h (postCollisionV v vStar (WithLp.ofLp ω.1))|) ∂sphereMeasure3 ∂volume) < ⊤)
    (hFinExch : (∫⁻ vStar : Vec3, ∫⁻ ω : UnitSphere3,
      ENNReal.ofReal (collisionKernelB v vStar (WithLp.ofLp ω.1) * unitMaxwellian vStar *
        |h vStar|) ∂sphereMeasure3 ∂volume) < ⊤) :
    (∫ w : Vec3, carlemanKernel b v w * ((unitMaxwellian w) ^ (b / 2) * h w)) =
      (unitMaxwellian v) ^ (b / 2) *
        ∫ p : Vec3 × UnitSphere3,
          collisionKernelB v p.1 (WithLp.ofLp p.2.1) * unitMaxwellian p.1 *
            (h (postCollisionV v p.1 (WithLp.ofLp p.2.1)) +
             h (postCollisionVStar v p.1 (WithLp.ofLp p.2.1)) - h p.1)
        ∂(volume.prod sphereMeasure3) := by
  let kG : Vec3 → ℝ := fun w =>
    if v = w then 0 else
      (1 / (Real.sqrt (2 * Real.pi) * norm3 (sub3 v w))) *
        Real.exp (-((dot3 w (smul3 (norm3 (sub3 v w))⁻¹ (sub3 v w))) ^ 2) / 2)
  let kE : Vec3 → ℝ := fun w => Real.pi * norm3 (sub3 v w) * unitMaxwellian w
  have hkG_nn : ∀ w, 0 ≤ kG w := fun w => by
    dsimp only [kG]; split_ifs
    · exact le_rfl
    · exact mul_nonneg (one_div_nonneg.mpr (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
        (Real.exp_pos _).le
  have hkE_nn : ∀ w, 0 ≤ kE w := fun w =>
    mul_nonneg (mul_nonneg Real.pi_pos.le (Real.sqrt_nonneg _)) (unitMaxwellian_nonneg_cci w)
  have hKerEq : ∀ w : Vec3,
      carlemanKernel b v w * ((unitMaxwellian w) ^ (b / 2) * h w) =
        (unitMaxwellian v) ^ (b / 2) * ((2 * kG w - kE w) * h w) := by
    intro w
    by_cases hvw : v = w
    · subst hvw
      have h0 : norm3 (sub3 v v) = 0 := by simp [sub3, norm3, normSq3, dot3]
      simp [carlemanKernel, kG, kE, h0]
    · have hMpos : 0 < unitMaxwellian w := unitMaxwellian_pos_cci w
      have hMb2 : (unitMaxwellian w) ^ (1 - b / 2) * (unitMaxwellian w) ^ (b / 2) = unitMaxwellian w := by
        rw [← Real.rpow_add hMpos, sub_add_cancel, Real.rpow_one]
      have halg := carleman_gain_weight_algebra b v w hvw
      have hgain_eq :
          (2 / (Real.sqrt (2 * Real.pi) * norm3 (sub3 v w))) *
            Real.exp (-((b * (dot3 v (smul3 (norm3 (sub3 v w))⁻¹ (sub3 v w))) ^ 2 +
              (2 - b) * (dot3 w (smul3 (norm3 (sub3 v w))⁻¹ (sub3 v w))) ^ 2) / 4)) *
            (unitMaxwellian w) ^ (b / 2) =
          (unitMaxwellian v) ^ (b / 2) * (2 * kG w) := by
        have h2 : (2 / (Real.sqrt (2 * Real.pi) * norm3 (sub3 v w))) =
            2 * (1 / (Real.sqrt (2 * Real.pi) * norm3 (sub3 v w))) := by ring
        rw [h2, mul_assoc (2 : ℝ), ← halg]
        dsimp only [kG]; simp only [hvw, ↓reduceIte]
        have hcan : (unitMaxwellian w) ^ (-(b / 2)) * (unitMaxwellian w) ^ (b / 2) = 1 := by
          rw [← Real.rpow_add hMpos, neg_add_cancel, Real.rpow_zero]
        calc 2 * ((unitMaxwellian v) ^ (b / 2) *
              ((1 / (Real.sqrt (2 * Real.pi) * norm3 (sub3 v w))) *
                Real.exp (-((dot3 w (smul3 (norm3 (sub3 v w))⁻¹ (sub3 v w))) ^ 2) / 2)) *
              (unitMaxwellian w) ^ (-(b / 2))) * (unitMaxwellian w) ^ (b / 2)
            = (unitMaxwellian v) ^ (b / 2) * (2 * ((1 / (Real.sqrt (2 * Real.pi) * norm3 (sub3 v w))) *
                Real.exp (-((dot3 w (smul3 (norm3 (sub3 v w))⁻¹ (sub3 v w))) ^ 2) / 2))) *
              ((unitMaxwellian w) ^ (-(b / 2)) * (unitMaxwellian w) ^ (b / 2)) := by ring
          _ = (unitMaxwellian v) ^ (b / 2) * (2 * ((1 / (Real.sqrt (2 * Real.pi) * norm3 (sub3 v w))) *
                Real.exp (-((dot3 w (smul3 (norm3 (sub3 v w))⁻¹ (sub3 v w))) ^ 2) / 2))) := by
              rw [hcan, mul_one]
      have hexch_eq :
          Real.pi * norm3 (sub3 v w) * (unitMaxwellian v) ^ (b / 2) *
            (unitMaxwellian w) ^ (1 - b / 2) * (unitMaxwellian w) ^ (b / 2) =
          (unitMaxwellian v) ^ (b / 2) * kE w := by
        dsimp only [kE]
        calc Real.pi * norm3 (sub3 v w) * (unitMaxwellian v) ^ (b / 2) *
              (unitMaxwellian w) ^ (1 - b / 2) * (unitMaxwellian w) ^ (b / 2)
            = (unitMaxwellian v) ^ (b / 2) * (Real.pi * norm3 (sub3 v w) *
                ((unitMaxwellian w) ^ (1 - b / 2) * (unitMaxwellian w) ^ (b / 2))) := by ring
          _ = (unitMaxwellian v) ^ (b / 2) * (Real.pi * norm3 (sub3 v w) * unitMaxwellian w) := by
              rw [hMb2]
      unfold carlemanKernel
      simp only [hvw, ↓reduceIte]
      calc ((2 / (Real.sqrt (2 * Real.pi) * norm3 (sub3 v w))) *
              Real.exp (-((b * (dot3 v (smul3 (norm3 (sub3 v w))⁻¹ (sub3 v w))) ^ 2 +
                (2 - b) * (dot3 w (smul3 (norm3 (sub3 v w))⁻¹ (sub3 v w))) ^ 2) / 4)) -
            Real.pi * norm3 (sub3 v w) * (unitMaxwellian v) ^ (b / 2) * (unitMaxwellian w) ^ (1 - b / 2)) *
            ((unitMaxwellian w) ^ (b / 2) * h w)
          = ((2 / (Real.sqrt (2 * Real.pi) * norm3 (sub3 v w))) *
              Real.exp (-((b * (dot3 v (smul3 (norm3 (sub3 v w))⁻¹ (sub3 v w))) ^ 2 +
                (2 - b) * (dot3 w (smul3 (norm3 (sub3 v w))⁻¹ (sub3 v w))) ^ 2) / 4)) *
              (unitMaxwellian w) ^ (b / 2) -
            Real.pi * norm3 (sub3 v w) * (unitMaxwellian v) ^ (b / 2) *
              (unitMaxwellian w) ^ (1 - b / 2) * (unitMaxwellian w) ^ (b / 2)) * h w := by ring
        _ = ((unitMaxwellian v) ^ (b / 2) * (2 * kG w) - (unitMaxwellian v) ^ (b / 2) * kE w) * h w := by
            rw [hgain_eq, hexch_eq]
        _ = (unitMaxwellian v) ^ (b / 2) * ((2 * kG w - kE w) * h w) := by ring
  have hMeasG : Measurable kG := by
    refine measurable_of_restrict_of_restrict_compl (measurableSet_singleton v) ?_ ?_
    · have heq : ({v} : Set Vec3).domRestrict kG = fun _ => 0 := by
        ext ⟨w, hw⟩; simp [Set.domRestrict, Set.mem_singleton_iff.mp hw, kG]
      rw [heq]; exact measurable_const
    · have heq : ({v}ᶜ : Set Vec3).domRestrict kG = fun w =>
          (1 / (Real.sqrt (2 * Real.pi) * norm3 (sub3 v w.1))) *
            Real.exp (-((dot3 w.1 (smul3 (norm3 (sub3 v w.1))⁻¹ (sub3 v w.1))) ^ 2) / 2) := by
        ext ⟨w, hw⟩
        have hne : v ≠ w := fun h => hw h.symm
        simp [Set.domRestrict, kG, hne]
      rw [heq]
      have hsub : Continuous (fun w : ({v}ᶜ : Set Vec3) => sub3 v w.1) :=
        continuous_pi fun i => continuous_const.sub ((continuous_apply i).comp continuous_subtype_val)
      have hns : Continuous (fun w : ({v}ᶜ : Set Vec3) => normSq3 (sub3 v w.1)) := by
        unfold normSq3 dot3; fun_prop
      have hn : Continuous (fun w : ({v}ᶜ : Set Vec3) => norm3 (sub3 v w.1)) :=
        Real.continuous_sqrt.comp hns
      have hne : ∀ w : ({v}ᶜ : Set Vec3), norm3 (sub3 v w.1) ≠ 0 := fun ⟨w, hw⟩ =>
        (norm3_pos_of_ne_zero_cci (sub3_ne_zero_of_ne_cci fun h => hw h.symm)).ne'
      have hunit : Continuous (fun w : ({v}ᶜ : Set Vec3) => smul3 (norm3 (sub3 v w.1))⁻¹ (sub3 v w.1)) :=
        continuous_pi fun i => (hn.inv₀ hne).mul ((continuous_apply i).comp hsub)
      have hdot : Continuous (fun w : ({v}ᶜ : Set Vec3) =>
          dot3 w.1 (smul3 (norm3 (sub3 v w.1))⁻¹ (sub3 v w.1))) :=
        continuous_finsetSum _ fun i _ =>
          ((continuous_apply i).comp continuous_subtype_val).mul ((continuous_apply i).comp hunit)
      have hcont : Continuous (fun w : ({v}ᶜ : Set Vec3) =>
          (1 / (Real.sqrt (2 * Real.pi) * norm3 (sub3 v w.1))) *
            Real.exp (-((dot3 w.1 (smul3 (norm3 (sub3 v w.1))⁻¹ (sub3 v w.1))) ^ 2) / 2)) :=
        (continuous_const.div (continuous_const.mul hn) fun w =>
          mul_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne' (hne w)).mul
          (Real.continuous_exp.comp (((hdot.pow 2).neg).div_const 2))
      exact hcont.measurable
  have hMeasE : Measurable kE := by
    have hsub : Continuous (fun w : Vec3 => sub3 v w) :=
      continuous_pi fun i => continuous_const.sub (continuous_apply i)
    have hns : Continuous (fun w : Vec3 => normSq3 w) := by unfold normSq3 dot3; fun_prop
    exact ((continuous_const.mul (Real.continuous_sqrt.comp (hns.comp hsub))).mul
      (continuous_const.mul (Real.continuous_exp.comp ((hns.neg).div_const 2)))).measurable
  have hContBM : Continuous (fun p : Vec3 × UnitSphere3 =>
      collisionKernelB v p.1 (WithLp.ofLp p.2.1) * unitMaxwellian p.1) := by
    have hω : Continuous (fun p : Vec3 × UnitSphere3 => (WithLp.ofLp p.2.1 : Vec3)) :=
      (PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_subtype_val.comp continuous_snd)
    have hsub : Continuous (fun p : Vec3 × UnitSphere3 => sub3 v p.1) :=
      continuous_pi fun i => continuous_const.sub ((continuous_apply i).comp continuous_fst)
    have hdot : Continuous (fun p : Vec3 × UnitSphere3 => dot3 (sub3 v p.1) (WithLp.ofLp p.2.1)) :=
      continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hsub).mul ((continuous_apply i).comp hω)
    have hM : Continuous (fun p : Vec3 × UnitSphere3 => unitMaxwellian p.1) := by
      have hns : Continuous (fun x : Vec3 => normSq3 x) := by unfold normSq3 dot3; fun_prop
      exact (continuous_const.mul (Real.continuous_exp.comp ((hns.neg).div_const 2))).comp continuous_fst
    exact (continuous_const.max hdot).mul hM
  have hBM_nn : ∀ p : Vec3 × UnitSphere3,
      0 ≤ collisionKernelB v p.1 (WithLp.ofLp p.2.1) * unitMaxwellian p.1 := fun p =>
    mul_nonneg (le_max_left 0 _) (unitMaxwellian_nonneg_cci p.1)
  have hContV' : Continuous (fun p : Vec3 × UnitSphere3 => postCollisionV v p.1 (WithLp.ofLp p.2.1)) := by
    have hω : Continuous (fun p : Vec3 × UnitSphere3 => (WithLp.ofLp p.2.1 : Vec3)) :=
      (PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_subtype_val.comp continuous_snd)
    have hsub : Continuous (fun p : Vec3 × UnitSphere3 => sub3 v p.1) :=
      continuous_pi fun i => continuous_const.sub ((continuous_apply i).comp continuous_fst)
    have hdot : Continuous (fun p : Vec3 × UnitSphere3 => dot3 (sub3 v p.1) (WithLp.ofLp p.2.1)) :=
      continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hsub).mul ((continuous_apply i).comp hω)
    exact continuous_pi fun i => continuous_const.sub (hdot.mul ((continuous_apply i).comp hω))
  have hContVS' : Continuous (fun p : Vec3 × UnitSphere3 => postCollisionVStar v p.1 (WithLp.ofLp p.2.1)) := by
    have hω : Continuous (fun p : Vec3 × UnitSphere3 => (WithLp.ofLp p.2.1 : Vec3)) :=
      (PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_subtype_val.comp continuous_snd)
    have hsub : Continuous (fun p : Vec3 × UnitSphere3 => sub3 v p.1) :=
      continuous_pi fun i => continuous_const.sub ((continuous_apply i).comp continuous_fst)
    have hdot : Continuous (fun p : Vec3 × UnitSphere3 => dot3 (sub3 v p.1) (WithLp.ofLp p.2.1)) :=
      continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hsub).mul ((continuous_apply i).comp hω)
    exact continuous_pi fun i => ((continuous_apply i).comp continuous_fst).add (hdot.mul ((continuous_apply i).comp hω))
  have hPos' : ∀ (f : Vec3 → ℝ), Measurable f → (∀ x, 0 ≤ f x) →
      (∫⁻ w : Vec3, ENNReal.ofReal (kG w * f w) ∂volume) =
        ∫⁻ p : Vec3 × UnitSphere3,
          ENNReal.ofReal (collisionKernelB v p.1 (WithLp.ofLp p.2.1) * unitMaxwellian p.1 *
            f (postCollisionV v p.1 (WithLp.ofLp p.2.1))) ∂(volume.prod sphereMeasure3) := by
    intro f hf _
    have h1 := carleman_gain_v'_lintegral v (g := fun x => ENNReal.ofReal (f x)) hf.ennreal_ofReal
    have hm : Measurable (fun p : Vec3 × UnitSphere3 =>
        ENNReal.ofReal (collisionKernelB v p.1 (WithLp.ofLp p.2.1) * unitMaxwellian p.1 *
          f (postCollisionV v p.1 (WithLp.ofLp p.2.1)))) :=
      (hContBM.measurable.mul (hf.comp hContV'.measurable)).ennreal_ofReal
    rw [lintegral_prod _ hm.aemeasurable]
    have hL : (∫⁻ w : Vec3, ENNReal.ofReal (kG w * f w) ∂volume) =
        ∫⁻ w : Vec3, ENNReal.ofReal (kG w) * ENNReal.ofReal (f w) ∂volume :=
      lintegral_congr fun w => ENNReal.ofReal_mul (hkG_nn w)
    have hR : (∫⁻ vStar : Vec3, ∫⁻ ω : UnitSphere3,
          ENNReal.ofReal (collisionKernelB v vStar (WithLp.ofLp ω.1) * unitMaxwellian vStar *
            f (postCollisionV v vStar (WithLp.ofLp ω.1))) ∂sphereMeasure3 ∂volume) =
        ∫⁻ vStar : Vec3, ∫⁻ ω : UnitSphere3,
          ENNReal.ofReal (collisionKernelB v vStar (WithLp.ofLp ω.1) * unitMaxwellian vStar) *
            ENNReal.ofReal (f (postCollisionV v vStar (WithLp.ofLp ω.1))) ∂sphereMeasure3 ∂volume :=
      lintegral_congr fun vStar => lintegral_congr fun ω => ENNReal.ofReal_mul (hBM_nn (vStar, ω))
    rw [hL, hR, ← h1]
  have hPosStar : ∀ (f : Vec3 → ℝ), Measurable f → (∀ x, 0 ≤ f x) →
      (∫⁻ w : Vec3, ENNReal.ofReal (kG w * f w) ∂volume) =
        ∫⁻ p : Vec3 × UnitSphere3,
          ENNReal.ofReal (collisionKernelB v p.1 (WithLp.ofLp p.2.1) * unitMaxwellian p.1 *
            f (postCollisionVStar v p.1 (WithLp.ofLp p.2.1))) ∂(volume.prod sphereMeasure3) := by
    intro f hf hnn
    rw [hPos' f hf hnn]
    have hm1 : Measurable (fun p : Vec3 × UnitSphere3 =>
        ENNReal.ofReal (collisionKernelB v p.1 (WithLp.ofLp p.2.1) * unitMaxwellian p.1 *
          f (postCollisionV v p.1 (WithLp.ofLp p.2.1)))) :=
      (hContBM.measurable.mul (hf.comp hContV'.measurable)).ennreal_ofReal
    have hm2 : Measurable (fun p : Vec3 × UnitSphere3 =>
        ENNReal.ofReal (collisionKernelB v p.1 (WithLp.ofLp p.2.1) * unitMaxwellian p.1 *
          f (postCollisionVStar v p.1 (WithLp.ofLp p.2.1)))) :=
      (hContBM.measurable.mul (hf.comp hContVS'.measurable)).ennreal_ofReal
    rw [lintegral_prod _ hm1.aemeasurable, lintegral_prod _ hm2.aemeasurable]
    refine lintegral_congr fun vStar => ?_
    have hsym := carleman_gain_symm_lintegral v vStar (g := fun x => ENNReal.ofReal (f x)) hf.ennreal_ofReal
    have hf1 :
        (∫⁻ ω : UnitSphere3, ENNReal.ofReal (collisionKernelB v vStar (WithLp.ofLp ω.1) *
          unitMaxwellian vStar * f (postCollisionV v vStar (WithLp.ofLp ω.1))) ∂sphereMeasure3) =
        ENNReal.ofReal (unitMaxwellian vStar) *
          ∫⁻ ω : UnitSphere3, ENNReal.ofReal (collisionKernelB v vStar (WithLp.ofLp ω.1)) *
            ENNReal.ofReal (f (postCollisionV v vStar (WithLp.ofLp ω.1))) ∂sphereMeasure3 := by
      rw [← lintegral_const_mul _ (by
        have hω : Continuous (fun ω : UnitSphere3 => (WithLp.ofLp ω.1 : Vec3)) :=
          (PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).comp continuous_subtype_val
        have hdot : Continuous (fun ω : UnitSphere3 => dot3 (sub3 v vStar) (WithLp.ofLp ω.1)) :=
          continuous_finsetSum _ fun i _ => continuous_const.mul ((continuous_apply i).comp hω)
        have hv' : Continuous (fun ω : UnitSphere3 => postCollisionV v vStar (WithLp.ofLp ω.1)) :=
          continuous_pi fun i => continuous_const.sub (hdot.mul ((continuous_apply i).comp hω))
        exact (continuous_const.max hdot).measurable.ennreal_ofReal.mul
          (hf.ennreal_ofReal.comp hv'.measurable))]
      refine lintegral_congr fun ω => ?_
      rw [ENNReal.ofReal_mul (hBM_nn (vStar, ω)),
        ENNReal.ofReal_mul (collisionKernelB_nonneg _ _ _)]; ring
    have hf2 :
        (∫⁻ ω : UnitSphere3, ENNReal.ofReal (collisionKernelB v vStar (WithLp.ofLp ω.1) *
          unitMaxwellian vStar * f (postCollisionVStar v vStar (WithLp.ofLp ω.1))) ∂sphereMeasure3) =
        ENNReal.ofReal (unitMaxwellian vStar) *
          ∫⁻ ω : UnitSphere3, ENNReal.ofReal (collisionKernelB v vStar (WithLp.ofLp ω.1)) *
            ENNReal.ofReal (f (postCollisionVStar v vStar (WithLp.ofLp ω.1))) ∂sphereMeasure3 := by
      rw [← lintegral_const_mul _ (by
        have hω : Continuous (fun ω : UnitSphere3 => (WithLp.ofLp ω.1 : Vec3)) :=
          (PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).comp continuous_subtype_val
        have hdot : Continuous (fun ω : UnitSphere3 => dot3 (sub3 v vStar) (WithLp.ofLp ω.1)) :=
          continuous_finsetSum _ fun i _ => continuous_const.mul ((continuous_apply i).comp hω)
        have hvS' : Continuous (fun ω : UnitSphere3 => postCollisionVStar v vStar (WithLp.ofLp ω.1)) :=
          continuous_pi fun i => continuous_const.add (hdot.mul ((continuous_apply i).comp hω))
        exact (continuous_const.max hdot).measurable.ennreal_ofReal.mul
          (hf.ennreal_ofReal.comp hvS'.measurable))]
      refine lintegral_congr fun ω => ?_
      rw [ENNReal.ofReal_mul (hBM_nn (vStar, ω)),
        ENNReal.ofReal_mul (collisionKernelB_nonneg _ _ _)]; ring
    rw [hf1, hf2, hsym]
  have hPosExch : ∀ (f : Vec3 → ℝ), Measurable f → (∀ x, 0 ≤ f x) →
      (∫⁻ w : Vec3, ENNReal.ofReal (kE w * f w) ∂volume) =
        ∫⁻ p : Vec3 × UnitSphere3,
          ENNReal.ofReal (collisionKernelB v p.1 (WithLp.ofLp p.2.1) * unitMaxwellian p.1 * f p.1)
          ∂(volume.prod sphereMeasure3) := by
    intro f hf _
    have h1 := carleman_exchange_lintegral v (g := fun x => ENNReal.ofReal (f x)) hf.ennreal_ofReal
    have hm : Measurable (fun p : Vec3 × UnitSphere3 =>
        ENNReal.ofReal (collisionKernelB v p.1 (WithLp.ofLp p.2.1) * unitMaxwellian p.1 * f p.1)) :=
      (hContBM.measurable.mul (hf.comp measurable_fst)).ennreal_ofReal
    rw [lintegral_prod _ hm.aemeasurable]
    have hL : (∫⁻ w : Vec3, ENNReal.ofReal (kE w * f w) ∂volume) =
        ∫⁻ w : Vec3, ENNReal.ofReal (kE w) * ENNReal.ofReal (f w) ∂volume :=
      lintegral_congr fun w => ENNReal.ofReal_mul (hkE_nn w)
    have hR : (∫⁻ vStar : Vec3, ∫⁻ ω : UnitSphere3,
          ENNReal.ofReal (collisionKernelB v vStar (WithLp.ofLp ω.1) * unitMaxwellian vStar * f vStar)
          ∂sphereMeasure3 ∂volume) =
        ∫⁻ vStar : Vec3, ∫⁻ ω : UnitSphere3,
          ENNReal.ofReal (collisionKernelB v vStar (WithLp.ofLp ω.1) * unitMaxwellian vStar) *
            ENNReal.ofReal (f vStar) ∂sphereMeasure3 ∂volume :=
      lintegral_congr fun vStar => lintegral_congr fun ω => ENNReal.ofReal_mul (hBM_nn (vStar, ω))
    rw [hL, hR, ← h1]
  have hAbsMeas : Measurable (fun x => |h x|) := continuous_abs.measurable.comp hMeas
  have hFinG_kG : (∫⁻ w : Vec3, ENNReal.ofReal (kG w * |h w|) ∂volume) < ⊤ := by
    rw [hPos' _ hAbsMeas (fun _ => abs_nonneg _)]
    have hm : Measurable (fun p : Vec3 × UnitSphere3 =>
        ENNReal.ofReal (collisionKernelB v p.1 (WithLp.ofLp p.2.1) * unitMaxwellian p.1 *
          |h (postCollisionV v p.1 (WithLp.ofLp p.2.1))|)) :=
      (hContBM.measurable.mul (hAbsMeas.comp hContV'.measurable)).ennreal_ofReal
    rw [lintegral_prod _ hm.aemeasurable]
    exact hFinGain
  have hFinE_kE : (∫⁻ w : Vec3, ENNReal.ofReal (kE w * |h w|) ∂volume) < ⊤ := by
    rw [hPosExch _ hAbsMeas (fun _ => abs_nonneg _)]
    have hm : Measurable (fun p : Vec3 × UnitSphere3 =>
        ENNReal.ofReal (collisionKernelB v p.1 (WithLp.ofLp p.2.1) * unitMaxwellian p.1 * |h p.1|)) :=
      (hContBM.measurable.mul (hAbsMeas.comp measurable_fst)).ennreal_ofReal
    rw [lintegral_prod _ hm.aemeasurable]
    exact hFinExch
  have hInt_kG : Integrable (fun w : Vec3 => kG w * h w) volume := by
    refine ⟨(hMeasG.mul hMeas).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have heq : (∫⁻ w : Vec3, ‖kG w * h w‖ₑ ∂volume) =
        ∫⁻ w : Vec3, ENNReal.ofReal (kG w * |h w|) ∂volume :=
      lintegral_congr fun w => by rw [Real.enorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (hkG_nn w)]
    rw [heq]; exact hFinG_kG
  have hInt_kE : Integrable (fun w : Vec3 => kE w * h w) volume := by
    refine ⟨(hMeasE.mul hMeas).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have heq : (∫⁻ w : Vec3, ‖kE w * h w‖ₑ ∂volume) =
        ∫⁻ w : Vec3, ENNReal.ofReal (kE w * |h w|) ∂volume :=
      lintegral_congr fun w => by rw [Real.enorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (hkE_nn w)]
    rw [heq]; exact hFinE_kE
  have hInt_p1 : Integrable (fun p : Vec3 × UnitSphere3 =>
      collisionKernelB v p.1 (WithLp.ofLp p.2.1) * unitMaxwellian p.1 *
        h (postCollisionV v p.1 (WithLp.ofLp p.2.1))) (volume.prod sphereMeasure3) := by
    refine ⟨(hContBM.measurable.mul (hMeas.comp hContV'.measurable)).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have heq : (∫⁻ p : Vec3 × UnitSphere3,
        ‖collisionKernelB v p.1 (WithLp.ofLp p.2.1) * unitMaxwellian p.1 *
          h (postCollisionV v p.1 (WithLp.ofLp p.2.1))‖ₑ ∂(volume.prod sphereMeasure3)) =
        ∫⁻ w : Vec3, ENNReal.ofReal (kG w * |h w|) ∂volume := by
      rw [hPos' _ hAbsMeas (fun _ => abs_nonneg _)]
      refine lintegral_congr fun p => by rw [Real.enorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (hBM_nn p)]
    rw [heq]; exact hFinG_kG
  have hInt_p2 : Integrable (fun p : Vec3 × UnitSphere3 =>
      collisionKernelB v p.1 (WithLp.ofLp p.2.1) * unitMaxwellian p.1 *
        h (postCollisionVStar v p.1 (WithLp.ofLp p.2.1))) (volume.prod sphereMeasure3) := by
    refine ⟨(hContBM.measurable.mul (hMeas.comp hContVS'.measurable)).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have heq : (∫⁻ p : Vec3 × UnitSphere3,
        ‖collisionKernelB v p.1 (WithLp.ofLp p.2.1) * unitMaxwellian p.1 *
          h (postCollisionVStar v p.1 (WithLp.ofLp p.2.1))‖ₑ ∂(volume.prod sphereMeasure3)) =
        ∫⁻ w : Vec3, ENNReal.ofReal (kG w * |h w|) ∂volume := by
      rw [hPosStar _ hAbsMeas (fun _ => abs_nonneg _)]
      refine lintegral_congr fun p => by rw [Real.enorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (hBM_nn p)]
    rw [heq]; exact hFinG_kG
  have hInt_p3 : Integrable (fun p : Vec3 × UnitSphere3 =>
      collisionKernelB v p.1 (WithLp.ofLp p.2.1) * unitMaxwellian p.1 * h p.1)
      (volume.prod sphereMeasure3) := by
    refine ⟨(hContBM.measurable.mul (hMeas.comp measurable_fst)).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have heq : (∫⁻ p : Vec3 × UnitSphere3,
        ‖collisionKernelB v p.1 (WithLp.ofLp p.2.1) * unitMaxwellian p.1 * h p.1‖ₑ
        ∂(volume.prod sphereMeasure3)) =
        ∫⁻ w : Vec3, ENNReal.ofReal (kE w * |h w|) ∂volume := by
      rw [hPosExch _ hAbsMeas (fun _ => abs_nonneg _)]
      refine lintegral_congr fun p => by rw [Real.enorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (hBM_nn p)]
    rw [heq]; exact hFinE_kE
  have hmax_mul : ∀ c x : ℝ, 0 ≤ c → max 0 (c * x) = c * max 0 x := fun c x hc => by
    rw [mul_max_of_nonneg _ _ hc, mul_zero]
  have hmax_neg_mul : ∀ c x : ℝ, 0 ≤ c → max 0 (-(c * x)) = c * max 0 (-x) := fun c x hc => by
    rw [← mul_neg, hmax_mul _ _ hc]
  have hEq1 : (∫ w : Vec3, kG w * h w) =
      ∫ p : Vec3 × UnitSphere3,
        collisionKernelB v p.1 (WithLp.ofLp p.2.1) * unitMaxwellian p.1 *
          h (postCollisionV v p.1 (WithLp.ofLp p.2.1)) ∂(volume.prod sphereMeasure3) := by
    refine integral_eq_of_lintegral_pos_neg_eq hInt_kG hInt_p1 ?_ ?_
    · simpa only [hmax_mul _ _ (hkG_nn _), hmax_mul _ _ (hBM_nn _)] using
        hPos' (fun x => max 0 (h x)) (measurable_const.max hMeas) (fun _ => le_max_left 0 _)
    · simpa only [hmax_neg_mul _ _ (hkG_nn _), hmax_neg_mul _ _ (hBM_nn _)] using
        hPos' (fun x => max 0 (-h x)) (measurable_const.max hMeas.neg) (fun _ => le_max_left 0 _)
  have hEq2 : (∫ w : Vec3, kG w * h w) =
      ∫ p : Vec3 × UnitSphere3,
        collisionKernelB v p.1 (WithLp.ofLp p.2.1) * unitMaxwellian p.1 *
          h (postCollisionVStar v p.1 (WithLp.ofLp p.2.1)) ∂(volume.prod sphereMeasure3) := by
    refine integral_eq_of_lintegral_pos_neg_eq hInt_kG hInt_p2 ?_ ?_
    · simpa only [hmax_mul _ _ (hkG_nn _), hmax_mul _ _ (hBM_nn _)] using
        hPosStar (fun x => max 0 (h x)) (measurable_const.max hMeas) (fun _ => le_max_left 0 _)
    · simpa only [hmax_neg_mul _ _ (hkG_nn _), hmax_neg_mul _ _ (hBM_nn _)] using
        hPosStar (fun x => max 0 (-h x)) (measurable_const.max hMeas.neg) (fun _ => le_max_left 0 _)
  have hEq3 : (∫ w : Vec3, kE w * h w) =
      ∫ p : Vec3 × UnitSphere3,
        collisionKernelB v p.1 (WithLp.ofLp p.2.1) * unitMaxwellian p.1 * h p.1
        ∂(volume.prod sphereMeasure3) := by
    refine integral_eq_of_lintegral_pos_neg_eq hInt_kE hInt_p3 ?_ ?_
    · simpa only [hmax_mul _ _ (hkE_nn _), hmax_mul _ _ (hBM_nn _)] using
        hPosExch (fun x => max 0 (h x)) (measurable_const.max hMeas) (fun _ => le_max_left 0 _)
    · simpa only [hmax_neg_mul _ _ (hkE_nn _), hmax_neg_mul _ _ (hBM_nn _)] using
        hPosExch (fun x => max 0 (-h x)) (measurable_const.max hMeas.neg) (fun _ => le_max_left 0 _)
  have hLHS : (∫ w : Vec3, carlemanKernel b v w * ((unitMaxwellian w) ^ (b / 2) * h w)) =
      (unitMaxwellian v) ^ (b / 2) * (2 * (∫ w : Vec3, kG w * h w) - ∫ w : Vec3, kE w * h w) := by
    calc (∫ w : Vec3, carlemanKernel b v w * ((unitMaxwellian w) ^ (b / 2) * h w))
        = ∫ w : Vec3, (unitMaxwellian v) ^ (b / 2) * ((2 * kG w - kE w) * h w) :=
            integral_congr_ae (ae_of_all _ hKerEq)
      _ = (unitMaxwellian v) ^ (b / 2) * ∫ w : Vec3, (2 * (kG w * h w) - kE w * h w) := by
            rw [integral_const_mul]; congr 1; exact integral_congr_ae (ae_of_all _ fun w => by ring)
      _ = (unitMaxwellian v) ^ (b / 2) * (2 * (∫ w : Vec3, kG w * h w) - ∫ w : Vec3, kE w * h w) := by
            rw [integral_sub (hInt_kG.const_mul 2) hInt_kE, integral_const_mul]
  have hRHS :
      (∫ p : Vec3 × UnitSphere3,
        collisionKernelB v p.1 (WithLp.ofLp p.2.1) * unitMaxwellian p.1 *
          (h (postCollisionV v p.1 (WithLp.ofLp p.2.1)) +
           h (postCollisionVStar v p.1 (WithLp.ofLp p.2.1)) - h p.1)
        ∂(volume.prod sphereMeasure3)) =
      2 * (∫ w : Vec3, kG w * h w) - ∫ w : Vec3, kE w * h w := by
    have hsplit : (fun p : Vec3 × UnitSphere3 =>
        collisionKernelB v p.1 (WithLp.ofLp p.2.1) * unitMaxwellian p.1 *
          (h (postCollisionV v p.1 (WithLp.ofLp p.2.1)) +
           h (postCollisionVStar v p.1 (WithLp.ofLp p.2.1)) - h p.1)) =
        fun p =>
          (collisionKernelB v p.1 (WithLp.ofLp p.2.1) * unitMaxwellian p.1 *
              h (postCollisionV v p.1 (WithLp.ofLp p.2.1)) +
           collisionKernelB v p.1 (WithLp.ofLp p.2.1) * unitMaxwellian p.1 *
              h (postCollisionVStar v p.1 (WithLp.ofLp p.2.1))) -
          collisionKernelB v p.1 (WithLp.ofLp p.2.1) * unitMaxwellian p.1 * h p.1 := by
      ext p; ring
    have h12 : Integrable (fun p : Vec3 × UnitSphere3 =>
        collisionKernelB v p.1 (WithLp.ofLp p.2.1) * unitMaxwellian p.1 *
          h (postCollisionV v p.1 (WithLp.ofLp p.2.1)) +
        collisionKernelB v p.1 (WithLp.ofLp p.2.1) * unitMaxwellian p.1 *
          h (postCollisionVStar v p.1 (WithLp.ofLp p.2.1))) (volume.prod sphereMeasure3) :=
      hInt_p1.add hInt_p2
    have hEqSplit :
        (∫ p : Vec3 × UnitSphere3,
          collisionKernelB v p.1 (WithLp.ofLp p.2.1) * unitMaxwellian p.1 *
            (h (postCollisionV v p.1 (WithLp.ofLp p.2.1)) +
             h (postCollisionVStar v p.1 (WithLp.ofLp p.2.1)) - h p.1)
          ∂(volume.prod sphereMeasure3)) =
        ∫ p : Vec3 × UnitSphere3,
          ((collisionKernelB v p.1 (WithLp.ofLp p.2.1) * unitMaxwellian p.1 *
              h (postCollisionV v p.1 (WithLp.ofLp p.2.1)) +
            collisionKernelB v p.1 (WithLp.ofLp p.2.1) * unitMaxwellian p.1 *
              h (postCollisionVStar v p.1 (WithLp.ofLp p.2.1))) -
            collisionKernelB v p.1 (WithLp.ofLp p.2.1) * unitMaxwellian p.1 * h p.1)
          ∂(volume.prod sphereMeasure3) :=
      integral_congr_ae (ae_of_all _ fun p => congrFun hsplit p)
    rw [hEqSplit, integral_sub h12 hInt_p3, integral_add hInt_p1 hInt_p2, ← hEq1, ← hEq2, ← hEq3]; ring
  rw [hLHS, hRHS]

/-! ### The quadratic form for `b = 1` -/

private lemma collisionSwap_invol (ωv : Vec3) (hωsq : normSq3 ωv = 1) (p : Vec3 × Vec3) :
    collisionSwap ωv (collisionSwap ωv p) = p := by
  have hω' : ωv 0 * ωv 0 + ωv 1 * ωv 1 + ωv 2 * ωv 2 = 1 := by
    simpa [normSq3, dot3, Fin.sum_univ_three] using hωsq
  ext i
  · match i with
    | 0 =>
      simp only [collisionSwap, postCollisionV, postCollisionVStar, dot3, sub3, Fin.sum_univ_three]
      linear_combination 2 * ωv 0 * ((p.1 0 - p.2 0) * ωv 0 + (p.1 1 - p.2 1) * ωv 1 + (p.1 2 - p.2 2) * ωv 2) * hω'
    | 1 =>
      simp only [collisionSwap, postCollisionV, postCollisionVStar, dot3, sub3, Fin.sum_univ_three]
      linear_combination 2 * ωv 1 * ((p.1 0 - p.2 0) * ωv 0 + (p.1 1 - p.2 1) * ωv 1 + (p.1 2 - p.2 2) * ωv 2) * hω'
    | 2 =>
      simp only [collisionSwap, postCollisionV, postCollisionVStar, dot3, sub3, Fin.sum_univ_three]
      linear_combination 2 * ωv 2 * ((p.1 0 - p.2 0) * ωv 0 + (p.1 1 - p.2 1) * ωv 1 + (p.1 2 - p.2 2) * ωv 2) * hω'
  · match i with
    | 0 =>
      simp only [collisionSwap, postCollisionV, postCollisionVStar, dot3, sub3, Fin.sum_univ_three]
      linear_combination -2 * ωv 0 * ((p.1 0 - p.2 0) * ωv 0 + (p.1 1 - p.2 1) * ωv 1 + (p.1 2 - p.2 2) * ωv 2) * hω'
    | 1 =>
      simp only [collisionSwap, postCollisionV, postCollisionVStar, dot3, sub3, Fin.sum_univ_three]
      linear_combination -2 * ωv 1 * ((p.1 0 - p.2 0) * ωv 0 + (p.1 1 - p.2 1) * ωv 1 + (p.1 2 - p.2 2) * ωv 2) * hω'
    | 2 =>
      simp only [collisionSwap, postCollisionV, postCollisionVStar, dot3, sub3, Fin.sum_univ_three]
      linear_combination -2 * ωv 2 * ((p.1 0 - p.2 0) * ωv 0 + (p.1 1 - p.2 1) * ωv 1 + (p.1 2 - p.2 2) * ωv 2) * hω'

/-- The four integrals of `B M M_* h²` over `collisionMeasure3`, with `h` taken at `v`, `v_*`, `v'` and `v_*'`, are all equal to
`∫ λ M h²`. -/
private lemma collision_involution_lintegral_sq
    {h : Vec3 → ℝ} (hMeas : Measurable h) :
    (∫⁻ p : Vec3 × Vec3 × UnitSphere3,
      ENNReal.ofReal (collisionKernelB p.1 p.2.1 (WithLp.ofLp p.2.2.1) *
        unitMaxwellian p.1 * unitMaxwellian p.2.1 * (h p.1) ^ 2) ∂collisionMeasure3) =
    ∫⁻ v : Vec3, ENNReal.ofReal (collisionFreq v * unitMaxwellian v * (h v) ^ 2) ∂volume ∧
    (∫⁻ p : Vec3 × Vec3 × UnitSphere3,
      ENNReal.ofReal (collisionKernelB p.1 p.2.1 (WithLp.ofLp p.2.2.1) *
        unitMaxwellian p.1 * unitMaxwellian p.2.1 * (h p.2.1) ^ 2) ∂collisionMeasure3) =
    ∫⁻ v : Vec3, ENNReal.ofReal (collisionFreq v * unitMaxwellian v * (h v) ^ 2) ∂volume ∧
    (∫⁻ p : Vec3 × Vec3 × UnitSphere3,
      ENNReal.ofReal (collisionKernelB p.1 p.2.1 (WithLp.ofLp p.2.2.1) *
        unitMaxwellian p.1 * unitMaxwellian p.2.1 *
        (h (postCollisionV p.1 p.2.1 (WithLp.ofLp p.2.2.1))) ^ 2) ∂collisionMeasure3) =
    ∫⁻ v : Vec3, ENNReal.ofReal (collisionFreq v * unitMaxwellian v * (h v) ^ 2) ∂volume ∧
    (∫⁻ p : Vec3 × Vec3 × UnitSphere3,
      ENNReal.ofReal (collisionKernelB p.1 p.2.1 (WithLp.ofLp p.2.2.1) *
        unitMaxwellian p.1 * unitMaxwellian p.2.1 *
        (h (postCollisionVStar p.1 p.2.1 (WithLp.ofLp p.2.2.1))) ^ 2) ∂collisionMeasure3) =
    ∫⁻ v : Vec3, ENNReal.ofReal (collisionFreq v * unitMaxwellian v * (h v) ^ 2) ∂volume := by
  have hBase :
      (∫⁻ p : Vec3 × Vec3 × UnitSphere3,
        ENNReal.ofReal (collisionKernelB p.1 p.2.1 (WithLp.ofLp p.2.2.1) *
          unitMaxwellian p.1 * unitMaxwellian p.2.1 * (h p.1) ^ 2) ∂collisionMeasure3) =
      ∫⁻ v : Vec3, ENNReal.ofReal (collisionFreq v * unitMaxwellian v * (h v) ^ 2) ∂volume := by
    have hmeas0 : Measurable (fun p : Vec3 × Vec3 × UnitSphere3 =>
        ENNReal.ofReal (collisionKernelB p.1 p.2.1 (WithLp.ofLp p.2.2.1) *
          unitMaxwellian p.1 * unitMaxwellian p.2.1 * (h p.1) ^ 2)) := by
      have hω : Continuous (fun p : Vec3 × Vec3 × UnitSphere3 => (WithLp.ofLp p.2.2.1 : Vec3)) :=
        (PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).comp
          (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
      have hsub : Continuous (fun p : Vec3 × Vec3 × UnitSphere3 => sub3 p.1 p.2.1) :=
        continuous_pi fun i => ((continuous_apply i).comp continuous_fst).sub
          ((continuous_apply i).comp (continuous_fst.comp continuous_snd))
      have hdot : Continuous (fun p : Vec3 × Vec3 × UnitSphere3 =>
          dot3 (sub3 p.1 p.2.1) (WithLp.ofLp p.2.2.1)) :=
        continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hsub).mul ((continuous_apply i).comp hω)
      have hM1 : Continuous (fun p : Vec3 × Vec3 × UnitSphere3 => unitMaxwellian p.1) := by
        have hns : Continuous (fun x : Vec3 => normSq3 x) := by unfold normSq3 dot3; fun_prop
        exact (continuous_const.mul (Real.continuous_exp.comp ((hns.neg).div_const 2))).comp continuous_fst
      have hM2 : Continuous (fun p : Vec3 × Vec3 × UnitSphere3 => unitMaxwellian p.2.1) := by
        have hns : Continuous (fun x : Vec3 => normSq3 x) := by unfold normSq3 dot3; fun_prop
        exact (continuous_const.mul (Real.continuous_exp.comp ((hns.neg).div_const 2))).comp
          (continuous_fst.comp continuous_snd)
      exact (((((continuous_const.max hdot).mul hM1).mul hM2).measurable).mul
        ((hMeas.comp measurable_fst).pow_const 2)).ennreal_ofReal
    unfold collisionMeasure3
    rw [lintegral_prod _ hmeas0.aemeasurable]
    refine lintegral_congr fun v => ?_
    have hmeas1 : Measurable (fun q : Vec3 × UnitSphere3 =>
        ENNReal.ofReal (collisionKernelB v q.1 (WithLp.ofLp q.2.1) *
          unitMaxwellian v * unitMaxwellian q.1 * (h v) ^ 2)) :=
      measurable_slice hmeas0 v
    change (∫⁻ q : Vec3 × UnitSphere3,
      ENNReal.ofReal (collisionKernelB v q.1 (WithLp.ofLp q.2.1) *
        unitMaxwellian v * unitMaxwellian q.1 * (h v) ^ 2) ∂(volume.prod sphereMeasure3)) = _
    rw [lintegral_prod _ hmeas1.aemeasurable]
    have hpull :
        (∫⁻ vStar : Vec3, ∫⁻ ω : UnitSphere3,
          ENNReal.ofReal (collisionKernelB v vStar (WithLp.ofLp ω.1) *
            unitMaxwellian v * unitMaxwellian vStar * (h v) ^ 2) ∂sphereMeasure3 ∂volume) =
        (∫⁻ vStar : Vec3, ∫⁻ ω : UnitSphere3,
          ENNReal.ofReal (collisionKernelB v vStar (WithLp.ofLp ω.1) * unitMaxwellian vStar) * 1
          ∂sphereMeasure3 ∂volume) * ENNReal.ofReal (unitMaxwellian v * (h v) ^ 2) := by
      have hrew : ∀ (vStar : Vec3) (ω : UnitSphere3),
          ENNReal.ofReal (collisionKernelB v vStar (WithLp.ofLp ω.1) *
            unitMaxwellian v * unitMaxwellian vStar * (h v) ^ 2) =
          (ENNReal.ofReal (collisionKernelB v vStar (WithLp.ofLp ω.1) * unitMaxwellian vStar) * 1) *
            ENNReal.ofReal (unitMaxwellian v * (h v) ^ 2) := fun vStar ω => by
        rw [mul_one, ← ENNReal.ofReal_mul (mul_nonneg (collisionKernelB_nonneg _ _ _) (unitMaxwellian_nonneg_cci vStar))]
        congr 1; ring
      simp_rw [hrew]
      have hmeasBM : Measurable (fun p : Vec3 × UnitSphere3 =>
          ENNReal.ofReal (collisionKernelB v p.1 (WithLp.ofLp p.2.1) * unitMaxwellian p.1) * 1) := by
        have hω : Continuous (fun p : Vec3 × UnitSphere3 => (WithLp.ofLp p.2.1 : Vec3)) :=
          (PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_subtype_val.comp continuous_snd)
        have hsub : Continuous (fun p : Vec3 × UnitSphere3 => sub3 v p.1) :=
          continuous_pi fun i => continuous_const.sub ((continuous_apply i).comp continuous_fst)
        have hdot : Continuous (fun p : Vec3 × UnitSphere3 => dot3 (sub3 v p.1) (WithLp.ofLp p.2.1)) :=
          continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hsub).mul ((continuous_apply i).comp hω)
        have hM : Continuous (fun p : Vec3 × UnitSphere3 => unitMaxwellian p.1) := by
          have hns : Continuous (fun x : Vec3 => normSq3 x) := by unfold normSq3 dot3; fun_prop
          exact (continuous_const.mul (Real.continuous_exp.comp ((hns.neg).div_const 2))).comp continuous_fst
        exact (((continuous_const.max hdot).mul hM).measurable.ennreal_ofReal).mul measurable_const
      have hpull_inner : ∀ vStar : Vec3,
          (∫⁻ ω : UnitSphere3,
            (ENNReal.ofReal (collisionKernelB v vStar (WithLp.ofLp ω.1) * unitMaxwellian vStar) * 1) *
              ENNReal.ofReal (unitMaxwellian v * (h v) ^ 2) ∂sphereMeasure3) =
          (∫⁻ ω : UnitSphere3,
            ENNReal.ofReal (collisionKernelB v vStar (WithLp.ofLp ω.1) * unitMaxwellian vStar) * 1
            ∂sphereMeasure3) * ENNReal.ofReal (unitMaxwellian v * (h v) ^ 2) := fun vStar =>
        lintegral_mul_const _ (measurable_slice hmeasBM vStar)
      simp_rw [hpull_inner]
      exact lintegral_mul_const _ (Measurable.lintegral_prod_right hmeasBM)
    rw [hpull, carleman_exchange_lintegral v measurable_const]
    have hfreq_lin : (∫⁻ w : Vec3, ENNReal.ofReal (Real.pi * norm3 (sub3 v w) * unitMaxwellian w) * 1 ∂volume) =
        ENNReal.ofReal (collisionFreq v) := by
      simp_rw [mul_one]
      have hInt : Integrable (fun w : Vec3 => Real.pi * norm3 (sub3 v w) * unitMaxwellian w) volume :=
        ((integrable_norm3_sub_mul_unitMaxwellian v).const_mul Real.pi).congr (ae_of_all _ fun w => by ring)
      rw [collisionFreq_eq_integral v, ofReal_integral_eq_lintegral_ofReal hInt
        (ae_of_all _ fun w => mul_nonneg (mul_nonneg Real.pi_pos.le (norm3_nonneg_cci _))
          (unitMaxwellian_nonneg_cci w))]
    rw [hfreq_lin, ← ENNReal.ofReal_mul (collisionFreq_pos_cci v).le]
    congr 1; ring
  have hAssocMP : MeasurePreserving (MeasurableEquiv.prodAssoc : (Vec3 × Vec3) × UnitSphere3 ≃ᵐ _).symm
      collisionMeasure3 ((volume.prod volume).prod sphereMeasure3) := by
    unfold collisionMeasure3
    exact (measurePreserving_prodAssoc volume volume sphereMeasure3).symm
  set negS : UnitSphere3 → UnitSphere3 := fun ω =>
    ⟨-ω.1, by simp [mem_sphere_zero_iff_norm.mp ω.2]⟩
  have hNegS : MeasurePreserving negS sphereMeasure3 sphereMeasure3 :=
    measurePreserving_neg_toSphere' 3
  have hmeasQ : ∀ (F : (Vec3 × Vec3) × UnitSphere3 → ℝ), Measurable F →
      Measurable (fun q : (Vec3 × Vec3) × UnitSphere3 =>
        ENNReal.ofReal (collisionKernelB q.1.1 q.1.2 (WithLp.ofLp q.2.1) *
          unitMaxwellian q.1.1 * unitMaxwellian q.1.2 * (F q) ^ 2)) := by
    intro F hF
    have hω : Continuous (fun q : (Vec3 × Vec3) × UnitSphere3 => (WithLp.ofLp q.2.1 : Vec3)) :=
      (PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_subtype_val.comp continuous_snd)
    have hsub : Continuous (fun q : (Vec3 × Vec3) × UnitSphere3 => sub3 q.1.1 q.1.2) :=
      continuous_pi fun i => ((continuous_apply i).comp (continuous_fst.comp continuous_fst)).sub
        ((continuous_apply i).comp (continuous_snd.comp continuous_fst))
    have hdot : Continuous (fun q : (Vec3 × Vec3) × UnitSphere3 =>
        dot3 (sub3 q.1.1 q.1.2) (WithLp.ofLp q.2.1)) :=
      continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hsub).mul ((continuous_apply i).comp hω)
    have hM1 : Continuous (fun q : (Vec3 × Vec3) × UnitSphere3 => unitMaxwellian q.1.1) := by
      have hns : Continuous (fun x : Vec3 => normSq3 x) := by unfold normSq3 dot3; fun_prop
      exact (continuous_const.mul (Real.continuous_exp.comp ((hns.neg).div_const 2))).comp
        (continuous_fst.comp continuous_fst)
    have hM2 : Continuous (fun q : (Vec3 × Vec3) × UnitSphere3 => unitMaxwellian q.1.2) := by
      have hns : Continuous (fun x : Vec3 => normSq3 x) := by unfold normSq3 dot3; fun_prop
      exact (continuous_const.mul (Real.continuous_exp.comp ((hns.neg).div_const 2))).comp
        (continuous_snd.comp continuous_fst)
    exact (((((continuous_const.max hdot).mul hM1).mul hM2).measurable).mul
      (hF.pow_const 2)).ennreal_ofReal
  have hExch :
      (∫⁻ p : Vec3 × Vec3 × UnitSphere3,
        ENNReal.ofReal (collisionKernelB p.1 p.2.1 (WithLp.ofLp p.2.2.1) *
          unitMaxwellian p.1 * unitMaxwellian p.2.1 * (h p.2.1) ^ 2) ∂collisionMeasure3) =
      ∫⁻ p : Vec3 × Vec3 × UnitSphere3,
        ENNReal.ofReal (collisionKernelB p.1 p.2.1 (WithLp.ofLp p.2.2.1) *
          unitMaxwellian p.1 * unitMaxwellian p.2.1 * (h p.1) ^ 2) ∂collisionMeasure3 := by
    have hmpSwap : MeasurePreserving
        (fun p : (Vec3 × Vec3) × UnitSphere3 => ((p.1.2, p.1.1), negS p.2))
        ((volume.prod volume).prod sphereMeasure3)
        ((volume.prod volume).prod sphereMeasure3) :=
      (Measure.measurePreserving_swap).prod hNegS
    have hmeasA := hmeasQ (fun q => h q.1.1) (hMeas.comp (measurable_fst.comp measurable_fst))
    have hmeasB := hmeasQ (fun q => h q.1.2) (hMeas.comp (measurable_snd.comp measurable_fst))
    calc (∫⁻ p : Vec3 × Vec3 × UnitSphere3,
          ENNReal.ofReal (collisionKernelB p.1 p.2.1 (WithLp.ofLp p.2.2.1) *
            unitMaxwellian p.1 * unitMaxwellian p.2.1 * (h p.2.1) ^ 2) ∂collisionMeasure3)
        = ∫⁻ q : (Vec3 × Vec3) × UnitSphere3,
            ENNReal.ofReal (collisionKernelB q.1.1 q.1.2 (WithLp.ofLp q.2.1) *
              unitMaxwellian q.1.1 * unitMaxwellian q.1.2 * (h q.1.2) ^ 2)
            ∂((volume.prod volume).prod sphereMeasure3) := hAssocMP.lintegral_comp hmeasB
      _ = ∫⁻ q : (Vec3 × Vec3) × UnitSphere3,
            ENNReal.ofReal (collisionKernelB q.1.2 q.1.1 (WithLp.ofLp (negS q.2).1) *
              unitMaxwellian q.1.2 * unitMaxwellian q.1.1 * (h q.1.2) ^ 2)
            ∂((volume.prod volume).prod sphereMeasure3) := by
          refine lintegral_congr fun ⟨⟨v, vStar⟩, ω⟩ => ?_
          have hB : collisionKernelB vStar v (WithLp.ofLp (negS ω).1) =
              collisionKernelB v vStar (WithLp.ofLp ω.1) := by
            unfold collisionKernelB dot3 sub3 negS
            congr 1; simp only [Fin.sum_univ_three, PiLp.neg_apply]; ring
          rw [hB]; congr 1; ring
      _ = ∫⁻ q : (Vec3 × Vec3) × UnitSphere3,
            ENNReal.ofReal (collisionKernelB q.1.1 q.1.2 (WithLp.ofLp q.2.1) *
              unitMaxwellian q.1.1 * unitMaxwellian q.1.2 * (h q.1.1) ^ 2)
            ∂((volume.prod volume).prod sphereMeasure3) := hmpSwap.lintegral_comp hmeasA
      _ = ∫⁻ p : Vec3 × Vec3 × UnitSphere3,
            ENNReal.ofReal (collisionKernelB p.1 p.2.1 (WithLp.ofLp p.2.2.1) *
              unitMaxwellian p.1 * unitMaxwellian p.2.1 * (h p.1) ^ 2) ∂collisionMeasure3 :=
          (hAssocMP.lintegral_comp hmeasA).symm
  have hColl :
      (∫⁻ p : Vec3 × Vec3 × UnitSphere3,
        ENNReal.ofReal (collisionKernelB p.1 p.2.1 (WithLp.ofLp p.2.2.1) *
          unitMaxwellian p.1 * unitMaxwellian p.2.1 *
          (h (postCollisionV p.1 p.2.1 (WithLp.ofLp p.2.2.1))) ^ 2) ∂collisionMeasure3) =
      ∫⁻ p : Vec3 × Vec3 × UnitSphere3,
        ENNReal.ofReal (collisionKernelB p.1 p.2.1 (WithLp.ofLp p.2.2.1) *
          unitMaxwellian p.1 * unitMaxwellian p.2.1 * (h p.1) ^ 2) ∂collisionMeasure3 := by
    have hmeasA := hmeasQ (fun q => h q.1.1) (hMeas.comp (measurable_fst.comp measurable_fst))
    have hv'q : Continuous (fun q : (Vec3 × Vec3) × UnitSphere3 =>
        postCollisionV q.1.1 q.1.2 (WithLp.ofLp q.2.1)) := by
      have hω : Continuous (fun q : (Vec3 × Vec3) × UnitSphere3 => (WithLp.ofLp q.2.1 : Vec3)) :=
        (PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_subtype_val.comp continuous_snd)
      have hsub : Continuous (fun q : (Vec3 × Vec3) × UnitSphere3 => sub3 q.1.1 q.1.2) :=
        continuous_pi fun i => ((continuous_apply i).comp (continuous_fst.comp continuous_fst)).sub
          ((continuous_apply i).comp (continuous_snd.comp continuous_fst))
      have hdot : Continuous (fun q : (Vec3 × Vec3) × UnitSphere3 =>
          dot3 (sub3 q.1.1 q.1.2) (WithLp.ofLp q.2.1)) :=
        continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hsub).mul ((continuous_apply i).comp hω)
      exact continuous_pi fun i => ((continuous_apply i).comp (continuous_fst.comp continuous_fst)).sub
        (hdot.mul ((continuous_apply i).comp hω))
    have hmeasC := hmeasQ (fun q => h (postCollisionV q.1.1 q.1.2 (WithLp.ofLp q.2.1)))
      (hMeas.comp hv'q.measurable)
    have hL_assoc :
        (∫⁻ p : Vec3 × Vec3 × UnitSphere3,
          ENNReal.ofReal (collisionKernelB p.1 p.2.1 (WithLp.ofLp p.2.2.1) *
            unitMaxwellian p.1 * unitMaxwellian p.2.1 *
            (h (postCollisionV p.1 p.2.1 (WithLp.ofLp p.2.2.1))) ^ 2) ∂collisionMeasure3) =
        ∫⁻ q : (Vec3 × Vec3) × UnitSphere3,
          ENNReal.ofReal (collisionKernelB q.1.1 q.1.2 (WithLp.ofLp q.2.1) *
            unitMaxwellian q.1.1 * unitMaxwellian q.1.2 *
            (h (postCollisionV q.1.1 q.1.2 (WithLp.ofLp q.2.1))) ^ 2)
          ∂((volume.prod volume).prod sphereMeasure3) := hAssocMP.lintegral_comp hmeasC
    have hR_assoc :
        (∫⁻ p : Vec3 × Vec3 × UnitSphere3,
          ENNReal.ofReal (collisionKernelB p.1 p.2.1 (WithLp.ofLp p.2.2.1) *
            unitMaxwellian p.1 * unitMaxwellian p.2.1 * (h p.1) ^ 2) ∂collisionMeasure3) =
        ∫⁻ q : (Vec3 × Vec3) × UnitSphere3,
          ENNReal.ofReal (collisionKernelB q.1.1 q.1.2 (WithLp.ofLp q.2.1) *
            unitMaxwellian q.1.1 * unitMaxwellian q.1.2 * (h q.1.1) ^ 2)
          ∂((volume.prod volume).prod sphereMeasure3) := hAssocMP.lintegral_comp hmeasA
    rw [hL_assoc, hR_assoc, lintegral_prod_symm _ hmeasC.aemeasurable,
      lintegral_prod_symm _ hmeasA.aemeasurable]
    have hmeasA_u : Measurable (Function.uncurry fun (p : Vec3 × Vec3) (ω : UnitSphere3) =>
        ENNReal.ofReal (collisionKernelB p.1 p.2 (WithLp.ofLp ω.1) *
          unitMaxwellian p.1 * unitMaxwellian p.2 * (h p.1) ^ 2)) := hmeasA
    have hNegStep := hNegS.lintegral_comp
      (hmeasA_u.lintegral_prod_left (μ := (volume : Measure Vec3).prod (volume : Measure Vec3)))
    conv_rhs => rw [← hNegStep]
    refine lintegral_congr fun ω => ?_
    set ωv : Vec3 := WithLp.ofLp ω.1
    have hωsq : normSq3 ωv = 1 := normSq3_unitSphere ω
    let e : (Vec3 × Vec3) ≃ₗ[ℝ] (Vec3 × Vec3) :=
      { toFun := collisionSwap ωv
        invFun := collisionSwap ωv
        map_add' := fun p q => by
          ext i <;> simp [collisionSwap, postCollisionV, postCollisionVStar, dot3, sub3,
            Fin.sum_univ_three] <;> ring
        map_smul' := fun c p => by
          ext i <;> simp [collisionSwap, postCollisionV, postCollisionVStar, dot3, sub3,
            Fin.sum_univ_three] <;> ring
        left_inv := collisionSwap_invol ωv hωsq
        right_inv := collisionSwap_invol ωv hωsq }
    have hdet_sq : (LinearMap.det e.toLinearMap) ^ 2 = 1 := by
      have hcomp : e.toLinearMap.comp e.toLinearMap = LinearMap.id :=
        LinearMap.ext fun p => e.left_inv p
      have hdet := congrArg LinearMap.det hcomp
      rw [LinearMap.det_comp, LinearMap.det_id] at hdet; nlinarith
    have habs_det : |LinearMap.det e.toLinearMap| = 1 := by
      nlinarith [sq_abs (LinearMap.det e.toLinearMap), abs_nonneg (LinearMap.det e.toLinearMap), hdet_sq]
    have hdet_ne : LinearMap.det e.toLinearMap ≠ 0 := by
      intro h0; rw [h0, abs_zero] at habs_det; norm_num at habs_det
    have hmpE : MeasurePreserving e.toLinearMap ((volume : Measure Vec3).prod (volume : Measure Vec3))
        ((volume : Measure Vec3).prod (volume : Measure Vec3)) := by
      have hinv : Measure.IsAddLeftInvariant (volume : Measure (Vec3 × Vec3)) := by
        change Measure.IsAddLeftInvariant ((volume : Measure Vec3).prod (volume : Measure Vec3))
        infer_instance
      have : Measure.IsAddHaarMeasure (volume : Measure (Vec3 × Vec3)) := ⟨⟩
      have hmp := Measure.addHaar_preimage_linearMap (volume : Measure (Vec3 × Vec3)) hdet_ne
      refine ⟨e.toLinearMap.continuous_of_finiteDimensional.measurable, ?_⟩
      ext s hs
      rw [Measure.map_apply e.toLinearMap.continuous_of_finiteDimensional.measurable hs]
      have hpre := hmp s
      rw [abs_inv, habs_det, inv_one, ENNReal.ofReal_one, one_mul] at hpre
      exact hpre
    have hmeasNegω : Measurable (fun x : Vec3 × Vec3 =>
        ENNReal.ofReal (collisionKernelB x.1 x.2 (WithLp.ofLp (negS ω).1) *
          unitMaxwellian x.1 * unitMaxwellian x.2 * (h x.1) ^ 2)) :=
      measurable_slice_right hmeasA (negS ω)
    have hStepE := hmpE.lintegral_comp hmeasNegω
    rw [← hStepE]
    refine lintegral_congr fun ⟨v, vStar⟩ => ?_
    have hB : collisionKernelB (postCollisionV v vStar ωv) (postCollisionVStar v vStar ωv)
        (WithLp.ofLp (negS ω).1) = collisionKernelB v vStar ωv := by
      have hω' : ωv 0 * ωv 0 + ωv 1 * ωv 1 + ωv 2 * ωv 2 = 1 := by
        simpa [normSq3, dot3, Fin.sum_univ_three] using hωsq
      unfold collisionKernelB postCollisionV postCollisionVStar dot3 sub3 negS
      congr 1; simp only [Fin.sum_univ_three, PiLp.neg_apply]
      linear_combination 2 * ((v 0 - vStar 0) * ωv 0 + (v 1 - vStar 1) * ωv 1 +
        (v 2 - vStar 2) * ωv 2) * hω'
    have hM : unitMaxwellian (postCollisionV v vStar ωv) *
        unitMaxwellian (postCollisionVStar v vStar ωv) =
        unitMaxwellian v * unitMaxwellian vStar := by
      have hen := (elastic_collision_invariants_proof v vStar ωv hωsq).2.1
      unfold unitMaxwellian
      have hexp1 : Real.exp (-(normSq3 (postCollisionV v vStar ωv)) / 2) *
          Real.exp (-(normSq3 (postCollisionVStar v vStar ωv)) / 2) =
          Real.exp (-(normSq3 v) / 2) * Real.exp (-(normSq3 vStar) / 2) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; linarith
      linear_combination ((2 * Real.pi) ^ (-(3 : ℝ) / 2)) ^ 2 * hexp1
    change ENNReal.ofReal (collisionKernelB v vStar ωv * unitMaxwellian v * unitMaxwellian vStar *
        (h (postCollisionV v vStar ωv)) ^ 2) =
      ENNReal.ofReal (collisionKernelB (postCollisionV v vStar ωv) (postCollisionVStar v vStar ωv)
        (WithLp.ofLp (negS ω).1) * unitMaxwellian (postCollisionV v vStar ωv) *
        unitMaxwellian (postCollisionVStar v vStar ωv) * (h (postCollisionV v vStar ωv)) ^ 2)
    rw [hB]; congr 1
    linear_combination -(collisionKernelB v vStar ωv * (h (postCollisionV v vStar ωv)) ^ 2) * hM
  have hCollStar :
      (∫⁻ p : Vec3 × Vec3 × UnitSphere3,
        ENNReal.ofReal (collisionKernelB p.1 p.2.1 (WithLp.ofLp p.2.2.1) *
          unitMaxwellian p.1 * unitMaxwellian p.2.1 *
          (h (postCollisionVStar p.1 p.2.1 (WithLp.ofLp p.2.2.1))) ^ 2) ∂collisionMeasure3) =
      ∫⁻ p : Vec3 × Vec3 × UnitSphere3,
        ENNReal.ofReal (collisionKernelB p.1 p.2.1 (WithLp.ofLp p.2.2.1) *
          unitMaxwellian p.1 * unitMaxwellian p.2.1 *
          (h (postCollisionV p.1 p.2.1 (WithLp.ofLp p.2.2.1))) ^ 2) ∂collisionMeasure3 := by
    have hmeas1 : Measurable (fun p : Vec3 × Vec3 × UnitSphere3 =>
        ENNReal.ofReal (collisionKernelB p.1 p.2.1 (WithLp.ofLp p.2.2.1) *
          unitMaxwellian p.1 * unitMaxwellian p.2.1 *
          (h (postCollisionVStar p.1 p.2.1 (WithLp.ofLp p.2.2.1))) ^ 2)) := by
      have hω : Continuous (fun p : Vec3 × Vec3 × UnitSphere3 => (WithLp.ofLp p.2.2.1 : Vec3)) :=
        (PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).comp
          (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
      have hsub : Continuous (fun p : Vec3 × Vec3 × UnitSphere3 => sub3 p.1 p.2.1) :=
        continuous_pi fun i => ((continuous_apply i).comp continuous_fst).sub
          ((continuous_apply i).comp (continuous_fst.comp continuous_snd))
      have hdot : Continuous (fun p : Vec3 × Vec3 × UnitSphere3 =>
          dot3 (sub3 p.1 p.2.1) (WithLp.ofLp p.2.2.1)) :=
        continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hsub).mul ((continuous_apply i).comp hω)
      have hM1 : Continuous (fun p : Vec3 × Vec3 × UnitSphere3 => unitMaxwellian p.1) := by
        have hns : Continuous (fun x : Vec3 => normSq3 x) := by unfold normSq3 dot3; fun_prop
        exact (continuous_const.mul (Real.continuous_exp.comp ((hns.neg).div_const 2))).comp continuous_fst
      have hM2 : Continuous (fun p : Vec3 × Vec3 × UnitSphere3 => unitMaxwellian p.2.1) := by
        have hns : Continuous (fun x : Vec3 => normSq3 x) := by unfold normSq3 dot3; fun_prop
        exact (continuous_const.mul (Real.continuous_exp.comp ((hns.neg).div_const 2))).comp
          (continuous_fst.comp continuous_snd)
      have hvS' : Continuous (fun p : Vec3 × Vec3 × UnitSphere3 =>
          postCollisionVStar p.1 p.2.1 (WithLp.ofLp p.2.2.1)) :=
        continuous_pi fun i => ((continuous_apply i).comp (continuous_fst.comp continuous_snd)).add
          (hdot.mul ((continuous_apply i).comp hω))
      exact (((((continuous_const.max hdot).mul hM1).mul hM2).measurable).mul
        ((hMeas.comp hvS'.measurable).pow_const 2)).ennreal_ofReal
    have hmeas2 : Measurable (fun p : Vec3 × Vec3 × UnitSphere3 =>
        ENNReal.ofReal (collisionKernelB p.1 p.2.1 (WithLp.ofLp p.2.2.1) *
          unitMaxwellian p.1 * unitMaxwellian p.2.1 *
          (h (postCollisionV p.1 p.2.1 (WithLp.ofLp p.2.2.1))) ^ 2)) := by
      have hω : Continuous (fun p : Vec3 × Vec3 × UnitSphere3 => (WithLp.ofLp p.2.2.1 : Vec3)) :=
        (PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).comp
          (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
      have hsub : Continuous (fun p : Vec3 × Vec3 × UnitSphere3 => sub3 p.1 p.2.1) :=
        continuous_pi fun i => ((continuous_apply i).comp continuous_fst).sub
          ((continuous_apply i).comp (continuous_fst.comp continuous_snd))
      have hdot : Continuous (fun p : Vec3 × Vec3 × UnitSphere3 =>
          dot3 (sub3 p.1 p.2.1) (WithLp.ofLp p.2.2.1)) :=
        continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hsub).mul ((continuous_apply i).comp hω)
      have hM1 : Continuous (fun p : Vec3 × Vec3 × UnitSphere3 => unitMaxwellian p.1) := by
        have hns : Continuous (fun x : Vec3 => normSq3 x) := by unfold normSq3 dot3; fun_prop
        exact (continuous_const.mul (Real.continuous_exp.comp ((hns.neg).div_const 2))).comp continuous_fst
      have hM2 : Continuous (fun p : Vec3 × Vec3 × UnitSphere3 => unitMaxwellian p.2.1) := by
        have hns : Continuous (fun x : Vec3 => normSq3 x) := by unfold normSq3 dot3; fun_prop
        exact (continuous_const.mul (Real.continuous_exp.comp ((hns.neg).div_const 2))).comp
          (continuous_fst.comp continuous_snd)
      have hv' : Continuous (fun p : Vec3 × Vec3 × UnitSphere3 =>
          postCollisionV p.1 p.2.1 (WithLp.ofLp p.2.2.1)) :=
        continuous_pi fun i => ((continuous_apply i).comp continuous_fst).sub
          (hdot.mul ((continuous_apply i).comp hω))
      exact (((((continuous_const.max hdot).mul hM1).mul hM2).measurable).mul
        ((hMeas.comp hv'.measurable).pow_const 2)).ennreal_ofReal
    unfold collisionMeasure3
    rw [lintegral_prod _ hmeas1.aemeasurable, lintegral_prod _ hmeas2.aemeasurable]
    refine lintegral_congr fun v => ?_
    have hmeas1v : Measurable (fun q : Vec3 × UnitSphere3 =>
        ENNReal.ofReal (collisionKernelB v q.1 (WithLp.ofLp q.2.1) *
          unitMaxwellian v * unitMaxwellian q.1 *
          (h (postCollisionVStar v q.1 (WithLp.ofLp q.2.1))) ^ 2)) :=
      measurable_slice hmeas1 v
    have hmeas2v : Measurable (fun q : Vec3 × UnitSphere3 =>
        ENNReal.ofReal (collisionKernelB v q.1 (WithLp.ofLp q.2.1) *
          unitMaxwellian v * unitMaxwellian q.1 *
          (h (postCollisionV v q.1 (WithLp.ofLp q.2.1))) ^ 2)) :=
      measurable_slice hmeas2 v
    change (∫⁻ q : Vec3 × UnitSphere3,
        ENNReal.ofReal (collisionKernelB v q.1 (WithLp.ofLp q.2.1) *
          unitMaxwellian v * unitMaxwellian q.1 *
          (h (postCollisionVStar v q.1 (WithLp.ofLp q.2.1))) ^ 2) ∂(volume.prod sphereMeasure3)) =
      ∫⁻ q : Vec3 × UnitSphere3,
        ENNReal.ofReal (collisionKernelB v q.1 (WithLp.ofLp q.2.1) *
          unitMaxwellian v * unitMaxwellian q.1 *
          (h (postCollisionV v q.1 (WithLp.ofLp q.2.1))) ^ 2) ∂(volume.prod sphereMeasure3)
    rw [lintegral_prod _ hmeas1v.aemeasurable, lintegral_prod _ hmeas2v.aemeasurable]
    refine lintegral_congr fun vStar => ?_
    have hsym := carleman_gain_symm_lintegral v vStar
      (g := fun x => ENNReal.ofReal ((h x) ^ 2)) (hMeas.pow_const 2).ennreal_ofReal
    have hf1 :
        (∫⁻ ω : UnitSphere3, ENNReal.ofReal (collisionKernelB v vStar (WithLp.ofLp ω.1) *
          unitMaxwellian v * unitMaxwellian vStar * (h (postCollisionVStar v vStar (WithLp.ofLp ω.1))) ^ 2)
          ∂sphereMeasure3) =
        ENNReal.ofReal (unitMaxwellian v * unitMaxwellian vStar) *
          ∫⁻ ω : UnitSphere3, ENNReal.ofReal (collisionKernelB v vStar (WithLp.ofLp ω.1)) *
            ENNReal.ofReal ((h (postCollisionVStar v vStar (WithLp.ofLp ω.1))) ^ 2) ∂sphereMeasure3 := by
      rw [← lintegral_const_mul _ (by
        have hω : Continuous (fun ω : UnitSphere3 => (WithLp.ofLp ω.1 : Vec3)) :=
          (PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).comp continuous_subtype_val
        have hdot : Continuous (fun ω : UnitSphere3 => dot3 (sub3 v vStar) (WithLp.ofLp ω.1)) :=
          continuous_finsetSum _ fun i _ => continuous_const.mul ((continuous_apply i).comp hω)
        have hvS' : Continuous (fun ω : UnitSphere3 => postCollisionVStar v vStar (WithLp.ofLp ω.1)) :=
          continuous_pi fun i => continuous_const.add (hdot.mul ((continuous_apply i).comp hω))
        exact (continuous_const.max hdot).measurable.ennreal_ofReal.mul
          (((hMeas.comp hvS'.measurable).pow_const 2).ennreal_ofReal))]
      refine lintegral_congr fun ω => ?_
      rw [← ENNReal.ofReal_mul (collisionKernelB_nonneg _ _ _),
        ← ENNReal.ofReal_mul (mul_nonneg (unitMaxwellian_nonneg_cci v) (unitMaxwellian_nonneg_cci vStar))]
      congr 1; ring
    have hf2 :
        (∫⁻ ω : UnitSphere3, ENNReal.ofReal (collisionKernelB v vStar (WithLp.ofLp ω.1) *
          unitMaxwellian v * unitMaxwellian vStar * (h (postCollisionV v vStar (WithLp.ofLp ω.1))) ^ 2)
          ∂sphereMeasure3) =
        ENNReal.ofReal (unitMaxwellian v * unitMaxwellian vStar) *
          ∫⁻ ω : UnitSphere3, ENNReal.ofReal (collisionKernelB v vStar (WithLp.ofLp ω.1)) *
            ENNReal.ofReal ((h (postCollisionV v vStar (WithLp.ofLp ω.1))) ^ 2) ∂sphereMeasure3 := by
      rw [← lintegral_const_mul _ (by
        have hω : Continuous (fun ω : UnitSphere3 => (WithLp.ofLp ω.1 : Vec3)) :=
          (PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).comp continuous_subtype_val
        have hdot : Continuous (fun ω : UnitSphere3 => dot3 (sub3 v vStar) (WithLp.ofLp ω.1)) :=
          continuous_finsetSum _ fun i _ => continuous_const.mul ((continuous_apply i).comp hω)
        have hv' : Continuous (fun ω : UnitSphere3 => postCollisionV v vStar (WithLp.ofLp ω.1)) :=
          continuous_pi fun i => continuous_const.sub (hdot.mul ((continuous_apply i).comp hω))
        exact (continuous_const.max hdot).measurable.ennreal_ofReal.mul
          (((hMeas.comp hv'.measurable).pow_const 2).ennreal_ofReal))]
      refine lintegral_congr fun ω => ?_
      rw [← ENNReal.ofReal_mul (collisionKernelB_nonneg _ _ _),
        ← ENNReal.ofReal_mul (mul_nonneg (unitMaxwellian_nonneg_cci v) (unitMaxwellian_nonneg_cci vStar))]
      congr 1; ring
    rw [hf1, hf2, hsym]
  exact ⟨hBase, hExch.trans hBase, hColl.trans hBase, (hCollStar.trans hColl).trans hBase⟩

/-- If `B M(v) M(v_*) F²` has a finite `lintegral` over `collisionMeasure3`, then the integral of `B M(v_*) |F|` over `(v_*, ω)`
is finite for almost every `v`. -/
private lemma ae_fin_collision_of_sq_fin
    {F : Vec3 × Vec3 × UnitSphere3 → ℝ} (hF : Measurable F)
    (hSqFin : (∫⁻ p : Vec3 × Vec3 × UnitSphere3,
      ENNReal.ofReal (collisionKernelB p.1 p.2.1 (WithLp.ofLp p.2.2.1) *
        unitMaxwellian p.1 * unitMaxwellian p.2.1 * (F p) ^ 2) ∂collisionMeasure3) < ⊤) :
    ∀ᵐ v : Vec3 ∂volume,
      (∫⁻ vStar : Vec3, ∫⁻ ω : UnitSphere3,
        ENNReal.ofReal (collisionKernelB v vStar (WithLp.ofLp ω.1) * unitMaxwellian vStar *
          |F (v, vStar, ω)|) ∂sphereMeasure3 ∂volume) < ⊤ := by
  let W : Vec3 × Vec3 × UnitSphere3 → ℝ := fun p =>
    collisionKernelB p.1 p.2.1 (WithLp.ofLp p.2.2.1) * unitMaxwellian p.1 * unitMaxwellian p.2.1
  have hWnn : ∀ p, 0 ≤ W p := fun p =>
    mul_nonneg (mul_nonneg (collisionKernelB_nonneg _ _ _) (unitMaxwellian_nonneg_cci p.1))
      (unitMaxwellian_nonneg_cci p.2.1)
  have hWcont : Continuous W := by
    have hω : Continuous (fun p : Vec3 × Vec3 × UnitSphere3 => (WithLp.ofLp p.2.2.1 : Vec3)) :=
      (PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).comp
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
    have hsub : Continuous (fun p : Vec3 × Vec3 × UnitSphere3 => sub3 p.1 p.2.1) :=
      continuous_pi fun i => ((continuous_apply i).comp continuous_fst).sub
        ((continuous_apply i).comp (continuous_fst.comp continuous_snd))
    have hdot : Continuous (fun p : Vec3 × Vec3 × UnitSphere3 =>
        dot3 (sub3 p.1 p.2.1) (WithLp.ofLp p.2.2.1)) :=
      continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hsub).mul ((continuous_apply i).comp hω)
    have hM1 : Continuous (fun p : Vec3 × Vec3 × UnitSphere3 => unitMaxwellian p.1) := by
      have hns : Continuous (fun x : Vec3 => normSq3 x) := by unfold normSq3 dot3; fun_prop
      exact (continuous_const.mul (Real.continuous_exp.comp ((hns.neg).div_const 2))).comp continuous_fst
    have hM2 : Continuous (fun p : Vec3 × Vec3 × UnitSphere3 => unitMaxwellian p.2.1) := by
      have hns : Continuous (fun x : Vec3 => normSq3 x) := by unfold normSq3 dot3; fun_prop
      exact (continuous_const.mul (Real.continuous_exp.comp ((hns.neg).div_const 2))).comp
        (continuous_fst.comp continuous_snd)
    exact ((continuous_const.max hdot).mul hM1).mul hM2
  have hW1Fin : (∫⁻ p : Vec3 × Vec3 × UnitSphere3, ENNReal.ofReal (W p) ∂collisionMeasure3) < ⊤ := by
    have hSqConst := (collision_involution_lintegral_sq (h := fun _ => (1 : ℝ)) measurable_const).1
    have h1 : (∫⁻ p : Vec3 × Vec3 × UnitSphere3, ENNReal.ofReal (W p) ∂collisionMeasure3) =
        ∫⁻ p : Vec3 × Vec3 × UnitSphere3, ENNReal.ofReal (collisionKernelB p.1 p.2.1 (WithLp.ofLp p.2.2.1) *
          unitMaxwellian p.1 * unitMaxwellian p.2.1 * (1 : ℝ) ^ 2) ∂collisionMeasure3 :=
      lintegral_congr fun p => by dsimp only [W]; congr 1; ring
    have h2 : (∫⁻ v : Vec3, ENNReal.ofReal (collisionFreq v * unitMaxwellian v * (1 : ℝ) ^ 2) ∂volume) =
        ∫⁻ v : Vec3, ENNReal.ofReal (collisionFreq v * unitMaxwellian v) ∂volume :=
      lintegral_congr fun v => by congr 1; ring
    rw [h1, hSqConst, h2, ← ofReal_integral_eq_lintegral_ofReal integrable_collisionFreq_mul_unitMaxwellian
      (ae_of_all _ fun v => mul_nonneg (collisionFreq_pos_cci v).le (unitMaxwellian_nonneg_cci v))]
    exact ENNReal.ofReal_lt_top
  have hAbsF : Measurable (fun p => |F p|) := continuous_abs.measurable.comp hF
  have hmeas_all : Measurable (fun p : Vec3 × Vec3 × UnitSphere3 =>
      ENNReal.ofReal (collisionKernelB p.1 p.2.1 (WithLp.ofLp p.2.2.1) * unitMaxwellian p.2.1 * |F p|)) := by
    have hω : Continuous (fun p : Vec3 × Vec3 × UnitSphere3 => (WithLp.ofLp p.2.2.1 : Vec3)) :=
      (PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).comp
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
    have hsub : Continuous (fun p : Vec3 × Vec3 × UnitSphere3 => sub3 p.1 p.2.1) :=
      continuous_pi fun i => ((continuous_apply i).comp continuous_fst).sub
        ((continuous_apply i).comp (continuous_fst.comp continuous_snd))
    have hdot : Continuous (fun p : Vec3 × Vec3 × UnitSphere3 =>
        dot3 (sub3 p.1 p.2.1) (WithLp.ofLp p.2.2.1)) :=
      continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hsub).mul ((continuous_apply i).comp hω)
    have hM2 : Continuous (fun p : Vec3 × Vec3 × UnitSphere3 => unitMaxwellian p.2.1) := by
      have hns : Continuous (fun x : Vec3 => normSq3 x) := by unfold normSq3 dot3; fun_prop
      exact (continuous_const.mul (Real.continuous_exp.comp ((hns.neg).div_const 2))).comp
        (continuous_fst.comp continuous_snd)
    exact (((continuous_const.max hdot).mul hM2).measurable.mul hAbsF).ennreal_ofReal
  have hTot : (∫⁻ v : Vec3, ENNReal.ofReal (unitMaxwellian v) *
      (∫⁻ vStar : Vec3, ∫⁻ ω : UnitSphere3,
        ENNReal.ofReal (collisionKernelB v vStar (WithLp.ofLp ω.1) * unitMaxwellian vStar *
          |F (v, vStar, ω)|) ∂sphereMeasure3 ∂volume) ∂volume) < ⊤ := by
    have hProdEq :
        (∫⁻ v : Vec3, ENNReal.ofReal (unitMaxwellian v) *
          (∫⁻ vStar : Vec3, ∫⁻ ω : UnitSphere3,
            ENNReal.ofReal (collisionKernelB v vStar (WithLp.ofLp ω.1) * unitMaxwellian vStar *
              |F (v, vStar, ω)|) ∂sphereMeasure3 ∂volume) ∂volume) =
        ∫⁻ p : Vec3 × Vec3 × UnitSphere3, ENNReal.ofReal (W p * |F p|) ∂collisionMeasure3 := by
      unfold collisionMeasure3
      have hm_all : Measurable (fun p : Vec3 × Vec3 × UnitSphere3 => ENNReal.ofReal (W p * |F p|)) :=
        (hWcont.measurable.mul hAbsF).ennreal_ofReal
      rw [lintegral_prod _ hm_all.aemeasurable]
      refine lintegral_congr fun v => ?_
      have hm1 : Measurable (fun q : Vec3 × UnitSphere3 => ENNReal.ofReal (W (v, q) * |F (v, q)|)) :=
        measurable_slice hm_all v
      change _ = ∫⁻ q : Vec3 × UnitSphere3, ENNReal.ofReal (W (v, q) * |F (v, q)|) ∂(volume.prod sphereMeasure3)
      rw [lintegral_prod _ hm1.aemeasurable]
      have hm_v : Measurable (fun q : Vec3 × UnitSphere3 =>
          ENNReal.ofReal (collisionKernelB v q.1 (WithLp.ofLp q.2.1) * unitMaxwellian q.1 * |F (v, q)|)) :=
        measurable_slice hmeas_all v
      rw [← lintegral_const_mul _ hm_v.lintegral_prod_right]
      refine lintegral_congr fun vStar => ?_
      have hm_ω : Measurable (fun ω : UnitSphere3 =>
          ENNReal.ofReal (collisionKernelB v vStar (WithLp.ofLp ω.1) * unitMaxwellian vStar * |F (v, vStar, ω)|)) :=
        measurable_slice hm_v vStar
      rw [← lintegral_const_mul _ hm_ω]
      refine lintegral_congr fun ω => ?_
      rw [← ENNReal.ofReal_mul (unitMaxwellian_nonneg_cci v)]
      dsimp only [W]; congr 1; ring
    rw [hProdEq]
    have hle : (∫⁻ p : Vec3 × Vec3 × UnitSphere3, ENNReal.ofReal (W p * |F p|) ∂collisionMeasure3) ≤
        (∫⁻ p, ENNReal.ofReal (W p) ∂collisionMeasure3) +
        (∫⁻ p, ENNReal.ofReal (W p * (F p) ^ 2) ∂collisionMeasure3) := by
      rw [← lintegral_add_left hWcont.measurable.ennreal_ofReal]
      refine lintegral_mono fun p => ?_
      rw [← ENNReal.ofReal_add (hWnn p) (mul_nonneg (hWnn p) (sq_nonneg _))]
      refine ENNReal.ofReal_le_ofReal ?_
      have habs : |F p| ≤ 1 + (F p) ^ 2 := by
        nlinarith [sq_nonneg (|F p| - 1), sq_abs (F p)]
      have hmul := mul_le_mul_of_nonneg_left habs (hWnn p)
      linarith
    exact lt_of_le_of_lt hle (ENNReal.add_lt_top.mpr ⟨hW1Fin, hSqFin⟩)
  have hMcont : Continuous unitMaxwellian := by
    have hns : Continuous (fun x : Vec3 => normSq3 x) := by unfold normSq3 dot3; fun_prop
    exact continuous_const.mul (Real.continuous_exp.comp ((hns.neg).div_const 2))
  have hmeas_inner1 : Measurable (fun q : Vec3 × Vec3 =>
      ∫⁻ ω : UnitSphere3, ENNReal.ofReal (collisionKernelB q.1 q.2 (WithLp.ofLp ω.1) *
        unitMaxwellian q.2 * |F (q.1, q.2, ω)|) ∂sphereMeasure3) :=
    (measurable_reassoc_3 hmeas_all).lintegral_prod_right
  have hmeas_outer : Measurable (fun v : Vec3 => ENNReal.ofReal (unitMaxwellian v) *
      ∫⁻ vStar : Vec3, ∫⁻ ω : UnitSphere3,
        ENNReal.ofReal (collisionKernelB v vStar (WithLp.ofLp ω.1) * unitMaxwellian vStar *
          |F (v, vStar, ω)|) ∂sphereMeasure3 ∂volume) :=
    hMcont.measurable.ennreal_ofReal.mul hmeas_inner1.lintegral_prod_right
  filter_upwards [ae_lt_top' hmeas_outer.aemeasurable hTot.ne] with v hv
  by_contra htop
  push Not at htop
  have hEqT : (∫⁻ vStar : Vec3, ∫⁻ ω : UnitSphere3,
      ENNReal.ofReal (collisionKernelB v vStar (WithLp.ofLp ω.1) * unitMaxwellian vStar *
        |F (v, vStar, ω)|) ∂sphereMeasure3 ∂volume) = ⊤ :=
    top_le_iff.mp htop
  rw [hEqT, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (unitMaxwellian_pos_cci v)).ne'] at hv
  exact lt_irrefl _ hv

/-- The quadratic form of `I - λ^{-1/2} K_1 λ^{-1/2}` (Lemma 3.1). Let `w ∈ L²(ℝ³)`, and let `h` be measurable with
`h = M^{-1/2} λ^{-1/2} w` almost everywhere. Then `collisionDirichletIntegrand h` is integrable, and
`⟨w, w - λ^{-1/2} K_1 λ^{-1/2} w⟩ = (1/4) ∫ collisionDirichletIntegrand h ∂collisionMeasure3`. -/
public theorem carleman_dirichlet_form_identity_proof
    (K_1 sqrtInvFreqOp : L2Vec3 →L[ℝ] L2Vec3)
    (hK1Rep : ∀ f : L2Vec3, (K_1 f : Vec3 → ℝ) =ᵐ[volume]
      fun v => ∫ w : Vec3, carlemanKernel 1 v w * f w)
    (hSqrtInvRep : ∀ f : L2Vec3, (sqrtInvFreqOp f : Vec3 → ℝ) =ᵐ[volume]
      fun v => (Real.sqrt (collisionFreq v))⁻¹ * f v)
    (w : L2Vec3) (h : Vec3 → ℝ) (hMeas : Measurable h)
    (hEq : (fun v : Vec3 => (unitMaxwellian v) ^ (-(1 : ℝ) / 2) * (sqrtInvFreqOp w : Vec3 → ℝ) v) =ᵐ[volume] h) :
    Integrable (collisionDirichletIntegrand h) collisionMeasure3 ∧
    inner ℝ w (w - sqrtInvFreqOp (K_1 (sqrtInvFreqOp w))) =
      (1 / 4 : ℝ) * ∫ p, collisionDirichletIntegrand h p ∂collisionMeasure3 := by
  have hFreqMhSq : (fun v : Vec3 => collisionFreq v * unitMaxwellian v * (h v) ^ 2) =ᵐ[volume]
      fun v => ((w : Vec3 → ℝ) v) ^ 2 := by
    filter_upwards [hEq, hSqrtInvRep w] with v hv1 hv2
    rw [← hv1, hv2]
    have hMpos : 0 < unitMaxwellian v := unitMaxwellian_pos_cci v
    have hFpos : 0 < collisionFreq v := collisionFreq_pos_cci v
    have hMsq : unitMaxwellian v * ((unitMaxwellian v) ^ (-(1 : ℝ) / 2)) ^ 2 = 1 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hMpos.le]
      have hexp : (-(1 : ℝ) / 2) * (2 : ℕ) = -1 := by norm_num
      rw [hexp, Real.rpow_neg_one, mul_inv_cancel₀ hMpos.ne']
    have hFsq : collisionFreq v * ((Real.sqrt (collisionFreq v))⁻¹) ^ 2 = 1 := by
      rw [inv_pow, Real.sq_sqrt hFpos.le, mul_inv_cancel₀ hFpos.ne']
    calc collisionFreq v * unitMaxwellian v *
          ((unitMaxwellian v) ^ (-(1 : ℝ) / 2) * ((Real.sqrt (collisionFreq v))⁻¹ * (w : Vec3 → ℝ) v)) ^ 2
        = (collisionFreq v * ((Real.sqrt (collisionFreq v))⁻¹) ^ 2) *
          (unitMaxwellian v * ((unitMaxwellian v) ^ (-(1 : ℝ) / 2)) ^ 2) * ((w : Vec3 → ℝ) v) ^ 2 := by ring
      _ = ((w : Vec3 → ℝ) v) ^ 2 := by rw [hFsq, hMsq, one_mul, one_mul]
  have hWsqInt : Integrable (fun v : Vec3 => ((w : Vec3 → ℝ) v) ^ 2) volume := by
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp w).integrable_sq
  have hBaseInt : Integrable (fun v : Vec3 => collisionFreq v * unitMaxwellian v * (h v) ^ 2) volume :=
    hWsqInt.congr hFreqMhSq.symm
  have hBaseFin : (∫⁻ v : Vec3, ENNReal.ofReal (collisionFreq v * unitMaxwellian v * (h v) ^ 2) ∂volume) < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hBaseInt
      (ae_of_all _ fun v => mul_nonneg (mul_nonneg (collisionFreq_pos_cci v).le (unitMaxwellian_nonneg_cci v)) (sq_nonneg _))]
    exact ENNReal.ofReal_lt_top
  obtain ⟨hSq1, hSq2, hSq3, hSq4⟩ := collision_involution_lintegral_sq hMeas
  let W : Vec3 × Vec3 × UnitSphere3 → ℝ := fun p =>
    collisionKernelB p.1 p.2.1 (WithLp.ofLp p.2.2.1) * unitMaxwellian p.1 * unitMaxwellian p.2.1
  have hWnn : ∀ p, 0 ≤ W p := fun p =>
    mul_nonneg (mul_nonneg (le_max_left 0 _) (unitMaxwellian_nonneg_cci p.1)) (unitMaxwellian_nonneg_cci p.2.1)
  have hWcont : Continuous W := by
    have hω : Continuous (fun p : Vec3 × Vec3 × UnitSphere3 => (WithLp.ofLp p.2.2.1 : Vec3)) :=
      (PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).comp
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
    have hsub : Continuous (fun p : Vec3 × Vec3 × UnitSphere3 => sub3 p.1 p.2.1) :=
      continuous_pi fun i => ((continuous_apply i).comp continuous_fst).sub
        ((continuous_apply i).comp (continuous_fst.comp continuous_snd))
    have hdot : Continuous (fun p : Vec3 × Vec3 × UnitSphere3 =>
        dot3 (sub3 p.1 p.2.1) (WithLp.ofLp p.2.2.1)) :=
      continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hsub).mul ((continuous_apply i).comp hω)
    have hM1 : Continuous (fun p : Vec3 × Vec3 × UnitSphere3 => unitMaxwellian p.1) := by
      have hns : Continuous (fun x : Vec3 => normSq3 x) := by unfold normSq3 dot3; fun_prop
      exact (continuous_const.mul (Real.continuous_exp.comp ((hns.neg).div_const 2))).comp continuous_fst
    have hM2 : Continuous (fun p : Vec3 × Vec3 × UnitSphere3 => unitMaxwellian p.2.1) := by
      have hns : Continuous (fun x : Vec3 => normSq3 x) := by unfold normSq3 dot3; fun_prop
      exact (continuous_const.mul (Real.continuous_exp.comp ((hns.neg).div_const 2))).comp
        (continuous_fst.comp continuous_snd)
    exact ((continuous_const.max hdot).mul hM1).mul hM2
  have hMeasV' : Continuous (fun p : Vec3 × Vec3 × UnitSphere3 =>
      postCollisionV p.1 p.2.1 (WithLp.ofLp p.2.2.1)) := by
    have hω : Continuous (fun p : Vec3 × Vec3 × UnitSphere3 => (WithLp.ofLp p.2.2.1 : Vec3)) :=
      (PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).comp
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
    have hsub : Continuous (fun p : Vec3 × Vec3 × UnitSphere3 => sub3 p.1 p.2.1) :=
      continuous_pi fun i => ((continuous_apply i).comp continuous_fst).sub
        ((continuous_apply i).comp (continuous_fst.comp continuous_snd))
    have hdot : Continuous (fun p : Vec3 × Vec3 × UnitSphere3 =>
        dot3 (sub3 p.1 p.2.1) (WithLp.ofLp p.2.2.1)) :=
      continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hsub).mul ((continuous_apply i).comp hω)
    exact continuous_pi fun i => ((continuous_apply i).comp continuous_fst).sub
      (hdot.mul ((continuous_apply i).comp hω))
  have hMeasVS' : Continuous (fun p : Vec3 × Vec3 × UnitSphere3 =>
      postCollisionVStar p.1 p.2.1 (WithLp.ofLp p.2.2.1)) := by
    have hω : Continuous (fun p : Vec3 × Vec3 × UnitSphere3 => (WithLp.ofLp p.2.2.1 : Vec3)) :=
      (PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).comp
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
    have hsub : Continuous (fun p : Vec3 × Vec3 × UnitSphere3 => sub3 p.1 p.2.1) :=
      continuous_pi fun i => ((continuous_apply i).comp continuous_fst).sub
        ((continuous_apply i).comp (continuous_fst.comp continuous_snd))
    have hdot : Continuous (fun p : Vec3 × Vec3 × UnitSphere3 =>
        dot3 (sub3 p.1 p.2.1) (WithLp.ofLp p.2.2.1)) :=
      continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hsub).mul ((continuous_apply i).comp hω)
    exact continuous_pi fun i => ((continuous_apply i).comp (continuous_fst.comp continuous_snd)).add
      (hdot.mul ((continuous_apply i).comp hω))
  have hIntSq : ∀ (f : Vec3 × Vec3 × UnitSphere3 → ℝ), Measurable f →
      (∫⁻ p, ENNReal.ofReal (W p * (f p) ^ 2) ∂collisionMeasure3) < ⊤ →
      Integrable (fun p => W p * (f p) ^ 2) collisionMeasure3 := by
    intro f hf hfin
    refine ⟨(hWcont.measurable.mul (hf.pow_const 2)).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have heq : (∫⁻ p, ‖W p * (f p) ^ 2‖ₑ ∂collisionMeasure3) =
        ∫⁻ p, ENNReal.ofReal (W p * (f p) ^ 2) ∂collisionMeasure3 :=
      lintegral_congr fun p => Real.enorm_eq_ofReal (mul_nonneg (hWnn p) (sq_nonneg _))
    rw [heq]; exact hfin
  have hI1 : Integrable (fun p => W p * (h p.1) ^ 2) collisionMeasure3 :=
    hIntSq _ (hMeas.comp measurable_fst) (by rw [hSq1]; exact hBaseFin)
  have hI2 : Integrable (fun p => W p * (h p.2.1) ^ 2) collisionMeasure3 :=
    hIntSq _ (hMeas.comp (measurable_fst.comp measurable_snd)) (by rw [hSq2]; exact hBaseFin)
  have hI3 : Integrable (fun p => W p * (h (postCollisionV p.1 p.2.1 (WithLp.ofLp p.2.2.1))) ^ 2)
      collisionMeasure3 :=
    hIntSq _ (hMeas.comp hMeasV'.measurable) (by rw [hSq3]; exact hBaseFin)
  have hI4 : Integrable (fun p => W p * (h (postCollisionVStar p.1 p.2.1 (WithLp.ofLp p.2.2.1))) ^ 2)
      collisionMeasure3 :=
    hIntSq _ (hMeas.comp hMeasVS'.measurable) (by rw [hSq4]; exact hBaseFin)
  have hMeasPd : Measurable (fun p : Vec3 × Vec3 × UnitSphere3 =>
      pairDiff h p.1 p.2.1 (WithLp.ofLp p.2.2.1)) := by
    unfold pairDiff
    exact (((hMeas.comp hMeasV'.measurable).add (hMeas.comp hMeasVS'.measurable)).sub
      (hMeas.comp measurable_fst)).sub (hMeas.comp (measurable_fst.comp measurable_snd))
  have hIntDir : Integrable (collisionDirichletIntegrand h) collisionMeasure3 := by
    have hdom : Integrable (fun p =>
        4 * (W p * (h (postCollisionV p.1 p.2.1 (WithLp.ofLp p.2.2.1))) ^ 2 +
             W p * (h (postCollisionVStar p.1 p.2.1 (WithLp.ofLp p.2.2.1))) ^ 2 +
             W p * (h p.1) ^ 2 + W p * (h p.2.1) ^ 2)) collisionMeasure3 :=
      (((hI3.add hI4).add hI1).add hI2).const_mul 4
    have hmeasDir : Measurable (collisionDirichletIntegrand h) :=
      hWcont.measurable.mul (hMeasPd.pow_const 2)
    refine hdom.mono' hmeasDir.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    have hDirEq : collisionDirichletIntegrand h p =
        W p * (pairDiff h p.1 p.2.1 (WithLp.ofLp p.2.2.1)) ^ 2 := rfl
    rw [hDirEq, Real.norm_of_nonneg (mul_nonneg (hWnn p) (sq_nonneg _))]
    unfold pairDiff
    have h4 : ∀ a b c d : ℝ, (a + b - c - d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := fun a b c d => by
      nlinarith [sq_nonneg (a - b), sq_nonneg (a + c), sq_nonneg (a + d),
        sq_nonneg (b + c), sq_nonneg (b + d), sq_nonneg (c - d)]
    have hmul := mul_le_mul_of_nonneg_left
      (h4 (h (postCollisionV p.1 p.2.1 (WithLp.ofLp p.2.2.1)))
          (h (postCollisionVStar p.1 p.2.1 (WithLp.ofLp p.2.2.1))) (h p.1) (h p.2.1)) (hWnn p)
    linarith
  have hIntCross : ∀ {f g : Vec3 × Vec3 × UnitSphere3 → ℝ},
      Measurable f → Measurable g →
      Integrable (fun p => W p * (f p) ^ 2) collisionMeasure3 →
      Integrable (fun p => W p * (g p) ^ 2) collisionMeasure3 →
      Integrable (fun p => W p * f p * g p) collisionMeasure3 := by
    intro f g hf hg hIf hIg
    refine ((hIf.add hIg).const_mul (1 / 2 : ℝ)).mono'
      ((hWcont.measurable.mul hf).mul hg).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hWnn p)]
    have ham : |f p| * |g p| ≤ ((f p) ^ 2 + (g p) ^ 2) / 2 := by
      nlinarith [sq_nonneg (|f p| - |g p|), sq_abs (f p), sq_abs (g p)]
    have hmul := mul_le_mul_of_nonneg_left ham (hWnn p)
    change W p * |f p| * |g p| ≤ (1 / 2 : ℝ) * (W p * (f p) ^ 2 + W p * (g p) ^ 2)
    have hrew : W p * |f p| * |g p| = W p * (|f p| * |g p|) := by ring
    linarith
  have hInt_p1_pd := hIntCross (hMeas.comp measurable_fst) hMeasPd hI1 hIntDir
  have hInt_p2_pd := hIntCross (hMeas.comp (measurable_fst.comp measurable_snd)) hMeasPd hI2 hIntDir
  have hInt_p3_pd := hIntCross (hMeas.comp hMeasV'.measurable) hMeasPd hI3 hIntDir
  have hInt_p4_pd := hIntCross (hMeas.comp hMeasVS'.measurable) hMeasPd hI4 hIntDir
  -- Apply collision_quarter_form_identity_proof via pushforward to (volume × volume) × μS
  let toVec : UnitSphere3 → Vec3 := fun ω => WithLp.ofLp ω.1
  have hToVecMeas : Measurable toVec :=
    ((PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).comp continuous_subtype_val).measurable
  let μS : Measure Vec3 := sphereMeasure3.map toVec
  have hAnti : MeasurePreserving (smul3 (-1)) μS μS := by
    have hsm : Measurable (smul3 (-1) : Vec3 → Vec3) :=
      (continuous_pi fun i => continuous_const.mul (continuous_apply i)).measurable
    refine ⟨hsm, ?_⟩
    change Measure.map (smul3 (-1)) (Measure.map toVec sphereMeasure3) = Measure.map toVec sphereMeasure3
    have hnegM : Measurable (fun ω : UnitSphere3 =>
        (⟨-ω.1, by simp [mem_sphere_zero_iff_norm.mp ω.2]⟩ : UnitSphere3)) :=
      (measurable_neg.comp measurable_subtype_coe).subtype_mk
    have hcomp : smul3 (-1) ∘ toVec = toVec ∘ (fun ω : UnitSphere3 =>
        (⟨-ω.1, by simp [mem_sphere_zero_iff_norm.mp ω.2]⟩ : UnitSphere3)) := by
      ext ω i; simp [toVec, smul3]
    rw [Measure.map_map hsm hToVecMeas, hcomp, ← Measure.map_map hToVecMeas hnegM]
    congr 1
    exact (measurePreserving_neg_toSphere' 3).map_eq
  have hUnit : ∀ᵐ ω ∂μS, normSq3 ω = 1 := by
    unfold μS
    rw [ae_map_iff hToVecMeas.aemeasurable
      (measurableSet_eq_fun (by unfold normSq3 dot3; fun_prop) measurable_const)]
    exact ae_of_all _ fun ω => normSq3_unitSphere ω
  let eProd : (Vec3 × Vec3 × UnitSphere3) → ((Vec3 × Vec3) × Vec3) :=
    fun p => ((p.1, p.2.1), toVec p.2.2)
  have hEProdMP : MeasurePreserving eProd collisionMeasure3 ((volume.prod volume).prod μS) := by
    have h1 : MeasurePreserving (fun p : Vec3 × Vec3 × UnitSphere3 => ((p.1, p.2.1), p.2.2))
        collisionMeasure3 ((volume.prod volume).prod sphereMeasure3) := by
      unfold collisionMeasure3
      exact (measurePreserving_prodAssoc volume volume sphereMeasure3).symm
    have h2 : MeasurePreserving (Prod.map id toVec)
        ((volume.prod volume).prod sphereMeasure3) ((volume.prod volume).prod μS) :=
      (MeasurePreserving.id ((volume : Measure Vec3).prod (volume : Measure Vec3))).prod ⟨hToVecMeas, rfl⟩
    exact h2.comp h1
  have hIntMap : ∀ (F : ((Vec3 × Vec3) × Vec3) → ℝ), Measurable F →
      Integrable (F ∘ eProd) collisionMeasure3 → Integrable F ((volume.prod volume).prod μS) := by
    intro F hF hI
    rw [← hEProdMP.map_eq]
    exact (integrable_map_measure hF.aestronglyMeasurable hEProdMP.measurable.aemeasurable).mpr hI
  have hIntEqMap : ∀ (F : ((Vec3 × Vec3) × Vec3) → ℝ), Measurable F →
      (∫ q, F q ∂((volume.prod volume).prod μS)) = ∫ p, F (eProd p) ∂collisionMeasure3 := by
    intro F hF
    rw [← hEProdMP.map_eq]
    exact integral_map hEProdMP.measurable.aemeasurable hF.aestronglyMeasurable
  have hW'meas : Measurable (fun q : (Vec3 × Vec3) × Vec3 =>
      collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 * unitMaxwellian q.1.2) := by
    have hsub : Continuous (fun q : (Vec3 × Vec3) × Vec3 => sub3 q.1.1 q.1.2) :=
      continuous_pi fun i => ((continuous_apply i).comp (continuous_fst.comp continuous_fst)).sub
        ((continuous_apply i).comp (continuous_snd.comp continuous_fst))
    have hdot : Continuous (fun q : (Vec3 × Vec3) × Vec3 => dot3 (sub3 q.1.1 q.1.2) q.2) :=
      continuous_finsetSum _ fun i _ =>
        ((continuous_apply i).comp hsub).mul ((continuous_apply i).comp continuous_snd)
    have hM1 : Continuous (fun q : (Vec3 × Vec3) × Vec3 => unitMaxwellian q.1.1) := by
      have hns : Continuous (fun x : Vec3 => normSq3 x) := by unfold normSq3 dot3; fun_prop
      exact (continuous_const.mul (Real.continuous_exp.comp ((hns.neg).div_const 2))).comp
        (continuous_fst.comp continuous_fst)
    have hM2 : Continuous (fun q : (Vec3 × Vec3) × Vec3 => unitMaxwellian q.1.2) := by
      have hns : Continuous (fun x : Vec3 => normSq3 x) := by unfold normSq3 dot3; fun_prop
      exact (continuous_const.mul (Real.continuous_exp.comp ((hns.neg).div_const 2))).comp
        (continuous_snd.comp continuous_fst)
    exact (((continuous_const.max hdot).mul hM1).mul hM2).measurable
  have hv'q : Continuous (fun q : (Vec3 × Vec3) × Vec3 => postCollisionV q.1.1 q.1.2 q.2) := by
    have hsub : Continuous (fun q : (Vec3 × Vec3) × Vec3 => sub3 q.1.1 q.1.2) :=
      continuous_pi fun i => ((continuous_apply i).comp (continuous_fst.comp continuous_fst)).sub
        ((continuous_apply i).comp (continuous_snd.comp continuous_fst))
    have hdot : Continuous (fun q : (Vec3 × Vec3) × Vec3 => dot3 (sub3 q.1.1 q.1.2) q.2) :=
      continuous_finsetSum _ fun i _ =>
        ((continuous_apply i).comp hsub).mul ((continuous_apply i).comp continuous_snd)
    exact continuous_pi fun i => ((continuous_apply i).comp (continuous_fst.comp continuous_fst)).sub
      (hdot.mul ((continuous_apply i).comp continuous_snd))
  have hvS'q : Continuous (fun q : (Vec3 × Vec3) × Vec3 => postCollisionVStar q.1.1 q.1.2 q.2) := by
    have hsub : Continuous (fun q : (Vec3 × Vec3) × Vec3 => sub3 q.1.1 q.1.2) :=
      continuous_pi fun i => ((continuous_apply i).comp (continuous_fst.comp continuous_fst)).sub
        ((continuous_apply i).comp (continuous_snd.comp continuous_fst))
    have hdot : Continuous (fun q : (Vec3 × Vec3) × Vec3 => dot3 (sub3 q.1.1 q.1.2) q.2) :=
      continuous_finsetSum _ fun i _ =>
        ((continuous_apply i).comp hsub).mul ((continuous_apply i).comp continuous_snd)
    exact continuous_pi fun i => ((continuous_apply i).comp (continuous_snd.comp continuous_fst)).add
      (hdot.mul ((continuous_apply i).comp continuous_snd))
  have hpdq : Measurable (fun q : (Vec3 × Vec3) × Vec3 => pairDiff h q.1.1 q.1.2 q.2) := by
    unfold pairDiff
    exact (((hMeas.comp hv'q.measurable).add (hMeas.comp hvS'q.measurable)).sub
      (hMeas.comp (measurable_fst.comp measurable_fst))).sub
      (hMeas.comp (measurable_snd.comp measurable_fst))
  have hQF := (collision_quarter_form_identity_proof μS hAnti hUnit h h
    (hIntMap _ ((hW'meas.mul (hMeas.comp (measurable_fst.comp measurable_fst))).mul hpdq) hInt_p1_pd)
    (hIntMap _ ((hW'meas.mul (hMeas.comp (measurable_snd.comp measurable_fst))).mul hpdq) hInt_p2_pd)
    (hIntMap _ ((hW'meas.mul (hMeas.comp hv'q.measurable)).mul hpdq) hInt_p3_pd)
    (hIntMap _ ((hW'meas.mul (hMeas.comp hvS'q.measurable)).mul hpdq) hInt_p4_pd)).1
  have hQF_L := hIntEqMap (fun q => collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 *
      unitMaxwellian q.1.2 * h q.1.1 * -pairDiff h q.1.1 q.1.2 q.2)
    ((hW'meas.mul (hMeas.comp (measurable_fst.comp measurable_fst))).mul hpdq.neg)
  have hQF_R := hIntEqMap (fun q => collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 *
      unitMaxwellian q.1.2 * pairDiff h q.1.1 q.1.2 q.2 * pairDiff h q.1.1 q.1.2 q.2)
    ((hW'meas.mul hpdq).mul hpdq)
  have hQF' :
      (∫ p : Vec3 × Vec3 × UnitSphere3,
        W p * h p.1 * (-pairDiff h p.1 p.2.1 (WithLp.ofLp p.2.2.1)) ∂collisionMeasure3) =
      (1 / 4 : ℝ) * ∫ p, collisionDirichletIntegrand h p ∂collisionMeasure3 := by
    calc (∫ p : Vec3 × Vec3 × UnitSphere3,
            W p * h p.1 * (-pairDiff h p.1 p.2.1 (WithLp.ofLp p.2.2.1)) ∂collisionMeasure3)
        = ∫ q, collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 *
            unitMaxwellian q.1.2 * h q.1.1 * -pairDiff h q.1.1 q.1.2 q.2 ∂((volume.prod volume).prod μS) :=
          hQF_L.symm
      _ = (1 / 4 : ℝ) * ∫ q, collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 *
            unitMaxwellian q.1.2 * pairDiff h q.1.1 q.1.2 q.2 * pairDiff h q.1.1 q.1.2 q.2
            ∂((volume.prod volume).prod μS) := hQF
      _ = (1 / 4 : ℝ) * ∫ p : Vec3 × Vec3 × UnitSphere3,
            collisionKernelB (eProd p).1.1 (eProd p).1.2 (eProd p).2 *
              unitMaxwellian (eProd p).1.1 * unitMaxwellian (eProd p).1.2 *
              pairDiff h (eProd p).1.1 (eProd p).1.2 (eProd p).2 *
              pairDiff h (eProd p).1.1 (eProd p).1.2 (eProd p).2 ∂collisionMeasure3 := by rw [hQF_R]
      _ = (1 / 4 : ℝ) * ∫ p, collisionDirichletIntegrand h p ∂collisionMeasure3 := by
          congr 1; refine integral_congr_ae (ae_of_all _ fun p => ?_)
          unfold collisionDirichletIntegrand collisionKernelB; dsimp only [eProd, toVec]; ring
  have hIntMain : Integrable (fun p : Vec3 × Vec3 × UnitSphere3 =>
      W p * h p.1 * (-pairDiff h p.1 p.2.1 (WithLp.ofLp p.2.2.1))) collisionMeasure3 := by
    simpa [mul_neg] using hInt_p1_pd.neg
  have hFub :
      (∫ p : Vec3 × Vec3 × UnitSphere3,
        W p * h p.1 * (-pairDiff h p.1 p.2.1 (WithLp.ofLp p.2.2.1)) ∂collisionMeasure3) =
      ∫ v : Vec3, ∫ q : Vec3 × UnitSphere3,
        W (v, q) * h v * (-pairDiff h v q.1 (WithLp.ofLp q.2.1)) ∂(volume.prod sphereMeasure3) := by
    unfold collisionMeasure3
    exact integral_prod _ hIntMain
  have hAbsMeas : Measurable (fun x => |h x|) := continuous_abs.measurable.comp hMeas
  have hAEFinG : ∀ᵐ v : Vec3 ∂volume,
      (∫⁻ vStar : Vec3, ∫⁻ ω : UnitSphere3,
        ENNReal.ofReal (collisionKernelB v vStar (WithLp.ofLp ω.1) * unitMaxwellian vStar *
          |h (postCollisionV v vStar (WithLp.ofLp ω.1))|) ∂sphereMeasure3 ∂volume) < ⊤ :=
    ae_fin_collision_of_sq_fin (F := fun p => h (postCollisionV p.1 p.2.1 (WithLp.ofLp p.2.2.1)))
      (hMeas.comp hMeasV'.measurable) (by rw [hSq3]; exact hBaseFin)
  have hAEFinE : ∀ᵐ v : Vec3 ∂volume,
      (∫⁻ vStar : Vec3, ∫⁻ ω : UnitSphere3,
        ENNReal.ofReal (collisionKernelB v vStar (WithLp.ofLp ω.1) * unitMaxwellian vStar *
          |h vStar|) ∂sphereMeasure3 ∂volume) < ⊤ :=
    ae_fin_collision_of_sq_fin (F := fun p => h p.2.1)
      (hMeas.comp (measurable_fst.comp measurable_snd)) (by rw [hSq2]; exact hBaseFin)
  have hInnerEq :
      (fun v : Vec3 =>
        ∫ q : Vec3 × UnitSphere3,
          W (v, q) * h v * (-pairDiff h v q.1 (WithLp.ofLp q.2.1)) ∂(volume.prod sphereMeasure3)) =ᵐ[volume]
      fun v : Vec3 =>
        (w : Vec3 → ℝ) v * ((w - sqrtInvFreqOp (K_1 (sqrtInvFreqOp w)) : L2Vec3) : Vec3 → ℝ) v := by
    have hSubAE := Lp.coeFn_sub w (sqrtInvFreqOp (K_1 (sqrtInvFreqOp w)))
    have hUeq : (fun x : Vec3 => (unitMaxwellian x) ^ ((1 : ℝ) / 2) * h x) =ᵐ[volume]
        (sqrtInvFreqOp w : Vec3 → ℝ) := by
      filter_upwards [hEq] with x hx
      rw [← hx, ← mul_assoc, ← Real.rpow_add (unitMaxwellian_pos_cci x)]
      norm_num
    filter_upwards [hAEFinG, hAEFinE, hEq, hSqrtInvRep w,
      hSqrtInvRep (K_1 (sqrtInvFreqOp w)), hK1Rep (sqrtInvFreqOp w), hSubAE] with
      v hvG hvE hvEq hvSw hvSK hvK1 hvSub
    have hCarl := carleman_pointwise_identity_of_lintegral_lt_top 1 v h hMeas hvG hvE
    have hK1_eq : (∫ x : Vec3, carlemanKernel 1 v x * ((unitMaxwellian x) ^ ((1 : ℝ) / 2) * h x)) =
        (K_1 (sqrtInvFreqOp w) : Vec3 → ℝ) v := by
      rw [hvK1]
      exact integral_congr_ae (by filter_upwards [hUeq] with x hx; rw [hx])
    have hBM_cont : Continuous (fun q : Vec3 × UnitSphere3 =>
        collisionKernelB v q.1 (WithLp.ofLp q.2.1) * unitMaxwellian q.1) := by
      have hω : Continuous (fun q : Vec3 × UnitSphere3 => (WithLp.ofLp q.2.1 : Vec3)) :=
        (PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_subtype_val.comp continuous_snd)
      have hsub : Continuous (fun q : Vec3 × UnitSphere3 => sub3 v q.1) :=
        continuous_pi fun i => continuous_const.sub ((continuous_apply i).comp continuous_fst)
      have hdot : Continuous (fun q : Vec3 × UnitSphere3 => dot3 (sub3 v q.1) (WithLp.ofLp q.2.1)) :=
        continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hsub).mul ((continuous_apply i).comp hω)
      have hM : Continuous (fun q : Vec3 × UnitSphere3 => unitMaxwellian q.1) := by
        have hns : Continuous (fun x : Vec3 => normSq3 x) := by unfold normSq3 dot3; fun_prop
        exact (continuous_const.mul (Real.continuous_exp.comp ((hns.neg).div_const 2))).comp continuous_fst
      exact (continuous_const.max hdot).mul hM
    have hBM_nn' : ∀ q : Vec3 × UnitSphere3,
        0 ≤ collisionKernelB v q.1 (WithLp.ofLp q.2.1) * unitMaxwellian q.1 := fun q =>
      mul_nonneg (le_max_left 0 _) (unitMaxwellian_nonneg_cci q.1)
    have hIntBM_prod : Integrable (fun q : Vec3 × UnitSphere3 =>
        collisionKernelB v q.1 (WithLp.ofLp q.2.1) * unitMaxwellian q.1) (volume.prod sphereMeasure3) := by
      refine ⟨hBM_cont.aestronglyMeasurable, ?_⟩
      unfold HasFiniteIntegral
      have heq : (∫⁻ q : Vec3 × UnitSphere3,
          ‖collisionKernelB v q.1 (WithLp.ofLp q.2.1) * unitMaxwellian q.1‖ₑ ∂(volume.prod sphereMeasure3)) =
          ∫⁻ x : Vec3, ENNReal.ofReal (Real.pi * norm3 (sub3 v x) * unitMaxwellian x) ∂volume := by
        rw [lintegral_prod _ hBM_cont.measurable.enorm.aemeasurable]
        have h1' := carleman_exchange_lintegral v (g := fun _ => (1 : ENNReal)) measurable_const
        simp only [mul_one] at h1'
        rw [← h1']
        refine lintegral_congr fun x => lintegral_congr fun ω => Real.enorm_eq_ofReal (hBM_nn' (x, ω))
      rw [heq]
      have hIntCF : Integrable (fun x : Vec3 => Real.pi * norm3 (sub3 v x) * unitMaxwellian x) volume :=
        ((integrable_norm3_sub_mul_unitMaxwellian v).const_mul Real.pi).congr (ae_of_all _ fun _ => by ring)
      rw [← ofReal_integral_eq_lintegral_ofReal hIntCF
        (ae_of_all _ fun x => mul_nonneg (mul_nonneg Real.pi_pos.le (Real.sqrt_nonneg _))
          (unitMaxwellian_nonneg_cci x))]
      exact ENNReal.ofReal_lt_top
    have hBM_int_eq : (∫ q : Vec3 × UnitSphere3,
        collisionKernelB v q.1 (WithLp.ofLp q.2.1) * unitMaxwellian q.1 ∂(volume.prod sphereMeasure3)) =
        collisionFreq v := by
      rw [integral_prod _ hIntBM_prod, collisionFreq_eq_integral v]
      refine integral_congr_ae (ae_of_all _ fun vStar => ?_)
      change (∫ ω : UnitSphere3, collisionKernelB v vStar (WithLp.ofLp ω.1) * unitMaxwellian vStar
        ∂sphereMeasure3) = Real.pi * norm3 (sub3 v vStar) * unitMaxwellian vStar
      rw [integral_mul_const]
      change (∫ ω : UnitSphere3, max 0 (dot3 (sub3 v vStar) (WithLp.ofLp ω.1)) ∂sphereMeasure3) *
        unitMaxwellian vStar = Real.pi * norm3 (sub3 v vStar) * unitMaxwellian vStar
      rw [sphere_pos_dot_integral]
    have hIntDiff_v : Integrable (fun q : Vec3 × UnitSphere3 =>
        collisionKernelB v q.1 (WithLp.ofLp q.2.1) * unitMaxwellian q.1 *
          (h (postCollisionV v q.1 (WithLp.ofLp q.2.1)) +
           h (postCollisionVStar v q.1 (WithLp.ofLp q.2.1)) - h q.1)) (volume.prod sphereMeasure3) := by
      have hv'c : Continuous (fun q : Vec3 × UnitSphere3 => postCollisionV v q.1 (WithLp.ofLp q.2.1)) := by
        have hω : Continuous (fun q : Vec3 × UnitSphere3 => (WithLp.ofLp q.2.1 : Vec3)) :=
          (PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_subtype_val.comp continuous_snd)
        have hsub : Continuous (fun q : Vec3 × UnitSphere3 => sub3 v q.1) :=
          continuous_pi fun i => continuous_const.sub ((continuous_apply i).comp continuous_fst)
        have hdot : Continuous (fun q : Vec3 × UnitSphere3 => dot3 (sub3 v q.1) (WithLp.ofLp q.2.1)) :=
          continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hsub).mul ((continuous_apply i).comp hω)
        exact continuous_pi fun i => continuous_const.sub (hdot.mul ((continuous_apply i).comp hω))
      have hvS'c : Continuous (fun q : Vec3 × UnitSphere3 => postCollisionVStar v q.1 (WithLp.ofLp q.2.1)) := by
        have hω : Continuous (fun q : Vec3 × UnitSphere3 => (WithLp.ofLp q.2.1 : Vec3)) :=
          (PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_subtype_val.comp continuous_snd)
        have hsub : Continuous (fun q : Vec3 × UnitSphere3 => sub3 v q.1) :=
          continuous_pi fun i => continuous_const.sub ((continuous_apply i).comp continuous_fst)
        have hdot : Continuous (fun q : Vec3 × UnitSphere3 => dot3 (sub3 v q.1) (WithLp.ofLp q.2.1)) :=
          continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hsub).mul ((continuous_apply i).comp hω)
        exact continuous_pi fun i => ((continuous_apply i).comp continuous_fst).add (hdot.mul ((continuous_apply i).comp hω))
      have hp1 : Integrable (fun q : Vec3 × UnitSphere3 =>
          collisionKernelB v q.1 (WithLp.ofLp q.2.1) * unitMaxwellian q.1 *
            h (postCollisionV v q.1 (WithLp.ofLp q.2.1))) (volume.prod sphereMeasure3) := by
        refine ⟨(hBM_cont.measurable.mul (hMeas.comp hv'c.measurable)).aestronglyMeasurable, ?_⟩
        unfold HasFiniteIntegral
        have hm1 : Measurable (fun q : Vec3 × UnitSphere3 =>
            ‖collisionKernelB v q.1 (WithLp.ofLp q.2.1) * unitMaxwellian q.1 *
              h (postCollisionV v q.1 (WithLp.ofLp q.2.1))‖ₑ) :=
          (hBM_cont.measurable.mul (hMeas.comp hv'c.measurable)).enorm
        rw [lintegral_prod _ hm1.aemeasurable]
        have heq : (∫⁻ vStar : Vec3, ∫⁻ ω : UnitSphere3,
            ‖collisionKernelB v vStar (WithLp.ofLp ω.1) * unitMaxwellian vStar *
              h (postCollisionV v vStar (WithLp.ofLp ω.1))‖ₑ ∂sphereMeasure3 ∂volume) =
            ∫⁻ vStar : Vec3, ∫⁻ ω : UnitSphere3,
              ENNReal.ofReal (collisionKernelB v vStar (WithLp.ofLp ω.1) * unitMaxwellian vStar *
                |h (postCollisionV v vStar (WithLp.ofLp ω.1))|) ∂sphereMeasure3 ∂volume :=
          lintegral_congr fun vStar => lintegral_congr fun ω => by
            rw [Real.enorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (hBM_nn' (vStar, ω))]
        rw [heq]; exact hvG
      have hp2 : Integrable (fun q : Vec3 × UnitSphere3 =>
          collisionKernelB v q.1 (WithLp.ofLp q.2.1) * unitMaxwellian q.1 *
            h (postCollisionVStar v q.1 (WithLp.ofLp q.2.1))) (volume.prod sphereMeasure3) := by
        refine ⟨(hBM_cont.measurable.mul (hMeas.comp hvS'c.measurable)).aestronglyMeasurable, ?_⟩
        unfold HasFiniteIntegral
        have hm2 : Measurable (fun q : Vec3 × UnitSphere3 =>
            ‖collisionKernelB v q.1 (WithLp.ofLp q.2.1) * unitMaxwellian q.1 *
              h (postCollisionVStar v q.1 (WithLp.ofLp q.2.1))‖ₑ) :=
          (hBM_cont.measurable.mul (hMeas.comp hvS'c.measurable)).enorm
        rw [lintegral_prod _ hm2.aemeasurable]
        have heq : (∫⁻ vStar : Vec3, ∫⁻ ω : UnitSphere3,
            ‖collisionKernelB v vStar (WithLp.ofLp ω.1) * unitMaxwellian vStar *
              h (postCollisionVStar v vStar (WithLp.ofLp ω.1))‖ₑ ∂sphereMeasure3 ∂volume) =
            ∫⁻ vStar : Vec3, ∫⁻ ω : UnitSphere3,
              ENNReal.ofReal (collisionKernelB v vStar (WithLp.ofLp ω.1) * unitMaxwellian vStar *
                |h (postCollisionV v vStar (WithLp.ofLp ω.1))|) ∂sphereMeasure3 ∂volume := by
          refine lintegral_congr fun vStar => ?_
          have hsym := carleman_gain_symm_lintegral v vStar
            (g := fun x => ENNReal.ofReal |h x|) hAbsMeas.ennreal_ofReal
          have hf1 : (∫⁻ ω : UnitSphere3,
              ‖collisionKernelB v vStar (WithLp.ofLp ω.1) * unitMaxwellian vStar *
                h (postCollisionVStar v vStar (WithLp.ofLp ω.1))‖ₑ ∂sphereMeasure3) =
              ENNReal.ofReal (unitMaxwellian vStar) *
                ∫⁻ ω : UnitSphere3, ENNReal.ofReal (collisionKernelB v vStar (WithLp.ofLp ω.1)) *
                  ENNReal.ofReal |h (postCollisionVStar v vStar (WithLp.ofLp ω.1))| ∂sphereMeasure3 := by
            rw [← lintegral_const_mul _ (by
              have hω : Continuous (fun ω : UnitSphere3 => (WithLp.ofLp ω.1 : Vec3)) :=
                (PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).comp continuous_subtype_val
              have hdot : Continuous (fun ω : UnitSphere3 => dot3 (sub3 v vStar) (WithLp.ofLp ω.1)) :=
                continuous_finsetSum _ fun i _ => continuous_const.mul ((continuous_apply i).comp hω)
              have hvS' : Continuous (fun ω : UnitSphere3 => postCollisionVStar v vStar (WithLp.ofLp ω.1)) :=
                continuous_pi fun i => continuous_const.add (hdot.mul ((continuous_apply i).comp hω))
              exact (continuous_const.max hdot).measurable.ennreal_ofReal.mul
                (hAbsMeas.ennreal_ofReal.comp hvS'.measurable))]
            refine lintegral_congr fun ω => ?_
            rw [Real.enorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (hBM_nn' (vStar, ω)),
              ← ENNReal.ofReal_mul (collisionKernelB_nonneg _ _ _),
              ← ENNReal.ofReal_mul (unitMaxwellian_nonneg_cci vStar)]
            congr 1; ring
          have hf2 : (∫⁻ ω : UnitSphere3,
              ENNReal.ofReal (collisionKernelB v vStar (WithLp.ofLp ω.1) * unitMaxwellian vStar *
                |h (postCollisionV v vStar (WithLp.ofLp ω.1))|) ∂sphereMeasure3) =
              ENNReal.ofReal (unitMaxwellian vStar) *
                ∫⁻ ω : UnitSphere3, ENNReal.ofReal (collisionKernelB v vStar (WithLp.ofLp ω.1)) *
                  ENNReal.ofReal |h (postCollisionV v vStar (WithLp.ofLp ω.1))| ∂sphereMeasure3 := by
            rw [← lintegral_const_mul _ (by
              have hω : Continuous (fun ω : UnitSphere3 => (WithLp.ofLp ω.1 : Vec3)) :=
                (PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).comp continuous_subtype_val
              have hdot : Continuous (fun ω : UnitSphere3 => dot3 (sub3 v vStar) (WithLp.ofLp ω.1)) :=
                continuous_finsetSum _ fun i _ => continuous_const.mul ((continuous_apply i).comp hω)
              have hv' : Continuous (fun ω : UnitSphere3 => postCollisionV v vStar (WithLp.ofLp ω.1)) :=
                continuous_pi fun i => continuous_const.sub (hdot.mul ((continuous_apply i).comp hω))
              exact (continuous_const.max hdot).measurable.ennreal_ofReal.mul
                (hAbsMeas.ennreal_ofReal.comp hv'.measurable))]
            refine lintegral_congr fun ω => ?_
            rw [← ENNReal.ofReal_mul (collisionKernelB_nonneg _ _ _),
              ← ENNReal.ofReal_mul (unitMaxwellian_nonneg_cci vStar)]
            congr 1; ring
          rw [hf1, hf2, hsym]
        rw [heq]; exact hvG
      have hp3 : Integrable (fun q : Vec3 × UnitSphere3 =>
          collisionKernelB v q.1 (WithLp.ofLp q.2.1) * unitMaxwellian q.1 * h q.1)
          (volume.prod sphereMeasure3) := by
        refine ⟨(hBM_cont.measurable.mul (hMeas.comp measurable_fst)).aestronglyMeasurable, ?_⟩
        unfold HasFiniteIntegral
        have hm3 : Measurable (fun q : Vec3 × UnitSphere3 =>
            ‖collisionKernelB v q.1 (WithLp.ofLp q.2.1) * unitMaxwellian q.1 * h q.1‖ₑ) :=
          (hBM_cont.measurable.mul (hMeas.comp measurable_fst)).enorm
        rw [lintegral_prod _ hm3.aemeasurable]
        have heq : (∫⁻ vStar : Vec3, ∫⁻ ω : UnitSphere3,
            ‖collisionKernelB v vStar (WithLp.ofLp ω.1) * unitMaxwellian vStar * h vStar‖ₑ
            ∂sphereMeasure3 ∂volume) =
            ∫⁻ vStar : Vec3, ∫⁻ ω : UnitSphere3,
              ENNReal.ofReal (collisionKernelB v vStar (WithLp.ofLp ω.1) * unitMaxwellian vStar * |h vStar|)
              ∂sphereMeasure3 ∂volume :=
          lintegral_congr fun vStar => lintegral_congr fun ω => by
            rw [Real.enorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (hBM_nn' (vStar, ω))]
        rw [heq]; exact hvE
      refine ((hp1.add hp2).sub hp3).congr (ae_of_all _ fun q => ?_)
      change (collisionKernelB v q.1 (WithLp.ofLp q.2.1) * unitMaxwellian q.1 *
          h (postCollisionV v q.1 (WithLp.ofLp q.2.1)) +
        collisionKernelB v q.1 (WithLp.ofLp q.2.1) * unitMaxwellian q.1 *
          h (postCollisionVStar v q.1 (WithLp.ofLp q.2.1))) -
        collisionKernelB v q.1 (WithLp.ofLp q.2.1) * unitMaxwellian q.1 * h q.1 = _
      ring
    have hsplit_v :
        (∫ q : Vec3 × UnitSphere3,
          W (v, q) * h v * (-pairDiff h v q.1 (WithLp.ofLp q.2.1)) ∂(volume.prod sphereMeasure3)) =
        (unitMaxwellian v * h v) *
          (collisionFreq v * h v -
            ∫ q : Vec3 × UnitSphere3,
              collisionKernelB v q.1 (WithLp.ofLp q.2.1) * unitMaxwellian q.1 *
                (h (postCollisionV v q.1 (WithLp.ofLp q.2.1)) +
                 h (postCollisionVStar v q.1 (WithLp.ofLp q.2.1)) - h q.1)
              ∂(volume.prod sphereMeasure3)) := by
      have hrew : (fun q : Vec3 × UnitSphere3 =>
          W (v, q) * h v * (-pairDiff h v q.1 (WithLp.ofLp q.2.1))) =
          fun q => (unitMaxwellian v * h v) *
            (collisionKernelB v q.1 (WithLp.ofLp q.2.1) * unitMaxwellian q.1 * h v -
             collisionKernelB v q.1 (WithLp.ofLp q.2.1) * unitMaxwellian q.1 *
               (h (postCollisionV v q.1 (WithLp.ofLp q.2.1)) +
                h (postCollisionVStar v q.1 (WithLp.ofLp q.2.1)) - h q.1)) := by
        ext q; dsimp only [W]; unfold pairDiff; ring
      rw [hrew, integral_const_mul, integral_sub (hIntBM_prod.mul_const (h v)) hIntDiff_v,
        integral_mul_const, hBM_int_eq]
    rw [hsplit_v]
    have hMpos : 0 < unitMaxwellian v := unitMaxwellian_pos_cci v
    have hFpos : 0 < collisionFreq v := collisionFreq_pos_cci v
    have hMsplit : unitMaxwellian v = (unitMaxwellian v) ^ ((1 : ℝ) / 2) * (unitMaxwellian v) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add hMpos]; norm_num
    have hUh : (unitMaxwellian v) ^ ((1 : ℝ) / 2) * h v = (Real.sqrt (collisionFreq v))⁻¹ * (w : Vec3 → ℝ) v := by
      rw [← hvEq, ← mul_assoc, ← Real.rpow_add hMpos]
      norm_num [hvSw]
    have hIntK1 : (unitMaxwellian v) ^ ((1 : ℝ) / 2) *
        (∫ q : Vec3 × UnitSphere3,
          collisionKernelB v q.1 (WithLp.ofLp q.2.1) * unitMaxwellian q.1 *
            (h (postCollisionV v q.1 (WithLp.ofLp q.2.1)) +
             h (postCollisionVStar v q.1 (WithLp.ofLp q.2.1)) - h q.1)
          ∂(volume.prod sphereMeasure3)) = (K_1 (sqrtInvFreqOp w) : Vec3 → ℝ) v := by
      rw [← hCarl, hK1_eq]
    rw [hvSub, Pi.sub_apply, hvSK]
    have hsqF : collisionFreq v * ((Real.sqrt (collisionFreq v))⁻¹) ^ 2 = 1 := by
      rw [inv_pow, Real.sq_sqrt hFpos.le, mul_inv_cancel₀ hFpos.ne']
    calc (unitMaxwellian v * h v) *
          (collisionFreq v * h v -
            ∫ q : Vec3 × UnitSphere3,
              collisionKernelB v q.1 (WithLp.ofLp q.2.1) * unitMaxwellian q.1 *
                (h (postCollisionV v q.1 (WithLp.ofLp q.2.1)) +
                 h (postCollisionVStar v q.1 (WithLp.ofLp q.2.1)) - h q.1)
              ∂(volume.prod sphereMeasure3))
        = ((unitMaxwellian v) ^ ((1 : ℝ) / 2) * h v) *
          (collisionFreq v * ((unitMaxwellian v) ^ ((1 : ℝ) / 2) * h v) -
            (unitMaxwellian v) ^ ((1 : ℝ) / 2) *
              ∫ q : Vec3 × UnitSphere3,
                collisionKernelB v q.1 (WithLp.ofLp q.2.1) * unitMaxwellian q.1 *
                  (h (postCollisionV v q.1 (WithLp.ofLp q.2.1)) +
                   h (postCollisionVStar v q.1 (WithLp.ofLp q.2.1)) - h q.1)
                ∂(volume.prod sphereMeasure3)) := by
            conv_lhs => rw [hMsplit]
            ring
      _ = ((Real.sqrt (collisionFreq v))⁻¹ * (w : Vec3 → ℝ) v) *
          (collisionFreq v * ((Real.sqrt (collisionFreq v))⁻¹ * (w : Vec3 → ℝ) v) -
            (K_1 (sqrtInvFreqOp w) : Vec3 → ℝ) v) := by rw [hUh, hIntK1]
      _ = (collisionFreq v * ((Real.sqrt (collisionFreq v))⁻¹) ^ 2) * ((w : Vec3 → ℝ) v) ^ 2 -
          (w : Vec3 → ℝ) v * ((Real.sqrt (collisionFreq v))⁻¹ * (K_1 (sqrtInvFreqOp w) : Vec3 → ℝ) v) := by ring
      _ = (w : Vec3 → ℝ) v *
          ((w : Vec3 → ℝ) v - (Real.sqrt (collisionFreq v))⁻¹ * (K_1 (sqrtInvFreqOp w) : Vec3 → ℝ) v) := by
            rw [hsqF]; ring
  refine ⟨hIntDir, ?_⟩
  rw [L2.inner_def, ← hQF', hFub]
  refine integral_congr_ae ?_
  filter_upwards [hInnerEq] with v hv
  rw [hv, RCLike.inner_apply, conj_trivial]
  ring

/-! ### The three facts about `K_1` for Lemma 3.1 -/

/-- Three facts about `K_1` for Lemma 3.1. Let `K_1` and `λ^{-1/2}` be bounded operators on `L²(ℝ³)` with the kernel
`carlemanKernel 1` and the multiplier `λ^{-1/2}`, and let `ψ_1 i = M^{1/2} invBasis i`. Then:
1. `K_1 ψ_1 i = λ ψ_1 i` almost everywhere;
2. `⟨w, w - λ^{-1/2} K_1 λ^{-1/2} w⟩ ≥ 0` for all `w`;
3. if `K_1 u = λ u` and `h` is continuous with `h = M^{-1/2} u` almost everywhere, then `B M M_* (Δh)²` is integrable with
   integral zero. -/
public theorem carleman_three_b1_premises_proof
    (K_1 sqrtInvFreqOp : L2Vec3 →L[ℝ] L2Vec3) (ψ_1 : Fin 5 → L2Vec3)
    (hK1Rep : ∀ f : L2Vec3, (K_1 f : Vec3 → ℝ) =ᵐ[volume]
      fun v => ∫ w : Vec3, carlemanKernel 1 v w * f w)
    (hψ1 : ∀ i : Fin 5, (ψ_1 i : Vec3 → ℝ) =ᵐ[volume]
      fun v => (unitMaxwellian v) ^ ((1 : ℝ) / 2) * invBasis i v)
    (hSqrtInvRep : ∀ f : L2Vec3, (sqrtInvFreqOp f : Vec3 → ℝ) =ᵐ[volume]
      fun v => (Real.sqrt (collisionFreq v))⁻¹ * f v) :
    (∀ i : Fin 5, (K_1 (ψ_1 i) : Vec3 → ℝ) =ᵐ[volume]
      fun v => collisionFreq v * (ψ_1 i : Vec3 → ℝ) v) ∧
    (∀ w : L2Vec3, 0 ≤ inner ℝ w (w - sqrtInvFreqOp (K_1 (sqrtInvFreqOp w)))) ∧
    (∀ u : L2Vec3, ∀ h : Vec3 → ℝ,
      (fun v : Vec3 => ∫ w : Vec3, carlemanKernel 1 v w * u w) =ᵐ[volume]
        (fun v : Vec3 => collisionFreq v * u v) →
      Continuous h →
      (fun v : Vec3 => (unitMaxwellian v) ^ (-(1 : ℝ) / 2) * u v) =ᵐ[volume] h →
      Integrable (collisionDirichletIntegrand h) collisionMeasure3 ∧
      (∫ p, collisionDirichletIntegrand h p ∂collisionMeasure3) = 0) := by
  obtain ⟨c₁, _, hc₁, _, hFreq⟩ := collision_freq_comparable_proof
  refine ⟨?_, ?_, ?_⟩
  · -- 1. hK1Inv: K_1 (ψ_1 i) =ᵐ λ · ψ_1 i
    intro i
    have hInvMeas : Measurable (invBasis i) := by
      have hcont : Continuous (invBasis i) := by
        fin_cases i
        · exact continuous_const
        · exact continuous_apply 0
        · exact continuous_apply 1
        · exact continuous_apply 2
        · unfold invBasis energyMode
          have hns : Continuous (fun v : Vec3 => normSq3 v) := by unfold normSq3 dot3; fun_prop
          fun_prop
      exact hcont.measurable
    have hInvBound : ∀ x : Vec3, |invBasis i x| ≤ 3 * (1 + normSq3 x) := fun x => by
      have hns : 0 ≤ normSq3 x := normSq3_nonneg_cci x
      fin_cases i
      · simp [invBasis]; linarith
      · have h0 : |x 0| ≤ 1 + normSq3 x := by
          have : (x 0) ^ 2 ≤ normSq3 x := by
            unfold normSq3 dot3; simp [Fin.sum_univ_three]
            nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
          nlinarith [sq_nonneg (|x 0| - 1), sq_abs (x 0)]
        simpa [invBasis] using (by linarith : |x 0| ≤ 3 * (1 + normSq3 x))
      · have h1 : |x 1| ≤ 1 + normSq3 x := by
          have : (x 1) ^ 2 ≤ normSq3 x := by
            unfold normSq3 dot3; simp [Fin.sum_univ_three]
            nlinarith [sq_nonneg (x 0), sq_nonneg (x 2)]
          nlinarith [sq_nonneg (|x 1| - 1), sq_abs (x 1)]
        simpa [invBasis] using (by linarith : |x 1| ≤ 3 * (1 + normSq3 x))
      · have h2 : |x 2| ≤ 1 + normSq3 x := by
          have : (x 2) ^ 2 ≤ normSq3 x := by
            unfold normSq3 dot3; simp [Fin.sum_univ_three]
            nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
          nlinarith [sq_nonneg (|x 2| - 1), sq_abs (x 2)]
        simpa [invBasis] using (by linarith : |x 2| ≤ 3 * (1 + normSq3 x))
      · change |Real.sqrt (2 / 3 : ℝ) * (energyMode x + 1)| ≤ 3 * (1 + normSq3 x)
        have hs : Real.sqrt (2 / 3 : ℝ) ≤ 1 := by
          rw [Real.sqrt_le_one]; norm_num
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        have he : energyMode x + 1 = (normSq3 x - 3) / 2 := by unfold energyMode; ring
        rw [he, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have htri : |normSq3 x - 3| ≤ normSq3 x + 3 := by rw [abs_le]; constructor <;> linarith
        nlinarith [abs_nonneg (normSq3 x - 3), Real.sqrt_nonneg (2 / 3 : ℝ)]
    have hPairZero : ∀ v vStar : Vec3, ∀ ω : UnitSphere3,
        pairDiff (invBasis i) v vStar (WithLp.ofLp ω.1) = 0 := fun v vStar ω => by
      have hinv := elastic_collision_invariants_proof v vStar (WithLp.ofLp ω.1) (normSq3_unitSphere ω)
      unfold pairDiff
      fin_cases i
      · simp [invBasis]
      · have h0 := congrFun hinv.1 0
        change postCollisionV v vStar (WithLp.ofLp ω.1) 0 + postCollisionVStar v vStar (WithLp.ofLp ω.1) 0 -
          v 0 - vStar 0 = 0
        simp only [add3] at h0; linarith
      · have h1 := congrFun hinv.1 1
        change postCollisionV v vStar (WithLp.ofLp ω.1) 1 + postCollisionVStar v vStar (WithLp.ofLp ω.1) 1 -
          v 1 - vStar 1 = 0
        simp only [add3] at h1; linarith
      · have h2 := congrFun hinv.1 2
        change postCollisionV v vStar (WithLp.ofLp ω.1) 2 + postCollisionVStar v vStar (WithLp.ofLp ω.1) 2 -
          v 2 - vStar 2 = 0
        simp only [add3] at h2; linarith
      · have he := hinv.2.1
        change Real.sqrt (2 / 3 : ℝ) * (energyMode (postCollisionV v vStar (WithLp.ofLp ω.1)) + 1) +
          Real.sqrt (2 / 3 : ℝ) * (energyMode (postCollisionVStar v vStar (WithLp.ofLp ω.1)) + 1) -
          Real.sqrt (2 / 3 : ℝ) * (energyMode v + 1) -
          Real.sqrt (2 / 3 : ℝ) * (energyMode vStar + 1) = 0
        unfold energyMode
        linear_combination (Real.sqrt (2 / 3 : ℝ) / 2) * he
    have hFinPoly : ∀ v : Vec3,
        (∫⁻ vStar : Vec3, ∫⁻ ω : UnitSphere3,
          ENNReal.ofReal (collisionKernelB v vStar (WithLp.ofLp ω.1) * unitMaxwellian vStar *
            (3 * (1 + normSq3 v + normSq3 vStar))) ∂sphereMeasure3 ∂volume) < ⊤ := by
      intro v
      have h1 :
          (∫⁻ vStar : Vec3, ∫⁻ ω : UnitSphere3,
            ENNReal.ofReal (collisionKernelB v vStar (WithLp.ofLp ω.1) * unitMaxwellian vStar *
              (3 * (1 + normSq3 v + normSq3 vStar))) ∂sphereMeasure3 ∂volume) =
          ∫⁻ w : Vec3, ENNReal.ofReal (Real.pi * norm3 (sub3 v w) * unitMaxwellian w *
            (3 * (1 + normSq3 v + normSq3 w))) ∂volume := by
        have h := carleman_exchange_lintegral v
          (g := fun w => ENNReal.ofReal (3 * (1 + normSq3 v + normSq3 w)))
          (by unfold normSq3 dot3; fun_prop)
        have hL : (∫⁻ vStar : Vec3, ∫⁻ ω : UnitSphere3,
            ENNReal.ofReal (collisionKernelB v vStar (WithLp.ofLp ω.1) * unitMaxwellian vStar *
              (3 * (1 + normSq3 v + normSq3 vStar))) ∂sphereMeasure3 ∂volume) =
            ∫⁻ vStar : Vec3, ∫⁻ ω : UnitSphere3,
              ENNReal.ofReal (collisionKernelB v vStar (WithLp.ofLp ω.1) * unitMaxwellian vStar) *
                ENNReal.ofReal (3 * (1 + normSq3 v + normSq3 vStar)) ∂sphereMeasure3 ∂volume :=
          lintegral_congr fun vStar => lintegral_congr fun ω =>
            ENNReal.ofReal_mul (mul_nonneg (le_max_left 0 _) (unitMaxwellian_nonneg_cci vStar))
        have hR : (∫⁻ w : Vec3, ENNReal.ofReal (Real.pi * norm3 (sub3 v w) * unitMaxwellian w *
            (3 * (1 + normSq3 v + normSq3 w))) ∂volume) =
            ∫⁻ w : Vec3, ENNReal.ofReal (Real.pi * norm3 (sub3 v w) * unitMaxwellian w) *
              ENNReal.ofReal (3 * (1 + normSq3 v + normSq3 w)) ∂volume :=
          lintegral_congr fun w =>
            ENNReal.ofReal_mul (mul_nonneg (mul_nonneg Real.pi_pos.le (Real.sqrt_nonneg _))
              (unitMaxwellian_nonneg_cci w))
        rw [hL, hR, h]
      rw [h1]
      have hInt : Integrable (fun w : Vec3 => Real.pi * norm3 (sub3 v w) * unitMaxwellian w *
          (3 * (1 + normSq3 v + normSq3 w))) volume := by
        have hdom : Integrable (fun w : Vec3 =>
            (Real.pi * 3 * (norm3 v + 1 + 8) * (1 + normSq3 v + 8) *
              (2 * Real.pi) ^ (-(3 : ℝ) / 2)) * Real.exp (-(normSq3 w) / 4)) volume :=
          integrable_exp_neg_normSq3_div_four.const_mul
            (Real.pi * 3 * (norm3 v + 1 + 8) * (1 + normSq3 v + 8) * (2 * Real.pi) ^ (-(3 : ℝ) / 2))
        have hcont : Continuous (fun w : Vec3 => Real.pi * norm3 (sub3 v w) * unitMaxwellian w *
            (3 * (1 + normSq3 v + normSq3 w))) := by
          have hsub : Continuous (fun w : Vec3 => sub3 v w) :=
            continuous_pi fun j => continuous_const.sub (continuous_apply j)
          have hns : Continuous (fun w : Vec3 => normSq3 w) := by unfold normSq3 dot3; fun_prop
          exact (((continuous_const.mul (Real.continuous_sqrt.comp (hns.comp hsub))).mul
            (continuous_const.mul (Real.continuous_exp.comp ((hns.neg).div_const 2)))).mul
            (continuous_const.mul (continuous_const.add hns)))
        refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun w => ?_)
        have hvnn := normSq3_nonneg_cci v
        have hwnn := normSq3_nonneg_cci w
        have hnn_all : 0 ≤ Real.pi * norm3 (sub3 v w) * unitMaxwellian w *
            (3 * (1 + normSq3 v + normSq3 w)) :=
          mul_nonneg (mul_nonneg (mul_nonneg Real.pi_pos.le (norm3_nonneg_cci _))
            (unitMaxwellian_nonneg_cci w)) (by linarith)
        rw [Real.norm_of_nonneg hnn_all]
        have htri : norm3 (sub3 v w) ≤ norm3 v + norm3 w := by
          have h1' : norm3 (sub3 v w) = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin 3)) - WithLp.toLp 2 w‖ := by
            rw [← norm_toLp_eq_norm3]; rfl
          rw [h1', ← norm_toLp_eq_norm3 v, ← norm_toLp_eq_norm3 w]; exact norm_sub_le _ _
        have hnw : norm3 w ≤ 1 + normSq3 w := by
          nlinarith [norm3_sq_cci w, Real.sqrt_nonneg (normSq3 w), sq_nonneg (norm3 w - 1)]
        have hexp8 : normSq3 w * Real.exp (-(normSq3 w) / 8) ≤ 8 := by
          have h1' := Real.add_one_le_exp (normSq3 w / 8)
          have h3 : Real.exp (-(normSq3 w) / 8) = (Real.exp (normSq3 w / 8))⁻¹ := by
            rw [← Real.exp_neg]; congr 1; ring
          rw [h3, mul_inv_le_iff₀ (Real.exp_pos _)]; linarith
        have hexp8_le1 : Real.exp (-(normSq3 w) / 8) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith)
        have hexp_split : Real.exp (-(normSq3 w) / 2) =
            Real.exp (-(normSq3 w) / 8) * Real.exp (-(normSq3 w) / 8) * Real.exp (-(normSq3 w) / 4) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        have hA : norm3 (sub3 v w) * Real.exp (-(normSq3 w) / 8) ≤ norm3 v + 1 + 8 := by
          calc norm3 (sub3 v w) * Real.exp (-(normSq3 w) / 8)
              ≤ (norm3 v + 1 + normSq3 w) * Real.exp (-(normSq3 w) / 8) :=
                mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
            _ = (norm3 v + 1) * Real.exp (-(normSq3 w) / 8) + normSq3 w * Real.exp (-(normSq3 w) / 8) := by ring
            _ ≤ (norm3 v + 1) * 1 + 8 := add_le_add
                (mul_le_mul_of_nonneg_left hexp8_le1 (by linarith [norm3_nonneg_cci v])) hexp8
            _ = norm3 v + 1 + 8 := by ring
        have hB : (1 + normSq3 v + normSq3 w) * Real.exp (-(normSq3 w) / 8) ≤ 1 + normSq3 v + 8 := by
          calc (1 + normSq3 v + normSq3 w) * Real.exp (-(normSq3 w) / 8)
              = (1 + normSq3 v) * Real.exp (-(normSq3 w) / 8) + normSq3 w * Real.exp (-(normSq3 w) / 8) := by ring
            _ ≤ (1 + normSq3 v) * 1 + 8 := add_le_add
                (mul_le_mul_of_nonneg_left hexp8_le1 (by linarith)) hexp8
            _ = 1 + normSq3 v + 8 := by ring
        have hAB : (norm3 (sub3 v w) * Real.exp (-(normSq3 w) / 8)) *
            ((1 + normSq3 v + normSq3 w) * Real.exp (-(normSq3 w) / 8)) ≤
            (norm3 v + 1 + 8) * (1 + normSq3 v + 8) :=
          mul_le_mul hA hB (mul_nonneg (by linarith) (Real.exp_pos _).le)
            (by linarith [norm3_nonneg_cci v])
        unfold unitMaxwellian
        rw [hexp_split]
        have hC : 0 ≤ Real.pi * 3 * (2 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (-(normSq3 w) / 4) := by positivity
        have hmul := mul_le_mul_of_nonneg_left hAB hC
        have hEqL : Real.pi * norm3 (sub3 v w) *
              ((2 * Real.pi) ^ (-(3 : ℝ) / 2) *
                (Real.exp (-(normSq3 w) / 8) * Real.exp (-(normSq3 w) / 8) * Real.exp (-(normSq3 w) / 4))) *
              (3 * (1 + normSq3 v + normSq3 w)) =
            (Real.pi * 3 * (2 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (-(normSq3 w) / 4)) *
              ((norm3 (sub3 v w) * Real.exp (-(normSq3 w) / 8)) *
                ((1 + normSq3 v + normSq3 w) * Real.exp (-(normSq3 w) / 8))) := by ring
        have hEqR : (Real.pi * 3 * (norm3 v + 1 + 8) * (1 + normSq3 v + 8) *
              (2 * Real.pi) ^ (-(3 : ℝ) / 2)) * Real.exp (-(normSq3 w) / 4) =
            (Real.pi * 3 * (2 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (-(normSq3 w) / 4)) *
              ((norm3 v + 1 + 8) * (1 + normSq3 v + 8)) := by ring
        linarith
      rw [← ofReal_integral_eq_lintegral_ofReal hInt
        (ae_of_all _ fun w => mul_nonneg (mul_nonneg (mul_nonneg Real.pi_pos.le (norm3_nonneg_cci _))
          (unitMaxwellian_nonneg_cci w)) (by linarith [normSq3_nonneg_cci v, normSq3_nonneg_cci w]))]
      exact ENNReal.ofReal_lt_top
    filter_upwards [hK1Rep (ψ_1 i), hψ1 i] with v hvK hvψ
    rw [hvK, hvψ]
    have hEqInt : (∫ w : Vec3, carlemanKernel 1 v w * (ψ_1 i : Vec3 → ℝ) w) =
        ∫ w : Vec3, carlemanKernel 1 v w * ((unitMaxwellian w) ^ ((1 : ℝ) / 2) * invBasis i w) :=
      integral_congr_ae (by filter_upwards [hψ1 i] with w hw; rw [hw])
    rw [hEqInt]
    have hFinG : (∫⁻ vStar : Vec3, ∫⁻ ω : UnitSphere3,
        ENNReal.ofReal (collisionKernelB v vStar (WithLp.ofLp ω.1) * unitMaxwellian vStar *
          |invBasis i (postCollisionV v vStar (WithLp.ofLp ω.1))|) ∂sphereMeasure3 ∂volume) < ⊤ := by
      refine lt_of_le_of_lt (lintegral_mono fun vStar => lintegral_mono fun ω => ?_) (hFinPoly v)
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_
        (mul_nonneg (le_max_left 0 _) (unitMaxwellian_nonneg_cci vStar)))
      have hen := (elastic_collision_invariants_proof v vStar (WithLp.ofLp ω.1) (normSq3_unitSphere ω)).2.1
      have hle : normSq3 (postCollisionV v vStar (WithLp.ofLp ω.1)) ≤ normSq3 v + normSq3 vStar := by
        linarith [normSq3_nonneg_cci (postCollisionVStar v vStar (WithLp.ofLp ω.1))]
      linarith [hInvBound (postCollisionV v vStar (WithLp.ofLp ω.1))]
    have hFinE : (∫⁻ vStar : Vec3, ∫⁻ ω : UnitSphere3,
        ENNReal.ofReal (collisionKernelB v vStar (WithLp.ofLp ω.1) * unitMaxwellian vStar *
          |invBasis i vStar|) ∂sphereMeasure3 ∂volume) < ⊤ := by
      refine lt_of_le_of_lt (lintegral_mono fun vStar => lintegral_mono fun ω => ?_) (hFinPoly v)
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_
        (mul_nonneg (le_max_left 0 _) (unitMaxwellian_nonneg_cci vStar)))
      linarith [hInvBound vStar, normSq3_nonneg_cci v]
    rw [carleman_pointwise_identity_of_lintegral_lt_top 1 v (invBasis i) hInvMeas hFinG hFinE]
    have hconst : (∫ p : Vec3 × UnitSphere3,
        collisionKernelB v p.1 (WithLp.ofLp p.2.1) * unitMaxwellian p.1 *
          (invBasis i (postCollisionV v p.1 (WithLp.ofLp p.2.1)) +
           invBasis i (postCollisionVStar v p.1 (WithLp.ofLp p.2.1)) - invBasis i p.1)
        ∂(volume.prod sphereMeasure3)) =
        collisionFreq v * invBasis i v := by
      have hrew : (fun p : Vec3 × UnitSphere3 =>
          collisionKernelB v p.1 (WithLp.ofLp p.2.1) * unitMaxwellian p.1 *
            (invBasis i (postCollisionV v p.1 (WithLp.ofLp p.2.1)) +
             invBasis i (postCollisionVStar v p.1 (WithLp.ofLp p.2.1)) - invBasis i p.1)) =
          fun p => collisionKernelB v p.1 (WithLp.ofLp p.2.1) * unitMaxwellian p.1 * invBasis i v := by
        ext ⟨vStar, ω⟩
        have h0 := hPairZero v vStar ω
        unfold pairDiff at h0; congr 1; linarith
      rw [hrew, integral_mul_const]
      have hIntBM : Integrable (fun q : Vec3 × UnitSphere3 =>
          collisionKernelB v q.1 (WithLp.ofLp q.2.1) * unitMaxwellian q.1) (volume.prod sphereMeasure3) := by
        have hcont : Continuous (fun q : Vec3 × UnitSphere3 =>
            collisionKernelB v q.1 (WithLp.ofLp q.2.1) * unitMaxwellian q.1) := by
          have hω : Continuous (fun q : Vec3 × UnitSphere3 => (WithLp.ofLp q.2.1 : Vec3)) :=
            (PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_subtype_val.comp continuous_snd)
          have hsub : Continuous (fun q : Vec3 × UnitSphere3 => sub3 v q.1) :=
            continuous_pi fun j => continuous_const.sub ((continuous_apply j).comp continuous_fst)
          have hdot : Continuous (fun q : Vec3 × UnitSphere3 => dot3 (sub3 v q.1) (WithLp.ofLp q.2.1)) :=
            continuous_finsetSum _ fun j _ => ((continuous_apply j).comp hsub).mul ((continuous_apply j).comp hω)
          have hM : Continuous (fun q : Vec3 × UnitSphere3 => unitMaxwellian q.1) := by
            have hns : Continuous (fun x : Vec3 => normSq3 x) := by unfold normSq3 dot3; fun_prop
            exact (continuous_const.mul (Real.continuous_exp.comp ((hns.neg).div_const 2))).comp continuous_fst
          exact (continuous_const.max hdot).mul hM
        refine ⟨hcont.aestronglyMeasurable, ?_⟩
        unfold HasFiniteIntegral
        rw [lintegral_prod _ hcont.measurable.enorm.aemeasurable]
        refine lt_of_le_of_lt (lintegral_mono fun vStar => lintegral_mono fun ω => ?_) (hFinPoly v)
        change ‖collisionKernelB v vStar (WithLp.ofLp ω.1) * unitMaxwellian vStar‖ₑ ≤ _
        rw [Real.enorm_eq_ofReal (mul_nonneg (collisionKernelB_nonneg _ _ _) (unitMaxwellian_nonneg_cci vStar))]
        refine ENNReal.ofReal_le_ofReal ?_
        have hge : 1 ≤ 3 * (1 + normSq3 v + normSq3 vStar) := by
          linarith [normSq3_nonneg_cci v, normSq3_nonneg_cci vStar]
        nlinarith [mul_nonneg (collisionKernelB_nonneg v vStar (WithLp.ofLp ω.1))
          (unitMaxwellian_nonneg_cci vStar)]
      rw [integral_prod _ hIntBM, collisionFreq_eq_integral v]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun vStar => ?_)
      change (∫ ω : UnitSphere3, collisionKernelB v vStar (WithLp.ofLp ω.1) * unitMaxwellian vStar
        ∂sphereMeasure3) = Real.pi * norm3 (sub3 v vStar) * unitMaxwellian vStar
      rw [integral_mul_const]
      change (∫ ω : UnitSphere3, max 0 (dot3 (sub3 v vStar) (WithLp.ofLp ω.1)) ∂sphereMeasure3) *
        unitMaxwellian vStar = Real.pi * norm3 (sub3 v vStar) * unitMaxwellian vStar
      rw [sphere_pos_dot_integral]
    rw [hconst]; ring
  · -- 2. hPosForm: 0 ≤ inner ℝ w (w - sqrtInvFreqOp (K_1 (sqrtInvFreqOp w)))
    intro w
    have hMmeas : Measurable (fun v : Vec3 => (unitMaxwellian v) ^ (-(1 : ℝ) / 2)) := by
      have hns : Continuous (fun x : Vec3 => normSq3 x) := by unfold normSq3 dot3; fun_prop
      have hM : Continuous unitMaxwellian :=
        continuous_const.mul (Real.continuous_exp.comp ((hns.neg).div_const 2))
      exact hM.measurable.pow_const _
    have hAEM : AEMeasurable (fun v : Vec3 =>
        (unitMaxwellian v) ^ (-(1 : ℝ) / 2) * (sqrtInvFreqOp w : Vec3 → ℝ) v) volume :=
      hMmeas.aemeasurable.mul (Lp.aestronglyMeasurable (sqrtInvFreqOp w)).aemeasurable
    let h := hAEM.mk _
    have hId := (carleman_dirichlet_form_identity_proof K_1 sqrtInvFreqOp hK1Rep hSqrtInvRep
      w h hAEM.measurable_mk hAEM.ae_eq_mk).2
    rw [hId]
    refine mul_nonneg (by norm_num) (integral_nonneg fun p => ?_)
    unfold collisionDirichletIntegrand
    exact mul_nonneg (mul_nonneg (mul_nonneg (le_max_left 0 _) (unitMaxwellian_nonneg_cci p.1))
      (unitMaxwellian_nonneg_cci p.2.1)) (sq_nonneg _)
  · -- 3. hColZero: for a null vector u with continuous h = M^{-1/2} u the Dirichlet integrand is integrable with integral 0
    intro u h hNull hCont hEqU
    have hFreqU : (fun v : Vec3 => collisionFreq v * (u : Vec3 → ℝ) v) =ᵐ[volume] (K_1 u : Vec3 → ℝ) := by
      filter_upwards [hNull, hK1Rep u] with v hv1 hv2
      rw [hv2, hv1]
    have hMemW : MemLp (fun v : Vec3 => Real.sqrt (collisionFreq v) * (u : Vec3 → ℝ) v) 2 volume := by
      have hBound : MemLp (fun v : Vec3 => (Real.sqrt c₁)⁻¹ * |(K_1 u : Vec3 → ℝ) v|) 2 volume :=
        (Lp.memLp (K_1 u)).norm.const_mul _
      refine hBound.mono' (measurable_collisionFreq_cci.sqrt.aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable u)) ?_
      filter_upwards [hFreqU] with v hv
      have hge : c₁ ≤ collisionFreq v := by
        have hw : 1 ≤ weightM v := by
          unfold weightM; rw [Real.le_sqrt (by norm_num) (by linarith [normSq3_nonneg_cci v])]
          linarith [normSq3_nonneg_cci v]
        nlinarith [(hFreq v).1]
      have hsqrt_ge : Real.sqrt c₁ ≤ Real.sqrt (collisionFreq v) := Real.sqrt_le_sqrt hge
      have hFpos : 0 < collisionFreq v := collisionFreq_pos_cci v
      rw [Real.norm_eq_abs, ← hv, abs_mul, abs_mul,
        abs_of_pos (Real.sqrt_pos.mpr hFpos), abs_of_pos hFpos]
      have h1 : Real.sqrt (collisionFreq v) ≤ (Real.sqrt c₁)⁻¹ * collisionFreq v := by
        rw [inv_mul_eq_div, le_div_iff₀ (Real.sqrt_pos.mpr hc₁)]
        have hsq : Real.sqrt (collisionFreq v) * Real.sqrt (collisionFreq v) = collisionFreq v :=
          Real.mul_self_sqrt hFpos.le
        nlinarith [Real.sqrt_pos.mpr hFpos]
      have h2 := mul_le_mul_of_nonneg_right h1 (abs_nonneg ((u : Vec3 → ℝ) v))
      linarith
    let w : L2Vec3 := hMemW.toLp _
    have hSwEqU : sqrtInvFreqOp w = u := by
      apply Lp.ext
      filter_upwards [hSqrtInvRep w, hMemW.coeFn_toLp] with v hv1 hv2
      rw [hv1, hv2, ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr (collisionFreq_pos_cci v)).ne', one_mul]
    have hEqW : (fun v : Vec3 => (unitMaxwellian v) ^ (-(1 : ℝ) / 2) * (sqrtInvFreqOp w : Vec3 → ℝ) v) =ᵐ[volume] h := by
      rw [hSwEqU]; exact hEqU
    obtain ⟨hIntDir, hId⟩ :=
      carleman_dirichlet_form_identity_proof K_1 sqrtInvFreqOp hK1Rep hSqrtInvRep w h hCont.measurable hEqW
    have hZero : w - sqrtInvFreqOp (K_1 (sqrtInvFreqOp w)) = 0 := by
      rw [sub_eq_zero, hSwEqU]
      apply Lp.ext
      filter_upwards [hMemW.coeFn_toLp, hSqrtInvRep (K_1 u), hFreqU] with v hv1 hv2 hv3
      rw [hv1, hv2, ← hv3]
      have hFpos : 0 < collisionFreq v := collisionFreq_pos_cci v
      have hsq : (Real.sqrt (collisionFreq v))⁻¹ * collisionFreq v = Real.sqrt (collisionFreq v) := by
        rw [inv_mul_eq_div, div_eq_iff (Real.sqrt_pos.mpr hFpos).ne', Real.mul_self_sqrt hFpos.le]
      rw [← mul_assoc, hsq]
    rw [hZero, inner_zero_right] at hId
    exact ⟨hIntDir, by linarith⟩

/-- The bilinear form of `I - λ^{-1/2} K_1 λ^{-1/2}` (Lemma 3.1). Let `K_1` and `λ^{-1/2}` be symmetric, let `w₁, w₂ ∈ L²(ℝ³)`,
and let `h₁, h₂` be measurable with `h_i = M^{-1/2} λ^{-1/2} w_i` almost everywhere. Then
`B M(v) M(v_*) (pairDiff h₁)(pairDiff h₂)` is integrable on `collisionMeasure3`, and
`⟨w₁, w₂ - λ^{-1/2} K_1 λ^{-1/2} w₂⟩ = (1/4) ∫ B M(v) M(v_*) (pairDiff h₁)(pairDiff h₂) ∂collisionMeasure3`. -/
public theorem carleman_mixed_dirichlet_form_identity_proof
    (K_1 sqrtInvFreqOp : L2Vec3 →L[ℝ] L2Vec3)
    (hK1Rep : ∀ f : L2Vec3, (K_1 f : Vec3 → ℝ) =ᵐ[volume]
      fun v => ∫ w : Vec3, carlemanKernel 1 v w * f w)
    (hK1Symm : ∀ f g : L2Vec3, inner ℝ (K_1 f) g = inner ℝ f (K_1 g))
    (hSqrtInvRep : ∀ f : L2Vec3, (sqrtInvFreqOp f : Vec3 → ℝ) =ᵐ[volume]
      fun v => (Real.sqrt (collisionFreq v))⁻¹ * f v)
    (hSqrtInvSymm : ∀ f g : L2Vec3, inner ℝ (sqrtInvFreqOp f) g = inner ℝ f (sqrtInvFreqOp g))
    (w₁ w₂ : L2Vec3) (h₁ h₂ : Vec3 → ℝ) (hMeas₁ : Measurable h₁) (hMeas₂ : Measurable h₂)
    (hEq₁ : (fun v : Vec3 => (unitMaxwellian v) ^ (-(1 : ℝ) / 2) * (sqrtInvFreqOp w₁ : Vec3 → ℝ) v) =ᵐ[volume] h₁)
    (hEq₂ : (fun v : Vec3 => (unitMaxwellian v) ^ (-(1 : ℝ) / 2) * (sqrtInvFreqOp w₂ : Vec3 → ℝ) v) =ᵐ[volume] h₂) :
    Integrable (fun p : Vec3 × Vec3 × UnitSphere3 =>
      collisionKernelB p.1 p.2.1 (WithLp.ofLp p.2.2.1) * unitMaxwellian p.1 * unitMaxwellian p.2.1 *
        pairDiff h₁ p.1 p.2.1 (WithLp.ofLp p.2.2.1) * pairDiff h₂ p.1 p.2.1 (WithLp.ofLp p.2.2.1))
      collisionMeasure3 ∧
    inner ℝ w₁ (w₂ - sqrtInvFreqOp (K_1 (sqrtInvFreqOp w₂))) =
      (1 / 4 : ℝ) * ∫ p : Vec3 × Vec3 × UnitSphere3,
        collisionKernelB p.1 p.2.1 (WithLp.ofLp p.2.2.1) * unitMaxwellian p.1 * unitMaxwellian p.2.1 *
          pairDiff h₁ p.1 p.2.1 (WithLp.ofLp p.2.2.1) * pairDiff h₂ p.1 p.2.1 (WithLp.ofLp p.2.2.1)
        ∂collisionMeasure3 := by
  have hEqAdd : (fun v : Vec3 =>
      (unitMaxwellian v) ^ (-(1 : ℝ) / 2) * (sqrtInvFreqOp (w₁ + w₂) : Vec3 → ℝ) v) =ᵐ[volume]
      fun v => h₁ v + h₂ v := by
    have hMap : sqrtInvFreqOp (w₁ + w₂) = sqrtInvFreqOp w₁ + sqrtInvFreqOp w₂ := map_add _ _ _
    rw [hMap]
    filter_upwards [Lp.coeFn_add (sqrtInvFreqOp w₁) (sqrtInvFreqOp w₂), hEq₁, hEq₂] with v hadd e1 e2
    rw [hadd, Pi.add_apply, mul_add, e1, e2]
  have hEqSub : (fun v : Vec3 =>
      (unitMaxwellian v) ^ (-(1 : ℝ) / 2) * (sqrtInvFreqOp (w₁ - w₂) : Vec3 → ℝ) v) =ᵐ[volume]
      fun v => h₁ v - h₂ v := by
    have hMap : sqrtInvFreqOp (w₁ - w₂) = sqrtInvFreqOp w₁ - sqrtInvFreqOp w₂ := map_sub _ _ _
    rw [hMap]
    filter_upwards [Lp.coeFn_sub (sqrtInvFreqOp w₁) (sqrtInvFreqOp w₂), hEq₁, hEq₂] with v hsub e1 e2
    rw [hsub, Pi.sub_apply, mul_sub, e1, e2]
  obtain ⟨hIntP, hIdP⟩ := carleman_dirichlet_form_identity_proof K_1 sqrtInvFreqOp hK1Rep hSqrtInvRep
    (w₁ + w₂) (fun v => h₁ v + h₂ v) (hMeas₁.add hMeas₂) hEqAdd
  obtain ⟨hIntM, hIdM⟩ := carleman_dirichlet_form_identity_proof K_1 sqrtInvFreqOp hK1Rep hSqrtInvRep
    (w₁ - w₂) (fun v => h₁ v - h₂ v) (hMeas₁.sub hMeas₂) hEqSub
  have hPolarPt : ∀ p : Vec3 × Vec3 × UnitSphere3,
      collisionKernelB p.1 p.2.1 (WithLp.ofLp p.2.2.1) * unitMaxwellian p.1 * unitMaxwellian p.2.1 *
        pairDiff h₁ p.1 p.2.1 (WithLp.ofLp p.2.2.1) * pairDiff h₂ p.1 p.2.1 (WithLp.ofLp p.2.2.1) =
      (1 / 4 : ℝ) * (collisionDirichletIntegrand (fun v => h₁ v + h₂ v) p -
        collisionDirichletIntegrand (fun v => h₁ v - h₂ v) p) := by
    intro p
    unfold collisionDirichletIntegrand collisionKernelB pairDiff; ring
  have hIntMix : Integrable (fun p : Vec3 × Vec3 × UnitSphere3 =>
      collisionKernelB p.1 p.2.1 (WithLp.ofLp p.2.2.1) * unitMaxwellian p.1 * unitMaxwellian p.2.1 *
        pairDiff h₁ p.1 p.2.1 (WithLp.ofLp p.2.2.1) * pairDiff h₂ p.1 p.2.1 (WithLp.ofLp p.2.2.1))
      collisionMeasure3 := by
    refine ((hIntP.sub hIntM).const_mul (1 / 4 : ℝ)).congr (ae_of_all _ fun p => (hPolarPt p).symm)
  refine ⟨hIntMix, ?_⟩
  let A : L2Vec3 →L[ℝ] L2Vec3 :=
    ContinuousLinearMap.id ℝ L2Vec3 - sqrtInvFreqOp.comp (K_1.comp sqrtInvFreqOp)
  have hASymm : ∀ x y : L2Vec3, inner ℝ x (A y) = inner ℝ (A x) y := by
    intro x y
    change inner ℝ x (y - sqrtInvFreqOp (K_1 (sqrtInvFreqOp y))) =
      inner ℝ (x - sqrtInvFreqOp (K_1 (sqrtInvFreqOp x))) y
    rw [inner_sub_right, inner_sub_left, ← hSqrtInvSymm, ← hK1Symm, hSqrtInvSymm]
  have hPolarOp : inner ℝ w₁ (A w₂) = (1 / 4 : ℝ) * (inner ℝ (w₁ + w₂) (A (w₁ + w₂)) -
      inner ℝ (w₁ - w₂) (A (w₁ - w₂))) := by
    have h1 : inner ℝ (w₁ + w₂) (A (w₁ + w₂)) =
        inner ℝ w₁ (A w₁) + inner ℝ w₁ (A w₂) + inner ℝ w₂ (A w₁) + inner ℝ w₂ (A w₂) := by
      rw [map_add, inner_add_left, inner_add_right, inner_add_right]; ring
    have h2 : inner ℝ (w₁ - w₂) (A (w₁ - w₂)) =
        inner ℝ w₁ (A w₁) - inner ℝ w₁ (A w₂) - inner ℝ w₂ (A w₁) + inner ℝ w₂ (A w₂) := by
      rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right]; ring
    have h3 : inner ℝ w₂ (A w₁) = inner ℝ w₁ (A w₂) := by
      rw [hASymm, real_inner_comm]
    linarith
  have hIntEq : (∫ p : Vec3 × Vec3 × UnitSphere3,
      collisionKernelB p.1 p.2.1 (WithLp.ofLp p.2.2.1) * unitMaxwellian p.1 * unitMaxwellian p.2.1 *
        pairDiff h₁ p.1 p.2.1 (WithLp.ofLp p.2.2.1) * pairDiff h₂ p.1 p.2.1 (WithLp.ofLp p.2.2.1)
      ∂collisionMeasure3) =
      (1 / 4 : ℝ) * ((∫ p, collisionDirichletIntegrand (fun v => h₁ v + h₂ v) p ∂collisionMeasure3) -
        ∫ p, collisionDirichletIntegrand (fun v => h₁ v - h₂ v) p ∂collisionMeasure3) := by
    rw [integral_congr_ae (ae_of_all _ hPolarPt), integral_const_mul, integral_sub hIntP hIntM]
  change inner ℝ w₁ (A w₂) = _
  rw [hPolarOp, hIntEq]
  change (1 / 4 : ℝ) * (inner ℝ (w₁ + w₂) ((w₁ + w₂) - sqrtInvFreqOp (K_1 (sqrtInvFreqOp (w₁ + w₂)))) -
    inner ℝ (w₁ - w₂) ((w₁ - w₂) - sqrtInvFreqOp (K_1 (sqrtInvFreqOp (w₁ - w₂))))) = _
  rw [hIdP, hIdM]; ring

/-- The operator with the kernel `K_b` of (3.3) is the collision integral, for `0 < b < 2`. Let `f ∈ L²(ℝ³)`, and let `h` be
measurable with `h = M^{-b/2} f` almost everywhere. Then for every `v` the integral of `K_b(v, w) f(w)` over `w` is
`M(v)^{b/2}` times the integral of `B M(v_*) (h(v') + h(v_*') - h(v_*))` over `(v_*, ω)`. The proof shows that the gain and the
exchange integrals are finite for every such `f`. -/
public theorem carleman_operator_eq_collision_integral_L2_proof
    (b : ℝ) (hb0 : 0 < b) (hb2 : b < 2)
    (f : L2Vec3) (h : Vec3 → ℝ) (hMeas : Measurable h)
    (hEq : (fun w : Vec3 => (unitMaxwellian w) ^ (-(b / 2)) * (f : Vec3 → ℝ) w) =ᵐ[volume] h)
    (v : Vec3) :
    (∫ w : Vec3, carlemanKernel b v w * (f : Vec3 → ℝ) w) =
      (unitMaxwellian v) ^ (b / 2) *
        ∫ p : Vec3 × UnitSphere3,
          collisionKernelB v p.1 (WithLp.ofLp p.2.1) * unitMaxwellian p.1 *
            (h (postCollisionV v p.1 (WithLp.ofLp p.2.1)) +
             h (postCollisionVStar v p.1 (WithLp.ofLp p.2.1)) - h p.1)
        ∂(volume.prod sphereMeasure3) := by
  obtain ⟨_, _, _, φ, _, _, _, _, hφ, _⟩ := concrete_hard_sphere_L2_operators_proof b hb0 hb2
  obtain ⟨_, _, _, _, hRowL2, _⟩ := carleman_kernel_schur_and_local_hs_proof b hb0 hb2
  -- Step 1: the exchange row E_b(v, w) = π |v - w| M(v)^{b/2} M(w)^{1 - b/2} is in L²(dw), by φ 0..3
  let e0 : L2Vec3 := (v 0) • φ 0 - φ 1
  let e1 : L2Vec3 := (v 1) • φ 0 - φ 2
  let e2 : L2Vec3 := (v 2) • φ 0 - φ 3
  have hE_sq_ae :
      (fun w : Vec3 => (Real.pi * norm3 (sub3 v w) * (unitMaxwellian v) ^ (b / 2) *
          (unitMaxwellian w) ^ (1 - b / 2)) ^ 2) =ᵐ[volume]
      fun w : Vec3 => (Real.pi * (unitMaxwellian v) ^ (b / 2)) ^ 2 *
        (((e0 : Vec3 → ℝ) w) ^ 2 + ((e1 : Vec3 → ℝ) w) ^ 2 + ((e2 : Vec3 → ℝ) w) ^ 2) := by
    filter_upwards [hφ 0, hφ 1, hφ 2, hφ 3,
      Lp.coeFn_sub ((v 0) • φ 0) (φ 1), Lp.coeFn_smul (v 0) (φ 0),
      Lp.coeFn_sub ((v 1) • φ 0) (φ 2), Lp.coeFn_smul (v 1) (φ 0),
      Lp.coeFn_sub ((v 2) • φ 0) (φ 3), Lp.coeFn_smul (v 2) (φ 0)] with
      w h0 h1 h2 h3 hs0 hm0 hs1 hm1 hs2 hm2
    have he0 : (e0 : Vec3 → ℝ) w = (v 0 - w 0) * (unitMaxwellian w) ^ (1 - b / 2) := by
      change ((v 0 • φ 0 - φ 1 : L2Vec3) : Vec3 → ℝ) w = _
      rw [hs0, Pi.sub_apply, hm0, Pi.smul_apply, smul_eq_mul, h0, h1]
      simp [invBasis]; ring
    have he1 : (e1 : Vec3 → ℝ) w = (v 1 - w 1) * (unitMaxwellian w) ^ (1 - b / 2) := by
      change ((v 1 • φ 0 - φ 2 : L2Vec3) : Vec3 → ℝ) w = _
      rw [hs1, Pi.sub_apply, hm1, Pi.smul_apply, smul_eq_mul, h0, h2]
      simp [invBasis]; ring
    have he2 : (e2 : Vec3 → ℝ) w = (v 2 - w 2) * (unitMaxwellian w) ^ (1 - b / 2) := by
      change ((v 2 • φ 0 - φ 3 : L2Vec3) : Vec3 → ℝ) w = _
      rw [hs2, Pi.sub_apply, hm2, Pi.smul_apply, smul_eq_mul, h0, h3]
      simp [invBasis]; ring
    have hns : norm3 (sub3 v w) ^ 2 = (v 0 - w 0) ^ 2 + (v 1 - w 1) ^ 2 + (v 2 - w 2) ^ 2 := by
      rw [norm3_sq_cci]; unfold normSq3 dot3 sub3; simp [Fin.sum_univ_three, sq]
    rw [he0, he1, he2]
    have h1' : (Real.pi * norm3 (sub3 v w) * (unitMaxwellian v) ^ (b / 2) *
          (unitMaxwellian w) ^ (1 - b / 2)) ^ 2 =
        (Real.pi * (unitMaxwellian v) ^ (b / 2)) ^ 2 *
          (norm3 (sub3 v w) ^ 2 * ((unitMaxwellian w) ^ (1 - b / 2)) ^ 2) := by ring
    rw [h1', hns]; ring
  have hIntE_sq : Integrable (fun w : Vec3 =>
      (Real.pi * norm3 (sub3 v w) * (unitMaxwellian v) ^ (b / 2) *
        (unitMaxwellian w) ^ (1 - b / 2)) ^ 2) volume := by
    have h0 : Integrable (fun w : Vec3 => ((e0 : Vec3 → ℝ) w) ^ 2) volume := by
      simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp e0).integrable_sq
    have h1 : Integrable (fun w : Vec3 => ((e1 : Vec3 → ℝ) w) ^ 2) volume := by
      simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp e1).integrable_sq
    have h2 : Integrable (fun w : Vec3 => ((e2 : Vec3 → ℝ) w) ^ 2) volume := by
      simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp e2).integrable_sq
    exact (((h0.add h1).add h2).const_mul ((Real.pi * (unitMaxwellian v) ^ (b / 2)) ^ 2)).congr hE_sq_ae.symm
  have hIntK_sq : Integrable (fun w : Vec3 => (carlemanKernel b v w) ^ 2) volume := (hRowL2 v).1
  have hIntF_sq : Integrable (fun w : Vec3 => ((f : Vec3 → ℝ) w) ^ 2) volume := by
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp f).integrable_sq
  have hMv_pos : 0 < (unitMaxwellian v) ^ (b / 2) := Real.rpow_pos_of_pos (unitMaxwellian_pos_cci v) _
  -- Step 2: hFinExch and hFinGain from the AM-GM inequality and the lintegral identities
  have hAbsMeas : Measurable (fun x => |h x|) := continuous_abs.measurable.comp hMeas
  have hFae : (fun w : Vec3 => (unitMaxwellian w) ^ (b / 2) * h w) =ᵐ[volume] (f : Vec3 → ℝ) := by
    filter_upwards [hEq] with w hw
    rw [← hw, ← mul_assoc, ← Real.rpow_add (unitMaxwellian_pos_cci w), add_neg_cancel,
      Real.rpow_zero, one_mul]
  have hFinExch : (∫⁻ vStar : Vec3, ∫⁻ ω : UnitSphere3,
      ENNReal.ofReal (collisionKernelB v vStar (WithLp.ofLp ω.1) * unitMaxwellian vStar *
        |h vStar|) ∂sphereMeasure3 ∂volume) < ⊤ := by
    have hEq1 : (∫⁻ vStar : Vec3, ∫⁻ ω : UnitSphere3,
        ENNReal.ofReal (collisionKernelB v vStar (WithLp.ofLp ω.1) * unitMaxwellian vStar *
          |h vStar|) ∂sphereMeasure3 ∂volume) =
        ∫⁻ w : Vec3, ENNReal.ofReal (Real.pi * norm3 (sub3 v w) * unitMaxwellian w * |h w|) ∂volume := by
      have h1 := carleman_exchange_lintegral v (g := fun w => ENNReal.ofReal |h w|) hAbsMeas.ennreal_ofReal
      have hL : (∫⁻ vStar : Vec3, ∫⁻ ω : UnitSphere3,
          ENNReal.ofReal (collisionKernelB v vStar (WithLp.ofLp ω.1) * unitMaxwellian vStar *
            |h vStar|) ∂sphereMeasure3 ∂volume) =
          ∫⁻ vStar : Vec3, ∫⁻ ω : UnitSphere3,
            ENNReal.ofReal (collisionKernelB v vStar (WithLp.ofLp ω.1) * unitMaxwellian vStar) *
              ENNReal.ofReal |h vStar| ∂sphereMeasure3 ∂volume :=
        lintegral_congr fun vStar => lintegral_congr fun ω =>
          ENNReal.ofReal_mul (mul_nonneg (collisionKernelB_nonneg _ _ _) (unitMaxwellian_nonneg_cci vStar))
      have hR : (∫⁻ w : Vec3, ENNReal.ofReal (Real.pi * norm3 (sub3 v w) * unitMaxwellian w * |h w|) ∂volume) =
          ∫⁻ w : Vec3, ENNReal.ofReal (Real.pi * norm3 (sub3 v w) * unitMaxwellian w) *
            ENNReal.ofReal |h w| ∂volume :=
        lintegral_congr fun w =>
          ENNReal.ofReal_mul (mul_nonneg (mul_nonneg Real.pi_pos.le (norm3_nonneg_cci _))
            (unitMaxwellian_nonneg_cci w))
      rw [hL, hR, h1]
    rw [hEq1]
    have hDom : Integrable (fun w : Vec3 =>
        ((unitMaxwellian v) ^ (b / 2))⁻¹ * (1 / 2 : ℝ) *
          ((Real.pi * norm3 (sub3 v w) * (unitMaxwellian v) ^ (b / 2) *
            (unitMaxwellian w) ^ (1 - b / 2)) ^ 2 + ((f : Vec3 → ℝ) w) ^ 2)) volume :=
      (hIntE_sq.add hIntF_sq).const_mul _
    have hAEle : (fun w : Vec3 => ENNReal.ofReal (Real.pi * norm3 (sub3 v w) * unitMaxwellian w * |h w|)) ≤ᵐ[volume]
        fun w : Vec3 => ENNReal.ofReal (((unitMaxwellian v) ^ (b / 2))⁻¹ * (1 / 2 : ℝ) *
          ((Real.pi * norm3 (sub3 v w) * (unitMaxwellian v) ^ (b / 2) *
            (unitMaxwellian w) ^ (1 - b / 2)) ^ 2 + ((f : Vec3 → ℝ) w) ^ 2)) := by
      filter_upwards [hFae] with w hw
      refine ENNReal.ofReal_le_ofReal ?_
      have hMw_pos : 0 < unitMaxwellian w := unitMaxwellian_pos_cci w
      have hMsplit : unitMaxwellian w = (unitMaxwellian w) ^ (1 - b / 2) * (unitMaxwellian w) ^ (b / 2) := by
        rw [← Real.rpow_add hMw_pos, sub_add_cancel, Real.rpow_one]
      have hProd : (unitMaxwellian v) ^ (b / 2) * (Real.pi * norm3 (sub3 v w) * unitMaxwellian w * |h w|) =
          (Real.pi * norm3 (sub3 v w) * (unitMaxwellian v) ^ (b / 2) * (unitMaxwellian w) ^ (1 - b / 2)) *
            |(f : Vec3 → ℝ) w| := by
        rw [← hw, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hMw_pos _)]
        conv_lhs => rw [hMsplit]
        ring
      have ham : (Real.pi * norm3 (sub3 v w) * (unitMaxwellian v) ^ (b / 2) * (unitMaxwellian w) ^ (1 - b / 2)) *
            |(f : Vec3 → ℝ) w| ≤
          (1 / 2 : ℝ) * ((Real.pi * norm3 (sub3 v w) * (unitMaxwellian v) ^ (b / 2) *
            (unitMaxwellian w) ^ (1 - b / 2)) ^ 2 + ((f : Vec3 → ℝ) w) ^ 2) := by
        nlinarith [sq_nonneg (Real.pi * norm3 (sub3 v w) * (unitMaxwellian v) ^ (b / 2) *
          (unitMaxwellian w) ^ (1 - b / 2) - |(f : Vec3 → ℝ) w|), sq_abs ((f : Vec3 → ℝ) w)]
      have hmul := mul_le_mul_of_nonneg_left (hProd.le.trans ham) (inv_nonneg.mpr hMv_pos.le)
      rw [← mul_assoc, inv_mul_cancel₀ hMv_pos.ne', one_mul] at hmul
      linarith
    refine lt_of_le_of_lt (lintegral_mono_ae hAEle) ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hDom (ae_of_all _ fun w =>
      mul_nonneg (mul_nonneg (inv_nonneg.mpr hMv_pos.le) (by norm_num)) (add_nonneg (sq_nonneg _) (sq_nonneg _)))]
    exact ENNReal.ofReal_lt_top
  have hFinGain : (∫⁻ vStar : Vec3, ∫⁻ ω : UnitSphere3,
      ENNReal.ofReal (collisionKernelB v vStar (WithLp.ofLp ω.1) * unitMaxwellian vStar *
        |h (postCollisionV v vStar (WithLp.ofLp ω.1))|) ∂sphereMeasure3 ∂volume) < ⊤ := by
    let kG : Vec3 → ℝ := fun w =>
      if v = w then 0 else
        (1 / (Real.sqrt (2 * Real.pi) * norm3 (sub3 v w))) *
          Real.exp (-((dot3 w (smul3 (norm3 (sub3 v w))⁻¹ (sub3 v w))) ^ 2) / 2)
    have hkG_nn : ∀ w, 0 ≤ kG w := fun w => by
      dsimp only [kG]; split_ifs
      · exact le_rfl
      · exact mul_nonneg (one_div_nonneg.mpr (mul_nonneg (Real.sqrt_nonneg _) (norm3_nonneg_cci _)))
          (Real.exp_pos _).le
    have hEq1 : (∫⁻ vStar : Vec3, ∫⁻ ω : UnitSphere3,
        ENNReal.ofReal (collisionKernelB v vStar (WithLp.ofLp ω.1) * unitMaxwellian vStar *
          |h (postCollisionV v vStar (WithLp.ofLp ω.1))|) ∂sphereMeasure3 ∂volume) =
        ∫⁻ w : Vec3, ENNReal.ofReal (kG w * |h w|) ∂volume := by
      have h1 := carleman_gain_v'_lintegral v (g := fun w => ENNReal.ofReal |h w|) hAbsMeas.ennreal_ofReal
      have hL : (∫⁻ vStar : Vec3, ∫⁻ ω : UnitSphere3,
          ENNReal.ofReal (collisionKernelB v vStar (WithLp.ofLp ω.1) * unitMaxwellian vStar *
            |h (postCollisionV v vStar (WithLp.ofLp ω.1))|) ∂sphereMeasure3 ∂volume) =
          ∫⁻ vStar : Vec3, ∫⁻ ω : UnitSphere3,
            ENNReal.ofReal (collisionKernelB v vStar (WithLp.ofLp ω.1) * unitMaxwellian vStar) *
              ENNReal.ofReal |h (postCollisionV v vStar (WithLp.ofLp ω.1))| ∂sphereMeasure3 ∂volume :=
        lintegral_congr fun vStar => lintegral_congr fun ω =>
          ENNReal.ofReal_mul (mul_nonneg (collisionKernelB_nonneg _ _ _) (unitMaxwellian_nonneg_cci vStar))
      have hR : (∫⁻ w : Vec3, ENNReal.ofReal (kG w * |h w|) ∂volume) =
          ∫⁻ w : Vec3, ENNReal.ofReal (kG w) * ENNReal.ofReal |h w| ∂volume :=
        lintegral_congr fun w => ENNReal.ofReal_mul (hkG_nn w)
      rw [hL, hR, h1]
    rw [hEq1]
    have hDom : Integrable (fun w : Vec3 =>
        ((unitMaxwellian v) ^ (b / 2))⁻¹ *
          ((carlemanKernel b v w) ^ 2 +
            (Real.pi * norm3 (sub3 v w) * (unitMaxwellian v) ^ (b / 2) *
              (unitMaxwellian w) ^ (1 - b / 2)) ^ 2 + ((f : Vec3 → ℝ) w) ^ 2)) volume :=
      ((hIntK_sq.add hIntE_sq).add hIntF_sq).const_mul _
    have hAEle : (fun w : Vec3 => ENNReal.ofReal (kG w * |h w|)) ≤ᵐ[volume]
        fun w : Vec3 => ENNReal.ofReal (((unitMaxwellian v) ^ (b / 2))⁻¹ *
          ((carlemanKernel b v w) ^ 2 +
            (Real.pi * norm3 (sub3 v w) * (unitMaxwellian v) ^ (b / 2) *
              (unitMaxwellian w) ^ (1 - b / 2)) ^ 2 + ((f : Vec3 → ℝ) w) ^ 2)) := by
      filter_upwards [hFae] with w hw
      refine ENNReal.ofReal_le_ofReal ?_
      by_cases hvw : v = w
      · subst hvw
        have hk0 : kG v = 0 := by simp [kG]
        rw [hk0, zero_mul]
        exact mul_nonneg (inv_nonneg.mpr hMv_pos.le) (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
      · have hMw_pos : 0 < unitMaxwellian w := unitMaxwellian_pos_cci w
        have halg := carleman_gain_weight_algebra b v w hvw
        have h2G : 2 * ((unitMaxwellian v) ^ (b / 2) * kG w * (unitMaxwellian w) ^ (-(b / 2))) =
            carlemanKernel b v w +
              Real.pi * norm3 (sub3 v w) * (unitMaxwellian v) ^ (b / 2) * (unitMaxwellian w) ^ (1 - b / 2) := by
          unfold carlemanKernel; simp only [kG, hvw, ↓reduceIte]
          have h2 : (2 / (Real.sqrt (2 * Real.pi) * norm3 (sub3 v w))) =
              2 * (1 / (Real.sqrt (2 * Real.pi) * norm3 (sub3 v w))) := by ring
          rw [h2, mul_assoc (2 : ℝ), ← halg]; ring
        have hProd : (unitMaxwellian v) ^ (b / 2) * (kG w * |h w|) =
            ((unitMaxwellian v) ^ (b / 2) * kG w * (unitMaxwellian w) ^ (-(b / 2))) * |(f : Vec3 → ℝ) w| := by
          rw [← hw, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hMw_pos _)]
          have hcan : (unitMaxwellian w) ^ (-(b / 2)) * (unitMaxwellian w) ^ (b / 2) = 1 := by
            rw [← Real.rpow_add hMw_pos, neg_add_cancel, Real.rpow_zero]
          calc (unitMaxwellian v) ^ (b / 2) * (kG w * |h w|)
              = (unitMaxwellian v) ^ (b / 2) * kG w * 1 * |h w| := by ring
            _ = (unitMaxwellian v) ^ (b / 2) * kG w *
                ((unitMaxwellian w) ^ (-(b / 2)) * (unitMaxwellian w) ^ (b / 2)) * |h w| := by rw [hcan]
            _ = ((unitMaxwellian v) ^ (b / 2) * kG w * (unitMaxwellian w) ^ (-(b / 2))) *
                ((unitMaxwellian w) ^ (b / 2) * |h w|) := by ring
        set g_b := (unitMaxwellian v) ^ (b / 2) * kG w * (unitMaxwellian w) ^ (-(b / 2))
        have hg_sq : g_b ^ 2 ≤ (carlemanKernel b v w) ^ 2 +
            (Real.pi * norm3 (sub3 v w) * (unitMaxwellian v) ^ (b / 2) *
              (unitMaxwellian w) ^ (1 - b / 2)) ^ 2 := by
          have hsq4 : (2 * g_b) ^ 2 = (carlemanKernel b v w +
              Real.pi * norm3 (sub3 v w) * (unitMaxwellian v) ^ (b / 2) * (unitMaxwellian w) ^ (1 - b / 2)) ^ 2 :=
            congrArg (· ^ 2) h2G
          nlinarith [hsq4, sq_nonneg (carlemanKernel b v w -
            Real.pi * norm3 (sub3 v w) * (unitMaxwellian v) ^ (b / 2) * (unitMaxwellian w) ^ (1 - b / 2))]
        have ham : g_b * |(f : Vec3 → ℝ) w| ≤ g_b ^ 2 + ((f : Vec3 → ℝ) w) ^ 2 := by
          nlinarith [sq_nonneg (g_b - |(f : Vec3 → ℝ) w|), sq_abs ((f : Vec3 → ℝ) w)]
        have htot : (unitMaxwellian v) ^ (b / 2) * (kG w * |h w|) ≤
            (carlemanKernel b v w) ^ 2 +
              (Real.pi * norm3 (sub3 v w) * (unitMaxwellian v) ^ (b / 2) *
                (unitMaxwellian w) ^ (1 - b / 2)) ^ 2 + ((f : Vec3 → ℝ) w) ^ 2 := by
          rw [hProd]; linarith
        have hmul := mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr hMv_pos.le)
        rw [← mul_assoc, inv_mul_cancel₀ hMv_pos.ne', one_mul] at hmul
        exact hmul
    refine lt_of_le_of_lt (lintegral_mono_ae hAEle) ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hDom (ae_of_all _ fun w =>
      mul_nonneg (inv_nonneg.mpr hMv_pos.le) (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)))]
    exact ENNReal.ofReal_lt_top
  -- Step 3: apply carleman_pointwise_identity_of_lintegral_lt_top
  have hCongr : (∫ w : Vec3, carlemanKernel b v w * (f : Vec3 → ℝ) w) =
      ∫ w : Vec3, carlemanKernel b v w * ((unitMaxwellian w) ^ (b / 2) * h w) :=
    integral_congr_ae (by filter_upwards [hFae] with w hw; rw [hw])
  rw [hCongr]
  exact carleman_pointwise_identity_of_lintegral_lt_top b v h hMeas hFinGain hFinExch

end HardSphereFluctuations.Proofs
