-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.CoreSpaces
public import HardSphereFluctuations.Defs.AnalysisCore
public import HardSphereFluctuations.Defs.PaperInterfaces
import HardSphereFluctuations.Proofs.CarlemanAndSpeed
import HardSphereFluctuations.Proofs.CarlemanCompact
import HardSphereFluctuations.Proofs.CollisionInvariantsAndOperators
import HardSphereFluctuations.Proofs.OperatorAndBackground
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace HardSphereFluctuations.Proofs

open scoped BigOperators
open Filter Topology MeasureTheory

/-! ### From a vanishing collision form to the condition on incoming collisions -/

private lemma sphereMeasure3_isFiniteMeasure : IsFiniteMeasure sphereMeasure3 := by
  refine ⟨?_⟩
  unfold sphereMeasure3
  rw [Measure.toSphere_apply_univ']
  refine ENNReal.mul_lt_top (by simp) ?_
  exact lt_of_le_of_lt (measure_mono Set.sdiff_subset) measure_ball_lt_top

private instance : IsFiniteMeasure sphereMeasure3 := sphereMeasure3_isFiniteMeasure

private instance : sphereMeasure3.IsOpenPosMeasure := by
  unfold sphereMeasure3
  infer_instance

private lemma collisionMeasure3_isOpenPosMeasure :
    collisionMeasure3.IsOpenPosMeasure := by
  have h1 : ((volume : Measure Vec3).prod sphereMeasure3).IsOpenPosMeasure :=
    Measure.prod.instIsOpenPosMeasure
  have h2 : SFinite ((volume : Measure Vec3).prod sphereMeasure3) := inferInstance
  unfold collisionMeasure3
  exact @Measure.prod.instIsOpenPosMeasure _ _ _ _ _ _ _ _ _ h1 h2

private lemma unitMaxwellian_pos_cc (v : Vec3) : 0 < unitMaxwellian v := by
  unfold unitMaxwellian; positivity

private lemma normSq3_nonneg_cc (v : Vec3) : 0 ≤ normSq3 v := by
  unfold normSq3 dot3
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

private lemma continuous_collisionDirichletIntegrand {h : Vec3 → ℝ} (hCont : Continuous h) :
    Continuous (collisionDirichletIntegrand h) := by
  have hω : Continuous (fun p : Vec3 × Vec3 × UnitSphere3 => (WithLp.ofLp p.2.2.1 : Vec3)) :=
    (PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).comp
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
  have hv : Continuous (fun p : Vec3 × Vec3 × UnitSphere3 => p.1) := continuous_fst
  have hvStar : Continuous (fun p : Vec3 × Vec3 × UnitSphere3 => p.2.1) :=
    continuous_fst.comp continuous_snd
  have hsub : Continuous (fun p : Vec3 × Vec3 × UnitSphere3 => sub3 p.1 p.2.1) :=
    continuous_pi fun i => ((continuous_apply i).comp hv).sub ((continuous_apply i).comp hvStar)
  have hdot : Continuous (fun p : Vec3 × Vec3 × UnitSphere3 =>
      dot3 (sub3 p.1 p.2.1) (WithLp.ofLp p.2.2.1)) :=
    continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp hsub).mul ((continuous_apply i).comp hω)
  have hM1 : Continuous (fun p : Vec3 × Vec3 × UnitSphere3 => unitMaxwellian p.1) := by
    have hns : Continuous (fun v : Vec3 => normSq3 v) := by unfold normSq3 dot3; fun_prop
    exact (continuous_const.mul (Real.continuous_exp.comp ((hns.neg).div_const 2))).comp hv
  have hM2 : Continuous (fun p : Vec3 × Vec3 × UnitSphere3 => unitMaxwellian p.2.1) := by
    have hns : Continuous (fun v : Vec3 => normSq3 v) := by unfold normSq3 dot3; fun_prop
    exact (continuous_const.mul (Real.continuous_exp.comp ((hns.neg).div_const 2))).comp hvStar
  have hv' : Continuous (fun p : Vec3 × Vec3 × UnitSphere3 =>
      postCollisionV p.1 p.2.1 (WithLp.ofLp p.2.2.1)) :=
    continuous_pi fun i =>
      ((continuous_apply i).comp hv).sub (hdot.mul ((continuous_apply i).comp hω))
  have hvStar' : Continuous (fun p : Vec3 × Vec3 × UnitSphere3 =>
      postCollisionVStar p.1 p.2.1 (WithLp.ofLp p.2.2.1)) :=
    continuous_pi fun i =>
      ((continuous_apply i).comp hvStar).add (hdot.mul ((continuous_apply i).comp hω))
  have hpd : Continuous (fun p : Vec3 × Vec3 × UnitSphere3 =>
      pairDiff h p.1 p.2.1 (WithLp.ofLp p.2.2.1)) :=
    (((hCont.comp hv').add (hCont.comp hvStar')).sub (hCont.comp hv)).sub (hCont.comp hvStar)
  have hmax : Continuous (fun p : Vec3 × Vec3 × UnitSphere3 =>
      max (0 : ℝ) (dot3 (sub3 p.1 p.2.1) (WithLp.ofLp p.2.2.1))) :=
    continuous_const.max hdot
  exact ((hmax.mul hM1).mul hM2).mul (hpd.pow 2)

/-- Let `h` be continuous, and let `B M M_* (Δh)²` be integrable on `ℝ³ × ℝ³ × S²` with integral zero. Then
`pairDiff h v vStar ω = 0` for all `v`, `v_*` and unit `ω` with `(v - v_*) · ω > 0`. This is used for `ker L = N` in Lemma 3.1. -/
theorem collision_form_zero_implies_incoming_pairDiff_zero_proof
    (h : Vec3 → ℝ) (hCont : Continuous h)
    (hInt : Integrable (collisionDirichletIntegrand h) collisionMeasure3)
    (hZero : (∫ p, collisionDirichletIntegrand h p ∂collisionMeasure3) = 0) :
    ∀ v vStar ω : Vec3, normSq3 ω = 1 → 0 < dot3 (sub3 v vStar) ω →
      pairDiff h v vStar ω = 0 := by
  have hNonneg : ∀ p : Vec3 × Vec3 × UnitSphere3, 0 ≤ collisionDirichletIntegrand h p := fun p => by
    unfold collisionDirichletIntegrand
    have hM1 := (unitMaxwellian_pos_cc p.1).le
    have hM2 := (unitMaxwellian_pos_cc p.2.1).le
    exact mul_nonneg (mul_nonneg (mul_nonneg (le_max_left 0 _) hM1) hM2) (sq_nonneg _)
  have hAE : collisionDirichletIntegrand h =ᵐ[collisionMeasure3] 0 :=
    (integral_eq_zero_iff_of_nonneg hNonneg hInt).mp hZero
  have : collisionMeasure3.IsOpenPosMeasure := collisionMeasure3_isOpenPosMeasure
  have hEq : collisionDirichletIntegrand h = 0 :=
    (continuous_collisionDirichletIntegrand hCont).ae_eq_iff_eq collisionMeasure3 continuous_const |>.mp hAE
  intro v vStar ω hω hdot
  have hMem : WithLp.toLp 2 ω ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    have hsq : ‖WithLp.toLp 2 ω‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simpa [normSq3, dot3, sq] using hω
    have hnn : 0 ≤ ‖WithLp.toLp 2 ω‖ := norm_nonneg _
    nlinarith
  let p : Vec3 × Vec3 × UnitSphere3 := (v, vStar, ⟨WithLp.toLp 2 ω, hMem⟩)
  have hp0 : collisionDirichletIntegrand h p = 0 := congrFun hEq p
  dsimp only [collisionDirichletIntegrand, p] at hp0
  have hmaxPos : 0 < max (0 : ℝ) (dot3 (sub3 v vStar) ω) := lt_of_lt_of_le hdot (le_max_right 0 _)
  have hCoeffPos : 0 < max (0 : ℝ) (dot3 (sub3 v vStar) ω) * unitMaxwellian v * unitMaxwellian vStar :=
    mul_pos (mul_pos hmaxPos (unitMaxwellian_pos_cc v)) (unitMaxwellian_pos_cc vStar)
  have hSq0 : (pairDiff h v vStar ω) ^ 2 = 0 := by
    rcases mul_eq_zero.mp hp0 with hcoeff | hsq
    · exact (hCoeffPos.ne' hcoeff).elim
    · exact hsq
  exact sq_eq_zero_iff.mp hSq0

/-- Null vectors of `λ - K_1`, as in `carleman_L2_nullvector_continuous_and_in_N_proof`, with a weaker condition. If the
integrand `B M M_* (Δh)²` is integrable on `ℝ³ × ℝ³ × S²` with integral zero, then `h ∈ N` and `f = √M h` almost everywhere.
`carleman_three_b1_premises_proof` proves this condition for every such `h`. -/
theorem carleman_L2_nullvector_in_N_from_collision_form_proof
    (f : L2Vec3)
    (hNull : (fun v : Vec3 => ∫ w : Vec3, carlemanKernel 1 v w * f w) =ᵐ[volume]
      fun v : Vec3 => collisionFreq v * f v) :
    ∃ h : Vec3 → ℝ,
      Continuous h ∧
      (fun v : Vec3 => (unitMaxwellian v) ^ (-(1 : ℝ) / 2) * f v) =ᵐ[volume] h ∧
      ((Integrable (collisionDirichletIntegrand h) collisionMeasure3 ∧
        (∫ p, collisionDirichletIntegrand h p ∂collisionMeasure3) = 0) →
        ∃ (α d : ℝ) (b : Vec3),
          (∀ v : Vec3, h v = collisionInvariant α b d v) ∧
          (f : Vec3 → ℝ) =ᵐ[volume] fun v => Real.sqrt (unitMaxwellian v) * collisionInvariant α b d v) := by
  obtain ⟨h, hCont, hAE, hBridge⟩ := carleman_L2_nullvector_continuous_and_in_N_proof f hNull
  refine ⟨h, hCont, hAE, fun ⟨hInt, hZero⟩ => ?_⟩
  exact hBridge (collision_form_zero_implies_incoming_pairDiff_zero_proof h hCont hInt hZero)

/-! ### The map `J_b` from the operators for `b` to those for `b = 1`, and the inverse of `I - T_b` -/

private lemma dot3_sub_sq_eq_normSq3_sub (v w : Vec3) (hvw : v ≠ w) :
    let r := norm3 (sub3 v w)
    let n := smul3 r⁻¹ (sub3 v w)
    (dot3 v n) ^ 2 - (dot3 w n) ^ 2 = normSq3 v - normSq3 w := by
  intro r n
  have hsubNe : sub3 v w ≠ 0 := by
    intro h0; apply hvw; funext i
    have hi := congrFun h0 i; simp [sub3] at hi; linarith
  have hnsqPos : 0 < normSq3 (sub3 v w) := by
    have hnn := normSq3_nonneg_cc (sub3 v w)
    refine lt_of_le_of_ne hnn (Ne.symm fun h0 => hsubNe ?_)
    simp only [normSq3, dot3, Fin.sum_univ_three] at h0
    funext i; fin_cases i
    · change sub3 v w 0 = 0; nlinarith [mul_self_nonneg (sub3 v w 0), mul_self_nonneg (sub3 v w 1), mul_self_nonneg (sub3 v w 2)]
    · change sub3 v w 1 = 0; nlinarith [mul_self_nonneg (sub3 v w 0), mul_self_nonneg (sub3 v w 1), mul_self_nonneg (sub3 v w 2)]
    · change sub3 v w 2 = 0; nlinarith [mul_self_nonneg (sub3 v w 0), mul_self_nonneg (sub3 v w 1), mul_self_nonneg (sub3 v w 2)]
  have hrPos : 0 < r := Real.sqrt_pos.mpr hnsqPos
  have hrSq : r ^ 2 = normSq3 (sub3 v w) := Real.sq_sqrt hnsqPos.le
  have h1 : dot3 v n - dot3 w n = r := by
    simp only [n, dot3, smul3, sub3, Fin.sum_univ_three]
    have hns : (v 0 - w 0) * (v 0 - w 0) + (v 1 - w 1) * (v 1 - w 1) + (v 2 - w 2) * (v 2 - w 2) = r ^ 2 := by
      simpa [normSq3, dot3, sub3, Fin.sum_univ_three] using hrSq.symm
    field_simp [hrPos.ne']
    nlinarith [hns]
  have h2 : dot3 v n + dot3 w n = r⁻¹ * (normSq3 v - normSq3 w) := by
    simp only [n, dot3, smul3, sub3, normSq3, Fin.sum_univ_three]
    field_simp [hrPos.ne']
    ring
  calc (dot3 v n) ^ 2 - (dot3 w n) ^ 2
      = (dot3 v n - dot3 w n) * (dot3 v n + dot3 w n) := by ring
    _ = r * (r⁻¹ * (normSq3 v - normSq3 w)) := by rw [h1, h2]
    _ = normSq3 v - normSq3 w := by field_simp [hrPos.ne']

/-- The kernels for `b` and for `1`, for all real `b` and all `v, w`:
`M(v)^{(1-b)/2} * K_b(v, w) = K_1(v, w) * M(w)^{(1-b)/2}`. -/
theorem carlemanKernel_intertwining_pointwise (b : ℝ) (v w : Vec3) :
    (unitMaxwellian v) ^ ((1 - b) / 2) * carlemanKernel b v w =
      carlemanKernel 1 v w * (unitMaxwellian w) ^ ((1 - b) / 2) := by
  unfold carlemanKernel
  by_cases hvw : v = w
  · subst hvw; simp
  · rw [ite_eq_right hvw, ite_eq_right hvw]
    dsimp only
    set r := norm3 (sub3 v w)
    set n := smul3 r⁻¹ (sub3 v w)
    have hM1 : unitMaxwellian v = (2 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (-(normSq3 v) / 2) := rfl
    have hM2 : unitMaxwellian w = (2 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (-(normSq3 w) / 2) := rfl
    have hMv_pow : (unitMaxwellian v) ^ ((1 - b) / 2) =
        ((2 * Real.pi) ^ (-(3 : ℝ) / 2)) ^ ((1 - b) / 2) *
          Real.exp (-((1 - b) / 4) * normSq3 v) := by
      rw [hM1, Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
      congr 2; ring
    have hMw_pow : (unitMaxwellian w) ^ ((1 - b) / 2) =
        ((2 * Real.pi) ^ (-(3 : ℝ) / 2)) ^ ((1 - b) / 2) *
          Real.exp (-((1 - b) / 4) * normSq3 w) := by
      rw [hM2, Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
      congr 2; ring
    have hGain : (unitMaxwellian v) ^ ((1 - b) / 2) *
          ((2 / (Real.sqrt (2 * Real.pi) * r)) *
            Real.exp (-((b * (dot3 v n) ^ 2 + (2 - b) * (dot3 w n) ^ 2) / 4))) =
        ((2 / (Real.sqrt (2 * Real.pi) * r)) *
            Real.exp (-((1 * (dot3 v n) ^ 2 + (2 - 1) * (dot3 w n) ^ 2) / 4))) *
          (unitMaxwellian w) ^ ((1 - b) / 2) := by
      rw [hMv_pow, hMw_pow]
      have hexp1 : Real.exp (-((1 - b) / 4) * normSq3 v) *
            Real.exp (-((b * (dot3 v n) ^ 2 + (2 - b) * (dot3 w n) ^ 2) / 4)) =
          Real.exp (-((1 * (dot3 v n) ^ 2 + (2 - 1) * (dot3 w n) ^ 2) / 4)) *
            Real.exp (-((1 - b) / 4) * normSq3 w) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        have hd : (dot3 v n) ^ 2 - (dot3 w n) ^ 2 = normSq3 v - normSq3 w :=
          dot3_sub_sq_eq_normSq3_sub v w hvw
        linear_combination ((1 - b) / 4) * hd
      calc ((2 * Real.pi) ^ (-(3 : ℝ) / 2)) ^ ((1 - b) / 2) * Real.exp (-((1 - b) / 4) * normSq3 v) *
              (2 / (Real.sqrt (2 * Real.pi) * r) *
                Real.exp (-((b * (dot3 v n) ^ 2 + (2 - b) * (dot3 w n) ^ 2) / 4)))
          = ((2 * Real.pi) ^ (-(3 : ℝ) / 2)) ^ ((1 - b) / 2) * (2 / (Real.sqrt (2 * Real.pi) * r)) *
              (Real.exp (-((1 - b) / 4) * normSq3 v) *
                Real.exp (-((b * (dot3 v n) ^ 2 + (2 - b) * (dot3 w n) ^ 2) / 4))) := by ring
        _ = ((2 * Real.pi) ^ (-(3 : ℝ) / 2)) ^ ((1 - b) / 2) * (2 / (Real.sqrt (2 * Real.pi) * r)) *
              (Real.exp (-((1 * (dot3 v n) ^ 2 + (2 - 1) * (dot3 w n) ^ 2) / 4)) *
                Real.exp (-((1 - b) / 4) * normSq3 w)) := by rw [hexp1]
        _ = _ := by ring
    have hLoss : (unitMaxwellian v) ^ ((1 - b) / 2) *
          (Real.pi * r * (unitMaxwellian v) ^ (b / 2) * (unitMaxwellian w) ^ (1 - b / 2)) =
        (Real.pi * r * (unitMaxwellian v) ^ ((1 : ℝ) / 2) * (unitMaxwellian w) ^ (1 - (1 : ℝ) / 2)) *
          (unitMaxwellian w) ^ ((1 - b) / 2) := by
      have hvP : (unitMaxwellian v) ^ ((1 - b) / 2) * (unitMaxwellian v) ^ (b / 2) =
          (unitMaxwellian v) ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_add (unitMaxwellian_pos_cc v)]; congr 1; ring
      have hwP : (unitMaxwellian w) ^ (1 - (1 : ℝ) / 2) * (unitMaxwellian w) ^ ((1 - b) / 2) =
          (unitMaxwellian w) ^ (1 - b / 2) := by
        rw [← Real.rpow_add (unitMaxwellian_pos_cc w)]; congr 1; ring
      calc (unitMaxwellian v) ^ ((1 - b) / 2) *
              (Real.pi * r * (unitMaxwellian v) ^ (b / 2) * (unitMaxwellian w) ^ (1 - b / 2))
          = Real.pi * r * ((unitMaxwellian v) ^ ((1 - b) / 2) * (unitMaxwellian v) ^ (b / 2)) *
              (unitMaxwellian w) ^ (1 - b / 2) := by ring
        _ = Real.pi * r * (unitMaxwellian v) ^ ((1 : ℝ) / 2) *
              ((unitMaxwellian w) ^ (1 - (1 : ℝ) / 2) * (unitMaxwellian w) ^ ((1 - b) / 2)) := by
                rw [hvP, ← hwP]
        _ = _ := by ring
    calc (unitMaxwellian v) ^ ((1 - b) / 2) *
            ((2 / (Real.sqrt (2 * Real.pi) * r)) *
                Real.exp (-((b * (dot3 v n) ^ 2 + (2 - b) * (dot3 w n) ^ 2) / 4)) -
              Real.pi * r * (unitMaxwellian v) ^ (b / 2) * (unitMaxwellian w) ^ (1 - b / 2))
        = (unitMaxwellian v) ^ ((1 - b) / 2) *
            ((2 / (Real.sqrt (2 * Real.pi) * r)) *
              Real.exp (-((b * (dot3 v n) ^ 2 + (2 - b) * (dot3 w n) ^ 2) / 4))) -
          (unitMaxwellian v) ^ ((1 - b) / 2) *
            (Real.pi * r * (unitMaxwellian v) ^ (b / 2) * (unitMaxwellian w) ^ (1 - b / 2)) :=
            mul_sub _ _ _
      _ = ((2 / (Real.sqrt (2 * Real.pi) * r)) *
              Real.exp (-((1 * (dot3 v n) ^ 2 + (2 - 1) * (dot3 w n) ^ 2) / 4))) *
            (unitMaxwellian w) ^ ((1 - b) / 2) -
          (Real.pi * r * (unitMaxwellian v) ^ ((1 : ℝ) / 2) * (unitMaxwellian w) ^ (1 - (1 : ℝ) / 2)) *
            (unitMaxwellian w) ^ ((1 - b) / 2) := by rw [hGain, hLoss]
      _ = _ := (sub_mul _ _ _).symm

/-- Every `collisionInvariant α b d` is a linear combination of the five functions `invBasis i`. -/
private lemma collisionInvariant_eq_sum_invBasis (α d : ℝ) (b : Vec3) :
    ∃ c : Fin 5 → ℝ, ∀ v : Vec3, collisionInvariant α b d v = ∑ i : Fin 5, c i * invBasis i v := by
  let c : Fin 5 → ℝ := ![α - d, b 0, b 1, b 2, d / Real.sqrt (2 / 3 : ℝ)]
  refine ⟨c, fun v => ?_⟩
  have hsq : Real.sqrt (2 / 3 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  simp only [Fin.sum_univ_five, c, invBasis, collisionInvariant, dot3, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp [hsq]
  ring

/-- If `T` is compact and `id - T` is injective, then `id - T` is invertible and `c * ‖g‖ ≤ ‖(id - T) g‖` with some `c > 0`. The
proof uses Mathlib's Fredholm alternative. -/
private lemma fredholm_unit_and_lower_bound {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {T : X →L[ℝ] X} (hT : IsCompactOperator T)
    (hInj : Function.Injective (ContinuousLinearMap.id ℝ X - T)) :
    IsUnit (ContinuousLinearMap.id ℝ X - T) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ x : X, c * ‖x‖ ≤ ‖(ContinuousLinearMap.id ℝ X - T) x‖ := by
  have hNoEig : ¬ Module.End.HasEigenvalue (T : Module.End ℝ X) (1 : ℝ) := by
    intro hEig
    obtain ⟨v, hv⟩ := hEig.exists_hasEigenvector
    have hTv : T v = v := by simpa using hv.apply_eq_smul
    have h0 : (ContinuousLinearMap.id ℝ X - T) v = (ContinuousLinearMap.id ℝ X - T) 0 := by
      simp [hTv]
    exact hv.2 (hInj h0)
  have hRes : (1 : ℝ) ∈ resolventSet ℝ T :=
    (hT.hasEigenvalue_or_mem_resolventSet one_ne_zero).resolve_left hNoEig
  have hUnit : IsUnit (ContinuousLinearMap.id ℝ X - T) := by
    rw [spectrum.mem_resolventSet_iff] at hRes
    have h1 : (algebraMap ℝ (X →L[ℝ] X)) 1 - T = ContinuousLinearMap.id ℝ X - T := by
      ext x; simp
    rwa [← h1]
  obtain ⟨K, hK⟩ := hT.antilipschitz_of_not_hasEigenvalue one_ne_zero hNoEig
  have hKpos : 0 < (K : ℝ) + 1 := by positivity
  refine ⟨hUnit, ((K : ℝ) + 1)⁻¹, inv_pos.mpr hKpos, fun x => ?_⟩
  have h1 := hK.le_mul_dist x 0
  simp only [dist_zero_right, map_zero] at h1
  have hEq : ‖(T - (1 : ℝ) • 1) x‖ = ‖(ContinuousLinearMap.id ℝ X - T) x‖ := by
    have hneg : (T - (1 : ℝ) • 1) x = -((ContinuousLinearMap.id ℝ X - T) x) := by
      simp [sub_eq_add_neg, add_comm]
    rw [hneg, norm_neg]
  rw [hEq] at h1
  have h2 : ‖x‖ ≤ ((K : ℝ) + 1) * ‖(ContinuousLinearMap.id ℝ X - T) x‖ := by
    nlinarith [norm_nonneg ((ContinuousLinearMap.id ℝ X - T) x)]
  rw [inv_mul_le_iff₀ hKpos]
  linarith

/-- The inverse of `(L + P) λ⁻¹` on `L²(M^b)` for `0 < b ≤ 1` (Lemma 3.1), reduced to `b = 1`. Let `T_b = (K_b - P_b) λ⁻¹`,
with the operators of `concrete_hard_sphere_L2_operators_proof` for `b` and for `1`, whose formulas are listed again.
1. The multiplication `J_b` by `M^{(1-b)/2}` satisfies `J_b K_b = K_1 J_b`, `J_b P_b = P_1 J_b`, `J_b λ⁻¹ = λ⁻¹ J_b`, and
   so `J_b (I - T_b) = (I - T_1) J_b`.
2. If `I - T_1` is injective, then `I - T_b` is injective and invertible, and `c ‖g‖ ≤ ‖(I - T_b) g‖` with some `c > 0`.
3. Suppose that `K_1 ψ_1 i = λ ψ_1 i`, and that `B M M_* (Δh)²` is integrable with integral zero for the continuous `h`
   of every null vector of `λ - K_1`. Then `I - T_1` is injective and `I - T_b` is invertible.

`carleman_three_b1_premises_proof` proves the hypotheses of item 3. -/
theorem concrete_weighted_fredholm_intertwining_and_inversion_proof
    (b : ℝ) (hb0 : 0 < b) (hb1 : b ≤ 1) :
    ∃ (K_b P_b K_1 P_1 invFreqOp J_b : L2Vec3 →L[ℝ] L2Vec3) (φ_b ψ_b ψ_1 : Fin 5 → L2Vec3),
      IsCompactOperator K_b ∧ IsCompactOperator P_b ∧
      IsCompactOperator K_1 ∧ IsCompactOperator P_1 ∧
      Function.Injective invFreqOp ∧ Function.Injective J_b ∧
      (∀ f : L2Vec3, (K_b f : Vec3 → ℝ) =ᵐ[volume] fun v => ∫ w : Vec3, carlemanKernel b v w * f w) ∧
      (∀ i : Fin 5, (φ_b i : Vec3 → ℝ) =ᵐ[volume] fun v => (unitMaxwellian v) ^ (1 - b / 2) * invBasis i v) ∧
      (∀ i : Fin 5, (ψ_b i : Vec3 → ℝ) =ᵐ[volume] fun v => (unitMaxwellian v) ^ (b / 2) * invBasis i v) ∧
      P_b = ∑ i : Fin 5, (innerSL ℝ (φ_b i)).smulRight (ψ_b i) ∧
      (∀ f : L2Vec3, (K_1 f : Vec3 → ℝ) =ᵐ[volume] fun v => ∫ w : Vec3, carlemanKernel 1 v w * f w) ∧
      (∀ i : Fin 5, (ψ_1 i : Vec3 → ℝ) =ᵐ[volume] fun v => (unitMaxwellian v) ^ ((1 : ℝ) / 2) * invBasis i v) ∧
      P_1 = ∑ i : Fin 5, (innerSL ℝ (ψ_1 i)).smulRight (ψ_1 i) ∧
      (∀ f : L2Vec3, (invFreqOp f : Vec3 → ℝ) =ᵐ[volume] fun v => (collisionFreq v)⁻¹ * f v) ∧
      (∀ f : L2Vec3, (J_b f : Vec3 → ℝ) =ᵐ[volume] fun v => (unitMaxwellian v) ^ ((1 - b) / 2) * f v) ∧
      J_b.comp K_b = K_1.comp J_b ∧
      J_b.comp P_b = P_1.comp J_b ∧
      J_b.comp invFreqOp = invFreqOp.comp J_b ∧
      J_b.comp (ContinuousLinearMap.id ℝ L2Vec3 - (K_b - P_b).comp invFreqOp) =
        (ContinuousLinearMap.id ℝ L2Vec3 - (K_1 - P_1).comp invFreqOp).comp J_b ∧
      (Function.Injective (ContinuousLinearMap.id ℝ L2Vec3 - (K_1 - P_1).comp invFreqOp) →
        Function.Injective (ContinuousLinearMap.id ℝ L2Vec3 - (K_b - P_b).comp invFreqOp) ∧
        IsUnit (ContinuousLinearMap.id ℝ L2Vec3 - (K_b - P_b).comp invFreqOp) ∧
        ∃ c : ℝ, 0 < c ∧ ∀ g : L2Vec3,
          c * ‖g‖ ≤ ‖(ContinuousLinearMap.id ℝ L2Vec3 - (K_b - P_b).comp invFreqOp) g‖) ∧
      (((∀ i : Fin 5, (K_1 (ψ_1 i) : Vec3 → ℝ) =ᵐ[volume]
            fun v => collisionFreq v * (ψ_1 i : Vec3 → ℝ) v) ∧
        (∀ u : L2Vec3, ∀ h : Vec3 → ℝ,
          (fun v : Vec3 => ∫ w : Vec3, carlemanKernel 1 v w * u w) =ᵐ[volume]
            (fun v : Vec3 => collisionFreq v * u v) →
          Continuous h →
          (fun v : Vec3 => (unitMaxwellian v) ^ (-(1 : ℝ) / 2) * u v) =ᵐ[volume] h →
          Integrable (collisionDirichletIntegrand h) collisionMeasure3 ∧
          (∫ p, collisionDirichletIntegrand h p ∂collisionMeasure3) = 0)) →
        Function.Injective (ContinuousLinearMap.id ℝ L2Vec3 - (K_1 - P_1).comp invFreqOp) ∧
        IsUnit (ContinuousLinearMap.id ℝ L2Vec3 - (K_b - P_b).comp invFreqOp)) := by
  have hb2 : b < 2 := by linarith
  obtain ⟨K_b, P_b, invFreqOp_b, φ_b, ψ_b,
    hKbComp, hKbRep, _, hφb, hψb, hInnerB, hPbDef, hPbComp, _, _,
    hInvInj_b, _, hInvRep_b, hTbComp, hJOpt⟩ :=
    concrete_hard_sphere_L2_operators_proof b hb0 hb2
  obtain ⟨J_b, hJInj, hJRep⟩ := hJOpt hb1
  obtain ⟨K_1, P_1, invFreqOp_1, φ_1, ψ_1,
    hK1Comp, hK1Rep, hK1Symm, hφ1, hψ1, hInner1, hP1Def, hP1Comp, _, _,
    hInvInj_1, _, hInvRep_1, hT1Comp, _⟩ :=
    concrete_hard_sphere_L2_operators_proof 1 zero_lt_one one_lt_two
  -- invFreqOp is the same operator for b and for 1
  have hInvEq : invFreqOp_b = invFreqOp_1 := by
    ext1 f
    apply Lp.ext_iff.mpr
    filter_upwards [hInvRep_b f, hInvRep_1 f] with v h1 h2
    rw [h1, h2]
  subst hInvEq
  -- 1. J_b ∘ K_b = K_1 ∘ J_b
  have hJK : J_b.comp K_b = K_1.comp J_b := by
    ext1 f
    apply Lp.ext_iff.mpr
    have hK1Jf := hK1Rep (J_b f)
    filter_upwards [hJRep (K_b f), hKbRep f, hK1Jf] with v hvJ hvKb hvK1
    change (J_b (K_b f) : Vec3 → ℝ) v = (K_1 (J_b f) : Vec3 → ℝ) v
    rw [hvJ, hvKb, hvK1, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hJRep f] with w hwJ
    rw [hwJ, ← mul_assoc, carlemanKernel_intertwining_pointwise b v w, mul_assoc]
  -- 2. J_b ∘ P_b = P_1 ∘ J_b
  have hφ1ψ1 : ∀ i : Fin 5, φ_1 i = ψ_1 i := fun i => by
    apply Lp.ext_iff.mpr
    filter_upwards [hφ1 i, hψ1 i] with v h1 h2
    rw [h1, h2]; norm_num
  have hJP : J_b.comp P_b = P_1.comp J_b := by
    ext1 f
    have hJψ : ∀ i : Fin 5, J_b (ψ_b i) = ψ_1 i := fun i => by
      apply Lp.ext_iff.mpr
      filter_upwards [hJRep (ψ_b i), hψb i, hψ1 i] with v hJ hB h1
      rw [hJ, hB, h1, ← mul_assoc, ← Real.rpow_add (unitMaxwellian_pos_cc v)]
      congr 2; ring
    have hInnerMatch : ∀ i : Fin 5, inner ℝ (φ_b i) f = inner ℝ (φ_1 i) (J_b f) := fun i => by
      rw [L2.inner_def, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hφb i, hφ1 i, hJRep f] with v hB h1 hJ
      simp only [RCLike.inner_apply, conj_trivial]
      change (f : Vec3 → ℝ) v * (φ_b i : Vec3 → ℝ) v = (J_b f : Vec3 → ℝ) v * (φ_1 i : Vec3 → ℝ) v
      rw [hB, h1, hJ]
      have hpow : (unitMaxwellian v) ^ ((1 - b) / 2) * (unitMaxwellian v) ^ (1 - (1 : ℝ) / 2) =
          (unitMaxwellian v) ^ (1 - b / 2) := by
        rw [← Real.rpow_add (unitMaxwellian_pos_cc v)]; congr 1; ring
      calc (f : Vec3 → ℝ) v * ((unitMaxwellian v) ^ (1 - b / 2) * invBasis i v)
          = (f : Vec3 → ℝ) v * (((unitMaxwellian v) ^ ((1 - b) / 2) *
              (unitMaxwellian v) ^ (1 - (1 : ℝ) / 2)) * invBasis i v) := by rw [← hpow]
        _ = _ := by ring
    simp only [ContinuousLinearMap.comp_apply, hPbDef, hP1Def, sum_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, map_sum, map_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hJψ i, hInnerMatch i]
  -- 3. J_b ∘ invFreqOp = invFreqOp ∘ J_b
  have hJInv : J_b.comp invFreqOp_b = invFreqOp_b.comp J_b := by
    ext1 f
    apply Lp.ext_iff.mpr
    filter_upwards [hJRep (invFreqOp_b f), hInvRep_b f, hInvRep_b (J_b f), hJRep f] with v h1 h2 h3 h4
    change (J_b (invFreqOp_b f) : Vec3 → ℝ) v = (invFreqOp_b (J_b f) : Vec3 → ℝ) v
    rw [h1, h2, h3, h4]; ring
  -- 4. J_b ∘ (id - T_b) = (id - T_1) ∘ J_b
  have hJT : J_b.comp (ContinuousLinearMap.id ℝ L2Vec3 - (K_b - P_b).comp invFreqOp_b) =
      (ContinuousLinearMap.id ℝ L2Vec3 - (K_1 - P_1).comp invFreqOp_b).comp J_b := by
    ext1 f
    simp only [ContinuousLinearMap.comp_apply, sub_apply,
      ContinuousLinearMap.id_apply]
    have hK := congrFun (congrArg DFunLike.coe hJK) (invFreqOp_b f)
    have hP := congrFun (congrArg DFunLike.coe hJP) (invFreqOp_b f)
    have hI := congrFun (congrArg DFunLike.coe hJInv) f
    simp only [ContinuousLinearMap.comp_apply] at hK hP hI
    rw [map_sub, map_sub, hK, hP, hI]
  -- 5. Reduction from b = 1 injectivity to b injectivity + Fredholm unit + lower bound
  have hReduce : Function.Injective (ContinuousLinearMap.id ℝ L2Vec3 - (K_1 - P_1).comp invFreqOp_b) →
      Function.Injective (ContinuousLinearMap.id ℝ L2Vec3 - (K_b - P_b).comp invFreqOp_b) ∧
      IsUnit (ContinuousLinearMap.id ℝ L2Vec3 - (K_b - P_b).comp invFreqOp_b) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ g : L2Vec3,
        c * ‖g‖ ≤ ‖(ContinuousLinearMap.id ℝ L2Vec3 - (K_b - P_b).comp invFreqOp_b) g‖ := by
    intro hInj1
    have hInjB : Function.Injective (ContinuousLinearMap.id ℝ L2Vec3 - (K_b - P_b).comp invFreqOp_b) := by
      intro g₁ g₂ hEq
      apply hJInj
      apply hInj1
      have h1 := congrFun (congrArg DFunLike.coe hJT) g₁
      have h2 := congrFun (congrArg DFunLike.coe hJT) g₂
      simp only [ContinuousLinearMap.comp_apply] at h1 h2
      rw [← h1, ← h2, hEq]
    obtain ⟨hUnitB, c, hc, hLowB⟩ := fredholm_unit_and_lower_bound hTbComp hInjB
    exact ⟨hInjB, hUnitB, c, hc, hLowB⟩
  -- 6. b = 1 injectivity from K_1 ψ_1 = λ ψ_1 and the vanishing collision form
  have hInj1FromBridge :
      ((∀ i : Fin 5, (K_1 (ψ_1 i) : Vec3 → ℝ) =ᵐ[volume]
          fun v => collisionFreq v * (ψ_1 i : Vec3 → ℝ) v) ∧
       (∀ u : L2Vec3, ∀ h : Vec3 → ℝ,
         (fun v : Vec3 => ∫ w : Vec3, carlemanKernel 1 v w * u w) =ᵐ[volume]
           (fun v : Vec3 => collisionFreq v * u v) →
         Continuous h →
         (fun v : Vec3 => (unitMaxwellian v) ^ (-(1 : ℝ) / 2) * u v) =ᵐ[volume] h →
         Integrable (collisionDirichletIntegrand h) collisionMeasure3 ∧
         (∫ p, collisionDirichletIntegrand h p ∂collisionMeasure3) = 0)) →
      Function.Injective (ContinuousLinearMap.id ℝ L2Vec3 - (K_1 - P_1).comp invFreqOp_b) ∧
      IsUnit (ContinuousLinearMap.id ℝ L2Vec3 - (K_b - P_b).comp invFreqOp_b) := by
    rintro ⟨hK1Inv, hColZero⟩
    obtain ⟨c₁, _c₂, hc₁, _hc₂, hFreq⟩ := collision_freq_comparable_proof
    have hFreqPos : ∀ v : Vec3, 0 < collisionFreq v := fun v => by
      have hw : 1 ≤ weightM v := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [normSq3_nonneg_cc v])
      nlinarith [(hFreq v).1]
    have hInj1 : Function.Injective (ContinuousLinearMap.id ℝ L2Vec3 - (K_1 - P_1).comp invFreqOp_b) := by
      have hLin := ContinuousLinearMap.id ℝ L2Vec3 - (K_1 - P_1).comp invFreqOp_b
      rw [injective_iff_map_eq_zero]
      intro g hg
      set u : L2Vec3 := invFreqOp_b g
      have hgEq : g - K_1 u + P_1 u = 0 := by
        have h1 : g - (K_1 u - P_1 u) = 0 := by
          simpa [sub_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.id_apply, u] using hg
        abel_nf at h1 ⊢
        exact h1
      -- Step 6a: For every i : Fin 5, ⟨ψ_1 i, g - K_1 u⟩ = 0 using K_1 ψ_1 = λ ψ_1 and K_1 symm
      have hOrth : ∀ i : Fin 5, inner ℝ (ψ_1 i) (g - K_1 u) = 0 := fun i => by
        rw [inner_sub_right, ← hK1Symm rfl (ψ_1 i) u, L2.inner_def, L2.inner_def]
        have hEqInt : (fun v : Vec3 => inner ℝ ((ψ_1 i : Vec3 → ℝ) v) ((g : Vec3 → ℝ) v)) =ᵐ[volume]
            fun v => inner ℝ ((K_1 (ψ_1 i) : Vec3 → ℝ) v) ((u : Vec3 → ℝ) v) := by
          filter_upwards [hK1Inv i, hInvRep_b g] with v hKv hIv
          simp only [RCLike.inner_apply, conj_trivial]
          change (g : Vec3 → ℝ) v * (ψ_1 i : Vec3 → ℝ) v = (u : Vec3 → ℝ) v * (K_1 (ψ_1 i) : Vec3 → ℝ) v
          rw [hKv, hIv]
          have hne : collisionFreq v ≠ 0 := (hFreqPos v).ne'
          field_simp [hne]
        rw [integral_congr_ae hEqInt, sub_self]
      -- Step 6b: Therefore ⟨ψ_1 i, u⟩ = ⟨ψ_1 i, P_1 u⟩ = 0 for all i, so P_1 u = 0
      have hInnerU : ∀ i : Fin 5, inner ℝ (φ_1 i) u = 0 := fun i => by
        have h0 : inner ℝ (ψ_1 i) (g - K_1 u + P_1 u) = 0 := by rw [hgEq, inner_zero_right]
        rw [inner_add_right, hOrth i, zero_add] at h0
        have hP1i : inner ℝ (ψ_1 i) (P_1 u) = inner ℝ (φ_1 i) u := by
          simp only [hP1Def, sum_apply, ContinuousLinearMap.smulRight_apply,
            innerSL_apply_apply, inner_sum, inner_smul_right]
          have hdelta : ∀ j : Fin 5, inner ℝ (ψ_1 i) (ψ_1 j) = if i = j then 1 else 0 := fun j => by
            rw [← hφ1ψ1 i]; exact hInner1 i j
          simp_rw [hdelta, mul_ite, mul_one, mul_zero]
          rw [Finset.sum_ite_eq Finset.univ i]
          simp
        rw [← hP1i]; exact h0
      have hPu0 : P_1 u = 0 := by
        simp only [hP1Def, sum_apply, ContinuousLinearMap.smulRight_apply,
          innerSL_apply_apply]
        exact Finset.sum_eq_zero fun i _ => by rw [hInnerU i, zero_smul]
      -- Step 6c: Hence g = K_1 u, so ∫ K_1(v, w) u(w) dw = λ(v) u(v) a.e.
      have hgK1 : g = K_1 u := by
        rw [hPu0, add_zero] at hgEq
        exact sub_eq_zero.mp hgEq
      have hNullU : (fun v : Vec3 => ∫ w : Vec3, carlemanKernel 1 v w * u w) =ᵐ[volume]
          fun v : Vec3 => collisionFreq v * u v := by
        have hEqG : (K_1 u : Vec3 → ℝ) =ᵐ[volume] (g : Vec3 → ℝ) := by rw [← hgK1]
        filter_upwards [hK1Rep u, hEqG, hInvRep_b g] with v hK hG hI
        rw [← hK, hG, hI]
        exact (mul_inv_cancel_left₀ (hFreqPos v).ne' (g v)).symm
      -- Step 6d: hence u =ᵐ √M * collisionInvariant α b d, so u ∈ span{ψ_1 i} = range P_1
      obtain ⟨h, hCont, hAE, hInN⟩ := carleman_L2_nullvector_in_N_from_collision_form_proof u hNullU
      obtain ⟨α, d, bv, _, huInv⟩ := hInN (hColZero u h hNullU hCont hAE)
      obtain ⟨coeffs, hCoeffs⟩ := collisionInvariant_eq_sum_invBasis α d bv
      have huSum : u = ∑ i : Fin 5, coeffs i • ψ_1 i := by
        apply Lp.ext_iff.mpr
        have hSumAE : (∑ i : Fin 5, coeffs i • ψ_1 i : L2Vec3) =ᵐ[volume]
            fun v => ∑ i : Fin 5, coeffs i * (ψ_1 i : Vec3 → ℝ) v := by
          have hAux : ∀ s : Finset (Fin 5),
              ((∑ i ∈ s, coeffs i • ψ_1 i : L2Vec3) : Vec3 → ℝ) =ᵐ[volume]
                fun v => ∑ i ∈ s, coeffs i * (ψ_1 i : Vec3 → ℝ) v := by
            intro s; classical
            induction s using Finset.induction_on with
            | empty =>
              simp only [Finset.sum_empty]
              exact Lp.coeFn_zero ℝ 2 volume
            | @insert a s ha ih =>
              simp only [Finset.sum_insert ha]
              filter_upwards [Lp.coeFn_add (coeffs a • ψ_1 a) (∑ i ∈ s, coeffs i • ψ_1 i),
                Lp.coeFn_smul (coeffs a) (ψ_1 a), ih] with v hadd hsm hs
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hadd hsm ⊢
              rw [hadd, hsm, hs]
          exact hAux Finset.univ
        have hAllψ : ∀ᵐ v : Vec3 ∂volume, ∀ i : Fin 5,
            (ψ_1 i : Vec3 → ℝ) v = (unitMaxwellian v) ^ ((1 : ℝ) / 2) * invBasis i v :=
          ae_all_iff.mpr hψ1
        filter_upwards [huInv, hSumAE, hAllψ] with v hv1 hv2 hvψ
        rw [hv1, hv2, hCoeffs v, Real.sqrt_eq_rpow, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hvψ i]; ring
      -- Step 6e: P_1 fixes every ψ_1 i, hence u = P_1 u = 0, so g = 0
      have hP1Fix : P_1 u = u := by
        rw [huSum]
        simp only [map_sum, map_smul]
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        simp only [hP1Def, sum_apply, ContinuousLinearMap.smulRight_apply,
          innerSL_apply_apply, hInner1, ite_smul, one_smul, zero_smul]
        rw [Finset.sum_ite_eq' Finset.univ j]
        simp
      have hu0 : u = 0 := by rw [← hP1Fix, hPu0]
      exact hInvInj_b (by simpa [u] using hu0)
    exact ⟨hInj1, (hReduce hInj1).2.1⟩
  have hP1Eq : P_1 = ∑ i : Fin 5, (innerSL ℝ (ψ_1 i)).smulRight (ψ_1 i) := by
    rw [hP1Def]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hφ1ψ1 i]
  exact ⟨K_b, P_b, K_1, P_1, invFreqOp_b, J_b, φ_b, ψ_b, ψ_1,
    hKbComp, hPbComp, hK1Comp, hP1Comp, hInvInj_b, hJInj,
    hKbRep, hφb, hψb, hPbDef, hK1Rep, hψ1, hP1Eq, hInvRep_b, hJRep,
    hJK, hJP, hJInv, hJT, hReduce, hInj1FromBridge⟩

/-! ### The spectral gap and the bounded inverse of `L` on `L²(ℝ³)` -/

/-- Let `S` be a symmetric bounded operator with `⟨x, S x⟩ ≥ 0` and `c ‖x‖ ≤ ‖S x‖` for some `c > 0`. Then
`c₀ ‖w‖² ≤ ⟨w, S w⟩` with some `c₀ > 0`. -/
private lemma selfAdjoint_posSemidef_spectral_gap {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (S : H →L[ℝ] H)
    (hSymm : ∀ x y : H, inner ℝ (S x) y = inner ℝ x (S y))
    (hPos : ∀ x : H, 0 ≤ inner ℝ x (S x))
    {c : ℝ} (hc : 0 < c) (hLow : ∀ x : H, c * ‖x‖ ≤ ‖S x‖) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ w : H, c₀ * ‖w‖ ^ 2 ≤ inner ℝ w (S w) := by
  let M : ℝ := ‖S‖ + 1
  have hMpos : 0 < M := by positivity
  refine ⟨c ^ 2 / M, by positivity, fun w => ?_⟩
  by_cases hw : w = 0
  · subst hw; simp
  · have hwnPos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hSwPos : 0 < ‖S w‖ := lt_of_lt_of_le (mul_pos hc hwnPos) (hLow w)
    -- Generalized Cauchy-Schwarz for positive semidefinite symmetric form B(x, y) = ⟨x, S y⟩:
    -- ⟨w, S (S w)⟩² ≤ ⟨w, S w⟩ * ⟨S w, S (S w)⟩
    have hCS : (inner ℝ w (S (S w))) ^ 2 ≤ inner ℝ w (S w) * inner ℝ (S w) (S (S w)) := by
      have hQuad : ∀ t : ℝ, 0 ≤ inner ℝ (w + t • S w) (S (w + t • S w)) := fun t => hPos _
      have hExp : ∀ t : ℝ, inner ℝ (w + t • S w) (S (w + t • S w)) =
          inner ℝ w (S w) + 2 * t * inner ℝ w (S (S w)) + t ^ 2 * inner ℝ (S w) (S (S w)) := fun t => by
        rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
          inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
        simp only [conj_trivial]
        have hsw : inner ℝ (S w) (S w) = inner ℝ w (S (S w)) := hSymm w (S w)
        rw [hsw]; ring
      set a := inner ℝ (S w) (S (S w))
      set b := inner ℝ w (S (S w))
      set d := inner ℝ w (S w)
      have ha : 0 ≤ a := hPos (S w)
      have hd : 0 ≤ d := hPos w
      by_cases ha0 : a = 0
      · have hlin : ∀ t : ℝ, 0 ≤ d + 2 * t * b := fun t => by
          have := hQuad t; rw [hExp t, ha0] at this; linarith
        have hb0 : b = 0 := by
          by_contra hbne
          have h1 := hlin (-(d + 1) / (2 * b))
          have hmul : 2 * (-(d + 1) / (2 * b)) * b = -(d + 1) := by field_simp [hbne]
          linarith
        rw [hb0, ha0]; norm_num
      · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have hmin := hQuad (-b / a)
        rw [hExp (-b / a)] at hmin
        have hcomb : d + 2 * (-b / a) * b + (-b / a) ^ 2 * a = (d * a - b ^ 2) / a := by
          field_simp [hapos.ne']; ring
        rw [hcomb, div_nonneg_iff] at hmin
        rcases hmin with ⟨h1, _⟩ | ⟨_, h2⟩
        · linarith
        · linarith
    have hLhs : inner ℝ w (S (S w)) = ‖S w‖ ^ 2 := by
      rw [← hSymm w (S w), real_inner_self_eq_norm_sq]
    have hRhs : inner ℝ (S w) (S (S w)) ≤ M * ‖S w‖ ^ 2 := by
      calc inner ℝ (S w) (S (S w))
          ≤ ‖S w‖ * ‖S (S w)‖ := real_inner_le_norm _ _
        _ ≤ ‖S w‖ * (‖S‖ * ‖S w‖) :=
            mul_le_mul_of_nonneg_left (S.le_opNorm (S w)) (norm_nonneg _)
        _ = ‖S‖ * ‖S w‖ ^ 2 := by ring
        _ ≤ M * ‖S w‖ ^ 2 := by nlinarith [sq_nonneg ‖S w‖]
    have h4 : (‖S w‖ ^ 2) ^ 2 ≤ inner ℝ w (S w) * (M * ‖S w‖ ^ 2) :=
      calc (‖S w‖ ^ 2) ^ 2 = (inner ℝ w (S (S w))) ^ 2 := by rw [hLhs]
        _ ≤ inner ℝ w (S w) * inner ℝ (S w) (S (S w)) := hCS
        _ ≤ inner ℝ w (S w) * (M * ‖S w‖ ^ 2) := mul_le_mul_of_nonneg_left hRhs (hPos w)
    have hSw2Pos : 0 < ‖S w‖ ^ 2 := sq_pos_of_pos hSwPos
    have h2 : ‖S w‖ ^ 2 ≤ M * inner ℝ w (S w) := by
      nlinarith [h4, hSw2Pos]
    have hc2 : c ^ 2 * ‖w‖ ^ 2 ≤ ‖S w‖ ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) (hLow w) 2
      simpa [mul_pow] using this
    rw [div_mul_eq_mul_div, div_le_iff₀ hMpos]
    linarith

private lemma mulOpL2_memLp_cc (m : Vec3 → ℝ) (hmMeas : Measurable m)
    {C : ℝ} (_hC : 0 ≤ C) (hmBound : ∀ v : Vec3, |m v| ≤ C) (f : L2Vec3) :
    MemLp (fun v : Vec3 => m v * f v) 2 (volume : Measure Vec3) := by
  have hf := Lp.memLp f
  refine MemLp.mono' (hf.norm.const_mul C) (hmMeas.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  filter_upwards with v
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hmBound v) (abs_nonneg _)

private noncomputable def mulOpL2_cc (m : Vec3 → ℝ) (hmMeas : Measurable m)
    {C : ℝ} (hC : 0 ≤ C) (hmBound : ∀ v : Vec3, |m v| ≤ C) : L2Vec3 →L[ℝ] L2Vec3 := by
  let L : L2Vec3 →ₗ[ℝ] L2Vec3 :=
    { toFun := fun f => (mulOpL2_memLp_cc m hmMeas hC hmBound f).toLp (fun v => m v * f v)
      map_add' := fun f g => by
        apply Lp.ext_iff.mpr
        filter_upwards [(mulOpL2_memLp_cc m hmMeas hC hmBound (f + g)).coeFn_toLp,
          (mulOpL2_memLp_cc m hmMeas hC hmBound f).coeFn_toLp,
          (mulOpL2_memLp_cc m hmMeas hC hmBound g).coeFn_toLp,
          Lp.coeFn_add f g,
          Lp.coeFn_add ((mulOpL2_memLp_cc m hmMeas hC hmBound f).toLp _)
            ((mulOpL2_memLp_cc m hmMeas hC hmBound g).toLp _)]
          with v hfg hf hg hadd1 hadd2
        change ((mulOpL2_memLp_cc m hmMeas hC hmBound (f + g)).toLp _ : Vec3 → ℝ) v =
          (((mulOpL2_memLp_cc m hmMeas hC hmBound f).toLp _ +
            (mulOpL2_memLp_cc m hmMeas hC hmBound g).toLp _ : L2Vec3) : Vec3 → ℝ) v
        rw [hfg, hadd2, Pi.add_apply, hf, hg, hadd1, Pi.add_apply]; ring
      map_smul' := fun c f => by
        apply Lp.ext_iff.mpr
        filter_upwards [(mulOpL2_memLp_cc m hmMeas hC hmBound (c • f)).coeFn_toLp,
          (mulOpL2_memLp_cc m hmMeas hC hmBound f).coeFn_toLp,
          Lp.coeFn_smul c f,
          Lp.coeFn_smul c ((mulOpL2_memLp_cc m hmMeas hC hmBound f).toLp _)]
          with v hcf hf hsm1 hsm2
        change ((mulOpL2_memLp_cc m hmMeas hC hmBound (c • f)).toLp _ : Vec3 → ℝ) v =
          ((c • (mulOpL2_memLp_cc m hmMeas hC hmBound f).toLp _ : L2Vec3) : Vec3 → ℝ) v
        rw [hcf, hsm2, Pi.smul_apply, hf, hsm1, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring }
  refine L.mkContinuous C fun f => ?_
  have hle : eLpNorm (fun v : Vec3 => m v * f v) 2 volume ≤ eLpNorm (fun v : Vec3 => C * f v) 2 volume := by
    refine eLpNorm_mono_ae (mulOpL2_memLp_cc m hmMeas hC hmBound f).aestronglyMeasurable (ae_of_all _ fun v => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hC]
    exact mul_le_mul_of_nonneg_right (hmBound v) (abs_nonneg _)
  have h1 : ‖L f‖ = (eLpNorm (fun v : Vec3 => m v * f v) 2 volume).toReal := by
    change ‖(mulOpL2_memLp_cc m hmMeas hC hmBound f).toLp (fun v => m v * f v)‖ = _
    rw [Lp.norm_def, eLpNorm_congr_ae (mulOpL2_memLp_cc m hmMeas hC hmBound f).coeFn_toLp]
  have h2 : (eLpNorm (fun v : Vec3 => C * f v) 2 volume).toReal = C * ‖f‖ := by
    have hsm : (fun v : Vec3 => C * f v) = C • (f : Vec3 → ℝ) := rfl
    rw [hsm, eLpNorm_const_smul, ENNReal.toReal_mul, Real.enorm_eq_ofReal hC,
      ENNReal.toReal_ofReal hC, ← Lp.norm_def]
  rw [h1, ← h2]
  exact ENNReal.toReal_mono ((Lp.memLp f).const_mul C).eLpNorm_ne_top hle

private lemma mulOpL2_cc_coeFn (m : Vec3 → ℝ) (hmMeas : Measurable m)
    {C : ℝ} (hC : 0 ≤ C) (hmBound : ∀ v : Vec3, |m v| ≤ C) (f : L2Vec3) :
    (mulOpL2_cc m hmMeas hC hmBound f : Vec3 → ℝ) =ᵐ[volume] fun v => m v * f v :=
  (mulOpL2_memLp_cc m hmMeas hC hmBound f).coeFn_toLp

private lemma mulOpL2_cc_symm (m : Vec3 → ℝ) (hmMeas : Measurable m)
    {C : ℝ} (hC : 0 ≤ C) (hmBound : ∀ v : Vec3, |m v| ≤ C) (f g : L2Vec3) :
    inner ℝ (mulOpL2_cc m hmMeas hC hmBound f) g = inner ℝ f (mulOpL2_cc m hmMeas hC hmBound g) := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [mulOpL2_cc_coeFn m hmMeas hC hmBound f, mulOpL2_cc_coeFn m hmMeas hC hmBound g] with v hfv hgv
  simp only [RCLike.inner_apply, conj_trivial]
  rw [hfv, hgv]; ring

private lemma mulOpL2_cc_injective_of_pos (m : Vec3 → ℝ) (hmMeas : Measurable m)
    {C : ℝ} (hC : 0 ≤ C) (hmBound : ∀ v : Vec3, |m v| ≤ C) (hmPos : ∀ v : Vec3, 0 < m v) :
    Function.Injective (mulOpL2_cc m hmMeas hC hmBound) := by
  intro f g hfg
  apply Lp.ext_iff.mpr
  have hEq : (mulOpL2_cc m hmMeas hC hmBound f : Vec3 → ℝ) =ᵐ[volume]
      (mulOpL2_cc m hmMeas hC hmBound g : Vec3 → ℝ) := by rw [hfg]
  filter_upwards [mulOpL2_cc_coeFn m hmMeas hC hmBound f, mulOpL2_cc_coeFn m hmMeas hC hmBound g, hEq]
    with v hfv hgv heq
  exact mul_left_cancel₀ (hmPos v).ne' (by linarith)

private noncomputable def unitToCLM {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (u : (X →L[ℝ] X)ˣ) : X ≃L[ℝ] X :=
  { toLinearEquiv :=
      { toFun := u.val
        invFun := u.inv
        left_inv := fun x => congrArg (fun f : X →L[ℝ] X => f x) u.inv_mul
        right_inv := fun x => congrArg (fun f : X →L[ℝ] X => f x) u.mul_inv
        map_add' := u.val.map_add
        map_smul' := u.val.map_smul }
    continuous_toFun := u.val.continuous
    continuous_invFun := u.inv.continuous }

private lemma unitToCLM_toCLM {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (u : (X →L[ℝ] X)ˣ) : (unitToCLM u).toContinuousLinearMap = u.val := rfl

private lemma unitToCLM_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (u : (X →L[ℝ] X)ˣ) (x : X) : unitToCLM u x = u.val x := rfl

private lemma unitToCLM_symm_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (u : (X →L[ℝ] X)ˣ) (x : X) : (unitToCLM u).symm x = u.inv x := rfl

private lemma concrete_sqrtInvFreqOp_exists
    (invFreqOp : L2Vec3 →L[ℝ] L2Vec3)
    (hInvRep : ∀ f : L2Vec3, (invFreqOp f : Vec3 → ℝ) =ᵐ[volume] fun v => (collisionFreq v)⁻¹ * f v) :
    ∃ sqrtInvFreqOp : L2Vec3 →L[ℝ] L2Vec3,
      Function.Injective sqrtInvFreqOp ∧
      (∀ x y : L2Vec3, inner ℝ (sqrtInvFreqOp x) y = inner ℝ x (sqrtInvFreqOp y)) ∧
      (∀ f : L2Vec3, (sqrtInvFreqOp f : Vec3 → ℝ) =ᵐ[volume]
        fun v => (Real.sqrt (collisionFreq v))⁻¹ * f v) ∧
      sqrtInvFreqOp.comp sqrtInvFreqOp = invFreqOp := by
  obtain ⟨c₁, _c₂, hc₁, _hc₂, hFreq⟩ := collision_freq_comparable_proof
  have hFreqPos : ∀ v : Vec3, 0 < collisionFreq v := fun v => by
    have hw : 1 ≤ weightM v := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [normSq3_nonneg_cc v])
    nlinarith [(hFreq v).1]
  have hFreqMeas : Measurable collisionFreq := by
    have hF : Measurable (fun p : Vec3 × (ℝ × (ℝ × ℝ)) =>
        norm3 (sub3 p.1 ![p.2.1, p.2.2.1, p.2.2.2]) * unitMaxwellian ![p.2.1, p.2.2.1, p.2.2.2]) := by
      have hvec : Continuous (fun q : ℝ × (ℝ × ℝ) => (![q.1, q.2.1, q.2.2] : Vec3)) :=
        continuous_pi fun i => by fin_cases i <;> fun_prop
      have hsub : Continuous (fun p : Vec3 × (ℝ × (ℝ × ℝ)) => sub3 p.1 ![p.2.1, p.2.2.1, p.2.2.2]) :=
        continuous_pi fun i => ((continuous_apply i).comp continuous_fst).sub
          ((continuous_apply i).comp (hvec.comp continuous_snd))
      have hnorm : Continuous (fun p : Vec3 × (ℝ × (ℝ × ℝ)) => norm3 (sub3 p.1 ![p.2.1, p.2.2.1, p.2.2.2])) :=
        Real.continuous_sqrt.comp (by
          unfold normSq3 dot3
          exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hsub).mul ((continuous_apply i).comp hsub))
      have hM : Continuous (fun p : Vec3 × (ℝ × (ℝ × ℝ)) => unitMaxwellian ![p.2.1, p.2.2.1, p.2.2.2]) := by
        have hns : Continuous (fun v : Vec3 => normSq3 v) := by unfold normSq3 dot3; fun_prop
        exact (continuous_const.mul (Real.continuous_exp.comp ((hns.neg).div_const 2))).comp (hvec.comp continuous_snd)
      exact (hnorm.mul hM).measurable
    have hStep1 : Measurable (fun p : Vec3 × (ℝ × ℝ) =>
        ∫ z : ℝ, norm3 (sub3 p.1 ![p.2.1, p.2.2, z]) * unitMaxwellian ![p.2.1, p.2.2, z]) := by
      have hCur : Measurable (Function.uncurry fun (p : Vec3 × (ℝ × ℝ)) (z : ℝ) =>
          norm3 (sub3 p.1 ![p.2.1, p.2.2, z]) * unitMaxwellian ![p.2.1, p.2.2, z]) := by
        have hMap : Measurable (fun q : (Vec3 × (ℝ × ℝ)) × ℝ => (q.1.1, (q.1.2.1, (q.1.2.2, q.2)))) := by
          fun_prop
        exact hF.comp hMap
      exact hCur.stronglyMeasurable.integral_prod_right.measurable
    have hStep2 : Measurable (fun p : Vec3 × ℝ =>
        ∫ y : ℝ, ∫ z : ℝ, norm3 (sub3 p.1 ![p.2, y, z]) * unitMaxwellian ![p.2, y, z]) := by
      have hCur : Measurable (Function.uncurry fun (p : Vec3 × ℝ) (y : ℝ) =>
          ∫ z : ℝ, norm3 (sub3 p.1 ![p.2, y, z]) * unitMaxwellian ![p.2, y, z]) := by
        have hMap : Measurable (fun q : (Vec3 × ℝ) × ℝ => (q.1.1, (q.1.2, q.2))) := by fun_prop
        exact hStep1.comp hMap
      exact hCur.stronglyMeasurable.integral_prod_right.measurable
    have hStep3 : Measurable (fun v : Vec3 =>
        ∫ x : ℝ, ∫ y : ℝ, ∫ z : ℝ, norm3 (sub3 v ![x, y, z]) * unitMaxwellian ![x, y, z]) :=
      hStep2.stronglyMeasurable.integral_prod_right.measurable
    exact measurable_const.mul hStep3
  have hSqrtInvMeas : Measurable (fun v : Vec3 => (Real.sqrt (collisionFreq v))⁻¹) :=
    (Real.continuous_sqrt.measurable.comp hFreqMeas).inv
  have hSqrtInvBound : ∀ v : Vec3, |(Real.sqrt (collisionFreq v))⁻¹| ≤ (Real.sqrt c₁)⁻¹ := fun v => by
    rw [abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (hFreqPos v)))]
    have hw : 1 ≤ weightM v := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [normSq3_nonneg_cc v])
    exact inv_anti₀ (Real.sqrt_pos.mpr hc₁) (Real.sqrt_le_sqrt (by nlinarith [(hFreq v).1]))
  let sqrtInvFreqOp : L2Vec3 →L[ℝ] L2Vec3 :=
    mulOpL2_cc (fun v => (Real.sqrt (collisionFreq v))⁻¹) hSqrtInvMeas
      (inv_nonneg.mpr (Real.sqrt_nonneg _)) hSqrtInvBound
  have hSqrtInvRep : ∀ f : L2Vec3, (sqrtInvFreqOp f : Vec3 → ℝ) =ᵐ[volume]
      fun v => (Real.sqrt (collisionFreq v))⁻¹ * f v :=
    mulOpL2_cc_coeFn _ hSqrtInvMeas _ hSqrtInvBound
  refine ⟨sqrtInvFreqOp,
    mulOpL2_cc_injective_of_pos _ hSqrtInvMeas _ hSqrtInvBound
      (fun v => inv_pos.mpr (Real.sqrt_pos.mpr (hFreqPos v))),
    mulOpL2_cc_symm _ hSqrtInvMeas _ hSqrtInvBound,
    hSqrtInvRep, ?_⟩
  ext1 f
  apply Lp.ext_iff.mpr
  filter_upwards [hSqrtInvRep (sqrtInvFreqOp f), hSqrtInvRep f, hInvRep f] with v h1 h2 h3
  change (sqrtInvFreqOp (sqrtInvFreqOp f) : Vec3 → ℝ) v = (invFreqOp f : Vec3 → ℝ) v
  rw [h1, h2, h3, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt (hFreqPos v).le]

/-- The spectral gap and the inverse of `L` for `b = 1` on `L²(ℝ³)` (Lemma 3.1), under hypotheses that are listed here. Let
`K_1`, `P_1`, `λ⁻¹` and `λ^{-1/2}` be the operators with the displayed formulas, and
`S = I - λ^{-1/2} (K_1 - P_1) λ^{-1/2}`. Then `S` is symmetric. Suppose that `I - (K_1 - P_1) λ⁻¹` is injective and that
`⟨w, w - λ^{-1/2} K_1 λ^{-1/2} w⟩ ≥ 0` for all `w`. Then:
1. `S` is invertible, and `c₀ ‖w‖² ≤ ⟨w, S w⟩` with some `c₀ > 0`;
2. `c₀ ‖w‖² ≤ ⟨w, w - λ^{-1/2} K_1 λ^{-1/2} w⟩` for all `w` with `P_1 λ^{-1/2} w = 0`;
3. the operator `invLP_op = λ^{-1/2} S⁻¹ λ^{-1/2}` is symmetric, and `⟨f, invLP_op f⟩ > 0` for `f ≠ 0`;
4. if also `K_1 ψ_1 i = λ ψ_1 i`, then for every `f` with `P_1 f = 0` the function `u = invLP_op f` is the only one with
   `P_1 u = 0` and `λ u - K_1 u = f`.

The hypotheses hold by `carleman_three_b1_premises_proof` and
`concrete_weighted_fredholm_intertwining_and_inversion_proof`. -/
theorem concrete_L2_boltzmann_spectral_gap_and_inverse_proof :
    ∃ (K_1 P_1 invFreqOp sqrtInvFreqOp : L2Vec3 →L[ℝ] L2Vec3) (ψ_1 : Fin 5 → L2Vec3),
      IsCompactOperator K_1 ∧ IsCompactOperator P_1 ∧
      Function.Injective invFreqOp ∧ Function.Injective sqrtInvFreqOp ∧
      sqrtInvFreqOp.comp sqrtInvFreqOp = invFreqOp ∧
      (∀ f : L2Vec3, (K_1 f : Vec3 → ℝ) =ᵐ[volume] fun v => ∫ w : Vec3, carlemanKernel 1 v w * f w) ∧
      (∀ i : Fin 5, (ψ_1 i : Vec3 → ℝ) =ᵐ[volume] fun v => (unitMaxwellian v) ^ ((1 : ℝ) / 2) * invBasis i v) ∧
      P_1 = ∑ i : Fin 5, (innerSL ℝ (ψ_1 i)).smulRight (ψ_1 i) ∧
      (∀ f : L2Vec3, (invFreqOp f : Vec3 → ℝ) =ᵐ[volume] fun v => (collisionFreq v)⁻¹ * f v) ∧
      (∀ f : L2Vec3, (sqrtInvFreqOp f : Vec3 → ℝ) =ᵐ[volume]
        fun v => (Real.sqrt (collisionFreq v))⁻¹ * f v) ∧
      let S : L2Vec3 →L[ℝ] L2Vec3 :=
        ContinuousLinearMap.id ℝ L2Vec3 - sqrtInvFreqOp.comp ((K_1 - P_1).comp sqrtInvFreqOp)
      (∀ x y : L2Vec3, inner ℝ (S x) y = inner ℝ x (S y)) ∧
      (Function.Injective (ContinuousLinearMap.id ℝ L2Vec3 - (K_1 - P_1).comp invFreqOp) →
       (∀ w : L2Vec3, 0 ≤ inner ℝ w (w - sqrtInvFreqOp (K_1 (sqrtInvFreqOp w)))) →
       ∃ (S_equiv : L2Vec3 ≃L[ℝ] L2Vec3) (invLP_op : L2Vec3 →L[ℝ] L2Vec3) (c₀ : ℝ),
         0 < c₀ ∧
         S_equiv.toContinuousLinearMap = S ∧
         invLP_op = sqrtInvFreqOp.comp (S_equiv.symm.toContinuousLinearMap.comp sqrtInvFreqOp) ∧
         (∀ w : L2Vec3, c₀ * ‖w‖ ^ 2 ≤ inner ℝ w (S w)) ∧
         (∀ w : L2Vec3, P_1 (sqrtInvFreqOp w) = 0 →
           c₀ * ‖w‖ ^ 2 ≤ inner ℝ w (w - sqrtInvFreqOp (K_1 (sqrtInvFreqOp w)))) ∧
         (∀ f g : L2Vec3, inner ℝ (invLP_op f) g = inner ℝ f (invLP_op g)) ∧
         (∀ f : L2Vec3, f ≠ 0 → 0 < inner ℝ f (invLP_op f)) ∧
         ((∀ i : Fin 5, (K_1 (ψ_1 i) : Vec3 → ℝ) =ᵐ[volume]
             fun v => collisionFreq v * (ψ_1 i : Vec3 → ℝ) v) →
           ∀ f : L2Vec3, P_1 f = 0 →
             P_1 (invLP_op f) = 0 ∧
             (fun v : Vec3 => collisionFreq v * (invLP_op f : Vec3 → ℝ) v -
               ∫ w : Vec3, carlemanKernel 1 v w * (invLP_op f : Vec3 → ℝ) w) =ᵐ[volume]
               (f : Vec3 → ℝ) ∧
             ∀ u' : L2Vec3, P_1 u' = 0 →
               (fun v : Vec3 => collisionFreq v * (u' : Vec3 → ℝ) v -
                 ∫ w : Vec3, carlemanKernel 1 v w * (u' : Vec3 → ℝ) w) =ᵐ[volume]
                 (f : Vec3 → ℝ) →
               u' = invLP_op f)) := by
  obtain ⟨K_1, P_1, invFreqOp, φ_1, ψ_1,
    hK1Comp, hK1Rep, hK1Symm, hφ1, hψ1, hInner1, hP1Def, hP1Comp, hP1Idem, hP1Symm,
    hInvInj, _hInvSymm, hInvRep, _hT1Comp, _⟩ :=
    concrete_hard_sphere_L2_operators_proof 1 zero_lt_one one_lt_two
  have hφ1ψ1 : ∀ i : Fin 5, φ_1 i = ψ_1 i := fun i => by
    apply Lp.ext_iff.mpr
    filter_upwards [hφ1 i, hψ1 i] with v h1 h2
    rw [h1, h2]; norm_num
  have hP1Eq : P_1 = ∑ i : Fin 5, (innerSL ℝ (ψ_1 i)).smulRight (ψ_1 i) := by
    rw [hP1Def]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hφ1ψ1 i]
  obtain ⟨c₁, _c₂, hc₁, _hc₂, hFreq⟩ := collision_freq_comparable_proof
  have hFreqPos : ∀ v : Vec3, 0 < collisionFreq v := fun v => by
    have hw : 1 ≤ weightM v := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [normSq3_nonneg_cc v])
    nlinarith [(hFreq v).1]
  obtain ⟨sqrtInvFreqOp, hSqrtInvInj, hSqrtInvSymm, hSqrtInvRep, hSqComp⟩ :=
    concrete_sqrtInvFreqOp_exists invFreqOp hInvRep
  let A : L2Vec3 →L[ℝ] L2Vec3 := sqrtInvFreqOp.comp ((K_1 - P_1).comp sqrtInvFreqOp)
  let S : L2Vec3 →L[ℝ] L2Vec3 := ContinuousLinearMap.id ℝ L2Vec3 - A
  have hAComp : IsCompactOperator A := ((hK1Comp.sub hP1Comp).comp_clm sqrtInvFreqOp).clm_comp sqrtInvFreqOp
  have hSSymm : ∀ x y : L2Vec3, inner ℝ (S x) y = inner ℝ x (S y) := fun x y => by
    simp only [S, A, sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, inner_sub_left, inner_sub_right]
    congr 1
    calc inner ℝ (sqrtInvFreqOp (K_1 (sqrtInvFreqOp x) - P_1 (sqrtInvFreqOp x))) y
        = inner ℝ (K_1 (sqrtInvFreqOp x) - P_1 (sqrtInvFreqOp x)) (sqrtInvFreqOp y) :=
            hSqrtInvSymm _ y
      _ = inner ℝ (K_1 (sqrtInvFreqOp x)) (sqrtInvFreqOp y) -
            inner ℝ (P_1 (sqrtInvFreqOp x)) (sqrtInvFreqOp y) := inner_sub_left _ _ _
      _ = inner ℝ (sqrtInvFreqOp x) (K_1 (sqrtInvFreqOp y)) -
            inner ℝ (sqrtInvFreqOp x) (P_1 (sqrtInvFreqOp y)) := by
            rw [hK1Symm rfl, hP1Symm rfl]
      _ = inner ℝ (sqrtInvFreqOp x) (K_1 (sqrtInvFreqOp y) - P_1 (sqrtInvFreqOp y)) :=
            (inner_sub_right _ _ _).symm
      _ = inner ℝ x (sqrtInvFreqOp (K_1 (sqrtInvFreqOp y) - P_1 (sqrtInvFreqOp y))) :=
            hSqrtInvSymm x _
  refine ⟨K_1, P_1, invFreqOp, sqrtInvFreqOp, ψ_1,
    hK1Comp, hP1Comp, hInvInj, hSqrtInvInj, hSqComp, hK1Rep, hψ1, hP1Eq, hInvRep, hSqrtInvRep, hSSymm, ?_⟩
  intro hInjT1 hPosForm
  -- 1. Injectivity of S from injectivity of id - (K_1 - P_1) ∘ invFreqOp
  have hInjS : Function.Injective S := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have hwEq : w = sqrtInvFreqOp ((K_1 - P_1) (sqrtInvFreqOp w)) := by
      have h1 : w - sqrtInvFreqOp ((K_1 - P_1) (sqrtInvFreqOp w)) = 0 := by
        simpa [S, A, sub_apply, ContinuousLinearMap.id_apply,
          ContinuousLinearMap.comp_apply] using hw
      exact sub_eq_zero.mp h1
    let g : L2Vec3 := (K_1 - P_1) (sqrtInvFreqOp w)
    have hInvG : invFreqOp g = sqrtInvFreqOp w := by
      have h1 := congrFun (congrArg DFunLike.coe hSqComp) g
      simp only [ContinuousLinearMap.comp_apply] at h1
      rw [← h1, ← hwEq]
    have hg0 : (ContinuousLinearMap.id ℝ L2Vec3 - (K_1 - P_1).comp invFreqOp) g = 0 := by
      change g - (K_1 - P_1) (invFreqOp g) = 0
      rw [hInvG]
      exact sub_self g
    have hgZero : g = 0 := hInjT1 (by simpa using hg0)
    rw [hwEq]; change sqrtInvFreqOp g = 0; rw [hgZero, map_zero]
  -- 2. The Fredholm alternative gives IsUnit S (hence ContinuousLinearEquiv S_equiv) and the lower bound with c > 0
  obtain ⟨hUnitS, c, hc, hLowS⟩ := fredholm_unit_and_lower_bound hAComp hInjS
  obtain ⟨uS, huS⟩ := hUnitS
  let S_equiv : L2Vec3 ≃L[ℝ] L2Vec3 := unitToCLM uS
  have hSEquivEq : S_equiv.toContinuousLinearMap = S := by
    rw [unitToCLM_toCLM]; exact huS
  have hSEquivApply : ∀ x : L2Vec3, S_equiv x = S x := fun x => by
    rw [unitToCLM_apply, huS]
  -- 3. Positive semidefiniteness of S: ⟨w, S w⟩ = ⟨w, (I - λ^{-1/2} K_1 λ^{-1/2}) w⟩ + ‖P_1 (λ^{-1/2} w)‖² ≥ 0
  have hSPos : ∀ w : L2Vec3, 0 ≤ inner ℝ w (S w) := fun w => by
    have hSplit : inner ℝ w (S w) =
        inner ℝ w (w - sqrtInvFreqOp (K_1 (sqrtInvFreqOp w))) +
          ‖P_1 (sqrtInvFreqOp w)‖ ^ 2 := by
      have hP1Sq : inner ℝ w (sqrtInvFreqOp (P_1 (sqrtInvFreqOp w))) =
          ‖P_1 (sqrtInvFreqOp w)‖ ^ 2 := by
        rw [← hSqrtInvSymm]
        have hIdem : P_1 (P_1 (sqrtInvFreqOp w)) = P_1 (sqrtInvFreqOp w) :=
          congrFun (congrArg DFunLike.coe hP1Idem) (sqrtInvFreqOp w)
        calc inner ℝ (sqrtInvFreqOp w) (P_1 (sqrtInvFreqOp w))
            = inner ℝ (sqrtInvFreqOp w) (P_1 (P_1 (sqrtInvFreqOp w))) := by rw [hIdem]
          _ = inner ℝ (P_1 (sqrtInvFreqOp w)) (P_1 (sqrtInvFreqOp w)) := (hP1Symm rfl _ _).symm
          _ = ‖P_1 (sqrtInvFreqOp w)‖ ^ 2 := real_inner_self_eq_norm_sq _
      have hSw : S w = (w - sqrtInvFreqOp (K_1 (sqrtInvFreqOp w))) +
          sqrtInvFreqOp (P_1 (sqrtInvFreqOp w)) := by
        simp only [S, A, sub_apply, ContinuousLinearMap.id_apply,
          ContinuousLinearMap.comp_apply, map_sub]
        abel
      rw [hSw, inner_add_right, hP1Sq]
    rw [hSplit]
    exact add_nonneg (hPosForm w) (sq_nonneg _)
  -- 4. The spectral gap
  obtain ⟨c₀, hc₀, hGap⟩ := selfAdjoint_posSemidef_spectral_gap S hSSymm hSPos hc hLowS
  -- 5. The operator invL_op = λ^{-1/2} S⁻¹ λ^{-1/2}, which is symmetric and positive
  let invL_op : L2Vec3 →L[ℝ] L2Vec3 :=
    sqrtInvFreqOp.comp (S_equiv.symm.toContinuousLinearMap.comp sqrtInvFreqOp)
  have hInvLSymm : ∀ f g : L2Vec3, inner ℝ (invL_op f) g = inner ℝ f (invL_op g) := fun f g => by
    simp only [invL_op, ContinuousLinearMap.comp_apply]
    rw [hSqrtInvSymm]
    set a := S_equiv.symm (sqrtInvFreqOp f)
    set b := S_equiv.symm (sqrtInvFreqOp g)
    have ha : S a = sqrtInvFreqOp f := by
      rw [← hSEquivApply]; exact S_equiv.apply_symm_apply (sqrtInvFreqOp f)
    have hb : S b = sqrtInvFreqOp g := by
      rw [← hSEquivApply]; exact S_equiv.apply_symm_apply (sqrtInvFreqOp g)
    change inner ℝ a (sqrtInvFreqOp g) = inner ℝ f (sqrtInvFreqOp b)
    rw [← hb, ← hSSymm a b, ha, ← hSqrtInvSymm]
  have hInvLPos : ∀ f : L2Vec3, f ≠ 0 → 0 < inner ℝ f (invL_op f) := fun f hf => by
    set z := S_equiv.symm (sqrtInvFreqOp f)
    have hz : S z = sqrtInvFreqOp f := by
      rw [← hSEquivApply]; exact S_equiv.apply_symm_apply (sqrtInvFreqOp f)
    have hzNe : z ≠ 0 := by
      intro hz0
      have hsf : sqrtInvFreqOp f = 0 := by rw [← hz, hz0, map_zero]
      exact hf (hSqrtInvInj (by simpa using hsf))
    have hInnerEq : inner ℝ f (invL_op f) = inner ℝ z (S z) := by
      simp only [invL_op, ContinuousLinearMap.comp_apply]
      rw [← hSqrtInvSymm, ← hz, real_inner_comm]
      change inner ℝ (S_equiv.symm (S z)) (S z) = inner ℝ z (S z)
      rw [← hSEquivApply, ContinuousLinearEquiv.symm_apply_apply]
    rw [hInnerEq]
    exact lt_of_lt_of_le (mul_pos hc₀ (sq_pos_of_pos (norm_pos_iff.mpr hzNe))) (hGap z)
  refine ⟨S_equiv, invL_op, c₀, hc₀, hSEquivEq, rfl, hGap, ?_, hInvLSymm, hInvLPos, ?_⟩
  · intro w hPw
    have hEq : S w = w - sqrtInvFreqOp (K_1 (sqrtInvFreqOp w)) := by
      simp only [S, A, sub_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.comp_apply, hPw, sub_zero]
    rw [← hEq]
    exact hGap w
  · -- invL_op is the inverse of L on ker P_1 = (M^{1/2} N)^⊥ if K_1 ψ_1 i = λ ψ_1 i
    intro hK1Inv f hPf0
    set z : L2Vec3 := S_equiv.symm (sqrtInvFreqOp f)
    set u : L2Vec3 := invL_op f
    have huDef : u = sqrtInvFreqOp z := rfl
    have hzEq : S z = sqrtInvFreqOp f := by
      rw [← hSEquivApply]; exact S_equiv.apply_symm_apply (sqrtInvFreqOp f)
    -- Form g := f + (K_1 - P_1) u ∈ L2Vec3; then λ^{-1/2} g = S z + A z = z, so λ⁻¹ g = u
    let g : L2Vec3 := f + (K_1 - P_1) u
    have hSqrtG : sqrtInvFreqOp g = z := by
      have hSz : z - sqrtInvFreqOp ((K_1 - P_1) (sqrtInvFreqOp z)) = sqrtInvFreqOp f := by
        simpa [S, A, sub_apply, ContinuousLinearMap.id_apply,
          ContinuousLinearMap.comp_apply] using hzEq
      change sqrtInvFreqOp (f + (K_1 - P_1) (sqrtInvFreqOp z)) = z
      rw [map_add, ← hSz]
      abel
    have hInvG : invFreqOp g = u := by
      have h1 := congrFun (congrArg DFunLike.coe hSqComp) g
      simp only [ContinuousLinearMap.comp_apply] at h1
      rw [← h1, hSqrtG, ← huDef]
    have hgEq : g - K_1 u + P_1 u = f := by
      change (f + (K_1 u - P_1 u)) - K_1 u + P_1 u = f
      abel
    have hOrth : ∀ i : Fin 5, inner ℝ (ψ_1 i) (g - K_1 u) = 0 := fun i => by
      rw [inner_sub_right, ← hK1Symm rfl (ψ_1 i) u, L2.inner_def, L2.inner_def]
      have hEqInt : (fun v : Vec3 => inner ℝ ((ψ_1 i : Vec3 → ℝ) v) ((g : Vec3 → ℝ) v)) =ᵐ[volume]
          fun v => inner ℝ ((K_1 (ψ_1 i) : Vec3 → ℝ) v) ((u : Vec3 → ℝ) v) := by
        have huInv : (u : Vec3 → ℝ) =ᵐ[volume] (invFreqOp g : Vec3 → ℝ) := by rw [hInvG]
        filter_upwards [hK1Inv i, hInvRep g, huInv] with v hKv hIv huV
        simp only [RCLike.inner_apply, conj_trivial]
        change (g : Vec3 → ℝ) v * (ψ_1 i : Vec3 → ℝ) v = (u : Vec3 → ℝ) v * (K_1 (ψ_1 i) : Vec3 → ℝ) v
        rw [hKv, huV, hIv]
        have hne : collisionFreq v ≠ 0 := (hFreqPos v).ne'
        field_simp [hne]
      rw [integral_congr_ae hEqInt, sub_self]
    have hInnerF : ∀ i : Fin 5, inner ℝ (ψ_1 i) f = 0 := fun i => by
      have h0 : inner ℝ (ψ_1 i) (P_1 f) = 0 := by rw [hPf0, inner_zero_right]
      have hP1i : inner ℝ (ψ_1 i) (P_1 f) = inner ℝ (ψ_1 i) f := by
        simp only [hP1Eq, sum_apply, ContinuousLinearMap.smulRight_apply,
          innerSL_apply_apply, inner_sum, inner_smul_right]
        have hdelta : ∀ j : Fin 5, inner ℝ (ψ_1 i) (ψ_1 j) = if i = j then 1 else 0 := fun j => by
          rw [← hφ1ψ1 i]; exact hInner1 i j
        simp_rw [hdelta, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_eq Finset.univ i]; simp
      rwa [hP1i] at h0
    have hInnerU : ∀ i : Fin 5, inner ℝ (ψ_1 i) u = 0 := fun i => by
      have h0 : inner ℝ (ψ_1 i) (g - K_1 u + P_1 u) = 0 := by rw [hgEq, hInnerF i]
      rw [inner_add_right, hOrth i, zero_add] at h0
      have hP1i : inner ℝ (ψ_1 i) (P_1 u) = inner ℝ (ψ_1 i) u := by
        simp only [hP1Eq, sum_apply, ContinuousLinearMap.smulRight_apply,
          innerSL_apply_apply, inner_sum, inner_smul_right]
        have hdelta : ∀ j : Fin 5, inner ℝ (ψ_1 i) (ψ_1 j) = if i = j then 1 else 0 := fun j => by
          rw [← hφ1ψ1 i]; exact hInner1 i j
        simp_rw [hdelta, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_eq Finset.univ i]; simp
      rwa [hP1i] at h0
    have hPu0 : P_1 u = 0 := by
      simp only [hP1Eq, sum_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
      exact Finset.sum_eq_zero fun i _ => by rw [hInnerU i, zero_smul]
    have hgSub : g - K_1 u = f := by rw [hPu0, add_zero] at hgEq; exact hgEq
    have hLU : (fun v : Vec3 => collisionFreq v * (u : Vec3 → ℝ) v -
          ∫ w : Vec3, carlemanKernel 1 v w * (u : Vec3 → ℝ) w) =ᵐ[volume] (f : Vec3 → ℝ) := by
      have huInv : (u : Vec3 → ℝ) =ᵐ[volume] (invFreqOp g : Vec3 → ℝ) := by rw [hInvG]
      have hSubAE : (g - K_1 u : L2Vec3) =ᵐ[volume] (f : Vec3 → ℝ) := by rw [hgSub]
      filter_upwards [huInv, hInvRep g, hK1Rep u, Lp.coeFn_sub g (K_1 u), hSubAE] with v huV hIv hKv hsub hfeq
      rw [huV, hIv, mul_inv_cancel_left₀ (hFreqPos v).ne', ← hKv]
      have h1 : (g : Vec3 → ℝ) v - (K_1 u : Vec3 → ℝ) v = ((g - K_1 u : L2Vec3) : Vec3 → ℝ) v := hsub.symm
      rw [h1, hfeq]
    refine ⟨hPu0, hLU, ?_⟩
    intro u' hPu' hLU'
    let d : L2Vec3 := u' - u
    have hPd0 : P_1 d = 0 := by simp [d, map_sub, hPu', hPu0]
    have hNullD : (fun v : Vec3 => collisionFreq v * (d : Vec3 → ℝ) v) =ᵐ[volume]
        (K_1 d : Vec3 → ℝ) := by
      have hK1Sub : (K_1 d : Vec3 → ℝ) =ᵐ[volume]
          fun v => (K_1 u' : Vec3 → ℝ) v - (K_1 u : Vec3 → ℝ) v := by
        have hEq : K_1 d = K_1 u' - K_1 u := map_sub K_1 u' u
        rw [hEq]
        exact Lp.coeFn_sub (K_1 u') (K_1 u)
      filter_upwards [hLU', hLU, hK1Rep u', hK1Rep u, hK1Sub, Lp.coeFn_sub u' u] with v h1 h2 hKu' hKu hKd hdV
      have hd_eq : (d : Vec3 → ℝ) v = (u' : Vec3 → ℝ) v - (u : Vec3 → ℝ) v := hdV
      rw [hd_eq, hKd, hKu', hKu]
      linarith
    have hInvKD : invFreqOp (K_1 d) = d := by
      apply Lp.ext_iff.mpr
      filter_upwards [hInvRep (K_1 d), hNullD] with v hIv hNv
      rw [hIv, ← hNv, inv_mul_cancel_left₀ (hFreqPos v).ne']
    have hT1Zero : (ContinuousLinearMap.id ℝ L2Vec3 - (K_1 - P_1).comp invFreqOp) (K_1 d) = 0 := by
      change K_1 d - (K_1 (invFreqOp (K_1 d)) - P_1 (invFreqOp (K_1 d))) = 0
      rw [hInvKD, hPd0, sub_zero, sub_self]
    have hK1d0 : K_1 d = 0 := hInjT1 (by simpa using hT1Zero)
    have hd0 : d = 0 := by rw [← hInvKD, hK1d0, map_zero]
    exact sub_eq_zero.mp hd0

end HardSphereFluctuations.Proofs
