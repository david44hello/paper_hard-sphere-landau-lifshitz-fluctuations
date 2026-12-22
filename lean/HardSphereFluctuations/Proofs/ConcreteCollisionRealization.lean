-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.CoreSpaces
public import HardSphereFluctuations.Defs.AnalysisCore
public import HardSphereFluctuations.Defs.PaperInterfaces
import HardSphereFluctuations.Proofs.CarlemanAndSpeed
import HardSphereFluctuations.Proofs.CarlemanCollisionIdentity
import HardSphereFluctuations.Proofs.CarlemanCompact
import HardSphereFluctuations.Proofs.CollisionInvariantsAndOperators
import HardSphereFluctuations.Proofs.ConcreteCollisionSystem
import HardSphereFluctuations.Proofs.OperatorAndBackground
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace HardSphereFluctuations.Proofs

open scoped BigOperators Matrix
open Filter Topology MeasureTheory

/-! ### Rotations: invariance of the measure, of `λ` and of `K_b`, and the rotation operators on `L²(ℝ³)` -/

private lemma isOrthogonal3_transpose_mul (R : Fin 3 → Fin 3 → ℝ) (hR : IsOrthogonal3 R) :
    (Matrix.of R)ᵀ * Matrix.of R = 1 ∧ Matrix.of R * (Matrix.of R)ᵀ = 1 := by
  have h1 : (Matrix.of R)ᵀ * Matrix.of R = 1 := by
    ext i j
    have hdot := hR (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ))
    have hL : dot3 (applyMat3 R (Pi.single i 1)) (applyMat3 R (Pi.single j 1)) =
        ((Matrix.of R)ᵀ * Matrix.of R) i j := by
      simp only [dot3, applyMat3, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hi : (∑ a : Fin 3, R k a * (Pi.single i (1 : ℝ) : Vec3) a) = R k i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro a _ ha; simp [ha]
        · intro h; exact (h (Finset.mem_univ i)).elim
      have hj : (∑ a : Fin 3, R k a * (Pi.single j (1 : ℝ) : Vec3) a) = R k j := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro a _ ha; simp [ha]
        · intro h; exact (h (Finset.mem_univ j)).elim
      rw [hi, hj]
    have hR' : dot3 (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ)) = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
      unfold dot3
      rw [Finset.sum_eq_single i]
      · by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      · intro k _ hk; simp [hk]
      · intro h; exact (h (Finset.mem_univ i)).elim
    linarith
  exact ⟨h1, mul_eq_one_comm.mp h1⟩

private lemma isOrthogonal3_transpose (R : Fin 3 → Fin 3 → ℝ) (hR : IsOrthogonal3 R) :
    IsOrthogonal3 (fun i j => R j i) := by
  obtain ⟨_, hRRt⟩ := isOrthogonal3_transpose_mul R hR
  intro u v
  have h1 : ∀ a b : Fin 3, (∑ k : Fin 3, R a k * R b k) = if a = b then 1 else 0 := fun a b => by
    have h := congrFun (congrFun hRRt a) b
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply] using h
  simp only [dot3, applyMat3]
  calc ∑ i : Fin 3, (∑ a : Fin 3, R a i * u a) * (∑ b : Fin 3, R b i * v b)
      = ∑ i : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, (R a i * R b i) * (u a * v b) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by ring
    _ = ∑ a : Fin 3, ∑ b : Fin 3, (∑ i : Fin 3, R a i * R b i) * (u a * v b) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_mul]
    _ = ∑ a : Fin 3, ∑ b : Fin 3, (if a = b then (1 : ℝ) else 0) * (u a * v b) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [h1 a b]
    _ = ∑ a : Fin 3, u a * v a := by
          refine Finset.sum_congr rfl fun a _ => ?_
          simp [ite_mul]

private lemma applyMat3_transpose_cancel (R : Fin 3 → Fin 3 → ℝ) (hR : IsOrthogonal3 R) (v : Vec3) :
    applyMat3 (fun i j => R j i) (applyMat3 R v) = v ∧
    applyMat3 R (applyMat3 (fun i j => R j i) v) = v := by
  obtain ⟨hRtR, hRRt⟩ := isOrthogonal3_transpose_mul R hR
  have h1 : ∀ i k : Fin 3, (∑ j : Fin 3, R j i * R j k) = if i = k then 1 else 0 := fun i k => by
    have h := congrFun (congrFun hRtR i) k
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply] using h
  have h2 : ∀ i k : Fin 3, (∑ j : Fin 3, R i j * R k j) = if i = k then 1 else 0 := fun i k => by
    have h := congrFun (congrFun hRRt i) k
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply] using h
  constructor
  · funext i
    simp only [applyMat3]
    calc ∑ j : Fin 3, R j i * ∑ k : Fin 3, R j k * v k
        = ∑ j : Fin 3, ∑ k : Fin 3, (R j i * R j k) * v k := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ k : Fin 3, (∑ j : Fin 3, R j i * R j k) * v k := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => by rw [Finset.sum_mul]
      _ = ∑ k : Fin 3, (if i = k then (1 : ℝ) else 0) * v k := by
            refine Finset.sum_congr rfl fun k _ => by rw [h1 i k]
      _ = v i := by simp [ite_mul]
  · funext i
    simp only [applyMat3]
    calc ∑ j : Fin 3, R i j * ∑ k : Fin 3, R k j * v k
        = ∑ j : Fin 3, ∑ k : Fin 3, (R i j * R k j) * v k := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ k : Fin 3, (∑ j : Fin 3, R i j * R k j) * v k := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => by rw [Finset.sum_mul]
      _ = ∑ k : Fin 3, (if i = k then (1 : ℝ) else 0) * v k := by
            refine Finset.sum_congr rfl fun k _ => by rw [h2 i k]
      _ = v i := by simp [ite_mul]

private lemma applyMat3_linearEquiv (R : Fin 3 → Fin 3 → ℝ) (hR : IsOrthogonal3 R) :
    ∃ e : Vec3 ≃ₗ[ℝ] Vec3,
      (∀ v : Vec3, e v = applyMat3 R v) ∧
      (∀ v : Vec3, e.symm v = applyMat3 (fun i j => R j i) v) ∧
      |LinearMap.det (e.symm : Vec3 →ₗ[ℝ] Vec3)| = 1 := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of R
  have hDetSq : (Mᵀ.det) ^ 2 = 1 := by
    obtain ⟨hRtR, _⟩ := isOrthogonal3_transpose_mul R hR
    have h1 := congrArg Matrix.det hRtR
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
    rw [Matrix.det_transpose]
    nlinarith
  have hAbsDet : |Mᵀ.det| = 1 := by
    have hsq : |Mᵀ.det| ^ 2 = 1 := by rw [sq_abs]; exact hDetSq
    have hnn : 0 ≤ |Mᵀ.det| := abs_nonneg _
    nlinarith
  let e : Vec3 ≃ₗ[ℝ] Vec3 :=
    { toFun := M.mulVecLin
      invFun := Mᵀ.mulVecLin
      left_inv := fun v => (applyMat3_transpose_cancel R hR v).1
      right_inv := fun v => (applyMat3_transpose_cancel R hR v).2
      map_add' := M.mulVecLin.map_add
      map_smul' := M.mulVecLin.map_smul }
  refine ⟨e, fun _ => rfl, fun _ => rfl, ?_⟩
  have hDetEq : LinearMap.det (e.symm : Vec3 →ₗ[ℝ] Vec3) = Mᵀ.det := by
    change LinearMap.det Mᵀ.mulVecLin = Mᵀ.det
    exact LinearMap.det_toLin' Mᵀ
  rw [hDetEq, hAbsDet]

/-- Every orthogonal transformation `R ∈ O(3)` preserves Lebesgue measure on `Vec3`. -/
theorem applyMat3_measurePreserving (R : Fin 3 → Fin 3 → ℝ) (hR : IsOrthogonal3 R) :
    MeasurePreserving (applyMat3 R) (volume : Measure Vec3) (volume : Measure Vec3) := by
  obtain ⟨e, he, _, hAbs⟩ := applyMat3_linearEquiv R hR
  have hCont : Continuous (applyMat3 R) := by
    unfold applyMat3
    exact continuous_pi fun i => continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)
  refine ⟨hCont.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply hCont.measurable hs]
  have hPre : applyMat3 R ⁻¹' s = e ⁻¹' s := by
    ext v; simp [he]
  rw [hPre, Measure.addHaar_preimage_linearEquiv volume e s, hAbs, ENNReal.ofReal_one, one_mul]

private lemma normSq3_applyMat3 (R : Fin 3 → Fin 3 → ℝ) (hR : IsOrthogonal3 R) (v : Vec3) :
    normSq3 (applyMat3 R v) = normSq3 v := hR v v

private lemma norm3_applyMat3 (R : Fin 3 → Fin 3 → ℝ) (hR : IsOrthogonal3 R) (v : Vec3) :
    norm3 (applyMat3 R v) = norm3 v := by
  unfold norm3; rw [normSq3_applyMat3 R hR v]

private lemma sub3_applyMat3 (R : Fin 3 → Fin 3 → ℝ) (v w : Vec3) :
    sub3 (applyMat3 R v) (applyMat3 R w) = applyMat3 R (sub3 v w) := by
  funext i; simp only [sub3, applyMat3, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ => by ring

private lemma smul3_applyMat3 (R : Fin 3 → Fin 3 → ℝ) (c : ℝ) (v : Vec3) :
    smul3 c (applyMat3 R v) = applyMat3 R (smul3 c v) := by
  funext i; simp only [smul3, applyMat3, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring

private lemma unitMaxwellian_applyMat3 (R : Fin 3 → Fin 3 → ℝ) (hR : IsOrthogonal3 R) (v : Vec3) :
    unitMaxwellian (applyMat3 R v) = unitMaxwellian v := by
  unfold unitMaxwellian; rw [normSq3_applyMat3 R hR v]

private lemma vec3Equiv_r :
    ∃ e : Vec3 ≃ᵐ ℝ × (ℝ × ℝ),
      MeasurePreserving e (volume : Measure Vec3)
        ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) ∧
      ∀ v₀ v₁ v₂ : ℝ, e.symm (v₀, (v₁, v₂)) = ![v₀, v₁, v₂] := by
  let e : Vec3 ≃ᵐ ℝ × (ℝ × ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
      ((MeasurableEquiv.refl ℝ).prodCongr
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).trans
          ((MeasurableEquiv.refl ℝ).prodCongr
            (MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)))))
  refine ⟨e, ?_, fun v₀ v₁ v₂ => by funext i; fin_cases i <;> rfl⟩
  refine MeasurePreserving.trans
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0) ?_
  refine MeasurePreserving.prod (MeasurePreserving.id _) ?_
  refine MeasurePreserving.trans
    (volume_preserving_piFinSuccAbove (fun _ : Fin 2 => ℝ) 0) ?_
  refine MeasurePreserving.prod (MeasurePreserving.id _) ?_
  exact measurePreserving_piUnique (fun _ : Fin 1 => (volume : Measure ℝ))

private lemma integral_vec3_eq_iterated_r {F : Vec3 → ℝ}
    (hF : Integrable F (volume : Measure Vec3)) :
    (∫ v : Vec3, F v) = ∫ v₀ : ℝ, ∫ v₁ : ℝ, ∫ v₂ : ℝ, F ![v₀, v₁, v₂] := by
  obtain ⟨e, hmp, hsymm⟩ := vec3Equiv_r
  have hmp' := hmp.symm
  have h1 : (∫ v : Vec3, F v) =
      ∫ p : ℝ × (ℝ × ℝ), F (e.symm p)
        ∂((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) :=
    (hmp'.integral_comp' (g := F)).symm
  have hIntP : Integrable (fun p : ℝ × (ℝ × ℝ) => F (e.symm p))
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) :=
    (hmp'.integrable_comp_emb e.symm.measurableEmbedding).2 hF
  rw [h1, MeasureTheory.integral_prod _ hIntP]
  refine integral_congr_ae ?_
  filter_upwards [hIntP.prod_right_ae] with v₀ hv₀
  rw [MeasureTheory.integral_prod _ hv₀]
  refine integral_congr_ae (ae_of_all _ fun v₁ => ?_)
  refine integral_congr_ae (ae_of_all _ fun v₂ => ?_)
  dsimp only
  rw [hsymm]

private lemma integrable_exp_neg_mul_normSq3_r {a : ℝ} (ha : 0 < a) :
    Integrable (fun v : Vec3 => Real.exp (-a * normSq3 v)) (volume : Measure Vec3) := by
  obtain ⟨e, hmp, hsymm⟩ := vec3Equiv_r
  have h1 : Integrable (fun x : ℝ => Real.exp (-a * x ^ 2)) (volume : Measure ℝ) :=
    integrable_exp_neg_mul_sq ha
  have h3 : Integrable
      (fun p : ℝ × (ℝ × ℝ) =>
        Real.exp (-a * p.1 ^ 2) * (Real.exp (-a * p.2.1 ^ 2) * Real.exp (-a * p.2.2 ^ 2)))
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) :=
    h1.mul_prod (h1.mul_prod h1)
  have hcomp := (hmp.integrable_comp_emb e.measurableEmbedding).2 h3
  refine hcomp.congr (ae_of_all _ fun v => ?_)
  dsimp only [Function.comp_def]
  have h0 := hsymm (e v).1 (e v).2.1 (e v).2.2
  rw [e.symm_apply_apply v] at h0
  have hnorm : normSq3 v = (e v).1 ^ 2 + (e v).2.1 ^ 2 + (e v).2.2 ^ 2 := by
    calc normSq3 v = normSq3 ![(e v).1, (e v).2.1, (e v).2.2] := congrArg normSq3 h0
      _ = (e v).1 ^ 2 + (e v).2.1 ^ 2 + (e v).2.2 ^ 2 := by
            simp [normSq3, dot3, Fin.sum_univ_three, sq]
  rw [hnorm, ← Real.exp_add, ← Real.exp_add]
  congr 1; ring

private lemma normSq3_nonneg_r (v : Vec3) : 0 ≤ normSq3 v := by
  unfold normSq3 dot3; exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

private lemma unitMaxwellian_pos_r (v : Vec3) : 0 < unitMaxwellian v := by
  unfold unitMaxwellian; positivity

private lemma integrable_poly6_mul_exp_r {F : Vec3 → ℝ} (hMeasF : AEStronglyMeasurable F volume)
    {a C : ℝ} (ha : 0 < a) (hBound : ∀ v : Vec3, |F v| ≤ C * (1 + normSq3 v) ^ 6) :
    Integrable (fun v : Vec3 => F v * Real.exp (-a * normSq3 v)) (volume : Measure Vec3) := by
  have hpoly : ∀ x : ℝ, 0 ≤ x → (1 + x) ^ 6 ≤ (1 + 12 / a) ^ 6 * Real.exp ((a / 2) * x) := by
    intro x hx
    have hca : 0 < 1 + 12 / a := by positivity
    have h1 : 1 + (a / 12) * x ≤ Real.exp ((a / 12) * x) := by
      linarith [Real.add_one_le_exp ((a / 12) * x)]
    have h2 : 1 + x ≤ (1 + 12 / a) * (1 + (a / 12) * x) := by
      have hax : (12 / a) * ((a / 12) * x) = x := by field_simp [ha.ne']
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 12 / a) (by norm_num : (0 : ℝ) ≤ 1)]
    have h3 : 1 + x ≤ (1 + 12 / a) * Real.exp ((a / 12) * x) :=
      le_trans h2 (mul_le_mul_of_nonneg_left h1 hca.le)
    have h4 := pow_le_pow_left₀ (by linarith) h3 6
    have hexp : (Real.exp ((a / 12) * x)) ^ 6 = Real.exp ((a / 2) * x) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    calc (1 + x) ^ 6 ≤ ((1 + 12 / a) * Real.exp ((a / 12) * x)) ^ 6 := h4
      _ = (1 + 12 / a) ^ 6 * (Real.exp ((a / 12) * x)) ^ 6 := mul_pow _ _ 6
      _ = (1 + 12 / a) ^ 6 * Real.exp ((a / 2) * x) := by rw [hexp]
  have hdom : Integrable
      (fun v : Vec3 => (|C| * (1 + 12 / a) ^ 6) * Real.exp (-(a / 2) * normSq3 v))
      (volume : Measure Vec3) :=
    (integrable_exp_neg_mul_normSq3_r (a := a / 2) (by positivity)).const_mul _
  have hMeas : AEStronglyMeasurable (fun v : Vec3 => F v * Real.exp (-a * normSq3 v)) volume :=
    hMeasF.mul (Real.continuous_exp.comp (continuous_const.mul (by unfold normSq3 dot3; fun_prop))).aestronglyMeasurable
  refine Integrable.mono' hdom hMeas (ae_of_all _ fun v => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have h1 : |F v| ≤ |C| * (1 + normSq3 v) ^ 6 :=
    le_trans (hBound v) (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  have h2 := hpoly (normSq3 v) (normSq3_nonneg_r v)
  have h3 : Real.exp ((a / 2) * normSq3 v) * Real.exp (-a * normSq3 v) =
      Real.exp (-(a / 2) * normSq3 v) := by
    rw [← Real.exp_add]; congr 1; ring
  have h12 : |F v| ≤ |C| * ((1 + 12 / a) ^ 6 * Real.exp ((a / 2) * normSq3 v)) :=
    le_trans h1 (mul_le_mul_of_nonneg_left h2 (abs_nonneg C))
  calc |F v| * Real.exp (-a * normSq3 v)
      ≤ (|C| * ((1 + 12 / a) ^ 6 * Real.exp ((a / 2) * normSq3 v))) * Real.exp (-a * normSq3 v) :=
          mul_le_mul_of_nonneg_right h12 (Real.exp_pos _).le
    _ = (|C| * (1 + 12 / a) ^ 6) * (Real.exp ((a / 2) * normSq3 v) * Real.exp (-a * normSq3 v)) := by ring
    _ = (|C| * (1 + 12 / a) ^ 6) * Real.exp (-(a / 2) * normSq3 v) := by rw [h3]

private lemma measurable_collisionFreq_r : Measurable collisionFreq := by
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

/-- `O(3)` invariance of the hard-sphere collision frequency `λ(R v) = λ(v)`. -/
theorem collisionFreq_applyMat3 (R : Fin 3 → Fin 3 → ℝ) (hR : IsOrthogonal3 R) (v : Vec3) :
    collisionFreq (applyMat3 R v) = collisionFreq v := by
  have hInt : ∀ u : Vec3, Integrable (fun w : Vec3 => norm3 (sub3 u w) * unitMaxwellian w) volume := fun u => by
    have hCont : Continuous (fun w : Vec3 => (2 * Real.pi) ^ (-(3 : ℝ) / 2) * norm3 (sub3 u w)) :=
      continuous_const.mul (by unfold norm3 normSq3 dot3 sub3; fun_prop)
    have h := integrable_poly6_mul_exp_r hCont.aestronglyMeasurable (a := 1 / 2) (by norm_num)
      (C := (2 * Real.pi) ^ (-(3 : ℝ) / 2) * (norm3 u + 2)) (fun w => by
        have hpi : 0 ≤ (2 * Real.pi) ^ (-(3 : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
        rw [abs_mul, abs_of_nonneg hpi, abs_of_nonneg (by unfold norm3; exact Real.sqrt_nonneg _)]
        have htri : normSq3 (sub3 u w) ≤ (norm3 u + norm3 w) ^ 2 := by
          have hu2 : norm3 u ^ 2 = normSq3 u := Real.sq_sqrt (normSq3_nonneg_r u)
          have hw2 : norm3 w ^ 2 = normSq3 w := Real.sq_sqrt (normSq3_nonneg_r w)
          have hcs : -(dot3 u w) ≤ norm3 u * norm3 w := by
            have hsq : (dot3 u w) ^ 2 ≤ normSq3 u * normSq3 w := by
              simp only [normSq3, dot3, Fin.sum_univ_three]
              nlinarith [sq_nonneg (u 0 * w 1 - u 1 * w 0), sq_nonneg (u 0 * w 2 - u 2 * w 0),
                sq_nonneg (u 1 * w 2 - u 2 * w 1)]
            have h1 : |dot3 u w| ≤ norm3 u * norm3 w := by
              calc |dot3 u w| = Real.sqrt ((dot3 u w) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
                _ ≤ Real.sqrt (normSq3 u * normSq3 w) := Real.sqrt_le_sqrt hsq
                _ = norm3 u * norm3 w := Real.sqrt_mul (normSq3_nonneg_r u) _
            linarith [neg_le_abs (dot3 u w)]
          have hexp : normSq3 (sub3 u w) = normSq3 u - 2 * dot3 u w + normSq3 w := by
            simp only [normSq3, dot3, sub3, Fin.sum_univ_three]; ring
          nlinarith
        have hle : norm3 (sub3 u w) ≤ norm3 u + norm3 w := by
          calc norm3 (sub3 u w) ≤ Real.sqrt ((norm3 u + norm3 w) ^ 2) := Real.sqrt_le_sqrt htri
            _ = norm3 u + norm3 w := Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        have hwLe : norm3 w ≤ 1 + normSq3 w := by
          have : norm3 w ^ 2 = normSq3 w := Real.sq_sqrt (normSq3_nonneg_r w)
          nlinarith [Real.sqrt_nonneg (normSq3 w)]
        have hp1 : 1 ≤ (1 + normSq3 w) ^ 6 := one_le_pow₀ (by linarith [normSq3_nonneg_r w])
        have hp2 : 1 + normSq3 w ≤ (1 + normSq3 w) ^ 6 :=
          le_self_pow₀ (by linarith [normSq3_nonneg_r w]) (by norm_num)
        have hnu : 0 ≤ norm3 u := by unfold norm3; exact Real.sqrt_nonneg _
        have hbd : norm3 (sub3 u w) ≤ (norm3 u + 2) * (1 + normSq3 w) ^ 6 := by
          nlinarith
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hbd hpi)
    refine h.congr (ae_of_all _ fun w => ?_)
    unfold unitMaxwellian; ring_nf
  unfold collisionFreq gaussianExpect3D
  rw [← integral_vec3_eq_iterated_r (hInt (applyMat3 R v)), ← integral_vec3_eq_iterated_r (hInt v)]
  congr 1
  have hmp := applyMat3_measurePreserving R hR
  have hContR : Continuous (applyMat3 R) :=
    continuous_pi fun i => continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)
  have hContRt : Continuous (applyMat3 (fun i j => R j i)) :=
    continuous_pi fun i => continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)
  let me : Vec3 ≃ᵐ Vec3 :=
    { toFun := applyMat3 R
      invFun := applyMat3 (fun i j => R j i)
      left_inv := fun w => (applyMat3_transpose_cancel R hR w).1
      right_inv := fun w => (applyMat3_transpose_cancel R hR w).2
      measurable_toFun := hContR.measurable
      measurable_invFun := hContRt.measurable }
  have hEq : (∫ w : Vec3, norm3 (sub3 (applyMat3 R v) (applyMat3 R w)) * unitMaxwellian (applyMat3 R w)) =
      ∫ w : Vec3, norm3 (sub3 (applyMat3 R v) w) * unitMaxwellian w :=
    hmp.integral_comp me.measurableEmbedding (fun w => norm3 (sub3 (applyMat3 R v) w) * unitMaxwellian w)
  rw [← hEq]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  dsimp only
  rw [sub3_applyMat3, norm3_applyMat3 R hR, unitMaxwellian_applyMat3 R hR]

/-- The Carleman kernel is invariant under `O(3)`: `K_b(R v, R w) = K_b(v, w)`. -/
theorem carlemanKernel_applyMat3 (b : ℝ) (R : Fin 3 → Fin 3 → ℝ) (hR : IsOrthogonal3 R) (v w : Vec3) :
    carlemanKernel b (applyMat3 R v) (applyMat3 R w) = carlemanKernel b v w := by
  unfold carlemanKernel
  have hInj : Function.Injective (applyMat3 R) := fun a c hac => by
    have h1 := congrArg (applyMat3 (fun i j => R j i)) hac
    rwa [(applyMat3_transpose_cancel R hR a).1, (applyMat3_transpose_cancel R hR c).1] at h1
  by_cases hvw : v = w
  · subst hvw; simp
  · have hRvw : applyMat3 R v ≠ applyMat3 R w := fun h => hvw (hInj h)
    rw [ite_eq_right hRvw, ite_eq_right hvw]
    dsimp only
    rw [sub3_applyMat3, norm3_applyMat3 R hR, smul3_applyMat3,
      hR v _, hR w _, unitMaxwellian_applyMat3 R hR v, unitMaxwellian_applyMat3 R hR w]

/-- The rotation operator `rotOpL2 R hR : L2Vec3 →L[ℝ] L2Vec3`, `f ↦ f ∘ R`. -/
private noncomputable def rotOpL2 (R : Fin 3 → Fin 3 → ℝ) (hR : IsOrthogonal3 R) :
    L2Vec3 →L[ℝ] L2Vec3 := by
  have hmp := applyMat3_measurePreserving R hR
  have hMem : ∀ f : L2Vec3, MemLp (fun v : Vec3 => (f : Vec3 → ℝ) (applyMat3 R v)) 2 volume := fun f =>
    (Lp.memLp f).comp_measurePreserving hmp
  let L : L2Vec3 →ₗ[ℝ] L2Vec3 :=
    { toFun := fun f => (hMem f).toLp (fun v => f (applyMat3 R v))
      map_add' := fun f g => by
        apply Lp.ext_iff.mpr
        have hadd := hmp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_add f g)
        filter_upwards [(hMem (f + g)).coeFn_toLp, (hMem f).coeFn_toLp, (hMem g).coeFn_toLp,
          Lp.coeFn_add ((hMem f).toLp _) ((hMem g).toLp _), hadd] with v h1 h2 h3 h4 h5
        change ((hMem (f + g)).toLp _ : Vec3 → ℝ) v =
          (((hMem f).toLp _ + (hMem g).toLp _ : L2Vec3) : Vec3 → ℝ) v
        rw [h1, h4, Pi.add_apply, h2, h3]
        exact h5
      map_smul' := fun c f => by
        apply Lp.ext_iff.mpr
        have hsm := hmp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul c f)
        filter_upwards [(hMem (c • f)).coeFn_toLp, (hMem f).coeFn_toLp,
          Lp.coeFn_smul c ((hMem f).toLp _), hsm] with v h1 h2 h3 h4
        change ((hMem (c • f)).toLp _ : Vec3 → ℝ) v =
          ((c • (hMem f).toLp _ : L2Vec3) : Vec3 → ℝ) v
        rw [h1, h3, Pi.smul_apply, h2]
        exact h4 }
  refine L.mkContinuous 1 fun f => ?_
  have h1 : ‖L f‖ = (eLpNorm (fun v : Vec3 => (f : Vec3 → ℝ) (applyMat3 R v)) 2 volume).toReal := by
    change ‖(hMem f).toLp (fun v => f (applyMat3 R v))‖ = _
    rw [Lp.norm_def, eLpNorm_congr_ae (hMem f).coeFn_toLp]
  have h2 : eLpNorm (fun v : Vec3 => (f : Vec3 → ℝ) (applyMat3 R v)) 2 volume = eLpNorm (f : Vec3 → ℝ) 2 volume :=
    eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable f) hmp
  rw [h1, h2, ← Lp.norm_def, one_mul]

private lemma rotOpL2_coeFn (R : Fin 3 → Fin 3 → ℝ) (hR : IsOrthogonal3 R) (f : L2Vec3) :
    (rotOpL2 R hR f : Vec3 → ℝ) =ᵐ[volume] fun v => (f : Vec3 → ℝ) (applyMat3 R v) :=
  ((Lp.memLp f).comp_measurePreserving (applyMat3_measurePreserving R hR)).coeFn_toLp

private lemma rotOpL2_inner (R : Fin 3 → Fin 3 → ℝ) (hR : IsOrthogonal3 R) (f g : L2Vec3) :
    inner ℝ (rotOpL2 R hR f) (rotOpL2 R hR g) = inner ℝ f g := by
  have hmp := applyMat3_measurePreserving R hR
  let me : Vec3 ≃ᵐ Vec3 :=
    { toFun := applyMat3 R
      invFun := applyMat3 (fun i j => R j i)
      left_inv := fun w => (applyMat3_transpose_cancel R hR w).1
      right_inv := fun w => (applyMat3_transpose_cancel R hR w).2
      measurable_toFun := hmp.measurable
      measurable_invFun := (applyMat3_measurePreserving _ (isOrthogonal3_transpose R hR)).measurable }
  rw [L2.inner_def, L2.inner_def]
  have hEq : (fun v : Vec3 => inner ℝ ((rotOpL2 R hR f : Vec3 → ℝ) v) ((rotOpL2 R hR g : Vec3 → ℝ) v)) =ᵐ[volume]
      fun v => inner ℝ ((f : Vec3 → ℝ) (applyMat3 R v)) ((g : Vec3 → ℝ) (applyMat3 R v)) := by
    filter_upwards [rotOpL2_coeFn R hR f, rotOpL2_coeFn R hR g] with v hf hg
    rw [hf, hg]
  rw [integral_congr_ae hEq]
  exact hmp.integral_comp me.measurableEmbedding (fun v => inner ℝ ((f : Vec3 → ℝ) v) ((g : Vec3 → ℝ) v))

private lemma rotOpL2_comp_transpose (R : Fin 3 → Fin 3 → ℝ) (hR : IsOrthogonal3 R) :
    (rotOpL2 R hR).comp (rotOpL2 (fun i j => R j i) (isOrthogonal3_transpose R hR)) =
      ContinuousLinearMap.id ℝ L2Vec3 ∧
    (rotOpL2 (fun i j => R j i) (isOrthogonal3_transpose R hR)).comp (rotOpL2 R hR) =
      ContinuousLinearMap.id ℝ L2Vec3 := by
  have hRt := isOrthogonal3_transpose R hR
  have hmp := applyMat3_measurePreserving R hR
  have hmpT := applyMat3_measurePreserving (fun i j => R j i) hRt
  constructor
  · ext1 f
    apply Lp.ext_iff.mpr
    have hcomp := hmp.quasiMeasurePreserving.ae_eq_comp (rotOpL2_coeFn (fun i j => R j i) hRt f)
    filter_upwards [rotOpL2_coeFn R hR (rotOpL2 (fun i j => R j i) hRt f), hcomp] with v h1 h2
    dsimp only [Function.comp_def] at h2
    change (rotOpL2 R hR (rotOpL2 (fun i j => R j i) hRt f) : Vec3 → ℝ) v = (f : Vec3 → ℝ) v
    rw [h1, h2, (applyMat3_transpose_cancel R hR v).1]
  · ext1 f
    apply Lp.ext_iff.mpr
    have hcomp := hmpT.quasiMeasurePreserving.ae_eq_comp (rotOpL2_coeFn R hR f)
    filter_upwards [rotOpL2_coeFn (fun i j => R j i) hRt (rotOpL2 R hR f), hcomp] with v h1 h2
    dsimp only [Function.comp_def] at h2
    change (rotOpL2 (fun i j => R j i) hRt (rotOpL2 R hR f) : Vec3 → ℝ) v = (f : Vec3 → ℝ) v
    rw [h1, h2, (applyMat3_transpose_cancel R hR v).2]

private lemma rotOpL2_comm_K1 (R : Fin 3 → Fin 3 → ℝ) (hR : IsOrthogonal3 R)
    (K_1 : L2Vec3 →L[ℝ] L2Vec3)
    (hK1Rep : ∀ f : L2Vec3, (K_1 f : Vec3 → ℝ) =ᵐ[volume] fun v => ∫ w : Vec3, carlemanKernel 1 v w * f w) :
    (rotOpL2 R hR).comp K_1 = K_1.comp (rotOpL2 R hR) := by
  have hmp := applyMat3_measurePreserving R hR
  let me : Vec3 ≃ᵐ Vec3 :=
    { toFun := applyMat3 R
      invFun := applyMat3 (fun i j => R j i)
      left_inv := fun w => (applyMat3_transpose_cancel R hR w).1
      right_inv := fun w => (applyMat3_transpose_cancel R hR w).2
      measurable_toFun := hmp.measurable
      measurable_invFun := (applyMat3_measurePreserving _ (isOrthogonal3_transpose R hR)).measurable }
  ext1 f
  apply Lp.ext_iff.mpr
  have hK1R := hmp.quasiMeasurePreserving.ae_eq_comp (hK1Rep f)
  filter_upwards [rotOpL2_coeFn R hR (K_1 f), hK1R, hK1Rep (rotOpL2 R hR f)] with v h1 h2 h3
  dsimp only [Function.comp_def] at h2
  change (rotOpL2 R hR (K_1 f) : Vec3 → ℝ) v = (K_1 (rotOpL2 R hR f) : Vec3 → ℝ) v
  rw [h1, h2, h3]
  have hSwap : (∫ w : Vec3, carlemanKernel 1 (applyMat3 R v) (applyMat3 R w) * (f : Vec3 → ℝ) (applyMat3 R w)) =
      ∫ w : Vec3, carlemanKernel 1 (applyMat3 R v) w * (f : Vec3 → ℝ) w :=
    hmp.integral_comp me.measurableEmbedding (fun w => carlemanKernel 1 (applyMat3 R v) w * (f : Vec3 → ℝ) w)
  rw [← hSwap]
  refine integral_congr_ae ?_
  filter_upwards [rotOpL2_coeFn R hR f] with w hw
  rw [carlemanKernel_applyMat3 1 R hR v w, hw]

private lemma rotOpL2_comm_sqrtInvFreq (R : Fin 3 → Fin 3 → ℝ) (hR : IsOrthogonal3 R)
    (sqrtInvFreqOp : L2Vec3 →L[ℝ] L2Vec3)
    (hRep : ∀ f : L2Vec3, (sqrtInvFreqOp f : Vec3 → ℝ) =ᵐ[volume]
      fun v => (Real.sqrt (collisionFreq v))⁻¹ * f v) :
    (rotOpL2 R hR).comp sqrtInvFreqOp = sqrtInvFreqOp.comp (rotOpL2 R hR) := by
  have hmp := applyMat3_measurePreserving R hR
  ext1 f
  apply Lp.ext_iff.mpr
  have hR' := hmp.quasiMeasurePreserving.ae_eq_comp (hRep f)
  filter_upwards [rotOpL2_coeFn R hR (sqrtInvFreqOp f), hR',
    hRep (rotOpL2 R hR f), rotOpL2_coeFn R hR f] with v h1 h2 h3 h4
  dsimp only [Function.comp_def] at h2
  change (rotOpL2 R hR (sqrtInvFreqOp f) : Vec3 → ℝ) v = (sqrtInvFreqOp (rotOpL2 R hR f) : Vec3 → ℝ) v
  rw [h1, h2, h3, h4, collisionFreq_applyMat3 R hR v]

private lemma rotOpL2_comm_P1 (R : Fin 3 → Fin 3 → ℝ) (hR : IsOrthogonal3 R)
    (P_1 : L2Vec3 →L[ℝ] L2Vec3) (ψ_1 : Fin 5 → L2Vec3)
    (hψ1 : ∀ i : Fin 5, (ψ_1 i : Vec3 → ℝ) =ᵐ[volume] fun v => (unitMaxwellian v) ^ ((1 : ℝ) / 2) * invBasis i v)
    (hP1 : P_1 = ∑ i : Fin 5, (innerSL ℝ (ψ_1 i)).smulRight (ψ_1 i)) :
    (rotOpL2 R hR).comp P_1 = P_1.comp (rotOpL2 R hR) := by
  have hRt := isOrthogonal3_transpose R hR
  have hmp := applyMat3_measurePreserving R hR
  have hmpT := applyMat3_measurePreserving (fun i j => R j i) hRt
  have hAdj : ∀ f g : L2Vec3, inner ℝ (rotOpL2 (fun i j => R j i) hRt f) g = inner ℝ f (rotOpL2 R hR g) := fun f g => by
    have h1 := rotOpL2_inner R hR (rotOpL2 (fun i j => R j i) hRt f) g
    have h2 := congrFun (congrArg DFunLike.coe (rotOpL2_comp_transpose R hR).1) f
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h2
    rw [h2] at h1
    exact h1.symm
  have hRot0 : rotOpL2 R hR (ψ_1 0) = ψ_1 0 ∧ rotOpL2 (fun i j => R j i) hRt (ψ_1 0) = ψ_1 0 := by
    constructor <;> apply Lp.ext_iff.mpr
    · filter_upwards [rotOpL2_coeFn R hR (ψ_1 0), hmp.quasiMeasurePreserving.ae_eq_comp (hψ1 0), hψ1 0] with v h1 h2 h3
      dsimp only [Function.comp_def] at h2
      rw [h1, h2, h3, unitMaxwellian_applyMat3 R hR v]; rfl
    · filter_upwards [rotOpL2_coeFn (fun i j => R j i) hRt (ψ_1 0), hmpT.quasiMeasurePreserving.ae_eq_comp (hψ1 0), hψ1 0] with v h1 h2 h3
      dsimp only [Function.comp_def] at h2
      rw [h1, h2, h3, unitMaxwellian_applyMat3 _ hRt v]; rfl
  have hRot4 : rotOpL2 R hR (ψ_1 4) = ψ_1 4 ∧ rotOpL2 (fun i j => R j i) hRt (ψ_1 4) = ψ_1 4 := by
    constructor <;> apply Lp.ext_iff.mpr
    · filter_upwards [rotOpL2_coeFn R hR (ψ_1 4), hmp.quasiMeasurePreserving.ae_eq_comp (hψ1 4), hψ1 4] with v h1 h2 h3
      dsimp only [Function.comp_def] at h2
      rw [h1, h2, h3, unitMaxwellian_applyMat3 R hR v]
      simp [invBasis, energyMode, normSq3_applyMat3 R hR v]
    · filter_upwards [rotOpL2_coeFn (fun i j => R j i) hRt (ψ_1 4), hmpT.quasiMeasurePreserving.ae_eq_comp (hψ1 4), hψ1 4] with v h1 h2 h3
      dsimp only [Function.comp_def] at h2
      rw [h1, h2, h3, unitMaxwellian_applyMat3 _ hRt v]
      simp [invBasis, energyMode, normSq3_applyMat3 _ hRt v]
  let idx : Fin 3 → Fin 5 := fun k => match k with | 0 => 1 | 1 => 2 | 2 => 3
  have hIdxEval : ∀ (k : Fin 3) (v : Vec3), invBasis (idx k) v = v k := fun k v => by
    fin_cases k <;> rfl
  have hRotVec : ∀ j : Fin 3, rotOpL2 R hR (ψ_1 (idx j)) = ∑ k : Fin 3, R j k • ψ_1 (idx k) := fun j => by
    apply Lp.ext_iff.mpr
    have hSumAE : ((∑ k : Fin 3, R j k • ψ_1 (idx k) : L2Vec3) : Vec3 → ℝ) =ᵐ[volume]
        fun v => ∑ k : Fin 3, R j k * (ψ_1 (idx k) : Vec3 → ℝ) v := by
      rw [Fin.sum_univ_three]
      filter_upwards [Lp.coeFn_add (R j 0 • ψ_1 (idx 0) + R j 1 • ψ_1 (idx 1)) (R j 2 • ψ_1 (idx 2)),
        Lp.coeFn_add (R j 0 • ψ_1 (idx 0)) (R j 1 • ψ_1 (idx 1)),
        Lp.coeFn_smul (R j 0) (ψ_1 (idx 0)), Lp.coeFn_smul (R j 1) (ψ_1 (idx 1)),
        Lp.coeFn_smul (R j 2) (ψ_1 (idx 2))] with v h1 h2 h3 h4 h5
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three] at h1 h2 h3 h4 h5 ⊢
      rw [h1, h2, h3, h4, h5]
    filter_upwards [rotOpL2_coeFn R hR (ψ_1 (idx j)), hmp.quasiMeasurePreserving.ae_eq_comp (hψ1 (idx j)),
      hSumAE, hψ1 (idx 0), hψ1 (idx 1), hψ1 (idx 2)] with v h1 h2 h3 h0 h1' h2'
    dsimp only [Function.comp_def] at h2
    rw [h1, h2, h3, unitMaxwellian_applyMat3 R hR v, hIdxEval j (applyMat3 R v)]
    simp only [applyMat3, Fin.sum_univ_three]
    rw [h0, h1', h2', hIdxEval 0 v, hIdxEval 1 v, hIdxEval 2 v]
    ring
  have hRotTVec : ∀ k : Fin 3, rotOpL2 (fun a b => R b a) hRt (ψ_1 (idx k)) = ∑ j : Fin 3, R j k • ψ_1 (idx j) := fun k => by
    apply Lp.ext_iff.mpr
    have hSumAE : ((∑ j : Fin 3, R j k • ψ_1 (idx j) : L2Vec3) : Vec3 → ℝ) =ᵐ[volume]
        fun v => ∑ j : Fin 3, R j k * (ψ_1 (idx j) : Vec3 → ℝ) v := by
      rw [Fin.sum_univ_three]
      filter_upwards [Lp.coeFn_add (R 0 k • ψ_1 (idx 0) + R 1 k • ψ_1 (idx 1)) (R 2 k • ψ_1 (idx 2)),
        Lp.coeFn_add (R 0 k • ψ_1 (idx 0)) (R 1 k • ψ_1 (idx 1)),
        Lp.coeFn_smul (R 0 k) (ψ_1 (idx 0)), Lp.coeFn_smul (R 1 k) (ψ_1 (idx 1)),
        Lp.coeFn_smul (R 2 k) (ψ_1 (idx 2))] with v h1 h2 h3 h4 h5
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three] at h1 h2 h3 h4 h5 ⊢
      rw [h1, h2, h3, h4, h5]
    filter_upwards [rotOpL2_coeFn (fun a b => R b a) hRt (ψ_1 (idx k)),
      hmpT.quasiMeasurePreserving.ae_eq_comp (hψ1 (idx k)),
      hSumAE, hψ1 (idx 0), hψ1 (idx 1), hψ1 (idx 2)] with v h1 h2 h3 h0 h1' h2'
    dsimp only [Function.comp_def] at h2
    rw [h1, h2, h3, unitMaxwellian_applyMat3 _ hRt v, hIdxEval k (applyMat3 (fun a b => R b a) v)]
    simp only [applyMat3, Fin.sum_univ_three]
    rw [h0, h1', h2', hIdxEval 0 v, hIdxEval 1 v, hIdxEval 2 v]
    ring
  ext1 f
  have hLHS : rotOpL2 R hR (P_1 f) =
      inner ℝ (ψ_1 0) f • rotOpL2 R hR (ψ_1 0) +
      (inner ℝ (ψ_1 1) f • rotOpL2 R hR (ψ_1 1) +
        inner ℝ (ψ_1 2) f • rotOpL2 R hR (ψ_1 2) +
        inner ℝ (ψ_1 3) f • rotOpL2 R hR (ψ_1 3)) +
      inner ℝ (ψ_1 4) f • rotOpL2 R hR (ψ_1 4) := by
    rw [hP1, sum_apply, map_sum]
    simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, map_smul,
      Fin.sum_univ_five, Fin.isValue]
    abel
  have hRHS : P_1 (rotOpL2 R hR f) =
      inner ℝ (ψ_1 0) (rotOpL2 R hR f) • ψ_1 0 +
      (inner ℝ (ψ_1 1) (rotOpL2 R hR f) • ψ_1 1 +
        inner ℝ (ψ_1 2) (rotOpL2 R hR f) • ψ_1 2 +
        inner ℝ (ψ_1 3) (rotOpL2 R hR f) • ψ_1 3) +
      inner ℝ (ψ_1 4) (rotOpL2 R hR f) • ψ_1 4 := by
    rw [hP1, sum_apply]
    simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      Fin.sum_univ_five, Fin.isValue]
    abel
  change rotOpL2 R hR (P_1 f) = P_1 (rotOpL2 R hR f)
  rw [hLHS, hRHS, hRot0.1, hRot4.1, ← hAdj (ψ_1 0) f, hRot0.2, ← hAdj (ψ_1 4) f, hRot4.2]
  have hMid :
      inner ℝ (ψ_1 1) f • rotOpL2 R hR (ψ_1 1) +
        inner ℝ (ψ_1 2) f • rotOpL2 R hR (ψ_1 2) +
        inner ℝ (ψ_1 3) f • rotOpL2 R hR (ψ_1 3) =
      inner ℝ (ψ_1 1) (rotOpL2 R hR f) • ψ_1 1 +
        inner ℝ (ψ_1 2) (rotOpL2 R hR f) • ψ_1 2 +
        inner ℝ (ψ_1 3) (rotOpL2 R hR f) • ψ_1 3 := by
    have hL : ∑ j : Fin 3, inner ℝ (ψ_1 (idx j)) f • rotOpL2 R hR (ψ_1 (idx j)) =
        ∑ k : Fin 3, inner ℝ (ψ_1 (idx k)) (rotOpL2 R hR f) • ψ_1 (idx k) := by
      calc ∑ j : Fin 3, inner ℝ (ψ_1 (idx j)) f • rotOpL2 R hR (ψ_1 (idx j))
          = ∑ j : Fin 3, ∑ k : Fin 3, (R j k * inner ℝ (ψ_1 (idx j)) f) • ψ_1 (idx k) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [hRotVec j, Finset.smul_sum]
              refine Finset.sum_congr rfl fun k _ => by rw [smul_smul, mul_comm]
        _ = ∑ k : Fin 3, (∑ j : Fin 3, R j k * inner ℝ (ψ_1 (idx j)) f) • ψ_1 (idx k) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => by rw [Finset.sum_smul]
        _ = ∑ k : Fin 3, inner ℝ (ψ_1 (idx k)) (rotOpL2 R hR f) • ψ_1 (idx k) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              congr 1
              rw [← hAdj (ψ_1 (idx k)) f, hRotTVec k, sum_inner]
              refine Finset.sum_congr rfl fun j _ => by rw [real_inner_smul_left]
    simpa [Fin.sum_univ_three, idx] using hL
  rw [hMid]

/-! ### The domain `L²(λ M)`, the functions `A_{ij}` and `J_i`, and the spectral gap -/

private lemma memLp_sqrtFreq_sqrtM_of_poly {f : Vec3 → ℝ} (hCont : Continuous f)
    {C : ℝ} (hB : ∀ v : Vec3, |f v| ≤ C * (1 + normSq3 v) ^ 2) :
    MemLp (fun v : Vec3 => Real.sqrt (collisionFreq v) * Real.sqrt (unitMaxwellian v) * f v) 2 volume := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hFreq⟩ := collision_freq_comparable_proof
  have hFreqPos : ∀ v : Vec3, 0 < collisionFreq v := fun v => by
    have hw : 1 ≤ weightM v := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [normSq3_nonneg_r v])
    nlinarith [(hFreq v).1]
  have hMeas : AEStronglyMeasurable
      (fun v : Vec3 => Real.sqrt (collisionFreq v) * Real.sqrt (unitMaxwellian v) * f v) volume :=
    (((Real.continuous_sqrt.measurable.comp measurable_collisionFreq_r).mul
      (Real.continuous_sqrt.comp (by unfold unitMaxwellian normSq3 dot3; fun_prop)).measurable).mul
      hCont.measurable).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hMeas]
  have hMeasF : AEStronglyMeasurable
      (fun v : Vec3 => collisionFreq v * (2 * Real.pi) ^ (-(3 : ℝ) / 2) * (f v) ^ 2) volume :=
    ((measurable_collisionFreq_r.mul measurable_const).mul (hCont.pow 2).measurable).aestronglyMeasurable
  have hInt := integrable_poly6_mul_exp_r hMeasF (a := 1 / 2) (by norm_num)
    (C := c₂ * (2 * Real.pi) ^ (-(3 : ℝ) / 2) * C ^ 2) (fun v => by
      have hpi : 0 ≤ (2 * Real.pi) ^ (-(3 : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg (hFreqPos v).le hpi) (sq_nonneg _))]
      have hw : weightM v ≤ 1 + normSq3 v := by
        have hsq : weightM v ^ 2 = 1 + normSq3 v := Real.sq_sqrt (by linarith [normSq3_nonneg_r v])
        have hw0 : 0 ≤ weightM v := by unfold weightM; exact Real.sqrt_nonneg _
        nlinarith [normSq3_nonneg_r v]
      have hlam : collisionFreq v ≤ c₂ * (1 + normSq3 v) :=
        le_trans (hFreq v).2 (mul_le_mul_of_nonneg_left hw hc₂.le)
      have hf2 : (f v) ^ 2 ≤ C ^ 2 * (1 + normSq3 v) ^ 4 := by
        have h1 := pow_le_pow_left₀ (abs_nonneg _) (hB v) 2
        rwa [sq_abs, mul_pow, ← pow_mul] at h1
      have h15 : (1 + normSq3 v) * (1 + normSq3 v) ^ 4 ≤ (1 + normSq3 v) ^ 6 := by
        have hge : 1 ≤ 1 + normSq3 v := by linarith [normSq3_nonneg_r v]
        have h5 : (1 + normSq3 v) * (1 + normSq3 v) ^ 4 = (1 + normSq3 v) ^ 5 := by ring
        rw [h5]
        exact pow_le_pow_right₀ hge (by norm_num)
      calc collisionFreq v * (2 * Real.pi) ^ (-(3 : ℝ) / 2) * (f v) ^ 2
          ≤ (c₂ * (1 + normSq3 v)) * (2 * Real.pi) ^ (-(3 : ℝ) / 2) * (C ^ 2 * (1 + normSq3 v) ^ 4) := by
            have h1 := mul_le_mul_of_nonneg_right hlam hpi
            exact mul_le_mul h1 hf2 (sq_nonneg _)
              (mul_nonneg (mul_nonneg hc₂.le (by linarith [normSq3_nonneg_r v])) hpi)
        _ = c₂ * (2 * Real.pi) ^ (-(3 : ℝ) / 2) * C ^ 2 * ((1 + normSq3 v) * (1 + normSq3 v) ^ 4) := by ring
        _ ≤ c₂ * (2 * Real.pi) ^ (-(3 : ℝ) / 2) * C ^ 2 * (1 + normSq3 v) ^ 6 :=
            mul_le_mul_of_nonneg_left h15 (mul_nonneg (mul_nonneg hc₂.le hpi) (sq_nonneg C)))
  refine hInt.congr (ae_of_all _ fun v => ?_)
  dsimp only
  have hlamSq : (Real.sqrt (collisionFreq v)) ^ 2 = collisionFreq v := Real.sq_sqrt (hFreqPos v).le
  have hMSq : (Real.sqrt (unitMaxwellian v)) ^ 2 = unitMaxwellian v := Real.sq_sqrt (unitMaxwellian_pos_r v).le
  have hMdef : unitMaxwellian v = (2 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (-(1 / 2 : ℝ) * normSq3 v) := by
    unfold unitMaxwellian; congr 2; ring
  calc collisionFreq v * (2 * Real.pi) ^ (-(3 : ℝ) / 2) * (f v) ^ 2 * Real.exp (-(1 / 2 : ℝ) * normSq3 v)
      = collisionFreq v * ((2 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (-(1 / 2 : ℝ) * normSq3 v)) * (f v) ^ 2 := by ring
    _ = (Real.sqrt (collisionFreq v)) ^ 2 * (Real.sqrt (unitMaxwellian v)) ^ 2 * (f v) ^ 2 := by
        rw [← hMdef, hlamSq, hMSq]
    _ = (Real.sqrt (collisionFreq v) * Real.sqrt (unitMaxwellian v) * f v) ^ 2 := by ring

private lemma memLp_sqrtM_of_invDomain {f : Vec3 → ℝ}
    (hf : MemLp (fun v : Vec3 => Real.sqrt (collisionFreq v) * Real.sqrt (unitMaxwellian v) * f v) 2 volume) :
    MemLp (fun v : Vec3 => Real.sqrt (unitMaxwellian v) * f v) 2 volume := by
  obtain ⟨c₁, _c₂, hc₁, _hc₂, hFreq⟩ := collision_freq_comparable_proof
  have hFreqPos : ∀ v : Vec3, c₁ ≤ collisionFreq v := fun v => by
    have hw : 1 ≤ weightM v := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [normSq3_nonneg_r v])
    nlinarith [(hFreq v).1]
  have hInvMeas : AEStronglyMeasurable (fun v : Vec3 => (Real.sqrt (collisionFreq v))⁻¹) volume :=
    (Real.continuous_sqrt.measurable.comp measurable_collisionFreq_r).inv.aestronglyMeasurable
  have hMeas : AEStronglyMeasurable (fun v : Vec3 => Real.sqrt (unitMaxwellian v) * f v) volume := by
    refine (hInvMeas.mul hf.aestronglyMeasurable).congr (ae_of_all _ fun v => ?_)
    dsimp only [Pi.mul_apply]
    have hsPos : Real.sqrt (collisionFreq v) ≠ 0 := (Real.sqrt_pos.mpr (lt_of_lt_of_le hc₁ (hFreqPos v))).ne'
    field_simp [hsPos]
  refine MemLp.mono' (hf.norm.const_mul (Real.sqrt c₁)⁻¹) hMeas (ae_of_all _ fun v => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
  have hsc : Real.sqrt c₁ ≤ Real.sqrt (collisionFreq v) := Real.sqrt_le_sqrt (hFreqPos v)
  have h1 : Real.sqrt (unitMaxwellian v) * |f v| =
      (Real.sqrt (collisionFreq v))⁻¹ * (Real.sqrt (collisionFreq v) * Real.sqrt (unitMaxwellian v) * |f v|) := by
    have hsPos : Real.sqrt (collisionFreq v) ≠ 0 := (Real.sqrt_pos.mpr (lt_of_lt_of_le hc₁ (hFreqPos v))).ne'
    field_simp [hsPos]
  rw [h1]
  have hinv : (Real.sqrt (collisionFreq v))⁻¹ ≤ (Real.sqrt c₁)⁻¹ :=
    inv_anti₀ (Real.sqrt_pos.mpr hc₁) hsc
  exact mul_le_mul_of_nonneg_right hinv (by positivity)

private lemma invDomain_stress_r (i j : Fin 3) :
    MemLp (fun v : Vec3 => Real.sqrt (collisionFreq v) * Real.sqrt (unitMaxwellian v) * tracelessStress v i j) 2 volume := by
  refine memLp_sqrtFreq_sqrtM_of_poly (by unfold tracelessStress normSq3 dot3; fun_prop) (C := 2) fun v => ?_
  have hcoord : ∀ k : Fin 3, |v k| ≤ 1 + normSq3 v := fun k => by
    have hsq : v k ^ 2 ≤ normSq3 v := by
      simp only [normSq3, dot3, Fin.sum_univ_three]
      fin_cases k
      · change v 0 ^ 2 ≤ _; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
      · change v 1 ^ 2 ≤ _; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
      · change v 2 ^ 2 ≤ _; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    nlinarith [abs_nonneg (v k), sq_abs (v k)]
  unfold tracelessStress
  have h1 : |v i * v j| ≤ (1 + normSq3 v) ^ 2 := by
    rw [abs_mul]; nlinarith [hcoord i, hcoord j, abs_nonneg (v i), abs_nonneg (v j)]
  have h2 : |(normSq3 v / 3) * kroneckerDelta i j| ≤ (1 + normSq3 v) ^ 2 := by
    have hkd : |kroneckerDelta i j| ≤ 1 := by unfold kroneckerDelta; split_ifs <;> norm_num
    rw [abs_mul, abs_div, abs_of_nonneg (normSq3_nonneg_r v), abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have hnn := normSq3_nonneg_r v
    nlinarith
  have := abs_sub (v i * v j) ((normSq3 v / 3) * kroneckerDelta i j)
  linarith

private lemma invDomain_heat_r (i : Fin 3) :
    MemLp (fun v : Vec3 => Real.sqrt (collisionFreq v) * Real.sqrt (unitMaxwellian v) * heatFluxMode v i) 2 volume := by
  refine memLp_sqrtFreq_sqrtM_of_poly (by unfold heatFluxMode energyMode normSq3 dot3; fun_prop) (C := 3) fun v => ?_
  have hcoord : |v i| ≤ 1 + normSq3 v := by
    have hsq : v i ^ 2 ≤ normSq3 v := by
      simp only [normSq3, dot3, Fin.sum_univ_three]
      fin_cases i
      · change v 0 ^ 2 ≤ _; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
      · change v 1 ^ 2 ≤ _; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
      · change v 2 ^ 2 ≤ _; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    nlinarith [abs_nonneg (v i), sq_abs (v i)]
  unfold heatFluxMode energyMode
  rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hnn := normSq3_nonneg_r v
  have h1 : |normSq3 v - 5| ≤ 5 * (1 + normSq3 v) := by
    rw [abs_le]; constructor <;> linarith
  have h2 : |v i| * (|normSq3 v - 5| / 2) ≤ (1 + normSq3 v) * (5 * (1 + normSq3 v) / 2) :=
    mul_le_mul hcoord (by linarith) (by positivity) (by linarith)
  nlinarith

private lemma invDomain_invBasis_r (k : Fin 5) :
    MemLp (fun v : Vec3 => Real.sqrt (collisionFreq v) * Real.sqrt (unitMaxwellian v) * invBasis k v) 2 volume := by
  have hCont : Continuous (invBasis k) := by
    fin_cases k <;> unfold invBasis energyMode normSq3 dot3 <;> fun_prop
  refine memLp_sqrtFreq_sqrtM_of_poly hCont (C := 3) fun v => ?_
  have hnn := normSq3_nonneg_r v
  have hcoord : ∀ a : Fin 3, |v a| ≤ 1 + normSq3 v := fun a => by
    have hsq : v a ^ 2 ≤ normSq3 v := by
      simp only [normSq3, dot3, Fin.sum_univ_three]
      fin_cases a
      · change v 0 ^ 2 ≤ _; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
      · change v 1 ^ 2 ≤ _; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
      · change v 2 ^ 2 ≤ _; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    nlinarith [abs_nonneg (v a), sq_abs (v a)]
  fin_cases k
  · simp only [invBasis, abs_one]; nlinarith
  · simp only [invBasis]; have := hcoord 0; nlinarith
  · simp only [invBasis]; have := hcoord 1; nlinarith
  · simp only [invBasis]; have := hcoord 2; nlinarith
  · simp only [invBasis, energyMode, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hsq : Real.sqrt (2 / 3 : ℝ) ≤ 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    have h1 : |(normSq3 v - 5) / 2 + 1| ≤ 2 * (1 + normSq3 v) ^ 2 := by
      have hr : (normSq3 v - 5) / 2 + 1 = (normSq3 v - 3) / 2 := by ring
      rw [hr, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h2 : |normSq3 v - 3| ≤ 3 * (1 + normSq3 v) := by rw [abs_le]; constructor <;> linarith
      nlinarith
    have := mul_le_mul hsq h1 (abs_nonneg _) zero_le_one
    nlinarith

/-- Lemma 3.1, the self-adjointness of `L = λ - K` on `L²(M)`, written on `L²(ℝ³)` with the map `h ↦ √M h`. The theorem has
no hypotheses.

There are bounded operators `K_1` and `invFreqOp` on `L²(ℝ³)`. `K_1` is compact and has the kernel `carlemanKernel 1` of
(3.3). `invFreqOp` is injective and multiplies by `λ⁻¹`. The domain of `L` is the range of `invFreqOp`, that is the set
of `u` with `λ u ∈ L²(ℝ³)`, and `L u = x - K_1 u` for `u = λ⁻¹ x`. The theorem says:
1. the domain is dense: only `y = 0` is orthogonal to it, and its closure is the whole space;
2. `⟨L u₁, u₂⟩ = ⟨u₁, L u₂⟩` for `u₁`, `u₂` in the domain;
3. for `y`, `z` in `L²(ℝ³)`, `⟨L u, y⟩ = ⟨u, z⟩` for all `u` in the domain if and only if `y` is in the domain and
   `z = L y`. So the adjoint of `L` is `L`. -/
theorem concrete_unbounded_L_self_adjoint_proof :
    ∃ (K_1 invFreqOp : L2Vec3 →L[ℝ] L2Vec3),
      IsCompactOperator K_1 ∧
      Function.Injective invFreqOp ∧
      (∀ f : L2Vec3, (K_1 f : Vec3 → ℝ) =ᵐ[volume] fun v => ∫ w : Vec3, carlemanKernel 1 v w * f w) ∧
      (∀ f : L2Vec3, (invFreqOp f : Vec3 → ℝ) =ᵐ[volume] fun v => (collisionFreq v)⁻¹ * f v) ∧
      (∀ y : L2Vec3, (∀ x : L2Vec3, inner ℝ (invFreqOp x) y = 0) → y = 0) ∧
      (LinearMap.range invFreqOp.toLinearMap).topologicalClosure = ⊤ ∧
      (∀ x₁ x₂ : L2Vec3,
        inner ℝ (x₁ - K_1 (invFreqOp x₁)) (invFreqOp x₂) =
          inner ℝ (invFreqOp x₁) (x₂ - K_1 (invFreqOp x₂))) ∧
      (∀ y z : L2Vec3,
        (∀ x : L2Vec3, inner ℝ (x - K_1 (invFreqOp x)) y = inner ℝ (invFreqOp x) z) ↔
          ∃ x : L2Vec3, y = invFreqOp x ∧ z = x - K_1 (invFreqOp x)) := by
  obtain ⟨K_1, _P_1, invFreqOp, _φ1, _ψ1,
    hK1Comp, hK1Rep, hK1Symm, _, _, _, _, _, _, _,
    hInvInj, hInvSymm, hInvRep, _, _⟩ :=
    concrete_hard_sphere_L2_operators_proof 1 zero_lt_one one_lt_two
  have hDenseOrth : ∀ y : L2Vec3, (∀ x : L2Vec3, inner ℝ (invFreqOp x) y = 0) → y = 0 := by
    intro y hy
    have hAy0 : invFreqOp y = 0 := by
      refine ext_inner_left ℝ fun x => ?_
      rw [← hInvSymm x y, inner_zero_right]
      exact hy x
    exact hInvInj (by simpa using hAy0)
  have hDenseTop : (LinearMap.range invFreqOp.toLinearMap).topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff]
    rw [Submodule.eq_bot_iff]
    intro y hy
    refine hDenseOrth y fun x => ?_
    exact (Submodule.mem_orthogonal _ y).mp hy (invFreqOp x) ⟨x, rfl⟩
  have hSymmDom : ∀ x₁ x₂ : L2Vec3,
      inner ℝ (x₁ - K_1 (invFreqOp x₁)) (invFreqOp x₂) =
        inner ℝ (invFreqOp x₁) (x₂ - K_1 (invFreqOp x₂)) := fun x₁ x₂ => by
    rw [inner_sub_left, inner_sub_right, hInvSymm x₁ x₂, hK1Symm rfl (invFreqOp x₁) (invFreqOp x₂)]
  have hGraphSA : ∀ y z : L2Vec3,
      (∀ x : L2Vec3, inner ℝ (x - K_1 (invFreqOp x)) y = inner ℝ (invFreqOp x) z) ↔
        ∃ x : L2Vec3, y = invFreqOp x ∧ z = x - K_1 (invFreqOp x) := by
    intro y z
    constructor
    · intro hAdj
      have hyEq : y = invFreqOp (z + K_1 y) := by
        refine ext_inner_left ℝ fun x => ?_
        have h1 := hAdj x
        rw [inner_sub_left, hK1Symm rfl (invFreqOp x) y, hInvSymm x (K_1 y), hInvSymm x z] at h1
        rw [map_add, inner_add_right]
        linarith
      refine ⟨z + K_1 y, hyEq, ?_⟩
      rw [← hyEq]; abel
    · rintro ⟨x₀, rfl, rfl⟩ x
      exact hSymmDom x x₀
  exact ⟨K_1, invFreqOp, hK1Comp, hInvInj, hK1Rep, hInvRep, hDenseOrth, hDenseTop, hSymmDom, hGraphSA⟩

private lemma concrete_bOps_exists
    (K_1 P_1 invFreqOp : L2Vec3 →L[ℝ] L2Vec3) (ψ_1 : Fin 5 → L2Vec3)
    (hK1Rep : ∀ f : L2Vec3, (K_1 f : Vec3 → ℝ) =ᵐ[volume] fun v => ∫ w : Vec3, carlemanKernel 1 v w * f w)
    (hψ1 : ∀ i : Fin 5, (ψ_1 i : Vec3 → ℝ) =ᵐ[volume] fun v => (unitMaxwellian v) ^ ((1 : ℝ) / 2) * invBasis i v)
    (hP1Eq : P_1 = ∑ i : Fin 5, (innerSL ℝ (ψ_1 i)).smulRight (ψ_1 i))
    (hInvRep : ∀ f : L2Vec3, (invFreqOp f : Vec3 → ℝ) =ᵐ[volume] fun v => (collisionFreq v)⁻¹ * f v)
    (hInjT1 : Function.Injective (ContinuousLinearMap.id ℝ L2Vec3 - (K_1 - P_1).comp invFreqOp)) :
    ∀ b : ℝ, 0 < b → b < 2 →
      ∃ (K_b P_b : L2Vec3 →L[ℝ] L2Vec3) (φ_b ψ_b : Fin 5 → L2Vec3),
        (∀ f : L2Vec3, (K_b f : Vec3 → ℝ) =ᵐ[volume] fun v => ∫ w : Vec3, carlemanKernel b v w * f w) ∧
        (∀ i : Fin 5, (φ_b i : Vec3 → ℝ) =ᵐ[volume] fun v => (unitMaxwellian v) ^ (1 - b / 2) * invBasis i v) ∧
        (∀ i : Fin 5, (ψ_b i : Vec3 → ℝ) =ᵐ[volume] fun v => (unitMaxwellian v) ^ (b / 2) * invBasis i v) ∧
        P_b = ∑ i : Fin 5, (innerSL ℝ (φ_b i)).smulRight (ψ_b i) ∧
        (b ≤ 1 → Function.Injective (ContinuousLinearMap.id ℝ L2Vec3 - (K_b - P_b).comp invFreqOp)) := by
  intro b hb0 hb2
  by_cases hb1 : b ≤ 1
  · obtain ⟨K_b, P_b, K_1', P_1', invFreqOp', _J_b, φ_b, ψ_b, ψ_1',
      _, _, _, _, _, _, hKbRep, hφb, hψb, hPbDef, hK1'Rep, hψ1', hP1'Eq, hInv'Rep, _,
      _, _, _, _, hReduce, _⟩ :=
      concrete_weighted_fredholm_intertwining_and_inversion_proof b hb0 hb1
    have hKeq : K_1' = K_1 := by
      ext1 f; apply Lp.ext_iff.mpr
      filter_upwards [hK1'Rep f, hK1Rep f] with v a c; rw [a, c]
    have hψeq : ψ_1' = ψ_1 := funext fun i => by
      apply Lp.ext_iff.mpr
      filter_upwards [hψ1' i, hψ1 i] with v a c; rw [a, c]
    have hPeq : P_1' = P_1 := by rw [hP1'Eq, hP1Eq, hψeq]
    have hIeq : invFreqOp' = invFreqOp := by
      ext1 f; apply Lp.ext_iff.mpr
      filter_upwards [hInv'Rep f, hInvRep f] with v a c; rw [a, c]
    have hInjB : Function.Injective (ContinuousLinearMap.id ℝ L2Vec3 - (K_b - P_b).comp invFreqOp) := by
      rw [hKeq, hPeq, hIeq] at hReduce
      exact (hReduce hInjT1).1
    exact ⟨K_b, P_b, φ_b, ψ_b, hKbRep, hφb, hψb, hPbDef, fun _ => hInjB⟩
  · obtain ⟨K_b, P_b, _inv, φ_b, ψ_b,
      _, hKbRep, _, hφb, hψb, _, hPbDef, _⟩ :=
      concrete_hard_sphere_L2_operators_proof b hb0 hb2
    exact ⟨K_b, P_b, φ_b, ψ_b, hKbRep, hφb, hψb, hPbDef, fun h => (hb1 h).elim⟩

private lemma invLP_comm_rotOpL2
    (K_1 P_1 sqrtInvFreqOp : L2Vec3 →L[ℝ] L2Vec3) (ψ_1 : Fin 5 → L2Vec3)
    (S_equiv : L2Vec3 ≃L[ℝ] L2Vec3) (invLP_op : L2Vec3 →L[ℝ] L2Vec3)
    (hK1Rep : ∀ f : L2Vec3, (K_1 f : Vec3 → ℝ) =ᵐ[volume] fun v => ∫ w : Vec3, carlemanKernel 1 v w * f w)
    (hψ1 : ∀ i : Fin 5, (ψ_1 i : Vec3 → ℝ) =ᵐ[volume] fun v => (unitMaxwellian v) ^ ((1 : ℝ) / 2) * invBasis i v)
    (hP1Eq : P_1 = ∑ i : Fin 5, (innerSL ℝ (ψ_1 i)).smulRight (ψ_1 i))
    (hSqrtInvRep : ∀ f : L2Vec3, (sqrtInvFreqOp f : Vec3 → ℝ) =ᵐ[volume]
      fun v => (Real.sqrt (collisionFreq v))⁻¹ * f v)
    (hSEquivEq : S_equiv.toContinuousLinearMap =
      ContinuousLinearMap.id ℝ L2Vec3 - sqrtInvFreqOp.comp ((K_1 - P_1).comp sqrtInvFreqOp))
    (hInvLPDef : invLP_op = sqrtInvFreqOp.comp (S_equiv.symm.toContinuousLinearMap.comp sqrtInvFreqOp))
    (R : Fin 3 → Fin 3 → ℝ) (hR : IsOrthogonal3 R) :
    (rotOpL2 R hR).comp invLP_op = invLP_op.comp (rotOpL2 R hR) := by
  have hSEquivApply : ∀ x : L2Vec3, S_equiv x =
      (ContinuousLinearMap.id ℝ L2Vec3 - sqrtInvFreqOp.comp ((K_1 - P_1).comp sqrtInvFreqOp)) x := fun x =>
    congrFun (congrArg DFunLike.coe hSEquivEq) x
  have hRK := rotOpL2_comm_K1 R hR K_1 hK1Rep
  have hRP := rotOpL2_comm_P1 R hR P_1 ψ_1 hψ1 hP1Eq
  have hRSq := rotOpL2_comm_sqrtInvFreq R hR sqrtInvFreqOp hSqrtInvRep
  set S : L2Vec3 →L[ℝ] L2Vec3 :=
    ContinuousLinearMap.id ℝ L2Vec3 - sqrtInvFreqOp.comp ((K_1 - P_1).comp sqrtInvFreqOp)
  have hRS : (rotOpL2 R hR).comp S = S.comp (rotOpL2 R hR) := by
    ext1 x
    simp only [S, ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply]
    rw [map_sub]
    congr 1
    have h1 := congrFun (congrArg DFunLike.coe hRSq) ((K_1 - P_1) (sqrtInvFreqOp x))
    have h2 := congrFun (congrArg DFunLike.coe hRK) (sqrtInvFreqOp x)
    have h3 := congrFun (congrArg DFunLike.coe hRP) (sqrtInvFreqOp x)
    have h4 := congrFun (congrArg DFunLike.coe hRSq) x
    simp only [ContinuousLinearMap.comp_apply] at h1 h2 h3 h4
    change rotOpL2 R hR (sqrtInvFreqOp ((K_1 - P_1) (sqrtInvFreqOp x))) =
      sqrtInvFreqOp ((K_1 - P_1) (sqrtInvFreqOp (rotOpL2 R hR x)))
    rw [h1]
    congr 1
    change rotOpL2 R hR (K_1 (sqrtInvFreqOp x) - P_1 (sqrtInvFreqOp x)) =
      K_1 (sqrtInvFreqOp (rotOpL2 R hR x)) - P_1 (sqrtInvFreqOp (rotOpL2 R hR x))
    rw [map_sub, h2, h3, h4]
  have hRSInv : ∀ y : L2Vec3, rotOpL2 R hR (S_equiv.symm y) = S_equiv.symm (rotOpL2 R hR y) := by
    intro y
    apply S_equiv.injective
    rw [S_equiv.apply_symm_apply, hSEquivApply]
    have h1 := congrFun (congrArg DFunLike.coe hRS) (S_equiv.symm y)
    simp only [ContinuousLinearMap.comp_apply] at h1
    rw [← h1]
    congr 1
    rw [← hSEquivApply, S_equiv.apply_symm_apply]
  ext1 x
  rw [hInvLPDef]
  have h1 := congrFun (congrArg DFunLike.coe hRSq) (S_equiv.symm (sqrtInvFreqOp x))
  have h3 := congrFun (congrArg DFunLike.coe hRSq) x
  simp only [ContinuousLinearMap.comp_apply] at h1 h3 ⊢
  change rotOpL2 R hR (sqrtInvFreqOp (S_equiv.symm (sqrtInvFreqOp x))) =
    sqrtInvFreqOp (S_equiv.symm (sqrtInvFreqOp (rotOpL2 R hR x)))
  rw [h1, hRSInv (sqrtInvFreqOp x), h3]

private def InvDom_r (f : Vec3 → ℝ) : Prop :=
  MemLp (fun v : Vec3 => Real.sqrt (collisionFreq v) * Real.sqrt (unitMaxwellian v) * f v) 2 volume

private noncomputable def sqrtML2_r (f : Vec3 → ℝ) (hf : InvDom_r f) : L2Vec3 :=
  (memLp_sqrtM_of_invDomain hf).toLp (fun v => Real.sqrt (unitMaxwellian v) * f v)

private lemma sqrtML2_r_coeFn (f : Vec3 → ℝ) (hf : InvDom_r f) :
    (sqrtML2_r f hf : Vec3 → ℝ) =ᵐ[volume] fun v => Real.sqrt (unitMaxwellian v) * f v :=
  (memLp_sqrtM_of_invDomain hf).coeFn_toLp

private lemma inner_sqrtML2_r_eq_gauss (f g : Vec3 → ℝ) (hf : InvDom_r f) (hg : InvDom_r g) :
    inner ℝ (sqrtML2_r f hf) (sqrtML2_r g hg) = gaussianExpect3D (fun v => f v * g v) := by
  have hInt : Integrable (fun v : Vec3 => f v * g v * unitMaxwellian v) volume := by
    have h1 := L2.integrable_inner (𝕜 := ℝ) (sqrtML2_r f hf) (sqrtML2_r g hg)
    refine h1.congr ?_
    filter_upwards [sqrtML2_r_coeFn f hf, sqrtML2_r_coeFn g hg] with v hfv hgv
    simp only [RCLike.inner_apply, conj_trivial]
    rw [hfv, hgv]
    have hsq : Real.sqrt (unitMaxwellian v) * Real.sqrt (unitMaxwellian v) = unitMaxwellian v :=
      Real.mul_self_sqrt (unitMaxwellian_pos_r v).le
    calc (Real.sqrt (unitMaxwellian v) * g v) * (Real.sqrt (unitMaxwellian v) * f v)
        = f v * g v * (Real.sqrt (unitMaxwellian v) * Real.sqrt (unitMaxwellian v)) := by ring
      _ = f v * g v * unitMaxwellian v := by rw [hsq]
  rw [L2.inner_def]
  have hEq : (fun v : Vec3 => inner ℝ ((sqrtML2_r f hf : Vec3 → ℝ) v) ((sqrtML2_r g hg : Vec3 → ℝ) v)) =ᵐ[volume]
      fun v => f v * g v * unitMaxwellian v := by
    filter_upwards [sqrtML2_r_coeFn f hf, sqrtML2_r_coeFn g hg] with v hfv hgv
    simp only [RCLike.inner_apply, conj_trivial]
    rw [hfv, hgv]
    have hsq : Real.sqrt (unitMaxwellian v) * Real.sqrt (unitMaxwellian v) = unitMaxwellian v :=
      Real.mul_self_sqrt (unitMaxwellian_pos_r v).le
    calc (Real.sqrt (unitMaxwellian v) * g v) * (Real.sqrt (unitMaxwellian v) * f v)
        = f v * g v * (Real.sqrt (unitMaxwellian v) * Real.sqrt (unitMaxwellian v)) := by ring
      _ = f v * g v * unitMaxwellian v := by rw [hsq]
  rw [integral_congr_ae hEq, integral_vec3_eq_iterated_r hInt]
  rfl

private lemma orth_P1_of_isOrthToInvariants
    (P_1 : L2Vec3 →L[ℝ] L2Vec3) (ψ_1 : Fin 5 → L2Vec3)
    (hψ1 : ∀ i : Fin 5, (ψ_1 i : Vec3 → ℝ) =ᵐ[volume] fun v => (unitMaxwellian v) ^ ((1 : ℝ) / 2) * invBasis i v)
    (hP1Eq : P_1 = ∑ i : Fin 5, (innerSL ℝ (ψ_1 i)).smulRight (ψ_1 i))
    (f : Vec3 → ℝ) (hf : InvDom_r f) (hOrth : IsOrthToInvariants f) :
    P_1 (sqrtML2_r f hf) = 0 := by
  simp only [hP1Eq, sum_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hInn0 : inner ℝ (ψ_1 i) (sqrtML2_r f hf) = 0 := by
    have hEq : ψ_1 i = sqrtML2_r (invBasis i) (invDomain_invBasis_r i) := by
      apply Lp.ext_iff.mpr
      filter_upwards [hψ1 i, sqrtML2_r_coeFn (invBasis i) (invDomain_invBasis_r i)] with v h1 h2
      rw [h1, h2, Real.sqrt_eq_rpow]
    rw [hEq, real_inner_comm, inner_sqrtML2_r_eq_gauss f (invBasis i) hf (invDomain_invBasis_r i)]
    fin_cases i
    · simpa [invBasis, collisionInvariant, dot3] using hOrth 1 0 0
    · simpa [invBasis, collisionInvariant, dot3, Fin.sum_univ_three] using hOrth 0 0 ![1, 0, 0]
    · simpa [invBasis, collisionInvariant, dot3, Fin.sum_univ_three] using hOrth 0 0 ![0, 1, 0]
    · simpa [invBasis, collisionInvariant, dot3, Fin.sum_univ_three] using hOrth 0 0 ![0, 0, 1]
    · change gaussianExpect3D (fun v => f v * invBasis 4 v) = 0
      have hEq4 : (fun v : Vec3 => f v * invBasis 4 v) =
          fun v => Real.sqrt (2 / 3 : ℝ) * (f v * collisionInvariant 1 0 1 v) := by
        funext v; simp [invBasis, collisionInvariant, dot3]; ring
      rw [hEq4]
      unfold gaussianExpect3D
      simp_rw [show ∀ x y z : ℝ,
          Real.sqrt (2 / 3 : ℝ) * (f ![x, y, z] * collisionInvariant 1 0 1 ![x, y, z]) * unitMaxwellian ![x, y, z] =
          Real.sqrt (2 / 3 : ℝ) * (f ![x, y, z] * collisionInvariant 1 0 1 ![x, y, z] * unitMaxwellian ![x, y, z])
          by intros; ring, integral_const_mul]
      have h0 := hOrth 1 1 0
      unfold gaussianExpect3D at h0
      rw [h0, mul_zero]
  rw [hInn0, zero_smul]

private lemma isOrthToInvariants_of_P1_zero
    (P_1 : L2Vec3 →L[ℝ] L2Vec3) (ψ_1 : Fin 5 → L2Vec3)
    (hψ1 : ∀ i : Fin 5, (ψ_1 i : Vec3 → ℝ) =ᵐ[volume] fun v => (unitMaxwellian v) ^ ((1 : ℝ) / 2) * invBasis i v)
    (hP1Eq : P_1 = ∑ i : Fin 5, (innerSL ℝ (ψ_1 i)).smulRight (ψ_1 i))
    (f : Vec3 → ℝ) (hf : InvDom_r f) (hPf0 : P_1 (sqrtML2_r f hf) = 0) :
    IsOrthToInvariants f := by
  intro α d bv
  let c : Fin 5 → ℝ := ![α - d, bv 0, bv 1, bv 2, d / Real.sqrt (2 / 3 : ℝ)]
  have hCoeffs : ∀ v : Vec3, collisionInvariant α bv d v = ∑ i : Fin 5, c i * invBasis i v := fun v => by
    have hsq : Real.sqrt (2 / 3 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    simp only [Fin.sum_univ_five, c, invBasis, collisionInvariant, dot3, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hsq]; ring
  have hDomCI : InvDom_r (collisionInvariant α bv d) := by
    have hSum : MemLp (fun v : Vec3 => ∑ i : Fin 5,
        c i * (Real.sqrt (collisionFreq v) * Real.sqrt (unitMaxwellian v) * invBasis i v)) 2 volume :=
      memLp_finsetSum Finset.univ fun i _ => (invDomain_invBasis_r i).const_mul (c i)
    exact hSum.ae_eq (ae_of_all _ fun v => by
      dsimp only
      rw [hCoeffs v, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring)
  rw [← inner_sqrtML2_r_eq_gauss f (collisionInvariant α bv d) hf hDomCI]
  have hCI_eq : sqrtML2_r (collisionInvariant α bv d) hDomCI = ∑ i : Fin 5, c i • ψ_1 i := by
    apply Lp.ext_iff.mpr
    have hSumAE : ((∑ i : Fin 5, c i • ψ_1 i : L2Vec3) : Vec3 → ℝ) =ᵐ[volume]
        fun v => ∑ i : Fin 5, c i * (ψ_1 i : Vec3 → ℝ) v := by
      have hAux : ∀ s : Finset (Fin 5),
          ((∑ i ∈ s, c i • ψ_1 i : L2Vec3) : Vec3 → ℝ) =ᵐ[volume]
            fun v => ∑ i ∈ s, c i * (ψ_1 i : Vec3 → ℝ) v := by
        intro s; classical
        induction s using Finset.induction_on with
        | empty => simp only [Finset.sum_empty]; exact Lp.coeFn_zero ℝ 2 volume
        | @insert a s ha ih =>
          simp only [Finset.sum_insert ha]
          filter_upwards [Lp.coeFn_add (c a • ψ_1 a) (∑ i ∈ s, c i • ψ_1 i),
            Lp.coeFn_smul (c a) (ψ_1 a), ih] with v hadd hsm hs
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hadd hsm ⊢
          rw [hadd, hsm, hs]
      exact hAux Finset.univ
    have hAllψ : ∀ᵐ v : Vec3 ∂volume, ∀ i : Fin 5,
        (ψ_1 i : Vec3 → ℝ) v = (unitMaxwellian v) ^ ((1 : ℝ) / 2) * invBasis i v :=
      ae_all_iff.mpr hψ1
    filter_upwards [sqrtML2_r_coeFn (collisionInvariant α bv d) hDomCI, hSumAE, hAllψ] with v h1 h2 h3
    rw [h1, h2, hCoeffs v, Real.sqrt_eq_rpow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [h3 i]; ring
  rw [hCI_eq, inner_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [inner_smul_right]
  have hP1i : inner ℝ (sqrtML2_r f hf) (ψ_1 i) = 0 := by
    have h0 : inner ℝ (ψ_1 i) (P_1 (sqrtML2_r f hf)) = 0 := by rw [hPf0, inner_zero_right]
    have hP1eq : inner ℝ (ψ_1 i) (P_1 (sqrtML2_r f hf)) = inner ℝ (ψ_1 i) (sqrtML2_r f hf) := by
      obtain ⟨_, _, _, φ_1', ψ_1', _, _, _, hφ1', hψ1', hInn1', _, _, _, _, _, _, _, _, _⟩ :=
        concrete_hard_sphere_L2_operators_proof 1 zero_lt_one one_lt_two
      have hEqψ : ∀ j : Fin 5, φ_1' j = ψ_1 j ∧ ψ_1' j = ψ_1 j := fun j =>
        ⟨Lp.ext_iff.mpr (by filter_upwards [hφ1' j, hψ1 j] with v a c; rw [a, c]; norm_num),
         Lp.ext_iff.mpr (by filter_upwards [hψ1' j, hψ1 j] with v a c; rw [a, c])⟩
      simp only [hP1Eq, sum_apply, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply, inner_sum, inner_smul_right]
      have hdelta : ∀ j : Fin 5, inner ℝ (ψ_1 i) (ψ_1 j) = if i = j then 1 else 0 := fun j => by
        rw [← (hEqψ i).1, ← (hEqψ j).2]; exact hInn1' i j
      simp_rw [hdelta, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq Finset.univ i]; simp
    rw [real_inner_comm]; rwa [hP1eq] at h0
  rw [hP1i, mul_zero]

/-- Lemma 3.1 and (3.1)-(3.2) under three hypotheses on `K_1`. There are operators `K_1`, `P_1`, `λ⁻¹`, `λ^{-1/2}` and
functions `ψ_1 i` with the displayed formulas such that the following holds. Suppose that
1. `K_1 ψ_1 i = λ ψ_1 i`;
2. `⟨w, w - λ^{-1/2} K_1 λ^{-1/2} w⟩ ≥ 0` for all `w`;
3. `B M M_* (Δh)²` is integrable with integral zero for the continuous `h` of every null vector of `λ - K_1`.

Then there are a record `O` and operators with the properties that
`concrete_collision_operator_system_realization_unconditional_proof` lists below. `carleman_three_b1_premises_proof` proves the
three hypotheses, and the later theorem has none. The self-adjointness of `L` is not part of this statement; it is
`concrete_unbounded_L_self_adjoint_proof`. -/
theorem concrete_collision_operator_system_realization_proof :
    ∃ (K_1 P_1 invFreqOp sqrtInvFreqOp : L2Vec3 →L[ℝ] L2Vec3) (ψ_1 : Fin 5 → L2Vec3),
      (∀ f : L2Vec3, (K_1 f : Vec3 → ℝ) =ᵐ[volume] fun v => ∫ w : Vec3, carlemanKernel 1 v w * f w) ∧
      (∀ i : Fin 5, (ψ_1 i : Vec3 → ℝ) =ᵐ[volume] fun v => (unitMaxwellian v) ^ ((1 : ℝ) / 2) * invBasis i v) ∧
      P_1 = ∑ i : Fin 5, (innerSL ℝ (ψ_1 i)).smulRight (ψ_1 i) ∧
      (∀ f : L2Vec3, (invFreqOp f : Vec3 → ℝ) =ᵐ[volume] fun v => (collisionFreq v)⁻¹ * f v) ∧
      (∀ f : L2Vec3, (sqrtInvFreqOp f : Vec3 → ℝ) =ᵐ[volume]
        fun v => (Real.sqrt (collisionFreq v))⁻¹ * f v) ∧
      (((∀ i : Fin 5, (K_1 (ψ_1 i) : Vec3 → ℝ) =ᵐ[volume]
            fun v => collisionFreq v * (ψ_1 i : Vec3 → ℝ) v) ∧
        (∀ w : L2Vec3, 0 ≤ inner ℝ w (w - sqrtInvFreqOp (K_1 (sqrtInvFreqOp w)))) ∧
        (∀ u : L2Vec3, ∀ h : Vec3 → ℝ,
          (fun v : Vec3 => ∫ w : Vec3, carlemanKernel 1 v w * u w) =ᵐ[volume]
            (fun v : Vec3 => collisionFreq v * u v) →
          Continuous h →
          (fun v : Vec3 => (unitMaxwellian v) ^ (-(1 : ℝ) / 2) * u v) =ᵐ[volume] h →
          Integrable (collisionDirichletIntegrand h) collisionMeasure3 ∧
          (∫ p, collisionDirichletIntegrand h p ∂collisionMeasure3) = 0)) →
        ∃ (O : CollisionOperatorSystem) (S_equiv : L2Vec3 ≃L[ℝ] L2Vec3)
          (invLP_op Q_print : L2Vec3 →L[ℝ] L2Vec3) (c₀ : ℝ),
          0 < c₀ ∧
          S_equiv.toContinuousLinearMap =
            ContinuousLinearMap.id ℝ L2Vec3 - sqrtInvFreqOp.comp ((K_1 - P_1).comp sqrtInvFreqOp) ∧
          invLP_op = sqrtInvFreqOp.comp (S_equiv.symm.toContinuousLinearMap.comp sqrtInvFreqOp) ∧
          (∀ w : L2Vec3, sqrtInvFreqOp (Q_print w) = (ContinuousLinearMap.id ℝ L2Vec3 - P_1) (sqrtInvFreqOp w)) ∧
          (∀ w : L2Vec3, c₀ * ‖Q_print w‖ ^ 2 ≤ inner ℝ w (w - sqrtInvFreqOp (K_1 (sqrtInvFreqOp w)))) ∧
          (∀ f : Vec3 → ℝ, O.InvDomain f ↔
            MemLp (fun v : Vec3 => Real.sqrt (collisionFreq v) * Real.sqrt (unitMaxwellian v) * f v) 2 volume) ∧
          (∀ f g : Vec3 → ℝ, ∀ fL2 gL2 : L2Vec3, O.InvDomain f → O.InvDomain g →
            (fL2 : Vec3 → ℝ) =ᵐ[volume] (fun v => Real.sqrt (unitMaxwellian v) * f v) →
            (gL2 : Vec3 → ℝ) =ᵐ[volume] (fun v => Real.sqrt (unitMaxwellian v) * g v) →
            O.invPairing f g = inner ℝ fL2 (invLP_op gL2)) ∧
          (∀ b : ℝ, (hb0 : 0 < b) → (hb2 : b < 2) →
            (∀ f : L2Vec3, ((O.conjEquiv b hb0 hb2) (O.K_op b ((O.conjEquiv b hb0 hb2).symm f)) : Vec3 → ℝ) =ᵐ[volume]
              fun v => ∫ w : Vec3, carlemanKernel b v w * f w) ∧
            (∃ φ_b ψ_b : Fin 5 → L2Vec3,
              (∀ i : Fin 5, (φ_b i : Vec3 → ℝ) =ᵐ[volume] fun v => (unitMaxwellian v) ^ (1 - b / 2) * invBasis i v) ∧
              (∀ i : Fin 5, (ψ_b i : Vec3 → ℝ) =ᵐ[volume] fun v => (unitMaxwellian v) ^ (b / 2) * invBasis i v) ∧
              ((O.conjEquiv b hb0 hb2).toContinuousLinearMap.comp (O.P_op b)).comp
                (O.conjEquiv b hb0 hb2).symm.toContinuousLinearMap =
                  ∑ i : Fin 5, (innerSL ℝ (φ_b i)).smulRight (ψ_b i)) ∧
            ((O.conjEquiv b hb0 hb2).toContinuousLinearMap.comp (O.invFreqOp b)).comp
              (O.conjEquiv b hb0 hb2).symm.toContinuousLinearMap = invFreqOp) ∧
          (∀ b : ℝ, 0 < b → b < 2 → IsCompactOperator (O.K_op b) ∧ IsCompactOperator (O.compactPert b)) ∧
          (∃ c₁ : ℝ, 0 < c₁ ∧ ∀ h : O.FormFn, c₁ * O.orthFormNormSq h ≤ O.dirichletForm h h) ∧
          (∀ b : ℝ, 0 < b → b ≤ 1 →
            ∃ inv : (O.L2Mb b).Carrier ≃L[ℝ] (O.L2Mb b).Carrier,
              inv.symm.toContinuousLinearMap =
                ContinuousLinearMap.id ℝ (O.L2Mb b).Carrier - O.compactPert b) ∧
          0 < O.viscosity ∧
          0 < O.diffusivity ∧
          (∀ i j k l : Fin 3,
            O.invPairing (fun v => tracelessStress v i j) (fun v => tracelessStress v k l) =
              O.viscosity * isotropicRank4 i j k l) ∧
          (∀ i j : Fin 3,
            O.invPairing (fun v => heatFluxMode v i) (fun v => heatFluxMode v j) =
              thermalHeatCapacity * O.diffusivity * kroneckerDelta i j) ∧
          (∀ i j k : Fin 3,
            O.invPairing (fun v => tracelessStress v i j) (fun v => heatFluxMode v k) = 0)) := by
  obtain ⟨K_1, P_1, invFreqOp, sqrtInvFreqOp, ψ_1,
    _hK1Comp, _hP1Comp, _hInvInj, _hSqrtInvInj, _hSqComp, hK1Rep, hψ1, hP1Eq,
    hInvRep, hSqrtInvRep, hSSymm, hSpectral⟩ :=
    concrete_L2_boltzmann_spectral_gap_and_inverse_proof
  refine ⟨K_1, P_1, invFreqOp, sqrtInvFreqOp, ψ_1,
    hK1Rep, hψ1, hP1Eq, hInvRep, hSqrtInvRep, ?_⟩
  rintro ⟨hK1Inv, hPosForm, hColZero⟩
  obtain ⟨c₁, _c₂, hc₁, _hc₂, hFreq⟩ := collision_freq_comparable_proof
  have hFreqPos : ∀ v : Vec3, 0 < collisionFreq v := fun v => by
    have hw : 1 ≤ weightM v := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [normSq3_nonneg_r v])
    nlinarith [(hFreq v).1]
  have hK1Symm : ∀ f g : L2Vec3, inner ℝ (K_1 f) g = inner ℝ f (K_1 g) := by
    obtain ⟨K_1', _, _, _, _, _, hK1'Rep, hK1'Symm, _⟩ :=
      concrete_hard_sphere_L2_operators_proof 1 zero_lt_one one_lt_two
    have hEq : K_1 = K_1' := by
      ext1 f; apply Lp.ext_iff.mpr
      filter_upwards [hK1Rep f, hK1'Rep f] with v h1 h2; rw [h1, h2]
    rw [hEq]; exact hK1'Symm rfl
  have hP1Idem : P_1.comp P_1 = P_1 := by
    obtain ⟨_, P_1', _, φ_1', ψ_1', _, _, _, hφ1', hψ1', _, hP1'Def, _, hP1'Idem, _⟩ :=
      concrete_hard_sphere_L2_operators_proof 1 zero_lt_one one_lt_two
    have hEqP : P_1 = P_1' := by
      rw [hP1Eq, hP1'Def]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : φ_1' i = ψ_1 i := Lp.ext_iff.mpr (by
        filter_upwards [hφ1' i, hψ1 i] with v a c; rw [a, c]; norm_num)
      have h2 : ψ_1' i = ψ_1 i := Lp.ext_iff.mpr (by
        filter_upwards [hψ1' i, hψ1 i] with v a c; rw [a, c])
      rw [h1, h2]
    rw [hEqP]; exact hP1'Idem
  have hSqrtInvSymm : ∀ x y : L2Vec3, inner ℝ (sqrtInvFreqOp x) y = inner ℝ x (sqrtInvFreqOp y) := fun x y => by
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hSqrtInvRep x, hSqrtInvRep y] with v hx hy
    simp only [RCLike.inner_apply, conj_trivial]; rw [hx, hy]; ring
  -- 1. Injectivity of I - (K_1 - P_1) λ⁻¹, by concrete_weighted_fredholm_intertwining_and_inversion_proof for b = 1
  have hInjT1 : Function.Injective (ContinuousLinearMap.id ℝ L2Vec3 - (K_1 - P_1).comp invFreqOp) := by
    obtain ⟨_, _, K_1', P_1', invFreqOp', _, _, _, ψ_1',
      _, _, _, _, _, _, _, _, _, _, hK1'Rep, hψ1', hP1'Eq, hInv'Rep, _,
      _, _, _, _, _, hBridge⟩ :=
      concrete_weighted_fredholm_intertwining_and_inversion_proof 1 zero_lt_one le_rfl
    have hKeq : K_1' = K_1 := by
      ext1 f; apply Lp.ext_iff.mpr
      filter_upwards [hK1'Rep f, hK1Rep f] with v h1 h2; rw [h1, h2]
    have hIeq : invFreqOp' = invFreqOp := by
      ext1 f; apply Lp.ext_iff.mpr
      filter_upwards [hInv'Rep f, hInvRep f] with v h1 h2; rw [h1, h2]
    have hψeq : ψ_1' = ψ_1 := funext fun i => by
      apply Lp.ext_iff.mpr
      filter_upwards [hψ1' i, hψ1 i] with v h1 h2; rw [h1, h2]
    have hPeq : P_1' = P_1 := by rw [hP1'Eq, hP1Eq, hψeq]
    rw [hKeq, hIeq, hψeq, hPeq] at hBridge
    exact (hBridge ⟨hK1Inv, hColZero⟩).1
  -- 2. Spectral gap, S_equiv, invLP_op, and L⁻¹ on ker P_1
  obtain ⟨S_equiv, invLP_op, c₀, hc₀, hSEquivEq, hInvLPDef, _hGapS, hGapKerP1,
    hInvLPSymm, hInvLPPos, hInvLPOnKerP1⟩ := hSpectral hInjT1 hPosForm
  have hSEquivApply : ∀ x : L2Vec3, S_equiv x =
      (ContinuousLinearMap.id ℝ L2Vec3 - sqrtInvFreqOp.comp ((K_1 - P_1).comp sqrtInvFreqOp)) x := fun x =>
    congrFun (congrArg DFunLike.coe hSEquivEq) x
  -- 3. invLP_op commutes with O(3)
  have hInvLPCommRot : ∀ (R : Fin 3 → Fin 3 → ℝ) (hR : IsOrthogonal3 R),
      (rotOpL2 R hR).comp invLP_op = invLP_op.comp (rotOpL2 R hR) := fun R hR =>
    invLP_comm_rotOpL2 K_1 P_1 sqrtInvFreqOp ψ_1 S_equiv invLP_op
      hK1Rep hψ1 hP1Eq hSqrtInvRep hSEquivEq hInvLPDef R hR
  -- 4. The form operator B = I - λ^{-1/2} K_1 λ^{-1/2} and the projection Q_print
  let B : L2Vec3 →L[ℝ] L2Vec3 :=
    ContinuousLinearMap.id ℝ L2Vec3 - sqrtInvFreqOp.comp (K_1.comp sqrtInvFreqOp)
  have hBSymm : ∀ x y : L2Vec3, inner ℝ (B x) y = inner ℝ x (B y) := fun x y => by
    simp only [B, sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
      inner_sub_left, inner_sub_right]
    congr 1
    rw [hSqrtInvSymm, hK1Symm, ← hSqrtInvSymm]
  have hBPos : ∀ x : L2Vec3, 0 ≤ inner ℝ x (B x) := hPosForm
  let sqrtFreqΨ : Fin 5 → L2Vec3 := fun i => (invDomain_invBasis_r i).toLp _
  have hSqrtFreqΨ_eq : ∀ i : Fin 5, sqrtInvFreqOp (sqrtFreqΨ i) = ψ_1 i := fun i => by
    apply Lp.ext_iff.mpr
    filter_upwards [hSqrtInvRep (sqrtFreqΨ i), (invDomain_invBasis_r i).coeFn_toLp, hψ1 i] with v h1 h2 h3
    rw [h1, h2, h3, ← Real.sqrt_eq_rpow, ← mul_assoc, ← mul_assoc,
      inv_mul_cancel₀ (Real.sqrt_pos.mpr (hFreqPos v)).ne', one_mul]
  have hBKerΨ : ∀ i : Fin 5, B (sqrtFreqΨ i) = 0 := fun i => by
    simp only [B, sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, hSqrtFreqΨ_eq i]
    apply sub_eq_zero.mpr
    apply Lp.ext_iff.mpr
    filter_upwards [(invDomain_invBasis_r i).coeFn_toLp, hSqrtInvRep (K_1 (ψ_1 i)), hK1Inv i, hψ1 i]
      with v h1 h2 h3 h4
    rw [h1, h2, h3, h4, ← Real.sqrt_eq_rpow]
    have hsPos : Real.sqrt (collisionFreq v) ≠ 0 := (Real.sqrt_pos.mpr (hFreqPos v)).ne'
    have hsq : Real.sqrt (collisionFreq v) * Real.sqrt (collisionFreq v) = collisionFreq v :=
      Real.mul_self_sqrt (hFreqPos v).le
    calc Real.sqrt (collisionFreq v) * Real.sqrt (unitMaxwellian v) * invBasis i v
        = (Real.sqrt (collisionFreq v))⁻¹ * (Real.sqrt (collisionFreq v) * Real.sqrt (collisionFreq v)) *
            (Real.sqrt (unitMaxwellian v) * invBasis i v) := by field_simp [hsPos]
      _ = (Real.sqrt (collisionFreq v))⁻¹ * (collisionFreq v * (Real.sqrt (unitMaxwellian v) * invBasis i v)) := by
            rw [hsq]; ring
  let P_print : L2Vec3 →L[ℝ] L2Vec3 :=
    ∑ i : Fin 5, ((innerSL ℝ (ψ_1 i)).comp sqrtInvFreqOp).smulRight (sqrtFreqΨ i)
  let Q_print : L2Vec3 →L[ℝ] L2Vec3 := ContinuousLinearMap.id ℝ L2Vec3 - P_print
  have hQprint_sqrtInv : ∀ w : L2Vec3,
      sqrtInvFreqOp (Q_print w) = (ContinuousLinearMap.id ℝ L2Vec3 - P_1) (sqrtInvFreqOp w) := fun w => by
    simp only [Q_print, P_print, sub_apply, ContinuousLinearMap.id_apply, sum_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      map_sub, map_sum, map_smul, hSqrtFreqΨ_eq, hP1Eq]
  have hP1_Qprint : ∀ w : L2Vec3, P_1 (sqrtInvFreqOp (Q_print w)) = 0 := fun w => by
    rw [hQprint_sqrtInv w]
    simp only [sub_apply, ContinuousLinearMap.id_apply, map_sub]
    have hIdem := congrFun (congrArg DFunLike.coe hP1Idem) (sqrtInvFreqOp w)
    simp only [ContinuousLinearMap.comp_apply] at hIdem
    rw [hIdem, sub_self]
  have hB_Pprint : ∀ w : L2Vec3, B (P_print w) = 0 := fun w => by
    simp only [P_print, sum_apply, ContinuousLinearMap.smulRight_apply, map_sum, map_smul]
    exact Finset.sum_eq_zero fun i _ => by rw [hBKerΨ i, smul_zero]
  have hB_Qprint : ∀ w : L2Vec3, B w = B (Q_print w) := fun w => by
    have hw : w = P_print w + Q_print w := by simp [Q_print]
    conv_lhs => rw [hw]
    rw [map_add, hB_Pprint w, zero_add]
  have hDir_Qprint : ∀ w : L2Vec3, inner ℝ w (B w) = inner ℝ (Q_print w) (B (Q_print w)) := fun w => by
    have hw : w = P_print w + Q_print w := by simp [Q_print]
    rw [hB_Qprint w]
    calc inner ℝ w (B (Q_print w))
        = inner ℝ (P_print w + Q_print w) (B (Q_print w)) := by rw [← hw]
      _ = inner ℝ (P_print w) (B (Q_print w)) + inner ℝ (Q_print w) (B (Q_print w)) := inner_add_left _ _ _
      _ = inner ℝ (B (P_print w)) (Q_print w) + inner ℝ (Q_print w) (B (Q_print w)) := by
            rw [← hBSymm (P_print w) (Q_print w)]
      _ = inner ℝ (Q_print w) (B (Q_print w)) := by rw [hB_Pprint w, inner_zero_left, zero_add]
  have hGapQprint : ∀ w : L2Vec3, c₀ * ‖Q_print w‖ ^ 2 ≤ inner ℝ w (B w) := fun w => by
    rw [hDir_Qprint w]
    exact hGapKerP1 (Q_print w) (hP1_Qprint w)
  -- 5. The operators K_b and P_b on L2Vec3 for 0 < b < 2
  have hBOpsEx := concrete_bOps_exists K_1 P_1 invFreqOp ψ_1 hK1Rep hψ1 hP1Eq hInvRep hInjT1
  choose K_b_fam P_b_fam φ_b_fam ψ_b_fam hKb_rep hφb_rep hψb_rep hPb_def hInjB_fam using hBOpsEx
  -- 6. InvDomain = L²(λ M), embedForm, invL, and invPairing
  classical
  let embedF : (Vec3 → ℝ) → L2Vec3 := fun f =>
    if hf : InvDom_r f then hf.toLp (fun v => Real.sqrt (collisionFreq v) * Real.sqrt (unitMaxwellian v) * f v) else 0
  let invLF : (Vec3 → ℝ) → (Vec3 → ℝ) := fun f =>
    if hf : InvDom_r f then
      fun v => (unitMaxwellian v) ^ (-(1 : ℝ) / 2) * (invLP_op (sqrtML2_r f hf) : Vec3 → ℝ) v
    else 0
  let invPair : (Vec3 → ℝ) → (Vec3 → ℝ) → ℝ := fun f g =>
    if hf : InvDom_r f then
      if hg : InvDom_r g then inner ℝ (sqrtML2_r f hf) (invLP_op (sqrtML2_r g hg)) else 0
    else 0
  have hSqrtInv_embed : ∀ (f : Vec3 → ℝ) (hf : InvDom_r f),
      sqrtInvFreqOp (embedF f) = sqrtML2_r f hf := fun f hf => by
    simp only [embedF, hf, ↓reduceDIte]
    apply Lp.ext_iff.mpr
    filter_upwards [hSqrtInvRep (hf.toLp _), hf.coeFn_toLp, sqrtML2_r_coeFn f hf] with v h1 h2 h3
    rw [h1, h2, h3, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr (hFreqPos v)).ne', one_mul]
  have hInvL_embed : ∀ (f : Vec3 → ℝ) (hf : InvDom_r f),
      InvDom_r (invLF f) ∧ embedF (invLF f) = S_equiv.symm (sqrtInvFreqOp (sqrtML2_r f hf)) := by
    intro f hf
    set z : L2Vec3 := S_equiv.symm (sqrtInvFreqOp (sqrtML2_r f hf))
    have hAE : (fun v : Vec3 => Real.sqrt (collisionFreq v) * Real.sqrt (unitMaxwellian v) * invLF f v) =ᵐ[volume]
        (z : Vec3 → ℝ) := by
      have huDef : invLP_op (sqrtML2_r f hf) = sqrtInvFreqOp z := by rw [hInvLPDef]; rfl
      have huAE : (invLP_op (sqrtML2_r f hf) : Vec3 → ℝ) =ᵐ[volume] (sqrtInvFreqOp z : Vec3 → ℝ) := by rw [huDef]
      filter_upwards [huAE, hSqrtInvRep z] with v h1 h2
      simp only [invLF, hf, ↓reduceDIte]
      have hM : Real.sqrt (unitMaxwellian v) * (unitMaxwellian v) ^ (-(1 : ℝ) / 2) = 1 := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add (unitMaxwellian_pos_r v)]; norm_num
      calc Real.sqrt (collisionFreq v) * Real.sqrt (unitMaxwellian v) *
              ((unitMaxwellian v) ^ (-(1 : ℝ) / 2) * (invLP_op (sqrtML2_r f hf) : Vec3 → ℝ) v)
          = Real.sqrt (collisionFreq v) * (Real.sqrt (unitMaxwellian v) * (unitMaxwellian v) ^ (-(1 : ℝ) / 2)) *
              (invLP_op (sqrtML2_r f hf) : Vec3 → ℝ) v := by ring
        _ = Real.sqrt (collisionFreq v) * ((Real.sqrt (collisionFreq v))⁻¹ * (z : Vec3 → ℝ) v) := by
              rw [hM, mul_one, h1, h2]
        _ = (z : Vec3 → ℝ) v := mul_inv_cancel_left₀ (Real.sqrt_pos.mpr (hFreqPos v)).ne' _
    have hMemInv : InvDom_r (invLF f) := (Lp.memLp z).ae_eq hAE.symm
    refine ⟨hMemInv, ?_⟩
    simp only [embedF, hMemInv, ↓reduceDIte]
    apply Lp.ext_iff.mpr
    exact hMemInv.coeFn_toLp.trans hAE
  have hPairMatch0 : ∀ f g : Vec3 → ℝ, ∀ fL2 gL2 : L2Vec3, InvDom_r f → InvDom_r g →
      (fL2 : Vec3 → ℝ) =ᵐ[volume] (fun v => Real.sqrt (unitMaxwellian v) * f v) →
      (gL2 : Vec3 → ℝ) =ᵐ[volume] (fun v => Real.sqrt (unitMaxwellian v) * g v) →
      invPair f g = inner ℝ fL2 (invLP_op gL2) := by
    intro f g fL2 gL2 hf hg hfL2 hgL2
    dsimp only [invPair]
    simp only [hf, hg, ↓reduceDIte]
    have hEqF : sqrtML2_r f hf = fL2 := Lp.ext_iff.mpr ((sqrtML2_r_coeFn f hf).trans hfL2.symm)
    have hEqG : sqrtML2_r g hg = gL2 := Lp.ext_iff.mpr ((sqrtML2_r_coeFn g hg).trans hgL2.symm)
    rw [hEqF, hEqG]
  -- 7. The record O
  let O : CollisionOperatorSystem :=
    { FormFn := L2Vec3
      dirichletForm := fun w₁ w₂ => inner ℝ w₁ (B w₂)
      orthFormNormSq := fun w => ‖Q_print w‖ ^ 2
      compactForm := fun w => inner ℝ (Q_print w) (sqrtInvFreqOp (K_1 (sqrtInvFreqOp (Q_print w))))
      IsZeroOrth := fun w => Q_print w = 0
      smulForm := fun c w => c • w
      orthFormNormSq_nonneg := fun w => sq_nonneg _
      orthFormNormSq_zero_iff := fun w => by simp [norm_eq_zero]
      dirichlet_eq_sub := fun w => by
        rw [hDir_Qprint w]
        simp only [B, sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
          inner_sub_right, real_inner_self_eq_norm_sq]
      dirichlet_nonneg := hBPos
      dirichlet_smul := fun c w => by
        rw [map_smul, inner_smul_left, inner_smul_right]; simp only [conj_trivial]; ring
      orthNormSq_smul := fun c w => by
        rw [map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ker_eq_invariants := fun w hw0 => by
        have hle : ‖Q_print w‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right (by linarith [hGapQprint w]) hc₀
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
      L2Mb := fun _ => ⟨L2Vec3⟩
      conjEquiv := fun _ _ _ => ContinuousLinearEquiv.refl ℝ L2Vec3
      K_op := fun b => if hb : 0 < b ∧ b < 2 then K_b_fam b hb.1 hb.2 else 0
      K_op_carleman_rep := fun b hb0 hb2 f => by
        have hb : 0 < b ∧ b < 2 := ⟨hb0, hb2⟩
        simpa [hb] using hKb_rep b hb0 hb2 f
      P_op := fun b => if hb : 0 < b ∧ b < 2 then P_b_fam b hb.1 hb.2 else 0
      P_op_finiteRank := fun b hb0 hb2 => by
        have hb : 0 < b ∧ b < 2 := ⟨hb0, hb2⟩
        refine ⟨fun i => innerSL ℝ (φ_b_fam b hb0 hb2 i), ψ_b_fam b hb0 hb2, ?_⟩
        simpa [hb] using hPb_def b hb0 hb2
      invFreqOp := fun _ => invFreqOp
      SelfAdjointOnL2M :=
        (LinearMap.range invFreqOp.toLinearMap).topologicalClosure = ⊤ ∧
        ∀ y z : L2Vec3,
          (∀ x : L2Vec3, inner ℝ (x - K_1 (invFreqOp x)) y = inner ℝ (invFreqOp x) z) ↔
            ∃ x : L2Vec3, y = invFreqOp x ∧ z = x - K_1 (invFreqOp x)
      weakCompactMinimizer := fun _ _ seq hNorm hTend => by
        exfalso
        have hGe : ∀ n : ℕ, c₀ ≤ inner ℝ (seq n) (B (seq n)) := fun n => by
          have := hGapQprint (seq n); rw [hNorm n, mul_one] at this; exact this
        have hLe : c₀ ≤ 0 := ge_of_tendsto' hTend hGe
        linarith
      selfAdjointFromBoundedSymm := fun _ => by
        obtain ⟨K_1', invFreqOp', _, _, hK1'Rep, hInv'Rep, _, hDense, _, hGraph⟩ :=
          concrete_unbounded_L_self_adjoint_proof
        have hKeq : K_1' = K_1 := by
          ext1 f; apply Lp.ext_iff.mpr
          filter_upwards [hK1'Rep f, hK1Rep f] with v a c; rw [a, c]
        have hIeq : invFreqOp' = invFreqOp := by
          ext1 f; apply Lp.ext_iff.mpr
          filter_upwards [hInv'Rep f, hInvRep f] with v a c; rw [a, c]
        rw [← hKeq, ← hIeq]
        exact ⟨hDense, hGraph⟩
      injectiveFromEmbedding := fun b hb0 hb1 _ => by
        have hb : 0 < b ∧ b < 2 := ⟨hb0, by linarith⟩
        simpa [hb] using hInjB_fam b hb0 (by linarith) hb1
      InvDomain := InvDom_r
      invDomain_stress := invDomain_stress_r
      invDomain_heat := invDomain_heat_r
      invDomain_add := fun f g hf hg =>
        (hf.add hg).ae_eq (ae_of_all _ fun v => by simp [Pi.add_apply]; ring)
      invDomain_smul := fun c f hf =>
        (hf.const_mul c).ae_eq (ae_of_all _ fun v => by ring)
      invDomain_orth := fun R hR f hf =>
        (hf.comp_measurePreserving (applyMat3_measurePreserving R hR)).ae_eq (ae_of_all _ fun v => by
          dsimp only [Function.comp_def]
          rw [collisionFreq_applyMat3 R hR v, unitMaxwellian_applyMat3 R hR v])
      embedForm := embedF
      invL := invLF
      invL_mem := fun f hf hOrth => by
        obtain ⟨hMemInv, hEmbEq⟩ := hInvL_embed f hf
        refine ⟨hMemInv, isOrthToInvariants_of_P1_zero P_1 ψ_1 hψ1 hP1Eq (invLF f) hMemInv ?_⟩
        have hPf0 : P_1 (sqrtML2_r f hf) = 0 := orth_P1_of_isOrthToInvariants P_1 ψ_1 hψ1 hP1Eq f hf hOrth
        have hPu0 : P_1 (invLP_op (sqrtML2_r f hf)) = 0 := (hInvLPOnKerP1 hK1Inv (sqrtML2_r f hf) hPf0).1
        have hSqrtInvL : sqrtML2_r (invLF f) hMemInv = invLP_op (sqrtML2_r f hf) := by
          rw [← hSqrtInv_embed (invLF f) hMemInv, hEmbEq, hInvLPDef]; rfl
        rwa [hSqrtInvL]
      invL_orth_relation := fun h f hh hf hOrth => by
        obtain ⟨_, hEmbEq⟩ := hInvL_embed f hf
        rw [hEmbEq]
        set z : L2Vec3 := S_equiv.symm (sqrtInvFreqOp (sqrtML2_r f hf))
        have hPf0 : P_1 (sqrtML2_r f hf) = 0 := orth_P1_of_isOrthToInvariants P_1 ψ_1 hψ1 hP1Eq f hf hOrth
        have hPu0 : P_1 (sqrtInvFreqOp z) = 0 := by
          have h := (hInvLPOnKerP1 hK1Inv (sqrtML2_r f hf) hPf0).1
          rw [hInvLPDef] at h
          exact h
        have hBz : B z = sqrtInvFreqOp (sqrtML2_r f hf) := by
          have hSz : (ContinuousLinearMap.id ℝ L2Vec3 -
              sqrtInvFreqOp.comp ((K_1 - P_1).comp sqrtInvFreqOp)) z = sqrtInvFreqOp (sqrtML2_r f hf) := by
            rw [← hSEquivApply]; exact S_equiv.apply_symm_apply _
          have hEq : B z = (ContinuousLinearMap.id ℝ L2Vec3 -
              sqrtInvFreqOp.comp ((K_1 - P_1).comp sqrtInvFreqOp)) z := by
            simp only [B, sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
              hPu0, sub_zero]
          rw [hEq, hSz]
        rw [hBz, ← hSqrtInvSymm (embedF h) (sqrtML2_r f hf), hSqrtInv_embed h hh, inner_sqrtML2_r_eq_gauss h f hh hf]
      invPairing := invPair
      invPairing_eq_dirichlet := fun f g hf hg hOrthF hOrthG => by
        simp only [invPair, hf, hg, ↓reduceDIte]
        obtain ⟨_, hEmbF⟩ := hInvL_embed f hf
        obtain ⟨_, hEmbG⟩ := hInvL_embed g hg
        rw [hEmbF, hEmbG]
        set z_f : L2Vec3 := S_equiv.symm (sqrtInvFreqOp (sqrtML2_r f hf))
        set z_g : L2Vec3 := S_equiv.symm (sqrtInvFreqOp (sqrtML2_r g hg))
        have hPg0 : P_1 (sqrtInvFreqOp z_g) = 0 := by
          have h := (hInvLPOnKerP1 hK1Inv (sqrtML2_r g hg)
            (orth_P1_of_isOrthToInvariants P_1 ψ_1 hψ1 hP1Eq g hg hOrthG)).1
          rw [hInvLPDef] at h
          exact h
        have hSz_f : (ContinuousLinearMap.id ℝ L2Vec3 -
            sqrtInvFreqOp.comp ((K_1 - P_1).comp sqrtInvFreqOp)) z_f = sqrtInvFreqOp (sqrtML2_r f hf) := by
          rw [← hSEquivApply]; exact S_equiv.apply_symm_apply _
        calc inner ℝ (sqrtML2_r f hf) (invLP_op (sqrtML2_r g hg))
            = inner ℝ (sqrtML2_r f hf) (sqrtInvFreqOp z_g) := by rw [hInvLPDef]; rfl
          _ = inner ℝ (sqrtInvFreqOp (sqrtML2_r f hf)) z_g := (hSqrtInvSymm _ _).symm
          _ = inner ℝ ((ContinuousLinearMap.id ℝ L2Vec3 -
                sqrtInvFreqOp.comp ((K_1 - P_1).comp sqrtInvFreqOp)) z_f) z_g := by rw [hSz_f]
          _ = inner ℝ z_f ((ContinuousLinearMap.id ℝ L2Vec3 -
                sqrtInvFreqOp.comp ((K_1 - P_1).comp sqrtInvFreqOp)) z_g) := hSSymm z_f z_g
          _ = inner ℝ z_f (B z_g) := by
                have hEq : B z_g = (ContinuousLinearMap.id ℝ L2Vec3 -
                    sqrtInvFreqOp.comp ((K_1 - P_1).comp sqrtInvFreqOp)) z_g := by
                  simp only [B, sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
                    hPg0, sub_zero]
                rw [hEq]
      invPairingSymm := fun f g hf hg => by
        simp only [invPair, hf, hg, ↓reduceDIte]
        rw [← hInvLPSymm, real_inner_comm]
      invPairingAddLeft := fun f₁ f₂ g hf₁ hf₂ hg => by
        have hAdd : InvDom_r (fun v => f₁ v + f₂ v) :=
          (hf₁.add hf₂).ae_eq (ae_of_all _ fun v => by simp [Pi.add_apply]; ring)
        simp only [invPair, hAdd, hf₁, hf₂, hg, ↓reduceDIte]
        have hSum : sqrtML2_r (fun v => f₁ v + f₂ v) hAdd = sqrtML2_r f₁ hf₁ + sqrtML2_r f₂ hf₂ := by
          apply Lp.ext_iff.mpr
          filter_upwards [sqrtML2_r_coeFn (fun v => f₁ v + f₂ v) hAdd,
            sqrtML2_r_coeFn f₁ hf₁, sqrtML2_r_coeFn f₂ hf₂,
            Lp.coeFn_add (sqrtML2_r f₁ hf₁) (sqrtML2_r f₂ hf₂)] with v h0 h1 h2 h3
          rw [h0, h3, Pi.add_apply, h1, h2]; ring
        rw [hSum, inner_add_left]
      invPairingSmulLeft := fun c f g hf hg => by
        have hSm : InvDom_r (fun v => c * f v) :=
          (hf.const_mul c).ae_eq (ae_of_all _ fun v => by ring)
        simp only [invPair, hSm, hf, hg, ↓reduceDIte]
        have hEq : sqrtML2_r (fun v => c * f v) hSm = c • sqrtML2_r f hf := by
          apply Lp.ext_iff.mpr
          filter_upwards [sqrtML2_r_coeFn (fun v => c * f v) hSm,
            sqrtML2_r_coeFn f hf, Lp.coeFn_smul c (sqrtML2_r f hf)] with v h0 h1 h2
          rw [h0, h2, Pi.smul_apply, smul_eq_mul, h1]; ring
        rw [hEq, inner_smul_left]; simp only [conj_trivial]
      invPairingOrthogonal := fun R hR f g hf hg => by
        have hmp := applyMat3_measurePreserving R hR
        have hfR : InvDom_r (fun v => f (applyMat3 R v)) :=
          (hf.comp_measurePreserving hmp).ae_eq (ae_of_all _ fun v => by
            dsimp only [Function.comp_def]
            rw [collisionFreq_applyMat3 R hR v, unitMaxwellian_applyMat3 R hR v])
        have hgR : InvDom_r (fun v => g (applyMat3 R v)) :=
          (hg.comp_measurePreserving hmp).ae_eq (ae_of_all _ fun v => by
            dsimp only [Function.comp_def]
            rw [collisionFreq_applyMat3 R hR v, unitMaxwellian_applyMat3 R hR v])
        simp only [invPair, hfR, hgR, hf, hg, ↓reduceDIte]
        have hRotF : sqrtML2_r (fun v => f (applyMat3 R v)) hfR = rotOpL2 R hR (sqrtML2_r f hf) := by
          apply Lp.ext_iff.mpr
          filter_upwards [sqrtML2_r_coeFn (fun v => f (applyMat3 R v)) hfR, rotOpL2_coeFn R hR (sqrtML2_r f hf),
            hmp.quasiMeasurePreserving.ae_eq_comp (sqrtML2_r_coeFn f hf)] with v h1 h2 h3
          dsimp only [Function.comp_def] at h3
          rw [h1, h2, h3, unitMaxwellian_applyMat3 R hR v]
        have hRotG : sqrtML2_r (fun v => g (applyMat3 R v)) hgR = rotOpL2 R hR (sqrtML2_r g hg) := by
          apply Lp.ext_iff.mpr
          filter_upwards [sqrtML2_r_coeFn (fun v => g (applyMat3 R v)) hgR, rotOpL2_coeFn R hR (sqrtML2_r g hg),
            hmp.quasiMeasurePreserving.ae_eq_comp (sqrtML2_r_coeFn g hg)] with v h1 h2 h3
          dsimp only [Function.comp_def] at h3
          rw [h1, h2, h3, unitMaxwellian_applyMat3 R hR v]
        have hComm := congrFun (congrArg DFunLike.coe (hInvLPCommRot R hR)) (sqrtML2_r g hg)
        simp only [ContinuousLinearMap.comp_apply] at hComm
        rw [hRotF, hRotG, ← hComm, rotOpL2_inner R hR]
      invPairingPosOnOrth := fun f hf _ hPosG => by
        simp only [invPair, hf, ↓reduceDIte]
        refine hInvLPPos (sqrtML2_r f hf) ?_
        intro h0
        have hNorm0 : inner ℝ (sqrtML2_r f hf) (sqrtML2_r f hf) = 0 := by rw [h0, inner_zero_left]
        rw [inner_sqrtML2_r_eq_gauss f f hf hf] at hNorm0
        have hSqEq : (fun v : Vec3 => f v * f v) = fun v => (f v) ^ 2 := funext fun v => (sq _).symm
        rw [hSqEq] at hNorm0
        linarith }
  have hOp := op_lem_proof O
  have hBOpsMatch : ∀ b : ℝ, (hb0 : 0 < b) → (hb2 : b < 2) →
      (∀ f : L2Vec3, ((O.conjEquiv b hb0 hb2) (O.K_op b ((O.conjEquiv b hb0 hb2).symm f)) : Vec3 → ℝ) =ᵐ[volume]
        fun v => ∫ w : Vec3, carlemanKernel b v w * f w) ∧
      (∃ φ_b ψ_b : Fin 5 → L2Vec3,
        (∀ i : Fin 5, (φ_b i : Vec3 → ℝ) =ᵐ[volume] fun v => (unitMaxwellian v) ^ (1 - b / 2) * invBasis i v) ∧
        (∀ i : Fin 5, (ψ_b i : Vec3 → ℝ) =ᵐ[volume] fun v => (unitMaxwellian v) ^ (b / 2) * invBasis i v) ∧
        ((O.conjEquiv b hb0 hb2).toContinuousLinearMap.comp (O.P_op b)).comp
          (O.conjEquiv b hb0 hb2).symm.toContinuousLinearMap =
            ∑ i : Fin 5, (innerSL ℝ (φ_b i)).smulRight (ψ_b i)) ∧
      ((O.conjEquiv b hb0 hb2).toContinuousLinearMap.comp (O.invFreqOp b)).comp
        (O.conjEquiv b hb0 hb2).symm.toContinuousLinearMap = invFreqOp := by
    intro b hb0 hb2
    have hb : 0 < b ∧ b < 2 := ⟨hb0, hb2⟩
    refine ⟨O.K_op_carleman_rep b hb0 hb2, ?_, ?_⟩
    · refine ⟨φ_b_fam b hb0 hb2, ψ_b_fam b hb0 hb2,
        hφb_rep b hb0 hb2, hψb_rep b hb0 hb2, ?_⟩
      ext1 f
      change (if h : 0 < b ∧ b < 2 then P_b_fam b h.1 h.2 else 0) f = _
      rw [dite_eq_left_of_eq_true (eq_true hb), hPb_def b hb0 hb2]
    · ext1 f; rfl
  exact ⟨O, S_equiv, invLP_op, Q_print, c₀, hc₀, hSEquivEq, hInvLPDef,
    hQprint_sqrtInv, hGapQprint, fun _ => Iff.rfl, hPairMatch0, hBOpsMatch,
    hOp.2.1, hOp.2.2.2.1, hOp.2.2.2.2.1, hOp.2.2.2.2.2.1, hOp.2.2.2.2.2.2.1,
    hOp.2.2.2.2.2.2.2.1, hOp.2.2.2.2.2.2.2.2.1, hOp.2.2.2.2.2.2.2.2.2⟩

/-- Lemma 3.1 with (3.1)-(3.3) for the linearized hard-sphere operator `L = λ - K`. The theorem has no hypotheses.

The operators act on `L²(ℝ³)`, and a function `h` in `L²(M)` is written there as `√M h`. The theorem gives the following.
1. `K_1` is the integral operator with the kernel `carlemanKernel 1` of (3.3). `P_1 = ∑ᵢ ⟨ψ_1 i, ·⟩ ψ_1 i` with
   `ψ_1 i = M^{1/2} invBasis i`. `invFreqOp` and `sqrtInvFreqOp` multiply by `λ⁻¹` and `λ^{-1/2}`.
2. The operator `S_equiv = I - λ^{-1/2} (K_1 - P_1) λ^{-1/2}` has a bounded inverse, and
   `invLP_op = λ^{-1/2} S_equiv⁻¹ λ^{-1/2}`. This is `(L + P)⁻¹`.
3. Spectral gap. `Q_print` satisfies `λ^{-1/2} Q_print w = (I - P_1) λ^{-1/2} w`, and there is `c₀ > 0` with
   `c₀ ‖Q_print w‖² ≤ ⟨w, w - λ^{-1/2} K_1 λ^{-1/2} w⟩` for all `w`. For `w = √(λ M) h` and `Q = I - P` this is
   `c₀ ⟨λ |Q h|²⟩ ≤ ⟨h, L h⟩`.

It also gives a record `O` with the following properties.
4. `O.InvDomain f` holds if and only if `√(λ M) f ∈ L²(ℝ³)`. For `f`, `g` in this domain,
   `O.invPairing f g = ⟨√M f, invLP_op (√M g)⟩`.
5. For `0 < b < 2`, carried to `L²(ℝ³)` by `O.conjEquiv b`, `O.K_op b` is the integral operator with the kernel
   `carlemanKernel b`, `O.P_op b` is `∑ᵢ ⟨φ_b i, ·⟩ ψ_b i` with `φ_b i = M^{1-b/2} invBasis i` and
   `ψ_b i = M^{b/2} invBasis i`, and `O.invFreqOp b` multiplies by `λ⁻¹`. The map `O.conjEquiv b` stands for
   `h ↦ M^{b/2} h`; the statement gives no formula for it.
6. For `0 < b < 2`, `O.K_op b` and `O.compactPert b = (O.K_op b - O.P_op b) O.invFreqOp b` are compact.
7. `c₁ O.orthFormNormSq h ≤ O.dirichletForm h h` with some `c₁ > 0`. The statement does not say what the type `O.FormFn`
   and its forms are. The gap for `L` itself is item 3.
8. For `0 < b ≤ 1`, `I - O.compactPert b`, which is `(L + P) λ⁻¹` on `L²(M^b)`, has a bounded inverse.
9. The coefficients (3.1), formed with the pairing of item 4, satisfy `ν > 0` and `D > 0`, and the three contractions
   (3.2) hold: `⟨A_{ij}, L⁻¹ A_{kl}⟩ = ν (δ_{ik} δ_{jl} + δ_{il} δ_{jk} - (2/3) δ_{ij} δ_{kl})`,
   `⟨J_i, L⁻¹ J_j⟩ = c D δ_{ij}` and `⟨A_{ij}, L⁻¹ J_k⟩ = 0`.

That the kernels are those of the collision integral is `carleman_pointwise_and_dirichlet_form_identity`. That `invLP_op`
is `L⁻¹` on functions orthogonal to `N` is in `concrete_L2_boltzmann_spectral_gap_and_inverse_proof`. The bounds
`c₁ m ≤ λ ≤ c₂ m` are `collision_freq_comparable_proof`, and the self-adjointness is `concrete_unbounded_L_self_adjoint_proof`. -/
public theorem concrete_collision_operator_system_realization_unconditional_proof :
    ∃ (K_1 P_1 invFreqOp sqrtInvFreqOp : L2Vec3 →L[ℝ] L2Vec3) (ψ_1 : Fin 5 → L2Vec3)
      (O : CollisionOperatorSystem) (S_equiv : L2Vec3 ≃L[ℝ] L2Vec3)
      (invLP_op Q_print : L2Vec3 →L[ℝ] L2Vec3) (c₀ : ℝ),
      (∀ f : L2Vec3, (K_1 f : Vec3 → ℝ) =ᵐ[volume] fun v => ∫ w : Vec3, carlemanKernel 1 v w * f w) ∧
      (∀ i : Fin 5, (ψ_1 i : Vec3 → ℝ) =ᵐ[volume] fun v => (unitMaxwellian v) ^ ((1 : ℝ) / 2) * invBasis i v) ∧
      P_1 = ∑ i : Fin 5, (innerSL ℝ (ψ_1 i)).smulRight (ψ_1 i) ∧
      (∀ f : L2Vec3, (invFreqOp f : Vec3 → ℝ) =ᵐ[volume] fun v => (collisionFreq v)⁻¹ * f v) ∧
      (∀ f : L2Vec3, (sqrtInvFreqOp f : Vec3 → ℝ) =ᵐ[volume]
        fun v => (Real.sqrt (collisionFreq v))⁻¹ * f v) ∧
      0 < c₀ ∧
      S_equiv.toContinuousLinearMap =
        ContinuousLinearMap.id ℝ L2Vec3 - sqrtInvFreqOp.comp ((K_1 - P_1).comp sqrtInvFreqOp) ∧
      invLP_op = sqrtInvFreqOp.comp (S_equiv.symm.toContinuousLinearMap.comp sqrtInvFreqOp) ∧
      (∀ w : L2Vec3, sqrtInvFreqOp (Q_print w) = (ContinuousLinearMap.id ℝ L2Vec3 - P_1) (sqrtInvFreqOp w)) ∧
      (∀ w : L2Vec3, c₀ * ‖Q_print w‖ ^ 2 ≤ inner ℝ w (w - sqrtInvFreqOp (K_1 (sqrtInvFreqOp w)))) ∧
      (∀ f : Vec3 → ℝ, O.InvDomain f ↔
        MemLp (fun v : Vec3 => Real.sqrt (collisionFreq v) * Real.sqrt (unitMaxwellian v) * f v) 2 volume) ∧
      (∀ f g : Vec3 → ℝ, ∀ fL2 gL2 : L2Vec3, O.InvDomain f → O.InvDomain g →
        (fL2 : Vec3 → ℝ) =ᵐ[volume] (fun v => Real.sqrt (unitMaxwellian v) * f v) →
        (gL2 : Vec3 → ℝ) =ᵐ[volume] (fun v => Real.sqrt (unitMaxwellian v) * g v) →
        O.invPairing f g = inner ℝ fL2 (invLP_op gL2)) ∧
      (∀ b : ℝ, (hb0 : 0 < b) → (hb2 : b < 2) →
        (∀ f : L2Vec3, ((O.conjEquiv b hb0 hb2) (O.K_op b ((O.conjEquiv b hb0 hb2).symm f)) : Vec3 → ℝ) =ᵐ[volume]
          fun v => ∫ w : Vec3, carlemanKernel b v w * f w) ∧
        (∃ φ_b ψ_b : Fin 5 → L2Vec3,
          (∀ i : Fin 5, (φ_b i : Vec3 → ℝ) =ᵐ[volume] fun v => (unitMaxwellian v) ^ (1 - b / 2) * invBasis i v) ∧
          (∀ i : Fin 5, (ψ_b i : Vec3 → ℝ) =ᵐ[volume] fun v => (unitMaxwellian v) ^ (b / 2) * invBasis i v) ∧
          ((O.conjEquiv b hb0 hb2).toContinuousLinearMap.comp (O.P_op b)).comp
            (O.conjEquiv b hb0 hb2).symm.toContinuousLinearMap =
              ∑ i : Fin 5, (innerSL ℝ (φ_b i)).smulRight (ψ_b i)) ∧
        ((O.conjEquiv b hb0 hb2).toContinuousLinearMap.comp (O.invFreqOp b)).comp
          (O.conjEquiv b hb0 hb2).symm.toContinuousLinearMap = invFreqOp) ∧
      (∀ b : ℝ, 0 < b → b < 2 → IsCompactOperator (O.K_op b) ∧ IsCompactOperator (O.compactPert b)) ∧
      (∃ c₁ : ℝ, 0 < c₁ ∧ ∀ h : O.FormFn, c₁ * O.orthFormNormSq h ≤ O.dirichletForm h h) ∧
      (∀ b : ℝ, 0 < b → b ≤ 1 →
        ∃ inv : (O.L2Mb b).Carrier ≃L[ℝ] (O.L2Mb b).Carrier,
          inv.symm.toContinuousLinearMap =
            ContinuousLinearMap.id ℝ (O.L2Mb b).Carrier - O.compactPert b) ∧
      0 < O.viscosity ∧
      0 < O.diffusivity ∧
      (∀ i j k l : Fin 3,
        O.invPairing (fun v => tracelessStress v i j) (fun v => tracelessStress v k l) =
          O.viscosity * isotropicRank4 i j k l) ∧
      (∀ i j : Fin 3,
        O.invPairing (fun v => heatFluxMode v i) (fun v => heatFluxMode v j) =
          thermalHeatCapacity * O.diffusivity * kroneckerDelta i j) ∧
      (∀ i j k : Fin 3,
        O.invPairing (fun v => tracelessStress v i j) (fun v => heatFluxMode v k) = 0) := by
  obtain ⟨K_1, P_1, invFreqOp, sqrtInvFreqOp, ψ_1,
    hK1Rep, hψ1, hP1Eq, hInvRep, hSqrtInvRep, hRealize⟩ :=
    concrete_collision_operator_system_realization_proof
  have hPremises := carleman_three_b1_premises_proof K_1 sqrtInvFreqOp ψ_1 hK1Rep hψ1 hSqrtInvRep
  obtain ⟨O, S_equiv, invLP_op, Q_print, c₀, hRest⟩ := hRealize hPremises
  exact ⟨K_1, P_1, invFreqOp, sqrtInvFreqOp, ψ_1, O, S_equiv, invLP_op, Q_print, c₀,
    hK1Rep, hψ1, hP1Eq, hInvRep, hSqrtInvRep, hRest⟩

end HardSphereFluctuations.Proofs
