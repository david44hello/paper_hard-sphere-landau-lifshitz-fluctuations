-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.CoreSpaces
public import HardSphereFluctuations.Defs.AnalysisCore
public import HardSphereFluctuations.Defs.PaperInterfaces
import HardSphereFluctuations.Proofs.CarlemanCompact
import HardSphereFluctuations.Proofs.GaussianCoupling
import HardSphereFluctuations.Proofs.FluidAndCoupling
import HardSphereFluctuations.Proofs.GaussianPathRealization
import HardSphereFluctuations.Proofs.EquilibriumGroundMode
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace HardSphereFluctuations.Proofs

open scoped BigOperators
open Filter Topology MeasureTheory

/-! ### Gaussian and Lebesgue integrals on `ℝ³` -/

private lemma normSq3_nonneg_w (v : Vec3) : 0 ≤ normSq3 v := by
  unfold normSq3 dot3
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

private lemma normSq3_eq_sum_w (v : Vec3) :
    normSq3 v = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  unfold normSq3 dot3
  simp [Fin.sum_univ_three, sq]

private lemma normSq3_vec3_w (v₀ v₁ v₂ : ℝ) :
    normSq3 ![v₀, v₁, v₂] = v₀ ^ 2 + v₁ ^ 2 + v₂ ^ 2 := by
  rw [normSq3_eq_sum_w]
  simp

private lemma unitMaxwellian_nonneg_w (v : Vec3) : 0 ≤ unitMaxwellian v := by
  unfold unitMaxwellian
  exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le

/-- Measure-preserving equivalence `Vec3 = (Fin 3 → ℝ) ≃ᵐ ℝ × (ℝ × ℝ)`. -/
private noncomputable def vec3Equiv : Vec3 ≃ᵐ ℝ × (ℝ × ℝ) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
    ((MeasurableEquiv.refl ℝ).prodCongr
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).trans
        ((MeasurableEquiv.refl ℝ).prodCongr
          (MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)))))

private lemma vec3Equiv_measurePreserving :
    MeasurePreserving vec3Equiv (volume : Measure Vec3)
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) := by
  unfold vec3Equiv
  refine MeasurePreserving.trans
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0) ?_
  refine MeasurePreserving.prod (MeasurePreserving.id _) ?_
  refine MeasurePreserving.trans
    (volume_preserving_piFinSuccAbove (fun _ : Fin 2 => ℝ) 0) ?_
  refine MeasurePreserving.prod (MeasurePreserving.id _) ?_
  exact measurePreserving_piUnique (fun _ : Fin 1 => (volume : Measure ℝ))

private lemma vec3Equiv_symm_apply (v₀ v₁ v₂ : ℝ) :
    vec3Equiv.symm (v₀, (v₁, v₂)) = ![v₀, v₁, v₂] := by
  funext i
  fin_cases i <;> rfl

private lemma integral_vec3_eq_iterated {F : Vec3 → ℝ}
    (hF : Integrable F (volume : Measure Vec3)) :
    (∫ v : Vec3, F v) = ∫ v₀ : ℝ, ∫ v₁ : ℝ, ∫ v₂ : ℝ, F ![v₀, v₁, v₂] := by
  have hmp := vec3Equiv_measurePreserving.symm
  have h1 : (∫ v : Vec3, F v) =
      ∫ p : ℝ × (ℝ × ℝ), F (vec3Equiv.symm p)
        ∂((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) :=
    (hmp.integral_comp' (g := F)).symm
  have hIntP : Integrable (fun p : ℝ × (ℝ × ℝ) => F (vec3Equiv.symm p))
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) :=
    (hmp.integrable_comp_emb vec3Equiv.symm.measurableEmbedding).2 hF
  rw [h1, MeasureTheory.integral_prod _ hIntP]
  refine integral_congr_ae ?_
  filter_upwards [hIntP.prod_right_ae] with v₀ hv₀
  rw [MeasureTheory.integral_prod _ hv₀]
  refine integral_congr_ae (ae_of_all _ fun v₁ => ?_)
  refine integral_congr_ae (ae_of_all _ fun v₂ => ?_)
  dsimp only
  rw [vec3Equiv_symm_apply]

private lemma integrable_exp_neg_mul_normSq3 {a : ℝ} (ha : 0 < a) :
    Integrable (fun v : Vec3 => Real.exp (-a * normSq3 v)) (volume : Measure Vec3) := by
  have h1 : Integrable (fun x : ℝ => Real.exp (-a * x ^ 2)) (volume : Measure ℝ) :=
    integrable_exp_neg_mul_sq ha
  have h2 : Integrable (fun p : ℝ × ℝ => Real.exp (-a * p.1 ^ 2) * Real.exp (-a * p.2 ^ 2))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := h1.mul_prod h1
  have h3 : Integrable
      (fun p : ℝ × (ℝ × ℝ) =>
        Real.exp (-a * p.1 ^ 2) * (Real.exp (-a * p.2.1 ^ 2) * Real.exp (-a * p.2.2 ^ 2)))
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) :=
    h1.mul_prod h2
  have hcomp : Integrable
      (fun v : Vec3 =>
        Real.exp (-a * (vec3Equiv v).1 ^ 2) *
          (Real.exp (-a * (vec3Equiv v).2.1 ^ 2) * Real.exp (-a * (vec3Equiv v).2.2 ^ 2)))
      (volume : Measure Vec3) :=
    (vec3Equiv_measurePreserving.integrable_comp_emb vec3Equiv.measurableEmbedding).2 h3
  refine hcomp.congr (ae_of_all _ fun v => ?_)
  dsimp only
  have hv : vec3Equiv.symm (vec3Equiv v) = v := vec3Equiv.symm_apply_apply v
  have hnorm : normSq3 v = (vec3Equiv v).1 ^ 2 + (vec3Equiv v).2.1 ^ 2 + (vec3Equiv v).2.2 ^ 2 := by
    have h0 := vec3Equiv_symm_apply (vec3Equiv v).1 (vec3Equiv v).2.1 (vec3Equiv v).2.2
    rw [hv] at h0
    calc normSq3 v = normSq3 ![(vec3Equiv v).1, (vec3Equiv v).2.1, (vec3Equiv v).2.2] :=
          congrArg normSq3 h0
      _ = (vec3Equiv v).1 ^ 2 + (vec3Equiv v).2.1 ^ 2 + (vec3Equiv v).2.2 ^ 2 :=
          normSq3_vec3_w _ _ _
  rw [hnorm]
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

private lemma poly_le_exp_quarter (x : ℝ) (hx : 0 ≤ x) :
    (1 + x) ^ 4 ≤ 16 ^ 4 * Real.exp (x / 4) := by
  have h1 : 1 + x / 16 ≤ Real.exp (x / 16) := by
    have := Real.add_one_le_exp (x / 16)
    linarith
  have h2 : 1 + x ≤ 16 * (1 + x / 16) := by linarith
  have h3 : 1 + x ≤ 16 * Real.exp (x / 16) := le_trans h2 (by nlinarith)
  have h4 : (1 + x) ^ 4 ≤ (16 * Real.exp (x / 16)) ^ 4 :=
    pow_le_pow_left₀ (by linarith) h3 4
  have hexp : (Real.exp (x / 16)) ^ 4 = Real.exp (x / 4) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  calc (1 + x) ^ 4 ≤ (16 * Real.exp (x / 16)) ^ 4 := h4
    _ = 16 ^ 4 * (Real.exp (x / 16)) ^ 4 := by ring
    _ = 16 ^ 4 * Real.exp (x / 4) := by rw [hexp]

private lemma integrable_poly_mul_maxwellian {F : Vec3 → ℝ}
    (hcont : Continuous F) (C : ℝ) (hbound : ∀ v : Vec3, |F v| ≤ C * (1 + normSq3 v) ^ 4) :
    Integrable (fun v : Vec3 => F v * unitMaxwellian v) (volume : Measure Vec3) := by
  have hdom : Integrable
      (fun v : Vec3 => (|C| * 16 ^ 4 * (2 * Real.pi) ^ (-(3 : ℝ) / 2)) *
        Real.exp (-(1 / 4 : ℝ) * normSq3 v))
      (volume : Measure Vec3) :=
    (integrable_exp_neg_mul_normSq3 (a := 1 / 4) (by norm_num)).const_mul _
  refine Integrable.mono' hdom (hcont.mul (by
    unfold unitMaxwellian normSq3 dot3
    fun_prop)).aestronglyMeasurable (ae_of_all _ fun v => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (unitMaxwellian_nonneg_w v)]
  have hC : C ≤ |C| := le_abs_self C
  have hp := poly_le_exp_quarter (normSq3 v) (normSq3_nonneg_w v)
  have hfv : |F v| ≤ |C| * (16 ^ 4 * Real.exp (normSq3 v / 4)) := by
    calc |F v| ≤ C * (1 + normSq3 v) ^ 4 := hbound v
      _ ≤ |C| * (1 + normSq3 v) ^ 4 := by
        gcongr
      _ ≤ |C| * (16 ^ 4 * Real.exp (normSq3 v / 4)) := by
        gcongr
  have hM : unitMaxwellian v = (2 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (-(normSq3 v) / 2) := rfl
  rw [hM]
  have hcomb : Real.exp (normSq3 v / 4) * Real.exp (-(normSq3 v) / 2) =
      Real.exp (-(1 / 4 : ℝ) * normSq3 v) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc |F v| * ((2 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (-(normSq3 v) / 2))
      ≤ (|C| * (16 ^ 4 * Real.exp (normSq3 v / 4))) *
          ((2 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (-(normSq3 v) / 2)) := by
        gcongr
    _ = (|C| * 16 ^ 4 * (2 * Real.pi) ^ (-(3 : ℝ) / 2)) *
          (Real.exp (normSq3 v / 4) * Real.exp (-(normSq3 v) / 2)) := by ring
    _ = (|C| * 16 ^ 4 * (2 * Real.pi) ^ (-(3 : ℝ) / 2)) *
          Real.exp (-(1 / 4 : ℝ) * normSq3 v) := by rw [hcomb]

private lemma orthogonal3_integral_eq (R : Fin 3 → Fin 3 → ℝ) (hR : IsOrthogonal3 R)
    (F : Vec3 → ℝ) :
    (∫ v : Vec3, F (applyMat3 R v)) = ∫ v : Vec3, F v := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of R
  have hmul : ∀ v : Vec3, Matrix.toLin' M v = applyMat3 R v := by
    intro v
    funext i
    simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, applyMat3, M]
  have hMtM : M.transpose * M = 1 := by
    ext i j
    have h1 := hR (Pi.single i 1) (Pi.single j 1)
    have hLHS : dot3 (applyMat3 R (Pi.single i 1)) (applyMat3 R (Pi.single j 1)) =
        (M.transpose * M) i j := by
      simp [dot3, applyMat3, Matrix.mul_apply, Matrix.transpose_apply, M, Pi.single_apply]
    have hRHS : dot3 (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ)) =
        (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
      simp [dot3, Matrix.one_apply, Pi.single_apply, eq_comm]
    linarith
  have hdetSq : M.det * M.det = 1 := by
    calc M.det * M.det = M.transpose.det * M.det := by rw [Matrix.det_transpose]
      _ = (M.transpose * M).det := (Matrix.det_mul M.transpose M).symm
      _ = (1 : Matrix (Fin 3) (Fin 3) ℝ).det := by rw [hMtM]
      _ = 1 := Matrix.det_one
  have hdetAbs : |M.det| = 1 := by
    have hsq : |M.det| ^ 2 = 1 := by
      rw [sq_abs]
      nlinarith
    have hpos : 0 ≤ |M.det| := abs_nonneg _
    nlinarith
  have hdetNe : LinearMap.det (Matrix.toLin' M) ≠ 0 := by
    rw [LinearMap.det_toLin']
    intro h0
    rw [h0, abs_zero] at hdetAbs
    norm_num at hdetAbs
  let e : Vec3 ≃ᵐ Vec3 :=
    ((Matrix.toLin' M).equivOfDetNeZero hdetNe).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have he_apply : ∀ v : Vec3, e v = applyMat3 R v := fun v => hmul v
  have hmap : Measure.map e (volume : Measure Vec3) = (volume : Measure Vec3) := by
    have hfun : (e : Vec3 → Vec3) = (Matrix.toLin' M : Vec3 → Vec3) := by
      funext v; rfl
    rw [hfun, Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure Vec3) hdetNe]
    rw [LinearMap.det_toLin', abs_inv, hdetAbs, inv_one, ENNReal.ofReal_one, one_smul]
  have hmp : MeasurePreserving e (volume : Measure Vec3) (volume : Measure Vec3) :=
    ⟨e.measurable, hmap⟩
  simpa [he_apply] using hmp.integral_comp' (g := F)

/-! ### A record `KineticSystem` -/

private noncomputable def witnessKinetic : KineticSystem where
  T := 1
  hT := by norm_num
  β := 1
  hβ := by norm_num
  η := 1
  hη := by norm_num
  b := 0
  ObsTimes := PUnit
  AdmissibleTest := PUnit
  unmarkedSpeedMeasure := fun _ _ _ => 0
  markedSpeedMeasure := fun _ _ _ _ _ => 0
  unmarkedIntegrable := fun _ _ _ _ _ => by simp [IntegrableOn]
  markedIntegrable := fun _ _ _ _ _ _ _ _ _ _ => by simp [IntegrableOn]
  speedCutoffErr := fun _ _ _ _ _ => 0
  complexityTruncErr := fun _ _ _ _ _ => 0
  initialTreeTailErr := fun _ _ _ _ _ => 0
  retainedUnmarkedVar := fun _ _ _ _ _ => 0
  retainedMarkedVar := fun _ _ _ _ _ _ _ => 0
  incCum2 := fun _ _ _ => 0
  incCum4 := fun _ _ _ => 0
  fourthMomentIncrement := fun _ _ _ => 0
  interpFourthMoment := fun _ _ _ => 0
  cellOscFourthMoment := fun _ => 0
  interpDistTailProb := fun _ _ => 0
  fixedTimeProjTail := fun _ _ => 0
  pastedCov := fun _ _ _ _ _ => 0
  compactApprox := fun q _ => q
  compactApproxErr := fun _ _ => 0
  openAICov223 := fun _ _ _ _ => 0
  limitJointCov := fun _ _ _ _ => 0
  jointEnergyLaw := fun _ => Measure.dirac (0, false)
  hJointEnergyLawProb := fun _ _ => inferInstance
  centeringShift := fun _ => 0
  PastedTightInJ1 := True
  PastedCompactFddLimit := True
  PastedExtendedFddLimit := True
  TrueConvergesInJ1 := True
  cumulantDecomposition := by intros; simp
  expCopyΩ := fun _ => PUnit
  expCopyMeas := fun _ => inferInstance
  expCopyLaw := fun _ _ => Measure.dirac PUnit.unit
  expCopyEnergy := fun _ _ _ => 0
  expCopyA := 1
  expCopyLam := 0
  hExpCopyA := by norm_num
  hExpCopyLam := le_rfl
  hExpCopyNonneg := fun _ _ _ _ => le_rfl
  hExpCopyMeas := fun _ _ _ => measurable_const
  hExpCopyInt := fun _ _ _ _ _ _ => integrable_dirac (by simp)
  hExpCopyBound := fun _ _ _ _ _ _ => by simp
  speedCutoffDom := fun r _ _ _ _ _ =>
    ⟨0, 0, Real.sqrt 2, 1, le_rfl, by norm_num, le_rfl,
      by rw [Real.sq_sqrt (by norm_num)]; norm_num,
      fun _ _ _ _ => by simp⟩
  complexityAndTreeBounds := fun r k _ _ A _ =>
    ⟨0, 0, A + 2 * ((r - 1 : ℕ) : ℝ) + (r : ℝ) * (k : ℝ), 1, le_rfl, le_rfl, by norm_num, le_rfl,
      le_rfl, fun _ _ _ _ => by simp⟩
  retainedChordBounds := by
    intros
    exact ⟨0, 0, 1, le_rfl, le_rfl, by norm_num, fun _ _ _ _ _ _ _ _ _ => by simp⟩
  obsTimesPair := fun _ _ => PUnit.unit
  fourthMomentCumulantSplit := ⟨0, le_rfl, by intros; simp⟩
  interpFromMeshBound := fun _ => ⟨0, 1, le_rfl, by norm_num, fun _ _ _ _ _ _ _ _ => by simp⟩
  cellOscBound := ⟨0, 1, le_rfl, by norm_num, fun _ _ _ _ _ => by simp⟩
  fixedTimeProjTailVanishes := fun _ _ _ => tendsto_const_nhds
  tightnessFromInterpAndTail := fun _ _ _ => trivial
  pastedCompactFdd := trivial
  pastedCompactCovConverges := fun _ _ _ _ _ _ _ _ _ => tendsto_const_nhds
  openAICovApproxConverges := fun _ _ _ _ _ _ _ _ => tendsto_const_nhds
  compactCutoffApproximation := fun _ => tendsto_const_nhds
  pastedCovApproxUniform := fun _ _ _ _ _ _ _ _ =>
    ⟨0, 1, le_rfl, by norm_num, fun _ _ _ _ => by simp⟩
  extendFddFromCovConvergence := fun _ _ => ⟨trivial, fun _ _ _ _ _ _ _ _ => rfl⟩
  discrepancyRate := by
    refine ⟨0, 1, le_rfl, by norm_num, fun ε _ _ => ?_⟩
    have hset : {p : ℝ × Bool | p.2 = true} = Prod.snd ⁻¹' {true} := rfl
    have hmeas : Measure.dirac ((0 : ℝ), false) {p : ℝ × Bool | p.2 = true} = 0 := by
      rw [hset, Measure.dirac_apply' _ (MeasurableSet.preimage (measurableSet_singleton true) measurable_snd)]
      simp
    simp [hmeas]
  energyMomentBound := by
    intro p hp
    refine ⟨0, 1, le_rfl, by norm_num, fun ε _ _ => ?_⟩
    have hp0 : p ≠ 0 := by linarith
    refine ⟨integrable_dirac (by simp), ?_⟩
    rw [integral_dirac]
    simp [Real.zero_rpow hp0]
  centeringShiftByEnergy := by
    refine ⟨0, 1, le_rfl, by norm_num, fun ε _ _ => ?_⟩
    simp
  transferToTrueMotion := fun _ _ _ _ => trivial

/-! ### A record `CollisionOperatorSystem` with the inner product of `L²(M)` -/

private def WitnessInvDomain (f : Vec3 → ℝ) : Prop :=
  Continuous f ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ v : Vec3, |f v| ≤ C * (1 + normSq3 v) ^ 2

private lemma witnessInvDomain_mul_integrable {f g : Vec3 → ℝ}
    (hf : WitnessInvDomain f) (hg : WitnessInvDomain g) :
    Integrable (fun v : Vec3 => f v * g v * unitMaxwellian v) (volume : Measure Vec3) := by
  rcases hf with ⟨hfc, Cf, hCf, hfb⟩
  rcases hg with ⟨hgc, Cg, hCg, hgb⟩
  refine integrable_poly_mul_maxwellian (hfc.mul hgc) (Cf * Cg) fun v => ?_
  rw [abs_mul]
  calc |f v| * |g v| ≤ (Cf * (1 + normSq3 v) ^ 2) * (Cg * (1 + normSq3 v) ^ 2) :=
        mul_le_mul (hfb v) (hgb v) (abs_nonneg _) (by positivity)
    _ = (Cf * Cg) * (1 + normSq3 v) ^ 4 := by ring

private lemma witnessInvDomain_stress (i j : Fin 3) :
    WitnessInvDomain (fun v => tracelessStress v i j) := by
  refine ⟨?_, 2, by norm_num, fun v => ?_⟩
  · unfold tracelessStress normSq3 dot3
    fun_prop
  · unfold tracelessStress
    have hvi : v i ^ 2 ≤ normSq3 v := by
      rw [normSq3_eq_sum_w]
      fin_cases i <;> simp <;> nlinarith
    have hvj : v j ^ 2 ≤ normSq3 v := by
      rw [normSq3_eq_sum_w]
      fin_cases j <;> simp <;> nlinarith
    have hprod : |v i * v j| ≤ normSq3 v := by
      rw [abs_mul]
      have h1 : |v i| ≤ Real.sqrt (normSq3 v) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hvi
      have h2 : |v j| ≤ Real.sqrt (normSq3 v) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hvj
      calc |v i| * |v j| ≤ Real.sqrt (normSq3 v) * Real.sqrt (normSq3 v) :=
            mul_le_mul h1 h2 (abs_nonneg _) (Real.sqrt_nonneg _)
        _ = normSq3 v := Real.mul_self_sqrt (normSq3_nonneg_w v)
    have hkd : |kroneckerDelta i j| ≤ 1 := by
      unfold kroneckerDelta; split_ifs <;> norm_num
    have hn : 0 ≤ normSq3 v := normSq3_nonneg_w v
    calc |v i * v j - normSq3 v / 3 * kroneckerDelta i j|
        ≤ |v i * v j| + |normSq3 v / 3 * kroneckerDelta i j| := abs_sub _ _
      _ ≤ normSq3 v + (normSq3 v / 3) * 1 := by
        gcongr
        rw [abs_mul, abs_of_nonneg (by linarith)]
        gcongr
      _ ≤ 2 * (1 + normSq3 v) ^ 2 := by nlinarith

private lemma witnessInvDomain_heat (i : Fin 3) :
    WitnessInvDomain (fun v => heatFluxMode v i) := by
  refine ⟨?_, 5, by norm_num, fun v => ?_⟩
  · unfold heatFluxMode energyMode normSq3 dot3
    fun_prop
  · unfold heatFluxMode energyMode
    have hn : 0 ≤ normSq3 v := normSq3_nonneg_w v
    have hvi : v i ^ 2 ≤ normSq3 v := by
      rw [normSq3_eq_sum_w]
      fin_cases i <;> simp <;> nlinarith
    have hviAbs : |v i| ≤ 1 + normSq3 v := by
      have : |v i| ^ 2 = v i ^ 2 := sq_abs (v i)
      nlinarith [abs_nonneg (v i)]
    have heAbs : |(normSq3 v - 5) / 2| ≤ 5 * (1 + normSq3 v) := by
      rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have : |normSq3 v - 5| ≤ normSq3 v + 5 := by
        calc |normSq3 v - 5| ≤ |normSq3 v| + |5| := abs_sub _ _
          _ = normSq3 v + 5 := by rw [abs_of_nonneg hn]; norm_num
      linarith
    rw [abs_mul]
    calc |v i| * |(normSq3 v - 5) / 2|
        ≤ (1 + normSq3 v) * (5 * (1 + normSq3 v)) :=
          mul_le_mul hviAbs heAbs (abs_nonneg _) (by linarith)
      _ = 5 * (1 + normSq3 v) ^ 2 := by ring

private noncomputable def witnessCollisionOperator : CollisionOperatorSystem where
  FormFn := Vec3 → ℝ
  dirichletForm := fun h k => gaussianExpect3D (fun v => h v * k v)
  orthFormNormSq := fun h => gaussianExpect3D (fun v => (h v) ^ 2)
  compactForm := fun _ => 0
  IsZeroOrth := fun h => gaussianExpect3D (fun v => (h v) ^ 2) = 0
  smulForm := fun c h v => c * h v
  orthFormNormSq_nonneg := fun h => by
    unfold gaussianExpect3D
    exact integral_nonneg fun _ => integral_nonneg fun _ => integral_nonneg fun _ =>
      mul_nonneg (sq_nonneg _) (unitMaxwellian_nonneg_w _)
  orthFormNormSq_zero_iff := fun _ => Iff.rfl
  dirichlet_eq_sub := fun h => by simp [sq]
  dirichlet_nonneg := fun h => by
    unfold gaussianExpect3D
    exact integral_nonneg fun _ => integral_nonneg fun _ => integral_nonneg fun _ =>
      mul_nonneg (mul_self_nonneg _) (unitMaxwellian_nonneg_w _)
  dirichlet_smul := fun c h => by
    unfold gaussianExpect3D
    have hEq : ∀ x y z : ℝ,
        (c * h ![x, y, z]) * (c * h ![x, y, z]) * unitMaxwellian ![x, y, z] =
          c ^ 2 * (h ![x, y, z] * h ![x, y, z] * unitMaxwellian ![x, y, z]) := by
      intros; ring
    simp_rw [hEq, integral_const_mul]
  orthNormSq_smul := fun c h => by
    unfold gaussianExpect3D
    have hEq : ∀ x y z : ℝ,
        (c * h ![x, y, z]) ^ 2 * unitMaxwellian ![x, y, z] =
          c ^ 2 * ((h ![x, y, z]) ^ 2 * unitMaxwellian ![x, y, z]) := by
      intros; ring
    simp_rw [hEq, integral_const_mul]
  ker_eq_invariants := fun h hh => by simpa [sq] using hh
  L2Mb := fun _ => ⟨L2Vec3⟩
  conjEquiv := fun _ _ _ => ContinuousLinearEquiv.refl ℝ L2Vec3
  K_op := fun b =>
    if h : 0 < b ∧ b < 2 then
      Classical.choose (carleman_operator_compact_on_L2_proof b h.1 h.2)
    else 0
  K_op_carleman_rep := fun b hb0 hb2 f => by
    simp only [ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.refl_apply]
    rw [dite_eq_left ⟨hb0, hb2⟩]
    exact ((Classical.choose_spec (carleman_operator_compact_on_L2_proof b hb0 hb2)).2 f).2
  P_op := fun _ => 0
  P_op_finiteRank := fun _ _ _ => ⟨fun _ => 0, fun _ => 0, by simp⟩
  invFreqOp := fun _ => 0
  SelfAdjointOnL2M := True
  weakCompactMinimizer := fun _ _ seq h1 h0 => by
    exfalso
    have hconst : (fun n => gaussianExpect3D (fun v => seq n v * seq n v)) = fun _ => (1 : ℝ) :=
      funext fun n => by simpa [sq] using h1 n
    rw [hconst] at h0
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h0)
  selfAdjointFromBoundedSymm := fun _ => trivial
  injectiveFromEmbedding := fun _ _ _ _ => by
    simpa using Function.injective_id
  InvDomain := WitnessInvDomain
  invDomain_stress := witnessInvDomain_stress
  invDomain_heat := witnessInvDomain_heat
  invDomain_add := by
    intro f g ⟨hfc, Cf, hCf, hfb⟩ ⟨hgc, Cg, hCg, hgb⟩
    refine ⟨hfc.add hgc, Cf + Cg, by linarith, fun v => ?_⟩
    calc |f v + g v| ≤ |f v| + |g v| := abs_add_le _ _
      _ ≤ Cf * (1 + normSq3 v) ^ 2 + Cg * (1 + normSq3 v) ^ 2 := add_le_add (hfb v) (hgb v)
      _ = (Cf + Cg) * (1 + normSq3 v) ^ 2 := by ring
  invDomain_smul := by
    intro c f ⟨hfc, Cf, hCf, hfb⟩
    refine ⟨continuous_const.mul hfc, |c| * Cf, by positivity, fun v => ?_⟩
    rw [abs_mul]
    calc |c| * |f v| ≤ |c| * (Cf * (1 + normSq3 v) ^ 2) :=
          mul_le_mul_of_nonneg_left (hfb v) (abs_nonneg c)
      _ = (|c| * Cf) * (1 + normSq3 v) ^ 2 := by ring
  invDomain_orth := by
    intro R hR f ⟨hfc, Cf, hCf, hfb⟩
    have hcontR : Continuous (applyMat3 R) := by
      unfold applyMat3
      exact continuous_pi fun i => continuous_finsetSum _ fun j _ =>
        continuous_const.mul (continuous_apply j)
    refine ⟨hfc.comp hcontR, Cf, hCf, fun v => ?_⟩
    have hnorm : normSq3 (applyMat3 R v) = normSq3 v := hR v v
    simpa [hnorm] using hfb (applyMat3 R v)
  embedForm := id
  invL := id
  invL_mem := fun _ hf ho => ⟨hf, ho⟩
  invL_orth_relation := fun _ _ _ _ _ => rfl
  invPairing := fun f g => gaussianExpect3D (fun v => f v * g v)
  invPairing_eq_dirichlet := fun _ _ _ _ _ _ => rfl
  invPairingSymm := fun f g _ _ => by
    unfold gaussianExpect3D
    simp_rw [mul_comm (f _) (g _)]
  invPairingAddLeft := by
    intro f₁ f₂ g hf₁ hf₂ hg
    have hint1 := witnessInvDomain_mul_integrable hf₁ hg
    have hint2 := witnessInvDomain_mul_integrable hf₂ hg
    have hintSum : Integrable (fun v : Vec3 => (f₁ v + f₂ v) * g v * unitMaxwellian v)
        (volume : Measure Vec3) := by
      refine (hint1.add hint2).congr (ae_of_all _ fun v => ?_)
      simp only [Pi.add_apply]; ring
    have h1 := integral_vec3_eq_iterated hint1
    have h2 := integral_vec3_eq_iterated hint2
    have h12 := integral_vec3_eq_iterated hintSum
    unfold gaussianExpect3D
    rw [← h1, ← h2, ← h12]
    rw [← integral_add hint1 hint2]
    congr 1; funext v; ring
  invPairingSmulLeft := by
    intro c f g hf hg
    have hint := witnessInvDomain_mul_integrable hf hg
    have hintC : Integrable (fun v : Vec3 => (c * f v) * g v * unitMaxwellian v)
        (volume : Measure Vec3) := by
      refine (hint.const_mul c).congr (ae_of_all _ fun v => ?_)
      ring
    have h1 := integral_vec3_eq_iterated hint
    have h2 := integral_vec3_eq_iterated hintC
    unfold gaussianExpect3D
    rw [← h1, ← h2, ← integral_const_mul]
    congr 1; funext v; ring
  invPairingOrthogonal := by
    intro R hR f g hf hg
    have hint := witnessInvDomain_mul_integrable hf hg
    have hM_inv : ∀ v : Vec3, unitMaxwellian (applyMat3 R v) = unitMaxwellian v := by
      intro v
      unfold unitMaxwellian
      rw [show normSq3 (applyMat3 R v) = normSq3 v from hR v v]
    have hcontR : Continuous (applyMat3 R) := by
      unfold applyMat3
      exact continuous_pi fun i => continuous_finsetSum _ fun j _ =>
        continuous_const.mul (continuous_apply j)
    have hfR : WitnessInvDomain (fun v => f (applyMat3 R v)) := by
      rcases hf with ⟨hfc, Cf, hCf, hfb⟩
      exact ⟨hfc.comp hcontR, Cf, hCf, fun v => by
        simpa [show normSq3 (applyMat3 R v) = normSq3 v from hR v v] using hfb (applyMat3 R v)⟩
    have hgR : WitnessInvDomain (fun v => g (applyMat3 R v)) := by
      rcases hg with ⟨hgc, Cg, hCg, hgb⟩
      exact ⟨hgc.comp hcontR, Cg, hCg, fun v => by
        simpa [show normSq3 (applyMat3 R v) = normSq3 v from hR v v] using hgb (applyMat3 R v)⟩
    have hintR := witnessInvDomain_mul_integrable hfR hgR
    have h1 := integral_vec3_eq_iterated hint
    have h2 := integral_vec3_eq_iterated hintR
    unfold gaussianExpect3D
    rw [← h1, ← h2]
    have hcomp := orthogonal3_integral_eq R hR (fun v : Vec3 => f v * g v * unitMaxwellian v)
    simpa [hM_inv] using hcomp
  invPairingPosOnOrth := by
    intro f _ _ hpos
    simpa [sq] using hpos

/-! ### A record `VolumeSystem` -/

private noncomputable def witnessVolume : VolumeSystem where
  T := 1
  hT := by norm_num
  κ := 1
  hκ := by norm_num
  b₀ := 1
  b₁ := 2
  hb₀ := by norm_num
  hb₀₁ := by norm_num
  C_κ := 0
  hCκ := le_rfl
  R₀ := 1
  hR₀ := by norm_num
  cloudMass := fun _ => 1
  hCloudMassPos := fun _ _ => by norm_num
  N_sub := 0
  cutoffDiff := fun _ _ => 0
  cutoffResidual := fun _ => 0
  hCutoffResidualNonneg := fun _ => le_rfl
  cutoffResidualVanishes := tendsto_const_nhds
  cutoffDiffZero := fun _ _ => rfl
  cutoffDiffNonneg := fun _ _ _ => le_rfl
  cutoffBootstrapStep := fun _ _ _ h => (Nat.not_lt_zero _ h).elim
  InvariantTest := PUnit
  IsHydroTest := fun _ => True
  initCovTerm := fun _ _ _ _ => 0
  unscaledBracket := fun _ _ _ _ _ => 0
  finiteCloudCov := fun _ _ _ _ _ => 0
  mildCovTermR := fun _ _ _ _ _ _ => 0
  mildCovTermLim := fun _ _ _ _ _ => 0
  wholeSpaceCov := fun _ _ _ _ => 0
  FixedRDiluteLimit := fun _ _ => True
  VolumeLimitInD := fun _ => True
  fixedRLimitFromRescaling := fun _ _ _ _ => trivial
  finiteCloudCovEqSeries := fun _ _ _ _ _ _ _ _ _ _ => by simp
  wholeSpaceCovEqSeries := fun _ _ _ _ _ _ _ _ => by simp
  mildCovDominated := fun _ _ _ _ _ _ _ _ =>
    ⟨0, le_rfl, fun _ _ _ => by simp⟩
  mildCovTermwiseLimit := fun _ _ _ _ _ _ _ _ _ _ => tendsto_const_nhds
  testH1Norm := fun _ => 0
  hTestH1Nonneg := fun _ => le_rfl
  hCovIncNonneg := fun _ _ _ _ _ _ _ _ _ => by norm_num
  invariantIncrementBound := ⟨0, le_rfl, fun _ _ _ _ _ _ _ _ _ => by norm_num⟩
  volumeLimitFromCovAndTightness := fun _ _ _ _ => trivial

/-! ### A record `FluidSystem` from the equilibrium ground mode and its moving average -/

private noncomputable def witnessFluid : FluidSystem where
  T := 1
  hT := by norm_num
  ν := 1
  D := 1
  hν := by norm_num
  hD := by norm_num
  b_coer := 1
  C_coer := 0
  C_p1 := 0
  C_p2 := 0
  C_p3 := 0
  hb_coer := by norm_num
  hC_coer := le_rfl
  hC_p1 := le_rfl
  hC_p2 := le_rfl
  hC_p3 := le_rfl
  κ₁ := (2 : ℝ)⁻¹
  hκ₁ := by norm_num
  AdjointData := { t : ℝ // 0 < t ∧ t ≤ 1 }
  adjTime := fun d => d.1
  hAdjTimePos := fun d => d.2.1
  hAdjTimeLe := fun d => d.2.2
  BracketTest := PUnit
  EnergyTest := PUnit
  SchwartzTestList := PUnit
  eHM1 := fun _ _ _ => 0
  eQHvarpi := fun _ _ _ => 0
  dVM1 := fun _ _ _ => 0
  dVvarpi := fun _ _ _ => 0
  srcPR := fun _ _ => 0
  srcQR_VM := fun _ _ => 0
  srcQR_Vvarpi := fun _ _ => 0
  termHM1Sq := fun _ => 0
  termQHvarpiSq := fun _ => 0
  intSourcePR := fun _ => 0
  intSourceQR := fun _ => 0
  HasUniqueEnergySol := fun _ _ _ => True
  adjSub := fun d' _ => d'
  adjSub_self_zero := fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
  hAdjointNonempty := ⟨⟨1, by norm_num, le_rfl⟩⟩
  IsSmoothData := fun _ => True
  isSmoothData_dense := fun d ε hε =>
    ⟨d, trivial, rfl, hε, hε, hε, hε⟩
  energyDiffSystem := by
    intro κ hκ _ d _
    refine ⟨rfl, rfl, fun _ _ _ => by simp, integrableOn_zero, integrableOn_zero,
      integrableOn_zero, by simp, by simp, by simp,
      fun τ _ _ => ⟨0, 0, hasDerivAt_const τ (0 : ℝ), hasDerivAt_const τ (0 : ℝ),
        by simp, by simp⟩⟩
  completionFromSmoothData := fun _ _ _ _ _ _ _ _ _ _ =>
    ⟨trivial, fun _ _ _ => by simp, integrableOn_zero, integrableOn_zero,
      le_rfl, le_rfl, fun _ _ _ => by simp, by simp⟩
  bracketVal := fun _ _ _ => 0
  qVvarpiSq := fun _ => 0
  bracketBound := ⟨1, by norm_num, fun _ _ _ _ _ _ _ => by simp⟩
  fieldVarAt := fun _ _ _ => 0
  fieldVarSup := fun _ _ => 0
  fieldVarSup_le_of_bound := fun _ _ _ _ B hB => hB 0 le_rfl (by norm_num)
  testHM1Sq := fun _ => 0
  testQHvarpiSq := fun _ => 0
  homAdjoint := fun t _ => if h : 0 < t ∧ t ≤ 1 then ⟨t, h⟩ else ⟨1, by norm_num, le_rfl⟩
  homAdjointData := fun t ht0 ht1 _ => by
    simp [ht0, ht1]
  fieldVarFromMildCov := ⟨1, by norm_num, fun _ _ _ _ => ⟨by simp, fun _ _ _ => by simp⟩⟩
  limitInitVelIntensity := 1
  limitInitTempIntensity := 1 / thermalHeatCapacity
  limitStressNoiseCov := fun i j k l => 2 * 1 * isotropicRank4 i j k l
  limitHeatFluxNoiseCov := fun i j => (2 * 1 / thermalHeatCapacity) * kroneckerDelta i j
  ConvergesInCH10ToNSF := True
  JointSchwartzConvergence := fun _ => True
  InitialAndFluxNoisesIndependent := True
  convergenceFromEnergyAndTightness := fun _ _ _ _ =>
    ⟨trivial, fun _ => trivial, trivial, rfl, rfl, fun _ _ _ _ => rfl, fun _ _ => rfl⟩
  σ_bm := Real.sqrt (3 * 1 / thermalHeatCapacity)
  C_rem := Real.sqrt (15 / (4 * thermalHeatCapacity)) * 1
  C_kin := Real.sqrt (3 * 1 / thermalHeatCapacity)
  C_chain := 2 * Real.sqrt (3 * 1 / thermalHeatCapacity)
  hσ_bm := Real.sqrt_pos.mpr (by unfold thermalHeatCapacity; norm_num)
  hC_rem := by unfold thermalHeatCapacity; positivity
  hC_kin := Real.sqrt_pos.mpr (by unfold thermalHeatCapacity; norm_num)
  hC_chain := mul_pos zero_lt_two (Real.sqrt_pos.mpr (by unfold thermalHeatCapacity; norm_num))
  flPathLaw := stdGaussianSeqMeasure.map (eqGroundHermitePath 1 zero_lt_one)
  kinPathLaw := fun κ => stdGaussianSeqMeasure.map (mollEqGroundHermitePath 1 zero_lt_one κ)
  isoΩ := fun _ => ℕ → ℝ
  isoMeas := fun _ => inferInstance
  isoLaw := fun _ => stdGaussianSeqMeasure
  hIsoProb := fun _ _ _ => inferInstance
  isoKin := mollEqGroundHermitePath 1 zero_lt_one
  isoFl := fun _ => eqGroundHermitePath 1 zero_lt_one
  hIsoKinMeas := fun κ hκ _ => mollEqGroundHermitePath_measurable zero_lt_one hκ
  hIsoFlMeas := fun _ _ _ => eqGroundHermitePath_measurable zero_lt_one
  hIsoKinLaw := fun _ _ _ => rfl
  hIsoFlLaw := fun _ _ _ => rfl
  hIsoKinCont := fun κ _ _ => mollEqGroundHermitePath_continuousOnH10 zero_lt_one κ
  hIsoFlCont := fun _ _ _ => eqGroundHermitePath_continuousOnH10 zero_lt_one
  hIsoFlIncInt := fun _ _ _ _ hℓ hℓ1 => eqGroundPath_maxAbsInc_integrable zero_lt_one hℓ hℓ1
  hIsoKinIncInt := fun κ _ hκ hκle hℓ hℓ1 =>
    mollEqGroundPath_maxAbsInc_integrable zero_lt_one hκ hκle hℓ hℓ1
  hIsoDiffMargin := by
    intro κ hκ hκle j c t ht
    by_cases hjc : j = 0 ∧ c = tempCoord
    · obtain ⟨hj, hc⟩ := hjc; subst hj hc
      obtain ⟨v, hv, hLaw⟩ := mollEqGroundPath_diff_margin_hasLaw zero_lt_one hκ
        (le_trans hκle (min_le_right _ _)) ht
      refine ⟨v, ?_, ?_⟩
      · simp only [Pi.zero_apply, add_zero, Nat.cast_zero, Real.one_rpow, mul_one]
        have hsq : (Real.sqrt (3 / thermalHeatCapacity)) ^ 2 = 3 / thermalHeatCapacity :=
          Real.sq_sqrt (by unfold thermalHeatCapacity; norm_num)
        have hRHS : (2 * Real.sqrt (3 / thermalHeatCapacity) * κ) ^ 2 =
            4 * (3 / thermalHeatCapacity) * κ ^ 2 := by rw [mul_pow, mul_pow, hsq]; ring
        rw [hRHS]; unfold thermalHeatCapacity at hv ⊢; nlinarith [sq_nonneg κ]
      · simpa [mollEqGroundHermitePath, eqGroundHermitePath] using hLaw
    · refine ⟨0, by positivity, ?_⟩
      have hFun : (fun ω => mollEqGroundHermitePath 1 zero_lt_one κ ω t j c -
          eqGroundHermitePath 1 zero_lt_one ω t j c) = fun _ => 0 := by
        funext ω; unfold mollEqGroundHermitePath eqGroundHermitePath
        rw [ite_eq_right hjc, ite_eq_right hjc, sub_self]
      rw [hFun, ProbabilityTheory.gaussianReal_zero_var]
      exact ⟨aemeasurable_const, by simp [Measure.map_const]⟩
  hIsoDiffInc := by
    intro κ hκ hκle j c s hs t ht
    by_cases hjc : j = 0 ∧ c = tempCoord
    · obtain ⟨hj, hc⟩ := hjc; subst hj hc
      obtain ⟨v, hv, hLaw⟩ := mollEqGroundPath_diff_inc_hasLaw zero_lt_one hκ
        (le_trans hκle (min_le_right _ _)) hs ht
      refine ⟨v, ?_, ?_⟩
      · simp only [Pi.zero_apply, add_zero, Nat.cast_zero, Real.one_rpow, mul_one]
        have hsq : (Real.sqrt (3 / thermalHeatCapacity)) ^ 2 = 3 / thermalHeatCapacity :=
          Real.sq_sqrt (by unfold thermalHeatCapacity; norm_num)
        have hRHS : (2 * Real.sqrt (3 / thermalHeatCapacity)) ^ 2 * |t - s| =
            4 * (3 / thermalHeatCapacity) * |t - s| := by rw [mul_pow, hsq]; ring
        rw [hRHS]; simpa only [mul_one] using hv
      · simpa [mollEqGroundHermitePath, eqGroundHermitePath] using hLaw
    · refine ⟨0, by positivity, ?_⟩
      have hFun : (fun ω => (mollEqGroundHermitePath 1 zero_lt_one κ ω t j c -
          eqGroundHermitePath 1 zero_lt_one ω t j c) -
          (mollEqGroundHermitePath 1 zero_lt_one κ ω s j c -
          eqGroundHermitePath 1 zero_lt_one ω s j c)) = fun _ => 0 := by
        funext ω; unfold mollEqGroundHermitePath eqGroundHermitePath
        rw [ite_eq_right hjc, ite_eq_right hjc, ite_eq_right hjc, ite_eq_right hjc]; ring
      rw [hFun, ProbabilityTheory.gaussianReal_zero_var]
      exact ⟨aemeasurable_const, by simp [Measure.map_const]⟩
  hIsoShortTimeBlocks := by
    intro κ ℓ hκ hκle hℓ _ h4ℓ
    obtain ⟨B, R, hDec, hInd, hBlaw, hRlaw⟩ := eqGroundPath_short_time_blocks zero_lt_one hℓ (by linarith)
    refine ⟨B, R, fun ω k => by simpa [eqGroundHermitePath] using hDec ω k, hInd, ?_, ?_, ?_⟩
    · intro k
      have hVarEq : (⟨Real.sqrt (3 * 1 / thermalHeatCapacity) ^ 2 * ℓ, mul_nonneg (sq_nonneg _) hℓ.le⟩ : NNReal) =
          ⟨3 * 1 / thermalHeatCapacity * ℓ, by unfold thermalHeatCapacity; positivity⟩ :=
        Subtype.ext (by change Real.sqrt (3 * 1 / thermalHeatCapacity) ^ 2 * ℓ = _; rw [Real.sq_sqrt (by unfold thermalHeatCapacity; norm_num)])
      rw [hVarEq]; exact hBlaw k
    · intro k
      obtain ⟨v, hv, hL⟩ := hRlaw k
      refine ⟨v, ?_, hL⟩
      have hsq : (Real.sqrt (15 / (4 * thermalHeatCapacity)) * 1 * ℓ) ^ 2 =
          15 * 1 ^ 2 / (4 * thermalHeatCapacity) * ℓ ^ 2 := by
        rw [mul_one, mul_pow, Real.sq_sqrt (by unfold thermalHeatCapacity; norm_num)]; ring
      rw [hsq]; exact hv
    · intro k
      have hk1 : (((k : ℕ) : ℝ) + 1) * ℓ ≤ 1 := by
        have hk : (k : ℕ) + 1 ≤ Nat.floor (1 / ℓ) := k.2
        have h1 : (((k : ℕ) + 1 : ℕ) : ℝ) ≤ 1 / ℓ :=
          le_trans (by exact_mod_cast hk) (Nat.floor_le (by positivity))
        push_cast at h1; exact (le_div_iff₀ hℓ).mp h1
      obtain ⟨v, hv, hLaw⟩ := mollEqGroundPath_inc_hasLaw zero_lt_one hκ hκle
        (a := ((k : ℕ) : ℝ) * ℓ) (b := (((k : ℕ) : ℝ) + 1) * ℓ) (by positivity) (by nlinarith) hk1
      refine ⟨v, ?_, by simpa [mollEqGroundHermitePath] using hLaw⟩
      rw [mul_pow, Real.sq_sqrt (by unfold thermalHeatCapacity; norm_num)]
      simpa only [show (((k : ℕ) : ℝ) + 1) * ℓ - ((k : ℕ) : ℝ) * ℓ = ℓ by ring] using hv

/-! ### The four structures have at least one element -/

theorem interfaces_nonvacuous_proof :
    Nonempty KineticSystem ∧
    Nonempty CollisionOperatorSystem ∧
    Nonempty VolumeSystem ∧
    Nonempty FluidSystem :=
  ⟨⟨witnessKinetic⟩, ⟨witnessCollisionOperator⟩, ⟨witnessVolume⟩, ⟨witnessFluid⟩⟩

end HardSphereFluctuations.Proofs
