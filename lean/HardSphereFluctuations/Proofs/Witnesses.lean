-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.CoreSpaces
public import HardSphereFluctuations.Defs.PaperInterfaces
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace HardSphereFluctuations.Proofs

open scoped BigOperators
open Filter Topology MeasureTheory

private noncomputable def basisVec (a : Fin 3) : Vec3 := fun i => if i = a then 1 else 0

private noncomputable def evenPart (f : Vec3 → ℝ) (v : Vec3) : ℝ :=
  (f v + f (smul3 (-1) v)) / 2

private noncomputable def oddPart (f : Vec3 → ℝ) (v : Vec3) : ℝ :=
  (f v - f (smul3 (-1) v)) / 2

private noncomputable def offDiagEval (f : Vec3 → ℝ) (a b : Fin 3) : ℝ :=
  (evenPart f (add3 (basisVec a) (basisVec b)) -
    evenPart f (sub3 (basisVec a) (basisVec b))) / 2

private noncomputable def witnessInvPairing (f g : Vec3 → ℝ) : ℝ :=
  2 * (∑ a : Fin 3, evenPart f (basisVec a) * evenPart g (basisVec a)) +
  (1 / 2 : ℝ) * (∑ a : Fin 3, ∑ b : Fin 3,
    if a ≠ b then offDiagEval f a b * offDiagEval g a b else 0) +
  (1 / 4 : ℝ) * (∑ a : Fin 3, oddPart f (basisVec a) * oddPart g (basisVec a))

private lemma smul3_neg_one_invol (v : Vec3) : smul3 (-1) (smul3 (-1) v) = v := by
  funext i; simp [smul3]

private lemma evenPart_comp_neg (f : Vec3 → ℝ) (v : Vec3) :
    evenPart (fun x => f (smul3 (-1) x)) v = evenPart f v := by
  simp only [evenPart, smul3_neg_one_invol]; ring

private lemma oddPart_comp_neg (f : Vec3 → ℝ) (v : Vec3) :
    oddPart (fun x => f (smul3 (-1) x)) v = -oddPart f v := by
  simp only [oddPart, smul3_neg_one_invol]; ring

private lemma evenPart_tracelessStress (i j : Fin 3) (v : Vec3) :
    evenPart (fun x => tracelessStress x i j) v = tracelessStress v i j := by
  have hneg : tracelessStress (smul3 (-1) v) i j = tracelessStress v i j := by
    simp only [tracelessStress, normSq3, dot3, smul3, Fin.sum_univ_three]
    ring
  simp only [evenPart, hneg]; ring

private lemma oddPart_tracelessStress (i j : Fin 3) (v : Vec3) :
    oddPart (fun x => tracelessStress x i j) v = 0 := by
  have hneg : tracelessStress (smul3 (-1) v) i j = tracelessStress v i j := by
    simp only [tracelessStress, normSq3, dot3, smul3, Fin.sum_univ_three]
    ring
  simp only [oddPart, hneg]; ring

private lemma evenPart_heatFluxMode (i : Fin 3) (v : Vec3) :
    evenPart (fun x => heatFluxMode x i) v = 0 := by
  have hneg : heatFluxMode (smul3 (-1) v) i = -(heatFluxMode v i) := by
    simp only [heatFluxMode, energyMode, normSq3, dot3, smul3, Fin.sum_univ_three]
    ring
  simp only [evenPart, hneg]; ring

private lemma oddPart_heatFluxMode (i : Fin 3) (v : Vec3) :
    oddPart (fun x => heatFluxMode x i) v = heatFluxMode v i := by
  have hneg : heatFluxMode (smul3 (-1) v) i = -(heatFluxMode v i) := by
    simp only [heatFluxMode, energyMode, normSq3, dot3, smul3, Fin.sum_univ_three]
    ring
  simp only [oddPart, hneg]; ring

private lemma tracelessStress_basis (i j a : Fin 3) :
    tracelessStress (basisVec a) i j =
      kroneckerDelta i a * kroneckerDelta j a - (1 / 3 : ℝ) * kroneckerDelta i j := by
  have hnorm : normSq3 (basisVec a) = 1 := by
    fin_cases a <;> simp [normSq3, dot3, basisVec]
  simp only [tracelessStress, hnorm, basisVec, kroneckerDelta, one_div]

private lemma offDiagEval_tracelessStress (i j a b : Fin 3) (hab : a ≠ b) :
    offDiagEval (fun x => tracelessStress x i j) a b =
      kroneckerDelta i a * kroneckerDelta j b + kroneckerDelta i b * kroneckerDelta j a := by
  have hnorm_add : normSq3 (add3 (basisVec a) (basisVec b)) =
      normSq3 (sub3 (basisVec a) (basisVec b)) := by
    fin_cases a <;> fin_cases b <;>
      first | exact absurd rfl hab
            | simp [normSq3, dot3, add3, sub3, basisVec, Fin.sum_univ_three]
  unfold offDiagEval
  rw [evenPart_tracelessStress, evenPart_tracelessStress]
  simp only [tracelessStress, hnorm_add, add3, sub3, basisVec, kroneckerDelta]
  ring

private lemma heatFluxMode_basis (i a : Fin 3) :
    heatFluxMode (basisVec a) i = -2 * kroneckerDelta i a := by
  have hnorm : normSq3 (basisVec a) = 1 := by
    fin_cases a <;> simp [normSq3, dot3, basisVec]
  simp only [heatFluxMode, energyMode, hnorm, basisVec, kroneckerDelta]
  ring

private noncomputable def witnessKinetic : KineticSystem where
  T := 1
  hT := zero_lt_one
  β := 1
  hβ := zero_lt_one
  η := 1
  hη := zero_lt_one
  b := 0
  ObsTimes := Unit
  AdmissibleTest := Unit
  cumulantVar := fun _ _ _ _ => 0
  markedCumulantVar := fun _ _ _ _ _ _ => 0
  truncationErr := fun _ _ _ _ _ => 0
  retainedUnmarkedVar := fun _ _ _ _ _ => 0
  retainedMarkedVar := fun _ _ _ _ _ _ _ => 0
  fourthMomentIncrement := fun _ _ _ => 0
  discrepancyProb := fun _ => 0
  centeringShift := fun _ => 0
  limitJointCov := fun _ _ _ _ => 0
  openAICov223 := fun _ _ _ _ => 0
  compactApproxErr := fun _ _ => 0
  PastedTightInJ1 := True
  PastedCompactFddLimit := True
  PastedExtendedFddLimit := True
  TrueConvergesInJ1 := True
  ceilingWeightDomination := fun _ _ _ _ _ _ _ _ _ _ _ => ⟨le_rfl, le_rfl⟩
  cumulantDecomposition := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨by simp, by simp⟩
  truncationBound := fun _ _ _ _ _ _ =>
    ⟨0, 1, le_rfl, zero_lt_one, fun _ _ _ _ => by simp⟩
  retainedChordBounds := fun _ _ _ _ _ _ =>
    ⟨0, 0, 1, le_rfl, le_rfl, zero_lt_one, fun _ _ _ _ _ _ _ _ _ => ⟨by simp, by simp⟩⟩
  fourthMomentFromCumulants := fun _ _ _ =>
    ⟨0, 1, le_rfl, zero_lt_one, fun _ _ _ _ _ _ _ _ => by simp⟩
  tightnessFromFourthMoment := fun _ => trivial
  pastedCompactFdd := trivial
  compactCutoffApproximation := fun _ => tendsto_const_nhds
  extendFddFromCompact := fun _ _ => ⟨trivial, fun _ _ _ _ _ _ _ _ => rfl⟩
  discrepancyRate := ⟨0, 1, le_rfl, zero_lt_one, fun _ _ _ => ⟨le_rfl, by simp⟩⟩
  centeringHolderBound := fun _ _ => ⟨0, 1, le_rfl, zero_lt_one, fun _ _ _ => ⟨le_rfl, by simp⟩⟩
  transferToTrueMotion := fun _ _ _ _ => trivial

private noncomputable def witnessOperator : CollisionOperatorSystem where
  collisionFreq := weightM
  FormFn := Unit
  dirichletForm := fun _ _ => 0
  collisionFormIntegral := fun _ _ => 0
  orthFormNormSq := fun _ => 0
  SchurKernelBound := fun _ => True
  CompactK := fun _ => True
  SelfAdjointOnL2M := True
  FredholmInverseBound := fun _ _ => True
  invPairing := witnessInvPairing
  freqComparable := ⟨1, 1, zero_lt_one, zero_lt_one, fun v => ⟨by simp, by simp⟩⟩
  schurKernel := fun _ _ _ => trivial
  compactFromSchur := fun _ _ _ _ => trivial
  collisionFormSymmetric := fun _ _ => rfl
  dirichletQuarterIdentity := fun _ _ => by simp
  selfAdjointFromBoundedSymm := fun _ => trivial
  spectralGapFromCompact := fun _ _ => ⟨1, zero_lt_one, fun _ => by simp⟩
  fredholmFromCompact := fun _ _ _ _ => ⟨1, zero_lt_one, trivial⟩
  isotropicA := by
    refine ⟨1, zero_lt_one, fun i j k l => ?_⟩
    simp only [witnessInvPairing, evenPart_tracelessStress, oddPart_tracelessStress,
      mul_zero, Finset.sum_const_zero, add_zero, one_mul]
    have hdiag :
        (∑ a : Fin 3, tracelessStress (basisVec a) i j * tracelessStress (basisVec a) k l) =
        ∑ a : Fin 3,
          (kroneckerDelta i a * kroneckerDelta j a - (1 / 3 : ℝ) * kroneckerDelta i j) *
          (kroneckerDelta k a * kroneckerDelta l a - (1 / 3 : ℝ) * kroneckerDelta k l) := by
      apply Finset.sum_congr rfl; intro a _
      rw [tracelessStress_basis, tracelessStress_basis]
    have hoff :
        (∑ a : Fin 3, ∑ b : Fin 3,
          if a ≠ b then
            offDiagEval (fun x => tracelessStress x i j) a b *
            offDiagEval (fun x => tracelessStress x k l) a b
          else 0) =
        ∑ a : Fin 3, ∑ b : Fin 3,
          if a ≠ b then
            (kroneckerDelta i a * kroneckerDelta j b + kroneckerDelta i b * kroneckerDelta j a) *
            (kroneckerDelta k a * kroneckerDelta l b + kroneckerDelta k b * kroneckerDelta l a)
          else 0 := by
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b _
      split_ifs with hab
      · rw [offDiagEval_tracelessStress i j a b hab, offDiagEval_tracelessStress k l a b hab]
      · rfl
    rw [hdiag, hoff]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [kroneckerDelta, isotropicRank4, Fin.sum_univ_three] <;> norm_num
  isotropicJ := by
    refine ⟨1, zero_lt_one, fun i j => ?_⟩
    simp only [witnessInvPairing, evenPart_heatFluxMode, oddPart_heatFluxMode, offDiagEval,
      sub_self, zero_div, mul_zero, ite_self, Finset.sum_const_zero, zero_add, one_mul]
    have hsum :
        (∑ a : Fin 3, heatFluxMode (basisVec a) i * heatFluxMode (basisVec a) j) =
        ∑ a : Fin 3, (-2 * kroneckerDelta i a) * (-2 * kroneckerDelta j a) := by
      apply Finset.sum_congr rfl; intro a _
      rw [heatFluxMode_basis, heatFluxMode_basis]
    rw [hsum]
    fin_cases i <;> fin_cases j <;>
      simp [kroneckerDelta] <;> norm_num
  invPairingParity := fun f g => by
    simp only [witnessInvPairing, offDiagEval, evenPart_comp_neg, oddPart_comp_neg, neg_mul_neg]
  invPairingNegRight := fun f g => by
    have hev : ∀ v, evenPart (fun x => -g x) v = -(evenPart g v) := fun v => by
      simp only [evenPart]; ring
    have hodd : ∀ v, oddPart (fun x => -g x) v = -(oddPart g v) := fun v => by
      simp only [oddPart]; ring
    have hoff : ∀ a b, offDiagEval (fun x => -g x) a b = -(offDiagEval g a b) := fun a b => by
      simp only [offDiagEval, hev]; ring
    have hsum_neg :
        (∑ a : Fin 3, ∑ b : Fin 3,
          if a ≠ b then -(offDiagEval f a b * offDiagEval g a b) else 0) =
        -(∑ a : Fin 3, ∑ b : Fin 3,
          if a ≠ b then offDiagEval f a b * offDiagEval g a b else 0) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro a _
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro b _
      split_ifs <;> ring
    simp only [witnessInvPairing, hev, hodd, hoff, mul_neg, Finset.sum_neg_distrib, hsum_neg]
    ring

private noncomputable def witnessBackground : BackgroundSystem where
  T := 1
  hT := zero_lt_one
  s := 5
  hs := le_rfl
  C_r := 1
  hCr := zero_lt_one
  C_b := 0
  hCb := le_rfl
  κ₀ := 1
  hκ₀ := zero_lt_one
  densityF := fun _ _ _ v => unitMaxwellian v
  perturbationG := fun _ _ _ _ => 0
  initAmplitude := fun _ _ => 0
  remainderNormY := fun _ => 0
  strongErrorNorm := fun _ => 0
  SolvesBoltzmann := fun _ => True
  RegularityInC0Hs := fun _ => True
  dampedBootstrap := fun κ hκ _ => ⟨le_rfl, zero_le_one, by linarith⟩
  triangleToStrongError := fun _ _ _ _ => by simp
  continuationFromBootstrap := fun _ _ _ _ _ => by
    refine ⟨trivial, trivial, ?_, ?_⟩
    · intro t _ _ x v
      refine ⟨by simp, ?_⟩
      unfold unitMaxwellian
      positivity
    · intro x v
      simp [secondOrderFactor]

private noncomputable def witnessVolume : VolumeSystem where
  T := 1
  hT := zero_lt_one
  κ := 1
  hκ := zero_lt_one
  b₀ := 1
  b₁ := 2
  hb₀ := zero_lt_one
  hb₀₁ := by norm_num
  C_κ := 0
  hCκ := le_rfl
  R₀ := 1
  hR₀ := zero_lt_one
  cloudMass := fun _ => 1
  hCloudMassPos := fun _ _ => zero_lt_one
  InvariantTest := Unit
  IsHydroTest := fun _ => True
  initCovTerm := fun _ _ _ _ => 0
  unscaledBracket := fun _ _ _ _ _ => 0
  wholeSpaceCov := fun _ _ _ _ => 0
  FixedRDiluteLimit := fun _ _ => True
  VolumeLimitInD := fun _ => True
  fixedRLimitFromRescaling := fun _ _ _ _ => trivial
  volumeLimitFromSeries := fun _ _ => ⟨fun _ => trivial, fun _ _ _ _ _ _ _ _ => by simp⟩

private lemma exp_one_lt_four : Real.exp 1 < 4 := by
  have h1 : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
    have h := Real.add_one_lt_exp (show (-(1 / 2 : ℝ)) ≠ 0 by norm_num)
    linarith
  have h2 : Real.exp (1 / 2 : ℝ) < 2 := by
    rw [show (1 / 2 : ℝ) = -(-(1 / 2 : ℝ)) by ring, Real.exp_neg]
    rw [inv_lt_comm₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 2)]
    linarith
  have h3 : Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
    rw [← Real.exp_add]; norm_num
  rw [h3]
  have hp := Real.exp_pos (1 / 2 : ℝ)
  nlinarith

private lemma mul_log_inv_le_of_le_quarter {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (hy : y ≤ (4 : ℝ)⁻¹) :
    x * Real.log (1 / x) ≤ y * Real.log (1 / y) := by
  have hy_pos : 0 < y := lt_of_lt_of_le hx hxy
  have hlog_y : 1 ≤ Real.log (1 / y) := by
    have h4 : Real.exp 1 ≤ 1 / y := by
      have h1y : (4 : ℝ) ≤ 1 / y := by
        rw [le_div_iff₀ hy_pos]; linarith
      linarith [exp_one_lt_four]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (1 / y) := Real.log_le_log (Real.exp_pos 1) h4
  have hlog_ratio : Real.log (y / x) ≤ y / x - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hy_pos hx)
  have hsplit : Real.log (1 / x) = Real.log (1 / y) + Real.log (y / x) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1; field_simp [ne_of_gt hx, ne_of_gt hy_pos]
  rw [hsplit, mul_add]
  have hxlog : x * Real.log (y / x) ≤ y - x := by
    have hmul := mul_le_mul_of_nonneg_left hlog_ratio (le_of_lt hx)
    have hr : x * (y / x - 1) = y - x := by field_simp [ne_of_gt hx]
    linarith
  nlinarith

private noncomputable def witnessFluid : FluidSystem where
  T := 1
  hT := zero_lt_one
  ν := 1
  D := 1
  hν := zero_lt_one
  hD := zero_lt_one
  b_coer := 1
  C_coer := 0
  hb_coer := zero_lt_one
  hC_coer := le_rfl
  κ₁ := 1 / 2
  hκ₁ := by norm_num
  AdjointData := Unit
  BracketTest := Unit
  EnergyTest := Unit
  SchwartzTestList := Unit
  termHM1Sq := fun _ => 0
  termQHvarpiSq := fun _ => 0
  intSourcePR := fun _ => 0
  intSourceQR := fun _ => 0
  solSupEnergy := fun _ _ _ => 0
  solIntDiss := fun _ _ _ => 0
  HasUniqueEnergySol := fun _ _ _ => True
  bracketVal := fun _ _ _ => 0
  qVvarpiSq := fun _ => 0
  fieldVarSup := fun _ _ => 0
  testHM1Sq := fun _ => 0
  testQHvarpiSq := fun _ => 0
  limitInitVelIntensity := 1
  limitInitTempIntensity := 1 / thermalHeatCapacity
  limitStressNoiseCov := fun i j k l => 2 * 1 * isotropicRank4 i j k l
  limitHeatFluxNoiseCov := fun i j => (2 * 1 / thermalHeatCapacity) * kroneckerDelta i j
  ConvergesInCH10ToNSF := True
  JointSchwartzConvergence := fun _ => True
  InitialAndFluxNoisesIndependent := True
  Coupling := fun _ => Unit
  couplingError := fun κ _ =>
    if 0 < κ ∧ κ ≤ 1 / 2 then 2 * κ * Real.sqrt (Real.log (1 / κ)) else 0
  hCouplingErrorNonneg := fun κ _ => by
    split_ifs with h
    · exact mul_nonneg (mul_nonneg (by norm_num) (le_of_lt h.1)) (Real.sqrt_nonneg _)
    · exact le_rfl
  isoCoupling := fun _ => ()
  isoModeErrSq := fun κ j =>
    if j = 0 then (if 0 < κ ∧ κ ≤ 1 / 2 then 2 * κ * Real.sqrt (Real.log (1 / κ)) else 0) ^ 2 else 0
  hIsoModeErrNonneg := fun κ j => by
    split_ifs <;> positivity
  fluidMaxInc := fun ℓ =>
    if 4 * ℓ ≤ 1 then Real.sqrt ℓ * Real.sqrt (Real.log (Nat.floor (1 / ℓ) : ℝ)) else 0
  kineticMaxInc := fun κ ℓ =>
    if ℓ ≤ κ ^ 2 then 0
    else (if 4 * ℓ ≤ 1 then Real.sqrt ℓ * Real.sqrt (Real.log (Nat.floor (1 / ℓ) : ℝ)) else 0)
  energyClosureFromAbsorption := fun _ _ _ =>
    ⟨1, 1, 1 / 2, zero_lt_one, zero_lt_one, by norm_num, le_rfl,
      fun _ _ _ => ⟨fun _ => ⟨trivial, by simp⟩, fun _ _ _ _ => by simp, fun _ => by simp⟩⟩
  convergenceFromEnergyAndTightness := fun _ _ _ _ =>
    ⟨trivial, fun _ => trivial, trivial, rfl, rfl, fun _ _ _ _ => rfl, fun _ _ => rfl⟩
  isoNormBoundByHermiteSum := fun κ hκ hκ1 => by
    have h0 : hermiteWeight10 (0 : Fin 3 → ℕ) = 1 := by
      simp [hermiteWeight10]
    have hsum :
        (∑' j : Fin 3 → ℕ,
          hermiteWeight10 j *
            (if j = 0 then
              (if 0 < κ ∧ κ ≤ 1 / 2 then 2 * κ * Real.sqrt (Real.log (1 / κ)) else 0) ^ 2
            else 0)) =
        (if 0 < κ ∧ κ ≤ 1 / 2 then 2 * κ * Real.sqrt (Real.log (1 / κ)) else 0) ^ 2 := by
      rw [tsum_eq_single (0 : Fin 3 → ℕ)]
      · simp [h0]
      · intro j hj; simp [hj]
    rw [hsum]
  isoModeDyadicBound := ⟨2, 1 / 2, by norm_num, by norm_num, le_rfl, by norm_num,
    fun κ hκ hκh j => by
      have hlog : 0 ≤ Real.log (1 / κ) := by
        apply Real.log_nonneg; rw [one_le_div hκ]; linarith
      by_cases hj : j = 0
      · subst hj
        simp only [hκ, hκh, and_self, ↓reduceIte, Pi.zero_apply, add_zero, Nat.cast_zero,
          one_pow, mul_one]
        rw [mul_pow, mul_pow, Real.sq_sqrt hlog]
      · simp only [hj, ↓reduceIte]
        positivity⟩
  c_bm := 1
  C_rem := 1
  C_kin := 0
  hc_bm := zero_lt_one
  hC_rem := zero_le_one
  hC_kin := le_rfl
  marginalToCoupling := fun κ ℓ hκ hκ1 hℓ _ _ => by
    have hcond : 0 < κ ∧ κ ≤ 1 / 2 := ⟨hκ, hκ1⟩
    simp only [hcond, and_self, ↓reduceIte]
    by_cases hℓk : ℓ ≤ κ ^ 2
    · simp only [hℓk, ↓reduceIte, sub_zero]
      by_cases h4ℓ : 4 * ℓ ≤ 1
      · simp only [h4ℓ, ↓reduceIte]
        have hκ2_le : κ ^ 2 ≤ (4 : ℝ)⁻¹ := by nlinarith
        have hfl_pos : (0 : ℝ) < (Nat.floor (1 / ℓ) : ℝ) := by
          have h1 : (4 : ℝ) ≤ 1 / ℓ := by rw [le_div_iff₀ hℓ]; linarith
          have h2 : 4 ≤ Nat.floor (1 / ℓ) := Nat.le_floor h1
          exact_mod_cast lt_of_lt_of_le (by omega : 0 < 4) h2
        have hfl_le : (Nat.floor (1 / ℓ) : ℝ) ≤ 1 / ℓ := Nat.floor_le (by positivity)
        have hlog_le : Real.log (Nat.floor (1 / ℓ) : ℝ) ≤ Real.log (1 / ℓ) :=
          Real.log_le_log hfl_pos hfl_le
        have hml := mul_log_inv_le_of_le_quarter hℓ hℓk hκ2_le
        have hlog2 : Real.log (1 / κ ^ 2) = 2 * Real.log (1 / κ) := by
          have h1 : 1 / κ ^ 2 = (1 / κ) ^ 2 := by ring
          rw [h1, Real.log_pow]; ring
        have hlogκ : 0 ≤ Real.log (1 / κ) := by
          apply Real.log_nonneg; rw [one_le_div hκ]; linarith
        have hsq :
            (Real.sqrt ℓ * Real.sqrt (Real.log (Nat.floor (1 / ℓ) : ℝ))) ^ 2 ≤
            (2 * (2 * κ * Real.sqrt (Real.log (1 / κ)))) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (le_of_lt hℓ),
              Real.sq_sqrt (Real.log_nonneg (by
                have h1 : (4 : ℝ) ≤ 1 / ℓ := by rw [le_div_iff₀ hℓ]; linarith
                have h2 : 1 ≤ Nat.floor (1 / ℓ) := Nat.le_floor (by linarith)
                exact_mod_cast h2))]
          have hstep1 : ℓ * Real.log (Nat.floor (1 / ℓ) : ℝ) ≤ ℓ * Real.log (1 / ℓ) :=
            mul_le_mul_of_nonneg_left hlog_le (le_of_lt hℓ)
          have hstep2 : κ ^ 2 * Real.log (1 / κ ^ 2) = 2 * κ ^ 2 * Real.log (1 / κ) := by
            rw [hlog2]; ring
          have hrhs : (2 * (2 * κ * Real.sqrt (Real.log (1 / κ)))) ^ 2 =
              16 * κ ^ 2 * Real.log (1 / κ) := by
            rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hlogκ]; ring
          nlinarith [sq_nonneg κ]
        exact (le_abs_self _).trans (abs_le_of_sq_le_sq hsq (by positivity))
      · simp only [h4ℓ, ↓reduceIte]
        positivity
    · simp only [hℓk, ↓reduceIte, sub_self]
      positivity
  marginalMaxBounds := fun κ ℓ hκ hκ1 hℓ hℓk h4ℓ => by
    simp only [h4ℓ, hℓk, ↓reduceIte, one_mul, zero_mul, le_refl, and_true]
    have hsqrt_nonneg : 0 ≤ Real.sqrt (Real.log (Nat.floor (1 / ℓ) : ℝ)) := Real.sqrt_nonneg _
    nlinarith

private noncomputable def witnessBulk : BulkSystem where
  D := 1
  ν := 1
  hD := zero_lt_one
  hν := zero_lt_one
  g := ![1, 0, 0]
  hg := by simp [normSq3, dot3, Fin.sum_univ_three]
  g_alpha := fun _ => ![1, 0, 0]
  g_alpha_zero := rfl
  Test := ℝ
  testIntegral := id
  eqVariance := fun _ => 0
  hEqVarNonneg := fun _ => le_rfl
  excessVariance := fun φ t => φ ^ 2 * Real.sqrt t
  fullVariance := fun φ t => φ ^ 2 * Real.sqrt t
  hFullVarSplit := fun _ _ _ => by simp
  C_g := 1
  hCg_pos := zero_lt_one
  transientResponseErr := fun _ _ => 0
  shiftedResponseErr := fun _ _ _ _ => 0
  transientDensity := fun k t s =>
    ∫ r in Set.Icc (0 : ℝ) t, ∫ r' in Set.Icc (0 : ℝ) s,
      (normSq3 (transverseProj k ![1, 0, 0]) * Real.exp (-(1 * normSq3 k * |(t - r) - (s - r')|))) *
        (Real.exp (-(1 * normSq3 k * r)) * Real.exp (-(1 * normSq3 k * r')))
  stationaryDensity := fun g' k =>
    normSq3 (transverseProj k g') * stationaryEqualTimeKernel 1 1 (normSq3 k)
  spaceTimeDensity := fun g' k ω => dynamicExcessSpectrum 1 1 k g' ω
  velTimeMultiplier := fun q ω => 2 * 1 * q / (ω ^ 2 + (1 * q) ^ 2)
  heatModulusSq := fun q ω => (ω ^ 2 + (1 * q) ^ 2)⁻¹
  TransientPathConvergence := fun _ => True
  TransientTight := fun _ => True
  StationaryLimitMeanZero := fun _ => True
  DiagonalStationaryLimit := fun _ _ => True
  ShiftedTight := fun _ => True
  NoStationaryLaw := fun _ => True
  RescaledFddConverges := fun _ => True
  RescaledPathTight := fun _ => True
  JointParabolicPathLimit := fun _ => True
  transientErrVanishes := fun _ => tendsto_const_nhds
  transientTight := fun _ => trivial
  transientFromErrAndTight := fun _ _ _ => trivial
  transientFromVelAndHeat := fun _ _ _ _ _ _ => rfl
  shiftedErrVanishes := fun _ _ _ _ _ _ _ _ _ => tendsto_const_nhds
  shiftedTight := fun _ _ => trivial
  diagonalLimitFromErrAndTight := fun _ _ _ _ _ _ => trivial
  stationaryFromTransientAndDiagonalZero := fun _ _ _ _ => trivial
  stationaryKernelRep := fun _ _ _ => rfl
  spaceTimeMultiplierRep := fun g' k ω _ => by
    refine ⟨rfl, rfl, ?_⟩
    simp only [dynamicExcessSpectrum, one_mul]
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    ring
  rescaledExcessVarianceLimit := fun φ => by
    have hconst : Tendsto (fun _ : ℝ => 1 * φ ^ 2) atTop (nhds (1 * φ ^ 2)) := tendsto_const_nhds
    refine hconst.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hsq : Real.sqrt t ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ht)
    simp [mul_div_cancel_right₀ _ hsq]
  unboundedVarianceNoStationary := fun _ _ => trivial
  rescaledFdd := fun _ => trivial
  rescaledTight := fun _ => trivial
  parabolicLimitFromFddAndTight := fun _ _ _ => trivial

theorem interfaces_nonvacuous_proof :
    Nonempty KineticSystem ∧
    Nonempty CollisionOperatorSystem ∧
    Nonempty BackgroundSystem ∧
    Nonempty VolumeSystem ∧
    Nonempty FluidSystem ∧
    Nonempty BulkSystem :=
  ⟨⟨witnessKinetic⟩, ⟨witnessOperator⟩, ⟨witnessBackground⟩,
   ⟨witnessVolume⟩, ⟨witnessFluid⟩, ⟨witnessBulk⟩⟩

end HardSphereFluctuations.Proofs
