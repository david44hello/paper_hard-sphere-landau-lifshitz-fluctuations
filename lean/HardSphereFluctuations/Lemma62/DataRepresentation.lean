-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.TimeRepresentatives
public import HardSphereFluctuations.Lemma62.FiniteCostData
public import HardSphereFluctuations.Lemma62.DataRepresentation.Curves

@[expose] public section

/-!
# Every terminal value and source of finite cost is an element of the data space
-/

namespace HardSphereFluctuations.Lemma62.FunctionSolutions

open scoped BigOperators ENNReal
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Spaces
open HardSphereFluctuations.Lemma62.Operators HardSphereFluctuations.Lemma62.EnergySpaces
open HardSphereFluctuations.Lemma62.SolutionAndVariance

theorem weightedSqNorm_const_mul (W : Vec3 → ℝ) (c : ℝ) (h : Vec3 → Vec3 → ℝ) :
    weightedSqNorm W (fun x v => c * h x v) = ENNReal.ofReal (c ^ 2) * weightedSqNorm W h := by
  unfold weightedSqNorm
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun p => ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg c)]
  congr 1
  ring

/-- The energy of a function in terms of its classes in `H_M^1` and `H_ϖ`. -/
theorem adjointEnergy_eq {δ : ℝ} (hδ : 0 < δ) {h : Vec3 → Vec3 → ℝ} (u : HM1) (q : Hvarpi)
    (hu : (c0 continuous_unitMaxwellian u : Vec3 × Vec3 → ℝ) =ᵐ[phM] Function.uncurry h)
    (hq : (q : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => Real.sqrt δ * projOrthXV h p.1 p.2) :
    adjointEnergy δ h = ENNReal.ofReal (‖u‖ ^ 2 + ‖q‖ ^ 2) := by
  have h1 := weightedSqNorm_eq continuous_halfMaxwellian halfMaxwellian_pos q
    (h := fun x v => Real.sqrt δ * projOrthXV h x v) hq
  rw [weightedSqNorm_const_mul, Real.sq_sqrt hδ.le] at h1
  unfold adjointEnergy
  rw [weightedH1SqNorm_eq continuous_unitMaxwellian unitMaxwellian_pos u hu, h1,
    ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]

/-- The dissipation of a function in terms of the classes of `Q h` in `V_M^1` and `V_ϖ`. -/
theorem adjointDissipation_eq {δ : ℝ} (hδ : 0 < δ) {h : Vec3 → Vec3 → ℝ} (u : VM1) (q : Vvarpi)
    (hu : (c0 continuous_freq_mul_unitMaxwellian u : Vec3 × Vec3 → ℝ) =ᵐ[phM]
      fun p => projOrthXV h p.1 p.2)
    (hq : (q : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => Real.sqrt δ * projOrthXV h p.1 p.2) :
    adjointDissipation δ h = ENNReal.ofReal (‖u‖ ^ 2 + ‖q‖ ^ 2) := by
  have h1 := weightedSqNorm_eq continuous_freq_mul_halfMaxwellian freqh_pos q
    (h := fun x v => Real.sqrt δ * projOrthXV h x v) hq
  rw [weightedSqNorm_const_mul, Real.sq_sqrt hδ.le] at h1
  unfold adjointDissipation
  rw [weightedH1SqNorm_eq continuous_freq_mul_unitMaxwellian freqM_pos u
      (h := projOrthXV h) hu, h1,
    ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]

/-! ### The curves of the source -/

namespace DataRepresentationAux

/-- The curve of the invariant part of the source. -/
theorem exists_invariant_curve {κ t : ℝ} {R : ℝ → Vec3 → Vec3 → ℝ}
    (hR : IsMeasurableOn t R) (hfin : adjointSourceCost κ t R < ⊤) :
    ∃ rP : Lp HM1 2 (timeVol t),
      (∀ᵐ τ ∂(timeVol t), (c0 continuous_unitMaxwellian ((rP : ℝ → HM1) τ) :
        Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => projInvariantsXV (R (t - τ)) p.1 p.2) ∧
      ENNReal.ofReal (‖rP‖ ^ 2) =
        ∫⁻ s in Set.Icc (0 : ℝ) t, weightedH1SqNorm unitMaxwellian (projInvariantsXV (R s)) := by
  have h : (∫⁻ s in Set.Icc (0 : ℝ) t,
      weightedH1SqNorm unitMaxwellian (projInvariantsXV (R s))) < ⊤ :=
    (le_add_of_nonneg_right zero_le).trans_lt hfin
  obtain ⟨rP, hP, nP⟩ := exists_reversed_curve_hw1 continuous_unitMaxwellian unitMaxwellian_pos 1
    (isMeasurableOn_projOrthXV hR).2 h
  refine ⟨rP, hP.mono fun τ hτ => hτ.trans (ae_of_all _ fun p => one_mul _), nP.trans ?_⟩
  rw [one_pow, ENNReal.ofReal_one, one_mul]

/-- The three parts of a finite cost are finite. -/
theorem lintegral_parts_lt_top {κ t : ℝ} (hκ : 0 < κ) {R : ℝ → Vec3 → Vec3 → ℝ}
    (hR : IsMeasurableOn t R) (hfin : adjointSourceCost κ t R < ⊤) :
    (∫⁻ s in Set.Icc (0 : ℝ) t,
      weightedH1SqNorm (fun v => unitMaxwellian v / collisionFreq v) (projOrthXV (R s))) < ⊤ ∧
    (∫⁻ s in Set.Icc (0 : ℝ) t,
      weightedSqNorm (fun v => halfMaxwellian v / collisionFreq v) (projOrthXV (R s))) < ⊤ := by
  have hκ2 : ENNReal.ofReal (κ ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  rw [adjointSourceCost_split hR] at hfin
  have hQ := ENNReal.add_lt_top.mp (ENNReal.add_lt_top.mp hfin).2
  exact ⟨ENNReal.lt_top_of_mul_ne_top_right hQ.1.ne hκ2,
    ENNReal.lt_top_of_mul_ne_top_right hQ.2.ne hκ2⟩

/-- The curve of `κ Q R` in the dual of `V_M^1`. -/
theorem exists_dual_curve_M {κ t : ℝ} (hκ : 0 < κ) {R : ℝ → Vec3 → Vec3 → ℝ}
    (hR : IsMeasurableOn t R) (hfin : adjointSourceCost κ t R < ⊤) :
    ∃ rM : Lp VMDual1 2 (timeVol t),
      (∀ᵐ τ ∂(timeVol t), (c0 continuous_unitMaxwellian_div_freq ((rM : ℝ → VMDual1) τ) :
        Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => κ * projOrthXV (R (t - τ)) p.1 p.2) ∧
      ENNReal.ofReal (‖rM‖ ^ 2) = ENNReal.ofReal (κ ^ 2) * ∫⁻ s in Set.Icc (0 : ℝ) t,
        weightedH1SqNorm (fun v => unitMaxwellian v / collisionFreq v) (projOrthXV (R s)) :=
  exists_reversed_curve_hw1 continuous_unitMaxwellian_div_freq (div_freq_pos unitMaxwellian_pos) κ
    (isMeasurableOn_projOrthXV hR).1 (lintegral_parts_lt_top hκ hR hfin).1

/-- The curve of `κ Q R` in the dual of `V_ϖ`. -/
theorem exists_dual_curve_V {κ t : ℝ} (hκ : 0 < κ) {R : ℝ → Vec3 → Vec3 → ℝ}
    (hR : IsMeasurableOn t R) (hfin : adjointSourceCost κ t R < ⊤) :
    ∃ rV : Lp VvarpiDual 2 (timeVol t),
      (∀ᵐ τ ∂(timeVol t), ((rV : ℝ → VvarpiDual) τ : Vec3 × Vec3 → ℝ) =ᵐ[phM]
        fun p => κ * projOrthXV (R (t - τ)) p.1 p.2) ∧
      ENNReal.ofReal (‖rV‖ ^ 2) = ENNReal.ofReal (κ ^ 2) * ∫⁻ s in Set.Icc (0 : ℝ) t,
        weightedSqNorm (fun v => halfMaxwellian v / collisionFreq v) (projOrthXV (R s)) :=
  exists_reversed_curve_hw continuous_halfMaxwellian_div_freq (div_freq_pos halfMaxwellian_pos) κ
    (isMeasurableOn_projOrthXV hR).1 (lintegral_parts_lt_top hκ hR hfin).2

/-- The squared norm of the data is the right side of (6.8). -/
theorem data_norm_eq {κ t δ : ℝ} {f : Vec3 → Vec3 → ℝ} {R : ℝ → Vec3 → Vec3 → ℝ}
    (hR : IsMeasurableOn t R) {n a b c d e : ℝ}
    (hn : n ^ 2 = (a ^ 2 + b ^ 2) + (c ^ 2 + (d ^ 2 + e ^ 2)))
    (hE : adjointEnergy δ f = ENNReal.ofReal (a ^ 2 + b ^ 2))
    (hc : ENNReal.ofReal (c ^ 2) =
      ∫⁻ s in Set.Icc (0 : ℝ) t, weightedH1SqNorm unitMaxwellian (projInvariantsXV (R s)))
    (hd : ENNReal.ofReal (d ^ 2) = ENNReal.ofReal (κ ^ 2) * ∫⁻ s in Set.Icc (0 : ℝ) t,
      weightedH1SqNorm (fun v => unitMaxwellian v / collisionFreq v) (projOrthXV (R s)))
    (he : ENNReal.ofReal (e ^ 2) = ENNReal.ofReal (κ ^ 2) * ∫⁻ s in Set.Icc (0 : ℝ) t,
      weightedSqNorm (fun v => halfMaxwellian v / collisionFreq v) (projOrthXV (R s))) :
    ENNReal.ofReal (n ^ 2) = adjointEnergy δ f + adjointSourceCost κ t R := by
  rw [hn, ofReal_sum_sq, adjointSourceCost_split hR, hE, hc, hd, he]

end DataRepresentationAux

open DataRepresentationAux

/-- A measurable function of finite energy has classes in `H_M^1` and `H_ϖ`, and the pair lies in `X`. -/
theorem exists_energy_classes {δ : ℝ} (hδ : 0 < δ) {h : Vec3 → Vec3 → ℝ}
    (hm : Measurable (Function.uncurry h)) (hfin : adjointEnergy δ h < ⊤) :
    ∃ (u : HM1) (q : Hvarpi),
      (c0 continuous_unitMaxwellian u : Vec3 × Vec3 → ℝ) =ᵐ[phM] Function.uncurry h ∧
      (q : Vec3 × Vec3 → ℝ) =ᵐ[phM] (fun p => Real.sqrt δ * projOrthXV h p.1 p.2) ∧
      (WithLp.toLp 2 (u, q) : EnergyAmbient) ∈ EnergySpaceX δ := by
  have hM : weightedH1SqNorm unitMaxwellian h < ⊤ := (le_add_of_nonneg_right zero_le).trans_lt hfin
  have hq : weightedSqNorm halfMaxwellian (projOrthXV h) < ⊤ :=
    ENNReal.lt_top_of_mul_ne_top_right
      ((le_add_of_nonneg_left zero_le).trans_lt hfin).ne (ENNReal.ofReal_pos.mpr hδ).ne'
  obtain ⟨u, hu⟩ := exists_hw1_of_finite continuous_unitMaxwellian unitMaxwellian_pos hm hM
  obtain ⟨q, hq⟩ := exists_hw_of_finite continuous_halfMaxwellian halfMaxwellian_pos
    (measurable_projOrthXV hm) hq
  refine ⟨u, Real.sqrt δ • q, hu, ?_, mem_energySpaceX u q ?_⟩
  · filter_upwards [coe_smul_ae continuous_halfMaxwellian halfMaxwellian_pos (Real.sqrt δ) q, hq]
      with p h1 h2
    rw [h1, h2]; rfl
  · exact hq.trans (projOrthXV_congr (h := h)
      (h' := fun x v => (c0 continuous_unitMaxwellian u : Vec3 × Vec3 → ℝ) (x, v)) hu.symm)

namespace DataRepresentationAux

/-- Data of finite cost have classes: a statement that follows from the classes holds. -/
theorem elim_classes {κ t δ : ℝ} {P : Prop} (hκ : 0 < κ) (hδ : 0 < δ)
    {f : Vec3 → Vec3 → ℝ} {R : ℝ → Vec3 → Vec3 → ℝ} (hf : Measurable (Function.uncurry f))
    (hR : IsMeasurableOn t R) (hfin : adjointEnergy δ f + adjointSourceCost κ t R < ⊤)
    (H : ∀ (u : HM1) (q : Hvarpi),
      ((c0 continuous_unitMaxwellian u : Vec3 × Vec3 → ℝ) =ᵐ[phM] Function.uncurry f ∧
        (q : Vec3 × Vec3 → ℝ) =ᵐ[phM] (fun p => Real.sqrt δ * projOrthXV f p.1 p.2) ∧
        (WithLp.toLp 2 (u, q) : EnergyAmbient) ∈ EnergySpaceX δ) →
      ∀ (rP : Lp HM1 2 (timeVol t)) (rM : Lp VMDual1 2 (timeVol t)) (rV : Lp VvarpiDual 2 (timeVol t)),
      ((∀ᵐ τ ∂(timeVol t), (c0 continuous_unitMaxwellian ((rP : ℝ → HM1) τ) :
          Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => projInvariantsXV (R (t - τ)) p.1 p.2) ∧
        ENNReal.ofReal (‖rP‖ ^ 2) =
          ∫⁻ s in Set.Icc (0 : ℝ) t, weightedH1SqNorm unitMaxwellian (projInvariantsXV (R s))) →
      ((∀ᵐ τ ∂(timeVol t), (c0 continuous_unitMaxwellian_div_freq ((rM : ℝ → VMDual1) τ) :
          Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => κ * projOrthXV (R (t - τ)) p.1 p.2) ∧
        ENNReal.ofReal (‖rM‖ ^ 2) = ENNReal.ofReal (κ ^ 2) * ∫⁻ s in Set.Icc (0 : ℝ) t,
          weightedH1SqNorm (fun v => unitMaxwellian v / collisionFreq v) (projOrthXV (R s))) →
      ((∀ᵐ τ ∂(timeVol t), ((rV : ℝ → VvarpiDual) τ : Vec3 × Vec3 → ℝ) =ᵐ[phM]
          fun p => κ * projOrthXV (R (t - τ)) p.1 p.2) ∧
        ENNReal.ofReal (‖rV‖ ^ 2) = ENNReal.ofReal (κ ^ 2) * ∫⁻ s in Set.Icc (0 : ℝ) t,
          weightedSqNorm (fun v => halfMaxwellian v / collisionFreq v) (projOrthXV (R s))) → P) :
    P := by
  obtain ⟨hE, hS⟩ := ENNReal.add_lt_top.mp hfin
  exact Exists.elim (exists_energy_classes hδ hf hE) fun u h => Exists.elim h fun q hq =>
    Exists.elim (exists_invariant_curve hR hS) fun rP hP =>
    Exists.elim (exists_dual_curve_M hκ hR hS) fun rM hM =>
    Exists.elim (exists_dual_curve_V hκ hR hS) fun rV hV => H u q hq rP rM rV hP hM hV

/-- The data space element of given classes, with its squared norm. -/
theorem exists_data_of_classes {κ t δ : ℝ} (hκ : 0 < κ) (ht : 0 < t) (hδ : 0 < δ)
    {f : Vec3 → Vec3 → ℝ} {R : ℝ → Vec3 → Vec3 → ℝ} (hR : IsMeasurableOn t R) (u : HM1) (q : Hvarpi)
    (h : (c0 continuous_unitMaxwellian u : Vec3 × Vec3 → ℝ) =ᵐ[phM] Function.uncurry f ∧
      (q : Vec3 × Vec3 → ℝ) =ᵐ[phM] (fun p => Real.sqrt δ * projOrthXV f p.1 p.2) ∧
      (WithLp.toLp 2 (u, q) : EnergyAmbient) ∈ EnergySpaceX δ)
    (rP : Lp HM1 2 (timeVol t)) (rM : Lp VMDual1 2 (timeVol t)) (rV : Lp VvarpiDual 2 (timeVol t))
    (hP : (∀ᵐ τ ∂(timeVol t), (c0 continuous_unitMaxwellian ((rP : ℝ → HM1) τ) :
        Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => projInvariantsXV (R (t - τ)) p.1 p.2) ∧
      ENNReal.ofReal (‖rP‖ ^ 2) =
        ∫⁻ s in Set.Icc (0 : ℝ) t, weightedH1SqNorm unitMaxwellian (projInvariantsXV (R s)))
    (hM : (∀ᵐ τ ∂(timeVol t), (c0 continuous_unitMaxwellian_div_freq ((rM : ℝ → VMDual1) τ) :
        Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => κ * projOrthXV (R (t - τ)) p.1 p.2) ∧
      ENNReal.ofReal (‖rM‖ ^ 2) = ENNReal.ofReal (κ ^ 2) * ∫⁻ s in Set.Icc (0 : ℝ) t,
        weightedH1SqNorm (fun v => unitMaxwellian v / collisionFreq v) (projOrthXV (R s)))
    (hV : (∀ᵐ τ ∂(timeVol t), ((rV : ℝ → VvarpiDual) τ : Vec3 × Vec3 → ℝ) =ᵐ[phM]
        fun p => κ * projOrthXV (R (t - τ)) p.1 p.2) ∧
      ENNReal.ofReal (‖rV‖ ^ 2) = ENNReal.ofReal (κ ^ 2) * ∫⁻ s in Set.Icc (0 : ℝ) t,
        weightedSqNorm (fun v => halfMaxwellian v / collisionFreq v) (projOrthXV (R s))) :
    ∃ d : AdjointDataSpace κ t δ, RepresentsData f R d ∧
      ENNReal.ofReal (‖d‖ ^ 2) = adjointEnergy δ f + adjointSourceCost κ t R :=
  Exists.imp (fun _ hd => ⟨hd.1, data_norm_eq hR hd.2 (adjointEnergy_eq hδ u q h.1 h.2.1)
    hP.2 hM.2 hV.2⟩) (exists_data_of_curves hκ ht h.2.2 h.1 h.2.1 rP rM rV hP.1 hM.1 hV.1)

end DataRepresentationAux

/-- A terminal value of finite energy and a source of finite cost are represented by an element of the
data space, whose squared norm is the right side of (6.8). -/
theorem exists_data_of_finite_cost {κ t δ : ℝ} (hκ : 0 < κ) (ht : 0 < t) (hδ : 0 < δ)
    {f : Vec3 → Vec3 → ℝ} {R : ℝ → Vec3 → Vec3 → ℝ} (hf : Measurable (Function.uncurry f))
    (hR : IsMeasurableOn t R) (hfin : adjointEnergy δ f + adjointSourceCost κ t R < ⊤) :
    ∃ d : AdjointDataSpace κ t δ, RepresentsData f R d ∧
      ENNReal.ofReal (‖d‖ ^ 2) = adjointEnergy δ f + adjointSourceCost κ t R :=
  elim_classes hκ hδ hf hR hfin (exists_data_of_classes hκ ht hδ hR)

end HardSphereFluctuations.Lemma62.FunctionSolutions
