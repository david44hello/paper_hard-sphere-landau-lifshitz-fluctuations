-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.CurveSolutions
public import HardSphereFluctuations.Lemma62.WeakGradient
public import HardSphereFluctuations.Lemma62.TimeRepresentatives.MeasurableCurves

@[expose] public section

/-!
# Functions of `(s, x, v)` and curves in the weighted spaces

A jointly measurable function whose squared norm is integrable in time is an `L²` curve in the weighted
space, and a continuous curve in `HW W` is given by one jointly measurable function.
-/

namespace HardSphereFluctuations.Lemma62.FunctionSolutions

open scoped BigOperators ENNReal
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Spaces
open HardSphereFluctuations.Lemma62.Operators

namespace TimeRepresentativesAux

/-- A velocity moment of a measurable function is measurable in the other variables. -/
theorem measurable_moment {t : ℝ} {r : ℝ → Vec3 → Vec3 → ℝ} (hr : IsMeasurableOn t r)
    {a : Vec3 → ℝ} (ha : Continuous a) :
    Measurable fun q : Set.Icc (0 : ℝ) t × Vec3 × Vec3 => ∫ u : Vec3, r q.1 q.2.1 u * a u := by
  have h1 : Measurable fun q : (Set.Icc (0 : ℝ) t × Vec3) × Vec3 => r q.1.1 q.1.2 q.2 * a q.2 :=
    (hr.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).mul
      (ha.measurable.comp measurable_snd)
  have h2 : Measurable fun p : Set.Icc (0 : ℝ) t × Vec3 => ∫ u : Vec3, r p.1 p.2 u * a u :=
    h1.stronglyMeasurable.integral_prod_right'.measurable
  exact h2.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))

theorem continuous_invBasisE : Continuous invBasisE := by
  unfold invBasisE normSq3 dot3
  fun_prop

/-- The projection on the invariants of a measurable function is measurable. -/
theorem isMeasurableOn_projInvariantsXV {t : ℝ} {r : ℝ → Vec3 → Vec3 → ℝ}
    (hr : IsMeasurableOn t r) : IsMeasurableOn t (fun s => projInvariantsXV (r s)) := by
  have hv : Measurable fun q : Set.Icc (0 : ℝ) t × Vec3 × Vec3 => q.2.2 :=
    measurable_snd.comp measurable_snd
  have h0 := measurable_moment hr continuous_unitMaxwellian
  have h1 := fun i : Fin 3 => measurable_moment hr
    (a := fun u => u i * unitMaxwellian u) ((continuous_apply i).mul continuous_unitMaxwellian)
  have h2 := measurable_moment hr
    (a := fun u => invBasisE u * unitMaxwellian u) (continuous_invBasisE.mul continuous_unitMaxwellian)
  unfold IsMeasurableOn projInvariantsXV projInvariants
  simp only [mul_assoc (r _ _ _)]
  exact (h0.add (Finset.measurable_sum _ fun i _ =>
    (h1 i).mul ((measurable_pi_apply i).comp hv))).add
      (h2.mul (continuous_invBasisE.measurable.comp hv))

/-- The value of a measurable function at one time is measurable. -/
theorem measurable_slice {t : ℝ} {r : ℝ → Vec3 → Vec3 → ℝ} (hr : IsMeasurableOn t r)
    (s : Set.Icc (0 : ℝ) t) : Measurable (Function.uncurry (r s)) :=
  hr.comp measurable_prodMk_left

/-- The class of `r s` in `HW W` is a measurable function of `s`. -/
theorem exists_hw_curve {W : Vec3 → ℝ} (hW : Continuous W) (hpos : ∀ v, 0 < W v) {t : ℝ}
    {r : ℝ → Vec3 → Vec3 → ℝ} (hr : IsMeasurableOn t r)
    (hN : Measurable fun s : Set.Icc (0 : ℝ) t => weightedSqNorm W (r s)) :
    ∃ Φ : Set.Icc (0 : ℝ) t → HW W, StronglyMeasurable Φ ∧
      ∀ s : Set.Icc (0 : ℝ) t, weightedSqNorm W (r s) < ⊤ →
        (Φ s : Vec3 × Vec3 → ℝ) =ᵐ[phM] Function.uncurry (r s) := by
  classical
  have hS : MeasurableSet {s : Set.Icc (0 : ℝ) t | weightedSqNorm W (r s) < ⊤} :=
    measurableSet_lt hN measurable_const
  have hex : ∀ s : Set.Icc (0 : ℝ) t, ∃ u : HW W, (u : Vec3 × Vec3 → ℝ) =ᵐ[phM]
      fun p => if weightedSqNorm W (r s) < ⊤ then r s p.1 p.2 else 0 := fun s => by
    by_cases hs : weightedSqNorm W (r s) < ⊤
    · obtain ⟨u, hu⟩ := exists_hw_of_finite hW hpos (measurable_slice hr s) hs
      exact ⟨u, hu.mono fun p hp => hp.trans (ite_eq_left hs).symm⟩
    · exact ⟨0, (ae_of_phW hW hpos (Lp.coeFn_zero _ _ _)).mono fun p hp =>
        hp.trans (ite_eq_right hs).symm⟩
  choose Φ hΦ using hex
  have hF : Measurable fun q : Set.Icc (0 : ℝ) t × (Vec3 × Vec3) =>
      if weightedSqNorm W (r q.1) < ⊤ then r q.1 q.2.1 q.2.2 else 0 :=
    Measurable.ite (measurable_fst hS) hr measurable_const
  have : SigmaFinite (phaseMeasureW W) := sigmaFinite_phaseMeasureW W hW
  have : SecondCountableTopology (HW W) := secondCountable_HW W hW
  refine ⟨Φ, stronglyMeasurable_of_section hF fun s => ae_to_phW W (hΦ s), fun s hs => ?_⟩
  exact (hΦ s).mono fun p hp => hp.trans (ite_eq_left hs)

theorem c0_injective {W : Vec3 → ℝ} (hW : Continuous W) (hpos : ∀ v, 0 < W v) :
    Function.Injective (c0 hW) := fun u u' h =>
  hw1_ext_c0 hW hpos (by rw [h])

theorem weightedSqNorm_le_H1 (W : Vec3 → ℝ) (h : Vec3 → Vec3 → ℝ) :
    weightedSqNorm W h ≤ weightedH1SqNorm W h :=
  le_iInf₂ fun _ _ => le_add_of_nonneg_right zero_le

/-- The Sobolev norm of `h` is finite exactly if the class of `h` lies in the range of `c0`. -/
theorem weightedH1SqNorm_lt_top_iff {W : Vec3 → ℝ} (hW : Continuous W) (hpos : ∀ v, 0 < W v)
    {h : Vec3 → Vec3 → ℝ} (hm : Measurable (Function.uncurry h)) {u : HW W}
    (hu : (u : Vec3 × Vec3 → ℝ) =ᵐ[phM] Function.uncurry h) :
    weightedH1SqNorm W h < ⊤ ↔ u ∈ Set.range (c0 hW) := by
  constructor
  · intro hlt
    obtain ⟨w, hw⟩ := exists_hw1_of_finite hW hpos hm hlt
    exact ⟨w, HW_ext (hw.trans hu.symm)⟩
  · rintro ⟨w, rfl⟩
    rw [weightedH1SqNorm_eq hW hpos w hu]
    exact ENNReal.ofReal_lt_top

/-- The times of finite Sobolev norm form a measurable set, and on this set the class of `r s` in
`HW1 W` is a measurable function of `s`. -/
theorem exists_hw1_curve {W : Vec3 → ℝ} (hW : Continuous W) (hpos : ∀ v, 0 < W v) {t : ℝ}
    {r : ℝ → Vec3 → Vec3 → ℝ} (hr : IsMeasurableOn t r)
    (hN : Measurable fun s : Set.Icc (0 : ℝ) t => weightedSqNorm W (r s)) :
    MeasurableSet {s : Set.Icc (0 : ℝ) t | weightedH1SqNorm W (r s) < ⊤} ∧
      ∃ Ψ : Set.Icc (0 : ℝ) t → HW1 W hW, StronglyMeasurable Ψ ∧
        ∀ s : Set.Icc (0 : ℝ) t, weightedH1SqNorm W (r s) < ⊤ →
          (c0 hW (Ψ s) : Vec3 × Vec3 → ℝ) =ᵐ[phM] Function.uncurry (r s) := by
  obtain ⟨Φ, hΦm, hΦ⟩ := exists_hw_curve hW hpos hr hN
  have : CompleteSpace (HW1 W hW) := completeSpace_HW1 W hW
  have : SecondCountableTopology (HW W) := secondCountable_HW W hW
  have : SecondCountableTopology (HW1Ambient W) := secondCountable_HW1Ambient W hW
  obtain ⟨hR, Ψ, hΨm, hΨ⟩ := exists_lift (c0 hW).continuous (c0_injective hW hpos) hΦm
  have hS : MeasurableSet {s : Set.Icc (0 : ℝ) t | weightedSqNorm W (r s) < ⊤} :=
    measurableSet_lt hN measurable_const
  refine ⟨?_, Ψ, hΨm, fun s hs => ?_⟩
  · convert hS.inter hR using 1
    ext s
    constructor
    · intro hs
      have h0 := (weightedSqNorm_le_H1 W (r s)).trans_lt hs
      exact ⟨h0, (weightedH1SqNorm_lt_top_iff hW hpos (measurable_slice hr s) (hΦ s h0)).mp hs⟩
    · rintro ⟨h0, h1⟩
      exact (weightedH1SqNorm_lt_top_iff hW hpos (measurable_slice hr s) (hΦ s h0)).mpr h1
  · have h0 := (weightedSqNorm_le_H1 W (r s)).trans_lt hs
    obtain ⟨u, hu⟩ :=
      (weightedH1SqNorm_lt_top_iff hW hpos (measurable_slice hr s) (hΦ s h0)).mp hs
    rw [hΨ s u hu, hu]
    exact hΦ s h0

/-- A function on `[0, t]` that is measurable there and has a finite integral is finite almost
everywhere. -/
theorem ae_lt_top_of_curve {t : ℝ} {N : ℝ → ℝ≥0∞}
    (hN : Measurable fun s : Set.Icc (0 : ℝ) t => N s)
    (hfin : ∫⁻ s in Set.Icc (0 : ℝ) t, N s < ⊤) : ∀ᵐ s ∂(timeVol t), N s < ⊤ :=
  ae_lt_top' (aemeasurable_restrict_of_measurable_subtype measurableSet_Icc hN) hfin.ne

end TimeRepresentativesAux

open TimeRepresentativesAux

/-- The projections of a measurable function are measurable. -/
theorem isMeasurableOn_projOrthXV {t : ℝ} {r : ℝ → Vec3 → Vec3 → ℝ} (hr : IsMeasurableOn t r) :
    IsMeasurableOn t (fun s => projOrthXV (r s)) ∧
      IsMeasurableOn t (fun s => projInvariantsXV (r s)) := by
  exact ⟨hr.sub (isMeasurableOn_projInvariantsXV hr), isMeasurableOn_projInvariantsXV hr⟩

/-- Reversal of time. -/
theorem isMeasurableOn_reverse {t : ℝ} {r : ℝ → Vec3 → Vec3 → ℝ} (hr : IsMeasurableOn t r) :
    IsMeasurableOn t fun τ => r (t - τ) := by
  have h : Measurable fun q : Set.Icc (0 : ℝ) t × Vec3 × Vec3 =>
      ((⟨t - q.1, by constructor <;> linarith [q.1.2.1, q.1.2.2]⟩ : Set.Icc (0 : ℝ) t), q.2) :=
    ((measurable_const.sub (measurable_subtype_coe.comp measurable_fst)).subtype_mk).prodMk
      measurable_snd
  exact hr.comp h

variable {W : Vec3 → ℝ} (hW : Continuous W) (hpos : ∀ v, 0 < W v)

include hW in
/-- The squared weighted norm is measurable in time. -/
theorem measurable_weightedSqNorm {t : ℝ} {r : ℝ → Vec3 → Vec3 → ℝ} (hr : IsMeasurableOn t r) :
    Measurable fun s : Set.Icc (0 : ℝ) t => weightedSqNorm W (r s) := by
  have h : Measurable fun q : Set.Icc (0 : ℝ) t × (Vec3 × Vec3) =>
      ENNReal.ofReal (W q.2.2 * r q.1 q.2.1 q.2.2 ^ 2) :=
    (((hW.measurable.comp (measurable_snd.comp measurable_snd))).mul (hr.pow_const 2)).ennreal_ofReal
  exact h.lintegral_prod_right'

include hW hpos in
/-- The squared Sobolev norm is measurable in time. -/
theorem measurable_weightedH1SqNorm {t : ℝ} {r : ℝ → Vec3 → Vec3 → ℝ} (hr : IsMeasurableOn t r) :
    Measurable fun s : Set.Icc (0 : ℝ) t => weightedH1SqNorm W (r s) := by
  classical
  obtain ⟨hE, Ψ, hΨm, hΨ⟩ := exists_hw1_curve hW hpos hr (measurable_weightedSqNorm hW hr)
  have h1 : ∀ s : Set.Icc (0 : ℝ) t, weightedH1SqNorm W (r s) =
      if weightedH1SqNorm W (r s) < ⊤ then ENNReal.ofReal (‖Ψ s‖ ^ 2) else ⊤ := fun s => by
    by_cases hs : weightedH1SqNorm W (r s) < ⊤
    · rw [ite_eq_left hs]
      exact weightedH1SqNorm_eq hW hpos (Ψ s) (hΨ s hs)
    · rw [ite_eq_right hs]
      exact not_lt_top_iff.mp hs
  rw [funext h1]
  exact Measurable.ite hE (hΨm.norm.measurable.pow_const 2).ennreal_ofReal measurable_const

include hW hpos in
/-- A measurable function with an integrable squared weighted norm is an `L²` curve in `HW W`. -/
theorem exists_lp_hw_of_finite {t : ℝ} {r : ℝ → Vec3 → Vec3 → ℝ} (hr : IsMeasurableOn t r)
    (hfin : ∫⁻ s in Set.Icc (0 : ℝ) t, weightedSqNorm W (r s) < ⊤) :
    ∃ ρ : Lp (HW W) 2 (timeVol t), ∀ᵐ s ∂(timeVol t),
      ((ρ : ℝ → HW W) s : Vec3 × Vec3 → ℝ) =ᵐ[phM] Function.uncurry (r s) := by
  classical
  have hN := measurable_weightedSqNorm hW hr
  obtain ⟨Φ, hΦm, hΦ⟩ := exists_hw_curve hW hpos hr hN
  have hle : ∀ s : Set.Icc (0 : ℝ) t, ENNReal.ofReal (‖Φ s‖ ^ 2) ≤ weightedSqNorm W (r s) :=
    fun s => by
      by_cases hs : weightedSqNorm W (r s) < ⊤
      · exact (weightedSqNorm_eq hW hpos (Φ s) (hΦ s hs)).ge
      · exact le_top.trans_eq (not_lt_top_iff.mp hs).symm
  obtain ⟨ρ, hρ⟩ := exists_lp_of_curve hΦm (N := fun s => weightedSqNorm W (r s)) hle hfin
  refine ⟨ρ, ?_⟩
  filter_upwards [hρ, ae_lt_top_of_curve hN hfin, ae_restrict_mem measurableSet_Icc] with s h1 h2 h3
  rw [h1 h3]
  exact hΦ ⟨s, h3⟩ h2

include hpos in
/-- A measurable function with an integrable squared Sobolev norm is an `L²` curve in `HW1 W`. -/
theorem exists_lp_hw1_of_finite {t : ℝ} {r : ℝ → Vec3 → Vec3 → ℝ} (hr : IsMeasurableOn t r)
    (hfin : ∫⁻ s in Set.Icc (0 : ℝ) t, weightedH1SqNorm W (r s) < ⊤) :
    ∃ ρ : Lp (HW1 W hW) 2 (timeVol t), ∀ᵐ s ∂(timeVol t),
      (c0 hW ((ρ : ℝ → HW1 W hW) s) : Vec3 × Vec3 → ℝ) =ᵐ[phM] Function.uncurry (r s) := by
  classical
  have hN := measurable_weightedH1SqNorm hW hpos hr
  obtain ⟨-, Ψ, hΨm, hΨ⟩ := exists_hw1_curve hW hpos hr (measurable_weightedSqNorm hW hr)
  have hle : ∀ s : Set.Icc (0 : ℝ) t, ENNReal.ofReal (‖Ψ s‖ ^ 2) ≤ weightedH1SqNorm W (r s) :=
    fun s => by
      by_cases hs : weightedH1SqNorm W (r s) < ⊤
      · exact (weightedH1SqNorm_eq hW hpos (Ψ s) (hΨ s hs)).ge
      · exact le_top.trans_eq (not_lt_top_iff.mp hs).symm
  obtain ⟨ρ, hρ⟩ := exists_lp_of_curve hΨm (N := fun s => weightedH1SqNorm W (r s)) hle hfin
  refine ⟨ρ, ?_⟩
  filter_upwards [hρ, ae_lt_top_of_curve hN hfin, ae_restrict_mem measurableSet_Icc] with s h1 h2 h3
  rw [h1 h3]
  exact hΨ ⟨s, h3⟩ h2

include hW hpos in
/-- A continuous curve in `HW W` is given at every time by one measurable function. -/
theorem exists_measurable_rep {t : ℝ} {u : ℝ → HW W} (hu : ContinuousOn u (Set.Icc (0 : ℝ) t)) :
    ∃ h : ℝ → Vec3 → Vec3 → ℝ, IsMeasurableOn t h ∧ ∀ s ∈ Set.Icc (0 : ℝ) t,
      (u s : Vec3 × Vec3 → ℝ) =ᵐ[phM] Function.uncurry (h s) := by
  classical
  have : SecondCountableTopology (HW W) := secondCountable_HW W hW
  have hum : StronglyMeasurable fun s : Set.Icc (0 : ℝ) t => u s :=
    (continuousOn_iff_continuous_domRestrict.mp hu).stronglyMeasurable
  obtain ⟨F, hF, hFu⟩ := exists_joint_rep hum
  refine ⟨fun s x v => if hs : s ∈ Set.Icc (0 : ℝ) t then F (⟨s, hs⟩, (x, v)) else 0, ?_, ?_⟩
  · have h1 : (fun q : Set.Icc (0 : ℝ) t × Vec3 × Vec3 =>
        if hs : (q.1 : ℝ) ∈ Set.Icc (0 : ℝ) t then F (⟨q.1, hs⟩, (q.2.1, q.2.2)) else 0) = F :=
      funext fun q => dite_eq_left q.1.2
    exact (congrArg Measurable h1).mpr hF
  · intro s hs
    refine (ae_of_phW hW hpos (hFu ⟨s, hs⟩)).mono fun p hp => hp.trans ?_
    change F (⟨s, hs⟩, p) =
      if hs : s ∈ Set.Icc (0 : ℝ) t then F (⟨s, hs⟩, (p.1, p.2)) else 0
    rw [dite_eq_left hs]

end HardSphereFluctuations.Lemma62.FunctionSolutions
