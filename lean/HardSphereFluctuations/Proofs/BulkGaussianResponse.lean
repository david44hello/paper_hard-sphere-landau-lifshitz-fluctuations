-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.CoreSpaces
public import HardSphereFluctuations.Defs.AnalysisCore
public import HardSphereFluctuations.Defs.PaperInterfaces
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
import HardSphereFluctuations.Proofs.GaussianCoupling
import HardSphereFluctuations.Proofs.BulkHeatAndPath
import HardSphereFluctuations.Proofs.BulkSpectra
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace HardSphereFluctuations.Proofs

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Filter Topology Set

/-! ### Causal Ornstein-Uhlenbeck factor kernel for general `D` and `ν` -/

private lemma normSq3_nonneg_gr (x : Vec3) : 0 ≤ normSq3 x := by
  unfold normSq3 dot3
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

private lemma normSq3_eq_sum_gr (x : Vec3) : normSq3 x = ∑ i : Fin 3, (x i) ^ 2 := by
  unfold normSq3 dot3
  exact Finset.sum_congr rfl fun i _ => (sq (x i)).symm

private lemma normSq3_pos_of_ne_zero_gr {k : Vec3} (hk : k ≠ 0) : 0 < normSq3 k := by
  refine lt_of_le_of_ne (normSq3_nonneg_gr k) (Ne.symm fun h0 => hk ?_)
  rw [normSq3_eq_sum_gr, Fin.sum_univ_three] at h0
  funext i; fin_cases i <;> simp <;>
    nlinarith [sq_nonneg (k 0), sq_nonneg (k 1), sq_nonneg (k 2)]

private lemma normSq3_transverseProj_le_gr (k g : Vec3) :
    normSq3 (transverseProj k g) ≤ normSq3 g := by
  by_cases hk : normSq3 k = 0
  · unfold transverseProj
    have h0 : (fun i : Fin 3 => g i - dot3 k g / normSq3 k * k i) = g :=
      funext fun i => by simp [hk]
    rw [h0]
  · have hEq := (bulk_angular_and_wavelength_scaling_proof 1 1 k g
      zero_lt_one zero_lt_one hk).1
    have hpos : 0 < normSq3 k := lt_of_le_of_ne (normSq3_nonneg_gr k) (Ne.symm hk)
    have hsq : 0 ≤ (dot3 k g) ^ 2 / normSq3 k := div_nonneg (sq_nonneg _) hpos.le
    linarith

/-- Causal Ornstein-Uhlenbeck factor kernel, used for `D, ν, q > 0`:
`Ψ_{D,ν}(q, τ, t) = √(2 ν q) ∫_{u ∈ [0, t]} 1_{τ ≤ u} exp(-(D q (t - u) + ν q (u - τ))) du`. -/
noncomputable def causalOUKernel (D ν q τ t : ℝ) : ℝ :=
  Real.sqrt (2 * ν * q) *
    ∫ u in Set.Icc (0 : ℝ) t,
      if τ ≤ u then Real.exp (-(D * q * (t - u) + ν * q * (u - τ))) else 0

private lemma causalOUKernel_nonneg (D ν q τ t : ℝ) : 0 ≤ causalOUKernel D ν q τ t := by
  unfold causalOUKernel
  refine mul_nonneg (Real.sqrt_nonneg _) (setIntegral_nonneg measurableSet_Icc fun u _ => ?_)
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

private lemma causalOUKernel_zero (D ν q τ : ℝ) : causalOUKernel D ν q τ 0 = 0 := by
  unfold causalOUKernel
  rw [Set.Icc_self, Measure.restrict_singleton, Real.volume_singleton, zero_smul,
    integral_zero_measure, mul_zero]

lemma integral_Iic_exp_two_rate {r u v : ℝ} (hr : 0 < r) :
    IntegrableOn (fun τ : ℝ => (2 * r) * Real.exp (-(r * (u + v - 2 * τ)))) (Set.Iic (min u v)) ∧
    (∫ τ in Set.Iic (min u v), (2 * r) * Real.exp (-(r * (u + v - 2 * τ)))) =
      Real.exp (-(r * |u - v|)) := by
  set m : ℝ := min u v
  have hrew : ∀ τ : ℝ, (2 * r) * Real.exp (-(r * (u + v - 2 * τ))) =
      ((2 * r) * Real.exp (-(r * (u + v)))) * Real.exp ((2 * r) * τ) := by
    intro τ; rw [mul_assoc (2 * r), ← Real.exp_add]; congr 2; ring
  have hint_pos : IntegrableOn (fun x : ℝ => Real.exp (-(2 * r) * x)) (Set.Ioi (-m)) :=
    integrableOn_exp_mul_Ioi (by linarith) (-m)
  have hint_iio : IntegrableOn (fun τ : ℝ => Real.exp ((2 * r) * τ)) (Set.Iio m) := by
    have hcomp := hint_pos.comp_neg
    have hpre : -(Set.Ioi (-m)) = Set.Iio m := by ext x; simp
    rw [hpre] at hcomp
    refine hcomp.congr_fun (fun τ _ => ?_) measurableSet_Iio
    dsimp only; congr 1; ring
  have hint_iic : IntegrableOn (fun τ : ℝ => Real.exp ((2 * r) * τ)) (Set.Iic m) :=
    hint_iio.congr_set_ae Iio_ae_eq_Iic.symm
  have hint : IntegrableOn (fun τ : ℝ => (2 * r) * Real.exp (-(r * (u + v - 2 * τ)))) (Set.Iic m) := by
    refine (hint_iic.const_mul ((2 * r) * Real.exp (-(r * (u + v))))).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with τ _
    exact (hrew τ).symm
  refine ⟨hint, ?_⟩
  have hderiv : ∀ τ ∈ Set.Iic m,
      HasDerivAt (fun x : ℝ => Real.exp (-(r * (u + v - 2 * x))))
        ((2 * r) * Real.exp (-(r * (u + v - 2 * τ)))) τ := by
    intro τ _
    have h1 : HasDerivAt (fun x : ℝ => -(r * (u + v - 2 * x))) (2 * r) τ := by
      have ha : HasDerivAt (fun x : ℝ => u + v - 2 * x) (0 - 2 * 1) τ :=
        (hasDerivAt_const τ (u + v)).sub ((hasDerivAt_id τ).const_mul 2)
      convert (ha.const_mul r).neg using 1; ring
    convert h1.exp using 1; ring
  have htend : Tendsto (fun x : ℝ => Real.exp (-(r * (u + v - 2 * x)))) atBot (nhds 0) := by
    have hlin : Tendsto (fun x : ℝ => -(r * (u + v - 2 * x))) atBot atBot := by
      have h1 : Tendsto (fun x : ℝ => (2 * r) * x) atBot atBot :=
        Tendsto.const_mul_atBot (by positivity) tendsto_id
      have h2 := h1.atBot_add (tendsto_const_nhds (x := -(r * (u + v))))
      refine h2.congr fun x => by ring
    exact Real.tendsto_exp_atBot.comp hlin
  have hval := integral_Iic_of_hasDerivAt_of_tendsto' hderiv hint htend
  rw [sub_zero] at hval
  rw [hval]
  congr 2
  rcases le_total u v with h | h
  · rw [show m = u from min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [show m = v from min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring

lemma causalOUKernel_inner_eq_transient
    {D ν q t s : ℝ} (_hD : 0 < D) (hν : 0 < ν) (hq : 0 < q) (_ht : 0 ≤ t) (_hs : 0 ≤ s) :
    Integrable (fun τ : ℝ => causalOUKernel D ν q τ t * causalOUKernel D ν q τ s) volume ∧
    (∫ τ : ℝ, causalOUKernel D ν q τ t * causalOUKernel D ν q τ s) =
      transientExcessKernel D ν q t s := by
  let S : Set ((ℝ × ℝ) × ℝ) :=
    {x | x.1.1 ∈ Set.Icc (0 : ℝ) t ∧ x.1.2 ∈ Set.Icc (0 : ℝ) s ∧ x.2 ≤ min x.1.1 x.1.2}
  have hS_meas : MeasurableSet S := by
    have hEq : S = (((Prod.fst ∘ Prod.fst) ⁻¹' Set.Icc (0 : ℝ) t) ∩
        ((Prod.snd ∘ Prod.fst) ⁻¹' Set.Icc (0 : ℝ) s)) ∩
        {x : (ℝ × ℝ) × ℝ | x.2 ≤ min x.1.1 x.1.2} := by
      ext x; simp [S, and_assoc]
    rw [hEq]
    exact ((measurableSet_Icc.preimage (measurable_fst.comp measurable_fst)).inter
      (measurableSet_Icc.preimage (measurable_snd.comp measurable_fst))).inter
      (measurableSet_le measurable_snd
        ((measurable_fst.comp measurable_fst).min (measurable_snd.comp measurable_fst)))
  let F : (ℝ × ℝ) × ℝ → ENNReal := fun x =>
    S.indicator (fun y =>
      ENNReal.ofReal ((2 * ν * q) *
        Real.exp (-(D * q * (t - y.1.1) + ν * q * (y.1.1 - y.2))) *
        Real.exp (-(D * q * (s - y.1.2) + ν * q * (y.1.2 - y.2))))) x
  have hF_meas : Measurable F := by
    refine Measurable.indicator ?_ hS_meas
    exact ENNReal.measurable_ofReal.comp (by fun_prop : Continuous fun y : (ℝ × ℝ) × ℝ =>
      (2 * ν * q) *
        Real.exp (-(D * q * (t - y.1.1) + ν * q * (y.1.1 - y.2))) *
        Real.exp (-(D * q * (s - y.1.2) + ν * q * (y.1.2 - y.2)))).measurable
  -- Side 1: integrate τ first, then (u, u')
  have hSide1 : (∫⁻ p : ℝ × ℝ, ∫⁻ τ : ℝ, F (p, τ) ∂volume ∂(volume.prod volume)) =
      ENNReal.ofReal (transientExcessKernel D ν q t s) := by
    have hIn : ∀ p : ℝ × ℝ, (∫⁻ τ : ℝ, F (p, τ)) =
        (Set.Icc (0 : ℝ) t ×ˢ Set.Icc (0 : ℝ) s).indicator
          (fun p => ENNReal.ofReal
            (Real.exp (-(D * q * ((t - p.1) + (s - p.2)) + ν * q * |p.1 - p.2|)))) p := by
      intro p
      by_cases hp : p ∈ Set.Icc (0 : ℝ) t ×ˢ Set.Icc (0 : ℝ) s
      · rw [Set.indicator_of_mem hp]
        have hEq : (fun τ : ℝ => F (p, τ)) =
            (Set.Iic (min p.1 p.2)).indicator (fun τ =>
              ENNReal.ofReal ((2 * ν * q) *
                Real.exp (-(D * q * (t - p.1) + ν * q * (p.1 - τ))) *
                Real.exp (-(D * q * (s - p.2) + ν * q * (p.2 - τ))))) := by
          funext τ
          by_cases hτ : τ ≤ min p.1 p.2
          · dsimp only [F]
            rw [Set.indicator_of_mem (show (p, τ) ∈ S from ⟨hp.1, hp.2, hτ⟩),
              Set.indicator_of_mem (Set.mem_Iic.mpr hτ)]
          · dsimp only [F]
            rw [Set.indicator_of_notMem (fun h => hτ h.2.2),
              Set.indicator_of_notMem (by simpa using hτ)]
        rw [hEq, lintegral_indicator measurableSet_Iic]
        have hExp : ∀ τ : ℝ,
            (2 * ν * q) *
              Real.exp (-(D * q * (t - p.1) + ν * q * (p.1 - τ))) *
              Real.exp (-(D * q * (s - p.2) + ν * q * (p.2 - τ))) =
            Real.exp (-(D * q * ((t - p.1) + (s - p.2)))) *
              ((2 * (ν * q)) * Real.exp (-(ν * q * (p.1 + p.2 - 2 * τ)))) := by
          intro τ
          have h1 : Real.exp (-(D * q * (t - p.1) + ν * q * (p.1 - τ))) *
              Real.exp (-(D * q * (s - p.2) + ν * q * (p.2 - τ))) =
              Real.exp (-(D * q * ((t - p.1) + (s - p.2)))) *
                Real.exp (-(ν * q * (p.1 + p.2 - 2 * τ))) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          rw [mul_assoc (2 * ν * q), h1]; ring
        have hIic := integral_Iic_exp_two_rate (r := ν * q) (u := p.1) (v := p.2) (mul_pos hν hq)
        have hIntSc : IntegrableOn (fun τ : ℝ =>
            (2 * ν * q) *
              Real.exp (-(D * q * (t - p.1) + ν * q * (p.1 - τ))) *
              Real.exp (-(D * q * (s - p.2) + ν * q * (p.2 - τ))))
            (Set.Iic (min p.1 p.2)) := by
          refine (hIic.1.const_mul (Real.exp (-(D * q * ((t - p.1) + (s - p.2)))))).congr ?_
          filter_upwards [ae_restrict_mem measurableSet_Iic] with τ _
          exact (hExp τ).symm
        rw [← ofReal_integral_eq_lintegral_ofReal hIntSc (ae_of_all _ fun _ => by positivity)]
        congr 1
        rw [setIntegral_congr_fun measurableSet_Iic (fun τ _ => hExp τ), integral_const_mul,
          hIic.2, ← Real.exp_add]
        congr 1; ring
      · rw [Set.indicator_of_notMem hp]
        have hZero : (fun τ : ℝ => F (p, τ)) = fun _ => 0 := by
          funext τ; simp only [F, S, Set.mem_prod] at hp ⊢
          rw [Set.indicator_of_notMem]; intro h; exact hp ⟨h.1, h.2.1⟩
        rw [hZero, lintegral_zero]
    simp_rw [hIn]
    rw [lintegral_indicator (measurableSet_Icc.prod measurableSet_Icc)]
    have hProdInt : IntegrableOn (fun p : ℝ × ℝ =>
        Real.exp (-(D * q * ((t - p.1) + (s - p.2)) + ν * q * |p.1 - p.2|)))
        (Set.Icc (0 : ℝ) t ×ˢ Set.Icc (0 : ℝ) s) (volume.prod volume) :=
      (Continuous.continuousOn (by fun_prop)).integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)
    rw [← ofReal_integral_eq_lintegral_ofReal hProdInt (ae_of_all _ fun _ => (Real.exp_pos _).le)]
    congr 1
    rw [setIntegral_prod _ hProdInt]
    unfold transientExcessKernel
    have hSub : ∀ u : ℝ,
        (∫ u' in Set.Icc (0 : ℝ) s,
          Real.exp (-(D * q * ((t - u) + (s - u')) + ν * q * |u - u'|))) =
        (∫ r' in Set.Icc (0 : ℝ) s,
          Real.exp (-(D * q * ((t - u) + r') + ν * q * |(t - (t - u)) - (s - r')|))) := by
      intro u
      rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc]
      have hCh := integral_sub_left_eq_self (f := fun u' =>
        (Set.Icc (0 : ℝ) s).indicator (fun x =>
          Real.exp (-(D * q * ((t - u) + (s - x)) + ν * q * |u - x|))) u') volume s
      rw [← hCh]
      congr 1; funext r'
      by_cases hr' : r' ∈ Set.Icc (0 : ℝ) s
      · have hsr' : s - r' ∈ Set.Icc (0 : ℝ) s := ⟨by linarith [hr'.2], by linarith [hr'.1]⟩
        simp only [Set.indicator_of_mem hr', Set.indicator_of_mem hsr']
        congr 2; ring_nf
      · have hsr' : s - r' ∉ Set.Icc (0 : ℝ) s := fun h => hr' ⟨by linarith [h.2], by linarith [h.1]⟩
        simp only [Set.indicator_of_notMem hr', Set.indicator_of_notMem hsr']
    simp_rw [hSub]
    rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc]
    have hCh2 := integral_sub_left_eq_self (f := fun u =>
      (Set.Icc (0 : ℝ) t).indicator (fun x =>
        ∫ r' in Set.Icc (0 : ℝ) s,
          Real.exp (-(D * q * ((t - x) + r') + ν * q * |(t - (t - x)) - (s - r')|))) u) volume t
    rw [← hCh2]
    congr 1; funext r
    by_cases hr : r ∈ Set.Icc (0 : ℝ) t
    · have htr : t - r ∈ Set.Icc (0 : ℝ) t := ⟨by linarith [hr.2], by linarith [hr.1]⟩
      simp only [Set.indicator_of_mem hr, Set.indicator_of_mem htr]
      congr 1; funext r'; congr 2; ring_nf
    · have htr : t - r ∉ Set.Icc (0 : ℝ) t := fun h => hr ⟨by linarith [h.2], by linarith [h.1]⟩
      simp only [Set.indicator_of_notMem hr, Set.indicator_of_notMem htr]
  -- Side 2: integrate (u, u') first, then τ
  have hSide2 : (∫⁻ τ : ℝ, ∫⁻ p : ℝ × ℝ, F (p, τ) ∂(volume.prod volume) ∂volume) =
      ∫⁻ τ : ℝ, ENNReal.ofReal (causalOUKernel D ν q τ t * causalOUKernel D ν q τ s) := by
    refine lintegral_congr fun τ => ?_
    let g1 : ℝ → ℝ := fun u =>
      if τ ≤ u then Real.sqrt (2 * ν * q) * Real.exp (-(D * q * (t - u) + ν * q * (u - τ))) else 0
    let g2 : ℝ → ℝ := fun u' =>
      if τ ≤ u' then Real.sqrt (2 * ν * q) * Real.exp (-(D * q * (s - u') + ν * q * (u' - τ))) else 0
    have hFac : ∀ p : ℝ × ℝ, F (p, τ) =
        ((Set.Icc (0 : ℝ) t).indicator (fun u => ENNReal.ofReal (g1 u)) p.1) *
        ((Set.Icc (0 : ℝ) s).indicator (fun u' => ENNReal.ofReal (g2 u')) p.2) := by
      intro p
      by_cases hp1 : p.1 ∈ Set.Icc (0 : ℝ) t <;> by_cases hp2 : p.2 ∈ Set.Icc (0 : ℝ) s
      · simp only [Set.indicator_of_mem hp1, Set.indicator_of_mem hp2]
        by_cases hτ : τ ≤ min p.1 p.2
        · have h1 : τ ≤ p.1 := le_trans hτ (min_le_left _ _)
          have h2 : τ ≤ p.2 := le_trans hτ (min_le_right _ _)
          dsimp only [F, g1, g2]
          rw [Set.indicator_of_mem (show (p, τ) ∈ S from ⟨hp1, hp2, hτ⟩),
            ite_eq_left h1, ite_eq_left h2, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hsq : Real.sqrt (2 * ν * q) * Real.sqrt (2 * ν * q) = 2 * ν * q :=
            Real.mul_self_sqrt (by positivity)
          calc (2 * ν * q) *
                Real.exp (-(D * q * (t - p.1) + ν * q * (p.1 - τ))) *
                Real.exp (-(D * q * (s - p.2) + ν * q * (p.2 - τ)))
              = (Real.sqrt (2 * ν * q) * Real.sqrt (2 * ν * q)) *
                Real.exp (-(D * q * (t - p.1) + ν * q * (p.1 - τ))) *
                Real.exp (-(D * q * (s - p.2) + ν * q * (p.2 - τ))) := by rw [hsq]
            _ = _ := by ring
        · dsimp only [F, g1, g2]
          rw [Set.indicator_of_notMem (fun h => hτ h.2.2)]
          have hnot : ¬ τ ≤ p.1 ∨ ¬ τ ≤ p.2 := by
            by_contra hall; push Not at hall; exact hτ (le_min hall.1 hall.2)
          rcases hnot with h1 | h2
          · simp [ite_eq_right h1]
          · simp [ite_eq_right h2]
      · simp only [Set.indicator_of_mem hp1, Set.indicator_of_notMem hp2, mul_zero]
        dsimp only [F]; rw [Set.indicator_of_notMem]; intro h; exact hp2 h.2.1
      · simp only [Set.indicator_of_notMem hp1, Set.indicator_of_mem hp2, zero_mul]
        dsimp only [F]; rw [Set.indicator_of_notMem]; intro h; exact hp1 h.1
      · simp only [Set.indicator_of_notMem hp1, Set.indicator_of_notMem hp2, zero_mul]
        dsimp only [F]; rw [Set.indicator_of_notMem]; intro h; exact hp1 h.1
    have hg1_meas : Measurable (fun u : ℝ =>
        (Set.Icc (0 : ℝ) t).indicator (fun u => ENNReal.ofReal (g1 u)) u) := by
      refine Measurable.indicator (ENNReal.measurable_ofReal.comp ?_) measurableSet_Icc
      exact Measurable.ite (measurableSet_le measurable_const measurable_id)
        (by fun_prop : Continuous fun u : ℝ =>
          Real.sqrt (2 * ν * q) * Real.exp (-(D * q * (t - u) + ν * q * (u - τ)))).measurable
        measurable_const
    have hg2_meas : Measurable (fun u' : ℝ =>
        (Set.Icc (0 : ℝ) s).indicator (fun u' => ENNReal.ofReal (g2 u')) u') := by
      refine Measurable.indicator (ENNReal.measurable_ofReal.comp ?_) measurableSet_Icc
      exact Measurable.ite (measurableSet_le measurable_const measurable_id)
        (by fun_prop : Continuous fun u' : ℝ =>
          Real.sqrt (2 * ν * q) * Real.exp (-(D * q * (s - u') + ν * q * (u' - τ)))).measurable
        measurable_const
    simp_rw [hFac]
    rw [lintegral_prod_mul hg1_meas.aemeasurable hg2_meas.aemeasurable,
      lintegral_indicator measurableSet_Icc, lintegral_indicator measurableSet_Icc]
    have hg1_int : IntegrableOn g1 (Set.Icc (0 : ℝ) t) volume := by
      have hC : IntegrableOn (fun u : ℝ =>
          Real.sqrt (2 * ν * q) * Real.exp (-(D * q * (t - u) + ν * q * (u - τ))))
          (Set.Icc (0 : ℝ) t) volume :=
        (Continuous.continuousOn (by fun_prop)).integrableOn_compact isCompact_Icc
      refine hC.mono' ?_ (ae_of_all _ fun u => ?_)
      · exact (Measurable.ite (measurableSet_le measurable_const measurable_id)
          (by fun_prop : Continuous fun u : ℝ =>
            Real.sqrt (2 * ν * q) * Real.exp (-(D * q * (t - u) + ν * q * (u - τ)))).measurable
          measurable_const).aestronglyMeasurable
      · dsimp only [g1]
        split_ifs
        · rw [Real.norm_of_nonneg (by positivity)]
        · rw [norm_zero]; positivity
    have hg2_int : IntegrableOn g2 (Set.Icc (0 : ℝ) s) volume := by
      have hC : IntegrableOn (fun u' : ℝ =>
          Real.sqrt (2 * ν * q) * Real.exp (-(D * q * (s - u') + ν * q * (u' - τ))))
          (Set.Icc (0 : ℝ) s) volume :=
        (Continuous.continuousOn (by fun_prop)).integrableOn_compact isCompact_Icc
      refine hC.mono' ?_ (ae_of_all _ fun u' => ?_)
      · exact (Measurable.ite (measurableSet_le measurable_const measurable_id)
          (by fun_prop : Continuous fun u' : ℝ =>
            Real.sqrt (2 * ν * q) * Real.exp (-(D * q * (s - u') + ν * q * (u' - τ)))).measurable
          measurable_const).aestronglyMeasurable
      · dsimp only [g2]
        split_ifs
        · rw [Real.norm_of_nonneg (by positivity)]
        · rw [norm_zero]; positivity
    have hg1_nn : ∀ u : ℝ, 0 ≤ g1 u := fun u => by dsimp [g1]; split_ifs <;> positivity
    have hg2_nn : ∀ u' : ℝ, 0 ≤ g2 u' := fun u' => by dsimp [g2]; split_ifs <;> positivity
    rw [← ofReal_integral_eq_lintegral_ofReal hg1_int (ae_of_all _ hg1_nn),
      ← ofReal_integral_eq_lintegral_ofReal hg2_int (ae_of_all _ hg2_nn),
      ← ENNReal.ofReal_mul (integral_nonneg hg1_nn)]
    congr 1
    have hEq1 : (∫ u in Set.Icc (0 : ℝ) t, g1 u) = causalOUKernel D ν q τ t := by
      unfold causalOUKernel
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Icc fun u _ => ?_
      dsimp [g1]; split_ifs <;> ring
    have hEq2 : (∫ u' in Set.Icc (0 : ℝ) s, g2 u') = causalOUKernel D ν q τ s := by
      unfold causalOUKernel
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Icc fun u' _ => ?_
      dsimp [g2]; split_ifs <;> ring
    rw [hEq1, hEq2]
  have hTonelli : (∫⁻ τ : ℝ, ENNReal.ofReal (causalOUKernel D ν q τ t * causalOUKernel D ν q τ s)) =
      ENNReal.ofReal (transientExcessKernel D ν q t s) := by
    rw [← hSide2, ← hSide1, ← lintegral_prod F hF_meas.aemeasurable,
      lintegral_prod_symm F hF_meas.aemeasurable]
  have hMeas1 : StronglyMeasurable (fun τ : ℝ => causalOUKernel D ν q τ t) := by
    unfold causalOUKernel
    refine StronglyMeasurable.const_mul ?_ _
    have hJoint : StronglyMeasurable (fun p : ℝ × ℝ =>
        if p.1 ≤ p.2 then Real.exp (-(D * q * (t - p.2) + ν * q * (p.2 - p.1))) else 0) :=
      (Measurable.ite (measurableSet_le measurable_fst measurable_snd)
        (by fun_prop : Continuous fun p : ℝ × ℝ =>
          Real.exp (-(D * q * (t - p.2) + ν * q * (p.2 - p.1)))).measurable
        measurable_const).stronglyMeasurable
    exact hJoint.integral_prod_right
  have hMeas2 : StronglyMeasurable (fun τ : ℝ => causalOUKernel D ν q τ s) := by
    unfold causalOUKernel
    refine StronglyMeasurable.const_mul ?_ _
    have hJoint : StronglyMeasurable (fun p : ℝ × ℝ =>
        if p.1 ≤ p.2 then Real.exp (-(D * q * (s - p.2) + ν * q * (p.2 - p.1))) else 0) :=
      (Measurable.ite (measurableSet_le measurable_fst measurable_snd)
        (by fun_prop : Continuous fun p : ℝ × ℝ =>
          Real.exp (-(D * q * (s - p.2) + ν * q * (p.2 - p.1)))).measurable
        measurable_const).stronglyMeasurable
    exact hJoint.integral_prod_right
  have hInt : Integrable (fun τ : ℝ => causalOUKernel D ν q τ t * causalOUKernel D ν q τ s) volume := by
    refine ⟨(hMeas1.mul hMeas2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun τ =>
        mul_nonneg (causalOUKernel_nonneg D ν q τ t) (causalOUKernel_nonneg D ν q τ s)),
      hTonelli]
    exact ENNReal.ofReal_lt_top
  refine ⟨hInt, ?_⟩
  have hEqENN := ofReal_integral_eq_lintegral_ofReal hInt
    (ae_of_all _ fun τ => mul_nonneg (causalOUKernel_nonneg D ν q τ t) (causalOUKernel_nonneg D ν q τ s))
  rw [hTonelli] at hEqENN
  have hLHS_nn : 0 ≤ ∫ τ : ℝ, causalOUKernel D ν q τ t * causalOUKernel D ν q τ s :=
    integral_nonneg fun τ => mul_nonneg (causalOUKernel_nonneg D ν q τ t) (causalOUKernel_nonneg D ν q τ s)
  have hRHS_nn : 0 ≤ transientExcessKernel D ν q t s := by
    unfold transientExcessKernel
    exact setIntegral_nonneg measurableSet_Icc fun _ _ =>
      setIntegral_nonneg measurableSet_Icc fun _ _ => (Real.exp_pos _).le
  exact (ENNReal.ofReal_eq_ofReal_iff hLHS_nn hRHS_nn).mp hEqENN

/-- Increment of `causalOUKernel` for `0 ≤ s ≤ t` and every real `τ`:
`Ψ(q, τ, t) - Ψ(q, τ, s) = Ψ(q, τ - s, t - s) - (1 - exp(-D q (t - s))) Ψ(q, τ, s)`. -/
private lemma causalOUKernel_sub_eq
    (D ν q τ : ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    causalOUKernel D ν q τ t - causalOUKernel D ν q τ s =
      causalOUKernel D ν q (τ - s) (t - s) -
        (1 - Real.exp (-(D * q * (t - s)))) * causalOUKernel D ν q τ s := by
  let f : ℝ → ℝ := fun u =>
    if τ ≤ u then Real.exp (-(D * q * (t - u) + ν * q * (u - τ))) else 0
  have hf_int : ∀ a b : ℝ, IntegrableOn f (Set.Icc a b) volume := fun a b => by
    have hC : IntegrableOn (fun u : ℝ => Real.exp (-(D * q * (t - u) + ν * q * (u - τ))))
        (Set.Icc a b) volume :=
      (Continuous.continuousOn (by fun_prop)).integrableOn_compact isCompact_Icc
    refine hC.mono' ?_ (ae_of_all _ fun u => ?_)
    · exact (Measurable.ite (measurableSet_le measurable_const measurable_id)
        (by fun_prop : Continuous fun u : ℝ =>
          Real.exp (-(D * q * (t - u) + ν * q * (u - τ)))).measurable
        measurable_const).aestronglyMeasurable
    · dsimp [f]; split_ifs
      · rw [abs_of_nonneg (Real.exp_pos _).le]
      · rw [abs_zero]; exact (Real.exp_pos _).le
  have hUnion : Set.Icc (0 : ℝ) t = Set.Icc (0 : ℝ) s ∪ Set.Ioc s t :=
    (Set.Icc_union_Ioc_eq_Icc hs hst).symm
  have hDisj : Disjoint (Set.Icc (0 : ℝ) s) (Set.Ioc s t) :=
    Set.disjoint_left.mpr fun x h1 h2 => not_lt_of_ge h1.2 h2.1
  have hIoc_eq : (∫ u in Set.Ioc s t, f u) = ∫ u in Set.Icc s t, f u :=
    setIntegral_congr_set Ioc_ae_eq_Icc
  have hSplit : (∫ u in Set.Icc (0 : ℝ) t, f u) =
      (∫ u in Set.Icc (0 : ℝ) s, f u) + (∫ u in Set.Icc s t, f u) := by
    rw [hUnion, setIntegral_union hDisj measurableSet_Ioc (hf_int 0 s)
      ((hf_int s t).mono_set Set.Ioc_subset_Icc_self), hIoc_eq]
  have hPart1 : (∫ u in Set.Icc (0 : ℝ) s, f u) =
      Real.exp (-(D * q * (t - s))) *
        ∫ u in Set.Icc (0 : ℝ) s,
          if τ ≤ u then Real.exp (-(D * q * (s - u) + ν * q * (u - τ))) else 0 := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun u _ => ?_
    dsimp [f]
    split_ifs
    · rw [← Real.exp_add]; congr 1; ring
    · ring
  have hPart2 : (∫ u in Set.Icc s t, f u) =
      ∫ w in Set.Icc (0 : ℝ) (t - s),
        if τ - s ≤ w then Real.exp (-(D * q * ((t - s) - w) + ν * q * (w - (τ - s)))) else 0 := by
    rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc]
    have hCh := integral_add_right_eq_self (μ := volume) (fun w => (Set.Icc s t).indicator f w) s
    rw [← hCh]
    congr 1; funext w
    by_cases hw : w ∈ Set.Icc (0 : ℝ) (t - s)
    · have hsw : w + s ∈ Set.Icc s t := ⟨by linarith [hw.1], by linarith [hw.2]⟩
      simp only [Set.indicator_of_mem hw, Set.indicator_of_mem hsw, f]
      by_cases hτ : τ ≤ w + s
      · have hτ' : τ - s ≤ w := by linarith
        rw [ite_eq_left hτ, ite_eq_left hτ']; congr 1; ring
      · have hτ' : ¬ τ - s ≤ w := by linarith
        rw [ite_eq_right hτ, ite_eq_right hτ']
    · have hsw : w + s ∉ Set.Icc s t := fun h => hw ⟨by linarith [h.1], by linarith [h.2]⟩
      simp only [Set.indicator_of_notMem hw, Set.indicator_of_notMem hsw]
  unfold causalOUKernel
  change Real.sqrt (2 * ν * q) * (∫ u in Set.Icc (0 : ℝ) t, f u) - _ = _
  rw [hSplit, hPart1, hPart2]
  ring

/-! ### The feature function in `L²(ℝ³ × ℝ)`, and a bound of order `|t - s|^{1/2}` for its squared increments -/

/-- The feature function `Φ(t)(k, τ) = (2π)^{-3/2} |P_k g| Ψ_{D,ν}(|k|², τ, t)` on `ℝ³ × ℝ`, set to zero for `k = 0`. -/
noncomputable def bulkFeatureFn (D ν : ℝ) (g : Vec3) (t : ℝ) (p : Vec3 × ℝ) : ℝ :=
  if p.1 = 0 then 0
  else (2 * Real.pi) ^ (-((3 : ℝ) / 2)) * norm3 (transverseProj p.1 g) *
    causalOUKernel D ν (normSq3 p.1) p.2 t

lemma bulkFeatureFn_aestronglyMeasurable (D ν : ℝ) (g : Vec3) (t : ℝ) :
    AEStronglyMeasurable (bulkFeatureFn D ν g t) (volume.prod volume) := by
  have hnorm : Measurable (fun k : Vec3 => normSq3 k) := by
    unfold normSq3 dot3; simp only [Fin.sum_univ_three]; fun_prop
  have hdot : Measurable (fun k : Vec3 => dot3 k g) := by
    unfold dot3; simp only [Fin.sum_univ_three]; fun_prop
  have hproj : Measurable (fun k : Vec3 => transverseProj k g) := by
    rw [measurable_pi_iff]; intro i; unfold transverseProj
    exact measurable_const.sub ((hdot.div hnorm).mul (measurable_pi_apply i))
  have hOU : StronglyMeasurable (fun p : Vec3 × ℝ => causalOUKernel D ν (normSq3 p.1) p.2 t) := by
    unfold causalOUKernel
    have hSq : StronglyMeasurable (fun p : Vec3 × ℝ => Real.sqrt (2 * ν * normSq3 p.1)) :=
      (Real.continuous_sqrt.measurable.comp (measurable_const.mul (hnorm.comp measurable_fst))).stronglyMeasurable
    have hJoint : StronglyMeasurable (fun q : (Vec3 × ℝ) × ℝ =>
        if q.1.2 ≤ q.2 then
          Real.exp (-(D * normSq3 q.1.1 * (t - q.2) + ν * normSq3 q.1.1 * (q.2 - q.1.2)))
        else 0) :=
      (Measurable.ite (measurableSet_le (measurable_snd.comp measurable_fst) measurable_snd)
        (Real.continuous_exp.measurable.comp
          ((((measurable_const.mul (hnorm.comp (measurable_fst.comp measurable_fst))).mul
              (measurable_const.sub measurable_snd)).add
            ((measurable_const.mul (hnorm.comp (measurable_fst.comp measurable_fst))).mul
              (measurable_snd.sub (measurable_snd.comp measurable_fst)))).neg))
        measurable_const).stronglyMeasurable
    exact hSq.mul hJoint.integral_prod_right
  have hBase : StronglyMeasurable (fun p : Vec3 × ℝ =>
      (2 * Real.pi) ^ (-((3 : ℝ) / 2)) * norm3 (transverseProj p.1 g) *
        causalOUKernel D ν (normSq3 p.1) p.2 t) :=
    ((measurable_const.mul (Real.continuous_sqrt.measurable.comp
      (hnorm.comp (hproj.comp measurable_fst)))).stronglyMeasurable).mul hOU
  have hMeasSet : MeasurableSet {p : Vec3 × ℝ | p.1 = 0} :=
    measurableSet_eq_fun measurable_fst measurable_const
  exact (Measurable.ite hMeasSet measurable_const hBase.measurable).aestronglyMeasurable

lemma bulkFeatureFn_mul_integral
    {D ν : ℝ} {g : Vec3} (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    Integrable (fun p : Vec3 × ℝ => bulkFeatureFn D ν g t p * bulkFeatureFn D ν g s p)
      (volume.prod volume) ∧
    (∫ p : Vec3 × ℝ, bulkFeatureFn D ν g t p * bulkFeatureFn D ν g s p ∂(volume.prod volume)) =
      bulkTwoTimeCov D ν g t s := by
  have hSpecInt : Integrable (fun k : Vec3 => transientExcessSpectrum D ν k g t s) volume :=
    ((bulk_two_time_parabolic_covariance_scaling_proof D ν g hD hν hg).1 t s ht hs).1
  have hAE_ne : ∀ᵐ k : Vec3 ∂volume, k ≠ 0 := by rw [ae_iff]; simp
  have hPow2 : ((2 * Real.pi) ^ (-((3 : ℝ) / 2))) ^ 2 = (2 * Real.pi) ^ (-(3 : ℝ)) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; congr 1; norm_num
  have hProdRewrite : ∀ (k : Vec3) (τ : ℝ), k ≠ 0 →
      bulkFeatureFn D ν g t (k, τ) * bulkFeatureFn D ν g s (k, τ) =
        ((2 * Real.pi) ^ (-(3 : ℝ)) * normSq3 (transverseProj k g)) *
          (causalOUKernel D ν (normSq3 k) τ t * causalOUKernel D ν (normSq3 k) τ s) := by
    intro k τ hk
    unfold bulkFeatureFn
    simp only [ite_eq_right hk]
    have hns : (norm3 (transverseProj k g)) ^ 2 = normSq3 (transverseProj k g) :=
      Real.sq_sqrt (normSq3_nonneg_gr _)
    calc (2 * Real.pi) ^ (-((3 : ℝ) / 2)) * norm3 (transverseProj k g) *
            causalOUKernel D ν (normSq3 k) τ t *
          ((2 * Real.pi) ^ (-((3 : ℝ) / 2)) * norm3 (transverseProj k g) *
            causalOUKernel D ν (normSq3 k) τ s)
        = ((2 * Real.pi) ^ (-((3 : ℝ) / 2))) ^ 2 * (norm3 (transverseProj k g)) ^ 2 *
            (causalOUKernel D ν (normSq3 k) τ t * causalOUKernel D ν (normSq3 k) τ s) := by ring
      _ = _ := by rw [hPow2, hns]
  have hMeas : AEStronglyMeasurable
      (fun p : Vec3 × ℝ => bulkFeatureFn D ν g t p * bulkFeatureFn D ν g s p)
      (volume.prod volume) :=
    (bulkFeatureFn_aestronglyMeasurable D ν g t).mul (bulkFeatureFn_aestronglyMeasurable D ν g s)
  have hInt : Integrable
      (fun p : Vec3 × ℝ => bulkFeatureFn D ν g t p * bulkFeatureFn D ν g s p)
      (volume.prod volume) := by
    rw [integrable_prod_iff hMeas]
    refine ⟨?_, ?_⟩
    · filter_upwards [hAE_ne] with k hk
      have hOU := (causalOUKernel_inner_eq_transient hD hν (normSq3_pos_of_ne_zero_gr hk) ht hs).1
      have heq : (fun τ : ℝ => bulkFeatureFn D ν g t (k, τ) * bulkFeatureFn D ν g s (k, τ)) =
          fun τ => ((2 * Real.pi) ^ (-(3 : ℝ)) * normSq3 (transverseProj k g)) *
            (causalOUKernel D ν (normSq3 k) τ t * causalOUKernel D ν (normSq3 k) τ s) :=
        funext fun τ => hProdRewrite k τ hk
      rw [heq]; exact hOU.const_mul _
    · refine (hSpecInt.const_mul ((2 * Real.pi) ^ (-(3 : ℝ)))).congr ?_
      filter_upwards [hAE_ne] with k hk
      have hOU := causalOUKernel_inner_eq_transient hD hν (normSq3_pos_of_ne_zero_gr hk) ht hs
      have heq : (fun τ : ℝ => ‖bulkFeatureFn D ν g t (k, τ) * bulkFeatureFn D ν g s (k, τ)‖) =
          fun τ => ((2 * Real.pi) ^ (-(3 : ℝ)) * normSq3 (transverseProj k g)) *
            (causalOUKernel D ν (normSq3 k) τ t * causalOUKernel D ν (normSq3 k) τ s) := by
        funext τ
        rw [hProdRewrite k τ hk, Real.norm_of_nonneg (mul_nonneg
          (mul_nonneg (by positivity) (normSq3_nonneg_gr _))
          (mul_nonneg (causalOUKernel_nonneg _ _ _ _ _) (causalOUKernel_nonneg _ _ _ _ _)))]
      rw [heq, integral_const_mul, hOU.2]
      unfold transientExcessSpectrum; ring
  refine ⟨hInt, ?_⟩
  rw [MeasureTheory.integral_prod _ hInt]
  unfold bulkTwoTimeCov integral3D
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hAE_ne] with k hk
  have hOU := causalOUKernel_inner_eq_transient hD hν (normSq3_pos_of_ne_zero_gr hk) ht hs
  have heq : (fun τ : ℝ => bulkFeatureFn D ν g t (k, τ) * bulkFeatureFn D ν g s (k, τ)) =
      fun τ => ((2 * Real.pi) ^ (-(3 : ℝ)) * normSq3 (transverseProj k g)) *
        (causalOUKernel D ν (normSq3 k) τ t * causalOUKernel D ν (normSq3 k) τ s) :=
    funext fun τ => hProdRewrite k τ hk
  rw [heq, integral_const_mul, hOU.2]
  unfold transientExcessSpectrum; ring

lemma bulkFeatureFn_memLp
    {D ν : ℝ} {g : Vec3} (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0)
    {t : ℝ} (ht : 0 ≤ t) :
    MemLp (bulkFeatureFn D ν g t) 2 (volume.prod volume) := by
  rw [memLp_two_iff_integrable_sq (bulkFeatureFn_aestronglyMeasurable D ν g t)]
  simpa [sq] using (bulkFeatureFn_mul_integral hD hν hg ht ht).1

noncomputable def bulkFeatureL2
    (D ν : ℝ) (g : Vec3) (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0)
    (t : ℝ) : Lp ℝ 2 ((volume : Measure Vec3).prod (volume : Measure ℝ)) :=
  if ht : 0 ≤ t then (bulkFeatureFn_memLp hD hν hg ht).toLp (bulkFeatureFn D ν g t)
  else 0

lemma bulkFeatureL2_inner
    {D ν : ℝ} {g : Vec3} (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    inner ℝ (bulkFeatureL2 D ν g hD hν hg t) (bulkFeatureL2 D ν g hD hν hg s) =
      bulkTwoTimeCov D ν g t s := by
  unfold bulkFeatureL2
  rw [dite_eq_left ht, dite_eq_left hs, L2.inner_def]
  have hAe : (fun p : Vec3 × ℝ =>
      inner ℝ ((bulkFeatureFn_memLp hD hν hg ht).toLp (bulkFeatureFn D ν g t) p)
        ((bulkFeatureFn_memLp hD hν hg hs).toLp (bulkFeatureFn D ν g s) p)) =ᵐ[volume.prod volume]
      (fun p => bulkFeatureFn D ν g t p * bulkFeatureFn D ν g s p) := by
    filter_upwards [(bulkFeatureFn_memLp hD hν hg ht).coeFn_toLp,
      (bulkFeatureFn_memLp hD hν hg hs).coeFn_toLp] with p hp1 hp2
    rw [hp1, hp2, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [integral_congr_ae hAe]
  exact (bulkFeatureFn_mul_integral hD hν hg ht hs).2

/-- `(1 + u²)^{-2/3}` is integrable on `ℝ`. With the inequality of the arithmetic and geometric means this gives integrability of
`(1 + |ξ|²)^{-2}` on `ℝ³`. -/
private lemma integrable_one_add_sq_rpow_neg_two_thirds :
    Integrable (fun u : ℝ => (1 + u ^ 2) ^ (-((2 : ℝ) / 3))) volume := by
  have hIoi : IntegrableOn (fun u : ℝ => u ^ (-((4 : ℝ) / 3))) (Set.Ioi (1 : ℝ)) volume :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
  have hCont : Continuous (fun u : ℝ => (1 + u ^ 2) ^ (-((2 : ℝ) / 3))) :=
    Continuous.rpow_const (continuous_const.add (continuous_pow 2)) fun u => Or.inl (by positivity)
  have hPos : IntegrableOn (fun u : ℝ => (1 + u ^ 2) ^ (-((2 : ℝ) / 3))) (Set.Ici (0 : ℝ)) volume := by
    have hUnion : Set.Ici (0 : ℝ) = Set.Icc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) :=
      (Set.Icc_union_Ioi_eq_Ici zero_le_one).symm
    rw [hUnion]
    refine IntegrableOn.union ?_ ?_
    · exact hCont.continuousOn.integrableOn_compact isCompact_Icc
    · refine hIoi.mono' hCont.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu_pos : 0 < u := lt_trans zero_lt_one hu
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      have hle : u ^ 2 ≤ 1 + u ^ 2 := by linarith
      have hr : (1 + u ^ 2) ^ (-((2 : ℝ) / 3)) ≤ (u ^ 2) ^ (-((2 : ℝ) / 3)) :=
        Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hu_pos) hle (by norm_num)
      have heq : (u ^ 2) ^ (-((2 : ℝ) / 3)) = u ^ (-((4 : ℝ) / 3)) := by
        rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu_pos.le]; congr 1; norm_num
      rwa [heq] at hr
  have hNeg : IntegrableOn (fun u : ℝ => (1 + u ^ 2) ^ (-((2 : ℝ) / 3))) (Set.Iic (0 : ℝ)) volume := by
    have hcomp := hPos.comp_neg
    have hpre : -(Set.Ici (0 : ℝ)) = Set.Iic (0 : ℝ) := by ext x; simp
    rw [hpre] at hcomp
    refine hcomp.congr_fun (fun u _ => ?_) measurableSet_Iic
    simp
  have hAll : (Set.univ : Set ℝ) = Set.Iic (0 : ℝ) ∪ Set.Ici (0 : ℝ) := by
    ext x; simp
  rw [← integrableOn_univ, hAll]
  exact hNeg.union hPos

private lemma integrable_inv_one_add_normSq3_sq :
    Integrable (fun ξ : Vec3 => (1 + normSq3 ξ) ^ (-(2 : ℝ))) volume := by
  have hProd : Integrable
      (fun ξ : Vec3 => ∏ i : Fin 3, (1 + (ξ i) ^ 2) ^ (-((2 : ℝ) / 3))) volume :=
    Integrable.fintype_prod
      (f := fun (_ : Fin 3) (u : ℝ) => (1 + u ^ 2) ^ (-((2 : ℝ) / 3)))
      (fun _ => integrable_one_add_sq_rpow_neg_two_thirds)
  refine hProd.mono' ?_ (ae_of_all _ fun ξ => ?_)
  · exact (Continuous.rpow_const (continuous_const.add (by
      unfold normSq3 dot3; simp only [Fin.sum_univ_three]; fun_prop))
      (fun x => Or.inl (by change (1 : ℝ) + normSq3 x ≠ 0; linarith [normSq3_nonneg_gr x]))).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [normSq3_nonneg_gr ξ]) _)]
    -- AM-GM: (1+x₀²)(1+x₁²)(1+x₂²) ≤ (1 + |ξ|²)³, then raise to -(2/3)
    set a := 1 + (ξ 0) ^ 2
    set b := 1 + (ξ 1) ^ 2
    set c := 1 + (ξ 2) ^ 2
    have ha : 0 < a := by positivity
    have hb : 0 < b := by positivity
    have hc : 0 < c := by positivity
    have hsum : a + b + c = 3 + normSq3 ξ := by
      rw [normSq3_eq_sum_gr, Fin.sum_univ_three]; dsimp [a, b, c]; ring
    have hAMGM : a * b * c ≤ (1 + normSq3 ξ) ^ 3 := by
      -- 27 a b c ≤ (a + b + c)³ ≤ (3 (1 + |ξ|²))³ = 27 (1 + |ξ|²)³
      have h1 : 27 * (a * b * c) ≤ (a + b + c) ^ 3 := by
        have hs1 : 0 ≤ (a - b) ^ 2 * (a + b + 4 * c) := by positivity
        have hs2 : 0 ≤ (b - c) ^ 2 * (b + c + 4 * a) := by positivity
        have hs3 : 0 ≤ (c - a) ^ 2 * (c + a + 4 * b) := by positivity
        nlinarith
      have h2 : a + b + c ≤ 3 * (1 + normSq3 ξ) := by
        rw [hsum]; linarith [normSq3_nonneg_gr ξ]
      have h3 : (a + b + c) ^ 3 ≤ (3 * (1 + normSq3 ξ)) ^ 3 :=
        pow_le_pow_left₀ (by positivity) h2 3
      nlinarith
    have hr := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < a * b * c) hAMGM
      (by norm_num : (-((2 : ℝ) / 3)) ≤ 0)
    have hL : ((1 + normSq3 ξ) ^ 3) ^ (-((2 : ℝ) / 3)) = (1 + normSq3 ξ) ^ (-(2 : ℝ)) := by
      rw [← Real.rpow_natCast (1 + normSq3 ξ) 3,
        ← Real.rpow_mul (by linarith [normSq3_nonneg_gr ξ])]
      congr 1; norm_num
    have hR : (a * b * c) ^ (-((2 : ℝ) / 3)) =
        ∏ i : Fin 3, (1 + (ξ i) ^ 2) ^ (-((2 : ℝ) / 3)) := by
      rw [Fin.prod_univ_three, Real.mul_rpow (by positivity) hc.le,
        Real.mul_rpow ha.le hb.le]
    rwa [hL, hR] at hr

private lemma integrable_one_sub_exp_div_normSq3_sq {D : ℝ} (hD : 0 < D) :
    Integrable (fun ξ : Vec3 => (1 - Real.exp (-(D * normSq3 ξ))) ^ 2 / (normSq3 ξ) ^ 2) volume := by
  have hDom : Integrable
      (fun ξ : Vec3 => (4 * (D ^ 2 + 1)) * (1 + normSq3 ξ) ^ (-(2 : ℝ))) volume :=
    integrable_inv_one_add_normSq3_sq.const_mul _
  refine hDom.mono' ?_ (ae_of_all _ fun ξ => ?_)
  · have hnorm : Measurable (fun k : Vec3 => normSq3 k) := by
      unfold normSq3 dot3; simp only [Fin.sum_univ_three]; fun_prop
    exact (((measurable_const.sub (Real.continuous_exp.measurable.comp
      (measurable_const.mul hnorm).neg)).pow_const 2).div (hnorm.pow_const 2)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))]
    have hq : 0 ≤ normSq3 ξ := normSq3_nonneg_gr ξ
    have h1 : 0 ≤ 1 - Real.exp (-(D * normSq3 ξ)) := by
      have := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hD.le hq))
      linarith
    have h2 : 1 - Real.exp (-(D * normSq3 ξ)) ≤ D * normSq3 ξ := by
      have := Real.add_one_le_exp (-(D * normSq3 ξ))
      linarith
    have h3 : 1 - Real.exp (-(D * normSq3 ξ)) ≤ 1 := by
      linarith [Real.exp_pos (-(D * normSq3 ξ))]
    by_cases hle : normSq3 ξ ≤ 1
    · have h4 : (1 - Real.exp (-(D * normSq3 ξ))) ^ 2 / (normSq3 ξ) ^ 2 ≤ D ^ 2 := by
        by_cases hq0 : normSq3 ξ = 0
        · simp [hq0]; positivity
        · rw [div_le_iff₀ (sq_pos_of_ne_zero hq0)]
          have hsq : (1 - Real.exp (-(D * normSq3 ξ))) ^ 2 ≤ (D * normSq3 ξ) ^ 2 :=
            pow_le_pow_left₀ h1 h2 2
          linarith [show (D * normSq3 ξ) ^ 2 = D ^ 2 * (normSq3 ξ) ^ 2 by ring]
      have h5 : (1 / 4 : ℝ) ≤ (1 + normSq3 ξ) ^ (-(2 : ℝ)) := by
        have h12 : 1 + normSq3 ξ ≤ 2 := by linarith
        have hr := Real.rpow_le_rpow_of_nonpos (by linarith : (0 : ℝ) < 1 + normSq3 ξ) h12
          (by norm_num : (-(2 : ℝ)) ≤ 0)
        calc (1 / 4 : ℝ) = (2 : ℝ) ^ (-(2 : ℝ)) := by norm_num
          _ ≤ (1 + normSq3 ξ) ^ (-(2 : ℝ)) := hr
      nlinarith [sq_nonneg D]
    · push Not at hle
      have hq_pos : 0 < normSq3 ξ := lt_trans zero_lt_one hle
      have h4 : (1 - Real.exp (-(D * normSq3 ξ))) ^ 2 / (normSq3 ξ) ^ 2 ≤
          1 / (normSq3 ξ) ^ 2 := by
        gcongr; nlinarith
      have h5 : 1 + normSq3 ξ ≤ 2 * normSq3 ξ := by linarith
      have h6 : 1 / (normSq3 ξ) ^ 2 ≤ 4 * (1 + normSq3 ξ) ^ (-(2 : ℝ)) := by
        rw [Real.rpow_neg (by linarith), Real.rpow_two, div_le_iff₀ (sq_pos_of_pos hq_pos),
          mul_assoc, ← div_eq_inv_mul, mul_div_assoc', le_div_iff₀ (sq_pos_of_pos (by linarith : (0 : ℝ) < 1 + normSq3 ξ))]
        nlinarith
      have h7 : 4 * (1 + normSq3 ξ) ^ (-(2 : ℝ)) ≤
          4 * (D ^ 2 + 1) * (1 + normSq3 ξ) ^ (-(2 : ℝ)) := by
        have hnn : 0 ≤ (1 + normSq3 ξ) ^ (-(2 : ℝ)) := Real.rpow_nonneg (by linarith) _
        nlinarith [sq_nonneg D]
      linarith

/-- The squared increments of `bulkFeatureL2 D ν g` on `[0, ∞)` are at most `C √|t - s|`. -/
lemma bulkFeatureL2_increment_bound
    {D ν : ℝ} {g : Vec3} (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0) :
    ∃ C_inc : ℝ, 0 < C_inc ∧ ∀ t s : ℝ, 0 ≤ t → 0 ≤ s →
      ‖bulkFeatureL2 D ν g hD hν hg t - bulkFeatureL2 D ν g hD hν hg s‖ ^ 2 ≤
        C_inc * Real.sqrt |t - s| := by
  set I_inc : ℝ := ∫ ξ : Vec3, (1 - Real.exp (-(D * normSq3 ξ))) ^ 2 / (normSq3 ξ) ^ 2
  have hI_int := integrable_one_sub_exp_div_normSq3_sq hD
  have hI_nn : 0 ≤ I_inc := integral_nonneg fun _ => div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hCg_pos : 0 < bulkVarianceConstant D ν g :=
    (bulk_variance_constant_pos_and_finite_proof D ν g hD hν hg).2
  set C_inc : ℝ := 2 * bulkVarianceConstant D ν g +
    2 * (2 * Real.pi) ^ (-(3 : ℝ)) * (normSq3 g / (D * (D + ν))) * I_inc
  have hC_pos : 0 < C_inc := by
    have h2 : 0 ≤ 2 * (2 * Real.pi) ^ (-(3 : ℝ)) * (normSq3 g / (D * (D + ν))) * I_inc :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity))
        (div_nonneg (normSq3_nonneg_gr g) (by positivity))) hI_nn
    linarith
  refine ⟨C_inc, hC_pos, fun t s ht hs => ?_⟩
  suffices hOrdered : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      ‖bulkFeatureL2 D ν g hD hν hg b - bulkFeatureL2 D ν g hD hν hg a‖ ^ 2 ≤
        C_inc * Real.sqrt (b - a) by
    rcases le_total s t with hst | hts
    · rw [abs_of_nonneg (sub_nonneg.mpr hst)]
      exact hOrdered s t hs hst
    · rw [norm_sub_rev, abs_of_nonpos (sub_nonpos.mpr hts), neg_sub]
      exact hOrdered t s ht hts
  intro a b ha hab
  set h : ℝ := b - a
  have hh_nn : 0 ≤ h := sub_nonneg.mpr hab
  rcases eq_or_lt_of_le hh_nn with hh0 | hh_pos
  · have heq : b = a := by linarith
    subst heq; simp only [sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]; positivity
  have hb : 0 ≤ b := le_trans ha hab
  -- Write ‖Φ(b) - Φ(a)‖² as integral over (k, τ)
  have hNormSq : ‖bulkFeatureL2 D ν g hD hν hg b - bulkFeatureL2 D ν g hD hν hg a‖ ^ 2 =
      ∫ p : Vec3 × ℝ, (bulkFeatureFn D ν g b p - bulkFeatureFn D ν g a p) ^ 2
        ∂(volume.prod volume) := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      bulkFeatureL2_inner hD hν hg hb hb, bulkFeatureL2_inner hD hν hg hb ha,
      bulkFeatureL2_inner hD hν hg ha hb, bulkFeatureL2_inner hD hν hg ha ha]
    have hbb := bulkFeatureFn_mul_integral hD hν hg hb hb
    have hba := bulkFeatureFn_mul_integral hD hν hg hb ha
    have hab' := bulkFeatureFn_mul_integral hD hν hg ha hb
    have haa := bulkFeatureFn_mul_integral hD hν hg ha ha
    have hExp : (fun p : Vec3 × ℝ => (bulkFeatureFn D ν g b p - bulkFeatureFn D ν g a p) ^ 2) =
        fun p => bulkFeatureFn D ν g b p * bulkFeatureFn D ν g b p -
          bulkFeatureFn D ν g b p * bulkFeatureFn D ν g a p -
          (bulkFeatureFn D ν g a p * bulkFeatureFn D ν g b p -
           bulkFeatureFn D ν g a p * bulkFeatureFn D ν g a p) := by
      funext p; ring
    have h1Int : Integrable (fun p : Vec3 × ℝ =>
        bulkFeatureFn D ν g b p * bulkFeatureFn D ν g b p -
        bulkFeatureFn D ν g b p * bulkFeatureFn D ν g a p) (volume.prod volume) := hbb.1.sub hba.1
    have h2Int : Integrable (fun p : Vec3 × ℝ =>
        bulkFeatureFn D ν g a p * bulkFeatureFn D ν g b p -
        bulkFeatureFn D ν g a p * bulkFeatureFn D ν g a p) (volume.prod volume) := hab'.1.sub haa.1
    rw [hExp, integral_sub h1Int h2Int,
      integral_sub hbb.1 hba.1, integral_sub hab'.1 haa.1,
      hbb.2, hba.2, hab'.2, haa.2]
  rw [hNormSq]
  -- Pointwise split via causalOUKernel_sub_eq and (x - y)² ≤ 2x² + 2y²
  let T1 : Vec3 × ℝ → ℝ := fun p =>
    2 * (bulkFeatureFn D ν g h (p.1, p.2 - a)) ^ 2
  let T2 : Vec3 × ℝ → ℝ := fun p =>
    2 * ((1 - Real.exp (-(D * normSq3 p.1 * h))) ^ 2 * (bulkFeatureFn D ν g a p) ^ 2)
  have hT1_int : Integrable T1 (volume.prod volume) ∧
      (∫ p : Vec3 × ℝ, T1 p ∂(volume.prod volume)) = 2 * bulkTwoTimeCov D ν g h h := by
    have hbase := bulkFeatureFn_mul_integral hD hν hg hh_nn hh_nn
    have hbaseSq : Integrable (fun p : Vec3 × ℝ => (bulkFeatureFn D ν g h p) ^ 2)
        (volume.prod volume) := by simpa [sq] using hbase.1
    have hShift : Integrable (fun p : Vec3 × ℝ => (bulkFeatureFn D ν g h (p.1, p.2 - a)) ^ 2)
        (volume.prod volume) ∧
        (∫ p : Vec3 × ℝ, (bulkFeatureFn D ν g h (p.1, p.2 - a)) ^ 2 ∂(volume.prod volume)) =
          bulkTwoTimeCov D ν g h h := by
      have hSub : (fun p : Vec3 × ℝ => (bulkFeatureFn D ν g h (p.1, p.2 - a)) ^ 2) =
          fun p => (bulkFeatureFn D ν g h (p - ((0 : Vec3), a))) ^ 2 := by
        funext ⟨k, τ⟩; simp
      rw [hSub]
      refine ⟨hbaseSq.comp_sub_right ((0 : Vec3), a), ?_⟩
      rw [MeasureTheory.integral_sub_right_eq_self
        (f := fun p : Vec3 × ℝ => (bulkFeatureFn D ν g h p) ^ 2)
        (μ := (volume : Measure Vec3).prod (volume : Measure ℝ)) ((0 : Vec3), a)]
      simpa [sq] using hbase.2
    refine ⟨hShift.1.const_mul 2, ?_⟩
    dsimp [T1]; rw [integral_const_mul, hShift.2]
  have hT2_int : Integrable T2 (volume.prod volume) := by
    have hbase := bulkFeatureFn_mul_integral hD hν hg ha ha
    have hbaseSq : Integrable (fun p : Vec3 × ℝ => 2 * (bulkFeatureFn D ν g a p) ^ 2)
        (volume.prod volume) := by simpa [sq] using hbase.1.const_mul 2
    refine hbaseSq.mono' ?_ (ae_of_all _ fun p => ?_)
    · have hnorm : Measurable (fun k : Vec3 => normSq3 k) := by
        unfold normSq3 dot3; simp only [Fin.sum_univ_three]; fun_prop
      have hfac : AEStronglyMeasurable
          (fun p : Vec3 × ℝ => 2 * (1 - Real.exp (-(D * normSq3 p.1 * h))) ^ 2)
          (volume.prod volume) :=
        (measurable_const.mul ((measurable_const.sub
          (Real.continuous_exp.measurable.comp
            (((measurable_const.mul (hnorm.comp measurable_fst)).mul measurable_const).neg))).pow_const 2)).aestronglyMeasurable
      have hEq : T2 = fun p => (2 * (1 - Real.exp (-(D * normSq3 p.1 * h))) ^ 2) *
          (bulkFeatureFn D ν g a p) ^ 2 := by funext p; dsimp [T2]; ring
      rw [hEq]
      exact hfac.mul ((bulkFeatureFn_aestronglyMeasurable D ν g a).pow 2)
    · dsimp [T2]
      rw [abs_of_nonneg (by positivity)]
      have hle1 : (1 - Real.exp (-(D * normSq3 p.1 * h))) ^ 2 ≤ 1 := by
        have h0 : 0 ≤ 1 - Real.exp (-(D * normSq3 p.1 * h)) := by
          have := Real.exp_le_one_iff.mpr
            (neg_nonpos.mpr (mul_nonneg (mul_nonneg hD.le (normSq3_nonneg_gr p.1)) hh_nn))
          linarith
        have h1 : 1 - Real.exp (-(D * normSq3 p.1 * h)) ≤ 1 := by linarith [Real.exp_pos (-(D * normSq3 p.1 * h))]
        nlinarith
      nlinarith [sq_nonneg (bulkFeatureFn D ν g a p)]
  have hDiff_int : Integrable
      (fun p : Vec3 × ℝ => (bulkFeatureFn D ν g b p - bulkFeatureFn D ν g a p) ^ 2)
      (volume.prod volume) := by
    have hbb := (bulkFeatureFn_mul_integral hD hν hg hb hb).1
    have hba := (bulkFeatureFn_mul_integral hD hν hg hb ha).1
    have hab' := (bulkFeatureFn_mul_integral hD hν hg ha hb).1
    have haa := (bulkFeatureFn_mul_integral hD hν hg ha ha).1
    have hExp : (fun p : Vec3 × ℝ => (bulkFeatureFn D ν g b p - bulkFeatureFn D ν g a p) ^ 2) =
        fun p => bulkFeatureFn D ν g b p * bulkFeatureFn D ν g b p -
          bulkFeatureFn D ν g b p * bulkFeatureFn D ν g a p -
          (bulkFeatureFn D ν g a p * bulkFeatureFn D ν g b p -
           bulkFeatureFn D ν g a p * bulkFeatureFn D ν g a p) := by funext p; ring
    rw [hExp]; exact (hbb.sub hba).sub (hab'.sub haa)
  have hPt : ∀ p : Vec3 × ℝ,
      (bulkFeatureFn D ν g b p - bulkFeatureFn D ν g a p) ^ 2 ≤ T1 p + T2 p := by
    intro ⟨k, τ⟩
    by_cases hk : k = 0
    · simp [bulkFeatureFn, hk, T1, T2]
    · dsimp only [T1, T2, bulkFeatureFn]
      simp only [ite_eq_right hk]
      have hSub := causalOUKernel_sub_eq D ν (normSq3 k) τ ha hab
      set A := (2 * Real.pi) ^ (-((3 : ℝ) / 2)) * norm3 (transverseProj k g)
      have hEq : A * causalOUKernel D ν (normSq3 k) τ b - A * causalOUKernel D ν (normSq3 k) τ a =
          A * causalOUKernel D ν (normSq3 k) (τ - a) h -
            (1 - Real.exp (-(D * normSq3 k * h))) * (A * causalOUKernel D ν (normSq3 k) τ a) := by
        calc A * causalOUKernel D ν (normSq3 k) τ b - A * causalOUKernel D ν (normSq3 k) τ a
            = A * (causalOUKernel D ν (normSq3 k) τ b - causalOUKernel D ν (normSq3 k) τ a) := by ring
          _ = A * (causalOUKernel D ν (normSq3 k) (τ - a) h -
                (1 - Real.exp (-(D * normSq3 k * h))) * causalOUKernel D ν (normSq3 k) τ a) := by rw [hSub]
          _ = _ := by ring
      rw [hEq]
      nlinarith [sq_nonneg (A * causalOUKernel D ν (normSq3 k) (τ - a) h +
        (1 - Real.exp (-(D * normSq3 k * h))) * (A * causalOUKernel D ν (normSq3 k) τ a))]
  have hStep1 : (∫ p : Vec3 × ℝ, (bulkFeatureFn D ν g b p - bulkFeatureFn D ν g a p) ^ 2
      ∂(volume.prod volume)) ≤
      (∫ p : Vec3 × ℝ, T1 p ∂(volume.prod volume)) +
      (∫ p : Vec3 × ℝ, T2 p ∂(volume.prod volume)) := by
    rw [← integral_add hT1_int.1 hT2_int]
    exact integral_mono hDiff_int (hT1_int.1.add hT2_int) hPt
  -- Evaluate T1 integral: 2 * C_g * √h
  have hT1_val : (∫ p : Vec3 × ℝ, T1 p ∂(volume.prod volume)) =
      2 * bulkVarianceConstant D ν g * Real.sqrt h := by
    rw [hT1_int.2, (bulk_two_time_parabolic_covariance_scaling_proof D ν g hD hν hg).2.1 h hh_nn]
    ring
  -- Bound T2 integral by stationary upper bound + parabolic rescaling k = h^{-1/2} ξ
  have hT2_bound : (∫ p : Vec3 × ℝ, T2 p ∂(volume.prod volume)) ≤
      2 * (2 * Real.pi) ^ (-(3 : ℝ)) * (normSq3 g / (D * (D + ν))) * I_inc * Real.sqrt h := by
    rw [MeasureTheory.integral_prod _ hT2_int]
    have hAE_ne : ∀ᵐ k : Vec3 ∂volume, k ≠ 0 := by rw [ae_iff]; simp
    have hPow2 : ((2 * Real.pi) ^ (-((3 : ℝ) / 2))) ^ 2 = (2 * Real.pi) ^ (-(3 : ℝ)) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; congr 1; norm_num
    have hInnerLe : ∀ᵐ k : Vec3 ∂volume,
        (∫ τ : ℝ, T2 (k, τ)) ≤
          (2 * (2 * Real.pi) ^ (-(3 : ℝ)) * (normSq3 g / (D * (D + ν)))) *
            ((1 - Real.exp (-(D * normSq3 k * h))) ^ 2 / (normSq3 k) ^ 2) := by
      filter_upwards [hAE_ne] with k hk
      have hq_pos : 0 < normSq3 k := normSq3_pos_of_ne_zero_gr hk
      have hOU := causalOUKernel_inner_eq_transient hD hν hq_pos ha ha
      have hns : (norm3 (transverseProj k g)) ^ 2 = normSq3 (transverseProj k g) :=
        Real.sq_sqrt (normSq3_nonneg_gr _)
      have hSlice : (fun τ : ℝ => T2 (k, τ)) = fun τ =>
          (2 * (2 * Real.pi) ^ (-(3 : ℝ)) * normSq3 (transverseProj k g) *
            (1 - Real.exp (-(D * normSq3 k * h))) ^ 2) *
            (causalOUKernel D ν (normSq3 k) τ a * causalOUKernel D ν (normSq3 k) τ a) := by
        funext τ; dsimp only [T2, bulkFeatureFn]; simp only [ite_eq_right hk]
        calc 2 * ((1 - Real.exp (-(D * normSq3 k * h))) ^ 2 *
              ((2 * Real.pi) ^ (-((3 : ℝ) / 2)) * norm3 (transverseProj k g) *
                causalOUKernel D ν (normSq3 k) τ a) ^ 2)
            = 2 * ((2 * Real.pi) ^ (-((3 : ℝ) / 2))) ^ 2 * (norm3 (transverseProj k g)) ^ 2 *
              (1 - Real.exp (-(D * normSq3 k * h))) ^ 2 *
              (causalOUKernel D ν (normSq3 k) τ a * causalOUKernel D ν (normSq3 k) τ a) := by ring
          _ = _ := by rw [hPow2, hns]
      rw [hSlice, integral_const_mul, hOU.2]
      -- Bound transientExcessKernel D ν q a a ≤ stationaryEqualTimeKernel D ν q = (D (D + ν) q²)⁻¹
      have hKerLe : transientExcessKernel D ν (normSq3 k) a a ≤
          (D * (D + ν) * (normSq3 k) ^ 2)⁻¹ := by
        have hStat := bulk_equal_time_double_integral_proof D ν (normSq3 k) hD hν hq_pos
        rw [← hStat]
        unfold transientExcessKernel stationaryEqualTimeKernel
        -- |(a - r) - (a - r')| = |r - r'|
        have hEqAbs : ∀ r r' : ℝ, |(a - r) - (a - r')| = |r - r'| := fun r r' => by
          rw [show (a - r) - (a - r') = -(r - r') by ring, abs_neg]
        simp_rw [hEqAbs]
        -- Compare Icc 0 a × Icc 0 a ⊆ Ioi 0 × Ioi 0 (up to null boundary {0})
        have hIcc_Ioc : ∀ r : ℝ,
            (∫ r' in Set.Icc (0 : ℝ) a,
              Real.exp (-(D * normSq3 k * (r + r') + ν * normSq3 k * |r - r'|))) ≤
            (∫ r' in Set.Ioi (0 : ℝ),
              Real.exp (-(D * normSq3 k * (r + r') + ν * normSq3 k * |r - r'|))) := by
          intro r
          rw [← setIntegral_congr_set Ioc_ae_eq_Icc]
          have hIntIoi : IntegrableOn (fun r' : ℝ =>
              Real.exp (-(D * normSq3 k * (r + r') + ν * normSq3 k * |r - r'|)))
              (Set.Ioi (0 : ℝ)) volume := by
            have hdom : IntegrableOn (fun r' : ℝ => Real.exp (-(D * normSq3 k * r)) *
                Real.exp (-(D * normSq3 k) * r')) (Set.Ioi (0 : ℝ)) volume :=
              (integrableOn_exp_mul_Ioi (by nlinarith) 0).const_mul _
            refine hdom.mono' (by fun_prop) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with r' _
            rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
            apply Real.exp_le_exp.mpr
            have : 0 ≤ ν * normSq3 k * |r - r'| := by positivity
            linarith
          exact setIntegral_mono_set hIntIoi (ae_of_all _ fun _ => (Real.exp_pos _).le)
            (Eventually.of_forall Set.Ioc_subset_Ioi_self)
        have hOutInt : IntegrableOn (fun r : ℝ =>
            ∫ r' in Set.Ioi (0 : ℝ),
              Real.exp (-(D * normSq3 k * (r + r') + ν * normSq3 k * |r - r'|)))
            (Set.Ioi (0 : ℝ)) volume := by
          have hDq_neg : -(D * normSq3 k) < 0 := neg_lt_zero.mpr (mul_pos hD hq_pos)
          have hdom : IntegrableOn (fun r : ℝ => (D * normSq3 k)⁻¹ *
              Real.exp (-(D * normSq3 k) * r)) (Set.Ioi (0 : ℝ)) volume :=
            (integrableOn_exp_mul_Ioi hDq_neg 0).const_mul _
          refine hdom.mono' ?_ ?_
          · have hJoint : StronglyMeasurable (fun p : ℝ × ℝ =>
                Real.exp (-(D * normSq3 k * (p.1 + p.2) + ν * normSq3 k * |p.1 - p.2|))) :=
              (by fun_prop : Continuous _).stronglyMeasurable
            exact hJoint.integral_prod_right.aestronglyMeasurable
          · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r _
            rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Ioi fun _ _ => (Real.exp_pos _).le)]
            have h1 : (∫ r' in Set.Ioi (0 : ℝ),
                Real.exp (-(D * normSq3 k * (r + r') + ν * normSq3 k * |r - r'|))) ≤
                ∫ r' in Set.Ioi (0 : ℝ),
                  Real.exp (-(D * normSq3 k) * r) * Real.exp (-(D * normSq3 k) * r') := by
              refine setIntegral_mono_on ?_ ((integrableOn_exp_mul_Ioi hDq_neg 0).const_mul _)
                measurableSet_Ioi fun r' _ => ?_
              · refine ((integrableOn_exp_mul_Ioi hDq_neg 0).const_mul
                  (Real.exp (-(D * normSq3 k) * r))).mono' (by fun_prop) ?_
                filter_upwards [ae_restrict_mem measurableSet_Ioi] with r' _
                rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
                apply Real.exp_le_exp.mpr
                have : 0 ≤ ν * normSq3 k * |r - r'| := by positivity
                linarith
              · rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
                have : 0 ≤ ν * normSq3 k * |r - r'| := by positivity
                linarith
            have h2 : (∫ r' in Set.Ioi (0 : ℝ), Real.exp (-(D * normSq3 k) * r')) =
                (D * normSq3 k)⁻¹ := by
              rw [integral_exp_mul_Ioi hDq_neg 0]
              have hDq : D * normSq3 k ≠ 0 := (mul_pos hD hq_pos).ne'
              simp only [mul_zero, Real.exp_zero]
              field_simp [hDq]
            rw [integral_const_mul, h2] at h1
            have hSwap : (D * normSq3 k)⁻¹ * Real.exp (-(D * normSq3 k) * r) =
                Real.exp (-(D * normSq3 k) * r) * (D * normSq3 k)⁻¹ := mul_comm _ _
            rw [hSwap]
            exact h1
        have hOutIcc : IntegrableOn (fun r : ℝ =>
            ∫ r' in Set.Ioi (0 : ℝ),
              Real.exp (-(D * normSq3 k * (r + r') + ν * normSq3 k * |r - r'|)))
            (Set.Icc (0 : ℝ) a) volume :=
          (hOutInt.mono_set Set.Ioc_subset_Ioi_self).congr_set_ae Ioc_ae_eq_Icc.symm
        have hProdIcc : IntegrableOn (fun r : ℝ =>
            ∫ r' in Set.Icc (0 : ℝ) a,
              Real.exp (-(D * normSq3 k * (r + r') + ν * normSq3 k * |r - r'|)))
            (Set.Icc (0 : ℝ) a) volume := by
          have hProd : Integrable (fun p : ℝ × ℝ =>
              Real.exp (-(D * normSq3 k * (p.1 + p.2) + ν * normSq3 k * |p.1 - p.2|)))
              ((volume.restrict (Set.Icc (0 : ℝ) a)).prod (volume.restrict (Set.Icc (0 : ℝ) a))) := by
            rw [Measure.prod_restrict]
            exact (Continuous.continuousOn (by fun_prop)).integrableOn_compact
              (isCompact_Icc.prod isCompact_Icc)
          exact hProd.integral_prod_left
        calc (∫ r in Set.Icc (0 : ℝ) a, ∫ r' in Set.Icc (0 : ℝ) a,
              Real.exp (-(D * normSq3 k * (r + r') + ν * normSq3 k * |r - r'|)))
            ≤ ∫ r in Set.Icc (0 : ℝ) a, ∫ r' in Set.Ioi (0 : ℝ),
              Real.exp (-(D * normSq3 k * (r + r') + ν * normSq3 k * |r - r'|)) :=
              setIntegral_mono_on hProdIcc hOutIcc measurableSet_Icc fun r _ => hIcc_Ioc r
          _ = ∫ r in Set.Ioc (0 : ℝ) a, ∫ r' in Set.Ioi (0 : ℝ),
              Real.exp (-(D * normSq3 k * (r + r') + ν * normSq3 k * |r - r'|)) :=
              setIntegral_congr_set Ioc_ae_eq_Icc.symm
          _ ≤ ∫ r in Set.Ioi (0 : ℝ), ∫ r' in Set.Ioi (0 : ℝ),
              Real.exp (-(D * normSq3 k * (r + r') + ν * normSq3 k * |r - r'|)) :=
              setIntegral_mono_set hOutInt
                (ae_of_all _ fun _ => setIntegral_nonneg measurableSet_Ioi fun _ _ => (Real.exp_pos _).le)
                (Eventually.of_forall Set.Ioc_subset_Ioi_self)
      have hProjLe : normSq3 (transverseProj k g) ≤ normSq3 g := normSq3_transverseProj_le_gr k g
      calc 2 * (2 * Real.pi) ^ (-(3 : ℝ)) * normSq3 (transverseProj k g) *
            (1 - Real.exp (-(D * normSq3 k * h))) ^ 2 * transientExcessKernel D ν (normSq3 k) a a
          ≤ 2 * (2 * Real.pi) ^ (-(3 : ℝ)) * normSq3 g *
            (1 - Real.exp (-(D * normSq3 k * h))) ^ 2 * (D * (D + ν) * (normSq3 k) ^ 2)⁻¹ := by
            have hnn1 : 0 ≤ 2 * (2 * Real.pi) ^ (-(3 : ℝ)) := by positivity
            have hnn2 : 0 ≤ (1 - Real.exp (-(D * normSq3 k * h))) ^ 2 := sq_nonneg _
            have hnn3 : 0 ≤ transientExcessKernel D ν (normSq3 k) a a := by
              unfold transientExcessKernel
              exact setIntegral_nonneg measurableSet_Icc fun _ _ =>
                setIntegral_nonneg measurableSet_Icc fun _ _ => (Real.exp_pos _).le
            have hstepA : 2 * (2 * Real.pi) ^ (-(3 : ℝ)) * normSq3 (transverseProj k g) *
                (1 - Real.exp (-(D * normSq3 k * h))) ^ 2 * transientExcessKernel D ν (normSq3 k) a a ≤
                2 * (2 * Real.pi) ^ (-(3 : ℝ)) * normSq3 g *
                (1 - Real.exp (-(D * normSq3 k * h))) ^ 2 * transientExcessKernel D ν (normSq3 k) a a :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hProjLe hnn1) hnn2) hnn3
            have hstepB : 2 * (2 * Real.pi) ^ (-(3 : ℝ)) * normSq3 g *
                (1 - Real.exp (-(D * normSq3 k * h))) ^ 2 * transientExcessKernel D ν (normSq3 k) a a ≤
                2 * (2 * Real.pi) ^ (-(3 : ℝ)) * normSq3 g *
                (1 - Real.exp (-(D * normSq3 k * h))) ^ 2 * (D * (D + ν) * (normSq3 k) ^ 2)⁻¹ :=
              mul_le_mul_of_nonneg_left hKerLe (mul_nonneg (mul_nonneg hnn1 (normSq3_nonneg_gr g)) hnn2)
            exact le_trans hstepA hstepB
        _ = (2 * (2 * Real.pi) ^ (-(3 : ℝ)) * (normSq3 g / (D * (D + ν)))) *
              ((1 - Real.exp (-(D * normSq3 k * h))) ^ 2 / (normSq3 k) ^ 2) := by
            field_simp [hD.ne', (add_pos hD hν).ne', hq_pos.ne']
    -- Rescale k = h^{-1/2} ξ in the RHS integral
    set c : ℝ := (Real.sqrt h)⁻¹
    have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hh_pos)
    have hRescaleInt : Integrable
        (fun k : Vec3 => (1 - Real.exp (-(D * normSq3 k * h))) ^ 2 / (normSq3 k) ^ 2) volume ∧
        (∫ k : Vec3, (1 - Real.exp (-(D * normSq3 k * h))) ^ 2 / (normSq3 k) ^ 2) =
          Real.sqrt h * I_inc := by
      have hComp : (fun k : Vec3 => (1 - Real.exp (-(D * normSq3 k * h))) ^ 2 / (normSq3 k) ^ 2) =
          fun k => h ^ 2 *
            ((1 - Real.exp (-(D * normSq3 (Real.sqrt h • k)))) ^ 2 /
              (normSq3 (Real.sqrt h • k)) ^ 2) := by
        funext k
        have hns : normSq3 (Real.sqrt h • k) = h * normSq3 k := by
          rw [normSq3_eq_sum_gr, normSq3_eq_sum_gr, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Real.sq_sqrt hh_nn]
        rw [hns]
        have hmul : D * (h * normSq3 k) = D * normSq3 k * h := by ring
        rw [hmul, mul_pow]
        by_cases hq0 : normSq3 k = 0
        · simp [hq0]
        · field_simp [hh_pos.ne', hq0]
      rw [hComp]
      have hSmulInt := hI_int.comp_smul (Real.sqrt_pos.mpr hh_pos).ne'
      refine ⟨hSmulInt.const_mul (h ^ 2), ?_⟩
      have hPos3 : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh_pos
      rw [integral_const_mul, Measure.integral_comp_smul (volume : Measure Vec3)
        (fun ξ : Vec3 => (1 - Real.exp (-(D * normSq3 ξ))) ^ 2 / (normSq3 ξ) ^ 2)
        (Real.sqrt h)]
      simp only [Module.finrank_fin_fun, abs_inv, abs_pow, abs_of_pos hPos3, smul_eq_mul]
      have hpow : h ^ 2 * ((Real.sqrt h) ^ 3)⁻¹ = Real.sqrt h := by
        have hsq : Real.sqrt h ^ 2 = h := Real.sq_sqrt hh_nn
        have h3 : Real.sqrt h ^ 3 = h * Real.sqrt h := by rw [pow_succ, hsq]
        rw [h3]
        field_simp [hh_pos.ne', hPos3.ne']
        exact hsq.symm
      rw [← mul_assoc, hpow]
    have hMono := integral_mono_ae hT2_int.integral_prod_left
      (hRescaleInt.1.const_mul (2 * (2 * Real.pi) ^ (-(3 : ℝ)) * (normSq3 g / (D * (D + ν)))))
      hInnerLe
    rw [integral_const_mul, hRescaleInt.2] at hMono
    linarith
  linarith [hStep1, hT1_val, hT2_bound]

/-! ### Orthonormal expansion in a countable basis -/

lemma countable_of_hilbertBasis_secondCountable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] {w : Type*} (b : HilbertBasis w ℝ E) :
    Countable w := by
  obtain ⟨s, hs_count, hs_dense⟩ := TopologicalSpace.exists_countable_dense E
  have hpick : ∀ i : w, ∃ x ∈ s, dist x (b i) < 1 / 2 := fun i => by
    have hne : (Metric.ball (b i) (1 / 2) ∩ s).Nonempty :=
      hs_dense.inter_open_nonempty _ Metric.isOpen_ball (Metric.nonempty_ball.mpr (by norm_num))
    rcases hne with ⟨x, hxB, hxs⟩
    exact ⟨x, hxs, Metric.mem_ball.mp hxB⟩
  choose f hfs hfdist using hpick
  have hinj : Function.Injective (fun i : w => (⟨f i, hfs i⟩ : s)) := by
    intro i j hij
    have hfeq : f i = f j := congrArg Subtype.val hij
    by_contra hne
    have hdist : dist (b i) (b j) = Real.sqrt 2 := by
      rw [dist_eq_norm]
      have hsq : ‖b i - b j‖ ^ 2 = 2 := by
        rw [norm_sub_sq_real, b.orthonormal.1 i, b.orthonormal.1 j, b.orthonormal.2 hne]
        norm_num
      rw [← Real.sqrt_sq (norm_nonneg (b i - b j)), hsq]
    have htri : dist (b i) (b j) ≤ dist (b i) (f i) + dist (f i) (b j) := dist_triangle _ _ _
    rw [dist_comm (b i) (f i), hfeq] at htri
    have hlt : dist (b i) (b j) < 1 := by linarith [hfdist i, hfdist j, hfeq ▸ hfdist i]
    have h1 : (1 : ℝ) < Real.sqrt 2 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    linarith [hdist, hlt, h1]
  have : Countable s := hs_count.to_subtype
  exact Function.Injective.countable hinj

private lemma exists_countable_coords_of_bulkFeatureL2
    {D ν : ℝ} {g : Vec3} (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0) :
    ∃ (a : ℕ → ℝ → ℝ),
      (∀ t s : ℝ, 0 ≤ t → 0 ≤ s →
        Summable (fun n => a n t * a n s) ∧
        (∑' n, a n t * a n s) = bulkTwoTimeCov D ν g t s) ∧
      (∀ (m : ℕ) (ts : Fin m → ℝ) (_hts : ∀ i, 0 ≤ ts i) (cs : Fin m → ℝ),
        Summable (fun n => (∑ i : Fin m, cs i * a n (ts i)) ^ 2) ∧
        (∑' n, (∑ i : Fin m, cs i * a n (ts i)) ^ 2) =
          ∑ i : Fin m, ∑ j : Fin m, cs i * cs j * bulkTwoTimeCov D ν g (ts i) (ts j)) ∧
      (∃ C_inc : ℝ, 0 < C_inc ∧ ∀ t s : ℝ, 0 ≤ t → 0 ≤ s →
        Summable (fun n => (a n t - a n s) ^ 2) ∧
        (∑' n, (a n t - a n s) ^ 2) ≤ C_inc * Real.sqrt |t - s|) := by
  classical
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  have : SecondCountableTopology (Lp ℝ 2 ((volume : Measure Vec3).prod (volume : Measure ℝ))) :=
    inferInstance
  obtain ⟨w, b, _hb⟩ := exists_hilbertBasis ℝ (Lp ℝ 2 ((volume : Measure Vec3).prod (volume : Measure ℝ)))
  have : Countable w := countable_of_hilbertBasis_secondCountable b
  let : Encodable w := Encodable.ofCountable w
  let Φ : ℝ → Lp ℝ 2 ((volume : Measure Vec3).prod (volume : Measure ℝ)) := bulkFeatureL2 D ν g hD hν hg
  let coord : Lp ℝ 2 ((volume : Measure Vec3).prod (volume : Measure ℝ)) → ℕ → ℝ := fun x n =>
    match Encodable.decode₂ w n with
    | some i => inner ℝ (b i) x
    | none => 0
  have hCoordHasSum : ∀ x y : Lp ℝ 2 ((volume : Measure Vec3).prod (volume : Measure ℝ)),
      HasSum (fun n : ℕ => coord x n * coord y n) (inner ℝ x y) := by
    intro x y
    have hBase : HasSum (fun i : w => inner ℝ (b i) x * inner ℝ (b i) y) (inner ℝ x y) := by
      have h := b.hasSum_inner_mul_inner x y
      refine h.congr_fun fun i => ?_
      rw [real_inner_comm (b i) x]
    have hComp : (fun i : w => coord x (Encodable.encode i) * coord y (Encodable.encode i)) =
        fun i : w => inner ℝ (b i) x * inner ℝ (b i) y := by
      funext i; simp [coord, Encodable.decode₂_encode]
    rw [← hComp] at hBase
    refine (Function.Injective.hasSum_iff Encodable.encode_injective ?_).mp hBase
    intro n hn
    cases hdec : Encodable.decode₂ w n with
    | none => simp [coord, hdec]
    | some i =>
      exfalso; apply hn
      exact ⟨i, Encodable.decode₂_eq_some.mp hdec⟩
  let a : ℕ → ℝ → ℝ := fun n t => coord (Φ t) n
  have hCoordLin : ∀ (m : ℕ) (ts : Fin m → ℝ) (cs : Fin m → ℝ) (n : ℕ),
      coord (∑ i : Fin m, cs i • Φ (ts i)) n = ∑ i : Fin m, cs i * a n (ts i) := by
    intro m ts cs n
    dsimp [coord, a]
    cases Encodable.decode₂ w n with
    | none => simp
    | some idx =>
      dsimp only
      rw [inner_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_smul_right]
  obtain ⟨C_inc, hC_pos, hInc⟩ := bulkFeatureL2_increment_bound hD hν hg
  refine ⟨a, ?_, ?_, C_inc, hC_pos, ?_⟩
  · intro t s ht hs
    have hs1 := hCoordHasSum (Φ t) (Φ s)
    rw [bulkFeatureL2_inner hD hν hg ht hs] at hs1
    exact ⟨hs1.summable, hs1.tsum_eq⟩
  · intro m ts hts cs
    set v : Lp ℝ 2 ((volume : Measure Vec3).prod (volume : Measure ℝ)) :=
      ∑ i : Fin m, cs i • Φ (ts i)
    have hs1 := hCoordHasSum v v
    have hEqTerm : (fun n : ℕ => coord v n * coord v n) =
        fun n => (∑ i : Fin m, cs i * a n (ts i)) ^ 2 := by
      funext n; rw [hCoordLin m ts cs n, sq]
    rw [hEqTerm] at hs1
    have hInnerV : inner ℝ v v =
        ∑ i : Fin m, ∑ j : Fin m, cs i * cs j * bulkTwoTimeCov D ν g (ts i) (ts j) := by
      dsimp only [v]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_smul_left, inner_smul_right, conj_trivial,
        bulkFeatureL2_inner hD hν hg (hts i) (hts j)]
      ring
    rw [hInnerV] at hs1
    exact ⟨hs1.summable, hs1.tsum_eq⟩
  · intro t s ht hs
    have hs1 := hCoordHasSum (Φ t - Φ s) (Φ t - Φ s)
    have hSubCoord : ∀ n : ℕ, coord (Φ t - Φ s) n = a n t - a n s := fun n => by
      dsimp [coord, a]
      cases Encodable.decode₂ w n with
      | none => simp
      | some idx => dsimp only; rw [inner_sub_right]
    have hEqTerm : (fun n : ℕ => coord (Φ t - Φ s) n * coord (Φ t - Φ s) n) =
        fun n => (a n t - a n s) ^ 2 := by
      funext n; rw [hSubCoord n, sq]
    rw [hEqTerm, real_inner_self_eq_norm_sq] at hs1
    exact ⟨hs1.summable, hs1.tsum_eq.le.trans (hInc t s ht hs)⟩

/-! ### The product space `(ℕ → ℝ, gaussSeqLaw)`, and Gaussian series with coefficients in `ℓ²(ℕ)` -/

/-- The product `⨂_{n : ℕ} N(0, 1)` of standard normal laws on `ℕ → ℝ`. -/
noncomputable def gaussSeqLaw : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.gaussianReal 0 1)

instance gaussSeqLaw_isProbabilityMeasure : IsProbabilityMeasure gaussSeqLaw := by
  unfold gaussSeqLaw; infer_instance

private lemma gaussSeq_coord_hasLaw (n : ℕ) :
    HasLaw (fun ω : ℕ → ℝ => ω n) (gaussianReal 0 1) gaussSeqLaw := by
  refine ⟨(measurable_pi_apply n).aemeasurable, ?_⟩
  unfold gaussSeqLaw
  exact Measure.infinitePi_map_eval (μ := fun _ : ℕ => gaussianReal 0 1) n

private lemma gaussSeq_scaled_hasLaw (c : ℝ) (n : ℕ) :
    HasLaw (fun ω : ℕ → ℝ => c * ω n) (gaussianReal 0 (NNReal.mk (c ^ 2) (sq_nonneg c))) gaussSeqLaw := by
  refine ⟨(measurable_const.mul (measurable_pi_apply n)).aemeasurable, ?_⟩
  have hComp : (fun ω : ℕ → ℝ => c * ω n) = (c * ·) ∘ (fun ω : ℕ → ℝ => ω n) := rfl
  rw [hComp, ← Measure.map_map (measurable_const_mul c) (measurable_pi_apply n),
    (gaussSeq_coord_hasLaw n).map_eq, gaussianReal_map_const_mul c]
  simp only [mul_zero, mul_one]

private lemma gaussSeq_finsetSum_hasLaw (u : ℕ → ℝ) (s : Finset ℕ) :
    HasLaw (fun ω : ℕ → ℝ => ∑ n ∈ s, u n * ω n)
      (gaussianReal 0 (NNReal.mk (∑ n ∈ s, (u n) ^ 2) (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
      gaussSeqLaw := by
  have hIndep : iIndepFun (fun n (ω : ℕ → ℝ) => u n * ω n) gaussSeqLaw := by
    unfold gaussSeqLaw
    exact iIndepFun_infinitePi (X := fun n (x : ℝ) => u n * x) (fun n => measurable_const.mul measurable_id)
  induction s using Finset.induction with
  | empty =>
    refine ⟨measurable_const.aemeasurable, ?_⟩
    simp only [Finset.sum_empty, Measure.map_const, measure_univ, one_smul]
    exact (gaussianReal_zero_var (μ := 0)).symm
  | insert a s ha ih =>
    have hMeas : ∀ n : ℕ, Measurable (fun ω : ℕ → ℝ => u n * ω n) :=
      fun n => measurable_const.mul (measurable_pi_apply n)
    have hIndPair : IndepFun (fun ω : ℕ → ℝ => u a * ω a)
        (fun ω : ℕ → ℝ => ∑ n ∈ s, u n * ω n) gaussSeqLaw := by
      have h0 := (hIndep.indepFun_finsetSum_of_notMem hMeas ha).symm
      convert h0 using 1
      funext ω; simp [Finset.sum_apply]
    have hAdd := gaussianReal_add_gaussianReal_of_indepFun hIndPair
      (gaussSeq_scaled_hasLaw (u a) a) ih
    have hFunEq : (fun ω : ℕ → ℝ => ∑ n ∈ insert a s, u n * ω n) =
        (fun ω : ℕ → ℝ => u a * ω a) + (fun ω : ℕ → ℝ => ∑ n ∈ s, u n * ω n) := by
      funext ω; exact Finset.sum_insert ha
    have hVarEq : NNReal.mk ((u a) ^ 2) (sq_nonneg _) +
        NNReal.mk (∑ n ∈ s, (u n) ^ 2) (Finset.sum_nonneg fun _ _ => sq_nonneg _) =
        NNReal.mk (∑ n ∈ insert a s, (u n) ^ 2) (Finset.sum_nonneg fun _ _ => sq_nonneg _) := by
      ext; simp [Finset.sum_insert ha]
    rw [hFunEq]
    refine ⟨((hMeas a).add (Finset.measurable_sum s fun n _ => hMeas n)).aemeasurable, ?_⟩
    rw [hAdd, zero_add, hVarEq]

private lemma integral_abs_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf1 : Integrable (fun ω => |f ω|) μ) (hf2 : Integrable (fun ω => (f ω) ^ 2) μ) :
    (∫ ω, |f ω| ∂μ) ≤ Real.sqrt (∫ ω, (f ω) ^ 2 ∂μ) := by
  have hv_nn : 0 ≤ ∫ ω, (f ω) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hQuad : ∀ t : ℝ, 0 ≤ t → 2 * t * (∫ ω, |f ω| ∂μ) ≤ (∫ ω, (f ω) ^ 2 ∂μ) + t ^ 2 := fun t _ => by
    have h12 : Integrable (fun ω => (f ω) ^ 2 + t ^ 2) μ := hf2.add (integrable_const (t ^ 2))
    have hnn : 0 ≤ ∫ ω, ((f ω) ^ 2 + t ^ 2 - (2 * t) * |f ω|) ∂μ :=
      integral_nonneg (μ := μ) fun ω =>
        show (0 : ℝ) ≤ (f ω) ^ 2 + t ^ 2 - (2 * t) * |f ω| by
          nlinarith [sq_nonneg (|f ω| - t), sq_abs (f ω)]
    rw [integral_sub h12 (hf1.const_mul (2 * t)),
      integral_add hf2 (integrable_const (t ^ 2)), integral_const_mul,
      integral_const, probReal_univ, smul_eq_mul, one_mul] at hnn
    linarith
  rcases eq_or_lt_of_le hv_nn with hv0 | hv_pos
  · rw [← hv0, Real.sqrt_zero]
    by_contra hgt; push Not at hgt
    have h := hQuad (∫ ω, |f ω| ∂μ) hgt.le
    rw [← hv0, zero_add] at h
    nlinarith
  · have h := hQuad (Real.sqrt (∫ ω, (f ω) ^ 2 ∂μ)) (Real.sqrt_nonneg _)
    have hsq : Real.sqrt (∫ ω, (f ω) ^ 2 ∂μ) ^ 2 = ∫ ω, (f ω) ^ 2 ∂μ := Real.sq_sqrt hv_nn
    rw [hsq] at h
    have hpos : 0 < Real.sqrt (∫ ω, (f ω) ^ 2 ∂μ) := Real.sqrt_pos.mpr hv_pos
    nlinarith

private lemma gaussSeq_finsetSum_abs_integral_le (u : ℕ → ℝ) (s : Finset ℕ) :
    Integrable (fun ω : ℕ → ℝ => |∑ n ∈ s, u n * ω n|) gaussSeqLaw ∧
    (∫ ω, |∑ n ∈ s, u n * ω n| ∂gaussSeqLaw) ≤ Real.sqrt (∑ n ∈ s, (u n) ^ 2) := by
  have hL := gaussSeq_finsetSum_hasLaw u s
  set v : ℝ≥0 := NNReal.mk (∑ n ∈ s, (u n) ^ 2) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hAbs : Integrable (fun ω : ℕ → ℝ => |∑ n ∈ s, u n * ω n|) gaussSeqLaw := by
    have h1 : Integrable (fun x : ℝ => |x|) (gaussianReal 0 v) :=
      ((memLp_id_gaussianReal (μ := 0) (v := v) 1).integrable le_rfl).norm
    rw [← hL.map_eq] at h1
    exact h1.comp_aemeasurable hL.aemeasurable
  have hSq : Integrable (fun ω : ℕ → ℝ => (∑ n ∈ s, u n * ω n) ^ 2) gaussSeqLaw := by
    have h1 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 v) :=
      (memLp_id_gaussianReal (μ := 0) (v := v) 2).integrable_sq
    rw [← hL.map_eq] at h1
    exact h1.comp_aemeasurable hL.aemeasurable
  have hSqVal : (∫ ω, (∑ n ∈ s, u n * ω n) ^ 2 ∂gaussSeqLaw) = ∑ n ∈ s, (u n) ^ 2 := by
    have hEq := integral_map hL.aemeasurable
      (by fun_prop : Continuous fun x : ℝ => x ^ 2).aestronglyMeasurable
    rw [hL.map_eq] at hEq
    have hVar := variance_id_gaussianReal (μ := 0) (v := v)
    rw [variance_eq_integral measurable_id.aemeasurable] at hVar
    have hInt0 : (∫ x : ℝ, x ∂gaussianReal 0 v) = 0 := integral_id_gaussianReal
    simp only [id_eq, hInt0, sub_zero] at hVar
    rw [← hEq, hVar]
    rfl
  refine ⟨hAbs, ?_⟩
  have hcs := integral_abs_le_sqrt_integral_sq gaussSeqLaw hAbs hSq
  rwa [hSqVal] at hcs

lemma exists_tail_lt_quarter_pow {u : ℕ → ℝ} (hu : Summable (fun n => (u n) ^ 2)) (k : ℕ) :
    ∃ N : ℕ, ∀ A B : ℕ, N ≤ A → A ≤ B →
      ∑ n ∈ Finset.Ico A B, (u n) ^ 2 ≤ (1 / 4 : ℝ) ^ k := by
  have hTend : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (u n) ^ 2) atTop
      (𝓝 (∑' n, (u n) ^ 2)) := hu.hasSum.tendsto_sum_nat
  have hCauchy := Metric.cauchySeq_iff.mp hTend.cauchySeq
  obtain ⟨N, hN⟩ := hCauchy ((1 / 4 : ℝ) ^ k) (by positivity)
  refine ⟨N, fun A B hNA hAB => ?_⟩
  have hSumDiff : ∑ n ∈ Finset.Ico A B, (u n) ^ 2 =
      (∑ n ∈ Finset.range B, (u n) ^ 2) - (∑ n ∈ Finset.range A, (u n) ^ 2) := by
    have hsplit : Finset.range B = Finset.range A ∪ Finset.Ico A B := by
      ext n; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun n hn1 hn2 => by
      simp only [Finset.mem_range, Finset.mem_Ico] at hn1 hn2; omega)]
    ring
  rw [hSumDiff]
  have hd := hN B (le_trans hNA hAB) A hNA
  rw [Real.dist_eq] at hd
  exact (le_abs_self _).trans hd.le

noncomputable def fastIdx (u : ℕ → ℝ) (hu : Summable (fun n => (u n) ^ 2)) (k : ℕ) : ℕ :=
  Classical.choose (exists_tail_lt_quarter_pow hu k)

private lemma fastIdx_spec {u : ℕ → ℝ} (hu : Summable (fun n => (u n) ^ 2)) (k A B : ℕ)
    (hA : fastIdx u hu k ≤ A) (hAB : A ≤ B) :
    ∑ n ∈ Finset.Ico A B, (u n) ^ 2 ≤ (1 / 4 : ℝ) ^ k :=
  Classical.choose_spec (exists_tail_lt_quarter_pow hu k) A B hA hAB

noncomputable def fastIdxMono (u : ℕ → ℝ) (hu : Summable (fun n => (u n) ^ 2)) : ℕ → ℕ
  | 0 => fastIdx u hu 0
  | k + 1 => max (fastIdxMono u hu k) (fastIdx u hu (k + 1))

private lemma fastIdxMono_ge_fastIdx {u : ℕ → ℝ} (hu : Summable (fun n => (u n) ^ 2)) (k : ℕ) :
    fastIdx u hu k ≤ fastIdxMono u hu k := by
  cases k with
  | zero => exact le_rfl
  | succ k => exact le_max_right _ _

private lemma fastIdxMono_le_succ {u : ℕ → ℝ} (hu : Summable (fun n => (u n) ^ 2)) (k : ℕ) :
    fastIdxMono u hu k ≤ fastIdxMono u hu (k + 1) :=
  le_max_left _ _

private lemma ae_summable_of_integral_abs_le_half_pow
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (F : ℕ → Ω → ℝ)
    (hF : ∀ k : ℕ, Integrable (fun ω => |F k ω|) μ ∧ (∫ ω, |F k ω| ∂μ) ≤ (1 / 2 : ℝ) ^ k) :
    ∀ᵐ ω ∂μ, Summable (fun k => |F k ω|) := by
  have hLsum : (∫⁻ ω, ∑' k : ℕ, ENNReal.ofReal |F k ω| ∂μ) < ⊤ := by
    rw [lintegral_tsum (f := fun k ω => ENNReal.ofReal |F k ω|)
      (fun k => ENNReal.measurable_ofReal.comp_aemeasurable (hF k).1.aemeasurable)]
    have hEach : ∀ k : ℕ, (∫⁻ ω, ENNReal.ofReal |F k ω| ∂μ) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := fun k => by
      rw [← ofReal_integral_eq_lintegral_ofReal (hF k).1 (ae_of_all _ fun _ => abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hF k).2
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum hEach) ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
    exact ENNReal.ofReal_lt_top
  have hMeas : AEMeasurable (fun ω => ∑' k : ℕ, ENNReal.ofReal |F k ω|) μ :=
    AEMeasurable.tsum fun k => ENNReal.measurable_ofReal.comp_aemeasurable (hF k).1.aemeasurable
  filter_upwards [ae_lt_top' hMeas hLsum.ne] with ω hω
  have h := ENNReal.summable_toReal hω.ne
  simpa only [ENNReal.toReal_ofReal (abs_nonneg _)] using h

open Classical in
/-- The Gaussian series `∑_{n=0}^∞ u_n ω_n` on `(ℕ → ℝ, gaussSeqLaw)` for a square-summable sequence `u`. It is defined as the
limit of a subsequence of the partial sums (`fastIdxMono`) where this limit exists, and as `0` elsewhere. -/
noncomputable def gaussSeqSum (u : ℕ → ℝ) (hu : Summable (fun n => (u n) ^ 2))
    (ω : ℕ → ℝ) : ℝ :=
  if h : ∃ y : ℝ, Tendsto (fun k => ∑ n ∈ Finset.range (fastIdxMono u hu k), u n * ω n) atTop (𝓝 y)
  then Classical.choose h else 0

private lemma gaussSeqSum_tendsto_of_ge {u : ℕ → ℝ} (hu : Summable (fun n => (u n) ^ 2))
    (M : ℕ → ℕ) (hM : ∀ k, fastIdxMono u hu k ≤ M k) :
    ∀ᵐ ω ∂gaussSeqLaw,
      Tendsto (fun k => ∑ n ∈ Finset.range (M k), u n * ω n) atTop (𝓝 (gaussSeqSum u hu ω)) := by
  classical
  have hDiffIco : ∀ (A B : ℕ) (hAB : A ≤ B) (k : ℕ), fastIdx u hu k ≤ A →
      Integrable (fun ω : ℕ → ℝ =>
        |(∑ n ∈ Finset.range B, u n * ω n) - (∑ n ∈ Finset.range A, u n * ω n)|) gaussSeqLaw ∧
      (∫ ω, |(∑ n ∈ Finset.range B, u n * ω n) - (∑ n ∈ Finset.range A, u n * ω n)| ∂gaussSeqLaw) ≤
        (1 / 2 : ℝ) ^ k := by
    intro A B hAB k hA
    have hEq : (fun ω : ℕ → ℝ =>
        |(∑ n ∈ Finset.range B, u n * ω n) - (∑ n ∈ Finset.range A, u n * ω n)|) =
        fun ω => |∑ n ∈ Finset.Ico A B, u n * ω n| := by
      funext ω
      have hsplit : Finset.range B = Finset.range A ∪ Finset.Ico A B := by
        ext n; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun n hn1 hn2 => by
        simp only [Finset.mem_range, Finset.mem_Ico] at hn1 hn2; omega)]
      congr 1; ring
    rw [hEq]
    obtain ⟨hInt, hLe⟩ := gaussSeq_finsetSum_abs_integral_le u (Finset.Ico A B)
    refine ⟨hInt, hLe.trans ?_⟩
    have hTail := fastIdx_spec hu k A B hA hAB
    have hSqrt : Real.sqrt ((1 / 4 : ℝ) ^ k) = (1 / 2 : ℝ) ^ k := by
      rw [show (1 / 4 : ℝ) ^ k = ((1 / 2 : ℝ) ^ k) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num,
        Real.sqrt_sq (by positivity)]
    exact (Real.sqrt_le_sqrt hTail).trans_eq hSqrt
  have hSumm1 : ∀ᵐ ω ∂gaussSeqLaw, Summable (fun k =>
      |(∑ n ∈ Finset.range (fastIdxMono u hu (k + 1)), u n * ω n) -
       (∑ n ∈ Finset.range (fastIdxMono u hu k), u n * ω n)|) :=
    ae_summable_of_integral_abs_le_half_pow gaussSeqLaw
      (fun k ω => (∑ n ∈ Finset.range (fastIdxMono u hu (k + 1)), u n * ω n) -
        (∑ n ∈ Finset.range (fastIdxMono u hu k), u n * ω n))
      (fun k => hDiffIco (fastIdxMono u hu k) (fastIdxMono u hu (k + 1))
        (fastIdxMono_le_succ hu k) k (fastIdxMono_ge_fastIdx hu k))
  have hSumm2 : ∀ᵐ ω ∂gaussSeqLaw, Summable (fun k =>
      |(∑ n ∈ Finset.range (M k), u n * ω n) -
       (∑ n ∈ Finset.range (fastIdxMono u hu k), u n * ω n)|) :=
    ae_summable_of_integral_abs_le_half_pow gaussSeqLaw
      (fun k ω => (∑ n ∈ Finset.range (M k), u n * ω n) -
        (∑ n ∈ Finset.range (fastIdxMono u hu k), u n * ω n))
      (fun k => hDiffIco (fastIdxMono u hu k) (M k)
        (hM k) k (fastIdxMono_ge_fastIdx hu k))
  filter_upwards [hSumm1, hSumm2] with ω hS1 hS2
  have hStep : ∀ k : ℕ, dist (∑ n ∈ Finset.range (fastIdxMono u hu k), u n * ω n)
      (∑ n ∈ Finset.range (fastIdxMono u hu (k + 1)), u n * ω n) ≤
      |(∑ n ∈ Finset.range (fastIdxMono u hu (k + 1)), u n * ω n) -
       (∑ n ∈ Finset.range (fastIdxMono u hu k), u n * ω n)| := fun k => by
    rw [dist_comm, Real.dist_eq]
  have hEx := cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_of_summable _ hStep hS1)
  have hBase : Tendsto (fun k => ∑ n ∈ Finset.range (fastIdxMono u hu k), u n * ω n) atTop
      (𝓝 (gaussSeqSum u hu ω)) := by
    unfold gaussSeqSum
    rw [dite_eq_left hEx]
    exact Classical.choose_spec hEx
  have hDiffZero : Tendsto (fun k =>
      (∑ n ∈ Finset.range (M k), u n * ω n) -
      (∑ n ∈ Finset.range (fastIdxMono u hu k), u n * ω n)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hS2.tendsto_atTop_zero
  simpa using hBase.add hDiffZero

lemma gaussSeqSum_hasLaw {u : ℕ → ℝ} (hu : Summable (fun n => (u n) ^ 2)) :
    HasLaw (gaussSeqSum u hu)
      (gaussianReal 0 (NNReal.mk (∑' n, (u n) ^ 2) (tsum_nonneg fun _ => sq_nonneg _)))
      gaussSeqLaw := by
  have hConv := gaussSeqSum_tendsto_of_ge hu (fastIdxMono u hu) (fun _ => le_rfl)
  have hAEM : AEMeasurable (gaussSeqSum u hu) gaussSeqLaw :=
    aemeasurable_of_tendsto_metrizable_ae'
      (fun k => (Finset.measurable_sum _ fun n _ => measurable_const.mul (measurable_pi_apply n)).aemeasurable)
      hConv
  refine ⟨hAEM, ?_⟩
  have hProbMap : IsProbabilityMeasure (gaussSeqLaw.map (gaussSeqSum u hu)) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hAEM MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  set v_lim : ℝ≥0 := NNReal.mk (∑' n, (u n) ^ 2) (tsum_nonneg fun _ => sq_nonneg _)
  have hProbG : IsProbabilityMeasure (gaussianReal 0 v_lim) := inferInstance
  refine Measure.ext_of_charFun (funext fun r => ?_)
  -- Limit 1: charFun of partial sums along fastIdxMono → charFun (gaussianReal 0 v_lim)
  have hLim1 : Tendsto (fun k : ℕ =>
      charFun (gaussSeqLaw.map (fun ω => ∑ n ∈ Finset.range (fastIdxMono u hu k), u n * ω n)) r)
      atTop (𝓝 (charFun (gaussianReal 0 v_lim) r)) := by
    have hEqK : ∀ k : ℕ,
        charFun (gaussSeqLaw.map (fun ω => ∑ n ∈ Finset.range (fastIdxMono u hu k), u n * ω n)) r =
          Complex.exp (-(((∑ n ∈ Finset.range (fastIdxMono u hu k), (u n) ^ 2 : ℝ) : ℂ) * (r : ℂ) ^ 2 / 2)) := by
      intro k
      set vk : ℝ≥0 := NNReal.mk (∑ n ∈ Finset.range (fastIdxMono u hu k), (u n) ^ 2)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hMap : gaussSeqLaw.map (fun ω => ∑ n ∈ Finset.range (fastIdxMono u hu k), u n * ω n) =
          gaussianReal 0 vk := (gaussSeq_finsetSum_hasLaw u (Finset.range (fastIdxMono u hu k))).map_eq
      rw [hMap, charFun_gaussianReal]
      simp [vk]
    simp_rw [hEqK]
    rw [charFun_gaussianReal]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, v_lim, NNReal.coe_mk]
    -- ∑ n ∈ range (fastIdxMono u hu k), (u n)^2 → ∑' n, (u n)^2
    have hSumLim : Tendsto (fun k : ℕ => ∑ n ∈ Finset.range (fastIdxMono u hu k), (u n) ^ 2) atTop
        (𝓝 (∑' n, (u n) ^ 2)) := by
      have hBase := hu.hasSum.tendsto_sum_nat
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1))) (ε / 2) (half_pos hε)
      refine ⟨K, fun k hk => ?_⟩
      have hSub : ∑' n, (u n) ^ 2 - ∑ n ∈ Finset.range (fastIdxMono u hu k), (u n) ^ 2 ≤ (1 / 4 : ℝ) ^ k := by
        have hLimDiff : Tendsto (fun B : ℕ =>
            (∑ n ∈ Finset.range B, (u n) ^ 2) - ∑ n ∈ Finset.range (fastIdxMono u hu k), (u n) ^ 2)
            atTop (𝓝 ((∑' n, (u n) ^ 2) - ∑ n ∈ Finset.range (fastIdxMono u hu k), (u n) ^ 2)) :=
          hBase.sub tendsto_const_nhds
        refine le_of_tendsto hLimDiff ?_
        filter_upwards [eventually_ge_atTop (fastIdxMono u hu k)] with B hB
        have hsplit : Finset.range B = Finset.range (fastIdxMono u hu k) ∪ Finset.Ico (fastIdxMono u hu k) B := by
          ext n; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
        have hEqD : (∑ n ∈ Finset.range B, (u n) ^ 2) - ∑ n ∈ Finset.range (fastIdxMono u hu k), (u n) ^ 2 =
            ∑ n ∈ Finset.Ico (fastIdxMono u hu k) B, (u n) ^ 2 := by
          rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun n hn1 hn2 => by
            simp only [Finset.mem_range, Finset.mem_Ico] at hn1 hn2; omega)]; ring
        rw [hEqD]
        exact fastIdx_spec hu k (fastIdxMono u hu k) B (fastIdxMono_ge_fastIdx hu k) hB
      have hLe : ∑ n ∈ Finset.range (fastIdxMono u hu k), (u n) ^ 2 ≤ ∑' n, (u n) ^ 2 :=
        hu.sum_le_tsum _ (fun _ _ => sq_nonneg _)
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hLe), neg_sub]
      have hlt := hK k hk
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hlt
      linarith
    exact (Complex.continuous_exp.tendsto _).comp
      ((((Complex.continuous_ofReal.tendsto _).comp hSumLim).mul_const ((r : ℂ) ^ 2)).div_const 2).neg
  -- Limit 2: DCT (bound 1) gives charFun of partial sums → charFun (map (gaussSeqSum u hu))
  have hLim2 : Tendsto (fun k : ℕ =>
      charFun (gaussSeqLaw.map (fun ω => ∑ n ∈ Finset.range (fastIdxMono u hu k), u n * ω n)) r)
      atTop (𝓝 (charFun (gaussSeqLaw.map (gaussSeqSum u hu)) r)) := by
    have hIntK : ∀ k : ℕ,
        charFun (gaussSeqLaw.map (fun ω => ∑ n ∈ Finset.range (fastIdxMono u hu k), u n * ω n)) r =
          ∫ ω, Complex.exp ((r * ∑ n ∈ Finset.range (fastIdxMono u hu k), u n * ω n : ℝ) * Complex.I)
            ∂gaussSeqLaw := fun k => by
      rw [charFun_apply_real, integral_map
        (gaussSeq_finsetSum_hasLaw u (Finset.range (fastIdxMono u hu k))).aemeasurable
        (by fun_prop : Continuous fun x : ℝ => Complex.exp ((r : ℂ) * (x : ℂ) * Complex.I)).aestronglyMeasurable]
      simp [Complex.ofReal_mul]
    have hIntLim : charFun (gaussSeqLaw.map (gaussSeqSum u hu)) r =
        ∫ ω, Complex.exp ((r * gaussSeqSum u hu ω : ℝ) * Complex.I) ∂gaussSeqLaw := by
      rw [charFun_apply_real, integral_map hAEM
        (by fun_prop : Continuous fun x : ℝ => Complex.exp ((r : ℂ) * (x : ℂ) * Complex.I)).aestronglyMeasurable]
      simp [Complex.ofReal_mul]
    simp_rw [hIntK]
    rw [hIntLim]
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ (integrable_const 1) ?_ ?_
    · intro k
      exact (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul
          (continuous_finsetSum _ fun n _ => continuous_const.mul (continuous_apply n)))).mul
          continuous_const)).aestronglyMeasurable
    · intro k
      exact ae_of_all _ fun ω => by rw [Complex.norm_exp_ofReal_mul_I]
    · filter_upwards [hConv] with ω hω
      exact (Complex.continuous_exp.tendsto _).comp
        (((Complex.continuous_ofReal.tendsto _).comp (hω.const_mul r)).mul_const Complex.I)
  exact tendsto_nhds_unique hLim2 hLim1

lemma gaussSeqSum_finset_sum {m : ℕ} (cs : Fin m → ℝ) (us : Fin m → ℕ → ℝ)
    (hus : ∀ i : Fin m, Summable (fun n => (us i n) ^ 2))
    (hSum : Summable (fun n => (∑ i : Fin m, cs i * us i n) ^ 2)) :
    gaussSeqSum (fun n => ∑ i : Fin m, cs i * us i n) hSum =ᵐ[gaussSeqLaw]
      fun ω => ∑ i : Fin m, cs i * gaussSeqSum (us i) (hus i) ω := by
  let M : ℕ → ℕ := fun k =>
    max (fastIdxMono (fun n => ∑ i : Fin m, cs i * us i n) hSum k)
      ((Finset.univ : Finset (Fin m)).sup (fun i => fastIdxMono (us i) (hus i) k))
  have hConvSum := gaussSeqSum_tendsto_of_ge hSum M (fun k => le_max_left _ _)
  have hConvEach : ∀ i : Fin m, ∀ᵐ ω ∂gaussSeqLaw,
      Tendsto (fun k => ∑ n ∈ Finset.range (M k), us i n * ω n) atTop
        (𝓝 (gaussSeqSum (us i) (hus i) ω)) := fun i =>
    gaussSeqSum_tendsto_of_ge (hus i) M (fun k =>
      le_trans (Finset.le_sup (f := fun j => fastIdxMono (us j) (hus j) k) (Finset.mem_univ i))
        (le_max_right _ _))
  filter_upwards [hConvSum, ae_all_iff.mpr hConvEach] with ω hS hE
  have hLin : Tendsto (fun k => ∑ i : Fin m, cs i * ∑ n ∈ Finset.range (M k), us i n * ω n) atTop
      (𝓝 (∑ i : Fin m, cs i * gaussSeqSum (us i) (hus i) ω)) :=
    tendsto_finsetSum Finset.univ fun i _ => (hE i).const_mul (cs i)
  have hEqK : ∀ k : ℕ,
      (∑ n ∈ Finset.range (M k), (∑ i : Fin m, cs i * us i n) * ω n) =
      ∑ i : Fin m, cs i * ∑ n ∈ Finset.range (M k), us i n * ω n := fun k => by
    simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  exact tendsto_nhds_unique (hS.congr hEqK) hLin

/-! ### Versions with continuous paths from dyadic hat functions -/

private noncomputable def dyadicPtR (T₀ : ℝ) (m j : ℕ) : ℝ :=
  ((j : ℝ) / (2 : ℝ) ^ m) * T₀

private lemma dyadicPtR_mem_Icc {T₀ : ℝ} (hT₀ : 0 < T₀) (m : ℕ) {j : ℕ} (hj : j ≤ 2 ^ m) :
    dyadicPtR T₀ m j ∈ Set.Icc (0 : ℝ) T₀ := by
  unfold dyadicPtR
  refine ⟨by positivity, ?_⟩
  have hle : (j : ℝ) / (2 : ℝ) ^ m ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast hj
  nlinarith

private noncomputable def dyadicPtIcc (T₀ : ℝ) (hT₀ : 0 < T₀) (m j : ℕ) (hj : j ≤ 2 ^ m) :
    Set.Icc (0 : ℝ) T₀ :=
  ⟨dyadicPtR T₀ m j, dyadicPtR_mem_Icc hT₀ m hj⟩

/-- The tent function `h(x) = max(0, 1 - |x|)`. -/
private def hat1D (x : ℝ) : ℝ := max 0 (1 - |x|)

private lemma hat1D_nonneg (x : ℝ) : 0 ≤ hat1D x := le_max_left _ _

private lemma hat1D_le_one (x : ℝ) : hat1D x ≤ 1 := by
  unfold hat1D; exact max_le zero_le_one (by linarith [abs_nonneg x])

private lemma hat1D_zero : hat1D 0 = 1 := by norm_num [hat1D]

private lemma hat1D_eq_zero_of_one_le {x : ℝ} (hx : 1 ≤ |x|) : hat1D x = 0 := by
  unfold hat1D; exact max_eq_left (by linarith)

/-- Refinement identity for `hat1D`:
`h(x) = h(2x) + (1/2) h(2x - 1) + (1/2) h(2x + 1)` for all real `x`. -/
private lemma hat1D_refinement (x : ℝ) :
    hat1D x = hat1D (2 * x) + (1 / 2 : ℝ) * hat1D (2 * x - 1) + (1 / 2 : ℝ) * hat1D (2 * x + 1) := by
  unfold hat1D
  rcases le_or_gt x (-1) with h1 | h1
  · rw [abs_of_nonpos (by linarith : x ≤ 0), abs_of_nonpos (by linarith : 2 * x ≤ 0),
      abs_of_nonpos (by linarith : 2 * x - 1 ≤ 0), abs_of_nonpos (by linarith : 2 * x + 1 ≤ 0),
      max_eq_left (by linarith), max_eq_left (by linarith),
      max_eq_left (by linarith), max_eq_left (by linarith)]
    ring
  · rcases le_or_gt x (-(1 / 2 : ℝ)) with h2 | h2
    · rw [abs_of_nonpos (by linarith : x ≤ 0), abs_of_nonpos (by linarith : 2 * x ≤ 0),
        abs_of_nonpos (by linarith : 2 * x - 1 ≤ 0), abs_of_nonpos (by linarith : 2 * x + 1 ≤ 0),
        max_eq_right (by linarith), max_eq_left (by linarith),
        max_eq_left (by linarith), max_eq_right (by linarith)]
      ring
    · rcases le_or_gt x 0 with h3 | h3
      · rw [abs_of_nonpos (by linarith : x ≤ 0), abs_of_nonpos (by linarith : 2 * x ≤ 0),
          abs_of_nonpos (by linarith : 2 * x - 1 ≤ 0), abs_of_nonneg (by linarith : 0 ≤ 2 * x + 1),
          max_eq_right (by linarith), max_eq_right (by linarith),
          max_eq_left (by linarith), max_eq_right (by linarith)]
        ring
      · rcases le_or_gt x (1 / 2 : ℝ) with h4 | h4
        · rw [abs_of_nonneg (by linarith : 0 ≤ x), abs_of_nonneg (by linarith : 0 ≤ 2 * x),
            abs_of_nonpos (by linarith : 2 * x - 1 ≤ 0), abs_of_nonneg (by linarith : 0 ≤ 2 * x + 1),
            max_eq_right (by linarith), max_eq_right (by linarith),
            max_eq_right (by linarith), max_eq_left (by linarith)]
          ring
        · rcases le_or_gt x 1 with h5 | h5
          · rw [abs_of_nonneg (by linarith : 0 ≤ x), abs_of_nonneg (by linarith : 0 ≤ 2 * x),
              abs_of_nonneg (by linarith : 0 ≤ 2 * x - 1), abs_of_nonneg (by linarith : 0 ≤ 2 * x + 1),
              max_eq_right (by linarith), max_eq_left (by linarith),
              max_eq_right (by linarith), max_eq_left (by linarith)]
            ring
          · rw [abs_of_nonneg (by linarith : 0 ≤ x), abs_of_nonneg (by linarith : 0 ≤ 2 * x),
              abs_of_nonneg (by linarith : 0 ≤ 2 * x - 1), abs_of_nonneg (by linarith : 0 ≤ 2 * x + 1),
              max_eq_left (by linarith), max_eq_left (by linarith),
              max_eq_left (by linarith), max_eq_left (by linarith)]
            ring

private lemma sum_odd_hat1D_le_one (N : ℕ) (v : ℝ) :
    (∑ j ∈ Finset.range N, hat1D (v - (2 * j + 1 : ℕ))) ≤ 1 := by
  by_cases hex : ∃ j ∈ Finset.range N, 0 < hat1D (v - (2 * j + 1 : ℕ))
  · rcases hex with ⟨j₀, hj₀, hpos⟩
    have hlt1 : |v - ((2 * j₀ + 1 : ℕ) : ℝ)| < 1 := by
      by_contra hge; push Not at hge
      rw [hat1D_eq_zero_of_one_le hge] at hpos; exact lt_irrefl 0 hpos
    have hother : ∀ j ∈ Finset.range N, j ≠ j₀ → hat1D (v - (2 * j + 1 : ℕ)) = 0 := by
      intro j _ hne
      apply hat1D_eq_zero_of_one_le
      have hsep : (2 : ℝ) ≤ |((2 * j + 1 : ℕ) : ℝ) - ((2 * j₀ + 1 : ℕ) : ℝ)| := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hnat : 2 * j + 1 + 2 ≤ 2 * j₀ + 1 := by omega
          have hcast : ((2 * j + 1 : ℕ) : ℝ) + 2 ≤ ((2 * j₀ + 1 : ℕ) : ℝ) := by
            have h' : ((2 * j + 1 + 2 : ℕ) : ℝ) ≤ ((2 * j₀ + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
            rw [Nat.cast_add, Nat.cast_ofNat] at h'; exact h'
          rw [abs_of_nonpos (by linarith)]; linarith
        · have hnat : 2 * j₀ + 1 + 2 ≤ 2 * j + 1 := by omega
          have hcast : ((2 * j₀ + 1 : ℕ) : ℝ) + 2 ≤ ((2 * j + 1 : ℕ) : ℝ) := by
            have h' : ((2 * j₀ + 1 + 2 : ℕ) : ℝ) ≤ ((2 * j + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
            rw [Nat.cast_add, Nat.cast_ofNat] at h'; exact h'
          rw [abs_of_nonneg (by linarith)]; linarith
      have htri : |((2 * j + 1 : ℕ) : ℝ) - ((2 * j₀ + 1 : ℕ) : ℝ)| ≤
          |v - ((2 * j₀ + 1 : ℕ) : ℝ)| + |v - ((2 * j + 1 : ℕ) : ℝ)| := by
        have hEq : ((2 * j + 1 : ℕ) : ℝ) - ((2 * j₀ + 1 : ℕ) : ℝ) =
            (v - ((2 * j₀ + 1 : ℕ) : ℝ)) - (v - ((2 * j + 1 : ℕ) : ℝ)) := by ring
        rw [hEq]; exact abs_sub _ _
      linarith
    rw [Finset.sum_eq_single j₀ hother (fun h => absurd hj₀ h)]
    exact hat1D_le_one _
  · push Not at hex
    have hzero : ∀ j ∈ Finset.range N, hat1D (v - (2 * j + 1 : ℕ)) = 0 :=
      fun j hj => le_antisymm (hex j hj) (hat1D_nonneg _)
    rw [Finset.sum_eq_zero hzero]; exact zero_le_one

/-- Difference between consecutive dyadic hat interpolants on `[0, N]`. -/
private lemma hat_interp_refinement_sub (N : ℕ) (f : ℕ → ℝ) (u : ℝ) (hu0 : 0 ≤ u) (huN : u ≤ N) :
    (∑ k ∈ Finset.range (2 * N + 1), f k * hat1D (2 * u - k)) -
      (∑ j ∈ Finset.range (N + 1), f (2 * j) * hat1D (u - j)) =
    ∑ j ∈ Finset.range N,
      (f (2 * j + 1) - (f (2 * j) + f (2 * j + 2)) / 2) * hat1D (2 * u - (2 * j + 1 : ℕ)) := by
  -- Split the range (2*N + 1) sum into even indices 2*j (j ≤ N) and odd indices 2*j + 1 (j < N)
  have hEvenOdd : ∀ (g : ℕ → ℝ) (M : ℕ),
      (∑ k ∈ Finset.range (2 * M + 1), g k) =
        (∑ j ∈ Finset.range (M + 1), g (2 * j)) +
        (∑ j ∈ Finset.range M, g (2 * j + 1)) := by
    intro g M
    induction M with
    | zero => simp
    | succ n ih =>
      have h1 : 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 := by omega
      have h2 : 2 * n + 1 + 1 = 2 * (n + 1) := by omega
      rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, ih, h2,
        Finset.sum_range_succ (fun j => g (2 * j)) (n + 1),
        Finset.sum_range_succ (fun j => g (2 * j + 1)) n]
      ring
  rw [hEvenOdd (fun k => f k * hat1D (2 * u - k)) N]
  -- Expand each coarse hat via hat1D_refinement
  have hCoarse : (∑ j ∈ Finset.range (N + 1), f (2 * j) * hat1D (u - j)) =
      (∑ j ∈ Finset.range (N + 1), f (2 * j) * hat1D (2 * u - (2 * j : ℕ))) +
      (∑ j ∈ Finset.range N, ((f (2 * j) + f (2 * j + 2)) / 2) * hat1D (2 * u - (2 * j + 1 : ℕ))) := by
    have hExp : ∀ j : ℕ, f (2 * j) * hat1D (u - j) =
        f (2 * j) * hat1D (2 * u - (2 * j : ℕ)) +
        (1 / 2 : ℝ) * f (2 * j) * hat1D (2 * u - (2 * j + 1 : ℕ)) +
        (1 / 2 : ℝ) * f (2 * j) * hat1D (2 * u - ((2 * j : ℝ) - 1)) := by
      intro j
      have hr := hat1D_refinement (u - (j : ℝ))
      have h1 : 2 * (u - (j : ℝ)) = 2 * u - ((2 * j : ℕ) : ℝ) := by push_cast; ring
      have h2 : 2 * (u - (j : ℝ)) - 1 = 2 * u - ((2 * j + 1 : ℕ) : ℝ) := by push_cast; ring
      have h3 : 2 * (u - (j : ℝ)) + 1 = 2 * u - ((2 * j : ℝ) - 1) := by ring
      rw [h2, h3, h1] at hr
      rw [hr]; ring
    simp_rw [hExp, Finset.sum_add_distrib]
    -- Boundary terms vanish: at j = N, 2*u - (2*N + 1) ≤ -1; at j = 0, 2*u + 1 ≥ 1
    have hRightEnd : hat1D (2 * u - ((2 * N + 1 : ℕ) : ℝ)) = 0 := by
      apply hat1D_eq_zero_of_one_le
      push_cast
      rw [abs_of_nonpos (by linarith)]; linarith
    have hLeftEnd : hat1D (2 * u - ((2 * (0 : ℕ) : ℝ) - 1)) = 0 := by
      apply hat1D_eq_zero_of_one_le
      simp only [Nat.cast_zero, mul_zero, zero_sub, sub_neg_eq_add]
      rw [abs_of_nonneg (by linarith)]; linarith
    have hSum1 : (∑ j ∈ Finset.range (N + 1),
        (1 / 2 : ℝ) * f (2 * j) * hat1D (2 * u - ((2 * j + 1 : ℕ) : ℝ))) =
        ∑ j ∈ Finset.range N, (1 / 2 : ℝ) * f (2 * j) * hat1D (2 * u - ((2 * j + 1 : ℕ) : ℝ)) := by
      rw [Finset.sum_range_succ, hRightEnd, mul_zero, add_zero]
    have hSum2 : (∑ j ∈ Finset.range (N + 1),
        (1 / 2 : ℝ) * f (2 * j) * hat1D (2 * u - ((2 * j : ℝ) - 1))) =
        ∑ j ∈ Finset.range N, (1 / 2 : ℝ) * f (2 * j + 2) * hat1D (2 * u - ((2 * j + 1 : ℕ) : ℝ)) := by
      rw [Finset.sum_range_succ', hLeftEnd, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      have harg : (2 * (j + 1) : ℕ) = 2 * j + 2 := by omega
      have harg2 : (2 * ((j + 1 : ℕ) : ℝ) - 1) = ((2 * j + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [harg, harg2]
    rw [hSum1, hSum2, add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hCoarse]
  have hCancel : (∑ j ∈ Finset.range (N + 1), f (2 * j) * hat1D (2 * u - (2 * j : ℕ))) +
      (∑ j ∈ Finset.range N, f (2 * j + 1) * hat1D (2 * u - (2 * j + 1 : ℕ))) -
      ((∑ j ∈ Finset.range (N + 1), f (2 * j) * hat1D (2 * u - (2 * j : ℕ))) +
      (∑ j ∈ Finset.range N, ((f (2 * j) + f (2 * j + 2)) / 2) * hat1D (2 * u - (2 * j + 1 : ℕ)))) =
      (∑ j ∈ Finset.range N, f (2 * j + 1) * hat1D (2 * u - (2 * j + 1 : ℕ))) -
      (∑ j ∈ Finset.range N, ((f (2 * j) + f (2 * j + 2)) / 2) * hat1D (2 * u - (2 * j + 1 : ℕ))) := by
    ring
  rw [hCancel, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- Dyadic hat basis element in `C(Set.Icc 0 T₀, ℝ)`. -/
private noncomputable def dyadicHat (T₀ : ℝ) (m j : ℕ) : C(Set.Icc (0 : ℝ) T₀, ℝ) :=
  ⟨fun t => hat1D (((2 : ℝ) ^ m / T₀) * (t : ℝ) - (j : ℝ)),
    (continuous_const.max (continuous_const.sub (continuous_abs.comp
      ((continuous_const.mul continuous_subtype_val).sub continuous_const))))⟩

private lemma dyadicHat_eval_grid {T₀ : ℝ} (hT₀ : 0 < T₀) (m j k : ℕ) (hk : k ≤ 2 ^ m) :
    dyadicHat T₀ m j (dyadicPtIcc T₀ hT₀ m k hk) = if j = k then 1 else 0 := by
  change hat1D (((2 : ℝ) ^ m / T₀) * (((k : ℝ) / (2 : ℝ) ^ m) * T₀) - (j : ℝ)) = if j = k then 1 else 0
  have hmul : (2 : ℝ) ^ m / T₀ * ((k : ℝ) / (2 : ℝ) ^ m * T₀) = (k : ℝ) := by
    field_simp [hT₀.ne', (pow_pos (by norm_num : (0 : ℝ) < 2) m).ne']
  rw [hmul]
  by_cases hjk : j = k
  · subst hjk; rw [ite_eq_left rfl, sub_self, hat1D_zero]
  · rw [ite_eq_right hjk]
    apply hat1D_eq_zero_of_one_le
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · have h1 : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
      rw [abs_of_nonneg (by linarith)]; linarith
    · have h1 : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hgt
      rw [abs_of_nonpos (by linarith)]; linarith

/-- Dyadic piecewise linear interpolant of a process `X : Set.Icc 0 T₀ → Ω → ℝ`, with values in `C(Set.Icc 0 T₀, ℝ)`. -/
private noncomputable def dyadicInterp {Ω : Type*} (T₀ : ℝ) (hT₀ : 0 < T₀)
    (X : Set.Icc (0 : ℝ) T₀ → Ω → ℝ) (m : ℕ) (ω : Ω) : C(Set.Icc (0 : ℝ) T₀, ℝ) :=
  ∑ j ∈ Finset.range (2 ^ m + 1),
    (if hj : j ≤ 2 ^ m then X (dyadicPtIcc T₀ hT₀ m j hj) ω else 0) • dyadicHat T₀ m j

private lemma dyadicInterp_eval_grid {Ω : Type*} (T₀ : ℝ) (hT₀ : 0 < T₀)
    (X : Set.Icc (0 : ℝ) T₀ → Ω → ℝ) (m k : ℕ) (hk : k ≤ 2 ^ m) (ω : Ω) :
    dyadicInterp T₀ hT₀ X m ω (dyadicPtIcc T₀ hT₀ m k hk) = X (dyadicPtIcc T₀ hT₀ m k hk) ω := by
  unfold dyadicInterp
  rw [ContinuousMap.coe_sum, Finset.sum_apply]
  have hk_mem : k ∈ Finset.range (2 ^ m + 1) := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_eq_single k]
  · simp only [ContinuousMap.smul_apply, smul_eq_mul, dyadicHat_eval_grid hT₀ m k k hk,
      dite_eq_left hk, ite_true, mul_one]
  · intro j _ hne
    simp only [ContinuousMap.smul_apply, smul_eq_mul, dyadicHat_eval_grid hT₀ m j k hk,
      ite_eq_right hne, mul_zero]
  · intro hnot; exact absurd hk_mem hnot

private lemma dyadicInterp_succ_norm_le {Ω : Type*} (T₀ : ℝ) (hT₀ : 0 < T₀)
    (X : Set.Icc (0 : ℝ) T₀ → Ω → ℝ) (m : ℕ) (ω : Ω) :
    ‖dyadicInterp T₀ hT₀ X (m + 1) ω - dyadicInterp T₀ hT₀ X m ω‖ ≤
      (Finset.range (2 ^ m)).sup' (Finset.nonempty_range_iff.mpr (by positivity))
        (fun j => |if hj : j < 2 ^ m then
          X (dyadicPtIcc T₀ hT₀ (m + 1) (2 * j + 1) (by rw [pow_succ]; omega)) ω -
            (X (dyadicPtIcc T₀ hT₀ m j (by omega)) ω +
             X (dyadicPtIcc T₀ hT₀ m (j + 1) (by omega)) ω) / 2 else 0|) := by
  set M : ℝ := (Finset.range (2 ^ m)).sup' (Finset.nonempty_range_iff.mpr (by positivity))
    (fun j => |if hj : j < 2 ^ m then
      X (dyadicPtIcc T₀ hT₀ (m + 1) (2 * j + 1) (by rw [pow_succ]; omega)) ω -
        (X (dyadicPtIcc T₀ hT₀ m j (by omega)) ω +
         X (dyadicPtIcc T₀ hT₀ m (j + 1) (by omega)) ω) / 2 else 0|)
  have hM_nn : 0 ≤ M := by
    have h0 : (0 : ℕ) ∈ Finset.range (2 ^ m) := Finset.mem_range.mpr (by positivity)
    exact le_trans (abs_nonneg _) (Finset.le_sup' (f := fun j => |if hj : j < 2 ^ m then
      X (dyadicPtIcc T₀ hT₀ (m + 1) (2 * j + 1) (by rw [pow_succ]; omega)) ω -
        (X (dyadicPtIcc T₀ hT₀ m j (by omega)) ω +
         X (dyadicPtIcc T₀ hT₀ m (j + 1) (by omega)) ω) / 2 else 0|) h0)
  rw [ContinuousMap.norm_le _ hM_nn]
  intro t
  rw [ContinuousMap.sub_apply, Real.norm_eq_abs]
  let f : ℕ → ℝ := fun k =>
    if hk : k ≤ 2 ^ (m + 1) then X (dyadicPtIcc T₀ hT₀ (m + 1) k hk) ω else 0
  set u : ℝ := ((2 : ℝ) ^ m / T₀) * (t : ℝ)
  have hu0 : 0 ≤ u := mul_nonneg (by positivity) t.2.1
  have huN : u ≤ (2 ^ m : ℕ) := by
    dsimp only [u]; push_cast
    have hle : (t : ℝ) / T₀ ≤ 1 := (div_le_one hT₀).mpr t.2.2
    calc (2 : ℝ) ^ m / T₀ * (t : ℝ) = (2 : ℝ) ^ m * ((t : ℝ) / T₀) := by ring
      _ ≤ (2 : ℝ) ^ m * 1 := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = (2 : ℝ) ^ m := mul_one _
  have h2u : 2 * u = ((2 : ℝ) ^ (m + 1) / T₀) * (t : ℝ) := by
    dsimp only [u]; rw [pow_succ]; ring
  have hPtEq : ∀ (j : ℕ) (hj : j ≤ 2 ^ m),
      dyadicPtIcc T₀ hT₀ (m + 1) (2 * j) (by rw [pow_succ]; omega) = dyadicPtIcc T₀ hT₀ m j hj := by
    intro j hj
    ext; simp only [dyadicPtIcc, dyadicPtR, Nat.cast_mul, Nat.cast_ofNat, pow_succ]
    field_simp [(pow_pos (by norm_num : (0 : ℝ) < 2) m).ne']
  have hLHS1 : dyadicInterp T₀ hT₀ X (m + 1) ω t =
      ∑ k ∈ Finset.range (2 * 2 ^ m + 1), f k * hat1D (2 * u - k) := by
    unfold dyadicInterp
    rw [ContinuousMap.coe_sum, Finset.sum_apply]
    have hRange : Finset.range (2 ^ (m + 1) + 1) = Finset.range (2 * 2 ^ m + 1) := by
      congr 1; rw [pow_succ]; ring
    refine Finset.sum_congr hRange fun k _ => ?_
    change (if hk : k ≤ 2 ^ (m + 1) then X (dyadicPtIcc T₀ hT₀ (m + 1) k hk) ω else 0) *
      hat1D (((2 : ℝ) ^ (m + 1) / T₀) * (t : ℝ) - (k : ℝ)) = f k * hat1D (2 * u - k)
    rw [h2u]
  have hLHS2 : dyadicInterp T₀ hT₀ X m ω t =
      ∑ j ∈ Finset.range (2 ^ m + 1), f (2 * j) * hat1D (u - j) := by
    unfold dyadicInterp
    rw [ContinuousMap.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    change (if hj : j ≤ 2 ^ m then X (dyadicPtIcc T₀ hT₀ m j hj) ω else 0) *
      hat1D (u - (j : ℝ)) = f (2 * j) * hat1D (u - (j : ℝ))
    congr 1
    by_cases hj : j ≤ 2 ^ m
    · have h2j : 2 * j ≤ 2 ^ (m + 1) := by rw [pow_succ]; omega
      dsimp only [f]
      rw [dite_eq_left hj, dite_eq_left h2j, hPtEq j hj]
    · have h2j : ¬ 2 * j ≤ 2 ^ (m + 1) := by rw [pow_succ]; omega
      dsimp only [f]
      rw [dite_eq_right hj, dite_eq_right h2j]
  rw [hLHS1, hLHS2, hat_interp_refinement_sub (2 ^ m) f u hu0 huN]
  calc |∑ j ∈ Finset.range (2 ^ m),
          (f (2 * j + 1) - (f (2 * j) + f (2 * j + 2)) / 2) * hat1D (2 * u - (2 * j + 1 : ℕ))|
      ≤ ∑ j ∈ Finset.range (2 ^ m),
          |(f (2 * j + 1) - (f (2 * j) + f (2 * j + 2)) / 2) * hat1D (2 * u - (2 * j + 1 : ℕ))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range (2 ^ m), M * hat1D (2 * u - (2 * j + 1 : ℕ)) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hjlt : j < 2 ^ m := Finset.mem_range.mp hj
        rw [abs_mul, abs_of_nonneg (hat1D_nonneg _)]
        refine mul_le_mul_of_nonneg_right ?_ (hat1D_nonneg _)
        have hEqTerm : f (2 * j + 1) - (f (2 * j) + f (2 * j + 2)) / 2 =
            if hj' : j < 2 ^ m then
              X (dyadicPtIcc T₀ hT₀ (m + 1) (2 * j + 1) (by rw [pow_succ]; omega)) ω -
                (X (dyadicPtIcc T₀ hT₀ m j (by omega)) ω +
                 X (dyadicPtIcc T₀ hT₀ m (j + 1) (by omega)) ω) / 2 else 0 := by
          have h1 : 2 * j + 1 ≤ 2 ^ (m + 1) := by rw [pow_succ]; omega
          have h2 : 2 * j ≤ 2 ^ (m + 1) := by rw [pow_succ]; omega
          have h3 : 2 * j + 2 ≤ 2 ^ (m + 1) := by rw [pow_succ]; omega
          have h2j2 : dyadicPtIcc T₀ hT₀ (m + 1) (2 * j + 2) h3 =
              dyadicPtIcc T₀ hT₀ m (j + 1) (by omega) := by
            have := hPtEq (j + 1) (by omega)
            simpa [show 2 * (j + 1) = 2 * j + 2 by omega] using this
          simp only [f, dite_eq_left h1, dite_eq_left h2, dite_eq_left h3, dite_eq_left hjlt,
            hPtEq j (by omega), h2j2]
        rw [hEqTerm]
        exact Finset.le_sup' (f := fun j => |if hj : j < 2 ^ m then
          X (dyadicPtIcc T₀ hT₀ (m + 1) (2 * j + 1) (by rw [pow_succ]; omega)) ω -
            (X (dyadicPtIcc T₀ hT₀ m j (by omega)) ω +
             X (dyadicPtIcc T₀ hT₀ m (j + 1) (by omega)) ω) / 2 else 0|) hj
    _ = M * ∑ j ∈ Finset.range (2 ^ m), hat1D (2 * u - (2 * j + 1 : ℕ)) := by
        rw [← Finset.mul_sum]
    _ ≤ M * 1 := mul_le_mul_of_nonneg_left (sum_odd_hat1D_le_one (2 ^ m) (2 * u)) hM_nn
    _ = M := mul_one M

/-- `2^{-(m+1)/4} √(2 log(2 * 2^m))` is summable over `m : ℕ`. -/
private lemma summable_dyadic_chaining_quarter :
    Summable (fun m : ℕ =>
      ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ (m + 1) * Real.sqrt (2 * Real.log (2 * ((2 ^ m : ℕ) : ℝ)))) := by
  have hr : (2 : ℝ) ^ (-(1 / 4 : ℝ)) < 1 := by
    rw [Real.rpow_neg zero_le_two]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two (by norm_num))
  have hr_pos : 0 < (2 : ℝ) ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos zero_lt_two _
  -- Use comparison with a geometric series q^m where q = 2^{-1/8} < 1
  set q : ℝ := (2 : ℝ) ^ (-(1 / 8 : ℝ))
  have hq_pos : 0 < q := Real.rpow_pos_of_pos zero_lt_two _
  have hq_lt1 : q < 1 := by
    dsimp [q]; rw [Real.rpow_neg zero_le_two]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two (by norm_num))
  have hq_sq : q * q = (2 : ℝ) ^ (-(1 / 4 : ℝ)) := by
    dsimp [q]; rw [← Real.rpow_add zero_lt_two]; congr 1; norm_num
  -- Bound √(2 log(2 * 2^m)) ≤ 2 * (m + 1) and q^(m+1) * (m + 1) is bounded by a constant
  have hBound : ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ,
      ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ (m + 1) * Real.sqrt (2 * Real.log (2 * ((2 ^ m : ℕ) : ℝ))) ≤
        C * q ^ m := by
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
    have hq_inv : 1 < q⁻¹ := one_lt_inv₀ hq_pos |>.mpr hq_lt1
    have hlog_inv_pos : 0 < Real.log (q⁻¹) := Real.log_pos hq_inv
    refine ⟨2 / Real.log (q⁻¹), by positivity, fun m => ?_⟩
    have hLogEq : Real.log (2 * ((2 ^ m : ℕ) : ℝ)) = ((m + 1 : ℕ) : ℝ) * Real.log 2 := by
      have hpow : 2 * ((2 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ (m + 1) := by push_cast; rw [pow_succ]; ring
      rw [hpow, Real.log_pow]
    have hSqrtLe : Real.sqrt (2 * Real.log (2 * ((2 ^ m : ℕ) : ℝ))) ≤ 2 * ((m + 1 : ℕ) : ℝ) := by
      rw [hLogEq]
      have h1 : 2 * (((m + 1 : ℕ) : ℝ) * Real.log 2) ≤ (2 * ((m + 1 : ℕ) : ℝ)) ^ 2 := by
        have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        nlinarith
      exact (Real.sqrt_le_iff.mpr ⟨by positivity, h1⟩)
    -- q^(m+1) * (m + 1) ≤ (Real.log (q⁻¹))⁻¹ since (m + 1) log(q⁻¹) ≤ exp((m+1) log(q⁻¹)) = (q⁻¹)^(m+1)
    have hExp : ((m + 1 : ℕ) : ℝ) * Real.log (q⁻¹) ≤ (q⁻¹) ^ (m + 1) := by
      have h1 := Real.add_one_le_exp (((m + 1 : ℕ) : ℝ) * Real.log (q⁻¹))
      have h2 : Real.exp (((m + 1 : ℕ) : ℝ) * Real.log (q⁻¹)) = (q⁻¹) ^ (m + 1) := by
        rw [← Real.log_pow, Real.exp_log (pow_pos (inv_pos.mpr hq_pos) _)]
      linarith
    have hqm : q ^ (m + 1) * ((m + 1 : ℕ) : ℝ) ≤ (Real.log (q⁻¹))⁻¹ := by
      have hmul := mul_le_mul_of_nonneg_left hExp (pow_nonneg hq_pos.le (m + 1))
      have hcancel : q ^ (m + 1) * (q⁻¹) ^ (m + 1) = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hq_pos.ne', one_pow]
      have hprod : q ^ (m + 1) * ((m + 1 : ℕ) : ℝ) * Real.log (q⁻¹) ≤ 1 := by
        linarith [show q ^ (m + 1) * (((m + 1 : ℕ) : ℝ) * Real.log (q⁻¹)) =
          q ^ (m + 1) * ((m + 1 : ℕ) : ℝ) * Real.log (q⁻¹) by ring]
      rw [← one_div, le_div_iff₀ hlog_inv_pos]
      exact hprod
    have hPowSplit : ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ (m + 1) = q ^ (m + 1) * q ^ (m + 1) := by
      rw [← hq_sq, mul_pow]
    have hqle : q ^ (m + 1) ≤ q ^ m := by
      rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hq_pos.le m) hq_lt1.le
    calc ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ (m + 1) * Real.sqrt (2 * Real.log (2 * ((2 ^ m : ℕ) : ℝ)))
        ≤ (q ^ (m + 1) * q ^ (m + 1)) * (2 * ((m + 1 : ℕ) : ℝ)) := by
          rw [hPowSplit]; exact mul_le_mul_of_nonneg_left hSqrtLe (by positivity)
      _ = 2 * (q ^ (m + 1) * ((m + 1 : ℕ) : ℝ)) * q ^ (m + 1) := by ring
      _ ≤ 2 * (Real.log (q⁻¹))⁻¹ * q ^ m := by
          have h1 := mul_le_mul_of_nonneg_left hqm (by norm_num : (0 : ℝ) ≤ 2)
          exact mul_le_mul h1 hqle (pow_nonneg hq_pos.le _) (by positivity)
      _ = (2 / Real.log (q⁻¹)) * q ^ m := by ring
  obtain ⟨C, _, hle⟩ := hBound
  refine Summable.of_nonneg_of_le (fun m => by positivity) hle ?_
  exact (summable_geometric_of_lt_one hq_pos.le hq_lt1).mul_left C

/-- Versions with continuous paths on `(ℕ → ℝ, gaussSeqLaw)`. Let `u t ∈ ℓ²(ℕ)` for `t ∈ [0, T₀]` with
`∑' n, (u t n - u s n)² ≤ C_inc √|t - s|`. Then there is an almost everywhere measurable map
`Y : (ℕ → ℝ) → C(Set.Icc 0 T₀, ℝ)` such that, for every fixed `t`, `Y(t)` agrees almost surely with the Gaussian series
`gaussSeqSum (u t) (hu t)`. -/
lemma exists_continuous_gaussian_of_seq_family
    {T₀ : ℝ} (hT₀ : 0 < T₀)
    (u : Set.Icc (0 : ℝ) T₀ → ℕ → ℝ)
    (hu : ∀ t : Set.Icc (0 : ℝ) T₀, Summable (fun n => (u t n) ^ 2))
    (C_inc : ℝ) (hC_pos : 0 < C_inc)
    (hInc : ∀ t s : Set.Icc (0 : ℝ) T₀,
      Summable (fun n => (u t n - u s n) ^ 2) ∧
      (∑' n, (u t n - u s n) ^ 2) ≤ C_inc * Real.sqrt |(t : ℝ) - (s : ℝ)|) :
    ∃ (Y : (ℕ → ℝ) → C(Set.Icc (0 : ℝ) T₀, ℝ)),
      (∀ [MeasurableSpace (C(Set.Icc (0 : ℝ) T₀, ℝ))]
         [BorelSpace (C(Set.Icc (0 : ℝ) T₀, ℝ))],
        AEMeasurable Y gaussSeqLaw) ∧
      (∀ t : Set.Icc (0 : ℝ) T₀,
        (fun ω => Y ω t) =ᵐ[gaussSeqLaw] gaussSeqSum (u t) (hu t)) := by
  classical
  let X : Set.Icc (0 : ℝ) T₀ → (ℕ → ℝ) → ℝ :=
    fun t ω => gaussSeqSum (u t) (hu t) ω
  -- The law of the increments X t - X s
  have hX_sub_law : ∀ t s : Set.Icc (0 : ℝ) T₀,
      ∃ v : NNReal, (v : ℝ) ≤ C_inc * Real.sqrt |(t : ℝ) - (s : ℝ)| ∧
        HasLaw (fun ω => X t ω - X s ω) (gaussianReal 0 v) gaussSeqLaw := by
    intro t s
    obtain ⟨hS, hLe⟩ := hInc t s
    set v : NNReal := NNReal.mk (∑' n, (u t n - u s n) ^ 2)
      (tsum_nonneg fun _ => sq_nonneg _)
    refine ⟨v, hLe, ?_⟩
    have hSum2 : Summable (fun n => (∑ i : Fin 2, (![1, -1] : Fin 2 → ℝ) i *
        (![u t, u s] : Fin 2 → ℕ → ℝ) i n) ^ 2) := by
      refine hS.congr fun n => ?_; simp [Fin.sum_univ_two]; ring
    have hAeEq0 := gaussSeqSum_finset_sum (![1, -1] : Fin 2 → ℝ)
      (![u t, u s]) (fun i => by fin_cases i <;> [exact hu t; exact hu s]) hSum2
    have hLawSum := gaussSeqSum_hasLaw hSum2
    have hVarEq : NNReal.mk (∑' n, (∑ i : Fin 2, (![1, -1] : Fin 2 → ℝ) i *
        (![u t, u s] : Fin 2 → ℕ → ℝ) i n) ^ 2)
        (tsum_nonneg fun _ => sq_nonneg _) = v := by
      ext; dsimp [v]; congr 1; funext n; simp [Fin.sum_univ_two]; ring
    rw [hVarEq] at hLawSum
    have hAeEq : gaussSeqSum _ hSum2 =ᵐ[gaussSeqLaw] (fun ω => X t ω - X s ω) := by
      filter_upwards [hAeEq0] with ω hω
      rw [hω, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, neg_mul]
      change X t ω + -(X s ω) = X t ω - X s ω
      ring
    exact hLawSum.congr hAeEq.symm
  -- Dyadic midpoint differences Ym m j = X(mid) - (X(left) + X(right))/2 are centered Gaussian
  let Ym : ℕ → ℕ → (ℕ → ℝ) → ℝ := fun m j ω =>
    if hj : j < 2 ^ m then
      X (dyadicPtIcc T₀ hT₀ (m + 1) (2 * j + 1) (by rw [pow_succ]; omega)) ω -
        (X (dyadicPtIcc T₀ hT₀ m j (by omega)) ω +
         X (dyadicPtIcc T₀ hT₀ m (j + 1) (by omega)) ω) / 2
    else 0
  have hY_law : ∀ (m : ℕ) (j : ℕ), j < 2 ^ m →
      ∃ v : NNReal,
        (v : ℝ) ≤ (Real.sqrt C_inc * T₀ ^ ((1 : ℝ) / 4) * ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ (m + 1)) ^ 2 ∧
        HasLaw (Ym m j) (gaussianReal 0 v) gaussSeqLaw := by
    intro m j hj
    set tM := dyadicPtIcc T₀ hT₀ (m + 1) (2 * j + 1) (by rw [pow_succ]; omega)
    set tL := dyadicPtIcc T₀ hT₀ m j (by omega)
    set tR := dyadicPtIcc T₀ hT₀ m (j + 1) (by omega)
    let ts : Fin 3 → Set.Icc (0 : ℝ) T₀ := ![tM, tL, tR]
    let cs : Fin 3 → ℝ := ![1, -(1 / 2 : ℝ), -(1 / 2 : ℝ)]
    have hML := hInc tM tL
    have hMR := hInc tM tR
    have hSum3 : Summable (fun n : ℕ => (∑ i : Fin 3, cs i * u (ts i) n) ^ 2) := by
      refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_)
        ((hML.1.mul_left (1 / 2)).add (hMR.1.mul_left (1 / 2)))
      simp only [Fin.sum_univ_three, cs, ts, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      nlinarith [sq_nonneg (u tL n - u tR n)]
    set v : NNReal := NNReal.mk (∑' n, (∑ i : Fin 3, cs i * u (ts i) n) ^ 2)
      (tsum_nonneg fun _ => sq_nonneg _)
    have hAeEq3 := gaussSeqSum_finset_sum cs (fun i => u (ts i)) (fun i => hu (ts i)) hSum3
    have hLaw : HasLaw (fun ω => ∑ i : Fin 3, cs i * X (ts i) ω) (gaussianReal 0 v) gaussSeqLaw :=
      (gaussSeqSum_hasLaw hSum3).congr hAeEq3.symm
    have hFunEq : Ym m j = fun ω => ∑ i : Fin 3, cs i * X (ts i) ω := by
      funext ω; simp only [Ym, dite_eq_left hj, Fin.sum_univ_three, cs, ts, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      ring
    have hDistL : |(tM : ℝ) - (tL : ℝ)| = T₀ / (2 : ℝ) ^ (m + 1) := by
      have hEq : (tM : ℝ) - (tL : ℝ) = T₀ / (2 : ℝ) ^ (m + 1) := by
        simp only [tM, tL, dyadicPtIcc, dyadicPtR, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
          Nat.cast_one, pow_succ]
        field_simp [(pow_pos (by norm_num : (0 : ℝ) < 2) m).ne']
        ring
      rw [hEq, abs_of_pos (by positivity)]
    have hDistR : |(tM : ℝ) - (tR : ℝ)| = T₀ / (2 : ℝ) ^ (m + 1) := by
      have hEq : (tM : ℝ) - (tR : ℝ) = -(T₀ / (2 : ℝ) ^ (m + 1)) := by
        simp only [tM, tR, dyadicPtIcc, dyadicPtR, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
          Nat.cast_one, pow_succ]
        field_simp [(pow_pos (by norm_num : (0 : ℝ) < 2) m).ne']
        ring
      rw [hEq, abs_neg, abs_of_pos (by positivity)]
    have hv_le : (v : ℝ) ≤ C_inc * Real.sqrt (T₀ / (2 : ℝ) ^ (m + 1)) := by
      change (∑' n, (∑ i : Fin 3, cs i * u (ts i) n) ^ 2) ≤ _
      have hPt : ∀ n : ℕ, (∑ i : Fin 3, cs i * u (ts i) n) ^ 2 ≤
          (1 / 2 : ℝ) * (u tM n - u tL n) ^ 2 +
          (1 / 2 : ℝ) * (u tM n - u tR n) ^ 2 := fun n => by
        simp only [Fin.sum_univ_three, cs, ts, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        nlinarith [sq_nonneg (u tL n - u tR n)]
      have hSumLe := Summable.tsum_le_tsum hPt hSum3
        ((hML.1.mul_left (1 / 2)).add (hMR.1.mul_left (1 / 2)))
      rw [Summable.tsum_add (hML.1.mul_left _) (hMR.1.mul_left _), tsum_mul_left, tsum_mul_left] at hSumLe
      rw [hDistL] at hML
      rw [hDistR] at hMR
      linarith [hML.2, hMR.2]
    have hSqEq : (Real.sqrt C_inc * T₀ ^ ((1 : ℝ) / 4) * ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ (m + 1)) ^ 2 =
        C_inc * Real.sqrt (T₀ / (2 : ℝ) ^ (m + 1)) := by
      have hT : (T₀ ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt T₀ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (T₀ ^ ((1 : ℝ) / 4)) 2,
          ← Real.rpow_mul hT₀.le]; congr 1; norm_num
      have h2 : (((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ (m + 1)) ^ 2 = (Real.sqrt ((2 : ℝ) ^ (m + 1)))⁻¹ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity), ← pow_mul,
          ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ((m + 1) * 2),
          ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast (2 : ℝ) (m + 1),
          ← Real.rpow_mul zero_le_two]
        congr 1; push_cast; ring
      rw [mul_pow, mul_pow, Real.sq_sqrt hC_pos.le, hT, h2, Real.sqrt_div hT₀.le, div_eq_mul_inv, mul_assoc]
    rw [← hFunEq] at hLaw
    exact ⟨v, hv_le.trans_eq hSqEq.symm, hLaw⟩
  let M_seq : ℕ → (ℕ → ℝ) → ℝ := fun m ω =>
    (Finset.range (2 ^ m)).sup' (Finset.nonempty_range_iff.mpr (by positivity))
      (fun j => |Ym m j ω|)
  have hM_bound : ∀ m : ℕ,
      Integrable (M_seq m) gaussSeqLaw ∧
      (∫ ω, M_seq m ω ∂gaussSeqLaw) ≤
        (Real.sqrt C_inc * T₀ ^ ((1 : ℝ) / 4)) *
          (((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ (m + 1) * Real.sqrt (2 * Real.log (2 * ((2 ^ m : ℕ) : ℝ)))) := by
    intro m
    set σ_m : ℝ := Real.sqrt C_inc * T₀ ^ ((1 : ℝ) / 4) * ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ (m + 1)
    have hσ_pos : 0 < σ_m := by positivity
    let v_m : ℕ → NNReal := fun j =>
      if hj : j < 2 ^ m then Classical.choose (hY_law m j hj) else 0
    have hv_m : ∀ j ∈ Finset.range (2 ^ m), (v_m j : ℝ) ≤ σ_m ^ 2 := fun j hj => by
      have hj' := Finset.mem_range.mp hj
      dsimp only [v_m]; rw [dite_eq_left hj']
      exact (Classical.choose_spec (hY_law m j hj')).1
    have hL_m : ∀ j ∈ Finset.range (2 ^ m), HasLaw (Ym m j) (gaussianReal 0 (v_m j)) gaussSeqLaw :=
      fun j hj => by
        have hj' := Finset.mem_range.mp hj
        dsimp only [v_m]; rw [dite_eq_left hj']
        exact (Classical.choose_spec (hY_law m j hj')).2
    have hMax := finite_gaussian_max_upper_bound_proof gaussSeqLaw (Finset.range (2 ^ m))
      (Finset.nonempty_range_iff.mpr (by positivity)) σ_m hσ_pos v_m hv_m (Ym m) hL_m
    refine ⟨hMax.1, ?_⟩
    have hCard : ((Finset.range (2 ^ m)).card : ℝ) = ((2 ^ m : ℕ) : ℝ) := by simp
    have hMax2 := hMax.2.1
    rw [hCard] at hMax2
    linarith [hMax2, show σ_m * Real.sqrt (2 * Real.log (2 * ((2 ^ m : ℕ) : ℝ))) =
      (Real.sqrt C_inc * T₀ ^ ((1 : ℝ) / 4)) *
        (((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ (m + 1) * Real.sqrt (2 * Real.log (2 * ((2 ^ m : ℕ) : ℝ)))) by
      dsimp [σ_m]; ring]
  have hM_nn : ∀ m ω, 0 ≤ M_seq m ω := fun m ω => by
    have h0 : (0 : ℕ) ∈ Finset.range (2 ^ m) := Finset.mem_range.mpr (by positivity)
    exact le_trans (abs_nonneg _) (Finset.le_sup' (f := fun j => |Ym m j ω|) h0)
  have hSumM_ae : ∀ᵐ ω ∂gaussSeqLaw, Summable (fun m => M_seq m ω) := by
    have hLsum_lt_top : (∫⁻ ω, ∑' m : ℕ, ENNReal.ofReal (M_seq m ω) ∂gaussSeqLaw) < ⊤ := by
      rw [lintegral_tsum (f := fun m ω => ENNReal.ofReal (M_seq m ω)) (fun m =>
        (ENNReal.measurable_ofReal.comp_aemeasurable (hM_bound m).1.aemeasurable))]
      have hEach : ∀ m : ℕ, (∫⁻ ω, ENNReal.ofReal (M_seq m ω) ∂gaussSeqLaw) ≤
          ENNReal.ofReal ((Real.sqrt C_inc * T₀ ^ ((1 : ℝ) / 4)) *
            (((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ (m + 1) *
              Real.sqrt (2 * Real.log (2 * ((2 ^ m : ℕ) : ℝ))))) := fun m => by
        rw [← ofReal_integral_eq_lintegral_ofReal (hM_bound m).1 (ae_of_all _ (hM_nn m))]
        exact ENNReal.ofReal_le_ofReal (hM_bound m).2
      have hSummR : Summable (fun m : ℕ =>
          (Real.sqrt C_inc * T₀ ^ ((1 : ℝ) / 4)) *
            (((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ (m + 1) *
              Real.sqrt (2 * Real.log (2 * ((2 ^ m : ℕ) : ℝ))))) :=
        summable_dyadic_chaining_quarter.mul_left _
      refine lt_of_le_of_lt (ENNReal.tsum_le_tsum hEach) ?_
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) hSummR]
      exact ENNReal.ofReal_lt_top
    have hMeasSum : AEMeasurable (fun ω => ∑' m : ℕ, ENNReal.ofReal (M_seq m ω)) gaussSeqLaw :=
      AEMeasurable.tsum fun m =>
        ENNReal.measurable_ofReal.comp_aemeasurable (hM_bound m).1.aemeasurable
    filter_upwards [ae_lt_top' hMeasSum hLsum_lt_top.ne] with ω hω
    have hS := ENNReal.summable_toReal hω.ne
    simpa only [ENNReal.toReal_ofReal (hM_nn _ ω)] using hS
  have hCauchy_ae : ∀ᵐ ω ∂gaussSeqLaw,
      ∃ f : C(Set.Icc (0 : ℝ) T₀, ℝ), Tendsto (fun m => dyadicInterp T₀ hT₀ X m ω) atTop (𝓝 f) := by
    filter_upwards [hSumM_ae] with ω hSumm
    have hStep : ∀ m : ℕ, dist (dyadicInterp T₀ hT₀ X m ω) (dyadicInterp T₀ hT₀ X (m + 1) ω) ≤ M_seq m ω :=
      fun m => by
        rw [dist_comm, dist_eq_norm]
        exact dyadicInterp_succ_norm_le T₀ hT₀ X m ω
    exact cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_of_summable (fun m => M_seq m ω) hStep hSumm)
  let R : (ℕ → ℝ) → C(Set.Icc (0 : ℝ) T₀, ℝ) := fun ω =>
    if h : ∃ f : C(Set.Icc (0 : ℝ) T₀, ℝ), Tendsto (fun m => dyadicInterp T₀ hT₀ X m ω) atTop (𝓝 f)
    then Classical.choose h else 0
  have hR_tendsto_ae : ∀ᵐ ω ∂gaussSeqLaw,
      Tendsto (fun m => dyadicInterp T₀ hT₀ X m ω) atTop (𝓝 (R ω)) := by
    filter_upwards [hCauchy_ae] with ω hω
    dsimp only [R]; rw [dite_eq_left hω]
    exact Classical.choose_spec hω
  have hR_mod : ∀ t : Set.Icc (0 : ℝ) T₀, (fun ω => R ω t) =ᵐ[gaussSeqLaw] (fun ω => X t ω) := by
    intro t
    have hDyad_ae : ∀ (m k : ℕ) (hk : k ≤ 2 ^ m),
        ∀ᵐ ω ∂gaussSeqLaw, R ω (dyadicPtIcc T₀ hT₀ m k hk) = X (dyadicPtIcc T₀ hT₀ m k hk) ω := by
      intro m k hk
      filter_upwards [hR_tendsto_ae] with ω hω
      have hContEv : Continuous (fun f : C(Set.Icc (0 : ℝ) T₀, ℝ) => f (dyadicPtIcc T₀ hT₀ m k hk)) :=
        (LipschitzWith.of_dist_le_mul (K := 1) fun f g => by
          simpa [one_mul, dist_eq_norm] using ContinuousMap.norm_coe_le_norm (f - g) (dyadicPtIcc T₀ hT₀ m k hk)).continuous
      have hEval : Tendsto (fun n => dyadicInterp T₀ hT₀ X n ω (dyadicPtIcc T₀ hT₀ m k hk))
          atTop (𝓝 (R ω (dyadicPtIcc T₀ hT₀ m k hk))) :=
        (hContEv.tendsto _).comp hω
      have hConst : ∀ n : ℕ, m ≤ n →
          dyadicInterp T₀ hT₀ X n ω (dyadicPtIcc T₀ hT₀ m k hk) =
            X (dyadicPtIcc T₀ hT₀ m k hk) ω := by
        intro n hmn
        have hk' : k * 2 ^ (n - m) ≤ 2 ^ n := by
          have hpow : 2 ^ m * 2 ^ (n - m) = 2 ^ n := by rw [← pow_add, Nat.add_sub_of_le hmn]
          calc k * 2 ^ (n - m) ≤ 2 ^ m * 2 ^ (n - m) := Nat.mul_le_mul_right _ hk
            _ = 2 ^ n := hpow
        have hPt : dyadicPtIcc T₀ hT₀ m k hk = dyadicPtIcc T₀ hT₀ n (k * 2 ^ (n - m)) hk' := by
          ext; simp only [dyadicPtIcc, dyadicPtR, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
          have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ m * (2 : ℝ) ^ (n - m) := by
            rw [← pow_add, Nat.add_sub_of_le hmn]
          rw [hpow]; field_simp [(pow_pos (by norm_num : (0 : ℝ) < 2) m).ne',
            (pow_pos (by norm_num : (0 : ℝ) < 2) (n - m)).ne']
        rw [hPt, dyadicInterp_eval_grid T₀ hT₀ X n (k * 2 ^ (n - m)) hk' ω]
      have hLimConst : Tendsto (fun n => dyadicInterp T₀ hT₀ X n ω (dyadicPtIcc T₀ hT₀ m k hk))
          atTop (𝓝 (X (dyadicPtIcc T₀ hT₀ m k hk) ω)) :=
        tendsto_const_nhds.congr' (by
          filter_upwards [eventually_ge_atTop m] with n hmn; exact (hConst n hmn).symm)
      exact tendsto_nhds_unique hEval hLimConst
    let k_n : ℕ → ℕ := fun n => min (2 ^ n) (Nat.floor (((2 : ℝ) ^ n / T₀) * (t : ℝ)))
    have hk_le : ∀ n : ℕ, k_n n ≤ 2 ^ n := fun n => min_le_left _ _
    let d_n : ℕ → Set.Icc (0 : ℝ) T₀ := fun n => dyadicPtIcc T₀ hT₀ n (k_n n) (hk_le n)
    have hd_dist : ∀ n : ℕ, |(d_n n : ℝ) - (t : ℝ)| ≤ T₀ / (2 : ℝ) ^ n := by
      intro n
      set u0 : ℝ := ((2 : ℝ) ^ n / T₀) * (t : ℝ)
      have hu0 : 0 ≤ u0 := mul_nonneg (by positivity) t.2.1
      have huN : u0 ≤ (2 ^ n : ℕ) := by
        dsimp [u0]; push_cast
        have hle : (t : ℝ) / T₀ ≤ 1 := (div_le_one hT₀).mpr t.2.2
        calc (2 : ℝ) ^ n / T₀ * (t : ℝ) = (2 : ℝ) ^ n * ((t : ℝ) / T₀) := by ring
          _ ≤ (2 : ℝ) ^ n * 1 := mul_le_mul_of_nonneg_left hle (by positivity)
          _ = (2 : ℝ) ^ n := mul_one _
      have hfloor_le : Nat.floor u0 ≤ 2 ^ n := Nat.floor_le_of_le huN
      have hk_eq : k_n n = Nat.floor u0 := min_eq_right hfloor_le
      have hfl1 : (Nat.floor u0 : ℝ) ≤ u0 := Nat.floor_le hu0
      have hfl2 : u0 < (Nat.floor u0 : ℝ) + 1 := Nat.lt_floor_add_one u0
      have hsub : (d_n n : ℝ) - (t : ℝ) = (((k_n n : ℝ) - u0) / (2 : ℝ) ^ n) * T₀ := by
        simp only [d_n, dyadicPtIcc, dyadicPtR, u0]
        field_simp [hT₀.ne', (pow_pos (by norm_num : (0 : ℝ) < 2) n).ne']
      rw [hsub, hk_eq, abs_mul, abs_div, abs_of_pos hT₀, abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 2) n),
        abs_of_nonpos (by linarith), neg_sub]
      have h1 : u0 - (Nat.floor u0 : ℝ) ≤ 1 := by linarith
      calc (u0 - (Nat.floor u0 : ℝ)) / (2 : ℝ) ^ n * T₀
          ≤ 1 / (2 : ℝ) ^ n * T₀ := by gcongr
        _ = T₀ / (2 : ℝ) ^ n := by ring
    have hd_tendsto : Tendsto d_n atTop (𝓝 t) := by
      rw [tendsto_subtype_rng, Metric.tendsto_atTop]
      intro ε hε
      have hlim : Tendsto (fun n : ℕ => T₀ / (2 : ℝ) ^ n) atTop (𝓝 0) := by
        have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)).const_mul T₀
        simpa [div_eq_mul_inv, one_div, inv_pow, mul_zero] using h
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) ε hε
      refine ⟨N, fun n hn => ?_⟩
      rw [Real.dist_eq]
      have hlt := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hlt
      exact lt_of_le_of_lt (hd_dist n) hlt
    have hXdn_to_R : ∀ᵐ ω ∂gaussSeqLaw, Tendsto (fun n => X (d_n n) ω) atTop (𝓝 (R ω t)) := by
      have hAll : ∀ᵐ ω ∂gaussSeqLaw, ∀ n : ℕ, R ω (d_n n) = X (d_n n) ω :=
        ae_all_iff.mpr fun n => hDyad_ae n (k_n n) (hk_le n)
      filter_upwards [hAll] with ω hω
      have hcont := (R ω).continuous.tendsto t |>.comp hd_tendsto
      exact hcont.congr fun n => hω n
    have hXdn_to_X : ∀ᵐ ω ∂gaussSeqLaw, Tendsto (fun n => X (d_n n) ω) atTop (𝓝 (X t ω)) := by
      have hL1_bound : ∀ n : ℕ,
          Integrable (fun ω => |X (d_n n) ω - X t ω|) gaussSeqLaw ∧
          (∫ ω, |X (d_n n) ω - X t ω| ∂gaussSeqLaw) ≤
            (Real.sqrt C_inc * T₀ ^ ((1 : ℝ) / 4)) * ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ n := by
        intro n
        obtain ⟨v, hvLe, hLaw⟩ := hX_sub_law (d_n n) t
        have hInt : Integrable (fun ω => |X (d_n n) ω - X t ω|) gaussSeqLaw := by
          have h1 : Integrable (fun x : ℝ => |x|) (gaussianReal 0 v) :=
            ((memLp_id_gaussianReal (μ := 0) (v := v) 1).integrable le_rfl).norm
          rw [← hLaw.map_eq] at h1
          exact h1.comp_aemeasurable hLaw.aemeasurable
        have hSqInt : Integrable (fun ω => (X (d_n n) ω - X t ω) ^ 2) gaussSeqLaw := by
          have h1 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 v) :=
            (memLp_id_gaussianReal (μ := 0) (v := v) 2).integrable_sq
          rw [← hLaw.map_eq] at h1
          exact h1.comp_aemeasurable hLaw.aemeasurable
        have hSqVal : (∫ ω, (X (d_n n) ω - X t ω) ^ 2 ∂gaussSeqLaw) = (v : ℝ) := by
          have hEq := integral_map hLaw.aemeasurable
            (by fun_prop : Continuous fun x : ℝ => x ^ 2).aestronglyMeasurable
          rw [hLaw.map_eq] at hEq
          rw [← hEq]
          have hVar := variance_id_gaussianReal (μ := 0) (v := v)
          rw [variance_eq_integral measurable_id.aemeasurable] at hVar
          simpa [integral_id_gaussianReal] using hVar
        have hCS : (∫ ω, |X (d_n n) ω - X t ω| ∂gaussSeqLaw) ^ 2 ≤ (v : ℝ) := by
          have h1 := integral_abs_le_sqrt_integral_sq gaussSeqLaw hInt hSqInt
          rw [hSqVal] at h1
          have h2 := pow_le_pow_left₀ (integral_nonneg fun _ => abs_nonneg _) h1 2
          rwa [Real.sq_sqrt v.coe_nonneg] at h2
        have hv_dist : (v : ℝ) ≤ C_inc * Real.sqrt (T₀ / (2 : ℝ) ^ n) :=
          hvLe.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hd_dist n)) hC_pos.le)
        have hRHS_sq : ((Real.sqrt C_inc * T₀ ^ ((1 : ℝ) / 4)) * ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ n) ^ 2 =
            C_inc * Real.sqrt (T₀ / (2 : ℝ) ^ n) := by
          have hT : (T₀ ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt T₀ := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (T₀ ^ ((1 : ℝ) / 4)) 2,
              ← Real.rpow_mul hT₀.le]; congr 1; norm_num
          have h2 : (((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ n) ^ 2 = (Real.sqrt ((2 : ℝ) ^ n))⁻¹ := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity), ← pow_mul,
              ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 4 : ℝ))) (n * 2),
              ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast (2 : ℝ) n,
              ← Real.rpow_mul zero_le_two]
            congr 1; push_cast; ring
          rw [mul_pow, mul_pow, Real.sq_sqrt hC_pos.le, hT, h2, Real.sqrt_div hT₀.le, div_eq_mul_inv, mul_assoc]
        refine ⟨hInt, ?_⟩
        nlinarith [integral_nonneg (μ := gaussSeqLaw) fun ω => abs_nonneg (X (d_n n) ω - X t ω),
          show (0 : ℝ) ≤ (Real.sqrt C_inc * T₀ ^ ((1 : ℝ) / 4)) * ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ n by positivity]
      have hSummR : Summable (fun n : ℕ =>
          (Real.sqrt C_inc * T₀ ^ ((1 : ℝ) / 4)) * ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ n) := by
        have hr_lt : (2 : ℝ) ^ (-(1 / 4 : ℝ)) < 1 := by
          rw [Real.rpow_neg zero_le_two]
          exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two (by norm_num))
        exact (summable_geometric_of_lt_one (Real.rpow_nonneg zero_le_two _) hr_lt).mul_left _
      have hLsum_lt : (∫⁻ ω, ∑' n : ℕ, ENNReal.ofReal |X (d_n n) ω - X t ω| ∂gaussSeqLaw) < ⊤ := by
        rw [lintegral_tsum (f := fun n ω => ENNReal.ofReal |X (d_n n) ω - X t ω|) (fun n =>
          ENNReal.measurable_ofReal.comp_aemeasurable (hL1_bound n).1.aemeasurable)]
        have hEach : ∀ n : ℕ, (∫⁻ ω, ENNReal.ofReal |X (d_n n) ω - X t ω| ∂gaussSeqLaw) ≤
            ENNReal.ofReal ((Real.sqrt C_inc * T₀ ^ ((1 : ℝ) / 4)) * ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ n) :=
          fun n => by
            rw [← ofReal_integral_eq_lintegral_ofReal (hL1_bound n).1 (ae_of_all _ fun _ => abs_nonneg _)]
            exact ENNReal.ofReal_le_ofReal (hL1_bound n).2
        refine lt_of_le_of_lt (ENNReal.tsum_le_tsum hEach) ?_
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hSummR]
        exact ENNReal.ofReal_lt_top
      have hMeasSum : AEMeasurable (fun ω => ∑' n : ℕ, ENNReal.ofReal |X (d_n n) ω - X t ω|) gaussSeqLaw :=
        AEMeasurable.tsum fun n =>
          ENNReal.measurable_ofReal.comp_aemeasurable (hL1_bound n).1.aemeasurable
      filter_upwards [ae_lt_top' hMeasSum hLsum_lt.ne] with ω hω
      have hS : Summable (fun n : ℕ => |X (d_n n) ω - X t ω|) := by
        have h := ENNReal.summable_toReal hω.ne
        simpa only [ENNReal.toReal_ofReal (abs_nonneg _)] using h
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hS.tendsto_atTop_zero) ε hε
      refine ⟨N, fun n hn => ?_⟩
      have hlt := hN n hn
      rw [Real.dist_eq, sub_zero, abs_abs] at hlt
      rwa [Real.dist_eq]
    filter_upwards [hXdn_to_R, hXdn_to_X] with ω h1 h2
    exact tendsto_nhds_unique h1 h2
  refine ⟨R, ?_, hR_mod⟩
  intro _ _
  have hInterpAEM : ∀ m : ℕ, AEMeasurable (dyadicInterp T₀ hT₀ X m) gaussSeqLaw := by
    intro m
    have hTerm : ∀ j ∈ Finset.range (2 ^ m + 1),
        AEMeasurable (fun ω : ℕ → ℝ =>
          (if hj : j ≤ 2 ^ m then X (dyadicPtIcc T₀ hT₀ m j hj) ω else 0) • dyadicHat T₀ m j)
          gaussSeqLaw := by
      intro j _
      by_cases hj : j ≤ 2 ^ m
      · simp only [dite_eq_left hj]
        have hContSmul : Continuous (fun r : ℝ => r • dyadicHat T₀ m j) :=
          continuous_id.smul continuous_const
        exact hContSmul.measurable.comp_aemeasurable
          (gaussSeqSum_hasLaw (hu (dyadicPtIcc T₀ hT₀ m j hj))).aemeasurable
      · simp only [dite_eq_right hj, zero_smul]
        exact aemeasurable_const
    have hSumAEM : ∀ (s : Finset ℕ),
        (∀ j ∈ s, AEMeasurable (fun ω : ℕ → ℝ =>
          (if hj : j ≤ 2 ^ m then X (dyadicPtIcc T₀ hT₀ m j hj) ω else 0) • dyadicHat T₀ m j)
          gaussSeqLaw) →
        AEMeasurable (fun ω : ℕ → ℝ => ∑ j ∈ s,
          (if hj : j ≤ 2 ^ m then X (dyadicPtIcc T₀ hT₀ m j hj) ω else 0) • dyadicHat T₀ m j)
          gaussSeqLaw := by
      have : BorelSpace (C(Set.Icc (0 : ℝ) T₀, ℝ) × C(Set.Icc (0 : ℝ) T₀, ℝ)) := Prod.borelSpace
      intro s
      induction s using Finset.induction with
      | empty =>
        intro _
        simp only [Finset.sum_empty]
        exact aemeasurable_const
      | insert a s ha ih =>
        intro hall
        have h1 := hall a (Finset.mem_insert_self a s)
        have h2 := ih (fun j hj => hall j (Finset.mem_insert_of_mem hj))
        have hEq : (fun ω : ℕ → ℝ => ∑ j ∈ insert a s,
            (if hj : j ≤ 2 ^ m then X (dyadicPtIcc T₀ hT₀ m j hj) ω else 0) • dyadicHat T₀ m j) =
            fun ω => ((if hj : a ≤ 2 ^ m then X (dyadicPtIcc T₀ hT₀ m a hj) ω else 0) • dyadicHat T₀ m a) +
              ∑ j ∈ s, (if hj : j ≤ 2 ^ m then X (dyadicPtIcc T₀ hT₀ m j hj) ω else 0) • dyadicHat T₀ m j := by
          funext ω; exact Finset.sum_insert ha
        rw [hEq]
        exact continuous_add.measurable.comp_aemeasurable (h1.prodMk h2)
    exact hSumAEM (Finset.range (2 ^ m + 1)) hTerm
  exact aemeasurable_of_tendsto_metrizable_ae' hInterpAEM hR_tendsto_ae

/-- There is a process `R` with continuous paths on `[0, T₀]` such that every finite linear combination `∑ᵢ cᵢ R(tᵢ)` is centered
Gaussian with variance `∑ᵢⱼ cᵢ cⱼ bulkTwoTimeCov D ν g tᵢ tⱼ`. -/
lemma exists_bulk_gaussian_continuous_response_core
    {D ν : ℝ} {g : Vec3} (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0)
    {T₀ : ℝ} (hT₀ : 0 < T₀) :
    ∃ (R : (ℕ → ℝ) → C(Set.Icc (0 : ℝ) T₀, ℝ)),
      (∀ [MeasurableSpace (C(Set.Icc (0 : ℝ) T₀, ℝ))]
         [BorelSpace (C(Set.Icc (0 : ℝ) T₀, ℝ))],
        AEMeasurable R gaussSeqLaw) ∧
      (∀ (m : ℕ) (ts : Fin m → Set.Icc (0 : ℝ) T₀) (cs : Fin m → ℝ),
        ∃ v : NNReal,
          (v : ℝ) = ∑ i : Fin m, ∑ j : Fin m,
            cs i * cs j * bulkTwoTimeCov D ν g (ts i : ℝ) (ts j : ℝ) ∧
          HasLaw (fun ω => ∑ i : Fin m, cs i * R ω (ts i))
            (gaussianReal 0 v) gaussSeqLaw) := by
  classical
  obtain ⟨a, hParseval, hLinParseval, C_inc, hC_pos, hIncSum⟩ :=
    exists_countable_coords_of_bulkFeatureL2 hD hν hg
  have ha_summ : ∀ t : Set.Icc (0 : ℝ) T₀, Summable (fun n => (a n (t : ℝ)) ^ 2) := fun t => by
    simpa [sq] using (hParseval (t : ℝ) (t : ℝ) t.2.1 t.2.1).1
  obtain ⟨R, hAEM, hR_mod⟩ := exists_continuous_gaussian_of_seq_family hT₀
    (fun t n => a n (t : ℝ)) ha_summ C_inc hC_pos
    (fun t s => hIncSum (t : ℝ) (s : ℝ) t.2.1 s.2.1)
  refine ⟨R, hAEM, fun m ts cs => ?_⟩
  have hLP := hLinParseval m (fun i => (ts i : ℝ)) (fun i => (ts i).2.1) cs
  set v : NNReal := NNReal.mk (∑' n, (∑ i : Fin m, cs i * a n (ts i : ℝ)) ^ 2)
    (tsum_nonneg fun _ => sq_nonneg _)
  have hAeEq := gaussSeqSum_finset_sum cs (fun i n => a n (ts i : ℝ))
    (fun i => ha_summ (ts i)) hLP.1
  have hLaw := (gaussSeqSum_hasLaw hLP.1).congr hAeEq.symm
  refine ⟨v, hLP.2, hLaw.congr ?_⟩
  have hAll : ∀ᵐ ω ∂gaussSeqLaw, ∀ i : Fin m, R ω (ts i) = gaussSeqSum (fun n => a n (ts i : ℝ)) (ha_summ (ts i)) ω :=
    ae_all_iff.mpr fun i => hR_mod (ts i)
  filter_upwards [hAll] with ω hω
  exact Finset.sum_congr rfl fun i _ => by rw [hω i]

/-- The common response on `(ℕ → ℝ, gaussSeqLaw)` for `D, ν > 0` and `g ≠ 0`. For `T₀ > 0` it is a centered Gaussian process with
continuous paths, and for `T₀ ≤ 0` it is zero. -/
noncomputable def bulkGaussianCommonResponse
    (D ν : ℝ) (g : Vec3) (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0)
    (T₀ : ℝ) : (ℕ → ℝ) → C(Set.Icc (0 : ℝ) T₀, ℝ) :=
  if hT₀ : 0 < T₀ then
    Classical.choose (exists_bulk_gaussian_continuous_response_core hD hν hg hT₀)
  else fun _ => 0

lemma bulkGaussianCommonResponse_aemeasurable
    {D ν : ℝ} {g : Vec3} (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0)
    {T₀ : ℝ} (hT₀ : 0 < T₀)
    [MeasurableSpace (C(Set.Icc (0 : ℝ) T₀, ℝ))]
    [BorelSpace (C(Set.Icc (0 : ℝ) T₀, ℝ))] :
    AEMeasurable (bulkGaussianCommonResponse D ν g hD hν hg T₀) gaussSeqLaw := by
  unfold bulkGaussianCommonResponse
  rw [dite_eq_left hT₀]
  exact (Classical.choose_spec (exists_bulk_gaussian_continuous_response_core hD hν hg hT₀)).1

lemma bulkGaussianCommonResponse_hasLaw_linearComb
    {D ν : ℝ} {g : Vec3} (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0)
    {T₀ : ℝ} (hT₀ : 0 < T₀)
    (m : ℕ) (ts : Fin m → Set.Icc (0 : ℝ) T₀) (cs : Fin m → ℝ) :
    ∃ v : NNReal,
      (v : ℝ) = ∑ i : Fin m, ∑ j : Fin m,
        cs i * cs j * bulkTwoTimeCov D ν g (ts i : ℝ) (ts j : ℝ) ∧
      HasLaw (fun ω => ∑ i : Fin m, cs i * bulkGaussianCommonResponse D ν g hD hν hg T₀ ω (ts i))
        (gaussianReal 0 v) gaussSeqLaw := by
  unfold bulkGaussianCommonResponse
  rw [dite_eq_left hT₀]
  exact (Classical.choose_spec (exists_bulk_gaussian_continuous_response_core hD hν hg hT₀)).2 m ts cs

/-- Suppose that every finite linear combination of values of `R` is centered Gaussian with the variance given by
`bulkTwoTimeCov`. Then `R` is a Gaussian process (`IsGaussianProcess`), it is centered, and its covariance is
`bulkTwoTimeCov`, the integral of (7.1) over `k`. -/
lemma isGaussianProcess_centered_and_cov_of_linearComb
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {D ν : ℝ} {g : Vec3} (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0) {T₀ : ℝ}
    (R : Ω → C(Set.Icc (0 : ℝ) T₀, ℝ))
    (hGauss : ∀ (m : ℕ) (ts : Fin m → Set.Icc (0 : ℝ) T₀) (cs : Fin m → ℝ),
      ∃ v : NNReal,
        (v : ℝ) = ∑ i : Fin m, ∑ j : Fin m,
          cs i * cs j * bulkTwoTimeCov D ν g (ts i : ℝ) (ts j : ℝ) ∧
        HasLaw (fun ω => ∑ i : Fin m, cs i * R ω (ts i)) (gaussianReal 0 v) μ) :
    IsGaussianProcess (fun (t : Set.Icc (0 : ℝ) T₀) ω => R ω t) μ ∧
    (∀ t : Set.Icc (0 : ℝ) T₀,
      Integrable (fun ω => R ω t) μ ∧ (∫ ω, R ω t ∂μ) = 0) ∧
    (∀ t s : Set.Icc (0 : ℝ) T₀,
      Integrable (fun ω => R ω t * R ω s) μ ∧
      (∫ ω, R ω t * R ω s ∂μ) = bulkTwoTimeCov D ν g (t : ℝ) (s : ℝ)) := by
  -- 1. Single-coordinate HasLaw
  have hSingle : ∀ t : Set.Icc (0 : ℝ) T₀,
      ∃ v : NNReal, (v : ℝ) = bulkTwoTimeCov D ν g (t : ℝ) (t : ℝ) ∧
        HasLaw (fun ω => R ω t) (gaussianReal 0 v) μ := fun t => by
    obtain ⟨v, hv, hL⟩ := hGauss 1 (fun _ => t) (fun _ => 1)
    simp only [Fin.sum_univ_one, one_mul] at hv hL
    exact ⟨v, hv, hL⟩
  -- 2. IsGaussianProcess via isGaussian_of_map_eq_gaussianReal
  have hGP : IsGaussianProcess (fun (t : Set.Icc (0 : ℝ) T₀) ω => R ω t) μ := by
    refine ⟨fun I => ?_⟩
    have hAEM_I : AEMeasurable (fun ω => I.restrict (fun t => R ω t)) μ :=
      aemeasurable_pi_iff.mpr fun i => (hSingle i.1).choose_spec.2.aemeasurable
    have hIsG : IsGaussian (μ.map (fun ω => I.restrict (fun t => R ω t))) := by
      refine isGaussian_of_map_eq_gaussianReal fun L => ?_
      let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
      let ts : Fin (Fintype.card I) → Set.Icc (0 : ℝ) T₀ := fun i => (e i).1
      let cs : Fin (Fintype.card I) → ℝ := fun i => L (Pi.single (e i) 1)
      obtain ⟨v, _, hL⟩ := hGauss (Fintype.card I) ts cs
      refine ⟨0, v, ?_⟩
      rw [AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable hAEM_I]
      have hComp : L ∘ (fun ω => I.restrict (fun t => R ω t)) =
          fun ω => ∑ i : Fin (Fintype.card I), cs i * R ω (ts i) := by
        funext ω
        dsimp only [Function.comp_def]
        have hx : I.restrict (fun t => R ω t) =
            ∑ j : I, R ω j.1 • Pi.single j (1 : ℝ) := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        rw [hx, map_sum]
        have h1 : (∑ j : I, L (R ω j.1 • Pi.single j (1 : ℝ))) =
            ∑ j : I, L (Pi.single j (1 : ℝ)) * R ω j.1 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_smul, smul_eq_mul, mul_comm]
        rw [h1]
        exact (Equiv.sum_comp e (fun j : I => L (Pi.single j (1 : ℝ)) * R ω j.1)).symm
      rw [hComp]
      exact hL.map_eq
    exact ⟨hAEM_I, hIsG⟩
  -- 3. Centeredness and variance
  have hCentered : ∀ t : Set.Icc (0 : ℝ) T₀,
      Integrable (fun ω => R ω t) μ ∧ (∫ ω, R ω t ∂μ) = 0 := by
    intro t
    obtain ⟨v, _, hL⟩ := hSingle t
    have hInt : Integrable (fun ω => R ω t) μ := by
      have h1 : Integrable (fun x : ℝ => x) (gaussianReal 0 v) :=
        (memLp_id_gaussianReal (μ := 0) (v := v) 1).integrable le_rfl
      rw [← hL.map_eq] at h1
      exact h1.comp_aemeasurable hL.aemeasurable
    have hVal : (∫ ω, R ω t ∂μ) = 0 := by
      have hEq := integral_map hL.aemeasurable measurable_id.aestronglyMeasurable
      simp only [id_eq] at hEq
      rw [hL.map_eq, integral_id_gaussianReal] at hEq
      exact hEq.symm
    exact ⟨hInt, hVal⟩
  have hSq : ∀ t : Set.Icc (0 : ℝ) T₀,
      Integrable (fun ω => (R ω t) ^ 2) μ ∧
      (∫ ω, (R ω t) ^ 2 ∂μ) = bulkTwoTimeCov D ν g (t : ℝ) (t : ℝ) := by
    intro t
    obtain ⟨v, hv, hL⟩ := hSingle t
    have hInt : Integrable (fun ω => (R ω t) ^ 2) μ := by
      have h1 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 v) :=
        (memLp_id_gaussianReal (μ := 0) (v := v) 2).integrable_sq
      rw [← hL.map_eq] at h1
      exact h1.comp_aemeasurable hL.aemeasurable
    have hVal : (∫ ω, (R ω t) ^ 2 ∂μ) = bulkTwoTimeCov D ν g (t : ℝ) (t : ℝ) := by
      have hEq := integral_map hL.aemeasurable
        (by fun_prop : Continuous fun x : ℝ => x ^ 2).aestronglyMeasurable
      rw [hL.map_eq] at hEq
      have hVar := variance_id_gaussianReal (μ := 0) (v := v)
      rw [variance_eq_integral measurable_id.aemeasurable] at hVar
      simp only [integral_id_gaussianReal, id_eq, sub_zero] at hVar
      rw [← hEq, hVar, hv]
    exact ⟨hInt, hVal⟩
  -- 4. Covariance via polarization (R t + R s)² - (R t)² - (R s)² = 2 R t R s
  have hCov : ∀ t s : Set.Icc (0 : ℝ) T₀,
      Integrable (fun ω => R ω t * R ω s) μ ∧
      (∫ ω, R ω t * R ω s ∂μ) = bulkTwoTimeCov D ν g (t : ℝ) (s : ℝ) := by
    intro t s
    obtain ⟨vPlus, hvPlus, hLPlus⟩ := hGauss 2 ![t, s] ![1, 1]
    have hPlusEq : (fun ω => ∑ i : Fin 2, (![1, 1] : Fin 2 → ℝ) i * R ω ((![t, s] : Fin 2 → _) i)) =
        fun ω => R ω t + R ω s := by
      funext ω; simp [Fin.sum_univ_two]
    rw [hPlusEq] at hLPlus
    have hPlusSqInt : Integrable (fun ω => (R ω t + R ω s) ^ 2) μ := by
      have h1 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 vPlus) :=
        (memLp_id_gaussianReal (μ := 0) (v := vPlus) 2).integrable_sq
      rw [← hLPlus.map_eq] at h1
      exact h1.comp_aemeasurable hLPlus.aemeasurable
    have hPlusSqVal : (∫ ω, (R ω t + R ω s) ^ 2 ∂μ) = (vPlus : ℝ) := by
      have hEq := integral_map hLPlus.aemeasurable
        (by fun_prop : Continuous fun x : ℝ => x ^ 2).aestronglyMeasurable
      rw [hLPlus.map_eq] at hEq
      have hVar := variance_id_gaussianReal (μ := 0) (v := vPlus)
      rw [variance_eq_integral measurable_id.aemeasurable] at hVar
      simp only [integral_id_gaussianReal, id_eq, sub_zero] at hVar
      rw [← hEq, hVar]
    have hSym : bulkTwoTimeCov D ν g (s : ℝ) (t : ℝ) = bulkTwoTimeCov D ν g (t : ℝ) (s : ℝ) :=
      ((bulk_two_time_parabolic_covariance_scaling_proof D ν g hD hν hg).1
        (s : ℝ) (t : ℝ) s.2.1 t.2.1).2.1
    have hvPlusExp : (vPlus : ℝ) =
        bulkTwoTimeCov D ν g (t : ℝ) (t : ℝ) + 2 * bulkTwoTimeCov D ν g (t : ℝ) (s : ℝ) +
        bulkTwoTimeCov D ν g (s : ℝ) (s : ℝ) := by
      rw [hvPlus]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
      rw [hSym]; ring
    have hMulEq : (fun ω => R ω t * R ω s) =
        fun ω => (1 / 2 : ℝ) * ((R ω t + R ω s) ^ 2 - (R ω t) ^ 2 - (R ω s) ^ 2) := by
      funext ω; ring
    have h12Int : Integrable (fun ω => (R ω t + R ω s) ^ 2 - (R ω t) ^ 2) μ :=
      hPlusSqInt.sub (hSq t).1
    have hInt : Integrable (fun ω => R ω t * R ω s) μ := by
      rw [hMulEq]
      exact (h12Int.sub (hSq s).1).const_mul (1 / 2)
    refine ⟨hInt, ?_⟩
    rw [hMulEq, integral_const_mul, integral_sub h12Int (hSq s).1,
      integral_sub hPlusSqInt (hSq t).1, hPlusSqVal, (hSq t).2, (hSq s).2, hvPlusExp]
    ring
  exact ⟨hGP, hCentered, hCov⟩

/-- Corollary 7.2, existence of the limit process. For `D, ν, T₀ > 0` and `g ≠ 0` there is on `(ℕ → ℝ, N(0, 1)^ℕ)` a centered
Gaussian process `R` with continuous paths on `[0, T₀]` and the covariance `bulkTwoTimeCov`, the integral of (7.1) over `k`.
Its variance is `C_g √t`, which is positive for `t > 0`, and `R(0) = 0` almost surely. -/
theorem bulk_gaussian_common_response_exists_proof
    {D ν : ℝ} {g : Vec3} (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0)
    {T₀ : ℝ} (hT₀ : 0 < T₀) :
    let R := bulkGaussianCommonResponse D ν g hD hν hg T₀
    (∀ [MeasurableSpace (C(Set.Icc (0 : ℝ) T₀, ℝ))]
       [BorelSpace (C(Set.Icc (0 : ℝ) T₀, ℝ))],
      AEMeasurable R gaussSeqLaw) ∧
    IsGaussianProcess (fun (t : Set.Icc (0 : ℝ) T₀) ω => R ω t) gaussSeqLaw ∧
    (∀ (m : ℕ) (ts : Fin m → Set.Icc (0 : ℝ) T₀) (cs : Fin m → ℝ),
      ∃ v : NNReal,
        (v : ℝ) = ∑ i : Fin m, ∑ j : Fin m,
          cs i * cs j * bulkTwoTimeCov D ν g (ts i : ℝ) (ts j : ℝ) ∧
        HasLaw (fun ω => ∑ i : Fin m, cs i * R ω (ts i))
          (gaussianReal 0 v) gaussSeqLaw) ∧
    (∀ t s : Set.Icc (0 : ℝ) T₀,
      Integrable (fun ω => R ω t) gaussSeqLaw ∧
      (∫ ω, R ω t ∂gaussSeqLaw) = 0 ∧
      Integrable (fun ω => R ω t * R ω s) gaussSeqLaw ∧
      (∫ ω, R ω t * R ω s ∂gaussSeqLaw) = bulkTwoTimeCov D ν g (t : ℝ) (s : ℝ) ∧
      (∫ ω, (R ω t) ^ 2 ∂gaussSeqLaw) = bulkVarianceConstant D ν g * Real.sqrt (t : ℝ) ∧
      (0 < (t : ℝ) → 0 < ∫ ω, (R ω t) ^ 2 ∂gaussSeqLaw)) ∧
    (∀ᵐ ω ∂gaussSeqLaw, R ω ⟨0, ⟨le_rfl, hT₀.le⟩⟩ = 0) := by
  intro R
  have hAEM : ∀ [MeasurableSpace (C(Set.Icc (0 : ℝ) T₀, ℝ))]
      [BorelSpace (C(Set.Icc (0 : ℝ) T₀, ℝ))],
      AEMeasurable R gaussSeqLaw := by
    intro _ _
    exact bulkGaussianCommonResponse_aemeasurable hD hν hg hT₀
  have hLin := bulkGaussianCommonResponse_hasLaw_linearComb hD hν hg hT₀
  obtain ⟨hGP, hCent, hCov⟩ :=
    isGaussianProcess_centered_and_cov_of_linearComb gaussSeqLaw hD hν hg R hLin
  have hDiag := (bulk_two_time_parabolic_covariance_scaling_proof D ν g hD hν hg).2.1
  have hCg_pos := (bulk_variance_constant_pos_and_finite_proof D ν g hD hν hg).2
  refine ⟨hAEM, hGP, hLin, fun t s => ?_, ?_⟩
  · have hSqEq : (∫ ω, (R ω t) ^ 2 ∂gaussSeqLaw) = bulkVarianceConstant D ν g * Real.sqrt (t : ℝ) := by
      have h := (hCov t t).2
      simpa [sq, hDiag (t : ℝ) t.2.1] using h
    refine ⟨(hCent t).1, (hCent t).2, (hCov t s).1, (hCov t s).2, hSqEq, fun ht => ?_⟩
    rw [hSqEq]
    exact mul_pos hCg_pos (Real.sqrt_pos.mpr ht)
  · obtain ⟨v0, hv0, hL0⟩ := hLin 1 (fun _ => ⟨0, ⟨le_rfl, hT₀.le⟩⟩) (fun _ => 1)
    simp only [Fin.sum_univ_one, one_mul] at hv0 hL0
    have hv0_zero : v0 = 0 := by
      ext; rw [hv0, hDiag 0 le_rfl, Real.sqrt_zero, mul_zero]; rfl
    rw [hv0_zero, gaussianReal_zero_var] at hL0
    exact hL0.ae_eq_of_dirac

end HardSphereFluctuations.Proofs

