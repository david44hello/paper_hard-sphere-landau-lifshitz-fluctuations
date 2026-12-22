-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.CoreSpaces
public import HardSphereFluctuations.Defs.AnalysisCore
public import HardSphereFluctuations.Defs.PaperInterfaces
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace HardSphereFluctuations.Proofs

open scoped BigOperators ENNReal
open Filter Topology MeasureTheory ProbabilityTheory

/-! ### Maxima of finitely many Gaussians, and the chaining sum -/

/-! ### Upper bounds for the maximum of finitely many Gaussians (Section 6.5) -/

/-- Section 6.5, the maximum `M` of `|Z_i|` over a finite nonempty set `s` of centered Gaussian variables with variances at
most `σ²`. They need not be independent, and a variance may be zero. `E M ≤ σ √(2 log(2|s|))`,
`P(M ≥ r) ≤ 2 |s| exp(-r²/(2σ²))`, and `E M² ≤ 2 σ² (log(2|s|) + 1)`. -/
theorem finite_gaussian_max_upper_bound_proof
    {Ω ι : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (s : Finset ι) (hs : s.Nonempty) (σ : ℝ) (hσ : 0 < σ)
    (v : ι → NNReal) (hv : ∀ i ∈ s, (v i : ℝ) ≤ σ ^ 2)
    (Z : ι → Ω → ℝ)
    (hLaw : ∀ i ∈ s, ProbabilityTheory.HasLaw (Z i) (ProbabilityTheory.gaussianReal 0 (v i)) μ) :
    let M : Ω → ℝ := fun ω => s.sup' hs (fun i => |Z i ω|)
    Integrable M μ ∧
    (∫ ω, M ω ∂μ) ≤ σ * Real.sqrt (2 * Real.log (2 * (s.card : ℝ))) ∧
    (∀ r : ℝ, 0 ≤ r →
      μ.real {ω | r ≤ M ω} ≤ 2 * (s.card : ℝ) * Real.exp (-(r ^ 2) / (2 * σ ^ 2))) ∧
    Integrable (fun ω => (M ω) ^ 2) μ ∧
    (∫ ω, (M ω) ^ 2 ∂μ) ≤ 2 * σ ^ 2 * (Real.log (2 * (s.card : ℝ)) + 1) := by
  intro M
  have hcard_ge1 : (1 : ℝ) ≤ (s.card : ℝ) := by exact_mod_cast hs.card_pos
  have h2card_ge2 : (2 : ℝ) ≤ 2 * (s.card : ℝ) := by linarith
  have h2card_pos : (0 : ℝ) < 2 * (s.card : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (2 * (s.card : ℝ)) := Real.log_pos (by linarith)
  have hZ_aem : ∀ i ∈ s, AEMeasurable (Z i) μ := fun i hi => (hLaw i hi).aemeasurable
  have hM_aem : AEMeasurable M μ := by
    have hsup : ∀ (u : Finset ι) (hu : u.Nonempty),
        (∀ i ∈ u, AEMeasurable (Z i) μ) →
        AEMeasurable (fun ω => u.sup' hu (fun i => |Z i ω|)) μ := by
      intro u hu hzu
      induction hu using Finset.Nonempty.cons_induction with
      | singleton a =>
        have ha := hzu a (Finset.mem_singleton_self a)
        have h1 : AEMeasurable (fun ω => |Z a ω|) μ :=
          continuous_abs.measurable.comp_aemeasurable ha
        simpa [Finset.sup'_singleton] using h1
      | cons a u ha hu ih =>
        have h1 : AEMeasurable (fun ω => |Z a ω|) μ :=
          continuous_abs.measurable.comp_aemeasurable (hzu a (Finset.mem_cons_self a u))
        have h2 : AEMeasurable (fun ω => u.sup' hu (fun i => |Z i ω|)) μ :=
          ih (fun i hi => hzu i (Finset.mem_cons_of_mem hi))
        have heq : (fun ω => (Finset.cons a u ha).sup' (Finset.cons_nonempty ha) (fun i => |Z i ω|)) =
            fun ω => max |Z a ω| (u.sup' hu (fun i => |Z i ω|)) := by
          funext ω; rw [Finset.sup'_cons (H := hu)]
        rw [heq]
        exact h1.sup h2
    exact hsup s hs hZ_aem
  have hM_nonneg : ∀ ω, 0 ≤ M ω := by
    intro ω
    rcases hs with ⟨i₀, hi₀⟩
    exact le_trans (abs_nonneg (Z i₀ ω)) (Finset.le_sup' (f := fun i => |Z i ω|) hi₀)
  have hExpInt : ∀ t : ℝ, 0 < t →
      Integrable (fun ω => Real.exp (t * M ω)) μ ∧
      (∫ ω, Real.exp (t * M ω) ∂μ) ≤
        2 * (s.card : ℝ) * Real.exp (σ ^ 2 * t ^ 2 / 2) := by
    intro t ht
    have hEach : ∀ i ∈ s,
        Integrable (fun ω => Real.exp (t * Z i ω)) μ ∧
        Integrable (fun ω => Real.exp ((-t) * Z i ω)) μ ∧
        (∫ ω, Real.exp (t * Z i ω) ∂μ) ≤ Real.exp (σ ^ 2 * t ^ 2 / 2) ∧
        (∫ ω, Real.exp ((-t) * Z i ω) ∂μ) ≤ Real.exp (σ ^ 2 * t ^ 2 / 2) := by
      intro i hi
      have hmgf1 : ProbabilityTheory.mgf (Z i) μ t = Real.exp ((v i : ℝ) * t ^ 2 / 2) := by
        simpa using ProbabilityTheory.mgf_gaussianReal (hLaw i hi) t
      have hmgf2 : ProbabilityTheory.mgf (Z i) μ (-t) = Real.exp ((v i : ℝ) * t ^ 2 / 2) := by
        simpa [neg_sq] using ProbabilityTheory.mgf_gaussianReal (hLaw i hi) (-t)
      have hint1 : Integrable (fun ω => Real.exp (t * Z i ω)) μ := by
        rw [← ProbabilityTheory.mgf_pos_iff, hmgf1]
        exact Real.exp_pos _
      have hint2 : Integrable (fun ω => Real.exp ((-t) * Z i ω)) μ := by
        rw [← ProbabilityTheory.mgf_pos_iff, hmgf2]
        exact Real.exp_pos _
      have hle : Real.exp ((v i : ℝ) * t ^ 2 / 2) ≤ Real.exp (σ ^ 2 * t ^ 2 / 2) :=
        Real.exp_le_exp.mpr (by nlinarith [hv i hi, sq_nonneg t])
      exact ⟨hint1, hint2, hmgf1.le.trans hle, hmgf2.le.trans hle⟩
    have hSumInt : Integrable
        (fun ω => ∑ i ∈ s, (Real.exp (t * Z i ω) + Real.exp ((-t) * Z i ω))) μ :=
      integrable_finsetSum s (fun i hi => (hEach i hi).1.add (hEach i hi).2.1)
    have hPt : ∀ ω, Real.exp (t * M ω) ≤
        ∑ i ∈ s, (Real.exp (t * Z i ω) + Real.exp ((-t) * Z i ω)) := by
      intro ω
      obtain ⟨i₀, hi₀, hEq⟩ := Finset.exists_mem_eq_sup' hs (fun i => |Z i ω|)
      have h1 : Real.exp (t * |Z i₀ ω|) ≤ Real.exp (t * Z i₀ ω) + Real.exp ((-t) * Z i₀ ω) := by
        rcases le_total 0 (Z i₀ ω) with hpos | hneg
        · rw [abs_of_nonneg hpos]; linarith [Real.exp_pos ((-t) * Z i₀ ω)]
        · rw [abs_of_nonpos hneg, show t * -Z i₀ ω = (-t) * Z i₀ ω by ring]
          linarith [Real.exp_pos (t * Z i₀ ω)]
      have h2 : Real.exp (t * Z i₀ ω) + Real.exp ((-t) * Z i₀ ω) ≤
          ∑ i ∈ s, (Real.exp (t * Z i ω) + Real.exp ((-t) * Z i ω)) :=
        Finset.single_le_sum (f := fun i => Real.exp (t * Z i ω) + Real.exp ((-t) * Z i ω))
          (fun i _ => add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) hi₀
      dsimp only [M]
      rw [hEq]
      exact le_trans h1 h2
    have hExpMInt : Integrable (fun ω => Real.exp (t * M ω)) μ := by
      refine Integrable.mono' hSumInt
        (Real.continuous_exp.measurable.comp_aemeasurable (hM_aem.const_mul t)).aestronglyMeasurable
        (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
      exact hPt ω
    have hIntLe : (∫ ω, Real.exp (t * M ω) ∂μ) ≤
        2 * (s.card : ℝ) * Real.exp (σ ^ 2 * t ^ 2 / 2) := by
      calc (∫ ω, Real.exp (t * M ω) ∂μ)
          ≤ ∫ ω, ∑ i ∈ s, (Real.exp (t * Z i ω) + Real.exp ((-t) * Z i ω)) ∂μ :=
            integral_mono hExpMInt hSumInt hPt
        _ = ∑ i ∈ s, ∫ ω, (Real.exp (t * Z i ω) + Real.exp ((-t) * Z i ω)) ∂μ :=
            integral_finsetSum s (fun i hi => (hEach i hi).1.add (hEach i hi).2.1)
        _ ≤ ∑ _i ∈ s, (2 * Real.exp (σ ^ 2 * t ^ 2 / 2)) := by
            refine Finset.sum_le_sum fun i hi => ?_
            rw [integral_add (hEach i hi).1 (hEach i hi).2.1]
            linarith [(hEach i hi).2.2.1, (hEach i hi).2.2.2]
        _ = 2 * (s.card : ℝ) * Real.exp (σ ^ 2 * t ^ 2 / 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
    exact ⟨hExpMInt, hIntLe⟩
  have hM_int : Integrable M μ := by
    obtain ⟨hExp1, _⟩ := hExpInt 1 zero_lt_one
    refine Integrable.mono' hExp1 hM_aem.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hM_nonneg ω), one_mul]
    linarith [Real.add_one_le_exp (M ω)]
  have hTail : ∀ r : ℝ, 0 ≤ r →
      μ.real {ω | r ≤ M ω} ≤ 2 * (s.card : ℝ) * Real.exp (-(r ^ 2) / (2 * σ ^ 2)) := by
    intro r hr
    by_cases hr0 : r = 0
    · subst hr0
      simp only [neg_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, Real.exp_zero, mul_one]
      have hle1 : μ.real {ω | 0 ≤ M ω} ≤ 1 := by
        calc μ.real {ω | 0 ≤ M ω} ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ _)
          _ = 1 := probReal_univ
      linarith
    · have hrPos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
      set t : ℝ := r / σ ^ 2
      have ht_pos : 0 < t := by dsimp [t]; positivity
      obtain ⟨hExpMInt, hExpBound⟩ := hExpInt t ht_pos
      have hSub : {ω | r ≤ M ω} ⊆ {ω | Real.exp (t * r) ≤ Real.exp (t * M ω)} := by
        intro ω hω
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω ht_pos.le)
      have hMeasLe : μ.real {ω | r ≤ M ω} ≤ μ.real {ω | Real.exp (t * r) ≤ Real.exp (t * M ω)} :=
        measureReal_mono hSub
      have hMarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω => (Real.exp_pos (t * M ω)).le)
        hExpMInt (Real.exp (t * r))
      have hProd : Real.exp (t * r) * μ.real {ω | r ≤ M ω} ≤
          2 * (s.card : ℝ) * Real.exp (σ ^ 2 * t ^ 2 / 2) := by
        calc Real.exp (t * r) * μ.real {ω | r ≤ M ω}
            ≤ Real.exp (t * r) * μ.real {ω | Real.exp (t * r) ≤ Real.exp (t * M ω)} :=
              mul_le_mul_of_nonneg_left hMeasLe (Real.exp_pos _).le
          _ ≤ ∫ ω, Real.exp (t * M ω) ∂μ := hMarkov
          _ ≤ 2 * (s.card : ℝ) * Real.exp (σ ^ 2 * t ^ 2 / 2) := hExpBound
      have hDiv := (le_div_iff₀' (Real.exp_pos (t * r))).mpr hProd
      have hExpEq : 2 * (s.card : ℝ) * Real.exp (σ ^ 2 * t ^ 2 / 2) / Real.exp (t * r) =
          2 * (s.card : ℝ) * Real.exp (-(r ^ 2) / (2 * σ ^ 2)) := by
        rw [mul_div_assoc, ← Real.exp_sub]
        congr 2
        dsimp only [t]
        field_simp [hσ.ne']
        ring
      linarith
  have hM2_int : Integrable (fun ω => (M ω) ^ 2) μ := by
    obtain ⟨hExp1, _⟩ := hExpInt 1 zero_lt_one
    refine Integrable.mono' (hExp1.const_mul 4) (hM_aem.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), one_mul]
    have h1 : M ω / 2 ≤ Real.exp (M ω / 2) := by linarith [Real.add_one_le_exp (M ω / 2)]
    have hsq := pow_le_pow_left₀ (by linarith [hM_nonneg ω]) h1 2
    have hexp : (Real.exp (M ω / 2)) ^ 2 = Real.exp (M ω) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hexp] at hsq
    nlinarith
  refine ⟨hM_int, ?_, hTail, hM2_int, ?_⟩
  · set t : ℝ := Real.sqrt (2 * Real.log (2 * (s.card : ℝ))) / σ
    have ht_pos : 0 < t := by dsimp [t]; positivity
    obtain ⟨hExpMInt, hExpBound⟩ := hExpInt t ht_pos
    set c : ℝ := t * ∫ ω, M ω ∂μ
    have hJensen : Real.exp c ≤ ∫ ω, Real.exp (t * M ω) ∂μ := by
      have htan : ∀ ω, Real.exp c * (1 + t * M ω - c) ≤ Real.exp (t * M ω) := by
        intro ω
        have h1 := Real.add_one_le_exp (t * M ω - c)
        have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos c).le
        have hexp : Real.exp c * Real.exp (t * M ω - c) = Real.exp (t * M ω) := by
          rw [← Real.exp_add]; congr 1; ring
        linarith
      have h12 : Integrable (fun ω => (1 : ℝ) + t * M ω) μ :=
        (integrable_const (1 : ℝ)).add (hM_int.const_mul t)
      have hLinInt : Integrable (fun ω => Real.exp c * (1 + t * M ω - c)) μ :=
        (h12.sub (integrable_const c)).const_mul _
      have hIntLin : (∫ ω, Real.exp c * (1 + t * M ω - c) ∂μ) = Real.exp c := by
        rw [integral_const_mul, integral_sub h12 (integrable_const c),
          integral_add (integrable_const (1 : ℝ)) (hM_int.const_mul t),
          integral_const_mul, integral_const, integral_const, probReal_univ, one_smul, one_smul]
        dsimp only [c]
        ring
      rw [← hIntLin]
      exact integral_mono hLinInt hExpMInt htan
    have hExpLe : Real.exp c ≤ 2 * (s.card : ℝ) * Real.exp (σ ^ 2 * t ^ 2 / 2) :=
      le_trans hJensen hExpBound
    have hLogLe : c ≤ Real.log (2 * (s.card : ℝ)) + σ ^ 2 * t ^ 2 / 2 := by
      have h1 := Real.log_le_log (Real.exp_pos c) hExpLe
      rw [Real.log_exp, Real.log_mul h2card_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
      exact h1
    have ht_sq : σ ^ 2 * t ^ 2 / 2 = Real.log (2 * (s.card : ℝ)) := by
      dsimp only [t]
      rw [div_pow, Real.sq_sqrt (by positivity)]
      field_simp [hσ.ne']
    have hc_le : t * (∫ ω, M ω ∂μ) ≤ 2 * Real.log (2 * (s.card : ℝ)) := by
      dsimp only [c] at hLogLe
      linarith
    have hdiv := (le_div_iff₀' ht_pos).mpr hc_le
    have hrhs : 2 * Real.log (2 * (s.card : ℝ)) / t =
        σ * Real.sqrt (2 * Real.log (2 * (s.card : ℝ))) := by
      dsimp only [t]
      have hsqPos : 0 < Real.sqrt (2 * Real.log (2 * (s.card : ℝ))) := Real.sqrt_pos.mpr (by positivity)
      rw [div_div_eq_mul_div]
      rw [div_eq_iff hsqPos.ne']
      calc 2 * Real.log (2 * (s.card : ℝ)) * σ
          = σ * (Real.sqrt (2 * Real.log (2 * (s.card : ℝ))) *
              Real.sqrt (2 * Real.log (2 * (s.card : ℝ)))) := by
            rw [Real.mul_self_sqrt (by positivity)]; ring
        _ = σ * Real.sqrt (2 * Real.log (2 * (s.card : ℝ))) *
              Real.sqrt (2 * Real.log (2 * (s.card : ℝ))) := by ring
    linarith
  · -- E[M²] ≤ 2 σ² (log(2 |s|) + 1), by the layer-cake formula above u₀ = 2 σ² log(2 |s|)
    rw [hM2_int.integral_eq_integral_meas_lt (ae_of_all _ fun ω => sq_nonneg (M ω))]
    set u₀ : ℝ := 2 * σ ^ 2 * Real.log (2 * (s.card : ℝ))
    have hu₀Pos : 0 < u₀ := by dsimp [u₀]; positivity
    set a : ℝ := (2 * σ ^ 2)⁻¹
    have haPos : 0 < a := by dsimp [a]; positivity
    have hMeasMeas : Measurable (fun u : ℝ => μ.real {ω | u < (M ω) ^ 2}) := by
      refine Measurable.ennreal_toReal ?_
      exact Antitone.measurable fun u₁ u₂ hu =>
        measure_mono fun ω h => lt_of_le_of_lt hu h
    have hDom1 : ∀ u : ℝ, μ.real {ω | u < (M ω) ^ 2} ≤ 1 := fun u => by
      calc μ.real {ω | u < (M ω) ^ 2} ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ _)
        _ = 1 := probReal_univ
    have hDom2 : ∀ u : ℝ, 0 < u →
        μ.real {ω | u < (M ω) ^ 2} ≤ 2 * (s.card : ℝ) * Real.exp (-(a * u)) := by
      intro u hu
      have hsub : {ω | u < (M ω) ^ 2} ⊆ {ω | Real.sqrt u ≤ M ω} := by
        intro ω hω
        have h1 : Real.sqrt u ≤ Real.sqrt ((M ω) ^ 2) := Real.sqrt_le_sqrt hω.le
        rwa [Real.sqrt_sq (hM_nonneg ω)] at h1
      calc μ.real {ω | u < (M ω) ^ 2}
          ≤ μ.real {ω | Real.sqrt u ≤ M ω} := measureReal_mono hsub
        _ ≤ 2 * (s.card : ℝ) * Real.exp (-(Real.sqrt u ^ 2) / (2 * σ ^ 2)) :=
            hTail (Real.sqrt u) (Real.sqrt_nonneg u)
        _ = 2 * (s.card : ℝ) * Real.exp (-(a * u)) := by
            rw [Real.sq_sqrt hu.le]
            congr 2; dsimp [a]; ring
    have hIntIoc : IntegrableOn (fun u : ℝ => μ.real {ω | u < (M ω) ^ 2}) (Set.Ioc 0 u₀) := by
      refine Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ)))
        hMeasMeas.aestronglyMeasurable (ae_of_all _ fun u => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact hDom1 u
    have hExpIoi : IntegrableOn (fun u : ℝ => 2 * (s.card : ℝ) * Real.exp (-(a * u))) (Set.Ioi u₀) := by
      have h1 : IntegrableOn (fun u : ℝ => Real.exp (-(a * u))) (Set.Ioi u₀) := by
        simpa [neg_mul] using integrableOn_exp_mul_Ioi (a := -a) (by linarith) u₀
      exact h1.const_mul (2 * (s.card : ℝ))
    have hIntIoi : IntegrableOn (fun u : ℝ => μ.real {ω | u < (M ω) ^ 2}) (Set.Ioi u₀) := by
      refine Integrable.mono' hExpIoi hMeasMeas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact hDom2 u (lt_trans hu₀Pos hu)
    have hUnion : Set.Ioi (0 : ℝ) = Set.Ioc 0 u₀ ∪ Set.Ioi u₀ := by
      ext u; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro hu; rcases le_or_gt u u₀ with hle | hgt
        · exact Or.inl ⟨hu, hle⟩
        · exact Or.inr hgt
      · rintro (⟨hu, _⟩ | hgt)
        · exact hu
        · exact lt_trans hu₀Pos hgt
    have hDisj : Disjoint (Set.Ioc (0 : ℝ) u₀) (Set.Ioi u₀) :=
      Set.disjoint_left.mpr fun u h1 h2 => not_lt_of_ge h1.2 h2
    rw [hUnion, setIntegral_union hDisj measurableSet_Ioi hIntIoc hIntIoi]
    have hPart1 : (∫ u in Set.Ioc (0 : ℝ) u₀, μ.real {ω | u < (M ω) ^ 2}) ≤ u₀ := by
      calc (∫ u in Set.Ioc (0 : ℝ) u₀, μ.real {ω | u < (M ω) ^ 2})
          ≤ ∫ _u in Set.Ioc (0 : ℝ) u₀, (1 : ℝ) :=
            setIntegral_mono_on hIntIoc (integrableOn_const (hs := measure_Ioc_lt_top.ne))
              measurableSet_Ioc fun u _ => hDom1 u
        _ = u₀ := by
            rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le hu₀Pos.le, sub_zero]
    have hPart2 : (∫ u in Set.Ioi u₀, μ.real {ω | u < (M ω) ^ 2}) ≤ 2 * σ ^ 2 := by
      have hle := setIntegral_mono_on hIntIoi hExpIoi measurableSet_Ioi
        fun u hu => hDom2 u (lt_trans hu₀Pos hu)
      have hEval : (∫ u in Set.Ioi u₀, 2 * (s.card : ℝ) * Real.exp (-(a * u))) = 2 * σ ^ 2 := by
        rw [integral_const_mul]
        have hI : (∫ u in Set.Ioi u₀, Real.exp (-(a * u))) = Real.exp (-(a * u₀)) / a := by
          have h0 := integral_exp_mul_Ioi (a := -a) (by linarith) u₀
          have h1 : (fun u : ℝ => Real.exp (-(a * u))) = fun u => Real.exp (-a * u) := by
            funext u; congr 1; ring
          rw [h1, h0]
          field_simp [haPos.ne']
        rw [hI]
        have hau₀ : a * u₀ = Real.log (2 * (s.card : ℝ)) := by
          dsimp only [a, u₀]; field_simp [hσ.ne']
        rw [hau₀, Real.exp_neg, Real.exp_log h2card_pos]
        dsimp only [a]
        field_simp [h2card_pos.ne', hσ.ne']
      linarith
    have hSum : u₀ + 2 * σ ^ 2 = 2 * σ ^ 2 * (Real.log (2 * (s.card : ℝ)) + 1) := by
      dsimp only [u₀]; ring
    linarith


private lemma nat_add_two_le_three_mul_pow (k : ℕ) :
    ((k : ℝ) + 2) ≤ 3 * (5 / 4 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ m ih =>
    have hpow : (1 : ℝ) ≤ (5 / 4 : ℝ) ^ m := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 5 / 4)
    have hstep : 3 * (5 / 4 : ℝ) ^ (m + 1) = 3 * (5 / 4 : ℝ) ^ m + (3 / 4 : ℝ) * (5 / 4 : ℝ) ^ m := by
      rw [pow_succ]; ring
    have h1 : ((m + 1 : ℕ) : ℝ) + 2 = ((m : ℝ) + 2) + 1 := by push_cast; ring
    by_cases hm : m = 0
    · subst hm; norm_num
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
      have hge : (5 / 4 : ℝ) ≤ (5 / 4 : ℝ) ^ m := by
        calc (5 / 4 : ℝ) = (5 / 4 : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (5 / 4 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm1
      have hge4 : (1 : ℝ) ≤ (3 / 4 : ℝ) * (5 / 4 : ℝ) ^ m + (3 * (5 / 4 : ℝ) ^ m - ((m : ℝ) + 2)) := by
        -- Check m = 1 directly; for m >= 2 use (5/4)^m >= 25/16
        by_cases hm1' : m = 1
        · subst hm1'; norm_num
        · have hm2 : 2 ≤ m := by omega
          have hge2 : (25 / 16 : ℝ) ≤ (5 / 4 : ℝ) ^ m := by
            calc (25 / 16 : ℝ) = (5 / 4 : ℝ) ^ 2 := by norm_num
              _ ≤ (5 / 4 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm2
          linarith
      linarith

theorem dyadic_chaining_upper_rate_proof :
    ∃ C_dyad : ℝ, 0 < C_dyad ∧
      ∀ κ : ℝ, 0 < κ → κ ≤ (2 : ℝ)⁻¹ →
        let n : ℕ := Nat.ceil (2 * Real.log (1 / κ) / Real.log 2)
        κ * Real.sqrt ((n : ℝ) + 1) +
          (∑' k : ℕ, (2 : ℝ) ^ (-(((n + 1 + k : ℕ) : ℝ) / 2)) *
            Real.sqrt (((n + 1 + k : ℕ) : ℝ) + 1)) ≤
          C_dyad * κ * Real.sqrt (Real.log (1 / κ)) := by
  set r : ℝ := 5 / (4 * Real.sqrt 2)
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hr_lt1 : r < 1 := by
    dsimp [r]
    rw [div_lt_one (by positivity)]
    have hsq : (5 : ℝ) ^ 2 < (4 * Real.sqrt 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set C_geo : ℝ := 3 / (1 - r)
  have hCgeo_pos : 0 < C_geo := div_pos (by norm_num) (sub_pos.mpr hr_lt1)
  set C_dyad : ℝ := (1 + C_geo) * Real.sqrt (4 / Real.log 2)
  refine ⟨C_dyad, by positivity, ?_⟩
  intro κ hκ hκhalf
  dsimp only
  set n : ℕ := Nat.ceil (2 * Real.log (1 / κ) / Real.log 2)
  have h1div_ge2 : (2 : ℝ) ≤ 1 / κ := by
    rw [le_div_iff₀ hκ]; linarith
  have hlog_ge : Real.log 2 ≤ Real.log (1 / κ) :=
    Real.log_le_log (by norm_num) h1div_ge2
  have hlog_pos : 0 < Real.log (1 / κ) := lt_of_lt_of_le hlog2_pos hlog_ge
  have hn_ge : 2 * Real.log (1 / κ) / Real.log 2 ≤ (n : ℝ) := Nat.le_ceil _
  have hn_lt : (n : ℝ) < 2 * Real.log (1 / κ) / Real.log 2 + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hpow_le_κ : (2 : ℝ) ^ (-((n : ℝ) / 2)) ≤ κ := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hexp : Real.log 2 * (-((n : ℝ) / 2)) ≤ Real.log κ := by
      have hmul := mul_le_mul_of_nonneg_left hn_ge (le_of_lt hlog2_pos)
      have hsimp : Real.log 2 * (2 * Real.log (1 / κ) / Real.log 2) = 2 * Real.log (1 / κ) := by
        field_simp [ne_of_gt hlog2_pos]
      have hlog_inv : Real.log (1 / κ) = -Real.log κ := by rw [one_div, Real.log_inv]
      linarith
    calc Real.exp (Real.log 2 * (-((n : ℝ) / 2)))
        ≤ Real.exp (Real.log κ) := Real.exp_le_exp.mpr hexp
      _ = κ := Real.exp_log hκ
  have hn1_le : (n : ℝ) + 1 ≤ (4 / Real.log 2) * Real.log (1 / κ) := by
    have h2 : 2 ≤ (2 / Real.log 2) * Real.log (1 / κ) := by
      have h1 : 1 ≤ Real.log (1 / κ) / Real.log 2 := (one_le_div hlog2_pos).mpr hlog_ge
      have h2' : (2 / Real.log 2) * Real.log (1 / κ) = 2 * (Real.log (1 / κ) / Real.log 2) := by ring
      linarith
    have hcalc : 2 * Real.log (1 / κ) / Real.log 2 + 2 = (2 / Real.log 2) * Real.log (1 / κ) + 2 := by ring
    have h4 : (4 / Real.log 2) * Real.log (1 / κ) =
        (2 / Real.log 2) * Real.log (1 / κ) + (2 / Real.log 2) * Real.log (1 / κ) := by ring
    linarith
  have hsqrt_n1 : Real.sqrt ((n : ℝ) + 1) ≤ Real.sqrt (4 / Real.log 2) * Real.sqrt (Real.log (1 / κ)) := by
    calc Real.sqrt ((n : ℝ) + 1)
        ≤ Real.sqrt ((4 / Real.log 2) * Real.log (1 / κ)) := Real.sqrt_le_sqrt hn1_le
      _ = Real.sqrt (4 / Real.log 2) * Real.sqrt (Real.log (1 / κ)) :=
          Real.sqrt_mul (by positivity) _
  have hterm_bound : ∀ k : ℕ,
      (2 : ℝ) ^ (-(((n + 1 + k : ℕ) : ℝ) / 2)) * Real.sqrt (((n + 1 + k : ℕ) : ℝ) + 1) ≤
        (κ * Real.sqrt ((n : ℝ) + 1)) * (3 * r ^ k) := by
    intro k
    have hsplit_pow : (2 : ℝ) ^ (-(((n + 1 + k : ℕ) : ℝ) / 2)) =
        (2 : ℝ) ^ (-((n : ℝ) / 2)) * ((Real.sqrt 2)⁻¹) ^ (k + 1) := by
      have hexp : -(((n + 1 + k : ℕ) : ℝ) / 2) = -((n : ℝ) / 2) + -(((k + 1 : ℕ) : ℝ) / 2) := by
        push_cast; ring
      rw [hexp, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      have h1 : (Real.sqrt 2)⁻¹ = (2 : ℝ) ^ (-(1 : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1; ring
      rw [h1, ← Real.rpow_natCast _ (k + 1), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; ring
    have hrad : ((n + 1 + k : ℕ) : ℝ) + 1 ≤ ((n : ℝ) + 1) * ((k : ℝ) + 2) := by
      push_cast; nlinarith
    have hsqrt_rad : Real.sqrt (((n + 1 + k : ℕ) : ℝ) + 1) ≤
        Real.sqrt ((n : ℝ) + 1) * ((k : ℝ) + 2) := by
      have h1 := Real.sqrt_le_sqrt hrad
      rw [Real.sqrt_mul (by positivity)] at h1
      have h2 : Real.sqrt ((k : ℝ) + 2) ≤ (k : ℝ) + 2 := by
        have hge1 : (1 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        calc Real.sqrt ((k : ℝ) + 2) ≤ Real.sqrt (((k : ℝ) + 2) ^ 2) :=
              Real.sqrt_le_sqrt (by nlinarith)
          _ = (k : ℝ) + 2 := Real.sqrt_sq (by linarith)
      exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))
    have hpow_k : ((Real.sqrt 2)⁻¹) ^ (k + 1) * ((k : ℝ) + 2) ≤ 3 * r ^ k := by
      have h1 := nat_add_two_le_three_mul_pow k
      have hsqrt2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      have hinv_le1 : (Real.sqrt 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsqrt2_ge1
      have hmul_eq : ((Real.sqrt 2)⁻¹) ^ k * (5 / 4 : ℝ) ^ k = r ^ k := by
        rw [← mul_pow]; dsimp [r]; congr 1; ring
      calc ((Real.sqrt 2)⁻¹) ^ (k + 1) * ((k : ℝ) + 2)
          ≤ ((Real.sqrt 2)⁻¹) ^ (k + 1) * (3 * (5 / 4 : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 3 * ((Real.sqrt 2)⁻¹ * (((Real.sqrt 2)⁻¹) ^ k * (5 / 4 : ℝ) ^ k)) := by
            rw [pow_succ]; ring
        _ = 3 * ((Real.sqrt 2)⁻¹ * r ^ k) := by rw [hmul_eq]
        _ ≤ 3 * (1 * r ^ k) := by
            gcongr
        _ = 3 * r ^ k := by ring
    rw [hsplit_pow]
    calc (2 : ℝ) ^ (-((n : ℝ) / 2)) * (Real.sqrt 2)⁻¹ ^ (k + 1) * Real.sqrt (((n + 1 + k : ℕ) : ℝ) + 1)
        ≤ κ * (Real.sqrt 2)⁻¹ ^ (k + 1) * (Real.sqrt ((n : ℝ) + 1) * ((k : ℝ) + 2)) := by
          have h1 := mul_le_mul_of_nonneg_right hpow_le_κ (by positivity : 0 ≤ (Real.sqrt 2)⁻¹ ^ (k + 1))
          exact mul_le_mul h1 hsqrt_rad (Real.sqrt_nonneg _) (by positivity)
      _ = (κ * Real.sqrt ((n : ℝ) + 1)) * ((Real.sqrt 2)⁻¹ ^ (k + 1) * ((k : ℝ) + 2)) := by ring
      _ ≤ (κ * Real.sqrt ((n : ℝ) + 1)) * (3 * r ^ k) :=
          mul_le_mul_of_nonneg_left hpow_k (by positivity)
  have hsum_geo : Summable (fun k : ℕ => (κ * Real.sqrt ((n : ℝ) + 1)) * (3 * r ^ k)) :=
    ((summable_geometric_of_lt_one (le_of_lt hr_pos) hr_lt1).mul_left 3).mul_left _
  have hsum_lhs : Summable (fun k : ℕ =>
      (2 : ℝ) ^ (-(((n + 1 + k : ℕ) : ℝ) / 2)) * Real.sqrt (((n + 1 + k : ℕ) : ℝ) + 1)) :=
    Summable.of_nonneg_of_le (fun k => by positivity) hterm_bound hsum_geo
  have htail_le :
      (∑' k : ℕ, (2 : ℝ) ^ (-(((n + 1 + k : ℕ) : ℝ) / 2)) * Real.sqrt (((n + 1 + k : ℕ) : ℝ) + 1)) ≤
        C_geo * (κ * Real.sqrt ((n : ℝ) + 1)) := by
    have hle := hsum_lhs.tsum_le_tsum hterm_bound hsum_geo
    rw [tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one (le_of_lt hr_pos) hr_lt1] at hle
    have heq : (κ * Real.sqrt ((n : ℝ) + 1)) * (3 * (1 - r)⁻¹) =
        C_geo * (κ * Real.sqrt ((n : ℝ) + 1)) := by dsimp [C_geo]; ring
    linarith
  calc κ * Real.sqrt ((n : ℝ) + 1) +
        (∑' k : ℕ, (2 : ℝ) ^ (-(((n + 1 + k : ℕ) : ℝ) / 2)) *
          Real.sqrt (((n + 1 + k : ℕ) : ℝ) + 1))
      ≤ (1 + C_geo) * (κ * Real.sqrt ((n : ℝ) + 1)) := by linarith
    _ ≤ (1 + C_geo) * (κ * (Real.sqrt (4 / Real.log 2) * Real.sqrt (Real.log (1 / κ)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt_n1 (le_of_lt hκ)) (by positivity)
    _ = C_dyad * κ * Real.sqrt (Real.log (1 / κ)) := by dsimp [C_dyad]; ring


/-! ### Lower bounds for the maximum of independent standard normal variables (Section 6.5) -/

lemma stdNormalTailConst_pos : 0 < stdNormalTailConst := by
  unfold stdNormalTailConst
  positivity

/-- Lower bound for the tail `P(|Z| ≥ t)` of a standard normal variable, `t ≥ 1`. The proof integrates `gaussianPDFReal 0 1` over
`[t, t + 1/t]`. -/
theorem stdNormal_abs_tail_lower_bound {t : ℝ} (ht : 1 ≤ t) :
    stdNormalTailConst * t⁻¹ * Real.exp (-(t ^ 2) / 2) ≤
      (gaussianReal 0 1).real {x : ℝ | t ≤ |x|} := by
  have ht_pos : 0 < t := by linarith
  have hsub : Set.Icc t (t + t⁻¹) ⊆ {x : ℝ | t ≤ |x|} := by
    intro x hx
    change t ≤ |x|
    rw [abs_of_nonneg (le_trans ht_pos.le hx.1)]
    exact hx.1
  have hmono : (gaussianReal 0 1).real (Set.Icc t (t + t⁻¹)) ≤
      (gaussianReal 0 1).real {x : ℝ | t ≤ |x|} :=
    measureReal_mono hsub
  have happly : (gaussianReal 0 1).real (Set.Icc t (t + t⁻¹)) =
      ∫ x in Set.Icc t (t + t⁻¹), gaussianPDFReal 0 1 x := by
    rw [Measure.real, gaussianReal_apply_eq_integral 0 one_ne_zero (Set.Icc t (t + t⁻¹)),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc
        fun x _ => gaussianPDFReal_nonneg 0 1 x)]
  rw [happly] at hmono
  have hpt : ∀ x ∈ Set.Icc t (t + t⁻¹),
      stdNormalTailConst * Real.exp (-(t ^ 2) / 2) ≤ gaussianPDFReal 0 1 x := by
    intro x hx
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    have htinv_le1 : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht
    have hx_nonneg : 0 ≤ x := le_trans ht_pos.le hx.1
    have hx_sq : x ^ 2 ≤ t ^ 2 + 3 := by
      have h1 : x ^ 2 ≤ (t + t⁻¹) ^ 2 := pow_le_pow_left₀ hx_nonneg hx.2 2
      have h2 : (t + t⁻¹) ^ 2 = t ^ 2 + 2 + (t⁻¹) ^ 2 := by
        field_simp [ht_pos.ne']
        ring
      have h3 : (t⁻¹) ^ 2 ≤ 1 := by nlinarith [inv_pos.mpr ht_pos]
      linarith
    have hexp : Real.exp (-(3 : ℝ) / 2) * Real.exp (-(t ^ 2) / 2) ≤
        Real.exp (-(x ^ 2) / 2) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    unfold stdNormalTailConst
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hexp (by positivity)
  have hint_const : IntegrableOn (fun _ : ℝ => stdNormalTailConst * Real.exp (-(t ^ 2) / 2))
      (Set.Icc t (t + t⁻¹)) :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hint_pdf : IntegrableOn (gaussianPDFReal 0 1) (Set.Icc t (t + t⁻¹)) :=
    (integrable_gaussianPDFReal 0 1).integrableOn
  have hle_int := setIntegral_mono_on hint_const hint_pdf measurableSet_Icc hpt
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith [inv_pos.mpr ht_pos])] at hle_int
  have hlen : t + t⁻¹ - t = t⁻¹ := by ring
  rw [hlen] at hle_int
  have hEq : t⁻¹ * (stdNormalTailConst * Real.exp (-(t ^ 2) / 2)) =
      stdNormalTailConst * t⁻¹ * Real.exp (-(t ^ 2) / 2) := by ring
  linarith

/-- Section 6.5, lower bounds for the maximum `M` of `|Z_1|, ..., |Z_m|` for independent standard normal variables. For `t ≥ 1`
let `p` be the minimum of `1` and the lower bound of `P(|Z_i| ≥ t)` in `stdNormal_abs_tail_lower_bound`. Then
`P(M ≥ t) ≥ 1 - (1 - p)^m` and `E M ≥ (1 - (1 - p)^m) t`. -/
theorem iid_gaussian_max_tail_and_expect_lower_bound
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {m : ℕ} (hm : 0 < m)
    (Z : Fin m → Ω → ℝ)
    (hIndep : iIndepFun Z μ)
    (hLaw : ∀ i : Fin m, HasLaw (Z i) (gaussianReal 0 1) μ) :
    let hne : (Finset.univ : Finset (Fin m)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm)
    let M : Ω → ℝ := fun ω => (Finset.univ : Finset (Fin m)).sup' hne (fun i => |Z i ω|)
    Integrable M μ ∧
    ∀ t : ℝ, 1 ≤ t →
      let p : ℝ := min 1 (stdNormalTailConst * t⁻¹ * Real.exp (-(t ^ 2) / 2))
      1 - (1 - p) ^ m ≤ μ.real {ω | t ≤ M ω} ∧
      (1 - (1 - p) ^ m) * t ≤ ∫ ω, M ω ∂μ := by
  intro hne M
  have hUp := finite_gaussian_max_upper_bound_proof μ Finset.univ hne 1 zero_lt_one
    (fun _ => 1) (fun _ _ => by norm_num) Z (fun i _ => hLaw i)
  have hM_int : Integrable M μ := hUp.1
  have hM_nonneg : ∀ ω, 0 ≤ M ω := by
    intro ω
    obtain ⟨i₀, hi₀⟩ := hne
    exact le_trans (abs_nonneg (Z i₀ ω)) (Finset.le_sup' (f := fun i => |Z i ω|) hi₀)
  refine ⟨hM_int, ?_⟩
  intro t ht p
  have ht_pos : 0 < t := by linarith
  have hp_le_tail : p ≤ (gaussianReal 0 1).real {x : ℝ | t ≤ |x|} :=
    le_trans (min_le_right _ _) (stdNormal_abs_tail_lower_bound ht)
  have hp_le1 : p ≤ 1 := min_le_left _ _
  have hp_nonneg : 0 ≤ p := le_min zero_le_one (by have := stdNormalTailConst_pos; positivity)
  let s : Fin m → Set Ω := fun i => (Z i) ⁻¹' {x : ℝ | |x| < t}
  have hms_lt : MeasurableSet {x : ℝ | |x| < t} :=
    measurableSet_lt continuous_abs.measurable measurable_const
  have hs_comap : ∀ i : Fin m, MeasurableSet[MeasurableSpace.comap (Z i) inferInstance] (s i) :=
    fun i => ⟨{x : ℝ | |x| < t}, hms_lt, rfl⟩
  have hInter_eq : μ (⋂ i : Fin m, s i) = ∏ i : Fin m, μ (s i) :=
    hIndep.meas_iInter hs_comap
  have hEach_lt : ∀ i : Fin m, μ.real (s i) ≤ 1 - p := by
    intro i
    have hmap : μ (s i) = (gaussianReal 0 1) {x : ℝ | |x| < t} := by
      rw [← (hLaw i).map_eq, Measure.map_apply_of_aemeasurable (hLaw i).aemeasurable hms_lt]
    have hreal : μ.real (s i) = (gaussianReal 0 1).real {x : ℝ | |x| < t} := by
      simp only [Measure.real, hmap]
    rw [hreal]
    have hcompl : {x : ℝ | |x| < t} = ({x : ℝ | t ≤ |x|})ᶜ := by
      ext x; simp [not_le]
    have hms_ge : MeasurableSet {x : ℝ | t ≤ |x|} :=
      measurableSet_le measurable_const continuous_abs.measurable
    rw [hcompl, probReal_compl_eq_one_sub hms_ge]
    linarith
  have hInter_real : μ.real (⋂ i : Fin m, s i) ≤ (1 - p) ^ m := by
    have h1 : μ.real (⋂ i : Fin m, s i) = ∏ i : Fin m, μ.real (s i) := by
      simp only [Measure.real, hInter_eq, ENNReal.toReal_prod]
    rw [h1]
    have hprod_le : ∀ (u : Finset (Fin m)), ∏ i ∈ u, μ.real (s i) ≤ (1 - p) ^ u.card := by
      intro u
      induction u using Finset.cons_induction with
      | empty => simp
      | cons a u ha ih =>
        rw [Finset.prod_cons, Finset.card_cons, pow_succ']
        exact mul_le_mul (hEach_lt a) ih
          (Finset.prod_nonneg fun _ _ => measureReal_nonneg) (by linarith)
    simpa using hprod_le Finset.univ
  have hCover : Set.univ ⊆ {ω | t ≤ M ω} ∪ (⋂ i : Fin m, s i) := by
    intro ω _
    by_cases hge : t ≤ M ω
    · exact Or.inl hge
    · right
      rw [Set.mem_iInter]
      intro i
      change |Z i ω| < t
      exact lt_of_le_of_lt (Finset.le_sup' (f := fun j => |Z j ω|) (Finset.mem_univ i))
        (not_le.mp hge)
  have hTail_ge : 1 - (1 - p) ^ m ≤ μ.real {ω | t ≤ M ω} := by
    have h1 : (1 : ℝ) ≤ μ.real {ω | t ≤ M ω} + μ.real (⋂ i : Fin m, s i) := by
      calc (1 : ℝ) = μ.real Set.univ := probReal_univ.symm
        _ ≤ μ.real ({ω | t ≤ M ω} ∪ (⋂ i : Fin m, s i)) := measureReal_mono hCover
        _ ≤ μ.real {ω | t ≤ M ω} + μ.real (⋂ i : Fin m, s i) := measureReal_union_le _ _
    linarith
  have hMarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hM_nonneg) hM_int t
  refine ⟨hTail_ge, ?_⟩
  calc (1 - (1 - p) ^ m) * t
      ≤ t * μ.real {ω | t ≤ M ω} := by nlinarith
    _ ≤ ∫ ω, M ω ∂μ := hMarkov

/-- The second bound of `iid_gaussian_max_tail_and_expect_lower_bound` for `stdNormalMaxExpect m`, the expected maximum on the
product space `Measure.pi (fun _ : Fin m => gaussianReal 0 1)`, for `m ≥ 2`. -/
theorem stdNormalMaxExpect_markov_lower_bound :
    ∀ m : ℕ, 2 ≤ m → ∀ t : ℝ, 1 ≤ t →
      let p : ℝ := min 1 (stdNormalTailConst * t⁻¹ * Real.exp (-(t ^ 2) / 2))
      (1 - (1 - p) ^ m) * t ≤ stdNormalMaxExpect m := by
  intro m hm t ht
  have hm_pos : 0 < m := by omega
  let μpi : Measure (Fin m → ℝ) := Measure.pi (fun _ : Fin m => gaussianReal 0 1)
  have hIndep : iIndepFun (fun (i : Fin m) (x : Fin m → ℝ) => x i) μpi := by
    simpa [μpi] using iIndepFun_pi (μ := fun _ : Fin m => gaussianReal 0 1)
      (X := fun (_ : Fin m) (x : ℝ) => x) (fun _ => aemeasurable_id)
  have hLaw : ∀ i : Fin m, HasLaw (fun x : Fin m → ℝ => x i) (gaussianReal 0 1) μpi := by
    intro i
    exact (measurePreserving_eval (fun _ : Fin m => gaussianReal 0 1) i).hasLaw
  have hRes := iid_gaussian_max_tail_and_expect_lower_bound μpi hm_pos
    (fun i x => x i) hIndep hLaw
  unfold stdNormalMaxExpect
  simp only [hm_pos, ↓reduceDIte]
  exact (hRes.2 t ht).2

/-! ### Chaining in `L²` for centered Gaussian processes with continuous paths -/

private lemma l2_add_le_of_integrable
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (f g : Ω → ℝ)
    (hf : Integrable (fun ω => (f ω) ^ 2) μ)
    (hg : Integrable (fun ω => (g ω) ^ 2) μ)
    (hfg : Integrable (fun ω => f ω * g ω) μ) :
    Real.sqrt (∫ ω, (f ω + g ω) ^ 2 ∂μ) ≤
      Real.sqrt (∫ ω, (f ω) ^ 2 ∂μ) + Real.sqrt (∫ ω, (g ω) ^ 2 ∂μ) := by
  set a : ℝ := ∫ ω, (f ω) ^ 2 ∂μ
  set b : ℝ := ∫ ω, (g ω) ^ 2 ∂μ
  set c : ℝ := ∫ ω, f ω * g ω ∂μ
  have ha : 0 ≤ a := integral_nonneg fun ω => sq_nonneg (f ω)
  have hb : 0 ≤ b := integral_nonneg fun ω => sq_nonneg (g ω)
  have hc_le : c ≤ Real.sqrt a * Real.sqrt b := by
    have hcs_sq : c ^ 2 ≤ a * b := by
      by_cases hb0 : b = 0
      · have hquad : ∀ t : ℝ, 0 ≤ a + 2 * t * c + t ^ 2 * b := by
          intro t
          have hnn : 0 ≤ ∫ ω, (f ω + t * g ω) ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
          have h12 : Integrable (fun ω => (f ω) ^ 2 + (2 * t) * (f ω * g ω)) μ :=
            hf.add (hfg.const_mul (2 * t))
          have hexp : (fun ω => (f ω + t * g ω) ^ 2) =
              fun ω => ((f ω) ^ 2 + (2 * t) * (f ω * g ω)) + t ^ 2 * (g ω) ^ 2 := by
            funext ω; ring
          rw [hexp, integral_add h12 (hg.const_mul (t ^ 2)),
            integral_add hf (hfg.const_mul (2 * t)),
            integral_const_mul, integral_const_mul] at hnn
          linarith
        have hc0 : c = 0 := by
          by_contra hcne
          have h1 := hquad (-(a + 1) / (2 * c))
          rw [hb0, mul_zero, add_zero] at h1
          have h2 : 2 * (-(a + 1) / (2 * c)) * c = -(a + 1) := by field_simp [hcne]
          linarith
        rw [hc0, hb0]; norm_num
      · have hbPos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
        set t : ℝ := -c / b
        have hnn : 0 ≤ ∫ ω, (f ω + t * g ω) ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
        have h12 : Integrable (fun ω => (f ω) ^ 2 + (2 * t) * (f ω * g ω)) μ :=
          hf.add (hfg.const_mul (2 * t))
        have hexp : (fun ω => (f ω + t * g ω) ^ 2) =
            fun ω => ((f ω) ^ 2 + (2 * t) * (f ω * g ω)) + t ^ 2 * (g ω) ^ 2 := by
          funext ω; ring
        rw [hexp, integral_add h12 (hg.const_mul (t ^ 2)),
          integral_add hf (hfg.const_mul (2 * t)),
          integral_const_mul, integral_const_mul] at hnn
        have hsimp : a + 2 * t * c + t ^ 2 * b = a - c ^ 2 / b := by
          dsimp only [t]; field_simp [hbPos.ne']; ring
        have h1 : 0 ≤ a - c ^ 2 / b := by linarith
        have h2 : c ^ 2 / b ≤ a := by linarith
        exact (div_le_iff₀ hbPos).mp h2
    calc c ≤ |c| := le_abs_self c
      _ = Real.sqrt (c ^ 2) := (Real.sqrt_sq_eq_abs c).symm
      _ ≤ Real.sqrt (a * b) := Real.sqrt_le_sqrt hcs_sq
      _ = Real.sqrt a * Real.sqrt b := Real.sqrt_mul ha b
  have h12 : Integrable (fun ω => (f ω) ^ 2 + 2 * (f ω * g ω)) μ := hf.add (hfg.const_mul 2)
  have hexp : (fun ω => (f ω + g ω) ^ 2) =
      fun ω => ((f ω) ^ 2 + 2 * (f ω * g ω)) + (g ω) ^ 2 := by funext ω; ring
  have hsum : (∫ ω, (f ω + g ω) ^ 2 ∂μ) = a + 2 * c + b := by
    rw [hexp, integral_add h12 hg, integral_add hf (hfg.const_mul 2), integral_const_mul]
  rw [hsum]
  have hsq : a + 2 * c + b ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := by
    have hrhs : (Real.sqrt a + Real.sqrt b) ^ 2 = a + 2 * (Real.sqrt a * Real.sqrt b) + b := by
      have h1 : (Real.sqrt a + Real.sqrt b) ^ 2 =
          (Real.sqrt a) ^ 2 + 2 * (Real.sqrt a * Real.sqrt b) + (Real.sqrt b) ^ 2 := by ring
      rw [h1, Real.sq_sqrt ha, Real.sq_sqrt hb]
    linarith
  calc Real.sqrt (a + 2 * c + b)
      ≤ Real.sqrt ((Real.sqrt a + Real.sqrt b) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt a + Real.sqrt b := Real.sqrt_sq (by positivity)

private lemma integrable_mul_of_sq_integrable
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ}
    (hf_m : AEMeasurable f μ) (hg_m : AEMeasurable g μ)
    (hf2 : Integrable (fun ω => (f ω) ^ 2) μ)
    (hg2 : Integrable (fun ω => (g ω) ^ 2) μ) :
    Integrable (fun ω => f ω * g ω) μ := by
  refine Integrable.mono' (hf2.add hg2) (hf_m.mul hg_m).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have h1 : 2 * (|f ω| * |g ω|) ≤ (f ω) ^ 2 + (g ω) ^ 2 := by
    nlinarith [sq_nonneg (|f ω| - |g ω|), sq_abs (f ω), sq_abs (g ω)]
  change |f ω| * |g ω| ≤ (f ω) ^ 2 + (g ω) ^ 2
  linarith [sq_nonneg (f ω), sq_nonneg (g ω)]

private noncomputable def dyadicPt (T : ℝ) (m j : ℕ) : ℝ :=
  (j : ℝ) * T / (2 : ℝ) ^ m

private lemma dyadicPt_mem_Icc {T : ℝ} (hT : 0 < T) (m j : ℕ) (hj : j ≤ 2 ^ m) :
    dyadicPt T m j ∈ Set.Icc 0 T := by
  unfold dyadicPt
  constructor
  · positivity
  · rw [div_le_iff₀ (by positivity)]
    have hle : (j : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast hj
    nlinarith

private noncomputable def dyadicGridMax {Ω : Type} (T : ℝ) (Y : ℝ → Ω → ℝ) (m : ℕ) (ω : Ω) : ℝ :=
  (Finset.range (2 ^ m + 1)).sup' (by simp) (fun j => |Y (dyadicPt T m j) ω|)

private noncomputable def dyadicLevelIncMax {Ω : Type} (T : ℝ) (Y : ℝ → Ω → ℝ) (m : ℕ) (ω : Ω) : ℝ :=
  (Finset.range (2 ^ m)).sup' (by simp)
    (fun j => |Y (dyadicPt T (m + 1) (2 * j + 1)) ω - Y (dyadicPt T (m + 1) (2 * j)) ω|)

private lemma dyadicGridMax_mono {Ω : Type} (T : ℝ) (Y : ℝ → Ω → ℝ) (m : ℕ) (ω : Ω) :
    dyadicGridMax T Y m ω ≤ dyadicGridMax T Y (m + 1) ω := by
  unfold dyadicGridMax
  refine Finset.sup'_le _ _ fun j hj => ?_
  have hj_le : j ≤ 2 ^ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h2j_mem : 2 * j ∈ Finset.range (2 ^ (m + 1) + 1) := by
    rw [Finset.mem_range]; omega
  have hpt : dyadicPt T m j = dyadicPt T (m + 1) (2 * j) := by
    unfold dyadicPt
    push_cast
    rw [pow_succ]
    field_simp
  rw [hpt]
  exact Finset.le_sup' (f := fun k => |Y (dyadicPt T (m + 1) k) ω|) h2j_mem

private lemma dyadicGridMax_step_le {Ω : Type} (T : ℝ) (Y : ℝ → Ω → ℝ) (m : ℕ) (ω : Ω) :
    dyadicGridMax T Y (m + 1) ω ≤ dyadicGridMax T Y m ω + dyadicLevelIncMax T Y m ω := by
  unfold dyadicGridMax
  refine Finset.sup'_le _ _ fun k hk => ?_
  have hk_le : k ≤ 2 ^ (m + 1) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have hj_mem : j ∈ Finset.range (2 ^ m + 1) := by
      rw [Finset.mem_range]; omega
    have hpt : dyadicPt T (m + 1) (j + j) = dyadicPt T m j := by
      unfold dyadicPt
      push_cast
      rw [pow_succ]
      field_simp
      ring
    rw [hpt]
    have hinc_nn : 0 ≤ dyadicLevelIncMax T Y m ω := by
      unfold dyadicLevelIncMax
      have h0 : 0 ∈ Finset.range (2 ^ m) := Finset.mem_range.mpr (by positivity)
      exact le_trans (abs_nonneg _)
        (Finset.le_sup' (f := fun i =>
          |Y (dyadicPt T (m + 1) (2 * i + 1)) ω - Y (dyadicPt T (m + 1) (2 * i)) ω|) h0)
    linarith [Finset.le_sup' (f := fun i => |Y (dyadicPt T m i) ω|) hj_mem]
  · have hj_lt : j < 2 ^ m := by
      have : 2 * j + 1 ≤ 2 * 2 ^ m := by simpa [pow_succ, mul_comm] using hk_le
      omega
    have hj_mem_grid : j ∈ Finset.range (2 ^ m + 1) := by
      rw [Finset.mem_range]; omega
    have hj_mem_inc : j ∈ Finset.range (2 ^ m) := Finset.mem_range.mpr hj_lt
    have hpt_even : dyadicPt T (m + 1) (2 * j) = dyadicPt T m j := by
      unfold dyadicPt
      push_cast
      rw [pow_succ]
      field_simp
    have htri : |Y (dyadicPt T (m + 1) (2 * j + 1)) ω| ≤
        |Y (dyadicPt T m j) ω| +
        |Y (dyadicPt T (m + 1) (2 * j + 1)) ω - Y (dyadicPt T (m + 1) (2 * j)) ω| := by
      have h := abs_add_le (Y (dyadicPt T (m + 1) (2 * j)) ω)
        (Y (dyadicPt T (m + 1) (2 * j + 1)) ω - Y (dyadicPt T (m + 1) (2 * j)) ω)
      rw [add_sub_cancel] at h
      have hleft : |Y (dyadicPt T (m + 1) (2 * j)) ω| = |Y (dyadicPt T m j) ω| := by rw [hpt_even]
      linarith
    have h1 := Finset.le_sup' (f := fun i => |Y (dyadicPt T m i) ω|) hj_mem_grid
    have h2 := Finset.le_sup' (f := fun i =>
      |Y (dyadicPt T (m + 1) (2 * i + 1)) ω - Y (dyadicPt T (m + 1) (2 * i)) ω|) hj_mem_inc
    unfold dyadicLevelIncMax
    linarith

private lemma dyadicGridMax_tendsto_sSup
    {Ω : Type} {T : ℝ} (hT : 0 < T) (Y : ℝ → Ω → ℝ) (n : ℕ) (ω : Ω)
    (hCont : ContinuousOn (fun t => Y t ω) (Set.Icc 0 T)) :
    Tendsto (fun N : ℕ => dyadicGridMax T Y (n + N) ω) atTop
      (nhds (sSup ((fun t => |Y t ω|) '' Set.Icc 0 T))) := by
  set S : ℝ := sSup ((fun t => |Y t ω|) '' Set.Icc 0 T)
  have hImg_ne : ((fun t => |Y t ω|) '' Set.Icc 0 T).Nonempty :=
    ⟨|Y 0 ω|, 0, ⟨le_rfl, hT.le⟩, rfl⟩
  have hImg_bdd : BddAbove ((fun t => |Y t ω|) '' Set.Icc 0 T) :=
    (isCompact_Icc.image_of_continuousOn (continuous_abs.comp_continuousOn hCont)).bddAbove
  have hMono : Monotone (fun N : ℕ => dyadicGridMax T Y (n + N) ω) := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | @step k _ ih =>
      exact le_trans ih (by simpa [Nat.add_assoc] using dyadicGridMax_mono T Y (n + k) ω)
  have hLeS : ∀ N : ℕ, dyadicGridMax T Y (n + N) ω ≤ S := by
    intro N
    unfold dyadicGridMax
    refine Finset.sup'_le _ _ fun j hj => ?_
    have hj_le : j ≤ 2 ^ (n + N) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact le_csSup hImg_bdd ⟨dyadicPt T (n + N) j, dyadicPt_mem_Icc hT (n + N) j hj_le, rfl⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨y, ⟨t₀, ht₀, rfl⟩, hS_lt⟩ := exists_lt_of_lt_csSup hImg_ne (by linarith : S - ε / 2 < S)
  have hContAbs : ContinuousWithinAt (fun t => |Y t ω|) (Set.Icc 0 T) t₀ :=
    (continuous_abs.comp_continuousOn hCont) t₀ ht₀
  rw [Metric.continuousWithinAt_iff] at hContAbs
  obtain ⟨δ, hδ, hδ_ball⟩ := hContAbs (ε / 2) (by linarith)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (T / δ)
  refine ⟨N₀, fun N hN => ?_⟩
  have h2pow_gt : T / δ < (2 : ℝ) ^ (n + N) := by
    have h1 : (N₀ : ℝ) ≤ ((n + N : ℕ) : ℝ) := by exact_mod_cast (by omega : N₀ ≤ n + N)
    have h2 : ((n + N : ℕ) : ℝ) < (2 : ℝ) ^ (n + N) := by
      exact_mod_cast Nat.lt_two_pow_self (n := n + N)
    linarith
  have hstep_lt : T / (2 : ℝ) ^ (n + N) < δ := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (n + N) := by positivity
    rw [div_lt_iff₀ hpos]
    have hmul := (div_lt_iff₀ hδ).mp h2pow_gt
    linarith
  set j : ℕ := Nat.floor (t₀ * (2 : ℝ) ^ (n + N) / T)
  have hj_le : j ≤ 2 ^ (n + N) := by
    have hle : t₀ * (2 : ℝ) ^ (n + N) / T ≤ (2 ^ (n + N) : ℕ) := by
      push_cast
      rw [div_le_iff₀ hT]
      nlinarith [ht₀.2, pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (n + N)]
    exact Nat.floor_le_of_le hle
  have hj_mem : j ∈ Finset.range (2 ^ (n + N) + 1) := by
    rw [Finset.mem_range]; omega
  have hpt_mem : dyadicPt T (n + N) j ∈ Set.Icc 0 T := dyadicPt_mem_Icc hT (n + N) j hj_le
  have hdist : dist (dyadicPt T (n + N) j) t₀ < δ := by
    rw [Real.dist_eq]
    have hfl_le : (j : ℝ) ≤ t₀ * (2 : ℝ) ^ (n + N) / T :=
      Nat.floor_le (by have := ht₀.1; positivity)
    have hfl_gt : t₀ * (2 : ℝ) ^ (n + N) / T - 1 < (j : ℝ) :=
      Nat.sub_one_lt_floor _
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (n + N) := by positivity
    have hle1 : dyadicPt T (n + N) j ≤ t₀ := by
      unfold dyadicPt
      rw [div_le_iff₀ hpos]
      have := (le_div_iff₀ hT).mp hfl_le
      linarith
    have hgt1 : t₀ - T / (2 : ℝ) ^ (n + N) < dyadicPt T (n + N) j := by
      unfold dyadicPt
      have h1 : (t₀ * (2 : ℝ) ^ (n + N) / T - 1) * T / (2 : ℝ) ^ (n + N) <
          (j : ℝ) * T / (2 : ℝ) ^ (n + N) :=
        div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hfl_gt hT) hpos
      have h2 : (t₀ * (2 : ℝ) ^ (n + N) / T - 1) * T / (2 : ℝ) ^ (n + N) =
          t₀ - T / (2 : ℝ) ^ (n + N) := by
        field_simp [hT.ne', hpos.ne']
      linarith
    rw [abs_of_nonpos (by linarith)]
    linarith
  have hclose : |(|Y (dyadicPt T (n + N) j) ω| - |Y t₀ ω|)| < ε / 2 := by
    simpa [Real.dist_eq] using hδ_ball hpt_mem hdist
  have hgrid_ge : |Y (dyadicPt T (n + N) j) ω| ≤ dyadicGridMax T Y (n + N) ω :=
    Finset.le_sup' (f := fun i => |Y (dyadicPt T (n + N) i) ω|) hj_mem
  have hgrid_le : dyadicGridMax T Y (n + N) ω ≤ S := hLeS N
  rw [Real.dist_eq, abs_of_nonpos (by linarith)]
  have h1 : |Y t₀ ω| - ε / 2 < |Y (dyadicPt T (n + N) j) ω| := by
    linarith [(abs_lt.mp hclose).1]
  linarith

/-- Section 6.5, chaining in `L²`. Let `Y` have continuous paths on `[0, T]`, let `Y_t` be centered Gaussian with variance at
most `(A κ)²`, and let `Y_t - Y_s` be centered Gaussian with variance at most `A² |t - s|`. For `0 < κ ≤ 1/2`,
`(E sup_{t ≤ T} |Y_t|²)^{1/2} ≤ C A (1 + √T) κ √(log(1/κ))` with a universal `C`. -/
theorem gaussian_process_dyadic_chaining_L2_proof :
    ∃ C_ch : ℝ, 0 < C_ch ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (T A κ : ℝ), 0 < T → 0 < A → 0 < κ → κ ≤ (2 : ℝ)⁻¹ →
        ∀ (Y : ℝ → Ω → ℝ),
        (∀ ω, ContinuousOn (fun t => Y t ω) (Set.Icc 0 T)) →
        (∀ t ∈ Set.Icc 0 T, ∃ v : NNReal, (v : ℝ) ≤ (A * κ) ^ 2 ∧
          HasLaw (Y t) (gaussianReal 0 v) μ) →
        (∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, ∃ v : NNReal, (v : ℝ) ≤ A ^ 2 * |t - s| ∧
          HasLaw (fun ω => Y t ω - Y s ω) (gaussianReal 0 v) μ) →
        let S : Ω → ℝ := fun ω => sSup ((fun t => |Y t ω|) '' Set.Icc 0 T)
        Integrable (fun ω => (S ω) ^ 2) μ ∧
        Real.sqrt (∫ ω, (S ω) ^ 2 ∂μ) ≤
          C_ch * A * (1 + Real.sqrt T) * κ * Real.sqrt (Real.log (1 / κ)) := by
  obtain ⟨C_dyad, hCdyad, hdyad⟩ := dyadic_chaining_upper_rate_proof
  refine ⟨4 * C_dyad, by positivity, ?_⟩
  intro Ω _ μ _ T A κ hT hA hκ hκhalf Y hCont hMargin hInc S
  set n : ℕ := Nat.ceil (2 * Real.log (1 / κ) / Real.log 2)
  set B : ℝ := 4 * C_dyad * A * (1 + Real.sqrt T) * κ * Real.sqrt (Real.log (1 / κ))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_nonneg : 0 ≤ Real.log (1 / κ) := by
    apply Real.log_nonneg; rw [one_le_div hκ]; linarith
  have hB_nonneg : 0 ≤ B := by dsimp [B]; positivity
  -- Helper: L² bound on M_n
  have hMn :
      AEMeasurable (dyadicGridMax T Y n) μ ∧
      Integrable (fun ω => (dyadicGridMax T Y n ω) ^ 2) μ ∧
      Real.sqrt (∫ ω, (dyadicGridMax T Y n ω) ^ 2 ∂μ) ≤
        4 * A * κ * Real.sqrt ((n : ℝ) + 1) := by
    have hTotal : ∀ j : ℕ, ∃ v : NNReal,
        j ∈ Finset.range (2 ^ n + 1) → (v : ℝ) ≤ (A * κ) ^ 2 ∧
          HasLaw (Y (dyadicPt T n j)) (gaussianReal 0 v) μ := fun j => by
      by_cases h : j ∈ Finset.range (2 ^ n + 1)
      · obtain ⟨w, hw1, hw2⟩ := hMargin _
          (dyadicPt_mem_Icc hT n j (Nat.lt_succ_iff.mp (Finset.mem_range.mp h)))
        exact ⟨w, fun _ => ⟨hw1, hw2⟩⟩
      · exact ⟨0, fun hj => absurd hj h⟩
    choose v' hv' using hTotal
    have hUp := finite_gaussian_max_upper_bound_proof μ (Finset.range (2 ^ n + 1)) (by simp)
      (A * κ) (mul_pos hA hκ) v' (fun j hj => (hv' j hj).1)
      (fun j => Y (dyadicPt T n j)) (fun j hj => (hv' j hj).2)
    have hCard_le : (2 : ℝ) * ((Finset.range (2 ^ n + 1)).card : ℝ) ≤ (2 : ℝ) ^ (n + 2) := by
      rw [Finset.card_range]
      push_cast
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      rw [pow_succ, pow_succ]
      linarith
    have hLog_le : Real.log (2 * ((Finset.range (2 ^ n + 1)).card : ℝ)) + 1 ≤
        8 * ((n : ℝ) + 1) := by
      have hpos : (0 : ℝ) < 2 * ((Finset.range (2 ^ n + 1)).card : ℝ) := by
        rw [Finset.card_range]; positivity
      have h1 := Real.log_le_log hpos hCard_le
      rw [Real.log_pow] at h1
      have hlog2_lt1 : Real.log 2 ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      push_cast at h1
      nlinarith
    have hSq : (∫ ω, (dyadicGridMax T Y n ω) ^ 2 ∂μ) ≤
        (4 * A * κ * Real.sqrt ((n : ℝ) + 1)) ^ 2 := by
      have h1 : (∫ ω, (dyadicGridMax T Y n ω) ^ 2 ∂μ) ≤
          2 * (A * κ) ^ 2 * (Real.log (2 * ((Finset.range (2 ^ n + 1)).card : ℝ)) + 1) := hUp.2.2.2.2
      have h2 : 2 * (A * κ) ^ 2 * (Real.log (2 * ((Finset.range (2 ^ n + 1)).card : ℝ)) + 1) ≤
          2 * (A * κ) ^ 2 * (8 * ((n : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hLog_le (by positivity)
      have h3 : 2 * (A * κ) ^ 2 * (8 * ((n : ℝ) + 1)) =
          (4 * A * κ * Real.sqrt ((n : ℝ) + 1)) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
      linarith
    refine ⟨hUp.1.aemeasurable, hUp.2.2.2.1, ?_⟩
    calc Real.sqrt (∫ ω, (dyadicGridMax T Y n ω) ^ 2 ∂μ)
        ≤ Real.sqrt ((4 * A * κ * Real.sqrt ((n : ℝ) + 1)) ^ 2) := Real.sqrt_le_sqrt hSq
      _ = 4 * A * κ * Real.sqrt ((n : ℝ) + 1) := Real.sqrt_sq (by positivity)
  -- Helper: L² bound on each increment level D_m = dyadicLevelIncMax T Y m
  have hDk : ∀ m : ℕ,
      AEMeasurable (dyadicLevelIncMax T Y m) μ ∧
      Integrable (fun ω => (dyadicLevelIncMax T Y m ω) ^ 2) μ ∧
      Real.sqrt (∫ ω, (dyadicLevelIncMax T Y m ω) ^ 2 ∂μ) ≤
        4 * A * Real.sqrt T * (2 : ℝ) ^ (-(((m + 1 : ℕ) : ℝ) / 2)) *
          Real.sqrt (((m + 1 : ℕ) : ℝ) + 1) := by
    intro m
    set σ : ℝ := A * Real.sqrt T * (2 : ℝ) ^ (-(((m + 1 : ℕ) : ℝ) / 2))
    have hσ_pos : 0 < σ := by dsimp [σ]; positivity
    have hσ_sq : σ ^ 2 = A ^ 2 * (T / (2 : ℝ) ^ (m + 1)) := by
      dsimp only [σ]
      have h2sq : ((2 : ℝ) ^ (-(((m + 1 : ℕ) : ℝ) / 2))) ^ 2 = ((2 : ℝ) ^ (m + 1))⁻¹ := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ _) 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have hexp : -(((m + 1 : ℕ) : ℝ) / 2) * (2 : ℕ) = -((m + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [hexp, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
      rw [mul_pow, mul_pow, Real.sq_sqrt hT.le, h2sq]
      ring
    have hTotal : ∀ j : ℕ, ∃ v : NNReal,
        j ∈ Finset.range (2 ^ m) → (v : ℝ) ≤ σ ^ 2 ∧
          HasLaw (fun ω => Y (dyadicPt T (m + 1) (2 * j + 1)) ω - Y (dyadicPt T (m + 1) (2 * j)) ω)
            (gaussianReal 0 v) μ := fun j => by
      by_cases hj : j ∈ Finset.range (2 ^ m)
      · have hj_lt : j < 2 ^ m := Finset.mem_range.mp hj
        have h1 : dyadicPt T (m + 1) (2 * j) ∈ Set.Icc 0 T :=
          dyadicPt_mem_Icc hT (m + 1) (2 * j) (by rw [pow_succ]; omega)
        have h2 : dyadicPt T (m + 1) (2 * j + 1) ∈ Set.Icc 0 T :=
          dyadicPt_mem_Icc hT (m + 1) (2 * j + 1) (by rw [pow_succ]; omega)
        obtain ⟨w, hw1, hw2⟩ := hInc _ h1 _ h2
        have hdiff : |dyadicPt T (m + 1) (2 * j + 1) - dyadicPt T (m + 1) (2 * j)| =
            T / (2 : ℝ) ^ (m + 1) := by
          unfold dyadicPt
          have heq : ((2 * j + 1 : ℕ) : ℝ) * T / (2 : ℝ) ^ (m + 1) -
              ((2 * j : ℕ) : ℝ) * T / (2 : ℝ) ^ (m + 1) = T / (2 : ℝ) ^ (m + 1) := by
            push_cast; ring
          rw [heq, abs_of_pos (by positivity)]
        rw [hdiff, ← hσ_sq] at hw1
        exact ⟨w, fun _ => ⟨hw1, hw2⟩⟩
      · exact ⟨0, fun h => absurd h hj⟩
    choose v' hv' using hTotal
    have hUp := finite_gaussian_max_upper_bound_proof μ (Finset.range (2 ^ m)) (by simp)
      σ hσ_pos v' (fun j hj => (hv' j hj).1)
      (fun j ω => Y (dyadicPt T (m + 1) (2 * j + 1)) ω - Y (dyadicPt T (m + 1) (2 * j)) ω)
      (fun j hj => (hv' j hj).2)
    have hCard_eq : 2 * ((Finset.range (2 ^ m)).card : ℝ) = (2 : ℝ) ^ (m + 1) := by
      rw [Finset.card_range]; push_cast; rw [pow_succ]; ring
    have hLog_le : Real.log (2 * ((Finset.range (2 ^ m)).card : ℝ)) + 1 ≤
        8 * (((m + 1 : ℕ) : ℝ) + 1) := by
      rw [hCard_eq, Real.log_pow]
      have hlog2_lt1 : Real.log 2 ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    have hSq : (∫ ω, (dyadicLevelIncMax T Y m ω) ^ 2 ∂μ) ≤
        (4 * σ * Real.sqrt (((m + 1 : ℕ) : ℝ) + 1)) ^ 2 := by
      have h1 : (∫ ω, (dyadicLevelIncMax T Y m ω) ^ 2 ∂μ) ≤
          2 * σ ^ 2 * (Real.log (2 * ((Finset.range (2 ^ m)).card : ℝ)) + 1) := hUp.2.2.2.2
      have h2 : 2 * σ ^ 2 * (Real.log (2 * ((Finset.range (2 ^ m)).card : ℝ)) + 1) ≤
          2 * σ ^ 2 * (8 * (((m + 1 : ℕ) : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hLog_le (by positivity)
      have h3 : 2 * σ ^ 2 * (8 * (((m + 1 : ℕ) : ℝ) + 1)) =
          (4 * σ * Real.sqrt (((m + 1 : ℕ) : ℝ) + 1)) ^ 2 := by
        have hm1_nn : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) + 1 := by positivity
        conv_rhs => rw [mul_pow, mul_pow, Real.sq_sqrt hm1_nn]
        ring
      exact le_trans h1 (le_trans h2 h3.le)
    refine ⟨hUp.1.aemeasurable, hUp.2.2.2.1, ?_⟩
    calc Real.sqrt (∫ ω, (dyadicLevelIncMax T Y m ω) ^ 2 ∂μ)
        ≤ Real.sqrt ((4 * σ * Real.sqrt (((m + 1 : ℕ) : ℝ) + 1)) ^ 2) := Real.sqrt_le_sqrt hSq
      _ = 4 * σ * Real.sqrt (((m + 1 : ℕ) : ℝ) + 1) := Real.sqrt_sq (by positivity)
      _ = 4 * A * Real.sqrt T * (2 : ℝ) ^ (-(((m + 1 : ℕ) : ℝ) / 2)) *
            Real.sqrt (((m + 1 : ℕ) : ℝ) + 1) := by dsimp [σ]; ring
  -- Induction on N for L² norm of M_{n+N}
  have hStep : ∀ N : ℕ,
      AEMeasurable (dyadicGridMax T Y (n + N)) μ ∧
      Integrable (fun ω => (dyadicGridMax T Y (n + N) ω) ^ 2) μ ∧
      Real.sqrt (∫ ω, (dyadicGridMax T Y (n + N) ω) ^ 2 ∂μ) ≤
        4 * A * κ * Real.sqrt ((n : ℝ) + 1) +
        ∑ k ∈ Finset.range N,
          4 * A * Real.sqrt T * (2 : ℝ) ^ (-(((n + 1 + k : ℕ) : ℝ) / 2)) *
            Real.sqrt (((n + 1 + k : ℕ) : ℝ) + 1) := by
    intro N
    induction N with
    | zero =>
      simpa using hMn
    | succ N ih =>
      obtain ⟨ih_m, ih_int, ih_le⟩ := ih
      obtain ⟨dk_m, dk_int, dk_le⟩ := hDk (n + N)
      have hGrid_aem : AEMeasurable (dyadicGridMax T Y (n + (N + 1))) μ := by
        -- Build directly from hMargin
        have hTotal : ∀ j : ℕ, ∃ v : NNReal,
            j ∈ Finset.range (2 ^ (n + (N + 1)) + 1) → (v : ℝ) ≤ (A * κ) ^ 2 ∧
              HasLaw (Y (dyadicPt T (n + (N + 1)) j)) (gaussianReal 0 v) μ := fun j => by
          by_cases h : j ∈ Finset.range (2 ^ (n + (N + 1)) + 1)
          · obtain ⟨w, hw1, hw2⟩ := hMargin _
              (dyadicPt_mem_Icc hT (n + (N + 1)) j (Nat.lt_succ_iff.mp (Finset.mem_range.mp h)))
            exact ⟨w, fun _ => ⟨hw1, hw2⟩⟩
          · exact ⟨0, fun hj => absurd hj h⟩
        choose v' hv' using hTotal
        exact (finite_gaussian_max_upper_bound_proof μ (Finset.range (2 ^ (n + (N + 1)) + 1))
          (by simp) (A * κ) (mul_pos hA hκ) v' (fun j hj => (hv' j hj).1)
          (fun j => Y (dyadicPt T (n + (N + 1)) j)) (fun j hj => (hv' j hj).2)).1.aemeasurable
      have hCross := integrable_mul_of_sq_integrable ih_m dk_m ih_int dk_int
      have hAddSq : Integrable (fun ω =>
          (dyadicGridMax T Y (n + N) ω + dyadicLevelIncMax T Y (n + N) ω) ^ 2) μ := by
        have h1 : (fun ω => (dyadicGridMax T Y (n + N) ω + dyadicLevelIncMax T Y (n + N) ω) ^ 2) =
            fun ω => ((dyadicGridMax T Y (n + N) ω) ^ 2 +
              2 * (dyadicGridMax T Y (n + N) ω * dyadicLevelIncMax T Y (n + N) ω)) +
              (dyadicLevelIncMax T Y (n + N) ω) ^ 2 := by funext ω; ring
        rw [h1]
        exact (ih_int.add (hCross.const_mul 2)).add dk_int
      have hPtSq : ∀ ω, (dyadicGridMax T Y (n + (N + 1)) ω) ^ 2 ≤
          (dyadicGridMax T Y (n + N) ω + dyadicLevelIncMax T Y (n + N) ω) ^ 2 := by
        intro ω
        have hnn : 0 ≤ dyadicGridMax T Y (n + (N + 1)) ω := by
          unfold dyadicGridMax
          exact le_trans (abs_nonneg _)
            (Finset.le_sup' (f := fun j => |Y (dyadicPt T (n + (N + 1)) j) ω|)
              (Finset.mem_range.mpr (Nat.succ_pos _)))
        exact pow_le_pow_left₀ hnn
          (by simpa [Nat.add_assoc] using dyadicGridMax_step_le T Y (n + N) ω) 2
      have hGrid_int : Integrable (fun ω => (dyadicGridMax T Y (n + (N + 1)) ω) ^ 2) μ := by
        refine Integrable.mono' hAddSq (hGrid_aem.pow_const 2).aestronglyMeasurable
          (ae_of_all _ fun ω => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hPtSq ω
      have hL2 := l2_add_le_of_integrable μ (dyadicGridMax T Y (n + N))
        (dyadicLevelIncMax T Y (n + N)) ih_int dk_int hCross
      have hMonoInt : Real.sqrt (∫ ω, (dyadicGridMax T Y (n + (N + 1)) ω) ^ 2 ∂μ) ≤
          Real.sqrt (∫ ω, (dyadicGridMax T Y (n + N) ω + dyadicLevelIncMax T Y (n + N) ω) ^ 2 ∂μ) :=
        Real.sqrt_le_sqrt (integral_mono hGrid_int hAddSq hPtSq)
      refine ⟨hGrid_aem, hGrid_int, ?_⟩
      rw [Finset.sum_range_succ]
      have hIdx : n + N + 1 = n + 1 + N := by omega
      rw [hIdx] at dk_le
      linarith
  -- Summability of the chaining tail
  have hTailSummable : Summable (fun k : ℕ =>
      (2 : ℝ) ^ (-(((n + 1 + k : ℕ) : ℝ) / 2)) * Real.sqrt (((n + 1 + k : ℕ) : ℝ) + 1)) := by
    have hk_le_all : ∀ k : ℕ, (k : ℝ) ≤ 4 * (5 / 4 : ℝ) ^ k := by
      intro k
      induction k with
      | zero => norm_num
      | succ j ihj =>
        have hge1 : (1 : ℝ) ≤ (5 / 4 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        have hstep : 4 * (5 / 4 : ℝ) ^ (j + 1) = 4 * (5 / 4 : ℝ) ^ j + (5 / 4 : ℝ) ^ j := by
          rw [pow_succ]; ring
        rw [Nat.cast_succ]
        linarith
    have hdom' : ∀ k : ℕ, (2 : ℝ) ^ (-(((n + 1 + k : ℕ) : ℝ) / 2)) *
        Real.sqrt (((n + 1 + k : ℕ) : ℝ) + 1) ≤
        (4 * ((n : ℝ) + 2)) * (5 / (4 * Real.sqrt 2)) ^ k := by
      intro k
      have hpow : (2 : ℝ) ^ (-(((n + 1 + k : ℕ) : ℝ) / 2)) ≤ (1 / Real.sqrt 2) ^ k := by
        have h1 : (2 : ℝ) ^ (-(((n + 1 + k : ℕ) : ℝ) / 2)) ≤ (2 : ℝ) ^ (-((k : ℝ) / 2)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
            have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
            push_cast; linarith)
        have h2 : (1 / Real.sqrt 2) ^ k = (2 : ℝ) ^ (-((k : ℝ) / 2)) := by
          rw [one_div, inv_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast ((2 : ℝ) ^ _) k,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
          congr 1; ring
        rw [h2]; exact h1
      have hk_le : (k : ℝ) ≤ 4 * (5 / 4 : ℝ) ^ k := hk_le_all k
      have hge1' : (1 : ℝ) ≤ (5 / 4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      have hsqrt_le : Real.sqrt (((n + 1 + k : ℕ) : ℝ) + 1) ≤ (4 * ((n : ℝ) + 2)) * (5 / 4 : ℝ) ^ k := by
        have h1 : Real.sqrt (((n + 1 + k : ℕ) : ℝ) + 1) ≤ ((n + 1 + k : ℕ) : ℝ) + 1 := by
          have hge1 : (1 : ℝ) ≤ ((n + 1 + k : ℕ) : ℝ) + 1 := by
            have : (0 : ℝ) ≤ ((n + 1 + k : ℕ) : ℝ) := Nat.cast_nonneg _
            linarith
          nlinarith [Real.sq_sqrt (by linarith : (0 : ℝ) ≤ ((n + 1 + k : ℕ) : ℝ) + 1),
            Real.sqrt_nonneg (((n + 1 + k : ℕ) : ℝ) + 1)]
        have hcast : ((n + 1 + k : ℕ) : ℝ) + 1 = (n : ℝ) + 2 + (k : ℝ) := by push_cast; ring
        have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have h2 : (n : ℝ) + 2 + (k : ℝ) ≤ (4 * ((n : ℝ) + 2)) * (5 / 4 : ℝ) ^ k := by nlinarith
        linarith
      have hmul := mul_le_mul hpow hsqrt_le (Real.sqrt_nonneg _) (by positivity)
      have hcomb : (1 / Real.sqrt 2) ^ k * ((4 * ((n : ℝ) + 2)) * (5 / 4 : ℝ) ^ k) =
          (4 * ((n : ℝ) + 2)) * (5 / (4 * Real.sqrt 2)) ^ k := by
        rw [← mul_assoc, mul_comm ((1 / Real.sqrt 2) ^ k), mul_assoc, ← mul_pow]
        congr 2
        field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
      exact hcomb ▸ hmul
    have hr_lt1 : 5 / (4 * Real.sqrt 2) < 1 := by
      rw [div_lt_one (by positivity)]
      have hsq : (5 : ℝ) ^ 2 < (4 * Real.sqrt 2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      nlinarith [Real.sqrt_nonneg 2]
    exact Summable.of_nonneg_of_le (fun k => by positivity) hdom'
      ((summable_geometric_of_lt_one (by positivity) hr_lt1).mul_left _)
  -- Uniform L² bound for every N
  have hUnif : ∀ N : ℕ, (∫ ω, (dyadicGridMax T Y (n + N) ω) ^ 2 ∂μ) ≤ B ^ 2 := by
    intro N
    have hN := (hStep N).2.2
    have hSum_le : (∑ k ∈ Finset.range N,
        4 * A * Real.sqrt T * (2 : ℝ) ^ (-(((n + 1 + k : ℕ) : ℝ) / 2)) *
          Real.sqrt (((n + 1 + k : ℕ) : ℝ) + 1)) ≤
        4 * A * Real.sqrt T *
          ∑' k : ℕ, (2 : ℝ) ^ (-(((n + 1 + k : ℕ) : ℝ) / 2)) *
            Real.sqrt (((n + 1 + k : ℕ) : ℝ) + 1) := by
      have hfac : (∑ k ∈ Finset.range N,
          4 * A * Real.sqrt T * (2 : ℝ) ^ (-(((n + 1 + k : ℕ) : ℝ) / 2)) *
            Real.sqrt (((n + 1 + k : ℕ) : ℝ) + 1)) =
          4 * A * Real.sqrt T * ∑ k ∈ Finset.range N,
            (2 : ℝ) ^ (-(((n + 1 + k : ℕ) : ℝ) / 2)) *
              Real.sqrt (((n + 1 + k : ℕ) : ℝ) + 1) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [hfac]
      exact mul_le_mul_of_nonneg_left
        (hTailSummable.sum_le_tsum (Finset.range N) (fun k _ => by positivity)) (by positivity)
    have hCh := hdyad κ hκ hκhalf
    dsimp only at hCh
    have hRoot_le : Real.sqrt (∫ ω, (dyadicGridMax T Y (n + N) ω) ^ 2 ∂μ) ≤ B := by
      have h1 : 4 * A * κ * Real.sqrt ((n : ℝ) + 1) +
          4 * A * Real.sqrt T *
            ∑' k : ℕ, (2 : ℝ) ^ (-(((n + 1 + k : ℕ) : ℝ) / 2)) *
              Real.sqrt (((n + 1 + k : ℕ) : ℝ) + 1) ≤
          4 * A * (1 + Real.sqrt T) *
            (κ * Real.sqrt ((n : ℝ) + 1) +
              ∑' k : ℕ, (2 : ℝ) ^ (-(((n + 1 + k : ℕ) : ℝ) / 2)) *
                Real.sqrt (((n + 1 + k : ℕ) : ℝ) + 1)) := by
        have htsum_nn : 0 ≤ ∑' k : ℕ, (2 : ℝ) ^ (-(((n + 1 + k : ℕ) : ℝ) / 2)) *
            Real.sqrt (((n + 1 + k : ℕ) : ℝ) + 1) := tsum_nonneg fun k => by positivity
        have h1t : 0 ≤ 4 * A * Real.sqrt T * (κ * Real.sqrt ((n : ℝ) + 1)) := by positivity
        have h2t : 0 ≤ 4 * A * ∑' k : ℕ, (2 : ℝ) ^ (-(((n + 1 + k : ℕ) : ℝ) / 2)) *
            Real.sqrt (((n + 1 + k : ℕ) : ℝ) + 1) := by positivity
        linarith
      have h2 := mul_le_mul_of_nonneg_left hCh (by positivity : (0 : ℝ) ≤ 4 * A * (1 + Real.sqrt T))
      dsimp only [B]
      linarith
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hRoot_le 2
    rwa [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at hsq
  -- Pass N → ∞ via Monotone Convergence (lintegral_iSup')
  have hS_aem : AEMeasurable S μ :=
    aemeasurable_of_tendsto_metrizable_ae atTop (fun N => (hStep N).1)
      (ae_of_all _ fun ω => dyadicGridMax_tendsto_sSup hT Y n ω (hCont ω))
  have hS_nonneg : ∀ ω, 0 ≤ S ω := fun ω => by
    have h1 := dyadicGridMax_tendsto_sSup hT Y n ω (hCont ω)
    exact ge_of_tendsto' h1 fun N => by
      unfold dyadicGridMax
      exact le_trans (abs_nonneg _)
        (Finset.le_sup' (f := fun j => |Y (dyadicPt T (n + N) j) ω|)
          (Finset.mem_range.mpr (Nat.succ_pos _)))
  have hMonoENN : Monotone (fun N ω => ENNReal.ofReal ((dyadicGridMax T Y (n + N) ω) ^ 2)) := by
    intro a b hab ω
    refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ?_ ?_ 2)
    · unfold dyadicGridMax
      exact le_trans (abs_nonneg _)
        (Finset.le_sup' (f := fun j => |Y (dyadicPt T (n + a) j) ω|)
          (Finset.mem_range.mpr (Nat.succ_pos _)))
    · induction hab with
      | refl => exact le_rfl
      | @step k _ ih =>
        exact le_trans ih (by simpa [Nat.add_assoc] using dyadicGridMax_mono T Y (n + k) ω)
  have hSupENN : ∀ ω, (⨆ N : ℕ, ENNReal.ofReal ((dyadicGridMax T Y (n + N) ω) ^ 2)) =
      ENNReal.ofReal ((S ω) ^ 2) := by
    intro ω
    have htend : Tendsto (fun N : ℕ => ENNReal.ofReal ((dyadicGridMax T Y (n + N) ω) ^ 2))
        atTop (nhds (ENNReal.ofReal ((S ω) ^ 2))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp
        ((continuous_pow 2).continuousAt.tendsto.comp (dyadicGridMax_tendsto_sSup hT Y n ω (hCont ω)))
    exact tendsto_nhds_unique (tendsto_atTop_iSup fun a b hab => hMonoENN hab ω) htend
  have hLint_le : (∫⁻ ω, ENNReal.ofReal ((S ω) ^ 2) ∂μ) ≤ ENNReal.ofReal (B ^ 2) := by
    have hEq : (fun ω => ENNReal.ofReal ((S ω) ^ 2)) =
        fun ω => ⨆ N : ℕ, ENNReal.ofReal ((dyadicGridMax T Y (n + N) ω) ^ 2) := by
      funext ω; exact (hSupENN ω).symm
    rw [hEq, lintegral_iSup' (f := fun N ω => ENNReal.ofReal ((dyadicGridMax T Y (n + N) ω) ^ 2))
      (fun N => ENNReal.continuous_ofReal.measurable.comp_aemeasurable ((hStep N).1.pow_const 2))
      (ae_of_all _ fun ω a b hab => hMonoENN hab ω)]
    refine iSup_le fun N => ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hStep N).2.1 (ae_of_all _ fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hUnif N)
  have hS2_int : Integrable (fun ω => (S ω) ^ 2) μ := by
    refine ⟨(hS_aem.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)]
    exact lt_of_le_of_lt hLint_le ENNReal.ofReal_lt_top
  have hInt_le : (∫ ω, (S ω) ^ 2 ∂μ) ≤ B ^ 2 := by
    rw [← ENNReal.ofReal_le_ofReal_iff (sq_nonneg B),
      ofReal_integral_eq_lintegral_ofReal hS2_int (ae_of_all _ fun _ => sq_nonneg _)]
    exact hLint_le
  refine ⟨hS2_int, ?_⟩
  calc Real.sqrt (∫ ω, (S ω) ^ 2 ∂μ)
      ≤ Real.sqrt (B ^ 2) := Real.sqrt_le_sqrt hInt_le
    _ = B := Real.sqrt_sq hB_nonneg

/-! ### The weighted norm (6.2): continuity of paths, and the supremum of the distance -/

/-- If `X` is continuous on `[0, T]` in the norm (6.2), then every coefficient `t ↦ X t j c` is continuous on `[0, T]`. -/
theorem continuousOn_coord_of_continuousOnH10 {T : ℝ} {X : HermitePath4}
    (hH10 : ContinuousOnH10 T X) (j : Fin 3 → ℕ) (c : Fin 4) :
    ContinuousOn (fun t => X t j c) (Set.Icc 0 T) := by
  intro t ht
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hw_pos : 0 < hermiteWeight10 j := by unfold hermiteWeight10; positivity
  obtain ⟨δ, hδ, hBall⟩ := hH10.2 t ht (Real.sqrt (hermiteWeight10 j) * ε) (by positivity)
  refine ⟨δ, hδ, fun s hs hdist => ?_⟩
  have hst : |s - t| < δ := by simpa [Real.dist_eq] using hdist
  have hD := hBall s hs hst
  have hDiffSum : Summable (fun k : Fin 3 → ℕ =>
      hermiteWeight10 k * ∑ c' : Fin 4, (X s k c' - X t k c') ^ 2) := by
    have h1 := hH10.1 s hs
    have h2 := hH10.1 t ht
    refine Summable.of_nonneg_of_le (fun k => by
      have : 0 ≤ hermiteWeight10 k := by unfold hermiteWeight10; positivity
      exact mul_nonneg this (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      (fun k => ?_) ((h1.add h2).mul_left 2)
    have hw_nn : 0 ≤ hermiteWeight10 k := by unfold hermiteWeight10; positivity
    have hsum_le : (∑ c' : Fin 4, (X s k c' - X t k c') ^ 2) ≤
        2 * (∑ c' : Fin 4, (X s k c') ^ 2 + ∑ c' : Fin 4, (X t k c') ^ 2) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_le_sum fun c' _ => by nlinarith [sq_nonneg (X s k c' + X t k c')]
    have := mul_le_mul_of_nonneg_left hsum_le hw_nn
    linarith
  have hTerm : hermiteWeight10 j * (X s j c - X t j c) ^ 2 ≤
      hermiteNormNeg10Sq (fun k c' => X s k c' - X t k c') := by
    unfold hermiteNormNeg10Sq
    have h1 : hermiteWeight10 j * (X s j c - X t j c) ^ 2 ≤
        hermiteWeight10 j * ∑ c' : Fin 4, (X s j c' - X t j c') ^ 2 :=
      mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (f := fun c' : Fin 4 => (X s j c' - X t j c') ^ 2)
          (fun c' _ => sq_nonneg _) (Finset.mem_univ c)) hw_pos.le
    exact le_trans h1 (hDiffSum.le_tsum j (fun k _ => by
      have : 0 ≤ hermiteWeight10 k := by unfold hermiteWeight10; positivity
      exact mul_nonneg this (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
  have hSqrt : Real.sqrt (hermiteWeight10 j) * |X s j c - X t j c| ≤
      hermiteDistNeg10 (X s) (X t) := by
    unfold hermiteDistNeg10
    calc Real.sqrt (hermiteWeight10 j) * |X s j c - X t j c|
        = Real.sqrt (hermiteWeight10 j * (X s j c - X t j c) ^ 2) := by
          rw [Real.sqrt_mul hw_pos.le, Real.sqrt_sq_eq_abs]
      _ ≤ Real.sqrt (hermiteNormNeg10Sq (fun k c' => X s k c' - X t k c')) :=
          Real.sqrt_le_sqrt hTerm
  have hlt : Real.sqrt (hermiteWeight10 j) * |X s j c - X t j c| <
      Real.sqrt (hermiteWeight10 j) * ε := lt_of_le_of_lt hSqrt hD
  rw [Real.dist_eq]
  exact lt_of_mul_lt_mul_left hlt (Real.sqrt_nonneg _)

private lemma hermiteDistNeg10_triangle {x y z : HermiteState4}
    (hxy : Summable (fun j : Fin 3 → ℕ => hermiteWeight10 j * ∑ c : Fin 4, (x j c - y j c) ^ 2))
    (hyz : Summable (fun j : Fin 3 → ℕ => hermiteWeight10 j * ∑ c : Fin 4, (y j c - z j c) ^ 2)) :
    Summable (fun j : Fin 3 → ℕ => hermiteWeight10 j * ∑ c : Fin 4, (x j c - z j c) ^ 2) ∧
    hermiteDistNeg10 x z ≤ hermiteDistNeg10 x y + hermiteDistNeg10 y z := by
  have hxz : Summable (fun j : Fin 3 → ℕ => hermiteWeight10 j * ∑ c : Fin 4, (x j c - z j c) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun j => by
      have hw : 0 ≤ hermiteWeight10 j := by unfold hermiteWeight10; positivity
      exact mul_nonneg hw (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      (fun j => ?_) ((hxy.add hyz).mul_left 2)
    have hw : 0 ≤ hermiteWeight10 j := by unfold hermiteWeight10; positivity
    have hsum : (∑ c : Fin 4, (x j c - z j c) ^ 2) ≤
        2 * (∑ c : Fin 4, (x j c - y j c) ^ 2 + ∑ c : Fin 4, (y j c - z j c) ^ 2) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_le_sum fun c _ => by
        have : x j c - z j c = (x j c - y j c) + (y j c - z j c) := by ring
        rw [this]
        nlinarith [sq_nonneg ((x j c - y j c) - (y j c - z j c))]
    have := mul_le_mul_of_nonneg_left hsum hw
    linarith
  refine ⟨hxz, ?_⟩
  -- For every finite subset F, √(∑_F |x-z|^2) ≤ √(∑_F |x-y|^2) + √(∑_F |y-z|^2) ≤ d(x,y) + d(y,z)
  have hFin : ∀ F : Finset (Fin 3 → ℕ),
      ∑ j ∈ F, hermiteWeight10 j * ∑ c : Fin 4, (x j c - z j c) ^ 2 ≤
        (hermiteDistNeg10 x y + hermiteDistNeg10 y z) ^ 2 := by
    intro F
    set A : ℝ := ∑ j ∈ F, hermiteWeight10 j * ∑ c : Fin 4, (x j c - y j c) ^ 2
    set B : ℝ := ∑ j ∈ F, hermiteWeight10 j * ∑ c : Fin 4, (y j c - z j c) ^ 2
    set C : ℝ := ∑ j ∈ F, hermiteWeight10 j * ∑ c : Fin 4, (x j c - y j c) * (y j c - z j c)
    have hA_nn : 0 ≤ A := Finset.sum_nonneg fun j _ =>
      mul_nonneg (by unfold hermiteWeight10; positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hB_nn : 0 ≤ B := Finset.sum_nonneg fun j _ =>
      mul_nonneg (by unfold hermiteWeight10; positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hExp : (∑ j ∈ F, hermiteWeight10 j * ∑ c : Fin 4, (x j c - z j c) ^ 2) = A + 2 * C + B := by
      dsimp only [A, B, C]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Fin.sum_univ_four]
      ring
    have hQuad : ∀ t : ℝ, 0 ≤ t ^ 2 * A + 2 * t * C + B := by
      intro t
      have hnn : 0 ≤ ∑ j ∈ F, hermiteWeight10 j *
          ∑ c : Fin 4, (t * (x j c - y j c) + (y j c - z j c)) ^ 2 :=
        Finset.sum_nonneg fun j _ =>
          mul_nonneg (by unfold hermiteWeight10; positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hEq : (∑ j ∈ F, hermiteWeight10 j *
          ∑ c : Fin 4, (t * (x j c - y j c) + (y j c - z j c)) ^ 2) = t ^ 2 * A + 2 * t * C + B := by
        dsimp only [A, B, C]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Fin.sum_univ_four]
        ring
      linarith
    have hC_le : C ≤ Real.sqrt A * Real.sqrt B := by
      have hCS : C ^ 2 ≤ A * B := by
        by_cases hA0 : A = 0
        · have hC0 : C = 0 := by
            by_contra hCne
            have hq := hQuad (-(B + 1) / (2 * C))
            rw [hA0, mul_zero, zero_add] at hq
            have h2 : 2 * (-(B + 1) / (2 * C)) * C = -(B + 1) := by field_simp [hCne]
            linarith
          rw [hC0, hA0]; norm_num
        · have hApos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
          have hq := hQuad (-C / A)
          have hsimp : (-C / A) ^ 2 * A + 2 * (-C / A) * C + B = B - C ^ 2 / A := by
            field_simp [hApos.ne']; ring
          have h1 : C ^ 2 / A ≤ B := by linarith
          have h2 : C ^ 2 ≤ B * A := (div_le_iff₀ hApos).mp h1
          linarith
      calc C ≤ |C| := le_abs_self C
        _ = Real.sqrt (C ^ 2) := (Real.sqrt_sq_eq_abs C).symm
        _ ≤ Real.sqrt (A * B) := Real.sqrt_le_sqrt hCS
        _ = Real.sqrt A * Real.sqrt B := Real.sqrt_mul hA_nn B
    have hAle : A ≤ hermiteNormNeg10Sq (fun j c => x j c - y j c) :=
      hxy.sum_le_tsum F (fun j _ =>
        mul_nonneg (by unfold hermiteWeight10; positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    have hBle : B ≤ hermiteNormNeg10Sq (fun j c => y j c - z j c) :=
      hyz.sum_le_tsum F (fun j _ =>
        mul_nonneg (by unfold hermiteWeight10; positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    have hSqrtA : Real.sqrt A ≤ hermiteDistNeg10 x y := Real.sqrt_le_sqrt hAle
    have hSqrtB : Real.sqrt B ≤ hermiteDistNeg10 y z := Real.sqrt_le_sqrt hBle
    have hSq1 : A + 2 * C + B ≤ (Real.sqrt A + Real.sqrt B) ^ 2 := by
      have hr : (Real.sqrt A + Real.sqrt B) ^ 2 = A + 2 * (Real.sqrt A * Real.sqrt B) + B := by
        have h1 : (Real.sqrt A + Real.sqrt B) ^ 2 =
            (Real.sqrt A) ^ 2 + 2 * (Real.sqrt A * Real.sqrt B) + (Real.sqrt B) ^ 2 := by ring
        rw [h1, Real.sq_sqrt hA_nn, Real.sq_sqrt hB_nn]
      linarith
    have hSq2 : (Real.sqrt A + Real.sqrt B) ^ 2 ≤ (hermiteDistNeg10 x y + hermiteDistNeg10 y z) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    linarith
  have hTsum : hermiteNormNeg10Sq (fun j c => x j c - z j c) ≤
      (hermiteDistNeg10 x y + hermiteDistNeg10 y z) ^ 2 :=
    hxz.tsum_le_of_sum_le hFin
  unfold hermiteDistNeg10
  calc Real.sqrt (hermiteNormNeg10Sq (fun j c => x j c - z j c))
      ≤ Real.sqrt ((hermiteDistNeg10 x y + hermiteDistNeg10 y z) ^ 2) := Real.sqrt_le_sqrt hTsum
    _ = hermiteDistNeg10 x y + hermiteDistNeg10 y z :=
        Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- Section 6.5. If `X` and `Y` are continuous on `[0, T]` in the norm (6.2), then so is `X - Y`, and the function
`t ↦ ‖X(t) - Y(t)‖_{-10}` is continuous on `[0, T]`. -/
theorem continuousOnH10_sub_and_dist {T : ℝ} {X Y : HermitePath4}
    (hX : ContinuousOnH10 T X) (hY : ContinuousOnH10 T Y) :
    ContinuousOnH10 T (fun t j c => X t j c - Y t j c) ∧
    ContinuousOn (fun t => hermiteDistNeg10 (X t) (Y t)) (Set.Icc 0 T) := by
  have hSumPair : ∀ {a b : HermiteState4},
      Summable (fun j : Fin 3 → ℕ => hermiteWeight10 j * ∑ c : Fin 4, (a j c) ^ 2) →
      Summable (fun j : Fin 3 → ℕ => hermiteWeight10 j * ∑ c : Fin 4, (b j c) ^ 2) →
      Summable (fun j : Fin 3 → ℕ => hermiteWeight10 j * ∑ c : Fin 4, (a j c - b j c) ^ 2) := by
    intro a b ha hb
    refine Summable.of_nonneg_of_le (fun j =>
      mul_nonneg (by unfold hermiteWeight10; positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      (fun j => ?_) ((ha.add hb).mul_left 2)
    have hw : 0 ≤ hermiteWeight10 j := by unfold hermiteWeight10; positivity
    have hsum : (∑ c : Fin 4, (a j c - b j c) ^ 2) ≤
        2 * (∑ c : Fin 4, (a j c) ^ 2 + ∑ c : Fin 4, (b j c) ^ 2) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_le_sum fun c _ => by nlinarith [sq_nonneg (a j c + b j c)]
    have := mul_le_mul_of_nonneg_left hsum hw
    linarith
  have hDistSymm : ∀ a b : HermiteState4, hermiteDistNeg10 a b = hermiteDistNeg10 b a := by
    intro a b
    unfold hermiteDistNeg10 hermiteNormNeg10Sq
    congr 2; funext j; congr 1; refine Finset.sum_congr rfl fun c _ => by ring
  refine ⟨⟨fun t ht => hSumPair (hX.1 t ht) (hY.1 t ht), fun t ht ε hε => ?_⟩, fun t ht => ?_⟩
  · obtain ⟨δ₁, hδ₁, hB₁⟩ := hX.2 t ht (ε / 2) (by linarith)
    obtain ⟨δ₂, hδ₂, hB₂⟩ := hY.2 t ht (ε / 2) (by linarith)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs hst => ?_⟩
    have h1 := hB₁ s hs (lt_of_lt_of_le hst (min_le_left _ _))
    have h2 := hB₂ s hs (lt_of_lt_of_le hst (min_le_right _ _))
    have hTri := hermiteDistNeg10_triangle (x := fun j c => X s j c - Y s j c)
      (y := fun j c => X t j c - Y s j c) (z := fun j c => X t j c - Y t j c)
      (by simpa [sub_sub_sub_cancel_right] using hSumPair (hX.1 s hs) (hX.1 t ht))
      (by
        have hEq : (fun j : Fin 3 → ℕ => hermiteWeight10 j *
            ∑ c : Fin 4, ((X t j c - Y s j c) - (X t j c - Y t j c)) ^ 2) =
            fun j => hermiteWeight10 j * ∑ c : Fin 4, (Y t j c - Y s j c) ^ 2 := by
          funext j; congr 1; refine Finset.sum_congr rfl fun c _ => by ring
        rw [hEq]; exact hSumPair (hY.1 t ht) (hY.1 s hs))
    have hLeft : hermiteDistNeg10 (fun j c => X s j c - Y s j c) (fun j c => X t j c - Y s j c) =
        hermiteDistNeg10 (X s) (X t) := by
      unfold hermiteDistNeg10 hermiteNormNeg10Sq
      congr 2; funext j; congr 1; refine Finset.sum_congr rfl fun c _ => by ring
    have hRight : hermiteDistNeg10 (fun j c => X t j c - Y s j c) (fun j c => X t j c - Y t j c) =
        hermiteDistNeg10 (Y s) (Y t) := by
      unfold hermiteDistNeg10 hermiteNormNeg10Sq
      congr 2; funext j; congr 1; refine Finset.sum_congr rfl fun c _ => by ring
    linarith [hTri.2]
  · rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ₁, hδ₁, hB₁⟩ := hX.2 t ht (ε / 2) (by linarith)
    obtain ⟨δ₂, hδ₂, hB₂⟩ := hY.2 t ht (ε / 2) (by linarith)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs hdist => ?_⟩
    have hst : |s - t| < min δ₁ δ₂ := by simpa [Real.dist_eq] using hdist
    have h1 := hB₁ s hs (lt_of_lt_of_le hst (min_le_left _ _))
    have h2 := hB₂ s hs (lt_of_lt_of_le hst (min_le_right _ _))
    have hUp1 := (hermiteDistNeg10_triangle (x := X s) (y := X t) (z := Y s)
      (hSumPair (hX.1 s hs) (hX.1 t ht)) (hSumPair (hX.1 t ht) (hY.1 s hs))).2
    have hUp2 := (hermiteDistNeg10_triangle (x := X t) (y := Y t) (z := Y s)
      (hSumPair (hX.1 t ht) (hY.1 t ht)) (hSumPair (hY.1 t ht) (hY.1 s hs))).2
    have hLo1 := (hermiteDistNeg10_triangle (x := X t) (y := X s) (z := Y t)
      (hSumPair (hX.1 t ht) (hX.1 s hs)) (hSumPair (hX.1 s hs) (hY.1 t ht))).2
    have hLo2 := (hermiteDistNeg10_triangle (x := X s) (y := Y s) (z := Y t)
      (hSumPair (hX.1 s hs) (hY.1 s hs)) (hSumPair (hY.1 s hs) (hY.1 t ht))).2
    rw [hDistSymm (Y t) (Y s)] at hUp2
    rw [hDistSymm (X t) (X s)] at hLo1
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith

/-! ### The error bound (6.17) from an energy estimate -/

/-- Section 6.3, the error bound (6.17) from an energy estimate. The functions stand for the terms of (6.8) for the error
`h^κ - h_0 - corrector`. Suppose that they satisfy the energy estimate, that the data have the displayed orders in `κ`,
and that the corrector is at most `C κ N₅`. Then `‖h^κ(s) - h_0(s)‖ ≤ C_strong κ N₅` for `s ≤ t`, and the `L²` norm in time
of `κ⁻¹ Q h^κ - χ` is at most `C_strong κ N₅`. The time integral is zero for `t = 0`. -/
theorem adjoint_corrector_strong_error_proof
    {T δ C_E κ_e C_term C_PR C_QR C_corr : ℝ}
    (_hT : 0 < T) (hδ : 0 < δ) (hCE : 0 < C_E) (_hκe : 0 < κ_e)
    (_hCterm : 0 ≤ C_term) (_hCPR : 0 ≤ C_PR) (_hCQR : 0 ≤ C_QR) (_hCcorr : 0 ≤ C_corr) :
    ∃ C_strong : ℝ, 0 < C_strong ∧
      ∀ {κ t N₅ : ℝ}, 0 < κ → κ ≤ κ_e → 0 ≤ t → t ≤ T → 0 ≤ N₅ →
      ∀ (eHM1_err eQHvarpi_err dVM1_err dVvarpi_err : ℝ → ℝ)
        (normX_diff_h0 normX_corr qDiffChiSq : ℝ → ℝ)
        (termXSq intPR intQR : ℝ),
        -- Orders of the data: terminal mismatch O(κ N_5), P-residual O(κ N_5), Q-residual O(N_5)
        0 ≤ termXSq → termXSq ≤ (C_term * κ * N₅) ^ 2 →
        0 ≤ intPR → intPR ≤ (C_PR * κ * N₅) ^ 2 →
        0 ≤ intQR → intQR ≤ (C_QR * N₅) ^ 2 →
        -- Nonnegativity & integrability on [0, t]
        (∀ s ∈ Set.Icc 0 t, 0 ≤ eHM1_err s ∧ 0 ≤ eQHvarpi_err s ∧
          0 ≤ dVM1_err s ∧ 0 ≤ dVvarpi_err s ∧ 0 ≤ normX_diff_h0 s ∧ 0 ≤ normX_corr s) →
        IntegrableOn dVM1_err (Set.Icc 0 t) →
        IntegrableOn dVvarpi_err (Set.Icc 0 t) →
        -- Triangle inequality h^κ - h_0 = (h^κ - h_app) + κ (χ + p_ac) & corrector bound
        (∀ s ∈ Set.Icc 0 t,
          normX_diff_h0 s ≤ Real.sqrt (eHM1_err s + δ * eQHvarpi_err s) + normX_corr s ∧
          normX_corr s ≤ C_corr * κ * N₅) →
        -- h_0 and the acoustic corrector p_ac have no Q part: κ⁻¹ Q h^κ - χ = κ⁻¹ Q(h^κ - h_app)
        (∀ s ∈ Set.Icc 0 t, qDiffChiSq s = (κ ^ 2)⁻¹ * dVvarpi_err s) →
        -- Lemma 6.2 two-weight energy estimate (6.8) for h^κ - h_app on [0, t]
        (∀ s ∈ Set.Icc 0 t,
          eHM1_err s + δ * eQHvarpi_err s ≤ C_E * (termXSq + intPR + κ ^ 2 * intQR)) →
        ((κ ^ 2)⁻¹ * ∫ s in Set.Icc 0 t, (dVM1_err s + δ * dVvarpi_err s) ≤
          C_E * (termXSq + intPR + κ ^ 2 * intQR)) →
        -- Conclusions: both norms in (6.17), their sum, and vanishing integrated error at t = 0
        (∀ s ∈ Set.Icc 0 t, normX_diff_h0 s ≤ C_strong * κ * N₅) ∧
        Real.sqrt (∫ s in Set.Icc 0 t, qDiffChiSq s) ≤ C_strong * κ * N₅ ∧
        (∀ s ∈ Set.Icc 0 t,
          normX_diff_h0 s + Real.sqrt (∫ s' in Set.Icc 0 t, qDiffChiSq s') ≤
            2 * C_strong * κ * N₅) ∧
        (t = 0 → (∫ s in Set.Icc 0 t, qDiffChiSq s) = 0) := by
  set M_coeff : ℝ := C_term ^ 2 + C_PR ^ 2 + C_QR ^ 2
  have hM_nn : 0 ≤ M_coeff := by dsimp [M_coeff]; positivity
  set C_e : ℝ := Real.sqrt (C_E * M_coeff)
  set C_q : ℝ := Real.sqrt ((C_E / δ) * M_coeff)
  set C_strong : ℝ := max (C_e + C_corr) C_q + 1
  have hCs_pos : 0 < C_strong := by
    dsimp [C_strong]
    have hnn : 0 ≤ max (C_e + C_corr) C_q := le_trans (Real.sqrt_nonneg _) (le_max_right _ _)
    linarith
  refine ⟨C_strong, hCs_pos, ?_⟩
  intro κ t N₅ hκ _hκle ht0 _htT hN₅ eHM1_err eQHvarpi_err dVM1_err dVvarpi_err
    normX_diff_h0 normX_corr qDiffChiSq termXSq intPR intQR
    _hterm_nn hterm_le _hPR_nn hPR_le _hQR_nn hQR_le
    hNonneg hIntM hIntV hTri hQAcoustic hEng hDiss
  have hκN_nn : 0 ≤ κ * N₅ := mul_nonneg hκ.le hN₅
  have hRHS_le : termXSq + intPR + κ ^ 2 * intQR ≤ M_coeff * (κ * N₅) ^ 2 := by
    have h1 : κ ^ 2 * intQR ≤ κ ^ 2 * (C_QR * N₅) ^ 2 :=
      mul_le_mul_of_nonneg_left hQR_le (sq_nonneg κ)
    dsimp only [M_coeff]
    nlinarith [hterm_le, hPR_le, h1]
  have hXBound : ∀ s ∈ Set.Icc 0 t, normX_diff_h0 s ≤ C_strong * κ * N₅ := by
    intro s hs
    have he1 := hEng s hs
    have he2 : eHM1_err s + δ * eQHvarpi_err s ≤ (C_e * (κ * N₅)) ^ 2 := by
      have h1 : C_E * (termXSq + intPR + κ ^ 2 * intQR) ≤ C_E * (M_coeff * (κ * N₅) ^ 2) :=
        mul_le_mul_of_nonneg_left hRHS_le hCE.le
      have h2 : (C_e * (κ * N₅)) ^ 2 = C_E * M_coeff * (κ * N₅) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg hCE.le hM_nn)]
      linarith
    have hsqrt : Real.sqrt (eHM1_err s + δ * eQHvarpi_err s) ≤ C_e * (κ * N₅) := by
      calc Real.sqrt (eHM1_err s + δ * eQHvarpi_err s)
          ≤ Real.sqrt ((C_e * (κ * N₅)) ^ 2) := Real.sqrt_le_sqrt he2
        _ = C_e * (κ * N₅) := Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hκN_nn)
    have htri := hTri s hs
    have hle_max : C_e + C_corr ≤ C_strong := by
      dsimp [C_strong]; linarith [le_max_left (C_e + C_corr) C_q]
    have hmul : (C_e + C_corr) * (κ * N₅) ≤ C_strong * (κ * N₅) :=
      mul_le_mul_of_nonneg_right hle_max hκN_nn
    linarith
  have hQBound : Real.sqrt (∫ s in Set.Icc 0 t, qDiffChiSq s) ≤ C_strong * κ * N₅ := by
    have hIntEq : (∫ s in Set.Icc 0 t, qDiffChiSq s) =
        (κ ^ 2)⁻¹ * ∫ s in Set.Icc 0 t, dVvarpi_err s := by
      have hcongr : (∫ s in Set.Icc 0 t, qDiffChiSq s) =
          ∫ s in Set.Icc 0 t, (κ ^ 2)⁻¹ * dVvarpi_err s :=
        setIntegral_congr_fun measurableSet_Icc hQAcoustic
      rw [hcongr, integral_const_mul]
    have hSplit : (∫ s in Set.Icc 0 t, (dVM1_err s + δ * dVvarpi_err s)) =
        (∫ s in Set.Icc 0 t, dVM1_err s) + δ * ∫ s in Set.Icc 0 t, dVvarpi_err s := by
      rw [integral_add hIntM (hIntV.const_mul δ), integral_const_mul]
    have hM_nn_int : 0 ≤ ∫ s in Set.Icc 0 t, dVM1_err s :=
      setIntegral_nonneg measurableSet_Icc fun s hs => (hNonneg s hs).2.2.1
    have hDissV : δ * ((κ ^ 2)⁻¹ * ∫ s in Set.Icc 0 t, dVvarpi_err s) ≤
        C_E * (M_coeff * (κ * N₅) ^ 2) := by
      have h1 : δ * ((κ ^ 2)⁻¹ * ∫ s in Set.Icc 0 t, dVvarpi_err s) ≤
          (κ ^ 2)⁻¹ * ∫ s in Set.Icc 0 t, (dVM1_err s + δ * dVvarpi_err s) := by
        rw [hSplit, mul_add]
        have hnn : 0 ≤ (κ ^ 2)⁻¹ * ∫ s in Set.Icc 0 t, dVM1_err s :=
          mul_nonneg (inv_nonneg.mpr (sq_nonneg κ)) hM_nn_int
        linarith
      have h2 : C_E * (termXSq + intPR + κ ^ 2 * intQR) ≤ C_E * (M_coeff * (κ * N₅) ^ 2) :=
        mul_le_mul_of_nonneg_left hRHS_le hCE.le
      linarith
    have hQSq : (∫ s in Set.Icc 0 t, qDiffChiSq s) ≤ (C_q * (κ * N₅)) ^ 2 := by
      rw [hIntEq]
      have hdiv := (le_div_iff₀' hδ).mpr hDissV
      have hEq : C_E * (M_coeff * (κ * N₅) ^ 2) / δ = (C_q * (κ * N₅)) ^ 2 := by
        conv_rhs => rw [mul_pow, Real.sq_sqrt (mul_nonneg (div_nonneg hCE.le hδ.le) hM_nn)]
        ring
      linarith
    have hsqrt : Real.sqrt (∫ s in Set.Icc 0 t, qDiffChiSq s) ≤ C_q * (κ * N₅) := by
      calc Real.sqrt (∫ s in Set.Icc 0 t, qDiffChiSq s)
          ≤ Real.sqrt ((C_q * (κ * N₅)) ^ 2) := Real.sqrt_le_sqrt hQSq
        _ = C_q * (κ * N₅) := Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hκN_nn)
    have hle_max : C_q ≤ C_strong := by
      dsimp [C_strong]; linarith [le_max_right (C_e + C_corr) C_q]
    have hmul : C_q * (κ * N₅) ≤ C_strong * (κ * N₅) :=
      mul_le_mul_of_nonneg_right hle_max hκN_nn
    linarith
  have hZero : t = 0 → (∫ s in Set.Icc 0 t, qDiffChiSq s) = 0 := by
    intro ht
    subst ht
    rw [Set.Icc_self]
    exact setIntegral_measure_zero _ (measure_singleton 0)
  exact ⟨hXBound, hQBound, fun s hs => by linarith [hXBound s hs, hQBound], hZero⟩


/-- The supremum `sup_{t ∈ [0, T]} ‖X_kin(t) - X_fl(t)‖_{-10}` for a pair of random paths. -/
noncomputable def exactH10Sup {Ω : Type} (T : ℝ) (X_kin X_fl : Ω → HermitePath4) (ω : Ω) : ℝ :=
  sSup ((fun t => hermiteDistNeg10 (X_kin ω t) (X_fl ω t)) '' Set.Icc 0 T)

private def cubeFinset3 (N : ℕ) : Finset (Fin 3 → ℕ) :=
  Fintype.piFinset (fun _ : Fin 3 => Finset.range (N + 1))

private lemma tendsto_sum_cubeFinset3_tsum {f : (Fin 3 → ℕ) → ℝ} (hf : Summable f) :
    Tendsto (fun N : ℕ => ∑ j ∈ cubeFinset3 N, f j) atTop (nhds (∑' j : Fin 3 → ℕ, f j)) := by
  have hHas : HasSum f (∑' j : Fin 3 → ℕ, f j) := hf.hasSum
  rw [HasSum] at hHas
  refine hHas.comp ?_
  change Tendsto cubeFinset3 atTop atTop
  rw [Filter.tendsto_atTop_atTop]
  intro F
  refine ⟨F.sup (fun j => max (j 0) (max (j 1) (j 2))), fun N hN j hj => ?_⟩
  have hj_le : max (j 0) (max (j 1) (j 2)) ≤ N :=
    le_trans (Finset.le_sup (f := fun j : Fin 3 → ℕ => max (j 0) (max (j 1) (j 2))) hj) hN
  rw [cubeFinset3, Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_range]
  fin_cases i
  · exact Nat.lt_succ_of_le (le_trans (le_max_left _ _) hj_le)
  · exact Nat.lt_succ_of_le (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hj_le)
  · exact Nat.lt_succ_of_le (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hj_le)

private lemma dyadicSup_tendsto_sSup_nonneg
    {T : ℝ} (hT : 0 < T) (f : ℝ → ℝ)
    (hNonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ f t)
    (hCont : ContinuousOn f (Set.Icc 0 T)) :
    Tendsto (fun N : ℕ =>
      (Finset.range (2 ^ N + 1)).sup' (by simp) (fun j => f (dyadicPt T N j)))
      atTop (nhds (sSup (f '' Set.Icc 0 T))) := by
  have hAbsEq : (fun t => |f t|) '' Set.Icc 0 T = f '' Set.Icc 0 T := by
    ext y; constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, (abs_of_nonneg (hNonneg t ht)).symm⟩
    · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, abs_of_nonneg (hNonneg t ht)⟩
  have hBase := dyadicGridMax_tendsto_sSup (Ω := Unit) hT (fun t _ => f t) 0 () hCont
  rw [hAbsEq] at hBase
  refine hBase.congr fun N => ?_
  unfold dyadicGridMax
  simp only [Nat.zero_add]
  refine Finset.sup'_congr (by simp) rfl fun j hj => ?_
  have hj_le : j ≤ 2 ^ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  exact abs_of_nonneg (hNonneg _ (dyadicPt_mem_Icc hT N j hj_le))

/-- Let `0 < T`. For an `IsPathCoupling` the supremum `exactH10Sup T X_kin X_fl` is measurable, at most `E_sup`, integrable and
square integrable. The pair is also an `IsPathCoupling` with this supremum in place of `E_sup`. -/
theorem isPathCoupling_exact_sup
    {T κ : ℝ} (hT : 0 < T) {flPathLaw : Measure HermitePath4}
    {kinPathLaw : ℝ → Measure HermitePath4} {fluidMax : ℝ → ℝ} {kinMax : ℝ → ℝ → ℝ}
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {X_kin X_fl : Ω → HermitePath4} {E_sup : Ω → ℝ}
    (hc : IsPathCoupling T κ flPathLaw kinPathLaw fluidMax kinMax Ω μ X_kin X_fl E_sup) :
    Measurable (exactH10Sup T X_kin X_fl) ∧
    (∀ ω : Ω, 0 ≤ exactH10Sup T X_kin X_fl ω ∧ exactH10Sup T X_kin X_fl ω ≤ E_sup ω) ∧
    Integrable (exactH10Sup T X_kin X_fl) μ ∧
    Integrable (fun ω => (exactH10Sup T X_kin X_fl ω) ^ 2) μ ∧
    IsPathCoupling T κ flPathLaw kinPathLaw fluidMax kinMax Ω μ X_kin X_fl
      (exactH10Sup T X_kin X_fl) := by
  have hDistMeas : ∀ t ∈ Set.Icc 0 T,
      Measurable (fun ω : Ω => hermiteDistNeg10 (X_kin ω t) (X_fl ω t)) := by
    intro t ht
    unfold hermiteDistNeg10 hermiteNormNeg10Sq
    refine Real.continuous_sqrt.measurable.comp ?_
    refine measurable_of_tendsto_metrizable (f := fun (N : ℕ) (ω : Ω) =>
      ∑ j ∈ cubeFinset3 N, hermiteWeight10 j * ∑ c : Fin 4, (X_kin ω t j c - X_fl ω t j c) ^ 2) ?_ ?_
    · intro N
      refine Finset.measurable_sum (cubeFinset3 N) fun j _ => ?_
      refine measurable_const.mul (Finset.measurable_sum Finset.univ fun c _ => ?_)
      have hk : Measurable (fun ω : Ω => X_kin ω t j c) :=
        (measurable_pi_apply c).comp ((measurable_pi_apply j).comp ((measurable_pi_apply t).comp hc.kinMeas))
      have hf : Measurable (fun ω : Ω => X_fl ω t j c) :=
        (measurable_pi_apply c).comp ((measurable_pi_apply j).comp ((measurable_pi_apply t).comp hc.flMeas))
      exact (hk.sub hf).pow_const 2
    · rw [tendsto_pi_nhds]
      intro ω
      exact tendsto_sum_cubeFinset3_tsum (hc.diffSummable ω t ht.1 ht.2)
  have hGridMeas : ∀ N : ℕ, Measurable (fun ω : Ω =>
      (Finset.range (2 ^ N + 1)).sup' (by simp)
        (fun j => hermiteDistNeg10 (X_kin ω (dyadicPt T N j)) (X_fl ω (dyadicPt T N j)))) := by
    intro N
    have hsup : ∀ (u : Finset ℕ) (hu : u.Nonempty),
        (∀ j ∈ u, j ≤ 2 ^ N) →
        Measurable (fun ω : Ω => u.sup' hu
          (fun j => hermiteDistNeg10 (X_kin ω (dyadicPt T N j)) (X_fl ω (dyadicPt T N j)))) := by
      intro u hu hle
      induction hu using Finset.Nonempty.cons_induction with
      | singleton a =>
        have ha := hDistMeas _ (dyadicPt_mem_Icc hT N a (hle a (Finset.mem_singleton_self a)))
        simpa [Finset.sup'_singleton] using ha
      | cons a u ha hu ih =>
        have h1 := hDistMeas _ (dyadicPt_mem_Icc hT N a (hle a (Finset.mem_cons_self a u)))
        have h2 := ih (fun j hj => hle j (Finset.mem_cons_of_mem hj))
        have hEq : (fun ω : Ω => (Finset.cons a u ha).sup' (Finset.cons_nonempty ha)
            (fun j => hermiteDistNeg10 (X_kin ω (dyadicPt T N j)) (X_fl ω (dyadicPt T N j)))) =
            fun ω => max (hermiteDistNeg10 (X_kin ω (dyadicPt T N a)) (X_fl ω (dyadicPt T N a)))
              (u.sup' hu (fun j => hermiteDistNeg10 (X_kin ω (dyadicPt T N j)) (X_fl ω (dyadicPt T N j)))) := by
          funext ω; rw [Finset.sup'_cons (H := hu)]
        rw [hEq]
        exact h1.max h2
    exact hsup (Finset.range (2 ^ N + 1)) (by simp) fun j hj => Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hSupMeas : Measurable (exactH10Sup T X_kin X_fl) := by
    refine measurable_of_tendsto_metrizable hGridMeas ?_
    rw [tendsto_pi_nhds]
    intro ω
    exact dyadicSup_tendsto_sSup_nonneg hT
      (fun t => hermiteDistNeg10 (X_kin ω t) (X_fl ω t))
      (fun _ _ => Real.sqrt_nonneg _)
      (continuousOnH10_sub_and_dist (hc.kinContH10 ω) (hc.flContH10 ω)).2
  have hBdd : ∀ ω : Ω, BddAbove ((fun t => hermiteDistNeg10 (X_kin ω t) (X_fl ω t)) '' Set.Icc 0 T) :=
    fun ω => (isCompact_Icc.image_of_continuousOn
      (continuousOnH10_sub_and_dist (hc.kinContH10 ω) (hc.flContH10 ω)).2).bddAbove
  have hBounds : ∀ ω : Ω, 0 ≤ exactH10Sup T X_kin X_fl ω ∧ exactH10Sup T X_kin X_fl ω ≤ E_sup ω := by
    intro ω
    refine ⟨?_, hc.eSupBoundsSup ω⟩
    exact le_trans (Real.sqrt_nonneg _)
      (le_csSup (hBdd ω) ⟨0, ⟨le_rfl, hT.le⟩, rfl⟩)
  have hInt1 : Integrable (exactH10Sup T X_kin X_fl) μ := by
    refine Integrable.mono' hc.eSupIntegrable hSupMeas.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hBounds ω).1]
    exact (hBounds ω).2
  have hInt2 : Integrable (fun ω => (exactH10Sup T X_kin X_fl ω) ^ 2) μ := by
    refine Integrable.mono' hc.eSupSqIntegrable (hSupMeas.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (hBounds ω).1 (hBounds ω).2 2
  have hBoundsNorm : ∀ ω : Ω, ∀ t : ℝ, 0 ≤ t → t ≤ T →
      Real.sqrt (hermiteNormNeg10Sq (fun j c => X_kin ω t j c - X_fl ω t j c)) ≤
        exactH10Sup T X_kin X_fl ω := fun ω t ht0 htT =>
    le_csSup (hBdd ω) ⟨t, ⟨ht0, htT⟩, rfl⟩
  have hBoundsFinset : ∀ ω : Ω, ∀ t : ℝ, 0 ≤ t → t ≤ T → ∀ F : Finset (Fin 3 → ℕ),
      Real.sqrt (∑ j ∈ F, hermiteWeight10 j * ∑ c : Fin 4, (X_kin ω t j c - X_fl ω t j c) ^ 2) ≤
        exactH10Sup T X_kin X_fl ω := by
    intro ω t ht0 htT F
    have hsum := (hc.diffSummable ω t ht0 htT).sum_le_tsum F (fun j _ =>
      mul_nonneg (by unfold hermiteWeight10; positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    exact le_trans (Real.sqrt_le_sqrt hsum) (hBoundsNorm ω t ht0 htT)
  refine ⟨hSupMeas, hBounds, hInt1, hInt2, ?_⟩
  exact
    { isProb := hc.isProb
      eSupNonneg := fun ω => (hBounds ω).1
      eSupSqIntegrable := hInt2
      eSupIntegrable := hInt1
      diffSummable := hc.diffSummable
      eSupBoundsFinset := hBoundsFinset
      eSupBoundsNorm := hBoundsNorm
      flIncIntegrable := hc.flIncIntegrable
      kinIncIntegrable := hc.kinIncIntegrable
      flMarginalMatch := hc.flMarginalMatch
      kinMarginalMatch := hc.kinMarginalMatch
      kinMeas := hc.kinMeas
      flMeas := hc.flMeas
      kinLawEq := hc.kinLawEq
      flLawEq := hc.flLawEq
      kinContH10 := hc.kinContH10
      flContH10 := hc.flContH10
      eSupBoundsSup := fun _ => le_rfl }


end HardSphereFluctuations.Proofs
