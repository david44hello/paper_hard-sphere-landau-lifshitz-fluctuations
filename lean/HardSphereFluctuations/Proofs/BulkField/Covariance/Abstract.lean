-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A scalar fluctuation-dissipation identity

Let `μ, μ'` be finite measures on a time interval and let `B, B'` be square integrable sources on
time × wave vectors. The backward evolution of `B` is `W_s = ∫_{[s, ∞)} e^{-λ (r - s)} B_r dμ(r)`. Then

`∫ W_0 conj W'_0 + ∫_0^m 2 λ W_s conj W'_s ds = ∫∫ B_r conj B'_{r'} e^{-λ |r - r'|} dμ(r) dμ'(r')`

after integration over the wave vectors.
-/

namespace HardSphereFluctuations.Proofs.BulkField.Cov

open MeasureTheory Set Filter

variable {K : Type*} [MeasurableSpace K]

/-- Backward evolution `∫_{[s, ∞)} e^{-λ(k) (r - s)} B(r, k) dμ(r)` of a source `B`. -/
noncomputable def bwd (lam : K → ℝ) (μ : Measure ℝ) (B : ℝ × K → ℂ) (s : ℝ) (k : K) : ℂ :=
  ∫ r in Ici s, (Real.exp (-(lam k * (r - s))) : ℂ) * B (r, k) ∂μ

/-- The product of two sources on `(time × time) × wave vectors`. -/
noncomputable def srcPair (B B' : ℝ × K → ℂ) (y : (ℝ × ℝ) × K) : ℂ :=
  B (y.1.1, y.2) * starRingEnd ℂ (B' (y.1.2, y.2))

/-- The kernel `1_{s ≤ r} 1_{s ≤ r'} e^{-λ (r - s)} e^{-λ (r' - s)}`. -/
noncomputable def bwdKer (lam : K → ℝ) (s : ℝ) (y : (ℝ × ℝ) × K) : ℝ :=
  (Ici s).indicator (fun r => Real.exp (-(lam y.2 * (r - s)))) y.1.1 *
    (Ici s).indicator (fun r => Real.exp (-(lam y.2 * (r - s)))) y.1.2

omit [MeasurableSpace K] in
lemma bwdKer_nonneg (lam : K → ℝ) (s : ℝ) (y : (ℝ × ℝ) × K) : 0 ≤ bwdKer lam s y :=
  mul_nonneg (indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _)
    (indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _)

lemma bwdKer_measurable {lam : K → ℝ} (hlam : Measurable lam) :
    Measurable (fun p : ℝ × ((ℝ × ℝ) × K) => bwdKer lam p.1 p.2) := by
  have h : ∀ f : ℝ × ((ℝ × ℝ) × K) → ℝ, Measurable f →
      Measurable (fun p : ℝ × ((ℝ × ℝ) × K) =>
        (Ici p.1).indicator (fun r => Real.exp (-(lam p.2.2 * (r - p.1)))) (f p)) := by
    intro f hf
    have hset : MeasurableSet {p : ℝ × ((ℝ × ℝ) × K) | p.1 ≤ f p} :=
      measurableSet_le measurable_fst hf
    have hlam' : Measurable (fun p : ℝ × ((ℝ × ℝ) × K) => lam p.2.2) :=
      hlam.comp (measurable_snd.comp measurable_snd)
    have hg : Measurable (fun p : ℝ × ((ℝ × ℝ) × K) => Real.exp (-(lam p.2.2 * (f p - p.1)))) :=
      Real.measurable_exp.comp (hlam'.mul (hf.sub measurable_fst)).neg
    exact hg.indicator hset
  exact (h _ (measurable_fst.comp (measurable_fst.comp measurable_snd))).mul
    (h _ (measurable_snd.comp (measurable_fst.comp measurable_snd)))

omit [MeasurableSpace K] in
lemma bwdKer_zero {lam : K → ℝ} {y : (ℝ × ℝ) × K} (h1 : 0 ≤ y.1.1) (h2 : 0 ≤ y.1.2) :
    bwdKer lam 0 y = Real.exp (-(lam y.2 * (y.1.1 + y.1.2))) := by
  unfold bwdKer
  rw [indicator_of_mem (mem_Ici.mpr h1), indicator_of_mem (mem_Ici.mpr h2), ← Real.exp_add]
  congr 1; ring

omit [MeasurableSpace K] in
/-- The product of two backward evolutions is an integral over pairs of times. -/
lemma bwd_mul_conj (lam : K → ℝ) (μ μ' : Measure ℝ) [SFinite μ] [SFinite μ'] (B B' : ℝ × K → ℂ)
    (s : ℝ) (k : K) :
    bwd lam μ B s k * starRingEnd ℂ (bwd lam μ' B' s k) =
      ∫ x : ℝ × ℝ, (bwdKer lam s (x, k) : ℂ) * srcPair B B' (x, k) ∂(μ.prod μ') := by
  unfold bwd
  rw [← integral_conj, ← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Ici,
    ← integral_prod_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases h1 : x.1 ∈ Ici s
  · by_cases h2 : x.2 ∈ Ici s
    · simp only [bwdKer, srcPair, indicator_of_mem h1, indicator_of_mem h2, map_mul,
        Complex.conj_ofReal, Complex.ofReal_mul]
      ring
    · simp [bwdKer, srcPair, h2]
  · simp [bwdKer, srcPair, h1]

section TimeIntegral

variable {lam : ℝ}

lemma time_kernel_hasDerivAt (lam c s : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (-(lam * (c - 2 * s))))
      (2 * lam * Real.exp (-(lam * (c - 2 * s)))) s := by
  have h1 : HasDerivAt (fun s : ℝ => -(lam * (c - 2 * s))) (2 * lam) s := by
    have h := ((((hasDerivAt_id s).const_mul 2).const_sub c).const_mul lam).neg
    exact (h.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  refine HasDerivAt.congr_deriv h1.exp ?_
  ring

end TimeIntegral

omit [MeasurableSpace K] in
/-- `∫_0^m 2 λ 1_{s ≤ r} 1_{s ≤ r'} e^{-λ (r - s) - λ (r' - s)} ds = e^{-λ |r - r'|} - e^{-λ (r + r')}`. -/
lemma bwdKer_time_integral (lam : K → ℝ) {m : ℝ} {y : (ℝ × ℝ) × K} (h1 : 0 ≤ y.1.1)
    (h2 : 0 ≤ y.1.2) (hm : min y.1.1 y.1.2 ≤ m) :
    IntegrableOn (fun s : ℝ => 2 * lam y.2 * bwdKer lam s y) (Ioo 0 m) ∧
    ∫ s in Ioo 0 m, 2 * lam y.2 * bwdKer lam s y =
      Real.exp (-(lam y.2 * |y.1.1 - y.1.2|)) - Real.exp (-(lam y.2 * (y.1.1 + y.1.2))) := by
  set M : ℝ := min y.1.1 y.1.2 with hM
  set c : ℝ := y.1.1 + y.1.2 with hc
  have hM0 : 0 ≤ M := le_min h1 h2
  set g : ℝ → ℝ := fun s => 2 * lam y.2 * Real.exp (-(lam y.2 * (c - 2 * s))) with hg
  have hgc : Continuous g := by fun_prop
  have hEq : (fun s : ℝ => 2 * lam y.2 * bwdKer lam s y) = (Iic M).indicator g := by
    funext s
    by_cases hs : s ≤ M
    · have hs1 : s ≤ y.1.1 := hs.trans (min_le_left _ _)
      have hs2 : s ≤ y.1.2 := hs.trans (min_le_right _ _)
      rw [indicator_of_mem (mem_Iic.mpr hs), bwdKer, indicator_of_mem (mem_Ici.mpr hs1),
        indicator_of_mem (mem_Ici.mpr hs2), ← Real.exp_add]
      simp only [hg, hc]; congr 2; ring
    · rw [indicator_of_notMem (by simpa using hs)]
      have hs' : ¬ (s ≤ y.1.1 ∧ s ≤ y.1.2) := fun h => hs (le_min h.1 h.2)
      unfold bwdKer
      by_cases h : s ≤ y.1.1
      · have h' : y.1.2 ∉ Ici s := fun h3 => hs' ⟨h, h3⟩
        rw [indicator_of_notMem h']; ring
      · rw [indicator_of_notMem (s := Ici s) (a := y.1.1) h]; ring
  have hInt : IntegrableOn g (Ioc 0 M) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hM0).mp (hgc.intervalIntegrable 0 M)
  have hsets : (Ioo 0 m ∩ Iic M : Set ℝ) =ᵐ[volume] Ioc 0 M := by
    have hsub : (Ioo 0 m ∩ Iic M : Set ℝ) =ᵐ[volume] (Ioc 0 m ∩ Iic M : Set ℝ) :=
      Filter.EventuallyEqSet.inter (Ioo_ae_eq_Ioc (μ := volume) (a := (0 : ℝ)) (b := m))
        (Filter.EventuallyEq.refl _ _)
    refine hsub.trans (Eq.eventuallyEq ?_)
    ext s; simp only [mem_inter_iff, mem_Ioc, mem_Iic]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans hm⟩, h.2⟩⟩
  rw [hEq]
  constructor
  · rw [IntegrableOn, integrable_indicator_iff measurableSet_Iic, IntegrableOn,
      Measure.restrict_restrict measurableSet_Iic, inter_comm]
    exact hInt.congr_set_ae hsets
  · rw [setIntegral_indicator measurableSet_Iic, setIntegral_congr_set hsets,
      ← intervalIntegral.integral_of_le hM0,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => time_kernel_hasDerivAt (lam y.2) c s) (hgc.intervalIntegrable 0 M)]
    congr 2
    · have : |y.1.1 - y.1.2| = c - 2 * M := by
        rw [hc, hM]
        rcases le_total y.1.1 y.1.2 with h | h
        · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
        · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
      rw [this]
    · ring_nf

variable {κ : Measure K} [SFinite κ] {μ μ' : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure μ']

/-- `((r, r'), k) ↦ ((r, k), r')` preserves the product measures. -/
lemma measurePreserving_pairLeft :
    MeasurePreserving (fun y : (ℝ × ℝ) × K => ((y.1.1, y.2), y.1.2))
      ((μ.prod μ').prod κ) ((μ.prod κ).prod μ') :=
  ((measurePreserving_prodAssoc μ κ μ').symm.comp
    ((MeasurePreserving.id μ).prod (Measure.measurePreserving_swap (μ := μ') (ν := κ)))).comp
    (measurePreserving_prodAssoc μ μ' κ)

/-- `((r, r'), (s, k)) ↦ (s, ((r, r'), k))` preserves the product measures. -/
lemma measurePreserving_timeFirst {α : Type*} [MeasurableSpace α] (π : Measure α) [SFinite π]
    (σ : Measure ℝ) [SFinite σ] :
    MeasurePreserving (fun p : α × (ℝ × K) => (p.2.1, (p.1, p.2.2)))
      (π.prod (σ.prod κ)) (σ.prod (π.prod κ)) :=
  ((measurePreserving_prodAssoc σ π κ).comp
    ((Measure.measurePreserving_swap (μ := π) (ν := σ)).prod (MeasurePreserving.id κ))).comp
    (measurePreserving_prodAssoc π σ κ).symm

lemma srcPair_integrable {B B' : ℝ × K → ℂ} (hB : MemLp B 2 (μ.prod κ))
    (hB' : MemLp B' 2 (μ'.prod κ)) :
    Integrable (srcPair B B') ((μ.prod μ').prod κ) := by
  have h1 : MemLp (fun y : (ℝ × ℝ) × K => B (y.1.1, y.2)) 2 ((μ.prod μ').prod κ) :=
    (hB.comp_fst μ').comp_measurePreserving measurePreserving_pairLeft
  have h2 : MemLp (fun y : (ℝ × ℝ) × K => B' (y.1.2, y.2)) 2 ((μ.prod μ').prod κ) :=
    (hB'.comp_snd μ).comp_measurePreserving (measurePreserving_prodAssoc μ μ' κ)
  exact h1.integrable_mul h2.star

omit [SFinite κ] [IsFiniteMeasure μ] [IsFiniteMeasure μ'] in
lemma ae_times_mem [SFinite μ'] {T T' : ℝ} (hμ : ∀ᵐ r ∂μ, r ∈ Icc 0 T) (hμ' : ∀ᵐ r ∂μ', r ∈ Icc 0 T') :
    ∀ᵐ y ∂((μ.prod μ').prod κ), y.1.1 ∈ Icc 0 T ∧ y.1.2 ∈ Icc 0 T' := by
  have h : ∀ᵐ x ∂(μ.prod μ'), x.1 ∈ Icc 0 T ∧ x.2 ∈ Icc 0 T' :=
    (Measure.quasiMeasurePreserving_fst.ae hμ).and (Measure.quasiMeasurePreserving_snd.ae hμ')
  exact Measure.quasiMeasurePreserving_fst.ae h

/-- The full integrand on `(0, m) × ((times) × wave vectors)`. -/
noncomputable def fdtIntegrand (lam : K → ℝ) (B B' : ℝ × K → ℂ) (p : ℝ × ((ℝ × ℝ) × K)) : ℂ :=
  ((2 * lam p.2.2 * bwdKer lam p.1 p.2 : ℝ) : ℂ) * srcPair B B' p.2

lemma fdtIntegrand_integrable {lam : K → ℝ} (hlam : Measurable lam) (hlam0 : ∀ k, 0 ≤ lam k)
    {B B' : ℝ × K → ℂ} (hB : MemLp B 2 (μ.prod κ)) (hB' : MemLp B' 2 (μ'.prod κ)) {T T' : ℝ}
    (hμ : ∀ᵐ r ∂μ, r ∈ Icc 0 T) (hμ' : ∀ᵐ r ∂μ', r ∈ Icc 0 T') :
    Integrable (fdtIntegrand lam B B')
      ((volume.restrict (Ioo 0 (min T T'))).prod ((μ.prod μ').prod κ)) := by
  have hP := srcPair_integrable hB hB'
  have hker : Measurable (fun p : ℝ × ((ℝ × ℝ) × K) => 2 * lam p.2.2 * bwdKer lam p.1 p.2) :=
    ((hlam.comp (measurable_snd.comp measurable_snd)).const_mul 2).mul (bwdKer_measurable hlam)
  have hmeas : AEStronglyMeasurable (fdtIntegrand lam B B')
      ((volume.restrict (Ioo 0 (min T T'))).prod ((μ.prod μ').prod κ)) :=
    (Complex.measurable_ofReal.comp hker).aestronglyMeasurable.mul hP.aestronglyMeasurable.comp_snd
  have hae := ae_times_mem (κ := κ) hμ hμ'
  rw [integrable_prod_iff' hmeas]
  constructor
  · filter_upwards [hae] with y hy
    have h := (bwdKer_time_integral lam hy.1.1 hy.2.1 (min_le_min hy.1.2 hy.2.2)).1
    have h2 := (h.ofReal (𝕜 := ℂ)).mul_const (srcPair B B' y)
    exact h2
  · refine (hP.norm).mono' hmeas.norm.prod_swap.integral_prod_right' ?_
    filter_upwards [hae] with y hy
    have h := (bwdKer_time_integral lam hy.1.1 hy.2.1 (min_le_min hy.1.2 hy.2.2)).2
    have hEq : (fun s : ℝ => ‖fdtIntegrand lam B B' (s, y)‖) =
        fun s => (2 * lam y.2 * bwdKer lam s y) * ‖srcPair B B' y‖ := by
      funext s
      unfold fdtIntegrand
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
        (mul_nonneg (mul_nonneg zero_le_two (hlam0 _)) (bwdKer_nonneg _ _ _))]
    rw [hEq, integral_mul_const, h, Real.norm_eq_abs, abs_mul, abs_norm]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    have h1 : Real.exp (-(lam y.2 * |y.1.1 - y.1.2|)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (hlam0 _) (abs_nonneg _)))
    have h2 : Real.exp (-(lam y.2 * (y.1.1 + y.1.2))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (hlam0 _) (add_nonneg hy.1.1 hy.2.1)))
    rw [abs_le]
    constructor <;> linarith [Real.exp_pos (-(lam y.2 * |y.1.1 - y.1.2|)),
      Real.exp_pos (-(lam y.2 * (y.1.1 + y.1.2)))]

/-- The integrand at the initial time. -/
lemma initIntegrand_integrable {lam : K → ℝ} (hlam : Measurable lam) (hlam0 : ∀ k, 0 ≤ lam k)
    {B B' : ℝ × K → ℂ} (hB : MemLp B 2 (μ.prod κ)) (hB' : MemLp B' 2 (μ'.prod κ)) :
    Integrable (fun y : (ℝ × ℝ) × K => (bwdKer lam 0 y : ℂ) * srcPair B B' y)
      ((μ.prod μ').prod κ) := by
  have hP := srcPair_integrable hB hB'
  have hker : Measurable (fun y : (ℝ × ℝ) × K => bwdKer lam 0 y) :=
    (bwdKer_measurable hlam).comp (measurable_const.prodMk measurable_id)
  refine hP.norm.mono' ((Complex.measurable_ofReal.comp hker).aestronglyMeasurable.mul
    hP.aestronglyMeasurable) (ae_of_all _ fun y => ?_)
  have hle : ∀ r : ℝ, (Ici (0 : ℝ)).indicator (fun r => Real.exp (-(lam y.2 * (r - 0)))) r ≤ 1 := by
    intro r
    by_cases hr : r ∈ Ici (0 : ℝ)
    · rw [indicator_of_mem hr]
      refine Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (hlam0 _) ?_))
      simpa using hr
    · rw [indicator_of_notMem hr]; exact zero_le_one
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (bwdKer_nonneg _ _ _)]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  have h := mul_le_mul (hle y.1.1) (hle y.1.2)
    (indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _) zero_le_one
  rwa [mul_one] at h

lemma bwd_initial_integrable {lam : K → ℝ} (hlam : Measurable lam) (hlam0 : ∀ k, 0 ≤ lam k)
    {B B' : ℝ × K → ℂ} (hB : MemLp B 2 (μ.prod κ)) (hB' : MemLp B' 2 (μ'.prod κ)) :
    Integrable (fun k : K => bwd lam μ B 0 k * starRingEnd ℂ (bwd lam μ' B' 0 k)) κ := by
  simp_rw [bwd_mul_conj]
  exact (initIntegrand_integrable hlam hlam0 hB hB').integral_prod_right

lemma bwd_initial_integral {lam : K → ℝ} (hlam : Measurable lam) (hlam0 : ∀ k, 0 ≤ lam k)
    {B B' : ℝ × K → ℂ} (hB : MemLp B 2 (μ.prod κ)) (hB' : MemLp B' 2 (μ'.prod κ)) :
    ∫ k : K, bwd lam μ B 0 k * starRingEnd ℂ (bwd lam μ' B' 0 k) ∂κ =
      ∫ y : (ℝ × ℝ) × K, (bwdKer lam 0 y : ℂ) * srcPair B B' y ∂((μ.prod μ').prod κ) := by
  simp_rw [bwd_mul_conj]
  exact (integral_prod_symm _ (initIntegrand_integrable hlam hlam0 hB hB')).symm

omit [MeasurableSpace K] in
/-- `2 λ W_s conj W'_s` as an integral over pairs of times. -/
lemma two_lam_bwd_mul_conj (lam : K → ℝ) (B B' : ℝ × K → ℂ) (s : ℝ) (k : K) :
    ((2 * lam k : ℝ) : ℂ) * (bwd lam μ B s k * starRingEnd ℂ (bwd lam μ' B' s k)) =
      ∫ x : ℝ × ℝ, fdtIntegrand lam B B' (s, (x, k)) ∂(μ.prod μ') := by
  rw [bwd_mul_conj, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [fdtIntegrand]
  push_cast; ring

lemma bwd_noise_integrable {lam : K → ℝ} (hlam : Measurable lam) (hlam0 : ∀ k, 0 ≤ lam k)
    {B B' : ℝ × K → ℂ} (hB : MemLp B 2 (μ.prod κ)) (hB' : MemLp B' 2 (μ'.prod κ)) {T T' : ℝ}
    (hμ : ∀ᵐ r ∂μ, r ∈ Icc 0 T) (hμ' : ∀ᵐ r ∂μ', r ∈ Icc 0 T') :
    Integrable (fun p : ℝ × K => ((2 * lam p.2 : ℝ) : ℂ) *
        (bwd lam μ B p.1 p.2 * starRingEnd ℂ (bwd lam μ' B' p.1 p.2)))
      ((volume.restrict (Ioo 0 (min T T'))).prod κ) := by
  simp_rw [two_lam_bwd_mul_conj]
  have h := (measurePreserving_timeFirst (κ := κ) (μ.prod μ')
    (volume.restrict (Ioo 0 (min T T')))).integrable_comp_of_integrable
    (fdtIntegrand_integrable hlam hlam0 hB hB' hμ hμ')
  exact h.integral_prod_right

lemma bwd_noise_integral {lam : K → ℝ} (hlam : Measurable lam) (hlam0 : ∀ k, 0 ≤ lam k)
    {B B' : ℝ × K → ℂ} (hB : MemLp B 2 (μ.prod κ)) (hB' : MemLp B' 2 (μ'.prod κ)) {T T' : ℝ}
    (hμ : ∀ᵐ r ∂μ, r ∈ Icc 0 T) (hμ' : ∀ᵐ r ∂μ', r ∈ Icc 0 T') :
    ∫ p : ℝ × K, ((2 * lam p.2 : ℝ) : ℂ) *
        (bwd lam μ B p.1 p.2 * starRingEnd ℂ (bwd lam μ' B' p.1 p.2))
      ∂((volume.restrict (Ioo 0 (min T T'))).prod κ) =
    ∫ y : (ℝ × ℝ) × K, ((Real.exp (-(lam y.2 * |y.1.1 - y.1.2|)) -
        Real.exp (-(lam y.2 * (y.1.1 + y.1.2))) : ℝ) : ℂ) * srcPair B B' y
      ∂((μ.prod μ').prod κ) := by
  simp_rw [two_lam_bwd_mul_conj]
  have hF := fdtIntegrand_integrable hlam hlam0 hB hB' hμ hμ'
  have hMP := measurePreserving_timeFirst (κ := κ) (μ.prod μ') (volume.restrict (Ioo 0 (min T T')))
  have h := hMP.integrable_comp_of_integrable hF
  have hEq : ∫ q : (ℝ × ℝ) × (ℝ × K), fdtIntegrand lam B B' (q.2.1, (q.1, q.2.2))
      ∂((μ.prod μ').prod ((volume.restrict (Ioo 0 (min T T'))).prod κ)) =
      ∫ p, fdtIntegrand lam B B' p
        ∂((volume.restrict (Ioo 0 (min T T'))).prod ((μ.prod μ').prod κ)) := by
    have := integral_map hMP.measurable.aemeasurable
      (by rw [hMP.map_eq]; exact hF.aestronglyMeasurable)
    rw [hMP.map_eq] at this
    exact this.symm
  refine (integral_prod_symm _ h).symm.trans (hEq.trans ?_)
  rw [integral_prod_symm _ hF]
  refine integral_congr_ae ?_
  filter_upwards [ae_times_mem (κ := κ) hμ hμ'] with y hy
  have hT := (bwdKer_time_integral lam hy.1.1 hy.2.1 (min_le_min hy.1.2 hy.2.2)).2
  have hC : ∫ s in Ioo 0 (min T T'), ((2 * lam y.2 * bwdKer lam s y : ℝ) : ℂ) =
      ((∫ s in Ioo 0 (min T T'), 2 * lam y.2 * bwdKer lam s y : ℝ) : ℂ) := integral_ofReal
  simp only [fdtIntegrand]
  rw [integral_mul_const, hC, hT]

/-- The stationary integrand is integrable. -/
lemma stationary_integrable {lam : K → ℝ} (hlam : Measurable lam) (hlam0 : ∀ k, 0 ≤ lam k)
    {B B' : ℝ × K → ℂ} (hB : MemLp B 2 (μ.prod κ)) (hB' : MemLp B' 2 (μ'.prod κ)) :
    Integrable (fun y : (ℝ × ℝ) × K =>
      (Real.exp (-(lam y.2 * |y.1.1 - y.1.2|)) : ℂ) * srcPair B B' y) ((μ.prod μ').prod κ) := by
  have hP := srcPair_integrable hB hB'
  have hker : Measurable (fun y : (ℝ × ℝ) × K => Real.exp (-(lam y.2 * |y.1.1 - y.1.2|))) := by
    refine Real.measurable_exp.comp ((hlam.comp measurable_snd).mul ?_).neg
    exact continuous_abs.measurable.comp
      ((measurable_fst.comp measurable_fst).sub (measurable_snd.comp measurable_fst))
  refine hP.norm.mono' ((Complex.measurable_ofReal.comp hker).aestronglyMeasurable.mul
    hP.aestronglyMeasurable) (ae_of_all _ fun y => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (hlam0 _) (abs_nonneg _))))

/-- The fluctuation-dissipation identity, integrated over the wave vectors. -/
theorem bwd_fdt {lam : K → ℝ} (hlam : Measurable lam) (hlam0 : ∀ k, 0 ≤ lam k)
    {B B' : ℝ × K → ℂ} (hB : MemLp B 2 (μ.prod κ)) (hB' : MemLp B' 2 (μ'.prod κ)) {T T' : ℝ}
    (hμ : ∀ᵐ r ∂μ, r ∈ Icc 0 T) (hμ' : ∀ᵐ r ∂μ', r ∈ Icc 0 T') :
    (∫ k : K, bwd lam μ B 0 k * starRingEnd ℂ (bwd lam μ' B' 0 k) ∂κ) +
      ∫ s in Ioo 0 (min T T'), ∫ k : K, ((2 * lam k : ℝ) : ℂ) *
        (bwd lam μ B s k * starRingEnd ℂ (bwd lam μ' B' s k)) ∂κ =
    ∫ x : ℝ × ℝ, ∫ k : K, (Real.exp (-(lam k * |x.1 - x.2|)) : ℂ) *
        (B (x.1, k) * starRingEnd ℂ (B' (x.2, k))) ∂κ ∂(μ.prod μ') := by
  have hI := initIntegrand_integrable hlam hlam0 hB hB'
  have hS := stationary_integrable hlam hlam0 hB hB'
  have hae := ae_times_mem (κ := κ) hμ hμ'
  rw [bwd_initial_integral hlam hlam0 hB hB',
    ← integral_prod _ (bwd_noise_integrable hlam hlam0 hB hB' hμ hμ'),
    bwd_noise_integral hlam hlam0 hB hB' hμ hμ']
  have hRHS := integral_prod _ hS
  simp only [srcPair] at hRHS
  rw [← hRHS]
  have hae2 : (fun y : (ℝ × ℝ) × K => ((Real.exp (-(lam y.2 * |y.1.1 - y.1.2|)) -
        Real.exp (-(lam y.2 * (y.1.1 + y.1.2))) : ℝ) : ℂ) * srcPair B B' y) =ᵐ[(μ.prod μ').prod κ]
      fun y => (Real.exp (-(lam y.2 * |y.1.1 - y.1.2|)) : ℂ) * srcPair B B' y -
        (bwdKer lam 0 y : ℂ) * srcPair B B' y := by
    filter_upwards [hae] with y hy
    rw [bwdKer_zero hy.1.1 hy.2.1]; push_cast; ring
  rw [integral_congr_ae hae2, integral_sub hS hI, add_sub_cancel]
  rfl

/-! ### The real form for finitely many components -/

variable {ι : Type*} [Fintype ι]

/-- Integrand of the initial covariance. -/
noncomputable def initR (lam : K → ℝ) (μ μ' : Measure ℝ) (B B' : ι → ℝ × K → ℂ) (k : K) : ℝ :=
  (∑ a, bwd lam μ (B a) 0 k * starRingEnd ℂ (bwd lam μ' (B' a) 0 k)).re

/-- Integrand of the noise covariance. -/
noncomputable def noiseR (lam : K → ℝ) (μ μ' : Measure ℝ) (B B' : ι → ℝ × K → ℂ) (p : ℝ × K) : ℝ :=
  2 * lam p.2 * (∑ a, bwd lam μ (B a) p.1 p.2 * starRingEnd ℂ (bwd lam μ' (B' a) p.1 p.2)).re

/-- Integrand of the stationary covariance. -/
noncomputable def statR (lam : K → ℝ) (B B' : ι → ℝ × K → ℂ) (y : (ℝ × ℝ) × K) : ℝ :=
  (∑ a, B a (y.1.1, y.2) * starRingEnd ℂ (B' a (y.1.2, y.2))).re *
    Real.exp (-(lam y.2 * |y.1.1 - y.1.2|))

omit [MeasurableSpace K] [IsFiniteMeasure μ] [IsFiniteMeasure μ'] in
lemma initR_eq (lam : K → ℝ) (B B' : ι → ℝ × K → ℂ) (k : K) :
    initR lam μ μ' B B' k =
      ∑ a, (bwd lam μ (B a) 0 k * starRingEnd ℂ (bwd lam μ' (B' a) 0 k)).re := by
  unfold initR; rw [Complex.re_sum]

omit [MeasurableSpace K] [IsFiniteMeasure μ] [IsFiniteMeasure μ'] in
lemma noiseR_eq (lam : K → ℝ) (B B' : ι → ℝ × K → ℂ) (p : ℝ × K) :
    noiseR lam μ μ' B B' p =
      ∑ a, (((2 * lam p.2 : ℝ) : ℂ) *
        (bwd lam μ (B a) p.1 p.2 * starRingEnd ℂ (bwd lam μ' (B' a) p.1 p.2))).re := by
  unfold noiseR
  rw [Complex.re_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => (Complex.re_ofReal_mul _ _).symm

omit [MeasurableSpace K] in
lemma statR_eq (lam : K → ℝ) (B B' : ι → ℝ × K → ℂ) (y : (ℝ × ℝ) × K) :
    statR lam B B' y =
      ∑ a, ((Real.exp (-(lam y.2 * |y.1.1 - y.1.2|)) : ℂ) * srcPair (B a) (B' a) y).re := by
  unfold statR
  rw [Complex.re_sum, mul_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => (Complex.re_ofReal_mul _ _).symm

lemma initR_integrable {lam : K → ℝ} (hlam : Measurable lam) (hlam0 : ∀ k, 0 ≤ lam k)
    {B B' : ι → ℝ × K → ℂ} (hB : ∀ a, MemLp (B a) 2 (μ.prod κ))
    (hB' : ∀ a, MemLp (B' a) 2 (μ'.prod κ)) : Integrable (initR lam μ μ' B B') κ := by
  have h : initR lam μ μ' B B' = fun k =>
      ∑ a, (bwd lam μ (B a) 0 k * starRingEnd ℂ (bwd lam μ' (B' a) 0 k)).re :=
    funext (initR_eq lam B B')
  rw [h]
  exact integrable_finsetSum _ fun a _ => (bwd_initial_integrable hlam hlam0 (hB a) (hB' a)).re

lemma noiseR_integrable {lam : K → ℝ} (hlam : Measurable lam) (hlam0 : ∀ k, 0 ≤ lam k)
    {B B' : ι → ℝ × K → ℂ} (hB : ∀ a, MemLp (B a) 2 (μ.prod κ))
    (hB' : ∀ a, MemLp (B' a) 2 (μ'.prod κ)) {T T' : ℝ}
    (hμ : ∀ᵐ r ∂μ, r ∈ Icc 0 T) (hμ' : ∀ᵐ r ∂μ', r ∈ Icc 0 T') :
    Integrable (noiseR lam μ μ' B B') ((volume.restrict (Ioo 0 (min T T'))).prod κ) := by
  rw [show noiseR lam μ μ' B B' = _ from funext (noiseR_eq lam B B')]
  exact integrable_finsetSum _ fun a _ =>
    (bwd_noise_integrable hlam hlam0 (hB a) (hB' a) hμ hμ').re

lemma statR_integrable {lam : K → ℝ} (hlam : Measurable lam) (hlam0 : ∀ k, 0 ≤ lam k)
    {B B' : ι → ℝ × K → ℂ} (hB : ∀ a, MemLp (B a) 2 (μ.prod κ))
    (hB' : ∀ a, MemLp (B' a) 2 (μ'.prod κ)) :
    Integrable (statR lam B B') ((μ.prod μ').prod κ) := by
  rw [show statR lam B B' = _ from funext (statR_eq lam B B')]
  exact integrable_finsetSum _ fun a _ => (stationary_integrable hlam hlam0 (hB a) (hB' a)).re

/-- Real part of `bwd_fdt`, summed over the components. -/
theorem fdt_real {lam : K → ℝ} (hlam : Measurable lam) (hlam0 : ∀ k, 0 ≤ lam k)
    {B B' : ι → ℝ × K → ℂ} (hB : ∀ a, MemLp (B a) 2 (μ.prod κ))
    (hB' : ∀ a, MemLp (B' a) 2 (μ'.prod κ)) {T T' : ℝ}
    (hμ : ∀ᵐ r ∂μ, r ∈ Icc 0 T) (hμ' : ∀ᵐ r ∂μ', r ∈ Icc 0 T') :
    (∫ k, initR lam μ μ' B B' k ∂κ) +
      ∫ s in Ioo 0 (min T T'), ∫ k, noiseR lam μ μ' B B' (s, k) ∂κ =
    ∫ x, ∫ k, statR lam B B' (x, k) ∂κ ∂(μ.prod μ') := by
  have hN := noiseR_integrable (κ := κ) hlam hlam0 hB hB' hμ hμ'
  have hS := statR_integrable (κ := κ) hlam hlam0 hB hB'
  rw [← integral_prod _ hN, ← integral_prod _ hS]
  simp_rw [initR_eq, noiseR_eq, statR_eq]
  have e1 := integral_finsetSum (μ := κ) (Finset.univ : Finset ι) fun a _ =>
    (bwd_initial_integrable hlam hlam0 (hB a) (hB' a)).re
  have e2 := integral_finsetSum (Finset.univ : Finset ι) fun a _ =>
    (bwd_noise_integrable (κ := κ) hlam hlam0 (hB a) (hB' a) hμ hμ').re
  have e3 := integral_finsetSum (Finset.univ : Finset ι) fun a _ =>
    (stationary_integrable (κ := κ) hlam hlam0 (hB a) (hB' a)).re
  refine (congrArg₂ (· + ·) e1 e2).trans (Eq.trans ?_ e3.symm)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h := bwd_fdt hlam hlam0 (hB a) (hB' a) hμ hμ'
  rw [← integral_prod _ (bwd_noise_integrable hlam hlam0 (hB a) (hB' a) hμ hμ')] at h
  have h3 := integral_prod _ (stationary_integrable (κ := κ) hlam hlam0 (hB a) (hB' a))
  have h4 := congrArg Complex.re (h.trans h3.symm)
  rw [Complex.add_re] at h4
  have r1 := integral_re (𝕜 := ℂ) (bwd_initial_integrable (κ := κ) hlam hlam0 (hB a) (hB' a))
  have r2 := integral_re (𝕜 := ℂ) (bwd_noise_integrable (κ := κ) hlam hlam0 (hB a) (hB' a) hμ hμ')
  have r3 := integral_re (𝕜 := ℂ) (stationary_integrable (κ := κ) hlam hlam0 (hB a) (hB' a))
  exact (congrArg₂ (· + ·) r1 r2).trans (h4.trans r3.symm)

end HardSphereFluctuations.Proofs.BulkField.Cov
