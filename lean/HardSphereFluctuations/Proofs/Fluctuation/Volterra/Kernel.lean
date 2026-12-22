-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section

/-!
# Volterra equations with an integrable convolution bound

The equation `y(r) = a(r) + ∫_0^r K(r, s) y(s) ds` with `‖K(r, s)‖ ≤ k(r - s)`. If `∫_0^∞ k ≤ 1/2`, the integral operator is
a contraction in the supremum norm. A kernel of size `c (r - s)^{-1/2}` is brought to this form by the factor
`e^{-λ(r - s)}` with a large `λ`.
-/

namespace HardSphereFluctuations.Proofs.Fluctuation.VolterraAux

open scoped Topology NNReal
open MeasureTheory Set Filter

/-! ### The scalar kernel `c σ^{-1/2} e^{-λσ}` -/

/-- The scalar kernel `c σ^{-1/2} e^{-λσ}`. -/
noncomputable def expKer (c lam σ : ℝ) : ℝ := c * (σ ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(lam * σ)))

lemma expKer_nonneg {c lam σ : ℝ} (hc : 0 ≤ c) (hσ : 0 < σ) : 0 ≤ expKer c lam σ := by
  unfold expKer
  positivity

lemma continuousOn_expKer (c lam : ℝ) : ContinuousOn (expKer c lam) (Ioi 0) := by
  unfold expKer
  refine continuousOn_const.mul (ContinuousOn.mul ?_ (by fun_prop))
  exact continuousOn_id.rpow_const fun x hx => Or.inl (ne_of_gt hx)

lemma integrableOn_expKer (c : ℝ) {lam : ℝ} (hlam : 0 < lam) : IntegrableOn (expKer c lam) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (1 / 2 : ℝ) - 1) (by norm_num) one_pos hlam
  refine Integrable.const_mul (h.congr_fun (fun x _ => ?_) measurableSet_Ioi) c
  simp only [Real.rpow_one, neg_mul]

lemma integral_expKer (c : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ∫ σ in Ioi (0 : ℝ), expKer c lam σ = c * (Real.sqrt (1 / lam) * Real.sqrt Real.pi) := by
  unfold expKer
  rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) hlam, Real.Gamma_one_half_eq,
    Real.sqrt_eq_rpow (1 / lam)]

/-- For a large `λ` the integral of the kernel is at most `1/2`. -/
lemma exists_expKer_integral_le {c : ℝ} (hc : 0 ≤ c) :
    ∃ lam : ℝ, 0 < lam ∧ ∫ σ in Ioi (0 : ℝ), expKer c lam σ ≤ 1 / 2 := by
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hb : 0 < 2 * (c + 1) * Real.sqrt Real.pi := by positivity
  refine ⟨(2 * (c + 1) * Real.sqrt Real.pi) ^ 2, by positivity, ?_⟩
  rw [integral_expKer c (by positivity), Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hb.le]
  have h1 : c * (1 / (2 * (c + 1) * Real.sqrt Real.pi) * Real.sqrt Real.pi) = c / (2 * (c + 1)) := by
    field_simp
  rw [h1, div_le_div_iff₀ (by positivity) two_pos]
  linarith

/-! ### Kernels -/

section Kernel

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The triangle `0 ≤ s < r ≤ t`. -/
def tri (t : ℝ) : Set (ℝ × ℝ) := {q | 0 ≤ q.2 ∧ q.2 < q.1 ∧ q.1 ≤ t}

/-- A strongly continuous kernel on the triangle with `‖K(r, s)‖ ≤ k(r - s)`. -/
structure IsKernel (t : ℝ) (k : ℝ → ℝ) (K : ℝ → ℝ → X →L[ℝ] X) : Prop where
  cont : ∀ x : X, ContinuousOn (fun q : ℝ × ℝ => K q.1 q.2 x) (tri t)
  bound : ∀ r s : ℝ, 0 ≤ s → s < r → r ≤ t → ‖K r s‖ ≤ k (r - s)
  scal_cont : ContinuousOn k (Ioi 0)
  scal_nonneg : ∀ σ : ℝ, 0 < σ → 0 ≤ k σ
  scal_int : IntegrableOn k (Ioi 0)

variable {t : ℝ} {k : ℝ → ℝ} {K : ℝ → ℝ → X →L[ℝ] X} {z : ℝ → X}

lemma tendsto_kernel_diff (hK : IsKernel t k K) (hz : ContinuousOn z (Icc 0 t)) {p : ℝ × ℝ} (hp : p ∈ tri t) :
    Tendsto (fun q : ℝ × ℝ => K q.1 q.2 (z q.2 - z p.2)) (𝓝[tri t] p) (𝓝 0) := by
  have hmap : MapsTo (fun q : ℝ × ℝ => q.2) (tri t) (Icc 0 t) := fun q hq => ⟨hq.1, (hq.2.1.trans_le hq.2.2).le⟩
  have h1 : ContinuousWithinAt (fun q : ℝ × ℝ => ‖z q.2 - z p.2‖) (tri t) p :=
    (((hz.comp continuous_snd.continuousOn hmap) p hp).sub continuousWithinAt_const).norm
  have h2 : ContinuousWithinAt (fun q : ℝ × ℝ => k (q.1 - q.2)) (tri t) p :=
    (hK.scal_cont.comp (continuous_fst.sub continuous_snd).continuousOn fun q hq => sub_pos.mpr hq.2.1) p hp
  have h3 : Tendsto (fun q : ℝ × ℝ => k (q.1 - q.2) * ‖z q.2 - z p.2‖) (𝓝[tri t] p) (𝓝 0) := by
    simpa using h2.tendsto.mul h1.tendsto
  refine squeeze_zero_norm' ?_ h3
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact (K q.1 q.2).le_of_opNorm_le (hK.bound _ _ hq.1 hq.2.1 hq.2.2) _

lemma continuousOn_kernel_apply (hK : IsKernel t k K) (hz : ContinuousOn z (Icc 0 t)) :
    ContinuousOn (fun q : ℝ × ℝ => K q.1 q.2 (z q.2)) (tri t) := by
  intro p hp
  have h := (tendsto_kernel_diff hK hz hp).add (hK.cont (z p.2) p hp).tendsto
  rw [zero_add] at h
  refine h.congr fun q => ?_
  rw [map_sub, sub_add_cancel]

/-- The integrand after the substitution `s = r - σ`, extended by zero to `σ ≥ r`. -/
noncomputable def shifted (K : ℝ → ℝ → X →L[ℝ] X) (z : ℝ → X) (r σ : ℝ) : X :=
  (Iio r).indicator (fun σ => K r (r - σ) (z (r - σ))) σ

lemma mem_tri_shift {r σ : ℝ} (hr : r ∈ Icc 0 t) (h0 : 0 < σ) (h1 : σ < r) : (r, r - σ) ∈ tri t :=
  ⟨by simp only; linarith, by simp only; linarith, hr.2⟩

lemma integral_eq_shifted {r : ℝ} (hr : r ∈ Icc 0 t) :
    ∫ s in (0 : ℝ)..r, K r s (z s) = ∫ σ in Ioi (0 : ℝ), shifted K z r σ := by
  have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := r) (fun s => K r s (z s)) r
  rw [sub_self, sub_zero] at h
  unfold shifted
  rw [← h, intervalIntegral.integral_of_le hr.1, integral_Ioc_eq_integral_Ioo, setIntegral_indicator measurableSet_Iio,
    Ioi_inter_Iio]

lemma norm_shifted_le (hK : IsKernel t k K) {M : ℝ} (hM : ∀ s ∈ Icc 0 t, ‖z s‖ ≤ M) {r σ : ℝ}
    (hr : r ∈ Icc 0 t) (hσ : 0 < σ) : ‖shifted K z r σ‖ ≤ k σ * M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM r hr)
  unfold shifted
  by_cases h : σ < r
  · rw [indicator_of_mem (mem_Iio.mpr h)]
    have hq := mem_tri_shift hr hσ h
    have h1 := hK.bound _ _ hq.1 hq.2.1 hq.2.2
    simp only [sub_sub_cancel] at h1
    refine ((K r (r - σ)).le_of_opNorm_le h1 _).trans ?_
    exact mul_le_mul_of_nonneg_left (hM _ ⟨hq.1, (hq.2.1.trans_le hq.2.2).le⟩) (hK.scal_nonneg σ hσ)
  · rw [indicator_of_notMem (by simpa using h), norm_zero]
    exact mul_nonneg (hK.scal_nonneg σ hσ) hM0

lemma aestronglyMeasurable_shifted (hK : IsKernel t k K) (hz : ContinuousOn z (Icc 0 t)) {r : ℝ}
    (hr : r ∈ Icc 0 t) : AEStronglyMeasurable (shifted K z r) (volume.restrict (Ioi 0)) := by
  unfold shifted
  refine (aestronglyMeasurable_indicator_iff measurableSet_Iio).mpr ?_
  rw [Measure.restrict_restrict measurableSet_Iio]
  refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_Iio.inter measurableSet_Ioi)
  exact (continuousOn_kernel_apply hK hz).comp (f := fun σ : ℝ => (r, r - σ)) (by fun_prop)
    fun σ hσ => mem_tri_shift hr hσ.2 hσ.1

lemma integrable_shifted (hK : IsKernel t k K) (hz : ContinuousOn z (Icc 0 t)) {M : ℝ}
    (hM : ∀ s ∈ Icc 0 t, ‖z s‖ ≤ M) {r : ℝ} (hr : r ∈ Icc 0 t) : IntegrableOn (shifted K z r) (Ioi 0) := by
  refine Integrable.mono' (hK.scal_int.mul_const M) (aestronglyMeasurable_shifted hK hz hr) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with σ hσ
  exact norm_shifted_le hK hM hr hσ

lemma norm_volterra_le (hK : IsKernel t k K) {M : ℝ} (hM : ∀ s ∈ Icc 0 t, ‖z s‖ ≤ M) {r : ℝ}
    (hr : r ∈ Icc 0 t) : ‖∫ s in (0 : ℝ)..r, K r s (z s)‖ ≤ (∫ σ in Ioi (0 : ℝ), k σ) * M := by
  rw [integral_eq_shifted hr, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (hK.scal_int.mul_const M) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with σ hσ
  exact norm_shifted_le hK hM hr hσ

lemma continuousWithinAt_shifted (hK : IsKernel t k K) (hz : ContinuousOn z (Icc 0 t)) {r σ : ℝ}
    (hr : r ∈ Icc 0 t) (hσ : 0 < σ) (hne : σ ≠ r) :
    ContinuousWithinAt (fun r => shifted K z r σ) (Icc 0 t) r := by
  rcases lt_or_gt_of_ne hne with h | h
  · have h1 : ContinuousWithinAt (fun r : ℝ => K r (r - σ) (z (r - σ))) (Icc 0 t ∩ Ioi σ) r :=
      ((continuousOn_kernel_apply hK hz).comp (f := fun r : ℝ => (r, r - σ)) (by fun_prop)
        fun q hq => mem_tri_shift hq.1 hσ hq.2) r ⟨hr, h⟩
    have h2 := (continuousWithinAt_inter (Ioi_mem_nhds h)).mp h1
    refine h2.congr_of_eventuallyEq ?_ (indicator_of_mem (mem_Iio.mpr h) _)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)] with q hq
    exact indicator_of_mem (mem_Iio.mpr hq) _
  · refine (continuousWithinAt_const (b := (0 : X))).congr_of_eventuallyEq ?_
      (indicator_of_notMem (by simpa using h.le) _)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with q hq
    exact indicator_of_notMem (by simpa using (mem_Iio.mp hq).le) _

omit [NormedSpace ℝ X] in
lemma exists_bound_of_continuousOn (hz : ContinuousOn z (Icc 0 t)) : ∃ M : ℝ, ∀ s ∈ Icc 0 t, ‖z s‖ ≤ M :=
  isCompact_Icc.exists_bound_of_continuousOn hz

lemma continuousOn_volterra (hK : IsKernel t k K) (hz : ContinuousOn z (Icc 0 t)) :
    ContinuousOn (fun r => ∫ s in (0 : ℝ)..r, K r s (z s)) (Icc 0 t) := by
  obtain ⟨M, hM⟩ := exists_bound_of_continuousOn hz
  have h : ContinuousOn (fun r => ∫ σ in Ioi (0 : ℝ), shifted K z r σ) (Icc 0 t) := by
    intro r hr
    refine continuousWithinAt_of_dominated (bound := fun σ => k σ * M) ?_ ?_ (hK.scal_int.mul_const M) ?_
    · filter_upwards [self_mem_nhdsWithin] with q hq
      exact aestronglyMeasurable_shifted hK hz hq
    · filter_upwards [self_mem_nhdsWithin] with q hq
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with σ hσ
      exact norm_shifted_le hK hM hq hσ
    · filter_upwards [ae_restrict_mem measurableSet_Ioi,
        ae_restrict_of_ae ((countable_singleton r).ae_notMem volume)] with σ hσ hne
      exact continuousWithinAt_shifted hK hz hr hσ hne
  exact h.congr fun r hr => integral_eq_shifted hr

lemma volterra_sub (hK : IsKernel t k K) {z' : ℝ → X} (hz : ContinuousOn z (Icc 0 t))
    (hz' : ContinuousOn z' (Icc 0 t)) {r : ℝ} (hr : r ∈ Icc 0 t) :
    (∫ s in (0 : ℝ)..r, K r s (z s)) - ∫ s in (0 : ℝ)..r, K r s (z' s) =
      ∫ s in (0 : ℝ)..r, K r s (z s - z' s) := by
  obtain ⟨M, hM⟩ := exists_bound_of_continuousOn hz
  obtain ⟨M', hM'⟩ := exists_bound_of_continuousOn hz'
  rw [integral_eq_shifted hr, integral_eq_shifted hr, integral_eq_shifted (z := fun s => z s - z' s) hr,
    ← integral_sub (integrable_shifted hK hz hM hr) (integrable_shifted hK hz' hM' hr)]
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  simp only [shifted, map_sub]
  exact (congrFun (indicator_sub (Iio r) (fun σ => K r (r - σ) (z (r - σ))) fun σ => K r (r - σ) (z' (r - σ))) σ).symm

/-! ### The fixed point -/

/-- The bound of a solution by twice the bound of the datum. -/
lemma volterra_bound (hK : IsKernel t k K) (hk : ∫ σ in Ioi (0 : ℝ), k σ ≤ 1 / 2) {b : ℝ → X}
    (hz : ContinuousOn z (Icc 0 t)) (heq : ∀ r ∈ Icc 0 t, z r = b r + ∫ s in (0 : ℝ)..r, K r s (z s)) {N : ℝ}
    (hN : ∀ r ∈ Icc 0 t, ‖b r‖ ≤ N) {r : ℝ} (hr : r ∈ Icc 0 t) : ‖z r‖ ≤ 2 * N := by
  obtain ⟨p, hp, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨r, hr⟩ hz.norm
  have h1 := norm_volterra_le hK (M := ‖z p‖) (fun s hs => hmax hs) hp
  have h2 : ‖z p‖ ≤ N + 1 / 2 * ‖z p‖ := by
    calc ‖z p‖ = ‖b p + ∫ s in (0 : ℝ)..p, K p s (z s)‖ := congrArg norm (heq p hp)
      _ ≤ ‖b p‖ + ‖∫ s in (0 : ℝ)..p, K p s (z s)‖ := norm_add_le _ _
      _ ≤ N + 1 / 2 * ‖z p‖ :=
        add_le_add (hN p hp) (h1.trans (mul_le_mul_of_nonneg_right hk (norm_nonneg _)))
  have h3 : ‖z r‖ ≤ ‖z p‖ := hmax hr
  linarith

/-- The map of the fixed point problem on `C([0, t], X)`. -/
noncomputable def volterraMap (hK : IsKernel t k K) (ht : 0 ≤ t) {b : ℝ → X} (hb : ContinuousOn b (Icc 0 t))
    (f : C(Icc 0 t, X)) : C(Icc 0 t, X) where
  toFun r := b r + ∫ s in (0 : ℝ)..r, K r s (IccExtend ht f s)
  continuous_toFun := continuousOn_iff_continuous_domRestrict.mp
    (hb.add (continuousOn_volterra hK (f.continuous.Icc_extend' (h := ht)).continuousOn))

lemma dist_volterraMap_le (hK : IsKernel t k K) (hk : ∫ σ in Ioi (0 : ℝ), k σ ≤ 1 / 2) (ht : 0 ≤ t) {b : ℝ → X}
    (hb : ContinuousOn b (Icc 0 t)) (f g : C(Icc 0 t, X)) :
    dist (volterraMap hK ht hb f) (volterraMap hK ht hb g) ≤ 1 / 2 * dist f g := by
  refine (ContinuousMap.dist_le (by positivity)).mpr fun r => ?_
  have hcf : ContinuousOn (IccExtend ht f) (Icc 0 t) := (f.continuous.Icc_extend' (h := ht)).continuousOn
  have hcg : ContinuousOn (IccExtend ht g) (Icc 0 t) := (g.continuous.Icc_extend' (h := ht)).continuousOn
  rw [dist_eq_norm]
  change ‖(b r + ∫ s in (0 : ℝ)..r, K r s (IccExtend ht f s)) -
    (b r + ∫ s in (0 : ℝ)..r, K r s (IccExtend ht g s))‖ ≤ _
  rw [add_sub_add_left_eq_sub, volterra_sub hK hcf hcg r.2]
  refine (norm_volterra_le hK (z := fun s => IccExtend ht f s - IccExtend ht g s) (M := dist f g)
    (fun s hs => ?_) r.2).trans (mul_le_mul_of_nonneg_right hk dist_nonneg)
  rw [IccExtend_of_mem ht f hs, IccExtend_of_mem ht g hs, ← dist_eq_norm]
  exact ContinuousMap.dist_apply_le_dist _

lemma contracting_volterraMap (hK : IsKernel t k K) (hk : ∫ σ in Ioi (0 : ℝ), k σ ≤ 1 / 2) (ht : 0 ≤ t)
    {b : ℝ → X} (hb : ContinuousOn b (Icc 0 t)) : ContractingWith (1 / 2 : ℝ≥0) (volterraMap hK ht hb) := by
  refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun f g => ?_⟩
  simpa using dist_volterraMap_le hK hk ht hb f g

lemma exists_volterra_solution [CompleteSpace X] (hK : IsKernel t k K)
    (hk : ∫ σ in Ioi (0 : ℝ), k σ ≤ 1 / 2) (ht : 0 ≤ t) {b : ℝ → X} (hb : ContinuousOn b (Icc 0 t)) :
    ∃ z : ℝ → X, ContinuousOn z (Icc 0 t) ∧ ∀ r ∈ Icc 0 t, z r = b r + ∫ s in (0 : ℝ)..r, K r s (z s) := by
  have hc := contracting_volterraMap hK hk ht hb
  set f := ContractingWith.fixedPoint _ hc with hf
  have hfix : volterraMap hK ht hb f = f := hc.fixedPoint_isFixedPt
  refine ⟨IccExtend ht f, (f.continuous.Icc_extend' (h := ht)).continuousOn, fun r hr => ?_⟩
  rw [IccExtend_of_mem ht f hr]
  exact (congrArg (fun g : C(Icc 0 t, X) => g ⟨r, hr⟩) hfix).symm

/-! ### The exponential weight -/

/-- The kernel with the factor `e^{-λ(r - s)}`. -/
noncomputable def weighted (lam : ℝ) (Q : ℝ → ℝ → X →L[ℝ] X) (r s : ℝ) : X →L[ℝ] X :=
  Real.exp (-(lam * (r - s))) • Q r s

lemma expKer_eq {c lam σ : ℝ} (hσ : 0 < σ) :
    expKer c lam σ = Real.exp (-(lam * σ)) * (c / Real.sqrt σ) := by
  have h : σ ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt σ)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hσ.le]
    norm_num
  rw [expKer, h, div_eq_mul_inv]
  ring

lemma isKernel_weighted {c lam : ℝ} (hc : 0 ≤ c) (hlam : 0 < lam) {Q : ℝ → ℝ → X →L[ℝ] X}
    (hQ : ∀ x : X, ContinuousOn (fun q : ℝ × ℝ => Q q.1 q.2 x) (tri t))
    (hb : ∀ r s : ℝ, 0 ≤ s → s < r → r ≤ t → ‖Q r s‖ ≤ c / Real.sqrt (r - s)) :
    IsKernel t (expKer c lam) (weighted lam Q) where
  cont x := by
    simp only [weighted, _root_.smul_apply]
    exact ContinuousOn.smul (by fun_prop) (hQ x)
  bound r s h0 h1 h2 := by
    rw [weighted, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, expKer_eq (sub_pos.mpr h1)]
    exact mul_le_mul_of_nonneg_left (hb r s h0 h1 h2) (Real.exp_pos _).le
  scal_cont := continuousOn_expKer c lam
  scal_nonneg _ hσ := expKer_nonneg hc hσ
  scal_int := integrableOn_expKer c hlam

lemma weighted_integral (lam : ℝ) (Q : ℝ → ℝ → X →L[ℝ] X) (y : ℝ → X) (r : ℝ) :
    ∫ s in (0 : ℝ)..r, weighted lam Q r s (Real.exp (-(lam * s)) • y s) =
      Real.exp (-(lam * r)) • ∫ s in (0 : ℝ)..r, Q r s (y s) := by
  rw [← intervalIntegral.integral_smul]
  congr 1
  funext s
  rw [weighted, _root_.smul_apply, map_smul, smul_smul, ← Real.exp_add]
  congr 2
  ring

lemma exp_smul_cancel (u : ℝ) (x : X) : Real.exp (-u) • Real.exp u • x = x := by
  rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]

lemma exp_smul_cancel' (u : ℝ) (x : X) : Real.exp u • Real.exp (-u) • x = x := by
  rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]

lemma continuousOn_exp_smul (u : ℝ) {y : ℝ → X} {I : Set ℝ} (hy : ContinuousOn y I) :
    ContinuousOn (fun r => Real.exp (u * r) • y r) I := ContinuousOn.smul (by fun_prop) hy

lemma solution_weighted {lam : ℝ} {Q : ℝ → ℝ → X →L[ℝ] X} {a y : ℝ → X} {r : ℝ}
    (h : y r = a r + ∫ s in (0 : ℝ)..r, Q r s (y s)) :
    Real.exp (-(lam * r)) • y r = Real.exp (-(lam * r)) • a r +
      ∫ s in (0 : ℝ)..r, weighted lam Q r s (Real.exp (-(lam * s)) • y s) := by
  rw [weighted_integral, ← smul_add, ← h]

lemma solution_of_weighted {lam : ℝ} {Q : ℝ → ℝ → X →L[ℝ] X} {a z : ℝ → X} {r : ℝ}
    (h : z r = Real.exp (-(lam * r)) • a r + ∫ s in (0 : ℝ)..r, weighted lam Q r s (z s)) :
    Real.exp (lam * r) • z r = a r + ∫ s in (0 : ℝ)..r, Q r s (Real.exp (lam * s) • z s) := by
  have h1 := weighted_integral lam Q (fun s => Real.exp (lam * s) • z s) r
  simp only [exp_smul_cancel] at h1
  rw [h, h1, ← smul_add, exp_smul_cancel']

end Kernel

end HardSphereFluctuations.Proofs.Fluctuation.VolterraAux
