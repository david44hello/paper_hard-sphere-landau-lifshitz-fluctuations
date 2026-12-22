-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.LionsTheorem.Density
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Tactic

@[expose] public section

/-!
# Existence of weak solutions

Regular solutions exist for a dense set of data. By the energy estimate the solutions for convergent
data converge, uniformly in `H` and in `L²(0, t; V)`, and the limit solves the equation.
-/

namespace HardSphereFluctuations.Proofs.LionsTheorem

open MeasureTheory Set Filter Topology ContinuousLinearMap

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace V] in
/-- The norm in `L²(0, t; V)` as an integral. -/
lemma norm_toLp_sq {t : ℝ} (ht : 0 ≤ t) {g : ℝ → V}
    (hg : MemLp g 2 (volume.restrict (Icc 0 t))) :
    ‖hg.toLp g‖ ^ 2 = ∫ r in (0 : ℝ)..t, ‖g r‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, intervalIntegral.integral_of_le ht,
    ← integral_Icc_eq_integral_Ioc]
  refine integral_congr_ae ?_
  filter_upwards [hg.coeFn_toLp] with r hr
  rw [hr, real_inner_self_eq_norm_sq]

omit [CompleteSpace V] in
/-- Integration over `[0, τ]` is continuous on `L²(0, t; V)`. -/
lemma tendsto_primitive {t : ℝ} {G : ℕ → Lp V 2 (volume.restrict (Icc (0 : ℝ) t))}
    {G₀ : Lp V 2 (volume.restrict (Icc (0 : ℝ) t))} (h : Tendsto G atTop (𝓝 G₀)) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) t) :
    Tendsto (fun n => ∫ r in (0 : ℝ)..τ, G n r) atTop (𝓝 (∫ r in (0 : ℝ)..τ, G₀ r)) := by
  have h1 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' G G₀).mp h
  set c : ENNReal := (volume.restrict (Icc (0 : ℝ) t)) univ ^
    (1 / (1 : ENNReal).toReal - 1 / (2 : ENNReal).toReal) with hc
  have hc0 : c ≠ ⊤ := by
    refine ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)
  have h2 : Tendsto (fun n => eLpNorm (⇑(G n) - ⇑G₀) 1 (volume.restrict (Icc (0 : ℝ) t))) atTop
      (𝓝 0) := by
    have h3 := ENNReal.Tendsto.mul_const h1 (Or.inr hc0)
    rw [zero_mul] at h3
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le)
      fun n => eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two
        ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _))
  have h4 := tendsto_setIntegral_of_L1' (μ := volume.restrict (Icc (0 : ℝ) t)) (⇑G₀)
    (Eventually.of_forall fun n => (Lp.memLp (G n)).integrable one_le_two) h2 (Ioc 0 τ)
  have e : ∀ g : ℝ → V, ∫ r in Ioc 0 τ, g r ∂(volume.restrict (Icc (0 : ℝ) t)) =
      ∫ r in (0 : ℝ)..τ, g r := fun g => by
    rw [intervalIntegral.integral_of_le hτ.1, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hτ.2))]
  simpa only [e] using h4

variable [TopologicalSpace.SeparableSpace V] {ι : V →L[ℝ] H} {t : ℝ} {A : ℝ → V →L[ℝ] V} {M α ω : ℝ}

omit [CompleteSpace H] in
/-- The operators are continuous on `L²(0, t; V)`. -/
lemma tendsto_apply (h : CoerciveFamily ι t A M α ω) {u : ℕ → ℝ → V}
    (hu : ∀ n, MemLp (u n) 2 (volume.restrict (Icc 0 t)))
    {u₀ : ℝ → V} (hu₀ : MemLp u₀ 2 (volume.restrict (Icc 0 t)))
    (hlim : Tendsto (fun n => (hu n).toLp (u n)) atTop (𝓝 (hu₀.toLp u₀))) :
    Tendsto (fun n => (h.memLp_apply (hu n)).toLp _) atTop (𝓝 ((h.memLp_apply hu₀).toLp _)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at hlim ⊢
  have h1 := hlim.const_mul M
  rw [mul_zero] at h1
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h1
  rw [← MemLp.toLp_sub, ← MemLp.toLp_sub]
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [((h.memLp_apply (hu n)).sub (h.memLp_apply hu₀)).coeFn_toLp,
    ((hu n).sub hu₀).coeFn_toLp, ae_restrict_mem measurableSet_Icc] with r h2 h3 hr
  rw [h2, h3, Pi.sub_apply, Pi.sub_apply, ← map_sub]
  exact h.bound r hr _

/-- The energy estimate in linear form. -/
lemma exists_linear_estimate (h : CoerciveFamily ι t A M α ω) (hd : DenseRange ι)
    (hι : Function.Injective ι) (ht : 0 ≤ t) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (y₀ : H) (F u : ℝ → V) (y : ℝ → H)
      (hF : MemLp F 2 (volume.restrict (Icc 0 t))) (s : IsWeakSolution ι t A y₀ F u y),
      (∀ τ ∈ Icc (0 : ℝ) t, ‖y τ‖ ≤ c * (‖y₀‖ + ‖hF.toLp F‖)) ∧
        ‖s.memLp.toLp u‖ ≤ c * (‖y₀‖ + ‖hF.toLp F‖) := by
  have hα := h.pos
  set C := energyConst t ω with hC
  have hC0 : 0 ≤ C := by rw [hC, energyConst]; positivity
  set c := C * (1 + α⁻¹) * (1 + α⁻¹) + 1 with hc
  have hαi : 0 < α⁻¹ := inv_pos.mpr hα
  have hc1 : 1 ≤ c := by
    have : 0 ≤ C * (1 + α⁻¹) * (1 + α⁻¹) := by positivity
    linarith
  refine ⟨c, by linarith, fun y₀ F u y hF s => ?_⟩
  obtain ⟨h1, h2⟩ := s.estimate h hd hι hF ht
  rw [← norm_toLp_sq ht hF] at h1 h2
  rw [← norm_toLp_sq ht s.memLp] at h2
  set a := ‖y₀‖
  set b := ‖hF.toLp F‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have h3 : a ^ 2 + α⁻¹ * b ^ 2 ≤ (1 + α⁻¹) * (a + b) ^ 2 := by
    nlinarith [mul_nonneg ha hb, mul_nonneg hαi.le (mul_nonneg ha hb), mul_nonneg hαi.le (sq_nonneg a),
      sq_nonneg b]
  have h4 : C * (a ^ 2 + α⁻¹ * b ^ 2) ≤ C * (1 + α⁻¹) * (a + b) ^ 2 := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h3 hC0
  have hcc : c ≤ c ^ 2 := by nlinarith
  have key : ∀ x : ℝ, 0 ≤ x → x ^ 2 ≤ C * (1 + α⁻¹) * (1 + α⁻¹) * (a + b) ^ 2 → x ≤ c * (a + b) := by
    intro x hx hx2
    refine (sq_le_sq₀ hx (by positivity)).mp (hx2.trans ?_)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have h5 : 0 ≤ C * (1 + α⁻¹) * (a + b) ^ 2 := by positivity
  refine ⟨fun τ hτ => key _ (norm_nonneg _) ?_, key _ (norm_nonneg _) ?_⟩
  · have := h1 τ hτ
    have h6 := mul_nonneg hαi.le h5
    linarith
  · have h6 := mul_le_mul_of_nonneg_left (h2.trans h4) hαi.le
    rw [inv_mul_cancel_left₀ hα.ne'] at h6
    linarith

omit [TopologicalSpace.SeparableSpace V] in
/-- The curves `x + ∫₀ p` solve the equation with regular sources. -/
lemma isWeakSolution_regular (ht : 0 ≤ t) {p : ℝ → V}
    (hp : MemLp p 2 (volume.restrict (Icc 0 t))) (x : V) :
    IsWeakSolution ι t A (ι x) (fun r => regularSource ι A p r + A r x)
      (fun r => x + ∫ s in (0 : ℝ)..r, p s) (fun r => ι (x + ∫ s in (0 : ℝ)..r, p s)) := by
  have hpi := intervalIntegrable_of_memLp ht hp
  have hc := continuousOn_primitive_add ht hpi x
  refine ⟨memLp_of_continuousOn hc, ι.continuous.comp_continuousOn hc, ae_of_all _ fun _ => rfl,
    fun τ hτ => ?_⟩
  have e : ∀ r, regularSource ι A p r + A r x - A r (x + ∫ s in (0 : ℝ)..r, p s) =
      (adjoint ι ∘L ι) (p r) := fun r => by
    rw [regularSource, map_add, comp_apply]; abel
  simp only [e]
  rw [(adjoint ι ∘L ι).intervalIntegral_comp_comm
    (intervalIntegrable_of_memLp hτ.1 (memLp_sub hp le_rfl hτ.2)), map_add, map_add, comp_apply]

/-- Every datum has solvable data nearby. -/
lemma exists_solvable_near (h : CoerciveFamily ι t A M α ω) (hd : DenseRange ι)
    (hι : Function.Injective ι) (ht : 0 ≤ t) (y₀ : H) {F : ℝ → V}
    (hF : MemLp F 2 (volume.restrict (Icc 0 t))) {ε : ℝ} (hε : 0 < ε) :
    ∃ (y₀' : H) (F' u : ℝ → V) (y : ℝ → H) (hF' : MemLp F' 2 (volume.restrict (Icc 0 t))),
      IsWeakSolution ι t A y₀' F' u y ∧ ‖y₀ - y₀'‖ < ε ∧ ‖hF.toLp F - hF'.toLp F'‖ < ε := by
  obtain ⟨x, hx⟩ := hd.exists_dist_lt y₀ hε
  have hAx : MemLp (fun r => A r x) 2 (volume.restrict (Icc 0 t)) := h.memLp_apply (memLp_const x)
  obtain ⟨p, hp, hlt⟩ := exists_regularSource_near h hd hι ht (hF.sub hAx) hε
  refine ⟨ι x, _, _, _, (memLp_regularSource h ht hp).add hAx, isWeakSolution_regular ht hp x,
    by rwa [dist_eq_norm] at hx, ?_⟩
  rw [MemLp.toLp_sub hF hAx] at hlt
  rwa [MemLp.toLp_add (memLp_regularSource h ht hp) hAx, add_comm, ← sub_sub]

/-- Limits of weak solutions are weak solutions. -/
lemma isWeakSolution_of_tendsto (h : CoerciveFamily ι t A M α ω) {y₀ : H} {F u : ℝ → V} {y : ℝ → H}
    (hF : MemLp F 2 (volume.restrict (Icc 0 t))) (hu : MemLp u 2 (volume.restrict (Icc 0 t)))
    {y₀n : ℕ → H} {Fn un : ℕ → ℝ → V} {yn : ℕ → ℝ → H}
    (hFn : ∀ n, MemLp (Fn n) 2 (volume.restrict (Icc 0 t)))
    (s : ∀ n, IsWeakSolution ι t A (y₀n n) (Fn n) (un n) (yn n))
    (h0 : Tendsto y₀n atTop (𝓝 y₀))
    (h1 : Tendsto (fun n => (hFn n).toLp (Fn n)) atTop (𝓝 (hF.toLp F)))
    (h2 : Tendsto (fun n => (s n).memLp.toLp (un n)) atTop (𝓝 (hu.toLp u)))
    (h3 : TendstoUniformlyOn yn y atTop (Icc 0 t)) :
    IsWeakSolution ι t A y₀ F u y where
  memLp := hu
  cont := h3.continuousOn (Frequently.of_forall fun n => (s n).cont)
  compat := by
    obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp h2).exists_seq_tendsto_ae
    have h4 : ∀ᵐ r ∂(volume.restrict (Icc 0 t)), ∀ n, ((s n).memLp.toLp (un n)) r = un n r :=
      ae_all_iff.mpr fun n => (s n).memLp.coeFn_toLp
    have h5 : ∀ᵐ r ∂(volume.restrict (Icc 0 t)), ∀ n, ι (un n r) = yn n r :=
      ae_all_iff.mpr fun n => (s n).compat
    filter_upwards [hae, h4, h5, hu.coeFn_toLp, ae_restrict_mem measurableSet_Icc]
      with r h6 h7 h8 h9 hr
    simp only [h7, h9] at h6
    have h10 := (ι.continuous.tendsto _).comp h6
    have h11 := (h3.tendsto_at hr).comp hns.tendsto_atTop
    refine tendsto_nhds_unique h10 (h11.congr fun n => ?_)
    exact (h8 (ns n)).symm
  eq := fun τ hτ => by
    have h4 := h1.sub (tendsto_apply h (fun n => (s n).memLp) hu h2)
    have h5 := tendsto_primitive h4 hτ
    have e : ∀ {g k : ℝ → V} (hg : MemLp g 2 (volume.restrict (Icc 0 t)))
        (hk : MemLp k 2 (volume.restrict (Icc 0 t))),
        ∫ r in (0 : ℝ)..τ, (hg.toLp g - hk.toLp k) r = ∫ r in (0 : ℝ)..τ, (g r - k r) := by
      intro g k hg hk
      refine intervalIntegral.integral_congr_ae (ae_uIoc_of_ae_Icc hτ.1 ?_)
      refine ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hτ.2) ?_
      filter_upwards [Lp.coeFn_sub (hg.toLp g) (hk.toLp k), hg.coeFn_toLp, hk.coeFn_toLp]
        with r h6 h7 h8
      rw [h6, Pi.sub_apply, h7, h8]
    simp only [e] at h5
    have h6 := (((adjoint ι).continuous.tendsto _).comp h0).add h5
    have h7 := ((adjoint ι).continuous.tendsto _).comp (h3.tendsto_at hτ)
    exact tendsto_nhds_unique h7 (h6.congr fun n => ((s n).eq τ hτ).symm)

/-- **Existence** of a weak solution. -/
theorem exists_isWeakSolution (h : CoerciveFamily ι t A M α ω) (hd : DenseRange ι)
    (hι : Function.Injective ι) (ht : 0 ≤ t) (y₀ : H) {F : ℝ → V}
    (hF : MemLp F 2 (volume.restrict (Icc 0 t))) :
    ∃ (u : ℝ → V) (y : ℝ → H), IsWeakSolution ι t A y₀ F u y := by
  have hε : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  choose y₀n Fn un yn hFn s h1 h2 using fun n => exists_solvable_near h hd hι ht y₀ hF (hε n)
  obtain ⟨c, hc, hest⟩ := exists_linear_estimate h hd hι ht
  have hε0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hanti : ∀ {n N : ℕ}, N ≤ n → 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := fun hn =>
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
  have hdata : ∀ n m N : ℕ, N ≤ n → N ≤ m →
      c * (‖y₀n n - y₀n m‖ + ‖((hFn n).sub (hFn m)).toLp _‖) ≤ c * (4 * (1 / ((N : ℝ) + 1))) := by
    intro n m N hn hm
    refine mul_le_mul_of_nonneg_left ?_ hc
    have e1 : y₀n n - y₀n m = (y₀ - y₀n m) - (y₀ - y₀n n) := by abel
    have e2 : ((hFn n).sub (hFn m)).toLp _ =
        (hF.toLp F - (hFn m).toLp _) - (hF.toLp F - (hFn n).toLp _) := by
      rw [MemLp.toLp_sub (hFn n) (hFn m)]; abel
    have a1 := norm_sub_le (y₀ - y₀n m) (y₀ - y₀n n)
    have a2 := norm_sub_le (hF.toLp F - (hFn m).toLp _) (hF.toLp F - (hFn n).toLp _)
    rw [e1, e2]
    linarith [h1 n, h1 m, h2 n, h2 m, hanti hn, hanti hm]
  have hb0 : Tendsto (fun N : ℕ => c * (4 * (1 / ((N : ℝ) + 1)))) atTop (𝓝 0) := by
    simpa using (hε0.const_mul 4).const_mul c
  have hdiff := fun n m => hest _ _ _ _ ((hFn n).sub (hFn m)) ((s n).sub (s m) h (hFn n) (hFn m))
  -- the limit in `L²(0, t; V)`
  have hcu : CauchySeq fun n => (s n).memLp.toLp (un n) := by
    refine cauchySeq_of_le_tendsto_0 _ (fun n m N hn hm => ?_) hb0
    rw [dist_eq_norm, ← MemLp.toLp_sub]
    exact (hdiff n m).2.trans (hdata n m N hn hm)
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hcu
  -- the limit in `H`, uniform in time
  have hyd : ∀ τ ∈ Icc (0 : ℝ) t, ∀ n m N : ℕ, N ≤ n → N ≤ m →
      dist (yn n τ) (yn m τ) ≤ c * (4 * (1 / ((N : ℝ) + 1))) := fun τ hτ n m N hn hm => by
    rw [dist_eq_norm]
    exact ((hdiff n m).1 τ hτ).trans (hdata n m N hn hm)
  have hex : ∀ τ ∈ Icc (0 : ℝ) t, ∃ l : H, Tendsto (fun n => yn n τ) atTop (𝓝 l) := fun τ hτ =>
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0 _ (hyd τ hτ) hb0)
  choose! y hy using hex
  have hunif : TendstoUniformlyOn yn y atTop (Icc 0 t) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε'
    filter_upwards [hb0.eventually_lt_const hε'] with n hn τ hτ
    refine lt_of_le_of_lt ?_ hn
    rw [dist_comm]
    refine le_of_tendsto (tendsto_const_nhds.dist (hy τ hτ)) ?_
    filter_upwards [eventually_ge_atTop n] with m hm using hyd τ hτ n m n le_rfl hm
  have h0 : Tendsto y₀n atTop (𝓝 y₀) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => by rw [norm_sub_rev]; exact (h1 n).le) hε0
  have hF0 : Tendsto (fun n => (hFn n).toLp (Fn n)) atTop (𝓝 (hF.toLp F)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => by rw [norm_sub_rev]; exact (h2 n).le) hε0
  refine ⟨u, y, isWeakSolution_of_tendsto h hF (Lp.memLp u) hFn s h0 hF0 ?_ hunif⟩
  rwa [Lp.toLp_coeFn]

end HardSphereFluctuations.Proofs.LionsTheorem
