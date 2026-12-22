-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

@[expose] public section

/-!
# Product rule for a weak equation along a curve of tests

The weak equation `u(s₂) (P w) - u(s₁) (P w) = ∫ l_r(w) dr` holds for the members `w = w(s)` of a curve
in `V₁`. The curve is continuous in `V₁`, and its image under `P : V₁ → V₀` is continuously
differentiable in `V₀`. Then `u(s) (P w(s))` has the derivative `l_s(w(s)) + u_s(∂_s P w(s))`.
-/

namespace HardSphereFluctuations.Lemma62.FunctionSolutions.MovingTestsAux

open MeasureTheory Set Filter Topology

/-- A weakly measurable functional applied to a measurable curve is measurable. -/
lemma aesm_apply {α : Type*} [MeasurableSpace α] {μ : Measure α} {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {l : α → StrongDual ℝ V}
    (hl : ∀ w : V, AEStronglyMeasurable (fun r => l r w) μ) {w : α → V}
    (hw : AEStronglyMeasurable w μ) : AEStronglyMeasurable (fun r => l r (w r)) μ := by
  obtain ⟨w₀, hw₀, he⟩ := hw
  have hs : ∀ s : SimpleFunc α V, AEStronglyMeasurable (fun r => l r (s r)) μ := by
    intro s
    have e : (fun r => l r (s r)) =
        fun r => ∑ y ∈ s.range, (s ⁻¹' {y}).indicator (fun r => l r y) r := by
      funext r
      rw [Finset.sum_eq_single (s r)]
      · rw [indicator_of_mem (by simp)]
      · intro y _ hy
        exact indicator_of_notMem (fun h => hy (by simpa using h.symm)) _
      · intro h
        exact absurd (SimpleFunc.mem_range_self s r) h
    rw [e]
    exact Finset.aestronglyMeasurable_fun_sum _ fun y _ => (hl y).indicator (s.measurableSet_fiber y)
  have h0 : AEStronglyMeasurable (fun r => l r (w₀ r)) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => hs (hw₀.approx n))
      (ae_of_all _ fun r => ((l r).continuous.tendsto _).comp (hw₀.tendsto_approx r))
  exact h0.congr (he.mono fun r hr => congrArg (l r) hr.symm)

/-- A local bound of the increments is global. -/
lemma chain_bound {Ψ μ : ℝ → ℝ} {a b δ : ℝ} (hδ : 0 < δ)
    (h : ∀ s₁ s₂, a ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ b → s₂ - s₁ ≤ δ → |Ψ s₂ - Ψ s₁| ≤ μ s₂ - μ s₁)
    (hab : a ≤ b) : |Ψ b - Ψ a| ≤ μ b - μ a := by
  have key : ∀ (n : ℕ) (s : ℝ), a ≤ s → s ≤ b → s - a ≤ n * δ → |Ψ s - Ψ a| ≤ μ s - μ a := by
    intro n
    induction n with
    | zero =>
      intro s h1 _ h3
      have e : s = a := by
        have : s - a ≤ 0 := by simpa using h3
        linarith
      simp [e]
    | succ n ih =>
      intro s h1 h2 h3
      push_cast at h3
      have h4 : a ≤ max a (s - δ) := le_max_left _ _
      have h5 : max a (s - δ) ≤ s := max_le h1 (by linarith)
      have h6 : max a (s - δ) - a ≤ n * δ := by
        have h0 : (0 : ℝ) ≤ n * δ := by positivity
        have : max a (s - δ) ≤ a + n * δ := max_le (by linarith) (by linarith)
        linarith
      have h7 := ih _ h4 (h5.trans h2) h6
      have h8 := h _ s h4 h5 h2 (by linarith [le_max_right a (s - δ)])
      calc |Ψ s - Ψ a| = |(Ψ s - Ψ (max a (s - δ))) + (Ψ (max a (s - δ)) - Ψ a)| := by
            congr 1; ring
        _ ≤ _ := abs_add_le _ _
        _ ≤ μ s - μ a := by linarith
  obtain ⟨n, hn⟩ := exists_nat_ge ((b - a) / δ)
  exact key n b hab le_rfl ((div_le_iff₀ hδ).mp hn)

section rule

variable {V₀ V₁ : Type*} [NormedAddCommGroup V₀] [NormedSpace ℝ V₀] [NormedAddCommGroup V₁]
  [NormedSpace ℝ V₁] (P : V₁ →L[ℝ] V₀)

/-- The functional along the curve is integrable. -/
lemma integrableOn_apply {a b : ℝ} {l : ℝ → StrongDual ℝ V₁} {m : ℝ → ℝ}
    (hl : ∀ w : V₁, AEStronglyMeasurable (fun r => l r w) (volume.restrict (Icc a b)))
    (hm : IntegrableOn m (Icc a b)) (hlm : ∀ᵐ r ∂(volume.restrict (Icc a b)), ‖l r‖ ≤ m r)
    {w : ℝ → V₁} (hw : ContinuousOn w (Icc a b)) :
    IntegrableOn (fun r => l r (w r)) (Icc a b) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  refine Integrable.mono' (hm.mul_const C)
    (aesm_apply hl (hw.aestronglyMeasurable measurableSet_Icc)) ?_
  filter_upwards [hlm, ae_restrict_mem measurableSet_Icc] with r h1 h2
  exact ((l r).le_opNorm _).trans
    (mul_le_mul h1 (hC r h2) (norm_nonneg _) ((norm_nonneg _).trans h1))

/-- The weak equation passes to limits of tests. -/
lemma static_limit {s₁ s₂ : ℝ} {f₁ f₂ : StrongDual ℝ V₀} {l : ℝ → StrongDual ℝ V₁} {m : ℝ → ℝ}
    (hl : ∀ w : V₁, AEStronglyMeasurable (fun r => l r w) (volume.restrict (Icc s₁ s₂)))
    (hm : IntegrableOn m (Icc s₁ s₂)) (hlm : ∀ᵐ r ∂(volume.restrict (Icc s₁ s₂)), ‖l r‖ ≤ m r)
    {w : ℕ → V₁} {w₀ : V₁} (hw : Tendsto w atTop (𝓝 w₀))
    (h : ∀ n, f₂ (P (w n)) - f₁ (P (w n)) = ∫ r in Icc s₁ s₂, l r (w n)) :
    f₂ (P w₀) - f₁ (P w₀) = ∫ r in Icc s₁ s₂, l r w₀ := by
  have hint : ∀ v : V₁, IntegrableOn (fun r => l r v) (Icc s₁ s₂) := fun v =>
    integrableOn_apply hl hm hlm continuousOn_const
  have hR : Tendsto (fun n => ∫ r in Icc s₁ s₂, l r (w n)) atTop (𝓝 (∫ r in Icc s₁ s₂, l r w₀)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto (fun n => (∫ r in Icc s₁ s₂, m r) * ‖w n - w₀‖) atTop (𝓝 0) := by
      have := (tendsto_iff_norm_sub_tendsto_zero.mp hw).const_mul (∫ r in Icc s₁ s₂, m r)
      rwa [mul_zero] at this
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h0
    rw [← integral_sub (hint _) (hint _), ← integral_mul_const]
    refine norm_integral_le_of_norm_le (hm.mul_const _) (hlm.mono fun r hr => ?_)
    rw [← (l r).map_sub]
    exact ((l r).le_opNorm _).trans (mul_le_mul_of_nonneg_right hr (norm_nonneg _))
  have hP := (P.continuous.tendsto w₀).comp hw
  have hL : Tendsto (fun n => f₂ (P (w n)) - f₁ (P (w n))) atTop (𝓝 (f₂ (P w₀) - f₁ (P w₀))) :=
    ((f₂.continuous.tendsto _).comp hP).sub ((f₁.continuous.tendsto _).comp hP)
  exact tendsto_nhds_unique (hL.congr h) hR

/-- The increment of `u(s) (P w(s))` on a short interval. -/
lemma increment_bound {s₁ s₂ ε C : ℝ} (h12 : s₁ ≤ s₂) {u : ℝ → StrongDual ℝ V₀}
    {l : ℝ → StrongDual ℝ V₁} {m : ℝ → ℝ} (hu : ContinuousOn u (Icc s₁ s₂))
    (hl : ∀ w : V₁, AEStronglyMeasurable (fun r => l r w) (volume.restrict (Icc s₁ s₂)))
    (hm : IntegrableOn m (Icc s₁ s₂)) (hlm : ∀ᵐ r ∂(volume.restrict (Icc s₁ s₂)), ‖l r‖ ≤ m r)
    {w : ℝ → V₁} {w' : ℝ → V₀} (hwc : ContinuousOn w (Icc s₁ s₂))
    (hw : ∀ r ∈ Icc s₁ s₂, HasDerivWithinAt (fun r => P (w r)) (w' r) (Icc s₁ s₂) r)
    (hw' : ContinuousOn w' (Icc s₁ s₂)) (hC : ∀ r ∈ Icc s₁ s₂, ‖w' r‖ ≤ C)
    (hweak : u s₂ (P (w s₂)) - u s₁ (P (w s₂)) = ∫ r in Icc s₁ s₂, l r (w s₂))
    (hεw : ∀ r ∈ Icc s₁ s₂, ‖w s₂ - w r‖ ≤ ε) (hεu : ∀ r ∈ Icc s₁ s₂, ‖u s₁ - u r‖ ≤ ε) :
    |u s₂ (P (w s₂)) - u s₁ (P (w s₁)) - ∫ r in Icc s₁ s₂, (l r (w r) + u r (w' r))| ≤
      ∫ r in Icc s₁ s₂, ε * (m r + C) := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans (hεw s₁ (left_mem_Icc.mpr h12))
  have i1 : IntegrableOn (fun r => l r (w s₂)) (Icc s₁ s₂) :=
    integrableOn_apply hl hm hlm continuousOn_const
  have i2 : IntegrableOn (fun r => l r (w r)) (Icc s₁ s₂) := integrableOn_apply hl hm hlm hwc
  have c3 : ContinuousOn (fun r => u s₁ (w' r)) (Icc s₁ s₂) := (u s₁).continuous.comp_continuousOn hw'
  have i3 : IntegrableOn (fun r => u s₁ (w' r)) (Icc s₁ s₂) := c3.integrableOn_Icc
  have i4 : IntegrableOn (fun r => u r (w' r)) (Icc s₁ s₂) := (hu.clm_apply hw').integrableOn_Icc
  have hPw : ContinuousOn (fun r => u s₁ (P (w r))) (Icc s₁ s₂) :=
    (u s₁).continuous.comp_continuousOn (P.continuous.comp_continuousOn hwc)
  have hftc : ∫ r in Icc s₁ s₂, u s₁ (w' r) = u s₁ (P (w s₂)) - u s₁ (P (w s₁)) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h12]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h12 hPw (fun r hr => ?_) ?_
    · have h1 := (hw r (Ioo_subset_Icc_self hr)).hasDerivAt (Icc_mem_nhds hr.1 hr.2)
      exact (u s₁).hasFDerivAt.comp_hasDerivAt r h1
    · exact (intervalIntegrable_iff_integrableOn_Icc_of_le h12).mpr i3
  have e : u s₂ (P (w s₂)) - u s₁ (P (w s₁)) - ∫ r in Icc s₁ s₂, (l r (w r) + u r (w' r)) =
      ∫ r in Icc s₁ s₂, (l r (w s₂ - w r) + (u s₁ - u r) (w' r)) := by
    have e1 : ∀ r, l r (w s₂ - w r) + (u s₁ - u r) (w' r) =
        (l r (w s₂) + u s₁ (w' r)) - (l r (w r) + u r (w' r)) := fun r => by
      rw [(l r).map_sub, sub_apply]; ring
    have i13 : IntegrableOn (fun r => l r (w s₂) + u s₁ (w' r)) (Icc s₁ s₂) := i1.add i3
    have i24 : IntegrableOn (fun r => l r (w r) + u r (w' r)) (Icc s₁ s₂) := i2.add i4
    simp only [e1]
    rw [integral_sub i13 i24, integral_add i1 i3, hftc, ← hweak]
    ring
  rw [e, ← Real.norm_eq_abs]
  have i5 : IntegrableOn (fun r => ε * (m r + C)) (Icc s₁ s₂) :=
    (hm.add (integrable_const C)).const_mul ε
  refine norm_integral_le_of_norm_le i5 ?_
  filter_upwards [hlm, ae_restrict_mem measurableSet_Icc] with r h1 h2
  have h3 : ‖l r (w s₂ - w r)‖ ≤ m r * ε := ((l r).le_opNorm _).trans
    (mul_le_mul h1 (hεw r h2) (norm_nonneg _) ((norm_nonneg _).trans h1))
  have h4 : ‖(u s₁ - u r) (w' r)‖ ≤ ε * C := ((u s₁ - u r).le_opNorm _).trans
    (mul_le_mul (hεu r h2) (hC r h2) (norm_nonneg _) hε)
  exact (norm_add_le _ _).trans (by linarith)

/-- Product rule along a curve of tests that is continuous in `V₁` and continuously differentiable
in `V₀`. -/
theorem product_rule_pair {a b : ℝ} (hab : a ≤ b) {u : ℝ → StrongDual ℝ V₀} {l : ℝ → StrongDual ℝ V₁}
    {m : ℝ → ℝ} (hu : ContinuousOn u (Icc a b))
    (hl : ∀ w : V₁, AEStronglyMeasurable (fun r => l r w) (volume.restrict (Icc a b)))
    (hm : IntegrableOn m (Icc a b)) (hlm : ∀ᵐ r ∂(volume.restrict (Icc a b)), ‖l r‖ ≤ m r)
    {w : ℝ → V₁} {w' : ℝ → V₀} (hwc : ContinuousOn w (Icc a b))
    (hw : ∀ r ∈ Icc a b, HasDerivWithinAt (fun r => P (w r)) (w' r) (Icc a b) r)
    (hw' : ContinuousOn w' (Icc a b))
    (hweak : ∀ s ∈ Icc a b, ∀ s₁ s₂ : ℝ, a ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ b →
      u s₂ (P (w s)) - u s₁ (P (w s)) = ∫ r in Icc s₁ s₂, l r (w s)) :
    IntegrableOn (fun r => l r (w r) + u r (w' r)) (Icc a b) ∧
      u b (P (w b)) - u a (P (w a)) = ∫ r in Icc a b, (l r (w r) + u r (w' r)) := by
  have hint : IntegrableOn (fun r => l r (w r) + u r (w' r)) (Icc a b) :=
    (integrableOn_apply hl hm hlm hwc).add (hu.clm_apply hw').integrableOn_Icc
  refine ⟨hint, ?_⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hw'
  have hmC : IntegrableOn (fun r => m r + C) (Icc a b) := hm.add (integrable_const C)
  have ii : ∀ {k : ℝ → ℝ}, IntegrableOn k (Icc a b) → ∀ s ∈ Icc a b,
      IntervalIntegrable k volume a s := fun hk s hs =>
    (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr (hk.mono_set (Icc_subset_Icc_right hs.2))
  have hadd : ∀ {k : ℝ → ℝ}, IntegrableOn k (Icc a b) → ∀ s₁ s₂, a ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ b →
      (∫ r in a..s₂, k r) - ∫ r in a..s₁, k r = ∫ r in Icc s₁ s₂, k r := by
    intro k hk s₁ s₂ h1 h2 h3
    rw [intervalIntegral.integral_interval_sub_left (ii hk s₂ ⟨h1.trans h2, h3⟩)
      (ii hk s₁ ⟨h1, h2.trans h3⟩), intervalIntegral.integral_of_le h2, integral_Icc_eq_integral_Ioc]
  set k : ℝ → ℝ := fun r => l r (w r) + u r (w' r) with hk
  set Ψ : ℝ → ℝ := fun s => u s (P (w s)) - ∫ r in a..s, k r with hΨ
  have hsmall : ∀ ε : ℝ, 0 < ε → |Ψ b - Ψ a| ≤ ε * ∫ r in Icc a b, (m r + C) := by
    intro ε hε
    obtain ⟨δ₁, hδ₁, h1⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hwc) ε hε
    obtain ⟨δ₂, hδ₂, h2⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hu) ε hε
    have hδ : 0 < min δ₁ δ₂ / 2 := by positivity
    have hεm : IntegrableOn (fun r => ε * (m r + C)) (Icc a b) := hmC.const_mul ε
    have hc := chain_bound (Ψ := Ψ) (μ := fun s => ∫ r in a..s, ε * (m r + C)) hδ
      (fun s₁ s₂ hs1 hs2 hs3 hs4 => ?_) hab
    · rw [hadd hεm a b le_rfl hab le_rfl, integral_const_mul] at hc
      exact hc
    · have hsub : Icc s₁ s₂ ⊆ Icc a b := Icc_subset_Icc hs1 hs3
      have m1 : s₁ ∈ Icc a b := ⟨hs1, hs2.trans hs3⟩
      have m2 : s₂ ∈ Icc a b := ⟨hs1.trans hs2, hs3⟩
      have hd : ∀ r ∈ Icc s₁ s₂, |s₂ - r| < min δ₁ δ₂ ∧ |s₁ - r| < min δ₁ δ₂ := fun r hr => by
        have hp : 0 < min δ₁ δ₂ := by positivity
        constructor <;> rw [abs_lt] <;> constructor <;> linarith [hr.1, hr.2]
      have hb := increment_bound P (ε := ε) (C := C) hs2 (hu.mono hsub)
        (fun v => (hl v).mono_set hsub) (hm.mono_set hsub) (ae_restrict_of_ae_restrict_of_subset hsub hlm)
        (hwc.mono hsub) (fun r hr => (hw r (hsub hr)).mono hsub) (hw'.mono hsub)
        (fun r hr => hC r (hsub hr)) (hweak s₂ m2 s₁ s₂ hs1 hs2 hs3)
        (fun r hr => by
          rw [← dist_eq_norm]
          exact (h1 s₂ m2 r (hsub hr) ((hd r hr).1.trans_le (min_le_left _ _))).le)
        (fun r hr => by
          rw [← dist_eq_norm]
          exact (h2 s₁ m1 r (hsub hr) ((hd r hr).2.trans_le (min_le_right _ _))).le)
      rw [hadd hεm s₁ s₂ hs1 hs2 hs3]
      refine le_trans (le_of_eq ?_) hb
      rw [← hadd hint s₁ s₂ hs1 hs2 hs3]
      congr 1
      simp only [hΨ]
      ring
  have h0 : |Ψ b - Ψ a| ≤ 0 := by
    refine le_of_forall_pos_le_add fun η hη => ?_
    set K := ∫ r in Icc a b, (m r + C)
    have hK : 0 < |K| + 1 := by positivity
    refine (hsmall (η / (|K| + 1)) (by positivity)).trans ?_
    rw [zero_add, div_mul_eq_mul_div, div_le_iff₀ hK]
    exact mul_le_mul_of_nonneg_left (by linarith [le_abs_self K]) hη.le
  have h3 := abs_nonpos_iff.mp h0
  simp only [hΨ, intervalIntegral.integral_same, sub_zero] at h3
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  linarith

end rule

end HardSphereFluctuations.Lemma62.FunctionSolutions.MovingTestsAux
