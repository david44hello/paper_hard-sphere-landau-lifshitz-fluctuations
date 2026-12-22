-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.MovingTests
public import HardSphereFluctuations.Lemma62.WeakToFormQ.Slice
import HardSphereFluctuations.Lemma62.AdjointQProjection_Dense
import HardSphereFluctuations.Lemma62.AdjointQProjection_Pair
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic

@[expose] public section

/-!
# Energy solutions are curve solutions: the projected equation

This is the direction used for uniqueness: an energy solution, given as a function with the
distributional equation, satisfies the weak equation of `Q h` in `H_ϖ`. The distributional equation is
tested with `ϖ (1 - P*) w` in the translating frame, first for `w` of class `C¹` with compact support and
then for all `w` by density.
-/

namespace HardSphereFluctuations.Lemma62.FunctionSolutions

open scoped BigOperators ENNReal
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Spaces
open HardSphereFluctuations.Lemma62.Operators HardSphereFluctuations.Lemma62.EnergySpaces
open HardSphereFluctuations.Lemma62.SolutionAndVariance HardSphereFluctuations.Lemma62.CompletedTools

namespace WeakToFormQAux

open HardSphereFluctuations.Lemma62.QProjection

/-- A smooth cut-off in time that is `1` near `[0, t]`. -/
lemma exists_time_cutoff {t : ℝ} (ht : 0 < t) : ∃ χ : ℝ → ℝ, ContDiff ℝ 1 χ ∧ HasCompactSupport χ ∧
    ∀ s ∈ Set.Icc (0 : ℝ) t, ∀ᶠ r in 𝓝 s, χ r = 1 := by
  let b : ContDiffBump (0 : ℝ) := ⟨t + 1, t + 2, by linarith, by linarith⟩
  refine ⟨b, b.contDiff, b.hasCompactSupport, fun s hs => ?_⟩
  filter_upwards [Metric.ball_mem_nhds s one_pos] with r hr
  refine b.one_of_mem_closedBall ?_
  rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
  change |r| ≤ t + 1
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hr
  rw [abs_le]
  constructor <;> linarith [hr.1, hr.2, hs.1, hs.2]

/-- Reversal of time in an integral over an interval. -/
lemma integral_reverse (t τ₁ τ₂ : ℝ) (B : ℝ → ℝ) :
    ∫ s in Set.Icc (t - τ₂) (t - τ₁), B s = ∫ r in Set.Icc τ₁ τ₂, B (t - r) := by
  have h := (Measure.measurePreserving_sub_left (volume : Measure ℝ) t).setIntegral_preimage_emb
    (MeasurableEquiv.subLeft t).measurableEmbedding B (Set.Icc (t - τ₂) (t - τ₁))
  rw [Set.preimage_const_sub_Icc, sub_sub_cancel, sub_sub_cancel] at h
  exact h.symm

/-- The boundary term of the projected equation. -/
lemma boundary_term {κ τ : ℝ} (f : SmoothCore) (q : Hvarpi) :
    inner ℝ q (ι0_varpi (cl (coreShift (-τ / κ) f))) =
      inner ℝ (shL continuous_halfMaxwellian (τ / κ) q) (ι0_varpi (cl f)) := by
  rw [cl_shift, ι0_sh, shL_inner, neg_div]

section forms
variable {G κ t δ : ℝ} {g : ℝ → Vec3 → Vec3 → ℝ} (hG0 : ∀ τ, GB G (g (clampT t (t - τ))))

/-- Integrability in time of the projected form along the test. -/
lemma integrable_form (hκ : 0 < κ) (hgc : Continuous fun p : ℝ × Vec3 × Vec3 => g p.1 p.2.1 p.2.2)
    {dq : ℝ → Vvarpi} (hdq : MemLp dq 2 (timeVol t)) (w : Vvarpi) :
    IntegrableOn (fun r => form2 κ (hG0 r) (dq r) (shL continuous_freq_mul_halfMaxwellian (-r / κ) w))
      (Set.Icc (0 : ℝ) t) volume := by
  have hcV := continuous_freq_mul_halfMaxwellian
  have hsc : SecondCountableTopology Vvarpi := secondCountable_HW _ hcV
  have hCb := Cb_nn
  have hCs := Cs_nn
  have hCL := CL_nn
  have hG := (hG0 0).nn
  have h1 : MemLp (fun r => shL hcV (r / κ) (dq r)) 2 (timeVol t) :=
    memLp_shL hcV (by fun_prop) hdq
  have h2 := intOn_form (fun r => aP κ (hG0 r) (-r / κ)) (M := (κ ^ 2)⁻¹ * CL + κ⁻¹ * (Cb * G * Cs))
    (fun u w => meas_form2 κ hG0 (measurable_clamped t hgc) u w) (by positivity)
    (fun τ _ u w => by rw [mul_assoc]; exact aP_le hκ (hG0 τ) (-τ / κ) u w) h1
    (w := fun _ => w) aestronglyMeasurable_const (fun _ => le_rfl)
  refine h2.congr (ae_of_all _ fun r => ?_)
  simp only
  rw [aP_apply, neg_div, shL_neg_cancel]

/-- The functional on the right side of the projected equation. -/
noncomputable def rhsFn (κ δ : ℝ) (y : HM1) (ξ : VvarpiDual) (c : ℝ) : Vvarpi →L[ℝ] ℝ :=
  Real.sqrt δ • (κ⁻¹ • (innerSL ℝ (commL y)).comp
      ((shL continuous_halfMaxwellian c).comp ι0_varpi) +
    κ⁻¹ • (dualPairVvarpi ξ).comp (shL continuous_freq_mul_halfMaxwellian c))

lemma rhsFn_apply (κ δ : ℝ) (y : HM1) (ξ : VvarpiDual) (c : ℝ) (w : Vvarpi) :
    rhsFn κ δ y ξ c w = Real.sqrt δ *
      (κ⁻¹ * inner ℝ (commL y) (shL continuous_halfMaxwellian c (ι0_varpi w)) +
        κ⁻¹ * dualPairVvarpi ξ (shL continuous_freq_mul_halfMaxwellian c w)) := rfl

lemma rhsFn_le (hκ : 0 < κ) (y : HM1) (ξ : VvarpiDual) (c : ℝ) (w : Vvarpi) :
    |rhsFn κ δ y ξ c w| ≤
      Real.sqrt δ * κ⁻¹ * (‖commL y‖ * ‖ι0_varpi‖ + ‖ξ‖) * ‖w‖ := by
  have hk : 0 < κ⁻¹ := inv_pos.mpr hκ
  have h1 : |inner ℝ (commL y) (shL continuous_halfMaxwellian c (ι0_varpi w))| ≤
      ‖commL y‖ * (‖ι0_varpi‖ * ‖w‖) := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [shL_norm]
    exact mul_le_mul_of_nonneg_left (ι0_varpi.le_opNorm w) (norm_nonneg _)
  have h2 : |dualPairVvarpi ξ (shL continuous_freq_mul_halfMaxwellian c w)| ≤ ‖ξ‖ * ‖w‖ := by
    have h3 := dualPairHW_le halfMaxwellian continuous_halfMaxwellian halfMaxwellian_pos ξ
      (shL continuous_freq_mul_halfMaxwellian c w)
    rwa [shL_norm] at h3
  rw [rhsFn_apply, ← mul_add, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg δ), abs_of_pos hk]
  calc Real.sqrt δ * (κ⁻¹ * |_|)
      ≤ Real.sqrt δ * (κ⁻¹ * (‖commL y‖ * (‖ι0_varpi‖ * ‖w‖) + ‖ξ‖ * ‖w‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          ((abs_add_le _ _).trans (add_le_add h1 h2)) hk.le) (Real.sqrt_nonneg δ)
    _ = _ := by ring

lemma aesm_bilin {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {μ : Measure ℝ} (B : E →L[ℝ] E' →L[ℝ] ℝ) {u : ℝ → E} {w : ℝ → E'}
    (hu : AEStronglyMeasurable u μ) (hw : AEStronglyMeasurable w μ) :
    AEStronglyMeasurable (fun r => B (u r) (w r)) μ :=
  B.continuous₂.comp_aestronglyMeasurable (hu.prodMk hw)

lemma aesm_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {μ : Measure ℝ}
    {u w : ℝ → H} (hu : AEStronglyMeasurable u μ) (hw : AEStronglyMeasurable w μ) :
    AEStronglyMeasurable (fun r => (inner ℝ (u r) (w r) : ℝ)) μ := hu.inner hw

/-- Measurability in time of the right side. -/
lemma aesm_rhs {hM : ℝ → HM1} (hcM : ContinuousOn hM (Set.Icc (0 : ℝ) t))
    (ξ : Lp VvarpiDual 2 (timeVol t)) (w : Vvarpi) :
    AEStronglyMeasurable (fun r => rhsFn κ δ (hM r) ((ξ : ℝ → VvarpiDual) r) (-r / κ) w)
      (timeVol t) := by
  have m1 : AEStronglyMeasurable (fun r => commL (hM r)) (timeVol t) :=
    (commL.continuous.comp_continuousOn hcM).aestronglyMeasurable measurableSet_Icc
  have m2 := aesm_inner m1 (((shL_continuous continuous_halfMaxwellian (ι0_varpi w)).comp
    (continuous_shearTime κ)).aestronglyMeasurable (μ := timeVol t))
  have m3 := aesm_bilin dualPairVvarpi (Lp.aestronglyMeasurable ξ)
    (((shL_continuous continuous_freq_mul_halfMaxwellian w).comp
      (continuous_shearTime κ)).aestronglyMeasurable (μ := timeVol t))
  exact ((m2.const_mul κ⁻¹).add (m3.const_mul κ⁻¹)).const_mul (Real.sqrt δ)

/-- Integrability in time of the right side, with a bound. -/
lemma integrable_rhsBound {hM : ℝ → HM1} (hcM : ContinuousOn hM (Set.Icc (0 : ℝ) t))
    (ξ : Lp VvarpiDual 2 (timeVol t)) :
    IntegrableOn (fun r => Real.sqrt δ * κ⁻¹ *
      (‖commL (hM r)‖ * ‖ι0_varpi‖ + ‖(ξ : ℝ → VvarpiDual) r‖)) (Set.Icc (0 : ℝ) t) volume := by
  have h1 : IntegrableOn (fun r => ‖commL (hM r)‖) (Set.Icc (0 : ℝ) t) volume :=
    (commL.continuous.comp_continuousOn hcM).norm.integrableOn_compact isCompact_Icc
  have h2 : IntegrableOn (fun r => ‖(ξ : ℝ → VvarpiDual) r‖) (Set.Icc (0 : ℝ) t) volume :=
    ((Lp.memLp ξ).integrable one_le_two).norm
  exact ((h1.mul_const _).add h2).const_mul _

lemma integrable_rhs (hκ : 0 < κ) {hM : ℝ → HM1} (hcM : ContinuousOn hM (Set.Icc (0 : ℝ) t))
    (ξ : Lp VvarpiDual 2 (timeVol t)) (w : Vvarpi) :
    IntegrableOn (fun r => rhsFn κ δ (hM r) ((ξ : ℝ → VvarpiDual) r) (-r / κ) w)
      (Set.Icc (0 : ℝ) t) volume :=
  ((integrable_rhsBound (κ := κ) (δ := δ) hcM ξ).mul_const ‖w‖).mono' (aesm_rhs hcM ξ w)
    (ae_of_all _ fun _ => rhsFn_le hκ _ _ _ w)

/-- The defect of the projected equation is a bounded functional of the test. -/
lemma exists_defectQ (hκ : 0 < κ) (hgc : Continuous fun p : ℝ × Vec3 × Vec3 => g p.1 p.2.1 p.2.2)
    {dq : ℝ → Vvarpi} (hdq : MemLp dq 2 (timeVol t)) {hM : ℝ → HM1}
    (hcM : ContinuousOn hM (Set.Icc (0 : ℝ) t)) (ξ : Lp VvarpiDual 2 (timeVol t)) (y₁ y₂ : Hvarpi)
    {τ₁ τ₂ : ℝ} (h1 : 0 ≤ τ₁) (h2 : τ₂ ≤ t) :
    ∃ Λ : Vvarpi →L[ℝ] ℝ, ∀ w, Λ w = inner ℝ y₂ (ι0_varpi w) - inner ℝ y₁ (ι0_varpi w) +
      (∫ r in Set.Icc τ₁ τ₂,
        form2 κ (hG0 r) (dq r) (shL continuous_freq_mul_halfMaxwellian (-r / κ) w)) -
      ∫ r in Set.Icc τ₁ τ₂, rhsFn κ δ (hM r) ((ξ : ℝ → VvarpiDual) r) (-r / κ) w := by
  have hsub : Set.Icc τ₁ τ₂ ⊆ Set.Icc (0 : ℝ) t := Set.Icc_subset_Icc h1 h2
  obtain ⟨A, hA⟩ := exists_int_fn (S := Set.Icc τ₁ τ₂)
    (fun r => (form2 κ (hG0 r) (dq r)).comp (shL continuous_freq_mul_halfMaxwellian (-r / κ)))
    (fun r => ((κ ^ 2)⁻¹ * CL + κ⁻¹ * (Cb * G * Cs)) * ‖dq r‖)
    (fun w => (integrable_form hG0 hκ hgc hdq w).mono_set hsub)
    (IntegrableOn.mono_set ((hdq.integrable one_le_two).norm.const_mul _) hsub)
    (ae_of_all _ fun r w => by
      have h3 := form2_le hκ (hG0 r) (dq r) (shL continuous_freq_mul_halfMaxwellian (-r / κ) w)
      rw [shL_norm] at h3
      rw [mul_assoc]
      exact h3)
  obtain ⟨B, hB⟩ := exists_int_fn (S := Set.Icc τ₁ τ₂)
    (fun r => rhsFn κ δ (hM r) ((ξ : ℝ → VvarpiDual) r) (-r / κ)) _
    (fun w => (integrable_rhs hκ hcM ξ w).mono_set hsub)
    ((integrable_rhsBound (κ := κ) (δ := δ) hcM ξ).mono_set hsub)
    (ae_of_all _ fun r w => rhsFn_le hκ _ _ _ w)
  refine ⟨((innerSL ℝ y₂).comp ι0_varpi - (innerSL ℝ y₁).comp ι0_varpi) + A - B, fun w => ?_⟩
  have h4 : (∫ r in Set.Icc τ₁ τ₂,
      form2 κ (hG0 r) (dq r) (shL continuous_freq_mul_halfMaxwellian (-r / κ) w)) = A w := (hA w).symm
  rw [h4, ← hB]
  rfl

end forms

/-- The projected equation for a test of class `C¹` with compact support. -/
lemma weakq_core {T G C_F κ t δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ) (ht : 0 < t) (htT : t ≤ T)
    {F g : ℝ → Vec3 → Vec3 → ℝ} (hBG : Assembly.IsTheorem41Background T G C_F κ F g)
    (hG0 : ∀ τ, GB G (g (clampT t (t - τ))))
    {d : AdjointDataSpace κ t δ} {f : Vec3 → Vec3 → ℝ} {R h : ℝ → Vec3 → Vec3 → ℝ}
    {hM : ℝ → HM1} {hq : ℝ → Hvarpi} {dM : ℝ → VM1} {dq : ℝ → Vvarpi}
    (hR : IsMeasurableOn t R) (hcost : adjointSourceCost κ t R < ⊤) (hd : RepresentsData f R d)
    (hh : IsEnergySolution κ t δ F f R h) (hr : RepresentsCurve t δ h hM hq dM dq)
    (hcM : ContinuousOn hM (Set.Icc (0 : ℝ) t)) (hdq : MemLp dq 2 (timeVol t))
    (k : SmoothCore) {τ₁ τ₂ : ℝ} (h1 : 0 ≤ τ₁) (h12 : τ₁ ≤ τ₂) (h2 : τ₂ ≤ t) :
    inner ℝ (shL continuous_halfMaxwellian (τ₂ / κ) (hq τ₂)) (ι0_varpi (cl k)) -
      inner ℝ (shL continuous_halfMaxwellian (τ₁ / κ) (hq τ₁)) (ι0_varpi (cl k)) +
      ∫ r in Set.Icc τ₁ τ₂,
        form2 κ (hG0 r) (dq r) (shL continuous_freq_mul_halfMaxwellian (-r / κ) (cl k)) =
      ∫ r in Set.Icc τ₁ τ₂, rhsFn κ δ (hM r) ((dataQV d : ℝ → VvarpiDual) r) (-r / κ) (cl k) := by
  have hs : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
  have hsub : Set.Icc τ₁ τ₂ ⊆ Set.Icc (0 : ℝ) t := Set.Icc_subset_Icc h1 h2
  obtain ⟨χ, hχ, hχc, hχ1⟩ := exists_time_cutoff ht
  have hGood := tst_good t κ k hχ hχc
  obtain ⟨C, hC⟩ := hGood.bounds
  have hrev : ∀ {τ}, τ ∈ Set.Icc (0 : ℝ) t → t - τ ∈ Set.Icc (0 : ℝ) t := fun hτ =>
    ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have hφ : ∀ τ ∈ Set.Icc (0 : ℝ) t, ∀ p : Vec3 × Vec3,
      tst χ t κ k ((t - τ, p.1), p.2) = stat (coreShift (-τ / κ) k) p := fun τ hτ p => by
    rw [tst_eq t κ k (hχ1 _ (hrev hτ)).self_of_nhds, sub_sub_cancel]
    rfl
  -- the boundary terms
  have hbd : ∀ τ ∈ Set.Icc (0 : ℝ) t, ∫ p : Vec3 × Vec3, h (t - τ) p.1 p.2 *
      tst χ t κ k ((t - τ, p.1), p.2) ∂phM =
      (Real.sqrt δ)⁻¹ * inner ℝ (shL continuous_halfMaxwellian (τ / κ) (hq τ)) (ι0_varpi (cl k)) :=
    fun τ hτ => by
      simp only [hφ τ hτ]
      rw [slice_value hδ _ (hM τ) (hq τ) (hr.repM τ hτ) (hr.repq τ hτ), boundary_term]
  -- the integrand
  have hin : ∀ᵐ r ∂(volume.restrict (Set.Icc τ₁ τ₂)),
      (∫ p : Vec3 × Vec3, h (t - r) p.1 p.2 *
          deriv (fun s => tst χ t κ k ((s, p.1), p.2)) (t - r) ∂phM) +
        κ⁻¹ * (∫ p : Vec3 × Vec3, h (t - r) p.1 p.2 *
          freeTransport (fun x v => tst χ t κ k ((t - r, x), v)) p.1 p.2 ∂phM) -
        (κ ^ 2)⁻¹ * (∫ p : Vec3 × Vec3, adjointCollision (F (t - r)) (h (t - r)) p.1 p.2 *
          tst χ t κ k ((t - r, p.1), p.2) ∂phM) -
        ∫ p : Vec3 × Vec3, R (t - r) p.1 p.2 * tst χ t κ k ((t - r, p.1), p.2) ∂phM =
      (Real.sqrt δ)⁻¹ *
          form2 κ (hG0 r) (dq r) (shL continuous_freq_mul_halfMaxwellian (-r / κ) (cl k)) -
        (Real.sqrt δ)⁻¹ * rhsFn κ δ (hM r) ((dataQV d : ℝ → VvarpiDual) r) (-r / κ) (cl k) := by
    have hle : volume.restrict (Set.Icc τ₁ τ₂) ≤ timeVol t := Measure.restrict_mono hsub le_rfl
    filter_upwards [ae_mono hle hr.repdq, ae_mono hle hd.sourceP, ae_mono hle hd.sourceV,
      ae_restrict_mem measurableSet_Icc] with r e1 e2 e3 hrm
    have hr0 := hsub hrm
    have hy := hr.repM r hr0
    have hF0 : ∀ x v, F (t - r) x v = unitMaxwellian v +
        κ * halfMaxwellian v * g (clampT t (t - r)) x v := fun x v => by
      rw [clampT_eq hr0]
      exact hBG.1 (t - r) ⟨(hrev hr0).1, (hrev hr0).2.trans htT⟩ x v
    have hsl := slice_rhs hκ hδ (hG0 r) hF0 (coreShift (-r / κ) k) (hM r) (hq r) (dq r)
      ((dataPR d : ℝ → HM1) r) ((dataQV d : ℝ → VvarpiDual) r) hy (hr.repq r hr0) e1 e2 e3
    have hI : Integrable (fun p : Vec3 × Vec3 => unitMaxwellian p.2 * h (t - r) p.1 p.2 ^ 2) phM :=
      (integrable_sq_rep continuous_unitMaxwellian unitMaxwellian_pos
        (c0 continuous_unitMaxwellian (hM r))).congr
        (hy.mono fun p hp => congrArg (fun z => unitMaxwellian p.2 * z ^ 2) hp)
    have hm : AEStronglyMeasurable (fun p : Vec3 × Vec3 => h (t - r) p.1 p.2) phM :=
      (measurable_rep (c0 continuous_unitMaxwellian (hM r))).aestronglyMeasurable.congr hy
    rw [transport_add hGood (t - r) hm hI κ]
    have ht1 : ∀ p : Vec3 × Vec3, deriv (fun s => tst χ t κ k ((s, p.1), p.2)) (t - r) +
        κ⁻¹ * freeTransport (fun x v => tst χ t κ k ((t - r, x), v)) p.1 p.2 =
        κ⁻¹ * (halfMaxwellian p.2 *
          ∑ i : Fin 5, mV' (coreShift (-r / κ) k) i 0 p * hb i p.2) := fun p => by
      have h3 := tst_transport t κ k hχ hχc (hχ1 _ (hrev hr0)) p.1 p.2
      rw [sub_sub_cancel] at h3
      exact h3
    simp only [ht1, hφ r hr0]
    rw [hsl, rhsFn_apply, inv_mul_cancel_left₀ hs.ne', cl_shift, ι0_sh]
  have key := weak_moving_test hκ hδ htT hBG hR hcost hh
    (φ := fun s x v => tst χ t κ k ((s, x), v)) hGood.contDiff_flat
    (hGood.supp.imp fun _ hρ s _ => hρ s)
    ⟨C, fun s _ x v => hC s x v⟩ (t - τ₂) (t - τ₁) (by linarith) (by linarith) (by linarith)
  rw [hbd τ₁ ⟨h1, h12.trans h2⟩, hbd τ₂ ⟨h1.trans h12, h2⟩, integral_reverse,
    integral_congr_ae hin, integral_sub
      (((integrable_form hG0 hκ hBG.2.2.2.1 hdq (cl k)).mono_set hsub).const_mul _)
      (((integrable_rhs hκ hcM (dataQV d) (cl k)).mono_set hsub).const_mul _),
    integral_const_mul, integral_const_mul, ← mul_sub, ← mul_sub] at key
  have h5 := mul_left_cancel₀ (inv_ne_zero hs.ne') key
  linarith

end WeakToFormQAux

open WeakToFormQAux in
/-- The projected equation in `H_ϖ`. -/
theorem weakq_of_solution {T G C_F κ t δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ) (ht : 0 < t) (htT : t ≤ T)
    {F g : ℝ → Vec3 → Vec3 → ℝ} (hBG : Assembly.IsTheorem41Background T G C_F κ F g)
    (hG0 : ∀ τ, GB G (g (clampT t (t - τ))))
    {d : AdjointDataSpace κ t δ} {f : Vec3 → Vec3 → ℝ} {R h : ℝ → Vec3 → Vec3 → ℝ}
    {hM : ℝ → HM1} {hq : ℝ → Hvarpi} {dM : ℝ → VM1} {dq : ℝ → Vvarpi}
    (hR : IsMeasurableOn t R) (hcost : adjointSourceCost κ t R < ⊤) (hd : RepresentsData f R d)
    (hh : IsEnergySolution κ t δ F f R h) (hr : RepresentsCurve t δ h hM hq dM dq)
    (hcM : ContinuousOn hM (Set.Icc (0 : ℝ) t)) (hcq : ContinuousOn hq (Set.Icc (0 : ℝ) t))
    (hdq : MemLp dq 2 (timeVol t))
    (w : Vvarpi) {τ₁ τ₂ : ℝ} (h1 : 0 ≤ τ₁) (h12 : τ₁ ≤ τ₂) (h2 : τ₂ ≤ t) :
    inner ℝ (shL continuous_halfMaxwellian (τ₂ / κ) (hq τ₂)) (ι0_varpi w) -
      inner ℝ (shL continuous_halfMaxwellian (τ₁ / κ) (hq τ₁)) (ι0_varpi w) +
      ∫ r in Set.Icc τ₁ τ₂,
        form2 κ (hG0 r) (dq r) (shL continuous_freq_mul_halfMaxwellian (-r / κ) w) =
      ∫ r in Set.Icc τ₁ τ₂,
        Real.sqrt δ * (κ⁻¹ * inner ℝ (commL (hM r))
            (shL continuous_halfMaxwellian (-r / κ) (ι0_varpi w)) +
          κ⁻¹ * dualPairVvarpi ((dataQV d : ℝ → VvarpiDual) r)
            (shL continuous_freq_mul_halfMaxwellian (-r / κ) w)) := by
  have _ := hcq -- continuity in `H_ϖ` is part of the statement of the curve; it is not needed here
  obtain ⟨Λ, hΛ⟩ := exists_defectQ (δ := δ) hG0 hκ hBG.2.2.2.1 hdq hcM (dataQV d)
    (shL continuous_halfMaxwellian (τ₁ / κ) (hq τ₁)) (shL continuous_halfMaxwellian (τ₂ / κ) (hq τ₂))
    h1 h2
  have hz : Λ = 0 := QProjection.fn_zero_of_core continuous_freq_mul_halfMaxwellian Λ fun k _ => by
    rw [hΛ, sub_eq_zero]
    exact weakq_core hκ hδ ht htT hBG hG0 hR hcost hd hh hr hcM hdq k h1 h12 h2
  have h3 := hΛ w
  rw [hz] at h3
  exact sub_eq_zero.mp h3.symm

end HardSphereFluctuations.Lemma62.FunctionSolutions
