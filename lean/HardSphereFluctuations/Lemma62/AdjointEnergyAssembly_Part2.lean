-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.AdjointCommon
public import HardSphereFluctuations.Defs.KineticBackground
public import HardSphereFluctuations.Lemma62.AdjointSpaces
public import HardSphereFluctuations.Lemma62.AdjointLionsTools
public import HardSphereFluctuations.Lemma62.H1
public import HardSphereFluctuations.Lemma62.H2
public import HardSphereFluctuations.Lemma62.H3
public import HardSphereFluctuations.Lemma62.H4
public import HardSphereFluctuations.Lemma62.AdjointOperators
public import HardSphereFluctuations.Lemma62.AdjointOperators_Final
public import HardSphereFluctuations.Lemma62.AdjointMildSeries
public import HardSphereFluctuations.Lemma62.AdjointEnergySpaces
public import HardSphereFluctuations.Lemma62.AdjointQProjection
public import HardSphereFluctuations.Lemma62.AdjointCompletedTools
import Mathlib.Tactic

@[expose] public section

/-!
The adjoint problem for one initial datum `u₀` and one source `R`: the weak solution from Lions' theorem, the
equations for its `M` part and its projected part, and the two-weight estimate (6.8). The file also states Lions'
theorem as the hypothesis `LionsTripleInput` and the assumptions on the background, and proves that the mild series
converges in `L²` in time.
-/

namespace HardSphereFluctuations.Lemma62.Assembly

open scoped BigOperators
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Spaces
open HardSphereFluctuations.Lemma62.LionsTools HardSphereFluctuations.Lemma62.Operators
open HardSphereFluctuations.Lemma62.MildSeries HardSphereFluctuations.Lemma62.EnergySpaces
open HardSphereFluctuations.Lemma62.QProjection HardSphereFluctuations.Lemma62.CompletedTools

/-! ### 1. Lions' theorem as a hypothesis, and the assumptions on the background -/

/-! ### 2. Convergence of the mild series in `L²` in time -/

/-- The partial sums of the mild series, with the Gaussian loss `Δa = b / n` in each step, converge in
`L²([0, T], E)`. -/
theorem mild_series_L2_partial_sum_convergence
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (C_κb T b M₀ : ℝ) (hC : 0 ≤ C_κb) (hT : 0 < T) (hb0 : 0 < b) (hb8 : b < 1 / 8)
    (hM0 : 0 ≤ M₀)
    (uTerm : ℕ → ℝ → E)
    (hCont : ∀ n : ℕ, ContinuousOn (uTerm n) (Set.Icc 0 T))
    (hBound : ∀ n : ℕ, ∀ s ∈ Set.Icc (0 : ℝ) T,
      ‖uTerm n s‖ ≤ M₀ * ((C_κb * s) ^ n / (n.factorial : ℝ) *
        (1 + Real.sqrt ((n : ℝ) / b)) ^ n)) :
    ∃ (uSum : ℝ → E) (M_tot : ℝ),
      0 ≤ M_tot ∧
      ContinuousOn uSum (Set.Icc 0 T) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) T, HasSum (fun n => uTerm n s) (uSum s)) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) T, ‖uSum s‖ ≤ M_tot) ∧
      MemLp uSum 2 (volume.restrict (Set.Icc (0 : ℝ) T)) ∧
      Tendsto (fun N : ℕ =>
        eLpNorm (fun s => uSum s - ∑ k ∈ Finset.range N, uTerm k s) 2
          (volume.restrict (Set.Icc (0 : ℝ) T)))
        atTop (nhds 0) := by
  obtain ⟨uSum, M_tot, hMtot, hContSum, hHasSum, hSumBd, hMemLp⟩ :=
    gaussian_H1x_embeds_Vvarpi1_and_mild_series_converges.2 C_κb T b M₀ hC hT hb0 hb8 hM0
      uTerm hCont hBound
  refine ⟨uSum, M_tot, hMtot, hContSum, hHasSum, hSumBd, hMemLp, ?_⟩
  let a : ℕ → ℝ := fun n =>
    M₀ * ((C_κb * T) ^ n / (n.factorial : ℝ) * (1 + Real.sqrt ((n : ℝ) / b)) ^ n)
  have ha_sum : Summable a :=
    (H4.mild_collision_step_gaussian_bound_and_series.2 hC hT hb0 hb8).1.mul_left M₀
  have ha_le : ∀ n : ℕ, ∀ s ∈ Set.Icc (0 : ℝ) T, ‖uTerm n s‖ ≤ a n := fun n s hs => by
    refine (hBound n s hs).trans ?_
    dsimp only [a]
    have hpow : (C_κb * s) ^ n ≤ (C_κb * T) ^ n :=
      pow_le_pow_left₀ (mul_nonneg hC hs.1) (mul_le_mul_of_nonneg_left hs.2 hC) n
    have hfac : 0 ≤ (1 + Real.sqrt ((n : ℝ) / b)) ^ n := by positivity
    have hdiv : (C_κb * s) ^ n / (n.factorial : ℝ) ≤ (C_κb * T) ^ n / (n.factorial : ℝ) :=
      div_le_div_of_nonneg_right hpow (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdiv hfac) hM0
  let tail : ℕ → ℝ := fun N => ∑' k : ℕ, a (k + N)
  have htail_tendsto : Tendsto tail atTop (nhds 0) := by
    have h1 : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, a k) atTop (nhds (∑' k, a k)) :=
      ha_sum.hasSum.tendsto_sum_nat
    have h2 : Tendsto (fun N : ℕ => (∑' k, a k) - ∑ k ∈ Finset.range N, a k) atTop
        (nhds ((∑' k, a k) - ∑' k, a k)) :=
      (tendsto_const_nhds (x := ∑' k, a k)).sub h1
    rw [sub_self] at h2
    refine h2.congr fun N => ?_
    have hsplit := ha_sum.sum_add_tsum_nat_add N
    dsimp only [tail]
    linarith
  have hdiff_le : ∀ N : ℕ, ∀ s ∈ Set.Icc (0 : ℝ) T,
      ‖uSum s - ∑ k ∈ Finset.range N, uTerm k s‖ ≤ tail N := by
    intro N s hs
    have hSumS : Summable (fun n => uTerm n s) := (hHasSum s hs).summable
    have hEq : uSum s - ∑ k ∈ Finset.range N, uTerm k s = ∑' k : ℕ, uTerm (k + N) s := by
      rw [← (hHasSum s hs).tsum_eq]
      exact (eq_sub_of_add_eq' (hSumS.sum_add_tsum_nat_add N)).symm
    rw [hEq]
    have hSumShift : Summable (fun k : ℕ => ‖uTerm (k + N) s‖) :=
      (ha_sum.comp_injective (add_left_injective N)).of_nonneg_of_le
        (fun k => norm_nonneg _) (fun k => ha_le (k + N) s hs)
    calc ‖∑' k : ℕ, uTerm (k + N) s‖
        ≤ ∑' k : ℕ, ‖uTerm (k + N) s‖ := norm_tsum_le_tsum_norm hSumShift
      _ ≤ ∑' k : ℕ, a (k + N) :=
          hSumShift.tsum_le_tsum (fun k => ha_le (k + N) s hs)
            (ha_sum.comp_injective (add_left_injective N))
  have heLp_le : ∀ N : ℕ,
      eLpNorm (fun s => uSum s - ∑ k ∈ Finset.range N, uTerm k s) 2
        (volume.restrict (Set.Icc (0 : ℝ) T)) ≤
      ENNReal.ofReal (Real.sqrt T * tail N) := by
    intro N
    have hContN : ContinuousOn (fun s => uSum s - ∑ k ∈ Finset.range N, uTerm k s) (Set.Icc 0 T) :=
      hContSum.sub (continuousOn_finsetSum _ fun k _ => hCont k)
    have hMeas : AEStronglyMeasurable (fun s => uSum s - ∑ k ∈ Finset.range N, uTerm k s)
        (volume.restrict (Set.Icc (0 : ℝ) T)) :=
      hContN.aestronglyMeasurable measurableSet_Icc
    have hAE : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
        ‖uSum s - ∑ k ∈ Finset.range N, uTerm k s‖ ≤ tail N := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact hdiff_le N s hs
    have hbd := eLpNorm_le_of_ae_bound (p := 2) hMeas hAE
    have hvol : (volume.restrict (Set.Icc (0 : ℝ) T)) Set.univ = ENNReal.ofReal T := by
      rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero]
    rw [hvol] at hbd
    have hrpow : ENNReal.ofReal T ^ ((2 : ENNReal).toReal)⁻¹ = ENNReal.ofReal (Real.sqrt T) := by
      rw [ENNReal.toReal_ofNat, Real.sqrt_eq_rpow, ← one_div,
        ENNReal.ofReal_rpow_of_nonneg hT.le (by norm_num)]
    rw [hrpow, ← ENNReal.ofReal_mul (Real.sqrt_nonneg T)] at hbd
    exact hbd
  have hlim_rhs : Tendsto (fun N : ℕ => ENNReal.ofReal (Real.sqrt T * tail N)) atTop (nhds 0) := by
    have h1 : Tendsto (fun N : ℕ => Real.sqrt T * tail N) atTop (nhds 0) := by
      simpa using htail_tendsto.const_mul (Real.sqrt T)
    have h2 : Tendsto (fun N : ℕ => ENNReal.ofReal (Real.sqrt T * tail N)) atTop
        (nhds (ENNReal.ofReal 0)) :=
      (ENNReal.continuous_ofReal.tendsto 0).comp h1
    simpa [ENNReal.ofReal_zero] using h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_rhs
    (fun _ => bot_le) heLp_le

/-! ### 3. Integrability and scalar inequalities -/

/-- The embedding `V_ϖ →L[ℝ] H_M` used in `aP_lower`. -/
noncomputable def embedVvarpiToHM : Vvarpi →L[ℝ] HW unitMaxwellian :=
  lpEmbed continuous_freq_mul_halfMaxwellian continuous_unitMaxwellian
    freqh_pos unitMaxwellian_pos
    (inv_nonneg.mpr (Classical.choose_spec collisionFreq_lower_bound).1.le)
    (fun v => by
      have hc := Classical.choose_spec collisionFreq_lower_bound
      have h1 : Classical.choose collisionFreq_lower_bound * unitMaxwellian v ≤
          collisionFreq v * halfMaxwellian v := by
        have hM := unitMaxwellian_le_halfMaxwellian v
        have hf := hc.2 v
        nlinarith [unitMaxwellian_pos v, hc.1]
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc.1.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hc.1.ne', one_mul] at h2)

lemma embedVvarpiToHM_coe (q : Vvarpi) :
    ((embedVvarpiToHM q : HW unitMaxwellian) : Vec3 × Vec3 → ℝ) =ᵐ[phM]
      (q : Vec3 × Vec3 → ℝ) :=
  lpEmbed_coe continuous_freq_mul_halfMaxwellian continuous_unitMaxwellian
    freqh_pos unitMaxwellian_pos _ _ q

lemma compat_j_embedding (v : Vvarpi1) :
    ι_M (jV_varpi_to_M v) = j_varpi_to_M (ι_varpi v) := by
  have h : (ι_M.comp jV_varpi_to_M) = (j_varpi_to_M.comp ι_varpi) := by
    refine hw1_clm_ext _ _ fun f => ?_
    simp only [ContinuousLinearMap.comp_apply]
    have h1 : jV_varpi_to_M (sE _ continuous_freq_mul_halfMaxwellian f) =
        sE _ continuous_freq_mul_unitMaxwellian f := hw1Embed_sE _ _ _ _ _ _ f
    have h2 : ι_varpi (sE _ continuous_freq_mul_halfMaxwellian f) =
        sE _ continuous_halfMaxwellian f := hw1Embed_sE _ _ _ _ _ _ f
    have h3 : ι_M (sE _ continuous_freq_mul_unitMaxwellian f) =
        sE _ continuous_unitMaxwellian f := hw1Embed_sE _ _ _ _ _ _ f
    have h4 : j_varpi_to_M (sE _ continuous_halfMaxwellian f) =
        sE _ continuous_unitMaxwellian f := hw1Embed_sE _ _ _ _ _ _ f
    rw [h1, h2, h3, h4]
  exact congrArg (fun T => T v) h

lemma sheared_embedVvarpiToHM_qV_le (κ r : ℝ) (u : Vvarpi1) :
    ‖embedVvarpiToHM (shL continuous_freq_mul_halfMaxwellian (r / κ)
      (QL niceW_freqh (shL continuous_freq_mul_halfMaxwellian (-r / κ)
        (c0 continuous_freq_mul_halfMaxwellian u))))‖ ^ 2 ≤
      (Classical.choose collisionFreq_lower_bound)⁻¹ *
        ‖Q1L niceW_freqM (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) (jV_varpi_to_M u))‖ ^ 2 := by
  set c₁ : ℝ := Classical.choose collisionFreq_lower_bound
  have hc₁ : 0 < c₁ ∧ ∀ w : Vec3, c₁ ≤ collisionFreq w :=
    Classical.choose_spec collisionFreq_lower_bound
  have hle_vm : ∀ w : Vec3, unitMaxwellian w ≤ c₁⁻¹ * (collisionFreq w * unitMaxwellian w) := fun w => by
    have h1 : c₁ * unitMaxwellian w ≤ collisionFreq w * unitMaxwellian w :=
      mul_le_mul_of_nonneg_right (hc₁.2 w) (unitMaxwellian_pos w).le
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc₁.1.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hc₁.1.ne', one_mul] at h2
  let embVM : HW (fun w => collisionFreq w * unitMaxwellian w) →L[ℝ] HW unitMaxwellian :=
    lpEmbed continuous_freq_mul_unitMaxwellian continuous_unitMaxwellian
      freqM_pos unitMaxwellian_pos (inv_nonneg.mpr hc₁.1.le) hle_vm
  have hEmbSh : embedVvarpiToHM (shL continuous_freq_mul_halfMaxwellian (r / κ)
      (QL niceW_freqh (shL continuous_freq_mul_halfMaxwellian (-r / κ)
        (c0 continuous_freq_mul_halfMaxwellian u)))) =
      shL continuous_unitMaxwellian (r / κ)
        (embedVvarpiToHM (QL niceW_freqh (shL continuous_freq_mul_halfMaxwellian (-r / κ)
          (c0 continuous_freq_mul_halfMaxwellian u)))) :=
    lpEmbed_sh _ _ _ _ _ _ (r / κ) _
  rw [hEmbSh, shL_norm]
  have hEq : embedVvarpiToHM (QL niceW_freqh (shL continuous_freq_mul_halfMaxwellian (-r / κ)
        (c0 continuous_freq_mul_halfMaxwellian u))) =
      embVM (c0 continuous_freq_mul_unitMaxwellian
        (Q1L niceW_freqM (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) (jV_varpi_to_M u)))) := by
    have hL : (embedVvarpiToHM.comp ((QL niceW_freqh).comp
          ((shL continuous_freq_mul_halfMaxwellian (-r / κ)).comp (c0 continuous_freq_mul_halfMaxwellian)))) =
        (embVM.comp ((c0 continuous_freq_mul_unitMaxwellian).comp
          ((Q1L niceW_freqM).comp ((sh1L continuous_freq_mul_unitMaxwellian (-r / κ)).comp jV_varpi_to_M)))) := by
      refine hw1_clm_ext _ _ fun f => ?_
      simp only [ContinuousLinearMap.comp_apply]
      have h1 : jV_varpi_to_M (sE _ continuous_freq_mul_halfMaxwellian f) =
          sE _ continuous_freq_mul_unitMaxwellian f := hw1Embed_sE _ _ _ _ _ _ f
      rw [h1, sh1L_sE, ← c0_sh, sh1L_sE]
      refine HW_ext ?_
      have he1 := embedVvarpiToHM_coe
        (QL niceW_freqh (c0 continuous_freq_mul_halfMaxwellian
          (sE _ continuous_freq_mul_halfMaxwellian (coreShift (-r / κ) f))))
      have he2 := lpEmbed_coe continuous_freq_mul_unitMaxwellian continuous_unitMaxwellian
        freqM_pos unitMaxwellian_pos (inv_nonneg.mpr hc₁.1.le) hle_vm
        (c0 continuous_freq_mul_unitMaxwellian
          (Q1L niceW_freqM (sE _ continuous_freq_mul_unitMaxwellian (coreShift (-r / κ) f))))
      filter_upwards [he1, he2,
        QL_coe_of niceW_freqh (U := fun x v => (coreShift (-r / κ) f).fn (x, v))
          (c0_sE continuous_freq_mul_halfMaxwellian freqh_pos (coreShift (-r / κ) f)),
        Q1L_sE_comp0 niceW_freqM (coreShift (-r / κ) f)] with p e1 e2 e3 e4
      rw [e1, e2, e3]; exact e4.symm
    exact congrArg (fun T => T u) hL
  rw [hEq]
  have hnorm : ‖embVM (c0 continuous_freq_mul_unitMaxwellian
      (Q1L niceW_freqM (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) (jV_varpi_to_M u))))‖ ≤
      Real.sqrt c₁⁻¹ * ‖Q1L niceW_freqM (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) (jV_varpi_to_M u))‖ := by
    calc _ ≤ Real.sqrt c₁⁻¹ * ‖c0 continuous_freq_mul_unitMaxwellian
              (Q1L niceW_freqM (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) (jV_varpi_to_M u)))‖ :=
            lpEmbed_norm_le _ _ _ _ _ _ _
      _ ≤ Real.sqrt c₁⁻¹ * ‖Q1L niceW_freqM (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) (jV_varpi_to_M u))‖ :=
            mul_le_mul_of_nonneg_left (c0_norm_le _ _) (Real.sqrt_nonneg _)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rwa [mul_pow, Real.sq_sqrt (inv_nonneg.mpr hc₁.1.le)] at hsq

private lemma integrableOn_form_diag {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {t M : ℝ} {a : ℝ → V →L[ℝ] V →L[ℝ] ℝ}
    (haMeas : ∀ u w : V, Measurable (fun r => a r u w))
    (haBd : ∀ r ∈ Set.Icc (0 : ℝ) t, ∀ u w : V, |a r u w| ≤ M * ‖u‖ * ‖w‖)
    {u : ℝ → V} (hu : MemLp u 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    {τ₁ τ₂ : ℝ} (hsub : Set.Icc τ₁ τ₂ ⊆ Set.Icc (0 : ℝ) t) :
    IntegrableOn (fun r => a r (u r) (u r)) (Set.Icc τ₁ τ₂) volume := by
  have hSM : AEStronglyMeasurable (fun r => a r (u r) (u r))
      (volume.restrict (Set.Icc τ₁ τ₂)) := by
    let g := hu.aestronglyMeasurable.mk u
    have hgSM : StronglyMeasurable g := hu.aestronglyMeasurable.stronglyMeasurable_mk
    have hgAE := ae_restrict_of_ae_restrict_of_subset hsub hu.aestronglyMeasurable.ae_eq_mk
    let sn := hgSM.approx
    have hMeas_sn : ∀ n : ℕ, Measurable (fun r => a r (sn n r) (sn n r)) := fun n => by
      have hEq : (fun r => a r (sn n r) (sn n r)) =
          fun r => ∑ y ∈ (sn n).range, Set.indicator (sn n ⁻¹' {y}) (fun r => a r y y) r := by
        funext r
        rw [Finset.sum_eq_single (sn n r)]
        · simp [Set.indicator]
        · intro y _ hy; simp [Set.indicator, Ne.symm hy]
        · intro hnot; exact absurd (SimpleFunc.mem_range_self _ _) hnot
      rw [hEq]
      exact Finset.measurable_sum _ fun y _ =>
        (haMeas y y).indicator ((sn n).measurableSet_fiber y)
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hMeas_sn n).aestronglyMeasurable) ?_
    filter_upwards [hgAE] with r hr
    rw [hr]
    have hcont : Continuous (fun v : V => a r v v) :=
      (a r).continuous₂.comp (continuous_id.prodMk continuous_id)
    exact hcont.continuousAt.tendsto.comp (hgSM.tendsto_approx r)
  refine ((IntegrableOn.mono_set hu.norm.integrable_sq hsub).const_mul M).mono' hSM ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
  rw [Real.norm_eq_abs]
  simpa [sq, mul_assoc] using haBd r (hsub hr) (u r) (u r)

private lemma integrableOn_dual_eval {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {t : ℝ} {f : ℝ → StrongDual ℝ V} {u : ℝ → V}
    (hf : MemLp f 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    (hu : MemLp u 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    {τ₁ τ₂ : ℝ} (hsub : Set.Icc τ₁ τ₂ ⊆ Set.Icc (0 : ℝ) t) :
    IntegrableOn (fun r => f r (u r)) (Set.Icc τ₁ τ₂) volume := by
  have hSM : AEStronglyMeasurable (fun r => f r (u r)) (volume.restrict (Set.Icc τ₁ τ₂)) := by
    have h1 := hf.aestronglyMeasurable.mono_measure (Measure.restrict_mono hsub le_rfl)
    have h2 := hu.aestronglyMeasurable.mono_measure (Measure.restrict_mono hsub le_rfl)
    exact (ContinuousLinearMap.id ℝ (StrongDual ℝ V)).continuous₂.comp_aestronglyMeasurable
      (h1.prodMk h2)
  have hDom : IntegrableOn (fun r => ‖f r‖ ^ 2 + ‖u r‖ ^ 2) (Set.Icc τ₁ τ₂) volume :=
    (IntegrableOn.mono_set hf.norm.integrable_sq hsub).add
      (IntegrableOn.mono_set hu.norm.integrable_sq hsub)
  refine hDom.mono' hSM (ae_of_all _ fun r => ?_)
  rw [Real.norm_eq_abs]
  have h1 : |f r (u r)| ≤ ‖f r‖ * ‖u r‖ := (f r).le_opNorm _
  nlinarith [sq_nonneg (‖f r‖ - ‖u r‖)]

private lemma integrableOn_sqrt_prod_nonneg {f g : ℝ → ℝ} {s : Set ℝ}
    (hf : IntegrableOn f s volume) (hg : IntegrableOn g s volume)
    (hf0 : ∀ r, 0 ≤ f r) (hg0 : ∀ r, 0 ≤ g r) :
    IntegrableOn (fun r => Real.sqrt (f r * g r)) s volume := by
  refine (hf.add hg).mono'
    (Real.continuous_sqrt.comp_aestronglyMeasurable (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable))
    (ae_of_all _ fun r => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  change Real.sqrt (f r * g r) ≤ f r + g r
  have hsq : Real.sqrt (f r * g r) ^ 2 ≤ (f r + g r) ^ 2 := by
    rw [Real.sq_sqrt (mul_nonneg (hf0 r) (hg0 r))]
    nlinarith [sq_nonneg (f r - g r)]
  nlinarith [Real.sqrt_nonneg (f r * g r), hf0 r, hg0 r]

private lemma integrableOn_Q_sh1L_sq {κ t : ℝ}
    {u : ℝ → VM1} (hu : MemLp u 2 (volume.restrict (Set.Icc (0 : ℝ) t))) :
    IntegrableOn (fun r => ‖Q1L niceW_freqM (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) (u r))‖ ^ 2)
      (Set.Icc (0 : ℝ) t) volume := by
  have hSM : AEStronglyMeasurable
      (fun r => Q1L niceW_freqM (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) (u r)))
      (volume.restrict (Set.Icc (0 : ℝ) t)) := by
    let g := hu.aestronglyMeasurable.mk u
    have hgSM : StronglyMeasurable g := hu.aestronglyMeasurable.stronglyMeasurable_mk
    have hgAE := hu.aestronglyMeasurable.ae_eq_mk
    let sn := hgSM.approx
    have hMeas_sn : ∀ n : ℕ, StronglyMeasurable
        (fun r => Q1L niceW_freqM (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) (sn n r))) := fun n => by
      have hEq : (fun r => Q1L niceW_freqM (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) (sn n r))) =
          fun r => ∑ y ∈ (sn n).range, Set.indicator (sn n ⁻¹' {y})
            (fun r => Q1L niceW_freqM (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) y)) r := by
        funext r
        rw [Finset.sum_eq_single (sn n r)]
        · simp [Set.indicator]
        · intro y _ hy; simp [Set.indicator, Ne.symm hy]
        · intro hnot; exact absurd (SimpleFunc.mem_range_self _ _) hnot
      rw [hEq]
      refine Finset.stronglyMeasurable_fun_sum _ fun y _ => ?_
      have : SecondCountableTopologyEither ℝ VM1 := ⟨Or.inl inferInstance⟩
      exact ((Q1L niceW_freqM).continuous.comp
        ((sh1L_continuous continuous_freq_mul_unitMaxwellian y).comp
          (continuous_neg.div_const κ))).stronglyMeasurable.indicator ((sn n).measurableSet_fiber y)
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hMeas_sn n).aestronglyMeasurable) ?_
    filter_upwards [hgAE] with r hr
    rw [hr]
    exact ((Q1L niceW_freqM).continuous.comp
      (sh1L continuous_freq_mul_unitMaxwellian (-r / κ)).continuous).continuousAt.tendsto.comp
      (hgSM.tendsto_approx r)
  have hDom : IntegrableOn (fun r => ‖Q1L niceW_freqM‖ ^ 2 * ‖u r‖ ^ 2) (Set.Icc (0 : ℝ) t) volume :=
    hu.norm.integrable_sq.const_mul (‖Q1L niceW_freqM‖ ^ 2)
  refine hDom.mono' (hSM.norm.pow 2) (ae_of_all _ fun r => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h1 : ‖Q1L niceW_freqM (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) (u r))‖ ≤
      ‖Q1L niceW_freqM‖ * ‖u r‖ := by
    calc _ ≤ ‖Q1L niceW_freqM‖ * ‖sh1L continuous_freq_mul_unitMaxwellian (-r / κ) (u r)‖ :=
          (Q1L niceW_freqM).le_opNorm _
      _ = ‖Q1L niceW_freqM‖ * ‖u r‖ := by rw [sh1L_norm]
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rwa [mul_pow] at h2

private lemma two_weight_ineqs_from_energies
    {VM HM Vv Hv E_HM : Type*}
    [NormedAddCommGroup VM] [NormedSpace ℝ VM]
    [NormedAddCommGroup HM] [NormedSpace ℝ HM]
    [NormedAddCommGroup Vv] [NormedSpace ℝ Vv]
    [NormedAddCommGroup Hv] [NormedSpace ℝ Hv]
    [NormedAddCommGroup E_HM] [NormedSpace ℝ E_HM]
    {ι_M : VM →L[ℝ] HM} {emb0 : Vv →L[ℝ] E_HM}
    {κ t c₁ b_coer C_coer C_p1 C_p2 C_p3 M_κ : ℝ}
    (hCcoer : 0 ≤ C_coer)
    {a_M1 : ℝ → VM →L[ℝ] VM →L[ℝ] ℝ}
    {a_ϖ0 : ℝ → Vv →L[ℝ] Vv →L[ℝ] ℝ}
    {Q_VM1 : VM →L[ℝ] VM} {Φ1_VM1 : ℝ → VM →L[ℝ] VM}
    {f_M1 : ℝ → StrongDual ℝ VM} {f_q : ℝ → StrongDual ℝ Vv}
    {uH_M : ℝ → HM} {uV_M : ℝ → VM} {qH : ℝ → Hv} {qV : ℝ → Vv}
    {srcPR srcQR_VM srcQR_Vvarpi : ℝ → ℝ}
    (haMMeas : ∀ u w : VM, Measurable (fun τ => a_M1 τ u w))
    (haMBd : ∀ τ ∈ Set.Icc (0 : ℝ) t, ∀ u w : VM, |a_M1 τ u w| ≤ M_κ * ‖u‖ * ‖w‖)
    (ha0Meas : ∀ u w : Vv, Measurable (fun τ => a_ϖ0 τ u w))
    (ha0Bd : ∀ τ ∈ Set.Icc (0 : ℝ) t, ∀ u w : Vv, |a_ϖ0 τ u w| ≤ M_κ * ‖u‖ * ‖w‖)
    (hM1Coer : ∀ τ ∈ Set.Icc (0 : ℝ) t, ∀ u : VM,
      let qPhys : VM := Q_VM1 (Φ1_VM1 τ u)
      (b_coer / κ ^ 2) * ‖qPhys‖ ^ 2 - (C_p1 / (2 * κ)) * (‖qPhys‖ ^ 2 + ‖qPhys‖ * ‖ι_M u‖) ≤ a_M1 τ u u)
    (h0Coer : ∀ τ ∈ Set.Icc (0 : ℝ) t, ∀ q : Vv,
      (1 / (2 * κ ^ 2)) * ‖q‖ ^ 2 - (C_coer / κ ^ 2) * ‖emb0 q‖ ^ 2 -
        (C_p3 / (2 * κ)) * ‖q‖ ^ 2 ≤ a_ϖ0 τ q q)
    (hfM1Mem : MemLp f_M1 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    (hfqMem : MemLp f_q 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    (huV_M_Mem : MemLp uV_M 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    (hqVMem : MemLp qV 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    (huCompat_M : ∀ᵐ τ ∂(volume.restrict (Set.Icc (0 : ℝ) t)), ι_M (uV_M τ) = uH_M τ)
    (hEnergy_M : ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
      ‖uH_M τ₂‖ ^ 2 - ‖uH_M τ₁‖ ^ 2 + 2 * ∫ r in Set.Icc τ₁ τ₂, a_M1 r (uV_M r) (uV_M r) =
        2 * ∫ r in Set.Icc τ₁ τ₂, f_M1 r (uV_M r))
    (hEnergy_q : ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
      ‖qH τ₂‖ ^ 2 - ‖qH τ₁‖ ^ 2 + 2 * ∫ r in Set.Icc τ₁ τ₂, a_ϖ0 r (qV r) (qV r) =
        2 * ∫ r in Set.Icc τ₁ τ₂, f_q r (qV r))
    (heHM1_cont : ContinuousOn (fun r => ‖uH_M r‖ ^ 2) (Set.Icc 0 t))
    (hdVM1_int : IntegrableOn (fun r => ‖Q_VM1 (Φ1_VM1 r (uV_M r))‖ ^ 2) (Set.Icc 0 t))
    (hdVvarpi_int : IntegrableOn (fun r => ‖qV r‖ ^ 2) (Set.Icc 0 t))
    (hIntPR : IntegrableOn srcPR (Set.Icc (0 : ℝ) t))
    (hIntQRM : IntegrableOn srcQR_VM (Set.Icc (0 : ℝ) t))
    (hIntQRV : IntegrableOn srcQR_Vvarpi (Set.Icc (0 : ℝ) t))
    (hSrcM_ae : ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) t)),
      2 * f_M1 r (uV_M r) ≤
        ‖uH_M r‖ ^ 2 + srcPR r + (b_coer / (2 * κ ^ 2)) * ‖Q_VM1 (Φ1_VM1 r (uV_M r))‖ ^ 2 +
          (2 * κ ^ 2 / b_coer) * srcQR_VM r)
    (hSrcq_ae : ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) t)),
      2 * f_q r (qV r) ≤
        (C_p2 / κ) * Real.sqrt (‖qV r‖ ^ 2 * ‖uH_M r‖ ^ 2) +
          (1 / (4 * κ ^ 2)) * ‖qV r‖ ^ 2 + 4 * κ ^ 2 * srcQR_Vvarpi r)
    (hQCoupl_ae : ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) t)),
      ‖emb0 (qV r)‖ ^ 2 ≤ c₁⁻¹ * ‖Q_VM1 (Φ1_VM1 r (uV_M r))‖ ^ 2) :
    ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
      (‖uH_M τ₂‖ ^ 2 - ‖uH_M τ₁‖ ^ 2) +
        (2 * b_coer / κ ^ 2) * ∫ r in Set.Icc τ₁ τ₂, ‖Q_VM1 (Φ1_VM1 r (uV_M r))‖ ^ 2 ≤
        ∫ r in Set.Icc τ₁ τ₂,
          ((C_p1 / κ) * (‖Q_VM1 (Φ1_VM1 r (uV_M r))‖ ^ 2 +
              Real.sqrt (‖Q_VM1 (Φ1_VM1 r (uV_M r))‖ ^ 2 * ‖uH_M r‖ ^ 2)) +
            ‖uH_M r‖ ^ 2 + srcPR r +
            (b_coer / (2 * κ ^ 2)) * ‖Q_VM1 (Φ1_VM1 r (uV_M r))‖ ^ 2 +
            (2 * κ ^ 2 / b_coer) * srcQR_VM r) ∧
      (‖qH τ₂‖ ^ 2 - ‖qH τ₁‖ ^ 2) +
        (1 / κ ^ 2) * ∫ r in Set.Icc τ₁ τ₂, ‖qV r‖ ^ 2 ≤
        ∫ r in Set.Icc τ₁ τ₂,
          ((2 * (C_coer * c₁⁻¹) / κ ^ 2) * ‖Q_VM1 (Φ1_VM1 r (uV_M r))‖ ^ 2 +
            (C_p2 / κ) * Real.sqrt (‖qV r‖ ^ 2 * ‖uH_M r‖ ^ 2) +
            (C_p3 / κ) * ‖qV r‖ ^ 2 +
            (1 / (4 * κ ^ 2)) * ‖qV r‖ ^ 2 + 4 * κ ^ 2 * srcQR_Vvarpi r) := by
  set eHM1 : ℝ → ℝ := fun r => ‖uH_M r‖ ^ 2
  set dVM1 : ℝ → ℝ := fun r => ‖Q_VM1 (Φ1_VM1 r (uV_M r))‖ ^ 2
  set dVvarpi : ℝ → ℝ := fun r => ‖qV r‖ ^ 2
  intro τ₁ τ₂ h1 h12 h2
  have hsub : Set.Icc τ₁ τ₂ ⊆ Set.Icc (0 : ℝ) t := Set.Icc_subset_Icc h1 h2
  have heHM1_int : IntegrableOn eHM1 (Set.Icc τ₁ τ₂) volume :=
    (heHM1_cont.mono hsub).integrableOn_Icc
  have hsqrt1_int := integrableOn_sqrt_prod_nonneg (hdVM1_int.mono_set hsub) heHM1_int
    (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
  have hsqrt2_int := integrableOn_sqrt_prod_nonneg (hdVvarpi_int.mono_set hsub) heHM1_int
    (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
  constructor
  · have hE := hEnergy_M τ₁ τ₂ h1 h12 h2
    have hA_int := integrableOn_form_diag haMMeas haMBd huV_M_Mem hsub
    have hF_int := integrableOn_dual_eval hfM1Mem huV_M_Mem hsub
    have hRHS_int : IntegrableOn (fun r =>
        (C_p1 / κ) * (dVM1 r + Real.sqrt (dVM1 r * eHM1 r)) +
          eHM1 r + srcPR r + (b_coer / (2 * κ ^ 2)) * dVM1 r + (2 * κ ^ 2 / b_coer) * srcQR_VM r)
        (Set.Icc τ₁ τ₂) volume :=
      ((((((hdVM1_int.mono_set hsub).add hsqrt1_int).const_mul (C_p1 / κ)).add heHM1_int).add
        (hIntPR.mono_set hsub)).add ((hdVM1_int.mono_set hsub).const_mul _)).add
        ((hIntQRM.mono_set hsub).const_mul _)
    have hComb_le : (∫ r in Set.Icc τ₁ τ₂,
        ((2 * b_coer / κ ^ 2) * dVM1 r - 2 * a_M1 r (uV_M r) (uV_M r) + 2 * f_M1 r (uV_M r))) ≤
        ∫ r in Set.Icc τ₁ τ₂,
          ((C_p1 / κ) * (dVM1 r + Real.sqrt (dVM1 r * eHM1 r)) +
            eHM1 r + srcPR r + (b_coer / (2 * κ ^ 2)) * dVM1 r + (2 * κ ^ 2 / b_coer) * srcQR_VM r) := by
      refine integral_mono_ae
        ((((hdVM1_int.mono_set hsub).const_mul _).sub (hA_int.const_mul 2)).add (hF_int.const_mul 2))
        hRHS_int ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc,
        ae_restrict_of_ae_restrict_of_subset hsub huCompat_M,
        ae_restrict_of_ae_restrict_of_subset hsub hSrcM_ae] with r hr hcr hsr
      have hcoer := hM1Coer r (hsub hr) (uV_M r)
      dsimp only at hcoer
      have hnorm_eq : ‖Q_VM1 (Φ1_VM1 r (uV_M r))‖ * ‖ι_M (uV_M r)‖ =
          Real.sqrt (dVM1 r * eHM1 r) := by
        rw [hcr]; dsimp only [dVM1, eHM1]
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
      rw [hnorm_eq] at hcoer
      have hrew1 : 2 * (b_coer / κ ^ 2 * dVM1 r) = (2 * b_coer / κ ^ 2) * dVM1 r := by ring
      have hrew2 : 2 * (C_p1 / (2 * κ) * (dVM1 r + Real.sqrt (dVM1 r * eHM1 r))) =
          (C_p1 / κ) * (dVM1 r + Real.sqrt (dVM1 r * eHM1 r)) := by ring
      dsimp only [dVM1] at hrew1 hrew2 ⊢
      linarith
    have hsub1 : IntegrableOn (fun r => (2 * b_coer / κ ^ 2) * dVM1 r - 2 * a_M1 r (uV_M r) (uV_M r))
        (Set.Icc τ₁ τ₂) volume :=
      ((hdVM1_int.mono_set hsub).const_mul _).sub (hA_int.const_mul 2)
    rw [integral_add hsub1 (hF_int.const_mul 2),
        integral_sub ((hdVM1_int.mono_set hsub).const_mul _) (hA_int.const_mul 2),
        integral_const_mul, integral_const_mul, integral_const_mul] at hComb_le
    change (‖uH_M τ₂‖ ^ 2 - ‖uH_M τ₁‖ ^ 2) + (2 * b_coer / κ ^ 2) * ∫ r in Set.Icc τ₁ τ₂, dVM1 r ≤ _
    dsimp only [eHM1, dVM1] at hComb_le ⊢
    linarith
  · have hEq := hEnergy_q τ₁ τ₂ h1 h12 h2
    have hA0_int := integrableOn_form_diag ha0Meas ha0Bd hqVMem hsub
    have hFq_int := integrableOn_dual_eval hfqMem hqVMem hsub
    have hRHS_int : IntegrableOn (fun r =>
        (2 * (C_coer * c₁⁻¹) / κ ^ 2) * dVM1 r +
          (C_p2 / κ) * Real.sqrt (dVvarpi r * eHM1 r) +
          (C_p3 / κ) * dVvarpi r + (1 / (4 * κ ^ 2)) * dVvarpi r + 4 * κ ^ 2 * srcQR_Vvarpi r)
        (Set.Icc τ₁ τ₂) volume :=
      (((((hdVM1_int.mono_set hsub).const_mul _).add (hsqrt2_int.const_mul _)).add
        ((hdVvarpi_int.mono_set hsub).const_mul _)).add
        ((hdVvarpi_int.mono_set hsub).const_mul _)).add
        ((hIntQRV.mono_set hsub).const_mul _)
    have hComb_le : (∫ r in Set.Icc τ₁ τ₂,
        ((1 / κ ^ 2) * dVvarpi r - 2 * a_ϖ0 r (qV r) (qV r) + 2 * f_q r (qV r))) ≤
        ∫ r in Set.Icc τ₁ τ₂,
          ((2 * (C_coer * c₁⁻¹) / κ ^ 2) * dVM1 r +
            (C_p2 / κ) * Real.sqrt (dVvarpi r * eHM1 r) +
            (C_p3 / κ) * dVvarpi r + (1 / (4 * κ ^ 2)) * dVvarpi r + 4 * κ ^ 2 * srcQR_Vvarpi r) := by
      refine integral_mono_ae
        ((((hdVvarpi_int.mono_set hsub).const_mul _).sub (hA0_int.const_mul 2)).add
          (hFq_int.const_mul 2)) hRHS_int ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc,
        ae_restrict_of_ae_restrict_of_subset hsub hSrcq_ae,
        ae_restrict_of_ae_restrict_of_subset hsub hQCoupl_ae] with r hr hsq hqc
      have hcoer := h0Coer r (hsub hr) (qV r)
      have hmul := mul_le_mul_of_nonneg_left hqc (by positivity : 0 ≤ 2 * (C_coer / κ ^ 2))
      have hrew1 : 2 * (1 / (2 * κ ^ 2) * dVvarpi r) = (1 / κ ^ 2) * dVvarpi r := by ring
      have hrew2 : 2 * (C_p3 / (2 * κ) * dVvarpi r) = (C_p3 / κ) * dVvarpi r := by ring
      have hrew3 : 2 * (C_coer / κ ^ 2) * (c₁⁻¹ * dVM1 r) =
          (2 * (C_coer * c₁⁻¹) / κ ^ 2) * dVM1 r := by ring
      dsimp only [dVvarpi, dVM1] at hrew1 hrew2 hrew3 ⊢
      linarith
    have hsub2 : IntegrableOn (fun r => (1 / κ ^ 2) * dVvarpi r - 2 * a_ϖ0 r (qV r) (qV r))
        (Set.Icc τ₁ τ₂) volume :=
      ((hdVvarpi_int.mono_set hsub).const_mul _).sub (hA0_int.const_mul 2)
    rw [integral_add hsub2 (hFq_int.const_mul 2),
        integral_sub ((hdVvarpi_int.mono_set hsub).const_mul _) (hA0_int.const_mul 2),
        integral_const_mul, integral_const_mul, integral_const_mul] at hComb_le
    change (‖qH τ₂‖ ^ 2 - ‖qH τ₁‖ ^ 2) + (1 / κ ^ 2) * ∫ r in Set.Icc τ₁ τ₂, dVvarpi r ≤ _
    dsimp only [eHM1, dVM1, dVvarpi] at hComb_le ⊢
    linarith

/-! ### 4. The solution for one pair `(u₀, R)` and the estimate `(6.8)` -/

/-- The threshold `κ₀` in Lemma 6.2. It depends only on `G`. -/
noncomputable def lemma62_kappa0 (G : ℝ) : ℝ := kap0 G

lemma lemma62_kappa0_pos {G : ℝ} (hG : 0 ≤ G) : 0 < lemma62_kappa0 G :=
  kap0_pos hG

/-- The conclusion of `H2.two_weight_integral_gronwall_closure` on `[0, t]` with the constants of the forms used
here. -/
def TwoWeightGronwallHyp (G κ t δ C_T : ℝ) : Prop :=
  ∀ (eHM1 eQHvarpi dVM1 dVvarpi srcPR srcQR_VM srcQR_Vvarpi : ℝ → ℝ),
    ContinuousOn eHM1 (Set.Icc 0 t) → ContinuousOn eQHvarpi (Set.Icc 0 t) →
    (∀ r ∈ Set.Icc 0 t, 0 ≤ eHM1 r ∧ 0 ≤ eQHvarpi r ∧ 0 ≤ dVM1 r ∧ 0 ≤ dVvarpi r ∧
      0 ≤ srcPR r ∧ 0 ≤ srcQR_VM r ∧ 0 ≤ srcQR_Vvarpi r) →
    IntegrableOn dVM1 (Set.Icc 0 t) → IntegrableOn dVvarpi (Set.Icc 0 t) →
    IntegrableOn srcPR (Set.Icc 0 t) → IntegrableOn srcQR_VM (Set.Icc 0 t) →
    IntegrableOn srcQR_Vvarpi (Set.Icc 0 t) →
    (∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
      (eHM1 τ₂ - eHM1 τ₁) + (2 * bM / κ ^ 2) * ∫ r in Set.Icc τ₁ τ₂, dVM1 r ≤
        ∫ r in Set.Icc τ₁ τ₂,
          ((2 * (7 * (Cb * G) * (1 + Cp)) / κ) * (dVM1 r + Real.sqrt (dVM1 r * eHM1 r)) +
            eHM1 r + srcPR r + (bM / (2 * κ ^ 2)) * dVM1 r +
            (2 * κ ^ 2 / bM) * srcQR_VM r) ∧
      (eQHvarpi τ₂ - eQHvarpi τ₁) + (1 / κ ^ 2) * ∫ r in Set.Icc τ₁ τ₂, dVvarpi r ≤
        ∫ r in Set.Icc τ₁ τ₂,
          ((2 * (Ch * (Classical.choose collisionFreq_lower_bound)⁻¹) / κ ^ 2) * dVM1 r +
            (C_p2_exact / κ) * Real.sqrt (dVvarpi r * eHM1 r) +
            (2 * (Cb * G * Cs) / κ) * dVvarpi r + (1 / (4 * κ ^ 2)) * dVvarpi r +
            4 * κ ^ 2 * srcQR_Vvarpi r)) →
    (∀ τ ∈ Set.Icc 0 t,
      eHM1 τ + δ * eQHvarpi τ ≤
        C_T * ((eHM1 0 + δ * eQHvarpi 0) + (∫ r in Set.Icc 0 t, srcPR r) +
          κ ^ 2 * ∫ r in Set.Icc 0 t, (srcQR_VM r + srcQR_Vvarpi r))) ∧
    (κ ^ 2)⁻¹ * (∫ r in Set.Icc 0 t, (dVM1 r + δ * dVvarpi r)) ≤
      C_T * ((eHM1 0 + δ * eQHvarpi 0) + (∫ r in Set.Icc 0 t, srcPR r) +
        κ ^ 2 * ∫ r in Set.Icc 0 t, (srcQR_VM r + srcQR_Vvarpi r))

private lemma aW_M_coer_scaled {G κ : ℝ} (hκ : 0 < κ) {g : Vec3 → Vec3 → ℝ}
    (hg : GB G g) (hgj : ∀ j, GB G (gradX g j)) (τ : ℝ) (u : VM1) :
    let qPhys : VM1 := Q1L niceW_freqM (sh1L continuous_freq_mul_unitMaxwellian (-τ / κ) u)
    (bM / κ ^ 2) * ‖qPhys‖ ^ 2 -
      (2 * (7 * (Cb * G) * (1 + Cp)) / (2 * κ)) * (‖qPhys‖ ^ 2 + ‖qPhys‖ * ‖ι_M u‖) ≤
      aW collW_M κ hg hgj (-τ / κ) u u := by
  have h := aW_M_lower hκ hg hgj (-τ / κ) u
  refine le_trans (le_of_eq ?_) h; field_simp

private lemma aP_coer_scaled {G κ : ℝ} (hκ : 0 < κ) {g : Vec3 → Vec3 → ℝ}
    (hg : GB G g) (τ : ℝ) (q : Vvarpi) :
    (1 / (2 * κ ^ 2)) * ‖q‖ ^ 2 - (Ch / κ ^ 2) * ‖embedVvarpiToHM q‖ ^ 2 -
      (2 * (Cb * G * Cs) / (2 * κ)) * ‖q‖ ^ 2 ≤ aP κ hg (-τ / κ) q q := by
  have hc := Classical.choose_spec collisionFreq_lower_bound
  have hle : ∀ v : Vec3, unitMaxwellian v ≤
      (Classical.choose collisionFreq_lower_bound)⁻¹ * (collisionFreq v * halfMaxwellian v) := by
    intro v
    have h1 : Classical.choose collisionFreq_lower_bound * unitMaxwellian v ≤
        collisionFreq v * halfMaxwellian v := by
      nlinarith [unitMaxwellian_le_halfMaxwellian v, hc.2 v, unitMaxwellian_pos v, hc.1]
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc.1.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hc.1.ne', one_mul] at h2
  have h := aP_lower hκ hg (-τ / κ) (inv_nonneg.mpr hc.1.le) hle q
  have hemb : embedVvarpiToHM q =
      lpEmbed continuous_freq_mul_halfMaxwellian continuous_unitMaxwellian
        freqh_pos unitMaxwellian_pos (inv_nonneg.mpr hc.1.le) hle q := rfl
  rw [hemb]
  refine le_trans (le_of_eq ?_) h; field_simp

/-- The right-hand side of `(6.8)` for an initial datum `u₀` and a source `Rfn`. -/
noncomputable def singleSourceRhs (κ t δ : ℝ) (u₀ : Hvarpi1) (Rfn : ℝ → Hvarpi1) : ℝ :=
  (‖j_varpi_to_M u₀‖ ^ 2 + δ * ‖QL niceW_h (c0 continuous_halfMaxwellian u₀)‖ ^ 2) +
  (∫ r in Set.Icc (0 : ℝ) t, ‖P1L niceW_M (j_varpi_to_M (Rfn r))‖ ^ 2) +
  κ ^ 2 * ∫ r in Set.Icc (0 : ℝ) t,
    (‖hm1ToVMDual1 (Q1L niceW_M (j_varpi_to_M (Rfn r)))‖ ^ 2 +
      ‖hvarpiToVvarpiDual (QL niceW_h (c0 continuous_halfMaxwellian (Rfn r)))‖ ^ 2)

/-- A closed submodule of a complete normed space is complete, for the uniform structure that comes from
`NormedAddCommGroup`. In this form Lean does not have to unfold `HW1Ambient`. -/
lemma completeSpace_closed_submodule
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (S : Submodule ℝ E) (hS : IsClosed (S : Set E)) :
    @CompleteSpace ↥S
      (NormedAddCommGroup.toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hu' : CauchySeq (fun n => (u n : E)) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    exact ⟨N, fun m hm n hn => hN m hm n hn⟩
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hu'
  have hxmem : x ∈ S := hS.mem_of_tendsto hx (Eventually.of_forall fun n => (u n).2)
  refine ⟨⟨x, hxmem⟩, ?_⟩
  rw [Metric.tendsto_atTop] at hx ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hx ε hε
  exact ⟨N, fun n hn => hN n hn⟩

private noncomputable def f_M1_of_R (κ : ℝ) (R : ℝ → Hvarpi1) (τ : ℝ) : StrongDual ℝ VM1 :=
  (InnerProductSpace.toDual ℝ Hvarpi1 (sh1L continuous_halfMaxwellian (τ / κ) (R τ))).comp
    (ι_varpi.comp mulV1)

private lemma memLp_dual_aux {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (ι : E →L[ℝ] H)
    {μ : Measure ℝ} {y : ℝ → H} (hy : MemLp y 2 μ) :
    MemLp (fun r => ((InnerProductSpace.toDual ℝ H (y r)).comp ι : StrongDual ℝ E)) 2 μ := by
  have hc : Continuous fun z : H => ((InnerProductSpace.toDual ℝ H z).comp ι : StrongDual ℝ E) :=
    (InnerProductSpace.toDual ℝ H).continuous.clm_comp continuous_const
  refine hy.of_le_mul (c := ‖ι‖) (hc.comp_aestronglyMeasurable hy.aestronglyMeasurable)
    (ae_of_all _ fun r => ?_)
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map, mul_comm]

private lemma memLp_sh1L_part2 {W : Vec3 → ℝ} (hW : Continuous W) {κ t : ℝ}
    {f : ℝ → HW1 W hW} (hf : MemLp f 2 (volume.restrict (Set.Icc (0 : ℝ) t))) :
    MemLp (fun r => sh1L hW (r / κ) (f r)) 2 (volume.restrict (Set.Icc (0 : ℝ) t)) := by
  have hSM : AEStronglyMeasurable (fun r => sh1L hW (r / κ) (f r))
      (volume.restrict (Set.Icc (0 : ℝ) t)) := by
    let g := hf.aestronglyMeasurable.mk f
    have hgSM : StronglyMeasurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk
    have hgAE := hf.aestronglyMeasurable.ae_eq_mk
    let sn := hgSM.approx
    have hMeas_sn : ∀ n : ℕ, StronglyMeasurable (fun r => sh1L hW (r / κ) (sn n r)) := fun n => by
      have hEq : (fun r => sh1L hW (r / κ) (sn n r)) =
          fun r => ∑ y ∈ (sn n).range,
            Set.indicator (sn n ⁻¹' {y}) (fun r => sh1L hW (r / κ) y) r := by
        funext r
        rw [Finset.sum_eq_single (sn n r)]
        · simp [Set.indicator]
        · intro y _ hy; simp [Set.indicator, Ne.symm hy]
        · intro hnot; exact absurd (SimpleFunc.mem_range_self _ _) hnot
      rw [hEq]
      refine Finset.stronglyMeasurable_fun_sum _ fun y _ => ?_
      have : SecondCountableTopologyEither ℝ (HW1 W hW) := ⟨Or.inl inferInstance⟩
      exact ((sh1L_continuous hW y).comp (continuous_id.div_const κ)).stronglyMeasurable.indicator
        ((sn n).measurableSet_fiber y)
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => (hMeas_sn n).aestronglyMeasurable) ?_
    filter_upwards [hgAE] with r hr
    rw [hr]
    exact (sh1L hW (r / κ)).continuous.continuousAt.tendsto.comp (hgSM.tendsto_approx r)
  refine hf.norm.mono' hSM (ae_of_all _ fun r => ?_)
  rw [sh1L_norm]

private lemma memLp_f_M1_of_R (κ t : ℝ) (R : ℝ → Hvarpi1)
    (hR : MemLp R 2 (volume.restrict (Set.Icc (0 : ℝ) t))) :
    MemLp (f_M1_of_R κ R) 2 (volume.restrict (Set.Icc (0 : ℝ) t)) := by
  have h1 := memLp_sh1L_part2 continuous_halfMaxwellian (κ := κ) hR
  have h2 := memLp_dual_aux (E := VM1) (H := Hvarpi1) (ι_varpi.comp mulV1) h1
  exact h2

private lemma single_source_ineqs_step
    {G κ t : ℝ} (hκ : 0 < κ) (ht : 0 < t)
    (g : ℝ → Vec3 → Vec3 → ℝ)
    (hgc : Continuous (fun p : ℝ × Vec3 × Vec3 => g p.1 p.2.1 p.2.2))
    (hgjc : ∀ j : Fin 3, Continuous (fun p : ℝ × Vec3 × Vec3 => gradX (g p.1) j p.2.1 p.2.2))
    (hG0 : ∀ τ, GB G (g (clampT t (t - τ))))
    (hGj : ∀ τ j, GB G (gradX (g (clampT t (t - τ))) j))
    (Rfn : ℝ → Hvarpi1) (hR : MemLp Rfn 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    (uH : ℝ → Hvarpi1) (uV : ℝ → Vvarpi1)
    (huCompat : ∀ᵐ τ ∂(volume.restrict (Set.Icc (0 : ℝ) t)), ι_varpi (uV τ) = uH τ)
    (huV_M_Mem : MemLp (fun r => jV_varpi_to_M (uV r)) 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    (huH_M_Cont : ContinuousOn (fun r => j_varpi_to_M (uH r)) (Set.Icc (0 : ℝ) t))
    (huCompat_M : ∀ᵐ τ ∂(volume.restrict (Set.Icc (0 : ℝ) t)), ι_M (jV_varpi_to_M (uV τ)) = j_varpi_to_M (uH τ))
    (hfM1Mem : MemLp (f_M1_of_R κ Rfn) 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    (hfqMem : MemLp (f_q_of_sol_R κ uH Rfn) 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    (hqVMem : MemLp (qV_of_uV κ uV) 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    (hEnergy_M : ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
      ‖j_varpi_to_M (uH τ₂)‖ ^ 2 - ‖j_varpi_to_M (uH τ₁)‖ ^ 2 +
        2 * ∫ r in Set.Icc τ₁ τ₂, aW collW_M κ (hG0 r) (hGj r) (-r / κ) (jV_varpi_to_M (uV r)) (jV_varpi_to_M (uV r)) =
        2 * ∫ r in Set.Icc τ₁ τ₂, f_ϖ1_of_R κ Rfn r (mulV1 (jV_varpi_to_M (uV r))))
    (hEnergy_q : ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
      ‖qH_of_uH κ uH τ₂‖ ^ 2 - ‖qH_of_uH κ uH τ₁‖ ^ 2 +
        2 * ∫ r in Set.Icc τ₁ τ₂, aP κ (hG0 r) (-r / κ) (qV_of_uV κ uV r) (qV_of_uV κ uV r) =
        2 * ∫ r in Set.Icc τ₁ τ₂, f_q_of_sol_R κ uH Rfn r (qV_of_uV κ uV r)) :
    let eHM1 : ℝ → ℝ := fun r => ‖j_varpi_to_M (uH r)‖ ^ 2
    let eQHvarpi : ℝ → ℝ := fun r => ‖qH_of_uH κ uH r‖ ^ 2
    let dVM1 : ℝ → ℝ := fun r => ‖Q1L niceW_freqM (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) (jV_varpi_to_M (uV r)))‖ ^ 2
    let dVvarpi : ℝ → ℝ := fun r => ‖qV_of_uV κ uV r‖ ^ 2
    let srcPR : ℝ → ℝ := fun r => ‖P1L niceW_M (j_varpi_to_M (Rfn r))‖ ^ 2
    let srcQR_VM : ℝ → ℝ := fun r => ‖hm1ToVMDual1 (Q1L niceW_M (j_varpi_to_M (Rfn r)))‖ ^ 2
    let srcQR_Vvarpi : ℝ → ℝ := fun r => ‖hvarpiToVvarpiDual (QL niceW_h (c0 continuous_halfMaxwellian (Rfn r)))‖ ^ 2
    IntegrableOn srcPR (Set.Icc 0 t) ∧ IntegrableOn srcQR_VM (Set.Icc 0 t) ∧
    IntegrableOn srcQR_Vvarpi (Set.Icc 0 t) ∧
    (∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
      (eHM1 τ₂ - eHM1 τ₁) + (2 * bM / κ ^ 2) * ∫ r in Set.Icc τ₁ τ₂, dVM1 r ≤
        ∫ r in Set.Icc τ₁ τ₂,
          ((2 * (7 * (Cb * G) * (1 + Cp)) / κ) * (dVM1 r + Real.sqrt (dVM1 r * eHM1 r)) +
            eHM1 r + srcPR r + (bM / (2 * κ ^ 2)) * dVM1 r + (2 * κ ^ 2 / bM) * srcQR_VM r) ∧
      (eQHvarpi τ₂ - eQHvarpi τ₁) + (1 / κ ^ 2) * ∫ r in Set.Icc τ₁ τ₂, dVvarpi r ≤
        ∫ r in Set.Icc τ₁ τ₂,
          ((2 * (Ch * (Classical.choose collisionFreq_lower_bound)⁻¹) / κ ^ 2) * dVM1 r +
            (C_p2_exact / κ) * Real.sqrt (dVvarpi r * eHM1 r) +
            (2 * (Cb * G * Cs) / κ) * dVvarpi r + (1 / (4 * κ ^ 2)) * dVvarpi r +
            4 * κ ^ 2 * srcQR_Vvarpi r)) := by
  have hm := measurable_clamped t hgc
  have hmj := fun j => measurable_clamped (g := fun s => gradX (g s) j) t (hgjc j)
  obtain ⟨hIntPR, hIntQRM, hIntQRV, hSrcM_ae, hSrcq_ae⟩ :=
    physical_source_pairings_from_single_R κ t bM hκ ht bM_pos Rfn hR uH uV huCompat
  have heHM1_cont : ContinuousOn (fun r => ‖j_varpi_to_M (uH r)‖ ^ 2) (Set.Icc 0 t) :=
    (huH_M_Cont.norm).pow 2
  have hdVM1_int := integrableOn_Q_sh1L_sq (κ := κ) huV_M_Mem
  have hdVvarpi_int : IntegrableOn (fun r => ‖qV_of_uV κ uV r‖ ^ 2) (Set.Icc 0 t) :=
    hqVMem.norm.integrable_sq
  refine ⟨hIntPR, hIntQRM, hIntQRV, ?_⟩
  exact @two_weight_ineqs_from_energies ↥VM1 ↥HM1 ↥Vvarpi ↥Hvarpi ↥(HW unitMaxwellian)
    _ _ _ _ _ _ _ _ _ _ ι_M embedVvarpiToHM
    κ t (Classical.choose collisionFreq_lower_bound) bM Ch
    (2 * (7 * (Cb * G) * (1 + Cp))) C_p2_exact (2 * (Cb * G * Cs)) (Mk G κ) Ch_pos.le
    (fun τ => aW collW_M κ (hG0 τ) (hGj τ) (-τ / κ))
    (fun τ => aP κ (hG0 τ) (-τ / κ))
    (Q1L niceW_freqM) (fun τ => sh1L continuous_freq_mul_unitMaxwellian (-τ / κ))
    (f_M1_of_R κ Rfn)
    (f_q_of_sol_R κ uH Rfn)
    (fun r => j_varpi_to_M (uH r)) (fun r => jV_varpi_to_M (uV r))
    (qH_of_uH κ uH) (qV_of_uV κ uV)
    (fun r => ‖P1L niceW_M (j_varpi_to_M (Rfn r))‖ ^ 2)
    (fun r => ‖hm1ToVMDual1 (Q1L niceW_M (j_varpi_to_M (Rfn r)))‖ ^ 2)
    (fun r => ‖hvarpiToVvarpiDual (QL niceW_h (c0 continuous_halfMaxwellian (Rfn r)))‖ ^ 2)
    (meas_form0 collW_M κ hG0 hGj hm hmj) (fun τ _ => aW_bdd collW_M hκ (hG0 τ) (hGj τ) (-τ / κ))
    (meas_form2 κ hG0 hm) (fun τ _ => aP_bdd hκ (hG0 τ) (-τ / κ))
    (fun τ _ u => aW_M_coer_scaled hκ (hG0 τ) (hGj τ) τ u)
    (fun τ _ q => aP_coer_scaled hκ (hG0 τ) τ q)
    hfM1Mem hfqMem huV_M_Mem hqVMem huCompat_M hEnergy_M hEnergy_q
    heHM1_cont hdVM1_int hdVvarpi_int hIntPR hIntQRM hIntQRV hSrcM_ae hSrcq_ae
    (ae_of_all _ fun r => sheared_embedVvarpiToHM_qV_le κ r (uV r))

private lemma single_source_gronwall_step
    {G κ t δ C_T : ℝ} (hκ : 0 < κ) (ht : 0 < t)
    (g : ℝ → Vec3 → Vec3 → ℝ)
    (hgc : Continuous (fun p : ℝ × Vec3 × Vec3 => g p.1 p.2.1 p.2.2))
    (hgjc : ∀ j : Fin 3, Continuous (fun p : ℝ × Vec3 × Vec3 => gradX (g p.1) j p.2.1 p.2.2))
    (hG0 : ∀ τ, GB G (g (clampT t (t - τ))))
    (hGj : ∀ τ j, GB G (gradX (g (clampT t (t - τ))) j))
    (hGron : TwoWeightGronwallHyp G κ t δ C_T)
    (u₀ : Hvarpi1) (Rfn : ℝ → Hvarpi1) (hR : MemLp Rfn 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    (uH : ℝ → Hvarpi1) (uV : ℝ → Vvarpi1)
    (huH0 : uH 0 = u₀) (hqH0 : qH_of_uH κ uH 0 = QL niceW_h (c0 continuous_halfMaxwellian u₀))
    (huCompat : ∀ᵐ τ ∂(volume.restrict (Set.Icc (0 : ℝ) t)), ι_varpi (uV τ) = uH τ)
    (huV_M_Mem : MemLp (fun r => jV_varpi_to_M (uV r)) 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    (huH_M_Cont : ContinuousOn (fun r => j_varpi_to_M (uH r)) (Set.Icc (0 : ℝ) t))
    (huCompat_M : ∀ᵐ τ ∂(volume.restrict (Set.Icc (0 : ℝ) t)), ι_M (jV_varpi_to_M (uV τ)) = j_varpi_to_M (uH τ))
    (hfM1Mem : MemLp (f_M1_of_R κ Rfn) 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    (hfqMem : MemLp (f_q_of_sol_R κ uH Rfn) 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    (hqVMem : MemLp (qV_of_uV κ uV) 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    (hqHCont : ContinuousOn (qH_of_uH κ uH) (Set.Icc (0 : ℝ) t))
    (hEnergy_M : ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
      ‖j_varpi_to_M (uH τ₂)‖ ^ 2 - ‖j_varpi_to_M (uH τ₁)‖ ^ 2 +
        2 * ∫ r in Set.Icc τ₁ τ₂, aW collW_M κ (hG0 r) (hGj r) (-r / κ) (jV_varpi_to_M (uV r)) (jV_varpi_to_M (uV r)) =
        2 * ∫ r in Set.Icc τ₁ τ₂, f_ϖ1_of_R κ Rfn r (mulV1 (jV_varpi_to_M (uV r))))
    (hEnergy_q : ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
      ‖qH_of_uH κ uH τ₂‖ ^ 2 - ‖qH_of_uH κ uH τ₁‖ ^ 2 +
        2 * ∫ r in Set.Icc τ₁ τ₂, aP κ (hG0 r) (-r / κ) (qV_of_uV κ uV r) (qV_of_uV κ uV r) =
        2 * ∫ r in Set.Icc τ₁ τ₂, f_q_of_sol_R κ uH Rfn r (qV_of_uV κ uV r)) :
    (∀ τ ∈ Set.Icc (0 : ℝ) t,
      ‖j_varpi_to_M (uH τ)‖ ^ 2 + δ * ‖qH_of_uH κ uH τ‖ ^ 2 ≤ C_T * singleSourceRhs κ t δ u₀ Rfn) ∧
    (κ ^ 2)⁻¹ * ∫ r in Set.Icc (0 : ℝ) t,
      (‖Q1L niceW_freqM (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) (jV_varpi_to_M (uV r)))‖ ^ 2 +
        δ * ‖qV_of_uV κ uV r‖ ^ 2) ≤ C_T * singleSourceRhs κ t δ u₀ Rfn := by
  obtain ⟨hIntPR, hIntQRM, hIntQRV, hIneqs⟩ :=
    single_source_ineqs_step hκ ht g hgc hgjc hG0 hGj Rfn hR uH uV huCompat
      huV_M_Mem huH_M_Cont huCompat_M hfM1Mem hfqMem hqVMem hEnergy_M hEnergy_q
  have hClosed := hGron
    (fun r => ‖j_varpi_to_M (uH r)‖ ^ 2) (fun r => ‖qH_of_uH κ uH r‖ ^ 2)
    (fun r => ‖Q1L niceW_freqM (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) (jV_varpi_to_M (uV r)))‖ ^ 2)
    (fun r => ‖qV_of_uV κ uV r‖ ^ 2)
    (fun r => ‖P1L niceW_M (j_varpi_to_M (Rfn r))‖ ^ 2)
    (fun r => ‖hm1ToVMDual1 (Q1L niceW_M (j_varpi_to_M (Rfn r)))‖ ^ 2)
    (fun r => ‖hvarpiToVvarpiDual (QL niceW_h (c0 continuous_halfMaxwellian (Rfn r)))‖ ^ 2)
    ((huH_M_Cont.norm).pow 2) ((hqHCont.norm).pow 2)
    (fun _ _ => ⟨sq_nonneg _, sq_nonneg _, sq_nonneg _, sq_nonneg _,
      sq_nonneg _, sq_nonneg _, sq_nonneg _⟩)
    (integrableOn_Q_sh1L_sq (κ := κ) huV_M_Mem) hqVMem.norm.integrable_sq
    hIntPR hIntQRM hIntQRV hIneqs
  rw [huH0, hqH0] at hClosed
  exact hClosed

private lemma hLions_on_submodules
    {EV EH : Type} [NormedAddCommGroup EV] [InnerProductSpace ℝ EV] [CompleteSpace EV]
    [NormedAddCommGroup EH] [InnerProductSpace ℝ EH] [CompleteSpace EH]
    (SV : Submodule ℝ EV) (hSV : IsClosed (SV : Set EV)) [TopologicalSpace.SeparableSpace ↥SV]
    (SH : Submodule ℝ EH) (hSH : IsClosed (SH : Set EH)) [TopologicalSpace.SeparableSpace ↥SH]
    (hLions : LionsTripleInput)
    (ι : ↥SV →L[ℝ] ↥SH) (t : ℝ) (a : ℝ → ↥SV →L[ℝ] ↥SV →L[ℝ] ℝ) (f : ℝ → StrongDual ℝ ↥SV)
    (hDense : DenseRange ι) (hInj : Function.Injective ι) (ht : 0 < t)
    (hForm : ∃ M α ω : ℝ, 0 ≤ M ∧ 0 < α ∧
      (∀ u w : ↥SV, Measurable (fun τ => a τ u w)) ∧
      (∀ τ ∈ Set.Icc (0 : ℝ) t, ∀ u w : ↥SV, |a τ u w| ≤ M * ‖u‖ * ‖w‖) ∧
      (∀ τ ∈ Set.Icc (0 : ℝ) t, ∀ u : ↥SV, α * ‖u‖ ^ 2 ≤ a τ u u + ω * ‖ι u‖ ^ 2))
    (hf : MemLp f 2 (volume.restrict (Set.Icc (0 : ℝ) t))) :
    @Nonempty (@CitedLionsHilbertTriple ↥SV ↥SH _ _
      (completeSpace_closed_submodule SV hSV) _ _ _
      (completeSpace_closed_submodule SH hSH) _ ι t a f) :=
  @hLions ↥SV ↥SH _ _ (completeSpace_closed_submodule SV hSV) _ _ _
    (completeSpace_closed_submodule SH hSH) _ ι t a f hDense hInj ht hForm hf

private lemma hLions_solve_on_submodules
    {EV EH : Type} [NormedAddCommGroup EV] [InnerProductSpace ℝ EV] [CompleteSpace EV]
    [NormedAddCommGroup EH] [InnerProductSpace ℝ EH] [CompleteSpace EH]
    (SV : Submodule ℝ EV) (hSV : IsClosed (SV : Set EV)) [TopologicalSpace.SeparableSpace ↥SV]
    (SH : Submodule ℝ EH) (hSH : IsClosed (SH : Set EH)) [TopologicalSpace.SeparableSpace ↥SH]
    (hLions : LionsTripleInput)
    (ι : ↥SV →L[ℝ] ↥SH) (t : ℝ) (a : ℝ → ↥SV →L[ℝ] ↥SV →L[ℝ] ℝ) (f : ℝ → StrongDual ℝ ↥SV)
    (hDense : DenseRange ι) (hInj : Function.Injective ι) (ht : 0 < t)
    (hForm : ∃ M α ω : ℝ, 0 ≤ M ∧ 0 < α ∧
      (∀ u w : ↥SV, Measurable (fun τ => a τ u w)) ∧
      (∀ τ ∈ Set.Icc (0 : ℝ) t, ∀ u w : ↥SV, |a τ u w| ≤ M * ‖u‖ * ‖w‖) ∧
      (∀ τ ∈ Set.Icc (0 : ℝ) t, ∀ u : ↥SV, α * ‖u‖ ^ 2 ≤ a τ u u + ω * ‖ι u‖ ^ 2))
    (hf : MemLp f 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    (u₀ : ↥SH) :
    ∃ (uH : ℝ → ↥SH) (uV : ℝ → ↥SV),
      MemLp uV 2 (volume.restrict (Set.Icc (0 : ℝ) t)) ∧
      ContinuousOn uH (Set.Icc (0 : ℝ) t) ∧
      uH 0 = u₀ ∧
      (∀ᵐ τ ∂(volume.restrict (Set.Icc (0 : ℝ) t)), ι (uV τ) = uH τ) ∧
      (∀ w : ↥SV, ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
        inner ℝ (uH τ₂) (ι w) - inner ℝ (uH τ₁) (ι w) +
          ∫ r in Set.Icc τ₁ τ₂, a r (uV r) w = ∫ r in Set.Icc τ₁ τ₂, f r w) ∧
      (∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
        ‖uH τ₂‖ ^ 2 - ‖uH τ₁‖ ^ 2 + 2 * ∫ r in Set.Icc τ₁ τ₂, a r (uV r) (uV r) =
          2 * ∫ r in Set.Icc τ₁ τ₂, f r (uV r)) ∧
      (∀ (uH' : ℝ → ↥SH) (uV' : ℝ → ↥SV),
        MemLp uV' 2 (volume.restrict (Set.Icc (0 : ℝ) t)) →
        ContinuousOn uH' (Set.Icc (0 : ℝ) t) →
        uH' 0 = u₀ →
        (∀ᵐ τ ∂(volume.restrict (Set.Icc (0 : ℝ) t)), ι (uV' τ) = uH' τ) →
        (∀ w : ↥SV, ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
          inner ℝ (uH' τ₂) (ι w) - inner ℝ (uH' τ₁) (ι w) +
            ∫ r in Set.Icc τ₁ τ₂, a r (uV' r) w = ∫ r in Set.Icc τ₁ τ₂, f r w) →
        ∀ τ ∈ Set.Icc (0 : ℝ) t, uH' τ = uH τ) := by
  let L := Classical.choice
    (hLions_on_submodules SV hSV SH hSH hLions ι t a f hDense hInj ht hForm hf)
  exact @CitedLionsHilbertTriple.exists_unique_weak_sol ↥SV ↥SH _ _
    (completeSpace_closed_submodule SV hSV) _ _ _ (completeSpace_closed_submodule SH hSH) _
    ι t a f L u₀

private lemma hLions_energy_id_on_submodules
    {EV EH : Type} [NormedAddCommGroup EV] [InnerProductSpace ℝ EV] [CompleteSpace EV]
    [NormedAddCommGroup EH] [InnerProductSpace ℝ EH] [CompleteSpace EH]
    (SV : Submodule ℝ EV) (hSV : IsClosed (SV : Set EV)) [TopologicalSpace.SeparableSpace ↥SV]
    (SH : Submodule ℝ EH) (hSH : IsClosed (SH : Set EH)) [TopologicalSpace.SeparableSpace ↥SH]
    (hLions : LionsTripleInput)
    (ι : ↥SV →L[ℝ] ↥SH) (t : ℝ) (a : ℝ → ↥SV →L[ℝ] ↥SV →L[ℝ] ℝ) (f : ℝ → StrongDual ℝ ↥SV)
    (hDense : DenseRange ι) (hInj : Function.Injective ι) (ht : 0 < t)
    (hForm : ∃ M α ω : ℝ, 0 ≤ M ∧ 0 < α ∧
      (∀ u w : ↥SV, Measurable (fun τ => a τ u w)) ∧
      (∀ τ ∈ Set.Icc (0 : ℝ) t, ∀ u w : ↥SV, |a τ u w| ≤ M * ‖u‖ * ‖w‖) ∧
      (∀ τ ∈ Set.Icc (0 : ℝ) t, ∀ u : ↥SV, α * ‖u‖ ^ 2 ≤ a τ u u + ω * ‖ι u‖ ^ 2))
    (hf : MemLp f 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    (u₀ : ↥SH) (uH' : ℝ → ↥SH) (uV' : ℝ → ↥SV)
    (huV' : MemLp uV' 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    (huH' : ContinuousOn uH' (Set.Icc (0 : ℝ) t))
    (hu0 : uH' 0 = u₀)
    (hCompat : ∀ᵐ τ ∂(volume.restrict (Set.Icc (0 : ℝ) t)), ι (uV' τ) = uH' τ)
    (hWeak : ∀ w : ↥SV, ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
      inner ℝ (uH' τ₂) (ι w) - inner ℝ (uH' τ₁) (ι w) +
        ∫ r in Set.Icc τ₁ τ₂, a r (uV' r) w = ∫ r in Set.Icc τ₁ τ₂, f r w) :
    ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
      ‖uH' τ₂‖ ^ 2 - ‖uH' τ₁‖ ^ 2 +
        2 * ∫ r in Set.Icc τ₁ τ₂, a r (uV' r) (uV' r) =
        2 * ∫ r in Set.Icc τ₁ τ₂, f r (uV' r) := by
  let L := Classical.choice
    (hLions_on_submodules SV hSV SH hSH hLions ι t a f hDense hInj ht hForm hf)
  exact @citedLions_energy_identity_of_weak_sol ↥SV ↥SH _ _
    (completeSpace_closed_submodule SV hSV) _ _ _ (completeSpace_closed_submodule SH hSH) _
    ι t a f L u₀ uH' uV' huV' huH' hu0 hCompat hWeak

private local instance instSeparableVM1 : TopologicalSpace.SeparableSpace VM1 :=
  separableSpace_HW1 _ continuous_freq_mul_unitMaxwellian

private local instance instSeparableHM1 : TopologicalSpace.SeparableSpace HM1 :=
  separableSpace_HW1 _ continuous_unitMaxwellian

private local instance instSeparableVvarpi1 : TopologicalSpace.SeparableSpace Vvarpi1 :=
  separableSpace_HW1 _ continuous_freq_mul_halfMaxwellian

private local instance instSeparableHvarpi1 : TopologicalSpace.SeparableSpace Hvarpi1 :=
  separableSpace_HW1 _ continuous_halfMaxwellian

private local instance instSeparableVvarpi : TopologicalSpace.SeparableSpace Vvarpi :=
  separableSpace_HW _ continuous_freq_mul_halfMaxwellian

private local instance instSeparableHvarpi : TopologicalSpace.SeparableSpace Hvarpi :=
  separableSpace_HW _ continuous_halfMaxwellian

private lemma lions_VM1_energy_id
    {G κ t : ℝ} (hG : 0 ≤ G) (hκ : 0 < κ) (hκ0 : κ ≤ kap0 G) (ht : 0 < t)
    (hLions : LionsTripleInput)
    (g : ℝ → Vec3 → Vec3 → ℝ)
    (hgc : Continuous (fun p : ℝ × Vec3 × Vec3 => g p.1 p.2.1 p.2.2))
    (hgjc : ∀ j : Fin 3, Continuous (fun p : ℝ × Vec3 × Vec3 => gradX (g p.1) j p.2.1 p.2.2))
    (hG0 : ∀ τ, GB G (g (clampT t (t - τ))))
    (hGj : ∀ τ j, GB G (gradX (g (clampT t (t - τ))) j))
    (f_M1 : ℝ → StrongDual ℝ VM1)
    (hfM1Mem : MemLp f_M1 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    (u₀ : HM1) (uH' : ℝ → HM1) (uV' : ℝ → VM1)
    (huV' : MemLp uV' 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    (huH' : ContinuousOn uH' (Set.Icc (0 : ℝ) t))
    (hu0 : uH' 0 = u₀)
    (hCompat : ∀ᵐ τ ∂(volume.restrict (Set.Icc (0 : ℝ) t)), ι_M (uV' τ) = uH' τ)
    (hWeak : ∀ w : VM1, ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
      inner ℝ (uH' τ₂) (ι_M w) - inner ℝ (uH' τ₁) (ι_M w) +
        ∫ r in Set.Icc τ₁ τ₂, aW collW_M κ (hG0 r) (hGj r) (-r / κ) (uV' r) w =
        ∫ r in Set.Icc τ₁ τ₂, f_M1 r w) :
    ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
      ‖uH' τ₂‖ ^ 2 - ‖uH' τ₁‖ ^ 2 +
        2 * ∫ r in Set.Icc τ₁ τ₂, aW collW_M κ (hG0 r) (hGj r) (-r / κ) (uV' r) (uV' r) =
        2 * ∫ r in Set.Icc τ₁ τ₂, f_M1 r (uV' r) := by
  have hM0 : 0 ≤ Mk G κ := (Mk_parts hG hκ).2.2
  have hα0 : 0 < ak κ := (ak_parts hκ).1
  have hm := measurable_clamped t hgc
  have hmj := fun j => measurable_clamped (g := fun s => gradX (g s) j) t (hgjc j)
  exact hLions_energy_id_on_submodules
    (HW1Submodule _ continuous_freq_mul_unitMaxwellian) (Submodule.isClosed_topologicalClosure _)
    (HW1Submodule _ continuous_unitMaxwellian) (Submodule.isClosed_topologicalClosure _)
    hLions ι_M t (fun τ => aW collW_M κ (hG0 τ) (hGj τ) (-τ / κ)) f_M1
    ι_M_denseRange ι_M_injective ht
    ⟨Mk G κ, ak κ, ok G κ, hM0, hα0, meas_form0 collW_M κ hG0 hGj hm hmj,
      fun τ _ => aW_bdd collW_M hκ (hG0 τ) (hGj τ) (-τ / κ),
      fun τ _ => aW_M_garding hκ hκ0 (hG0 τ) (hGj τ) (-τ / κ)⟩ hfM1Mem
    u₀ uH' uV' huV' huH' hu0 hCompat hWeak

private lemma lions_Vvarpi1_solve
    {G κ t : ℝ} (hG : 0 ≤ G) (hκ : 0 < κ) (hκ0 : κ ≤ kap0 G) (ht : 0 < t)
    (hLions : LionsTripleInput)
    (g : ℝ → Vec3 → Vec3 → ℝ)
    (hgc : Continuous (fun p : ℝ × Vec3 × Vec3 => g p.1 p.2.1 p.2.2))
    (hgjc : ∀ j : Fin 3, Continuous (fun p : ℝ × Vec3 × Vec3 => gradX (g p.1) j p.2.1 p.2.2))
    (hG0 : ∀ τ, GB G (g (clampT t (t - τ))))
    (hGj : ∀ τ j, GB G (gradX (g (clampT t (t - τ))) j))
    (f_1 : ℝ → StrongDual ℝ Vvarpi1)
    (hf1Mem : MemLp f_1 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    (u₀ : Hvarpi1) :
    ∃ (uH : ℝ → Hvarpi1) (uV : ℝ → Vvarpi1),
      MemLp uV 2 (volume.restrict (Set.Icc (0 : ℝ) t)) ∧
      ContinuousOn uH (Set.Icc (0 : ℝ) t) ∧
      uH 0 = u₀ ∧
      (∀ᵐ τ ∂(volume.restrict (Set.Icc (0 : ℝ) t)), ι_varpi (uV τ) = uH τ) ∧
      (∀ w : Vvarpi1, ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
        inner ℝ (uH τ₂) (ι_varpi w) - inner ℝ (uH τ₁) (ι_varpi w) +
          ∫ r in Set.Icc τ₁ τ₂, aW collW_h κ (hG0 r) (hGj r) (-r / κ) (uV r) w =
          ∫ r in Set.Icc τ₁ τ₂, f_1 r w) ∧
      (∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
        ‖uH τ₂‖ ^ 2 - ‖uH τ₁‖ ^ 2 +
          2 * ∫ r in Set.Icc τ₁ τ₂, aW collW_h κ (hG0 r) (hGj r) (-r / κ) (uV r) (uV r) =
          2 * ∫ r in Set.Icc τ₁ τ₂, f_1 r (uV r)) ∧
      (∀ (uH' : ℝ → Hvarpi1) (uV' : ℝ → Vvarpi1),
        MemLp uV' 2 (volume.restrict (Set.Icc (0 : ℝ) t)) →
        ContinuousOn uH' (Set.Icc (0 : ℝ) t) →
        uH' 0 = u₀ →
        (∀ᵐ τ ∂(volume.restrict (Set.Icc (0 : ℝ) t)), ι_varpi (uV' τ) = uH' τ) →
        (∀ w : Vvarpi1, ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
          inner ℝ (uH' τ₂) (ι_varpi w) - inner ℝ (uH' τ₁) (ι_varpi w) +
            ∫ r in Set.Icc τ₁ τ₂, aW collW_h κ (hG0 r) (hGj r) (-r / κ) (uV' r) w =
            ∫ r in Set.Icc τ₁ τ₂, f_1 r w) →
        ∀ τ ∈ Set.Icc (0 : ℝ) t, uH' τ = uH τ) := by
  have hM0 : 0 ≤ Mk G κ := (Mk_parts hG hκ).2.2
  have hα0 : 0 < ak κ := (ak_parts hκ).1
  have hm := measurable_clamped t hgc
  have hmj := fun j => measurable_clamped (g := fun s => gradX (g s) j) t (hgjc j)
  exact hLions_solve_on_submodules
    (HW1Submodule _ continuous_freq_mul_halfMaxwellian) (Submodule.isClosed_topologicalClosure _)
    (HW1Submodule _ continuous_halfMaxwellian) (Submodule.isClosed_topologicalClosure _)
    hLions ι_varpi t (fun τ => aW collW_h κ (hG0 τ) (hGj τ) (-τ / κ)) f_1
    ι_varpi_denseRange ι_varpi_injective ht
    ⟨Mk G κ, ak κ, ok G κ, hM0, hα0, meas_form0 collW_h κ hG0 hGj hm hmj,
      fun τ _ => aW_bdd collW_h hκ (hG0 τ) (hGj τ) (-τ / κ),
      fun τ _ => aW_h_garding hκ hκ0 (hG0 τ) (hGj τ) (-τ / κ)⟩ hf1Mem u₀

private lemma lions_Vvarpi_triple
    {G κ t : ℝ} (hG : 0 ≤ G) (hκ : 0 < κ) (hκ0 : κ ≤ kap0 G) (ht : 0 < t)
    (hLions : LionsTripleInput)
    (g : ℝ → Vec3 → Vec3 → ℝ)
    (hgc : Continuous (fun p : ℝ × Vec3 × Vec3 => g p.1 p.2.1 p.2.2))
    (hG0 : ∀ τ, GB G (g (clampT t (t - τ))))
    (f_0 : ℝ → StrongDual ℝ Vvarpi)
    (hf0Mem : MemLp f_0 2 (volume.restrict (Set.Icc (0 : ℝ) t))) :
    Nonempty (CitedLionsHilbertTriple Vvarpi Hvarpi ι0_varpi t
      (fun τ => aP κ (hG0 τ) (-τ / κ)) f_0) := by
  have hM0 : 0 ≤ Mk G κ := (Mk_parts hG hκ).2.2
  have hα0 : 0 < ak κ := (ak_parts hκ).1
  have hm := measurable_clamped t hgc
  exact hLions Vvarpi Hvarpi ι0_varpi t (fun τ => aP κ (hG0 τ) (-τ / κ)) f_0
    ι0_varpi_denseRange ι0_varpi_injective ht
    ⟨Mk G κ, ak κ, ok G κ, hM0, hα0, meas_form2 κ hG0 hm,
      fun τ _ => aP_bdd hκ (hG0 τ) (-τ / κ),
      fun τ _ => aP_garding hκ hκ0 (hG0 τ) (-τ / κ)⟩ hf0Mem

private lemma comp_memLp_apply {α E F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {f : α → E} {p : ENNReal} (hf : MemLp f p μ) :
    MemLp (fun r => L (f r)) p μ :=
  L.comp_memLp' hf

private lemma single_source_M_transfer
    {G κ t : ℝ} (hG : 0 ≤ G) (hκ : 0 < κ) (hκ0 : κ ≤ kap0 G) (ht : 0 < t)
    (hLions : LionsTripleInput)
    (g : ℝ → Vec3 → Vec3 → ℝ)
    (hgc : Continuous (fun p : ℝ × Vec3 × Vec3 => g p.1 p.2.1 p.2.2))
    (hgjc : ∀ j : Fin 3, Continuous (fun p : ℝ × Vec3 × Vec3 => gradX (g p.1) j p.2.1 p.2.2))
    (hG0 : ∀ τ, GB G (g (clampT t (t - τ))))
    (hGj : ∀ τ j, GB G (gradX (g (clampT t (t - τ))) j))
    (u₀ : Hvarpi1) (Rfn : ℝ → Hvarpi1)
    (hR : MemLp Rfn 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    (uH : ℝ → Hvarpi1) (uV : ℝ → Vvarpi1)
    (huVMem : MemLp uV 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    (huHCont : ContinuousOn uH (Set.Icc (0 : ℝ) t))
    (huH0 : uH 0 = u₀)
    (huCompat : ∀ᵐ τ ∂(volume.restrict (Set.Icc (0 : ℝ) t)), ι_varpi (uV τ) = uH τ)
    (huWeak : ∀ w : Vvarpi1, ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
      inner ℝ (uH τ₂) (ι_varpi w) - inner ℝ (uH τ₁) (ι_varpi w) +
        ∫ r in Set.Icc τ₁ τ₂, aW collW_h κ (hG0 r) (hGj r) (-r / κ) (uV r) w =
        ∫ r in Set.Icc τ₁ τ₂, f_ϖ1_of_R κ Rfn r w) :
    MemLp (f_M1_of_R κ Rfn) 2 (volume.restrict (Set.Icc (0 : ℝ) t)) ∧
    MemLp (fun r => jV_varpi_to_M (uV r)) 2 (volume.restrict (Set.Icc (0 : ℝ) t)) ∧
    ContinuousOn (fun r => j_varpi_to_M (uH r)) (Set.Icc (0 : ℝ) t) ∧
    (∀ᵐ τ ∂(volume.restrict (Set.Icc (0 : ℝ) t)), ι_M (jV_varpi_to_M (uV τ)) = j_varpi_to_M (uH τ)) ∧
    (∀ w : VM1, ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
      inner ℝ (j_varpi_to_M (uH τ₂)) (ι_M w) - inner ℝ (j_varpi_to_M (uH τ₁)) (ι_M w) +
        ∫ r in Set.Icc τ₁ τ₂, aW collW_M κ (hG0 r) (hGj r) (-r / κ) (jV_varpi_to_M (uV r)) w =
        ∫ r in Set.Icc τ₁ τ₂, f_ϖ1_of_R κ Rfn r (mulV1 w)) ∧
    (∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
      ‖j_varpi_to_M (uH τ₂)‖ ^ 2 - ‖j_varpi_to_M (uH τ₁)‖ ^ 2 +
        2 * ∫ r in Set.Icc τ₁ τ₂, aW collW_M κ (hG0 r) (hGj r) (-r / κ) (jV_varpi_to_M (uV r)) (jV_varpi_to_M (uV r)) =
        2 * ∫ r in Set.Icc τ₁ τ₂, f_ϖ1_of_R κ Rfn r (mulV1 (jV_varpi_to_M (uV r)))) := by
  have hfM1Mem : MemLp (f_M1_of_R κ Rfn) 2 (volume.restrict (Set.Icc (0 : ℝ) t)) :=
    memLp_f_M1_of_R κ t Rfn hR
  have huV_M_Mem : MemLp (fun r => jV_varpi_to_M (uV r)) 2 (volume.restrict (Set.Icc (0 : ℝ) t)) :=
    comp_memLp_apply jV_varpi_to_M huVMem
  have huH_M_Cont : ContinuousOn (fun r => j_varpi_to_M (uH r)) (Set.Icc (0 : ℝ) t) :=
    j_varpi_to_M.continuous.comp_continuousOn huHCont
  have huCompat_M : ∀ᵐ τ ∂(volume.restrict (Set.Icc (0 : ℝ) t)),
      ι_M (jV_varpi_to_M (uV τ)) = j_varpi_to_M (uH τ) := by
    filter_upwards [huCompat] with τ hτ
    rw [compat_j_embedding, hτ]
  have hWeak_M : ∀ w : VM1, ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
      inner ℝ (j_varpi_to_M (uH τ₂)) (ι_M w) - inner ℝ (j_varpi_to_M (uH τ₁)) (ι_M w) +
        ∫ r in Set.Icc τ₁ τ₂, aW collW_M κ (hG0 r) (hGj r) (-r / κ) (jV_varpi_to_M (uV r)) w =
        ∫ r in Set.Icc τ₁ τ₂, f_M1_of_R κ Rfn r w := by
    intro w τ₁ τ₂ h1 h12 h2
    have hwk := huWeak (mulV1 w) τ₁ τ₂ h1 h12 h2
    have hA_eq : (∫ r in Set.Icc τ₁ τ₂, aW collW_M κ (hG0 r) (hGj r) (-r / κ) (jV_varpi_to_M (uV r)) w) =
        ∫ r in Set.Icc τ₁ τ₂, aW collW_h κ (hG0 r) (hGj r) (-r / κ) (uV r) (mulV1 w) :=
      congrArg (fun F : ℝ → ℝ => ∫ r in Set.Icc τ₁ τ₂, F r)
        (funext fun r => (aW_compat κ (hG0 r) (hGj r) (-r / κ) (uV r) w).symm)
    rw [← inner_mulV1 (uH τ₂) w, ← inner_mulV1 (uH τ₁) w, hA_eq]
    exact hwk
  have hEnergy_M := lions_VM1_energy_id hG hκ hκ0 ht hLions g hgc hgjc hG0 hGj (f_M1_of_R κ Rfn) hfM1Mem
    (j_varpi_to_M u₀) (fun r => j_varpi_to_M (uH r)) (fun r => jV_varpi_to_M (uV r))
    huV_M_Mem huH_M_Cont (congrArg j_varpi_to_M huH0) huCompat_M hWeak_M
  exact ⟨hfM1Mem, huV_M_Mem, huH_M_Cont, huCompat_M, hWeak_M, hEnergy_M⟩

private lemma single_source_q_step
    {T G κ t : ℝ} (hG : 0 ≤ G) (hκ : 0 < κ) (hκ0 : κ ≤ lemma62_kappa0 G) (ht : 0 < t) (htT : t ≤ T)
    (hLions : LionsTripleInput)
    (g : ℝ → Vec3 → Vec3 → ℝ)
    (hgc : Continuous (fun p : ℝ × Vec3 × Vec3 => g p.1 p.2.1 p.2.2))
    (hgcd : ∀ s v, ContDiff ℝ 1 (fun x : Vec3 => g s x v))
    (hgjc : ∀ j : Fin 3, Continuous (fun p : ℝ × Vec3 × Vec3 => gradX (g p.1) j p.2.1 p.2.2))
    (hgb : ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ x v : Vec3, (1 + norm3 v) ^ 4 * |g s x v| ≤ G)
    (hgjb : ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ j : Fin 3, ∀ x v : Vec3,
      (1 + norm3 v) ^ 4 * |gradX (g s) j x v| ≤ G)
    (u₀ : Hvarpi1) (Rfn : ℝ → Hvarpi1) (hR : MemLp Rfn 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    (hf0Mem : MemLp (f_ϖ0_of_R κ Rfn) 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    (uH : ℝ → Hvarpi1) (uV : ℝ → Vvarpi1)
    (huVMem : MemLp uV 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    (huHCont : ContinuousOn uH (Set.Icc (0 : ℝ) t))
    (huH0 : uH 0 = u₀)
    (huCompat : ∀ᵐ τ ∂(volume.restrict (Set.Icc (0 : ℝ) t)), ι_varpi (uV τ) = uH τ)
    (huWeak : ∀ w : Vvarpi1, ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
      let hG0 : ∀ τ, GB G (g (clampT t (t - τ))) := fun τ =>
        gb_of_continuous hgc (clampT t (t - τ))
          (hgb (clampT t (t - τ)) ⟨(clampT_mem ht (t - τ)).1, (clampT_mem ht (t - τ)).2.trans htT⟩)
      let hGj : ∀ τ j, GB G (gradX (g (clampT t (t - τ))) j) := fun τ j =>
        gb_of_continuous (g := fun s => gradX (g s) j) (hgjc j) (clampT t (t - τ))
          (hgjb (clampT t (t - τ)) ⟨(clampT_mem ht (t - τ)).1, (clampT_mem ht (t - τ)).2.trans htT⟩ j)
      inner ℝ (uH τ₂) (ι_varpi w) - inner ℝ (uH τ₁) (ι_varpi w) +
        ∫ r in Set.Icc τ₁ τ₂, aW collW_h κ (hG0 r) (hGj r) (-r / κ) (uV r) w =
        ∫ r in Set.Icc τ₁ τ₂, f_ϖ1_of_R κ Rfn r w) :
    let hG0 : ∀ τ, GB G (g (clampT t (t - τ))) := fun τ =>
      gb_of_continuous hgc (clampT t (t - τ))
        (hgb (clampT t (t - τ)) ⟨(clampT_mem ht (t - τ)).1, (clampT_mem ht (t - τ)).2.trans htT⟩)
    MemLp (f_q_of_sol_R κ uH Rfn) 2 (volume.restrict (Set.Icc (0 : ℝ) t)) ∧
    MemLp (qV_of_uV κ uV) 2 (volume.restrict (Set.Icc (0 : ℝ) t)) ∧
    ContinuousOn (qH_of_uH κ uH) (Set.Icc (0 : ℝ) t) ∧
    qH_of_uH κ uH 0 = QL niceW_h (c0 continuous_halfMaxwellian u₀) ∧
    (∀ w : Vvarpi, ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
      inner ℝ (qH_of_uH κ uH τ₂) (ι0_varpi w) - inner ℝ (qH_of_uH κ uH τ₁) (ι0_varpi w) +
        ∫ r in Set.Icc τ₁ τ₂, aP κ (hG0 r) (-r / κ) (qV_of_uV κ uV r) w =
        ∫ r in Set.Icc τ₁ τ₂, f_q_of_sol_R κ uH Rfn r w) ∧
    (∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
      ‖qH_of_uH κ uH τ₂‖ ^ 2 - ‖qH_of_uH κ uH τ₁‖ ^ 2 +
        2 * ∫ r in Set.Icc τ₁ τ₂, aP κ (hG0 r) (-r / κ) (qV_of_uV κ uV r) (qV_of_uV κ uV r) =
        2 * ∫ r in Set.Icc τ₁ τ₂, f_q_of_sol_R κ uH Rfn r (qV_of_uV κ uV r)) := by
  intro hG0
  have hgb_t : ∀ s ∈ Set.Icc (0 : ℝ) t, ∀ x v : Vec3, (1 + norm3 v) ^ 4 * |g s x v| ≤ G :=
    fun s hs => hgb s ⟨hs.1, hs.2.trans htT⟩
  have hgjb_t : ∀ s ∈ Set.Icc (0 : ℝ) t, ∀ j : Fin 3, ∀ x v : Vec3,
      (1 + norm3 v) ^ 4 * |gradX (g s) j x v| ≤ G :=
    fun s hs => hgjb s ⟨hs.1, hs.2.trans htT⟩
  obtain ⟨Mf, αf, ωf, hMf0, hαf0, hafMeas, hafBd, hafGard⟩ :=
    aFull_measurable_bounded_garding hG hκ hκ0 ht g hgc hgb_t
  let L_full : CitedLionsHilbertTriple Vvarpi Hvarpi ι0_varpi t
      (fun τ => aFull κ (hG0 τ) (-τ / κ)) (f_ϖ0_of_R κ Rfn) :=
    Classical.choice (hLions Vvarpi Hvarpi ι0_varpi t
      (fun τ => aFull κ (hG0 τ) (-τ / κ)) (f_ϖ0_of_R κ Rfn)
      ι0_varpi_denseRange ι0_varpi_injective ht
      ⟨Mf, αf, ωf, hMf0, hαf0, hafMeas, hafBd, hafGard⟩ hf0Mem)
  obtain ⟨hfqMem, hqVMem, hqHCont, hqH0, hqCompat, hqWeak⟩ :=
    projected_Q_weak_eq_of_Hvarpi1_weak_sol hG hκ ht g hgc hgcd hgjc hgb_t hgjb_t
      u₀ Rfn hR L_full uH uV huVMem huHCont huH0 huCompat huWeak
  let L0 := Classical.choice
    (lions_Vvarpi_triple hG hκ hκ0 ht hLions g hgc hG0 (f_q_of_sol_R κ uH Rfn) hfqMem)
  have hEnergy_q := citedLions_energy_identity_of_weak_sol L0 (QL niceW_h (c0 continuous_halfMaxwellian u₀))
    (qH_of_uH κ uH) (qV_of_uV κ uV) hqVMem hqHCont hqH0 hqCompat hqWeak
  exact ⟨hfqMem, hqVMem, hqHCont, hqH0, hqWeak, hEnergy_q⟩

/-- The adjoint problem for one initial datum `u₀ : Hvarpi1` and one source `R ∈ L²([0, t], H_ϖ^1)`:
1. the weak equation in `(V_ϖ^1, H_ϖ^1)` with form `aW collW_h` and forcing `f_ϖ1_of_R κ R` has a unique solution
   `(uH, uV)`;
2. the images of `(uH, uV)` in `(V_M^1, H_M^1)` solve the corresponding equation with the weight `M`;
3. the projected pair `(qH_of_uH κ uH, qV_of_uV κ uV)` solves the projected equation in `(V_ϖ, H_ϖ)` with the forcing
   `f_q_of_sol_R κ uH R`;
4. both inequalities of `(6.8)` hold. -/
theorem single_source_adjoint_solution_and_6_8
    {T G κ t δ C_T : ℝ} (hG : 0 ≤ G) (hκ : 0 < κ) (hκ0 : κ ≤ lemma62_kappa0 G)
    (ht : 0 < t) (htT : t ≤ T)
    (hGron : TwoWeightGronwallHyp G κ t δ C_T)
    (hLions : LionsTripleInput)
    (g : ℝ → Vec3 → Vec3 → ℝ)
    (hgc : Continuous (fun p : ℝ × Vec3 × Vec3 => g p.1 p.2.1 p.2.2))
    (hgcd : ∀ s v, ContDiff ℝ 1 (fun x : Vec3 => g s x v))
    (hgjc : ∀ j : Fin 3, Continuous (fun p : ℝ × Vec3 × Vec3 => gradX (g p.1) j p.2.1 p.2.2))
    (hgb : ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ x v : Vec3, (1 + norm3 v) ^ 4 * |g s x v| ≤ G)
    (hgjb : ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ j : Fin 3, ∀ x v : Vec3,
      (1 + norm3 v) ^ 4 * |gradX (g s) j x v| ≤ G)
    (u₀ : Hvarpi1) (Rfn : ℝ → Hvarpi1) (hR : MemLp Rfn 2 (volume.restrict (Set.Icc (0 : ℝ) t))) :
    let hG0 : ∀ τ, GB G (g (clampT t (t - τ))) := fun τ =>
      gb_of_continuous hgc (clampT t (t - τ))
        (hgb (clampT t (t - τ)) ⟨(clampT_mem ht (t - τ)).1, (clampT_mem ht (t - τ)).2.trans htT⟩)
    let hGj : ∀ τ j, GB G (gradX (g (clampT t (t - τ))) j) := fun τ j =>
      gb_of_continuous (g := fun s => gradX (g s) j) (hgjc j) (clampT t (t - τ))
        (hgjb (clampT t (t - τ)) ⟨(clampT_mem ht (t - τ)).1, (clampT_mem ht (t - τ)).2.trans htT⟩ j)
    ∃ (uH : ℝ → Hvarpi1) (uV : ℝ → Vvarpi1),
      MemLp uV 2 (volume.restrict (Set.Icc (0 : ℝ) t)) ∧
      ContinuousOn uH (Set.Icc (0 : ℝ) t) ∧
      uH 0 = u₀ ∧
      (∀ᵐ τ ∂(volume.restrict (Set.Icc (0 : ℝ) t)), ι_varpi (uV τ) = uH τ) ∧
      (∀ w : Vvarpi1, ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
        inner ℝ (uH τ₂) (ι_varpi w) - inner ℝ (uH τ₁) (ι_varpi w) +
          ∫ r in Set.Icc τ₁ τ₂, aW collW_h κ (hG0 r) (hGj r) (-r / κ) (uV r) w =
          ∫ r in Set.Icc τ₁ τ₂, f_ϖ1_of_R κ Rfn r w) ∧
      (∀ (uH' : ℝ → Hvarpi1) (uV' : ℝ → Vvarpi1),
        MemLp uV' 2 (volume.restrict (Set.Icc (0 : ℝ) t)) →
        ContinuousOn uH' (Set.Icc (0 : ℝ) t) →
        uH' 0 = u₀ →
        (∀ᵐ τ ∂(volume.restrict (Set.Icc (0 : ℝ) t)), ι_varpi (uV' τ) = uH' τ) →
        (∀ w : Vvarpi1, ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
          inner ℝ (uH' τ₂) (ι_varpi w) - inner ℝ (uH' τ₁) (ι_varpi w) +
            ∫ r in Set.Icc τ₁ τ₂, aW collW_h κ (hG0 r) (hGj r) (-r / κ) (uV' r) w =
            ∫ r in Set.Icc τ₁ τ₂, f_ϖ1_of_R κ Rfn r w) →
        ∀ τ ∈ Set.Icc (0 : ℝ) t, uH' τ = uH τ) ∧
      (∀ w : VM1, ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
        inner ℝ (j_varpi_to_M (uH τ₂)) (ι_M w) - inner ℝ (j_varpi_to_M (uH τ₁)) (ι_M w) +
          ∫ r in Set.Icc τ₁ τ₂, aW collW_M κ (hG0 r) (hGj r) (-r / κ) (jV_varpi_to_M (uV r)) w =
          ∫ r in Set.Icc τ₁ τ₂, f_ϖ1_of_R κ Rfn r (mulV1 w)) ∧
      (∀ w : Vvarpi, ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
        inner ℝ (qH_of_uH κ uH τ₂) (ι0_varpi w) - inner ℝ (qH_of_uH κ uH τ₁) (ι0_varpi w) +
          ∫ r in Set.Icc τ₁ τ₂, aP κ (hG0 r) (-r / κ) (qV_of_uV κ uV r) w =
          ∫ r in Set.Icc τ₁ τ₂, f_q_of_sol_R κ uH Rfn r w) ∧
      ((∀ τ ∈ Set.Icc (0 : ℝ) t,
         ‖j_varpi_to_M (uH τ)‖ ^ 2 + δ * ‖qH_of_uH κ uH τ‖ ^ 2 ≤ C_T * singleSourceRhs κ t δ u₀ Rfn) ∧
       (κ ^ 2)⁻¹ * ∫ r in Set.Icc (0 : ℝ) t,
         (‖Q1L niceW_freqM (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) (jV_varpi_to_M (uV r)))‖ ^ 2 +
           δ * ‖qV_of_uV κ uV r‖ ^ 2) ≤ C_T * singleSourceRhs κ t δ u₀ Rfn) := by
  intro hG0 hGj
  have hF := memLp_forcings_of_R κ t hκ ht Rfn hR
  -- 1. solve the equation in `(V_ϖ^1, H_ϖ^1)` with Lions' theorem
  rcases lions_Vvarpi1_solve hG hκ hκ0 ht hLions g hgc hgjc hG0 hGj (f_ϖ1_of_R κ Rfn) hF.1 u₀ with
    ⟨uH, uV, hu⟩
  -- 2. transfer to `(V_M^1, H_M^1)` with `mulV1`
  have hM := single_source_M_transfer hG hκ hκ0 ht hLions g hgc hgjc hG0 hGj u₀ Rfn hR
    uH uV hu.1 hu.2.1 hu.2.2.1 hu.2.2.2.1 hu.2.2.2.2.1
  -- 3. the projected equation in `(V_ϖ, H_ϖ)` and its energy identity (`AdjointQProjection`)
  have hQ := single_source_q_step hG hκ hκ0 ht htT hLions g hgc hgcd hgjc hgb hgjb
    u₀ Rfn hR hF.2 uH uV hu.1 hu.2.1 hu.2.2.1 hu.2.2.2.1 hu.2.2.2.2.1
  -- 4. the bounds for the source pairings and the two-weight Gronwall closure
  have hClosed := single_source_gronwall_step hκ ht g hgc hgjc hG0 hGj hGron
    u₀ Rfn hR uH uV hu.2.2.1 hQ.2.2.2.1 hu.2.2.2.1 hM.2.1 hM.2.2.1 hM.2.2.2.1 hM.1 hQ.1
    hQ.2.1 hQ.2.2.1 hM.2.2.2.2.2 hQ.2.2.2.2.2
  exact ⟨uH, uV, hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2.1, hu.2.2.2.2.2.2,
    hM.2.2.2.2.1, hQ.2.2.2.2.1, hClosed⟩

end HardSphereFluctuations.Lemma62.Assembly
