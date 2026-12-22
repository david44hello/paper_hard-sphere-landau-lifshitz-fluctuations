-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.AdjointCommon
public import HardSphereFluctuations.Lemma62.AdjointSpaces
public import HardSphereFluctuations.Lemma62.AdjointOperators_Final
import Mathlib.Tactic

@[expose] public section

/-!
Instances, strong differentiability in `HW W` by dominated convergence, joint
continuity and adjoints of the shears, and measurability and integrability of time-dependent forms.
-/

namespace HardSphereFluctuations.Lemma62.QProjection

open scoped BigOperators ENNReal Topology
open MeasureTheory Set Filter
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Spaces
open HardSphereFluctuations.Lemma62.Operators

/-! ### Instances -/

instance completeSpace_Hvarpi1 : CompleteSpace Hvarpi1 := completeSpace_HW1 _ _

instance separableSpace_Vvarpi : TopologicalSpace.SeparableSpace Vvarpi :=
  separableSpace_HW _ continuous_freq_mul_halfMaxwellian

instance separableSpace_Hvarpi : TopologicalSpace.SeparableSpace Hvarpi :=
  separableSpace_HW _ continuous_halfMaxwellian

/-! ### Strong derivatives in `HW W` -/

lemma hasDerivAt_HW {W : Vec3 → ℝ} (hW : Continuous W) (hpos : ∀ v, 0 < W v)
    {Φ Φ' : ℝ → Vec3 × Vec3 → ℝ} {F : ℝ → HW W} {F' : HW W} {s₀ : ℝ} {b : Vec3 × Vec3 → ℝ}
    (hF : ∀ s, (F s : Vec3 × Vec3 → ℝ) =ᵐ[phM] Φ s) (hF' : (F' : Vec3 × Vec3 → ℝ) =ᵐ[phM] Φ' s₀)
    (hd : ∀ s ∈ Metric.ball s₀ 1, ∀ p, HasDerivAt (fun s => Φ s p) (Φ' s p) s)
    (hb : ∀ s ∈ Metric.ball s₀ 1, ∀ p, |Φ' s p| ≤ b p)
    (hbI : Integrable (fun p => W p.2 * b p ^ 2) phM) : HasDerivAt F F' s₀ := by
  have hs₀ : s₀ ∈ Metric.ball s₀ 1 := Metric.mem_ball_self one_pos
  rw [hasDerivAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
  have hrep : ∀ s, ((slope F s₀ s - F' : HW W) : Vec3 × Vec3 → ℝ) =ᵐ[phM]
      fun p => (s - s₀)⁻¹ * (Φ s p - Φ s₀ p) - Φ' s₀ p := fun s => by
    have e1 : slope F s₀ s = (s - s₀)⁻¹ • (F s - F s₀) := by
      rw [slope_def_module]
    rw [e1]
    filter_upwards [coe_sub_ae hW hpos ((s - s₀)⁻¹ • (F s - F s₀)) F',
      ae_of_phW hW hpos (Lp.coeFn_smul (s - s₀)⁻¹ (F s - F s₀)), coe_sub_ae hW hpos (F s) (F s₀),
      hF s, hF s₀, hF'] with p h1 h2 h3 h4 h5 h6
    rw [h1, h2, Pi.smul_apply, h3, h4, h5, h6, smul_eq_mul]
  have hn : ∀ s, ‖slope F s₀ s - F'‖ ^ 2 =
      ∫ p, W p.2 * ((s - s₀)⁻¹ * (Φ s p - Φ s₀ p) - Φ' s₀ p) ^ 2 ∂phM := fun s => by
    rw [norm_sq_HW hW hpos]
    refine integral_congr_ae ?_
    filter_upwards [hrep s] with p hp
    rw [hp]
  have hlim : Tendsto (fun s => ‖slope F s₀ s - F'‖ ^ 2) (𝓝[≠] s₀) (𝓝 0) := by
    simp only [hn]
    rw [show (0 : ℝ) = ∫ _p : Vec3 × Vec3, (0 : ℝ) ∂phM by simp]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun p => 4 * (W p.2 * b p ^ 2)) (Eventually.of_forall fun s => ?_) ?_ (hbI.const_mul 4)
      (ae_of_all _ fun p => ?_)
    · have h1 : AEStronglyMeasurable (fun p => W p.2 * ((slope F s₀ s - F' : HW W) :
          Vec3 × Vec3 → ℝ) p ^ 2) phM :=
        ((measurable_weight hW).mul ((measurable_rep _).pow_const 2)).aestronglyMeasurable
      refine h1.congr ?_
      filter_upwards [hrep s] with p hp
      rw [hp]
    · filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds s₀ one_pos)] with s hs hsb
      refine ae_of_all _ fun p => ?_
      have hWp := (hpos p.2).le
      have hb0 : 0 ≤ b p := (abs_nonneg _).trans (hb s₀ hs₀ p)
      have h1 : ‖Φ s p - Φ s₀ p‖ ≤ b p * ‖s - s₀‖ :=
        (convex_ball s₀ 1).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s => Φ s p)
          (f' := fun s => Φ' s p) (fun x hx => (hd x hx p).hasDerivWithinAt)
          (fun x hx => hb x hx p) hs₀ hsb
      have hne : 0 < ‖s - s₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hs)
      have h2 : |(s - s₀)⁻¹ * (Φ s p - Φ s₀ p)| ≤ b p := by
        rw [abs_mul, abs_inv, ← Real.norm_eq_abs, ← Real.norm_eq_abs, inv_mul_eq_div,
          div_le_iff₀ hne]
        exact h1
      have h3 : |(s - s₀)⁻¹ * (Φ s p - Φ s₀ p) - Φ' s₀ p| ≤ 2 * b p := by
        refine (abs_sub _ _).trans ?_
        linarith [hb s₀ hs₀ p]
      have h4 := pow_le_pow_left₀ (abs_nonneg _) h3 2
      rw [sq_abs] at h4
      rw [Real.norm_of_nonneg (mul_nonneg hWp (sq_nonneg _))]
      calc _ ≤ W p.2 * (2 * b p) ^ 2 := mul_le_mul_of_nonneg_left h4 hWp
        _ = _ := by ring
    · have h1 := (hasDerivAt_iff_tendsto_slope.mp (hd s₀ hs₀ p))
      have h2 := (((h1.sub_const (Φ' s₀ p)).pow 2).const_mul (W p.2))
      rw [sub_self] at h2
      simpa [slope_def_field, div_eq_inv_mul] using h2
  have h3 := (Real.continuous_sqrt.tendsto 0).comp hlim
  rw [Real.sqrt_zero] at h3
  exact h3.congr fun s => Real.sqrt_sq (norm_nonneg _)

/-! ### Shears: adjoints and joint continuity -/

section sh

variable {W : Vec3 → ℝ} (hW : Continuous W)

lemma shL_inner (c : ℝ) (u w : HW W) : inner ℝ (shL hW c u) w = inner ℝ u (shL hW (-c) w) := by
  have h := (shE hW c).inner_map_map u (shL hW (-c) w)
  rwa [shE_apply, shE_apply, shL_cancel_neg] at h

lemma sh1L_inner (c : ℝ) (u w : HW1 W hW) :
    inner ℝ (sh1L hW c u) w = inner ℝ u (sh1L hW (-c) w) := by
  change inner ℝ (sh1L hW c u).1 w.1 = inner ℝ u.1 (sh1L hW (-c) w).1
  rw [amb_inner, amb_inner]
  exact congrArg₂ (· + ·) (shL_inner hW c _ _) (Finset.sum_congr rfl fun j _ => shL_inner hW c _ _)

lemma cont_iso_family {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (S : ℝ → E →L[ℝ] E)
    (hn : ∀ c u, ‖S c u‖ = ‖u‖) (hc : ∀ u, Continuous fun c => S c u) :
    Continuous fun q : ℝ × E => S q.1 q.2 := by
  rw [continuous_iff_continuousAt]
  intro q₀
  have h1 : Tendsto (fun q : ℝ × E => S q.1 (q.2 - q₀.2)) (𝓝 q₀) (𝓝 0) := by
    refine squeeze_zero_norm (a := fun q : ℝ × E => ‖q.2 - q₀.2‖) (fun q => (hn _ _).le) ?_
    have h : Continuous fun q : ℝ × E => ‖q.2 - q₀.2‖ := by fun_prop
    simpa using h.tendsto q₀
  have h2 : Tendsto (fun q : ℝ × E => S q.1 q₀.2) (𝓝 q₀) (𝓝 (S q₀.1 q₀.2)) :=
    ((hc q₀.2).comp continuous_fst).tendsto q₀
  have h3 := h1.add h2
  rw [zero_add] at h3
  refine h3.congr fun q => ?_
  rw [map_sub, sub_add_cancel]

lemma aesm_iso_family {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (S : ℝ → E →L[ℝ] E)
    (hn : ∀ c u, ‖S c u‖ = ‖u‖) (hS : ∀ u, Continuous fun c => S c u) {μ : Measure ℝ} {c : ℝ → ℝ}
    (hc : Continuous c) {y : ℝ → E} (hy : AEStronglyMeasurable y μ) :
    AEStronglyMeasurable (fun r => S (c r) (y r)) μ :=
  (cont_iso_family S hn hS).comp_aestronglyMeasurable (hc.aestronglyMeasurable.prodMk hy)

lemma shL_cont₂ : Continuous fun q : ℝ × HW W => shL hW q.1 q.2 :=
  cont_iso_family (shL hW) (shL_norm hW) (shL_continuous hW)

lemma sh1L_cont₂ : Continuous fun q : ℝ × HW1 W hW => sh1L hW q.1 q.2 :=
  cont_iso_family (sh1L hW) (sh1L_norm hW) (sh1L_continuous hW)

lemma shL_aesm {μ : Measure ℝ} {c : ℝ → ℝ} (hc : Continuous c) {y : ℝ → HW W}
    (hy : AEStronglyMeasurable y μ) : AEStronglyMeasurable (fun r => shL hW (c r) (y r)) μ :=
  aesm_iso_family (shL hW) (shL_norm hW) (shL_continuous hW) hc hy

lemma sh1L_aesm {μ : Measure ℝ} {c : ℝ → ℝ} (hc : Continuous c) {y : ℝ → HW1 W hW}
    (hy : AEStronglyMeasurable y μ) : AEStronglyMeasurable (fun r => sh1L hW (c r) (y r)) μ :=
  aesm_iso_family (sh1L hW) (sh1L_norm hW) (sh1L_continuous hW) hc hy

end sh

/-! ### Embeddings and components -/

lemma ι0_c0 (u : Vvarpi1) : ι0_varpi (c0 continuous_freq_mul_halfMaxwellian u) =
    c0 continuous_halfMaxwellian (ι_varpi u) :=
  HW_ext ((ι0_coe _).trans (ι_varpi_comp0 u).symm)

lemma j_sh (c : ℝ) (u : Hvarpi1) : j_varpi_to_M (sh1L continuous_halfMaxwellian c u) =
    sh1L continuous_unitMaxwellian c (j_varpi_to_M u) := by
  unfold j_varpi_to_M; exact hw1Embed_sh _ _ _ _ _ _ c u

lemma ι_M_jV (u : Vvarpi1) : ι_M (jV_varpi_to_M u) = j_varpi_to_M (ι_varpi u) := by
  refine Subtype.ext (amb_ext (HW_ext ?_) fun j => HW_ext ?_)
  · exact ((ι_M_comp0 _).trans (jV_comp0 u)).trans ((j_comp0 _).trans (ι_varpi_comp0 u)).symm
  · exact ((ι_M_compG _ j).trans (jV_compG u j)).trans ((j_compG _ j).trans (ι_varpi_compG u j)).symm

/-! ### Time-dependent forms -/

section time

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma aesm_form [SecondCountableTopology E] {μ : Measure ℝ} (a : ℝ → E →L[ℝ] E →L[ℝ] ℝ)
    (hm : ∀ u w, Measurable fun τ => a τ u w) {u w : ℝ → E} (hu : AEStronglyMeasurable u μ)
    (hw : AEStronglyMeasurable w μ) : AEStronglyMeasurable (fun τ => a τ (u τ) (w τ)) μ := by
  let mE : MeasurableSpace E := borel E
  have hE : BorelSpace E := ⟨rfl⟩
  have hc : ∀ τ, Continuous fun i : E × E => a τ i.1 i.2 := fun τ => by fun_prop
  have hj := measurable_uncurry_of_continuous_of_measurable
    (u := fun (i : E × E) (τ : ℝ) => a τ i.1 i.2) hc (fun i => hm i.1 i.2)
  have h1 : Measurable fun τ => a τ (hu.mk u τ) (hw.mk w τ) :=
    hj.comp ((hu.stronglyMeasurable_mk.measurable.prodMk
      hw.stronglyMeasurable_mk.measurable).prodMk measurable_id)
  refine ⟨_, h1.stronglyMeasurable, ?_⟩
  filter_upwards [hu.ae_eq_mk, hw.ae_eq_mk] with τ e1 e2
  rw [← e1, ← e2]

lemma intOn_form [SecondCountableTopology E] {t M C : ℝ} (a : ℝ → E →L[ℝ] E →L[ℝ] ℝ)
    (hm : ∀ u w, Measurable fun τ => a τ u w) (hM : 0 ≤ M)
    (hb : ∀ τ ∈ Set.Icc (0 : ℝ) t, ∀ u w : E, |a τ u w| ≤ M * ‖u‖ * ‖w‖)
    {u w : ℝ → E} (hu : MemLp u 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    (hw : AEStronglyMeasurable w (volume.restrict (Set.Icc (0 : ℝ) t))) (hwC : ∀ r, ‖w r‖ ≤ C) :
    IntegrableOn (fun r => a r (u r) (w r)) (Set.Icc (0 : ℝ) t) volume := by
  refine ((hu.integrable one_le_two).norm.const_mul (M * C)).mono'
    (aesm_form a hm hu.aestronglyMeasurable hw) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
  rw [Real.norm_eq_abs]
  refine (hb r hr _ _).trans ?_
  have h1 := mul_le_mul_of_nonneg_left (hwC r) (mul_nonneg hM (norm_nonneg (u r)))
  linarith

lemma intOn_dual {t C : ℝ} {f : ℝ → StrongDual ℝ E}
    (hf : MemLp f 2 (volume.restrict (Set.Icc (0 : ℝ) t))) {w : ℝ → E}
    (hw : AEStronglyMeasurable w (volume.restrict (Set.Icc (0 : ℝ) t))) (hwC : ∀ r, ‖w r‖ ≤ C) :
    IntegrableOn (fun r => f r (w r)) (Set.Icc (0 : ℝ) t) volume := by
  have hc : Continuous fun q : StrongDual ℝ E × E => q.1 q.2 := by fun_prop
  refine ((hf.integrable one_le_two).norm.const_mul C).mono'
    (hc.comp_aestronglyMeasurable (hf.aestronglyMeasurable.prodMk hw)) (ae_of_all _ fun r => ?_)
  refine ((f r).le_opNorm _).trans ?_
  have h1 := mul_le_mul_of_nonneg_left (hwC r) (norm_nonneg (f r))
  linarith

/-- Integrated families of functionals are functionals. -/
lemma exists_int_fn {S : Set ℝ} (G : ℝ → StrongDual ℝ E) (g : ℝ → ℝ)
    (hI : ∀ w, IntegrableOn (fun r => G r w) S volume) (hg : IntegrableOn g S volume)
    (hb : ∀ᵐ r ∂(volume.restrict S), ∀ w, |G r w| ≤ g r * ‖w‖) :
    ∃ A : E →L[ℝ] ℝ, ∀ w, A w = ∫ r in S, G r w := by
  refine ⟨LinearMap.mkContinuous
    { toFun := fun w => ∫ r in S, G r w
      map_add' := fun w w' => by
        rw [← integral_add (hI w) (hI w')]
        exact integral_congr_ae (ae_of_all _ fun r => map_add _ _ _)
      map_smul' := fun c w => by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun r => by simp) } (∫ r in S, g r) (fun w => ?_),
    fun w => rfl⟩
  change ‖∫ r in S, G r w‖ ≤ _
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le (hg.mul_const _) ?_
  filter_upwards [hb] with r hr
  exact hr w

/-- The defect of the weak equation as a bounded functional of the test vector. -/
lemma exists_defect [SecondCountableTopology E] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (ι : E →L[ℝ] H) {t M : ℝ} (a : ℝ → E →L[ℝ] E →L[ℝ] ℝ)
    (hm : ∀ u w, Measurable fun τ => a τ u w) (hM : 0 ≤ M)
    (hb : ∀ τ ∈ Set.Icc (0 : ℝ) t, ∀ u w : E, |a τ u w| ≤ M * ‖u‖ * ‖w‖)
    {f : ℝ → StrongDual ℝ E} (hf : MemLp f 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    {u : ℝ → E} (hu : MemLp u 2 (volume.restrict (Set.Icc (0 : ℝ) t))) (y₁ y₂ : H)
    {τ₁ τ₂ : ℝ} (h1 : 0 ≤ τ₁) (h2 : τ₂ ≤ t) :
    ∃ Λ : E →L[ℝ] ℝ, ∀ w, Λ w = inner ℝ y₂ (ι w) - inner ℝ y₁ (ι w) +
      (∫ r in Set.Icc τ₁ τ₂, a r (u r) w) - ∫ r in Set.Icc τ₁ τ₂, f r w := by
  have hsub : Set.Icc τ₁ τ₂ ⊆ Set.Icc (0 : ℝ) t := Set.Icc_subset_Icc h1 h2
  obtain ⟨A, hA⟩ := exists_int_fn (S := Set.Icc τ₁ τ₂) (fun r => a r (u r)) (fun r => M * ‖u r‖)
    (fun w => (intOn_form a hm hM hb hu aestronglyMeasurable_const (fun _ => le_rfl)).mono_set hsub)
    (IntegrableOn.mono_set ((hu.integrable one_le_two).norm.const_mul M) hsub) (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr w
      exact hb r (hsub hr) _ _)
  obtain ⟨B, hB⟩ := exists_int_fn (S := Set.Icc τ₁ τ₂) f (fun r => ‖f r‖)
    (fun w => (intOn_dual hf aestronglyMeasurable_const (fun _ => le_rfl)).mono_set hsub)
    (IntegrableOn.mono_set (hf.integrable one_le_two).norm hsub)
    (ae_of_all _ fun r w => (f r).le_opNorm w)
  refine ⟨((innerSL ℝ y₂).comp ι - (innerSL ℝ y₁).comp ι) + A - B, fun w => ?_⟩
  rw [← hA, ← hB]
  rfl

end time

end HardSphereFluctuations.Lemma62.QProjection
