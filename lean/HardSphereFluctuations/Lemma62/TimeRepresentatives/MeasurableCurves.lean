-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

/-!
# Measurable curves in `L²` and jointly measurable functions

A jointly measurable function whose sections are the classes `Φ a` in a separable `L²` space makes `Φ`
measurable, and every measurable `Φ` comes from one jointly measurable function, with equality of the
classes at every parameter. A measurable curve in the range of a continuous injective map between
separable Banach spaces lifts to a measurable curve.
-/

namespace HardSphereFluctuations.Lemma62.FunctionSolutions.TimeRepresentativesAux

open scoped ENNReal
open MeasureTheory Set Filter Topology

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- A map into a separable normed space is measurable if its distance to every point is. -/
theorem stronglyMeasurable_of_norm_sub [NormedAddCommGroup E] [SecondCountableTopology E] {Φ : α → E}
    (h : ∀ c : E, Measurable fun a => ‖Φ a - c‖) : StronglyMeasurable Φ := by
  borelize E
  have hball : ∀ (c : E) (r : ℝ), MeasurableSet (Φ ⁻¹' Metric.ball c r) := fun c r => by
    have h1 : Φ ⁻¹' Metric.ball c r = {a | ‖Φ a - c‖ < r} := by
      ext a
      simp only [mem_preimage, Metric.mem_ball, dist_eq_norm, mem_ofPred_eq]
    rw [h1]
    exact measurableSet_lt (h c) measurable_const
  refine (measurable_of_isOpen fun U hU => ?_).stronglyMeasurable
  have hex : ∀ x : E, ∃ ε : ℝ, x ∈ U → 0 < ε ∧ Metric.ball x ε ⊆ U := fun x => by
    by_cases hx : x ∈ U
    · obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hU x hx
      exact ⟨ε, fun _ => ⟨hε, hsub⟩⟩
    · exact ⟨0, fun hx' => absurd hx' hx⟩
  choose ε hε using hex
  obtain ⟨T, hTU, hTc, hT⟩ := TopologicalSpace.isOpen_biUnion_countable U
    (fun x => Metric.ball x (ε x)) fun _ _ => Metric.isOpen_ball
  have hUeq : U = ⋃ x ∈ T, Metric.ball x (ε x) := by
    rw [hT]
    refine Subset.antisymm (fun x hx => ?_) (iUnion₂_subset fun x hx => (hε x hx).2)
    exact mem_iUnion₂.mpr ⟨x, hx, Metric.mem_ball_self (hε x hx).1⟩
  rw [hUeq, preimage_iUnion₂]
  exact MeasurableSet.biUnion hTc fun x _ => hball x (ε x)

section lp

variable {μ : Measure β}

/-- The `L²` distance of the sections of a jointly measurable function to a fixed class. -/
theorem measurable_eLpNorm_section [SFinite μ] {F : α × β → ℝ} (hF : Measurable F) {c : β → ℝ}
    (hc : Measurable c) : Measurable fun a => eLpNorm (fun x => F (a, x) - c x) 2 μ := by
  have h1 : ∀ a, eLpNorm (fun x => F (a, x) - c x) 2 μ =
      (∫⁻ x, ‖F (a, x) - c x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := fun a => by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num), ENNReal.toReal_ofNat]
    exact ((hF.comp measurable_prodMk_left).sub hc).aestronglyMeasurable
  have h2 : Measurable fun q : α × β => ‖F q - c q.2‖ₑ ^ (2 : ℝ) :=
    ((hF.sub (hc.comp measurable_snd)).enorm).pow_const _
  simp only [h1]
  exact h2.lintegral_prod_right'.pow_const _

/-- Classes of the sections of a jointly measurable function depend measurably on the parameter. -/
theorem stronglyMeasurable_of_section [SFinite μ] [SecondCountableTopology (Lp ℝ 2 μ)]
    {Φ : α → Lp ℝ 2 μ} {F : α × β → ℝ} (hF : Measurable F)
    (h : ∀ a, (Φ a : β → ℝ) =ᵐ[μ] fun x => F (a, x)) : StronglyMeasurable Φ := by
  refine stronglyMeasurable_of_norm_sub fun c => ?_
  have hc : Measurable (c : β → ℝ) := (Lp.stronglyMeasurable c).measurable
  have h1 : ∀ a, ‖Φ a - c‖ =
      (eLpNorm (fun x => F (a, x) - (c : β → ℝ) x) 2 μ).toReal := fun a => by
    rw [Lp.norm_def]
    refine congrArg _ (eLpNorm_congr_ae ?_)
    filter_upwards [Lp.coeFn_sub (Φ a) c, h a] with x hx hx'
    rw [hx, Pi.sub_apply, hx']
  simp only [h1]
  exact (measurable_eLpNorm_section hF hc).ennreal_toReal

/-- A measurable choice of a member of a dense sequence at distance less than `ε`. -/
theorem exists_measurable_near [NormedAddCommGroup E] {Φ : α → E}
    (hΦ : StronglyMeasurable Φ) {q : ℕ → E} (hq : DenseRange q) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : α → ℕ, Measurable k ∧ ∀ a, ‖q (k a) - Φ a‖ < ε := by
  classical
  have hex : ∀ a, ∃ n, ‖q n - Φ a‖ < ε := fun a => by
    obtain ⟨n, hn⟩ := hq.exists_dist_lt (Φ a) hε
    exact ⟨n, by rwa [← dist_eq_norm, dist_comm]⟩
  refine ⟨fun a => Nat.find (hex a), measurable_find hex fun n => ?_, fun a => Nat.find_spec (hex a)⟩
  exact measurableSet_lt (stronglyMeasurable_const.sub hΦ).norm.measurable measurable_const

/-- Fast convergence in `L²` gives convergence almost everywhere to the same limit. -/
theorem ae_tendsto_of_fast {f : ℕ → Lp ℝ 2 μ} {g : Lp ℝ 2 μ}
    (h : ∀ n, ‖f n - g‖ < (1 / 2 : ℝ) ^ n) :
    ∀ᵐ x ∂μ, Tendsto (fun n => (f n : β → ℝ) x) atTop (𝓝 ((g : β → ℝ) x)) := by
  have hlim : Tendsto f atTop (𝓝 g) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (h n).le)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  obtain ⟨ns, hns, hsub⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  have hsum : Summable fun n : ℕ => 2 * (1 / 2 : ℝ) ^ n := summable_geometric_two.mul_left 2
  have hcau : ∀ N n m : ℕ, N ≤ n → N ≤ m →
      eLpNorm ((f n : β → ℝ) - (f m : β → ℝ)) 2 μ < ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ N) := by
    intro N n m hn hm
    have hmono : ∀ k, N ≤ k → (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ N := fun k hk =>
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    have h1 : ‖f n - f m‖ < 2 * (1 / 2 : ℝ) ^ N := by
      have h2 : ‖f n - f m‖ ≤ ‖f n - g‖ + ‖f m - g‖ := by
        rw [← norm_neg (f m - g), neg_sub]
        exact (congrArg norm (sub_add_sub_cancel (f n) g (f m)).symm).le.trans (norm_add_le _ _)
      linarith [h n, h m, hmono n hn, hmono m hm]
    rw [eLpNorm_congr_ae (Lp.coeFn_sub (f n) (f m)).symm, ← Lp.enorm_def, ← ofReal_norm]
    exact (ENNReal.ofReal_lt_ofReal_iff ((norm_nonneg _).trans_lt h1)).mpr h1
  have hae := Lp.ae_tendsto_of_cauchy_eLpNorm (μ := μ) (f := fun n => (f n : β → ℝ))
    (fun n => Lp.aestronglyMeasurable (f n)) (by norm_num) hsum.tsum_ofReal_ne_top hcau
  filter_upwards [hsub, hae] with x hx hx'
  obtain ⟨l, hl⟩ := hx'
  rwa [tendsto_nhds_unique hx (hl.comp hns.tendsto_atTop)]

/-- A measurable curve in a separable `L²` space is given at every parameter by one jointly measurable
function. -/
theorem exists_joint_rep [SecondCountableTopology (Lp ℝ 2 μ)] {Φ : α → Lp ℝ 2 μ}
    (hΦ : StronglyMeasurable Φ) :
    ∃ F : α × β → ℝ, Measurable F ∧ ∀ a, (Φ a : β → ℝ) =ᵐ[μ] fun x => F (a, x) := by
  have hq := TopologicalSpace.denseRange_denseSeq (Lp ℝ 2 μ)
  set q := TopologicalSpace.denseSeq (Lp ℝ 2 μ)
  choose k hkm hk using fun n : ℕ =>
    exists_measurable_near hΦ hq (ε := (1 / 2 : ℝ) ^ n) (by positivity)
  have hG : Measurable fun p : ℕ × β => (q p.1 : β → ℝ) p.2 :=
    measurable_from_prod_countable_right fun n => (Lp.stronglyMeasurable (q n)).measurable
  have hf : ∀ n, StronglyMeasurable fun p : α × β => (q (k n p.1) : β → ℝ) p.2 := fun n =>
    (hG.comp (((hkm n).comp measurable_fst).prodMk measurable_snd)).stronglyMeasurable
  refine ⟨fun p => limUnder atTop fun n => (q (k n p.1) : β → ℝ) p.2,
    (StronglyMeasurable.limUnder hf).measurable, fun a => ?_⟩
  filter_upwards [ae_tendsto_of_fast (f := fun n => q (k n a)) fun n => hk n a] with x hx
  exact hx.limUnder_eq.symm

end lp

/-- A measurable curve lifts through a continuous injective map of separable Banach spaces. -/
theorem exists_lift {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂] [CompleteSpace E₁]
    [SecondCountableTopology E₁] [SecondCountableTopology E₂] {T : E₁ → E₂} (hT : Continuous T)
    (hinj : Function.Injective T) {Φ : α → E₂} (hΦ : StronglyMeasurable Φ) :
    MeasurableSet {a | Φ a ∈ range T} ∧
      ∃ Ψ : α → E₁, StronglyMeasurable Ψ ∧ ∀ a u, T u = Φ a → Ψ a = u := by
  borelize E₁ E₂
  have hemb : MeasurableEmbedding T := hT.measurableEmbedding hinj
  refine ⟨hΦ.measurable hemb.measurableSet_range,
    fun a => Function.extend T id (fun _ => 0) (Φ a), ?_, fun a u hu => ?_⟩
  · exact ((hemb.measurable_extend measurable_id measurable_const).comp hΦ.measurable).stronglyMeasurable
  · change Function.extend T id (fun _ => 0) (Φ a) = u
    rw [← hu, hinj.extend_apply, id]

/-- A measurable curve on a time interval with an integrable bound for the squared norm is an `L²`
curve. -/
theorem exists_lp_of_curve [NormedAddCommGroup E] {t : ℝ} {Ψ : Icc (0 : ℝ) t → E}
    (hΨ : StronglyMeasurable Ψ) {N : ℝ → ℝ≥0∞}
    (hN : ∀ s : Icc (0 : ℝ) t, ENNReal.ofReal (‖Ψ s‖ ^ 2) ≤ N s)
    (hfin : ∫⁻ s in Icc (0 : ℝ) t, N s < ⊤) :
    ∃ ρ : Lp E 2 (volume.restrict (Icc (0 : ℝ) t)),
      ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) t)), ∀ hs : s ∈ Icc (0 : ℝ) t,
        (ρ : ℝ → E) s = Ψ ⟨s, hs⟩ := by
  have hm : StronglyMeasurable (Function.extend Subtype.val Ψ fun _ : ℝ => (0 : E)) :=
    (MeasurableEmbedding.subtype_coe measurableSet_Icc).stronglyMeasurable_extend hΨ
      stronglyMeasurable_const
  have hval : ∀ (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t),
      Function.extend Subtype.val Ψ (fun _ : ℝ => (0 : E)) s = Ψ ⟨s, hs⟩ := fun s hs =>
    Subtype.val_injective.extend_apply Ψ _ ⟨s, hs⟩
  have hmem : MemLp (Function.extend Subtype.val Ψ fun _ : ℝ => (0 : E)) 2
      (volume.restrict (Icc (0 : ℝ) t)) := by
    refine (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num) ?_).mpr ?_
    · exact hm.aestronglyMeasurable
    refine (setLIntegral_mono' measurableSet_Icc fun s hs => ?_).trans_lt hfin
    refine le_trans (le_of_eq ?_) (hN ⟨s, hs⟩)
    rw [hval s hs, ENNReal.toReal_ofNat, ENNReal.rpow_ofNat, ENNReal.ofReal_pow (norm_nonneg _),
      ofReal_norm]
  refine ⟨hmem.toLp _, ?_⟩
  filter_upwards [hmem.coeFn_toLp] with s hs hs'
  rw [hs, hval s hs']

end HardSphereFluctuations.Lemma62.FunctionSolutions.TimeRepresentativesAux
