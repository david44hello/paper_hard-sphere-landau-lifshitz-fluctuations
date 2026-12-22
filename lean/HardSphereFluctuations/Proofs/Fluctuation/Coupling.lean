-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Fluctuation.Hermite
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import HardSphereFluctuations.Proofs.BulkField.PathLimit
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Process.FiniteDimensionalLaws
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

@[expose] public section

/-!
# Laws on path space and couplings

The law of a path in `𝓗₋₁₀` of a centered Gaussian field is determined by the covariance. A coupling error that tends to
zero gives convergence in law.
-/

namespace HardSphereFluctuations.Proofs.Fluctuation

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set Filter Topology
open HardSphereFluctuations.Proofs.BulkField

/-! ### The law of a Gaussian path -/

instance secondCountable_hermiteNeg10 : SecondCountableTopology HermiteNeg10 := by
  have h2 : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hd : Dense (Submodule.span ℝ (Set.range fun i : (Fin 3 → ℕ) × Fin 4 =>
      (lp.single 2 i (1 : ℝ) : HermiteNeg10)) : Set HermiteNeg10) := by
    intro y
    have h := lp.hasSum_single h2 y
    refine mem_closure_of_tendsto h (Eventually.of_forall fun s => ?_)
    refine Submodule.sum_mem _ fun i _ => ?_
    have e : (lp.single 2 i (y i) : HermiteNeg10) = y i • lp.single 2 i (1 : ℝ) := by
      rw [← lp.single_smul, smul_eq_mul, mul_one]
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hs : TopologicalSpace.IsSeparable (Submodule.span ℝ (Set.range fun i : (Fin 3 → ℕ) × Fin 4 =>
      (lp.single 2 i (1 : ℝ) : HermiteNeg10)) : Set HermiteNeg10) :=
    (Set.countable_range _).isSeparable.span
  have : TopologicalSpace.SeparableSpace HermiteNeg10 := by
    rw [← TopologicalSpace.isSeparable_univ_iff, ← hd.closure_eq]
    exact hs.closure
  exact UniformSpace.secondCountable_of_separable _

/-- Finite-dimensional laws of two centered Gaussian families with the same covariance agree. -/
private lemma map_restrict_eq_of_same_cov {κ Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {μ' : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    {C : κ → κ → ℝ} {V : κ → Ω → ℝ} {V' : κ → Ω' → ℝ}
    (h : IsCenteredGaussianFamily μ univ C V) (h' : IsCenteredGaussianFamily μ' univ C V')
    (hV : ∀ k, AEMeasurable (V k) μ) (hV' : ∀ k, AEMeasurable (V' k) μ') (I : Finset κ) :
    μ.map (fun ω => I.restrict (V · ω)) = μ'.map (fun ω => I.restrict (V' · ω)) := by
  classical
  have hR : AEMeasurable (fun ω => I.restrict (V · ω)) μ := aemeasurable_pi_iff.mpr fun k => hV k
  have hR' : AEMeasurable (fun ω => I.restrict (V' · ω)) μ' :=
    aemeasurable_pi_iff.mpr fun k => hV' k
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one,
    AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable hR,
    AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable hR']
  set x : Fin (Fintype.card I) → κ := fun i => ((Fintype.equivFin I).symm i : κ)
  set c : Fin (Fintype.card I) → ℝ := fun i =>
    L fun j => if (Fintype.equivFin I).symm i = j then 1 else 0
  have hsum : ∀ y : κ → ℝ, L (I.restrict y) = ∑ i, c i * y (x i) := by
    intro y
    have h1 := LinearMap.pi_apply_eq_sum_univ (L : (I → ℝ) →ₗ[ℝ] ℝ) (I.restrict y)
    refine h1.trans (((Fintype.equivFin I).symm.sum_comp _).symm.trans ?_)
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  obtain ⟨v, hv, hL⟩ := h _ x c fun _ => mem_univ _
  obtain ⟨v', hv', hL'⟩ := h' _ x c fun _ => mem_univ _
  have hvv : v = v' := NNReal.coe_injective (hv.trans hv'.symm)
  have e : (⇑L ∘ fun ω => I.restrict (V · ω)) = fun ω => ∑ i, c i * V (x i) ω :=
    funext fun ω => hsum _
  have e' : (⇑L ∘ fun ω => I.restrict (V' · ω)) = fun ω => ∑ i, c i * V' (x i) ω :=
    funext fun ω => hsum _
  rw [e, e', hL.map_eq, hL'.map_eq, hvv]

/-- The coefficients of a path at a dense sequence of times. -/
private noncomputable def pathCoeffs {T : ℝ} (τ : ℕ → Icc (0 : ℝ) T) (X : C(Icc (0 : ℝ) T, HermiteNeg10)) :
    ℕ × ModeIndex → ℝ := fun k => testPairing (modeTest k.2) (X (τ k.1))

private lemma continuous_hermiteCoord (i : ModeIndex) : Continuous fun y : HermiteNeg10 => hermiteCoord y i := by
  unfold hermiteCoord
  exact continuous_const.mul ((lp.evalCLM ℝ (fun _ : ModeIndex => ℝ) 2 i).continuous)

private lemma measurableEmbedding_pathCoeffs {T : ℝ} {τ : ℕ → Icc (0 : ℝ) T} (hτ : DenseRange τ) :
    MeasurableEmbedding (pathCoeffs τ) := by
  have hc : Continuous (pathCoeffs τ) := continuous_pi fun k => by
    simp only [pathCoeffs, testPairing_modeTest]
    exact (continuous_hermiteCoord k.2).comp (continuous_eval_const (τ k.1))
  refine hc.measurable.measurableEmbedding fun X X' h => ?_
  refine DFunLike.coe_injective (hτ.equalizer X.continuous X'.continuous (funext fun n => ?_))
  refine lp.ext (funext fun i => ?_)
  have h1 := congrFun h (n, i)
  simp only [pathCoeffs, testPairing_modeTest, hermiteCoord] at h1
  exact mul_left_cancel₀ (by positivity) h1

/-- Two Gaussian fields with the same covariance have the same law on path space, whatever versions are chosen. -/
theorem fieldPath_law_eq {T : ℝ} {C : ℝ × FluidTest → ℝ × FluidTest → ℝ} {Ω Ω' : Type} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {μ : Measure Ω} {μ' : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    {Y : ℝ × FluidTest → Ω → ℝ} {Y' : ℝ × FluidTest → Ω' → ℝ}
    (hY : IsCenteredGaussianFamily μ {q | q.1 ∈ Icc 0 T} C Y)
    (hY' : IsCenteredGaussianFamily μ' {q | q.1 ∈ Icc 0 T} C Y')
    {X : Ω → C(Icc (0 : ℝ) T, HermiteNeg10)} {X' : Ω' → C(Icc (0 : ℝ) T, HermiteNeg10)}
    (hX : IsFieldPath μ T Y X) (hX' : IsFieldPath μ' T Y' X') : μ.map X = μ'.map X' := by
  rcases isEmpty_or_nonempty (Icc (0 : ℝ) T) with hE | hE
  · have hsub : Subsingleton (C(Icc (0 : ℝ) T, HermiteNeg10)) := ⟨fun a b => ContinuousMap.ext fun t => hE.elim t⟩
    have h1 : IsProbabilityMeasure (μ.map X) := inferInstance
    have h2 : IsProbabilityMeasure (μ'.map X') := inferInstance
    refine Measure.ext fun s _ => ?_
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    · rw [hs.eq_univ, measure_univ, measure_univ]
  have hτ := TopologicalSpace.denseRange_denseSeq (Icc (0 : ℝ) T)
  have hemb := measurableEmbedding_pathCoeffs hτ
  set τ := TopologicalSpace.denseSeq (Icc (0 : ℝ) T)
  -- the coefficients form Gaussian families with the same covariance
  have hfam : ∀ {Ω₀ : Type} [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} {Y₀ : ℝ × FluidTest → Ω₀ → ℝ}
      {X₀ : Ω₀ → C(Icc (0 : ℝ) T, HermiteNeg10)}, IsCenteredGaussianFamily μ₀ {q | q.1 ∈ Icc 0 T} C Y₀ →
      IsFieldPath μ₀ T Y₀ X₀ → IsCenteredGaussianFamily μ₀ univ
        (fun k k' : ℕ × ModeIndex => C ((τ k.1 : ℝ), modeTest k.2) ((τ k'.1 : ℝ), modeTest k'.2))
        (fun k ω => pathCoeffs τ (X₀ ω) k) := fun h hX₀ =>
    IsCenteredGaussianFamily.congr_ae (IsCenteredGaussianFamily.reindex h
      (fun k : ℕ × ModeIndex => ((τ k.1 : ℝ), modeTest k.2)) (S' := univ) (fun k _ => (τ k.1).2) fun _ _ _ _ => rfl)
      fun k _ => hX₀.2 (τ k.1) (modeTest k.2)
  have hXm : AEMeasurable (fun ω => pathCoeffs τ (X ω)) μ := hemb.measurable.comp_aemeasurable hX.1
  have hXm' : AEMeasurable (fun ω => pathCoeffs τ (X' ω)) μ' := hemb.measurable.comp_aemeasurable hX'.1
  have hfin := map_restrict_eq_of_same_cov (hfam hY hX) (hfam hY' hX')
    (fun k => (measurable_pi_apply k).comp_aemeasurable hXm) fun k => (measurable_pi_apply k).comp_aemeasurable hXm'
  have hlim := isProjectiveLimit_map (X := fun k ω => pathCoeffs τ (X ω) k) hXm
  have hlim' := isProjectiveLimit_map (X := fun k ω => pathCoeffs τ (X' ω) k) hXm'
  simp_rw [hfin] at hlim
  have : ∀ I : Finset (ℕ × ModeIndex), IsFiniteMeasure (μ'.map fun ω => I.restrict fun k => pathCoeffs τ (X' ω) k) :=
    fun I => inferInstance
  have hmap : (μ.map X).map (pathCoeffs τ) = (μ'.map X').map (pathCoeffs τ) := by
    rw [AEMeasurable.map_map_of_aemeasurable hemb.measurable.aemeasurable hX.1,
      AEMeasurable.map_map_of_aemeasurable hemb.measurable.aemeasurable hX'.1]
    exact hlim.unique hlim'
  have hc := congrArg (Measure.comap (pathCoeffs τ)) hmap
  rwa [hemb.comap_map, hemb.comap_map] at hc

/-! ### Couplings -/

/-- Two random elements on one probability space give a coupling of their laws. -/
theorem couplingError_map_le {E Ω : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [MeasurableSpace Ω] {μ : Measure Ω} {X X' : Ω → E} (hX : AEMeasurable X μ)
    (hX' : AEMeasurable X' μ) :
    couplingError (μ.map X) (μ.map X') ≤ (∫⁻ ω, ‖X ω - X' ω‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  have hp : AEMeasurable (fun ω => (X ω, X' ω)) μ := hX.prodMk hX'
  refine (iInf₂_le (μ.map fun ω => (X ω, X' ω)) ?_).trans (iInf_le_of_le ?_ ?_)
  · rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hp]; rfl
  · rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hp]; rfl
  · rw [lintegral_map' (by fun_prop) hp]

/-- A Lipschitz function has expectations that differ by at most the coupling error. -/
lemma enorm_integral_sub_le_couplingError {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {P Q : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {f : E → ℝ}
    {L : ℝ≥0} (hf : LipschitzWith L f) (hb : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) :
    ‖∫ x, f x ∂P - ∫ x, f x ∂Q‖ₑ ≤ (L + 1 : ℝ≥0) * couplingError P Q := by
  have hL0 : ((L + 1 : ℝ≥0) : ℝ≥0∞) ≠ 0 := by simp
  obtain ⟨C, hC⟩ := hb
  rw [mul_comm, ← ENNReal.div_le_iff hL0 ENNReal.coe_ne_top]
  refine le_iInf fun π => le_iInf fun h1 => le_iInf fun h2 => ?_
  rw [ENNReal.div_le_iff hL0 ENNReal.coe_ne_top, mul_comm]
  have hπ : IsProbabilityMeasure π := ⟨by
    rw [← Set.preimage_univ (f := (Prod.fst : E × E → E)), ← Measure.map_apply measurable_fst MeasurableSet.univ, h1]
    exact measure_univ⟩
  have hfm : AEStronglyMeasurable f P := hf.continuous.aestronglyMeasurable
  have i1 : Integrable (fun p : E × E => f p.1) π :=
    Integrable.of_bound (hf.continuous.comp continuous_fst).aestronglyMeasurable C (ae_of_all _ fun p => hC p.1)
  have i2 : Integrable (fun p : E × E => f p.2) π :=
    Integrable.of_bound (hf.continuous.comp continuous_snd).aestronglyMeasurable C (ae_of_all _ fun p => hC p.2)
  have e1 : ∫ x, f x ∂P = ∫ p, f p.1 ∂π := by
    rw [← h1, integral_map measurable_fst.aemeasurable hf.continuous.aestronglyMeasurable]
  have e2 : ∫ x, f x ∂Q = ∫ p, f p.2 ∂π := by
    rw [← h2, integral_map measurable_snd.aemeasurable hf.continuous.aestronglyMeasurable]
  have hmeas : AEStronglyMeasurable (fun p : E × E => p.1 - p.2) π :=
    (continuous_fst.sub continuous_snd).aestronglyMeasurable
  have h12 := eLpNorm_le_eLpNorm_of_exponent_le (μ := π) (f := fun p : E × E => p.1 - p.2)
    (p := 1) (q := 2) (by norm_num)
  rw [eLpNorm_one_eq_lintegral_enorm hmeas,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hmeas] at h12
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat] at h12
  rw [e1, e2, ← integral_sub i1 i2]
  calc ‖∫ p, (f p.1 - f p.2) ∂π‖ₑ ≤ ∫⁻ p, ‖f p.1 - f p.2‖ₑ ∂π := enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ p, (L + 1 : ℝ≥0) * ‖p.1 - p.2‖ₑ ∂π := by
        refine lintegral_mono fun p => ?_
        have h := hf p.1 p.2
        rw [edist_eq_enorm_sub, edist_eq_enorm_sub] at h
        refine h.trans (mul_le_mul_left ?_ _)
        exact_mod_cast le_self_add
    _ = (L + 1 : ℝ≥0) * ∫⁻ p, ‖p.1 - p.2‖ₑ ∂π := lintegral_const_mul' _ _ ENNReal.coe_ne_top
    _ ≤ (L + 1 : ℝ≥0) * (∫⁻ p, ‖p.1 - p.2‖ₑ ^ 2 ∂π) ^ (1 / 2 : ℝ) := mul_le_mul_right h12 _

/-- If the coupling error tends to zero, the laws converge. -/
theorem tendstoInDistribution_of_couplingError {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {Ω : ι → Type}
    [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)] {Ω' : Type}
    [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ'] {X : ∀ i, Ω i → E} {X' : Ω' → E}
    (hX : ∀ i, AEMeasurable (X i) (μ i)) (hX' : AEMeasurable X' μ')
    (h : Tendsto (fun i => couplingError ((μ i).map (X i)) (μ'.map X')) l (𝓝 0)) :
    TendstoInDistribution X l X' μ μ' := by
  refine ⟨hX, hX', ?_⟩
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  rintro f ⟨C, hC⟩ ⟨L, hL⟩
  have hb : ∃ C' : ℝ, ∀ x, ‖f x‖ ≤ C' := ⟨C + ‖f 0‖, fun x => by
    have h1 := hC x 0
    rw [dist_eq_norm] at h1
    calc ‖f x‖ = ‖(f x - f 0) + f 0‖ := by rw [sub_add_cancel]
      _ ≤ C + ‖f 0‖ := (norm_add_le _ _).trans (add_le_add_left h1 _)⟩
  rw [tendsto_iff_edist_tendsto_0]
  have h0 : Tendsto (fun i => ((L + 1 : ℝ≥0) : ℝ≥0∞) * couplingError ((μ i).map (X i)) (μ'.map X')) l (𝓝 0) := by
    have h1 := ENNReal.Tendsto.const_mul (a := ((L + 1 : ℝ≥0) : ℝ≥0∞)) h (Or.inr ENNReal.coe_ne_top)
    rwa [mul_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le) fun i => ?_
  rw [edist_eq_enorm_sub]
  exact enorm_integral_sub_le_couplingError (P := (μ i).map (X i)) (Q := μ'.map X') hL hb

end HardSphereFluctuations.Proofs.Fluctuation
