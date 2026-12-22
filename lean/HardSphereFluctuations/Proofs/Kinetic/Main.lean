-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Comparison
public import HardSphereFluctuations.Proofs.Kinetic.Increments
public import HardSphereFluctuations.Proofs.Kinetic.Interpolation
public import HardSphereFluctuations.Proofs.Kinetic.Observable
public import HardSphereFluctuations.Proofs.Kinetic.PathLimit
public import HardSphereFluctuations.Proofs.Kinetic.TestExtension

@[expose] public section

/-!
# Theorem 2.1 from Lemma 2.2 and the published results
-/

namespace HardSphereFluctuations.Proofs.Kinetic

open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction InnerProductSpace
open MeasureTheory ProbabilityTheory Set Filter

variable {β T : ℝ} {f₀ : Vec3 → Vec3 → ℝ} {f : ℝ → Vec3 → Vec3 → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]

/-- The covariance of the limit, on pairs of a time and an element of `E`. -/
noncomputable def observableCov (T : ℝ) (f : ℝ → Vec3 → Vec3 → ℝ) (Ψ : Phase → E)
    (p q : Icc (0 : ℝ) T × E) : ℝ :=
  fluctuationCov f (p.1, fun z => ⟪Ψ z, p.2⟫_ℝ) (q.1, fun z => ⟪Ψ z, q.2⟫_ℝ)

/-- The number of cells `⌈T μ⌉`. -/
noncomputable def cellCount (T ε : ℝ) : ℕ := ⌈T / ε ^ 2⌉₊

lemma cellCount_pos {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε) : 0 < cellCount T ε :=
  Nat.ceil_pos.2 (by positivity)

lemma cell_length_le {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε) : T / cellCount T ε ≤ ε ^ 2 := by
  have hn : (0 : ℝ) < cellCount T ε := by exact_mod_cast cellCount_pos hT hε
  rw [div_le_iff₀ hn]
  have h : T / ε ^ 2 ≤ (cellCount T ε : ℝ) := Nat.le_ceil (T / ε ^ 2)
  rw [div_le_iff₀ (by positivity)] at h
  rwa [mul_comm]

lemma cellCount_le {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε) : (cellCount T ε : ℝ) * ε ^ 2 ≤ T + ε ^ 2 := by
  have h := (Nat.ceil_lt_add_one (a := T / ε ^ 2) (by positivity)).le
  have h2 : 0 < ε ^ 2 := by positivity
  calc (cellCount T ε : ℝ) * ε ^ 2 ≤ (T / ε ^ 2 + 1) * ε ^ 2 := mul_le_mul_of_nonneg_right h h2.le
    _ = T + ε ^ 2 := by field_simp

lemma half_le_cell_length {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε) (hεT : ε ^ 2 ≤ T) :
    1 / 2 * ε ^ 2 ≤ T / cellCount T ε := by
  have hn : (0 : ℝ) < cellCount T ε := by exact_mod_cast cellCount_pos hT hε
  rw [le_div_iff₀ hn]
  nlinarith [cellCount_le hT hε]

/-- The pasted field with its interpolation satisfies the hypotheses of the limit theorem along every sequence
of diameters that tends to zero. -/
theorem pasted_isPathApproximation (hf : IsRegularBoltzmannFlow β T f₀ f) (hPD : PastedFlowExists)
    (hGT : GaussianTarget) {Γ L : ℕ} (hL : 0 < L) (hMB : MarkBounds T f₀ Γ L) (hlim : HasPhaseLimits T f₀ Γ L)
    (hsmooth : ∀ (m : ℕ) (obs : Fin m → ℝ) (φ : Fin m → Phase → ℝ), (∀ k, obs k ∈ Icc 0 T) →
      (∀ k, ContDiff ℝ (⊤ : ℕ∞) (φ k) ∧ HasCompactSupport (φ k)) → PastedFddLimit T f₀ f Γ L obs φ)
    {Ψ : Phase → E} (hΨ : IsKineticObservable Ψ) {ι : Type*} {l : Filter ι} {ε : ι → ℝ} (hε : ∀ i, 0 < ε i)
    (hε0 : Tendsto ε l (𝓝 0)) :
    IsPathApproximation l (fun i => grandCanonicalLaw (ε i) f₀)
      (fun i (t : Icc (0 : ℝ) T) ω => centeredField (ε i) f₀ (pastedDynamics (ε i) T Γ L) Ψ t ω)
      (fun i ω => cellPath hf.time_pos (cellCount_pos hf.time_pos (hε i))
        fun t => centeredField (ε i) f₀ (pastedDynamics (ε i) T Γ L) Ψ t ω)
      (observableCov T f Ψ) := by
  have hT := hf.time_pos
  have hprob : ∀ i, IsProbabilityMeasure (grandCanonicalLaw (ε i) f₀) := fun i =>
    grandCanonicalLaw_isProbabilityMeasure hf (hε i)
  have hεl : Tendsto ε l (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨hε0, Eventually.of_forall hε⟩
  have hflow : ∀ i N, ∀ t ∈ Icc 0 T, AEMeasurable (fun z => pastedDynamics (ε i) T Γ L N z t)
      ((volume : Measure (Fin N → Phase)).restrict (nonOverlapping (ε i) N)) := fun i N t ht =>
    ((hPD (ε i) T Γ L (hε i) hT hL N).2 t ht).mono_measure Measure.restrict_le_self
  have hmeas : ∀ i, ∀ t ∈ Icc 0 T,
      AEStronglyMeasurable (centeredField (ε i) f₀ (pastedDynamics (ε i) T Γ L) Ψ t)
        (grandCanonicalLaw (ε i) f₀) := fun i t ht =>
    centeredField_aestronglyMeasurable hf (hε i) (hflow i) hΨ.continuous ht
  have hcad : ∀ i ω, IsCadlag fun t : Icc (0 : ℝ) T =>
      centeredField (ε i) f₀ (pastedDynamics (ε i) T Γ L) Ψ t ω := fun i ω =>
    fieldPath_cadlag hf (hε i) (pastedRule_fair _ _ _ _) (hflow i) hΨ ω
  have hsmall : ∀ ε₀ : ℝ, 0 < ε₀ → ∀ᶠ i in l, ε i ∈ Ioc 0 ε₀ := fun ε₀ h0 =>
    hεl.eventually (Ioc_mem_nhdsGT h0)
  have hsq : ∀ᶠ i in l, ε i ^ 2 ≤ T := by
    have h : Tendsto (fun i => ε i ^ 2) l (𝓝 0) := by simpa using hε0.pow 2
    exact h.eventually (Iic_mem_nhds hT)
  refine ⟨fun i t => hmeas i t t.2, fun i => Eventually.of_forall (hcad i),
    fun i t => cellInterp_aestronglyMeasurable hT (cellCount_pos hT (hε i)) (hmeas i) t.2, ?_, ?_, ?_, ?_, ?_⟩
  · -- the interpolation is close to the process
    intro δ hδ
    obtain ⟨C, ε₀, hC, hε₀, hosc⟩ := cell_oscillation hf hPD hL hMB hΨ (c₀ := 1 / 2) (by norm_num)
    have hbound : ∀ᶠ i in l, grandCanonicalLaw (ε i) f₀ {ω | ∃ t : Icc (0 : ℝ) T,
        δ ≤ ‖centeredField (ε i) f₀ (pastedDynamics (ε i) T Γ L) Ψ t ω -
          cellPath hT (cellCount_pos hT (hε i))
            (fun t => centeredField (ε i) f₀ (pastedDynamics (ε i) T Γ L) Ψ t ω) t‖} ≤
        ENNReal.ofReal (16 * C / δ ^ 4 * ((T + ε i ^ 2) * ε i ^ 2)) := by
      filter_upwards [hsmall ε₀ hε₀, hsq] with i hi hi2
      have hn := cellCount_pos hT (hε i)
      have hnR : (0 : ℝ) < cellCount T (ε i) := by exact_mod_cast hn
      have hcell : ∀ k : ℕ, ((k : ℝ) + 1) * T / cellCount T (ε i) - k * T / cellCount T (ε i) =
          T / cellCount T (ε i) := fun k => by ring
      have h := cellInterp_close hT hn (hmeas i) (Eventually.of_forall (hcad i))
        (D := C * ε i ^ 4) (by positivity) (fun k hk => by
          refine hosc (ε i) hi _ _ (by positivity) ?_ ?_ ?_
          · rw [div_le_iff₀ hnR]
            have : ((k : ℝ) + 1) ≤ cellCount T (ε i) := by exact_mod_cast hk
            nlinarith
          · rw [hcell k]; exact half_le_cell_length hT (hε i) hi2
          · rw [hcell k]; exact cell_length_le hT (hε i)) hδ
      refine le_trans (measure_mono ?_) (h.trans (ENNReal.ofReal_le_ofReal ?_))
      · rintro ω ⟨t, ht⟩
        exact ⟨t, t.2, ht⟩
      · have h1 := cellCount_le hT (hε i)
        have h2 : 16 * (cellCount T (ε i) : ℝ) * (C * ε i ^ 4) / δ ^ 4 =
            16 * C / δ ^ 4 * ((cellCount T (ε i) * ε i ^ 2) * ε i ^ 2) := by ring
        rw [h2]
        gcongr
    have hzero : Tendsto (fun i => ENNReal.ofReal (16 * C / δ ^ 4 * ((T + ε i ^ 2) * ε i ^ 2))) l (𝓝 0) := by
      have h1 : Tendsto (fun i => 16 * C / δ ^ 4 * ((T + ε i ^ 2) * ε i ^ 2)) l
          (𝓝 (16 * C / δ ^ 4 * ((T + 0 ^ 2) * 0 ^ 2))) :=
        ((tendsto_const_nhds.add (hε0.pow 2)).mul (hε0.pow 2)).const_mul _
      have h2 := ENNReal.tendsto_ofReal h1
      simpa using h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
      (Eventually.of_forall fun _ => zero_le) hbound
  · -- Kolmogorov bound for the interpolation
    obtain ⟨C, ε₀, hC, hε₀, hinc⟩ := increment_fourth_moment hf hPD hL hMB hΨ (c₀ := 1 / 2) (by norm_num)
    refine ⟨27 * C, ?_⟩
    filter_upwards [hsmall ε₀ hε₀, hsq] with i hi hi2 s t
    exact cellInterp_increment hT (cellCount_pos hT (hε i)) (hmeas i) hC
      (fun u w hu hw huw => hinc (ε i) hi u w hu hw ((half_le_cell_length hT (hε i) hi2).trans huw)) s s.2 t t.2
  · -- second moments
    obtain ⟨C, ε₀, hC, hε₀, hsec⟩ := second_moment_le (E := E) hf hPD hL hMB
    obtain ⟨C', hC'⟩ := hΨ.growth
    refine ⟨C * |C'| ^ 2, ?_⟩
    filter_upwards [hsmall ε₀ hε₀] with i hi t
    refine hsec (ε i) hi t t.2 Ψ |C'| hΨ.continuous (abs_nonneg _) fun z => (hC' z.1 z.2).trans ?_
    have h1 : (1 : ℝ) ≤ 1 + norm3 z.2 := by unfold norm3; linarith [Real.sqrt_nonneg (normSq3 z.2)]
    calc C' * (1 + norm3 z.2) ^ 2 ≤ |C'| * (1 + norm3 z.2) ^ 2 := by gcongr; exact le_abs_self _
      _ ≤ |C'| * (1 + norm3 z.2) ^ 3 := by gcongr; norm_num
  · -- finite-rank tail
    intro t δ hδ
    obtain ⟨S, hS, hev⟩ := fixed_time_tail hf hPD hL hMB hlim hΨ t.2 hδ
    exact ⟨S, hS, hεl.eventually hev⟩
  · -- finite-dimensional laws
    intro m p
    obtain ⟨v, hv, hg⟩ := tame_fdd_limit hf hPD hGT hL hMB hsmooth (fun k => ((p k).1 : ℝ))
      (fun k z => ⟪Ψ z, (p k).2⟫_ℝ) (fun k => (p k).1.2) (fun k => hΨ.tame _)
    refine ⟨v, hv, fun g => ((hg g).comp hεl).congr fun i => ?_⟩
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    refine congrArg g (Finset.sum_congr rfl fun k _ => ?_)
    exact (inner_centeredField hf (hε i) (pastedRule_fair _ _ _ _) (hflow i) hΨ (p k).1.2 (p k).2 ω).symm

/-- The limit theorem for a general observable. -/
theorem observable_path_limit (hf : IsRegularBoltzmannFlow β T f₀ f) (hHS : HardSphereFlowExists)
    (hPD : PastedFlowExists) (hGT : GaussianTarget) (h51 : SharpCumulantLimits) (h62 : PastedGaussianLimit)
    (h71 : DiscrepancyBound) (hMB : ∀ᶠ Γ : ℕ in atTop, ∀ᶠ L : ℕ in atTop, MarkBounds T f₀ Γ L) {Ψ : Phase → E}
    (hΨ : IsKineticObservable Ψ) [MeasurableSpace C(Icc (0 : ℝ) T, E)] [BorelSpace C(Icc (0 : ℝ) T, E)] :
    ∃ (Q : Measure C(Icc (0 : ℝ) T, E)) (_ : IsProbabilityMeasure Q),
      IsCenteredGaussianFamily Q univ (observableCov T f Ψ) (fun p x => ⟪x p.1, p.2⟫_ℝ) ∧
      ∀ {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {ε : ι → ℝ}, (∀ i, 0 < ε i) → Tendsto ε l (𝓝 0) →
        ∀ [∀ i, IsProbabilityMeasure (grandCanonicalLaw (ε i) f₀)],
          TendstoInDistribution
            (fun i ω => CadlagPath.ofFun (fieldPath (ε i) T f₀ (hardSphereDynamics (ε i) T) Ψ ω)) l
            CadlagPath.ofContinuous (fun i => grandCanonicalLaw (ε i) f₀) Q := by
  have hT := hf.time_pos
  obtain ⟨η, hη, h71'⟩ := h71 β T f₀ f hf
  obtain ⟨Γ, hΓ1, hΓ2, hΓ3, hΓ4⟩ :=
    (hMB.and ((h51 β T f₀ f hf).and ((h62 β T f₀ f hf).and h71'))).exists
  obtain ⟨L, hMB', h51', h62', hd, hL⟩ :=
    (hΓ1.and (hΓ2.and (hΓ3.and (hΓ4.and (eventually_gt_atTop 0))))).exists
  have hlim : HasPhaseLimits T f₀ Γ L := fun t ht r hr => (h51' 1 (fun _ => t) fun _ => ht).2 r hr
  have happ := fun {ι : Type} {l : Filter ι} {ε : ι → ℝ} (hε : ∀ i, 0 < ε i) (hε0 : Tendsto ε l (𝓝 0)) =>
    pasted_isPathApproximation hf hPD hGT hL hMB' hlim h62' hΨ hε hε0
  -- the limit law, from the sequence `1 / (n + 1)`
  have hseq : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have : ∀ n : ℕ, IsProbabilityMeasure (grandCanonicalLaw (1 / ((n : ℝ) + 1)) f₀) := fun n =>
    grandCanonicalLaw_isProbabilityMeasure hf (hseq n)
  obtain ⟨Q, hQ, hQG⟩ := (happ hseq tendsto_one_div_add_atTop_nhds_zero_nat).exists_limit
  refine ⟨Q, hQ, hQG, ?_⟩
  intro ι l _ ε hε hε0 _
  have hεl : Tendsto ε l (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨hε0, Eventually.of_forall hε⟩
  have hP := (happ hε hε0).tendsto hQG
  have hflow : ∀ i N, ∀ t ∈ Icc 0 T, AEMeasurable (fun z => hardSphereDynamics (ε i) T N z t)
      ((volume : Measure (Fin N → Phase)).restrict (nonOverlapping (ε i) N)) := fun i N t ht =>
    (hHS (ε i) T (hε i) hT N).2 t ht
  exact tendstoInDistribution_of_close
    (X' := fun i (t : Icc (0 : ℝ) T) ω => centeredField (ε i) f₀ (hardSphereDynamics (ε i) T) Ψ t ω)
    (fun i t => centeredField_aestronglyMeasurable hf (hε i) (hflow i) hΨ.continuous t.2)
    (happ hε hε0).cadlag
    (fun i => Eventually.of_forall fun ω => fieldPath_cadlag hf (hε i) hardSphereRule_fair (hflow i) hΨ ω)
    (fun δ hδ => (hardSphere_close hf hHS hPD hL hη hd hΨ hδ).comp hεl) hP

end HardSphereFluctuations.Proofs.Kinetic
