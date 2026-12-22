-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.BulkField.Features
public import HardSphereFluctuations.Proofs.BulkField.PathLimit
public import HardSphereFluctuations.Proofs.BulkField.Growth.GaussClosure
public import HardSphereFluctuations.Proofs.BulkField.Growth.Variance
public import HardSphereFluctuations.Proofs.BulkField.Growth.Response
public import HardSphereFluctuations.Proofs.BulkField.Growth.Parabolic
import HardSphereFluctuations.Proofs.BulkSpectra
import HardSphereFluctuations.Proofs.BulkHeatAndPath

@[expose] public section

/-!
# Corollary 7.2
-/

namespace HardSphereFluctuations.Proofs.BulkField

open scoped BigOperators NNReal
open MeasureTheory ProbabilityTheory Filter Topology Set
open HardSphereFluctuations.Proofs.BulkVelHeat Growth

/-- The Bochner integral of a heat response converges in `L²(Ω)` for every stationary velocity field. -/
theorem bulk_response_integrable_proof {D ν : ℝ} (hD : 0 < D) (hν : 0 < ν) (g : Vec3)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U : ℝ → (Vec3 → Vec3) → Lp ℝ 2 μ} (hU : IsStationaryVelocity ν μ U) (t : ℝ) :
    IntegrableOn (fun r : ℝ => U (t - r) (fun x a => heatKernel3D (D * r) x * g a))
      (Ioo (0 : ℝ) t) :=
  stationaryVelocity_heat_integrableOn hD hν g hU t

/-- The covariance of a heat response depends only on the covariance of the velocity. -/
theorem heatResponse_family {D ν : ℝ} (hD : 0 < D) (hν : 0 < ν) {g : Vec3} (hg : g ≠ 0)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U : ℝ → (Vec3 → Vec3) → Lp ℝ 2 μ} (hU : IsStationaryVelocity ν μ U) :
    IsCenteredGaussianFamily μ {t : ℝ | 0 ≤ t} (fun t s => bulkTwoTimeCov D ν g t s)
      (fun t ω => (∫ r in Ioo (0 : ℝ) t, U (t - r) (fun x a => heatKernel3D (D * r) x * g a) :
        Lp ℝ 2 μ) ω) := by
  have hg' := normSq3_ne_zero_of_ne_zero hg
  set F : ℝ × (Vec3 → Vec3) → Lp ℝ 2 μ := fun p => U p.1 p.2 with hF
  set T : Set (ℝ × (Vec3 → Vec3)) := {p | AdmissibleVecProbe p.2} with hT
  refine isCenteredGaussianFamily_of_mem
    (S := (Submodule.span ℝ (F '' T)).topologicalClosure)
    (fun z hz => gaussianFamily_isGaussL2_of_mem_closure (F := F) hU hz) (fun t _ => ?_)
    (fun t ht s hs => stationaryVelocity_heat_inner hD hν hg' hU ht hs)
  refine bochnerIntegral_mem_closedSubmodule _ (Submodule.isClosed_topologicalClosure _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  refine Submodule.le_topologicalClosure _ (Submodule.subset_span ?_)
  exact ⟨(t - r, fun x a => heatKernel3D (D * r) x * g a),
    heatGradProbe_admissible (mul_pos hD hr.1) g, rfl⟩

/-- The law of one temperature observable of the transient field. -/
lemma temperature_hasLaw {D ν : ℝ} {g : Vec3} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : ℝ × FluidTest → Ω → ℝ} (hY : IsCenteredGaussianFamily μ {p | 0 ≤ p.1} (transientCov D ν g) Y)
    (φ : SchwartzMap Vec3 ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∃ v : ℝ≥0, (v : ℝ) = transientCov D ν g (t, FluidTest.ofTemp φ) (t, FluidTest.ofTemp φ) ∧
      HasLaw (Y (t, FluidTest.ofTemp φ)) (gaussianReal 0 v) μ := by
  obtain ⟨v, hv, hL⟩ := hY 1 (fun _ => (t, FluidTest.ofTemp φ)) (fun _ => 1) (fun _ => ht)
  refine ⟨v, ?_, ?_⟩
  · simpa using hv
  · simpa using hL

theorem bulk_variance_growth_proof {D ν : ℝ} (hD : 0 < D) (hν : 0 < ν) {g : Vec3} (hg : g ≠ 0)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : ℝ × FluidTest → Ω → ℝ)
    (hY : IsCenteredGaussianFamily μ {p | 0 ≤ p.1} (transientCov D ν g) Y)
    (φ : SchwartzMap Vec3 ℝ) :
    (0 < bulkVarianceConstant D ν g ∧
      Integrable (fun k : Vec3 => transientExcessSpectrum D ν k g 1 1)) ∧
    Tendsto (fun t : ℝ => (∫ ω, Y (t, FluidTest.ofTemp φ) ω ^ 2 ∂μ) / Real.sqrt t) atTop
      (𝓝 (bulkVarianceConstant D ν g * (∫ x : Vec3, φ x) ^ 2)) ∧
    ((∫ x : Vec3, φ x) ≠ 0 → ∀ M : ℝ,
      Tendsto (fun t : ℝ => μ.real {ω | |Y (t, FluidTest.ofTemp φ) ω| ≤ M}) atTop (𝓝 0)) := by
  refine ⟨(bulk_variance_constant_pos_and_finite_proof D ν g hD hν
    (normSq3_ne_zero_of_ne_zero hg)).symm, ?_, fun hφ M => ?_⟩
  · refine (transientCov_ofTemp_div_sqrt_tendsto hD hν hg φ).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    obtain ⟨v, hv, hL⟩ := temperature_hasLaw hY φ ht
    rw [integral_sq_of_hasLaw_gaussian hL, hv]
  · have hgrow := transientCov_ofTemp_tendsto_atTop hD hν hg φ hφ
    rcases le_or_gt 0 M with hM | hM
    · refine (gaussian_unbounded_variance_not_tight_proof _ hgrow M hM).congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ), hgrow.eventually_gt_atTop 0] with t ht hpos
      obtain ⟨v, hv, hL⟩ := temperature_hasLaw hY φ ht
      have hv0 : v ≠ 0 := by
        rintro rfl
        rw [← hv] at hpos
        simp at hpos
      have hmeas : MeasurableSet {x : ℝ | |x| ≤ M} := measurableSet_le (by fun_prop) (by fun_prop)
      rw [← hv, ← gaussianReal_real_abs_le hv0, measureReal_def, measureReal_def,
        hL.measure_eq (p := fun x : ℝ => |x| ≤ M) hmeas]
    · refine tendsto_const_nhds.congr fun t => ?_
      have hempty : {ω | |Y (t, FluidTest.ofTemp φ) ω| ≤ M} = ∅ := by
        ext ω
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
        exact hM.trans_le (abs_nonneg _)
      rw [hempty, measureReal_empty]

/-- The rescaled temperatures have the covariance of `parabolicG`. -/
lemma rescaledTemperature_family {D ν : ℝ} (hD : 0 < D) (hν : 0 < ν) {g : Vec3}
    (hg : normSq3 g ≠ 0) {A : ℝ} (hA : 0 < A) {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : ℝ × FluidTest → Ω → ℝ} (hY : IsCenteredGaussianFamily μ {p | 0 ≤ p.1} (transientCov D ν g) Y)
    {m : ℕ} (φ : Fin m → SchwartzMap Vec3 ℝ) (T : ℝ) :
    IsCenteredGaussianFamily μ {p : ℝ × Fin m | p.1 ∈ Icc (0 : ℝ) T}
      (fun p q => inner ℝ (parabolicG hD hν hg (φ p.2) A hA p.1) (parabolicG hD hν hg (φ q.2) A hA q.1))
      (fun p ω => A ^ (-((1 : ℝ) / 4)) * Y (A * p.1, FluidTest.ofTemp (φ p.2)) ω) := by
  refine IsCenteredGaussianFamily.reindex
    (gaussianFamily_const_mul hY fun _ => A ^ (-((1 : ℝ) / 4)))
    (fun p : ℝ × Fin m => (A * p.1, FluidTest.ofTemp (φ p.2))) ?_ ?_
  · intro p hp
    exact mul_nonneg hA.le hp.1
  · intro p hp q hq
    rw [parabolicG_inner hD hν hg _ _ hA hp.1 hq.1, ← Real.rpow_add hA]
    norm_num

/-- The limit family has the covariance of the common response. -/
lemma limitResponse_family {D ν : ℝ} (hD : 0 < D) (hν : 0 < ν) {g : Vec3} (hg : g ≠ 0)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U : ℝ → (Vec3 → Vec3) → Lp ℝ 2 μ} (hU : IsStationaryVelocity ν μ U) {m : ℕ} (a : Fin m → ℝ)
    (T : ℝ) :
    IsCenteredGaussianFamily μ {p : ℝ × Fin m | p.1 ∈ Icc (0 : ℝ) T}
      (fun p q => inner ℝ (a p.2 • responseG hD hν (normSq3_ne_zero_of_ne_zero hg) p.1)
        (a q.2 • responseG hD hν (normSq3_ne_zero_of_ne_zero hg) q.1))
      (fun p ω => a p.2 * (∫ r in Ioo (0 : ℝ) p.1,
        U (p.1 - r) (fun x a => heatKernel3D (D * r) x * g a) : Lp ℝ 2 μ) ω) := by
  have h := IsCenteredGaussianFamily.reindex (heatResponse_family hD hν hg hU)
    (fun p : ℝ × Fin m => p.1) (S' := {p : ℝ × Fin m | p.1 ∈ Icc (0 : ℝ) T})
    (C' := fun p q => bulkTwoTimeCov D ν g p.1 q.1) (fun p hp => hp.1) (fun _ _ _ _ => rfl)
  refine IsCenteredGaussianFamily.reindex (gaussianFamily_const_mul h fun p => a p.2) id
    (fun _ hp => hp) fun p hp q hq => ?_
  rw [real_inner_smul_left, real_inner_smul_right, responseG_inner hD hν _ hp.1 hq.1]
  simp only [id_eq]
  ring

/-- The map from a real path to the path of its multiples is continuous. -/
lemma continuous_smulPath {T : ℝ} {m : ℕ} (a : Fin m → ℝ) :
    Continuous (fun f : C(Icc (0 : ℝ) T, ℝ) => (⟨fun t j => a j * f t,
      continuous_pi fun _ => continuous_const.mul f.continuous⟩ : C(Icc (0 : ℝ) T, Fin m → ℝ))) :=
  ContinuousMap.continuous_postcomp (⟨fun y j => a j * y, by fun_prop⟩ : C(ℝ, Fin m → ℝ))

theorem bulk_parabolic_limit_proof {D ν : ℝ} (hD : 0 < D) (hν : 0 < ν) {g : Vec3} (hg : g ≠ 0)
    {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {A : ι → ℝ} (hApos : ∀ i, 0 < A i)
    (hA : Tendsto A l atTop)
    {Ω : ι → Type} [∀ i, MeasurableSpace (Ω i)] (μ : ∀ i, Measure (Ω i))
    [∀ i, IsProbabilityMeasure (μ i)] (Y : ∀ i, ℝ × FluidTest → Ω i → ℝ)
    (hY : ∀ i, IsCenteredGaussianFamily (μ i) {p | 0 ≤ p.1} (transientCov D ν g) (Y i))
    {Ω' : Type} [MeasurableSpace Ω'] (μ' : Measure Ω') [IsProbabilityMeasure μ']
    (U : ℝ → (Vec3 → Vec3) → Lp ℝ 2 μ') (hU : IsStationaryVelocity ν μ' U)
    {m : ℕ} (φ : Fin m → SchwartzMap Vec3 ℝ) {T : ℝ} (hT : 0 < T)
    [MeasurableSpace (C(Icc (0 : ℝ) T, Fin m → ℝ))] [BorelSpace (C(Icc (0 : ℝ) T, Fin m → ℝ))]
    [MeasurableSpace (C(Icc (0 : ℝ) T, ℝ))] [BorelSpace (C(Icc (0 : ℝ) T, ℝ))]
    (X : ∀ i, Ω i → C(Icc (0 : ℝ) T, Fin m → ℝ))
    (hX : ∀ i, IsPathVersion (μ i) T
      (fun j t ω => A i ^ (-((1 : ℝ) / 4)) * Y i (A i * t, FluidTest.ofTemp (φ j)) ω) (X i))
    (V : Ω' → C(Icc (0 : ℝ) T, ℝ)) (hV : IsHeatResponse D g μ' U T V) :
    TendstoInDistribution X l
      (fun ω => (⟨fun t j => -(∫ x : Vec3, φ j x) * V ω t,
        continuous_pi fun _ => continuous_const.mul (V ω).continuous⟩ :
          C(Icc (0 : ℝ) T, Fin m → ℝ))) μ μ' := by
  have hg' := normSq3_ne_zero_of_ne_zero hg
  choose C hC0 hC using fun j => parabolicG_inc hD hν hg' (φ j)
  obtain ⟨K, hK0, hK⟩ := responseG_inc hD hν hg'
  set a : Fin m → ℝ := fun j => -(∫ x : Vec3, φ j x) with ha
  set B : ℝ := (∑ j, C j) + ∑ j, a j ^ 2 * K with hB
  have hC_le : ∀ j, C j ≤ B := fun j => by
    have h1 := Finset.single_le_sum (fun i _ => hC0 i) (Finset.mem_univ j)
    have h2 : 0 ≤ ∑ j, a j ^ 2 * K := Finset.sum_nonneg fun i _ => by positivity
    linarith
  have hK_le : ∀ j, a j ^ 2 * K ≤ B := fun j => by
    have h1 := Finset.single_le_sum (f := fun j => a j ^ 2 * K) (fun i _ => by positivity)
      (Finset.mem_univ j)
    have h2 : 0 ≤ ∑ j, C j := Finset.sum_nonneg fun i _ => hC0 i
    linarith
  refine tendstoInDistribution_of_features hT
    (fun i t j => parabolicG hD hν hg' (φ j) (A i) (hApos i) t)
    (fun t j => a j • responseG hD hν hg' t)
    (fun i t j => parabolicG_mem hD hν hg' _ _ _ _)
    (fun t j => gaussSpace.smul_mem _ (responseG_mem hD hν hg' t))
    (fun t ht j => parabolicG_tendsto hD hν hg' (φ j) hApos hA ht.1) (C := B)
    (fun i s hs t ht j => (hC j (A i) (hApos i) t s ht.1 hs.1).trans
      (mul_le_mul_of_nonneg_right (hC_le j) (Real.sqrt_nonneg _)))
    (fun s hs t ht j => ?_) μ
    (fun i j t ω => A i ^ (-((1 : ℝ) / 4)) * Y i (A i * t, FluidTest.ofTemp (φ j)) ω)
    (fun i => rescaledTemperature_family hD hν hg' (hApos i) (hY i) φ T) μ'
    (fun j t ω => a j * (∫ r in Ioo (0 : ℝ) t,
      U (t - r) (fun x b => heatKernel3D (D * r) x * g b) : Lp ℝ 2 μ') ω)
    (limitResponse_family hD hν hg hU a T) X hX _ ⟨?_, fun j t => ?_⟩
  · rw [← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    calc a j ^ 2 * ‖responseG hD hν hg' t - responseG hD hν hg' s‖ ^ 2
        ≤ a j ^ 2 * (K * Real.sqrt |t - s|) :=
          mul_le_mul_of_nonneg_left (hK t s ht.1 hs.1) (sq_nonneg _)
      _ = (a j ^ 2 * K) * Real.sqrt |t - s| := by ring
      _ ≤ B * Real.sqrt |t - s| := mul_le_mul_of_nonneg_right (hK_le j) (Real.sqrt_nonneg _)
  · exact (continuous_smulPath a).measurable.comp_aemeasurable hV.1
  · filter_upwards [hV.2 t] with ω hω
    change a j * V ω t = _
    rw [hω]

theorem bulk_response_exists_proof {D ν : ℝ} (hD : 0 < D) (hν : 0 < ν) {g : Vec3} (hg : g ≠ 0) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (U : ℝ → (Vec3 → Vec3) → Lp ℝ 2 μ), IsStationaryVelocity ν μ U ∧
      ∀ (T : ℝ), 0 < T → ∀ [MeasurableSpace (C(Icc (0 : ℝ) T, ℝ))]
        [BorelSpace (C(Icc (0 : ℝ) T, ℝ))], ∃ V, IsHeatResponse D g μ U T V := by
  have hg' := normSq3_ne_zero_of_ne_zero hg
  refine ⟨ℕ → ℝ, inferInstance, gaussSeqLaw, inferInstance, fun s w => velG ν w s, ?_, ?_⟩
  · refine IsCenteredGaussianFamily.reindex
      (isCenteredGaussianFamily_of_features (fun p : ℝ × (Vec3 → Vec3) => velG ν p.2 p.1)
        fun p => velG_mem ν p.2 p.1) id (fun _ _ => mem_univ _) fun p hp q hq => ?_
    exact velG_inner hν hp hq p.1 q.1
  · intro T hT _ _
    refine ⟨velHeatCommonResponse D ν g hD hν hg' T,
      velHeatCommonResponse_aemeasurable hD hν hg' hT, fun t => ?_⟩
    rw [velG_heat_integral hD hν hg' t.2.1]
    exact velHeatCommonResponse_ae_eq_iso8 hD hν hg' hT t

end HardSphereFluctuations.Proofs.BulkField
