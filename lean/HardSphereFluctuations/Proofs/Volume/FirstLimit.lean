-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Paper.KineticTheorem
public import HardSphereFluctuations.Proofs.Kinetic.TestExtension
public import HardSphereFluctuations.Proofs.Volume.Gas
public import HardSphereFluctuations.Proofs.Volume.GaussianPaths
public import HardSphereFluctuations.Proofs.Volume.PathMap
public import HardSphereFluctuations.Proofs.Volume.Tests
import HardSphereFluctuations.Proofs.Kinetic.Observable
import HardSphereFluctuations.Proofs.Kinetic.PathSpace
import Mathlib.Tactic

@[expose] public section

/-!
# The limit `d ↓ 0` at a fixed cutoff

Theorem 2.1 holds for the rescaled gas with the tests `h_j(y / l, v)` as its scalar components. The joint path of the cloud is
the image of the path in `𝓗` under the map `x ↦ (√m ⟪x(l t / κ), e_j⟫)_j` from `D([0, l T / κ], 𝓗)` to `D([0, T], ℝ^m)`. This map is
continuous for the Skorokhod distance.
-/

namespace HardSphereFluctuations.Proofs.Volume

open scoped BigOperators ENNReal Topology InnerProductSpace
open MeasureTheory ProbabilityTheory Set Filter

/-- The element of `𝓗` that reads the `j`-th scalar component. -/
noncomputable def scalarElt {m : ℕ} (j : Fin m) : KineticSpace m := KineticSpace.mk 0 0 (Pi.single j 1)

lemma kineticTestFn_scalar {m : ℕ} (φ : Fin m → Phase → ℝ) (j : Fin m) :
    kineticTestFn φ 0 0 (Pi.single j 1) = φ j := by
  funext z
  have h1 : (0 : PhaseHs 5).eval z = 0 := by
    rw [← inner_phaseDirac (by norm_num) z, inner_zero_right]
  have h2 : (0 : Hs 3).eval z.1 = 0 := by
    rw [← inner_dirac (by norm_num) z.1, inner_zero_right]
  simp only [kineticTestFn, Pi.zero_apply, h1, h2, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
  rw [Finset.sum_eq_single j (fun i _ hi => by simp [Pi.single_eq_of_ne hi]) (by simp)]
  simp

/-- The map `e ↦ (c ⟪e, e_j⟫)_j` from `𝓗` to `ℝ^m`. -/
noncomputable def readScalars (c : ℝ) (m : ℕ) : KineticSpace m →L[ℝ] (Fin m → ℝ) :=
  ContinuousLinearMap.pi fun j => c • innerSL ℝ (scalarElt j)

lemma readScalars_apply (c : ℝ) {m : ℕ} (e : KineticSpace m) (j : Fin m) :
    readScalars c m e j = c * ⟪e, scalarElt j⟫_ℝ := by
  rw [real_inner_comm]
  rfl

/-- The first limit in Proposition 5.1, with the covariance [O, (2.23)] in the rescaled variables. -/
theorem cloud_first_limit {κ T β : ℝ} (hκ : 0 < κ) {G₀ : Vec3 → Vec3 → ℝ}
    {F : ℝ → Vec3 → Vec3 → ℝ} (hmass : 0 < cloudMass G₀)
    (hflow : IsRegularBoltzmannFlow β (cloudScale κ G₀ * (T / κ)) (scaledDatum κ (cloudScale κ G₀) G₀)
      (scaledFlow κ (cloudScale κ G₀) F))
    (hHS : HardSphereFlowExists) (hPD : PastedFlowExists) (hGT : GaussianTarget) (h51 : SharpCumulantLimits)
    (h62 : PastedGaussianLimit) (h71 : DiscrepancyBound)
    (hTR : TruncatedFlowRegular) (hAP : AutonomousPartition) (hKE : KineticEnvelope) (hIF : IndependentFactors)
    (hIC : InitialCumulants) (hST : StoppedSumBound) (hCB : CoarseHistoryBound) {m : ℕ} {h : Fin m → Vec3 → Vec3 → ℝ}
    (hh : ∀ j, IsInvariantTest (h j)) [MeasurableSpace C(Icc (0 : ℝ) T, Fin m → ℝ)]
    [BorelSpace C(Icc (0 : ℝ) T, Fin m → ℝ)] :
    (∀ d : ℝ, 0 < d → IsProbabilityMeasure (cloudLaw κ d G₀)) ∧
    (∀ d : ℝ, 0 < d → ∀ᵐ ω ∂(cloudLaw κ d G₀), IsCadlag (cloudPath κ T d G₀ h ω)) ∧
    ∃ (Q : Measure C(Icc (0 : ℝ) T, Fin m → ℝ)) (_ : IsProbabilityMeasure Q),
      IsGaussianPathLaw Q (fun p q => cloudMass G₀ *
        fluctuationCov (scaledFlow κ (cloudScale κ G₀) F)
          (cloudScale κ G₀ * (p.1 / κ), scaledObs (cloudScale κ G₀) fun z : Phase => h p.2 z.1 z.2)
          (cloudScale κ G₀ * (q.1 / κ), scaledObs (cloudScale κ G₀) fun z : Phase => h q.2 z.1 z.2)) ∧
      ∀ {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {d : ι → ℝ}, (∀ i, 0 < d i) → Tendsto d l (𝓝 0) →
        ∀ [∀ i, IsProbabilityMeasure (cloudLaw κ (d i) G₀)],
          TendstoInDistribution (fun i ω => CadlagPath.ofFun (cloudPath κ T (d i) G₀ h ω)) l
            CadlagPath.ofContinuous (fun i => cloudLaw κ (d i) G₀) Q := by
  have hl := cloudScale_pos hκ hmass
  set L := cloudScale κ G₀ with hL
  set c := cloudMass G₀ with hc
  set f₀ := scaledDatum κ L G₀ with hf₀
  let φ : Fin m → Phase → ℝ := fun j => scaledObs L fun z : Phase => h j z.1 z.2
  have hφ : ∀ j, IsFieldTest (φ j) := fun j => IsInvariantTest.isFieldTest (hh j) hl
  let _ : MeasurableSpace C(Icc (0 : ℝ) (L * (T / κ)), KineticSpace m) := borel _
  have _ : BorelSpace C(Icc (0 : ℝ) (L * (T / κ)), KineticSpace m) := ⟨rfl⟩
  obtain ⟨hprob, hcad, Q', hQ', hG', hlim'⟩ :=
    kinetic_process_limit hflow hφ hHS hPD hGT h51 h62 h71 hTR hAP hKE hIF hIC hST hCB
  have hΨ := Kinetic.kineticObservable_isKineticObservable hφ
  let a := timeUnit hκ hl T
  let π := readScalars (Real.sqrt c) m
  have hlaw : ∀ d : ℝ, 0 < d → (cloudLaw κ d G₀).map (dilateConfig L) = grandCanonicalLaw (L * d) f₀ :=
    fun d hd => cloudLaw_map_dilate hκ hd hl
  have hDm : ∀ d : ℝ, AEMeasurable (dilateConfig L) (cloudLaw κ d G₀) := fun d =>
    (measurable_dilateConfig L).aemeasurable
  have hprob' : ∀ d : ℝ, 0 < d → IsProbabilityMeasure (cloudLaw κ d G₀) := fun d hd =>
    (Measure.isProbabilityMeasure_map_iff (hDm d)).mp (by rw [hlaw d hd]; exact hprob _ (mul_pos hl hd))
  -- the path of the cloud is the image of the path in `𝓗`
  have hpath : ∀ d : ℝ, 0 < d → ∀ ω : Config, cloudPath κ T d G₀ h ω = fun t => π (fieldPath (L * d)
      (L * (T / κ)) f₀ (hardSphereDynamics (L * d) (L * (T / κ))) (kineticObservable φ) (dilateConfig L ω)
        (a t)) := by
    intro d hd ω
    funext t j
    have h1 := cloudField_eq hκ hd hmass (fun z : Phase => h j z.1 z.2) t.2 ω
    have h2 := Kinetic.inner_centeredField hflow (mul_pos hl hd) Kinetic.hardSphereRule_fair
      (fun N s hs => (hHS (L * d) (L * (T / κ)) (mul_pos hl hd) hflow.time_pos N).2 s hs) hΨ (a t).2
      (scalarElt j) (dilateConfig L ω)
    have h3 : (fun z => ⟪kineticObservable φ z, scalarElt j⟫_ℝ) = φ j := by
      rw [← kineticTestFn_scalar φ j]
      exact funext fun z => inner_kineticObservable φ 0 0 _ z
    rw [h3] at h2
    exact h1.trans ((congrArg (Real.sqrt c * ·) h2.symm).trans (readScalars_apply _ _ _).symm)
  have hcad' : ∀ d : ℝ, 0 < d → ∀ᵐ ω ∂(cloudLaw κ d G₀), IsCadlag (fieldPath (L * d) (L * (T / κ)) f₀
      (hardSphereDynamics (L * d) (L * (T / κ))) (kineticObservable φ) (dilateConfig L ω)) := fun d hd =>
    ae_of_ae_map (hDm d) (by rw [hlaw d hd]; exact hcad _ (mul_pos hl hd))
  refine ⟨hprob', fun d hd => ?_, Q'.map (mapCont a π), ?_, ?_, ?_⟩
  · filter_upwards [hcad' d hd] with ω hω
    rw [hpath d hd ω]
    exact (isCadlag_comp_orderIso hω a).continuous_comp π.continuous
  · exact (Measure.isProbabilityMeasure_map_iff (continuous_mapCont a π).measurable.aemeasurable).mpr hQ'
  · -- the covariance
    intro n x k _
    obtain ⟨v, hv, hLaw⟩ := hG' n (fun i => (a (x i).1, 0, 0, Pi.single (x i).2 1))
      (fun i => k i * Real.sqrt c) fun _ => mem_univ _
    have hcont : Continuous fun y : C(Icc (0 : ℝ) T, Fin m → ℝ) => ∑ i, k i * y (x i).1 (x i).2 := by
      refine continuous_finsetSum _ fun i _ => continuous_const.mul ?_
      exact (continuous_apply (x i).2).comp (continuous_eval_const (x i).1)
    refine ⟨v, hv.trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_),
      hcont.measurable.aemeasurable, ?_⟩
    · simp only [kineticTestFn_scalar]
      have hsq : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hmass.le
      calc _ = k i * k j * (Real.sqrt c * Real.sqrt c * fluctuationCov (scaledFlow κ L F)
            ((a (x i).1 : ℝ), φ (x i).2) ((a (x j).1 : ℝ), φ (x j).2)) := by ring
        _ = _ := by rw [hsq]; rfl
    · rw [Measure.map_map hcont.measurable (continuous_mapCont a π).measurable]
      rw [← hLaw.map_eq]
      congr 1
      funext y
      refine Finset.sum_congr rfl fun i _ => ?_
      change k i * π (y (a (x i).1)) (x i).2 = _
      rw [readScalars_apply]
      exact (mul_assoc _ _ _).symm
  · intro ι l _ d hd hd0 _
    have hε : ∀ i, 0 < L * d i := fun i => mul_pos hl (hd i)
    have hε0 : Tendsto (fun i => L * d i) l (𝓝 0) := by simpa using hd0.const_mul L
    have hinst : ∀ i, IsProbabilityMeasure (grandCanonicalLaw (L * d i) f₀) := fun i => hprob _ (hε i)
    have hcm := continuous_mapPath a (lipschitzWith_timeUnit_symm hκ hl T) π
    have hconv := (hlim' hε hε0).continuous_comp hcm
    have hQm := (continuous_mapCont a π).measurable
    have hcoe : ∀ i, (fun ω => CadlagPath.ofFun (cloudPath κ T (d i) G₀ h ω)) =ᵐ[cloudLaw κ (d i) G₀]
        (mapPath a π ∘ fun ω => CadlagPath.ofFun (fieldPath (L * d i) (L * (T / κ)) f₀
          (hardSphereDynamics (L * d i) (L * (T / κ))) (kineticObservable φ) ω)) ∘ dilateConfig L := fun i => by
      filter_upwards [hcad' (d i) (hd i)] with ω hω
      rw [hpath (d i) (hd i) ω]
      exact (mapPath_ofFun a π hω).symm
    have hXm : ∀ i, AEMeasurable (mapPath a π ∘ fun ω => CadlagPath.ofFun (fieldPath (L * d i) (L * (T / κ)) f₀
        (hardSphereDynamics (L * d i) (L * (T / κ))) (kineticObservable φ) ω))
        ((cloudLaw κ (d i) G₀).map (dilateConfig L)) := fun i => by
      rw [hlaw (d i) (hd i)]
      exact hconv.forall_aemeasurable i
    have hmap : ∀ i, (cloudLaw κ (d i) G₀).map (fun ω => CadlagPath.ofFun (cloudPath κ T (d i) G₀ h ω)) =
        (grandCanonicalLaw (L * d i) f₀).map (mapPath a π ∘ fun ω => CadlagPath.ofFun (fieldPath (L * d i)
          (L * (T / κ)) f₀ (hardSphereDynamics (L * d i) (L * (T / κ))) (kineticObservable φ) ω)) := fun i => by
      rw [Measure.map_congr (hcoe i), ← AEMeasurable.map_map_of_aemeasurable (hXm i) (hDm (d i)),
        hlaw (d i) (hd i)]
    have hOm : Measurable (CadlagPath.ofContinuous : C(Icc (0 : ℝ) T, Fin m → ℝ) → CadlagPath T (Fin m → ℝ)) :=
      Kinetic.continuous_ofContinuous.measurable
    have hmap' : (Q'.map (mapCont a π)).map CadlagPath.ofContinuous =
        Q'.map (mapPath a π ∘ CadlagPath.ofContinuous) := by
      rw [Measure.map_map hOm hQm]
      rfl
    have hprobQ : IsProbabilityMeasure (Q'.map (mapCont a π)) :=
      (Measure.isProbabilityMeasure_map_iff hQm.aemeasurable).mpr hQ'
    refine ⟨fun i => ((hXm i).comp_aemeasurable (hDm (d i))).congr (hcoe i).symm, hOm.aemeasurable, ?_⟩
    have e : ∀ i, (⟨(grandCanonicalLaw (L * d i) f₀).map (mapPath a π ∘ fun ω => CadlagPath.ofFun
        (fieldPath (L * d i) (L * (T / κ)) f₀ (hardSphereDynamics (L * d i) (L * (T / κ))) (kineticObservable φ)
          ω)), inferInstance⟩ : ProbabilityMeasure (CadlagPath T (Fin m → ℝ))) =
        ⟨(cloudLaw κ (d i) G₀).map (fun ω => CadlagPath.ofFun (cloudPath κ T (d i) G₀ h ω)), inferInstance⟩ :=
      fun i => Subtype.ext (hmap i).symm
    have e' : (⟨(Q'.map (mapCont a π)).map CadlagPath.ofContinuous, inferInstance⟩ :
        ProbabilityMeasure (CadlagPath T (Fin m → ℝ))) =
        ⟨Q'.map (mapPath a π ∘ CadlagPath.ofContinuous), inferInstance⟩ := Subtype.ext hmap'
    rw [e']
    exact hconv.tendsto.congr e

end HardSphereFluctuations.Proofs.Volume
