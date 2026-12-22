-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.RestFluid
import HardSphereFluctuations.Proofs.BulkField.PathLimit
import HardSphereFluctuations.Lemma62.GaussianExtension
import Mathlib.Tactic

@[expose] public section

/-!
# Gaussian path laws from features in a separable Hilbert space

A centered Gaussian law on `C([0, T], ℝ^m)` is determined by its covariance. If the covariances are inner products of
features that converge in norm and have increments of at most `K |t - s|`, the laws converge weakly.
-/

namespace HardSphereFluctuations.Proofs.Volume

open scoped BigOperators InnerProductSpace
open MeasureTheory ProbabilityTheory Set Filter Topology
open HardSphereFluctuations.Proofs.BulkVelHeat HardSphereFluctuations.Proofs.BulkField

/-! ### An isometry into the Gaussian space -/

private lemma exists_orthonormal_bulk : ∃ e : ℕ → BulkL2, Orthonormal ℝ e := by
  let S : ℕ → Set (Vec3 × ℝ) := fun n => (Icc 0 1 : Set Vec3) ×ˢ Ico (n : ℝ) (n + 1)
  have hS : ∀ n, MeasurableSet (S n) := fun n => measurableSet_Icc.prod measurableSet_Ico
  have hv : ∀ n, ((volume : Measure Vec3).prod (volume : Measure ℝ)) (S n) = 1 := fun n => by
    rw [Measure.prod_prod, Real.volume_Ico]
    have h1 : (volume : Measure Vec3) (Icc 0 1) = 1 := by
      rw [Real.volume_Icc_pi]
      simp
    rw [h1]
    simp
  have hfin : ∀ n, ((volume : Measure Vec3).prod (volume : Measure ℝ)) (S n) ≠ ⊤ := fun n => by
    rw [hv n]; exact ENNReal.one_ne_top
  refine ⟨fun n => indicatorConstLp 2 (hS n) (hfin n) 1, orthonormal_iff_ite.mpr fun i j => ?_⟩
  rw [L2.real_inner_indicatorConstLp_one_indicatorConstLp_one (hS i) (hS j) (hfin i) (hfin j)]
  split_ifs with hij
  · subst hij
    rw [inter_self, Measure.real, hv]
    rfl
  · have hd : S i ∩ S j = ∅ := by
      refine eq_empty_of_forall_notMem fun p hp => hij ?_
      have h1 := hp.1.2
      have h2 := hp.2.2
      have h3 : (i : ℝ) < j + 1 := h1.1.trans_lt h2.2
      have h4 : (j : ℝ) < i + 1 := h2.1.trans_lt h1.2
      have h5 : i < j + 1 := by exact_mod_cast h3
      have h6 : j < i + 1 := by exact_mod_cast h4
      omega
    rw [hd]
    simp

private lemma exists_isometry_gaussSpace (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] :
    ∃ U : H →ₗᵢ[ℝ] GL2, ∀ x, U x ∈ gaussSpace := by
  obtain ⟨e, he⟩ := exists_orthonormal_bulk
  have horth : Orthonormal ℝ fun n => (iso8 (Pi.single 0 (e n)) : GL2) := by
    rw [orthonormal_iff_ite] at he ⊢
    intro i j
    rw [iso8_inner, Finset.sum_eq_single 0 (fun r _ hr => by simp [Pi.single_eq_of_ne hr]) (by simp)]
    simpa using he i j
  obtain ⟨U, hU⟩ := Lemma62.GaussianFeatures.GaussianExtensionAux.exists_isometry_of_orthonormal (H := H) horth
  refine ⟨U, fun x => ?_⟩
  have hle : (Submodule.span ℝ ((fun n => (iso8 (Pi.single 0 (e n)) : GL2)) '' univ)).topologicalClosure ≤
      gaussSpace := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) gaussSpace_isClosed
    rintro _ ⟨n, -, rfl⟩
    exact ⟨_, rfl⟩
  exact hle (hU x)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] {T : ℝ} {m : ℕ}

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
private lemma sq_increment_le (U : H →ₗᵢ[ℝ] GL2) {Φ : ℝ → Fin m → H} {K : ℝ}
    (hinc : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ∀ j, ‖Φ t j - Φ s j‖ ≤ K * |t - s|) :
    ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, ∀ j,
      ‖U (Φ t j) - U (Φ s j)‖ ^ 2 ≤ K ^ 2 * Real.sqrt T ^ 3 * Real.sqrt |t - s| := by
  intro s hs t ht j
  rw [← map_sub, U.norm_map]
  have h0 : |t - s| ≤ T := abs_le.mpr ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩
  have hx0 := Real.sqrt_nonneg |t - s|
  have hx : Real.sqrt |t - s| ≤ Real.sqrt T := Real.sqrt_le_sqrt h0
  have hxx : |t - s| = Real.sqrt |t - s| ^ 2 := (Real.sq_sqrt (abs_nonneg _)).symm
  have h1 : ‖Φ t j - Φ s j‖ ^ 2 ≤ (K * |t - s|) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hinc s hs t ht j) 2
  have h2 : |t - s| ^ 2 = Real.sqrt |t - s| ^ 3 * Real.sqrt |t - s| := by
    rw [hxx, Real.sqrt_sq hx0]; ring
  have h3 : Real.sqrt |t - s| ^ 3 ≤ Real.sqrt T ^ 3 := pow_le_pow_left₀ hx0 hx 3
  calc ‖Φ t j - Φ s j‖ ^ 2 ≤ K ^ 2 * |t - s| ^ 2 := by rw [← mul_pow]; exact h1
    _ = K ^ 2 * (Real.sqrt |t - s| ^ 3 * Real.sqrt |t - s|) := by rw [h2]
    _ ≤ K ^ 2 * (Real.sqrt T ^ 3 * Real.sqrt |t - s|) := by gcongr
    _ = K ^ 2 * Real.sqrt T ^ 3 * Real.sqrt |t - s| := by ring

/-! ### Path laws -/

variable [MeasurableSpace C(Icc (0 : ℝ) T, Fin m → ℝ)] [BorelSpace C(Icc (0 : ℝ) T, Fin m → ℝ)]

/-- `Q` is the centered Gaussian law on `C([0, T], ℝ^m)` with the covariance `K`. -/
def IsGaussianPathLaw (Q : Measure C(Icc (0 : ℝ) T, Fin m → ℝ))
    (K : Icc (0 : ℝ) T × Fin m → Icc (0 : ℝ) T × Fin m → ℝ) : Prop :=
  IsCenteredGaussianFamily Q univ K fun p x => x p.1 p.2

/-- The coordinate process on `C([0, T], ℝ^m)`, defined for all real times. -/
private noncomputable def coordProc (T : ℝ) (m : ℕ) (j : Fin m) (t : ℝ) (x : C(Icc (0 : ℝ) T, Fin m → ℝ)) : ℝ :=
  open Classical in if ht : t ∈ Icc (0 : ℝ) T then x ⟨t, ht⟩ j else 0

omit [MeasurableSpace C(Icc (0 : ℝ) T, Fin m → ℝ)] [BorelSpace C(Icc (0 : ℝ) T, Fin m → ℝ)] in
private lemma coordProc_of_mem (j : Fin m) (t : Icc (0 : ℝ) T) (x : C(Icc (0 : ℝ) T, Fin m → ℝ)) :
    coordProc T m j t x = x t j := by
  unfold coordProc
  exact dite_eq_left t.2

omit [BorelSpace C(Icc (0 : ℝ) T, Fin m → ℝ)] in
private lemma isPathVersion_coordProc (Q : Measure C(Icc (0 : ℝ) T, Fin m → ℝ)) :
    IsPathVersion Q T (coordProc T m) fun x => x :=
  ⟨aemeasurable_id, fun j t => ae_of_all _ fun x => (coordProc_of_mem j t x).symm⟩

omit [BorelSpace C(Icc (0 : ℝ) T, Fin m → ℝ)] in
private lemma family_coordProc {Q : Measure C(Icc (0 : ℝ) T, Fin m → ℝ)} {C : ℝ × Fin m → ℝ × Fin m → ℝ}
    (hQ : IsGaussianPathLaw Q fun p q => C (p.1, p.2) (q.1, q.2)) :
    IsCenteredGaussianFamily Q {p : ℝ × Fin m | p.1 ∈ Icc (0 : ℝ) T} C fun p => coordProc T m p.2 p.1 := by
  intro n x c hx
  obtain ⟨v, hv, hL⟩ := hQ n (fun i => (⟨(x i).1, hx i⟩, (x i).2)) c fun _ => mem_univ _
  refine ⟨v, hv, hL.congr (ae_of_all _ fun y => Finset.sum_congr rfl fun i _ =>
    congrArg (c i * ·) (coordProc_of_mem (x i).2 ⟨(x i).1, hx i⟩ y))⟩

/-- The law of a version with continuous paths of a Gaussian family. -/
theorem gaussianPathLaw_eq_map {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {C : ℝ × Fin m → ℝ × Fin m → ℝ} {Z : Fin m → ℝ → Ω → ℝ}
    (hZ : IsCenteredGaussianFamily μ {p : ℝ × Fin m | p.1 ∈ Icc 0 T} C fun p => Z p.2 p.1)
    {X : Ω → C(Icc (0 : ℝ) T, Fin m → ℝ)} (hX : IsPathVersion μ T Z X)
    {Q : Measure C(Icc (0 : ℝ) T, Fin m → ℝ)} [IsProbabilityMeasure Q]
    (hQ : IsGaussianPathLaw Q fun p q => C (p.1, p.2) (q.1, q.2)) : μ.map X = Q := by
  have h := law_eq_of_same_cov hZ (family_coordProc hQ) hX (isPathVersion_coordProc Q)
  rwa [Measure.map_id'] at h

/-- The Gaussian law exists. -/
theorem exists_gaussianPathLaw (hT : 0 < T) (Φ : ℝ → Fin m → H) {K : ℝ}
    (hinc : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ∀ j, ‖Φ t j - Φ s j‖ ≤ K * |t - s|) :
    ∃ Q : Measure C(Icc (0 : ℝ) T, Fin m → ℝ), IsProbabilityMeasure Q ∧
      IsGaussianPathLaw Q fun p q => ⟪Φ p.1 p.2, Φ q.1 q.2⟫_ℝ := by
  obtain ⟨U, hU⟩ := exists_isometry_gaussSpace H
  obtain ⟨X, hXm, hX⟩ := exists_pathVersion_of_features hT (fun t j => U (Φ t j)) (fun t j => hU _)
    (sq_increment_le U hinc)
  refine ⟨gaussSeqLaw.map X, inferInstance, fun n x c _ => ?_⟩
  obtain ⟨v, hv, hL⟩ := isCenteredGaussianFamily_of_features
    (fun p : Icc (0 : ℝ) T × Fin m => U (Φ p.1 p.2)) (fun p => hU _) n x c fun _ => mem_univ _
  refine ⟨v, hv.trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_), ?_⟩
  · exact congrArg (c i * c j * ·) (U.inner_map_map _ _)
  have hae : (fun ω => ∑ i, c i * X ω (x i).1 (x i).2) =ᵐ[gaussSeqLaw]
      fun ω => ∑ i, c i * (U (Φ (x i).1 (x i).2) : GL2) ω := by
    have hall : ∀ᵐ ω ∂gaussSeqLaw, ∀ i, X ω (x i).1 (x i).2 = (U (Φ (x i).1 (x i).2) : GL2) ω :=
      ae_all_iff.mpr fun i => hX (x i).2 (x i).1
    filter_upwards [hall] with ω hω
    exact Finset.sum_congr rfl fun i _ => by rw [hω i]
  have hcont : Continuous fun y : C(Icc (0 : ℝ) T, Fin m → ℝ) => ∑ i, c i * y (x i).1 (x i).2 := by
    refine continuous_finsetSum _ fun i _ => continuous_const.mul ?_
    exact (continuous_apply (x i).2).comp (continuous_eval_const (x i).1)
  refine ⟨hcont.measurable.aemeasurable, ?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable hcont.measurable.aemeasurable hXm]
  exact (hL.congr hae).map_eq

/-- Weak convergence of the Gaussian laws. -/
theorem gaussianPathLaw_tendsto (hT : 0 < T) {ι : Type} {l : Filter ι} [l.IsCountablyGenerated]
    {Φ : ι → ℝ → Fin m → H} {Φ' : ℝ → Fin m → H}
    (hlim : ∀ t ∈ Icc 0 T, ∀ j, Tendsto (fun i => Φ i t j) l (𝓝 (Φ' t j))) {K : ℝ}
    (hinc : ∀ i, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ∀ j, ‖Φ i t j - Φ i s j‖ ≤ K * |t - s|)
    (hinc' : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ∀ j, ‖Φ' t j - Φ' s j‖ ≤ K * |t - s|)
    {Q : ι → Measure C(Icc (0 : ℝ) T, Fin m → ℝ)} [∀ i, IsProbabilityMeasure (Q i)]
    {Q' : Measure C(Icc (0 : ℝ) T, Fin m → ℝ)} [IsProbabilityMeasure Q']
    (hQ : ∀ i, IsGaussianPathLaw (Q i) fun p q => ⟪Φ i p.1 p.2, Φ i q.1 q.2⟫_ℝ)
    (hQ' : IsGaussianPathLaw Q' fun p q => ⟪Φ' p.1 p.2, Φ' q.1 q.2⟫_ℝ) :
    TendstoInDistribution (fun _ x => x) l (fun x => x) Q Q' := by
  obtain ⟨U, hU⟩ := exists_isometry_gaussSpace H
  refine tendstoInDistribution_of_features hT (fun i t j => U (Φ i t j)) (fun t j => U (Φ' t j))
    (fun i t j => hU _) (fun t j => hU _) (fun t ht j => (U.continuous.tendsto _).comp (hlim t ht j))
    (fun i => sq_increment_le U (hinc i)) (sq_increment_le U hinc') Q (fun _ => coordProc T m)
    (fun i => family_coordProc ?_) Q' (coordProc T m) (family_coordProc ?_) _
    (fun i => isPathVersion_coordProc (Q i)) _ (isPathVersion_coordProc Q')
  · simpa only [U.inner_map_map] using hQ i
  · simpa only [U.inner_map_map] using hQ'

end HardSphereFluctuations.Proofs.Volume
