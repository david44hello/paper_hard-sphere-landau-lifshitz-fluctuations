-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.BulkField.Features
import HardSphereFluctuations.Proofs.BulkHeatAndPath
import HardSphereFluctuations.Proofs.BulkGaussianResponse
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Process.FiniteDimensionalLaws
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Convergence in law of continuous Gaussian paths from convergence in one Hilbert space

A Gaussian family is determined by its covariance. If the covariances are inner products of features in
`gaussSpace` that converge in norm and have uniformly Hölder increments, then every choice of continuous
versions, on any probability spaces, converges in law in `C([0, T], ℝ^m)`.
-/

namespace HardSphereFluctuations.Proofs.BulkField

open scoped BigOperators NNReal
open MeasureTheory ProbabilityTheory Filter Topology Set
open HardSphereFluctuations.Proofs.BulkVelHeat

/-! ### Elements of the Gaussian space -/

/-- The law of an element of `gaussSpace`. -/
private lemma exists_hasLaw_of_mem {G : GL2} (hG : G ∈ gaussSpace) :
    ∃ v : ℝ≥0, (v : ℝ) = ‖G‖ ^ 2 ∧ HasLaw (fun ω => G ω) (gaussianReal 0 v) gaussSeqLaw := by
  obtain ⟨u, rfl⟩ := hG
  refine ⟨_, ?_, iso8_hasLaw u⟩
  exact (iso8_norm_sq u).symm

/-- A finite linear combination in `L²` is the pointwise one almost surely. -/
private lemma coeFn_sum_smul {κ : Type*} (s : Finset κ) (c : κ → ℝ) (G : κ → GL2) :
    (fun ω => (∑ i ∈ s, c i • G i : GL2) ω) =ᵐ[gaussSeqLaw] fun ω => ∑ i ∈ s, c i * G i ω := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero _ _ _
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (c a • G a) (∑ i ∈ s, c i • G i), Lp.coeFn_smul (c a) (G a), ih]
      with ω h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, smul_eq_mul]

/-- The square integral of an element of `L²`. -/
private lemma integral_sq_coeFn (G : GL2) : ∫ ω, (G ω) ^ 2 ∂gaussSeqLaw = ‖G‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  change (G ω) ^ 2 = inner ℝ (G ω) (G ω)
  rw [RCLike.inner_apply, conj_trivial, sq]

private lemma norm_sum_smul_sq {n : ℕ} (c : Fin n → ℝ) (G : Fin n → GL2) :
    ‖∑ i, c i • G i‖ ^ 2 = ∑ i, ∑ j, c i * c j * inner ℝ (G i) (G j) := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right]
  ring

/-- Elements of `gaussSpace` form a centered Gaussian family with the inner product as covariance. -/
theorem isCenteredGaussianFamily_of_features {ι : Type*} (F : ι → GL2) (hF : ∀ x, F x ∈ gaussSpace) :
    IsCenteredGaussianFamily gaussSeqLaw univ (fun x y => inner ℝ (F x) (F y)) (fun x ω => F x ω) := by
  intro n x c _
  obtain ⟨v, hv, hL⟩ := exists_hasLaw_of_mem
    (Submodule.sum_mem gaussSpace fun i (_ : i ∈ Finset.univ) =>
      Submodule.smul_mem _ (c i) (hF (x i)))
  exact ⟨v, hv.trans (norm_sum_smul_sq c fun i => F (x i)),
    hL.congr (coeFn_sum_smul _ c fun i => F (x i)).symm⟩

/-- Reindexing, restriction and a change of the covariance off the index set. -/
theorem IsCenteredGaussianFamily.reindex {Ω ι κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {S : Set ι}
    {C : ι → ι → ℝ} {Y : ι → Ω → ℝ} (h : IsCenteredGaussianFamily μ S C Y) (e : κ → ι) {S' : Set κ}
    (hS : ∀ x ∈ S', e x ∈ S) {C' : κ → κ → ℝ}
    (hC : ∀ x ∈ S', ∀ y ∈ S', C (e x) (e y) = C' x y) :
    IsCenteredGaussianFamily μ S' C' (fun x => Y (e x)) := by
  intro n x c hx
  obtain ⟨v, hv, hL⟩ := h n (fun i => e (x i)) c fun i => hS _ (hx i)
  refine ⟨v, hv.trans ?_, hL⟩
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [hC _ (hx i) _ (hx j)]

/-- Almost sure modifications of a Gaussian family. -/
lemma IsCenteredGaussianFamily.congr_ae {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {S : Set ι}
    {C : ι → ι → ℝ} {Y Y' : ι → Ω → ℝ} (h : IsCenteredGaussianFamily μ S C Y)
    (hY : ∀ x ∈ S, Y' x =ᵐ[μ] Y x) : IsCenteredGaussianFamily μ S C Y' := by
  intro n x c hx
  obtain ⟨v, hv, hL⟩ := h n x c hx
  refine ⟨v, hv, hL.congr ?_⟩
  have hall : ∀ᵐ ω ∂μ, ∀ i, Y' (x i) ω = Y (x i) ω := ae_all_iff.mpr fun i => hY _ (hx i)
  filter_upwards [hall] with ω hω
  exact Finset.sum_congr rfl fun i _ => by rw [hω i]

/-! ### Existence of continuous versions -/

/-- One coordinate of the continuous version. -/
private lemma exists_coordVersion {T : ℝ} (hT : 0 < T) (G : ℝ → GL2) (hG : ∀ t, G t ∈ gaussSpace) {C : ℝ}
    (hinc : ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, ‖G t - G s‖ ^ 2 ≤ C * Real.sqrt |t - s|) :
    ∃ Y : (ℕ → ℝ) → C(Icc (0 : ℝ) T, ℝ),
      (∀ [MeasurableSpace (C(Icc (0 : ℝ) T, ℝ))] [BorelSpace (C(Icc (0 : ℝ) T, ℝ))],
        AEMeasurable Y gaussSeqLaw) ∧
      ∀ t : Icc (0 : ℝ) T, (fun ω => Y ω t) =ᵐ[gaussSeqLaw] fun ω => G t ω := by
  choose v hv using hG
  have hv' : ∀ t, iso8 (v t) = G t := hv
  have hInc : ∀ t s : Icc (0 : ℝ) T,
      Summable (fun n => (interleave8 (v t) n - interleave8 (v s) n) ^ 2) ∧
      (∑' n, (interleave8 (v t) n - interleave8 (v s) n) ^ 2) ≤
        max C 1 * Real.sqrt |(t : ℝ) - (s : ℝ)| := by
    intro t s
    simp only [← interleave8_sub]
    refine ⟨interleave8_summable_sq _, ?_⟩
    rw [interleave8_tsum_sq, ← iso8_norm_sq, map_sub, hv', hv']
    exact (hinc s s.2 t t.2).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  obtain ⟨Y, hAEM, hMod⟩ := exists_continuous_gaussian_of_seq_family hT
    (fun t : Icc (0 : ℝ) T => interleave8 (v t)) (fun t => interleave8_summable_sq _) (max C 1)
    (lt_max_of_lt_right one_pos) hInc
  refine ⟨Y, hAEM, fun t => (hMod t).trans ?_⟩
  rw [← hv' t]
  exact (iso8_coeFn (v t)).symm

/-- Join finitely many continuous real paths into one path in `ℝ^m`. -/
private noncomputable def joinPaths {T : ℝ} {m : ℕ} (fs : Fin m → C(Icc (0 : ℝ) T, ℝ)) :
    C(Icc (0 : ℝ) T, Fin m → ℝ) :=
  ⟨fun t j => fs j t, continuous_pi fun j => (fs j).continuous⟩

private lemma continuous_joinPaths {T : ℝ} {m : ℕ} :
    Continuous (joinPaths : (Fin m → C(Icc (0 : ℝ) T, ℝ)) → C(Icc (0 : ℝ) T, Fin m → ℝ)) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun f g => ?_).continuous
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  rw [ContinuousMap.norm_le _ (norm_nonneg _)]
  intro t
  rw [ContinuousMap.coe_sub, Pi.sub_apply, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro j
  calc ‖f j t - g j t‖
      = ‖(f j - g j) t‖ := rfl
    _ ≤ ‖f j - g j‖ := ContinuousMap.norm_coe_le_norm (f j - g j) t
    _ ≤ ‖f - g‖ := norm_le_pi_norm (f - g) j

/-- Existence of continuous versions. -/
theorem exists_pathVersion_of_features {T : ℝ} (hT : 0 < T) {m : ℕ} (F : ℝ → Fin m → GL2)
    (hF : ∀ t j, F t j ∈ gaussSpace) {C : ℝ}
    (hinc : ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, ∀ j,
      ‖F t j - F s j‖ ^ 2 ≤ C * Real.sqrt |t - s|)
    [MeasurableSpace (C(Icc (0 : ℝ) T, Fin m → ℝ))] [BorelSpace (C(Icc (0 : ℝ) T, Fin m → ℝ))] :
    ∃ X, IsPathVersion gaussSeqLaw T (fun j t ω => F t j ω) X := by
  let _ : MeasurableSpace (C(Icc (0 : ℝ) T, ℝ)) := borel _
  have _ : BorelSpace (C(Icc (0 : ℝ) T, ℝ)) := ⟨rfl⟩
  choose Y hYm hY using fun j => exists_coordVersion hT (fun t => F t j) (fun t => hF t j)
    fun s hs t ht => hinc s hs t ht j
  refine ⟨fun ω => joinPaths fun j => Y j ω, ?_, fun j t => hY j t⟩
  exact continuous_joinPaths.measurable.comp_aemeasurable (aemeasurable_pi_iff.mpr fun j => hYm j)

/-! ### Uniqueness of the law -/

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

/-- All coordinates of a path. -/
private def pathCoords {T : ℝ} {m : ℕ} (f : C(Icc (0 : ℝ) T, Fin m → ℝ)) : Icc (0 : ℝ) T × Fin m → ℝ :=
  fun p => f p.1 p.2

private lemma measurable_pathCoords {T : ℝ} {m : ℕ}
    [MeasurableSpace (C(Icc (0 : ℝ) T, Fin m → ℝ))] [BorelSpace (C(Icc (0 : ℝ) T, Fin m → ℝ))] :
    Measurable (pathCoords : C(Icc (0 : ℝ) T, Fin m → ℝ) → _) := by
  refine measurable_pi_iff.mpr fun p => Continuous.measurable ?_
  exact (continuous_apply p.2).comp (continuous_eval_const p.1)

/-- The Borel sets of path space come from the coordinates. -/
private lemma borel_le_comap_pathCoords {T : ℝ} {m : ℕ}
    [hM : MeasurableSpace (C(Icc (0 : ℝ) T, Fin m → ℝ))] [BorelSpace (C(Icc (0 : ℝ) T, Fin m → ℝ))] :
    hM ≤ MeasurableSpace.comap (pathCoords : C(Icc (0 : ℝ) T, Fin m → ℝ) → _) inferInstance := by
  rw [BorelSpace.measurable_eq (α := C(Icc (0 : ℝ) T, Fin m → ℝ)),
    ContinuousMap.borel_eq_iSup_comap_eval, ← BorelSpace.measurable_eq (α := Fin m → ℝ)]
  refine iSup_le fun t => ?_
  rintro _ ⟨A, hA, rfl⟩
  refine ⟨(fun (y : Icc (0 : ℝ) T × Fin m → ℝ) j => y (t, j)) ⁻¹' A, ?_, rfl⟩
  exact (measurable_pi_iff.mpr fun j => measurable_pi_apply (t, j)) hA

/-- A finite measure on path space is determined by the law of the coordinates. -/
private lemma eq_of_map_pathCoords_eq {T : ℝ} {m : ℕ}
    [MeasurableSpace (C(Icc (0 : ℝ) T, Fin m → ℝ))] [BorelSpace (C(Icc (0 : ℝ) T, Fin m → ℝ))]
    {P Q : Measure (C(Icc (0 : ℝ) T, Fin m → ℝ))} (h : P.map pathCoords = Q.map pathCoords) :
    P = Q := by
  refine Measure.ext fun s hs => ?_
  obtain ⟨A, hA, rfl⟩ := borel_le_comap_pathCoords s hs
  rw [← Measure.map_apply measurable_pathCoords hA, ← Measure.map_apply measurable_pathCoords hA, h]

/-- The coordinates of a continuous version form a Gaussian family. -/
private lemma pathVersion_isCenteredGaussianFamily {T : ℝ} {m : ℕ} {C : ℝ × Fin m → ℝ × Fin m → ℝ}
    [MeasurableSpace (C(Icc (0 : ℝ) T, Fin m → ℝ))]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Z : Fin m → ℝ → Ω → ℝ}
    (hZ : IsCenteredGaussianFamily μ {p | p.1 ∈ Icc (0 : ℝ) T} C (fun p => Z p.2 p.1))
    {X : Ω → C(Icc (0 : ℝ) T, Fin m → ℝ)} (hX : IsPathVersion μ T Z X) :
    IsCenteredGaussianFamily μ univ
      (fun p q : Icc (0 : ℝ) T × Fin m => C ((p.1 : ℝ), p.2) ((q.1 : ℝ), q.2))
      (fun p ω => pathCoords (X ω) p) :=
  IsCenteredGaussianFamily.congr_ae
    (IsCenteredGaussianFamily.reindex hZ
      (fun p : Icc (0 : ℝ) T × Fin m => ((p.1 : ℝ), p.2)) (S' := univ) (fun p _ => p.1.2)
      fun _ _ _ _ => rfl)
    fun p _ => hX.2 p.2 p.1

/-- Two families with the same covariance have the same law on path space, whatever continuous
versions are chosen. -/
theorem law_eq_of_same_cov {T : ℝ} {m : ℕ} {C : ℝ × Fin m → ℝ × Fin m → ℝ}
    [MeasurableSpace (C(Icc (0 : ℝ) T, Fin m → ℝ))] [BorelSpace (C(Icc (0 : ℝ) T, Fin m → ℝ))]
    {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {μ' : Measure Ω'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    {Z : Fin m → ℝ → Ω → ℝ} {Z' : Fin m → ℝ → Ω' → ℝ}
    (hZ : IsCenteredGaussianFamily μ {p | p.1 ∈ Icc (0 : ℝ) T} C (fun p => Z p.2 p.1))
    (hZ' : IsCenteredGaussianFamily μ' {p | p.1 ∈ Icc (0 : ℝ) T} C (fun p => Z' p.2 p.1))
    {X : Ω → C(Icc (0 : ℝ) T, Fin m → ℝ)} {X' : Ω' → C(Icc (0 : ℝ) T, Fin m → ℝ)}
    (hX : IsPathVersion μ T Z X) (hX' : IsPathVersion μ' T Z' X') :
    μ.map X = μ'.map X' := by
  have hXm : AEMeasurable (fun ω => pathCoords (X ω)) μ :=
    measurable_pathCoords.comp_aemeasurable hX.1
  have hXm' : AEMeasurable (fun ω => pathCoords (X' ω)) μ' :=
    measurable_pathCoords.comp_aemeasurable hX'.1
  refine eq_of_map_pathCoords_eq ?_
  rw [AEMeasurable.map_map_of_aemeasurable measurable_pathCoords.aemeasurable hX.1,
    AEMeasurable.map_map_of_aemeasurable measurable_pathCoords.aemeasurable hX'.1]
  have hfin := map_restrict_eq_of_same_cov (pathVersion_isCenteredGaussianFamily hZ hX)
    (pathVersion_isCenteredGaussianFamily hZ' hX') (fun p => (measurable_pi_apply p).comp_aemeasurable hXm)
    fun p => (measurable_pi_apply p).comp_aemeasurable hXm'
  have hlim := isProjectiveLimit_map (X := fun p ω => pathCoords (X ω) p) hXm
  have hlim' := isProjectiveLimit_map (X := fun p ω => pathCoords (X' ω) p) hXm'
  simp_rw [hfin] at hlim
  have : ∀ I : Finset (Icc (0 : ℝ) T × Fin m),
      IsFiniteMeasure (μ'.map fun ω => I.restrict fun p => pathCoords (X' ω) p) := fun I =>
    inferInstance
  exact hlim.unique hlim'

/-! ### Convergence on one probability space -/

/-- Eighth moments of an element of `gaussSpace` whose variance is at most `K √r`. -/
private lemma eighth_moment_le {G : GL2} (hG : G ∈ gaussSpace) {K r : ℝ} (hK : 0 < K) (hr : 0 < r)
    (hle : ‖G‖ ^ 2 ≤ K ^ 2 * Real.sqrt r) :
    Integrable (fun ω => (G ω) ^ 8) gaussSeqLaw ∧
    ∫ ω, (G ω) ^ 8 ∂gaussSeqLaw ≤ 2 * (8 : ℝ) ^ 8 * Real.exp (1 / 2 : ℝ) * K ^ 8 * r ^ 2 := by
  obtain ⟨v, hv, hL⟩ := exists_hasLaw_of_mem hG
  have hσ : 0 < K * r ^ ((1 : ℝ) / 4) := by positivity
  have hσ2 : (K * r ^ ((1 : ℝ) / 4)) ^ 2 = K ^ 2 * Real.sqrt r := by
    rw [mul_pow, ← Real.rpow_natCast (_ ^ _) 2, ← Real.rpow_mul hr.le, Real.sqrt_eq_rpow]
    congr 2; norm_num
  have hσ8 : (K * r ^ ((1 : ℝ) / 4)) ^ 8 = K ^ 8 * r ^ 2 := by
    rw [mul_pow, ← Real.rpow_natCast (_ ^ _) 8, ← Real.rpow_mul hr.le]
    have h8 : ((1 : ℝ) / 4) * (8 : ℕ) = (2 : ℕ) := by norm_num
    rw [h8, Real.rpow_natCast]
  have hB := gaussianReal_eighth_moment_bound gaussSeqLaw hσ (by rw [hσ2, hv]; exact hle) _ hL
  refine ⟨hB.1, hB.2.trans (le_of_eq ?_)⟩
  rw [hσ8]; ring

/-- The increment of a difference of two Hölder curves. -/
private lemma norm_sub_increment_sq_le {a b a' b' : GL2} {C r : ℝ}
    (h : ‖a - b‖ ^ 2 ≤ C * Real.sqrt r) (h' : ‖a' - b'‖ ^ 2 ≤ C * Real.sqrt r) :
    ‖(a - a') - (b - b')‖ ^ 2 ≤ (Real.sqrt (4 * max C 1)) ^ 2 * Real.sqrt r := by
  have hC : C * Real.sqrt r ≤ max C 1 * Real.sqrt r :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
  have hpos : (0 : ℝ) ≤ 4 * max C 1 := by
    have : (1 : ℝ) ≤ max C 1 := le_max_right _ _
    linarith
  rw [Real.sq_sqrt hpos]
  have e : (a - a') - (b - b') = (a - b) - (a' - b') := by abel
  have htri := norm_sub_le (a - b) (a' - b')
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
  rw [e]
  nlinarith [sq_nonneg (‖a - b‖ - ‖a' - b'‖)]

/-- The difference of two versions is the element `F t j - F' t j` almost surely. -/
private lemma pathVersion_sub_ae {T : ℝ} {m : ℕ} [MeasurableSpace (C(Icc (0 : ℝ) T, Fin m → ℝ))]
    {F F' : ℝ → Fin m → GL2} {W W' : (ℕ → ℝ) → C(Icc (0 : ℝ) T, Fin m → ℝ)}
    (hW : IsPathVersion gaussSeqLaw T (fun j t ω => F t j ω) W)
    (hW' : IsPathVersion gaussSeqLaw T (fun j t ω => F' t j ω) W') (j : Fin m) (t : Icc (0 : ℝ) T) :
    (fun ω => W ω t j - W' ω t j) =ᵐ[gaussSeqLaw] fun ω => (F t j - F' t j : GL2) ω := by
  filter_upwards [hW.2 j t, hW'.2 j t, Lp.coeFn_sub (F t j) (F' t j)] with ω h1 h2 h3
  rw [h1, h2, h3, Pi.sub_apply]

/-- Convergence in law along a real parameter for versions on the space `gaussSeqLaw`. -/
private lemma tendstoInDistribution_real {T : ℝ} (hT : 0 < T) {m : ℕ}
    [MeasurableSpace (C(Icc (0 : ℝ) T, Fin m → ℝ))] [BorelSpace (C(Icc (0 : ℝ) T, Fin m → ℝ))]
    (F : ℝ → ℝ → Fin m → GL2) (F' : ℝ → Fin m → GL2)
    (hF : ∀ i t j, F i t j ∈ gaussSpace) (hF' : ∀ t j, F' t j ∈ gaussSpace)
    (hlim : ∀ t ∈ Icc (0 : ℝ) T, ∀ j, Tendsto (fun i => F i t j) atTop (𝓝 (F' t j))) {C : ℝ}
    (hinc : ∀ i, ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, ∀ j,
      ‖F i t j - F i s j‖ ^ 2 ≤ C * Real.sqrt |t - s|)
    (hinc' : ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, ∀ j,
      ‖F' t j - F' s j‖ ^ 2 ≤ C * Real.sqrt |t - s|)
    (W : ℝ → (ℕ → ℝ) → C(Icc (0 : ℝ) T, Fin m → ℝ)) (W' : (ℕ → ℝ) → C(Icc (0 : ℝ) T, Fin m → ℝ))
    (hW : ∀ i, IsPathVersion gaussSeqLaw T (fun j t ω => F i t j ω) (W i))
    (hW' : IsPathVersion gaussSeqLaw T (fun j t ω => F' t j ω) W') :
    TendstoInDistribution W atTop W' (fun _ => gaussSeqLaw) gaussSeqLaw := by
  obtain ⟨L, rfl⟩ : ∃ L : List Unit, L.length = m := ⟨List.replicate m (), List.length_replicate⟩
  have hae := fun i => pathVersion_sub_ae (hW i) hW'
  refine bulk_joint_tendstoInDistribution_C_proof gaussSeqLaw hT L W W' (fun i => (hW i).1)
    (fun i j t => ?_) (fun j t => ?_) ?_
  · refine (Lp.memLp (F i t j - F' t j)).integrable_sq.congr ?_
    filter_upwards [hae i j t] with ω hω
    rw [hω]
  · have h1 : ∀ i, ∫ ω, (W i ω t j - W' ω t j) ^ 2 ∂gaussSeqLaw = ‖F i t j - F' t j‖ ^ 2 := by
      intro i
      rw [← integral_sq_coeFn]
      refine integral_congr_ae ?_
      filter_upwards [hae i j t] with ω hω
      rw [hω]
    simp_rw [h1]
    have h2 := ((tendsto_iff_norm_sub_tendsto_zero.mp (hlim t t.2 j)).pow 2)
    simpa using h2
  · have hK : 0 < Real.sqrt (4 * max C 1) := by
      have : (1 : ℝ) ≤ max C 1 := le_max_right _ _
      exact Real.sqrt_pos.mpr (by linarith)
    refine ⟨2 * (8 : ℝ) ^ 8 * Real.exp (1 / 2 : ℝ) * Real.sqrt (4 * max C 1) ^ 8, by positivity, ?_⟩
    intro i j s t
    by_cases hst : (t : ℝ) = (s : ℝ)
    · obtain rfl : t = s := Subtype.ext hst
      simp
    · have hr : 0 < |(t : ℝ) - (s : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr hst)
      have hB := eighth_moment_le
        (Submodule.sub_mem _ (Submodule.sub_mem _ (hF i t j) (hF' t j))
          (Submodule.sub_mem _ (hF i s j) (hF' s j))) hK hr
        (norm_sub_increment_sq_le (hinc i s s.2 t t.2 j) (hinc' s s.2 t t.2 j))
      have hE : (fun ω => ((F i t j - F' t j - (F i s j - F' s j) : GL2) ω) ^ 8) =ᵐ[gaussSeqLaw]
          fun ω => ((W i ω t j - W' ω t j) - (W i ω s j - W' ω s j)) ^ 8 := by
        filter_upwards [hae i j t, hae i j s,
          Lp.coeFn_sub (F i t j - F' t j) (F i s j - F' s j)] with ω h1 h2 h3
        rw [h1, h2, h3, Pi.sub_apply]
      exact ⟨hB.1.congr hE, (integral_congr_ae hE).symm.le.trans hB.2⟩

/-- Convergence in law along a countably generated filter for versions on `gaussSeqLaw`. -/
private lemma tendstoInDistribution_gaussSeqLaw {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {T : ℝ} (hT : 0 < T) {m : ℕ}
    [MeasurableSpace (C(Icc (0 : ℝ) T, Fin m → ℝ))] [BorelSpace (C(Icc (0 : ℝ) T, Fin m → ℝ))]
    (F : ι → ℝ → Fin m → GL2) (F' : ℝ → Fin m → GL2)
    (hF : ∀ i t j, F i t j ∈ gaussSpace) (hF' : ∀ t j, F' t j ∈ gaussSpace)
    (hlim : ∀ t ∈ Icc (0 : ℝ) T, ∀ j, Tendsto (fun i => F i t j) l (𝓝 (F' t j))) {C : ℝ}
    (hinc : ∀ i, ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, ∀ j,
      ‖F i t j - F i s j‖ ^ 2 ≤ C * Real.sqrt |t - s|)
    (hinc' : ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, ∀ j,
      ‖F' t j - F' s j‖ ^ 2 ≤ C * Real.sqrt |t - s|)
    (W : ι → (ℕ → ℝ) → C(Icc (0 : ℝ) T, Fin m → ℝ)) (W' : (ℕ → ℝ) → C(Icc (0 : ℝ) T, Fin m → ℝ))
    (hW : ∀ i, IsPathVersion gaussSeqLaw T (fun j t ω => F i t j ω) (W i))
    (hW' : IsPathVersion gaussSeqLaw T (fun j t ω => F' t j ω) W') :
    TendstoInDistribution W l W' (fun _ => gaussSeqLaw) gaussSeqLaw := by
  refine ⟨fun i => (hW i).1, hW'.1, tendsto_of_seq_tendsto fun ns hns => ?_⟩
  have hfl : Tendsto (fun A : ℝ => ns ⌊A⌋₊) atTop l := hns.comp tendsto_nat_floor_atTop
  have hreal := tendstoInDistribution_real hT (fun A => F (ns ⌊A⌋₊)) F' (fun A => hF _) hF'
    (fun t ht j => (hlim t ht j).comp hfl) (fun A => hinc _) hinc' (fun A => W (ns ⌊A⌋₊)) W'
    (fun A => hW _) hW'
  have hcast := hreal.tendsto.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine hcast.congr fun n => Subtype.ext ?_
  change gaussSeqLaw.map (W (ns ⌊(n : ℝ)⌋₊)) = gaussSeqLaw.map (W (ns n))
  rw [Nat.floor_natCast]

/-! ### The criterion -/

/-- The criterion for convergence in law in `C([0, T], ℝ^m)`. -/
theorem tendstoInDistribution_of_features {ι : Type} {l : Filter ι} [l.IsCountablyGenerated]
    {T : ℝ} (hT : 0 < T) {m : ℕ}
    [MeasurableSpace (C(Icc (0 : ℝ) T, Fin m → ℝ))] [BorelSpace (C(Icc (0 : ℝ) T, Fin m → ℝ))]
    (F : ι → ℝ → Fin m → GL2) (F' : ℝ → Fin m → GL2)
    (hF : ∀ i t j, F i t j ∈ gaussSpace) (hF' : ∀ t j, F' t j ∈ gaussSpace)
    (hlim : ∀ t ∈ Icc (0 : ℝ) T, ∀ j, Tendsto (fun i => F i t j) l (𝓝 (F' t j))) {C : ℝ}
    (hinc : ∀ i, ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, ∀ j,
      ‖F i t j - F i s j‖ ^ 2 ≤ C * Real.sqrt |t - s|)
    (hinc' : ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, ∀ j,
      ‖F' t j - F' s j‖ ^ 2 ≤ C * Real.sqrt |t - s|)
    {Ω : ι → Type} [∀ i, MeasurableSpace (Ω i)] (μ : ∀ i, Measure (Ω i))
    [∀ i, IsProbabilityMeasure (μ i)] (Z : ∀ i, Fin m → ℝ → Ω i → ℝ)
    (hZ : ∀ i, IsCenteredGaussianFamily (μ i) {p : ℝ × Fin m | p.1 ∈ Icc (0 : ℝ) T}
      (fun p q => inner ℝ (F i p.1 p.2) (F i q.1 q.2)) (fun p => Z i p.2 p.1))
    {Ω' : Type} [MeasurableSpace Ω'] (μ' : Measure Ω') [IsProbabilityMeasure μ']
    (Z' : Fin m → ℝ → Ω' → ℝ)
    (hZ' : IsCenteredGaussianFamily μ' {p : ℝ × Fin m | p.1 ∈ Icc (0 : ℝ) T}
      (fun p q => inner ℝ (F' p.1 p.2) (F' q.1 q.2)) (fun p => Z' p.2 p.1))
    (X : ∀ i, Ω i → C(Icc (0 : ℝ) T, Fin m → ℝ)) (hX : ∀ i, IsPathVersion (μ i) T (Z i) (X i))
    (X' : Ω' → C(Icc (0 : ℝ) T, Fin m → ℝ)) (hX' : IsPathVersion μ' T Z' X') :
    TendstoInDistribution X l X' μ μ' := by
  choose W hW using fun i => exists_pathVersion_of_features hT (F i) (hF i) (hinc i)
  obtain ⟨W', hW'⟩ := exists_pathVersion_of_features hT F' hF' hinc'
  have hfam : ∀ G : ℝ → Fin m → GL2, (∀ t j, G t j ∈ gaussSpace) →
      IsCenteredGaussianFamily gaussSeqLaw {p : ℝ × Fin m | p.1 ∈ Icc (0 : ℝ) T}
        (fun p q => inner ℝ (G p.1 p.2) (G q.1 q.2)) (fun p ω => G p.1 p.2 ω) := fun G hG =>
    IsCenteredGaussianFamily.reindex
      (isCenteredGaussianFamily_of_features (fun p : ℝ × Fin m => G p.1 p.2) fun p => hG _ _) id
      (fun _ _ => mem_univ _) fun _ _ _ _ => rfl
  have hlaw : ∀ i, gaussSeqLaw.map (W i) = (μ i).map (X i) := fun i =>
    law_eq_of_same_cov (Z := fun j t ω => F i t j ω) (hfam (F i) (hF i)) (hZ i) (hW i) (hX i)
  have hlaw' : gaussSeqLaw.map W' = μ'.map X' :=
    law_eq_of_same_cov (Z := fun j t ω => F' t j ω) (hfam F' hF') hZ' hW' hX'
  have hconv := (tendstoInDistribution_gaussSeqLaw hT F F' hF hF' hlim hinc hinc' W W' hW hW').tendsto
  refine ⟨fun i => (hX i).1, hX'.1, ?_⟩
  have e : ∀ i, (⟨gaussSeqLaw.map (W i), inferInstance⟩ :
      ProbabilityMeasure (C(Icc (0 : ℝ) T, Fin m → ℝ))) = ⟨(μ i).map (X i), inferInstance⟩ :=
    fun i => Subtype.ext (hlaw i)
  have e' : (⟨gaussSeqLaw.map W', inferInstance⟩ :
      ProbabilityMeasure (C(Icc (0 : ℝ) T, Fin m → ℝ))) = ⟨μ'.map X', inferInstance⟩ :=
    Subtype.ext hlaw'
  rw [← e']
  exact hconv.congr e

end HardSphereFluctuations.Proofs.BulkField
