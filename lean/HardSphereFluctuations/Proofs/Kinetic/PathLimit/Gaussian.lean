-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.RestFluid
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Process.FiniteDimensionalLaws
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Gaussian laws on the path space

A Gaussian law on `C([0, T], E)` is determined by its covariance. A family of random variables whose finite sums are
Gaussian with the right variances is a Gaussian family. Two real processes that are close in probability have the same
limits in law.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.PathLimitAux

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace
open MeasureTheory ProbabilityTheory Set Filter

/-! ### Families with the same covariance -/

section Families

variable {κ Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {μ' : Measure Ω'}

/-- Finite-dimensional laws of two centered Gaussian families with the same covariance agree. -/
lemma map_restrict_eq_of_same_cov [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] {C : κ → κ → ℝ}
    {V : κ → Ω → ℝ} {V' : κ → Ω' → ℝ} (h : IsCenteredGaussianFamily μ univ C V)
    (h' : IsCenteredGaussianFamily μ' univ C V') (hV : ∀ k, AEMeasurable (V k) μ)
    (hV' : ∀ k, AEMeasurable (V' k) μ') (I : Finset κ) :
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

/-- Two centered Gaussian sequences with the same covariance have the same law. -/
lemma map_eq_of_same_cov [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] {C : ℕ → ℕ → ℝ}
    {V : ℕ → Ω → ℝ} {V' : ℕ → Ω' → ℝ} (h : IsCenteredGaussianFamily μ univ C V)
    (h' : IsCenteredGaussianFamily μ' univ C V') (hV : ∀ k, AEMeasurable (V k) μ)
    (hV' : ∀ k, AEMeasurable (V' k) μ') :
    μ.map (fun ω => (V · ω)) = μ'.map (fun ω => (V' · ω)) := by
  have hlim := isProjectiveLimit_map (X := V) (aemeasurable_pi_iff.mpr hV)
  have hlim' := isProjectiveLimit_map (X := V') (aemeasurable_pi_iff.mpr hV')
  simp_rw [map_restrict_eq_of_same_cov h h' hV hV'] at hlim
  have : ∀ I : Finset ℕ, IsFiniteMeasure (μ'.map fun ω => I.restrict (V' · ω)) := fun I => inferInstance
  exact hlim.unique hlim'

/-! ### From sums to linear combinations -/

/-- The variance of a centered Gaussian variable. -/
lemma integral_sq_of_hasLaw {Z : Ω → ℝ} {v : ℝ≥0} (h : HasLaw Z (gaussianReal 0 v) μ) :
    ∫ ω, Z ω ^ 2 ∂μ = v := by
  have h1 := h.integral_comp (f := fun x : ℝ => x ^ 2) (by fun_prop)
  have h2 := variance_of_integral_eq_zero (μ := gaussianReal 0 v) (X := id) aemeasurable_id
    integral_id_gaussianReal
  rw [variance_id_gaussianReal] at h2
  exact h1.trans h2.symm

/-- The polarization of the variances of sums. -/
lemma two_mul_integral_mul {Z : κ → Ω → ℝ} {K : κ → κ → ℝ}
    (h : ∀ (m : ℕ) (p : Fin m → κ), ∃ v : ℝ≥0, (v : ℝ) = ∑ j, ∑ k, K (p j) (p k) ∧
      HasLaw (fun ω => ∑ k, Z (p k) ω) (gaussianReal 0 v) μ)
    (hZ : ∀ p, MemLp (Z p) 2 μ) (p q : κ) : 2 * ∫ ω, Z p ω * Z q ω ∂μ = K p q + K q p := by
  have h1 : ∀ r : κ, ∫ ω, Z r ω ^ 2 ∂μ = K r r := by
    intro r
    obtain ⟨v, hv, hL⟩ := h 1 ![r]
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero] at hv hL
    rw [integral_sq_of_hasLaw hL, hv]
  obtain ⟨v, hv, hL⟩ := h 2 ![p, q]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hv hL
  have h2 := (integral_sq_of_hasLaw hL).trans hv
  have hpq : Integrable (fun ω => Z p ω * Z q ω) μ := (hZ p).integrable_mul (hZ q)
  have e : ∫ ω, (Z p ω + Z q ω) ^ 2 ∂μ =
      ∫ ω, Z p ω ^ 2 ∂μ + 2 * ∫ ω, Z p ω * Z q ω ∂μ + ∫ ω, Z q ω ^ 2 ∂μ := by
    have e1 := integral_add (hZ p).integrable_sq (hpq.const_mul 2)
    have e2 := integral_add ((hZ p).integrable_sq.add (hpq.const_mul 2)) (hZ q).integrable_sq
    simp only [Pi.add_apply] at e2
    rw [← integral_const_mul, ← e1, ← e2]
    exact integral_congr_ae (ae_of_all _ fun ω => by ring)
  rw [e, h1, h1] at h2
  linarith

/-- If all finite sums are Gaussian with the variances given by `K`, and the family is closed under multiples, then the
family is Gaussian with the covariance `K`. -/
lemma isCenteredGaussianFamily_of_sums {Z : κ → Ω → ℝ} {K : κ → κ → ℝ}
    (h : ∀ (m : ℕ) (p : Fin m → κ), ∃ v : ℝ≥0, (v : ℝ) = ∑ j, ∑ k, K (p j) (p k) ∧
      HasLaw (fun ω => ∑ k, Z (p k) ω) (gaussianReal 0 v) μ)
    (hsmul : ∀ (c : ℝ) (p : κ), ∃ q, ∀ ω, Z q ω = c * Z p ω) : IsCenteredGaussianFamily μ univ K Z := by
  have hZ : ∀ p, MemLp (Z p) 2 μ := by
    intro p
    obtain ⟨v, -, hL⟩ := h 1 ![p]
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero] at hL
    exact hL.memLp (memLp_id_gaussianReal 2)
  intro n x c _
  choose q hq using fun i => hsmul (c i) (x i)
  obtain ⟨v, -, hL⟩ := h n q
  simp_rw [hq] at hL
  refine ⟨v, ?_, hL⟩
  have hint : ∀ i j, Integrable (fun ω => c i * Z (x i) ω * (c j * Z (x j) ω)) μ := fun i j =>
    ((hZ (x i)).const_mul (c i)).integrable_mul ((hZ (x j)).const_mul (c j))
  have h1 : (v : ℝ) = ∑ i, ∑ j, c i * c j * ∫ ω, Z (x i) ω * Z (x j) ω ∂μ := by
    rw [← integral_sq_of_hasLaw hL]
    simp_rw [sq, Finset.sum_mul_sum]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hint i j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun ω => by ring)
  have h2 : ∑ i, ∑ j, c i * c j * K (x j) (x i) = ∑ i, ∑ j, c i * c j * K (x i) (x j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h3 : 2 * (v : ℝ) = ∑ i, ∑ j, c i * c j * K (x i) (x j) + ∑ i, ∑ j, c i * c j * K (x j) (x i) := by
    rw [h1, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := two_mul_integral_mul h hZ (x i) (x j)
    calc 2 * (c i * c j * ∫ ω, Z (x i) ω * Z (x j) ω ∂μ) =
        c i * c j * (2 * ∫ ω, Z (x i) ω * Z (x j) ω ∂μ) := by ring
      _ = _ := by rw [this]; ring
  rw [h2] at h3
  linarith

end Families

/-! ### Uniqueness on the path space -/

section Paths

variable {T : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The scalar values of a path at a sequence of times and tests. -/
noncomputable def pathCoords (p : ℕ → Icc (0 : ℝ) T × E) (x : C(Icc (0 : ℝ) T, E)) : ℕ → ℝ :=
  fun n => ⟪x (p n).1, (p n).2⟫_ℝ

lemma continuous_pathValue (p : Icc (0 : ℝ) T × E) :
    Continuous fun x : C(Icc (0 : ℝ) T, E) => ⟪x p.1, p.2⟫_ℝ :=
  (continuous_eval_const p.1).inner continuous_const

lemma continuous_pathCoords (p : ℕ → Icc (0 : ℝ) T × E) : Continuous (pathCoords p) :=
  continuous_pi fun n => continuous_pathValue (p n)

lemma injective_pathCoords {p : ℕ → Icc (0 : ℝ) T × E} (hp : DenseRange p) :
    Function.Injective (pathCoords p) := by
  intro x y hxy
  have h : (fun q : Icc (0 : ℝ) T × E => ⟪x q.1, q.2⟫_ℝ) = fun q => ⟪y q.1, q.2⟫_ℝ := by
    refine hp.equalizer ?_ ?_ (funext fun n => congrFun hxy n)
    · exact (x.continuous.comp continuous_fst).inner continuous_snd
    · exact (y.continuous.comp continuous_fst).inner continuous_snd
  exact ContinuousMap.ext fun t => ext_inner_right ℝ fun e => congrFun h (t, e)

/-- Two Gaussian laws on the path space with the same covariance agree. -/
theorem path_law_unique [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace C(Icc (0 : ℝ) T, E)]
    [BorelSpace C(Icc (0 : ℝ) T, E)] {Q Q' : Measure C(Icc (0 : ℝ) T, E)} [IsProbabilityMeasure Q]
    [IsProbabilityMeasure Q'] {K : Icc (0 : ℝ) T × E → Icc (0 : ℝ) T × E → ℝ}
    (hQ : IsCenteredGaussianFamily Q univ K fun p x => ⟪x p.1, p.2⟫_ℝ)
    (hQ' : IsCenteredGaussianFamily Q' univ K fun p x => ⟪x p.1, p.2⟫_ℝ) : Q = Q' := by
  rcases isEmpty_or_nonempty (Icc (0 : ℝ) T) with hT | hT
  · have : Subsingleton C(Icc (0 : ℝ) T, E) := ⟨fun x y => ContinuousMap.ext fun t => hT.elim t⟩
    refine Measure.ext fun s _ => ?_
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    · rw [Subsingleton.eq_univ_of_nonempty hs, measure_univ, measure_univ]
  set p : ℕ → Icc (0 : ℝ) T × E := TopologicalSpace.denseSeq _
  have hemb := (continuous_pathCoords p).measurableEmbedding
    (injective_pathCoords (TopologicalSpace.denseRange_denseSeq _))
  refine hemb.map_injective ?_
  exact map_eq_of_same_cov (C := fun j k => K (p j) (p k))
    (V := fun n (x : C(Icc (0 : ℝ) T, E)) => ⟪x (p n).1, (p n).2⟫_ℝ)
    (V' := fun n (x : C(Icc (0 : ℝ) T, E)) => ⟪x (p n).1, (p n).2⟫_ℝ)
    (fun n x c _ => hQ n (fun i => p (x i)) c fun _ => mem_univ _)
    (fun n x c _ => hQ' n (fun i => p (x i)) c fun _ => mem_univ _)
    (fun n => (continuous_pathValue (p n)).measurable.aemeasurable)
    (fun n => (continuous_pathValue (p n)).measurable.aemeasurable)

end Paths

/-! ### Processes that are close in probability -/

/-- The integrals of a bounded Lipschitz function agree in the limit for two real processes that are close in
probability. -/
lemma tendsto_integral_sub_of_close {ι : Type*} {l : Filter ι} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)] {U V : ∀ i, Ω i → ℝ}
    (hU : ∀ i, AEMeasurable (U i) (P i)) (hV : ∀ i, AEMeasurable (V i) (P i))
    (hclose : ∀ η : ℝ, 0 < η → Tendsto (fun i => P i {ω | η ≤ |U i ω - V i ω|}) l (𝓝 0)) {g : ℝ → ℝ} {B : ℝ}
    (hB : ∀ x y, dist (g x) (g y) ≤ B) {L : ℝ≥0} (hL : LipschitzWith L g) :
    Tendsto (fun i => ∫ ω, g (U i ω) ∂(P i) - ∫ ω, g (V i ω) ∂(P i)) l (𝓝 0) := by
  have hint : ∀ i {W : Ω i → ℝ}, AEMeasurable W (P i) → Integrable (fun ω => g (W ω)) (P i) := by
    intro i W hW
    refine Integrable.of_bound (hL.continuous.measurable.comp_aemeasurable hW).aestronglyMeasurable
      (‖g 0‖ + B) (ae_of_all _ fun ω => ?_)
    have h1 := hB (W ω) 0
    rw [dist_eq_norm] at h1
    have h2 := norm_le_norm_add_norm_sub' (g (W ω)) (g 0)
    linarith
  have hB0 : 0 ≤ B := dist_nonneg.trans (hB 0 0)
  have hbound : ∀ η : ℝ, 0 < η → ∀ i, ‖∫ ω, g (U i ω) ∂(P i) - ∫ ω, g (V i ω) ∂(P i)‖ ≤
      L * η + (P i).real {ω | η ≤ |U i ω - V i ω|} * B := by
    intro η hη i
    set A : Set (Ω i) := {ω | η ≤ |U i ω - V i ω|} with hA
    have hAm : NullMeasurableSet A (P i) :=
      nullMeasurableSet_le aemeasurable_const (measurable_norm.comp_aemeasurable ((hU i).sub (hV i)))
    have hi : Integrable (A.indicator fun _ => B) (P i) := (integrable_const B).indicator₀ hAm
    rw [← integral_sub (hint i (hU i)) (hint i (hV i))]
    refine (norm_integral_le_of_norm_le ((integrable_const (L * η : ℝ)).add hi) (ae_of_all _ fun ω => ?_)).trans
      (le_of_eq ?_)
    · change ‖g (U i ω) - g (V i ω)‖ ≤ L * η + A.indicator (fun _ => B) ω
      rw [← dist_eq_norm]
      by_cases hω : ω ∈ A
      · rw [indicator_of_mem hω]
        exact (hB _ _).trans (le_add_of_nonneg_left (by positivity))
      · rw [indicator_of_notMem hω, add_zero]
        have h1 : dist (U i ω) (V i ω) ≤ η := by
          rw [Real.dist_eq]
          exact (not_le.1 hω).le
        exact (hL.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left h1 L.2)
    · simp only [Pi.add_apply]
      rw [integral_add (integrable_const _) hi, integral_const, integral_indicator₀ hAm, setIntegral_const]
      simp
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  set η : ℝ := ε / (2 * (L + 1)) with hηdef
  have hη : 0 < η := by positivity
  have hLη : L * η ≤ ε / 2 := by
    have h1 : (L + 1) * η = ε / 2 := by
      rw [hηdef]
      field_simp
    nlinarith [hη.le]
  have hlim : Tendsto (fun i => (P i).real {ω | η ≤ |U i ω - V i ω|} * B) l (𝓝 0) := by
    have h1 := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hclose η hη)).mul_const B
    rw [ENNReal.toReal_zero, zero_mul] at h1
    exact h1
  filter_upwards [hlim.eventually (gt_mem_nhds (half_pos hε))] with i hi
  rw [dist_zero_right]
  have := hbound η hη i
  linarith

end HardSphereFluctuations.Proofs.Kinetic.PathLimitAux
