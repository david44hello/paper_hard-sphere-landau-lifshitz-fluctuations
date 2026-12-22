-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.MildEstimates
import Mathlib.Tactic

@[expose] public section

/-!
# The collision integral of a time integral

The collision integral commutes with integrals in a parameter, and it does not see collision invariants. The last
section exchanges two time integrals on a triangle.
-/

namespace HardSphereFluctuations.Proofs.Fluctuation.KineticIncrementAux

open scoped BigOperators
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.MildEvolution
open HardSphereFluctuations.Lemma62.MildEvolution.MildEstimatesAux

attribute [local instance] H3.sphere_finite

/-! ### Invariants -/

/-- `h` is a collision invariant at every point `x`. -/
def IsInvariant (h : Vec3 → Vec3 → ℝ) : Prop :=
  ∀ x v w ω : Vec3, normSq3 ω = 1 → pairDiff (h x) v w ω = 0

lemma isInvariant_zero : IsInvariant fun _ _ => 0 := fun x v w ω _ => by simp [pairDiff]

lemma isInvariant_hydroTest (a : Vec3 → Vec3) (b : Vec3 → ℝ) : IsInvariant fun x v => hydroTest (a x) (b x) v := by
  intro x v w ω hω
  have hE := energy_conserved v w ω hω
  have h1 : pairDiff (fun u => hydroTest (a x) (b x) u) v w ω =
      (normSq3 (postCollisionV v w ω) + normSq3 (postCollisionVStar v w ω) - normSq3 v - normSq3 w) / 2 *
        (b x / thermalHeatCapacity) := by
    simp only [pairDiff, hydroTest, energyMode, dot3, postCollisionV, postCollisionVStar, Fin.sum_univ_three]
    ring
  rw [h1, hE]
  ring

lemma pairDiff_add_mul (h k : Vec3 → ℝ) (c : ℝ) (v w ω : Vec3) :
    pairDiff (fun u => h u + c * k u) v w ω = pairDiff h v w ω + c * pairDiff k v w ω := by
  unfold pairDiff
  ring

/-- The collision integral of an invariant and a multiple of another function. -/
lemma adjointCollision_invariant_add {F h k : Vec3 → Vec3 → ℝ} (hh : IsInvariant h) (c : ℝ) (x v : Vec3) :
    adjointCollision F (fun y u => h y u + c * k y u) x v = c * adjointCollision F k x v := by
  simp only [adjointCollision_eq, colJ]
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [colI]
  rw [pairDiff_add_mul (h x) (k x), hh x v w _ (H3.sphere_normSq ω)]
  ring

/-! ### Time integrals -/

section Average

variable {A b : ℝ} {M : ℝ → ℝ} {F : Vec3 → Vec3 → ℝ} {h : ℝ → Vec3 → Vec3 → ℝ}

lemma pairDiff_intervalIntegral {k : ℝ → Vec3 → ℝ} {s t : ℝ} (hi : ∀ u, IntervalIntegrable (fun τ => k τ u) volume s t)
    (v w ω : Vec3) : pairDiff (fun u => ∫ τ in s..t, k τ u) v w ω = ∫ τ in s..t, pairDiff (k τ) v w ω := by
  unfold pairDiff
  rw [intervalIntegral.integral_sub (((hi _).add (hi _)).sub (hi _)) (hi _),
    intervalIntegral.integral_sub ((hi _).add (hi _)) (hi _), intervalIntegral.integral_add (hi _) (hi _)]

lemma colI_intervalIntegral (hh : ∀ x u, Continuous fun τ => h τ x u) (s t : ℝ) (x v w : Vec3) (ω : UnitSphere3) :
    colI F (fun y u => ∫ τ in s..t, h τ y u) x v w ω = ∫ τ in s..t, colI F (h τ) x v w ω := by
  unfold colI
  rw [pairDiff_intervalIntegral fun u => (hh x u).intervalIntegrable s t, intervalIntegral.integral_const_mul]

lemma continuous_colI_time (hh : Continuous fun q : ℝ × Vec3 × Vec3 => h q.1 q.2.1 q.2.2) (x v w : Vec3) :
    Continuous fun z : ℝ × UnitSphere3 => colI F (h z.1) x v w z.2 := by
  have hω : Continuous fun z : ℝ × UnitSphere3 => (WithLp.ofLp z.2.1 : Vec3) := continuous_sphere_coe.comp continuous_snd
  unfold colI
  refine ((continuous_kernelB continuous_const continuous_const hω).mul continuous_const).mul
    (continuous_pairDiff ?_ continuous_const continuous_const hω)
  exact hh.comp (f := fun y : (ℝ × UnitSphere3) × Vec3 => (y.1.1, x, y.2)) (by fun_prop)

/-- A continuous function on `ℝ × S²` is integrable over a bounded time interval. -/
lemma integrable_time_sphere {φ : ℝ × UnitSphere3 → ℝ} (hφ : Continuous φ) (s t : ℝ) :
    Integrable φ ((volume.restrict (uIoc s t)).prod sphereMeasure3) := by
  have h1 : IntegrableOn φ (uIcc s t ×ˢ univ) (volume.prod sphereMeasure3) :=
    hφ.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_univ)
  have h2 := h1.mono_set (prod_mono uIoc_subset_uIcc (subset_refl univ))
  rwa [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at h2

lemma colJ_intervalIntegral (hh : Continuous fun q : ℝ × Vec3 × Vec3 => h q.1 q.2.1 q.2.2) (s t : ℝ) (x v w : Vec3) :
    colJ F (fun y u => ∫ τ in s..t, h τ y u) x v w = ∫ τ in s..t, colJ F (h τ) x v w := by
  unfold colJ
  rw [intervalIntegral_integral_swap (f := fun τ ω => colI F (h τ) x v w ω)
    (integrable_time_sphere (continuous_colI_time hh x v w) s t)]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  exact colI_intervalIntegral (fun y u => hh.comp (f := fun τ : ℝ => (τ, y, u)) (by fun_prop)) s t x v w ω

lemma continuous_colN (hM : Continuous M) (v : Vec3) : Continuous fun τ => colN A b (M τ) v := by
  unfold colN
  fun_prop

/-- The collision integral commutes with a time integral. -/
lemma adjointCollision_intervalIntegral (hF : Continuous (Function.uncurry F))
    (hh : Continuous fun q : ℝ × Vec3 × Vec3 => h q.1 q.2.1 q.2.2) (hM : Continuous M)
    (H : ∀ τ, ColHyp A b (M τ) F (h τ)) (s t : ℝ) (x v : Vec3) :
    adjointCollision F (fun y u => ∫ τ in s..t, h τ y u) x v = ∫ τ in s..t, adjointCollision F (h τ) x v := by
  simp only [adjointCollision_eq]
  have hF' : Continuous fun q : ℝ × Vec3 × Vec3 => F q.2.1 q.2.2 := hF.comp (by fun_prop)
  have hJ : Continuous fun z : ℝ × Vec3 => colJ F (h z.1) x v z.2 :=
    (continuous_colJ_param (F := fun _ => F) hF' hh).comp (f := fun z : ℝ × Vec3 => (z.1, x, v, z.2)) (by fun_prop)
  have hN : Integrable (fun τ => colN A b (M τ) v) (volume.restrict (uIoc s t)) :=
    ((continuous_colN hM v).intervalIntegrable s t).def'
  have hi : Integrable (Function.uncurry fun τ w => colJ F (h τ) x v w)
      ((volume.restrict (uIoc s t)).prod (volume : Measure Vec3)) := by
    refine (hN.mul_prod integrable_speedGauss).mono' hJ.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    exact abs_colJ_le (H z.1) x v z.2
  rw [intervalIntegral_integral_swap hi]
  exact integral_congr_ae (ae_of_all _ fun w => colJ_intervalIntegral hh s t x v w)

end Average

/-! ### Exchange on a triangle -/

/-- `∫_r^t ∫_s^t G(s, τ) dτ ds = ∫_r^t ∫_r^τ G(s, τ) ds dτ`. -/
lemma integral_triangle_swap {G : ℝ × ℝ → ℝ} (hG : Continuous G) {r t : ℝ} (hrt : r ≤ t) :
    ∫ s in r..t, ∫ τ in s..t, G (s, τ) = ∫ τ in r..t, ∫ s in r..τ, G (s, τ) := by
  set S : Set (ℝ × ℝ) := {q | q.1 < q.2} with hS
  have hSm : MeasurableSet S := measurableSet_lt measurable_fst measurable_snd
  have hi : Integrable (Function.uncurry fun s τ => S.indicator G (s, τ))
      ((volume.restrict (Ioc r t)).prod (volume.restrict (Ioc r t))) := by
    have h1 : IntegrableOn G (Icc r t ×ˢ Icc r t) (volume.prod volume) :=
      hG.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have h2 := h1.mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    rw [IntegrableOn, ← Measure.prod_restrict] at h2
    exact h2.indicator hSm
  have h1 : ∀ s ∈ Ioc r t, ∫ τ in s..t, G (s, τ) = ∫ τ in Ioc r t, S.indicator G (s, τ) := fun s hs => by
    rw [intervalIntegral.integral_of_le hs.2]
    have h2 : (fun τ => S.indicator G (s, τ)) = (Ioi s).indicator fun τ => G (s, τ) := by
      funext τ
      by_cases hτ : s < τ <;> simp [hS, indicator, hτ]
    rw [h2, setIntegral_indicator measurableSet_Ioi]
    congr 2
    ext τ
    simp only [mem_Ioc, mem_inter_iff, mem_Ioi]
    exact ⟨fun h => ⟨⟨hs.1.trans h.1, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
  have h2 : ∀ τ ∈ Ioc r t, ∫ s in r..τ, G (s, τ) = ∫ s in Ioc r t, S.indicator G (s, τ) := fun τ hτ => by
    rw [intervalIntegral.integral_of_le hτ.1.le, integral_Ioc_eq_integral_Ioo]
    have h2 : (fun s => S.indicator G (s, τ)) = (Iio τ).indicator fun s => G (s, τ) := by
      funext s
      by_cases hs : s < τ <;> simp [hS, indicator, hs]
    rw [h2, setIntegral_indicator measurableSet_Iio]
    congr 2
    ext s
    simp only [mem_Ioo, mem_Ioc, mem_inter_iff, mem_Iio]
    exact ⟨fun h => ⟨⟨h.1, h.2.le.trans hτ.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  rw [intervalIntegral.integral_of_le hrt, intervalIntegral.integral_of_le hrt,
    setIntegral_congr_fun measurableSet_Ioc h1, setIntegral_congr_fun measurableSet_Ioc h2]
  exact integral_integral_swap hi

end HardSphereFluctuations.Proofs.Fluctuation.KineticIncrementAux
