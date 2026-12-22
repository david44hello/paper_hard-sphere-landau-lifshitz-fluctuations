-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.AdjointCommon

@[expose] public section

/-!
# The hypotheses of Lemma 6.2

`IsTheorem41Background` collects the properties of the background `F = M + κ √M g` that Section 6 uses. The theorem
`fluctuation_background` derives them from Theorem 4.1. `LionsTripleInput` is a classical existence theorem.
-/

namespace HardSphereFluctuations.Lemma62.Assembly

open scoped BigOperators
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62

/-- Lions' existence theorem for a coercive time-dependent form in a Hilbert triple: Lions, Magenes, Non-Homogeneous
Boundary Value Problems, Volume 1, Chapter 3, Theorem 4.1; also Arendt, Dier, Ouhabaz, arXiv:1303.1167, Section 1. For
every initial value there is exactly one weak solution, with a continuous representative and the energy identity. -/
def LionsTripleInput : Prop :=
  ∀ (V H : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [TopologicalSpace.SeparableSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (ι : V →L[ℝ] H) (t : ℝ) (a : ℝ → V →L[ℝ] V →L[ℝ] ℝ) (f : ℝ → StrongDual ℝ V),
    DenseRange ι →
    Function.Injective ι →
    0 < t →
    (∃ M α ω : ℝ, 0 ≤ M ∧ 0 < α ∧
      (∀ u w : V, Measurable (fun τ => a τ u w)) ∧
      (∀ τ ∈ Set.Icc (0 : ℝ) t, ∀ u w : V, |a τ u w| ≤ M * ‖u‖ * ‖w‖) ∧
      (∀ τ ∈ Set.Icc (0 : ℝ) t, ∀ u : V, α * ‖u‖ ^ 2 ≤ a τ u u + ω * ‖ι u‖ ^ 2)) →
    MemLp f 2 (volume.restrict (Set.Icc (0 : ℝ) t)) →
    Nonempty (CitedLionsHilbertTriple V H ι t a f)

/-- The background `F = M + κ √M g` on `[0, T]`: it is measurable, `0 ≤ F ≤ C_F √M`, `g` and its gradient in `x` are
continuous, and both are at most `G (1 + |v|)⁻⁴`. Outside `[0, T]` only this continuity is asked, so `g` may be
continued constantly in time. -/
def IsTheorem41Background (T G C_F κ : ℝ) (F_κ g_κ : ℝ → Vec3 → Vec3 → ℝ) : Prop :=
  (∀ s ∈ Set.Icc (0 : ℝ) T, ∀ x v : Vec3,
    F_κ s x v = unitMaxwellian v + κ * halfMaxwellian v * g_κ s x v) ∧
  (∀ s ∈ Set.Icc (0 : ℝ) T, Measurable (Function.uncurry (F_κ s))) ∧
  (∀ s ∈ Set.Icc (0 : ℝ) T, ∀ x v : Vec3,
    0 ≤ F_κ s x v ∧ F_κ s x v ≤ C_F * halfMaxwellian v) ∧
  Continuous (fun p : ℝ × Vec3 × Vec3 => g_κ p.1 p.2.1 p.2.2) ∧
  (∀ s v, ContDiff ℝ 1 (fun x : Vec3 => g_κ s x v)) ∧
  (∀ j : Fin 3, Continuous (fun p : ℝ × Vec3 × Vec3 => gradX (g_κ p.1) j p.2.1 p.2.2)) ∧
  (∀ s ∈ Set.Icc (0 : ℝ) T, ∀ x v : Vec3, (1 + norm3 v) ^ 4 * |g_κ s x v| ≤ G) ∧
  (∀ s ∈ Set.Icc (0 : ℝ) T, ∀ j : Fin 3, ∀ x v : Vec3,
    (1 + norm3 v) ^ 4 * |gradX (g_κ s) j x v| ≤ G)

end HardSphereFluctuations.Lemma62.Assembly
