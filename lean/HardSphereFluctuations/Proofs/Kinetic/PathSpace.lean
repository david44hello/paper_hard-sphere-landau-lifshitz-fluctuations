-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.PathSpace
public import HardSphereFluctuations.Proofs.Kinetic.PathSpace.Measurability
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

@[expose] public section

/-!
# Random elements of `D([0, T], E)`

Measurability from the values at fixed times, the inclusion of the continuous paths, and convergence in law for
two processes that are uniformly close.
-/

namespace HardSphereFluctuations.Proofs.Kinetic

open scoped ENNReal Topology
open MeasureTheory Set Filter

variable {T : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- The inclusion of `C([0, T], E)` in `D([0, T], E)` is continuous. -/
theorem continuous_ofContinuous :
    Continuous (CadlagPath.ofContinuous : C(Icc (0 : ℝ) T, E) → CadlagPath T E) := by
  have h : LipschitzWith 1 (CadlagPath.ofContinuous : C(Icc (0 : ℝ) T, E) → CadlagPath T E) := by
    intro x y
    rw [ENNReal.coe_one, one_mul]
    refine (CadlagPath.edist_le_iSup _ _).trans (iSup_le fun t => ?_)
    rw [edist_dist, edist_dist]
    exact ENNReal.ofReal_le_ofReal (ContinuousMap.dist_apply_le_dist t)
  exact h.continuous

/-- A process with right-continuous paths with left limits is a measurable random element of `D([0, T], E)`. -/
theorem aemeasurable_cadlagPath [SecondCountableTopology E] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Icc (0 : ℝ) T → Ω → E} (hX : ∀ t, AEStronglyMeasurable (X t) P)
    (hcad : ∀ᵐ ω ∂P, IsCadlag fun t => X t ω) :
    AEMeasurable (fun ω => CadlagPath.ofFun fun t => X t ω) P := by
  rcases le_or_gt T 0 with hT | hT
  · exact PathSpaceAux.aemeasurable_of_nonpos hT hX
  refine aemeasurable_of_tendsto_metrizable_ae' (f := fun (N : ℕ) ω =>
    CadlagPath.ofFun fun t => X (PathSpaceAux.gridTime hT N.succ_pos t) ω) (fun N => ?_) ?_
  · simpa only [PathSpaceAux.gridPoint_gridIndex] using
      PathSpaceAux.aemeasurable_ofFun_comp (PathSpaceAux.isCadlag_gridIndex hT N.succ_pos)
        fun k => hX (PathSpaceAux.gridPoint hT N.succ_pos k)
  · filter_upwards [hcad] with ω hω
    exact PathSpaceAux.tendsto_ofFun_gridTime hT hω

/-- If `X` converges in law in `D([0, T], E)` and `X'` is uniformly close to `X` with probability tending to one, then
`X'` has the same limit. -/
theorem tendstoInDistribution_of_close [SecondCountableTopology E] {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)] {X X' : ∀ i, Icc (0 : ℝ) T → Ω i → E}
    (hX' : ∀ i t, AEStronglyMeasurable (X' i t) (P i)) (hcad : ∀ i, ∀ᵐ ω ∂(P i), IsCadlag fun t => X i t ω)
    (hcad' : ∀ i, ∀ᵐ ω ∂(P i), IsCadlag fun t => X' i t ω)
    (hclose : ∀ δ : ℝ, 0 < δ → Tendsto (fun i => P i {ω | ∃ t, δ ≤ ‖X' i t ω - X i t ω‖}) l (𝓝 0))
    {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q] {Z : Ω' → CadlagPath T E}
    (h : TendstoInDistribution (fun i ω => CadlagPath.ofFun fun t => X i t ω) l Z P Q) :
    TendstoInDistribution (fun i ω => CadlagPath.ofFun fun t => X' i t ω) l Z P Q := by
  refine PathSpaceAux.tendstoInDistribution_of_edist (fun i => aemeasurable_cadlagPath (hX' i) (hcad' i))
    (B := fun δ i => {ω | ∃ t, δ ≤ ‖X' i t ω - X i t ω‖}) (fun δ _ i => ?_) hclose h
  filter_upwards [hcad i, hcad' i] with ω hω hω' hB
  exact PathSpaceAux.edist_ofFun_le hω hω' hB

end HardSphereFluctuations.Proofs.Kinetic
