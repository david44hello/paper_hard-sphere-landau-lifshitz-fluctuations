-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.CurveSolutions
public import HardSphereFluctuations.Lemma62.WeakGradient
public import HardSphereFluctuations.Lemma62.FiniteCostData.Source

@[expose] public section

/-!
# Data of finite cost are limits of regular data

The terminal value and the source are cut off in the velocity. The cut-off acts on the one function
`Q R` behind both weighted source slots. The invariant part `P (χₙ Q R)` that it creates tends to zero in
`H_M^1`, since the moments of `(1 - χₙ) Q R` are bounded by its norm in `L²(M / λ)`.
-/

namespace HardSphereFluctuations.Lemma62.FunctionSolutions

open scoped BigOperators ENNReal
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Spaces
open HardSphereFluctuations.Lemma62.Operators HardSphereFluctuations.Lemma62.EnergySpaces
open HardSphereFluctuations.Lemma62.SolutionAndVariance

open FiniteCostDataAux

/-- The space `X` consists of all `h ∈ H_M^1` with `Q h ∈ H_ϖ`. -/
theorem mem_energySpaceX {δ : ℝ} (u : HM1) (q : Hvarpi)
    (hq : (q : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p =>
      projOrthXV (fun x v => (c0 continuous_unitMaxwellian u : Vec3 × Vec3 → ℝ) (x, v)) p.1 p.2) :
    (WithLp.toLp 2 (u, Real.sqrt δ • q) : EnergyAmbient) ∈ EnergySpaceX δ := by
  have hq' : (q : Vec3 × Vec3 → ℝ) =ᵐ[phM] QL niceW_M (c0 continuous_unitMaxwellian u) :=
    hq.trans (QL_coe_of niceW_M (u := c0 continuous_unitMaxwellian u)
      (U := fun x v => (c0 continuous_unitMaxwellian u : Vec3 × Vec3 → ℝ) (x, v))
      (ae_of_all _ fun _ => rfl)).symm
  have h := tendsto_toLp (j_approxH_tendsto u) ((QL_approxH_tendsto hq').const_smul (Real.sqrt δ))
  exact (isClosed_X δ).mem_of_tendsto h (Eventually.of_forall fun n => embed_mem_X δ (approxH u n))

/-- A bounded cut-off of the velocities: `χₙ` maps `(V_M')^1` into `H_ϖ^1`, is the multiplication by
`cut n` on functions, and `P χₙ` is bounded from `(V_M')^1` to `H_M^1` uniformly in `n`. -/
theorem exists_velocity_cutoff :
    ∃ (χ : ℕ → VMDual1 →L[ℝ] Hvarpi1) (B : ℝ), 0 ≤ B ∧
      (∀ (n : ℕ) (u : VMDual1),
        (c0 continuous_halfMaxwellian (χ n u) : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p =>
          cut n p.2 * (c0 continuous_unitMaxwellian_div_freq u : Vec3 × Vec3 → ℝ) p) ∧
      (∀ (n : ℕ) (u : VMDual1), ‖hm1ToVMDual1' (j_varpi_to_M (χ n u))‖ ≤ ‖u‖) ∧
      (∀ (n : ℕ) (u : VMDual1), ‖P1L niceW_M (j_varpi_to_M (χ n u))‖ ≤ B * ‖u‖) := by
  exact ⟨cutD, ‖projD‖, norm_nonneg projD, cutD_c0, cutDD_norm_le, P1L_cutD_norm_le⟩

/-- For a function without invariant part the cut-offs converge in both dual norms and their invariant
part tends to zero. -/
theorem velocity_cutoff_tendsto {χ : ℕ → VMDual1 →L[ℝ] Hvarpi1}
    (hχ : ∀ (n : ℕ) (u : VMDual1),
      (c0 continuous_halfMaxwellian (χ n u) : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p =>
        cut n p.2 * (c0 continuous_unitMaxwellian_div_freq u : Vec3 × Vec3 → ℝ) p)
    (u : VMDual1) (w : VvarpiDual)
    (huw : (c0 continuous_unitMaxwellian_div_freq u : Vec3 × Vec3 → ℝ) =ᵐ[phM] w)
    (hP : (fun p : Vec3 × Vec3 => projInvariantsXV
      (fun x v => (c0 continuous_unitMaxwellian_div_freq u : Vec3 × Vec3 → ℝ) (x, v)) p.1 p.2)
        =ᵐ[phM] 0) :
    Tendsto (fun n => P1L niceW_M (j_varpi_to_M (χ n u))) atTop (𝓝 0) ∧
      Tendsto (fun n => hm1ToVMDual1' (Q1L niceW_M (j_varpi_to_M (χ n u)))) atTop (𝓝 u) ∧
      Tendsto (fun n => hvarpiToVvarpiDual'
        (QL niceW_h (c0 continuous_halfMaxwellian (χ n u)))) atTop (𝓝 w) := by
  have h : ∀ n, χ n u = cutD n u := fun n =>
    hw1_ext_c0 continuous_halfMaxwellian halfMaxwellian_pos ((hχ n u).trans (cutD_c0 n u).symm)
  simp only [h]
  exact cutD_tendsto u w huw hP

/-- Finite-cost data lie in the closure of the regular data: `x₀ ∈ X`, a source part `r_P = P r_P` in
`L²(0, t; H_M^1)`, and one function without invariant part in both dual slots. -/
theorem finite_cost_mem_adjointDataSpace {κ t δ : ℝ} (hκ : 0 < κ) (ht : 0 < t)
    {x₀ : EnergyAmbient} (hx₀ : x₀ ∈ EnergySpaceX δ) (rP : Lp HM1 2 (timeVol t))
    (rM : Lp VMDual1 2 (timeVol t)) (rV : Lp VvarpiDual 2 (timeVol t))
    (hP : ∀ᵐ s ∂(timeVol t), P1L niceW_M ((rP : ℝ → HM1) s) = (rP : ℝ → HM1) s)
    (hMV : ∀ᵐ s ∂(timeVol t),
      (c0 continuous_unitMaxwellian_div_freq ((rM : ℝ → VMDual1) s) : Vec3 × Vec3 → ℝ) =ᵐ[phM]
        ((rV : ℝ → VvarpiDual) s : Vec3 × Vec3 → ℝ))
    (hQ : ∀ᵐ s ∂(timeVol t), (fun p : Vec3 × Vec3 => projInvariantsXV
      (fun x v => (c0 continuous_unitMaxwellian_div_freq ((rM : ℝ → VMDual1) s) :
        Vec3 × Vec3 → ℝ) (x, v)) p.1 p.2) =ᵐ[phM] 0) :
    (WithLp.toLp 2 (x₀, WithLp.toLp 2 (rP, WithLp.toLp 2 (rM, rV))) : DataAmbient t) ∈
      AdjointDataSpace κ t δ := by
  have _ := ht -- the argument does not need `0 < t`
  exact mem_dataSpace_of_hasApprox hx₀ (hasApprox_data hκ rP rM rV hP hMV hQ)

end HardSphereFluctuations.Lemma62.FunctionSolutions
