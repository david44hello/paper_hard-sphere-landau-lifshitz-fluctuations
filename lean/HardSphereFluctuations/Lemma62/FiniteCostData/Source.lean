-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.CurveSolutions
public import HardSphereFluctuations.Lemma62.FiniteCostData.Energy
public import HardSphereFluctuations.Lemma62.FiniteCostData.Limits

@[expose] public section

/-!
# Approximation of a source of finite cost

A source with the parts `r_P = P r_P` and `r_M` without invariant part is the limit of the regular sources
`P r_P + κ⁻¹ cut n · r_M`, in all three components.
-/

namespace HardSphereFluctuations.Lemma62.FunctionSolutions.FiniteCostDataAux

open scoped BigOperators ENNReal
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Spaces
open HardSphereFluctuations.Lemma62.Operators HardSphereFluctuations.Lemma62.EnergySpaces
open HardSphereFluctuations.Lemma62.SolutionAndVariance

/-! ### The source components of the regular data -/

/-- The source component `P R` of a regular source. -/
noncomputable def srcP : Hvarpi1 →L[ℝ] HM1 := (P1L niceW_M).comp j_varpi_to_M

/-- The source component `Q R` in `(V_M')^1` of a regular source. -/
noncomputable def srcM : Hvarpi1 →L[ℝ] VMDual1 :=
  hm1ToVMDual1'.comp ((Q1L niceW_M).comp j_varpi_to_M)

/-- The source component `Q R` in `V_ϖ'` of a regular source. -/
noncomputable def srcV : Hvarpi1 →L[ℝ] VvarpiDual :=
  hvarpiToVvarpiDual'.comp ((QL niceW_h).comp (c0 continuous_halfMaxwellian))

lemma srcP_apply (h : Hvarpi1) : srcP h = P1L niceW_M (j_varpi_to_M h) := rfl

lemma srcM_apply (h : Hvarpi1) : srcM h = hm1ToVMDual1' (Q1L niceW_M (j_varpi_to_M h)) := rfl

lemma srcV_apply (h : Hvarpi1) :
    srcV h = hvarpiToVvarpiDual' (QL niceW_h (c0 continuous_halfMaxwellian h)) := rfl

lemma srcP_projMh {h : HM1} (hh : P1L niceW_M h = h) : srcP (projMh h) = h := by
  rw [srcP_apply, j_projMh, hh, hh]

lemma srcM_projMh {h : HM1} (hh : P1L niceW_M h = h) : srcM (projMh h) = 0 := by
  have h0 : Q1L niceW_M h = 0 := by
    change h - P1L niceW_M h = 0
    rw [hh, sub_self]
  rw [srcM_apply, j_projMh, hh, h0, hm1ToVMDual1'.map_zero]

lemma srcV_projMh (h : HM1) : srcV (projMh h) = 0 := by
  rw [srcV_apply, QL_projMh, hvarpiToVvarpiDual'.map_zero]

lemma exists_src_bound : ∃ K : ℝ, ∀ (u : VMDual1) (w : VvarpiDual),
    (c0 continuous_unitMaxwellian_div_freq u : Vec3 × Vec3 → ℝ) =ᵐ[phM] w → ∀ n : ℕ,
    ‖srcP (cutD n u)‖ ≤ K * ‖u‖ + ‖w‖ ∧ ‖srcM (cutD n u)‖ ≤ K * ‖u‖ + ‖w‖ ∧
      ‖srcV (cutD n u)‖ ≤ K * ‖u‖ + ‖w‖ := by
  obtain ⟨K, hK⟩ := exists_cutD_bound
  exact ⟨K, fun u w huw n => hK n u w huw⟩

lemma src_tendsto (u : VMDual1) (w : VvarpiDual)
    (huw : (c0 continuous_unitMaxwellian_div_freq u : Vec3 × Vec3 → ℝ) =ᵐ[phM] w)
    (hP : (fun p : Vec3 × Vec3 => projInvariantsXV
      (fun x v => (c0 continuous_unitMaxwellian_div_freq u : Vec3 × Vec3 → ℝ) (x, v)) p.1 p.2)
        =ᵐ[phM] 0) :
    Tendsto (fun n => srcP (cutD n u)) atTop (𝓝 0) ∧
      Tendsto (fun n => srcM (cutD n u)) atTop (𝓝 u) ∧
      Tendsto (fun n => srcV (cutD n u)) atTop (𝓝 w) := cutD_tendsto u w huw hP

lemma src_projMh {h : HM1} (hh : P1L niceW_M h = h) :
    srcP (projMh h) = h ∧ srcM (projMh h) = 0 ∧ srcV (projMh h) = 0 :=
  ⟨srcP_projMh hh, srcM_projMh hh, srcV_projMh h⟩

/-! ### Approximation of the data by regular data -/

/-- A source of finite cost is a limit of regular sources in every component. -/
lemma hasApprox_data {κ t : ℝ} (hκ : 0 < κ)
    (rP : Lp HM1 2 (timeVol t)) (rM : Lp VMDual1 2 (timeVol t)) (rV : Lp VvarpiDual 2 (timeVol t))
    (hP : ∀ᵐ s ∂(timeVol t), P1L niceW_M ((rP : ℝ → HM1) s) = (rP : ℝ → HM1) s)
    (hMV : ∀ᵐ s ∂(timeVol t),
      (c0 continuous_unitMaxwellian_div_freq ((rM : ℝ → VMDual1) s) : Vec3 × Vec3 → ℝ) =ᵐ[phM]
        ((rV : ℝ → VvarpiDual) s : Vec3 × Vec3 → ℝ))
    (hQ : ∀ᵐ s ∂(timeVol t), (fun p : Vec3 × Vec3 => projInvariantsXV
      (fun x v => (c0 continuous_unitMaxwellian_div_freq ((rM : ℝ → VMDual1) s) :
        Vec3 × Vec3 → ℝ) (x, v)) p.1 p.2) =ᵐ[phM] 0) :
    HasApprox (E := Hvarpi1) (A := HM1) (B := VMDual1) (C := VvarpiDual) (timeVol t) κ
      srcP srcM srcV rP rM rV :=
  exists_src_bound.elim fun _ hK =>
    hasApprox_of_ae hκ.ne' projMh cutD (hP.mono fun _ hs => src_projMh hs)
      (hMV.mono fun _ hs => hK _ _ hs) ((hMV.and hQ).mono fun _ hs => src_tendsto _ _ hs.1 hs.2)

lemma embedRegularData_apply (κ t δ : ℝ) (u : Hvarpi1) (R : Lp Hvarpi1 2 (timeVol t)) :
    embedRegularData κ t δ (u, R) = WithLp.toLp 2 (embedHvarpi1ToEnergyAmbient δ u,
      WithLp.toLp 2 (srcP.compLpL 2 (timeVol t) R,
        WithLp.toLp 2 (κ • srcM.compLpL 2 (timeVol t) R, κ • srcV.compLpL 2 (timeVol t) R))) := rfl

/-- Limits of regular data lie in the data space. -/
lemma mem_dataSpace_of_tendsto {κ t δ : ℝ} {x : DataAmbient t} {u : ℕ → Hvarpi1}
    {R : ℕ → Lp Hvarpi1 2 (timeVol t)}
    (h : Tendsto (fun n => embedRegularData κ t δ (u n, R n)) atTop (𝓝 x)) :
    x ∈ AdjointDataSpace κ t δ :=
  mem_closure_of_tendsto h (Eventually.of_forall fun n => ⟨(u n, R n), rfl⟩)

/-- Limits of the four components of regular data lie in the data space. -/
lemma mem_dataSpace_of_components {κ t δ : ℝ} {x₀ : EnergyAmbient} {rP : Lp HM1 2 (timeVol t)}
    {rM : Lp VMDual1 2 (timeVol t)} {rV : Lp VvarpiDual 2 (timeVol t)} {u : ℕ → Hvarpi1}
    {R : ℕ → Lp Hvarpi1 2 (timeVol t)}
    (h1 : Tendsto (fun n => embedHvarpi1ToEnergyAmbient δ (u n)) atTop (𝓝 x₀))
    (h2 : Tendsto (fun n => srcP.compLpL 2 (timeVol t) (R n)) atTop (𝓝 rP))
    (h3 : Tendsto (fun n => κ • srcM.compLpL 2 (timeVol t) (R n)) atTop (𝓝 rM))
    (h4 : Tendsto (fun n => κ • srcV.compLpL 2 (timeVol t) (R n)) atTop (𝓝 rV)) :
    (WithLp.toLp 2 (x₀, WithLp.toLp 2 (rP, WithLp.toLp 2 (rM, rV))) : DataAmbient t) ∈
      AdjointDataSpace κ t δ :=
  mem_dataSpace_of_tendsto (u := u) (R := R) (tendsto_toLp4 h1 h2 h3 h4)

lemma mem_dataSpace_of_hasApprox {κ t δ : ℝ} {x₀ : EnergyAmbient} {rP : Lp HM1 2 (timeVol t)}
    {rM : Lp VMDual1 2 (timeVol t)} {rV : Lp VvarpiDual 2 (timeVol t)}
    (hx₀ : x₀ ∈ EnergySpaceX δ) (h : HasApprox (E := Hvarpi1) (A := HM1) (B := VMDual1)
      (C := VvarpiDual) (timeVol t) κ srcP srcM srcV rP rM rV) :
    (WithLp.toLp 2 (x₀, WithLp.toLp 2 (rP, WithLp.toLp 2 (rM, rV))) : DataAmbient t) ∈
      AdjointDataSpace κ t δ :=
  (exists_seq_embed hx₀).elim fun _ hu => h.elim fun _ h =>
    mem_dataSpace_of_components hu h.1 h.2.1 h.2.2

end HardSphereFluctuations.Lemma62.FunctionSolutions.FiniteCostDataAux
