-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.EnergySolution
public import HardSphereFluctuations.Lemma62.AdjointEnergyAssembly_Part2
public import HardSphereFluctuations.Lemma62.AdjointSolutionAndVariance

@[expose] public section

/-!
# Energy solutions as curves in the weighted spaces

`IsCurveSolution` collects the two completed weak equations, in the reversed time `τ = t - s`, for a
curve `(h, √δ Q h)` in `H_M^1 × H_ϖ` with dissipation `(Q h, √δ Q h)` in `V_M^1 × V_ϖ`.
`RepresentsData` and `RepresentsCurve` say that such data and curves are the classes of functions of
`(x, v)` and `(s, x, v)`.
-/

namespace HardSphereFluctuations.Lemma62.FunctionSolutions

open scoped BigOperators ENNReal
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Spaces
open HardSphereFluctuations.Lemma62.Operators HardSphereFluctuations.Lemma62.EnergySpaces
open HardSphereFluctuations.Lemma62.QProjection HardSphereFluctuations.Lemma62.CompletedTools
open HardSphereFluctuations.Lemma62.SolutionAndVariance

/-- Lebesgue measure on the time interval `[0, t]`. -/
noncomputable abbrev timeVol (t : ℝ) : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) t)

section components
variable {κ t δ : ℝ} (d : AdjointDataSpace κ t δ)

/-- The component of the terminal value in `H_M^1`. -/
noncomputable def dataM : HM1 := (WithLp.ofLp (WithLp.ofLp (d : DataAmbient t)).1).1

/-- The component `√δ Q h_t` of the terminal value in `H_ϖ`. -/
noncomputable def dataq : Hvarpi := (WithLp.ofLp (WithLp.ofLp (d : DataAmbient t)).1).2

/-- The source component `P R`. -/
noncomputable def dataPR : Lp HM1 2 (timeVol t) :=
  (WithLp.ofLp (WithLp.ofLp (d : DataAmbient t)).2).1

/-- The source component `κ Q R` in the dual of `V_M^1`. -/
noncomputable def dataQM : Lp VMDual1 2 (timeVol t) :=
  (WithLp.ofLp (WithLp.ofLp (WithLp.ofLp (d : DataAmbient t)).2).2).1

/-- The source component `κ Q R` in the dual of `V_ϖ`. -/
noncomputable def dataQV : Lp VvarpiDual 2 (timeVol t) :=
  (WithLp.ofLp (WithLp.ofLp (WithLp.ofLp (d : DataAmbient t)).2).2).2

end components

/-- `(hM, hq)` with dissipation `(dM, dq)` solves the weak equations in `H_M^1` and in `H_ϖ` for the
data `d`, in the reversed time and in the translating frame. -/
structure IsCurveSolution {G κ t δ : ℝ} {g : ℝ → Vec3 → Vec3 → ℝ}
    (hG0 : ∀ τ, GB G (g (clampT t (t - τ))))
    (hGj : ∀ τ j, GB G (gradX (g (clampT t (t - τ))) j))
    (d : AdjointDataSpace κ t δ) (hM : ℝ → HM1) (hq : ℝ → Hvarpi) (dM : ℝ → VM1)
    (dq : ℝ → Vvarpi) : Prop where
  contM : ContinuousOn hM (Set.Icc (0 : ℝ) t)
  contq : ContinuousOn hq (Set.Icc (0 : ℝ) t)
  memM : MemLp dM 2 (timeVol t)
  memq : MemLp dq 2 (timeVol t)
  initM : hM 0 = dataM d
  initq : hq 0 = dataq d
  graphM : ∀ᵐ r ∂(timeVol t), ι_M (dM r) = Q1L niceW_M (hM r)
  graphq : ∀ᵐ r ∂(timeVol t), ι0_varpi (dq r) = hq r
  idemM : ∀ᵐ r ∂(timeVol t), Q1L niceW_freqM (dM r) = dM r
  weakM : ∀ w : VM1, ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
    inner ℝ (sh1L continuous_unitMaxwellian (τ₂ / κ) (hM τ₂)) (ι_M w) -
      inner ℝ (sh1L continuous_unitMaxwellian (τ₁ / κ) (hM τ₁)) (ι_M w) +
      ∫ r in Set.Icc τ₁ τ₂, form0 collW_M κ (hG0 r) (hGj r) (dM r)
        (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w) =
      ∫ r in Set.Icc τ₁ τ₂,
        (inner ℝ ((dataPR d : ℝ → HM1) r) (sh1L continuous_unitMaxwellian (-r / κ) (ι_M w)) +
          κ⁻¹ * dualPairVM1 ((dataQM d : ℝ → VMDual1) r)
            (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w))
  weakq : ∀ w : Vvarpi, ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
    inner ℝ (shL continuous_halfMaxwellian (τ₂ / κ) (hq τ₂)) (ι0_varpi w) -
      inner ℝ (shL continuous_halfMaxwellian (τ₁ / κ) (hq τ₁)) (ι0_varpi w) +
      ∫ r in Set.Icc τ₁ τ₂,
        form2 κ (hG0 r) (dq r) (shL continuous_freq_mul_halfMaxwellian (-r / κ) w) =
      ∫ r in Set.Icc τ₁ τ₂,
        Real.sqrt δ * (κ⁻¹ * inner ℝ (commL (hM r))
            (shL continuous_halfMaxwellian (-r / κ) (ι0_varpi w)) +
          κ⁻¹ * dualPairVvarpi ((dataQV d : ℝ → VvarpiDual) r)
            (shL continuous_freq_mul_halfMaxwellian (-r / κ) w))

/-- The data `d` are the classes of the terminal value `f` and of the source `R`, in the reversed
time. Both weighted source slots hold the one function `κ Q R`. -/
structure RepresentsData {κ t δ : ℝ} (f : Vec3 → Vec3 → ℝ) (R : ℝ → Vec3 → Vec3 → ℝ)
    (d : AdjointDataSpace κ t δ) : Prop where
  initM : (c0 continuous_unitMaxwellian (dataM d) : Vec3 × Vec3 → ℝ) =ᵐ[phM] Function.uncurry f
  initq : (dataq d : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => Real.sqrt δ * projOrthXV f p.1 p.2
  sourceP : ∀ᵐ τ ∂(timeVol t),
    (c0 continuous_unitMaxwellian ((dataPR d : ℝ → HM1) τ) : Vec3 × Vec3 → ℝ) =ᵐ[phM]
      fun p => projInvariantsXV (R (t - τ)) p.1 p.2
  sourceM : ∀ᵐ τ ∂(timeVol t),
    (c0 continuous_unitMaxwellian_div_freq ((dataQM d : ℝ → VMDual1) τ) : Vec3 × Vec3 → ℝ) =ᵐ[phM]
      fun p => κ * projOrthXV (R (t - τ)) p.1 p.2
  sourceV : ∀ᵐ τ ∂(timeVol t),
    ((dataQV d : ℝ → VvarpiDual) τ : Vec3 × Vec3 → ℝ) =ᵐ[phM]
      fun p => κ * projOrthXV (R (t - τ)) p.1 p.2

/-- The curve and its dissipation are the classes of the function `h`, in the reversed time. -/
structure RepresentsCurve (t δ : ℝ) (h : ℝ → Vec3 → Vec3 → ℝ) (hM : ℝ → HM1) (hq : ℝ → Hvarpi)
    (dM : ℝ → VM1) (dq : ℝ → Vvarpi) : Prop where
  repM : ∀ τ ∈ Set.Icc (0 : ℝ) t,
    (c0 continuous_unitMaxwellian (hM τ) : Vec3 × Vec3 → ℝ) =ᵐ[phM] Function.uncurry (h (t - τ))
  repq : ∀ τ ∈ Set.Icc (0 : ℝ) t,
    (hq τ : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => Real.sqrt δ * projOrthXV (h (t - τ)) p.1 p.2
  repdM : ∀ᵐ τ ∂(timeVol t),
    (c0 continuous_freq_mul_unitMaxwellian (dM τ) : Vec3 × Vec3 → ℝ) =ᵐ[phM]
      fun p => projOrthXV (h (t - τ)) p.1 p.2
  repdq : ∀ᵐ τ ∂(timeVol t),
    (dq τ : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => Real.sqrt δ * projOrthXV (h (t - τ)) p.1 p.2

end HardSphereFluctuations.Lemma62.FunctionSolutions
