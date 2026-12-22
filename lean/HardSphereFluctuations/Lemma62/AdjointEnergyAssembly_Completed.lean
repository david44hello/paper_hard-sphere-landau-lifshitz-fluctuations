-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.AdjointEnergyAssembly_Solver
public import HardSphereFluctuations.Lemma62.AdjointEnergyAssembly_CompletedM
public import HardSphereFluctuations.Lemma62.AdjointEnergyAssembly_CompletedQ
public import HardSphereFluctuations.Lemma62.AdjointEnergyAssembly_CompletedUniq
import Mathlib.Tactic

@[expose] public section

/-!
The solution operator on the closure of the regular data. It solves both weak equations, and its values are the
only solutions in the energy class.
-/

namespace HardSphereFluctuations.Lemma62.Assembly

open scoped BigOperators
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Spaces
open HardSphereFluctuations.Lemma62.LionsTools HardSphereFluctuations.Lemma62.Operators
open HardSphereFluctuations.Lemma62.MildSeries HardSphereFluctuations.Lemma62.EnergySpaces
open HardSphereFluctuations.Lemma62.QProjection HardSphereFluctuations.Lemma62.CompletedTools
open HardSphereFluctuations.Lemma62.SolutionAndVariance

/-- The solution operator of Lemma 6.2 on the closure of the regular data. Let `S` be a solver for regular data
whose solutions satisfy the `M` equation and the `q` equation, and assume Lions' theorem (`LionsTripleInput`).
Then `S` extends uniquely to a continuous linear map `U : AdjointDataSpace κ t δ →L[ℝ] EnergySolSpace t` such that:
1. `U` agrees with `S` on regular data, `(U d).1 0 = d.1`, the graph identities hold, and the energy plus the
   dissipation is at most `2 * C_T * ‖d‖²`, for every `d`;
2. `U d` solves the `M` equation and the `q` equation for every `d`;
3. every `(hM', hq', dM', dq')` in the energy class that starts at `d.1`, satisfies the graph identities and
   solves both equations is equal to `U d`. -/
theorem lemma_6_2_completed_energy_operator_and_uniqueness
    {T G κ t δ C_T : ℝ} (hG : 0 ≤ G) (hκ : 0 < κ) (hκ0 : κ ≤ lemma62_kappa0 G)
    (ht : 0 < t) (htT : t ≤ T) (hδ : 0 < δ) (hCT : 0 < C_T)
    (hLions : LionsTripleInput)
    (g : ℝ → Vec3 → Vec3 → ℝ)
    (hgc : Continuous (fun p : ℝ × Vec3 × Vec3 => g p.1 p.2.1 p.2.2))
    (hgjc : ∀ j : Fin 3, Continuous (fun p : ℝ × Vec3 × Vec3 => gradX (g p.1) j p.2.1 p.2.2))
    (hgb : ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ x v : Vec3, (1 + norm3 v) ^ 4 * |g s x v| ≤ G)
    (hgjb : ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ j : Fin 3, ∀ x v : Vec3,
      (1 + norm3 v) ^ 4 * |gradX (g s) j x v| ≤ G)
    (S : RegularAdjointSolver κ t δ C_T)
    (hWeakM_reg : ∀ (u₀ : Hvarpi1) (R : Lp Hvarpi1 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
      (w : VM1) (τ₁ τ₂ : ℝ), 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
      let hG0 : ∀ τ, GB G (g (clampT t (t - τ))) := fun τ =>
        gb_of_continuous hgc (clampT t (t - τ))
          (hgb (clampT t (t - τ)) ⟨(clampT_mem ht (t - τ)).1, (clampT_mem ht (t - τ)).2.trans htT⟩)
      let hGj : ∀ τ j, GB G (gradX (g (clampT t (t - τ))) j) := fun τ j =>
        gb_of_continuous (g := fun s => gradX (g s) j) (hgjc j) (clampT t (t - τ))
          (hgjb (clampT t (t - τ)) ⟨(clampT_mem ht (t - τ)).1, (clampT_mem ht (t - τ)).2.trans htT⟩ j)
      inner ℝ (j_varpi_to_M (S.uH u₀ R τ₂)) (ι_M w) -
        inner ℝ (j_varpi_to_M (S.uH u₀ R τ₁)) (ι_M w) +
        ∫ r in Set.Icc τ₁ τ₂, aW collW_M κ (hG0 r) (hGj r) (-r / κ) (jV_varpi_to_M (S.uV u₀ R r)) w =
        ∫ r in Set.Icc τ₁ τ₂, f_ϖ1_of_R κ R r (mulV1 w))
    (hWeakq_reg : ∀ (u₀ : Hvarpi1) (R : Lp Hvarpi1 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
      (w : Vvarpi) (τ₁ τ₂ : ℝ), 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
      let hG0 : ∀ τ, GB G (g (clampT t (t - τ))) := fun τ =>
        gb_of_continuous hgc (clampT t (t - τ))
          (hgb (clampT t (t - τ)) ⟨(clampT_mem ht (t - τ)).1, (clampT_mem ht (t - τ)).2.trans htT⟩)
      inner ℝ (qHTrace κ (S.uH u₀ R) τ₂) (ι0_varpi w) -
        inner ℝ (qHTrace κ (S.uH u₀ R) τ₁) (ι0_varpi w) +
        ∫ r in Set.Icc τ₁ τ₂, aP κ (hG0 r) (-r / κ) (qVTrace κ (S.uV u₀ R) r) w =
        ∫ r in Set.Icc τ₁ τ₂, f_q_of_sol_R κ (S.uH u₀ R) R r w) :
    let μt : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) t)
    let hG0 : ∀ τ, GB G (g (clampT t (t - τ))) := fun τ =>
      gb_of_continuous hgc (clampT t (t - τ))
        (hgb (clampT t (t - τ)) ⟨(clampT_mem ht (t - τ)).1, (clampT_mem ht (t - τ)).2.trans htT⟩)
    let hGj : ∀ τ j, GB G (gradX (g (clampT t (t - τ))) j) := fun τ j =>
      gb_of_continuous (g := fun s => gradX (g s) j) (hgjc j) (clampT t (t - τ))
        (hgjb (clampT t (t - τ)) ⟨(clampT_mem ht (t - τ)).1, (clampT_mem ht (t - τ)).2.trans htT⟩ j)
    CompleteSpace (AdjointDataSpace κ t δ) ∧
    ∃! U : AdjointDataSpace κ t δ →L[ℝ] EnergySolSpace t,
      (∀ (u₀ : Hvarpi1) (R : Lp Hvarpi1 2 μt),
        let d : AdjointDataSpace κ t δ :=
          ⟨embedRegularData κ t δ (u₀, R), Submodule.le_topologicalClosure _ ⟨(u₀, R), rfl⟩⟩
        (∀ τ : Set.Icc (0 : ℝ) t,
          (WithLp.ofLp (U d)).1 τ =
            WithLp.toLp 2
              (sh1L continuous_unitMaxwellian (-τ.1 / κ) (j_varpi_to_M (S.uH u₀ R τ.1)),
               Real.sqrt δ • shL continuous_halfMaxwellian (-τ.1 / κ)
                 (qHTrace κ (S.uH u₀ R) τ.1))) ∧
        (∀ᵐ r ∂μt,
          ((WithLp.ofLp (U d)).2 : ℝ → DissAmbient) r =
            WithLp.toLp 2
              (Q1L niceW_freqM (sh1L continuous_freq_mul_unitMaxwellian (-r / κ)
                (jV_varpi_to_M (S.uV u₀ R r))),
               Real.sqrt δ • shL continuous_freq_mul_halfMaxwellian (-r / κ)
                 (qVTrace κ (S.uV u₀ R) r)))) ∧
      (∀ d : AdjointDataSpace κ t δ,
        (WithLp.ofLp (U d)).1 ⟨0, ⟨le_rfl, ht.le⟩⟩ = (WithLp.ofLp (d : DataAmbient t)).1) ∧
      (∀ d : AdjointDataSpace κ t δ, ∀ τ : Set.Icc (0 : ℝ) t,
        (WithLp.ofLp (U d)).1 τ ∈ (EnergySpaceX δ : Set EnergyAmbient)) ∧
      (∀ d : AdjointDataSpace κ t δ,
        ∀ᵐ r ∂μt,
          let hPair := WithLp.ofLp ((WithLp.ofLp (U d)).1 ⟨clampT t r, clampT_mem ht r⟩)
          let dPair := WithLp.ofLp (((WithLp.ofLp (U d)).2 : ℝ → DissAmbient) r)
          ι_M dPair.1 = Q1L niceW_M hPair.1 ∧
          ι0_varpi dPair.2 = hPair.2 ∧
          Q1L niceW_freqM dPair.1 = dPair.1 ∧
          QL niceW_freqh dPair.2 = dPair.2) ∧
      (∀ d : AdjointDataSpace κ t δ, ∀ τ : Set.Icc (0 : ℝ) t,
        ‖(WithLp.ofLp (U d)).1 τ‖ ^ 2 +
          (κ ^ 2)⁻¹ * (∫ r in Set.Icc (0 : ℝ) t, ‖((WithLp.ofLp (U d)).2 : ℝ → DissAmbient) r‖ ^ 2) ≤
          (2 * C_T) * ‖d‖ ^ 2) ∧
      -- the `M` equation for every `d`
      (∀ (d : AdjointDataSpace κ t δ) (w : VM1) (τ₁ τ₂ : ℝ) (h1 : 0 ≤ τ₁) (h12 : τ₁ ≤ τ₂) (h2 : τ₂ ≤ t),
        let hM : Set.Icc (0 : ℝ) t → HM1 := fun τ => (WithLp.ofLp ((WithLp.ofLp (U d)).1 τ)).1
        let dM : ℝ → VM1 := fun r => (WithLp.ofLp (((WithLp.ofLp (U d)).2 : ℝ → DissAmbient) r)).1
        let dPR : ℝ → HM1 := fun r =>
          (((WithLp.ofLp (WithLp.ofLp (d : DataAmbient t)).2).1 : Lp HM1 2 μt) : ℝ → HM1) r
        let dQRM : ℝ → VMDual1 := fun r =>
          (((WithLp.ofLp (WithLp.ofLp (WithLp.ofLp (d : DataAmbient t)).2).2).1 : Lp VMDual1 2 μt) : ℝ → VMDual1) r
        inner ℝ (sh1L continuous_unitMaxwellian (τ₂ / κ) (hM ⟨τ₂, ⟨h1.trans h12, h2⟩⟩)) (ι_M w) -
          inner ℝ (sh1L continuous_unitMaxwellian (τ₁ / κ) (hM ⟨τ₁, ⟨h1, h12.trans h2⟩⟩)) (ι_M w) +
          ∫ r in Set.Icc τ₁ τ₂, form0 collW_M κ (hG0 r) (hGj r) (dM r)
            (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w) =
          ∫ r in Set.Icc τ₁ τ₂,
            (inner ℝ (dPR r) (sh1L continuous_unitMaxwellian (-r / κ) (ι_M w)) +
              κ⁻¹ * dualPairVM1 (dQRM r) (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w))) ∧
      -- the `q` equation for every `d`
      (∀ (d : AdjointDataSpace κ t δ) (w : Vvarpi) (τ₁ τ₂ : ℝ) (h1 : 0 ≤ τ₁) (h12 : τ₁ ≤ τ₂) (h2 : τ₂ ≤ t),
        let hM : Set.Icc (0 : ℝ) t → HM1 := fun τ => (WithLp.ofLp ((WithLp.ofLp (U d)).1 τ)).1
        let hq : Set.Icc (0 : ℝ) t → Hvarpi := fun τ => (WithLp.ofLp ((WithLp.ofLp (U d)).1 τ)).2
        let dq : ℝ → Vvarpi := fun r => (WithLp.ofLp (((WithLp.ofLp (U d)).2 : ℝ → DissAmbient) r)).2
        let dQRV : ℝ → VvarpiDual := fun r =>
          (((WithLp.ofLp (WithLp.ofLp (WithLp.ofLp (d : DataAmbient t)).2).2).2 : Lp VvarpiDual 2 μt) : ℝ → VvarpiDual) r
        inner ℝ (shL continuous_halfMaxwellian (τ₂ / κ) (hq ⟨τ₂, ⟨h1.trans h12, h2⟩⟩)) (ι0_varpi w) -
          inner ℝ (shL continuous_halfMaxwellian (τ₁ / κ) (hq ⟨τ₁, ⟨h1, h12.trans h2⟩⟩)) (ι0_varpi w) +
          ∫ r in Set.Icc τ₁ τ₂, form2 κ (hG0 r) (dq r) (shL continuous_freq_mul_halfMaxwellian (-r / κ) w) =
          ∫ r in Set.Icc τ₁ τ₂,
            Real.sqrt δ * (κ⁻¹ * inner ℝ (commL (hM ⟨clampT t r, clampT_mem ht r⟩))
                (shL continuous_halfMaxwellian (-r / κ) (ι0_varpi w)) +
              κ⁻¹ * dualPairVvarpi (dQRV r) (shL continuous_freq_mul_halfMaxwellian (-r / κ) w))) ∧
      -- uniqueness in the energy class
      (∀ (d : AdjointDataSpace κ t δ) (hM' : ℝ → HM1) (hq' : ℝ → Hvarpi) (dM' : ℝ → VM1) (dq' : ℝ → Vvarpi),
        ContinuousOn hM' (Set.Icc (0 : ℝ) t) → ContinuousOn hq' (Set.Icc (0 : ℝ) t) →
        MemLp dM' 2 μt → MemLp dq' 2 μt →
        hM' 0 = (WithLp.ofLp (WithLp.ofLp (d : DataAmbient t)).1).1 →
        hq' 0 = (WithLp.ofLp (WithLp.ofLp (d : DataAmbient t)).1).2 →
        (∀ᵐ r ∂μt, ι_M (dM' r) = Q1L niceW_M (hM' r)) →
        (∀ᵐ r ∂μt, ι0_varpi (dq' r) = hq' r) →
        (∀ᵐ r ∂μt, Q1L niceW_freqM (dM' r) = dM' r) →
        (∀ w : VM1, ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
          let dPR : ℝ → HM1 := fun r =>
            (((WithLp.ofLp (WithLp.ofLp (d : DataAmbient t)).2).1 : Lp HM1 2 μt) : ℝ → HM1) r
          let dQRM : ℝ → VMDual1 := fun r =>
            (((WithLp.ofLp (WithLp.ofLp (WithLp.ofLp (d : DataAmbient t)).2).2).1 : Lp VMDual1 2 μt) : ℝ → VMDual1) r
          inner ℝ (sh1L continuous_unitMaxwellian (τ₂ / κ) (hM' τ₂)) (ι_M w) -
            inner ℝ (sh1L continuous_unitMaxwellian (τ₁ / κ) (hM' τ₁)) (ι_M w) +
            ∫ r in Set.Icc τ₁ τ₂, form0 collW_M κ (hG0 r) (hGj r) (dM' r)
              (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w) =
            ∫ r in Set.Icc τ₁ τ₂,
              (inner ℝ (dPR r) (sh1L continuous_unitMaxwellian (-r / κ) (ι_M w)) +
                κ⁻¹ * dualPairVM1 (dQRM r) (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w))) →
        (∀ w : Vvarpi, ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
          let dQRV : ℝ → VvarpiDual := fun r =>
            (((WithLp.ofLp (WithLp.ofLp (WithLp.ofLp (d : DataAmbient t)).2).2).2 : Lp VvarpiDual 2 μt) : ℝ → VvarpiDual) r
          inner ℝ (shL continuous_halfMaxwellian (τ₂ / κ) (hq' τ₂)) (ι0_varpi w) -
            inner ℝ (shL continuous_halfMaxwellian (τ₁ / κ) (hq' τ₁)) (ι0_varpi w) +
            ∫ r in Set.Icc τ₁ τ₂, form2 κ (hG0 r) (dq' r) (shL continuous_freq_mul_halfMaxwellian (-r / κ) w) =
            ∫ r in Set.Icc τ₁ τ₂,
              Real.sqrt δ * (κ⁻¹ * inner ℝ (commL (hM' r))
                  (shL continuous_halfMaxwellian (-r / κ) (ι0_varpi w)) +
                κ⁻¹ * dualPairVvarpi (dQRV r) (shL continuous_freq_mul_halfMaxwellian (-r / κ) w))) →
        (∀ τ : Set.Icc (0 : ℝ) t,
          hM' τ.1 = (WithLp.ofLp ((WithLp.ofLp (U d)).1 τ)).1 ∧
          hq' τ.1 = (WithLp.ofLp ((WithLp.ofLp (U d)).1 τ)).2) ∧
        (∀ᵐ r ∂μt,
          dM' r = (WithLp.ofLp (((WithLp.ofLp (U d)).2 : ℝ → DissAmbient) r)).1 ∧
          dq' r = (WithLp.ofLp (((WithLp.ofLp (U d)).2 : ℝ → DissAmbient) r)).2)) := by
  intro μt hG0 hGj
  have hC := concrete_energy_solution_operator_and_uniqueness κ t δ C_T hκ ht hδ hCT S
  refine And.intro hC.1 (ExistsUnique.elim hC.2 fun U hU hUniq => ?_)
  have hWM_U := completed_M_weak_of_U hκ ht htT g hgc hgjc hgb hgjb S U hU.1 hWeakM_reg
  have hWq_U := completed_q_weak_of_U hκ ht htT g hgc hgb S U hU.1 hWeakq_reg
  have hUniq_U := completed_full_class_uniqueness_of_U hG hκ hκ0 ht htT hLions g hgc hgjc hgb hgjb
    U hU.2.1 hU.2.2.2.1 hWM_U hWq_U
  refine ExistsUnique.intro U ?_ (fun U' hU' => hUniq U' ?_)
  · exact And.intro hU.1 (And.intro hU.2.1 (And.intro hU.2.2.1 (And.intro hU.2.2.2.1
      (And.intro hU.2.2.2.2 (And.intro hWM_U (And.intro hWq_U hUniq_U))))))
  · exact And.intro hU'.1 (And.intro hU'.2.1 (And.intro hU'.2.2.1 (And.intro hU'.2.2.2.1
      hU'.2.2.2.2.1)))

end HardSphereFluctuations.Lemma62.Assembly
