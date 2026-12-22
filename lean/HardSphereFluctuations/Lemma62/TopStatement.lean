-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.AdjointEnergyAssembly_Part2
public import HardSphereFluctuations.Lemma62.AdjointSolutionAndVariance
import HardSphereFluctuations.Lemma62.AdjointEnergyAssembly

@[expose] public section

/-!
# The statement of the estimate on the closure of regular data

The statement of `Assembly.lemma_6_2_two_weight_adjoint_energy_and_variance`, repeated for the files that use it.
-/

namespace HardSphereFluctuations.Lemma62.TopStatement

open scoped BigOperators
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Spaces
open HardSphereFluctuations.Lemma62.LionsTools HardSphereFluctuations.Lemma62.Operators
open HardSphereFluctuations.Lemma62.MildSeries HardSphereFluctuations.Lemma62.EnergySpaces
open HardSphereFluctuations.Lemma62.QProjection HardSphereFluctuations.Lemma62.CompletedTools
open HardSphereFluctuations.Lemma62.SolutionAndVariance HardSphereFluctuations.Lemma62.Assembly

theorem lemma_6_2_two_weight_adjoint_energy_and_variance
    {T G C_F : ℝ} (hT : 0 < T) (hG : 0 ≤ G) (hCF : 0 ≤ C_F)
    (hLions : LionsTripleInput) :
    ∃ (δ C_T κ₀ C_br C_emb : ℝ),
      0 < δ ∧ 0 < C_T ∧ 0 < κ₀ ∧ 0 < C_br ∧ 0 < C_emb ∧
      ∀ (κ : ℝ), 0 < κ → κ ≤ κ₀ →
        ∀ (F_κ g_κ : ℝ → Vec3 → Vec3 → ℝ)
          (hBG : IsTheorem41Background T G C_F κ F_κ g_κ),
          ∃ (S_of_t : ∀ t : ℝ, 0 < t → t ≤ T → RegularAdjointSolver κ t δ C_T),
            (∀ (t : ℝ) (ht : 0 < t) (htT : t ≤ T),
              let μt : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) t)
              let S := S_of_t t ht htT
              let hG0 : ∀ τ, GB G (g_κ (clampT t (t - τ))) := fun τ =>
                gb_of_continuous hBG.2.2.2.1 (clampT t (t - τ))
                  (hBG.2.2.2.2.2.2.1
                    (clampT t (t - τ)) ⟨(clampT_mem ht (t - τ)).1, (clampT_mem ht (t - τ)).2.trans htT⟩)
              let hGj : ∀ τ j, GB G (gradX (g_κ (clampT t (t - τ))) j) := fun τ j =>
                gb_of_continuous (g := fun s => gradX (g_κ s) j)
                  (hBG.2.2.2.2.2.1 j)
                  (clampT t (t - τ))
                  (hBG.2.2.2.2.2.2.2
                    (clampT t (t - τ)) ⟨(clampT_mem ht (t - τ)).1, (clampT_mem ht (t - τ)).2.trans htT⟩ j)
              (∀ (u₀ : Hvarpi1) (R : Lp Hvarpi1 2 μt),
                (∀ w : Vvarpi1, ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
                  inner ℝ (S.uH u₀ R τ₂) (ι_varpi w) - inner ℝ (S.uH u₀ R τ₁) (ι_varpi w) +
                    ∫ r in Set.Icc τ₁ τ₂, aW collW_h κ (hG0 r) (hGj r) (-r / κ) (S.uV u₀ R r) w =
                    ∫ r in Set.Icc τ₁ τ₂, f_ϖ1_of_R κ R r w) ∧
                (∀ (uH' : ℝ → Hvarpi1) (uV' : ℝ → Vvarpi1),
                  MemLp uV' 2 μt → ContinuousOn uH' (Set.Icc (0 : ℝ) t) → uH' 0 = u₀ →
                  (∀ᵐ τ ∂μt, ι_varpi (uV' τ) = uH' τ) →
                  (∀ w : Vvarpi1, ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
                    inner ℝ (uH' τ₂) (ι_varpi w) - inner ℝ (uH' τ₁) (ι_varpi w) +
                      ∫ r in Set.Icc τ₁ τ₂, aW collW_h κ (hG0 r) (hGj r) (-r / κ) (uV' r) w =
                      ∫ r in Set.Icc τ₁ τ₂, f_ϖ1_of_R κ R r w) →
                  ∀ τ ∈ Set.Icc (0 : ℝ) t, uH' τ = S.uH u₀ R τ)) ∧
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
                    dq' r = (WithLp.ofLp (((WithLp.ofLp (U d)).2 : ℝ → DissAmbient) r)).2))) ∧
            (∀ s ∈ Set.Icc (0 : ℝ) T, ∀ h : Vec3 → Vec3 → ℝ,
              Measurable (Function.uncurry h) →
              Integrable (fun p : Vec3 × Vec3 =>
                collisionFreq p.2 * halfMaxwellian p.2 * (projOrthXV h p.1 p.2) ^ 2) phM →
              instantBracket κ (F_κ s) h h ≤
                C_br * C_F ^ 2 * (κ ^ 2)⁻¹ * phaseVNormSq halfMaxwellian (projOrthXV h)) ∧
            (∀ {L2Prob : Type} [NormedAddCommGroup L2Prob] [NormedSpace ℝ L2Prob] [CompleteSpace L2Prob]
              (Z_smooth : ℝ → smoothCoreSpanX' δ →ₗ[ℝ] L2Prob),
              (∀ (u₀ : smoothCoreSpanHvarpi1) (x : smoothCoreSpanX' δ),
                embedHvarpi1ToEnergyAmbient δ u₀.1 = (x : EnergyAmbient) →
                ‖Z_smooth 0 x‖ ^ 2 =
                  ∫ p : Vec3 × Vec3,
                    F_κ 0 p.1 p.2 * ((c0 continuous_halfMaxwellian u₀.1 : Vec3 × Vec3 → ℝ) p) ^ 2 ∂phM) →
              (∀ (t : ℝ) (ht : 0 < t) (htT : t ≤ T)
                (u₀ : smoothCoreSpanHvarpi1) (x : smoothCoreSpanX' δ),
                embedHvarpi1ToEnergyAmbient δ u₀.1 = (x : EnergyAmbient) →
                let S := S_of_t t ht htT
                let hH0 : Hvarpi1 := sh1L continuous_halfMaxwellian (-t / κ) (S.uH u₀.1 0 t)
                let hRep : ℝ → Vec3 → Vec3 → ℝ := fun s y v =>
                  (c0 continuous_freq_mul_halfMaxwellian
                    (sh1L continuous_freq_mul_halfMaxwellian (-(t - s) / κ) (S.uV u₀.1 0 (t - s))) :
                    Vec3 × Vec3 → ℝ) (y, v)
                IntegrableOn (fun s => instantBracket κ (F_κ s) (hRep s) (hRep s)) (Set.Icc (0 : ℝ) t) ∧
                ‖Z_smooth t x‖ ^ 2 =
                  (∫ p : Vec3 × Vec3,
                    F_κ 0 p.1 p.2 * ((c0 continuous_halfMaxwellian hH0 : Vec3 × Vec3 → ℝ) p) ^ 2 ∂phM) +
                  ∫ s in Set.Icc (0 : ℝ) t, instantBracket κ (F_κ s) (hRep s) (hRep s)) →
              let C_var : ℝ := C_F * (C_emb * (1 + δ⁻¹)) * max 1 C_T + (C_br * C_F ^ 2) * δ⁻¹ * C_T
              0 ≤ C_var ∧
              ∀ t ∈ Set.Icc (0 : ℝ) T,
                ∃! Z_ext : EnergySpaceX δ →L[ℝ] L2Prob,
                  (∀ x : smoothCoreSpanX' δ, Z_ext x = Z_smooth t x) ∧
                  Continuous (fun x : EnergySpaceX δ => ‖Z_ext x‖ ^ 2) ∧
                  ∀ x : EnergySpaceX δ, ‖Z_ext x‖ ^ 2 ≤ C_var * ‖x‖ ^ 2) :=
  Assembly.lemma_6_2_two_weight_adjoint_energy_and_variance hT hG hCF hLions

end HardSphereFluctuations.Lemma62.TopStatement
