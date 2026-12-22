-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.AdjointEnergyAssembly_Completed
import Mathlib.Tactic

@[expose] public section

/-!
The estimate of Lemma 6.2 for data in the closure of the regular data, with the bounds (6.8) and (6.9).
`LionsTripleInput` is Lions' classical existence theorem for coercive forms in a Hilbert triple and is a
hypothesis here.
-/

namespace HardSphereFluctuations.Lemma62.Assembly

open scoped BigOperators
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Spaces
open HardSphereFluctuations.Lemma62.LionsTools HardSphereFluctuations.Lemma62.Operators
open HardSphereFluctuations.Lemma62.MildSeries HardSphereFluctuations.Lemma62.EnergySpaces
open HardSphereFluctuations.Lemma62.QProjection HardSphereFluctuations.Lemma62.CompletedTools
open HardSphereFluctuations.Lemma62.SolutionAndVariance

/-- A solver for every admissible time gives one family of solvers with the same property. -/
private lemma exists_solver_family {T : ℝ} {α : ℝ → Type} {P : ∀ t : ℝ, 0 < t → t ≤ T → α t → Prop}
    (h : ∀ (t : ℝ) (ht : 0 < t) (htT : t ≤ T), ∃ s : α t, P t ht htT s) :
    ∃ f : ∀ t : ℝ, 0 < t → t ≤ T → α t,
      ∀ (t : ℝ) (ht : 0 < t) (htT : t ≤ T), P t ht htT (f t ht htT) :=
  ⟨fun t ht htT => (h t ht htT).choose, fun t ht htT => (h t ht htT).choose_spec⟩

/-- The Gronwall closure with the constants of the concrete forms. -/
private lemma exists_gronwall_constants {T G : ℝ} (hT : 0 < T) (hG : 0 ≤ G) :
    ∃ δ C_T κ_e : ℝ, 0 < δ ∧ 0 < C_T ∧ 0 < κ_e ∧
      ∀ (κ t : ℝ), 0 < κ → κ ≤ κ_e → 0 < t → t ≤ T → TwoWeightGronwallHyp G κ t δ C_T :=
  H2.two_weight_integral_gronwall_closure
    T bM (Ch * (Classical.choose collisionFreq_lower_bound)⁻¹)
    (2 * (7 * (Cb * G) * (1 + Cp))) C_p2_exact (2 * (Cb * G * Cs))
    hT bM_pos
    (mul_nonneg Ch_pos.le (inv_nonneg.mpr (Classical.choose_spec collisionFreq_lower_bound).1.le))
    (mul_nonneg zero_le_two (mul_nonneg (mul_nonneg (Nat.ofNat_nonneg 7) (mul_nonneg Cb_nn hG))
      (add_nonneg zero_le_one Cp_nn)))
    (by unfold C_p2_exact; positivity)
    (mul_nonneg zero_le_two (mul_nonneg (mul_nonneg Cb_nn hG) Cs_nn))

/-- The estimate of Lemma 6.2 for data in the closure of the regular data.

Hypotheses: Lions' theorem for coercive forms in a Hilbert triple (`LionsTripleInput`), and a background `(F_κ, g_κ)`
with the bounds in `IsTheorem41Background T G C_F κ F_κ g_κ`. There are positive constants `δ, C_T, κ₀, C_br, C_emb`,
chosen after `T, G, C_F` only, such that for every `0 < κ ≤ κ₀`:
- For every `0 < t ≤ T` there is a solver `S` for regular data `(u₀, R)`. Its solutions satisfy the weak equation in
  `(V_ϖ^1, H_ϖ^1)` and are unique. It extends uniquely to a continuous linear map
  `U : AdjointDataSpace κ t δ →L[ℝ] EnergySolSpace t` with `(U d).1 0 = d.1`, the graph identities and the bound (6.8)
  with constant `2 * C_T`. `U d` solves the `M` equation and the `q` equation and is the only solution in the energy
  class.
- The instantaneous bracket satisfies the bound (6.9a).
- Let `Z_smooth t` be linear maps on the smooth core whose variance is given by the covariance formula of
  Proposition 5.1 along the solutions with `R = 0`. This formula is a hypothesis. Then `Z_smooth t` extends uniquely to
  a continuous linear map on `EnergySpaceX δ` with the variance bound (6.9b).

The convergence of the mild series is the separate theorem `mild_series_L2_partial_sum_convergence`. -/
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
                  ∀ x : EnergySpaceX δ, ‖Z_ext x‖ ^ 2 ≤ C_var * ‖x‖ ^ 2) := by
  refine Exists.elim (exists_gronwall_constants hT hG) fun δ hδ' => Exists.elim hδ' fun C_T hCT' =>
    Exists.elim hCT' fun κ_e hAll => ?_
  refine Exists.elim H1.instantaneous_bracket_Vvarpi_bound fun C_br hBr' => ?_
  refine Exists.elim hvarpi_norm_sq_le_two_weight_energy_ambient fun C_emb hEmb' => ?_
  have hδ := hAll.1
  have hCT := hAll.2.1
  have hκe := hAll.2.2.1
  have hGronAll := hAll.2.2.2
  have hCbr := hBr'.1
  have hBrAll := hBr'.2
  have hCemb := hEmb'.1
  have hEmbAll := hEmb'.2
  refine Exists.intro δ (Exists.intro C_T (Exists.intro (min (lemma62_kappa0 G) κ_e)
    (Exists.intro C_br (Exists.intro C_emb (And.intro hδ (And.intro hCT (And.intro
      (lt_min (lemma62_kappa0_pos hG) hκe) (And.intro hCbr (And.intro hCemb ?_)))))))))
  intro κ hκ hκ0 F_κ g_κ hBG
  have hκ_kap0 : κ ≤ lemma62_kappa0 G := hκ0.trans (min_le_left _ _)
  have hκ_e : κ ≤ κ_e := hκ0.trans (min_le_right _ _)
  have hFmeas := hBG.2.1
  have hFbd := hBG.2.2.1
  have hgc := hBG.2.2.2.1
  have hgcd := hBG.2.2.2.2.1
  have hgjc := hBG.2.2.2.2.2.1
  have hgb := hBG.2.2.2.2.2.2.1
  have hgjb := hBG.2.2.2.2.2.2.2
  have hSol : ∀ (t : ℝ) (ht : 0 < t) (htT : t ≤ T),
      let μt : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) t)
      let hG0 : ∀ τ, GB G (g_κ (clampT t (t - τ))) := fun τ =>
        gb_of_continuous hgc (clampT t (t - τ))
          (hgb (clampT t (t - τ)) ⟨(clampT_mem ht (t - τ)).1, (clampT_mem ht (t - τ)).2.trans htT⟩)
      let hGj : ∀ τ j, GB G (gradX (g_κ (clampT t (t - τ))) j) := fun τ j =>
        gb_of_continuous (g := fun s => gradX (g_κ s) j) (hgjc j) (clampT t (t - τ))
          (hgjb (clampT t (t - τ)) ⟨(clampT_mem ht (t - τ)).1, (clampT_mem ht (t - τ)).2.trans htT⟩ j)
      ∃ S : RegularAdjointSolver κ t δ C_T,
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
            ∀ τ ∈ Set.Icc (0 : ℝ) t, uH' τ = S.uH u₀ R τ) ∧
          (∀ w : VM1, ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
            inner ℝ (j_varpi_to_M (S.uH u₀ R τ₂)) (ι_M w) -
              inner ℝ (j_varpi_to_M (S.uH u₀ R τ₁)) (ι_M w) +
              ∫ r in Set.Icc τ₁ τ₂, aW collW_M κ (hG0 r) (hGj r) (-r / κ) (jV_varpi_to_M (S.uV u₀ R r)) w =
              ∫ r in Set.Icc τ₁ τ₂, f_ϖ1_of_R κ R r (mulV1 w)) ∧
          (∀ w : Vvarpi, ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
            inner ℝ (qHTrace κ (S.uH u₀ R) τ₂) (ι0_varpi w) -
              inner ℝ (qHTrace κ (S.uH u₀ R) τ₁) (ι0_varpi w) +
              ∫ r in Set.Icc τ₁ τ₂, aP κ (hG0 r) (-r / κ) (qVTrace κ (S.uV u₀ R) r) w =
              ∫ r in Set.Icc τ₁ τ₂, f_q_of_sol_R κ (S.uH u₀ R) R r w)) :=
    fun t ht htT => build_regular_adjoint_solver hG hκ hκ_kap0 ht htT
      (hGronAll κ t hκ hκ_e ht htT) hLions g_κ hgc hgcd hgjc hgb hgjb
  have hBr : ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ h : Vec3 → Vec3 → ℝ,
      Measurable (Function.uncurry h) →
      Integrable (fun p : Vec3 × Vec3 =>
        collisionFreq p.2 * halfMaxwellian p.2 * (projOrthXV h p.1 p.2) ^ 2) phM →
      instantBracket κ (F_κ s) h h ≤
        C_br * C_F ^ 2 * (κ ^ 2)⁻¹ * phaseVNormSq halfMaxwellian (projOrthXV h) :=
    fun s hs h hm hI => hBrAll κ C_F hκ hCF (F_κ s) h (hFmeas s hs) hm (hFbd s hs) hI
  refine Exists.elim (exists_solver_family hSol) fun S_of_t hSspec => ?_
  refine Exists.intro S_of_t (And.intro (fun t ht htT => ?_) (And.intro hBr ?_))
  · refine And.intro (fun u₀ R => And.intro (hSspec t ht htT u₀ R).1 (hSspec t ht htT u₀ R).2.1) ?_
    exact lemma_6_2_completed_energy_operator_and_uniqueness
      hG hκ hκ_kap0 ht htT hδ hCT hLions g_κ hgc hgjc hgb hgjb (S_of_t t ht htT)
      (fun u₀ R => (hSspec t ht htT u₀ R).2.2.1)
      (fun u₀ R => (hSspec t ht htT u₀ R).2.2.2)
  · intro L2Prob _ _ _ Z_smooth hZ0 hZcov
    exact field_variance_extension_from_actual_solution T κ δ C_F C_br C_emb C_T
      hT hκ hδ hCF hCbr hCemb hCT (hEmbAll δ hδ) F_κ
      (hFmeas 0 ⟨le_rfl, hT.le⟩) (hFbd 0 ⟨le_rfl, hT.le⟩) hBr S_of_t Z_smooth hZ0 hZcov

end HardSphereFluctuations.Lemma62.Assembly