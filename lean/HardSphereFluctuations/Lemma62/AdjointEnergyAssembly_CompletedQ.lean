-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.AdjointEnergyAssembly_CompletedMaps
import Mathlib.Tactic

@[expose] public section

/-!
Completed `q`-weak equation: density extension from the regular data to the whole data space.
-/

namespace HardSphereFluctuations.Lemma62.Assembly

open scoped BigOperators
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Spaces
open HardSphereFluctuations.Lemma62.LionsTools HardSphereFluctuations.Lemma62.Operators
open HardSphereFluctuations.Lemma62.MildSeries HardSphereFluctuations.Lemma62.EnergySpaces
open HardSphereFluctuations.Lemma62.QProjection HardSphereFluctuations.Lemma62.CompletedTools
open HardSphereFluctuations.Lemma62.SolutionAndVariance

private lemma four_term_scaled {s A B C E a b c e : ℝ} (ha : a = s * A) (hb : b = s * B)
    (hc : c = s * C) (he : e = s * E) (h : A - B + C = E) : a - b + c = e := by
  rw [ha, hb, hc, he, ← h]; ring

/-- The completed `q` equation holds on regular data; everything is stated for plain functions. -/
lemma regular_q_identity
    {G κ t δ : ℝ} (hκ : 0 < κ) (ht : 0 < t) {g : ℝ → Vec3 → Vec3 → ℝ}
    (hG0 : ∀ τ, GB G (g (clampT t (t - τ))))
    (uH : ℝ → Hvarpi1) (uV : ℝ → Vvarpi1) (R : ℝ → Hvarpi1)
    (hM : Set.Icc (0 : ℝ) t → HM1) (hq : Set.Icc (0 : ℝ) t → Hvarpi)
    (dq : ℝ → Vvarpi) (dQRV : ℝ → VvarpiDual)
    (hH : ∀ τ : Set.Icc (0 : ℝ) t, hM τ =
      sh1L continuous_unitMaxwellian (-τ.1 / κ) (j_varpi_to_M (uH τ.1)))
    (hHq : ∀ τ : Set.Icc (0 : ℝ) t, hq τ =
      Real.sqrt δ • shL continuous_halfMaxwellian (-τ.1 / κ) (qHTrace κ uH τ.1))
    (hV : ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) t)), dq r =
      Real.sqrt δ • shL continuous_freq_mul_halfMaxwellian (-r / κ) (qVTrace κ uV r))
    (hQ : ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) t)), dQRV r =
      κ • hvarpiToVvarpiDual' (QL niceW_h (c0 continuous_halfMaxwellian (R r))))
    (w : Vvarpi) (τ₁ τ₂ : ℝ) (h1 : 0 ≤ τ₁) (h12 : τ₁ ≤ τ₂) (h2 : τ₂ ≤ t)
    (hWeak : inner ℝ (qHTrace κ uH τ₂) (ι0_varpi w) - inner ℝ (qHTrace κ uH τ₁) (ι0_varpi w) +
        ∫ r in Set.Icc τ₁ τ₂, aP κ (hG0 r) (-r / κ) (qVTrace κ uV r) w =
        ∫ r in Set.Icc τ₁ τ₂, f_q_of_sol_R κ uH R r w) :
    inner ℝ (shL continuous_halfMaxwellian (τ₂ / κ) (hq ⟨τ₂, ⟨h1.trans h12, h2⟩⟩)) (ι0_varpi w) -
      inner ℝ (shL continuous_halfMaxwellian (τ₁ / κ) (hq ⟨τ₁, ⟨h1, h12.trans h2⟩⟩)) (ι0_varpi w) +
      ∫ r in Set.Icc τ₁ τ₂, form2 κ (hG0 r) (dq r) (shL continuous_freq_mul_halfMaxwellian (-r / κ) w) =
      ∫ r in Set.Icc τ₁ τ₂,
        Real.sqrt δ * (κ⁻¹ * inner ℝ (commL (hM ⟨clampT t r, clampT_mem ht r⟩))
            (shL continuous_halfMaxwellian (-r / κ) (ι0_varpi w)) +
          κ⁻¹ * dualPairVvarpi (dQRV r) (shL continuous_freq_mul_halfMaxwellian (-r / κ) w)) := by
  have hsub : Set.Icc τ₁ τ₂ ⊆ Set.Icc (0 : ℝ) t := Set.Icc_subset_Icc h1 h2
  have hcurve : ∀ τ : Set.Icc (0 : ℝ) t,
      inner ℝ (shL continuous_halfMaxwellian (τ.1 / κ) (hq τ)) (ι0_varpi w) =
        Real.sqrt δ * inner ℝ (qHTrace κ uH τ.1) (ι0_varpi w) := fun τ => by
    have e1 := shL_cancel_neg continuous_halfMaxwellian (τ.1 / κ) (qHTrace κ uH τ.1)
    rw [← neg_div] at e1
    have e2 := ((shL continuous_halfMaxwellian (τ.1 / κ)).map_smul (Real.sqrt δ)
      (shL continuous_halfMaxwellian (-τ.1 / κ) (qHTrace κ uH τ.1))).trans
      (congrArg (fun y : Hvarpi => Real.sqrt δ • y) e1)
    exact (congrArg (fun y : Hvarpi => inner ℝ y (ι0_varpi w))
      ((congrArg (fun y : Hvarpi => shL continuous_halfMaxwellian (τ.1 / κ) y) (hHq τ)).trans e2)).trans
      (real_inner_smul_left _ _ _)
  have hA : (∫ r in Set.Icc τ₁ τ₂, form2 κ (hG0 r) (dq r)
        (shL continuous_freq_mul_halfMaxwellian (-r / κ) w)) =
      Real.sqrt δ * ∫ r in Set.Icc τ₁ τ₂, aP κ (hG0 r) (-r / κ) (qVTrace κ uV r) w :=
    (setIntegral_congr_of_ae_superset hsub (hV.mono fun r hr =>
      (congrArg (fun v : Vvarpi => form2 κ (hG0 r) v
        (shL continuous_freq_mul_halfMaxwellian (-r / κ) w)) hr).trans
        (form2_q_regular_pt (hG0 r) (Real.sqrt δ) r (qVTrace κ uV r) w))).trans
      (integral_const_mul _ _)
  have hS : (∫ r in Set.Icc τ₁ τ₂,
        Real.sqrt δ * (κ⁻¹ * inner ℝ (commL (hM ⟨clampT t r, clampT_mem ht r⟩))
            (shL continuous_halfMaxwellian (-r / κ) (ι0_varpi w)) +
          κ⁻¹ * dualPairVvarpi (dQRV r) (shL continuous_freq_mul_halfMaxwellian (-r / κ) w))) =
      Real.sqrt δ * ∫ r in Set.Icc τ₁ τ₂, f_q_of_sol_R κ uH R r w :=
    (setIntegral_congr_of_ae_superset hsub ((ae_restrict_mem measurableSet_Icc).mp
      (hQ.mono fun r hr2 hr => (congrArg₂ (fun (x : HM1) (y : VvarpiDual) =>
        Real.sqrt δ * (κ⁻¹ * inner ℝ (commL x)
            (shL continuous_halfMaxwellian (-r / κ) (ι0_varpi w)) +
          κ⁻¹ * dualPairVvarpi y (shL continuous_freq_mul_halfMaxwellian (-r / κ) w)))
        ((hH ⟨clampT t r, clampT_mem ht r⟩).trans
          (congrArg (fun s : ℝ => sh1L continuous_unitMaxwellian (-s / κ) (j_varpi_to_M (uH s)))
            (clampT_eq_self hr))) hr2).trans (source_q_regular_pt hκ δ uH R r w)))).trans
      (integral_const_mul _ _)
  exact four_term_scaled (hcurve ⟨τ₂, ⟨h1.trans h12, h2⟩⟩) (hcurve ⟨τ₁, ⟨h1, h12.trans h2⟩⟩) hA hS
    hWeak

/-- Density extension of the completed `q` equation for a solution map `U` and a data map `J`. -/
lemma completed_q_weak_of_maps
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (S₀ : Submodule ℝ D) (hDense : Dense (S₀ : Set D))
    {G κ t δ : ℝ} (hκ : 0 < κ) (ht : 0 < t) {g : ℝ → Vec3 → Vec3 → ℝ}
    (hgc : Continuous (fun p : ℝ × Vec3 × Vec3 => g p.1 p.2.1 p.2.2))
    (hG0 : ∀ τ, GB G (g (clampT t (t - τ))))
    (U : D →L[ℝ] EnergySolSpace t) (J : D →L[ℝ] DataAmbient t)
    (w : Vvarpi) (τ₁ τ₂ : ℝ) (h1 : 0 ≤ τ₁) (h12 : τ₁ ≤ τ₂) (h2 : τ₂ ≤ t)
    (hOnS : ∀ d ∈ S₀,
      inner ℝ (shL continuous_halfMaxwellian (τ₂ / κ)
          (WithLp.ofLp ((WithLp.ofLp (U d)).1 ⟨τ₂, ⟨h1.trans h12, h2⟩⟩)).2) (ι0_varpi w) -
        inner ℝ (shL continuous_halfMaxwellian (τ₁ / κ)
          (WithLp.ofLp ((WithLp.ofLp (U d)).1 ⟨τ₁, ⟨h1, h12.trans h2⟩⟩)).2) (ι0_varpi w) +
        ∫ r in Set.Icc τ₁ τ₂, form2 κ (hG0 r)
          (WithLp.ofLp (((WithLp.ofLp (U d)).2 : ℝ → DissAmbient) r)).2
          (shL continuous_freq_mul_halfMaxwellian (-r / κ) w) =
        ∫ r in Set.Icc τ₁ τ₂,
          Real.sqrt δ * (κ⁻¹ * inner ℝ
              (commL (WithLp.ofLp ((WithLp.ofLp (U d)).1 ⟨clampT t r, clampT_mem ht r⟩)).1)
              (shL continuous_halfMaxwellian (-r / κ) (ι0_varpi w)) +
            κ⁻¹ * dualPairVvarpi
              (((WithLp.ofLp (WithLp.ofLp (WithLp.ofLp (J d)).2).2).2 : ℝ → VvarpiDual) r)
              (shL continuous_freq_mul_halfMaxwellian (-r / κ) w))) :
    ∀ d : D,
      inner ℝ (shL continuous_halfMaxwellian (τ₂ / κ)
          (WithLp.ofLp ((WithLp.ofLp (U d)).1 ⟨τ₂, ⟨h1.trans h12, h2⟩⟩)).2) (ι0_varpi w) -
        inner ℝ (shL continuous_halfMaxwellian (τ₁ / κ)
          (WithLp.ofLp ((WithLp.ofLp (U d)).1 ⟨τ₁, ⟨h1, h12.trans h2⟩⟩)).2) (ι0_varpi w) +
        ∫ r in Set.Icc τ₁ τ₂, form2 κ (hG0 r)
          (WithLp.ofLp (((WithLp.ofLp (U d)).2 : ℝ → DissAmbient) r)).2
          (shL continuous_freq_mul_halfMaxwellian (-r / κ) w) =
        ∫ r in Set.Icc τ₁ τ₂,
          Real.sqrt δ * (κ⁻¹ * inner ℝ
              (commL (WithLp.ofLp ((WithLp.ofLp (U d)).1 ⟨clampT t r, clampT_mem ht r⟩)).1)
              (shL continuous_halfMaxwellian (-r / κ) (ι0_varpi w)) +
            κ⁻¹ * dualPairVvarpi
              (((WithLp.ofLp (WithLp.ofLp (WithLp.ofLp (J d)).2).2).2 : ℝ → VvarpiDual) r)
              (shL continuous_freq_mul_halfMaxwellian (-r / κ) w)) := by
  have hsub : Set.Icc τ₁ τ₂ ⊆ Set.Icc (0 : ℝ) t := Set.Icc_subset_Icc h1 h2
  intro d
  have hF := fun z : D => setIntegral_solDq U z (fun r v => form2 κ (hG0 r) v
    (shL continuous_freq_mul_halfMaxwellian (-r / κ) w)) hsub
  have key := completed_weak_q_of_dense S₀ hDense (δ := δ) hκ ht hG0
    (solHM U) (solHq U) (solDq U) (datQRV J) w τ₁ τ₂ h1 h12 h2
    (fun z => integrableOn_form2_q_lp hκ hgc hG0 (solDq U z) w hsub)
    (fun z => integrableOn_comm_q_bcf ht (solHM U z) w)
    (fun z => integrableOn_dualPair_q_lp (datQRV J z) w hsub)
    (fun z hz => four_term_eq rfl rfl (hF z).symm rfl (hOnS z hz)) d
  exact four_term_eq rfl rfl (hF d) rfl key

lemma completed_q_weak_of_U
    {T G κ t δ C_T : ℝ} (hκ : 0 < κ) (ht : 0 < t) (htT : t ≤ T)
    (g : ℝ → Vec3 → Vec3 → ℝ)
    (hgc : Continuous (fun p : ℝ × Vec3 × Vec3 => g p.1 p.2.1 p.2.2))
    (hgb : ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ x v : Vec3, (1 + norm3 v) ^ 4 * |g s x v| ≤ G)
    (S : RegularAdjointSolver κ t δ C_T)
    (U : AdjointDataSpace κ t δ →L[ℝ] EnergySolSpace t)
    (hU1 : ∀ (u₀ : Hvarpi1) (R : Lp Hvarpi1 2 (volume.restrict (Set.Icc (0 : ℝ) t))),
      let d : AdjointDataSpace κ t δ :=
        ⟨embedRegularData κ t δ (u₀, R), Submodule.le_topologicalClosure _ ⟨(u₀, R), rfl⟩⟩
      (∀ τ : Set.Icc (0 : ℝ) t,
        (WithLp.ofLp (U d)).1 τ =
          WithLp.toLp 2
            (sh1L continuous_unitMaxwellian (-τ.1 / κ) (j_varpi_to_M (S.uH u₀ R τ.1)),
             Real.sqrt δ • shL continuous_halfMaxwellian (-τ.1 / κ)
               (qHTrace κ (S.uH u₀ R) τ.1))) ∧
      (∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) t)),
        ((WithLp.ofLp (U d)).2 : ℝ → DissAmbient) r =
          WithLp.toLp 2
            (Q1L niceW_freqM (sh1L continuous_freq_mul_unitMaxwellian (-r / κ)
              (jV_varpi_to_M (S.uV u₀ R r))),
             Real.sqrt δ • shL continuous_freq_mul_halfMaxwellian (-r / κ)
               (qVTrace κ (S.uV u₀ R) r))))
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
    ∀ (d : AdjointDataSpace κ t δ) (w : Vvarpi) (τ₁ τ₂ : ℝ) (h1 : 0 ≤ τ₁) (h12 : τ₁ ≤ τ₂) (h2 : τ₂ ≤ t),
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
            κ⁻¹ * dualPairVvarpi (dQRV r) (shL continuous_freq_mul_halfMaxwellian (-r / κ) w)) := by
  intro μt hG0 d w τ₁ τ₂ h1 h12 h2
  refine @completed_q_weak_of_maps ↥(AdjointDataSpace κ t δ) _
    (submoduleNormedSpace (AdjointDataSpace κ t δ))
    ((RegularDataSpan κ t δ).comap (AdjointDataSpace κ t δ).subtype)
    (dense_regularData_in_adjointDataSpace κ t δ) G κ t δ hκ ht g hgc hG0
    U (AdjointDataSpace κ t δ).subtypeL w τ₁ τ₂ h1 h12 h2 ?_ d
  rintro ⟨z, hzD⟩ hz
  refine Exists.elim hz fun p hp => ?_
  have hp' : embedRegularData κ t δ (p.1, p.2) = z := hp
  subst hp'
  exact regular_q_identity hκ ht hG0 (S.uH p.1 p.2) (S.uV p.1 p.2) p.2 _ _ _ _
    (fun τ => congrArg (fun y : EnergyAmbient => (WithLp.ofLp y).1) ((hU1 p.1 p.2).1 τ))
    (fun τ => congrArg (fun y : EnergyAmbient => (WithLp.ofLp y).2) ((hU1 p.1 p.2).1 τ))
    ((hU1 p.1 p.2).2.mono fun r hr => congrArg (fun y : DissAmbient => (WithLp.ofLp y).2) hr)
    (embedRegularData_src₃_ae κ t δ p.1 p.2)
    w τ₁ τ₂ h1 h12 h2 (hWeakq_reg p.1 p.2 w τ₁ τ₂ h1 h12 h2)

end HardSphereFluctuations.Lemma62.Assembly
