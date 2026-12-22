-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.AdjointEnergyAssembly_CompletedMaps
import Mathlib.Tactic

@[expose] public section

/-!
Completed `M`-weak equation: density extension from the regular data to the whole data space.
-/

namespace HardSphereFluctuations.Lemma62.Assembly

open scoped BigOperators
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Spaces
open HardSphereFluctuations.Lemma62.LionsTools HardSphereFluctuations.Lemma62.Operators
open HardSphereFluctuations.Lemma62.MildSeries HardSphereFluctuations.Lemma62.EnergySpaces
open HardSphereFluctuations.Lemma62.QProjection HardSphereFluctuations.Lemma62.CompletedTools
open HardSphereFluctuations.Lemma62.SolutionAndVariance

/-- The completed `M` equation holds on regular data; everything is stated for plain functions. -/
lemma regular_M_identity
    {G κ t : ℝ} (hκ : 0 < κ) {g : ℝ → Vec3 → Vec3 → ℝ}
    (hG0 : ∀ τ, GB G (g (clampT t (t - τ))))
    (hGj : ∀ τ j, GB G (gradX (g (clampT t (t - τ))) j))
    (uH : ℝ → Hvarpi1) (uV : ℝ → Vvarpi1) (R : ℝ → Hvarpi1)
    (hM : Set.Icc (0 : ℝ) t → HM1) (dM : ℝ → VM1) (dPR : ℝ → HM1) (dQRM : ℝ → VMDual1)
    (hH : ∀ τ : Set.Icc (0 : ℝ) t, hM τ =
      sh1L continuous_unitMaxwellian (-τ.1 / κ) (j_varpi_to_M (uH τ.1)))
    (hV : ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) t)), dM r =
      Q1L niceW_freqM (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) (jV_varpi_to_M (uV r))))
    (hP : ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) t)), dPR r = P1L niceW_M (j_varpi_to_M (R r)))
    (hQ : ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) t)), dQRM r =
      κ • hm1ToVMDual1' (Q1L niceW_M (j_varpi_to_M (R r))))
    (w : VM1) (τ₁ τ₂ : ℝ) (h1 : 0 ≤ τ₁) (h12 : τ₁ ≤ τ₂) (h2 : τ₂ ≤ t)
    (hWeak : inner ℝ (j_varpi_to_M (uH τ₂)) (ι_M w) - inner ℝ (j_varpi_to_M (uH τ₁)) (ι_M w) +
        ∫ r in Set.Icc τ₁ τ₂, aW collW_M κ (hG0 r) (hGj r) (-r / κ) (jV_varpi_to_M (uV r)) w =
        ∫ r in Set.Icc τ₁ τ₂, f_ϖ1_of_R κ R r (mulV1 w)) :
    inner ℝ (sh1L continuous_unitMaxwellian (τ₂ / κ) (hM ⟨τ₂, ⟨h1.trans h12, h2⟩⟩)) (ι_M w) -
      inner ℝ (sh1L continuous_unitMaxwellian (τ₁ / κ) (hM ⟨τ₁, ⟨h1, h12.trans h2⟩⟩)) (ι_M w) +
      ∫ r in Set.Icc τ₁ τ₂, form0 collW_M κ (hG0 r) (hGj r) (dM r)
        (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w) =
      ∫ r in Set.Icc τ₁ τ₂,
        (inner ℝ (dPR r) (sh1L continuous_unitMaxwellian (-r / κ) (ι_M w)) +
          κ⁻¹ * dualPairVM1 (dQRM r) (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w)) := by
  have hsub : Set.Icc τ₁ τ₂ ⊆ Set.Icc (0 : ℝ) t := Set.Icc_subset_Icc h1 h2
  have hcurve : ∀ τ : Set.Icc (0 : ℝ) t,
      inner ℝ (sh1L continuous_unitMaxwellian (τ.1 / κ) (hM τ)) (ι_M w) =
        inner ℝ (j_varpi_to_M (uH τ.1)) (ι_M w) := fun τ => by
    have e1 := sh1L_cancel_neg continuous_unitMaxwellian (τ.1 / κ) (j_varpi_to_M (uH τ.1))
    rw [← neg_div] at e1
    exact congrArg (fun y : HM1 => inner ℝ y (ι_M w))
      ((congrArg (fun y : HM1 => sh1L continuous_unitMaxwellian (τ.1 / κ) y) (hH τ)).trans e1)
  have hA : (∫ r in Set.Icc τ₁ τ₂, form0 collW_M κ (hG0 r) (hGj r) (dM r)
        (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w)) =
      ∫ r in Set.Icc τ₁ τ₂, aW collW_M κ (hG0 r) (hGj r) (-r / κ) (jV_varpi_to_M (uV r)) w :=
    setIntegral_congr_of_ae_superset hsub (hV.mono fun r hr =>
      (congrArg (fun v : VM1 => form0 collW_M κ (hG0 r) (hGj r) v
        (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w)) hr).trans
        (form0_M_regular_pt (hG0 r) (hGj r) r (jV_varpi_to_M (uV r)) w))
  have hS : (∫ r in Set.Icc τ₁ τ₂,
        (inner ℝ (dPR r) (sh1L continuous_unitMaxwellian (-r / κ) (ι_M w)) +
          κ⁻¹ * dualPairVM1 (dQRM r) (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w))) =
      ∫ r in Set.Icc τ₁ τ₂, f_ϖ1_of_R κ R r (mulV1 w) :=
    setIntegral_congr_of_ae_superset hsub (hP.mp (hQ.mono fun r hr2 hr1 =>
      (congrArg₂ (fun (x : HM1) (y : VMDual1) =>
        inner ℝ x (sh1L continuous_unitMaxwellian (-r / κ) (ι_M w)) +
          κ⁻¹ * dualPairVM1 y (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w)) hr1 hr2).trans
        (source_M_regular_pt hκ r (R r) w)))
  exact four_term_eq (hcurve ⟨τ₂, ⟨h1.trans h12, h2⟩⟩) (hcurve ⟨τ₁, ⟨h1, h12.trans h2⟩⟩) hA hS
    hWeak

/-- Density extension of the completed `M` equation for a solution map `U` and a data map `J`. -/
lemma completed_M_weak_of_maps
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (S₀ : Submodule ℝ D) (hDense : Dense (S₀ : Set D))
    {G κ t : ℝ} (hκ : 0 < κ) (ht : 0 < t) {g : ℝ → Vec3 → Vec3 → ℝ}
    (hgc : Continuous (fun p : ℝ × Vec3 × Vec3 => g p.1 p.2.1 p.2.2))
    (hgjc : ∀ j : Fin 3, Continuous (fun p : ℝ × Vec3 × Vec3 => gradX (g p.1) j p.2.1 p.2.2))
    (hG0 : ∀ τ, GB G (g (clampT t (t - τ))))
    (hGj : ∀ τ j, GB G (gradX (g (clampT t (t - τ))) j))
    (U : D →L[ℝ] EnergySolSpace t) (J : D →L[ℝ] DataAmbient t)
    (w : VM1) (τ₁ τ₂ : ℝ) (h1 : 0 ≤ τ₁) (h12 : τ₁ ≤ τ₂) (h2 : τ₂ ≤ t)
    (hOnS : ∀ d ∈ S₀,
      inner ℝ (sh1L continuous_unitMaxwellian (τ₂ / κ)
          (WithLp.ofLp ((WithLp.ofLp (U d)).1 ⟨τ₂, ⟨h1.trans h12, h2⟩⟩)).1) (ι_M w) -
        inner ℝ (sh1L continuous_unitMaxwellian (τ₁ / κ)
          (WithLp.ofLp ((WithLp.ofLp (U d)).1 ⟨τ₁, ⟨h1, h12.trans h2⟩⟩)).1) (ι_M w) +
        ∫ r in Set.Icc τ₁ τ₂, form0 collW_M κ (hG0 r) (hGj r)
          (WithLp.ofLp (((WithLp.ofLp (U d)).2 : ℝ → DissAmbient) r)).1
          (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w) =
        ∫ r in Set.Icc τ₁ τ₂,
          (inner ℝ (((WithLp.ofLp (WithLp.ofLp (J d)).2).1 : ℝ → HM1) r)
              (sh1L continuous_unitMaxwellian (-r / κ) (ι_M w)) +
            κ⁻¹ * dualPairVM1
              (((WithLp.ofLp (WithLp.ofLp (WithLp.ofLp (J d)).2).2).1 : ℝ → VMDual1) r)
              (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w))) :
    ∀ d : D,
      inner ℝ (sh1L continuous_unitMaxwellian (τ₂ / κ)
          (WithLp.ofLp ((WithLp.ofLp (U d)).1 ⟨τ₂, ⟨h1.trans h12, h2⟩⟩)).1) (ι_M w) -
        inner ℝ (sh1L continuous_unitMaxwellian (τ₁ / κ)
          (WithLp.ofLp ((WithLp.ofLp (U d)).1 ⟨τ₁, ⟨h1, h12.trans h2⟩⟩)).1) (ι_M w) +
        ∫ r in Set.Icc τ₁ τ₂, form0 collW_M κ (hG0 r) (hGj r)
          (WithLp.ofLp (((WithLp.ofLp (U d)).2 : ℝ → DissAmbient) r)).1
          (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w) =
        ∫ r in Set.Icc τ₁ τ₂,
          (inner ℝ (((WithLp.ofLp (WithLp.ofLp (J d)).2).1 : ℝ → HM1) r)
              (sh1L continuous_unitMaxwellian (-r / κ) (ι_M w)) +
            κ⁻¹ * dualPairVM1
              (((WithLp.ofLp (WithLp.ofLp (WithLp.ofLp (J d)).2).2).1 : ℝ → VMDual1) r)
              (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w)) := by
  have hsub : Set.Icc τ₁ τ₂ ⊆ Set.Icc (0 : ℝ) t := Set.Icc_subset_Icc h1 h2
  intro d
  have hbd := @bcf_clm_bound ↥(Set.Icc (0 : ℝ) t) D ↥HM1 _ _ _ _ _ _ (solHM U)
  have hF := fun z : D => setIntegral_solDM U z (fun r v => form0 collW_M κ (hG0 r) (hGj r) v
    (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w)) hsub
  have key := completed_weak_M_of_dense S₀ hDense hκ ht hG0 hGj
    (solHM U) hbd.choose hbd.choose_spec (solDM U) (datPR J) (datQRM J) w τ₁ τ₂ h1 h12 h2
    (fun z => integrableOn_form0_M_lp hκ hgc hgjc hG0 hGj (solDM U z) w hsub)
    (fun z => integrableOn_inner_M_lp (datPR J z) w hsub)
    (fun z => integrableOn_dualPair_M_lp (datQRM J z) w hsub)
    (fun z hz => four_term_eq rfl rfl (hF z).symm rfl (hOnS z hz)) d
  exact four_term_eq rfl rfl (hF d) rfl key

lemma completed_M_weak_of_U
    {T G κ t δ C_T : ℝ} (hκ : 0 < κ) (ht : 0 < t) (htT : t ≤ T)
    (g : ℝ → Vec3 → Vec3 → ℝ)
    (hgc : Continuous (fun p : ℝ × Vec3 × Vec3 => g p.1 p.2.1 p.2.2))
    (hgjc : ∀ j : Fin 3, Continuous (fun p : ℝ × Vec3 × Vec3 => gradX (g p.1) j p.2.1 p.2.2))
    (hgb : ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ x v : Vec3, (1 + norm3 v) ^ 4 * |g s x v| ≤ G)
    (hgjb : ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ j : Fin 3, ∀ x v : Vec3,
      (1 + norm3 v) ^ 4 * |gradX (g s) j x v| ≤ G)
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
        ∫ r in Set.Icc τ₁ τ₂, f_ϖ1_of_R κ R r (mulV1 w)) :
    let μt : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) t)
    let hG0 : ∀ τ, GB G (g (clampT t (t - τ))) := fun τ =>
      gb_of_continuous hgc (clampT t (t - τ))
        (hgb (clampT t (t - τ)) ⟨(clampT_mem ht (t - τ)).1, (clampT_mem ht (t - τ)).2.trans htT⟩)
    let hGj : ∀ τ j, GB G (gradX (g (clampT t (t - τ))) j) := fun τ j =>
      gb_of_continuous (g := fun s => gradX (g s) j) (hgjc j) (clampT t (t - τ))
        (hgjb (clampT t (t - τ)) ⟨(clampT_mem ht (t - τ)).1, (clampT_mem ht (t - τ)).2.trans htT⟩ j)
    ∀ (d : AdjointDataSpace κ t δ) (w : VM1) (τ₁ τ₂ : ℝ) (h1 : 0 ≤ τ₁) (h12 : τ₁ ≤ τ₂) (h2 : τ₂ ≤ t),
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
            κ⁻¹ * dualPairVM1 (dQRM r) (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w)) := by
  intro μt hG0 hGj d w τ₁ τ₂ h1 h12 h2
  refine @completed_M_weak_of_maps ↥(AdjointDataSpace κ t δ) _
    (submoduleNormedSpace (AdjointDataSpace κ t δ))
    ((RegularDataSpan κ t δ).comap (AdjointDataSpace κ t δ).subtype)
    (dense_regularData_in_adjointDataSpace κ t δ) G κ t hκ ht g hgc hgjc hG0 hGj
    U (AdjointDataSpace κ t δ).subtypeL w τ₁ τ₂ h1 h12 h2 ?_ d
  rintro ⟨z, hzD⟩ hz
  refine Exists.elim hz fun p hp => ?_
  have hp' : embedRegularData κ t δ (p.1, p.2) = z := hp
  subst hp'
  exact regular_M_identity hκ hG0 hGj (S.uH p.1 p.2) (S.uV p.1 p.2) p.2 _ _ _ _
    (fun τ => congrArg (fun y : EnergyAmbient => (WithLp.ofLp y).1) ((hU1 p.1 p.2).1 τ))
    ((hU1 p.1 p.2).2.mono fun r hr => congrArg (fun y : DissAmbient => (WithLp.ofLp y).1) hr)
    (embedRegularData_src₁_ae κ t δ p.1 p.2) (embedRegularData_src₂_ae κ t δ p.1 p.2)
    w τ₁ τ₂ h1 h12 h2 (hWeakM_reg p.1 p.2 w τ₁ τ₂ h1 h12 h2)

end HardSphereFluctuations.Lemma62.Assembly
