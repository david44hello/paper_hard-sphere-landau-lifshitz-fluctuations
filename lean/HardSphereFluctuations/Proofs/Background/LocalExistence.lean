-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Background.CollisionBounds
public import HardSphereFluctuations.Proofs.Background.LocalExistence.DuhamelPath
import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section

/-!
# Duhamel's formula, local existence and continuation in `Y`
-/

namespace HardSphereFluctuations.Proofs.Background

open scoped BigOperators ZeroAtInfty
open MeasureTheory Set

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

namespace LocalExistenceAux

omit [CompleteSpace H] in
/-- Duhamel's formula uses the source on `[0, T]` only. -/
lemma duhamel_congr_source {A : SpaceAlgebra H} {κ T : ℝ} {G₀ : VelY H} {S S' : ℝ → Vec3 → H}
    {G : ℝ → VelY H} (h : IsDuhamel A κ T G₀ S G) (hS : ∀ r ∈ Icc 0 T, ∀ v, S r v = S' r v) :
    IsDuhamel A κ T G₀ S' G := by
  intro t ht v
  rw [h t ht v]
  congr 1
  refine intervalIntegral.integral_congr fun r hr => ?_
  rw [uIcc_of_le ht.1] at hr
  rw [hS r ⟨hr.1, hr.2.trans ht.2⟩ v]

omit [CompleteSpace H] in
/-- Duhamel's formula uses the path on `[0, T]` only. -/
lemma duhamel_congr_path {A : SpaceAlgebra H} {κ T : ℝ} {G₀ : VelY H} {S : ℝ → Vec3 → H}
    {G G' : ℝ → VelY H} (h : IsDuhamel A κ T G₀ S G) (hG : ∀ t ∈ Icc 0 T, G' t = G t) :
    IsDuhamel A κ T G₀ S G' := by
  intro t ht v
  rw [hG t ht]
  exact h t ht v

end LocalExistenceAux

/-- The damped formula with a source `λ N₁ + N₂`, where `N₁` and `N₂` are continuous paths in `Y`, defines a
continuous path in `Y`. The source `λ N₁` costs `κ² sup ‖N₁‖` and the source `N₂` costs `t sup ‖N₂‖`. -/
theorem duhamel_path (A : SpaceAlgebra H) {κ T : ℝ} (hκ : 0 < κ) (hT : 0 ≤ T) (G₀ : VelY H)
    {N₁ N₂ : ℝ → VelY H} (h₁ : ContinuousOn N₁ (Icc 0 T)) (h₂ : ContinuousOn N₂ (Icc 0 T)) :
    ∃ G : ℝ → VelY H, ContinuousOn G (Icc 0 T) ∧
      IsDuhamel A κ T G₀ (fun r v => collisionFreq v • velFn (N₁ r) v + velFn (N₂ r) v) G ∧
      ∀ t ∈ Icc 0 T, ∀ B₁ B₂ : ℝ, (∀ r ∈ Icc 0 t, ‖N₁ r‖ ≤ B₁) → (∀ r ∈ Icc 0 t, ‖N₂ r‖ ≤ B₂) →
        ‖G t‖ ≤ ‖G₀‖ + κ ^ 2 * B₁ + t * B₂ := by
  have hext : ∀ {N : ℝ → VelY H}, ContinuousOn N (Icc 0 T) →
      Continuous (IccExtend hT ((Icc 0 T).domRestrict N)) ∧
        ∀ r ∈ Icc 0 T, IccExtend hT ((Icc 0 T).domRestrict N) r = N r := fun hN =>
    ⟨(continuousOn_iff_continuous_domRestrict.mp hN).Icc_extend', fun r hr => by
      rw [IccExtend_of_mem hT _ hr, domRestrict_apply]⟩
  obtain ⟨hc₁, he₁⟩ := hext h₁
  obtain ⟨hc₂, he₂⟩ := hext h₂
  obtain ⟨G, hG, hD, hb⟩ := LocalExistenceAux.duhamel_path_of_continuous A hκ hT G₀ hc₁ hc₂
  refine ⟨G, hG, LocalExistenceAux.duhamel_congr_source hD fun r hr v => ?_, fun t ht B₁ B₂ hB₁ hB₂ => ?_⟩
  · simp only [he₁ r hr, he₂ r hr]
  · refine hb t ht B₁ B₂ (fun r hr => ?_) fun r hr => ?_
    · rw [he₁ r ⟨hr.1, hr.2.trans ht.2⟩]; exact hB₁ r hr
    · rw [he₂ r ⟨hr.1, hr.2.trans ht.2⟩]; exact hB₂ r hr

omit [CompleteSpace H] in
/-- Duhamel's formula determines the path. -/
theorem duhamel_unique (A : SpaceAlgebra H) {κ T : ℝ} {G₀ : VelY H} {S : ℝ → Vec3 → H}
    {G G' : ℝ → VelY H} (h : IsDuhamel A κ T G₀ S G) (h' : IsDuhamel A κ T G₀ S G') :
    ∀ t ∈ Icc 0 T, G t = G' t := by
  exact fun t ht => velFn_ext fun v => (h t ht v).trans (h' t ht v).symm

/-- The difference of two paths given by Duhamel's formula, for sources that are continuous in time. -/
theorem IsDuhamel.sub {A : SpaceAlgebra H} {κ T : ℝ} {G₀ G₀' : VelY H} {S S' : ℝ → Vec3 → H}
    {G G' : ℝ → VelY H} (h : IsDuhamel A κ T G₀ S G) (h' : IsDuhamel A κ T G₀' S' G')
    (hS : ∀ v, ContinuousOn (fun r => S r v) (Icc 0 T)) (hS' : ∀ v, ContinuousOn (fun r => S' r v) (Icc 0 T)) :
    IsDuhamel A κ T (G₀ - G₀') (fun r v => S r v - S' r v) (fun r => G r - G' r) := by
  intro t ht v
  have hint : ∀ {W : ℝ → Vec3 → H}, ContinuousOn (fun r => W r v) (Icc 0 T) →
      IntervalIntegrable (fun r => Real.exp (-(collisionFreq v * (t - r) / κ ^ 2)) •
        A.shift (((t - r) / κ) • v) (W r v)) volume 0 t := fun hW => by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ht.1]
    refine ContinuousOn.smul (by fun_prop) ?_
    have hy : ContinuousOn (fun r : ℝ => ((t - r) / κ) • v) (Icc 0 t) := by fun_prop
    exact (continuous_shift_uncurry A).comp_continuousOn
      ((hW.mono (Icc_subset_Icc_right ht.2)).prodMk hy)
  rw [velFn_sub, h t ht v, h' t ht v, velFn_sub, map_sub, smul_sub]
  simp only [map_sub, smul_sub]
  rw [intervalIntegral.integral_sub (hint (hS v)) (hint (hS' v))]
  abel

/-- The source of the perturbation equation is continuous in time along a continuous path in `Y`. -/
theorem continuousOn_collisionSource (A : SpaceAlgebra H) (κ : ℝ) {s : Set ℝ} {G : ℝ → VelY H}
    (hG : ContinuousOn G s) (v : Vec3) : ContinuousOn (fun r => collisionSource A κ (G r) v) s := by
  obtain ⟨K, hK, _⟩ := kernelOp_on_Y (H := H)
  obtain ⟨B, hB⟩ := gammaOp_on_Y A
  simp only [collisionSource, ← hK, hB]
  exact ((continuousOn_velFn (K.continuous.comp_continuousOn hG) v).const_smul _).add
    (((continuousOn_velFn ((B.continuous.comp_continuousOn hG).clm_apply hG) v).const_smul _).const_smul _)

/-- The sup bound for any path given by Duhamel's formula with a source `λ N`. -/
theorem duhamel_norm_le (A : SpaceAlgebra H) {κ T : ℝ} (hκ : 0 < κ) {G₀ : VelY H}
    {N G : ℝ → VelY H}
    (h : IsDuhamel A κ T G₀ (fun r v => collisionFreq v • velFn (N r) v) G)
    {t B : ℝ} (ht : t ∈ Icc 0 T) (hB : ∀ r ∈ Icc 0 t, ‖N r‖ ≤ B) : ‖G t‖ ≤ ‖G₀‖ + κ ^ 2 * B := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, ht.1⟩)
  refine (VelY.norm_le (by positivity)).mpr fun v => ?_
  have hw : 0 < weightM v ^ 4 := pow_pos (weightM_pos v) 4
  have hN : ∀ r ∈ Icc 0 t, ‖collisionFreq v • velFn (N r) v‖ ≤
      collisionFreq v * ((weightM v ^ 4)⁻¹ * B) + 0 := by
    intro r hr
    rw [norm_smul, Real.norm_of_nonneg (collisionFreq_pos v).le, add_zero]
    refine mul_le_mul_of_nonneg_left ?_ (collisionFreq_pos v).le
    rw [inv_mul_eq_div, le_div_iff₀ hw, mul_comm]
    exact (weight_mul_norm_velFn_le _ v).trans (hB r hr)
  have hb := LocalExistenceAux.norm_duhamel_le A hκ ht.1 v (velFn G₀ v)
    (by positivity : 0 ≤ (weightM v ^ 4)⁻¹ * B) le_rfl hN
  rw [← h t ht v] at hb
  have h1 := mul_le_mul_of_nonneg_left hb hw.le
  have h2 := weight_mul_norm_velFn_le G₀ v
  have h3 : ‖G t v‖ = weightM v ^ 4 * ‖velFn (G t) v‖ := by
    have h := congrArg norm (weight_smul_velFn (G t) v)
    rw [norm_smul, Real.norm_of_nonneg hw.le] at h
    exact h.symm
  have h4 : weightM v ^ 4 * (κ ^ 2 * ((weightM v ^ 4)⁻¹ * B)) = κ ^ 2 * B := by
    rw [mul_left_comm, mul_inv_cancel_left₀ hw.ne']
  rw [h3]
  linarith

namespace LocalExistenceAux

/-- The difference of two paths with the same datum. -/
lemma norm_duhamel_sub_le (A : SpaceAlgebra H) {κ T : ℝ} (hκ : 0 < κ) (hT : 0 ≤ T) {G₀ : VelY H}
    {N₁ N₂ N₁' N₂' G G' : ℝ → VelY H} (h₁ : ContinuousOn N₁ (Icc 0 T)) (h₂ : ContinuousOn N₂ (Icc 0 T))
    (h₁' : ContinuousOn N₁' (Icc 0 T)) (h₂' : ContinuousOn N₂' (Icc 0 T))
    (h : IsDuhamel A κ T G₀ (fun r v => collisionFreq v • velFn (N₁ r) v + velFn (N₂ r) v) G)
    (h' : IsDuhamel A κ T G₀ (fun r v => collisionFreq v • velFn (N₁' r) v + velFn (N₂' r) v) G')
    {t B₁ B₂ : ℝ} (ht : t ∈ Icc 0 T) (hB₁ : ∀ r ∈ Icc 0 t, ‖N₁ r - N₁' r‖ ≤ B₁)
    (hB₂ : ∀ r ∈ Icc 0 t, ‖N₂ r - N₂' r‖ ≤ B₂) : ‖G t - G' t‖ ≤ κ ^ 2 * B₁ + t * B₂ := by
  have hc : ∀ {P Q : ℝ → VelY H}, ContinuousOn P (Icc 0 T) → ContinuousOn Q (Icc 0 T) → ∀ v : Vec3,
      ContinuousOn (fun r => collisionFreq v • velFn (P r) v + velFn (Q r) v) (Icc 0 T) :=
    fun hP hQ v => ((continuousOn_velFn hP v).const_smul _).add (continuousOn_velFn hQ v)
  have hsub := h.sub h' (hc h₁ h₂) (hc h₁' h₂')
  obtain ⟨W, _, hW, hWb⟩ := duhamel_path A hκ hT (G₀ - G₀) (h₁.sub h₁') (h₂.sub h₂')
  have hsub' := duhamel_congr_source hsub (S' := fun r v => collisionFreq v • velFn (N₁ r - N₁' r) v +
    velFn (N₂ r - N₂' r) v) fun r _ v => by
      rw [velFn_sub, velFn_sub, smul_sub]
      abel
  have heq := duhamel_unique A hsub' hW t ht
  have hb := hWb t ht B₁ B₂ hB₁ hB₂
  rw [heq]
  simpa using hb

omit [CompleteSpace H] in
/-- The source of the perturbation equation in terms of the bounded operators on `Y`. -/
lemma collisionSource_eq {A : SpaceAlgebra H} {K : VelY H →L[ℝ] VelY H}
    {B : VelY H →L[ℝ] VelY H →L[ℝ] VelY H} (hK : ∀ (F : VelY H) (v : Vec3), velFn (K F) v = kernelOp (velFn F) v)
    (hB : ∀ (F G : VelY H) (v : Vec3), gammaOp A (velFn F) (velFn G) v = collisionFreq v • velFn (B F G) v)
    (κ : ℝ) (F : VelY H) (v : Vec3) : collisionSource A κ F v =
      collisionFreq v • velFn (κ⁻¹ • B F F) v + velFn ((κ ^ 2)⁻¹ • K F) v := by
  rw [collisionSource, ← hK, hB, velFn_smul, velFn_smul, smul_comm κ⁻¹, add_comm]

omit [CompleteSpace H] in
/-- The quadratic source along a continuous path. -/
lemma continuous_quadratic (B : VelY H →L[ℝ] VelY H →L[ℝ] VelY H) (c : ℝ) {g : ℝ → VelY H}
    (hg : Continuous g) : Continuous (fun r => c • B (g r) (g r)) := by
  have h1 : Continuous (fun r => B (g r)) := B.continuous.comp hg
  have h2 : Continuous (fun r => B (g r) (g r)) := h1.clm_apply hg
  exact (continuous_const : Continuous fun _ : ℝ => c).smul h2

omit [CompleteSpace H] in
/-- The linear source along a continuous path. -/
lemma continuous_linear (K : VelY H →L[ℝ] VelY H) (c : ℝ) {g : ℝ → VelY H} (hg : Continuous g) :
    Continuous (fun r => c • K (g r)) := by
  have h1 : Continuous (fun r => K (g r)) := K.continuous.comp hg
  exact (continuous_const : Continuous fun _ : ℝ => c).smul h1

omit [CompleteSpace H] in
/-- The quadratic part of the source on a ball of radius `2 R`. -/
lemma norm_quadratic_sub_le (B : VelY H →L[ℝ] VelY H →L[ℝ] VelY H) {F G : VelY H} {R d : ℝ}
    (hF : ‖F‖ ≤ 2 * R) (hG : ‖G‖ ≤ 2 * R) (hd : ‖F - G‖ ≤ d) :
    ‖B F F - B G G‖ ≤ 4 * R * ‖B‖ * d := by
  have h : B F F - B G G = B F (F - G) + B (F - G) G := by
    simp only [map_sub, sub_apply]
    abel
  have hd0 : 0 ≤ d := (norm_nonneg _).trans hd
  have hR : 0 ≤ 2 * R := (norm_nonneg _).trans hF
  have h1 : ‖B F (F - G)‖ ≤ ‖B‖ * (2 * R) * d := (B.le_opNorm₂ F (F - G)).trans (by gcongr)
  have h2 : ‖B (F - G) G‖ ≤ ‖B‖ * d * (2 * R) := (B.le_opNorm₂ (F - G) G).trans (by gcongr)
  rw [h]
  refine (norm_add_le _ _).trans ?_
  linarith

/-- The Picard map on `C([0, ℓ], Y)`. -/
lemma exists_picard (A : SpaceAlgebra H) (K : VelY H →L[ℝ] VelY H)
    (B : VelY H →L[ℝ] VelY H →L[ℝ] VelY H) {κ ℓ : ℝ} (hκ : 0 < κ) (hℓ : 0 ≤ ℓ) (G₀ : VelY H) :
    ∃ Φ : C(Icc 0 ℓ, VelY H) → C(Icc 0 ℓ, VelY H), ∀ g : C(Icc 0 ℓ, VelY H),
      IsDuhamel A κ ℓ G₀ (fun r v => collisionFreq v • velFn (κ⁻¹ • B (IccExtend hℓ g r) (IccExtend hℓ g r)) v +
        velFn ((κ ^ 2)⁻¹ • K (IccExtend hℓ g r)) v) (IccExtend hℓ (Φ g)) ∧
      ∀ t : Icc 0 ℓ, ∀ B₁ B₂ : ℝ, (∀ r : Icc 0 ℓ, ‖κ⁻¹ • B (g r) (g r)‖ ≤ B₁) →
        (∀ r : Icc 0 ℓ, ‖(κ ^ 2)⁻¹ • K (g r)‖ ≤ B₂) → ‖Φ g t‖ ≤ ‖G₀‖ + κ ^ 2 * B₁ + t * B₂ := by
  have hex : ∀ g : C(Icc 0 ℓ, VelY H), ∃ G : ℝ → VelY H, ContinuousOn G (Icc 0 ℓ) ∧ _ := fun g => by
    have hg : Continuous (IccExtend hℓ g) := g.continuous.Icc_extend'
    exact duhamel_path A hκ hℓ G₀ (N₁ := fun r => κ⁻¹ • B (IccExtend hℓ g r) (IccExtend hℓ g r))
      (N₂ := fun r => (κ ^ 2)⁻¹ • K (IccExtend hℓ g r))
      (continuous_quadratic B _ hg).continuousOn (continuous_linear K _ hg).continuousOn
  choose Ψ hΨc hΨ hΨb using hex
  refine ⟨fun g => ⟨(Icc 0 ℓ).domRestrict (Ψ g), continuousOn_iff_continuous_domRestrict.mp (hΨc g)⟩,
    fun g => ⟨duhamel_congr_path (hΨ g) fun t ht => ?_, fun t B₁ B₂ hB₁ hB₂ => ?_⟩⟩
  · rw [IccExtend_of_mem hℓ _ ht]; rfl
  · exact hΨb g t t.2 B₁ B₂ (fun r _ => hB₁ (projIcc 0 ℓ hℓ r)) fun r _ => hB₂ (projIcc 0 ℓ hℓ r)

/-- The fixed point of the Picard map in the ball of radius `2 R`. -/
lemma exists_mild_of_operators (A : SpaceAlgebra H) {K : VelY H →L[ℝ] VelY H}
    {B : VelY H →L[ℝ] VelY H →L[ℝ] VelY H} (hK : ∀ (F : VelY H) (v : Vec3), velFn (K F) v = kernelOp (velFn F) v)
    (hB : ∀ (F G : VelY H) (v : Vec3), gammaOp A (velFn F) (velFn G) v = collisionFreq v • velFn (B F G) v)
    {R κ ℓ : ℝ} (hR : 0 ≤ R) (hκ : 0 < κ) (hℓ : 0 ≤ ℓ) (hKs : ℓ * (κ ^ 2)⁻¹ * ‖K‖ ≤ 1 / 4)
    (hBs : κ * R * ‖B‖ ≤ 1 / 16) {G₀ : VelY H} (hG₀ : ‖G₀‖ ≤ R) :
    ∃ G : ℝ → VelY H, IsMild A κ ℓ G₀ G ∧ ∀ t ∈ Icc 0 ℓ, ‖G t‖ ≤ 2 * R := by
  obtain ⟨Φ, hΦ⟩ := exists_picard A K B hκ hℓ G₀
  have h2R : 0 ≤ 2 * R := by positivity
  have hκne : κ ≠ 0 := hκ.ne'
  set s : Set C(Icc 0 ℓ, VelY H) := Metric.closedBall 0 (2 * R) with hs
  have hmem : ∀ g : C(Icc 0 ℓ, VelY H), g ∈ s ↔ ∀ t, ‖g t‖ ≤ 2 * R := fun g => by
    rw [hs, mem_closedBall_zero_iff, ContinuousMap.norm_le _ h2R]
  -- the ball is invariant
  have hmaps : MapsTo Φ s s := by
    intro g hg
    rw [hmem] at hg ⊢
    intro t
    have hb := (hΦ g).2 t (κ⁻¹ * (‖B‖ * (2 * R) * (2 * R))) ((κ ^ 2)⁻¹ * (‖K‖ * (2 * R)))
      (fun r => by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        have := (B.le_opNorm₂ (g r) (g r)).trans
          (by gcongr <;> exact hg r : _ ≤ ‖B‖ * (2 * R) * (2 * R))
        gcongr)
      fun r => by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        have := K.le_opNorm_of_le (hg r)
        gcongr
    have ht0 : 0 ≤ (κ ^ 2)⁻¹ * (‖K‖ * (2 * R)) := by positivity
    have h1 : κ ^ 2 * (κ⁻¹ * (‖B‖ * (2 * R) * (2 * R))) = 4 * (κ * R * ‖B‖) * R := by field_simp; ring
    have h2 : (t : ℝ) * ((κ ^ 2)⁻¹ * (‖K‖ * (2 * R))) ≤ (ℓ * (κ ^ 2)⁻¹ * ‖K‖) * (2 * R) :=
      (mul_le_mul_of_nonneg_right t.2.2 ht0).trans (le_of_eq (by ring))
    have h3 := mul_le_mul_of_nonneg_right hKs h2R
    have h4 := mul_le_mul_of_nonneg_right hBs hR
    rw [h1] at hb
    linarith
  -- the map is a contraction on the ball
  have hcontr : ContractingWith (1 / 2) (hmaps.restrict Φ s s) := by
    refine ⟨by rw [div_lt_one] <;> norm_num, LipschitzWith.of_dist_le_mul fun g g' => ?_⟩
    obtain ⟨g, hg⟩ := g
    obtain ⟨g', hg'⟩ := g'
    rw [hmem] at hg hg'
    rw [Subtype.dist_eq, Subtype.dist_eq]
    simp only [MapsTo.val_restrict_apply]
    set d : ℝ := dist g g' with hd
    have hd0 : 0 ≤ d := dist_nonneg
    have hdr : ∀ r, ‖g r - g' r‖ ≤ d := fun r => by
      rw [← dist_eq_norm]; exact ContinuousMap.dist_apply_le_dist r
    have hcoe : (((1 / 2 : NNReal) : ℝ)) = 1 / 2 := by norm_num
    rw [hcoe, ContinuousMap.dist_le (by positivity)]
    intro t
    have hc1 : ∀ f : C(Icc 0 ℓ, VelY H), ContinuousOn
        (fun r => κ⁻¹ • B (IccExtend hℓ f r) (IccExtend hℓ f r)) (Icc 0 ℓ) := fun f =>
      (continuous_quadratic B _ f.continuous.Icc_extend').continuousOn
    have hc2 : ∀ f : C(Icc 0 ℓ, VelY H), ContinuousOn
        (fun r => (κ ^ 2)⁻¹ • K (IccExtend hℓ f r)) (Icc 0 ℓ) := fun f =>
      (continuous_linear K _ f.continuous.Icc_extend').continuousOn
    have hb := norm_duhamel_sub_le A hκ hℓ (hc1 g) (hc2 g) (hc1 g') (hc2 g') (hΦ g).1 (hΦ g').1 t.2
      (B₁ := κ⁻¹ * (4 * R * ‖B‖ * d)) (B₂ := (κ ^ 2)⁻¹ * (‖K‖ * d))
      (fun r _ => by
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
        have := norm_quadratic_sub_le B (hg (projIcc 0 ℓ hℓ r)) (hg' (projIcc 0 ℓ hℓ r)) (hdr _)
        exact mul_le_mul_of_nonneg_left this (by positivity))
      fun r _ => by
        rw [← smul_sub, ← map_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (K.le_opNorm_of_le (hdr (projIcc 0 ℓ hℓ r))) (by positivity)
    rw [IccExtend_val, IccExtend_val] at hb
    rw [dist_eq_norm]
    have ht0 : 0 ≤ (κ ^ 2)⁻¹ * (‖K‖ * d) := by positivity
    have h1 : κ ^ 2 * (κ⁻¹ * (4 * R * ‖B‖ * d)) = 4 * (κ * R * ‖B‖) * d := by field_simp
    have h2 : (t : ℝ) * ((κ ^ 2)⁻¹ * (‖K‖ * d)) ≤ (ℓ * (κ ^ 2)⁻¹ * ‖K‖) * d :=
      (mul_le_mul_of_nonneg_right t.2.2 ht0).trans (le_of_eq (by ring))
    have h3 := mul_le_mul_of_nonneg_right hKs hd0
    have h4 := mul_le_mul_of_nonneg_right hBs hd0
    rw [h1] at hb
    linarith
  obtain ⟨g, hg, hfix, _⟩ := hcontr.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hmaps
    (Metric.mem_closedBall_self h2R) (edist_ne_top _ _)
  have hD := (hΦ g).1
  rw [hfix.eq] at hD
  refine ⟨IccExtend hℓ g, ⟨g.continuous.Icc_extend'.continuousOn, ?_⟩,
    fun t _ => (hmem g).mp hg (projIcc 0 ℓ hℓ t)⟩
  exact duhamel_congr_source hD fun r _ v => (collisionSource_eq hK hB κ _ v).symm

omit [CompleteSpace H] in
/-- Duhamel's formula at time `0`. -/
lemma duhamel_at_zero {A : SpaceAlgebra H} {κ T : ℝ} (hT : 0 ≤ T) {G₀ : VelY H} {S : ℝ → Vec3 → H}
    {G : ℝ → VelY H} (h : IsDuhamel A κ T G₀ S G) : G 0 = G₀ :=
  velFn_ext fun v => by simpa [A.shift_zero] using h 0 ⟨le_rfl, hT⟩ v

end LocalExistenceAux

/-- Local existence. The length `c₁ κ²` of the interval depends on `κ` and the constants of the collision
operators only, as long as `κ R ≤ c₁`. -/
theorem local_existence (A : SpaceAlgebra H) : ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ R κ : ℝ, 1 ≤ R → 0 < κ → κ * R ≤ c₁ →
    ∀ G₀ : VelY H, ‖G₀‖ ≤ R → ∃ G : ℝ → VelY H, G 0 = G₀ ∧ IsMild A κ (c₁ * κ ^ 2) G₀ G ∧
      ∀ t ∈ Icc 0 (c₁ * κ ^ 2), ‖G t‖ ≤ 2 * R := by
  obtain ⟨K, hK, _⟩ := kernelOp_on_Y (H := H)
  obtain ⟨B, hB⟩ := gammaOp_on_Y A
  have hpos : 0 < ‖B‖ + ‖K‖ + 1 := by positivity
  have hc : 0 < 1 / (16 * (‖B‖ + ‖K‖ + 1)) := by positivity
  have hcs : 1 / (16 * (‖B‖ + ‖K‖ + 1)) * (‖B‖ + ‖K‖ + 1) = 1 / 16 := by field_simp
  refine ⟨_, hc, ?_⟩
  set c₁ : ℝ := 1 / (16 * (‖B‖ + ‖K‖ + 1))
  intro R κ hR hκ hκR G₀ hG₀
  have hB1 : c₁ * ‖B‖ ≤ 1 / 16 :=
    (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg K]) hc.le).trans hcs.le
  have hK1 : c₁ * ‖K‖ ≤ 1 / 16 :=
    (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg B]) hc.le).trans hcs.le
  have hℓ : 0 ≤ c₁ * κ ^ 2 := by positivity
  have hKs : c₁ * κ ^ 2 * (κ ^ 2)⁻¹ * ‖K‖ ≤ 1 / 4 := by
    rw [mul_inv_cancel_right₀ (by positivity)]
    linarith
  have hBs : κ * R * ‖B‖ ≤ 1 / 16 := (mul_le_mul_of_nonneg_right hκR (norm_nonneg B)).trans hB1
  have hR0 : 0 ≤ R := by linarith
  obtain ⟨G, hG, hGb⟩ := LocalExistenceAux.exists_mild_of_operators A hK hB hR0 hκ hℓ hKs hBs hG₀
  exact ⟨G, LocalExistenceAux.duhamel_at_zero hℓ hG.duhamel, hG, hGb⟩

namespace LocalExistenceAux

/-- Damping and free flight over the time `τ` at the velocity `v`. -/
noncomputable def dampShift (A : SpaceAlgebra H) (κ : ℝ) (v : Vec3) (τ : ℝ) : H →L[ℝ] H :=
  Real.exp (-(collisionFreq v * τ / κ ^ 2)) • (A.shift ((τ / κ) • v)).toContinuousLinearMap

omit [CompleteSpace H] in
lemma dampShift_apply (A : SpaceAlgebra H) (κ : ℝ) (v : Vec3) (τ : ℝ) (f : H) : dampShift A κ v τ f =
    Real.exp (-(collisionFreq v * τ / κ ^ 2)) • A.shift ((τ / κ) • v) f := rfl

omit [CompleteSpace H] in
/-- The semigroup law. -/
lemma dampShift_add (A : SpaceAlgebra H) (κ : ℝ) (v : Vec3) (τ σ : ℝ) (f : H) :
    dampShift A κ v τ (dampShift A κ v σ f) = dampShift A κ v (τ + σ) f := by
  simp only [dampShift_apply]
  rw [map_smul, smul_smul, ← Real.exp_add, add_div τ σ κ, add_smul, A.shift_add]
  congr 2
  ring

omit [CompleteSpace H] in
lemma continuousOn_dampShift (A : SpaceAlgebra H) (κ : ℝ) (v : Vec3) (t : ℝ) {s : Set ℝ} {S : ℝ → H}
    (hS : ContinuousOn S s) : ContinuousOn (fun r => dampShift A κ v (t - r) (S r)) s := by
  simp only [dampShift_apply]
  refine ContinuousOn.smul (by fun_prop) ?_
  have hy : ContinuousOn (fun r : ℝ => ((t - r) / κ) • v) s := by fun_prop
  exact (continuous_shift_uncurry A).comp_continuousOn (hS.prodMk hy)

omit [CompleteSpace H] in
/-- Duhamel's formula in terms of `dampShift`. -/
lemma isDuhamel_iff {A : SpaceAlgebra H} {κ T : ℝ} {G₀ : VelY H} {S : ℝ → Vec3 → H} {G : ℝ → VelY H} :
    IsDuhamel A κ T G₀ S G ↔ ∀ t ∈ Icc 0 T, ∀ v : Vec3, velFn (G t) v =
      dampShift A κ v t (velFn G₀ v) + ∫ r in (0 : ℝ)..t, dampShift A κ v (t - r) (S r v) := Iff.rfl

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- Two continuous paths with a common value at `t₁` form a continuous path. -/
lemma continuousOn_glue {t₁ ℓ : ℝ} (ht₁ : 0 ≤ t₁) (hℓ : 0 ≤ ℓ) {G G' : ℝ → VelY H}
    (h : ContinuousOn G (Icc 0 t₁)) (h' : ContinuousOn G' (Icc 0 ℓ)) (h0 : G' 0 = G t₁) :
    ContinuousOn (fun t => if t ≤ t₁ then G t else G' (t - t₁)) (Icc 0 (t₁ + ℓ)) := by
  have hsplit : Icc 0 (t₁ + ℓ) = Icc 0 t₁ ∪ Icc t₁ (t₁ + ℓ) :=
    (Icc_union_Icc_eq_Icc ht₁ (by linarith)).symm
  rw [hsplit]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
  · exact h.congr fun t ht => by simp only [ht.2, ite_true]
  · have hc : ContinuousOn (fun t => G' (t - t₁)) (Icc t₁ (t₁ + ℓ)) :=
      h'.comp (by fun_prop) fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine hc.congr fun t ht => ?_
    by_cases htt : t ≤ t₁
    · have : t = t₁ := le_antisymm htt ht.1
      simp only [this, le_refl, ite_true, sub_self, h0]
    · simp only [htt, ite_false]

/-- Duhamel's formula at the time `t₁ + τ` from the formulas at the times `t₁` and `τ`. -/
lemma duhamel_compose (A : SpaceAlgebra H) (κ : ℝ) (v : Vec3) {t₁ τ : ℝ} (ht₁ : 0 ≤ t₁) (hτ : 0 ≤ τ)
    {S : ℝ → H} (hS : ContinuousOn S (Icc 0 (t₁ + τ))) (f₀ : H) :
    dampShift A κ v τ (dampShift A κ v t₁ f₀ + ∫ r in (0 : ℝ)..t₁, dampShift A κ v (t₁ - r) (S r)) +
        ∫ r in (0 : ℝ)..τ, dampShift A κ v (τ - r) (S (r + t₁)) =
      dampShift A κ v (t₁ + τ) f₀ + ∫ r in (0 : ℝ)..(t₁ + τ), dampShift A κ v (t₁ + τ - r) (S r) := by
  have hle : t₁ ≤ t₁ + τ := by linarith
  have hint : ∀ {a b : ℝ} (t : ℝ), 0 ≤ a → a ≤ b → b ≤ t₁ + τ →
      IntervalIntegrable (fun r => dampShift A κ v (t - r) (S r)) volume a b := by
    intro a b t ha hab hb
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hab]
    exact continuousOn_dampShift A κ v t (hS.mono (Icc_subset_Icc ha hb))
  have h1 : dampShift A κ v τ (∫ r in (0 : ℝ)..t₁, dampShift A κ v (t₁ - r) (S r)) =
      ∫ r in (0 : ℝ)..t₁, dampShift A κ v (t₁ + τ - r) (S r) := by
    rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ (hint t₁ le_rfl ht₁ hle)]
    refine intervalIntegral.integral_congr fun r _ => ?_
    rw [dampShift_add]
    congr 2
    ring
  have h2 : ∫ r in (0 : ℝ)..τ, dampShift A κ v (τ - r) (S (r + t₁)) =
      ∫ r in t₁..(t₁ + τ), dampShift A κ v (t₁ + τ - r) (S r) := by
    have h := intervalIntegral.integral_comp_add_right (a := 0) (b := τ)
      (fun r => dampShift A κ v (t₁ + τ - r) (S r)) t₁
    rw [zero_add, add_comm τ t₁] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun r _ => ?_
    congr 2
    ring
  rw [map_add, dampShift_add, h1, h2, add_comm τ t₁, add_assoc,
    intervalIntegral.integral_add_adjacent_intervals (hint _ le_rfl ht₁ hle) (hint _ ht₁ hle le_rfl)]

end LocalExistenceAux

/-- A mild solution on `[0, t₁]` followed by one on `[0, ℓ]` that starts at its end value. -/
theorem mild_glue (A : SpaceAlgebra H) {κ t₁ ℓ : ℝ} (hκ : 0 < κ) (ht₁ : 0 ≤ t₁) (hℓ : 0 ≤ ℓ)
    {G₀ : VelY H} {G G' : ℝ → VelY H} (h : IsMild A κ t₁ G₀ G) (h' : IsMild A κ ℓ (G t₁) G')
    (h0 : G' 0 = G t₁) :
    IsMild A κ (t₁ + ℓ) G₀ (fun t => if t ≤ t₁ then G t else G' (t - t₁)) := by
  have hc := LocalExistenceAux.continuousOn_glue ht₁ hℓ h.continuousOn h'.continuousOn h0
  refine ⟨hc, LocalExistenceAux.isDuhamel_iff.mpr fun t ht v => ?_⟩
  set W : ℝ → VelY H := fun t => if t ≤ t₁ then G t else G' (t - t₁) with hW
  have hW1 : ∀ r, r ≤ t₁ → W r = G r := fun r hr => by simp only [hW, hr, ite_true]
  have hW2 : ∀ r, 0 ≤ r → W (r + t₁) = G' r := by
    intro r hr
    rcases hr.eq_or_lt with rfl | hr
    · rw [zero_add, hW1 t₁ le_rfl, h0]
    · have : ¬ r + t₁ ≤ t₁ := by linarith
      simp only [hW, this, ite_false, add_sub_cancel_right]
  have hD := LocalExistenceAux.isDuhamel_iff.mp h.duhamel
  have hD' := LocalExistenceAux.isDuhamel_iff.mp h'.duhamel
  have hG : ∀ s ∈ Icc 0 t₁, velFn (G s) v = LocalExistenceAux.dampShift A κ v s (velFn G₀ v) +
      ∫ r in (0 : ℝ)..s, LocalExistenceAux.dampShift A κ v (s - r) (collisionSource A κ (W r) v) := by
    intro s hs
    rw [hD s hs v]
    congr 1
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le hs.1] at hr
    rw [hW1 r (hr.2.trans hs.2)]
  change velFn (W t) v = LocalExistenceAux.dampShift A κ v t (velFn G₀ v) +
    ∫ r in (0 : ℝ)..t, LocalExistenceAux.dampShift A κ v (t - r) (collisionSource A κ (W r) v)
  rcases le_total t t₁ with htt | htt
  · rw [hW1 t htt]
    exact hG t ⟨ht.1, htt⟩
  · obtain ⟨τ, rfl⟩ : ∃ τ, t = t₁ + τ := ⟨t - t₁, by ring⟩
    have hτ : 0 ≤ τ := by linarith
    have hS := (continuousOn_collisionSource A κ hc v).mono (Icc_subset_Icc_right ht.2)
    rw [← LocalExistenceAux.duhamel_compose A κ v ht₁ hτ hS (velFn G₀ v), ← hG t₁ ⟨ht₁, le_rfl⟩,
      add_comm t₁ τ, hW2 τ hτ, hD' τ ⟨hτ, by linarith [ht.2]⟩ v]
    congr 1
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le hτ] at hr
    rw [← hW2 r hr.1]

omit [CompleteSpace H] in
lemma IsMild.mono {A : SpaceAlgebra H} {κ T T' : ℝ} {G₀ : VelY H} {G : ℝ → VelY H}
    (h : IsMild A κ T G₀ G) (hT : T' ≤ T) : IsMild A κ T' G₀ G :=
  ⟨h.continuousOn.mono (Icc_subset_Icc_right hT),
    fun t ht v => h.duhamel t (Icc_subset_Icc_right hT ht) v⟩

/-- Continuation. If every mild solution on a shorter interval that is bounded by `2 R` is in fact
bounded by `R`, then the solution exists on all of `[0, T]`. -/
theorem global_of_apriori (A : SpaceAlgebra H) : ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ R κ T : ℝ, 1 ≤ R → 0 < κ →
    κ * R ≤ c₁ → 0 ≤ T → ∀ G₀ : VelY H, ‖G₀‖ ≤ R →
    (∀ t₁ ∈ Icc 0 T, ∀ G : ℝ → VelY H, IsMild A κ t₁ G₀ G → (∀ t ∈ Icc 0 t₁, ‖G t‖ ≤ 2 * R) →
      ∀ t ∈ Icc 0 t₁, ‖G t‖ ≤ R) →
    ∃ G : ℝ → VelY H, IsMild A κ T G₀ G ∧ ∀ t ∈ Icc 0 T, ‖G t‖ ≤ R := by
  obtain ⟨c₁, hc₁, hloc⟩ := local_existence A
  refine ⟨c₁, hc₁, fun R κ T hR hκ hκR hT G₀ hG₀ hap => ?_⟩
  set ℓ : ℝ := c₁ * κ ^ 2 with hℓ
  have hℓpos : 0 < ℓ := by positivity
  -- after `n + 1` steps the solution lives on `[0, min ((n + 1) ℓ) T]`
  have hstep : ∀ n : ℕ, ∃ G : ℝ → VelY H, IsMild A κ (min ((n + 1 : ℕ) * ℓ) T) G₀ G ∧
      ∀ t ∈ Icc 0 (min ((n + 1 : ℕ) * ℓ) T), ‖G t‖ ≤ R := by
    intro n
    induction n with
    | zero =>
      obtain ⟨G, _, hG, hGb⟩ := hloc R κ hR hκ hκR G₀ hG₀
      have hle : min (((0 : ℕ) + 1 : ℕ) * ℓ) T ≤ ℓ := by simp
      have hG' := hG.mono hle
      exact ⟨G, hG', hap _ ⟨le_min (by positivity) hT, min_le_right _ _⟩ G hG'
        fun t ht => hGb t ⟨ht.1, ht.2.trans hle⟩⟩
    | succ n ih =>
      obtain ⟨G, hG, hGb⟩ := ih
      set t₁ : ℝ := min ((n + 1 : ℕ) * ℓ) T with ht₁
      have ht₁0 : 0 ≤ t₁ := le_min (by positivity) hT
      obtain ⟨G', hG'0, hG', hG'b⟩ := hloc R κ hR hκ hκR (G t₁) (hGb t₁ ⟨ht₁0, le_rfl⟩)
      have hglue := mild_glue A hκ ht₁0 hℓpos.le hG hG' hG'0
      have hle : min ((n + 1 + 1 : ℕ) * ℓ) T ≤ t₁ + ℓ := by
        rw [ht₁, ← min_add_add_right]
        refine min_le_min (le_of_eq (by push_cast; ring)) (by linarith)
      have hglue' := hglue.mono hle
      refine ⟨_, hglue', hap _ ⟨le_min (by positivity) hT, min_le_right _ _⟩ _ hglue' fun t ht => ?_⟩
      by_cases htt : t ≤ t₁
      · simp only [htt, ite_true]
        exact (hGb t ⟨ht.1, htt⟩).trans (by linarith)
      · simp only [htt, ite_false]
        exact hG'b _ ⟨by linarith [not_le.mp htt], by linarith [ht.2]⟩
  obtain ⟨n, hn⟩ := exists_nat_ge (T / ℓ)
  obtain ⟨G, hG, hGb⟩ := hstep n
  have hTn : min ((n + 1 : ℕ) * ℓ) T = T := by
    refine min_eq_right ?_
    have := (div_le_iff₀ hℓpos).mp hn
    push_cast
    linarith
  rw [hTn] at hG hGb
  exact ⟨G, hG, hGb⟩

end HardSphereFluctuations.Proofs.Background
