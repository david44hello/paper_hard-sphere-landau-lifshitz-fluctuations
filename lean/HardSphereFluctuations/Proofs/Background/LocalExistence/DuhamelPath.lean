-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Background.Setting
import HardSphereFluctuations.Lemma62.AdjointSpaces
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.UniformSpace.HeineCantor

@[expose] public section

/-!
# The damped transport formula as a path in `Y`

The formula is a jointly continuous function of `(t, v)` that vanishes as `|v| → ∞`, uniformly for `t` in a
compact interval. Such a function is a continuous path in `C₀(ℝ³_v, H)`.
-/

namespace HardSphereFluctuations.Proofs.Background.LocalExistenceAux

open scoped BigOperators ZeroAtInfty Topology
open MeasureTheory Set Filter

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-! ### The cost of the source -/

lemma continuous_collisionFreq : Continuous collisionFreq :=
  Lemma62.Spaces.continuous_collisionFreq

/-- `∫_0^t (l/κ²) e^{-l (t - r)/κ²} dr ≤ 1`, multiplied by `κ²`. -/
lemma damping_integral_le {l κ t : ℝ} (hκ : 0 < κ) :
    ∫ r in (0 : ℝ)..t, l * Real.exp (-(l * (t - r) / κ ^ 2)) ≤ κ ^ 2 := by
  have hκ2 : κ ^ 2 ≠ 0 := by positivity
  have hd : ∀ r ∈ uIcc 0 t, HasDerivAt (fun r => κ ^ 2 * Real.exp (-(l * (t - r) / κ ^ 2)))
      (l * Real.exp (-(l * (t - r) / κ ^ 2))) r := by
    intro r _
    have h1 : HasDerivAt (fun r : ℝ => -(l * (t - r) / κ ^ 2)) (l / κ ^ 2) r := by
      have h := ((((hasDerivAt_id r).const_sub t).const_mul l).div_const (κ ^ 2)).neg
      have he : l / κ ^ 2 = -(l * -1 / κ ^ 2) := by ring
      rw [he]
      exact h
    have h2 := (h1.exp).const_mul (κ ^ 2)
    convert h2 using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have h0 : -(l * (t - t) / κ ^ 2) = 0 := by simp
  rw [h0, Real.exp_zero, mul_one]
  have : 0 ≤ κ ^ 2 * Real.exp (-(l * (t - 0) / κ ^ 2)) := by positivity
  linarith

/-- The pointwise bound for the damped transport formula. The source need not be measurable. -/
lemma norm_duhamel_le (A : SpaceAlgebra H) {κ t b₁ b₂ : ℝ} (hκ : 0 < κ) (ht : 0 ≤ t) (v : Vec3) (f₀ : H)
    {S : ℝ → H} (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (hS : ∀ r ∈ Icc 0 t, ‖S r‖ ≤ collisionFreq v * b₁ + b₂) :
    ‖Real.exp (-(collisionFreq v * t / κ ^ 2)) • A.shift ((t / κ) • v) f₀ +
      ∫ r in (0 : ℝ)..t, Real.exp (-(collisionFreq v * (t - r) / κ ^ 2)) •
        A.shift (((t - r) / κ) • v) (S r)‖ ≤ ‖f₀‖ + κ ^ 2 * b₁ + t * b₂ := by
  have hl := collisionFreq_pos v
  set l := collisionFreq v
  have hexp : ∀ r, r ≤ t → Real.exp (-(l * (t - r) / κ ^ 2)) ≤ 1 := by
    intro r hr
    refine Real.exp_le_one_iff.mpr (neg_nonpos.mpr ?_)
    have : 0 ≤ t - r := by linarith
    positivity
  have h1 : ‖Real.exp (-(l * t / κ ^ 2)) • A.shift ((t / κ) • v) f₀‖ ≤ ‖f₀‖ := by
    rw [norm_smul, LinearIsometry.norm_map, Real.norm_of_nonneg (Real.exp_pos _).le]
    have h := hexp 0 ht
    rw [sub_zero] at h
    exact mul_le_of_le_one_left (norm_nonneg _) h
  have hi1 : IntervalIntegrable (fun r => l * Real.exp (-(l * (t - r) / κ ^ 2)) * b₁) volume 0 t :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hi2 : IntervalIntegrable (fun _ : ℝ => b₂) volume 0 t :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have h2 : ‖∫ r in (0 : ℝ)..t, Real.exp (-(l * (t - r) / κ ^ 2)) •
      A.shift (((t - r) / κ) • v) (S r)‖ ≤ κ ^ 2 * b₁ + t * b₂ := by
    calc _ ≤ ∫ r in (0 : ℝ)..t, (l * Real.exp (-(l * (t - r) / κ ^ 2)) * b₁ + b₂) := by
          refine intervalIntegral.norm_integral_le_of_norm_le ht (ae_of_all _ fun r hr => ?_) (hi1.add hi2)
          rw [norm_smul, LinearIsometry.norm_map, Real.norm_of_nonneg (Real.exp_pos _).le]
          calc _ ≤ Real.exp (-(l * (t - r) / κ ^ 2)) * (l * b₁ + b₂) :=
                mul_le_mul_of_nonneg_left (hS r (Ioc_subset_Icc_self hr)) (Real.exp_pos _).le
            _ = l * Real.exp (-(l * (t - r) / κ ^ 2)) * b₁ + Real.exp (-(l * (t - r) / κ ^ 2)) * b₂ := by ring
            _ ≤ _ := by
                have := mul_le_of_le_one_left hb₂ (hexp r hr.2)
                linarith
      _ = (∫ r in (0 : ℝ)..t, l * Real.exp (-(l * (t - r) / κ ^ 2))) * b₁ + t * b₂ := by
          rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_mul_const]
          simp
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_right (damping_integral_le (l := l) (t := t) hκ) hb₁
          linarith
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ _ := by linarith

/-! ### Continuous paths in `Y` from functions of `(t, v)` -/

omit [InnerProductSpace ℝ H] in
/-- Evaluation `(F, v) ↦ F v` is jointly continuous. -/
lemma continuous_velY_eval : Continuous (fun q : VelY H × Vec3 => q.1 q.2) := by
  refine continuous_prod_of_continuous_lipschitzWith _ 1 (fun F => F.continuous) fun v => ?_
  refine LipschitzWith.of_dist_le_mul fun F G => ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← VelY.sub_apply]
  exact norm_apply_le _ v

omit [InnerProductSpace ℝ H] in
/-- A compact family in `Y` has uniformly small tails. -/
lemma exists_compact_tail {N : ℝ → VelY H} {s : Set ℝ} (hs : IsCompact s) (hN : ContinuousOn N s)
    {ε : ℝ} (hε : 0 < ε) : ∃ K : Set Vec3, IsCompact K ∧ ∀ r ∈ s, ∀ v ∉ K, ‖N r v‖ ≤ ε := by
  refine hs.induction_on (p := fun s' => ∃ K : Set Vec3, IsCompact K ∧ ∀ r ∈ s', ∀ v ∉ K, ‖N r v‖ ≤ ε)
    ⟨∅, isCompact_empty, by simp⟩ ?_ ?_ ?_
  · rintro s₁ s₂ h12 ⟨K, hK, h⟩
    exact ⟨K, hK, fun r hr => h r (h12 hr)⟩
  · rintro s₁ s₂ ⟨K₁, hK₁, h₁⟩ ⟨K₂, hK₂, h₂⟩
    refine ⟨K₁ ∪ K₂, hK₁.union hK₂, fun r hr v hv => ?_⟩
    rw [mem_union, not_or] at hv
    exact hr.elim (fun h => h₁ r h v hv.1) fun h => h₂ r h v hv.2
  · intro r₀ hr₀
    have h0 := (VelY.zero_at_infty (N r₀)).eventually (Metric.ball_mem_nhds 0 (half_pos hε))
    obtain ⟨K, hK, hKs⟩ := mem_cocompact.mp h0
    refine ⟨_, (hN r₀ hr₀).eventually (Metric.ball_mem_nhds (N r₀) (half_pos hε)), K, hK, ?_⟩
    intro r hr v hv
    have h1 : ‖N r - N r₀‖ < ε / 2 := by
      have : dist (N r) (N r₀) < ε / 2 := hr
      rwa [dist_eq_norm] at this
    have h2 : ‖N r₀ v‖ < ε / 2 := by
      have : N r₀ v ∈ Metric.ball (0 : H) (ε / 2) := hKs hv
      rwa [mem_ball_zero_iff] at this
    have h3 : N r v = (N r - N r₀) v + N r₀ v := by simp
    rw [h3]
    have h4 := norm_apply_le (N r - N r₀) v
    exact (norm_add_le _ _).trans (by linarith)

omit [InnerProductSpace ℝ H] in
/-- A jointly continuous function of `(t, v)` with uniformly small tails in `v` is a continuous path in `Y`. -/
lemma exists_path_of_tail {U : ℝ → Vec3 → H} {T : ℝ} (hU : Continuous (fun q : ℝ × Vec3 => U q.1 q.2))
    (htail : ∀ ε : ℝ, 0 < ε → ∃ K : Set Vec3, IsCompact K ∧ ∀ t ∈ Icc 0 T, ∀ v ∉ K, ‖U t v‖ ≤ ε) :
    ∃ G : ℝ → VelY H, ContinuousOn G (Icc 0 T) ∧ ∀ t ∈ Icc 0 T, ∀ v, G t v = U t v := by
  have hcont : ∀ t, Continuous (U t) := fun t => hU.comp (continuous_const.prodMk continuous_id)
  have hzero : ∀ t ∈ Icc 0 T, Tendsto (U t) (cocompact Vec3) (𝓝 0) := by
    intro t ht
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨K, hK, h⟩ := htail (ε / 2) (half_pos hε)
    filter_upwards [hK.compl_mem_cocompact] with v hv
    rw [dist_zero_right]
    exact (h t ht v hv).trans_lt (half_lt_self hε)
  classical
  let G : ℝ → VelY H := fun t => if h : t ∈ Icc 0 T then VelY.mk (U t) (hcont t) (hzero t h) else 0
  have hG : ∀ t ∈ Icc 0 T, ∀ v, G t v = U t v := by
    intro t ht v
    simp only [G, dite_eq_left ht, VelY.mk_apply]
  refine ⟨G, fun t₀ ht₀ => ?_, hG⟩
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨K, hK, h⟩ := htail (ε / 4) (by positivity)
  obtain ⟨w, hw, hwK⟩ := hK.mem_uniformity_of_prod (f := U) (s := Icc 0 T) hU.continuousOn ht₀
    (Metric.dist_mem_uniformity (half_pos hε))
  filter_upwards [hw, self_mem_nhdsWithin] with t htw ht
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((VelY.norm_le (half_pos hε).le).mpr fun v => ?_) (half_lt_self hε)
  rw [VelY.sub_apply, hG t ht, hG t₀ ht₀]
  by_cases hv : v ∈ K
  · have h1 : dist (U t v) (U t₀ v) < ε / 2 := hwK t htw v hv
    rw [dist_eq_norm] at h1
    exact h1.le
  · have h1 := h t ht v hv
    have h2 := h t₀ ht₀ v hv
    exact (norm_sub_le _ _).trans (by linarith)

/-! ### The damped transport formula -/

/-- The right side of Duhamel's formula for `m⁴ g`, with the source `λ N₁ + N₂`. -/
noncomputable def duhamelFn (A : SpaceAlgebra H) (κ : ℝ) (G₀ : VelY H) (N₁ N₂ : ℝ → VelY H) (t : ℝ)
    (v : Vec3) : H :=
  Real.exp (-(collisionFreq v * t / κ ^ 2)) • A.shift ((t / κ) • v) (G₀ v) +
    ∫ r in (0 : ℝ)..t, Real.exp (-(collisionFreq v * (t - r) / κ ^ 2)) •
      A.shift (((t - r) / κ) • v) (collisionFreq v • N₁ r v + N₂ r v)

lemma continuous_duhamelFn (A : SpaceAlgebra H) (κ : ℝ) (G₀ : VelY H) {N₁ N₂ : ℝ → VelY H}
    (h₁ : Continuous N₁) (h₂ : Continuous N₂) :
    Continuous (fun q : ℝ × Vec3 => duhamelFn A κ G₀ N₁ N₂ q.1 q.2) := by
  have hl := continuous_collisionFreq
  unfold duhamelFn
  refine Continuous.add ?_ ?_
  · refine Continuous.smul (by fun_prop) ?_
    exact (continuous_shift_uncurry A).comp
      ((G₀.continuous.comp continuous_snd).prodMk (by fun_prop : Continuous fun q : ℝ × Vec3 => (q.1 / κ) • q.2))
  · refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (q : ℝ × Vec3) (r : ℝ) => Real.exp (-(collisionFreq q.2 * (q.1 - r) / κ ^ 2)) •
        A.shift (((q.1 - r) / κ) • q.2) (collisionFreq q.2 • N₁ r q.2 + N₂ r q.2)) ?_ continuous_fst
    have hev : ∀ {N : ℝ → VelY H}, Continuous N →
        Continuous (fun p : (ℝ × Vec3) × ℝ => N p.2 p.1.2) := fun hN =>
      continuous_velY_eval.comp ((hN.comp continuous_snd).prodMk (by fun_prop))
    have hS : Continuous (fun p : (ℝ × Vec3) × ℝ => collisionFreq p.1.2 • N₁ p.2 p.1.2 + N₂ p.2 p.1.2) :=
      ((hl.comp (by fun_prop)).smul (hev h₁)).add (hev h₂)
    have hy : Continuous (fun p : (ℝ × Vec3) × ℝ => ((p.1.1 - p.2) / κ) • p.1.2) := by fun_prop
    exact Continuous.smul (by fun_prop) ((continuous_shift_uncurry A).comp (hS.prodMk hy))

/-- The pointwise bound of the formula. -/
lemma norm_duhamelFn_le (A : SpaceAlgebra H) {κ t b₁ b₂ : ℝ} (hκ : 0 < κ) (ht : 0 ≤ t) (G₀ : VelY H)
    {N₁ N₂ : ℝ → VelY H} (v : Vec3) (h₁ : ∀ r ∈ Icc 0 t, ‖N₁ r v‖ ≤ b₁) (h₂ : ∀ r ∈ Icc 0 t, ‖N₂ r v‖ ≤ b₂) :
    ‖duhamelFn A κ G₀ N₁ N₂ t v‖ ≤ ‖G₀ v‖ + κ ^ 2 * b₁ + t * b₂ := by
  have h0 : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht⟩
  refine norm_duhamel_le A hκ ht v _ ((norm_nonneg _).trans (h₁ 0 h0)) ((norm_nonneg _).trans (h₂ 0 h0))
    fun r hr => (norm_add_le _ _).trans (add_le_add ?_ (h₂ r hr))
  rw [norm_smul, Real.norm_of_nonneg (collisionFreq_pos v).le]
  exact mul_le_mul_of_nonneg_left (h₁ r hr) (collisionFreq_pos v).le

/-- The tails of the formula are small, uniformly on `[0, T]`. -/
lemma duhamelFn_tail (A : SpaceAlgebra H) {κ T : ℝ} (hκ : 0 < κ) (hT : 0 ≤ T) (G₀ : VelY H)
    {N₁ N₂ : ℝ → VelY H} (h₁ : Continuous N₁) (h₂ : Continuous N₂) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set Vec3, IsCompact K ∧ ∀ t ∈ Icc 0 T, ∀ v ∉ K, ‖duhamelFn A κ G₀ N₁ N₂ t v‖ ≤ ε := by
  set δ : ℝ := ε / (1 + κ ^ 2 + T) with hδ
  have hpos : 0 < 1 + κ ^ 2 + T := by positivity
  have hδ0 : 0 < δ := div_pos hε hpos
  obtain ⟨K₀, hK₀, h0⟩ := exists_compact_tail (N := fun _ => G₀) (isCompact_Icc (a := (0 : ℝ)) (b := T))
    continuousOn_const hδ0
  obtain ⟨K₁, hK₁, h1⟩ := exists_compact_tail (isCompact_Icc (a := (0 : ℝ)) (b := T)) h₁.continuousOn hδ0
  obtain ⟨K₂, hK₂, h2⟩ := exists_compact_tail (isCompact_Icc (a := (0 : ℝ)) (b := T)) h₂.continuousOn hδ0
  refine ⟨K₀ ∪ K₁ ∪ K₂, (hK₀.union hK₁).union hK₂, fun t ht v hv => ?_⟩
  simp only [mem_union, not_or] at hv
  have hb := norm_duhamelFn_le A hκ ht.1 G₀ v
    (fun r hr => h1 r ⟨hr.1, hr.2.trans ht.2⟩ v hv.1.2) fun r hr => h2 r ⟨hr.1, hr.2.trans ht.2⟩ v hv.2
  have h3 := h0 t ht v hv.1.1
  have h4 : t * δ ≤ T * δ := mul_le_mul_of_nonneg_right ht.2 hδ0.le
  have h5 : (1 + κ ^ 2 + T) * δ = ε := by rw [hδ]; field_simp
  linarith

/-- The formula for `m⁴ g`, divided by the weight. -/
lemma weight_inv_smul_duhamelFn (A : SpaceAlgebra H) (κ : ℝ) (G₀ : VelY H) (N₁ N₂ : ℝ → VelY H) (t : ℝ)
    (v : Vec3) : (weightM v ^ 4)⁻¹ • duhamelFn A κ G₀ N₁ N₂ t v =
      Real.exp (-(collisionFreq v * t / κ ^ 2)) • A.shift ((t / κ) • v) (velFn G₀ v) +
        ∫ r in (0 : ℝ)..t, Real.exp (-(collisionFreq v * (t - r) / κ ^ 2)) •
          A.shift (((t - r) / κ) • v) (collisionFreq v • velFn (N₁ r) v + velFn (N₂ r) v) := by
  unfold duhamelFn velFn
  rw [smul_add, ← intervalIntegral.integral_smul, map_smul, smul_comm]
  congr 1
  refine intervalIntegral.integral_congr fun r _ => ?_
  rw [smul_comm (weightM v ^ 4)⁻¹, ← map_smul, smul_add, smul_comm (weightM v ^ 4)⁻¹ (collisionFreq v)]

/-- The path in `Y` for sources that are continuous on the whole line. -/
lemma duhamel_path_of_continuous (A : SpaceAlgebra H) {κ T : ℝ} (hκ : 0 < κ) (hT : 0 ≤ T) (G₀ : VelY H)
    {N₁ N₂ : ℝ → VelY H} (h₁ : Continuous N₁) (h₂ : Continuous N₂) :
    ∃ G : ℝ → VelY H, ContinuousOn G (Icc 0 T) ∧
      IsDuhamel A κ T G₀ (fun r v => collisionFreq v • velFn (N₁ r) v + velFn (N₂ r) v) G ∧
      ∀ t ∈ Icc 0 T, ∀ B₁ B₂ : ℝ, (∀ r ∈ Icc 0 t, ‖N₁ r‖ ≤ B₁) → (∀ r ∈ Icc 0 t, ‖N₂ r‖ ≤ B₂) →
        ‖G t‖ ≤ ‖G₀‖ + κ ^ 2 * B₁ + t * B₂ := by
  obtain ⟨G, hG, hGU⟩ := exists_path_of_tail (continuous_duhamelFn A κ G₀ h₁ h₂)
    fun ε hε => duhamelFn_tail A hκ hT G₀ h₁ h₂ hε
  refine ⟨G, hG, fun t ht v => ?_, fun t ht B₁ B₂ hB₁ hB₂ => ?_⟩
  · rw [← weight_inv_smul_duhamelFn, ← hGU t ht v]
    rfl
  · have h0 : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht.1⟩
    have hB₁0 : 0 ≤ B₁ := (norm_nonneg _).trans (hB₁ 0 h0)
    have hB₂0 : 0 ≤ B₂ := (norm_nonneg _).trans (hB₂ 0 h0)
    have ht0 := ht.1
    refine (VelY.norm_le (by positivity)).mpr fun v => ?_
    rw [hGU t ht v]
    have h := norm_duhamelFn_le A hκ ht.1 G₀ v (fun r hr => (norm_apply_le _ v).trans (hB₁ r hr))
      fun r hr => (norm_apply_le _ v).trans (hB₂ r hr)
    have h3 := norm_apply_le G₀ v
    linarith

end HardSphereFluctuations.Proofs.Background.LocalExistenceAux
