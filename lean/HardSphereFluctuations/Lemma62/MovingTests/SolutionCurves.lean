-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.CurveSolutions
public import HardSphereFluctuations.Lemma62.WeakGradient
public import HardSphereFluctuations.Lemma62.TimeRepresentatives
public import HardSphereFluctuations.Lemma62.MovingTests.Collision
public import HardSphereFluctuations.Lemma62.MovingTests.TestSpace
import Mathlib.Tactic

@[expose] public section

/-!
# An energy solution and its source as curves

The solution is a continuous curve in `L²(M)`, its part `Q h` is an `L²` curve in `L²(λ M)`, and the parts
of the source are `L²` curves in `L²(M)` and `L²(M/λ)`. The collision term is a bounded bilinear form
that is measurable in time.
-/

namespace HardSphereFluctuations.Lemma62.FunctionSolutions.MovingTestsAux

open scoped BigOperators ENNReal
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Spaces
open HardSphereFluctuations.Lemma62.Operators HardSphereFluctuations.Lemma62.EnergySpaces

/-! ### Norms -/

lemma weightedSqNorm_le_H1 (W : Vec3 → ℝ) (h : Vec3 → Vec3 → ℝ) :
    weightedSqNorm W h ≤ weightedH1SqNorm W h :=
  le_iInf₂ fun _ _ => le_self_add

lemma weightedSqNorm_le_energy (δ : ℝ) (h : Vec3 → Vec3 → ℝ) :
    weightedSqNorm unitMaxwellian h ≤ adjointEnergy δ h :=
  (weightedSqNorm_le_H1 _ h).trans le_self_add

lemma measurable_slice {t : ℝ} {h : ℝ → Vec3 → Vec3 → ℝ} (hm : IsMeasurableOn t h) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) t) : Measurable (Function.uncurry (h s)) :=
  hm.comp (measurable_const (a := (⟨s, hs⟩ : Set.Icc (0 : ℝ) t)) |>.prodMk measurable_id)

/-- The solution is a continuous curve in `L²(M dx dv)`. -/
lemma exists_solution_curve {κ t δ : ℝ} {F : ℝ → Vec3 → Vec3 → ℝ} {f : Vec3 → Vec3 → ℝ}
    {R h : ℝ → Vec3 → Vec3 → ℝ} (hh : IsEnergySolution κ t δ F f R h) :
    ∃ u : ℝ → HW unitMaxwellian, ContinuousOn u (Set.Icc (0 : ℝ) t) ∧
      ∀ s ∈ Set.Icc (0 : ℝ) t, (u s : Vec3 × Vec3 → ℝ) =ᵐ[phM] Function.uncurry (h s) := by
  have hex : ∀ s : ℝ, ∃ u : HW unitMaxwellian, s ∈ Set.Icc (0 : ℝ) t →
      (u : Vec3 × Vec3 → ℝ) =ᵐ[phM] Function.uncurry (h s) := by
    intro s
    by_cases hs : s ∈ Set.Icc (0 : ℝ) t
    · obtain ⟨u, hu⟩ := exists_hw_of_finite continuous_unitMaxwellian unitMaxwellian_pos
        (measurable_slice hh.measurable hs)
        ((weightedSqNorm_le_energy δ (h s)).trans_lt (hh.energy_lt_top s hs))
      exact ⟨u, fun _ => hu⟩
    · exact ⟨0, fun h' => absurd h' hs⟩
  choose u hu using hex
  refine ⟨u, fun s₀ hs₀ => ?_, hu⟩
  have hle : ∀ᶠ s in 𝓝[Set.Icc (0 : ℝ) t] s₀, ENNReal.ofReal (‖u s - u s₀‖ ^ 2) ≤
      adjointEnergy δ fun x v => h s x v - h s₀ x v := by
    filter_upwards [eventually_mem_nhdsWithin] with s hs
    rw [← weightedSqNorm_eq continuous_unitMaxwellian unitMaxwellian_pos (u s - u s₀)
      (h := fun x v => h s x v - h s₀ x v)]
    · exact weightedSqNorm_le_energy δ _
    · filter_upwards [coe_sub_ae continuous_unitMaxwellian unitMaxwellian_pos (u s) (u s₀), hu s hs,
        hu s₀ hs₀] with p e1 e2 e3
      rw [e1, e2, e3]; rfl
  have h1 : Tendsto (fun s => ENNReal.ofReal (‖u s - u s₀‖ ^ 2)) (𝓝[Set.Icc (0 : ℝ) t] s₀) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hh.continuous s₀ hs₀)
      (Eventually.of_forall fun _ => zero_le) hle
  have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
  rw [ENNReal.toReal_zero] at h2
  have h3 := (Real.continuous_sqrt.tendsto 0).comp h2
  rw [Real.sqrt_zero] at h3
  change Tendsto u (𝓝[Set.Icc (0 : ℝ) t] s₀) (𝓝 (u s₀))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine h3.congr fun s => ?_
  change Real.sqrt (ENNReal.ofReal (‖u s - u s₀‖ ^ 2)).toReal = _
  rw [ENNReal.toReal_ofReal (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- The part `Q h` of the solution is an `L²` curve in `L²(λ M dx dv)`. -/
lemma exists_dissipation_curve {κ t δ : ℝ} {F : ℝ → Vec3 → Vec3 → ℝ} {f : Vec3 → Vec3 → ℝ}
    {R h : ℝ → Vec3 → Vec3 → ℝ} (hh : IsEnergySolution κ t δ F f R h) :
    ∃ q : ℝ → VW unitMaxwellian, MemLp q 2 (timeVol t) ∧ ∀ᵐ s ∂(timeVol t),
      (q s : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => projOrthXV (h s) p.1 p.2 := by
  obtain ⟨q, hq⟩ := exists_lp_hw_of_finite continuous_freq_mul_unitMaxwellian freqM_pos
    (isMeasurableOn_projOrthXV hh.measurable).1
    ((lintegral_mono fun s => (weightedSqNorm_le_H1 _ _).trans le_self_add).trans_lt
      hh.dissipation_lt_top)
  exact ⟨q, Lp.memLp q, hq⟩

lemma M_div_freq_pos (v : Vec3) : 0 < unitMaxwellian v / collisionFreq v :=
  div_pos (unitMaxwellian_pos v) (collisionFreq_pos v)

/-- The two parts of the source are `L²` curves in `L²(M dx dv)` and `L²(M/λ dx dv)`. -/
lemma exists_source_curves {κ t : ℝ} (hκ : 0 < κ) {R : ℝ → Vec3 → Vec3 → ℝ} (hR : IsMeasurableOn t R)
    (hcost : adjointSourceCost κ t R < ⊤) :
    ∃ (p : ℝ → HW unitMaxwellian) (r : ℝ → HW (fun v => unitMaxwellian v / collisionFreq v)),
      MemLp p 2 (timeVol t) ∧ MemLp r 2 (timeVol t) ∧
      (∀ᵐ s ∂(timeVol t), (p s : Vec3 × Vec3 → ℝ) =ᵐ[phM]
        Function.uncurry (projInvariantsXV (R s))) ∧
      ∀ᵐ s ∂(timeVol t), (r s : Vec3 × Vec3 → ℝ) =ᵐ[phM] Function.uncurry (projOrthXV (R s)) := by
  obtain ⟨h1, h2⟩ := ENNReal.add_lt_top.mp hcost
  have hκ2 : ENNReal.ofReal (κ ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have h3 : ∫⁻ s in Set.Icc (0 : ℝ) t,
      (weightedH1SqNorm (fun v => unitMaxwellian v / collisionFreq v) (projOrthXV (R s)) +
        weightedSqNorm (fun v => halfMaxwellian v / collisionFreq v) (projOrthXV (R s))) < ⊤ := by
    rcases ENNReal.mul_lt_top_iff.mp h2 with h | h | h
    · exact h.2
    · exact absurd h hκ2
    · rw [h]; exact ENNReal.zero_lt_top
  obtain ⟨p, hp⟩ := exists_lp_hw_of_finite continuous_unitMaxwellian unitMaxwellian_pos
    (isMeasurableOn_projOrthXV hR).2
    ((lintegral_mono fun s => weightedSqNorm_le_H1 _ _).trans_lt h1)
  obtain ⟨r, hr⟩ := exists_lp_hw_of_finite continuous_unitMaxwellian_div_freq M_div_freq_pos
    (isMeasurableOn_projOrthXV hR).1
    ((lintegral_mono fun s => (weightedSqNorm_le_H1 _ _).trans le_self_add).trans_lt h3)
  exact ⟨p, r, Lp.memLp p, Lp.memLp r, hp, hr⟩

/-! ### The collision form -/

/-- The collision term of the equation is a bounded bilinear form that is measurable in time. -/
lemma exists_collision_form {T G C_F κ t : ℝ} (ht : 0 ≤ t) (htT : t ≤ T)
    {F g : ℝ → Vec3 → Vec3 → ℝ} (hBG : Assembly.IsTheorem41Background T G C_F κ F g) :
    ∃ (b : ℝ → VW unitMaxwellian →L[ℝ] VW unitMaxwellian →L[ℝ] ℝ) (K : ℝ), 0 ≤ K ∧
      (∀ s x y, |b s x y| ≤ K * ‖x‖ * ‖y‖) ∧ (∀ x y, Measurable fun s => b s x y) ∧
      ∀ s ∈ Set.Icc (0 : ℝ) t, ∀ (h ψ : Vec3 → Vec3 → ℝ) (q w : VW unitMaxwellian),
        (q : Vec3 × Vec3 → ℝ) =ᵐ[phM] (fun p => projOrthXV h p.1 p.2) →
        (w : Vec3 × Vec3 → ℝ) =ᵐ[phM] (fun p => ψ p.1 p.2) →
        ∫ p : Vec3 × Vec3, unitMaxwellian p.2 * adjointCollision (F s) h p.1 p.2 * ψ p.1 p.2 ∂phM =
          b s q w := by
  obtain ⟨hF, -, -, hgc, -, -, hgb, -⟩ := hBG
  set τ : ℝ → ℝ := fun s => max 0 (min t s) with hτ
  have hτc : Continuous τ := by rw [hτ]; fun_prop
  have hτm : ∀ s, τ s ∈ Set.Icc (0 : ℝ) T := fun s =>
    ⟨le_max_left _ _, (max_le ht (min_le_left _ _)).trans htT⟩
  have hτe : ∀ s ∈ Set.Icc (0 : ℝ) t, τ s = s := fun s hs => by
    simp only [hτ]
    rw [min_eq_right hs.2, max_eq_right hs.1]
  have hg : ∀ s, GB G (g (τ s)) := fun s => gb_of_continuous hgc (τ s) (hgb _ (hτm s))
  have hgm : Measurable fun q : ℝ × (Vec3 × Vec3) => g (τ q.1) q.2.1 q.2.2 :=
    (hgc.comp ((hτc.comp continuous_fst).prodMk continuous_snd)).measurable
  have hG : 0 ≤ G := (hg 0).nn
  refine ⟨fun s => κ • pF collW_M (hg s) - lF collW_M, |κ| * (Cb * G) + CL,
    add_nonneg (mul_nonneg (abs_nonneg _) (mul_nonneg Cb_nn hG)) CL_nn, fun s x y => ?_,
    fun x y => ?_, fun s hs h ψ q w hq hw => ?_⟩
  · have h1 := pF_le collW_M (hg s) x y
    have h2 := lF_le collW_M x y
    change |κ * pF collW_M (hg s) x y - lF collW_M x y| ≤ _
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have h3 := mul_le_mul_of_nonneg_left h1 (abs_nonneg κ)
    linarith
  · exact ((meas_pF_fixed collW_M hg hgm x y).const_mul κ).sub_const _
  · have h1 : ∀ x v, F s x v = unitMaxwellian v + κ * halfMaxwellian v * g (τ s) x v := fun x v => by
      rw [hτe s hs]
      exact hF s ⟨hs.1, hs.2.trans htT⟩ x v
    have h2 := (pairing_split collW_M (hg s) h1 (Q := projOrthXV h) (ψ := ψ) hq hw).2
    simp only [adjointCollision_projOrth] at h2
    exact h2

/-! ### The multipliers -/

/-- Division by `M` represents the pairing with functions in `L²(M)`. -/
lemma exists_pairing_M : ∃ TM : HW testW →L[ℝ] HW unitMaxwellian,
    ∀ (a : HW unitMaxwellian) (ψ : HW testW) (A k : Vec3 × Vec3 → ℝ),
      (a : Vec3 × Vec3 → ℝ) =ᵐ[phM] A → (ψ : Vec3 × Vec3 → ℝ) =ᵐ[phM] k →
      Integrable (fun p => A p * k p) phM ∧ inner ℝ a (TM ψ) = ∫ p, A p * k p ∂phM := by
  obtain ⟨C, hC, hb⟩ := testW_bounds
  have h := wcomp_test continuous_unitMaxwellian unitMaxwellian_pos
    (ρ := fun v => (unitMaxwellian v)⁻¹)
    (continuous_unitMaxwellian.inv₀ fun v => (unitMaxwellian_pos v).ne') hC (fun v => by
      have hM := (unitMaxwellian_pos v).ne'
      refine le_trans (le_of_eq ?_) (hb v).1
      field_simp)
  exact ⟨wcompL h, fun a ψ A k ha hψ => pairing_eq continuous_unitMaxwellian unitMaxwellian_pos
    (fun v => mul_inv_cancel₀ (unitMaxwellian_pos v).ne') h ha hψ⟩

/-- Multiplication by `λ/M` represents the pairing with functions in `L²(M/λ)`. -/
lemma exists_pairing_dual :
    ∃ TR : HW testW →L[ℝ] HW (fun v => unitMaxwellian v / collisionFreq v),
      ∀ (a : HW (fun v => unitMaxwellian v / collisionFreq v)) (ψ : HW testW) (A k : Vec3 × Vec3 → ℝ),
        (a : Vec3 × Vec3 → ℝ) =ᵐ[phM] A → (ψ : Vec3 × Vec3 → ℝ) =ᵐ[phM] k →
        Integrable (fun p => A p * k p) phM ∧ inner ℝ a (TR ψ) = ∫ p, A p * k p ∂phM := by
  obtain ⟨C, hC, hb⟩ := testW_bounds
  have h := wcomp_test continuous_unitMaxwellian_div_freq M_div_freq_pos
    (ρ := fun v => collisionFreq v * (unitMaxwellian v)⁻¹)
    (continuous_collisionFreq.mul
      (continuous_unitMaxwellian.inv₀ fun v => (unitMaxwellian_pos v).ne')) hC (fun v => by
      have hM := (unitMaxwellian_pos v).ne'
      have hL := (collisionFreq_pos v).ne'
      refine le_trans (le_of_eq ?_) (hb v).2
      field_simp)
  exact ⟨wcompL h, fun a ψ A k ha hψ => pairing_eq continuous_unitMaxwellian_div_freq M_div_freq_pos
    (fun v => by
      have hM := (unitMaxwellian_pos v).ne'
      have hL := (collisionFreq_pos v).ne'
      change unitMaxwellian v / collisionFreq v * (collisionFreq v * (unitMaxwellian v)⁻¹) = 1
      field_simp) h ha hψ⟩

/-- Division by `M` from the tests to `L²(λ M)`. -/
lemma exists_div_M : ∃ TV : HW testW →L[ℝ] VW unitMaxwellian,
    ∀ (ψ : HW testW) (k : Vec3 × Vec3 → ℝ), (ψ : Vec3 × Vec3 → ℝ) =ᵐ[phM] k →
      (TV ψ : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => (unitMaxwellian p.2)⁻¹ * k p := by
  obtain ⟨C, hC, hb⟩ := testW_bounds
  have h := wcomp_test continuous_freq_mul_unitMaxwellian freqM_pos
    (ρ := fun v => (unitMaxwellian v)⁻¹)
    (continuous_unitMaxwellian.inv₀ fun v => (unitMaxwellian_pos v).ne') hC (fun v => by
      have hM := (unitMaxwellian_pos v).ne'
      refine le_trans (le_of_eq ?_) (hb v).2
      field_simp)
  exact ⟨wcompL h, fun ψ k hψ => ae_of_phW continuous_freq_mul_unitMaxwellian freqM_pos
    (wcompL_coe_of h (ae_to_phW testW hψ))⟩

end HardSphereFluctuations.Lemma62.FunctionSolutions.MovingTestsAux
