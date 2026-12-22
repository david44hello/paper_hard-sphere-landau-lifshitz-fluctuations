-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.Background
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Transport along the characteristics

A classical solution of the Boltzmann equation is differentiable along the lines `r ↦ (r, z + r v / κ)`, and its
derivative there is `κ⁻² 𝒞(F, F)`. A differential inequality that is needed only where the function is positive
integrates to a bound.
-/

namespace HardSphereFluctuations.Proofs.Background.PositivityAux

open scoped BigOperators
open MeasureTheory Set

/-! ### A comparison lemma on the line -/

/-- If `ψ(a) ≤ 0` and `ψ' ≤ g` wherever `ψ > 0`, with `g ≥ 0` continuous, then `ψ(t) ≤ ∫_a^t g`. -/
lemma le_integral_of_deriv_le {a t : ℝ} (hat : a ≤ t) {ψ ψ' g : ℝ → ℝ} (hψ : ContinuousOn ψ (Icc a t))
    (hψ' : ∀ r ∈ Ico a t, HasDerivWithinAt ψ (ψ' r) (Ici r) r) (h0 : ψ a ≤ 0) (hg : Continuous g)
    (hg0 : ∀ r, 0 ≤ g r) (hle : ∀ r ∈ Ico a t, 0 < ψ r → ψ' r ≤ g r) : ψ t ≤ ∫ r in a..t, g r := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hd : 0 < t - a + 1 := by linarith
  set δ : ℝ := ε / (t - a + 1) with hδ
  have hδ0 : 0 < δ := div_pos hε hd
  have hB : ∀ r, HasDerivAt (fun s => δ * (s - a + 1) + ∫ u in a..s, g u) (δ + g r) r := fun r => by
    have h1 : HasDerivAt (fun s : ℝ => δ * (s - a + 1)) (δ * 1) r :=
      (((hasDerivAt_id r).sub_const a).add_const 1).const_mul δ
    rw [mul_one] at h1
    exact h1.add (hg.integral_hasStrictDerivAt a r).hasDerivAt
  have key := image_le_of_deriv_right_lt_deriv_boundary hψ hψ' (B := fun s => δ * (s - a + 1) + ∫ u in a..s, g u)
    (B' := fun r => δ + g r) (by simp only [intervalIntegral.integral_same]; nlinarith) hB
    (fun r hr hr' => by
      have h1 : 0 ≤ ∫ u in a..r, g u := intervalIntegral.integral_nonneg hr.1 fun u _ => hg0 u
      have h2 : 0 < δ * (r - a + 1) := mul_pos hδ0 (by linarith [hr.1])
      have h3 := hle r hr (by rw [hr']; linarith)
      linarith) (right_mem_Icc.mpr hat)
  have h4 : δ * (t - a + 1) = ε := div_mul_cancel₀ ε hd.ne'
  simp only [h4] at key
  linarith

/-! ### The chain rule along a line -/

/-- A function with partial derivatives `ft` in `t` and `fx` in `x`, with `fx` jointly continuous, is
differentiable along the lines `r ↦ (r, z + r c)`. -/
lemma hasDerivWithinAt_line {T : ℝ} {f ft : ℝ → Vec3 → ℝ} {fx : ℝ → Vec3 → Vec3 →L[ℝ] ℝ}
    (hfx : ContinuousOn (fun q : ℝ × Vec3 => fx q.1 q.2) (Icc 0 T ×ˢ univ))
    (hft : ∀ t ∈ Icc 0 T, ∀ x, HasDerivWithinAt (fun r => f r x) (ft t x) (Icc 0 T) t)
    (hx : ∀ t ∈ Icc 0 T, ∀ x, HasFDerivAt (f t) (fx t x) x) (z c : Vec3) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun r => f r (z + r • c)) (ft t (z + t • c) + fx t (z + t • c) c) (Icc 0 T) t := by
  set y₀ : Vec3 := z + t • c with hy₀
  set L := fx t y₀ with hL
  have hG : HasDerivWithinAt (fun r => f r (z + r • c) - f r y₀) (L c) (Icc 0 T) t := by
    rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    have hc : 0 < ‖c‖ + 1 := by positivity
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp (hfx (t, y₀) ⟨ht, mem_univ _⟩)
      (ε / (‖c‖ + 1)) (div_pos hε hc)
    have hnear : ∀ᶠ r in nhdsWithin t (Icc 0 T), dist r t < δ / (‖c‖ + 1) :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds t (div_pos hδ hc))
    filter_upwards [hnear, self_mem_nhdsWithin] with r hr hrT
    have hmul : dist r t * (‖c‖ + 1) < δ := (lt_div_iff₀ hc).mp hr
    have hdiff : z + r • c - y₀ = (r - t) • c := by rw [hy₀, sub_smul]; abel
    have hrδ : dist r t < δ := lt_of_le_of_lt (by nlinarith [norm_nonneg c, dist_nonneg (x := r) (y := t)]) hmul
    have hyr : z + r • c ∈ Metric.ball y₀ δ := by
      rw [Metric.mem_ball, dist_eq_norm, hdiff, norm_smul, ← dist_eq_norm]
      exact lt_of_le_of_lt (by nlinarith [norm_nonneg c, dist_nonneg (x := r) (y := t)]) hmul
    have hmv := (convex_ball y₀ δ).norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := f r) (f' := fx r) (φ := L)
      (C := ε / (‖c‖ + 1)) (fun y _ => (hx r hrT y).hasFDerivWithinAt)
      (fun y hy => by
        rw [← dist_eq_norm]
        exact (hball (x := (r, y)) ⟨hrT, mem_univ _⟩ (by rw [Prod.dist_eq]; exact max_lt hrδ hy)).le)
      (Metric.mem_ball_self hδ) hyr
    rw [hdiff, map_smul, norm_smul] at hmv
    have hzero : f t (z + t • c) - f t y₀ = 0 := sub_self _
    rw [hzero, sub_zero]
    refine hmv.trans ?_
    have h1 : ε / (‖c‖ + 1) * ‖c‖ ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hc]
      nlinarith [norm_nonneg c]
    calc ε / (‖c‖ + 1) * (‖r - t‖ * ‖c‖) = ε / (‖c‖ + 1) * ‖c‖ * ‖r - t‖ := by ring
      _ ≤ ε * ‖r - t‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  have h := (hft t ht y₀).add hG
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_) ?_
  · simp
  · simp

/-- Along a characteristic a classical solution has the derivative `κ⁻² 𝒞(F, F)`. -/
lemma hasDerivWithinAt_characteristic {κ T : ℝ} {F : ℝ → Vec3 → Vec3 → ℝ}
    (h : IsClassicalBoltzmannSolution κ T F) (z v : Vec3) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun r => F r (z + r • κ⁻¹ • v) v)
      ((κ ^ 2)⁻¹ * collisionIntegral (F t (z + t • κ⁻¹ • v)) v) (Icc 0 T) t := by
  obtain ⟨Ft, Fx, -, hFx, heq⟩ := h.equation
  have hslice : ContinuousOn (fun q : ℝ × Vec3 => Fx q.1 q.2 v) (Icc 0 T ×ˢ univ) := by
    have hmap : Continuous (fun q : ℝ × Vec3 => (q.1, q.2, v)) := by fun_prop
    exact hFx.comp hmap.continuousOn fun q hq => ⟨hq.1, mem_univ _⟩
  have hcont : ContinuousOn (fun q : ℝ × Vec3 =>
      ∑ i : Fin 3, Fx q.1 q.2 v i • (ContinuousLinearMap.proj i : Vec3 →L[ℝ] ℝ)) (Icc 0 T ×ˢ univ) :=
    continuousOn_finsetSum _ fun i _ =>
      ((continuous_apply i).comp_continuousOn hslice).smul continuousOn_const
  have hd := hasDerivWithinAt_line (f := fun r x => F r x v) (ft := fun r x => Ft r x v)
    (fx := fun r x => ∑ i : Fin 3, Fx r x v i • (ContinuousLinearMap.proj i : Vec3 →L[ℝ] ℝ)) hcont
    (fun r hr x => (heq r hr x v).1) (fun r hr x => (heq r hr x v).2.1) z (κ⁻¹ • v) ht
  refine hd.congr_deriv ?_
  rw [← (heq t ht (z + t • κ⁻¹ • v) v).2.2]
  congr 1
  simp only [dot3, Fin.sum_univ_three, add_apply, smul_apply,
    ContinuousLinearMap.proj_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The comparison lemma in the form used along the characteristics. -/
lemma le_mul_integral_of_deriv_le {T K a t β : ℝ} (ha : a ∈ Icc 0 T) (ht : t ∈ Icc a T) (hK : 0 ≤ K) (v : Vec3)
    {ψ ψ' : ℝ → ℝ} (hψ : ∀ r ∈ Icc 0 T, HasDerivWithinAt ψ (ψ' r) (Icc 0 T) r) (h0 : ψ a ≤ 0)
    (hle : ∀ r ∈ Icc a t, 0 < ψ r →
      ψ' r ≤ K * (weightM v * Real.exp (-((1 / 5 - β * (r - a)) * normSq3 v)))) :
    ψ t ≤ K * ∫ r in a..t, weightM v * Real.exp (-((1 / 5 - β * (r - a)) * normSq3 v)) := by
  have hsub : Icc a t ⊆ Icc 0 T := Icc_subset_Icc ha.1 ht.2
  rw [← intervalIntegral.integral_const_mul]
  refine le_integral_of_deriv_le ht.1 (ψ' := ψ')
    (fun r hr => ((hψ r (hsub hr)).continuousWithinAt).mono hsub) (fun r hr => ?_) h0 (by fun_prop)
    (fun r => mul_nonneg hK (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le))
    fun r hr => hle r (Ico_subset_Icc_self hr)
  refine (hψ r (hsub (Ico_subset_Icc_self hr))).mono_of_mem_nhdsWithin ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iic_mem_nhds (hr.2.trans_le ht.2))] with s hs hs'
  exact ⟨(ha.1.trans hr.1).trans hs, hs'⟩

end HardSphereFluctuations.Proofs.Background.PositivityAux
