-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Fluctuation.Setting
public import HardSphereFluctuations.Proofs.Fluctuation.Volterra
public import HardSphereFluctuations.Proofs.Fluctuation.BackwardFluid.Estimates

@[expose] public section

/-!
# The backward equations (6.12)-(6.13)

Existence, uniqueness and the bounds in every `H^n(ℝ³)`, with constants that depend only on the background and `T`.
The pressure is `q = -Δ⁻¹ ∇ · {(u · ∇) w + (∇w)ᵀ u + θ ∇φ}`. The braces are products of two functions of `L²`, so their
Fourier transform is bounded, and `|k|⁻¹` is square integrable near `0` in dimension three.
-/

namespace HardSphereFluctuations.Proofs.Fluctuation

open scoped BigOperators ENNReal
open MeasureTheory Set
open BackwardFluidAux

section

variable {ν D T : ℝ} {u : ℝ → Vec3 → Vec3} {θ p : ℝ → Vec3 → ℝ}

theorem backward_exists (hν : 0 < ν) (hD : 0 < D) (hfluid : IsStrongFluidSolution ν D T u θ p) {t : ℝ}
    (ht : t ∈ Icc 0 T) {w₁ : Vec3 → Vec3} {φ₁ : Vec3 → ℝ} (h₁ : IsSmoothPair w₁ φ₁) :
    ∃ z, IsBackwardFluid ν D u θ t w₁ φ₁ z := by
  rcases ht.1.eq_or_lt with rfl | h0
  · exact exists_backward_zero h₁
  · obtain ⟨c, c', hc⟩ := exists_fluidData (h0.trans_le ht.2) hfluid
    exact exists_backward_pos hν hD hc h0 ht.2 h₁

/-- Uniqueness. For `t = 0` the equations hold trivially at the only time, and the pressure is not determined. -/
theorem backward_unique (hν : 0 < ν) (hD : 0 < D) (hfluid : IsStrongFluidSolution ν D T u θ p) {t : ℝ}
    (ht : t ∈ Icc 0 T) {w₁ : Vec3 → Vec3} {φ₁ : Vec3 → ℝ} {z z' : BackwardPair}
    (hz : IsBackwardFluid ν D u θ t w₁ φ₁ z) (hz' : IsBackwardFluid ν D u θ t w₁ φ₁ z') :
    ∀ s ∈ Icc 0 t, z.w s = z'.w s ∧ z.φ s = z'.φ s ∧ (0 < t → z.q s = z'.q s) := by
  intro s hs
  rcases ht.1.eq_or_lt with rfl | h0
  · obtain rfl : s = 0 := le_antisymm hs.2 hs.1
    exact ⟨funext fun x => (hz.terminal_w x).trans (hz'.terminal_w x).symm,
      funext fun x => (hz.terminal_φ x).trans (hz'.terminal_φ x).symm, fun h => absurd h (lt_irrefl 0)⟩
  · have hT := h0.trans_le ht.2
    obtain ⟨c, c', hc⟩ := exists_fluidData hT hfluid
    obtain ⟨S, K, S', H⟩ := exists_pairHeat hν hD
    obtain ⟨Z, hZ, hsol, hq⟩ := exists_curves hc h0 ht.2 hz
    obtain ⟨Z', hZ', hsol', hq'⟩ := exists_curves hc h0 ht.2 hz'
    have h1 := hsol.unique H hT hc.curve.isCoefCurve ht hsol' le_rfl
      ((terminal_represents h0.le hz hZ 2).ext le_rfl (terminal_represents h0.le hz' hZ' 2)) s hs
    have h2 := (hZ 2).2 s hs
    have h3 := (hZ' 2).2 s hs
    rw [← h1] at h3
    refine ⟨funext fun x => funext fun i => ((h2 x).1 i).symm.trans ((h3 x).1 i),
      funext fun x => (h2 x).2.symm.trans (h3 x).2, fun _ => funext fun x => ?_⟩
    rw [← hq 2 le_rfl s hs x, ← hq' 2 le_rfl s hs x, h1]

/-- The bounds in `H^n`, uniform in the terminal time and in `s`. -/
theorem backward_size (hν : 0 < ν) (hD : 0 < D) (hfluid : IsStrongFluidSolution ν D T u θ p) {n : ℕ}
    (hn : 2 ≤ n) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ (w₁ : Vec3 → Vec3) (φ₁ : Vec3 → ℝ) (z : BackwardPair)
      (N : ℝ), IsBackwardFluid ν D u θ t w₁ φ₁ z → PairSize n w₁ φ₁ N → ∀ s ∈ Icc 0 t,
        PairSize n (z.w s) (z.φ s) (C * N) ∧ (0 < t → SobolevSize n (z.q s) (C * N)) := by
  have hzero : ∀ {C : ℝ}, 1 ≤ C → ∀ (w₁ : Vec3 → Vec3) (φ₁ : Vec3 → ℝ) (z : BackwardPair) (N : ℝ),
      IsBackwardFluid ν D u θ 0 w₁ φ₁ z → PairSize n w₁ φ₁ N → ∀ s ∈ Icc (0 : ℝ) 0,
        PairSize n (z.w s) (z.φ s) (C * N) ∧ ((0 : ℝ) < 0 → SobolevSize n (z.q s) (C * N)) := by
    intro C hC w₁ φ₁ z N hz hN s hs
    obtain rfl : s = 0 := le_antisymm hs.2 hs.1
    obtain ⟨y, hy, hyN⟩ := exists_represents hN
    rw [show z.w 0 = w₁ from funext hz.terminal_w, show z.φ 0 = φ₁ from funext hz.terminal_φ]
    exact ⟨hy.pairSize (hyN.trans (le_mul_of_one_le_left (PairSize.nonneg hN) hC)),
      fun h => absurd h (lt_irrefl 0)⟩
  rcases lt_or_ge 0 T with hT | hT
  · obtain ⟨c, c', hc⟩ := exists_fluidData hT hfluid
    obtain ⟨C, hC, h⟩ := exists_size_pos hν hD hT hc hn
    have hC1 : 0 ≤ C + 1 := by linarith
    refine ⟨C + 1, hC1, fun t ht w₁ φ₁ z N hz hN s hs => ?_⟩
    rcases ht.1.eq_or_lt with rfl | h0
    · exact hzero (by linarith) w₁ φ₁ z N hz hN s hs
    · obtain ⟨Z, hZ, hsol, hq⟩ := exists_curves hc h0 ht.2 hz
      have h1 := h t h0 ht.2 Z hsol s hs
      have h2 : C * ‖Z n t‖ ≤ (C + 1) * N :=
        mul_le_mul (by linarith) (norm_terminal_le h0.le hn hz hZ hN) (norm_nonneg _) hC1
      exact ⟨((hZ n).2 s hs).pairSize (h1.1.trans h2), fun _ => ⟨_, hq n hn s hs, h1.2.trans h2⟩⟩
  · refine ⟨1, zero_le_one, fun t ht w₁ φ₁ z N hz hN s hs => ?_⟩
    obtain rfl : t = 0 := le_antisymm (ht.2.trans hT) ht.1
    exact hzero le_rfl w₁ φ₁ z N hz hN s hs

/-- The time derivatives cost two orders. -/
theorem backward_deriv (hν : 0 < ν) (hD : 0 < D) (hfluid : IsStrongFluidSolution ν D T u θ p) {n : ℕ}
    (hn : 2 ≤ n) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ (w₁ : Vec3 → Vec3) (φ₁ : Vec3 → ℝ) (z : BackwardPair)
      (N : ℝ), IsBackwardFluid ν D u θ t w₁ φ₁ z → PairSize (n + 2) w₁ φ₁ N →
        ∃ z' : BackwardPair, ∀ s ∈ Icc 0 t,
          PairSize n (z'.w s) (z'.φ s) (C * N) ∧ SobolevSize n (z'.q s) (C * N) ∧ ∀ x : Vec3,
            (∀ i : Fin 3, HasDerivWithinAt (fun r => z.w r x i) (z'.w s x i) (Icc 0 t) s) ∧
            HasDerivWithinAt (fun r => z.φ r x) (z'.φ s x) (Icc 0 t) s ∧
            HasDerivWithinAt (fun r => z.q r x) (z'.q s x) (Icc 0 t) s := by
  have hzero : ∀ {C N : ℝ} (z : BackwardPair), 0 ≤ C * N → ∃ z' : BackwardPair, ∀ s ∈ Icc (0 : ℝ) 0,
      PairSize n (z'.w s) (z'.φ s) (C * N) ∧ SobolevSize n (z'.q s) (C * N) ∧ ∀ x : Vec3,
        (∀ i : Fin 3, HasDerivWithinAt (fun r => z.w r x i) (z'.w s x i) (Icc 0 0) s) ∧
        HasDerivWithinAt (fun r => z.φ r x) (z'.φ s x) (Icc 0 0) s ∧
        HasDerivWithinAt (fun r => z.q r x) (z'.q s x) (Icc 0 0) s := by
    intro C N z hCN
    have h0 : SobolevSize n (fun _ => 0) (C * N) := ⟨0, eval_zero hn, by rwa [norm_zero]⟩
    exact ⟨⟨fun _ _ _ => 0, fun _ _ => 0, fun _ _ => 0⟩, fun s _ => ⟨⟨fun _ => h0, h0⟩, h0, fun x =>
      ⟨fun i => hasDerivWithinAt_Icc_zero, hasDerivWithinAt_Icc_zero, hasDerivWithinAt_Icc_zero⟩⟩⟩
  rcases lt_or_ge 0 T with hT | hT
  · obtain ⟨c, c', hc⟩ := exists_fluidData hT hfluid
    obtain ⟨C, hC, h⟩ := exists_deriv_pos hν hD hT hc hn
    refine ⟨C, hC, fun t ht w₁ φ₁ z N hz hN => ?_⟩
    rcases ht.1.eq_or_lt with rfl | h0
    · exact hzero z (mul_nonneg hC (PairSize.nonneg hN))
    · obtain ⟨Z, hZ, hsol, hq⟩ := exists_curves hc h0 ht.2 hz
      have h2 := mul_le_mul_of_nonneg_left
        (norm_terminal_le h0.le (le_succ_two (le_succ_two hn)) hz hZ hN) hC
      refine ⟨⟨fun s x i => ((solDeriv ν D hn c Z s).1 i).eval x, fun s x => (solDeriv ν D hn c Z s).2.eval x,
        fun s x => (presDeriv ν D hn c c' Z s).eval x⟩, fun s hs => ?_⟩
      have h1 := h t h0 ht.2 Z hsol s hs
      have h3 := hsol.deriv n hn s hs
      refine ⟨Represents.pairSize (fun x => ⟨fun i => rfl, rfl⟩) (h1.1.trans h2), ⟨_, fun x => rfl, h1.2.trans h2⟩,
        fun x => ⟨fun i => ?_, ?_, ?_⟩⟩
      · exact hasDeriv_eval (f := fun r x => z.w r x i) hn hs
          ((velC n i).hasFDerivAt.comp_hasDerivWithinAt s h3) (fun r hr x => ((hZ n).2 r hr x).1 i) x
      · exact hasDeriv_eval (f := z.φ) hn hs
          ((tempC n).hasFDerivAt.comp_hasDerivWithinAt s h3) (fun r hr x => ((hZ n).2 r hr x).2) x
      · exact hasDeriv_eval (f := z.q) hn hs (hasDeriv_pres hc ht.2 hsol hn hs) (hq n hn) x
  · refine ⟨1, zero_le_one, fun t ht w₁ φ₁ z N hz hN => ?_⟩
    obtain rfl : t = 0 := le_antisymm (ht.2.trans hT) ht.1
    exact hzero z (mul_nonneg zero_le_one (PairSize.nonneg hN))

/-- The solution is Lipschitz in time with values in `H^n`. -/
theorem backward_lipschitz (hν : 0 < ν) (hD : 0 < D) (hfluid : IsStrongFluidSolution ν D T u θ p) {n : ℕ}
    (hn : 2 ≤ n) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ (w₁ : Vec3 → Vec3) (φ₁ : Vec3 → ℝ) (z : BackwardPair)
      (N : ℝ), IsBackwardFluid ν D u θ t w₁ φ₁ z → PairSize (n + 2) w₁ φ₁ N → ∀ s ∈ Icc 0 t, ∀ r ∈ Icc 0 t,
        PairSize n (fun x i => z.w s x i - z.w r x i) (fun x => z.φ s x - z.φ r x) (C * |s - r| * N) := by
  have hzero : ∀ (C N : ℝ) (z : BackwardPair), ∀ s ∈ Icc (0 : ℝ) 0, ∀ r ∈ Icc (0 : ℝ) 0,
      PairSize n (fun x i => z.w s x i - z.w r x i) (fun x => z.φ s x - z.φ r x) (C * |s - r| * N) := by
    intro C N z s hs r hr
    obtain rfl : s = 0 := le_antisymm hs.2 hs.1
    obtain rfl : r = 0 := le_antisymm hr.2 hr.1
    simp only [sub_self, abs_zero, mul_zero, zero_mul]
    exact ⟨fun _ => ⟨0, eval_zero hn, norm_zero.le⟩, 0, eval_zero hn, norm_zero.le⟩
  rcases lt_or_ge 0 T with hT | hT
  · obtain ⟨c, c', hc⟩ := exists_fluidData hT hfluid
    obtain ⟨C, hC, h⟩ := exists_deriv_pos hν hD hT hc hn
    refine ⟨C, hC, fun t ht w₁ φ₁ z N hz hN s hs r hr => ?_⟩
    rcases ht.1.eq_or_lt with rfl | h0
    · exact hzero C N z s hs r hr
    · obtain ⟨Z, hZ, hsol, _⟩ := exists_curves hc h0 ht.2 hz
      have h2 := mul_le_mul_of_nonneg_left
        (norm_terminal_le h0.le (le_succ_two (le_succ_two hn)) hz hZ hN) hC
      have h3 := norm_sol_sub_le hsol hn (fun a ha => (h t h0 ht.2 Z hsol a ha).1.trans h2) hs hr
      refine (((hZ n).2 s hs).sub hn ((hZ n).2 r hr)).pairSize (h3.trans (le_of_eq ?_))
      ring
  · refine ⟨0, le_rfl, fun t ht w₁ φ₁ z N _ _ => ?_⟩
    obtain rfl : t = 0 := le_antisymm (ht.2.trans hT) ht.1
    exact hzero 0 N z

/-- A solution on `[0, t]` is a solution on `[0, s]` with its value at `s` as terminal value. -/
theorem backward_restrict {t s : ℝ} (hs : s ∈ Icc 0 t) {w₁ : Vec3 → Vec3} {φ₁ : Vec3 → ℝ} {z : BackwardPair}
    (hz : IsBackwardFluid ν D u θ t w₁ φ₁ z) : IsBackwardFluid ν D u θ s (z.w s) (z.φ s) z := by
  have hsub : Icc 0 s ⊆ Icc 0 t := Icc_subset_Icc_right hs.2
  have hcurve : ∀ {f : ℝ → Vec3 → ℝ}, IsSobolevCurve t f → IsSobolevCurve s f := fun hf n => by
    obtain ⟨U, hU, he⟩ := hf n
    exact ⟨U, hU.mono hsub, fun r hr => he r (hsub hr)⟩
  exact ⟨fun i => hcurve (hz.sobolev_w i), hcurve hz.sobolev_φ, hcurve hz.sobolev_q, fun _ => rfl, fun _ => rfl,
    fun r hr => hz.divergence_free r (hsub hr), fun r hr x i => (hz.velocity r (hsub hr) x i).mono hsub,
    fun r hr x => (hz.temperature r (hsub hr) x).mono hsub⟩

/-- Linear combinations of solutions are solutions. -/
theorem backward_combination {t : ℝ} {w₁ w₂ : Vec3 → Vec3} {φ₁ φ₂ : Vec3 → ℝ} {z₁ z₂ : BackwardPair}
    (h₁ : IsBackwardFluid ν D u θ t w₁ φ₁ z₁) (h₂ : IsBackwardFluid ν D u θ t w₂ φ₂ z₂) (a b : ℝ) :
    IsBackwardFluid ν D u θ t (fun x i => a * w₁ x i + b * w₂ x i) (fun x => a * φ₁ x + b * φ₂ x)
      ⟨fun s x i => a * z₁.w s x i + b * z₂.w s x i, fun s x => a * z₁.φ s x + b * z₂.φ s x,
        fun s x => a * z₁.q s x + b * z₂.q s x⟩ := by
  refine ⟨fun i => isSobolevCurve_comb (h₁.sobolev_w i) (h₂.sobolev_w i) a b,
    isSobolevCurve_comb h₁.sobolev_φ h₂.sobolev_φ a b, isSobolevCurve_comb h₁.sobolev_q h₂.sobolev_q a b,
    fun x => funext fun i => ?_, fun x => ?_, fun s hs x => ?_, fun s hs x i => ?_, fun s hs x => ?_⟩
  · simp only [h₁.terminal_w x, h₂.terminal_w x]
  · simp only [h₁.terminal_φ x, h₂.terminal_φ x]
  · have hw := fun i => (inH4_of_curve (h₁.sobolev_w i) hs).grad_comb (inH4_of_curve (h₂.sobolev_w i) hs) a b x
    simp only [hw, Finset.sum_add_distrib, ← Finset.mul_sum, h₁.divergence_free s hs x,
      h₂.divergence_free s hs x, mul_zero, add_zero]
  · have hw := fun i => (inH4_of_curve (h₁.sobolev_w i) hs).grad_comb (inH4_of_curve (h₂.sobolev_w i) hs) a b x
    have hl := (inH4_of_curve (h₁.sobolev_w i) hs).lap_comb (inH4_of_curve (h₂.sobolev_w i) hs) a b x
    have hφ := (inH4_of_curve h₁.sobolev_φ hs).grad_comb (inH4_of_curve h₂.sobolev_φ hs) a b x
    have hq := (inH4_of_curve h₁.sobolev_q hs).grad_comb (inH4_of_curve h₂.sobolev_q hs) a b x
    refine (((h₁.velocity s hs x i).const_mul a).add ((h₂.velocity s hs x i).const_mul b)).congr_deriv ?_
    simp only [hw, hl, hφ, hq, Fin.sum_univ_three]
    ring
  · have hl := (inH4_of_curve h₁.sobolev_φ hs).lap_comb (inH4_of_curve h₂.sobolev_φ hs) a b x
    have hφ := (inH4_of_curve h₁.sobolev_φ hs).grad_comb (inH4_of_curve h₂.sobolev_φ hs) a b x
    refine (((h₁.temperature s hs x).const_mul a).add ((h₂.temperature s hs x).const_mul b)).congr_deriv ?_
    simp only [hl, hφ, dot3, Fin.sum_univ_three]
    ring

end

end HardSphereFluctuations.Proofs.Fluctuation
