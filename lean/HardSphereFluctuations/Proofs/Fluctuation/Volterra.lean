-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Background.SobolevAlgebra
public import HardSphereFluctuations.Proofs.Fluctuation.Volterra.Heat
public import HardSphereFluctuations.Proofs.Fluctuation.Volterra.Kernel
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

/-!
# Linear integral equations with a kernel of size `(r - s)^{-1/2}`, and the heat flow in `H^n(ℝ³)`

These are the two tools for the backward equations (6.12)-(6.13). First-order terms cost one derivative, and the heat
flow gives it back at the price of `r^{-1/2}`.
-/

namespace HardSphereFluctuations.Proofs.Fluctuation

open scoped BigOperators
open MeasureTheory Set
open HardSphereFluctuations.Proofs.Background

/-- The equation `y(r) = a(r) + ∫_0^r Q(r, s) y(s) ds` on `[0, t]` with `‖Q(r, s)‖ ≤ c (r - s)^{-1/2}` has a continuous
solution, and every continuous solution is bounded by a constant times the bound of `a`. The constant depends only on
`c` and `T`. By linearity the solution is unique. -/
theorem singular_volterra {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {T c : ℝ}
    (hT : 0 < T) (hc : 0 ≤ c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ Q : ℝ → ℝ → X →L[ℝ] X,
      (∀ x : X, ContinuousOn (fun q : ℝ × ℝ => Q q.1 q.2 x) {q | 0 ≤ q.2 ∧ q.2 < q.1 ∧ q.1 ≤ t}) →
      (∀ r s : ℝ, 0 ≤ s → s < r → r ≤ t → ‖Q r s‖ ≤ c / Real.sqrt (r - s)) →
      ∀ a : ℝ → X, ContinuousOn a (Icc 0 t) →
        (∃ y : ℝ → X, ContinuousOn y (Icc 0 t) ∧ ∀ r ∈ Icc 0 t, y r = a r + ∫ s in (0 : ℝ)..r, Q r s (y s)) ∧
        ∀ y : ℝ → X, ContinuousOn y (Icc 0 t) → (∀ r ∈ Icc 0 t, y r = a r + ∫ s in (0 : ℝ)..r, Q r s (y s)) →
          ∀ N : ℝ, (∀ r ∈ Icc 0 t, ‖a r‖ ≤ N) → ∀ r ∈ Icc 0 t, ‖y r‖ ≤ C * N := by
  obtain ⟨lam, hlam, hint⟩ := VolterraAux.exists_expKer_integral_le hc
  refine ⟨Real.exp (lam * T) * 2, by positivity, fun t ht Q hQ hb a ha => ?_⟩
  have hK := VolterraAux.isKernel_weighted hc hlam hQ hb
  have hwa : ContinuousOn (fun r => Real.exp (-(lam * r)) • a r) (Icc 0 t) := ContinuousOn.smul (by fun_prop) ha
  constructor
  · obtain ⟨z, hz, heq⟩ := VolterraAux.exists_volterra_solution hK hint ht.1 hwa
    exact ⟨fun r => Real.exp (lam * r) • z r, VolterraAux.continuousOn_exp_smul lam hz,
      fun r hr => VolterraAux.solution_of_weighted (heq r hr)⟩
  · intro y hy heq N hN r hr
    have hN0 : 0 ≤ N := (norm_nonneg _).trans (hN r hr)
    have hwy : ContinuousOn (fun r => Real.exp (-(lam * r)) • y r) (Icc 0 t) := ContinuousOn.smul (by fun_prop) hy
    have hwN : ∀ s ∈ Icc 0 t, ‖Real.exp (-(lam * s)) • a s‖ ≤ N := fun s hs => by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      refine (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr ?_)).trans (hN s hs)
      exact neg_nonpos.mpr (mul_nonneg hlam.le hs.1)
    have h := VolterraAux.volterra_bound hK hint hwy (fun s hs => VolterraAux.solution_weighted (heq s hs)) hwN hr
    have hexp : Real.exp (lam * r) ≤ Real.exp (lam * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hr.2.trans ht.2) hlam.le)
    calc ‖y r‖ = ‖Real.exp (lam * r) • Real.exp (-(lam * r)) • y r‖ := by rw [VolterraAux.exp_smul_cancel']
      _ = Real.exp (lam * r) * ‖Real.exp (-(lam * r)) • y r‖ := by
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      _ ≤ Real.exp (lam * T) * (2 * N) := mul_le_mul hexp h (norm_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (lam * T) * 2 * N := (mul_assoc _ _ _).symm

/-- The heat flow `S_r = e^{r a Δ}` on `H^n(ℝ³)`, `r ≥ 0`, and the same operator `G_r : H^n → H^{n+1}` for `r > 0`, with the
symbol `e^{-a r |k|²}`. It is a contraction semigroup, gains one derivative at the price of `r^{-1/2}`, commutes with the
derivatives, and solves the heat equation on `H^{n+2}`. -/
theorem exists_heatFlow {a : ℝ} (ha : 0 < a) :
    ∃ (S : ∀ n : ℕ, ℝ → Hs n →L[ℝ] Hs n) (G : ∀ n : ℕ, ℝ → Hs n →L[ℝ] Hs (n + 1)), ∀ n : ℕ,
      (∀ f, S n 0 f = f) ∧ (∀ r, 0 ≤ r → ‖S n r‖ ≤ 1) ∧
      (∀ r s, 0 ≤ r → 0 ≤ s → ∀ f, S n (r + s) f = S n r (S n s f)) ∧
      (∀ f, ContinuousOn (fun r => S n r f) (Ici 0)) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ r, 0 < r → ‖G n r‖ ≤ C * (1 + 1 / Real.sqrt r)) ∧
      (∀ f, ContinuousOn (fun r => G n r f) (Ioi 0)) ∧
      (∀ r, 0 < r → ∀ f, SobolevAlgebraAux.inclL n (G n r f) = S n r f) ∧
      (∀ r, 0 ≤ r → ∀ f, SobolevAlgebraAux.inclL n (S (n + 1) r f) = S n r (SobolevAlgebraAux.inclL n f)) ∧
      (∀ r, 0 ≤ r → ∀ (j : Fin 3) (f), SobolevAlgebraAux.derivL n j (S (n + 1) r f) = S n r (SobolevAlgebraAux.derivL n j f)) ∧
      (∀ r, 0 ≤ r → ∀ m : Vec3 → ℂ, ∀ (C : ℝ) (hm : SobolevAlgebraAux.IsMultiplier m C) (f), hm.clm n n (S n r f) = S n r (hm.clm n n f)) ∧
      ∀ (f : Hs (n + 2)) (r : ℝ), 0 ≤ r →
        HasDerivWithinAt (fun r => S n r (SobolevAlgebraAux.inclL n (SobolevAlgebraAux.inclL (n + 1) f)))
          (S n r (a • ∑ j : Fin 3, SobolevAlgebraAux.derivL n j (SobolevAlgebraAux.derivL (n + 1) j f))) (Ici 0) r := by
  refine ⟨VolterraAux.heatS ha, VolterraAux.heatG ha, fun n => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact VolterraAux.clm_eq_self _ (VolterraAux.heatM_zero a)
  · exact fun r _ => VolterraAux.norm_clm_le _
  · exact fun r s hr hs f => (VolterraAux.clm_clm _ _ _ (VolterraAux.heatM_add a hr hs) f).symm
  · exact fun f => (VolterraAux.continuous_heatS ha n f).continuousOn
  · exact ⟨1 + 1 / Real.sqrt a, by positivity, fun r _ => VolterraAux.norm_clm_le _⟩
  · exact VolterraAux.continuousOn_heatG ha n
  · exact fun r hr f => VolterraAux.clm_clm _ _ _ (VolterraAux.inclM_mul_gainM a hr) f
  · exact fun r _ f => VolterraAux.clm_comm _ _ f
  · exact fun r _ j f => VolterraAux.clm_comm _ _ f
  · exact fun r _ m C hm f => VolterraAux.clm_comm _ _ f
  · exact fun f r hr => VolterraAux.hasDerivWithinAt_heatS ha f hr

end HardSphereFluctuations.Proofs.Fluctuation
