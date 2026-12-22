-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.EnergySolution
public import HardSphereFluctuations.Lemma62.MovingTests.TestSpace
import HardSphereFluctuations.Lemma62.H2_Basic
import Mathlib.Tactic

@[expose] public section

/-!
# Tests that move in time

Derivatives, supports and decay of a `C¹` test `φ(s, x, v)`, and its cut-off in the velocity.
-/

namespace HardSphereFluctuations.Lemma62.FunctionSolutions.MovingTestsAux

open scoped BigOperators ENNReal
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Spaces
open HardSphereFluctuations.Lemma62.Operators

section moving

variable {φ : ℝ → Vec3 → Vec3 → ℝ}

lemma hasDerivAt_time (hφ : ContDiff ℝ 1 fun q : ℝ × Vec3 × Vec3 => φ q.1 q.2.1 q.2.2)
    (s : ℝ) (x v : Vec3) : HasDerivAt (fun r => φ r x v)
      (fderiv ℝ (fun q : ℝ × Vec3 × Vec3 => φ q.1 q.2.1 q.2.2) (s, x, v) (1, 0)) s := by
  have h1 := ((hφ.differentiable (by simp)) (s, x, v)).hasFDerivAt
  have h2 : HasDerivAt (fun r : ℝ => (r, ((x, v) : Vec3 × Vec3))) (1, 0) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s _)
  exact h1.comp_hasDerivAt s h2

lemma gradX_space (hφ : ContDiff ℝ 1 fun q : ℝ × Vec3 × Vec3 => φ q.1 q.2.1 q.2.2)
    (s : ℝ) (x v : Vec3) (j : Fin 3) : gradX (φ s) j x v =
      fderiv ℝ (fun q : ℝ × Vec3 × Vec3 => φ q.1 q.2.1 q.2.2) (s, x, v) (0, Pi.single j 1, 0) := by
  have h1 := ((hφ.differentiable (by simp)) (s, x, v)).hasFDerivAt
  have h2 : HasFDerivAt (fun y : Vec3 => (s, y, v))
      ((0 : Vec3 →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ Vec3).prod 0)) x :=
    (hasFDerivAt_const s x).prodMk ((hasFDerivAt_id x).prodMk (hasFDerivAt_const v x))
  have h3 := HasFDerivAt.comp (g := fun q : ℝ × Vec3 × Vec3 => φ q.1 q.2.1 q.2.2)
    (f := fun y : Vec3 => (s, y, v)) x h1 h2
  exact gradX_eq_of_hasFDerivAt (h := φ s) h3 j

lemma continuous_time_deriv (hφ : ContDiff ℝ 1 fun q : ℝ × Vec3 × Vec3 => φ q.1 q.2.1 q.2.2) :
    Continuous fun q : ℝ × Vec3 × Vec3 => deriv (fun r => φ r q.2.1 q.2.2) q.1 := by
  have h : (fun q : ℝ × Vec3 × Vec3 => deriv (fun r => φ r q.2.1 q.2.2) q.1) =
      fun q => fderiv ℝ (fun q : ℝ × Vec3 × Vec3 => φ q.1 q.2.1 q.2.2) q (1, 0) :=
    funext fun q => (hasDerivAt_time hφ q.1 q.2.1 q.2.2).deriv
  rw [h]
  exact (hφ.continuous_fderiv (by simp)).clm_apply continuous_const

lemma continuous_gradX (hφ : ContDiff ℝ 1 fun q : ℝ × Vec3 × Vec3 => φ q.1 q.2.1 q.2.2) (j : Fin 3) :
    Continuous fun q : ℝ × Vec3 × Vec3 => gradX (φ q.1) j q.2.1 q.2.2 := by
  have h : (fun q : ℝ × Vec3 × Vec3 => gradX (φ q.1) j q.2.1 q.2.2) =
      fun q => fderiv ℝ (fun q : ℝ × Vec3 × Vec3 => φ q.1 q.2.1 q.2.2) q (0, Pi.single j 1, 0) :=
    funext fun q => gradX_space hφ q.1 q.2.1 q.2.2 j
  rw [h]
  exact (hφ.continuous_fderiv (by simp)).clm_apply continuous_const

lemma continuous_transport (hφ : ContDiff ℝ 1 fun q : ℝ × Vec3 × Vec3 => φ q.1 q.2.1 q.2.2) :
    Continuous fun q : ℝ × Vec3 × Vec3 => freeTransport (φ q.1) q.2.1 q.2.2 := by
  unfold freeTransport
  exact continuous_finsetSum _ fun j _ =>
    ((continuous_apply j).comp (continuous_snd.comp continuous_snd)).mul (continuous_gradX hφ j)

lemma gradX_zero_of_supp {f : Vec3 → Vec3 → ℝ} {ρ : ℝ} (hf : ∀ x v, ρ < ‖x‖ → f x v = 0) {x : Vec3}
    (hx : ρ < ‖x‖) (v : Vec3) (j : Fin 3) : gradX f j x v = 0 := by
  have h : (fun y : Vec3 => f y v) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
    exact hf y v hy
  unfold gradX
  rw [h.fderiv_eq]
  simp

lemma exp_le_testE (v : Vec3) : Real.exp (-(normSq3 v) / 3) ≤ testE v :=
  Real.exp_le_exp.mpr (by linarith [normSq3_nonneg v])

lemma poly_exp_le_testE : ∃ A : ℝ, 0 < A ∧
    ∀ v, (1 + normSq3 v) * Real.exp (-(normSq3 v) / 3) ≤ A * testE v := by
  obtain ⟨A, hA, hle⟩ := H2.one_add_pow_le_exp 1 (show (0 : ℝ) < 1 / 48 by norm_num)
  refine ⟨A, hA, fun v => ?_⟩
  have h1 : 1 + normSq3 v ≤ A * Real.exp (1 / 48 * normSq3 v) := by
    simpa using hle _ (normSq3_nonneg v)
  refine (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans (le_of_eq ?_)
  unfold testE
  rw [mul_assoc, ← Real.exp_add]
  congr 2; ring

lemma abs_coord_le (v : Vec3) (j : Fin 3) : |v j| ≤ 1 + normSq3 v := by
  have h1 : v j ^ 2 ≤ normSq3 v := by
    rw [H2.normSq3_eq]
    fin_cases j <;> simp <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (v j - 1), sq_nonneg (v j + 1)]

/-- Test, time derivative and transport are decaying tests with common constants. -/
lemma exists_decay {t ρ C : ℝ} (ht : 0 < t) (hφ : ContDiff ℝ 1 fun q : ℝ × Vec3 × Vec3 => φ q.1 q.2.1 q.2.2)
    (hsupp : ∀ s ∈ Set.Icc (0 : ℝ) t, ∀ x v, ρ < ‖x‖ → φ s x v = 0)
    (hdec : ∀ s ∈ Set.Icc (0 : ℝ) t, ∀ x v,
      |φ s x v| ≤ C * Real.exp (-(normSq3 v) / 3) ∧
      |deriv (fun r => φ r x v) s| ≤ C * Real.exp (-(normSq3 v) / 3) ∧
      ∀ j, |gradX (φ s) j x v| ≤ C * Real.exp (-(normSq3 v) / 3)) :
    ∃ D : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) t, IsDecaying ρ D (fun p => φ s p.1 p.2) ∧
      IsDecaying ρ D (fun p => deriv (fun r => φ r p.1 p.2) s) ∧
      IsDecaying ρ D (fun p => freeTransport (φ s) p.1 p.2) := by
  obtain ⟨A, hA, hAle⟩ := poly_exp_le_testE
  refine ⟨|C| * (1 + 3 * A), fun s hs => ?_⟩
  have hin : Continuous fun p : Vec3 × Vec3 => (s, p.1, p.2) := by fun_prop
  have hCE : ∀ v, C * Real.exp (-(normSq3 v) / 3) ≤ |C| * (1 + 3 * A) * testE v := fun v => by
    have hT := testE_pos v
    calc C * Real.exp (-(normSq3 v) / 3) ≤ |C| * testE v :=
          mul_le_mul (le_abs_self C) (exp_le_testE v) (Real.exp_pos _).le (abs_nonneg _)
      _ ≤ |C| * testE v * (1 + 3 * A) := le_mul_of_one_le_right (by positivity) (by linarith)
      _ = _ := by ring
  refine ⟨⟨hφ.continuous.comp hin, fun p hp => hsupp s hs _ _ hp, fun p => ?_⟩,
    ⟨(continuous_time_deriv hφ).comp hin, fun p hp => ?_, fun p => ?_⟩,
    ⟨(continuous_transport hφ).comp hin, fun p hp => ?_, fun p => ?_⟩⟩
  · exact ((hdec s hs p.1 p.2).1).trans (hCE p.2)
  · have h1 : HasDerivWithinAt (fun r => φ r p.1 p.2) (deriv (fun r => φ r p.1 p.2) s)
        (Set.Icc 0 t) s :=
      (hasDerivAt_time hφ s p.1 p.2).differentiableAt.hasDerivAt.hasDerivWithinAt
    have h2 : HasDerivWithinAt (fun r => φ r p.1 p.2) 0 (Set.Icc 0 t) s :=
      (hasDerivWithinAt_const s (Set.Icc 0 t) (0 : ℝ)).congr (fun r hr => hsupp r hr _ _ hp)
        (hsupp s hs _ _ hp)
    exact (uniqueDiffOn_Icc ht s hs).eq_deriv _ h1 h2
  · exact ((hdec s hs p.1 p.2).2.1).trans (hCE p.2)
  · unfold freeTransport
    exact Finset.sum_eq_zero fun j _ => by
      rw [gradX_zero_of_supp (hsupp s hs) hp p.2 j, mul_zero]
  · have hT := testE_pos p.2
    have hj : ∀ j, |p.2 j * gradX (φ s) j p.1 p.2| ≤ |C| * (A * testE p.2) := fun j => by
      rw [abs_mul]
      have h1 : |gradX (φ s) j p.1 p.2| ≤ |C| * Real.exp (-(normSq3 p.2) / 3) :=
        ((hdec s hs p.1 p.2).2.2 j).trans
          (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)
      have h2 := normSq3_nonneg p.2
      calc |p.2 j| * |gradX (φ s) j p.1 p.2|
          ≤ (1 + normSq3 p.2) * (|C| * Real.exp (-(normSq3 p.2) / 3)) :=
            mul_le_mul (abs_coord_le _ j) h1 (abs_nonneg _) (by linarith)
        _ = |C| * ((1 + normSq3 p.2) * Real.exp (-(normSq3 p.2) / 3)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hAle _) (abs_nonneg _)
    unfold freeTransport
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => hj j).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h3 : 0 ≤ |C| * testE p.2 := by positivity
    push_cast
    nlinarith

end moving

/-! ### Cut-off in the velocity -/

lemma IsDecaying.cut {ρ C : ℝ} {k : Vec3 × Vec3 → ℝ} (h : IsDecaying ρ C k) (n : ℕ) :
    IsDecaying ρ C (fun p => Operators.cut n p.2 * k p) where
  cont := ((cut_contDiff n).continuous.comp continuous_snd).mul h.cont
  supp p hp := by rw [h.supp p hp, mul_zero]
  bd p := by
    rw [abs_mul, abs_of_nonneg (cut_nonneg n p.2)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (cut_le_one n p.2)).trans (h.bd p)

lemma cut_tendsto_cls {ρ C : ℝ} {k : Vec3 × Vec3 → ℝ} (h : IsDecaying ρ C k) :
    Tendsto (fun n : ℕ => cls (fun p => Operators.cut n p.2 * k p)) atTop (𝓝 (cls k)) :=
  cls_tendsto (Eventually.of_forall h.cut) h fun p => tendsto_const_nhds.congr' <| by
    filter_upwards [cut_eventually p.2] with n hn
    rw [hn, one_mul]

section cutoff

variable {f : Vec3 → Vec3 → ℝ} (hf : ContDiff ℝ 1 (Function.uncurry f))

include hf in
lemma cut_isTestFunction {ρ : ℝ} (hsupp : ∀ x v, ρ < ‖x‖ → f x v = 0) (n : ℕ) :
    IsTestFunction fun x v => Operators.cut n v * f x v := by
  refine ⟨((cut_contDiff n).comp contDiff_snd).mul hf, HasCompactSupport.intro
    ((isCompact_closedBall (0 : Vec3) ρ).prod (cut_compact n).isCompact) fun p hp => ?_⟩
  change Operators.cut n p.2 * f p.1 p.2 = 0
  rw [Set.mem_prod, not_and_or] at hp
  rcases hp with hp | hp
  · rw [hsupp _ _ (by simpa using hp), mul_zero]
  · rw [image_eq_zero_of_notMem_tsupport hp, zero_mul]

include hf in
lemma cut_transport (n : ℕ) (x v : Vec3) :
    freeTransport (fun x v => Operators.cut n v * f x v) x v =
      Operators.cut n v * freeTransport f x v := by
  have hd : DifferentiableAt ℝ (fun y : Vec3 => f y v) x :=
    ((hf.comp (contDiff_prodMk_left v)).differentiable (by simp)) x
  unfold freeTransport
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : gradX (fun x v => Operators.cut n v * f x v) j x v =
      Operators.cut n v * gradX f j x v :=
    gradX_eq_of_hasFDerivAt (h := fun x v => Operators.cut n v * f x v)
      (hd.hasFDerivAt.const_mul (Operators.cut n v)) j
  rw [h1]; ring

end cutoff

end HardSphereFluctuations.Lemma62.FunctionSolutions.MovingTestsAux
