-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.BulkField.Features
import HardSphereFluctuations.Proofs.BulkField.Limits.Fourier
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Estimates for the integrand of the response

Differences of `velG ν (gradProbe G a φ) s` in the age `a` and in the gradient `G`.
-/

namespace HardSphereFluctuations.Proofs.BulkField

open scoped BigOperators NNReal
open MeasureTheory ProbabilityTheory Filter Topology Set

lemma heatEvol_integrable_lim {a : ℝ} (ha : 0 ≤ a) (φ : SchwartzMap Vec3 ℝ) :
    Integrable (heatEvol a (fun x => φ x)) :=
  (heatEvol_fourier_lim ha (φ := fun x => φ x) φ.integrable).1

lemma heatEvol_memLp_two_lim {a : ℝ} (ha : 0 ≤ a) (φ : SchwartzMap Vec3 ℝ) :
    MemLp (heatEvol a (fun x => φ x)) 2 :=
  heatEvol_memLp_lim ha φ.integrable (φ.memLp 2)

/-- Bounded continuous multiples of an `L¹ ∩ L²` function. -/
lemma mul_bdd_integrable_lim {f g : Vec3 → ℝ} {M : ℝ} (hf : Integrable f) (hf2 : MemLp f 2)
    (hg : Continuous g) (hM : ∀ x, |g x| ≤ M) :
    Integrable (fun x => f x * g x) ∧ MemLp (fun x => f x * g x) 2 := by
  have hm : AEStronglyMeasurable (fun x => f x * g x) (volume : Measure Vec3) :=
    hf.aestronglyMeasurable.mul hg.aestronglyMeasurable
  have hb : ∀ x, ‖f x * g x‖ ≤ M * ‖f x‖ := fun x => by
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)
  exact ⟨(hf.norm.const_mul M).mono' hm (ae_of_all _ hb),
    MemLp.of_le_mul (c := M) hf2 hm (ae_of_all _ hb)⟩

lemma sum_mul_sq_le_lim {M u : ℝ} {v : Vec3} (hv : ∀ i, |v i| ≤ M) :
    ∑ i : Fin 3, (u * v i) ^ 2 ≤ (2 * M) ^ 2 * u ^ 2 := by
  have h : ∀ i, (v i) ^ 2 ≤ M ^ 2 := fun i => sq_le_sq' (by linarith [neg_abs_le (v i), hv i])
    ((le_abs_self _).trans (hv i))
  simp only [Fin.sum_univ_three, mul_pow]
  nlinarith [mul_le_mul_of_nonneg_left (h 0) (sq_nonneg u), mul_le_mul_of_nonneg_left (h 1) (sq_nonneg u),
    mul_le_mul_of_nonneg_left (h 2) (sq_nonneg u), mul_nonneg (sq_nonneg M) (sq_nonneg u)]

/-- Change of the age. -/
lemma velG_gradProbe_age_le (ν : ℝ) {M : ℝ} (hM0 : 0 ≤ M) {G : Vec3 → Vec3} (hG : Continuous G)
    (hM : ∀ (x : Vec3) (i : Fin 3), |G x i| ≤ M) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (φ : SchwartzMap Vec3 ℝ) (s : ℝ) :
    ‖velG ν (gradProbe G a (fun x => φ x)) s - velG ν (gradProbe G b (fun x => φ x)) s‖ ≤
      2 * M * Real.sqrt (∫ x : Vec3,
        (heatEvol a (fun x => φ x) x - heatEvol b (fun x => φ x) x) ^ 2) := by
  have hGi : ∀ i, Continuous (fun x => G x i) := fun i => (continuous_apply i).comp hG
  have hdiff := (heatEvol_integrable_lim ha φ).sub (heatEvol_integrable_lim hb φ)
  have hdiff2 := (heatEvol_memLp_two_lim ha φ).sub (heatEvol_memLp_two_lim hb φ)
  have hprod := fun i => mul_bdd_integrable_lim hdiff hdiff2 (hGi i) (fun x => hM x i)
  have hsq : Integrable (fun x : Vec3 =>
      (heatEvol a (fun x => φ x) x - heatEvol b (fun x => φ x) x) ^ 2) :=
    (memLp_two_iff_integrable_sq hdiff.aestronglyMeasurable).mp hdiff2
  have heq : (fun (x : Vec3) (i : Fin 3) => gradProbe G a (fun x => φ x) x i -
      gradProbe G b (fun x => φ x) x i) = fun x i =>
      (heatEvol a (fun x => φ x) - heatEvol b (fun x => φ x)) x * G x i := by
    funext x i
    simp only [gradProbe, Pi.sub_apply]
    ring
  rw [← velG_sub ν (gradProbe_admissible hG hM a φ) (gradProbe_admissible hG hM b φ), heq]
  have h1 := velG_norm_sq_le ν (w := fun x i =>
    (heatEvol a (fun x => φ x) - heatEvol b (fun x => φ x)) x * G x i)
    (fun i => (hprod i).1) (fun i => (hprod i).2) s
  have h2 : ∫ x : Vec3, ∑ i : Fin 3,
      ((heatEvol a (fun x => φ x) - heatEvol b (fun x => φ x)) x * G x i) ^ 2 ≤
      (2 * M) ^ 2 * ∫ x : Vec3,
        (heatEvol a (fun x => φ x) x - heatEvol b (fun x => φ x) x) ^ 2 := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun x => Finset.sum_nonneg fun i _ => sq_nonneg _)
      (hsq.const_mul _) (ae_of_all _ fun x => ?_)
    exact sum_mul_sq_le_lim (hM x)
  calc _ ≤ Real.sqrt ((2 * M) ^ 2 * ∫ x : Vec3,
        (heatEvol a (fun x => φ x) x - heatEvol b (fun x => φ x) x) ^ 2) :=
        Real.le_sqrt_of_sq_le (h1.trans h2)
    _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-- Change of the gradient. -/
lemma velG_gradProbe_grad_le (ν : ℝ) {M : ℝ} {G H : Vec3 → Vec3} (hG : Continuous G)
    (hH : Continuous H) (hGM : ∀ (x : Vec3) (i : Fin 3), |G x i| ≤ M)
    (hHM : ∀ (x : Vec3) (i : Fin 3), |H x i| ≤ M) {a : ℝ} (ha : 0 ≤ a)
    (φ : SchwartzMap Vec3 ℝ) (s : ℝ) :
    ‖velG ν (gradProbe G a (fun x => φ x)) s - velG ν (gradProbe H a (fun x => φ x)) s‖ ^ 2 ≤
      ∫ x : Vec3, ∑ i : Fin 3, (heatEvol a (fun x => φ x) x * (G x i - H x i)) ^ 2 := by
  have hc : ∀ i, Continuous (fun x => G x i - H x i) := fun i =>
    ((continuous_apply i).comp hG).sub ((continuous_apply i).comp hH)
  have hb : ∀ i x, |G x i - H x i| ≤ 2 * M := fun i x => by
    have := abs_sub (G x i) (H x i)
    linarith [hGM x i, hHM x i]
  have hprod := fun i => mul_bdd_integrable_lim (heatEvol_integrable_lim ha φ)
    (heatEvol_memLp_two_lim ha φ) (hc i) (hb i)
  have heq : (fun (x : Vec3) (i : Fin 3) => gradProbe G a (fun x => φ x) x i -
      gradProbe H a (fun x => φ x) x i) = fun x i =>
      heatEvol a (fun x => φ x) x * (G x i - H x i) := by
    funext x i
    simp only [gradProbe]
    ring
  rw [← velG_sub ν (gradProbe_admissible hG hGM a φ) (gradProbe_admissible hH hHM a φ), heq]
  exact velG_norm_sq_le ν (fun i => (hprod i).1) (fun i => (hprod i).2) s

/-- Pointwise bounded convergence of the gradients gives convergence of the integrand. -/
lemma velG_gradProbe_tendsto (ν : ℝ) {M : ℝ} {ι : Type} {l : Filter ι} [l.IsCountablyGenerated]
    [l.NeBot] {H : ι → Vec3 → Vec3}
    (hH : ∀ᶠ i in l, Continuous (H i) ∧ ∀ (x : Vec3) (j : Fin 3), |H i x j| ≤ M) (g : Vec3)
    (hlim : ∀ (x : Vec3) (j : Fin 3), Tendsto (fun i => H i x j) l (𝓝 (g j)))
    {a : ℝ} (ha : 0 ≤ a) (φ : SchwartzMap Vec3 ℝ) (s : ℝ) :
    Tendsto (fun i => velG ν (gradProbe (H i) a (fun x => φ x)) s) l
      (𝓝 (velG ν (gradProbe (fun _ => g) a (fun x => φ x)) s)) := by
  have hgM : ∀ j, |g j| ≤ M := fun j =>
    le_of_tendsto (hlim 0 j).abs (hH.mono fun i hi => hi.2 0 j)
  have hsq : Integrable (fun x : Vec3 => (heatEvol a (fun x => φ x) x) ^ 2) :=
    (memLp_two_iff_integrable_sq (heatEvol_integrable_lim ha φ).aestronglyMeasurable).mp
      (heatEvol_memLp_two_lim ha φ)
  have hint : Tendsto (fun i => ∫ x : Vec3, ∑ j : Fin 3,
      (heatEvol a (fun x => φ x) x * (H i x j - g j)) ^ 2) l (𝓝 (∫ _ : Vec3, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => (2 * (2 * M)) ^ 2 * (heatEvol a (fun x => φ x) x) ^ 2) ?_ ?_ (hsq.const_mul _)
      (ae_of_all _ fun x => ?_)
    · filter_upwards [hH] with i hi
      refine Finset.aestronglyMeasurable_fun_sum _ fun j _ => ?_
      exact ((heatEvol_integrable_lim ha φ).aestronglyMeasurable.mul
        (((continuous_apply j).comp hi.1).sub continuous_const).aestronglyMeasurable).pow 2
    · filter_upwards [hH] with i hi
      refine ae_of_all _ fun x => ?_
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg _)]
      refine sum_mul_sq_le_lim (v := fun j => H i x j - g j) fun j => ?_
      have := abs_sub (H i x j) (g j)
      linarith [hi.2 x j, hgM j]
    · have h : Tendsto (fun i => ∑ j : Fin 3,
          (heatEvol a (fun x => φ x) x * (H i x j - g j)) ^ 2) l
          (𝓝 (∑ j : Fin 3, (heatEvol a (fun x => φ x) x * (g j - g j)) ^ 2)) :=
        tendsto_finsetSum _ fun j _ =>
          (((hlim x j).sub tendsto_const_nhds).const_mul _).pow 2
      simpa using h
  rw [integral_zero] at hint
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hs := (Real.continuous_sqrt.tendsto 0).comp hint
  rw [Real.sqrt_zero] at hs
  refine squeeze_zero' (Eventually.of_forall fun i => norm_nonneg _) ?_ hs
  filter_upwards [hH] with i hi
  exact Real.le_sqrt_of_sq_le
    (velG_gradProbe_grad_le ν hi.1 continuous_const hi.2 (fun _ => hgM) ha φ s)

lemma IsGradField.continuous_slice {M : ℝ} {G : ℝ → Vec3 → Vec3} (hG : IsGradField M G) {s : ℝ}
    (hs : 0 ≤ s) : Continuous (G s) := by
  rw [← continuousOn_univ]
  exact hG.cont.comp (f := fun x : Vec3 => (s, x)) (by fun_prop) fun x _ => ⟨hs, mem_univ x⟩

/-- The bound of the integrand by the test alone. -/
lemma velG_gradProbe_norm_le_test (ν : ℝ) {M : ℝ} (hM0 : 0 ≤ M) {G : Vec3 → Vec3}
    (hG : Continuous G) (hM : ∀ (x : Vec3) (i : Fin 3), |G x i| ≤ M) (a : ℝ)
    (φ : SchwartzMap Vec3 ℝ) (s : ℝ) :
    ‖velG ν (gradProbe G a (fun x => φ x)) s‖ ≤ 2 * M * Real.sqrt (∫ x : Vec3, (φ x) ^ 2) :=
  (velG_gradProbe_norm_le ν hM0 hG hM a φ s).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (heatEvol_norm_le a φ).2) (by positivity))

end HardSphereFluctuations.Proofs.BulkField
