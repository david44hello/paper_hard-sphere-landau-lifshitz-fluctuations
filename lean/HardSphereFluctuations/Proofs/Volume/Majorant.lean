-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Volume.Setting
public import HardSphereFluctuations.Proofs.Volume.Majorant.Series
import Mathlib.Tactic

@[expose] public section

/-!
# The estimates of the mild series, uniform in the density

One collision loses an arbitrarily small part of the exponent at the price `C (1 + (b' - b)^{-1/2})`. The `n`-th term of
the majorant is at most the norm of the test times `(C T)ⁿ / n! (1 + (n / (b₁ - b₀))^{1/2})ⁿ`, and the sum over `n` is
finite.
-/

namespace HardSphereFluctuations.Proofs.Volume

open scoped BigOperators
open MeasureTheory Set Filter
open HardSphereFluctuations.Lemma62.MildEvolution.MildEstimatesAux

/-! ### Operations on slowly growing functions -/

/-- A continuous function that is dominated by a slowly growing function grows slowly. -/
theorem HasSlowGrowth.of_abs_le {b C : ℝ} {f g : Vec3 → Vec3 → ℝ} (hg : HasSlowGrowth b C g)
    (hf : Continuous (Function.uncurry f)) (h : ∀ x v, |f x v| ≤ g x v) : HasSlowGrowth b C f := by
  have hsq : ∀ x v, f x v ^ 2 ≤ g x v ^ 2 := fun x v =>
    sq_le_sq' ((neg_le_neg (h x v)).trans (abs_le.mp le_rfl).1) ((le_abs_self _).trans (h x v))
  have hint : ∀ v, Integrable fun x => f x v ^ 2 := fun v => by
    refine (hg.integrable_sq v).mono' ?_ (ae_of_all _ fun x => ?_)
    · exact ((hf.comp (continuous_id.prodMk continuous_const)).pow 2).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hsq x v
  exact ⟨hf, fun x v => (h x v).trans ((le_abs_self _).trans (hg.bound x v)), hint, fun v =>
    (integral_mono (hint v) (hg.integrable_sq v) fun x => hsq x v).trans (hg.bound_sq v)⟩

/-- A series of slowly growing functions with summable constants. -/
theorem slowGrowth_tsum {b : ℝ} {a : ℕ → ℝ} {H : ℕ → Vec3 → Vec3 → ℝ} (ha : Summable a)
    (hH : ∀ n, HasSlowGrowth b (a n) (H n)) : HasSlowGrowth b (∑' n, a n) fun x v => ∑' n, H n x v := by
  have ha0 : ∀ n, 0 ≤ a n := fun n => (hH n).nonneg
  have hcont : Continuous (Function.uncurry fun x v : Vec3 => ∑' n, H n x v) := by
    have h := continuousOn_tsum_growth (I := univ) (b := b) (h := fun n _ => H n) ha
      (fun n => ((hH n).continuous.comp (f := fun q : ℝ × Vec3 × Vec3 => q.2) continuous_snd).continuousOn)
      fun n _ _ => (hH n).bound
    rw [univ_prod_univ, continuousOn_univ] at h
    exact h.comp (f := fun q : Vec3 × Vec3 => ((0 : ℝ), q)) (by fun_prop)
  have hL2 : ∀ v, Integrable (fun x => (∑' n, H n x v) ^ 2) ∧
      ∫ x, (∑' n, H n x v) ^ 2 ≤ (∑' n, a n * Real.exp (b * normSq3 v)) ^ 2 := fun v => by
    have hs := ha.mul_right (Real.exp (b * normSq3 v))
    have h := integrable_sq_integral (ν := (Measure.count : Measure ℕ)) (μ := (volume : Measure Vec3))
      (φ := fun n x => H n x v) (m := fun n => a n * Real.exp (b * normSq3 v))
      (measurable_from_prod_countable_right fun n =>
        ((hH n).continuous.comp (continuous_id.prodMk continuous_const)).measurable)
      (fun n => mul_nonneg (ha0 n) (Real.exp_pos _).le) (measurable_of_countable _)
      (integrable_count_iff.mpr hs.abs) (fun n => (hH n).integrable_sq v) fun n => (hH n).bound_sq v
    rw [integral_count_nat hs] at h
    have e : ∀ x, ∫ n, H n x v ∂(Measure.count : Measure ℕ) = ∑' n, H n x v := fun x =>
      integral_count_nat (summable_of_bound ha fun n => (hH n).bound x v)
    simpa only [e] using h
  refine ⟨hcont, fun x v => ?_, fun v => (hL2 v).1, fun v => ?_⟩
  · have h1 := (ha.mul_right (Real.exp (b * normSq3 v))).hasSum
    rw [← tsum_mul_right]
    exact tsum_of_norm_bounded h1 fun n => (Real.norm_eq_abs _).trans_le ((hH n).bound x v)
  · rw [← tsum_mul_right]
    exact (hL2 v).2

variable {κ T γ A b₀ b₁ : ℝ}

/-! ### The majorant series -/

/-- The growth of the majorant. The constants `a n` depend only on `κ`, `T`, `γ`, `A`, `b₀`, `b₁`. -/
theorem exists_majorantTerm_growth (hκ : 0 < κ) (hA : 0 ≤ A) (hb₀ : 0 ≤ b₀) (hb : b₀ < b₁) (hbγ : b₁ < γ) :
    ∃ a : ℕ → ℝ, (∀ n, 0 ≤ a n) ∧ Summable a ∧ ∀ (C : ℝ) (f : Vec3 → Vec3 → ℝ), HasSlowGrowth b₀ C f →
      ∀ t ∈ Icc 0 T, ∀ n : ℕ,
        ContinuousOn (fun q : ℝ × Vec3 × Vec3 => majorantTerm κ γ A t f n q.1 q.2.1 q.2.2) (Icc 0 t ×ˢ univ) ∧
        ∀ r ∈ Icc 0 t, HasSlowGrowth b₁ (C * a n) (majorantTerm κ γ A t f n r) := by
  have hc : 0 < γ - b₁ := by linarith
  have hd : 0 < min (b₁ - b₀) (1 / 16) := lt_min (by linarith) (by norm_num)
  have hdb : min (b₁ - b₀) (1 / 16) ≤ b₁ - b₀ := min_le_left _ _
  have hd8 : min (b₁ - b₀) (1 / 16) < 1 / 8 := (min_le_right _ _).trans_lt (by norm_num)
  have hS : 0 < |T| + 1 := by positivity
  have hK := MajorantAux.seriesConst_nonneg (κ := κ) (c := γ - b₁) hA
  refine ⟨termConst 1 (MajorantAux.seriesConst κ (γ - b₁) A * (|T| + 1)) (min (b₁ - b₀) (1 / 16)),
    termConst_nonneg zero_le_one (mul_nonneg hK hS.le) _, summable_termConst hK hS hd hd8,
    fun C f hf t ht n => ?_⟩
  obtain ⟨b', m, -, hb', hfam, hm⟩ := MajorantAux.exists_majorantTerm_family (κ := κ) (γ := γ)
    (t := t) (S := |T| + 1) hA hc hf hb₀ hd (by linarith) n
  refine ⟨hfam.cont.continuousOn, fun r hr => ?_⟩
  refine MajorantAux.slowGrowth_mono (hfam.growth r) (by linarith) (hm r ?_)
  rw [abs_sub_comm, abs_of_nonneg (by linarith [hr.2])]
  linarith [hr.1, ht.2, le_abs_self T]

variable {G : ℝ → Vec3 → Vec3 → ℝ} {C : ℝ} {f : Vec3 → Vec3 → ℝ} {t : ℝ}

/-- Each term of the mild series is continuous on `[0, t] × ℝ³ × ℝ³`. -/
theorem mildTerm_continuousOn (hκ : 0 < κ) (hG : IsGaussianDensity T γ A G) (hb₀ : 0 ≤ b₀) (hbγ : b₀ < γ)
    (hf : HasSlowGrowth b₀ C f) (ht : t ∈ Icc 0 T) (n : ℕ) :
    ContinuousOn (fun q : ℝ × Vec3 × Vec3 => mildTerm κ G t f n q.1 q.2.1 q.2.2) (Icc 0 t ×ˢ univ) := by
  have hcl := clampTime_mem (ht.1.trans ht.2)
  have hGc : Continuous fun q : ℝ × Vec3 × Vec3 => G (clampTime T q.1) q.2.1 q.2.2 :=
    hG.continuousOn.comp_continuous (f := fun q : ℝ × Vec3 × Vec3 => (clampTime T q.1, q.2))
      (((MajorantAux.continuous_clampTime T).comp continuous_fst).prodMk continuous_snd)
      fun q => ⟨hcl q.1, mem_univ _⟩
  have h := MajorantAux.continuous_mildTerm (t := t) hκ (MajorantAux.constant_nonneg hG ht) hf hb₀ hbγ
    (G := fun s => G (clampTime T s)) hGc (fun s => hG.nonneg _ (hcl s)) (fun s => hG.bound _ (hcl s)) n
  refine h.continuousOn.congr fun q hq => ?_
  have e := MajorantAux.mildTerm_congr (κ := κ) (f := f) (G := G) (G' := fun s => G (clampTime T s))
    (fun s hs => by simp only [clampTime_of_mem (⟨hs.1, hs.2.trans ht.2⟩ : s ∈ Icc 0 T)]) n q.1 hq.1
  exact congrFun (congrFun e q.2.1) q.2.2

/-- The majorant dominates the mild series of every density, term by term. -/
theorem abs_mildTerm_le (hκ : 0 < κ) (hG : IsGaussianDensity T γ A G) (hb₀ : 0 ≤ b₀) (hbγ : b₀ < γ)
    (hf : HasSlowGrowth b₀ C f) (ht : t ∈ Icc 0 T) (n : ℕ) {r : ℝ} (hr : r ∈ Icc 0 t) (x v : Vec3) :
    |mildTerm κ G t f n r x v| ≤ majorantTerm κ γ A t f n r x v :=
  MajorantAux.abs_mildTerm_le_of_bound hκ (MajorantAux.constant_nonneg hG ht) hf hb₀ hbγ
    (fun s hs => hG.nonneg s ⟨hs.1, hs.2.trans ht.2⟩) (fun s hs => hG.bound s ⟨hs.1, hs.2.trans ht.2⟩) n r
    hr.1 x v

/-! ### The mild evolution -/

/-- A function that is continuous on `[0, t] × ℝ³ × ℝ³` is continuous at each time of the interval. -/
lemma continuous_slice {t : ℝ} {k : ℝ → Vec3 → Vec3 → ℝ}
    (hk : ContinuousOn (fun q : ℝ × Vec3 × Vec3 => k q.1 q.2.1 q.2.2) (Icc 0 t ×ˢ univ)) {r : ℝ}
    (hr : r ∈ Icc 0 t) : Continuous (Function.uncurry (k r)) := by
  have h := hk.comp (f := fun q : Vec3 × Vec3 => (r, q)) (s := univ) (by fun_prop) fun q _ => ⟨hr, mem_univ _⟩
  exact continuousOn_univ.mp h

/-- The mild evolution keeps the class of slowly growing functions, with one constant `K` for all densities. -/
theorem exists_mildEvolution_growth (hκ : 0 < κ) (hA : 0 ≤ A) (hb₀ : 0 ≤ b₀) (hb : b₀ < b₁) (hbγ : b₁ < γ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ G : ℝ → Vec3 → Vec3 → ℝ, IsGaussianDensity T γ A G →
      ∀ (C : ℝ) (f : Vec3 → Vec3 → ℝ), HasSlowGrowth b₀ C f → ∀ t ∈ Icc 0 T,
        ContinuousOn (fun q : ℝ × Vec3 × Vec3 => mildEvolution κ G t f q.1 q.2.1 q.2.2) (Icc 0 t ×ˢ univ) ∧
        ∀ r ∈ Icc 0 t, HasSlowGrowth b₁ (C * K) (mildEvolution κ G t f r) := by
  obtain ⟨a, ha0, ha, hgr⟩ := exists_majorantTerm_growth (T := T) hκ hA hb₀ hb hbγ
  refine ⟨∑' n, a n, tsum_nonneg ha0, fun G hG C f hf t ht => ?_⟩
  have hcont := fun n => mildTerm_continuousOn hκ hG hb₀ (hb.trans hbγ) hf ht n
  have hterm : ∀ n, ∀ r ∈ Icc 0 t, HasSlowGrowth b₁ (C * a n) (mildTerm κ G t f n r) := fun n r hr =>
    ((hgr C f hf t ht n).2 r hr).of_abs_le (continuous_slice (hcont n) hr) fun x v =>
      abs_mildTerm_le hκ hG hb₀ (hb.trans hbγ) hf ht n hr x v
  have hs : Summable fun n => C * a n := ha.mul_left C
  refine ⟨continuousOn_tsum_growth hs hcont fun n r hr => (hterm n r hr).bound, fun r hr => ?_⟩
  rw [← tsum_mul_left]
  exact slowGrowth_tsum hs fun n => hterm n r hr

end HardSphereFluctuations.Proofs.Volume
