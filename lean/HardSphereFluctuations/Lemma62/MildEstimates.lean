-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.KineticField
public import HardSphereFluctuations.Lemma62.AdjointEnergyAssembly_Part2
public import HardSphereFluctuations.Lemma62.MildEstimates.Series
public import HardSphereFluctuations.Lemma62.MildEstimates.Sums
import Mathlib.Tactic

@[expose] public section

/-!
# The iterated free-flight formula

Each collision costs a factor `C (1 + √n)` when the exponent loss is shared equally among `n`
collisions, and the time simplex gives `tⁿ / n!`. So the series of `mildEvolution` converges together with
one gradient in `x`, and it solves the integrated equation along free flights.
-/

namespace HardSphereFluctuations.Lemma62.MildEvolution.MildEstimatesAux

open scoped BigOperators
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Assembly

/-- The estimates of the terms: a background `F'` at all times that agrees with `F` on `[0, T]`, and
summable growth constants `a n` with one exponent `b`. -/
structure SeriesData (κ T b A : ℝ) (a : ℕ → ℝ) (F F' : ℝ → Vec3 → Vec3 → ℝ)
    (f : Vec3 → Vec3 → ℝ) : Prop where
  hb : 0 < b
  hb8 : b < 1 / 8
  ha : ∀ n, 0 ≤ a n
  summable : Summable a
  flow : BackgroundFlow A F'
  agree : ∀ s ∈ Icc (0 : ℝ) T, F s = F' s
  term : ∀ t ∈ Icc (0 : ℝ) T, ∀ n, ∃ (b' : ℝ) (m : ℝ → ℝ), 0 ≤ b' ∧ b' ≤ b ∧
    GrowthFamily b' m (mildU κ F' t f n) ∧ ∀ r ∈ Icc (0 : ℝ) t, m r ≤ a n

lemma exists_seriesData {T G C_F κ : ℝ} (hT : 0 ≤ T) (hκ : 0 < κ) {F g : ℝ → Vec3 → Vec3 → ℝ}
    (hBG : IsTheorem41Background T G C_F κ F g) {f : Vec3 → Vec3 → ℝ} (hf : IsKineticTest f) :
    ∃ (b A : ℝ) (a : ℕ → ℝ) (F' : ℝ → Vec3 → Vec3 → ℝ), SeriesData κ T b A a F F' f := by
  obtain ⟨b₁, C, hb₁, hfg⟩ := hf
  obtain ⟨C₀, hC₀, hstep⟩ := exists_collision_growth
  obtain ⟨A, F', hF', hFF⟩ := exists_backgroundFlow hT hκ hBG
  have hA := (hF'.at_time 0).hA
  have hC := growth_nonneg hfg
  have hb₀ : 0 ≤ max b₁ 0 := le_max_right _ _
  have hb₀8 : max b₁ 0 < 1 / 8 := max_lt hb₁ (by norm_num)
  have hfg' := growth_mono hfg (le_max_left b₁ 0) le_rfl
  set b₀ : ℝ := max b₁ 0
  set d : ℝ := (1 / 8 - b₀) / 2 with hd
  have hd0 : 0 < d := by linarith
  have hK : 0 ≤ 2 * (κ ^ 2)⁻¹ * (C₀ * A) := by positivity
  refine ⟨b₀ + d, A, termConst C (2 * (κ ^ 2)⁻¹ * (C₀ * A) * (T + 1)) d, F', by linarith,
    by linarith, termConst_nonneg hC (mul_nonneg hK (by linarith)) d,
    summable_termConst hK (by linarith) hd0 (by linarith), hF', hFF, fun t ht n => ?_⟩
  obtain ⟨b', m, h1, h2, h3, h4⟩ := mildU_term (κ := κ) (t := t) (S := T + 1) hC₀.le hstep hF' hfg'
    hb₀ hd0 (by linarith) n
  refine ⟨b', m, h1, h2, h3, fun r hr => h4 r ?_⟩
  exact abs_le.mpr ⟨by linarith [hr.1, ht.2], by linarith [hr.2, ht.2, ht.1]⟩

section Data

variable {κ T b A : ℝ} {a : ℕ → ℝ} {F F' : ℝ → Vec3 → Vec3 → ℝ} {f : Vec3 → Vec3 → ℝ}
  (D : SeriesData κ T b A a F F' f) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T)

include D ht

lemma agree_term (n : ℕ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) t) :
    mildTerm κ F t f n r = mildU κ F' t f n r :=
  mildTerm_eq_mildU (fun s hs => D.agree s ⟨hs.1, hs.2.trans ht.2⟩) n r hr

lemma term_growth (n : ℕ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) t) :
    HasGaussianGrowth b (a n) (mildTerm κ F t f n r) := by
  obtain ⟨b', m, -, hb', hfam, hm⟩ := D.term t ht n
  rw [agree_term D ht n hr]
  exact growth_mono (hfam.growth r) hb' (hm r hr)

lemma term_continuousOn (n : ℕ) :
    ContinuousOn (fun q : ℝ × Vec3 × Vec3 => mildTerm κ F t f n q.1 q.2.1 q.2.2)
      (Icc (0 : ℝ) t ×ˢ univ) := by
  obtain ⟨b', m, -, -, hfam, -⟩ := D.term t ht n
  exact hfam.cont.continuousOn.congr fun q hq => by rw [agree_term D ht n hq.1]

lemma evolution_growth {r : ℝ} (hr : r ∈ Icc (0 : ℝ) t) :
    HasGaussianGrowth b (2 * ∑' n, a n) (mildEvolution κ F t f r) :=
  growth_tsum D.summable fun n => term_growth D ht n hr

lemma evolution_continuousOn :
    ContinuousOn (fun q : ℝ × Vec3 × Vec3 => mildEvolution κ F t f q.1 q.2.1 q.2.2)
      (Icc (0 : ℝ) t ×ˢ univ) :=
  continuousOn_tsum_growth D.summable (term_continuousOn D ht) fun n _ hr =>
    (term_growth D ht n hr).bound

lemma background_at {s : ℝ} (hs : s ∈ Icc (0 : ℝ) t) : BackgroundAt A (F s) := by
  rw [D.agree s ⟨hs.1, hs.2.trans ht.2⟩]
  exact D.flow.at_time s

lemma term_colHyp (n : ℕ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) t) :
    ColHyp A b (a n) (F s) (mildTerm κ F t f n s) :=
  colHyp_base (background_at D ht hs) D.hb.le D.hb8.le (term_growth D ht n hs)

lemma evolution_colHyp {s : ℝ} (hs : s ∈ Icc (0 : ℝ) t) :
    ColHyp A b (2 * ∑' n, a n) (F s) (mildEvolution κ F t f s) :=
  colHyp_base (background_at D ht hs) D.hb.le D.hb8.le (evolution_growth D ht hs)

/-- Along a free flight the collision integral of each term is measurable in time. -/
lemma measurable_term_flight (n : ℕ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) t) (x v : Vec3) :
    AEStronglyMeasurable (fun s => adjointCollision (F s) (mildTerm κ F t f n s)
      (x + ((s - r) / κ) • v) v) (volume.restrict (Icc r t)) := by
  obtain ⟨b', m, h0, hb', hfam, -⟩ := D.term t ht n
  have h1 := (continuous_collision_family D.flow hfam h0 (hb'.trans D.hb8.le)).comp
    (f := fun s : ℝ => (s, x + ((s - r) / κ) • v, v)) (by fun_prop)
  refine (h1.continuousOn.congr fun s hs => ?_).aestronglyMeasurable measurableSet_Icc
  have hs' : s ∈ Icc (0 : ℝ) t := ⟨hr.1.trans hs.1, hs.2⟩
  rw [agree_term D ht n hs', D.agree s ⟨hs'.1, hs'.2.trans ht.2⟩]
  rfl

lemma hasSum_flight {s : ℝ} (hs : s ∈ Icc (0 : ℝ) t) (y v : Vec3) :
    HasSum (fun n => adjointCollision (F s) (mildTerm κ F t f n s) y v)
      (adjointCollision (F s) (mildEvolution κ F t f s) y v) :=
  hasSum_adjointCollision D.summable (fun n => term_colHyp D ht n hs) y v

lemma integrableOn_flight {r : ℝ} (hr : r ∈ Icc (0 : ℝ) t) (x v : Vec3) :
    IntegrableOn (fun s => adjointCollision (F s) (mildEvolution κ F t f s)
      (x + ((s - r) / κ) • v) v) (Icc r t) := by
  have hmem : ∀ s ∈ Icc r t, s ∈ Icc (0 : ℝ) t := fun s hs => ⟨hr.1.trans hs.1, hs.2⟩
  have hmeas : AEStronglyMeasurable (fun s => adjointCollision (F s) (mildEvolution κ F t f s)
      (x + ((s - r) / κ) • v) v) (volume.restrict (Icc r t)) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun N s => ∑ n ∈ Finset.range N, adjointCollision (F s) (mildTerm κ F t f n s)
        (x + ((s - r) / κ) • v) v)
      (fun N => Finset.aestronglyMeasurable_fun_sum _ fun n _ =>
        measurable_term_flight D ht n hr x v) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact (hasSum_flight D ht (hmem s hs) _ v).tendsto_sum_nat
  refine Integrable.mono' (g := fun _ => colN A b (2 * ∑' n, a n) v * ∫ w, speedGauss w)
    (integrable_const _) hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact abs_adjointCollision_le (evolution_colHyp D ht (hmem s hs)) _ v

lemma hasSum_integral_flight {r : ℝ} (hr : r ∈ Icc (0 : ℝ) t) (x v : Vec3) :
    HasSum (fun n => ∫ s in Icc r t, adjointCollision (F s) (mildTerm κ F t f n s)
        (x + ((s - r) / κ) • v) v)
      (∫ s in Icc r t, adjointCollision (F s) (mildEvolution κ F t f s)
        (x + ((s - r) / κ) • v) v) := by
  have hmem : ∀ s ∈ Icc r t, s ∈ Icc (0 : ℝ) t := fun s hs => ⟨hr.1.trans hs.1, hs.2⟩
  refine hasSum_integral_of_bound (g := fun _ => colN A b 1 v * ∫ w, speedGauss w) D.summable
    (integrable_const _) (fun n => measurable_term_flight D ht n hr x v) (fun n => ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    refine (abs_adjointCollision_le (term_colHyp D ht n (hmem s hs)) _ v).trans (le_of_eq ?_)
    rw [colN_eq]
    ring
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact hasSum_flight D ht (hmem s hs) _ v

/-- The integrated equation along free flights. -/
lemma evolution_duhamel {r : ℝ} (hr : r ∈ Icc (0 : ℝ) t) (x v : Vec3) :
    mildEvolution κ F t f r x v = f (x + ((t - r) / κ) • v) v +
      (κ ^ 2)⁻¹ * ∫ s in Icc r t, adjointCollision (F s) (mildEvolution κ F t f s)
        (x + ((s - r) / κ) • v) v := by
  have h1 : HasSum (fun n => mildTerm κ F t f (n + 1) r x v)
      ((κ ^ 2)⁻¹ * ∫ s in Icc r t, adjointCollision (F s) (mildEvolution κ F t f s)
        (x + ((s - r) / κ) • v) v) := (hasSum_integral_flight D ht hr x v).mul_left _
  have h2 : Summable fun n => mildTerm κ F t f n r x v :=
    summable_of_bound D.summable fun n => (term_growth D ht n hr).bound x v
  unfold mildEvolution at h1 ⊢
  rw [h2.tsum_eq_zero_add, h1.tsum_eq]
  rfl

omit D ht in
lemma evolution_terminal (κ t : ℝ) (F : ℝ → Vec3 → Vec3 → ℝ) (f : Vec3 → Vec3 → ℝ) :
    mildEvolution κ F t f t = f := by
  funext x v
  unfold mildEvolution
  rw [tsum_eq_single 0 fun n hn => ?_]
  · simp [mildTerm]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    simp [mildTerm]

end Data

end HardSphereFluctuations.Lemma62.MildEvolution.MildEstimatesAux

namespace HardSphereFluctuations.Lemma62.MildEvolution

open scoped BigOperators
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Assembly
open MildEstimatesAux

/-- One collision keeps the class of functions with Gaussian growth, at the price of a small loss in
the exponent. -/
theorem adjointCollision_growth :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (b Δ A B : ℝ), 0 ≤ b → 0 < Δ → b + Δ < 1 / 8 → 0 ≤ A →
      ∀ F₀ h : Vec3 → Vec3 → ℝ, Continuous (Function.uncurry F₀) →
        (∀ v, ContDiff ℝ 1 fun x => F₀ x v) →
        (∀ j, Continuous (Function.uncurry (gradX F₀ j))) →
        (∀ x v, |F₀ x v| ≤ A * halfMaxwellian v) →
        (∀ j x v, |gradX F₀ j x v| ≤ A * halfMaxwellian v) →
        HasGaussianGrowth b B h →
        HasGaussianGrowth (b + Δ) (C₀ * A * (1 + (Real.sqrt Δ)⁻¹) * B) (adjointCollision F₀ h) ∧
          ∀ (j : Fin 3) (x v : Vec3), gradX (adjointCollision F₀ h) j x v =
            adjointCollision (gradX F₀ j) h x v + adjointCollision F₀ (gradX h j) x v := by
  obtain ⟨C₀, hC₀, hstep⟩ := exists_collision_growth
  refine ⟨C₀, hC₀, fun b Δ A B hb hΔ hbΔ hA F₀ h hc hd hcg hbd hbg hh => ?_⟩
  have hF : BackgroundAt A F₀ := ⟨hA, hc, hd, hcg, hbd, hbg⟩
  exact ⟨hstep b Δ A B hb hΔ hbΔ F₀ h hF hh,
    gradX_collision_of_growth hF hb (by linarith) hh⟩

/-- The terms of the series have growth constants with a finite sum, uniformly in `0 ≤ r ≤ t ≤ T`. -/
theorem exists_mildTerm_growth {T G C_F κ : ℝ} (hκ : 0 < κ) {F g : ℝ → Vec3 → Vec3 → ℝ}
    (hBG : IsTheorem41Background T G C_F κ F g) {f : Vec3 → Vec3 → ℝ} (hf : IsKineticTest f) :
    ∃ (b : ℝ) (a : ℕ → ℝ), 0 < b ∧ b < 1 / 8 ∧ (∀ n, 0 ≤ a n) ∧ Summable a ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ n : ℕ,
        ContinuousOn (fun q : ℝ × Vec3 × Vec3 => mildTerm κ F t f n q.1 q.2.1 q.2.2)
          (Set.Icc (0 : ℝ) t ×ˢ Set.univ) ∧
        ∀ r ∈ Set.Icc (0 : ℝ) t, HasGaussianGrowth b (a n) (mildTerm κ F t f n r) := by
  rcases lt_or_ge T 0 with hT | hT
  · exact ⟨1 / 16, fun _ => 0, by norm_num, by norm_num, fun _ => le_rfl, summable_zero,
      fun t ht => absurd (ht.1.trans ht.2) (not_le.mpr hT)⟩
  obtain ⟨b, A, a, F', D⟩ := exists_seriesData hT hκ hBG hf
  exact ⟨b, a, D.hb, D.hb8, D.ha, D.summable, fun t ht n =>
    ⟨term_continuousOn D ht n, fun r hr => term_growth D ht n hr⟩⟩

/-- The mild evolution has Gaussian growth uniformly in time, is continuous, takes the terminal value
`f`, and satisfies the integrated equation along the free flight that starts at `(r, x, v)`. -/
theorem mildEvolution_spec {T G C_F κ : ℝ} (hκ : 0 < κ) {F g : ℝ → Vec3 → Vec3 → ℝ}
    (hBG : IsTheorem41Background T G C_F κ F g) {f : Vec3 → Vec3 → ℝ} (hf : IsKineticTest f) :
    ∃ b C : ℝ, 0 < b ∧ b < 1 / 8 ∧ ∀ t ∈ Set.Icc (0 : ℝ) T,
      (∀ r ∈ Set.Icc (0 : ℝ) t, HasGaussianGrowth b C (mildEvolution κ F t f r)) ∧
      ContinuousOn (fun q : ℝ × Vec3 × Vec3 => mildEvolution κ F t f q.1 q.2.1 q.2.2)
        (Set.Icc (0 : ℝ) t ×ˢ Set.univ) ∧
      mildEvolution κ F t f t = f ∧
      ∀ r ∈ Set.Icc (0 : ℝ) t, ∀ x v : Vec3,
        IntegrableOn (fun s => adjointCollision (F s) (mildEvolution κ F t f s)
          (x + ((s - r) / κ) • v) v) (Set.Icc r t) ∧
        mildEvolution κ F t f r x v = f (x + ((t - r) / κ) • v) v +
          (κ ^ 2)⁻¹ * ∫ s in Set.Icc r t, adjointCollision (F s) (mildEvolution κ F t f s)
            (x + ((s - r) / κ) • v) v := by
  rcases lt_or_ge T 0 with hT | hT
  · exact ⟨1 / 16, 0, by norm_num, by norm_num,
      fun t ht => absurd (ht.1.trans ht.2) (not_le.mpr hT)⟩
  obtain ⟨b, A, a, F', D⟩ := exists_seriesData hT hκ hBG hf
  exact ⟨b, 2 * ∑' n, a n, D.hb, D.hb8, fun t ht =>
    ⟨fun r hr => evolution_growth D ht hr, evolution_continuousOn D ht,
      evolution_terminal κ t F f, fun r hr x v =>
        ⟨integrableOn_flight D ht hr x v, evolution_duhamel D ht hr x v⟩⟩⟩

end HardSphereFluctuations.Lemma62.MildEvolution
