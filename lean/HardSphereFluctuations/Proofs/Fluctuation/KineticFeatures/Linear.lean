-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.MildEstimates

@[expose] public section

/-!
# The mild evolution is linear in the terminal value

The collision integral is linear on functions with Gaussian growth, so every term of the iterated free-flight
formula is linear in the terminal value. The series converges absolutely, so its sum is linear too.
-/

namespace HardSphereFluctuations.Proofs.Fluctuation.KineticFeaturesAux

open scoped BigOperators
open MeasureTheory Set
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Assembly
open HardSphereFluctuations.Lemma62.MildEvolution.MildEstimatesAux

theorem pairDiff_combination (a b : ℝ) (h k : Vec3 → ℝ) (v w ω : Vec3) :
    pairDiff (fun u => a * h u + b * k u) v w ω = a * pairDiff h v w ω + b * pairDiff k v w ω := by
  unfold pairDiff
  ring

section Collision

variable {A A' β β' M M' : ℝ} {F h k : Vec3 → Vec3 → ℝ}

theorem colI_combination (a b : ℝ) (F h k : Vec3 → Vec3 → ℝ) (x v w : Vec3) (ω : UnitSphere3) :
    colI F (fun y u => a * h y u + b * k y u) x v w ω =
      a * colI F h x v w ω + b * colI F k x v w ω := by
  unfold colI
  rw [pairDiff_combination]
  ring

theorem colJ_combination (hh : ColHyp A β M F h) (hk : ColHyp A' β' M' F k) (a b : ℝ) (x v w : Vec3) :
    colJ F (fun y u => a * h y u + b * k y u) x v w = a * colJ F h x v w + b * colJ F k x v w := by
  unfold colJ
  simp only [colI_combination]
  rw [integral_add ((integrable_colI hh x v w).const_mul a) ((integrable_colI hk x v w).const_mul b),
    integral_const_mul, integral_const_mul]

/-- The collision integral is linear on functions with Gaussian growth. -/
theorem adjointCollision_combination (hh : ColHyp A β M F h) (hk : ColHyp A' β' M' F k) (a b : ℝ)
    (x v : Vec3) : adjointCollision F (fun y u => a * h y u + b * k y u) x v =
      a * adjointCollision F h x v + b * adjointCollision F k x v := by
  simp only [adjointCollision_eq, colJ_combination hh hk]
  rw [integral_add ((integrable_colJ hh x v).const_mul a) ((integrable_colJ hk x v).const_mul b),
    integral_const_mul, integral_const_mul]

end Collision

section Series

variable {κ T β β' A A' : ℝ} {m m' : ℕ → ℝ} {F F₁ F₂ : ℝ → Vec3 → Vec3 → ℝ} {f k : Vec3 → Vec3 → ℝ}

/-- Along a free flight the collision integral of each term is integrable in time. -/
theorem integrableOn_term_flight (D : SeriesData κ T β A m F F₁ f) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T)
    (n : ℕ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) t) (x v : Vec3) :
    IntegrableOn (fun s => adjointCollision (F s) (mildTerm κ F t f n s) (x + ((s - r) / κ) • v) v)
      (Icc r t) := by
  refine Integrable.mono' (g := fun _ => colN A β (m n) v * ∫ w, speedGauss w) (integrable_const _)
    (measurable_term_flight D ht n hr x v) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact abs_adjointCollision_le (term_colHyp D ht n ⟨hr.1.trans hs.1, hs.2⟩) _ v

/-- Every term of the iterated free-flight formula is linear in the terminal value. -/
theorem mildTerm_combination (D : SeriesData κ T β A m F F₁ f) (D' : SeriesData κ T β' A' m' F F₂ k)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (a b : ℝ) (n : ℕ) : ∀ r ∈ Icc (0 : ℝ) t,
      mildTerm κ F t (fun x v => a * f x v + b * k x v) n r =
        fun x v => a * mildTerm κ F t f n r x v + b * mildTerm κ F t k n r x v := by
  induction n with
  | zero => exact fun r _ => rfl
  | succ n ih =>
    intro r hr
    funext x v
    have e : ∀ s ∈ Icc r t, adjointCollision (F s)
        (mildTerm κ F t (fun x v => a * f x v + b * k x v) n s) (x + ((s - r) / κ) • v) v =
        a * adjointCollision (F s) (mildTerm κ F t f n s) (x + ((s - r) / κ) • v) v +
          b * adjointCollision (F s) (mildTerm κ F t k n s) (x + ((s - r) / κ) • v) v := by
      intro s hs
      have hs' : s ∈ Icc (0 : ℝ) t := ⟨hr.1.trans hs.1, hs.2⟩
      rw [ih s hs']
      exact adjointCollision_combination (term_colHyp D ht n hs') (term_colHyp D' ht n hs') a b _ v
    simp only [mildTerm]
    rw [setIntegral_congr_fun measurableSet_Icc e,
      integral_add ((integrableOn_term_flight D ht n hr x v).const_mul a)
        ((integrableOn_term_flight D' ht n hr x v).const_mul b),
      integral_const_mul, integral_const_mul]
    ring

theorem summable_mildTerm (D : SeriesData κ T β A m F F₁ f) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) t) (x v : Vec3) : Summable fun n => mildTerm κ F t f n r x v :=
  summable_of_bound D.summable fun n => (term_growth D ht n hr).bound x v

end Series

/-- The mild evolution is linear in the terminal value, at every point. -/
theorem mildEvolution_combination {T G C_F κ : ℝ} (hκ : 0 < κ) {F g : ℝ → Vec3 → Vec3 → ℝ}
    (hBG : IsTheorem41Background T G C_F κ F g) {f k : Vec3 → Vec3 → ℝ} (hf : IsKineticTest f)
    (hk : IsKineticTest k) (a b : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) t) :
    mildEvolution κ F t (fun x v => a * f x v + b * k x v) r =
      fun x v => a * mildEvolution κ F t f r x v + b * mildEvolution κ F t k r x v := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  obtain ⟨_, _, _, _, D⟩ := exists_seriesData hT hκ hBG hf
  obtain ⟨_, _, _, _, D'⟩ := exists_seriesData hT hκ hBG hk
  funext x v
  have h1 := (summable_mildTerm D ht hr x v).hasSum.mul_left a
  have h2 := (summable_mildTerm D' ht hr x v).hasSum.mul_left b
  have e : (fun n => mildTerm κ F t (fun x v => a * f x v + b * k x v) n r x v) =
      fun n => a * mildTerm κ F t f n r x v + b * mildTerm κ F t k n r x v :=
    funext fun n => congrFun (congrFun (mildTerm_combination D D' ht a b n r hr) x) v
  unfold mildEvolution
  rw [e]
  exact (h1.add h2).tsum_eq

end HardSphereFluctuations.Proofs.Fluctuation.KineticFeaturesAux
