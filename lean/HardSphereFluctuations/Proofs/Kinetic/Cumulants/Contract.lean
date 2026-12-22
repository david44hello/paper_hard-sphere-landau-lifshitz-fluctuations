-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Cumulants.Identity
public import HardSphereFluctuations.Proofs.Kinetic.Cumulants.Bounds

@[expose] public section

/-!
# The fourth moments for bounded functions of the records

The fourth cumulant has 15 terms, one for each partition of four labels. The three products of two second cumulants
are contracted in pairs of coordinates. This gives `15 m + 12 m²` for the central moment and
`15 m + 32 m² + 12 m³ + m⁴` for the moment.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.CumulantsAux

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

variable {R : Type*} [MeasurableSpace R] {F : ∀ n : ℕ, Measure (Fin n → R)} {μ m : ℝ} {G : R → ℝ}

/-! ### The cumulants of the envelope -/

theorem abs_cumInt_le (hμ : 0 < μ) (hm : 0 ≤ m) (hG : ∀ x, 0 ≤ G x) (hE : RealEnvelope F μ G m) {k : ℕ}
    (hk : 1 ≤ k) {w : Fin k → R → ℝ} (hw : ∀ i, IsBM (w i)) (n : Fin k → ℕ) (hn : ∀ i, 1 ≤ n i)
    (hn4 : ∑ i, n i ≤ 4) (hb : ∀ q : Fin k → R, ∏ i, w i (q i) = ∏ i, G (q i) ^ n i) :
    |μ ^ k * cumInt F w| ≤ m := by
  have h := abs_sum_cumInt_le hμ hm hG hE ({0} : Finset (Fin 1)) (fun _ => 1) hk (fun _ => w) (fun _ => hw) n hn hn4
    zero_le_one (fun q => by
      rw [Finset.sum_singleton, one_mul, one_mul, hb q, abs_of_nonneg]
      exact Finset.prod_nonneg fun i _ => pow_nonneg (hG _) _)
  rwa [Finset.sum_singleton, one_mul, one_mul] at h

theorem abs_kap1_le (hμ : 0 < μ) (hm : 0 ≤ m) (hb : IsBM G) (hG : ∀ x, 0 ≤ G x) (hE : RealEnvelope F μ G m) :
    |kap1 F μ G| ≤ m := by
  have h0 : |μ ^ 1 * cumInt F ![G]| ≤ m :=
    abs_cumInt_le hμ hm hG hE (by decide) (isBM_one hb) ![1] (by decide)
      (by decide) (by
        intro q
        simp only [Fin.prod_univ_one, Matrix.cons_val]
        ring)
  rw [abs_le] at h0 ⊢
  simp only [kap1]
  constructor <;> linarith

theorem abs_kap2_le (hμ : 0 < μ) (hm : 0 ≤ m) (hb : IsBM G) (hG : ∀ x, 0 ≤ G x) (hE : RealEnvelope F μ G m) :
    |kap2 F μ G G| ≤ 2 * m := by
  have h0 : |μ ^ 2 * cumInt F ![G, G]| ≤ m :=
    abs_cumInt_le hμ hm hG hE (by decide) (isBM_two hb hb) ![1, 1] (by decide)
      (by decide) (by
        intro q
        simp only [Fin.prod_univ_two, Matrix.cons_val]
        ring)
  have h1 : |μ ^ 1 * cumInt F ![G * G]| ≤ m :=
    abs_cumInt_le hμ hm hG hE (by decide) (isBM_one ((hb).mul (hb))) ![2] (by decide)
      (by decide) (by
        intro q
        simp only [Fin.prod_univ_one, Matrix.cons_val, Pi.mul_apply]
        ring)
  rw [abs_le] at h0 h1 ⊢
  simp only [kap2]
  constructor <;> linarith

theorem abs_kap3_le (hμ : 0 < μ) (hm : 0 ≤ m) (hb : IsBM G) (hG : ∀ x, 0 ≤ G x) (hE : RealEnvelope F μ G m) :
    |kap3 F μ G G G| ≤ 5 * m := by
  have h0 : |μ ^ 3 * cumInt F ![G, G, G]| ≤ m :=
    abs_cumInt_le hμ hm hG hE (by decide) (isBM_three hb hb hb) ![1, 1, 1] (by decide)
      (by decide) (by
        intro q
        simp only [Fin.prod_univ_three, Matrix.cons_val]
        ring)
  have h1 : |μ ^ 2 * cumInt F ![G * G, G]| ≤ m :=
    abs_cumInt_le hμ hm hG hE (by decide) (isBM_two ((hb).mul (hb)) hb) ![2, 1] (by decide)
      (by decide) (by
        intro q
        simp only [Fin.prod_univ_two, Matrix.cons_val, Pi.mul_apply]
        ring)
  have h2 : |μ ^ 2 * cumInt F ![G, G * G]| ≤ m :=
    abs_cumInt_le hμ hm hG hE (by decide) (isBM_two hb ((hb).mul (hb))) ![1, 2] (by decide)
      (by decide) (by
        intro q
        simp only [Fin.prod_univ_two, Matrix.cons_val, Pi.mul_apply]
        ring)
  have h4 : |μ ^ 1 * cumInt F ![G * (G * G)]| ≤ m :=
    abs_cumInt_le hμ hm hG hE (by decide) (isBM_one ((hb).mul ((hb).mul (hb)))) ![3] (by decide)
      (by decide) (by
        intro q
        simp only [Fin.prod_univ_one, Matrix.cons_val, Pi.mul_apply]
        ring)
  rw [abs_le] at h0 h1 h2 h4 ⊢
  simp only [kap3]
  constructor <;> linarith

theorem abs_kap4_le (hμ : 0 < μ) (hm : 0 ≤ m) (hb : IsBM G) (hG : ∀ x, 0 ≤ G x) (hE : RealEnvelope F μ G m) :
    |kap4 F μ G G G G| ≤ 15 * m := by
  have h0 : |μ ^ 4 * cumInt F ![G, G, G, G]| ≤ m :=
    abs_cumInt_le hμ hm hG hE (by decide) (isBM_four hb hb hb hb) ![1, 1, 1, 1] (by decide)
      (by decide) (by
        intro q
        simp only [Fin.prod_univ_four, Matrix.cons_val]
        ring)
  have h1 : |μ ^ 3 * cumInt F ![G * G, G, G]| ≤ m :=
    abs_cumInt_le hμ hm hG hE (by decide) (isBM_three ((hb).mul (hb)) hb hb) ![2, 1, 1] (by decide)
      (by decide) (by
        intro q
        simp only [Fin.prod_univ_three, Matrix.cons_val, Pi.mul_apply]
        ring)
  have h2 : |μ ^ 3 * cumInt F ![G, G * G, G]| ≤ m :=
    abs_cumInt_le hμ hm hG hE (by decide) (isBM_three hb ((hb).mul (hb)) hb) ![1, 2, 1] (by decide)
      (by decide) (by
        intro q
        simp only [Fin.prod_univ_three, Matrix.cons_val, Pi.mul_apply]
        ring)
  have h3 : |μ ^ 3 * cumInt F ![G, G, G * G]| ≤ m :=
    abs_cumInt_le hμ hm hG hE (by decide) (isBM_three hb hb ((hb).mul (hb))) ![1, 1, 2] (by decide)
      (by decide) (by
        intro q
        simp only [Fin.prod_univ_three, Matrix.cons_val, Pi.mul_apply]
        ring)
  have h7 : |μ ^ 2 * cumInt F ![G * (G * G), G]| ≤ m :=
    abs_cumInt_le hμ hm hG hE (by decide) (isBM_two ((hb).mul ((hb).mul (hb))) hb) ![3, 1] (by decide)
      (by decide) (by
        intro q
        simp only [Fin.prod_univ_two, Matrix.cons_val, Pi.mul_apply]
        ring)
  have h8 : |μ ^ 2 * cumInt F ![G * G, G * G]| ≤ m :=
    abs_cumInt_le hμ hm hG hE (by decide) (isBM_two ((hb).mul (hb)) ((hb).mul (hb))) ![2, 2] (by decide)
      (by decide) (by
        intro q
        simp only [Fin.prod_univ_two, Matrix.cons_val, Pi.mul_apply]
        ring)
  have h10 : |μ ^ 2 * cumInt F ![G, G * (G * G)]| ≤ m :=
    abs_cumInt_le hμ hm hG hE (by decide) (isBM_two hb ((hb).mul ((hb).mul (hb)))) ![1, 3] (by decide)
      (by decide) (by
        intro q
        simp only [Fin.prod_univ_two, Matrix.cons_val, Pi.mul_apply]
        ring)
  have h14 : |μ ^ 1 * cumInt F ![G * (G * (G * G))]| ≤ m :=
    abs_cumInt_le hμ hm hG hE (by decide) (isBM_one ((hb).mul ((hb).mul ((hb).mul (hb))))) ![4] (by decide)
      (by decide) (by
        intro q
        simp only [Fin.prod_univ_one, Matrix.cons_val, Pi.mul_apply]
        ring)
  rw [abs_le] at h0 h1 h2 h3 h7 h8 h10 h14 ⊢
  simp only [kap4]
  constructor <;> linarith

theorem abs_mul_le_of_le {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) : |x * y| ≤ a * b := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

/-- The moment of the envelope from the bounds of its cumulants. -/
theorem moment_combination_le {k1 k2 k3 k4 : ℝ} (h1 : |k1| ≤ m) (h2 : |k2| ≤ 2 * m) (h3 : |k3| ≤ 5 * m)
    (h4 : |k4| ≤ 15 * m) :
    k4 + (k1 * k3 + k1 * k3 + k1 * k3 + k1 * k3) + (k2 * k2 + k2 * k2 + k2 * k2) +
        (k1 * k1 * k2 + k1 * k1 * k2 + k1 * k1 * k2 + k1 * k1 * k2 + k1 * k1 * k2 + k1 * k1 * k2) +
        k1 * k1 * k1 * k1 ≤ 15 * m + 32 * m ^ 2 + 12 * m ^ 3 + m ^ 4 := by
  have h11 := abs_mul_le_of_le h1 h1
  have e13 := (le_abs_self _).trans (abs_mul_le_of_le h1 h3)
  have e22 := (le_abs_self _).trans (abs_mul_le_of_le h2 h2)
  have e112 := (le_abs_self _).trans (abs_mul_le_of_le h11 h2)
  have e1111 := (le_abs_self _).trans (abs_mul_le_of_le (abs_mul_le_of_le h11 h1) h1)
  have e4 := (le_abs_self _).trans h4
  linarith

/-! ### Sums over the coordinates -/

section Coordinates

variable {ι : Type*} {s : Finset ι} {u : ι → R → ℝ}

theorem sum_cumInt_four_le (hμ : 0 < μ) (hm : 0 ≤ m) (hG : ∀ x, 0 ≤ G x) (hE : RealEnvelope F μ G m)
    (hu : ∀ x, ∑ i ∈ s, u i x ^ 2 ≤ G x ^ 2) {k : ℕ} (hk : 1 ≤ k) {w : ι × ι → Fin k → R → ℝ}
    (hw : ∀ p i, IsBM (w p i)) (n : Fin k → ℕ) (hn : ∀ i, 1 ≤ n i) (hn4 : ∑ i, n i ≤ 4) (x : Fin 4 → Fin k)
    (h1 : ∀ (p : ι × ι) (q : Fin k → R),
      ∏ i, w p i (q i) = u p.1 (q (x 0)) * u p.1 (q (x 1)) * (u p.2 (q (x 2)) * u p.2 (q (x 3))))
    (h2 : ∀ q : Fin k → R, G (q (x 0)) * G (q (x 1)) * (G (q (x 2)) * G (q (x 3))) = ∏ i, G (q i) ^ n i) :
    μ ^ k * ∑ p ∈ s ×ˢ s, cumInt F (w p) ≤ m := by
  have h := abs_sum_cumInt_le hμ hm hG hE (s ×ˢ s) (fun _ => 1) hk w hw n hn hn4 zero_le_one (fun q => by
    simp only [one_mul, h1]
    rw [← h2 q]
    exact abs_sum_four_le hG hu _ _ _ _)
  simp only [one_mul] at h
  exact (le_abs_self _).trans h

theorem sum_kap4_le (hμ : 0 < μ) (hm : 0 ≤ m) (hG : ∀ x, 0 ≤ G x) (hE : RealEnvelope F μ G m)
    (hb : ∀ i, IsBM (u i)) (hu : ∀ x, ∑ i ∈ s, u i x ^ 2 ≤ G x ^ 2) :
    ∑ p ∈ s ×ˢ s, kap4 F μ (u p.1) (u p.1) (u p.2) (u p.2) ≤ 15 * m := by
  have h0 : μ ^ 4 * ∑ p ∈ s ×ˢ s, cumInt F ![u p.1, u p.1, u p.2, u p.2] ≤ m :=
    sum_cumInt_four_le hμ hm hG hE hu (by decide)
      (fun p => isBM_four (hb p.1) (hb p.1) (hb p.2) (hb p.2))
      ![1, 1, 1, 1] (by decide) (by decide) ![0, 1, 2, 3]
      (by
        intro p q
        simp only [Fin.prod_univ_four, Matrix.cons_val]
        ring)
      (by
        intro q
        simp only [Fin.prod_univ_four, Matrix.cons_val]
        ring)
  have h1 : μ ^ 3 * ∑ p ∈ s ×ˢ s, cumInt F ![u p.1 * u p.1, u p.2, u p.2] ≤ m :=
    sum_cumInt_four_le hμ hm hG hE hu (by decide)
      (fun p => isBM_three ((hb p.1).mul (hb p.1)) (hb p.2) (hb p.2))
      ![2, 1, 1] (by decide) (by decide) ![0, 0, 1, 2]
      (by
        intro p q
        simp only [Fin.prod_univ_three, Matrix.cons_val, Pi.mul_apply]
        ring)
      (by
        intro q
        simp only [Fin.prod_univ_three, Matrix.cons_val]
        ring)
  have h2 : μ ^ 3 * ∑ p ∈ s ×ˢ s, cumInt F ![u p.1, u p.1 * u p.2, u p.2] ≤ m :=
    sum_cumInt_four_le hμ hm hG hE hu (by decide)
      (fun p => isBM_three (hb p.1) ((hb p.1).mul (hb p.2)) (hb p.2))
      ![1, 2, 1] (by decide) (by decide) ![1, 0, 1, 2]
      (by
        intro p q
        simp only [Fin.prod_univ_three, Matrix.cons_val, Pi.mul_apply]
        ring)
      (by
        intro q
        simp only [Fin.prod_univ_three, Matrix.cons_val]
        ring)
  have h3 : μ ^ 3 * ∑ p ∈ s ×ˢ s, cumInt F ![u p.1, u p.2, u p.1 * u p.2] ≤ m :=
    sum_cumInt_four_le hμ hm hG hE hu (by decide)
      (fun p => isBM_three (hb p.1) (hb p.2) ((hb p.1).mul (hb p.2)))
      ![1, 1, 2] (by decide) (by decide) ![2, 0, 1, 2]
      (by
        intro p q
        simp only [Fin.prod_univ_three, Matrix.cons_val, Pi.mul_apply]
        ring)
      (by
        intro q
        simp only [Fin.prod_univ_three, Matrix.cons_val]
        ring)
  have h4 : μ ^ 3 * ∑ p ∈ s ×ˢ s, cumInt F ![u p.1, u p.1 * u p.2, u p.2] ≤ m :=
    sum_cumInt_four_le hμ hm hG hE hu (by decide)
      (fun p => isBM_three (hb p.1) ((hb p.1).mul (hb p.2)) (hb p.2))
      ![1, 2, 1] (by decide) (by decide) ![0, 1, 1, 2]
      (by
        intro p q
        simp only [Fin.prod_univ_three, Matrix.cons_val, Pi.mul_apply]
        ring)
      (by
        intro q
        simp only [Fin.prod_univ_three, Matrix.cons_val]
        ring)
  have h5 : μ ^ 3 * ∑ p ∈ s ×ˢ s, cumInt F ![u p.1, u p.2, u p.1 * u p.2] ≤ m :=
    sum_cumInt_four_le hμ hm hG hE hu (by decide)
      (fun p => isBM_three (hb p.1) (hb p.2) ((hb p.1).mul (hb p.2)))
      ![1, 1, 2] (by decide) (by decide) ![0, 2, 1, 2]
      (by
        intro p q
        simp only [Fin.prod_univ_three, Matrix.cons_val, Pi.mul_apply]
        ring)
      (by
        intro q
        simp only [Fin.prod_univ_three, Matrix.cons_val]
        ring)
  have h6 : μ ^ 3 * ∑ p ∈ s ×ˢ s, cumInt F ![u p.1, u p.1, u p.2 * u p.2] ≤ m :=
    sum_cumInt_four_le hμ hm hG hE hu (by decide)
      (fun p => isBM_three (hb p.1) (hb p.1) ((hb p.2).mul (hb p.2)))
      ![1, 1, 2] (by decide) (by decide) ![0, 1, 2, 2]
      (by
        intro p q
        simp only [Fin.prod_univ_three, Matrix.cons_val, Pi.mul_apply])
      (by
        intro q
        simp only [Fin.prod_univ_three, Matrix.cons_val]
        ring)
  have h7 : μ ^ 2 * ∑ p ∈ s ×ˢ s, cumInt F ![u p.1 * (u p.1 * u p.2), u p.2] ≤ m :=
    sum_cumInt_four_le hμ hm hG hE hu (by decide)
      (fun p => isBM_two ((hb p.1).mul ((hb p.1).mul (hb p.2))) (hb p.2))
      ![3, 1] (by decide) (by decide) ![0, 0, 0, 1]
      (by
        intro p q
        simp only [Fin.prod_univ_two, Matrix.cons_val, Pi.mul_apply]
        ring)
      (by
        intro q
        simp only [Fin.prod_univ_two, Matrix.cons_val]
        ring)
  have h8 : μ ^ 2 * ∑ p ∈ s ×ˢ s, cumInt F ![u p.1 * u p.2, u p.1 * u p.2] ≤ m :=
    sum_cumInt_four_le hμ hm hG hE hu (by decide)
      (fun p => isBM_two ((hb p.1).mul (hb p.2)) ((hb p.1).mul (hb p.2)))
      ![2, 2] (by decide) (by decide) ![1, 0, 0, 1]
      (by
        intro p q
        simp only [Fin.prod_univ_two, Matrix.cons_val, Pi.mul_apply]
        ring)
      (by
        intro q
        simp only [Fin.prod_univ_two, Matrix.cons_val]
        ring)
  have h9 : μ ^ 2 * ∑ p ∈ s ×ˢ s, cumInt F ![u p.1 * u p.2, u p.1 * u p.2] ≤ m :=
    sum_cumInt_four_le hμ hm hG hE hu (by decide)
      (fun p => isBM_two ((hb p.1).mul (hb p.2)) ((hb p.1).mul (hb p.2)))
      ![2, 2] (by decide) (by decide) ![0, 1, 0, 1]
      (by
        intro p q
        simp only [Fin.prod_univ_two, Matrix.cons_val, Pi.mul_apply]
        ring)
      (by
        intro q
        simp only [Fin.prod_univ_two, Matrix.cons_val]
        ring)
  have h10 : μ ^ 2 * ∑ p ∈ s ×ˢ s, cumInt F ![u p.2, u p.1 * (u p.1 * u p.2)] ≤ m :=
    sum_cumInt_four_le hμ hm hG hE hu (by decide)
      (fun p => isBM_two (hb p.2) ((hb p.1).mul ((hb p.1).mul (hb p.2))))
      ![1, 3] (by decide) (by decide) ![1, 1, 0, 1]
      (by
        intro p q
        simp only [Fin.prod_univ_two, Matrix.cons_val, Pi.mul_apply]
        ring)
      (by
        intro q
        simp only [Fin.prod_univ_two, Matrix.cons_val]
        ring)
  have h11 : μ ^ 2 * ∑ p ∈ s ×ˢ s, cumInt F ![u p.1 * u p.1, u p.2 * u p.2] ≤ m :=
    sum_cumInt_four_le hμ hm hG hE hu (by decide)
      (fun p => isBM_two ((hb p.1).mul (hb p.1)) ((hb p.2).mul (hb p.2)))
      ![2, 2] (by decide) (by decide) ![0, 0, 1, 1]
      (by
        intro p q
        simp only [Fin.prod_univ_two, Matrix.cons_val, Pi.mul_apply])
      (by
        intro q
        simp only [Fin.prod_univ_two, Matrix.cons_val]
        ring)
  have h12 : μ ^ 2 * ∑ p ∈ s ×ˢ s, cumInt F ![u p.1, u p.1 * (u p.2 * u p.2)] ≤ m :=
    sum_cumInt_four_le hμ hm hG hE hu (by decide)
      (fun p => isBM_two (hb p.1) ((hb p.1).mul ((hb p.2).mul (hb p.2))))
      ![1, 3] (by decide) (by decide) ![1, 0, 1, 1]
      (by
        intro p q
        simp only [Fin.prod_univ_two, Matrix.cons_val, Pi.mul_apply]
        ring)
      (by
        intro q
        simp only [Fin.prod_univ_two, Matrix.cons_val]
        ring)
  have h13 : μ ^ 2 * ∑ p ∈ s ×ˢ s, cumInt F ![u p.1, u p.1 * (u p.2 * u p.2)] ≤ m :=
    sum_cumInt_four_le hμ hm hG hE hu (by decide)
      (fun p => isBM_two (hb p.1) ((hb p.1).mul ((hb p.2).mul (hb p.2))))
      ![1, 3] (by decide) (by decide) ![0, 1, 1, 1]
      (by
        intro p q
        simp only [Fin.prod_univ_two, Matrix.cons_val, Pi.mul_apply]
        ring)
      (by
        intro q
        simp only [Fin.prod_univ_two, Matrix.cons_val]
        ring)
  have h14 : μ ^ 1 * ∑ p ∈ s ×ˢ s, cumInt F ![u p.1 * (u p.1 * (u p.2 * u p.2))] ≤ m :=
    sum_cumInt_four_le hμ hm hG hE hu (by decide)
      (fun p => isBM_one ((hb p.1).mul ((hb p.1).mul ((hb p.2).mul (hb p.2)))))
      ![4] (by decide) (by decide) ![0, 0, 0, 0]
      (by
        intro p q
        simp only [Fin.prod_univ_one, Matrix.cons_val, Pi.mul_apply]
        ring)
      (by
        intro q
        simp only [Fin.prod_univ_one, Matrix.cons_val]
        ring)
  simp only [kap4, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith

theorem abs_sum_cumInt_two_le (hμ : 0 < μ) (hm : 0 ≤ m) (hG : ∀ x, 0 ≤ G x) (hE : RealEnvelope F μ G m)
    (hu : ∀ x, ∑ i ∈ s, u i x ^ 2 ≤ G x ^ 2) {k : ℕ} (hk : 1 ≤ k) {w : ι → Fin k → R → ℝ}
    (hw : ∀ i l, IsBM (w i l)) (n : Fin k → ℕ) (hn : ∀ l, 1 ≤ n l) (hn4 : ∑ l, n l ≤ 4) (x : Fin 2 → Fin k)
    (h1 : ∀ (i : ι) (q : Fin k → R), ∏ l, w i l (q l) = u i (q (x 0)) * u i (q (x 1)))
    (h2 : ∀ q : Fin k → R, G (q (x 0)) * G (q (x 1)) = ∏ l, G (q l) ^ n l) :
    |μ ^ k * ∑ i ∈ s, cumInt F (w i)| ≤ m := by
  have h := abs_sum_cumInt_le hμ hm hG hE s (fun _ => 1) hk w hw n hn hn4 zero_le_one (fun q => by
    simp only [one_mul, h1]
    rw [← h2 q]
    exact abs_sum_mul_le hG hu _ _)
  simpa only [one_mul] using h

/-- The trace of the covariance. -/
theorem abs_sum_kap2_le (hμ : 0 < μ) (hm : 0 ≤ m) (hG : ∀ x, 0 ≤ G x) (hE : RealEnvelope F μ G m)
    (hb : ∀ i, IsBM (u i)) (hu : ∀ x, ∑ i ∈ s, u i x ^ 2 ≤ G x ^ 2) :
    |∑ i ∈ s, kap2 F μ (u i) (u i)| ≤ 2 * m := by
  have h1 : |μ ^ 2 * ∑ i ∈ s, cumInt F ![u i, u i]| ≤ m :=
    abs_sum_cumInt_two_le hμ hm hG hE hu (by decide) (fun i => isBM_two (hb i) (hb i)) ![1, 1] (by decide) (by decide)
      ![0, 1]
      (by
        intro i q
        simp only [Fin.prod_univ_two, Matrix.cons_val])
      (by
        intro q
        simp only [Fin.prod_univ_two, Matrix.cons_val, pow_one])
  have h2 : |μ ^ 1 * ∑ i ∈ s, cumInt F ![u i * u i]| ≤ m :=
    abs_sum_cumInt_two_le hμ hm hG hE hu (by decide) (fun i => isBM_one ((hb i).mul (hb i))) ![2] (by decide)
      (by decide) ![0, 0]
      (by
        intro i q
        simp only [Fin.prod_univ_one, Matrix.cons_val, Pi.mul_apply])
      (by
        intro q
        simp only [Fin.prod_univ_one, Matrix.cons_val]
        ring)
  rw [pow_one] at h2
  simp only [kap2, Finset.sum_add_distrib, ← Finset.mul_sum]
  exact (abs_add_le _ _).trans (by linarith)

theorem sum_mul_cumInt_two_le (hμ : 0 < μ) (hm : 0 ≤ m) (hG : ∀ x, 0 ≤ G x) (hE : RealEnvelope F μ G m)
    (hu : ∀ x, ∑ i ∈ s, u i x ^ 2 ≤ G x ^ 2) (B : ι × ι → ℝ) {k : ℕ} (hk : 1 ≤ k) {w : ι × ι → Fin k → R → ℝ}
    (hw : ∀ p l, IsBM (w p l)) (n : Fin k → ℕ) (hn : ∀ l, 1 ≤ n l) (hn4 : ∑ l, n l ≤ 4) (x : Fin 2 → Fin k)
    (h1 : ∀ (p : ι × ι) (q : Fin k → R), ∏ l, w p l (q l) = u p.1 (q (x 0)) * u p.2 (q (x 1)))
    (h2 : ∀ q : Fin k → R, G (q (x 0)) * G (q (x 1)) = ∏ l, G (q l) ^ n l) :
    μ ^ k * ∑ p ∈ s ×ˢ s, B p * cumInt F (w p) ≤ √(∑ p ∈ s ×ˢ s, B p ^ 2) * m := by
  have h := abs_sum_cumInt_le hμ hm hG hE (s ×ˢ s) B hk w hw n hn hn4
    (Real.sqrt_nonneg (∑ p ∈ s ×ˢ s, B p ^ 2)) (fun q => by
      simp only [h1]
      rw [← h2 q]
      exact abs_sum_matrix_le hG hu B _ _)
  exact (le_abs_self _).trans h

/-- The Hilbert-Schmidt norm of the covariance. -/
theorem sum_kap2_sq_le (hμ : 0 < μ) (hm : 0 ≤ m) (hG : ∀ x, 0 ≤ G x) (hE : RealEnvelope F μ G m)
    (hb : ∀ i, IsBM (u i)) (hu : ∀ x, ∑ i ∈ s, u i x ^ 2 ≤ G x ^ 2) :
    ∑ p ∈ s ×ˢ s, kap2 F μ (u p.1) (u p.2) ^ 2 ≤ (2 * m) ^ 2 := by
  set B : ι × ι → ℝ := fun p => kap2 F μ (u p.1) (u p.2) with hB
  have h1 : μ ^ 2 * ∑ p ∈ s ×ˢ s, B p * cumInt F ![u p.1, u p.2] ≤ √(∑ p ∈ s ×ˢ s, B p ^ 2) * m :=
    sum_mul_cumInt_two_le hμ hm hG hE hu B (by decide) (fun p => isBM_two (hb p.1) (hb p.2)) ![1, 1] (by decide)
      (by decide) ![0, 1]
      (by
        intro i q
        simp only [Fin.prod_univ_two, Matrix.cons_val])
      (by
        intro q
        simp only [Fin.prod_univ_two, Matrix.cons_val, pow_one])
  have h2 : μ ^ 1 * ∑ p ∈ s ×ˢ s, B p * cumInt F ![u p.1 * u p.2] ≤ √(∑ p ∈ s ×ˢ s, B p ^ 2) * m :=
    sum_mul_cumInt_two_le hμ hm hG hE hu B (by decide) (fun p => isBM_one ((hb p.1).mul (hb p.2))) ![2] (by decide)
      (by decide) ![0, 0]
      (by
        intro i q
        simp only [Fin.prod_univ_one, Matrix.cons_val, Pi.mul_apply])
      (by
        intro q
        simp only [Fin.prod_univ_one, Matrix.cons_val]
        ring)
  have hQ : 0 ≤ ∑ p ∈ s ×ˢ s, B p ^ 2 := Finset.sum_nonneg fun p _ => sq_nonneg _
  have hsum : ∑ p ∈ s ×ˢ s, B p ^ 2 =
      μ ^ 2 * ∑ p ∈ s ×ˢ s, B p * cumInt F ![u p.1, u p.2] +
        μ ^ 1 * ∑ p ∈ s ×ˢ s, B p * cumInt F ![u p.1 * u p.2] := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hp : B p = μ ^ 2 * cumInt F ![u p.1, u p.2] + μ * cumInt F ![u p.1 * u p.2] := rfl
    calc B p ^ 2 = B p * (μ ^ 2 * cumInt F ![u p.1, u p.2] + μ * cumInt F ![u p.1 * u p.2]) := by rw [← hp, sq]
      _ = _ := by ring
  have hr := Real.sqrt_nonneg (∑ p ∈ s ×ˢ s, B p ^ 2)
  have hrr := Real.sq_sqrt hQ
  have hle : √(∑ p ∈ s ×ˢ s, B p ^ 2) ≤ 2 * m := by
    by_contra hlt
    rw [not_le] at hlt
    nlinarith
  calc ∑ p ∈ s ×ˢ s, B p ^ 2 = √(∑ p ∈ s ×ˢ s, B p ^ 2) ^ 2 := hrr.symm
    _ ≤ (2 * m) ^ 2 := pow_le_pow_left₀ hr hle 2

/-- The sum over the coordinates of the central fourth moments. -/
theorem sum_central_le (hμ : 0 < μ) (hm : 0 ≤ m) (hG : ∀ x, 0 ≤ G x) (hE : RealEnvelope F μ G m)
    (hb : ∀ i, IsBM (u i)) (hu : ∀ x, ∑ i ∈ s, u i x ^ 2 ≤ G x ^ 2) :
    ∑ p ∈ s ×ˢ s, (kap4 F μ (u p.1) (u p.1) (u p.2) (u p.2) +
        (kap2 F μ (u p.1) (u p.1) * kap2 F μ (u p.2) (u p.2) + kap2 F μ (u p.1) (u p.2) * kap2 F μ (u p.1) (u p.2) +
          kap2 F μ (u p.1) (u p.2) * kap2 F μ (u p.1) (u p.2))) ≤ 15 * m + 12 * m ^ 2 := by
  have h4 := sum_kap4_le hμ hm hG hE hb hu
  have ht := abs_sum_kap2_le hμ hm hG hE hb hu
  have hs := sum_kap2_sq_le hμ hm hG hE hb hu
  have ht2 : ∑ p ∈ s ×ˢ s, kap2 F μ (u p.1) (u p.1) * kap2 F μ (u p.2) (u p.2) ≤ (2 * m) ^ 2 := by
    rw [Finset.sum_product, ← Finset.sum_mul_sum s s (fun i => kap2 F μ (u i) (u i)) fun j => kap2 F μ (u j) (u j),
      ← sq, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ht 2
  simp only [Finset.sum_add_distrib, ← sq]
  linarith

end Coordinates

end HardSphereFluctuations.Proofs.Kinetic.CumulantsAux
