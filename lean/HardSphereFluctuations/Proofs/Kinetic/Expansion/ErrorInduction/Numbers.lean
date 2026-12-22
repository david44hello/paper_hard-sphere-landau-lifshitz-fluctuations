-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.Elementary

@[expose] public section

/-!
# The size of the caps

With `b = A_{i+1}` the caps are `Λ_{i+1} = b^30`, `A_i = b^900` and `Λ_i = b^27000`. The number of the labels after one
slab is at most `b^62`, so all combinatorial factors are at most `exp (7 b^124)`, and `exp (-κ b^27000)` absorbs them.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.ErrorInductionAux

open scoped BigOperators
open Set Filter

/-! ### The caps as powers -/

theorem sizeCap_eq (ε : ℝ) (L i : ℕ) : sizeCap ε L i = rootCap ε L i ^ 30 := by
  rw [sizeCap, rootCap, ← pow_mul, mul_comm]

theorem rootCap_step (ε : ℝ) {L i : ℕ} (hi : i < L) : rootCap ε L i = rootCap ε L (i + 1) ^ 900 := by
  rw [rootCap, rootCap, ← pow_mul, ← pow_succ]
  congr 2
  omega

theorem sizeCap_step (ε : ℝ) {L i : ℕ} (hi : i < L) : sizeCap ε L i = rootCap ε L (i + 1) ^ 27000 := by
  rw [sizeCap_eq, rootCap_step ε hi, ← pow_mul]

theorem le_rootCap (ε : ℝ) (L i : ℕ) : ⌈|Real.log ε|⌉₊ ≤ rootCap ε L i :=
  Nat.le_self_pow (pow_ne_zero _ (by norm_num)) _

theorem rootCap_last (ε : ℝ) (L : ℕ) : rootCap ε L L = ⌈|Real.log ε|⌉₊ := by simp [rootCap]

/-! ### The number of the labels -/

theorem freshBound_le {ε T : ℝ} {Γ L i v : ℕ} (hb : 2 ≤ rootCap ε L (i + 1)) (hv : 2 * v ≤ rootCap ε L (i + 1)) :
    (slabOf ε T Γ L i).freshBound v ≤ rootCap ε L (i + 1) ^ 61 := by
  simp only [Slab.freshBound, slabOf, sizeCap_eq]
  set b := rootCap ε L (i + 1)
  have h1 : v + 1 ≤ b := by omega
  have h2 : b ^ 30 / 2 - 1 ≤ b ^ 30 := (Nat.sub_le _ _).trans (Nat.div_le_self _ _)
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 h2)).trans_eq (by ring)

theorem two_mul_pow_le {b : ℕ} (hb : 2 ≤ b) (k : ℕ) : 2 * b ^ k ≤ b ^ (k + 1) := by
  rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_left _ hb

theorem labels_le {b v j : ℕ} (hb : 2 ≤ b) (hv : 2 * v ≤ b) (hj : j ≤ b ^ 61) : v + j ≤ b ^ 62 := by
  have h1 : b ≤ b ^ 61 := Nat.le_self_pow (by norm_num) b
  have h2 : 2 * b ^ 61 ≤ b ^ 62 := two_mul_pow_le hb 61
  omega

theorem two_labels_le {b v j : ℕ} (hb : 2 ≤ b) (hv : 2 * v ≤ b) (hj : j ≤ b ^ 61) : 2 * (v + j) ≤ b ^ 900 := by
  have h1 := labels_le hb hv hj
  have h2 : 2 * b ^ 62 ≤ b ^ 63 := two_mul_pow_le hb 62
  have h3 : b ^ 63 ≤ b ^ 900 := pow_le_pow_right₀ (by omega) (by norm_num)
  omega

/-! ### The factors of one step -/

theorem activity_le_exp {ε b : ℝ} (hε : 0 < ε) (hb : |Real.log ε| ≤ b) : activity ε ≤ Real.exp (2 * b) := by
  have h : activity ε = Real.exp (2 * -Real.log ε) := by
    rw [activity, mul_neg, Real.exp_neg, two_mul, Real.exp_add, Real.exp_log hε, sq]
  rw [h]
  exact Real.exp_le_exp.2 (by linarith [neg_le_abs (Real.log ε)])

theorem two_le_exp_one : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]

theorem two_pow_le_exp (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp n := by
  calc (2 : ℝ) ^ n ≤ Real.exp 1 ^ n := pow_le_pow_left₀ zero_le_two two_le_exp_one n
    _ = Real.exp n := by rw [← Real.exp_nat_mul, mul_one]

theorem coefficient_le {ε : ℝ} (hε : 0 < ε) {b j : ℕ} (hb : |Real.log ε| ≤ b) :
    activity ε ^ j / j.factorial ≤ Real.exp (2 * b * j) := by
  have h0 : 0 ≤ activity ε := by unfold activity; positivity
  refine (div_le_self (pow_nonneg h0 j) (by exact_mod_cast j.factorial_pos)).trans ?_
  refine (pow_le_pow_left₀ h0 (activity_le_exp hε hb) j).trans_eq ?_
  rw [← Real.exp_nat_mul, mul_comm]

/-- One summand of a step, without the error. -/
theorem summand_le {ε : ℝ} (hε : 0 < ε) {b v j : ℕ} (hb : 2 ≤ b) (hlog : |Real.log ε| ≤ b) (hv : 2 * v ≤ b)
    (hj : j ≤ b ^ 61) : activity ε ^ j / j.factorial * 2 ^ (3 * (v + j) ^ 2) ≤ Real.exp (5 * b ^ 124) := by
  refine (mul_le_mul (coefficient_le hε hlog) (two_pow_le_exp _) (by positivity) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 : b * j ≤ b ^ 124 := by
    calc b * j ≤ b * b ^ 61 := Nat.mul_le_mul_left b hj
      _ = b ^ 62 := by ring
      _ ≤ b ^ 124 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h2 : (v + j) ^ 2 ≤ b ^ 124 := (Nat.pow_le_pow_left (labels_le hb hv hj) 2).trans_eq (by ring)
  have h3 : 2 * (b * j) + 3 * (v + j) ^ 2 ≤ 5 * b ^ 124 := by omega
  have h4 : ((2 * (b * j) + 3 * (v + j) ^ 2 : ℕ) : ℝ) ≤ ((5 * b ^ 124 : ℕ) : ℝ) := by exact_mod_cast h3
  push_cast at h4 ⊢
  linarith

/-- The sum of the factors of a step. -/
theorem step_sum_le {ε : ℝ} (hε : 0 < ε) {b v J : ℕ} (hb : 2 ≤ b) (hlog : |Real.log ε| ≤ b) (hv : 2 * v ≤ b)
    (hJ : J ≤ b ^ 61) :
    ∑ j ∈ Finset.range (J + 1), activity ε ^ j / j.factorial * 2 ^ (3 * (v + j) ^ 2) ≤ Real.exp (6 * b ^ 124) := by
  refine (Finset.sum_le_card_nsmul _ _ (Real.exp (5 * b ^ 124)) fun j hj =>
    summand_le hε hb hlog hv ((Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)).trans hJ)).trans ?_
  have hc : J + 1 ≤ b ^ 124 := by
    have h1 : 2 * b ^ 61 ≤ b ^ 62 := two_mul_pow_le hb 61
    have h2 : 1 ≤ b ^ 61 := Nat.one_le_pow _ _ (by omega)
    have h3 : b ^ 62 ≤ b ^ 124 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have hc' : ((J + 1 : ℕ) : ℝ) ≤ Real.exp (b ^ 124) := by
    have h4 : ((J + 1 : ℕ) : ℝ) ≤ (b : ℝ) ^ 124 := by exact_mod_cast hc
    linarith [Real.add_one_le_exp ((b : ℝ) ^ 124)]
  rw [Finset.card_range, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hc' (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

/-! ### Absorption -/

/-- `exp (-κ b^27000)` absorbs the factors of a step. -/
theorem absorb {κ b : ℝ} (hκ : 0 < κ) (hb : 1 ≤ b) (h : 8 ≤ κ * b) :
    2 * (Real.exp (6 * b ^ 124) * Real.exp (-(κ * b ^ 27000))) ≤ Real.exp (-(b ^ 30)) := by
  have h1 : b ^ 30 ≤ b ^ 124 := pow_le_pow_right₀ hb (by norm_num)
  have h2 : 1 ≤ b ^ 124 := one_le_pow₀ hb
  have h3 : b * b ^ 124 ≤ b ^ 27000 := by
    rw [← pow_succ']; exact pow_le_pow_right₀ hb (by norm_num)
  have h4 : 8 * b ^ 124 ≤ κ * b ^ 27000 :=
    calc 8 * b ^ 124 ≤ κ * b * b ^ 124 := mul_le_mul_of_nonneg_right h (by positivity)
      _ = κ * (b * b ^ 124) := by ring
      _ ≤ κ * b ^ 27000 := mul_le_mul_of_nonneg_left h3 hκ.le
  calc 2 * (Real.exp (6 * b ^ 124) * Real.exp (-(κ * b ^ 27000)))
      ≤ Real.exp 1 * (Real.exp (6 * b ^ 124) * Real.exp (-(κ * b ^ 27000))) :=
        mul_le_mul_of_nonneg_right two_le_exp_one (by positivity)
    _ = Real.exp (1 + (6 * b ^ 124 + -(κ * b ^ 27000))) := by rw [Real.exp_add, Real.exp_add]
    _ ≤ Real.exp (-(b ^ 30)) := Real.exp_le_exp.2 (by linarith)

/-- The sum of the two errors of a step. -/
theorem two_errors_le {c b : ℝ} (hb : 1 ≤ b) (hc : 0 < c) (h : 1 ≤ min 1 c / 2 * b) :
    Real.exp (-(b ^ 30)) + Real.exp (-(c * b ^ 30)) ≤ Real.exp (-(min 1 c / 2 * b ^ 30)) := by
  have hx : b ≤ b ^ 30 := le_self_pow₀ hb (by norm_num)
  set x : ℝ := b ^ 30
  set k : ℝ := min 1 c / 2
  have hk0 : 0 < k := by positivity
  have hx0 : 0 ≤ x := by linarith
  have hk1 : 2 * k ≤ 1 := by linarith [min_le_left (1 : ℝ) c, show 2 * k = min 1 c by ring]
  have hk2 : 2 * k ≤ c := by linarith [min_le_right (1 : ℝ) c, show 2 * k = min 1 c by ring]
  have hkx : 1 ≤ k * x := h.trans (mul_le_mul_of_nonneg_left hx hk0.le)
  have e1 : Real.exp (-x) ≤ Real.exp (-(2 * k * x)) :=
    Real.exp_le_exp.2 (by linarith [mul_le_mul_of_nonneg_right hk1 hx0])
  have e2 : Real.exp (-(c * x)) ≤ Real.exp (-(2 * k * x)) :=
    Real.exp_le_exp.2 (by linarith [mul_le_mul_of_nonneg_right hk2 hx0])
  calc Real.exp (-x) + Real.exp (-(c * x)) ≤ 2 * Real.exp (-(2 * k * x)) := by linarith
    _ ≤ Real.exp 1 * Real.exp (-(2 * k * x)) := mul_le_mul_of_nonneg_right two_le_exp_one (Real.exp_pos _).le
    _ = Real.exp (1 + -(2 * k * x)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-(k * x)) := Real.exp_le_exp.2 (by linarith)

end HardSphereFluctuations.Proofs.Kinetic.ErrorInductionAux
