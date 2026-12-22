-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.DiagramBound.Shape

@[expose] public section

/-!
# The constants of a shape with a marked contact

Real inequalities for the powers of `ε` and for the constants. The number of the grid times is at most `1 + τ S / ρ`,
and one power of `ε` from the volumes of the links pays for `1 / ρ`.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.ShapeMarkedAux

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

/-- The volumes of the grid balls pay for the number of the grid times. -/
lemma grid_factor_le {ε R' τ S e : ℝ} {p K : ℕ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hR : 1 ≤ R') (hτ : 0 < τ) (hS : 0 ≤ S)
    (he : 0 ≤ e) (hSe : S ≤ 2 * p * e) (hp : p ≤ K) :
    ((⌊τ * S / (R' * ε)⌋₊ : ℝ) + 1) * (64 * (R' * ε) ^ 3) ^ p ≤
      (72 * R' ^ 3) ^ K * (1 + 2 * τ * K) * (1 + e) * ε ^ (2 * p) := by
  have hR0 : 0 < R' := by linarith
  have hR3 : 1 ≤ R' ^ 3 := one_le_pow₀ hR
  have h1 : (⌊τ * S / (R' * ε)⌋₊ : ℝ) ≤ τ * S / (R' * ε) := Nat.floor_le (by positivity)
  have h2 : (64 * R' ^ 3) ^ p ≤ (72 * R' ^ 3) ^ K :=
    (pow_le_pow_left₀ (by positivity) (by linarith) p).trans (pow_le_pow_right₀ (by linarith) hp)
  have h3 : (τ * S / (R' * ε) + 1) * ε ^ p ≤ (1 + 2 * τ * K) * (1 + e) := by
    have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    have hτK : 0 ≤ τ * K := by positivity
    have hτKe : 0 ≤ τ * K * e := by positivity
    rcases Nat.eq_zero_or_pos p with rfl | hp0
    · have hS0 : S = 0 := le_antisymm (by simpa using hSe) hS
      rw [hS0]
      simp only [mul_zero, zero_div, zero_add, pow_zero, mul_one]
      nlinarith
    · have h4 : ε ^ p ≤ ε := by
        calc ε ^ p ≤ ε ^ 1 := pow_le_pow_of_le_one hε.le hε1 hp0
          _ = ε := pow_one ε
      have h5 : S ≤ 2 * K * e := hSe.trans (by gcongr)
      have h6 : τ * S / R' ≤ τ * S := div_le_self (by positivity) hR
      have h7 : τ * S ≤ τ * (2 * K * e) := by gcongr
      calc (τ * S / (R' * ε) + 1) * ε ^ p ≤ (τ * S / (R' * ε) + 1) * ε := by gcongr
        _ = τ * S / R' + ε := by field_simp
        _ ≤ (1 + 2 * τ * K) * (1 + e) := by nlinarith
  calc ((⌊τ * S / (R' * ε)⌋₊ : ℝ) + 1) * (64 * (R' * ε) ^ 3) ^ p
      ≤ (τ * S / (R' * ε) + 1) * (64 * (R' * ε) ^ 3) ^ p := by gcongr
    _ = (64 * R' ^ 3) ^ p * ((τ * S / (R' * ε) + 1) * ε ^ p) * ε ^ (2 * p) := by
      have h8 : (64 * (R' * ε) ^ 3) ^ p = (64 * R' ^ 3) ^ p * (ε ^ p * ε ^ (2 * p)) := by
        rw [← pow_add, show p + 2 * p = 3 * p by ring, pow_mul, ← mul_pow]
        congr 1; ring
      rw [h8]; ring
    _ ≤ (72 * R' ^ 3) ^ K * ((1 + 2 * τ * K) * (1 + e)) * ε ^ (2 * p) := by gcongr
    _ = _ := by ring

/-- The volumes of the cells of the erased links. -/
lemma erased_factor_le {ε R' : ℝ} {p K : ℕ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hR : 1 ≤ R') (hp : p ≤ K) :
    (8 * (R' * ε) ^ 3 + 64 * ε ^ 3) ^ p ≤ (72 * R' ^ 3) ^ K * ε ^ (2 * p) := by
  have hR3 : 1 ≤ R' ^ 3 := one_le_pow₀ hR
  have hε3 : 0 < ε ^ 3 := by positivity
  calc (8 * (R' * ε) ^ 3 + 64 * ε ^ 3) ^ p ≤ (72 * R' ^ 3 * ε ^ 3) ^ p := by
        refine pow_le_pow_left₀ (by positivity) ?_ p
        nlinarith
    _ = (72 * R' ^ 3) ^ p * ε ^ (3 * p) := by rw [mul_pow, ← pow_mul]
    _ ≤ (72 * R' ^ 3) ^ K * ε ^ (2 * p) := by
        gcongr ?_ * ?_
        · exact pow_le_pow_right₀ (by linarith) hp
        · exact pow_le_pow_of_le_one hε.le hε1 (by omega)

/-- The sum of the physical part and the erased part for fixed velocities. -/
lemma parts_le {ε R' τ S e N h η X : ℝ} {p K : ℕ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hR : 1 ≤ R') (hτ : 0 < τ) (hS : 0 ≤ S)
    (he : 0 ≤ e) (hSe : S ≤ 2 * p * e) (hp : p ≤ K) (hN : 0 ≤ N) (hh : 0 ≤ h) (hη : 0 ≤ η) (hX : 0 ≤ X) :
    N * (h / τ * (((⌊τ * S / (R' * ε)⌋₊ : ℝ) + 1) * ((64 * (R' * ε) ^ 3) ^ p * X))) +
        η * (N * ((8 * (R' * ε) ^ 3 + 64 * ε ^ 3) ^ p * X)) ≤
      N * ((72 * R' ^ 3) ^ K * (1 + 2 * τ * K) * (1 / τ + 1)) * (h + η) * ε ^ (2 * p) * X * (1 + e) := by
  have h1 := grid_factor_le hε hε1 hR hτ hS he hSe hp
  have h2 := erased_factor_le (R' := R') hε hε1 hR hp
  set P := (72 * R' ^ 3) ^ K with hP
  have hP0 : 0 ≤ P := by have : 0 < R' := by linarith
                         positivity
  have hK : 0 ≤ 2 * τ * (K : ℝ) := by positivity
  have hτ' : 0 < 1 / τ := by positivity
  set Y := N * X * ε ^ (2 * p) * P with hY
  have hY0 : 0 ≤ Y := by positivity
  have h3 : N * (h / τ * (((⌊τ * S / (R' * ε)⌋₊ : ℝ) + 1) * ((64 * (R' * ε) ^ 3) ^ p * X))) ≤
      Y * ((1 + 2 * τ * K) * (1 + e)) * (h * (1 / τ)) := by
    calc _ = N * X * (h * (1 / τ)) * (((⌊τ * S / (R' * ε)⌋₊ : ℝ) + 1) * (64 * (R' * ε) ^ 3) ^ p) := by ring
      _ ≤ N * X * (h * (1 / τ)) * (P * (1 + 2 * τ * K) * (1 + e) * ε ^ (2 * p)) := by gcongr
      _ = _ := by rw [hY]; ring
  have h4 : η * (N * ((8 * (R' * ε) ^ 3 + 64 * ε ^ 3) ^ p * X)) ≤ Y * ((1 + 2 * τ * K) * (1 + e)) * η := by
    calc _ = N * X * η * (8 * (R' * ε) ^ 3 + 64 * ε ^ 3) ^ p := by ring
      _ ≤ N * X * η * (P * ε ^ (2 * p)) := by gcongr
      _ = Y * 1 * η := by rw [hY]; ring
      _ ≤ _ := by
        gcongr
        nlinarith [mul_nonneg hK he]
  have h5 : h * (1 / τ) + η ≤ (1 / τ + 1) * (h + η) := by nlinarith [mul_nonneg hτ'.le hη]
  calc _ ≤ Y * ((1 + 2 * τ * K) * (1 + e)) * (h * (1 / τ)) + Y * ((1 + 2 * τ * K) * (1 + e)) * η := add_le_add h3 h4
    _ = Y * ((1 + 2 * τ * K) * (1 + e)) * (h * (1 / τ) + η) := by ring
    _ ≤ Y * ((1 + 2 * τ * K) * (1 + e)) * ((1 / τ + 1) * (h + η)) := by gcongr
    _ = _ := by rw [hY]; ring

/-- The powers of `ε` of the activities, the links and the mergers. -/
lemma activity_powers {ε : ℝ} (hε : 0 < ε) {f r p s : ℕ} (hr : 1 ≤ r) (h : s + p + 1 = r + f) :
    activity ε ^ f * (ε ^ (2 * p) * (ε ^ 2) ^ s) = (activity ε ^ (r - 1))⁻¹ := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hr
  have hq : p + s = q + f := by omega
  have hε2 : (ε ^ 2) ≠ 0 := by positivity
  rw [Nat.add_sub_cancel, activity, pow_mul, ← pow_add, hq, inv_pow, inv_pow, inv_inv, pow_add]
  field_simp

/-- The constants of one shape. `n` is the size, `m = r + f` the number of the lines. -/
lemma constants_le {ε B B' c₁ C₁ C₀ g K' MS E₀ : ℝ} {f r p s m n j : ℕ} (hε : 0 < ε) (hr : 1 ≤ r)
    (hm : m = r + f) (hs : s + p + 1 = m) (hmn : m ≤ n) (hB : 0 ≤ B) (hBB : B ≤ B') (hB' : 1 ≤ B') (hc₁ : 1 ≤ c₁)
    (hC₁ : 0 ≤ C₁) (hC₀ : 0 ≤ C₀) (hg : 0 ≤ g) (hK' : 0 ≤ K') (hMS : 0 ≤ MS) (hE₀ : 0 ≤ E₀) :
    activity ε ^ f * (8 * B ^ m * ((((n : ℝ) + K') * C₀ * g * ε ^ (2 * p) * ((256 * ε ^ 2) ^ s * MS)) *
        (C₁ * c₁ ^ (m + s) * ((1 + s : ℝ) ^ (j + 1) * E₀)))) ≤
      8 * (1 + K') * C₀ * C₁ * ((activity ε ^ (r - 1))⁻¹ * g) * (1 + (n : ℝ)) ^ (j + 2) *
        ((B' * 256 * c₁ ^ 2) ^ n * E₀ * MS) := by
  have hact := activity_powers hε hr (hs.trans hm)
  have hA : 0 ≤ (activity ε ^ (r - 1))⁻¹ := by unfold activity; positivity
  have hsn : s ≤ n := by omega
  have hsn' : (s : ℝ) ≤ n := by exact_mod_cast hsn
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : B ^ m ≤ B' ^ n := (pow_le_pow_left₀ hB hBB m).trans (pow_le_pow_right₀ hB' hmn)
  have h2 : (256 : ℝ) ^ s ≤ 256 ^ n := pow_le_pow_right₀ (by norm_num) hsn
  have h3 : c₁ ^ (m + s) ≤ (c₁ ^ 2) ^ n := by
    rw [← pow_mul]; exact pow_le_pow_right₀ hc₁ (by omega)
  have h4 : (n : ℝ) + K' ≤ (1 + K') * (1 + n) := by nlinarith [mul_nonneg hK' hn]
  have h5 : (1 + s : ℝ) ^ (j + 1) ≤ (1 + n) ^ (j + 1) := by gcongr
  have hc₁0 : 0 ≤ c₁ := by linarith
  have hB'0 : 0 ≤ B' := by linarith
  calc _ = 8 * (B ^ m * 256 ^ s * c₁ ^ (m + s)) * (((n : ℝ) + K') * (1 + s : ℝ) ^ (j + 1)) *
        (C₀ * C₁ * g * E₀ * MS) * (activity ε ^ f * (ε ^ (2 * p) * (ε ^ 2) ^ s)) := by rw [mul_pow 256]; ring
    _ ≤ 8 * (B' ^ n * 256 ^ n * (c₁ ^ 2) ^ n) * (((1 + K') * (1 + n)) * (1 + n) ^ (j + 1)) *
        (C₀ * C₁ * g * E₀ * MS) * (activity ε ^ (r - 1))⁻¹ := by
      rw [hact]
      gcongr
    _ = _ := by rw [mul_pow, mul_pow]; ring

end HardSphereFluctuations.Proofs.Kinetic.ShapeMarkedAux
