-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.CoreSpaces
public import HardSphereFluctuations.Defs.PaperInterfaces
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace HardSphereFluctuations.Proofs

open scoped BigOperators

theorem sqrt_density_comparison_and_increment_matching_proof
    (F M a C K κ ℓ T : ℝ)
    (_hF : 0 ≤ F) (hM : 0 < M) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hκ : 0 < κ) (_hT : 0 ≤ T)
    (hDiff : |Real.sqrt F - Real.sqrt M| * (Real.sqrt F + Real.sqrt M) ≤
      κ * M * |a| + C * κ ^ 2 * Real.sqrt M)
    (hPoly : |a| * M ^ (1 / 4 : ℝ) ≤ K) :
    |Real.sqrt F - Real.sqrt M| ≤ (2 * K + Real.sqrt (2 * C)) * κ * M ^ (1 / 4 : ℝ) ∧
    (0 ≤ ℓ → ℓ ≤ κ ^ 2 → ℓ / κ ≤ Real.sqrt ℓ) ∧
    (κ ^ 2 ≤ ℓ → ℓ ≤ T → ℓ + Real.sqrt ℓ + κ ≤ (2 + Real.sqrt T) * Real.sqrt ℓ) := by
  have hM14_pos : 0 < M ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hM _
  have hM14_sq : (M ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt M := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (M ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul (le_of_lt hM)]
    congr 1; norm_num
  have hM_eq : M = Real.sqrt M * Real.sqrt M := (Real.mul_self_sqrt (le_of_lt hM)).symm
  have hd_bound : |Real.sqrt F - Real.sqrt M| ≤ (2 * K + Real.sqrt (2 * C)) * κ * M ^ (1 / 4 : ℝ) := by
    set d := |Real.sqrt F - Real.sqrt M|
    have hd0 : 0 ≤ d := abs_nonneg _
    have hsum_ge_M : Real.sqrt M ≤ Real.sqrt F + Real.sqrt M := by
      linarith [Real.sqrt_nonneg F]
    have hsum_ge_d : d ≤ Real.sqrt F + Real.sqrt M := by
      dsimp only [d]
      rw [abs_le]
      constructor <;> linarith [Real.sqrt_nonneg F, Real.sqrt_nonneg M]
    by_cases hcase : C * κ ^ 2 * Real.sqrt M ≤ κ * M * |a|
    · have h1 : d * Real.sqrt M ≤ 2 * κ * M * |a| := by
        calc d * Real.sqrt M ≤ d * (Real.sqrt F + Real.sqrt M) :=
              mul_le_mul_of_nonneg_left hsum_ge_M hd0
          _ ≤ κ * M * |a| + C * κ ^ 2 * Real.sqrt M := hDiff
          _ ≤ 2 * κ * M * |a| := by linarith
      have h2 : d ≤ 2 * κ * Real.sqrt M * |a| := by
        have hsqrtM_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM
        nlinarith [hM_eq]
      have h3 : Real.sqrt M * |a| ≤ K * M ^ (1 / 4 : ℝ) := by
        calc Real.sqrt M * |a| = (M ^ (1 / 4 : ℝ)) ^ 2 * |a| := by rw [hM14_sq]
          _ = (|a| * M ^ (1 / 4 : ℝ)) * M ^ (1 / 4 : ℝ) := by ring
          _ ≤ K * M ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_right hPoly (le_of_lt hM14_pos)
      calc d ≤ 2 * κ * (Real.sqrt M * |a|) := by linarith
        _ ≤ 2 * κ * (K * M ^ (1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = 2 * K * κ * M ^ (1 / 4 : ℝ) := by ring
        _ ≤ (2 * K + Real.sqrt (2 * C)) * κ * M ^ (1 / 4 : ℝ) := by
            have : 0 ≤ Real.sqrt (2 * C) * κ * M ^ (1 / 4 : ℝ) := by positivity
            linarith
    · have hcase' : κ * M * |a| < C * κ ^ 2 * Real.sqrt M := lt_of_not_ge hcase
      have hsq : d ^ 2 ≤ (Real.sqrt (2 * C) * κ * M ^ (1 / 4 : ℝ)) ^ 2 := by
        calc d ^ 2 = d * d := sq d
          _ ≤ d * (Real.sqrt F + Real.sqrt M) := mul_le_mul_of_nonneg_left hsum_ge_d hd0
          _ ≤ κ * M * |a| + C * κ ^ 2 * Real.sqrt M := hDiff
          _ ≤ 2 * C * κ ^ 2 * Real.sqrt M := by linarith
          _ = (Real.sqrt (2 * C)) ^ 2 * κ ^ 2 * (M ^ (1 / 4 : ℝ)) ^ 2 := by
              rw [Real.sq_sqrt (by positivity), hM14_sq]
          _ = (Real.sqrt (2 * C) * κ * M ^ (1 / 4 : ℝ)) ^ 2 := by ring
      have hle : d ≤ Real.sqrt (2 * C) * κ * M ^ (1 / 4 : ℝ) :=
        (le_abs_self d).trans (abs_le_of_sq_le_sq hsq (by positivity))
      have : 0 ≤ 2 * K * κ * M ^ (1 / 4 : ℝ) := by positivity
      linarith
  refine ⟨hd_bound, ?_, ?_⟩
  · intro hℓ0 hℓk
    have hsqrt : Real.sqrt ℓ ≤ κ := by
      calc Real.sqrt ℓ ≤ Real.sqrt (κ ^ 2) := Real.sqrt_le_sqrt hℓk
        _ = κ := Real.sqrt_sq (le_of_lt hκ)
    rw [div_le_iff₀ hκ]
    calc ℓ = Real.sqrt ℓ * Real.sqrt ℓ := (Real.mul_self_sqrt hℓ0).symm
      _ ≤ Real.sqrt ℓ * κ := mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg ℓ)
  · intro hkℓ hℓT
    have hℓ0 : 0 ≤ ℓ := le_trans (sq_nonneg κ) hkℓ
    have hk_le : κ ≤ Real.sqrt ℓ := by
      calc κ = Real.sqrt (κ ^ 2) := (Real.sqrt_sq (le_of_lt hκ)).symm
        _ ≤ Real.sqrt ℓ := Real.sqrt_le_sqrt hkℓ
    have hℓ_le : ℓ ≤ Real.sqrt T * Real.sqrt ℓ := by
      calc ℓ = Real.sqrt ℓ * Real.sqrt ℓ := (Real.mul_self_sqrt hℓ0).symm
        _ ≤ Real.sqrt T * Real.sqrt ℓ :=
            mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hℓT) (Real.sqrt_nonneg ℓ)
    linarith

theorem hermite_series_summable_proof :
    Summable (fun j : Fin 3 → ℕ =>
      hermiteWeight10 j * ((1 + ((j 0 + j 1 + j 2 : ℕ) : ℝ)) ^ (5 : ℕ))) := by
  let g : (Σ m : ℕ, Fin (m + 1) × Fin (m + 1)) → ℝ :=
    fun p => ((1 + (p.1 : ℝ)) ^ (5 : ℕ))⁻¹
  have hg_nn : ∀ p, 0 ≤ g p := fun p => by
    dsimp [g]; positivity
  have hfiber_sum : ∀ m : ℕ, (∑' _ : Fin (m + 1) × Fin (m + 1), ((1 + (m : ℝ)) ^ (5 : ℕ))⁻¹) =
      ((1 + (m : ℝ)) ^ (3 : ℕ))⁻¹ := by
    intro m
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul]
    have hm : (0 : ℝ) < 1 + (m : ℝ) := by positivity
    push_cast
    field_simp [ne_of_gt hm]
    ring
  have hcube : Summable (fun m : ℕ => ((1 + (m : ℝ)) ^ (3 : ℕ))⁻¹) := by
    have hbase : Summable (fun n : ℕ => ((n : ℝ) ^ (3 : ℕ))⁻¹) :=
      Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 3)
    have hshift : Summable (fun m : ℕ => (((m + 1 : ℕ) : ℝ) ^ (3 : ℕ))⁻¹) :=
      (summable_nat_add_iff 1).mpr hbase
    refine hshift.congr (fun m => ?_)
    have hcast : ((m + 1 : ℕ) : ℝ) = 1 + (m : ℝ) := by push_cast; ring
    rw [hcast]
  have hsig : Summable g :=
    (summable_sigma_of_nonneg hg_nn).mpr
      ⟨fun m => (hasSum_fintype _).summable, hcube.congr (fun m => (hfiber_sum m).symm)⟩
  let emb : (Fin 3 → ℕ) → (Σ m : ℕ, Fin (m + 1) × Fin (m + 1)) :=
    fun j => ⟨j 0 + j 1 + j 2,
      (⟨j 0, Nat.lt_succ_of_le (by omega)⟩, ⟨j 1, Nat.lt_succ_of_le (by omega)⟩)⟩
  have hemb_inj : Function.Injective emb := by
    intro a b h
    have hm : a 0 + a 1 + a 2 = b 0 + b 1 + b 2 := congrArg Sigma.fst h
    have h0 : a 0 = b 0 := congrArg (fun p : (Σ m : ℕ, Fin (m + 1) × Fin (m + 1)) => p.2.1.val) h
    have h1 : a 1 = b 1 := congrArg (fun p : (Σ m : ℕ, Fin (m + 1) × Fin (m + 1)) => p.2.2.val) h
    have h2 : a 2 = b 2 := by omega
    funext i
    match i with
    | ⟨0, _⟩ => exact h0
    | ⟨1, _⟩ => exact h1
    | ⟨2, _⟩ => exact h2
  have hcomp : Summable (g ∘ emb) := hsig.comp_injective hemb_inj
  refine hcomp.congr (fun j => ?_)
  dsimp only [Function.comp_apply, g, emb, hermiteWeight10]
  set s : ℝ := 1 + ((j 0 + j 1 + j 2 : ℕ) : ℝ)
  have hs : 0 < s := by dsimp [s]; positivity
  have hpow : s ^ (10 : ℕ) = s ^ (5 : ℕ) * s ^ (5 : ℕ) := by ring
  rw [hpow, mul_inv, mul_assoc, inv_mul_cancel₀ (pow_ne_zero 5 (ne_of_gt hs)), mul_one]

theorem coupling_lower_bound_core_proof
    (T κ₁ c_bm C_rem C_kin : ℝ)
    (hT : 0 < T) (hκ₁ : 0 < κ₁) (hcbm : 0 < c_bm) (hCrem : 0 ≤ C_rem) (hCkin : 0 ≤ C_kin)
    (Coupling : ℝ → Type)
    (err : ∀ κ : ℝ, Coupling κ → ℝ)
    (ED_fl : ℝ → ℝ) (ED_kin : ℝ → ℝ → ℝ)
    (hTri : ∀ κ ℓ : ℝ, 0 < κ → κ ≤ κ₁ → 0 < ℓ → ℓ ≤ T →
      ∀ π : Coupling κ, ED_fl ℓ - ED_kin κ ℓ ≤ 2 * err κ π)
    (hMarg : ∀ κ ℓ : ℝ, 0 < κ → κ ≤ κ₁ → 0 < ℓ → ℓ ≤ κ ^ 2 → 4 * ℓ ≤ T →
      let m₀ : ℝ := (Nat.floor (T / ℓ) : ℝ)
      ED_fl ℓ ≥ (c_bm * Real.sqrt ℓ - C_rem * ℓ) * Real.sqrt (Real.log m₀) ∧
      ED_kin κ ℓ ≤ (C_kin * (ℓ / κ)) * Real.sqrt (Real.log m₀)) :
    ∃ c_T κ_star : ℝ, 0 < c_T ∧ 0 < κ_star ∧ κ_star ≤ κ₁ ∧
      ∀ κ : ℝ, 0 < κ → κ ≤ κ_star →
        ∀ π : Coupling κ, c_T * κ * Real.sqrt (Real.log (1 / κ)) ≤ err κ π := by
  set α : ℝ := min 1 ((c_bm / (4 * (C_kin + 1))) ^ 2)
  have hα_pos : 0 < α := lt_min zero_lt_one (by positivity)
  have hα_le1 : α ≤ 1 := min_le_left _ _
  have hsqrtα_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα_pos
  have hsqrtα_bound : Real.sqrt α ≤ c_bm / (4 * (C_kin + 1)) := by
    calc Real.sqrt α ≤ Real.sqrt ((c_bm / (4 * (C_kin + 1))) ^ 2) :=
          Real.sqrt_le_sqrt (min_le_right _ _)
      _ = c_bm / (4 * (C_kin + 1)) := Real.sqrt_sq (by positivity)
  set κ_star : ℝ :=
    min κ₁ (min (min (1 / 2) (Real.sqrt (T / (4 * α))))
      (min (T / (2 * α)) (c_bm / (4 * (C_rem + 1) * Real.sqrt α))))
  have hκs_pos : 0 < κ_star := by
    dsimp [κ_star]
    exact lt_min hκ₁ (lt_min (lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity)))
      (lt_min (by positivity) (by positivity)))
  have hκs_le1 : κ_star ≤ κ₁ := min_le_left _ _
  refine ⟨c_bm * Real.sqrt α / 4, κ_star, by positivity, hκs_pos, hκs_le1, ?_⟩
  intro κ hκ hκle π
  have hκ_le_κ₁ : κ ≤ κ₁ := le_trans hκle hκs_le1
  have hκ_le_sqrt : κ ≤ Real.sqrt (T / (4 * α)) :=
    le_trans hκle (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _)))
  have hκ_le_T2α : κ ≤ T / (2 * α) :=
    le_trans hκle (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hκ_le_rem : κ ≤ c_bm / (4 * (C_rem + 1) * Real.sqrt α) :=
    le_trans hκle (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  set ℓ : ℝ := α * κ ^ 2
  have hℓ_pos : 0 < ℓ := by dsimp [ℓ]; positivity
  have hℓ_le_κ2 : ℓ ≤ κ ^ 2 := by
    dsimp [ℓ]; nlinarith [sq_nonneg κ]
  have h4ℓ_le_T : 4 * ℓ ≤ T := by
    have hsq : κ ^ 2 ≤ T / (4 * α) := by
      calc κ ^ 2 ≤ (Real.sqrt (T / (4 * α))) ^ 2 :=
            pow_le_pow_left₀ (le_of_lt hκ) hκ_le_sqrt 2
        _ = T / (4 * α) := Real.sq_sqrt (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 4 * α)
    have hrhs : 4 * α * (T / (4 * α)) = T := mul_div_cancel₀ T (by positivity)
    dsimp [ℓ]; linarith
  have hℓ_le_T : ℓ ≤ T := by linarith
  have htri := hTri κ ℓ hκ hκ_le_κ₁ hℓ_pos hℓ_le_T π
  have hmarg := hMarg κ ℓ hκ hκ_le_κ₁ hℓ_pos hℓ_le_κ2 h4ℓ_le_T
  set m₀ : ℝ := (Nat.floor (T / ℓ) : ℝ)
  have hTdiv_ge4 : 4 ≤ T / ℓ := by
    rw [le_div_iff₀ hℓ_pos]; linarith
  have hm₀_ge_half : T / (2 * ℓ) ≤ m₀ := by
    have hfl : T / ℓ - 1 < m₀ := Nat.sub_one_lt_floor (T / ℓ)
    have h2 : T / (2 * ℓ) ≤ T / ℓ - 1 := by
      have : T / (2 * ℓ) = (T / ℓ) / 2 := by ring
      linarith
    linarith
  have h1div_le_m₀ : 1 / κ ≤ m₀ := by
    have hstep : 1 / κ ≤ T / (2 * ℓ) := by
      have hcalc : T / (2 * ℓ) = (T / (2 * α)) / κ * (1 / κ) := by
        dsimp [ℓ]; field_simp [ne_of_gt hα_pos, ne_of_gt hκ]
      have hge1 : 1 ≤ (T / (2 * α)) / κ := by
        rw [one_le_div hκ]; exact hκ_le_T2α
      calc 1 / κ = 1 * (1 / κ) := (one_mul _).symm
        _ ≤ (T / (2 * α)) / κ * (1 / κ) :=
            mul_le_mul_of_nonneg_right hge1 (by positivity)
        _ = T / (2 * ℓ) := hcalc.symm
    exact le_trans hstep hm₀_ge_half
  have hlog_le : Real.log (1 / κ) ≤ Real.log m₀ :=
    Real.log_le_log (by positivity) h1div_le_m₀
  have hsqrt_log_le : Real.sqrt (Real.log (1 / κ)) ≤ Real.sqrt (Real.log m₀) :=
    Real.sqrt_le_sqrt hlog_le
  have hsqrt_ℓ : Real.sqrt ℓ = Real.sqrt α * κ := by
    dsimp [ℓ]
    rw [Real.sqrt_mul (le_of_lt hα_pos), Real.sqrt_sq (le_of_lt hκ)]
  have hkin_term : C_kin * α ≤ (c_bm / 4) * Real.sqrt α := by
    have h1 : (C_kin + 1) * Real.sqrt α ≤ c_bm / 4 := by
      have hmul := mul_le_mul_of_nonneg_left hsqrtα_bound (by positivity : (0 : ℝ) ≤ C_kin + 1)
      have hr : (C_kin + 1) * (c_bm / (4 * (C_kin + 1))) = c_bm / 4 := by
        field_simp [show C_kin + 1 ≠ 0 by linarith]
      linarith
    have h2 : C_kin * Real.sqrt α ≤ c_bm / 4 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_right h2 (le_of_lt hsqrtα_pos)
    have hsq : Real.sqrt α * Real.sqrt α = α := Real.mul_self_sqrt (le_of_lt hα_pos)
    nlinarith
  have hrem_term : C_rem * α * κ ≤ (c_bm / 4) * Real.sqrt α := by
    have h1 : (C_rem + 1) * Real.sqrt α * κ ≤ c_bm / 4 := by
      have hmul := mul_le_mul_of_nonneg_left hκ_le_rem
        (by positivity : (0 : ℝ) ≤ (C_rem + 1) * Real.sqrt α)
      have hr : (C_rem + 1) * Real.sqrt α * (c_bm / (4 * (C_rem + 1) * Real.sqrt α)) = c_bm / 4 := by
        field_simp [show C_rem + 1 ≠ 0 by linarith, ne_of_gt hsqrtα_pos]
      linarith
    have h2 : C_rem * Real.sqrt α * κ ≤ c_bm / 4 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_right h2 (le_of_lt hsqrtα_pos)
    have hsq : Real.sqrt α * Real.sqrt α = α := Real.mul_self_sqrt (le_of_lt hα_pos)
    nlinarith
  have hcoeff_ge : (c_bm * Real.sqrt α / 2) * κ ≤
      c_bm * Real.sqrt ℓ - C_rem * ℓ - C_kin * (ℓ / κ) := by
    have hℓ_div : ℓ / κ = α * κ := by
      dsimp [ℓ]; field_simp [ne_of_gt hκ]
    rw [hsqrt_ℓ, hℓ_div]
    have hdiff : c_bm * (Real.sqrt α * κ) - C_rem * (α * κ ^ 2) - C_kin * (α * κ) =
        (c_bm * Real.sqrt α - C_rem * α * κ - C_kin * α) * κ := by ring
    change (c_bm * Real.sqrt α / 2) * κ ≤
      c_bm * (Real.sqrt α * κ) - C_rem * (α * κ ^ 2) - C_kin * (α * κ)
    rw [hdiff]
    have hpos_coeff : c_bm * Real.sqrt α / 2 ≤ c_bm * Real.sqrt α - C_rem * α * κ - C_kin * α := by
      linarith
    exact mul_le_mul_of_nonneg_right hpos_coeff (le_of_lt hκ)
  have hdiff_ge : (c_bm * Real.sqrt α / 2) * κ * Real.sqrt (Real.log (1 / κ)) ≤
      ED_fl ℓ - ED_kin κ ℓ := by
    have h1 : (c_bm * Real.sqrt ℓ - C_rem * ℓ - C_kin * (ℓ / κ)) * Real.sqrt (Real.log m₀) ≤
        ED_fl ℓ - ED_kin κ ℓ := by
      have hm1 := hmarg.1
      have hm2 := hmarg.2
      linarith
    have h2 : (c_bm * Real.sqrt α / 2) * κ * Real.sqrt (Real.log (1 / κ)) ≤
        (c_bm * Real.sqrt α / 2) * κ * Real.sqrt (Real.log m₀) :=
      mul_le_mul_of_nonneg_left hsqrt_log_le (by positivity)
    have h3 : (c_bm * Real.sqrt α / 2) * κ * Real.sqrt (Real.log m₀) ≤
        (c_bm * Real.sqrt ℓ - C_rem * ℓ - C_kin * (ℓ / κ)) * Real.sqrt (Real.log m₀) :=
      mul_le_mul_of_nonneg_right hcoeff_ge (Real.sqrt_nonneg _)
    exact le_trans h2 (le_trans h3 h1)
  linarith

theorem flu_energy_proof (F : FluidSystem) :
    ∃ δ C_T C_br κ_e : ℝ, 0 < δ ∧ 0 < C_T ∧ 0 < C_br ∧ 0 < κ_e ∧ κ_e ≤ F.κ₁ ∧
      ∀ κ : ℝ, 0 < κ → κ ≤ κ_e →
        (∀ d : F.AdjointData,
          F.HasUniqueEnergySol δ κ d ∧
          F.solSupEnergy δ κ d + (κ ^ 2)⁻¹ * F.solIntDiss δ κ d ≤
            C_T * ((F.termHM1Sq d + δ * F.termQHvarpiSq d) +
              F.intSourcePR d + κ ^ 2 * F.intSourceQR d)) ∧
        (∀ s : ℝ, 0 ≤ s → s ≤ F.T → ∀ h : F.BracketTest,
          F.bracketVal κ s h ≤ C_br * (κ ^ 2)⁻¹ * F.qVvarpiSq h) ∧
        (∀ f : F.EnergyTest, F.fieldVarSup κ f ≤ C_T * (F.testHM1Sq f + δ * F.testQHvarpiSq f)) := by
  set δ : ℝ := F.b_coer / (2 * (F.C_coer + 1))
  have hδ_pos : 0 < δ := div_pos F.hb_coer (by linarith [F.hC_coer])
  have hδ_abs : δ * F.C_coer ≤ F.b_coer / 2 := by
    have h1 : (F.b_coer / (2 * (F.C_coer + 1))) * (F.C_coer + 1) = F.b_coer / 2 := by
      field_simp [show F.C_coer + 1 ≠ 0 by linarith [F.hC_coer]]
    have h1' : δ * (F.C_coer + 1) = F.b_coer / 2 := h1
    nlinarith [hδ_pos]
  obtain ⟨C_T, C_br, κ_e, hCT, hCbr, hκe, hκe1, hcl⟩ :=
    F.energyClosureFromAbsorption δ hδ_pos hδ_abs
  exact ⟨δ, C_T, C_br, κ_e, hδ_pos, hCT, hCbr, hκe, hκe1, hcl⟩

theorem flu_main_convergence_proof (F : FluidSystem) :
    F.ConvergesInCH10ToNSF ∧
    (∀ L : F.SchwartzTestList, F.JointSchwartzConvergence L) ∧
    F.InitialAndFluxNoisesIndependent ∧
    F.limitInitVelIntensity = 1 ∧
    F.limitInitTempIntensity = 2 / 5 ∧
    (∀ i j k l : Fin 3, F.limitStressNoiseCov i j k l = 2 * F.ν * isotropicRank4 i j k l) ∧
    (∀ i j : Fin 3, F.limitHeatFluxNoiseCov i j = (4 * F.D / 5) * kroneckerDelta i j) := by
  obtain ⟨δ, C_T, C_br, κ_e, hδ, hCT, hCbr, hκe, _hκe1, henergy⟩ := flu_energy_proof F
  have hint : 1 / thermalHeatCapacity = 2 / 5 ∧ 2 * F.D / thermalHeatCapacity = 4 * F.D / 5 := by
    simp only [thermalHeatCapacity]; constructor <;> ring
  have hinc_short : ∀ κ ℓ : ℝ, 0 < κ → 0 ≤ ℓ → ℓ ≤ κ ^ 2 → ℓ / κ ≤ Real.sqrt ℓ := by
    intro κ ℓ hκ hℓ0 hℓk
    exact (sqrt_density_comparison_and_increment_matching_proof 1 1 0 0 0 κ ℓ F.T
      zero_le_one zero_lt_one le_rfl le_rfl hκ (le_of_lt F.hT)
      (by simp) (by simp)).2.1 hℓ0 hℓk
  have hinc_long : ∀ κ ℓ : ℝ, 0 < κ → κ ^ 2 ≤ ℓ → ℓ ≤ F.T →
      ℓ + Real.sqrt ℓ + κ ≤ (2 + Real.sqrt F.T) * Real.sqrt ℓ := by
    intro κ ℓ hκ hkℓ hℓT
    exact (sqrt_density_comparison_and_increment_matching_proof 1 1 0 0 0 κ ℓ F.T
      zero_le_one zero_lt_one le_rfl le_rfl hκ (le_of_lt F.hT)
      (by simp) (by simp)).2.2 hkℓ hℓT
  obtain ⟨hconv, hsch, hind, hv, ht, hS, hJ⟩ :=
    F.convergenceFromEnergyAndTightness ⟨δ, C_T, C_br, κ_e, hδ, hCT, hCbr, hκe, henergy⟩
      hint hinc_short hinc_long
  refine ⟨hconv, hsch, hind, hv, ?_, hS, ?_⟩
  · rw [ht, hint.1]
  · intro i j; rw [hJ i j, hint.2]

theorem flu_main_coupling_rate_proof (F : FluidSystem) :
    ∃ c_T C_T κ_star : ℝ, 0 < c_T ∧ 0 < C_T ∧ 0 < κ_star ∧ κ_star ≤ F.κ₁ ∧
      ∀ κ : ℝ, 0 < κ → κ ≤ κ_star →
        (∀ π : F.Coupling κ, c_T * κ * Real.sqrt (Real.log (1 / κ)) ≤ F.couplingError κ π) ∧
        (∃ π : F.Coupling κ, F.couplingError κ π ≤ C_T * κ * Real.sqrt (Real.log (1 / κ))) := by
  obtain ⟨c_T, κ_lo, hcT, hκlo, hκlo1, hlow⟩ :=
    coupling_lower_bound_core_proof F.T F.κ₁ F.c_bm F.C_rem F.C_kin
      F.hT F.hκ₁ F.hc_bm F.hC_rem F.hC_kin F.Coupling F.couplingError
      F.fluidMaxInc F.kineticMaxInc F.marginalToCoupling F.marginalMaxBounds
  obtain ⟨C_mode, κ_u, hCmode, hκu, hκu1, hκuhalf, hmode⟩ := F.isoModeDyadicBound
  have hsum : Summable (fun j : Fin 3 → ℕ =>
      hermiteWeight10 j * ((1 + ((j 0 + j 1 + j 2 : ℕ) : ℝ)) ^ (5 : ℕ))) :=
    hermite_series_summable_proof
  set S_H : ℝ := ∑' j : Fin 3 → ℕ,
      hermiteWeight10 j * ((1 + ((j 0 + j 1 + j 2 : ℕ) : ℝ)) ^ (5 : ℕ))
  have hSH_nonneg : 0 ≤ S_H :=
    tsum_nonneg (fun j => by simp only [hermiteWeight10]; positivity)
  set C_T : ℝ := C_mode * Real.sqrt (S_H + 1)
  have hCT_pos : 0 < C_T := mul_pos hCmode (Real.sqrt_pos.mpr (by linarith))
  refine ⟨c_T, C_T, min κ_lo κ_u, hcT, hCT_pos, lt_min hκlo hκu,
    le_trans (min_le_left _ _) hκlo1, ?_⟩
  intro κ hκ hκle
  have hκ_lo : κ ≤ κ_lo := le_trans hκle (min_le_left _ _)
  have hκ_u : κ ≤ κ_u := le_trans hκle (min_le_right _ _)
  have hκ_κ₁ : κ ≤ F.κ₁ := le_trans hκ_u hκu1
  refine ⟨hlow κ hκ hκ_lo, ⟨F.isoCoupling κ, ?_⟩⟩
  have hlog_nonneg : 0 ≤ Real.log (1 / κ) := by
    apply Real.log_nonneg
    rw [one_le_div hκ]
    linarith [le_trans hκ_u hκuhalf]
  have hfactor_nonneg : 0 ≤ C_mode ^ 2 * κ ^ 2 * Real.log (1 / κ) := by positivity
  have hsum_scaled : Summable (fun j : Fin 3 → ℕ =>
      hermiteWeight10 j *
        (C_mode ^ 2 * ((1 + ((j 0 + j 1 + j 2 : ℕ) : ℝ)) ^ (5 : ℕ)) *
          κ ^ 2 * Real.log (1 / κ))) := by
    have := hsum.mul_right (C_mode ^ 2 * κ ^ 2 * Real.log (1 / κ))
    refine this.congr (fun j => ?_)
    ring
  have hsum_err : Summable (fun j : Fin 3 → ℕ => hermiteWeight10 j * F.isoModeErrSq κ j) := by
    refine Summable.of_nonneg_of_le (fun j => by
      have hw : 0 ≤ hermiteWeight10 j := by simp only [hermiteWeight10]; positivity
      exact mul_nonneg hw (F.hIsoModeErrNonneg κ j)) (fun j => ?_) hsum_scaled
    have hw : 0 ≤ hermiteWeight10 j := by simp only [hermiteWeight10]; positivity
    exact mul_le_mul_of_nonneg_left (hmode κ hκ hκ_u j) hw
  have htsum_le :
      (∑' j : Fin 3 → ℕ, hermiteWeight10 j * F.isoModeErrSq κ j) ≤
      S_H * (C_mode ^ 2 * κ ^ 2 * Real.log (1 / κ)) := by
    have h1 := hsum_err.tsum_le_tsum (fun j => by
      have hw : 0 ≤ hermiteWeight10 j := by simp only [hermiteWeight10]; positivity
      exact mul_le_mul_of_nonneg_left (hmode κ hκ hκ_u j) hw) hsum_scaled
    have h2 :
        (∑' j : Fin 3 → ℕ,
          hermiteWeight10 j *
            (C_mode ^ 2 * ((1 + ((j 0 + j 1 + j 2 : ℕ) : ℝ)) ^ (5 : ℕ)) *
              κ ^ 2 * Real.log (1 / κ))) =
        S_H * (C_mode ^ 2 * κ ^ 2 * Real.log (1 / κ)) := by
      rw [← tsum_mul_right]
      congr 1; funext j; ring
    linarith
  have hsq : (F.couplingError κ (F.isoCoupling κ)) ^ 2 ≤
      (C_T * κ * Real.sqrt (Real.log (1 / κ))) ^ 2 := by
    calc (F.couplingError κ (F.isoCoupling κ)) ^ 2
        ≤ ∑' j : Fin 3 → ℕ, hermiteWeight10 j * F.isoModeErrSq κ j :=
          F.isoNormBoundByHermiteSum κ hκ hκ_κ₁
      _ ≤ S_H * (C_mode ^ 2 * κ ^ 2 * Real.log (1 / κ)) := htsum_le
      _ ≤ (S_H + 1) * (C_mode ^ 2 * κ ^ 2 * Real.log (1 / κ)) :=
          mul_le_mul_of_nonneg_right (by linarith) hfactor_nonneg
      _ = (C_T * κ * Real.sqrt (Real.log (1 / κ))) ^ 2 := by
          dsimp [C_T]
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt hlog_nonneg]
          ring
  exact (le_abs_self _).trans (abs_le_of_sq_le_sq hsq (by positivity))

end HardSphereFluctuations.Proofs
