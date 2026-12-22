-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.CoreSpaces
public import HardSphereFluctuations.Defs.AnalysisCore
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace HardSphereFluctuations.Proofs

open scoped BigOperators
open MeasureTheory Set Filter Topology Real

/-! ### Section 2.1, the tail from the exponential moment (2.4) -/

/-- A polynomial is bounded by an exponential. For `c > 0` and `m : ℕ` there is `C` with
`(1 + y)^m ≤ C * exp(c * y)` for all `y ≥ 0`. -/
private lemma one_add_pow_le_const_mul_exp (m : ℕ) (c : ℝ) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 0 ≤ y → (1 + y) ^ m ≤ C * Real.exp (c * y) := by
  refine ⟨(m.factorial : ℝ) * (c⁻¹) ^ m * Real.exp c, by positivity, ?_⟩
  intro y hy
  have h1 : 0 ≤ c * (1 + y) := by positivity
  have hpow := Real.pow_div_factorial_le_exp (c * (1 + y)) h1 m
  have hfac : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hmul : (c * (1 + y)) ^ m ≤ (m.factorial : ℝ) * Real.exp (c * (1 + y)) := by
    have := (div_le_iff₀ hfac).mp hpow
    linarith
  rw [mul_pow] at hmul
  have hc_pow : 0 < c ^ m := pow_pos hc m
  have hdiv : (1 + y) ^ m ≤ (m.factorial : ℝ) * (c⁻¹) ^ m * Real.exp (c * (1 + y)) := by
    rw [inv_pow]
    calc (1 + y) ^ m = (c ^ m)⁻¹ * (c ^ m * (1 + y) ^ m) := by field_simp [hc_pow.ne']
      _ ≤ (c ^ m)⁻¹ * ((m.factorial : ℝ) * Real.exp (c * (1 + y))) :=
          mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hc_pow.le)
      _ = (m.factorial : ℝ) * (c ^ m)⁻¹ * Real.exp (c * (1 + y)) := by ring
  have hexp : Real.exp (c * (1 + y)) = Real.exp c * Real.exp (c * y) := by
    rw [mul_add, mul_one, Real.exp_add]
  rw [hexp] at hdiv
  linarith

/-- `exp(-ε⁻²) ≤ C * (ε²)^(r - 1) * ε^A` for `0 < ε ≤ 1`, with `C` depending on `r` and `A`. -/
private lemma exp_neg_inv_sq_le_pow (r : ℕ) (A : ℝ) (_hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      Real.exp (-(ε ^ 2)⁻¹) ≤ C * (ε ^ 2) ^ (r - 1) * ε ^ A := by
  set k : ℕ := r + Nat.ceil (A / 2) + 1
  refine ⟨(k.factorial : ℝ), Nat.cast_pos.mpr (Nat.factorial_pos k), ?_⟩
  intro ε hε hε1
  have hpos : 0 < (ε ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos hε)
  have hexp_ge := Real.pow_div_factorial_le_exp (ε ^ 2)⁻¹ hpos.le k
  have hkfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hinv_exp : Real.exp (-(ε ^ 2)⁻¹) ≤ (k.factorial : ℝ) * (ε ^ 2) ^ k := by
    rw [Real.exp_neg]
    have h1 : (ε ^ 2)⁻¹ ^ k / (k.factorial : ℝ) ≤ Real.exp (ε ^ 2)⁻¹ := hexp_ge
    have h2 : 0 < (ε ^ 2)⁻¹ ^ k / (k.factorial : ℝ) := by positivity
    have h3 : (Real.exp (ε ^ 2)⁻¹)⁻¹ ≤ ((ε ^ 2)⁻¹ ^ k / (k.factorial : ℝ))⁻¹ :=
      inv_anti₀ h2 h1
    have h4 : ((ε ^ 2)⁻¹ ^ k / (k.factorial : ℝ))⁻¹ = (k.factorial : ℝ) * (ε ^ 2) ^ k := by
      rw [inv_div, inv_pow, div_inv_eq_mul]
    rwa [h4] at h3
  have hk_ge : (2 * (r - 1 : ℕ) : ℝ) + A ≤ (2 * k : ℝ) := by
    have hceil : A / 2 ≤ (Nat.ceil (A / 2) : ℝ) := Nat.le_ceil (A / 2)
    have hr_le : ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.sub_le r 1
    have hk_cast : (k : ℝ) = (r : ℝ) + (Nat.ceil (A / 2) : ℝ) + 1 := by
      dsimp only [k]; push_cast; ring
    linarith
  have hpow_le : (ε ^ 2) ^ k ≤ (ε ^ 2) ^ (r - 1) * ε ^ A := by
    have hl : (ε ^ 2) ^ k = ε ^ ((2 * k : ℕ) : ℝ) := by
      rw [← pow_mul, Real.rpow_natCast]
    have hr : (ε ^ 2) ^ (r - 1) * ε ^ A = ε ^ (((2 * (r - 1) : ℕ) : ℝ) + A) := by
      rw [← pow_mul, ← Real.rpow_natCast ε (2 * (r - 1)), ← Real.rpow_add hε]
    rw [hl, hr]
    refine Real.rpow_le_rpow_of_exponent_ge hε hε1 ?_
    push_cast at hk_ge ⊢
    linarith
  calc Real.exp (-(ε ^ 2)⁻¹)
      ≤ (k.factorial : ℝ) * (ε ^ 2) ^ k := hinv_exp
    _ ≤ (k.factorial : ℝ) * ((ε ^ 2) ^ (r - 1) * ε ^ A) :=
        mul_le_mul_of_nonneg_left hpow_le hkfac.le
    _ = (k.factorial : ℝ) * (ε ^ 2) ^ (r - 1) * ε ^ A := by ring

/-- Section 2.1, the tail behind (2.4). Let `μ = ε⁻²` and let `Y ≥ 0` have the exponential moment
`E exp(a Y) ≤ exp(r μ Λ)` for `0 < ε ≤ 1`. If `C₀² ≥ (2 r Λ + 2) / a`, then
`∫_{Y > C₀² μ} (1 + Y)^m dP_ε ≤ C (ε²)^{r-1} ε^A` for `0 < ε ≤ 1`, with `C` independent of `ε`. -/
theorem speed_cutoff_tail_from_exp_moment_proof
    {Ω : Type*} [MeasurableSpace Ω]
    (P : ℝ → Measure Ω)
    (Y : ℝ → Ω → ℝ)
    (r m : ℕ) (a Lam A C₀ : ℝ)
    (ha : 0 < a) (_hLam : 0 ≤ Lam) (hA : 0 < A)
    (hC₀ : (2 * (r : ℝ) * Lam + 2) / a ≤ C₀ ^ 2)
    (hY_nonneg : ∀ ε : ℝ, 0 < ε → ∀ ω : Ω, 0 ≤ Y ε ω)
    (hY_meas : ∀ ε : ℝ, 0 < ε → Measurable (Y ε))
    (hExpInt : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      Integrable (fun ω => Real.exp (a * Y ε ω)) (P ε))
    (hExpBound : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      (∫ ω, Real.exp (a * Y ε ω) ∂(P ε)) ≤ Real.exp ((r : ℝ) * (ε ^ 2)⁻¹ * Lam)) :
    ∃ C_cut : ℝ, 0 < C_cut ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        let μ := (ε ^ 2)⁻¹
        (∫ ω in {ω | C₀ ^ 2 * μ < Y ε ω}, (1 + Y ε ω) ^ m ∂(P ε)) ≤
          C_cut * (ε ^ 2) ^ (r - 1) * ε ^ A := by
  obtain ⟨C_poly, hCpoly_pos, hPoly⟩ := one_add_pow_le_const_mul_exp m (a / 2) (by positivity)
  obtain ⟨C_exp, hCexp_pos, hExpPow⟩ := exp_neg_inv_sq_le_pow r A hA
  refine ⟨C_poly * C_exp, by positivity, ?_⟩
  intro ε hε hε1
  dsimp only
  set μ : ℝ := (ε ^ 2)⁻¹
  have hμ_pos : 0 < μ := inv_pos.mpr (sq_pos_of_pos hε)
  set S : Set Ω := {ω | C₀ ^ 2 * μ < Y ε ω}
  have hS_meas : MeasurableSet S := measurableSet_lt measurable_const (hY_meas ε hε)
  have hpt : ∀ ω ∈ S,
      (1 + Y ε ω) ^ m ≤
        (C_poly * Real.exp (-((a / 2) * C₀ ^ 2 * μ))) * Real.exp (a * Y ε ω) := by
    intro ω hω
    have hgt : C₀ ^ 2 * μ < Y ε ω := hω
    have h1 := hPoly (Y ε ω) (hY_nonneg ε hε ω)
    have h2 : (1 : ℝ) ≤ Real.exp (-((a / 2) * C₀ ^ 2 * μ)) * Real.exp ((a / 2) * Y ε ω) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    have h3 : Real.exp ((a / 2) * Y ε ω) * Real.exp ((a / 2) * Y ε ω) = Real.exp (a * Y ε ω) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (1 + Y ε ω) ^ m
        ≤ C_poly * Real.exp ((a / 2) * Y ε ω) := h1
      _ ≤ C_poly * Real.exp ((a / 2) * Y ε ω) *
            (Real.exp (-((a / 2) * C₀ ^ 2 * μ)) * Real.exp ((a / 2) * Y ε ω)) := by
            have hnn : 0 ≤ C_poly * Real.exp ((a / 2) * Y ε ω) := by positivity
            nlinarith
      _ = (C_poly * Real.exp (-((a / 2) * C₀ ^ 2 * μ))) *
            (Real.exp ((a / 2) * Y ε ω) * Real.exp ((a / 2) * Y ε ω)) := by ring
      _ = (C_poly * Real.exp (-((a / 2) * C₀ ^ 2 * μ))) * Real.exp (a * Y ε ω) := by rw [h3]
  have hIntRHS : Integrable
      (fun ω => (C_poly * Real.exp (-((a / 2) * C₀ ^ 2 * μ))) * Real.exp (a * Y ε ω)) (P ε) :=
    (hExpInt ε hε hε1).const_mul _
  have hIntLHS_S : IntegrableOn (fun ω => (1 + Y ε ω) ^ m) S (P ε) := by
    refine hIntRHS.integrableOn.mono' ?_ ?_
    · exact ((measurable_const.add (hY_meas ε hε)).pow_const m).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem hS_meas] with ω hω
      rw [Real.norm_of_nonneg (pow_nonneg (by linarith [hY_nonneg ε hε ω]) m)]
      exact hpt ω hω
  have hmono_S : (∫ ω in S, (1 + Y ε ω) ^ m ∂(P ε)) ≤
      ∫ ω in S, (C_poly * Real.exp (-((a / 2) * C₀ ^ 2 * μ))) * Real.exp (a * Y ε ω) ∂(P ε) :=
    setIntegral_mono_on hIntLHS_S hIntRHS.integrableOn hS_meas hpt
  have hS_le_all :
      (∫ ω in S, (C_poly * Real.exp (-((a / 2) * C₀ ^ 2 * μ))) * Real.exp (a * Y ε ω) ∂(P ε)) ≤
      ∫ ω, (C_poly * Real.exp (-((a / 2) * C₀ ^ 2 * μ))) * Real.exp (a * Y ε ω) ∂(P ε) :=
    setIntegral_le_integral hIntRHS (.of_forall fun ω => by positivity)
  have hexp_comb :
      Real.exp (-((a / 2) * C₀ ^ 2 * μ)) * Real.exp ((r : ℝ) * μ * Lam) ≤ Real.exp (-μ) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have haC : 2 * (r : ℝ) * Lam + 2 ≤ C₀ ^ 2 * a := (div_le_iff₀ ha).mp hC₀
    have hcoeff : (r : ℝ) * Lam - (a / 2) * C₀ ^ 2 ≤ -1 := by linarith
    nlinarith
  calc (∫ ω in S, (1 + Y ε ω) ^ m ∂(P ε))
      ≤ ∫ ω, (C_poly * Real.exp (-((a / 2) * C₀ ^ 2 * μ))) * Real.exp (a * Y ε ω) ∂(P ε) :=
          le_trans hmono_S hS_le_all
    _ = (C_poly * Real.exp (-((a / 2) * C₀ ^ 2 * μ))) * ∫ ω, Real.exp (a * Y ε ω) ∂(P ε) :=
          integral_const_mul _ _
    _ ≤ (C_poly * Real.exp (-((a / 2) * C₀ ^ 2 * μ))) * Real.exp ((r : ℝ) * μ * Lam) :=
          mul_le_mul_of_nonneg_left (hExpBound ε hε hε1) (by positivity)
    _ = C_poly * (Real.exp (-((a / 2) * C₀ ^ 2 * μ)) * Real.exp ((r : ℝ) * μ * Lam)) := by ring
    _ ≤ C_poly * Real.exp (-μ) := mul_le_mul_of_nonneg_left hexp_comb hCpoly_pos.le
    _ ≤ C_poly * (C_exp * (ε ^ 2) ^ (r - 1) * ε ^ A) :=
          mul_le_mul_of_nonneg_left (hExpPow ε hε hε1) hCpoly_pos.le
    _ = (C_poly * C_exp) * (ε ^ 2) ^ (r - 1) * ε ^ A := by ring

/-! ### The Carleman kernel (3.3): row and column integrals, tails, and local square integrability -/

private lemma normSq3_nonneg' (v : Vec3) : 0 ≤ normSq3 v := by
  simp only [normSq3, dot3]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

private lemma norm3_sq' (v : Vec3) : (norm3 v) ^ 2 = normSq3 v :=
  Real.sq_sqrt (normSq3_nonneg' v)

private lemma norm3_nonneg' (v : Vec3) : 0 ≤ norm3 v := Real.sqrt_nonneg _

private lemma norm3_eq_zero_iff' (v : Vec3) : norm3 v = 0 ↔ v = 0 := by
  constructor
  · intro h
    have hsq : normSq3 v = 0 := by rw [← norm3_sq' v, h]; ring
    simp only [normSq3, dot3, Fin.sum_univ_three] at hsq
    funext i
    fin_cases i
    · change v 0 = 0; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    · change v 1 = 0; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    · change v 2 = 0; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  · intro h; subst h; simp [norm3, normSq3, dot3]

private lemma norm3_pos_of_ne_zero' {v : Vec3} (hv : v ≠ 0) : 0 < norm3 v :=
  lt_of_le_of_ne (norm3_nonneg' v) (Ne.symm (mt (norm3_eq_zero_iff' v).mp hv))

private lemma sub3_eq_zero_iff' (v w : Vec3) : sub3 v w = 0 ↔ v = w := by
  constructor
  · intro h; funext i; have hi := congrFun h i; simp [sub3] at hi; linarith
  · intro h; subst h; funext i; simp [sub3]

private lemma norm3_sub_comm' (v w : Vec3) : norm3 (sub3 v w) = norm3 (sub3 w v) := by
  unfold norm3 normSq3 dot3 sub3
  congr 1
  simp only [Fin.sum_univ_three]; ring

private lemma norm3_sub_tri' (u v w : Vec3) :
    norm3 (sub3 u w) ≤ norm3 (sub3 u v) + norm3 (sub3 v w) := by
  have ha := norm3_nonneg' (sub3 u v)
  have hb := norm3_nonneg' (sub3 v w)
  have hcs : (dot3 (sub3 u v) (sub3 v w)) ^ 2 ≤ normSq3 (sub3 u v) * normSq3 (sub3 v w) := by
    simp only [normSq3, dot3, Fin.sum_univ_three]
    nlinarith [sq_nonneg (sub3 u v 0 * sub3 v w 1 - sub3 u v 1 * sub3 v w 0),
               sq_nonneg (sub3 u v 0 * sub3 v w 2 - sub3 u v 2 * sub3 v w 0),
               sq_nonneg (sub3 u v 1 * sub3 v w 2 - sub3 u v 2 * sub3 v w 1)]
  have hdot : dot3 (sub3 u v) (sub3 v w) ≤ norm3 (sub3 u v) * norm3 (sub3 v w) := by
    have h1 : (dot3 (sub3 u v) (sub3 v w)) ^ 2 ≤ (norm3 (sub3 u v) * norm3 (sub3 v w)) ^ 2 := by
      rw [mul_pow, norm3_sq', norm3_sq']; exact hcs
    exact le_trans (le_abs_self _) (abs_le_of_sq_le_sq h1 (mul_nonneg ha hb))
  have hexp : normSq3 (sub3 u w) =
      normSq3 (sub3 u v) + 2 * dot3 (sub3 u v) (sub3 v w) + normSq3 (sub3 v w) := by
    simp only [normSq3, dot3, sub3, Fin.sum_univ_three]; ring
  have hsq : normSq3 (sub3 u w) ≤ (norm3 (sub3 u v) + norm3 (sub3 v w)) ^ 2 := by
    rw [add_sq, norm3_sq', norm3_sq']; linarith
  calc norm3 (sub3 u w) = Real.sqrt (normSq3 (sub3 u w)) := rfl
    _ ≤ Real.sqrt ((norm3 (sub3 u v) + norm3 (sub3 v w)) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = norm3 (sub3 u v) + norm3 (sub3 v w) := Real.sqrt_sq (add_nonneg ha hb)

private lemma carleman_exp_coercive' (b : ℝ) (hb0 : 0 < b) (hb2 : b < 2) :
    ∃ a_b : ℝ, 0 < a_b ∧ ∀ x r : ℝ,
      a_b * (r ^ 2 + x ^ 2) ≤ (b * x ^ 2 + (2 - b) * (x - r) ^ 2) / 4 := by
  set a_b : ℝ := min b (2 - b) / 12
  have ha : 0 < a_b := by dsimp only [a_b]; positivity
  refine ⟨a_b, ha, fun x r => ?_⟩
  have h1 : 12 * a_b ≤ b := by dsimp only [a_b]; linarith [min_le_left b (2 - b)]
  have h2 : 12 * a_b ≤ 2 - b := by dsimp only [a_b]; linarith [min_le_right b (2 - b)]
  have h3 : (r ^ 2 + x ^ 2) ≤ 3 * (x ^ 2 + (x - r) ^ 2) := by
    nlinarith [sq_nonneg (2 * x - r)]
  have h4 : 12 * a_b * (x ^ 2 + (x - r) ^ 2) ≤ b * x ^ 2 + (2 - b) * (x - r) ^ 2 := by
    nlinarith [sq_nonneg x, sq_nonneg (x - r)]
  nlinarith

/-- Explicit 3×3 orthogonal matrix `R` whose first column is `v / |v|` for any `v ≠ 0`. -/
private noncomputable def orthMatrixFor (v : Vec3) : Fin 3 → Fin 3 → ℝ :=
  let nv := norm3 v
  let u0 : Vec3 := smul3 nv⁻¹ v
  let s := Real.sqrt ((u0 0) ^ 2 + (u0 1) ^ 2)
  let u1 : Vec3 :=
    fun i => match i with
    | 0 => if s = 0 then 1 else -(u0 1) / s
    | 1 => if s = 0 then 0 else u0 0 / s
    | 2 => 0
  let u2 : Vec3 :=
    fun i => match i with
    | 0 => u0 1 * u1 2 - u0 2 * u1 1
    | 1 => u0 2 * u1 0 - u0 0 * u1 2
    | 2 => u0 0 * u1 1 - u0 1 * u1 0
  fun i j =>
    match j with
    | 0 => u0 i
    | 1 => u1 i
    | 2 => u2 i

private lemma orthMatrixFor_isOrthogonal (v : Vec3) (hv : v ≠ 0) :
    IsOrthogonal3 (orthMatrixFor v) := by
  have hnv : 0 < norm3 v := norm3_pos_of_ne_zero' hv
  set nv := norm3 v
  set u0 : Vec3 := smul3 nv⁻¹ v
  have hu0_norm : (u0 0) ^ 2 + (u0 1) ^ 2 + (u0 2) ^ 2 = 1 := by
    have hsq : (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 = nv ^ 2 := by
      have := norm3_sq' v; simp only [normSq3, dot3, Fin.sum_univ_three] at this; linarith
    simp only [u0, smul3]
    field_simp [hnv.ne']
    linarith
  set s := Real.sqrt ((u0 0) ^ 2 + (u0 1) ^ 2)
  have hs_sq : s ^ 2 = (u0 0) ^ 2 + (u0 1) ^ 2 := Real.sq_sqrt (by positivity)
  set u1 : Vec3 := fun i => match i with
    | 0 => if s = 0 then 1 else -(u0 1) / s
    | 1 => if s = 0 then 0 else u0 0 / s
    | 2 => 0
  have hu1_norm : (u1 0) ^ 2 + (u1 1) ^ 2 + (u1 2) ^ 2 = 1 := by
    by_cases hs : s = 0
    · simp [u1, hs]
    · simp only [u1, hs, ↓reduceIte]
      field_simp [hs]
      linarith
  have hu01 : u0 0 * u1 0 + u0 1 * u1 1 + u0 2 * u1 2 = 0 := by
    by_cases hs : s = 0
    · have h01 : (u0 0) ^ 2 + (u0 1) ^ 2 = 0 := by rw [← hs_sq, hs]; ring
      have h0 : u0 0 = 0 := by nlinarith [sq_nonneg (u0 0), sq_nonneg (u0 1)]
      simp [u1, hs, h0]
    · simp only [u1, hs, ↓reduceIte]
      field_simp [hs]; ring
  set u2 : Vec3 := fun i => match i with
    | 0 => u0 1 * u1 2 - u0 2 * u1 1
    | 1 => u0 2 * u1 0 - u0 0 * u1 2
    | 2 => u0 0 * u1 1 - u0 1 * u1 0
  have hu2_norm : (u2 0) ^ 2 + (u2 1) ^ 2 + (u2 2) ^ 2 = 1 := by
    change (u0 1 * u1 2 - u0 2 * u1 1) ^ 2 + (u0 2 * u1 0 - u0 0 * u1 2) ^ 2 +
      (u0 0 * u1 1 - u0 1 * u1 0) ^ 2 = 1
    nlinarith [hu0_norm, hu1_norm, hu01]
  have hu02 : u0 0 * u2 0 + u0 1 * u2 1 + u0 2 * u2 2 = 0 := by
    change u0 0 * (u0 1 * u1 2 - u0 2 * u1 1) + u0 1 * (u0 2 * u1 0 - u0 0 * u1 2) +
      u0 2 * (u0 0 * u1 1 - u0 1 * u1 0) = 0
    ring
  have hu12 : u1 0 * u2 0 + u1 1 * u2 1 + u1 2 * u2 2 = 0 := by
    change u1 0 * (u0 1 * u1 2 - u0 2 * u1 1) + u1 1 * (u0 2 * u1 0 - u0 0 * u1 2) +
      u1 2 * (u0 0 * u1 1 - u0 1 * u1 0) = 0
    ring
  intro a b
  simp only [dot3, applyMat3, orthMatrixFor, Fin.sum_univ_three]
  change
    (u0 0 * a 0 + u1 0 * a 1 + u2 0 * a 2) * (u0 0 * b 0 + u1 0 * b 1 + u2 0 * b 2) +
    (u0 1 * a 0 + u1 1 * a 1 + u2 1 * a 2) * (u0 1 * b 0 + u1 1 * b 1 + u2 1 * b 2) +
    (u0 2 * a 0 + u1 2 * a 1 + u2 2 * a 2) * (u0 2 * b 0 + u1 2 * b 1 + u2 2 * b 2) =
    a 0 * b 0 + a 1 * b 1 + a 2 * b 2
  linear_combination
    (a 0 * b 0) * hu0_norm + (a 1 * b 1) * hu1_norm + (a 2 * b 2) * hu2_norm +
    (a 0 * b 1 + a 1 * b 0) * hu01 + (a 0 * b 2 + a 2 * b 0) * hu02 +
    (a 1 * b 2 + a 2 * b 1) * hu12

private lemma orthMatrixFor_dot_v (v : Vec3) (hv : v ≠ 0) (z : Vec3) :
    dot3 v (applyMat3 (orthMatrixFor v) z) = norm3 v * z 0 := by
  have hnv : 0 < norm3 v := norm3_pos_of_ne_zero' hv
  set e0 : Vec3 := fun i => match i with | 0 => norm3 v | 1 => 0 | 2 => 0
  have hv_eq : v = applyMat3 (orthMatrixFor v) e0 := by
    funext i
    simp only [applyMat3, orthMatrixFor, Fin.sum_univ_three, e0, mul_zero, add_zero, smul3]
    field_simp [hnv.ne']
  calc dot3 v (applyMat3 (orthMatrixFor v) z)
      = dot3 (applyMat3 (orthMatrixFor v) e0) (applyMat3 (orthMatrixFor v) z) := by rw [← hv_eq]
    _ = dot3 e0 z := orthMatrixFor_isOrthogonal v hv e0 z
    _ = norm3 v * z 0 := by simp [dot3, e0, Fin.sum_univ_three]

/-- Every `R ∈ O(3)` preserves the volume on `Vec3 = Fin 3 → ℝ`. -/
private lemma measurePreserving_applyMat3_of_isOrthogonal
    (R : Fin 3 → Fin 3 → ℝ) (hR : IsOrthogonal3 R) :
    MeasurePreserving (applyMat3 R) volume volume := by
  let L : Vec3 →ₗ[ℝ] Vec3 :=
    { toFun := applyMat3 R
      map_add' := fun x y => by
        funext i; simp only [applyMat3, Pi.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      map_smul' := fun c x => by
        funext i; simp only [applyMat3, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring }
  let M : Matrix (Fin 3) (Fin 3) ℝ := fun i j => R i j
  have hMTM : M.transpose * M = 1 := by
    ext i j
    simp only [Matrix.one_apply, M]
    have h := hR (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ))
    have hL : dot3 (applyMat3 R (Pi.single i (1 : ℝ))) (applyMat3 R (Pi.single j (1 : ℝ))) =
        ∑ k : Fin 3, R k i * R k j := by
      simp only [dot3, applyMat3]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hi : (∑ m : Fin 3, R k m * (Pi.single (M := fun _ => ℝ) i (1 : ℝ) m)) = R k i := by
        simp [Pi.single_apply]
      have hj : (∑ m : Fin 3, R k m * (Pi.single (M := fun _ => ℝ) j (1 : ℝ) m)) = R k j := by
        simp [Pi.single_apply]
      rw [hi, hj]
    have hR' : dot3 (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ)) = if i = j then 1 else 0 := by
      simp only [dot3, Pi.single_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    change (∑ k : Fin 3, R k i * R k j) = if i = j then 1 else 0
    linarith
  have hdet_sq : M.det ^ 2 = 1 := by
    have h1 := congrArg Matrix.det hMTM
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
    nlinarith
  have habs_det : |LinearMap.det L| = 1 := by
    have hLeq : LinearMap.toMatrix' L = M := by
      ext i j; simp [LinearMap.toMatrix'_apply, L, applyMat3, M, Pi.single_apply]
    rw [← LinearMap.det_toMatrix', hLeq]
    have hpos : 0 ≤ |M.det| := abs_nonneg _
    nlinarith [sq_abs M.det, hdet_sq]
  have hdet_ne : LinearMap.det L ≠ 0 := by
    intro h0; rw [h0, abs_zero] at habs_det; norm_num at habs_det
  have hmp := Measure.addHaar_preimage_linearMap volume hdet_ne
  refine ⟨L.continuous_of_finiteDimensional.measurable, ?_⟩
  ext s hs
  change (Measure.map L volume) s = volume s
  rw [Measure.map_apply L.continuous_of_finiteDimensional.measurable hs]
  have hpre := hmp s
  rw [abs_inv, habs_det, inv_one, ENNReal.ofReal_one, one_mul] at hpre
  exact hpre

/-- Measure-preserving equivalence `Vec3 ≃ᵐ ℝ × (ℝ × ℝ)`. -/
private noncomputable def vec3EquivA : Vec3 ≃ᵐ ℝ × (ℝ × ℝ) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
    ((MeasurableEquiv.refl ℝ).prodCongr
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).trans
        ((MeasurableEquiv.refl ℝ).prodCongr
          (MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)))))

private lemma vec3EquivA_mp :
    MeasurePreserving vec3EquivA (volume : Measure Vec3)
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) := by
  unfold vec3EquivA
  refine MeasurePreserving.trans (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0) ?_
  refine MeasurePreserving.prod (MeasurePreserving.id _) ?_
  refine MeasurePreserving.trans (volume_preserving_piFinSuccAbove (fun _ : Fin 2 => ℝ) 0) ?_
  refine MeasurePreserving.prod (MeasurePreserving.id _) ?_
  exact measurePreserving_piUnique (fun _ : Fin 1 => (volume : Measure ℝ))

private lemma vec3EquivA_apply (z : Vec3) : vec3EquivA z = (z 0, (z 1, z 2)) := rfl

private lemma vec3EquivA_symm_apply (a b c : ℝ) : vec3EquivA.symm (a, (b, c)) = ![a, b, c] := by
  funext i; fin_cases i <;> rfl

/-- `|x|^{-α} exp(-a x²)` is integrable on `ℝ` for `0 ≤ α < 1` and `a > 0`. -/
private lemma integrable_abs_rpow_neg_mul_exp (a α : ℝ) (ha : 0 < a) (_hα0 : 0 ≤ α) (hα1 : α < 1) :
    Integrable (fun x : ℝ => |x| ^ (-α) * Real.exp (-(a * x ^ 2))) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq ha (show (-1 : ℝ) < -α by linarith)
  have hpos_int : IntegrableOn (fun x : ℝ => |x| ^ (-α) * Real.exp (-(a * x ^ 2))) (Set.Ioi 0) := by
    refine h.integrableOn.congr_fun (fun x hx => ?_) measurableSet_Ioi
    simp only [abs_of_pos hx, neg_mul]
  have hneg_int : IntegrableOn (fun x : ℝ => |x| ^ (-α) * Real.exp (-(a * x ^ 2))) (Set.Iio 0) := by
    have hcomp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding (f := fun x : ℝ => |x| ^ (-α) * Real.exp (-(a * x ^ 2)))
      (s := Set.Ioi 0)
    have hpre : Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 := by
      ext x; simp
    rw [hpre] at hcomp
    have h2 := hcomp.mpr hpos_int
    refine h2.congr_fun (fun x _ => ?_) measurableSet_Iio
    simp [Function.comp_apply, abs_neg]
  have hunion := hpos_int.union hneg_int
  have hcompl : (Set.Ioi (0 : ℝ) ∪ Set.Iio 0)ᶜ = {0} := by
    ext x; simp only [mem_compl_iff, mem_union, mem_Ioi, mem_Iio, mem_singleton_iff]
    constructor
    · intro h; push Not at h; linarith
    · intro h; subst h; simp
  have hae : (volume : Measure ℝ) (Set.Ioi (0 : ℝ) ∪ Set.Iio 0)ᶜ = 0 := by
    rw [hcompl, Real.volume_singleton]
  rw [← integrableOn_univ]
  exact (integrableOn_congr_set_ae (ae_eq_univ.mpr hae)).mp hunion

/-- Almost every `z ∈ ℝ³` has all three coordinates nonzero. -/
private lemma ae_coord_ne_zero : ∀ᵐ z : Vec3 ∂volume, z 0 ≠ 0 ∧ z 1 ≠ 0 ∧ z 2 ≠ 0 := by
  have h0 : (volume : Measure Vec3) {z : Vec3 | z 0 = 0} = 0 := by
    have hpre : {z : Vec3 | z 0 = 0} = vec3EquivA ⁻¹' ({(0 : ℝ)} ×ˢ Set.univ) := by
      ext z; simp [vec3EquivA_apply]
    rw [hpre, vec3EquivA_mp.measure_preimage
      ((measurableSet_singleton 0).prod MeasurableSet.univ).nullMeasurableSet,
      Measure.prod_prod, Real.volume_singleton, zero_mul]
  have h1 : (volume : Measure Vec3) {z : Vec3 | z 1 = 0} = 0 := by
    have hpre : {z : Vec3 | z 1 = 0} =
        vec3EquivA ⁻¹' (Set.univ ×ˢ ({(0 : ℝ)} ×ˢ Set.univ)) := by
      ext z; simp [vec3EquivA_apply]
    rw [hpre, vec3EquivA_mp.measure_preimage
      (MeasurableSet.univ.prod ((measurableSet_singleton 0).prod MeasurableSet.univ)).nullMeasurableSet,
      Measure.prod_prod, Measure.prod_prod, Real.volume_singleton, zero_mul, mul_zero]
  have h2 : (volume : Measure Vec3) {z : Vec3 | z 2 = 0} = 0 := by
    have hpre : {z : Vec3 | z 2 = 0} =
        vec3EquivA ⁻¹' (Set.univ ×ˢ (Set.univ ×ˢ {(0 : ℝ)})) := by
      ext z; simp [vec3EquivA_apply]
    rw [hpre, vec3EquivA_mp.measure_preimage
      (MeasurableSet.univ.prod (MeasurableSet.univ.prod (measurableSet_singleton 0))).nullMeasurableSet,
      Measure.prod_prod, Measure.prod_prod, Real.volume_singleton, mul_zero, mul_zero]
  have ha0 : ∀ᵐ z : Vec3 ∂volume, z 0 ≠ 0 := by rw [ae_iff]; simpa using h0
  have ha1 : ∀ᵐ z : Vec3 ∂volume, z 1 ≠ 0 := by rw [ae_iff]; simpa using h1
  have ha2 : ∀ᵐ z : Vec3 ∂volume, z 2 ≠ 0 := by rw [ae_iff]; simpa using h2
  filter_upwards [ha0, ha1, ha2] with z hz0 hz1 hz2
  exact ⟨hz0, hz1, hz2⟩

/-- `|z|^{-p} exp(-a |z|²)` is integrable on `Vec3` for `0 ≤ p < 3` and `a > 0`. The proof uses the inequality of the arithmetic
and geometric means. -/
private lemma integrable_norm3_inv_pow_exp (a : ℝ) (ha : 0 < a) (p : ℝ) (hp0 : 0 ≤ p) (hp3 : p < 3) :
    Integrable (fun z : Vec3 => (norm3 z) ^ (-p) * Real.exp (-(a * normSq3 z))) := by
  have h1d := integrable_abs_rpow_neg_mul_exp a (p / 3) ha (by positivity) (by linarith)
  have hprod : Integrable (fun q : ℝ × (ℝ × ℝ) =>
      (|q.1| ^ (-(p / 3)) * Real.exp (-(a * q.1 ^ 2))) *
      ((|q.2.1| ^ (-(p / 3)) * Real.exp (-(a * q.2.1 ^ 2))) *
       (|q.2.2| ^ (-(p / 3)) * Real.exp (-(a * q.2.2 ^ 2))))) (volume.prod (volume.prod volume)) :=
    h1d.mul_prod (h1d.mul_prod h1d)
  have hdom : Integrable (fun z : Vec3 =>
      (|z 0| ^ (-(p / 3)) * Real.exp (-(a * (z 0) ^ 2))) *
      ((|z 1| ^ (-(p / 3)) * Real.exp (-(a * (z 1) ^ 2))) *
       (|z 2| ^ (-(p / 3)) * Real.exp (-(a * (z 2) ^ 2))))) volume :=
    (vec3EquivA_mp.integrable_comp_emb vec3EquivA.measurableEmbedding).mpr hprod
  refine hdom.mono' ?_ ?_
  · have hm1 : Measurable (fun z : Vec3 => norm3 z) := by unfold norm3 normSq3 dot3; fun_prop
    have hm2 : Measurable (fun z : Vec3 => Real.exp (-(a * normSq3 z))) := by unfold normSq3 dot3; fun_prop
    exact ((hm1.pow_const (-p)).mul hm2).aestronglyMeasurable
  · filter_upwards [ae_coord_ne_zero] with z ⟨h0, h1, h2⟩
    have hpos0 : 0 < |z 0| := abs_pos.mpr h0
    have hpos1 : 0 < |z 1| := abs_pos.mpr h1
    have hpos2 : 0 < |z 2| := abs_pos.mpr h2
    have hnz : 0 < norm3 z := norm3_pos_of_ne_zero' fun hz => h0 (by simp [hz])
    have hexp_eq : Real.exp (-(a * normSq3 z)) =
        Real.exp (-(a * (z 0) ^ 2)) * (Real.exp (-(a * (z 1) ^ 2)) * Real.exp (-(a * (z 2) ^ 2))) := by
      simp only [normSq3, dot3, Fin.sum_univ_three, ← Real.exp_add]
      congr 1; ring
    have hamgm : |z 0| ^ (1 / 3 : ℝ) * |z 1| ^ (1 / 3 : ℝ) * |z 2| ^ (1 / 3 : ℝ) ≤ norm3 z := by
      have hcube : (|z 0| ^ (1 / 3 : ℝ) * |z 1| ^ (1 / 3 : ℝ) * |z 2| ^ (1 / 3 : ℝ)) ^ 6 ≤
          (norm3 z) ^ 6 := by
        have hLHS : (|z 0| ^ (1 / 3 : ℝ) * |z 1| ^ (1 / 3 : ℝ) * |z 2| ^ (1 / 3 : ℝ)) ^ 6 =
            (z 0) ^ 2 * (z 1) ^ 2 * (z 2) ^ 2 := by
          rw [mul_pow, mul_pow]
          have hr : ∀ x : ℝ, (|x| ^ (1 / 3 : ℝ)) ^ 6 = x ^ 2 := fun x => by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg x)]; norm_num
          rw [hr, hr, hr]
        have hRHS : (norm3 z) ^ 6 = ((z 0) ^ 2 + (z 1) ^ 2 + (z 2) ^ 2) ^ 3 := by
          have hsq : (norm3 z) ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 + (z 2) ^ 2 := by
            rw [norm3_sq']; simp [normSq3, dot3, Fin.sum_univ_three]; ring
          calc (norm3 z) ^ 6 = ((norm3 z) ^ 2) ^ 3 := by ring
            _ = ((z 0) ^ 2 + (z 1) ^ 2 + (z 2) ^ 2) ^ 3 := by rw [hsq]
        rw [hLHS, hRHS]
        set x0 := (z 0) ^ 2; set x1 := (z 1) ^ 2; set x2 := (z 2) ^ 2
        nlinarith [sq_nonneg (x0 - x1), sq_nonneg (x1 - x2), sq_nonneg (x2 - x0),
                   sq_nonneg x0, sq_nonneg x1, sq_nonneg x2,
                   mul_nonneg (sq_nonneg (z 0)) (sq_nonneg (z 1)),
                   mul_nonneg (sq_nonneg (z 1)) (sq_nonneg (z 2)),
                   mul_nonneg (sq_nonneg (z 2)) (sq_nonneg (z 0))]
      have hnn : 0 ≤ |z 0| ^ (1 / 3 : ℝ) * |z 1| ^ (1 / 3 : ℝ) * |z 2| ^ (1 / 3 : ℝ) := by positivity
      by_contra hlt
      push Not at hlt
      have : (norm3 z) ^ 6 < (|z 0| ^ (1 / 3 : ℝ) * |z 1| ^ (1 / 3 : ℝ) * |z 2| ^ (1 / 3 : ℝ)) ^ 6 :=
        pow_lt_pow_left₀ hlt hnz.le (by norm_num)
      linarith
    have hrpow : (norm3 z) ^ (-p) ≤
        |z 0| ^ (-(p / 3)) * |z 1| ^ (-(p / 3)) * |z 2| ^ (-(p / 3)) := by
      have hprod_pos : 0 < |z 0| ^ (1 / 3 : ℝ) * |z 1| ^ (1 / 3 : ℝ) * |z 2| ^ (1 / 3 : ℝ) := by
        positivity
      have h1 : (norm3 z) ^ (-p) ≤
          (|z 0| ^ (1 / 3 : ℝ) * |z 1| ^ (1 / 3 : ℝ) * |z 2| ^ (1 / 3 : ℝ)) ^ (-p) := by
        rw [Real.rpow_neg hnz.le, Real.rpow_neg hprod_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hprod_pos p) (Real.rpow_le_rpow hprod_pos.le hamgm hp0)
      have h2 : (|z 0| ^ (1 / 3 : ℝ) * |z 1| ^ (1 / 3 : ℝ) * |z 2| ^ (1 / 3 : ℝ)) ^ (-p) =
          |z 0| ^ (-(p / 3)) * |z 1| ^ (-(p / 3)) * |z 2| ^ (-(p / 3)) := by
        rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_mul hpos0.le, ← Real.rpow_mul hpos1.le, ← Real.rpow_mul hpos2.le]
        have he : (1 / 3 : ℝ) * (-p) = -(p / 3) := by ring
        rw [he]
      linarith
    rw [Real.norm_of_nonneg (by positivity), hexp_eq]
    have hmul := mul_le_mul_of_nonneg_right hrpow
      (show 0 ≤ Real.exp (-(a * (z 0) ^ 2)) * (Real.exp (-(a * (z 1) ^ 2)) * Real.exp (-(a * (z 2) ^ 2))) by positivity)
    linarith

/-- Bound of an integral for the singular term of the Carleman kernel:
`∫ z, |z|⁻¹ * exp(-a * (|z|² + |v|² * (z 0 / |z|)²)) ≤ C_a / weightM v` for all `v ∈ ℝ³`. -/
private lemma carleman_singular_angular_bound (a : ℝ) (ha : 0 < a) :
    ∃ C_a : ℝ, 0 < C_a ∧ ∀ v : Vec3,
      let f : Vec3 → ℝ := fun z =>
        if z = 0 then 0 else
          (norm3 z)⁻¹ * Real.exp (-(a * (normSq3 z + (norm3 v * (z 0 / norm3 z)) ^ 2)))
      Integrable f ∧ (∫ z : Vec3, f z) ≤ C_a / weightM v := by
  have hI1_int : Integrable (fun z : Vec3 => (norm3 z)⁻¹ * Real.exp (-(a * normSq3 z))) := by
    have h := integrable_norm3_inv_pow_exp a ha 1 (by norm_num) (by norm_num)
    refine h.congr (.of_forall fun z => ?_)
    dsimp only; rw [Real.rpow_neg_one]
  set I1 : ℝ := ∫ z : Vec3, (norm3 z)⁻¹ * Real.exp (-(a * normSq3 z))
  have hI1_nn : 0 ≤ I1 := integral_nonneg fun z => by
    exact mul_nonneg (inv_nonneg.mpr (norm3_nonneg' z)) (Real.exp_pos _).le
  set C_a : ℝ := Real.sqrt 2 * (I1 + (Real.pi / a) * Real.sqrt (2 * Real.pi / a) +
    (Real.sqrt (a / 2))⁻¹ * I1 + 1)
  have hCa_pos : 0 < C_a := by
    dsimp only [C_a]; positivity
  refine ⟨C_a, hCa_pos, fun v => ?_⟩
  dsimp only
  set f : Vec3 → ℝ := fun z =>
    if z = 0 then 0 else
      (norm3 z)⁻¹ * Real.exp (-(a * (normSq3 z + (norm3 v * (z 0 / norm3 z)) ^ 2)))
  have hf_meas : Measurable f := by
    have hm1 : Measurable (fun z : Vec3 => norm3 z) := by unfold norm3 normSq3 dot3; fun_prop
    have hm2 : Measurable (fun z : Vec3 => normSq3 z) := by unfold normSq3 dot3; fun_prop
    have hm0 : Measurable (fun z : Vec3 => z 0) := measurable_pi_apply 0
    refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
    exact hm1.inv.mul (Real.measurable_exp.comp (measurable_const.mul
      (hm2.add ((measurable_const.mul (hm0.div hm1)).pow_const 2))).neg)
  have hf_le_base : ∀ z : Vec3, f z ≤ (norm3 z)⁻¹ * Real.exp (-(a * normSq3 z)) := by
    intro z
    dsimp only [f]
    split_ifs
    · exact mul_nonneg (inv_nonneg.mpr (norm3_nonneg' z)) (Real.exp_pos _).le
    · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (inv_nonneg.mpr (norm3_nonneg' z))
      nlinarith [sq_nonneg (norm3 v * (z 0 / norm3 z))]
  have hf_nn : ∀ z : Vec3, 0 ≤ f z := by
    intro z; dsimp only [f]; split_ifs
    · exact le_rfl
    · exact mul_nonneg (inv_nonneg.mpr (norm3_nonneg' z)) (Real.exp_pos _).le
  have hf_int : Integrable f :=
    hI1_int.mono' hf_meas.aestronglyMeasurable (.of_forall fun z => by
      rw [Real.norm_of_nonneg (hf_nn z)]; exact hf_le_base z)
  refine ⟨hf_int, ?_⟩
  have hw_pos : 0 < weightM v := Real.sqrt_pos.mpr (by linarith [normSq3_nonneg' v])
  by_cases hv1 : norm3 v ≤ 1
  · have hw_le : weightM v ≤ Real.sqrt 2 := by
      unfold weightM
      apply Real.sqrt_le_sqrt
      have hsq : normSq3 v ≤ 1 := by rw [← norm3_sq' v]; nlinarith [norm3_nonneg' v]
      linarith
    have hIntLe : (∫ z : Vec3, f z) ≤ I1 := integral_mono hf_int hI1_int hf_le_base
    have hmul : I1 * weightM v ≤ C_a := by
      calc I1 * weightM v ≤ I1 * Real.sqrt 2 := mul_le_mul_of_nonneg_left hw_le hI1_nn
        _ ≤ C_a := by
            dsimp only [C_a]
            have h1 : 0 ≤ (Real.pi / a) * Real.sqrt (2 * Real.pi / a) := by positivity
            have h2 : 0 ≤ (Real.sqrt (a / 2))⁻¹ * I1 := by positivity
            nlinarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)]
    exact (le_div_iff₀ hw_pos).mpr (le_trans (mul_le_mul_of_nonneg_right hIntLe hw_pos.le) hmul)
  · push Not at hv1
    have hnv : 0 < norm3 v := lt_trans zero_lt_one hv1
    have hw_le : weightM v ≤ Real.sqrt 2 * norm3 v := by
      have hsq : 1 + normSq3 v ≤ 2 * (norm3 v) ^ 2 := by
        rw [norm3_sq' v]; nlinarith [norm3_sq' v]
      calc weightM v = Real.sqrt (1 + normSq3 v) := rfl
        _ ≤ Real.sqrt (2 * (norm3 v) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt 2 * Real.sqrt ((norm3 v) ^ 2) := Real.sqrt_mul (by norm_num) _
        _ = Real.sqrt 2 * norm3 v := by rw [Real.sqrt_sq hnv.le]
    -- Split f(z) ≤ g_in(z) + g_out(z) where g_in covers |z 0| ≤ ρ and g_out covers |z 0| > ρ
    set g_in : Vec3 → ℝ := fun z =>
      let ρ := Real.sqrt ((z 1) ^ 2 + (z 2) ^ 2)
      if ρ = 0 then 0 else
        ρ⁻¹ * Real.exp (-(a * ρ ^ 2)) * Real.exp (-(a * (norm3 v) ^ 2 / (2 * ρ ^ 2) * (z 0) ^ 2))
    set g_out : Vec3 → ℝ := fun z =>
      Real.exp (-(a / 2 * (norm3 v) ^ 2)) * ((norm3 z)⁻¹ * Real.exp (-(a * normSq3 z)))
    have hg_out_int : Integrable g_out := hI1_int.const_mul _
    have hg_out_val : (∫ z : Vec3, g_out z) = Real.exp (-(a / 2 * (norm3 v) ^ 2)) * I1 :=
      integral_const_mul _ _
    -- Integrability and value of g_in by Fubini on ℝ × (ℝ × ℝ), with the integral over z 0 inside
    let eSwap : Vec3 ≃ᵐ (ℝ × ℝ) × ℝ :=
      vec3EquivA.trans (MeasurableEquiv.prodComm)
    have heSwap_mp : MeasurePreserving eSwap volume ((volume.prod volume).prod volume) :=
      vec3EquivA_mp.trans Measure.measurePreserving_swap
    set h_in : (ℝ × ℝ) × ℝ → ℝ := fun q =>
      let ρ := Real.sqrt (q.1.1 ^ 2 + q.1.2 ^ 2)
      if ρ = 0 then 0 else
        ρ⁻¹ * Real.exp (-(a * ρ ^ 2)) * Real.exp (-(a * (norm3 v) ^ 2 / (2 * ρ ^ 2) * q.2 ^ 2))
    have h_in_eq : ∀ z : Vec3, g_in z = h_in (eSwap z) := fun z => rfl
    have h_in_inner : ∀ y : ℝ × ℝ,
        Integrable (fun t : ℝ => h_in (y, t)) ∧
        (∫ t : ℝ, h_in (y, t)) ≤
          (Real.sqrt (2 * Real.pi / a) / norm3 v) * (Real.exp (-(a * y.1 ^ 2)) * Real.exp (-(a * y.2 ^ 2))) := by
      intro y
      set ρ := Real.sqrt (y.1 ^ 2 + y.2 ^ 2)
      by_cases hρ : ρ = 0
      · have hzero : (fun t : ℝ => h_in (y, t)) = fun _ => 0 := by
          funext t; simp [h_in, ρ, hρ]
        rw [hzero]
        exact ⟨integrable_zero _ _ _, by rw [integral_zero]; positivity⟩
      · have hρ_pos : 0 < ρ := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hρ)
        have hρ_sq : ρ ^ 2 = y.1 ^ 2 + y.2 ^ 2 := Real.sq_sqrt (by positivity)
        set c : ℝ := a * (norm3 v) ^ 2 / (2 * ρ ^ 2)
        have hc_pos : 0 < c := by positivity
        have hf_eq : (fun t : ℝ => h_in (y, t)) =
            fun t : ℝ => (ρ⁻¹ * Real.exp (-(a * ρ ^ 2))) * Real.exp (-c * t ^ 2) := by
          funext t; simp only [h_in, ρ, hρ, ↓reduceIte, c, neg_mul]
        rw [hf_eq]
        refine ⟨(integrable_exp_neg_mul_sq hc_pos).const_mul _, ?_⟩
        rw [integral_const_mul, integral_gaussian c]
        have hsq_eq : Real.sqrt (Real.pi / c) = ρ * Real.sqrt (2 * Real.pi / a) / norm3 v := by
          have h1 : Real.pi / c = (ρ / norm3 v) ^ 2 * (2 * Real.pi / a) := by
            dsimp only [c]; field_simp [ha.ne', hnv.ne', hρ_pos.ne']
          rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_nonneg hρ_pos.le hnv.le)]
          ring
        rw [hsq_eq]
        have hexp_split : Real.exp (-(a * ρ ^ 2)) =
            Real.exp (-(a * y.1 ^ 2)) * Real.exp (-(a * y.2 ^ 2)) := by
          rw [hρ_sq, ← Real.exp_add]; congr 1; ring
        have hcancel : ρ⁻¹ * Real.exp (-(a * ρ ^ 2)) * (ρ * Real.sqrt (2 * Real.pi / a) / norm3 v) =
            (Real.sqrt (2 * Real.pi / a) / norm3 v) * (Real.exp (-(a * y.1 ^ 2)) * Real.exp (-(a * y.2 ^ 2))) := by
          rw [hexp_split]; field_simp [hρ_pos.ne']
        linarith
    have h_in_meas : Measurable h_in := by
      have hmρ : Measurable (fun q : (ℝ × ℝ) × ℝ => Real.sqrt (q.1.1 ^ 2 + q.1.2 ^ 2)) := by fun_prop
      refine Measurable.ite (measurableSet_eq_fun hmρ measurable_const) measurable_const ?_
      exact (hmρ.inv.mul (Real.measurable_exp.comp (measurable_const.mul (hmρ.pow_const 2)).neg)).mul
        (Real.measurable_exp.comp ((measurable_const.div (measurable_const.mul (hmρ.pow_const 2))).mul
          (measurable_snd.pow_const 2)).neg)
    have h_gauss2_int : Integrable
        (fun y : ℝ × ℝ => (Real.sqrt (2 * Real.pi / a) / norm3 v) *
          (Real.exp (-(a * y.1 ^ 2)) * Real.exp (-(a * y.2 ^ 2)))) (volume.prod volume) := by
      have h1 : Integrable (fun x : ℝ => Real.exp (-(a * x ^ 2))) := by
        simpa [neg_mul] using integrable_exp_neg_mul_sq ha
      exact (h1.mul_prod h1).const_mul _
    have h_in_int : Integrable h_in ((volume.prod volume).prod volume) := by
      rw [integrable_prod_iff h_in_meas.aestronglyMeasurable]
      refine ⟨.of_forall fun y => (h_in_inner y).1, ?_⟩
      refine h_gauss2_int.mono' ?_ (.of_forall fun y => ?_)
      · exact (h_in_meas.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
      · have hnn : ∀ t, 0 ≤ h_in (y, t) := fun t => by
          dsimp only [h_in]; split_ifs
          · exact le_rfl
          · positivity
        have hnorm_eq : (∫ t, ‖h_in (y, t)‖) = ∫ t, h_in (y, t) :=
          integral_congr_ae (.of_forall fun t => Real.norm_of_nonneg (hnn t))
        rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), hnorm_eq]
        exact (h_in_inner y).2
    have hg_in_int : Integrable g_in :=
      (heSwap_mp.integrable_comp_emb eSwap.measurableEmbedding).mpr h_in_int
    have hg_in_le : (∫ z : Vec3, g_in z) ≤ (Real.pi / a) * Real.sqrt (2 * Real.pi / a) / norm3 v := by
      have h1 : (∫ z : Vec3, g_in z) = ∫ q : (ℝ × ℝ) × ℝ, h_in q ∂((volume.prod volume).prod volume) :=
        heSwap_mp.integral_comp eSwap.measurableEmbedding h_in
      rw [h1, integral_prod _ h_in_int]
      have h2 : (∫ y : ℝ × ℝ, ∫ t : ℝ, h_in (y, t) ∂volume ∂(volume.prod volume)) ≤
          ∫ y : ℝ × ℝ, (Real.sqrt (2 * Real.pi / a) / norm3 v) *
            (Real.exp (-(a * y.1 ^ 2)) * Real.exp (-(a * y.2 ^ 2))) ∂(volume.prod volume) :=
        integral_mono (h_in_int.integral_prod_left) h_gauss2_int (fun y => (h_in_inner y).2)
      have h3 : (∫ y : ℝ × ℝ, (Real.sqrt (2 * Real.pi / a) / norm3 v) *
          (Real.exp (-(a * y.1 ^ 2)) * Real.exp (-(a * y.2 ^ 2))) ∂(volume.prod volume)) =
          (Real.pi / a) * Real.sqrt (2 * Real.pi / a) / norm3 v := by
        rw [integral_const_mul]
        have hpm : (∫ y : ℝ × ℝ, Real.exp (-(a * y.1 ^ 2)) * Real.exp (-(a * y.2 ^ 2)) ∂(volume.prod volume)) =
            (∫ x : ℝ, Real.exp (-(a * x ^ 2))) * (∫ x : ℝ, Real.exp (-(a * x ^ 2))) :=
          integral_prod_mul (fun x : ℝ => Real.exp (-(a * x ^ 2))) (fun x : ℝ => Real.exp (-(a * x ^ 2)))
        rw [hpm]
        have hg1 : (∫ x : ℝ, Real.exp (-(a * x ^ 2))) = Real.sqrt (Real.pi / a) := by
          simpa [neg_mul] using integral_gaussian a
        rw [hg1, Real.mul_self_sqrt (by positivity)]
        ring
      exact le_trans h2 h3.le
    have hf_ae_le : ∀ᵐ z : Vec3 ∂volume, f z ≤ g_in z + g_out z := by
      filter_upwards [ae_coord_ne_zero] with z ⟨hz0, hz1, hz2⟩
      have hnz : 0 < norm3 z := norm3_pos_of_ne_zero' fun hz => hz0 (by simp [hz])
      have hρ_pos : 0 < Real.sqrt ((z 1) ^ 2 + (z 2) ^ 2) :=
        Real.sqrt_pos.mpr (by positivity)
      set ρ := Real.sqrt ((z 1) ^ 2 + (z 2) ^ 2)
      have hρ_sq : ρ ^ 2 = (z 1) ^ 2 + (z 2) ^ 2 := Real.sq_sqrt (by positivity)
      have hnsq : normSq3 z = (z 0) ^ 2 + ρ ^ 2 := by
        rw [hρ_sq]; simp [normSq3, dot3, Fin.sum_univ_three]; ring
      have hgin_nn : 0 ≤ g_in z := by
        dsimp only [g_in]; split_ifs
        · exact le_rfl
        · positivity
      have hgout_nn : 0 ≤ g_out z := by dsimp only [g_out]; positivity
      by_cases hle : |z 0| ≤ ρ
      · have hle_g : f z ≤ g_in z := by
          have hz_ne : z ≠ 0 := fun hz => hz0 (by simp [hz])
          have hρ_ne : ρ ≠ 0 := hρ_pos.ne'
          simp only [f, hz_ne, ↓reduceIte, g_in, ρ, hρ_ne]
          have hnz_ge : ρ ≤ norm3 z := by
            rw [← Real.sqrt_sq hρ_pos.le]; apply Real.sqrt_le_sqrt; rw [hnsq]
            linarith [sq_nonneg (z 0)]
          have hnz_sq_le : (norm3 z) ^ 2 ≤ 2 * ρ ^ 2 := by
            rw [norm3_sq', hnsq]
            have h0sq : (z 0) ^ 2 ≤ ρ ^ 2 := by nlinarith [sq_abs (z 0), abs_nonneg (z 0)]
            linarith
          have hinv_le : (norm3 z)⁻¹ ≤ ρ⁻¹ := inv_anti₀ hρ_pos hnz_ge
          have hexp_le : Real.exp (-(a * (normSq3 z + (norm3 v * (z 0 / norm3 z)) ^ 2))) ≤
              Real.exp (-(a * ρ ^ 2)) * Real.exp (-(a * (norm3 v) ^ 2 / (2 * ρ ^ 2) * (z 0) ^ 2)) := by
            rw [← Real.exp_add]
            apply Real.exp_le_exp.mpr
            have h1 : ρ ^ 2 ≤ normSq3 z := by rw [hnsq]; linarith [sq_nonneg (z 0)]
            have h2 : (z 0) ^ 2 / (2 * ρ ^ 2) ≤ (z 0 / norm3 z) ^ 2 := by
              rw [div_pow]
              exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hnz 2) hnz_sq_le
            have h3 : (norm3 v) ^ 2 * ((z 0) ^ 2 / (2 * ρ ^ 2)) ≤ (norm3 v * (z 0 / norm3 z)) ^ 2 := by
              rw [mul_pow]; exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
            have h4 : a * (norm3 v) ^ 2 / (2 * ρ ^ 2) * (z 0) ^ 2 =
                a * ((norm3 v) ^ 2 * ((z 0) ^ 2 / (2 * ρ ^ 2))) := by ring
            rw [h4]
            nlinarith
          calc (norm3 z)⁻¹ * Real.exp (-(a * (normSq3 z + (norm3 v * (z 0 / norm3 z)) ^ 2)))
              ≤ ρ⁻¹ * (Real.exp (-(a * ρ ^ 2)) * Real.exp (-(a * (norm3 v) ^ 2 / (2 * ρ ^ 2) * (z 0) ^ 2))) :=
                mul_le_mul hinv_le hexp_le (Real.exp_pos _).le (inv_nonneg.mpr hρ_pos.le)
            _ = ρ⁻¹ * Real.exp (-(a * ρ ^ 2)) * Real.exp (-(a * (norm3 v) ^ 2 / (2 * ρ ^ 2) * (z 0) ^ 2)) := by ring
        linarith
      · push Not at hle
        have hle_g : f z ≤ g_out z := by
          have hz_ne : z ≠ 0 := fun hz => hz0 (by simp [hz])
          simp only [f, hz_ne, ↓reduceIte, g_out]
          have hhalf : (1 / 2 : ℝ) ≤ (z 0 / norm3 z) ^ 2 := by
            rw [div_pow, norm3_sq', hnsq, le_div_iff₀ (by positivity)]
            nlinarith [sq_abs (z 0)]
          have hexp_le : Real.exp (-(a * (normSq3 z + (norm3 v * (z 0 / norm3 z)) ^ 2))) ≤
              Real.exp (-(a / 2 * (norm3 v) ^ 2)) * Real.exp (-(a * normSq3 z)) := by
            rw [← Real.exp_add]
            apply Real.exp_le_exp.mpr
            rw [mul_pow]
            have hmul : (1 / 2 : ℝ) * (norm3 v) ^ 2 ≤ (norm3 v) ^ 2 * (z 0 / norm3 z) ^ 2 := by
              nlinarith [sq_nonneg (norm3 v)]
            nlinarith
          calc (norm3 z)⁻¹ * Real.exp (-(a * (normSq3 z + (norm3 v * (z 0 / norm3 z)) ^ 2)))
              ≤ (norm3 z)⁻¹ * (Real.exp (-(a / 2 * (norm3 v) ^ 2)) * Real.exp (-(a * normSq3 z))) :=
                mul_le_mul_of_nonneg_left hexp_le (inv_nonneg.mpr hnz.le)
            _ = Real.exp (-(a / 2 * (norm3 v) ^ 2)) * ((norm3 z)⁻¹ * Real.exp (-(a * normSq3 z))) := by ring
        linarith
    have hexp_decay : Real.exp (-(a / 2 * (norm3 v) ^ 2)) ≤ (Real.sqrt (a / 2))⁻¹ / norm3 v := by
      set u : ℝ := Real.sqrt (a / 2) * norm3 v
      have hu_pos : 0 < u := by positivity
      have hu_sq : u ^ 2 = a / 2 * (norm3 v) ^ 2 := by
        dsimp only [u]; rw [mul_pow, Real.sq_sqrt (by positivity)]
      have h1 : u ≤ Real.exp (u ^ 2) := by
        have h2 := Real.add_one_le_exp (u ^ 2)
        nlinarith [sq_nonneg (u - 1)]
      have h3 : Real.exp (-(u ^ 2)) ≤ u⁻¹ := by
        rw [Real.exp_neg]; exact inv_anti₀ hu_pos h1
      rw [hu_sq] at h3
      have h4 : u⁻¹ = (Real.sqrt (a / 2))⁻¹ / norm3 v := by
        dsimp only [u]; rw [mul_inv, ← div_eq_mul_inv]
      rw [h4] at h3; exact h3
    have htotal : (∫ z : Vec3, f z) ≤
        ((Real.pi / a) * Real.sqrt (2 * Real.pi / a) + (Real.sqrt (a / 2))⁻¹ * I1) / norm3 v := by
      have hsum : (∫ z : Vec3, f z) ≤ (∫ z : Vec3, g_in z) + (∫ z : Vec3, g_out z) := by
        calc (∫ z : Vec3, f z)
            ≤ ∫ z : Vec3, (g_in z + g_out z) :=
              integral_mono_ae hf_int (hg_in_int.add hg_out_int) hf_ae_le
          _ = (∫ z : Vec3, g_in z) + (∫ z : Vec3, g_out z) := integral_add hg_in_int hg_out_int
      have hgo : (∫ z : Vec3, g_out z) ≤ (Real.sqrt (a / 2))⁻¹ * I1 / norm3 v := by
        rw [hg_out_val]
        calc Real.exp (-(a / 2 * (norm3 v) ^ 2)) * I1
            ≤ ((Real.sqrt (a / 2))⁻¹ / norm3 v) * I1 := mul_le_mul_of_nonneg_right hexp_decay hI1_nn
          _ = (Real.sqrt (a / 2))⁻¹ * I1 / norm3 v := by ring
      linarith [add_div ((Real.pi / a) * Real.sqrt (2 * Real.pi / a)) ((Real.sqrt (a / 2))⁻¹ * I1) (norm3 v)]
    have hfinal : ((Real.pi / a) * Real.sqrt (2 * Real.pi / a) + (Real.sqrt (a / 2))⁻¹ * I1) / norm3 v ≤
        C_a / weightM v := by
      rw [div_le_div_iff₀ hnv hw_pos]
      have hnn : 0 ≤ (Real.pi / a) * Real.sqrt (2 * Real.pi / a) + (Real.sqrt (a / 2))⁻¹ * I1 := by
        positivity
      calc ((Real.pi / a) * Real.sqrt (2 * Real.pi / a) + (Real.sqrt (a / 2))⁻¹ * I1) * weightM v
          ≤ ((Real.pi / a) * Real.sqrt (2 * Real.pi / a) + (Real.sqrt (a / 2))⁻¹ * I1) * (Real.sqrt 2 * norm3 v) :=
            mul_le_mul_of_nonneg_left hw_le hnn
        _ ≤ C_a * norm3 v := by
            dsimp only [C_a]
            nlinarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num), hnv]
    exact le_trans htotal hfinal

/-- `(1 + |v|²)^{k/2} exp(-c |v|²)` is integrable on `ℝ³` for `c > 0`. -/
private lemma integrable_weightM_pow_exp (c : ℝ) (hc : 0 < c) (k : ℕ) :
    Integrable (fun v : Vec3 => (weightM v) ^ k * Real.exp (-(c * normSq3 v))) := by
  obtain ⟨C_p, _, hPoly⟩ := one_add_pow_le_const_mul_exp k (c / 2) (by positivity)
  have h1d : Integrable (fun x : ℝ => Real.exp (-((c / 2) * x ^ 2))) := by
    simpa [neg_mul] using integrable_exp_neg_mul_sq (show 0 < c / 2 by positivity)
  have hprod : Integrable (fun q : ℝ × (ℝ × ℝ) =>
      Real.exp (-((c / 2) * q.1 ^ 2)) *
      (Real.exp (-((c / 2) * q.2.1 ^ 2)) * Real.exp (-((c / 2) * q.2.2 ^ 2))))
      (volume.prod (volume.prod volume)) :=
    h1d.mul_prod (h1d.mul_prod h1d)
  have h3d : Integrable (fun v : Vec3 => Real.exp (-((c / 2) * normSq3 v))) := by
    have hcomp := (vec3EquivA_mp.integrable_comp_emb vec3EquivA.measurableEmbedding).mpr hprod
    refine hcomp.congr (.of_forall fun v => ?_)
    simp only [Function.comp_apply, vec3EquivA_apply, normSq3, dot3, Fin.sum_univ_three, ← Real.exp_add]
    congr 1; ring
  refine (h3d.const_mul C_p).mono' ?_ (.of_forall fun v => ?_)
  · have hm : Measurable (fun v : Vec3 => normSq3 v) := by unfold normSq3 dot3; fun_prop
    exact (((measurable_const.add hm).sqrt.pow_const k).mul
      (Real.measurable_exp.comp (measurable_const.mul hm).neg)).aestronglyMeasurable
  · have hnn : 0 ≤ (weightM v) ^ k * Real.exp (-(c * normSq3 v)) :=
      mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) k) (Real.exp_pos _).le
    rw [Real.norm_of_nonneg hnn]
    have hw_le : weightM v ≤ 1 + normSq3 v := by
      unfold weightM
      have h1 : 1 ≤ 1 + normSq3 v := by linarith [normSq3_nonneg' v]
      have h2 : Real.sqrt (1 + normSq3 v) ≤ 1 + normSq3 v := by
        calc Real.sqrt (1 + normSq3 v) ≤ Real.sqrt ((1 + normSq3 v) ^ 2) :=
              Real.sqrt_le_sqrt (by nlinarith)
          _ = 1 + normSq3 v := Real.sqrt_sq (by linarith)
      exact h2
    have hpow : (weightM v) ^ k ≤ C_p * Real.exp ((c / 2) * normSq3 v) :=
      le_trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) hw_le k) (hPoly (normSq3 v) (normSq3_nonneg' v))
    calc (weightM v) ^ k * Real.exp (-(c * normSq3 v))
        ≤ C_p * Real.exp ((c / 2) * normSq3 v) * Real.exp (-(c * normSq3 v)) :=
          mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
      _ = C_p * Real.exp (-((c / 2) * normSq3 v)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma carleman_kernel_symm (b' : ℝ) (v w : Vec3) :
    carlemanKernel b' w v = carlemanKernel (2 - b') v w := by
  unfold carlemanKernel
  by_cases hvw : v = w
  · subst hvw; simp
  · have hwv : w ≠ v := Ne.symm hvw
    simp only [hvw, hwv, ↓reduceIte]
    have hr : norm3 (sub3 w v) = norm3 (sub3 v w) := norm3_sub_comm' w v
    have hn : smul3 (norm3 (sub3 w v))⁻¹ (sub3 w v) =
        smul3 (-1) (smul3 (norm3 (sub3 v w))⁻¹ (sub3 v w)) := by
      rw [hr]; funext i; simp [smul3, sub3]; ring
    have hdot_sq : ∀ u : Vec3,
        (dot3 u (smul3 (norm3 (sub3 w v))⁻¹ (sub3 w v))) ^ 2 =
        (dot3 u (smul3 (norm3 (sub3 v w))⁻¹ (sub3 v w))) ^ 2 := by
      intro u; rw [hn]
      have : dot3 u (smul3 (-1) (smul3 (norm3 (sub3 v w))⁻¹ (sub3 v w))) =
          -dot3 u (smul3 (norm3 (sub3 v w))⁻¹ (sub3 v w)) := by
        simp [dot3, smul3, Fin.sum_univ_three]
      rw [this, neg_sq]
    rw [hdot_sq w, hdot_sq v, hr]
    have he1 : (b' * (dot3 w (smul3 (norm3 (sub3 v w))⁻¹ (sub3 v w))) ^ 2 +
        (2 - b') * (dot3 v (smul3 (norm3 (sub3 v w))⁻¹ (sub3 v w))) ^ 2) / 4 =
        ((2 - b') * (dot3 v (smul3 (norm3 (sub3 v w))⁻¹ (sub3 v w))) ^ 2 +
        (2 - (2 - b')) * (dot3 w (smul3 (norm3 (sub3 v w))⁻¹ (sub3 v w))) ^ 2) / 4 := by ring
    have he2 : 1 - (2 - b') / 2 = b' / 2 := by ring
    have he3 : (2 - b') / 2 = 1 - b' / 2 := by ring
    rw [he1, he2, he3]; ring

private lemma carleman_kernel_pointwise_bound (b' : ℝ) (hb'0 : 0 < b') (hb'2 : b' < 2) :
    ∃ a' C1 C2 : ℝ, 0 < a' ∧ 0 < C1 ∧ 0 < C2 ∧
      (∀ v w : Vec3,
        |carlemanKernel b' v w| ≤
          (if v = w then 0 else
            C1 * (norm3 (sub3 v w))⁻¹ *
              Real.exp (-(a' * (normSq3 (sub3 v w) +
                (dot3 v (smul3 (norm3 (sub3 v w))⁻¹ (sub3 v w))) ^ 2)))) +
          C2 * (weightM v * Real.exp (-(b' / 4 * normSq3 v))) *
            (weightM w * Real.exp (-((2 - b') / 4 * normSq3 w)))) := by
  obtain ⟨a', ha', hCoer'⟩ := carleman_exp_coercive' b' hb'0 hb'2
  set cM : ℝ := (2 * Real.pi) ^ (-(3 : ℝ) / 2)
  have hcM_pos : 0 < cM := by dsimp only [cM]; positivity
  refine ⟨a', 2 / Real.sqrt (2 * Real.pi), 2 * Real.pi * cM, ha', by positivity, by positivity, ?_⟩
  intro v w
  unfold carlemanKernel
  by_cases hvw : v = w
  · subst hvw; simp only [↓reduceIte, abs_zero, zero_add]
    exact mul_nonneg (mul_nonneg (by positivity) (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le))
      (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)
  · simp only [hvw, ↓reduceIte]
    set r := norm3 (sub3 v w)
    set n := smul3 r⁻¹ (sub3 v w)
    have hr_pos : 0 < r := norm3_pos_of_ne_zero' (mt (sub3_eq_zero_iff' v w).mp hvw)
    have hwn : dot3 w n = dot3 v n - r := by
      have hsub : dot3 (sub3 v w) n = r := by
        simp only [n, dot3, smul3]
        have hsum : ∑ i : Fin 3, sub3 v w i * (r⁻¹ * sub3 v w i) = r⁻¹ * normSq3 (sub3 v w) := by
          simp only [normSq3, dot3, Fin.sum_univ_three]; ring
        rw [hsum, ← norm3_sq' (sub3 v w)]
        change r⁻¹ * r ^ 2 = r
        field_simp [hr_pos.ne']
      have hlin : dot3 v n - dot3 w n = dot3 (sub3 v w) n := by
        simp only [dot3, sub3, Fin.sum_univ_three]; ring
      linarith
    have hexp1 : Real.exp (-((b' * (dot3 v n) ^ 2 + (2 - b') * (dot3 w n) ^ 2) / 4)) ≤
        Real.exp (-(a' * (normSq3 (sub3 v w) + (dot3 v n) ^ 2))) := by
      apply Real.exp_le_exp.mpr
      rw [hwn, ← norm3_sq' (sub3 v w)]
      linarith [hCoer' (dot3 v n) r]
    have hT1 : |(2 / (Real.sqrt (2 * Real.pi) * r)) *
        Real.exp (-((b' * (dot3 v n) ^ 2 + (2 - b') * (dot3 w n) ^ 2) / 4))| ≤
        (2 / Real.sqrt (2 * Real.pi)) * r⁻¹ *
          Real.exp (-(a' * (normSq3 (sub3 v w) + (dot3 v n) ^ 2))) := by
      have hr_nn : 0 ≤ r := hr_pos.le
      rw [abs_of_nonneg (by positivity)]
      have hrew : 2 / (Real.sqrt (2 * Real.pi) * r) = (2 / Real.sqrt (2 * Real.pi)) * r⁻¹ := by
        field_simp [hr_pos.ne', (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * Real.pi)).ne']
      rw [hrew]
      exact mul_le_mul_of_nonneg_left hexp1 (by positivity)
    have hM_rpow : ∀ (u : Vec3) (p : ℝ),
        (unitMaxwellian u) ^ p = cM ^ p * Real.exp (-(p / 2 * normSq3 u)) := by
      intro u p
      unfold unitMaxwellian
      rw [Real.mul_rpow hcM_pos.le (Real.exp_pos _).le, ← Real.exp_mul]
      congr 2; ring
    have hr_le : r ≤ 2 * weightM v * weightM w := by
      have htri : r ≤ norm3 v + norm3 w := by
        have h1 := norm3_sub_tri' v 0 w
        have h2 : sub3 v 0 = v := by funext i; simp [sub3]
        have h3 : norm3 (sub3 0 w) = norm3 w := by
          unfold norm3 normSq3 dot3 sub3; congr 1; simp [Fin.sum_univ_three]
        rw [h2, h3] at h1; exact h1
      have hv_le : norm3 v ≤ weightM v :=
        Real.sqrt_le_sqrt (by linarith [normSq3_nonneg' v])
      have hw_le : norm3 w ≤ weightM w :=
        Real.sqrt_le_sqrt (by linarith [normSq3_nonneg' w])
      have h1v : 1 ≤ weightM v := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [normSq3_nonneg' v])
      have h1w : 1 ≤ weightM w := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [normSq3_nonneg' w])
      nlinarith
    have hT2 : |Real.pi * r * (unitMaxwellian v) ^ (b' / 2) * (unitMaxwellian w) ^ (1 - b' / 2)| ≤
        2 * Real.pi * cM * (weightM v * Real.exp (-(b' / 4 * normSq3 v))) *
          (weightM w * Real.exp (-((2 - b') / 4 * normSq3 w))) := by
      rw [abs_of_nonneg (by
        have : 0 ≤ unitMaxwellian v := by unfold unitMaxwellian; positivity
        have : 0 ≤ unitMaxwellian w := by unfold unitMaxwellian; positivity
        positivity)]
      rw [hM_rpow v (b' / 2), hM_rpow w (1 - b' / 2)]
      have hcM_mul : cM ^ (b' / 2) * cM ^ (1 - b' / 2) = cM := by
        rw [← Real.rpow_add hcM_pos]; norm_num
      have he1 : b' / 2 / 2 = b' / 4 := by ring
      have he2 : (1 - b' / 2) / 2 = (2 - b') / 4 := by ring
      rw [he1, he2]
      have hrew : Real.pi * r * (cM ^ (b' / 2) * Real.exp (-(b' / 4 * normSq3 v))) *
          (cM ^ (1 - b' / 2) * Real.exp (-((2 - b') / 4 * normSq3 w))) =
          Real.pi * cM * r * Real.exp (-(b' / 4 * normSq3 v)) *
            Real.exp (-((2 - b') / 4 * normSq3 w)) := by
        calc _ = Real.pi * (cM ^ (b' / 2) * cM ^ (1 - b' / 2)) * r *
            Real.exp (-(b' / 4 * normSq3 v)) * Real.exp (-((2 - b') / 4 * normSq3 w)) := by ring
          _ = _ := by rw [hcM_mul]
      rw [hrew]
      have hstep : Real.pi * cM * r ≤ Real.pi * cM * (2 * weightM v * weightM w) :=
        mul_le_mul_of_nonneg_left hr_le (by positivity)
      have hexp_nn : 0 ≤ Real.exp (-(b' / 4 * normSq3 v)) * Real.exp (-((2 - b') / 4 * normSq3 w)) := by
        positivity
      nlinarith [mul_le_mul_of_nonneg_right hstep hexp_nn]
    exact le_trans (abs_sub _ _) (add_le_add hT1 hT2)

private lemma carleman_kernel_meas (b' : ℝ) :
    Measurable (fun p : Vec3 × Vec3 => carlemanKernel b' p.1 p.2) := by
  unfold carlemanKernel
  have hdiag : MeasurableSet {p : Vec3 × Vec3 | p.1 = p.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  refine Measurable.ite hdiag measurable_const ?_
  have hsub : Measurable (fun p : Vec3 × Vec3 => sub3 p.1 p.2) :=
    Measurable.of_eval fun i => ((measurable_pi_apply i).comp measurable_fst).sub
      ((measurable_pi_apply i).comp measurable_snd)
  have hnorm : Measurable (fun v : Vec3 => norm3 v) := by unfold norm3 normSq3 dot3; fun_prop
  have hr : Measurable (fun p : Vec3 × Vec3 => norm3 (sub3 p.1 p.2)) := hnorm.comp hsub
  have hn : Measurable (fun p : Vec3 × Vec3 => smul3 (norm3 (sub3 p.1 p.2))⁻¹ (sub3 p.1 p.2)) :=
    Measurable.of_eval fun i => hr.inv.mul ((measurable_pi_apply i).comp hsub)
  have hdot : Measurable (fun q : Vec3 × Vec3 => dot3 q.1 q.2) := by
    unfold dot3; refine Finset.measurable_sum _ fun i _ => ?_
    exact ((measurable_pi_apply i).comp measurable_fst).mul ((measurable_pi_apply i).comp measurable_snd)
  have hM : Measurable (fun v : Vec3 => unitMaxwellian v) := by
    unfold unitMaxwellian normSq3 dot3; fun_prop
  have ht1 : Measurable (fun p : Vec3 × Vec3 =>
      (2 / (Real.sqrt (2 * Real.pi) * norm3 (sub3 p.1 p.2))) *
        Real.exp (-((b' * (dot3 p.1 (smul3 (norm3 (sub3 p.1 p.2))⁻¹ (sub3 p.1 p.2))) ^ 2 +
          (2 - b') * (dot3 p.2 (smul3 (norm3 (sub3 p.1 p.2))⁻¹ (sub3 p.1 p.2))) ^ 2) / 4))) := by
    refine (measurable_const.div (measurable_const.mul hr)).mul ?_
    refine Real.measurable_exp.comp ?_
    exact (((measurable_const.mul ((hdot.comp (measurable_fst.prodMk hn)).pow_const 2)).add
      (measurable_const.mul ((hdot.comp (measurable_snd.prodMk hn)).pow_const 2))).div_const 4).neg
  have ht2 : Measurable (fun p : Vec3 × Vec3 =>
      Real.pi * norm3 (sub3 p.1 p.2) * (unitMaxwellian p.1) ^ (b' / 2) *
        (unitMaxwellian p.2) ^ (1 - b' / 2)) :=
    ((measurable_const.mul hr).mul ((hM.comp measurable_fst).pow_const _)).mul
      ((hM.comp measurable_snd).pow_const _)
  exact ht1.sub ht2

private lemma carleman_row_schur (b' : ℝ) (hb'0 : 0 < b') (hb'2 : b' < 2) :
    ∃ C_b : ℝ, 0 < C_b ∧ ∀ v : Vec3,
      Integrable (fun w : Vec3 => |carlemanKernel b' v w|) ∧
      (∫ w : Vec3, |carlemanKernel b' v w|) ≤ C_b / weightM v := by
  obtain ⟨a', C1, C2, ha', hC1, hC2, hKB⟩ := carleman_kernel_pointwise_bound b' hb'0 hb'2
  obtain ⟨C_ang, hCang_pos, hAng⟩ := carleman_singular_angular_bound a' ha'
  have hM2_int : Integrable (fun w : Vec3 => weightM w * Real.exp (-((2 - b') / 4 * normSq3 w))) := by
    simpa using integrable_weightM_pow_exp ((2 - b') / 4) (by linarith) 1
  set I2 : ℝ := ∫ w : Vec3, weightM w * Real.exp (-((2 - b') / 4 * normSq3 w))
  have hI2_nn : 0 ≤ I2 := integral_nonneg fun w => mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
  obtain ⟨C_v2, hCv2_pos, hCv2⟩ := one_add_pow_le_const_mul_exp 1 (b' / 4) (by positivity)
  have hMv_decay : ∀ v : Vec3,
      weightM v * Real.exp (-(b' / 4 * normSq3 v)) ≤ C_v2 / weightM v := by
    intro v
    have hw_pos : 0 < weightM v := Real.sqrt_pos.mpr (by linarith [normSq3_nonneg' v])
    rw [le_div_iff₀ hw_pos]
    have hsq : weightM v * weightM v = 1 + normSq3 v := Real.mul_self_sqrt (by linarith [normSq3_nonneg' v])
    have h1 := hCv2 (normSq3 v) (normSq3_nonneg' v)
    simp only [pow_one] at h1
    have hrew : weightM v * Real.exp (-(b' / 4 * normSq3 v)) * weightM v =
        (1 + normSq3 v) * Real.exp (-(b' / 4 * normSq3 v)) := by
      calc _ = (weightM v * weightM v) * Real.exp (-(b' / 4 * normSq3 v)) := by ring
        _ = (1 + normSq3 v) * Real.exp (-(b' / 4 * normSq3 v)) := by rw [hsq]
    calc weightM v * Real.exp (-(b' / 4 * normSq3 v)) * weightM v
        = (1 + normSq3 v) * Real.exp (-(b' / 4 * normSq3 v)) := hrew
      _ ≤ C_v2 * Real.exp (b' / 4 * normSq3 v) * Real.exp (-(b' / 4 * normSq3 v)) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = C_v2 := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  refine ⟨C1 * C_ang + C2 * C_v2 * I2, by positivity, fun v => ?_⟩
  set T1 : Vec3 → ℝ := fun w =>
    if v = w then 0 else
      C1 * (norm3 (sub3 v w))⁻¹ *
        Real.exp (-(a' * (normSq3 (sub3 v w) +
          (dot3 v (smul3 (norm3 (sub3 v w))⁻¹ (sub3 v w))) ^ 2)))
  have hT1_int_and_le : Integrable T1 ∧ (∫ w : Vec3, T1 w) ≤ C1 * C_ang / weightM v := by
    obtain ⟨hf_int, hf_le⟩ := hAng v
    set f : Vec3 → ℝ := fun z =>
      if z = 0 then 0 else
        (norm3 z)⁻¹ * Real.exp (-(a' * (normSq3 z + (norm3 v * (z 0 / norm3 z)) ^ 2)))
    by_cases hv0 : v = 0
    · have hmp : MeasurePreserving (fun w : Vec3 => -w) volume volume :=
        Measure.measurePreserving_neg volume
      have hEq : T1 = fun w : Vec3 => C1 * f (-w) := by
        funext w
        subst hv0
        by_cases hw0 : w = 0
        · subst hw0; simp [T1, f]
        · have h0w : (0 : Vec3) ≠ w := Ne.symm hw0
          have hnw : (-w : Vec3) ≠ 0 := neg_ne_zero.mpr hw0
          simp only [T1, f, h0w, hnw, ↓reduceIte]
          have hsub : sub3 0 w = -w := by funext i; simp [sub3]
          rw [hsub]
          have hdot0 : dot3 0 (smul3 (norm3 (-w))⁻¹ (-w)) = 0 := by simp [dot3]
          have hn0 : norm3 0 = 0 := by simp [norm3, normSq3, dot3]
          rw [hdot0, hn0]; ring_nf
      rw [hEq]
      have hcomp : Integrable (fun w : Vec3 => C1 * f (-w)) :=
        (hmp.integrable_comp_emb (Homeomorph.neg Vec3).measurableEmbedding).mpr (hf_int.const_mul C1)
      refine ⟨hcomp, ?_⟩
      rw [hmp.integral_comp (Homeomorph.neg Vec3).measurableEmbedding (fun z => C1 * f z),
        integral_const_mul]
      calc C1 * ∫ z, f z ≤ C1 * (C_ang / weightM v) := mul_le_mul_of_nonneg_left hf_le hC1.le
        _ = C1 * C_ang / weightM v := by ring
    · set R := orthMatrixFor v
      have hR_orth : IsOrthogonal3 R := orthMatrixFor_isOrthogonal v hv0
      let φ : Vec3 → Vec3 := fun z => v - applyMat3 R z
      have hmpR : MeasurePreserving (applyMat3 R) volume volume :=
        measurePreserving_applyMat3_of_isOrthogonal R hR_orth
      have hmp_φ : MeasurePreserving φ volume volume := by
        have hcomp : φ = (fun z => v + z) ∘ (fun z => -z) ∘ applyMat3 R := by
          funext z; simp [φ, sub_eq_add_neg]
        rw [hcomp]
        exact (measurePreserving_add_left volume v).comp ((Measure.measurePreserving_neg volume).comp hmpR)
      have hR_inj : Function.Injective (applyMat3 R) := by
        intro x y hxy
        have hsub0 : applyMat3 R (sub3 x y) = 0 := by
          funext i
          have := congrFun hxy i
          simp only [applyMat3, sub3, Pi.zero_apply] at this ⊢
          have : ∑ j : Fin 3, R i j * (x j - y j) =
              (∑ j : Fin 3, R i j * x j) - (∑ j : Fin 3, R i j * y j) := by
            rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
          linarith
        have hnsq : normSq3 (sub3 x y) = 0 := by
          have h := hR_orth (sub3 x y) (sub3 x y)
          rw [hsub0] at h; simpa [normSq3, dot3] using h.symm
        have h0 : sub3 x y = 0 := (norm3_eq_zero_iff' _).mp (by rw [norm3, hnsq, Real.sqrt_zero])
        exact (sub3_eq_zero_iff' x y).mp h0
      let L : Vec3 →ₗ[ℝ] Vec3 :=
        { toFun := applyMat3 R
          map_add' := fun x y => by
            funext i; simp only [applyMat3, Pi.add_apply, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ => by ring
          map_smul' := fun c x => by
            funext i; simp only [applyMat3, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
              Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring }
      have hL_bij : Function.Bijective L := ⟨hR_inj, LinearMap.surjective_of_injective hR_inj⟩
      let eφ : Vec3 ≃ₜ Vec3 :=
        ((LinearEquiv.ofBijective L hL_bij).toContinuousLinearEquiv.toHomeomorph).trans
          ((Homeomorph.neg Vec3).trans (Homeomorph.addLeft v))
      have heφ_apply : ∀ z : Vec3, eφ z = φ z := fun z => by simp [eφ, φ, L, sub_eq_add_neg]
      have hmp_eφ : MeasurePreserving eφ volume volume := by
        have : (eφ : Vec3 → Vec3) = φ := funext heφ_apply
        rwa [this]
      have hT1_comp : (fun z : Vec3 => T1 (eφ z)) = fun z : Vec3 => C1 * f z := by
        funext z
        rw [heφ_apply]
        have hsub_eq : sub3 v (φ z) = applyMat3 R z := by funext i; simp [sub3, φ]
        by_cases hz0 : z = 0
        · subst hz0
          have hφ0 : φ 0 = v := by funext i; simp [φ, applyMat3]
          simp [T1, f, hφ0]
        · have hv_ne : v ≠ φ z := by
            intro heq
            have : applyMat3 R z = 0 := by rw [← hsub_eq, ← heq]; funext i; simp [sub3]
            have : applyMat3 R z = applyMat3 R 0 := by rw [this]; funext i; simp [applyMat3]
            exact hz0 (hR_inj this)
          simp only [T1, f, hv_ne, hz0, ↓reduceIte, hsub_eq]
          have hnsq_eq : normSq3 (applyMat3 R z) = normSq3 z := hR_orth z z
          have hnorm_eq : norm3 (applyMat3 R z) = norm3 z := by unfold norm3; rw [hnsq_eq]
          rw [hnsq_eq, hnorm_eq]
          have hdot_eq : dot3 v (smul3 (norm3 z)⁻¹ (applyMat3 R z)) = norm3 v * (z 0 / norm3 z) := by
            have h1 : dot3 v (smul3 (norm3 z)⁻¹ (applyMat3 R z)) =
                (norm3 z)⁻¹ * dot3 v (applyMat3 R z) := by
              simp [dot3, smul3, Fin.sum_univ_three]; ring
            rw [h1, orthMatrixFor_dot_v v hv0 z]; ring
          rw [hdot_eq]; ring
      have hIntT1 : Integrable T1 := by
        rw [← hmp_eφ.integrable_comp_emb eφ.measurableEmbedding]
        change Integrable (fun z => T1 (eφ z))
        rw [hT1_comp]; exact hf_int.const_mul C1
      refine ⟨hIntT1, ?_⟩
      have hVal : (∫ w : Vec3, T1 w) = ∫ z : Vec3, T1 (eφ z) :=
        (hmp_eφ.integral_comp eφ.measurableEmbedding T1).symm
      rw [hVal, hT1_comp, integral_const_mul]
      calc C1 * ∫ z, f z ≤ C1 * (C_ang / weightM v) := mul_le_mul_of_nonneg_left hf_le hC1.le
        _ = C1 * C_ang / weightM v := by ring
  set T2 : Vec3 → ℝ := fun w =>
    C2 * (weightM v * Real.exp (-(b' / 4 * normSq3 v))) *
      (weightM w * Real.exp (-((2 - b') / 4 * normSq3 w)))
  have hT2_int : Integrable T2 := hM2_int.const_mul _
  have hT2_le : (∫ w : Vec3, T2 w) ≤ C2 * C_v2 * I2 / weightM v := by
    rw [integral_const_mul]
    calc C2 * (weightM v * Real.exp (-(b' / 4 * normSq3 v))) * I2
        ≤ C2 * (C_v2 / weightM v) * I2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hMv_decay v) hC2.le) hI2_nn
      _ = C2 * C_v2 * I2 / weightM v := by ring
  have hK_meas_w : Measurable (fun w : Vec3 => |carlemanKernel b' v w|) :=
    ((carleman_kernel_meas b').comp (measurable_const (a := v) |>.prodMk measurable_id)).norm
  have hK_int : Integrable (fun w : Vec3 => |carlemanKernel b' v w|) :=
    (hT1_int_and_le.1.add hT2_int).mono' hK_meas_w.aestronglyMeasurable (.of_forall fun w => by
      rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hKB v w)
  refine ⟨hK_int, ?_⟩
  calc (∫ w : Vec3, |carlemanKernel b' v w|)
      ≤ ∫ w : Vec3, (T1 w + T2 w) := integral_mono hK_int (hT1_int_and_le.1.add hT2_int) (hKB v)
    _ = (∫ w : Vec3, T1 w) + (∫ w : Vec3, T2 w) := integral_add hT1_int_and_le.1 hT2_int
    _ ≤ C1 * C_ang / weightM v + C2 * C_v2 * I2 / weightM v := add_le_add hT1_int_and_le.2 hT2_le
    _ = (C1 * C_ang + C2 * C_v2 * I2) / weightM v := by ring

private lemma carleman_row_tail (b' : ℝ) (hb'0 : 0 < b') (hb'2 : b' < 2) :
    ∃ C_tail : ℝ, 0 < C_tail ∧ ∀ R : ℝ, 1 ≤ R → ∀ v : Vec3,
      Integrable (fun w : Vec3 => |carlemanKernelTail b' R v w|) ∧
      (∫ w : Vec3, |carlemanKernelTail b' R v w|) ≤ C_tail / Real.sqrt (1 + R ^ 2) := by
  obtain ⟨C_b, hCb_pos, hSchur⟩ := carleman_row_schur b' hb'0 hb'2
  obtain ⟨a', C1, C2, ha', hC1, hC2, hKB⟩ := carleman_kernel_pointwise_bound b' hb'0 hb'2
  obtain ⟨C_v2, hCv2_pos, hCv2⟩ := one_add_pow_le_const_mul_exp 1 (b' / 4) (by positivity)
  have hMv_le : ∀ v : Vec3, weightM v * Real.exp (-(b' / 4 * normSq3 v)) ≤ C_v2 := by
    intro v
    have h1 := hCv2 (normSq3 v) (normSq3_nonneg' v)
    simp only [pow_one] at h1
    have hw_le : weightM v ≤ 1 + normSq3 v := by
      unfold weightM
      calc Real.sqrt (1 + normSq3 v) ≤ Real.sqrt ((1 + normSq3 v) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith [normSq3_nonneg' v])
        _ = 1 + normSq3 v := Real.sqrt_sq (by linarith [normSq3_nonneg' v])
    calc weightM v * Real.exp (-(b' / 4 * normSq3 v))
        ≤ (1 + normSq3 v) * Real.exp (-(b' / 4 * normSq3 v)) :=
          mul_le_mul_of_nonneg_right hw_le (Real.exp_pos _).le
      _ ≤ C_v2 * Real.exp (b' / 4 * normSq3 v) * Real.exp (-(b' / 4 * normSq3 v)) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = C_v2 := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hI1_half_int : Integrable (fun z : Vec3 => (norm3 z)⁻¹ * Real.exp (-((a' / 2) * normSq3 z))) := by
    have h := integrable_norm3_inv_pow_exp (a' / 2) (by positivity) 1 (by norm_num) (by norm_num)
    refine h.congr (.of_forall fun z => ?_); dsimp only; rw [Real.rpow_neg_one]
  set I1h : ℝ := ∫ z : Vec3, (norm3 z)⁻¹ * Real.exp (-((a' / 2) * normSq3 z))
  have hI1h_nn : 0 ≤ I1h := integral_nonneg fun z =>
    mul_nonneg (inv_nonneg.mpr (norm3_nonneg' z)) (Real.exp_pos _).le
  have hM2h_int : Integrable (fun w : Vec3 => weightM w * Real.exp (-((2 - b') / 8 * normSq3 w))) := by
    simpa using integrable_weightM_pow_exp ((2 - b') / 8) (by linarith) 1
  set I2h : ℝ := ∫ w : Vec3, weightM w * Real.exp (-((2 - b') / 8 * normSq3 w))
  have hI2h_nn : 0 ≤ I2h := integral_nonneg fun w => mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
  obtain ⟨C_e1, hCe1_pos, hCe1⟩ := one_add_pow_le_const_mul_exp 1 (a' / 8) (by positivity)
  obtain ⟨C_e2, hCe2_pos, hCe2⟩ := one_add_pow_le_const_mul_exp 1 ((2 - b') / 8) (by linarith)
  set C_tail : ℝ := 2 * C_b + C1 * I1h * C_e1 + C2 * C_v2 * I2h * C_e2
  have hCtail_pos : 0 < C_tail := by dsimp only [C_tail]; positivity
  refine ⟨C_tail, hCtail_pos, fun R hR1 v => ?_⟩
  have hTail_le_K : ∀ w : Vec3, |carlemanKernelTail b' R v w| ≤ |carlemanKernel b' v w| := by
    intro w; unfold carlemanKernelTail carlemanKernelTrunc; split_ifs <;> simp
  have hTail_meas : Measurable (fun w : Vec3 => |carlemanKernelTail b' R v w|) := by
    unfold carlemanKernelTail carlemanKernelTrunc
    have hK_m : Measurable (fun w : Vec3 => carlemanKernel b' v w) :=
      (carleman_kernel_meas b').comp ((measurable_const (a := v)).prodMk measurable_id)
    have hnm : Measurable (fun w : Vec3 => norm3 w) := by unfold norm3 normSq3 dot3; fun_prop
    have hs : MeasurableSet {w : Vec3 | norm3 v ≤ R ∧ norm3 w ≤ R} :=
      (measurableSet_le (measurable_const (a := norm3 v)) (measurable_const (a := R))).inter
        (measurableSet_le hnm measurable_const)
    exact (hK_m.sub (Measurable.ite hs hK_m measurable_const)).norm
  have hTail_int : Integrable (fun w : Vec3 => |carlemanKernelTail b' R v w|) :=
    (hSchur v).1.mono' hTail_meas.aestronglyMeasurable (.of_forall fun w => by
      rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hTail_le_K w)
  refine ⟨hTail_int, ?_⟩
  have hRpos : 0 < Real.sqrt (1 + R ^ 2) := Real.sqrt_pos.mpr (by positivity)
  by_cases hvR : R / 2 ≤ norm3 v
  · have hw_ge : Real.sqrt (1 + R ^ 2) / 2 ≤ weightM v := by
      have hsq : (1 + R ^ 2) / 4 ≤ 1 + normSq3 v := by rw [← norm3_sq' v]; nlinarith [norm3_nonneg' v]
      calc Real.sqrt (1 + R ^ 2) / 2 = Real.sqrt ((1 + R ^ 2) / 4) := by
            rw [Real.sqrt_div (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        _ ≤ Real.sqrt (1 + normSq3 v) := Real.sqrt_le_sqrt hsq
    have h1 : (∫ w, |carlemanKernelTail b' R v w|) ≤ C_b / weightM v :=
      le_trans (integral_mono hTail_int (hSchur v).1 hTail_le_K) (hSchur v).2
    have h2 : C_b / weightM v ≤ 2 * C_b / Real.sqrt (1 + R ^ 2) := by
      have hw_pos : 0 < weightM v := Real.sqrt_pos.mpr (by linarith [normSq3_nonneg' v])
      rw [div_le_div_iff₀ hw_pos hRpos]; nlinarith
    have h3 : 2 * C_b / Real.sqrt (1 + R ^ 2) ≤ C_tail / Real.sqrt (1 + R ^ 2) := by
      apply div_le_div_of_nonneg_right _ hRpos.le
      dsimp only [C_tail]; linarith [show 0 ≤ C1 * I1h * C_e1 + C2 * C_v2 * I2h * C_e2 by positivity]
    exact le_trans h1 (le_trans h2 h3)
  · push Not at hvR
    have hsqR : Real.sqrt (1 + R ^ 2) ≤ 1 + R ^ 2 := by
      calc Real.sqrt (1 + R ^ 2) ≤ Real.sqrt ((1 + R ^ 2) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = 1 + R ^ 2 := Real.sqrt_sq (by positivity)
    have hexp1_R : Real.exp (-(a' / 8 * R ^ 2)) ≤ C_e1 / Real.sqrt (1 + R ^ 2) := by
      have h1 := hCe1 (R ^ 2) (sq_nonneg R); simp only [pow_one] at h1
      rw [le_div_iff₀ hRpos]
      calc Real.exp (-(a' / 8 * R ^ 2)) * Real.sqrt (1 + R ^ 2)
          ≤ Real.exp (-(a' / 8 * R ^ 2)) * (1 + R ^ 2) := mul_le_mul_of_nonneg_left hsqR (Real.exp_pos _).le
        _ ≤ Real.exp (-(a' / 8 * R ^ 2)) * (C_e1 * Real.exp (a' / 8 * R ^ 2)) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = C_e1 := by rw [mul_comm, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    have hexp2_R : Real.exp (-((2 - b') / 8 * R ^ 2)) ≤ C_e2 / Real.sqrt (1 + R ^ 2) := by
      have h1 := hCe2 (R ^ 2) (sq_nonneg R); simp only [pow_one] at h1
      rw [le_div_iff₀ hRpos]
      calc Real.exp (-((2 - b') / 8 * R ^ 2)) * Real.sqrt (1 + R ^ 2)
          ≤ Real.exp (-((2 - b') / 8 * R ^ 2)) * (1 + R ^ 2) := mul_le_mul_of_nonneg_left hsqR (Real.exp_pos _).le
        _ ≤ Real.exp (-((2 - b') / 8 * R ^ 2)) * (C_e2 * Real.exp ((2 - b') / 8 * R ^ 2)) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = C_e2 := by rw [mul_comm, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    set G1 : Vec3 → ℝ := fun w =>
      C1 * Real.exp (-(a' / 8 * R ^ 2)) * ((norm3 (sub3 v w))⁻¹ * Real.exp (-((a' / 2) * normSq3 (sub3 v w))))
    set G2 : Vec3 → ℝ := fun w =>
      C2 * C_v2 * Real.exp (-((2 - b') / 8 * R ^ 2)) *
        (weightM w * Real.exp (-((2 - b') / 8 * normSq3 w)))
    let eSub : Vec3 ≃ₜ Vec3 := (Homeomorph.neg Vec3).trans (Homeomorph.addLeft v)
    have heSub_eq : (eSub : Vec3 → Vec3) = fun w => sub3 v w := by
      funext w i; simp [eSub, sub3, sub_eq_add_neg]
    have hmp_eSub : MeasurePreserving eSub volume volume := by
      have h1 : (fun w : Vec3 => sub3 v w) = (fun z => v + z) ∘ (fun w => -w) := by
        funext w i; simp [sub3, sub_eq_add_neg]
      rw [heSub_eq, h1]
      exact (measurePreserving_add_left volume v).comp (Measure.measurePreserving_neg volume)
    have hG1_int : Integrable G1 := by
      have h := (hmp_eSub.integrable_comp_emb eSub.measurableEmbedding).mpr
        (hI1_half_int.const_mul (C1 * Real.exp (-(a' / 8 * R ^ 2))))
      have hfun : ((fun z : Vec3 => C1 * Real.exp (-(a' / 8 * R ^ 2)) *
          ((norm3 z)⁻¹ * Real.exp (-((a' / 2) * normSq3 z)))) ∘ (eSub : Vec3 → Vec3)) = G1 := by
        funext w; simp [Function.comp_apply, heSub_eq, G1]
      rwa [hfun] at h
    have hG1_val : (∫ w, G1 w) = C1 * Real.exp (-(a' / 8 * R ^ 2)) * I1h := by
      have h := hmp_eSub.integral_comp eSub.measurableEmbedding
        (fun z => (norm3 z)⁻¹ * Real.exp (-((a' / 2) * normSq3 z)))
      have hL : (∫ w, G1 w) = C1 * Real.exp (-(a' / 8 * R ^ 2)) *
          ∫ w, (norm3 (eSub w))⁻¹ * Real.exp (-((a' / 2) * normSq3 (eSub w))) := by
        rw [← integral_const_mul]
        exact integral_congr_ae (.of_forall fun w => by dsimp only [G1]; rw [heSub_eq])
      rw [hL, h]
    have hG2_int : Integrable G2 := hM2h_int.const_mul _
    have hG2_val : (∫ w, G2 w) = C2 * C_v2 * Real.exp (-((2 - b') / 8 * R ^ 2)) * I2h :=
      integral_const_mul _ _
    have hpt_tail : ∀ w : Vec3, |carlemanKernelTail b' R v w| ≤ G1 w + G2 w := by
      intro w
      unfold carlemanKernelTail carlemanKernelTrunc
      have hv_leR : norm3 v ≤ R := by linarith
      by_cases hw_leR : norm3 w ≤ R
      · simp only [hv_leR, hw_leR, and_self, ↓reduceIte, sub_self, abs_zero]
        have h1 : 0 ≤ G1 w := mul_nonneg (by positivity)
          (mul_nonneg (inv_nonneg.mpr (norm3_nonneg' _)) (Real.exp_pos _).le)
        have h2 : 0 ≤ G2 w := mul_nonneg (by positivity)
          (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)
        linarith
      · push Not at hw_leR
        simp only [hv_leR, not_le.mpr hw_leR, and_false, ↓reduceIte, sub_zero]
        have hvw_ge : R / 2 ≤ norm3 (sub3 v w) := by
          have htri := norm3_sub_tri' w v 0
          have h1 : sub3 w 0 = w := by funext i; simp [sub3]
          have h2 : sub3 v 0 = v := by funext i; simp [sub3]
          rw [h1, h2, norm3_sub_comm'] at htri; linarith
        have hvw_sq : R ^ 2 / 4 ≤ normSq3 (sub3 v w) := by rw [← norm3_sq' (sub3 v w)]; nlinarith
        have hw_sq : R ^ 2 ≤ normSq3 w := by rw [← norm3_sq' w]; nlinarith
        have h1 := hKB v w
        have hT1_le : (if v = w then 0 else
            C1 * (norm3 (sub3 v w))⁻¹ *
              Real.exp (-(a' * (normSq3 (sub3 v w) +
                (dot3 v (smul3 (norm3 (sub3 v w))⁻¹ (sub3 v w))) ^ 2)))) ≤ G1 w := by
          split_ifs
          · exact mul_nonneg (by positivity)
              (mul_nonneg (inv_nonneg.mpr (norm3_nonneg' _)) (Real.exp_pos _).le)
          · have hexp : Real.exp (-(a' * (normSq3 (sub3 v w) +
                (dot3 v (smul3 (norm3 (sub3 v w))⁻¹ (sub3 v w))) ^ 2))) ≤
                Real.exp (-(a' / 8 * R ^ 2)) * Real.exp (-((a' / 2) * normSq3 (sub3 v w))) := by
              rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
              nlinarith [sq_nonneg (dot3 v (smul3 (norm3 (sub3 v w))⁻¹ (sub3 v w)))]
            have hnn : 0 ≤ C1 * (norm3 (sub3 v w))⁻¹ :=
              mul_nonneg hC1.le (inv_nonneg.mpr (norm3_nonneg' _))
            have hmul := mul_le_mul_of_nonneg_left hexp hnn
            dsimp only [G1]; linarith
        have hT2_le : C2 * (weightM v * Real.exp (-(b' / 4 * normSq3 v))) *
            (weightM w * Real.exp (-((2 - b') / 4 * normSq3 w))) ≤ G2 w := by
          have hexp : Real.exp (-((2 - b') / 4 * normSq3 w)) ≤
              Real.exp (-((2 - b') / 8 * R ^ 2)) * Real.exp (-((2 - b') / 8 * normSq3 w)) := by
            rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith
          have hstep1 : C2 * (weightM v * Real.exp (-(b' / 4 * normSq3 v))) ≤ C2 * C_v2 :=
            mul_le_mul_of_nonneg_left (hMv_le v) hC2.le
          have hstep2 : weightM w * Real.exp (-((2 - b') / 4 * normSq3 w)) ≤
              Real.exp (-((2 - b') / 8 * R ^ 2)) * (weightM w * Real.exp (-((2 - b') / 8 * normSq3 w))) := by
            have hmw := mul_le_mul_of_nonneg_left hexp (show 0 ≤ weightM w from Real.sqrt_nonneg _)
            linarith
          calc C2 * (weightM v * Real.exp (-(b' / 4 * normSq3 v))) *
                (weightM w * Real.exp (-((2 - b') / 4 * normSq3 w)))
              ≤ (C2 * C_v2) * (Real.exp (-((2 - b') / 8 * R ^ 2)) *
                  (weightM w * Real.exp (-((2 - b') / 8 * normSq3 w)))) :=
                mul_le_mul hstep1 hstep2 (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le) (by positivity)
            _ = G2 w := by dsimp only [G2]; ring
        linarith
    calc (∫ w, |carlemanKernelTail b' R v w|)
        ≤ ∫ w, (G1 w + G2 w) := integral_mono hTail_int (hG1_int.add hG2_int) hpt_tail
      _ = (∫ w, G1 w) + (∫ w, G2 w) := integral_add hG1_int hG2_int
      _ = C1 * Real.exp (-(a' / 8 * R ^ 2)) * I1h + C2 * C_v2 * Real.exp (-((2 - b') / 8 * R ^ 2)) * I2h := by
          rw [hG1_val, hG2_val]
      _ ≤ C1 * (C_e1 / Real.sqrt (1 + R ^ 2)) * I1h + C2 * C_v2 * (C_e2 / Real.sqrt (1 + R ^ 2)) * I2h := by
          gcongr
      _ = (C1 * I1h * C_e1 + C2 * C_v2 * I2h * C_e2) / Real.sqrt (1 + R ^ 2) := by ring
      _ ≤ C_tail / Real.sqrt (1 + R ^ 2) := by
          apply div_le_div_of_nonneg_right _ hRpos.le
          dsimp only [C_tail]; linarith

private lemma carleman_row_L2_and_local_hs (b : ℝ) (hb0 : 0 < b) (hb2 : b < 2) :
    ∃ C_hs : ℝ, 0 < C_hs ∧
      (∀ v : Vec3, Integrable (fun w : Vec3 => (carlemanKernel b v w) ^ 2) ∧
        (∫ w : Vec3, (carlemanKernel b v w) ^ 2) ≤ C_hs) ∧
      (∀ R : ℝ, 0 < R →
        Integrable (fun p : Vec3 × Vec3 => (carlemanKernelTrunc b R p.1 p.2) ^ 2)) := by
  obtain ⟨a', C1, C2, ha', hC1, hC2, hKB⟩ := carleman_kernel_pointwise_bound b hb0 hb2
  have hI2sq_int : Integrable (fun z : Vec3 => (norm3 z) ^ (-(2 : ℝ)) * Real.exp (-((2 * a') * normSq3 z))) :=
    integrable_norm3_inv_pow_exp (2 * a') (by positivity) 2 (by norm_num) (by norm_num)
  set I2sq : ℝ := ∫ z : Vec3, (norm3 z) ^ (-(2 : ℝ)) * Real.exp (-((2 * a') * normSq3 z))
  have hI2sq_nn : 0 ≤ I2sq := integral_nonneg fun z =>
    mul_nonneg (Real.rpow_nonneg (norm3_nonneg' z) _) (Real.exp_pos _).le
  have hM2sq_int : Integrable (fun w : Vec3 => (weightM w) ^ 2 * Real.exp (-((2 - b) / 2 * normSq3 w))) :=
    integrable_weightM_pow_exp ((2 - b) / 2) (by linarith) 2
  set IM2sq : ℝ := ∫ w : Vec3, (weightM w) ^ 2 * Real.exp (-((2 - b) / 2 * normSq3 w))
  have hIM2sq_nn : 0 ≤ IM2sq := integral_nonneg fun w =>
    mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  obtain ⟨C_vsq, hCvsq_pos, hCvsq⟩ := one_add_pow_le_const_mul_exp 1 (b / 2) (by positivity)
  have hMv_sq_bound : ∀ v : Vec3, (weightM v * Real.exp (-(b / 4 * normSq3 v))) ^ 2 ≤ C_vsq := by
    intro v
    have h1 := hCvsq (normSq3 v) (normSq3_nonneg' v); simp only [pow_one] at h1
    have hsq : (weightM v) ^ 2 = 1 + normSq3 v := Real.sq_sqrt (by linarith [normSq3_nonneg' v])
    calc (weightM v * Real.exp (-(b / 4 * normSq3 v))) ^ 2
        = (1 + normSq3 v) * Real.exp (-(b / 2 * normSq3 v)) := by
            rw [mul_pow, hsq, ← Real.exp_nat_mul]; congr 2; ring
      _ ≤ C_vsq * Real.exp (b / 2 * normSq3 v) * Real.exp (-(b / 2 * normSq3 v)) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = C_vsq := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  set C_hs : ℝ := 2 * C1 ^ 2 * I2sq + 2 * C2 ^ 2 * C_vsq * IM2sq + 1
  have hChs_pos : 0 < C_hs := by dsimp only [C_hs]; positivity
  have hRowL2 : ∀ v : Vec3, Integrable (fun w : Vec3 => (carlemanKernel b v w) ^ 2) ∧
      (∫ w : Vec3, (carlemanKernel b v w) ^ 2) ≤ C_hs := by
    intro v
    let eSub : Vec3 ≃ₜ Vec3 := (Homeomorph.neg Vec3).trans (Homeomorph.addLeft v)
    have heSub_eq : (eSub : Vec3 → Vec3) = fun w => sub3 v w := by
      funext w i; simp [eSub, sub3, sub_eq_add_neg]
    have hmp_eSub : MeasurePreserving eSub volume volume := by
      have h1 : (fun w : Vec3 => sub3 v w) = (fun z => v + z) ∘ (fun w => -w) := by
        funext w i; simp [sub3, sub_eq_add_neg]
      rw [heSub_eq, h1]
      exact (measurePreserving_add_left volume v).comp (Measure.measurePreserving_neg volume)
    set H1 : Vec3 → ℝ := fun w =>
      2 * C1 ^ 2 * ((norm3 (sub3 v w)) ^ (-(2 : ℝ)) * Real.exp (-((2 * a') * normSq3 (sub3 v w))))
    set H2 : Vec3 → ℝ := fun w =>
      2 * C2 ^ 2 * C_vsq * ((weightM w) ^ 2 * Real.exp (-((2 - b) / 2 * normSq3 w)))
    have hH1_int : Integrable H1 := by
      have h := (hmp_eSub.integrable_comp_emb eSub.measurableEmbedding).mpr
        (hI2sq_int.const_mul (2 * C1 ^ 2))
      have hfun : ((fun z : Vec3 => 2 * C1 ^ 2 * ((norm3 z) ^ (-(2 : ℝ)) * Real.exp (-((2 * a') * normSq3 z)))) ∘
          (eSub : Vec3 → Vec3)) = H1 := by
        funext w; simp [Function.comp_apply, heSub_eq, H1]
      rwa [hfun] at h
    have hH1_val : (∫ w, H1 w) = 2 * C1 ^ 2 * I2sq := by
      have h := hmp_eSub.integral_comp eSub.measurableEmbedding
        (fun z => (norm3 z) ^ (-(2 : ℝ)) * Real.exp (-((2 * a') * normSq3 z)))
      have hL : (∫ w, H1 w) = 2 * C1 ^ 2 *
          ∫ w, (norm3 (eSub w)) ^ (-(2 : ℝ)) * Real.exp (-((2 * a') * normSq3 (eSub w))) := by
        rw [← integral_const_mul]
        exact integral_congr_ae (.of_forall fun w => by dsimp only [H1]; rw [heSub_eq])
      rw [hL, h]
    have hH2_int : Integrable H2 := hM2sq_int.const_mul _
    have hH2_val : (∫ w, H2 w) = 2 * C2 ^ 2 * C_vsq * IM2sq := integral_const_mul _ _
    have hpt_sq : ∀ w : Vec3, (carlemanKernel b v w) ^ 2 ≤ H1 w + H2 w := by
      intro w
      have h1 := hKB v w
      set A := if v = w then 0 else
        C1 * (norm3 (sub3 v w))⁻¹ *
          Real.exp (-(a' * (normSq3 (sub3 v w) +
            (dot3 v (smul3 (norm3 (sub3 v w))⁻¹ (sub3 v w))) ^ 2)))
      set B := C2 * (weightM v * Real.exp (-(b / 4 * normSq3 v))) *
        (weightM w * Real.exp (-((2 - b) / 4 * normSq3 w)))
      have hA_nn : 0 ≤ A := by
        dsimp only [A]; split_ifs
        · exact le_rfl
        · exact mul_nonneg (mul_nonneg hC1.le (inv_nonneg.mpr (norm3_nonneg' _))) (Real.exp_pos _).le
      have hB_nn : 0 ≤ B := mul_nonneg (mul_nonneg hC2.le (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le))
        (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)
      have hsq1 : (carlemanKernel b v w) ^ 2 ≤ 2 * A ^ 2 + 2 * B ^ 2 := by
        have habs : (carlemanKernel b v w) ^ 2 = |carlemanKernel b v w| ^ 2 := (sq_abs _).symm
        rw [habs]
        nlinarith [sq_nonneg (A - B), abs_nonneg (carlemanKernel b v w)]
      have hA_le : 2 * A ^ 2 ≤ H1 w := by
        dsimp only [A, H1]; split_ifs
        · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
          exact mul_nonneg (by positivity) (mul_nonneg (Real.rpow_nonneg (norm3_nonneg' _) _) (Real.exp_pos _).le)
        · have hrpow : ((norm3 (sub3 v w))⁻¹) ^ 2 = (norm3 (sub3 v w)) ^ (-(2 : ℝ)) := by
            rw [Real.rpow_neg (norm3_nonneg' _), Real.rpow_two, inv_pow]
          have hexp : (Real.exp (-(a' * (normSq3 (sub3 v w) +
              (dot3 v (smul3 (norm3 (sub3 v w))⁻¹ (sub3 v w))) ^ 2)))) ^ 2 ≤
              Real.exp (-((2 * a') * normSq3 (sub3 v w))) := by
            rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr
            nlinarith [sq_nonneg (dot3 v (smul3 (norm3 (sub3 v w))⁻¹ (sub3 v w)))]
          calc 2 * (C1 * (norm3 (sub3 v w))⁻¹ *
                Real.exp (-(a' * (normSq3 (sub3 v w) +
                  (dot3 v (smul3 (norm3 (sub3 v w))⁻¹ (sub3 v w))) ^ 2)))) ^ 2
              = 2 * C1 ^ 2 * ((norm3 (sub3 v w)) ^ (-(2 : ℝ)) *
                  (Real.exp (-(a' * (normSq3 (sub3 v w) +
                    (dot3 v (smul3 (norm3 (sub3 v w))⁻¹ (sub3 v w))) ^ 2)))) ^ 2) := by
                rw [mul_pow, mul_pow, hrpow]; ring
            _ ≤ 2 * C1 ^ 2 * ((norm3 (sub3 v w)) ^ (-(2 : ℝ)) * Real.exp (-((2 * a') * normSq3 (sub3 v w)))) := by
                exact mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg (norm3_nonneg' _) _))
                  (by positivity)
      have hB_le : 2 * B ^ 2 ≤ H2 w := by
        dsimp only [B, H2]
        have hexp : (Real.exp (-((2 - b) / 4 * normSq3 w))) ^ 2 =
            Real.exp (-((2 - b) / 2 * normSq3 w)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        have hstep : 2 * C2 ^ 2 * (weightM v * Real.exp (-(b / 4 * normSq3 v))) ^ 2 ≤
            2 * C2 ^ 2 * C_vsq :=
          mul_le_mul_of_nonneg_left (hMv_sq_bound v) (by positivity)
        calc 2 * (C2 * (weightM v * Real.exp (-(b / 4 * normSq3 v))) *
              (weightM w * Real.exp (-((2 - b) / 4 * normSq3 w)))) ^ 2
            = (2 * C2 ^ 2 * (weightM v * Real.exp (-(b / 4 * normSq3 v))) ^ 2) *
                ((weightM w) ^ 2 * Real.exp (-((2 - b) / 2 * normSq3 w))) := by
              rw [mul_pow, mul_pow, mul_pow, mul_pow, hexp]; ring
          _ ≤ (2 * C2 ^ 2 * C_vsq) * ((weightM w) ^ 2 * Real.exp (-((2 - b) / 2 * normSq3 w))) :=
              mul_le_mul_of_nonneg_right hstep (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
      linarith
    have hKsq_meas : Measurable (fun w : Vec3 => (carlemanKernel b v w) ^ 2) :=
      ((carleman_kernel_meas b).comp (measurable_const.prodMk measurable_id)).pow_const 2
    have hKsq_int : Integrable (fun w : Vec3 => (carlemanKernel b v w) ^ 2) :=
      (hH1_int.add hH2_int).mono' hKsq_meas.aestronglyMeasurable (.of_forall fun w => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt_sq w)
    refine ⟨hKsq_int, ?_⟩
    calc (∫ w, (carlemanKernel b v w) ^ 2)
        ≤ ∫ w, (H1 w + H2 w) := integral_mono hKsq_int (hH1_int.add hH2_int) hpt_sq
      _ = (∫ w, H1 w) + (∫ w, H2 w) := integral_add hH1_int hH2_int
      _ = 2 * C1 ^ 2 * I2sq + 2 * C2 ^ 2 * C_vsq * IM2sq := by rw [hH1_val, hH2_val]
      _ ≤ C_hs := by dsimp only [C_hs]; linarith
  refine ⟨C_hs, hChs_pos, hRowL2, fun R hR => ?_⟩
  have hnm : Measurable (fun v : Vec3 => norm3 v) := by unfold norm3 normSq3 dot3; fun_prop
  have hball_meas : MeasurableSet {v : Vec3 | norm3 v ≤ R} :=
    measurableSet_le hnm measurable_const
  have hprod_meas : Measurable (fun p : Vec3 × Vec3 => (carlemanKernelTrunc b R p.1 p.2) ^ 2) := by
    unfold carlemanKernelTrunc
    have hset : MeasurableSet {p : Vec3 × Vec3 | norm3 p.1 ≤ R ∧ norm3 p.2 ≤ R} :=
      (measurableSet_le (hnm.comp measurable_fst) measurable_const).inter
        (measurableSet_le (hnm.comp measurable_snd) measurable_const)
    exact (Measurable.ite hset (carleman_kernel_meas b) measurable_const).pow_const 2
  change Integrable (fun p : Vec3 × Vec3 => (carlemanKernelTrunc b R p.1 p.2) ^ 2) (volume.prod volume)
  rw [integrable_prod_iff hprod_meas.aestronglyMeasurable]
  refine ⟨.of_forall fun v => ?_, ?_⟩
  · refine (hRowL2 v).1.mono'
      (hprod_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    unfold carlemanKernelTrunc; split_ifs
    · exact le_rfl
    · simp [sq_nonneg]
  · have hball_fin : volume {v : Vec3 | norm3 v ≤ R} < ⊤ := by
      have hsub : {v : Vec3 | norm3 v ≤ R} ⊆
          vec3EquivA ⁻¹' (Set.Icc (-R) R ×ˢ (Set.Icc (-R) R ×ˢ Set.Icc (-R) R)) := by
        intro v hv
        have hv' : norm3 v ≤ R := hv
        have hcoord : ∀ i : Fin 3, |v i| ≤ R := fun i => by
          have hsq : (v i) ^ 2 ≤ normSq3 v := by
            simp only [normSq3, dot3, Fin.sum_univ_three]
            fin_cases i
            · change (v 0) ^ 2 ≤ _; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
            · change (v 1) ^ 2 ≤ _; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
            · change (v 2) ^ 2 ≤ _; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
          have hle : (v i) ^ 2 ≤ R ^ 2 := by rw [← norm3_sq' v] at hsq; nlinarith [norm3_nonneg' v]
          exact abs_le_of_sq_le_sq hle hR.le
        simp only [mem_preimage, vec3EquivA_apply, mem_prod, mem_Icc]
        exact ⟨abs_le.mp (hcoord 0), abs_le.mp (hcoord 1), abs_le.mp (hcoord 2)⟩
      calc volume {v : Vec3 | norm3 v ≤ R}
          ≤ volume (vec3EquivA ⁻¹' (Set.Icc (-R) R ×ˢ (Set.Icc (-R) R ×ˢ Set.Icc (-R) R))) :=
            measure_mono hsub
        _ = (volume.prod (volume.prod volume)) (Set.Icc (-R) R ×ˢ (Set.Icc (-R) R ×ˢ Set.Icc (-R) R)) :=
            vec3EquivA_mp.measure_preimage
              (measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)).nullMeasurableSet
        _ < ⊤ := by
            rw [Measure.prod_prod, Measure.prod_prod, Real.volume_Icc]
            exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
              (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
    have hdom : Integrable (fun v : Vec3 => ({v : Vec3 | norm3 v ≤ R}).indicator (fun _ => C_hs) v) :=
      (integrableOn_const hball_fin.ne).integrable_indicator hball_meas
    refine hdom.mono' (hprod_meas.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
      (.of_forall fun v => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    by_cases hvR : norm3 v ≤ R
    · have hmem : v ∈ {v : Vec3 | norm3 v ≤ R} := hvR
      rw [Set.indicator_of_mem hmem]
      have hle : (∫ w, ‖(carlemanKernelTrunc b R v w) ^ 2‖) ≤ ∫ w, (carlemanKernel b v w) ^ 2 := by
        refine integral_mono ?_ (hRowL2 v).1 fun w => ?_
        · exact ((hRowL2 v).1.mono'
            (hprod_meas.comp ((measurable_const (a := v)).prodMk measurable_id)).aestronglyMeasurable
            (.of_forall fun w => by
              change ‖(carlemanKernelTrunc b R v w) ^ 2‖ ≤ (carlemanKernel b v w) ^ 2
              rw [Real.norm_of_nonneg (sq_nonneg _)]
              unfold carlemanKernelTrunc; split_ifs <;> simp [sq_nonneg])).norm
        · rw [Real.norm_of_nonneg (sq_nonneg _)]
          unfold carlemanKernelTrunc; split_ifs <;> simp [sq_nonneg]
      exact le_trans hle (hRowL2 v).2
    · have hnmem : v ∉ {v : Vec3 | norm3 v ≤ R} := hvR
      rw [Set.indicator_of_notMem hnmem]
      have hzero : (fun w : Vec3 => ‖(carlemanKernelTrunc b R v w) ^ 2‖) = fun _ => 0 := by
        funext w; unfold carlemanKernelTrunc; simp [hvR]
      rw [hzero, integral_zero]

/-- Estimates of the kernel `K_b(v, w)` of (3.3) for `0 < b < 2`, used in Lemma 3.1.
1. The integral of `|K_b(v, w)|` over `w` is at most `C / m(v)`, and the one over `v` is at most `C / m(w)`.
2. For `R ≥ 1` the same integrals of the part of `K_b` outside `|v| ≤ R, |w| ≤ R` are at most `C / √(1 + R²)`.
3. The integral of `K_b(v, w)²` over `w` is bounded uniformly in `v`.
4. For every `R > 0` the part of `K_b` in `|v| ≤ R, |w| ≤ R` is square integrable on `ℝ³ × ℝ³`. -/
theorem carleman_kernel_schur_and_local_hs_proof
    (b : ℝ) (hb0 : 0 < b) (hb2 : b < 2) :
    (∃ C_b : ℝ, 0 < C_b ∧
      (∀ v : Vec3, Integrable (fun w : Vec3 => |carlemanKernel b v w|) ∧
        (∫ w : Vec3, |carlemanKernel b v w|) ≤ C_b / weightM v) ∧
      (∀ w : Vec3, Integrable (fun v : Vec3 => |carlemanKernel b v w|) ∧
        (∫ v : Vec3, |carlemanKernel b v w|) ≤ C_b / weightM w)) ∧
    (∃ C_tail : ℝ, 0 < C_tail ∧ ∀ R : ℝ, 1 ≤ R →
      (∀ v : Vec3, Integrable (fun w : Vec3 => |carlemanKernelTail b R v w|) ∧
        (∫ w : Vec3, |carlemanKernelTail b R v w|) ≤ C_tail / Real.sqrt (1 + R ^ 2)) ∧
      (∀ w : Vec3, Integrable (fun v : Vec3 => |carlemanKernelTail b R v w|) ∧
        (∫ v : Vec3, |carlemanKernelTail b R v w|) ≤ C_tail / Real.sqrt (1 + R ^ 2))) ∧
    (∃ C_hs : ℝ, 0 < C_hs ∧
      (∀ v : Vec3, Integrable (fun w : Vec3 => (carlemanKernel b v w) ^ 2) ∧
        (∫ w : Vec3, (carlemanKernel b v w) ^ 2) ≤ C_hs) ∧
      (∀ R : ℝ, 0 < R →
        Integrable (fun p : Vec3 × Vec3 => (carlemanKernelTrunc b R p.1 p.2) ^ 2))) := by
  obtain ⟨C_b1, hCb1, hRow⟩ := carleman_row_schur b hb0 hb2
  obtain ⟨C_b2, hCb2, hCol'⟩ := carleman_row_schur (2 - b) (by linarith) (by linarith)
  obtain ⟨C_t1, hCt1, hRowTail⟩ := carleman_row_tail b hb0 hb2
  obtain ⟨C_t2, hCt2, hColTail'⟩ := carleman_row_tail (2 - b) (by linarith) (by linarith)
  have hCol : ∀ w : Vec3, Integrable (fun v : Vec3 => |carlemanKernel b v w|) ∧
      (∫ v : Vec3, |carlemanKernel b v w|) ≤ C_b2 / weightM w := by
    intro w
    have hEq : (fun v : Vec3 => |carlemanKernel b v w|) = fun v : Vec3 => |carlemanKernel (2 - b) w v| := by
      funext v; rw [carleman_kernel_symm (2 - b) v w]; congr 2; ring
    rw [hEq]; exact hCol' w
  have hColTail : ∀ R : ℝ, 1 ≤ R → ∀ w : Vec3,
      Integrable (fun v : Vec3 => |carlemanKernelTail b R v w|) ∧
      (∫ v : Vec3, |carlemanKernelTail b R v w|) ≤ C_t2 / Real.sqrt (1 + R ^ 2) := by
    intro R hR w
    have hEq : (fun v : Vec3 => |carlemanKernelTail b R v w|) =
        fun v : Vec3 => |carlemanKernelTail (2 - b) R w v| := by
      funext v; unfold carlemanKernelTail carlemanKernelTrunc
      have hs := carleman_kernel_symm (2 - b) v w
      have h2b : 2 - (2 - b) = b := by ring
      rw [h2b] at hs
      rw [hs]; by_cases h1 : norm3 v ≤ R <;> by_cases h2 : norm3 w ≤ R <;> simp [h1, h2]
    rw [hEq]; exact hColTail' R hR w
  refine ⟨⟨max C_b1 C_b2, lt_of_lt_of_le hCb1 (le_max_left _ _),
      fun v => ⟨(hRow v).1, le_trans (hRow v).2 (div_le_div_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))⟩,
      fun w => ⟨(hCol w).1, le_trans (hCol w).2 (div_le_div_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))⟩⟩,
    ⟨max C_t1 C_t2, lt_of_lt_of_le hCt1 (le_max_left _ _), fun R hR =>
      ⟨fun v => ⟨(hRowTail R hR v).1, le_trans (hRowTail R hR v).2 (div_le_div_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))⟩,
       fun w => ⟨(hColTail R hR w).1, le_trans (hColTail R hR w).2 (div_le_div_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))⟩⟩⟩,
    carleman_row_L2_and_local_hs b hb0 hb2⟩

end HardSphereFluctuations.Proofs
