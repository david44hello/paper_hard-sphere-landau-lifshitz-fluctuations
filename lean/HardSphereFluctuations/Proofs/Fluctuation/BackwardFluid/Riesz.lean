-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Background.SobolevAlgebra
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

@[expose] public section

/-!
# The Laplacian, the Riesz transforms and `∇ Δ⁻¹` of a product in `H^n(ℝ³)`

The operator `f ↦ ∂_i Δ⁻¹ f` is not bounded on `H^n`, but it is bounded on products: the transform of `f g` is bounded, and
`|k|⁻¹` is square integrable near `0` in dimension three.
-/

namespace HardSphereFluctuations.Proofs.Fluctuation.BackwardFluidAux

open scoped BigOperators ENNReal Topology
open MeasureTheory Filter
open HardSphereFluctuations.Proofs.Background HardSphereFluctuations.Proofs.Background.SobolevAlgebraAux

variable {n : ℕ}

/-! ### Derivatives and the inclusion -/

lemma derivL_comm (i j : Fin 3) (f : Hs (n + 2)) :
    derivL n i (derivL (n + 1) j f) = derivL n j (derivL (n + 1) i f) := by
  refine symbol_ext ?_
  filter_upwards [symbol_derivL i (derivL (n + 1) j f), symbol_derivL j (derivL (n + 1) i f),
    symbol_derivL j f, symbol_derivL i f] with k h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  ring

lemma derivL_inclL (i : Fin 3) (f : Hs (n + 2)) :
    derivL n i (inclL (n + 1) f) = inclL n (derivL (n + 1) i f) := by
  refine symbol_ext ?_
  filter_upwards [symbol_derivL i (inclL (n + 1) f), symbol_inclL (derivL (n + 1) i f),
    symbol_inclL f, symbol_derivL i f] with k h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  ring

lemma inclL_injective {f g : Hs (n + 1)} (h : inclL n f = inclL n g) : f = g := by
  refine symbol_ext ?_
  filter_upwards [symbol_inclL f, symbol_inclL g] with k h1 h2
  rw [h, h2] at h1
  exact (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (wt_pos 1 k).ne') h1).symm

/-- The Laplacian `H^{n+2} → H^n`. -/
noncomputable def lapL (n : ℕ) : Hs (n + 2) →L[ℝ] Hs n := ∑ j : Fin 3, (derivL n j).comp (derivL (n + 1) j)

lemma lapL_apply (f : Hs (n + 2)) : lapL n f = ∑ j : Fin 3, derivL n j (derivL (n + 1) j f) := by
  simp [lapL, sum_apply]

lemma derivL_lapL (i : Fin 3) (f : Hs (n + 3)) :
    derivL n i (lapL (n + 1) f) = lapL n (derivL (n + 2) i f) := by
  rw [lapL_apply, lapL_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [derivL_comm i j, derivL_comm i j]

lemma lapL_inclL (f : Hs (n + 3)) : lapL n (inclL (n + 2) f) = inclL n (lapL (n + 1) f) := by
  rw [lapL_apply, lapL_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [derivL_inclL, derivL_inclL]

lemma symbol_lapL (f : Hs (n + 2)) : (lapL n f).symbol =ᵐ[volume]
    fun k => -((normSq3 k * wt 1 k * wt 1 k : ℝ) : ℂ) * f.symbol k := by
  rw [lapL_apply, Fin.sum_univ_three]
  filter_upwards [symbol_add (derivL n 0 (derivL (n + 1) 0 f) + derivL n 1 (derivL (n + 1) 1 f))
      (derivL n 2 (derivL (n + 1) 2 f)),
    symbol_add (derivL n 0 (derivL (n + 1) 0 f)) (derivL n 1 (derivL (n + 1) 1 f)),
    symbol_derivL 0 (derivL (n + 1) 0 f), symbol_derivL 1 (derivL (n + 1) 1 f),
    symbol_derivL 2 (derivL (n + 1) 2 f), symbol_derivL 0 f, symbol_derivL 1 f, symbol_derivL 2 f]
    with k h1 h2 h3 h4 h5 h6 h7 h8
  rw [h1, h2, h3, h4, h5, h6, h7, h8]
  simp only [derivM, normSq3, dot3, Fin.sum_univ_three]
  push_cast
  linear_combination ((k 0 : ℂ) ^ 2 + (k 1 : ℂ) ^ 2 + (k 2 : ℂ) ^ 2) * (wt 1 k : ℂ) ^ 2 * f.symbol k *
    Complex.I_sq

lemma ae_normSq3_ne_zero : ∀ᵐ k : Vec3, normSq3 k ≠ 0 := by
  have h : ∀ᵐ k : Vec3, k ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [h] with k hk h0
  have h1 := norm_sq_le_normSq3 k
  rw [h0] at h1
  exact hk (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h1 (sq_nonneg _))))

lemma lapL_injective {f g : Hs (n + 2)} (h : lapL n f = lapL n g) : f = g := by
  refine symbol_ext ?_
  filter_upwards [symbol_lapL f, symbol_lapL g, ae_normSq3_ne_zero] with k h1 h2 h3
  rw [h, h2] at h1
  refine (mul_left_cancel₀ (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr ?_)) h1).symm
  exact mul_ne_zero (mul_ne_zero h3 (wt_pos 1 k).ne') (wt_pos 1 k).ne'

/-! ### The Riesz transforms -/

lemma coord_sq_le_normSq3 (k : Vec3) (i : Fin 3) : k i ^ 2 ≤ normSq3 k := by
  have h := Finset.single_le_sum (f := fun j : Fin 3 => k j * k j)
    (fun j _ => mul_self_nonneg (k j)) (Finset.mem_univ i)
  simpa [normSq3, dot3, sq] using h

/-- The multiplier `k_i k_j / |k|²`. -/
noncomputable def rieszM (i j : Fin 3) (k : Vec3) : ℂ := ((k i * k j / normSq3 k : ℝ) : ℂ)

lemma rieszM_isMultiplier (i j : Fin 3) : IsMultiplier (rieszM i j) 1 where
  meas := Complex.measurable_ofReal.comp
    (((measurable_pi_apply i).mul (measurable_pi_apply j)).div continuous_normSq3_sa.measurable)
  bound k := by
    rw [rieszM, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_nonneg (normSq3_nonneg_sa k)]
    refine div_le_one_of_le₀ (abs_le.mpr ⟨?_, ?_⟩) (normSq3_nonneg_sa k)
    · nlinarith [coord_sq_le_normSq3 k i, coord_sq_le_normSq3 k j, sq_nonneg (k i + k j)]
    · nlinarith [coord_sq_le_normSq3 k i, coord_sq_le_normSq3 k j, sq_nonneg (k i - k j)]
  herm k := by
    rw [rieszM, rieszM, normSq3_neg_sa, Complex.conj_ofReal, Pi.neg_apply, Pi.neg_apply, neg_mul_neg]

/-- The operator `∂_i ∂_j Δ⁻¹` with the symbol `k_i k_j / |k|²`. -/
noncomputable def rieszL (n : ℕ) (i j : Fin 3) : Hs n →L[ℝ] Hs n := (rieszM_isMultiplier i j).clm n n

lemma symbol_rieszL (i j : Fin 3) (f : Hs n) :
    (rieszL n i j f).symbol =ᵐ[volume] fun k => rieszM i j k * f.symbol k :=
  (rieszM_isMultiplier i j).symbol_clm f

lemma inclL_rieszL (i j : Fin 3) (f : Hs (n + 1)) :
    inclL n (rieszL (n + 1) i j f) = rieszL n i j (inclL n f) := by
  refine symbol_ext ?_
  filter_upwards [symbol_inclL (rieszL (n + 1) i j f), symbol_rieszL i j (inclL n f), symbol_inclL f,
    symbol_rieszL i j f] with k h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  ring

lemma lapL_rieszL (i j : Fin 3) (f : Hs (n + 2)) :
    lapL n (rieszL (n + 2) i j f) = derivL n i (derivL (n + 1) j f) := by
  refine symbol_ext ?_
  filter_upwards [symbol_lapL (rieszL (n + 2) i j f), symbol_rieszL i j f,
    symbol_derivL i (derivL (n + 1) j f), symbol_derivL j f, ae_normSq3_ne_zero] with k h1 h2 h3 h4 h5
  have h6 : (normSq3 k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h5
  rw [h1, h2, h3, h4, rieszM, derivM, derivM]
  push_cast
  field_simp
  linear_combination (-((wt 1 k : ℂ) ^ 2 * f.symbol k * (k i : ℂ) * (k j : ℂ))) * Complex.I_sq

/-! ### The gradient of the inverse Laplacian of a product -/

/-- The unbounded multiplier `i k_a / |k|²` of `-∂_a Δ⁻¹`. -/
noncomputable def invGradM (a : Fin 3) (k : Vec3) : ℂ := Complex.I * ((k a / normSq3 k : ℝ) : ℂ)

/-- `|k|⁻¹` on the unit ball. -/
noncomputable def lowFreq (k : Vec3) : ℝ := (Set.Iio (1 : ℝ)).indicator (fun r => r⁻¹) ‖k‖

lemma lowFreq_measurable : Measurable lowFreq :=
  (measurable_inv.indicator measurableSet_Iio).comp measurable_norm

lemma lowFreq_memLp : MemLp lowFreq 2 (volume : Measure Vec3) := by
  refine (memLp_two_iff_integrable_sq lowFreq_measurable.aestronglyMeasurable).mpr ?_
  have h := integrable_fun_norm_addHaar (volume : Measure Vec3)
    (f := fun r : ℝ => (Set.Iio (1 : ℝ)).indicator (fun r => r⁻¹) r ^ 2)
  refine h.mpr ?_
  have hd : Module.finrank ℝ Vec3 = 3 := by simp [Vec3]
  rw [hd]
  have h1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioo 0 1) volume := by
    simp
  have h2 : Integrable ((Set.Ioo (0 : ℝ) 1).indicator fun _ => (1 : ℝ)) volume :=
    h1.integrable_indicator measurableSet_Ioo
  refine (h2.integrableOn (s := Set.Ioi 0)).congr_fun (fun r hr => ?_) measurableSet_Ioi
  have hr0 : r ≠ 0 := (Set.mem_Ioi.mp hr).ne'
  by_cases h3 : r < 1
  · have h4 : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr, h3⟩
    have h5 : r ∈ Set.Iio (1 : ℝ) := h3
    simp only [Set.indicator_of_mem h4, Set.indicator_of_mem h5, smul_eq_mul]
    field_simp
  · have h4 : r ∉ Set.Ioo (0 : ℝ) 1 := fun h => h3 h.2
    have h5 : r ∉ Set.Iio (1 : ℝ) := h3
    simp [Set.indicator_of_notMem h4, Set.indicator_of_notMem h5]

lemma norm_invGradM_le (a : Fin 3) (k : Vec3) : ‖invGradM a k‖ ≤ ‖k‖⁻¹ := by
  rw [invGradM, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_of_nonneg (normSq3_nonneg_sa k)]
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have h0 : 0 < ‖k‖ := norm_pos_iff.mpr hk
    have h1 := norm_sq_le_normSq3 k
    have h2 : |k a| ≤ ‖k‖ := norm_le_pi_norm k a
    rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) h1), inv_mul_eq_div, le_div_iff₀ h0]
    nlinarith

lemma invGradM_measurable (a : Fin 3) : Measurable (invGradM a) :=
  measurable_const.mul (Complex.measurable_ofReal.comp
    ((measurable_pi_apply a).div continuous_normSq3_sa.measurable))

lemma invGradM_neg (a : Fin 3) (k : Vec3) : invGradM a (-k) = starRingEnd ℂ (invGradM a k) := by
  rw [invGradM, invGradM, normSq3_neg_sa, map_mul, Complex.conj_I, Complex.conj_ofReal, Pi.neg_apply]
  push_cast
  ring

lemma lintegral_hatFn_sq_le (f : Hs n) : ∫⁻ k : Vec3, ‖hatFn f k‖ₑ ^ 2 ≤ ‖f‖ₑ ^ 2 := by
  rw [enorm_eq, eLpNorm_two_sq (symbol_memLp f).aestronglyMeasurable]
  refine lintegral_mono fun k => pow_le_pow_left₀ zero_le ?_ 2
  rw [hatFn, enorm_mul]
  refine mul_le_of_le_one_left zero_le ?_
  rw [← ofReal_norm, Complex.norm_of_nonneg (wt_pos n k).le]
  exact ENNReal.ofReal_le_one.mpr (wt_le_one n k)

/-- The transform of a product is bounded. -/
lemma norm_conv_hatFn_le (f g : Hs n) (k : Vec3) : ‖conv (hatFn f) (hatFn g) k‖ ≤ ‖f‖ * ‖g‖ := by
  have hsub : Measurable fun l : Vec3 => k - l := measurable_const.sub measurable_id
  have h1 := lintegral_mul_sq_le (fun l => ‖hatFn f l‖ₑ) (fun l => ‖hatFn g (k - l)‖ₑ)
    (hatFn_measurable f).enorm ((hatFn_measurable g).enorm.comp hsub)
  rw [lintegral_sub_left_eq_self (fun l => ‖hatFn g l‖ₑ ^ 2) k] at h1
  have h2 := h1.trans (mul_le_mul' (lintegral_hatFn_sq_le f) (lintegral_hatFn_sq_le g))
  rw [← mul_pow] at h2
  have h3 := (enorm_conv_le (hatFn f) (hatFn g) k).trans ((ENNReal.pow_le_pow_left_iff two_ne_zero).mp h2)
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)] at h3
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h3

lemma normSq3_le_three (k : Vec3) (hk : ‖k‖ ≤ 1) : normSq3 k ≤ 3 := by
  have h : ∀ i, k i * k i ≤ 1 := fun i => by
    have h1 : |k i| ≤ 1 := (norm_le_pi_norm k i).trans hk
    nlinarith [abs_le.mp h1, sq_abs (k i), abs_nonneg (k i)]
  simp only [normSq3, dot3, Fin.sum_univ_three]
  linarith [h 0, h 1, h 2]

lemma norm_prodSym_low (f g : Hs n) (k : Vec3) (hk : ‖k‖ ≤ 1) :
    ‖prodSym f g k‖ ≤ cP n * (‖f‖ * ‖g‖) := by
  have h0 : (wt n k)⁻¹ ≤ (4 : ℝ) ^ ((n : ℝ) / 2) := by
    rw [wt_inv]
    exact Real.rpow_le_rpow (one_add_normSq3_pos k).le (by linarith [normSq3_le_three k hk]) (by positivity)
  have h1 : 0 ≤ (wt n k)⁻¹ := inv_nonneg.mpr (wt_pos n k).le
  rw [prodSym, norm_mul, Complex.norm_of_nonneg (mul_nonneg cF_pos.le h1), cP]
  exact mul_le_mul (mul_le_mul_of_nonneg_left h0 cF_pos.le) (norm_conv_hatFn_le f g k) (norm_nonneg _)
    (mul_nonneg cF_pos.le (by positivity))

lemma symbol_prodL (hn : 2 ≤ n) (f g : Hs n) : (prodL hn f g).symbol =ᵐ[volume] prodSym f g :=
  symbol_ofSymbol n _ (prodSym_memLp hn f g) (Eventually.of_forall (prodSym_neg f g))

lemma norm_invGrad_mul_le (a : Fin 3) (f g : Hs n) (k : Vec3) : ‖invGradM a k * prodSym f g k‖ ≤
    ‖prodSym f g k‖ + cP n * (‖f‖ * ‖g‖) * lowFreq k := by
  have hc : 0 ≤ cP n * (‖f‖ * ‖g‖) := mul_nonneg (cP_nonneg n) (by positivity)
  have h0 := norm_invGradM_le a k
  rw [norm_mul]
  by_cases hk : ‖k‖ < 1
  · have h1 : lowFreq k = ‖k‖⁻¹ := Set.indicator_of_mem (s := Set.Iio (1 : ℝ)) hk _
    rw [h1]
    have h2 := mul_le_mul h0 (norm_prodSym_low f g k hk.le) (norm_nonneg _) (by positivity)
    linarith [norm_nonneg (prodSym f g k)]
  · have h1 : lowFreq k = 0 := Set.indicator_of_notMem (s := Set.Iio (1 : ℝ)) hk _
    rw [h1, mul_zero, add_zero]
    exact mul_le_of_le_one_left (norm_nonneg _) (h0.trans (inv_le_one_of_one_le₀ (not_lt.mp hk)))

/-- The constant of the operator `∇ Δ⁻¹` on products. -/
noncomputable def cG (n : ℕ) : ℝ := cM n + cP n * (eLpNorm lowFreq 2 (volume : Measure Vec3)).toReal

lemma cG_nonneg (n : ℕ) : 0 ≤ cG n :=
  add_nonneg (cM_nonneg n) (mul_nonneg (cP_nonneg n) ENNReal.toReal_nonneg)

lemma eLpNorm_invGrad_le (hn : 2 ≤ n) (a : Fin 3) (f g : Hs n) :
    eLpNorm (fun k => invGradM a k * prodSym f g k) 2 (volume : Measure Vec3) ≤
      ENNReal.ofReal (cG n * ‖f‖ * ‖g‖) := by
  set c := cP n * (‖f‖ * ‖g‖) with hc
  have hc0 : 0 ≤ c := mul_nonneg (cP_nonneg n) (by positivity)
  have hP := prodSym_aesm hn f g
  have hm : AEStronglyMeasurable (fun k => invGradM a k * prodSym f g k) (volume : Measure Vec3) :=
    (invGradM_measurable a).aestronglyMeasurable.mul hP
  have hL : AEStronglyMeasurable (fun k => c * lowFreq k) (volume : Measure Vec3) :=
    (measurable_const.mul lowFreq_measurable).aestronglyMeasurable
  have h1 : eLpNorm (fun k => invGradM a k * prodSym f g k) 2 (volume : Measure Vec3) ≤
      eLpNorm ((fun k => ‖prodSym f g k‖) + fun k => c * lowFreq k) 2 volume := by
    exact eLpNorm_mono_real hm fun k => norm_invGrad_mul_le a f g k
  have h2 : eLpNorm (fun k => c * lowFreq k) 2 (volume : Measure Vec3) =
      ENNReal.ofReal (c * (eLpNorm lowFreq 2 (volume : Measure Vec3)).toReal) := by
    have h3 := eLpNorm_const_smul c lowFreq 2 (volume : Measure Vec3)
    rw [ENNReal.ofReal_mul hc0, ENNReal.ofReal_toReal lowFreq_memLp.eLpNorm_ne_top]
    refine h3.trans ?_
    rw [← ofReal_norm, Real.norm_of_nonneg hc0]
  refine h1.trans ((eLpNorm_add_le one_le_two).trans ?_)
  rw [eLpNorm_norm _ hP, h2]
  refine (add_le_add_left (eLpNorm_prodSym_le hn f g) _).trans (le_of_eq ?_)
  have h4 := cM_nonneg n
  rw [← ENNReal.ofReal_add (by positivity) (mul_nonneg hc0 ENNReal.toReal_nonneg), cG, hc]
  congr 1
  ring

lemma invGrad_memLp (hn : 2 ≤ n) (a : Fin 3) (f g : Hs n) :
    MemLp (fun k => invGradM a k * prodSym f g k) 2 (volume : Measure Vec3) :=
  (eLpNorm_invGrad_le hn a f g).trans_lt ENNReal.ofReal_lt_top

/-- `-∂_a Δ⁻¹ (f g)` in `H^n`. -/
noncomputable def invGradEl (hn : 2 ≤ n) (a : Fin 3) (f g : Hs n) : Hs n :=
  ofSymbol n _ (invGrad_memLp hn a f g) (Eventually.of_forall fun k => by
    rw [invGradM_neg, prodSym_neg, map_mul])

lemma symbol_invGradEl (hn : 2 ≤ n) (a : Fin 3) (f g : Hs n) :
    (invGradEl hn a f g).symbol =ᵐ[volume] fun k => invGradM a k * (prodL hn f g).symbol k := by
  filter_upwards [symbol_ofSymbol n _ (invGrad_memLp hn a f g) (Eventually.of_forall fun k => by
    rw [invGradM_neg, prodSym_neg, map_mul]), symbol_prodL hn f g] with k h1 h2
  rw [invGradEl, h1, h2]

lemma norm_invGradEl_le (hn : 2 ≤ n) (a : Fin 3) (f g : Hs n) :
    ‖invGradEl hn a f g‖ ≤ cG n * ‖f‖ * ‖g‖ := by
  have hc := cG_nonneg n
  refine norm_le_of_enorm_le (by positivity) ?_
  rw [invGradEl, eLpNorm_congr_ae (symbol_ofSymbol n _ _ _)]
  exact eLpNorm_invGrad_le hn a f g

lemma invGradEl_add (hn : 2 ≤ n) (a : Fin 3) {f g f₁ g₁ f₂ g₂ : Hs n}
    (h : prodL hn f g = prodL hn f₁ g₁ + prodL hn f₂ g₂) :
    invGradEl hn a f g = invGradEl hn a f₁ g₁ + invGradEl hn a f₂ g₂ := by
  refine symbol_ext ?_
  filter_upwards [symbol_invGradEl hn a f g, symbol_add (invGradEl hn a f₁ g₁) (invGradEl hn a f₂ g₂),
    symbol_invGradEl hn a f₁ g₁, symbol_invGradEl hn a f₂ g₂, symbol_add (prodL hn f₁ g₁) (prodL hn f₂ g₂)]
    with k h1 h2 h3 h4 h5
  rw [h1, h2, h3, h4, h, h5, mul_add]

lemma invGradEl_smul (hn : 2 ≤ n) (a : Fin 3) (c : ℝ) {f g f₁ g₁ : Hs n}
    (h : prodL hn f g = c • prodL hn f₁ g₁) : invGradEl hn a f g = c • invGradEl hn a f₁ g₁ := by
  refine symbol_ext ?_
  filter_upwards [symbol_invGradEl hn a f g, symbol_smul c (invGradEl hn a f₁ g₁),
    symbol_invGradEl hn a f₁ g₁, symbol_smul c (prodL hn f₁ g₁)] with k h1 h2 h3 h4
  rw [h1, h2, h3, h, h4]
  ring

/-- `(f, g) ↦ -∂_a Δ⁻¹ (f g)` as a bounded bilinear map on `H^n`, `n ≥ 2`. -/
noncomputable def invGradL (hn : 2 ≤ n) (a : Fin 3) : Hs n →L[ℝ] Hs n →L[ℝ] Hs n :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (invGradEl hn a)
      (fun f f' g => invGradEl_add hn a (by rw [map_add, _root_.add_apply]))
      (fun c f g => invGradEl_smul hn a c (by rw [map_smul, _root_.smul_apply]))
      (fun f g g' => invGradEl_add hn a (by rw [map_add]))
      (fun c f g => invGradEl_smul hn a c (by rw [map_smul]))) (cG n)
    fun f g => norm_invGradEl_le hn a f g

lemma symbol_invGradL (hn : 2 ≤ n) (a : Fin 3) (f g : Hs n) :
    (invGradL hn a f g).symbol =ᵐ[volume] fun k => invGradM a k * (prodL hn f g).symbol k :=
  symbol_invGradEl hn a f g

/-! ### Products, derivatives and the inclusion -/

lemma inclL_prodL (hn : 2 ≤ n) (f g : Hs (n + 1)) :
    inclL n (prodL (hn.trans (Nat.le_succ n)) f g) = prodL hn (inclL n f) (inclL n g) :=
  eval_inj hn fun x => by rw [eval_inclL, eval_prodL, eval_prodL, eval_inclL, eval_inclL]

lemma inclL_invGradL (hn : 2 ≤ n) (a : Fin 3) (f g : Hs (n + 1)) :
    inclL n (invGradL (hn.trans (Nat.le_succ n)) a f g) = invGradL hn a (inclL n f) (inclL n g) := by
  refine symbol_ext ?_
  filter_upwards [symbol_inclL (invGradL (hn.trans (Nat.le_succ n)) a f g),
    symbol_invGradL (hn.trans (Nat.le_succ n)) a f g, symbol_invGradL hn a (inclL n f) (inclL n g),
    symbol_inclL (prodL (hn.trans (Nat.le_succ n)) f g)] with k h1 h2 h3 h4
  rw [h1, h2, h3, ← inclL_prodL hn, h4]
  ring

lemma lapL_invGradL (hn : 2 ≤ n + 2) (a : Fin 3) (f g : Hs (n + 2)) :
    lapL n (invGradL hn a f g) = -inclL n (derivL (n + 1) a (prodL hn f g)) := by
  refine symbol_ext ?_
  filter_upwards [symbol_lapL (invGradL hn a f g), symbol_invGradL hn a f g,
    symbol_neg' (inclL n (derivL (n + 1) a (prodL hn f g))), symbol_inclL (derivL (n + 1) a (prodL hn f g)),
    symbol_derivL a (prodL hn f g), ae_normSq3_ne_zero] with k h1 h2 h3 h4 h5 h6
  have h7 : (normSq3 k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h6
  rw [h1, h2, h3, h4, h5, invGradM, derivM, inclM]
  push_cast
  field_simp

/-- The partial derivatives of the values. -/
lemma gradScalar3D_eval (hn : 2 ≤ n) (f : Hs (n + 1)) (x : Vec3) (j : Fin 3) :
    gradScalar3D f.eval x j = (derivL n j f).eval x := by
  rw [gradScalar3D, (hasFDerivAt_eval hn f x).fderiv]
  simp [sum_apply, Pi.single_apply]

lemma laplacian3D_eval (hn : 2 ≤ n) (f : Hs (n + 2)) (x : Vec3) :
    laplacian3D f.eval x = (lapL n f).eval x := by
  rw [lapL_apply, ← evalL_apply hn, map_sum, laplacian3D]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [funext fun y => gradScalar3D_eval (hn.trans (Nat.le_succ n)) f y j, evalL_apply]
  exact gradScalar3D_eval hn (derivL (n + 1) j f) x j

/-- The product rule in `H^n`. -/
lemma derivL_prodL (hn : 2 ≤ n) (j : Fin 3) (f g : Hs (n + 1)) :
    derivL n j (prodL (hn.trans (Nat.le_succ n)) f g) =
      prodL hn (derivL n j f) (inclL n g) + prodL hn (inclL n f) (derivL n j g) := by
  refine eval_inj hn fun x => ?_
  have h1 : HasFDerivAt (fun y => f.eval y * g.eval y) _ x :=
    (hasFDerivAt_eval hn f x).mul (hasFDerivAt_eval hn g x)
  have h2 : (prodL (hn.trans (Nat.le_succ n)) f g).eval = fun y => f.eval y * g.eval y :=
    funext fun y => eval_prodL _ f g y
  rw [← gradScalar3D_eval hn, eval_add hn, eval_prodL, eval_prodL, eval_inclL, eval_inclL, h2,
    gradScalar3D, HasFDerivAt.fderiv h1]
  simp [sum_apply, Pi.single_apply]
  ring

end HardSphereFluctuations.Proofs.Fluctuation.BackwardFluidAux
