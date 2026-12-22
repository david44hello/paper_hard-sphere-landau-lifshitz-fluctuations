-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Background.SobolevAlgebra.Unique
public import Mathlib.Analysis.Convolution

@[expose] public section

/-!
# The product on `H^s(ℝ³)`, `s ≥ 2`

The transform of `f g` is a multiple of the convolution of the transforms. Its norm is bounded by
`(1 + |k|²)^{s/2} ≤ 4^{s/2} ((1 + |l|²)^{s/2} + (1 + |k - l|²)^{s/2})` and Young's inequality
`‖u ⋆ v‖₂ ≤ ‖u‖₁ ‖v‖₂`.
-/

namespace HardSphereFluctuations.Proofs.Background.SobolevAlgebraAux

open scoped BigOperators ENNReal Topology
open MeasureTheory Filter

/-! ### Young's inequality -/

lemma lintegral_mul_sq_le (a b : Vec3 → ℝ≥0∞) (ha : Measurable a) (hb : Measurable b) :
    (∫⁻ l, a l * b l) ^ 2 ≤ (∫⁻ l, a l ^ 2) * ∫⁻ l, b l ^ 2 := by
  have hpq : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure Vec3) hpq ha.aemeasurable hb.aemeasurable
  have hs : ∀ X : ℝ≥0∞, (X ^ (1 / (2 : ℝ))) ^ 2 = X := fun X => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  calc (∫⁻ l, a l * b l) ^ 2 ≤ _ := pow_le_pow_left₀ zero_le h 2
    _ = _ := by
      rw [mul_pow, hs, hs]
      norm_num

lemma half_mul_half (a : ℝ≥0∞) : a ^ (1 / 2 : ℝ) * a ^ (1 / 2 : ℝ) = a := by
  rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
  norm_num

lemma conv_sq_le (u v : Vec3 → ℝ≥0∞) (hu : Measurable u) (hv : Measurable v) (k : Vec3) :
    (∫⁻ l, u l * v (k - l)) ^ 2 ≤ (∫⁻ l, u l) * ∫⁻ l, u l * v (k - l) ^ 2 := by
  have hv' : Measurable fun l => v (k - l) := hv.comp (measurable_const.sub measurable_id)
  have h := lintegral_mul_sq_le (fun l => u l ^ (1 / 2 : ℝ)) (fun l => u l ^ (1 / 2 : ℝ) * v (k - l))
    (hu.pow_const _) ((hu.pow_const _).mul hv')
  have h1 : ∀ l, u l ^ (1 / 2 : ℝ) * (u l ^ (1 / 2 : ℝ) * v (k - l)) = u l * v (k - l) := fun l => by
    rw [← mul_assoc, half_mul_half]
  have h2 : ∀ l, (u l ^ (1 / 2 : ℝ)) ^ 2 = u l := fun l => by rw [sq, half_mul_half]
  simp only [h1, mul_pow, h2] at h
  exact h

/-- Young's inequality `L¹ ⋆ L² ⊂ L²`. -/
lemma young_sq (u v : Vec3 → ℝ≥0∞) (hu : Measurable u) (hv : Measurable v) :
    ∫⁻ k, (∫⁻ l, u l * v (k - l)) ^ 2 ≤ (∫⁻ l, u l) ^ 2 * ∫⁻ k, v k ^ 2 := by
  have hm : Measurable fun q : Vec3 × Vec3 => u q.2 * v (q.1 - q.2) ^ 2 :=
    (hu.comp measurable_snd).mul ((hv.comp (measurable_fst.sub measurable_snd)).pow_const 2)
  calc ∫⁻ k, (∫⁻ l, u l * v (k - l)) ^ 2
      ≤ ∫⁻ k, (∫⁻ l, u l) * ∫⁻ l, u l * v (k - l) ^ 2 := lintegral_mono fun k => conv_sq_le u v hu hv k
    _ = (∫⁻ l, u l) * ∫⁻ k, ∫⁻ l, u l * v (k - l) ^ 2 :=
        lintegral_const_mul _ hm.lintegral_prod_right'
    _ = (∫⁻ l, u l) * ∫⁻ l, ∫⁻ k, u l * v (k - l) ^ 2 := by
        rw [lintegral_lintegral_swap hm.aemeasurable]
    _ = (∫⁻ l, u l) * ∫⁻ l, u l * ∫⁻ k, v k ^ 2 := by
        congr 1
        refine lintegral_congr fun l => ?_
        have hvl : Measurable fun k => v (k - l) := hv.comp (measurable_id.sub measurable_const)
        rw [lintegral_const_mul _ (hvl.pow_const 2),
          lintegral_sub_right_eq_self (fun k => v k ^ 2) l]
    _ = _ := by rw [lintegral_mul_const _ hu, sq, mul_assoc]

lemma add_sq_le_four (a b : ℝ≥0∞) : (a + b) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2) := by
  have key : ∀ a b : ℝ≥0∞, a ≤ b → (a + b) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2) := fun a b hab => by
    calc (a + b) ^ 2 ≤ (b + b) ^ 2 := pow_le_pow_left₀ zero_le (add_le_add_left hab b) 2
      _ = 4 * b ^ 2 := by ring
      _ ≤ 4 * (a ^ 2 + b ^ 2) := mul_le_mul_right le_add_self 4
  rcases le_total a b with h | h
  · exact key a b h
  · rw [add_comm a b, add_comm (a ^ 2)]
    exact key b a h

/-! ### The weight inequality -/

lemma normSq3_le_split (k l : Vec3) : normSq3 k ≤ 2 * normSq3 l + 2 * normSq3 (k - l) := by
  simp only [normSq3, dot3, Fin.sum_univ_three, Pi.sub_apply]
  nlinarith [sq_nonneg (k 0 - 2 * l 0), sq_nonneg (k 1 - 2 * l 1), sq_nonneg (k 2 - 2 * l 2)]

lemma wt_inv (s : ℕ) (k : Vec3) : (wt s k)⁻¹ = (1 + normSq3 k) ^ ((s : ℝ) / 2) := by
  rw [wt, Real.rpow_neg (one_add_normSq3_pos k).le, inv_inv]

/-- `(1 + |k|²)^{s/2} ≤ 4^{s/2} ((1 + |l|²)^{s/2} + (1 + |k - l|²)^{s/2})`. -/
lemma wt_inv_le (s : ℕ) (k l : Vec3) :
    (wt s k)⁻¹ ≤ (4 : ℝ) ^ ((s : ℝ) / 2) * ((wt s l)⁻¹ + (wt s (k - l))⁻¹) := by
  rw [wt_inv, wt_inv, wt_inv]
  have hp : 0 ≤ (s : ℝ) / 2 := by positivity
  have hl := one_add_normSq3_pos l
  have hkl := one_add_normSq3_pos (k - l)
  have hsplit := normSq3_le_split k l
  have hA := Real.rpow_nonneg hl.le ((s : ℝ) / 2)
  have hB := Real.rpow_nonneg hkl.le ((s : ℝ) / 2)
  have h4 : 0 ≤ (4 : ℝ) ^ ((s : ℝ) / 2) := by positivity
  rcases le_total (1 + normSq3 l) (1 + normSq3 (k - l)) with h | h
  · calc (1 + normSq3 k) ^ ((s : ℝ) / 2) ≤ (4 * (1 + normSq3 (k - l))) ^ ((s : ℝ) / 2) :=
          Real.rpow_le_rpow (one_add_normSq3_pos k).le (by linarith) hp
      _ = 4 ^ ((s : ℝ) / 2) * (1 + normSq3 (k - l)) ^ ((s : ℝ) / 2) :=
          Real.mul_rpow (by norm_num) hkl.le
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) h4
  · calc (1 + normSq3 k) ^ ((s : ℝ) / 2) ≤ (4 * (1 + normSq3 l)) ^ ((s : ℝ) / 2) :=
          Real.rpow_le_rpow (one_add_normSq3_pos k).le (by linarith) hp
      _ = 4 ^ ((s : ℝ) / 2) * (1 + normSq3 l) ^ ((s : ℝ) / 2) :=
          Real.mul_rpow (by norm_num) hl.le
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) h4

/-! ### The convolution -/

/-- The convolution of two functions. -/
noncomputable def conv (F G : Vec3 → ℂ) (k : Vec3) : ℂ := ∫ l : Vec3, F l * G (k - l)

lemma conv_eq (F G : Vec3 → ℂ) :
    conv F G = MeasureTheory.convolution F G (ContinuousLinearMap.mul ℝ ℂ) volume := rfl

lemma conv_integrable {F G : Vec3 → ℂ} (hF : Integrable F) (hG : Integrable G) :
    Integrable (conv F G) := by
  rw [conv_eq]
  exact hF.integrable_convolution _ hG

lemma expInt_conv {F G : Vec3 → ℂ} (hF : Integrable F) (hG : Integrable G) (x : Vec3) :
    expInt (conv F G) x = expInt F x * expInt G x := by
  have h := integral_convolution (ContinuousLinearMap.mul ℝ ℂ) (μ := (volume : Measure Vec3))
    (ν := volume) (integrable_exp_mul hF x) (integrable_exp_mul hG x)
  rw [ContinuousLinearMap.mul_apply'] at h
  rw [expInt, expInt, expInt, ← h]
  refine integral_congr_ae (Eventually.of_forall fun k => ?_)
  change _ * ∫ l : Vec3, F l * G (k - l) = ∫ l : Vec3, (_ * F l) * (_ * G (k - l))
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun l => ?_)
  have h1 : dot3 k x = dot3 l x + dot3 (k - l) x := by
    rw [← dot3_add_left, add_sub_cancel]
  change _ * (F l * G (k - l)) = (_ * F l) * (_ * G (k - l))
  rw [h1, Complex.ofReal_add, mul_add, Complex.exp_add]
  ring

lemma conv_neg {F G : Vec3 → ℂ} (hF : ∀ᵐ k : Vec3, F (-k) = starRingEnd ℂ (F k))
    (hG : ∀ᵐ k : Vec3, G (-k) = starRingEnd ℂ (G k)) (k : Vec3) :
    conv F G (-k) = starRingEnd ℂ (conv F G k) := by
  rw [conv, conv, ← integral_conj, ← integral_neg_eq_self]
  refine integral_congr_ae ?_
  have hG' := (Measure.measurePreserving_sub_left (volume : Measure Vec3) k).quasiMeasurePreserving.ae hG
  filter_upwards [hF, hG'] with l h1 h2
  rw [map_mul, h1, ← h2, neg_sub]
  congr 2
  abel

lemma enorm_conv_le (F G : Vec3 → ℂ) (k : Vec3) :
    ‖conv F G k‖ₑ ≤ ∫⁻ l : Vec3, ‖F l‖ₑ * ‖G (k - l)‖ₑ := by
  refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq (lintegral_congr fun l => ?_))
  exact enorm_mul _ _

/-! ### The product -/

/-- The symbol of `f g`. -/
noncomputable def prodSym {s : ℕ} (f g : Hs s) (k : Vec3) : ℂ :=
  ((cF * (wt s k)⁻¹ : ℝ) : ℂ) * conv (hatFn f) (hatFn g) k

/-- The constant `(2π)^{-3/2} 4^{s/2}`. -/
noncomputable def cP (s : ℕ) : ℝ := cF * (4 : ℝ) ^ ((s : ℝ) / 2)

lemma cP_nonneg (s : ℕ) : 0 ≤ cP s := mul_nonneg cF_pos.le (by positivity)

lemma prod_integrand_le {s : ℕ} (f g : Hs s) (k l : Vec3) :
    cF * (wt s k)⁻¹ * (‖hatFn f l‖ * ‖hatFn g (k - l)‖) ≤
      cP s * (‖f.symbol l‖ * ‖hatFn g (k - l)‖ + ‖hatFn f l‖ * ‖g.symbol (k - l)‖) := by
  have hl := wt_pos s l
  have hkl := wt_pos s (k - l)
  have h1 : ‖f.symbol l‖ = (wt s l)⁻¹ * ‖hatFn f l‖ := by
    rw [hatFn, norm_mul, Complex.norm_of_nonneg hl.le, inv_mul_cancel_left₀ hl.ne']
  have h2 : ‖g.symbol (k - l)‖ = (wt s (k - l))⁻¹ * ‖hatFn g (k - l)‖ := by
    rw [hatFn, norm_mul, Complex.norm_of_nonneg hkl.le, inv_mul_cancel_left₀ hkl.ne']
  have h3 := mul_le_mul_of_nonneg_left (wt_inv_le s k l) cF_pos.le
  have h4 := mul_le_mul_of_nonneg_right h3
    (mul_nonneg (norm_nonneg (hatFn f l)) (norm_nonneg (hatFn g (k - l))))
  refine h4.trans (le_of_eq ?_)
  rw [h1, h2, cP]
  ring

lemma enorm_prodSym_le {s : ℕ} (f g : Hs s) (k : Vec3) :
    ‖prodSym f g k‖ₑ ≤ ENNReal.ofReal (cP s) *
      ((∫⁻ l : Vec3, ‖hatFn g l‖ₑ * ‖f.symbol (k - l)‖ₑ) +
        ∫⁻ l : Vec3, ‖hatFn f l‖ₑ * ‖g.symbol (k - l)‖ₑ) := by
  have hc : 0 ≤ cF * (wt s k)⁻¹ := mul_nonneg cF_pos.le (inv_nonneg.mpr (wt_pos s k).le)
  have hmg := (hatFn_measurable g).enorm
  have hsub : Measurable fun l : Vec3 => k - l := measurable_const.sub measurable_id
  have hswap : ∫⁻ l : Vec3, ‖hatFn g l‖ₑ * ‖f.symbol (k - l)‖ₑ =
      ∫⁻ l : Vec3, ‖f.symbol l‖ₑ * ‖hatFn g (k - l)‖ₑ := by
    rw [← lintegral_sub_left_eq_self _ k]
    refine lintegral_congr fun l => ?_
    rw [sub_sub_cancel, mul_comm]
  have hmA : Measurable fun l : Vec3 => ‖f.symbol l‖ₑ * ‖hatFn g (k - l)‖ₑ :=
    (symbol_measurable f).enorm.mul (hmg.comp hsub)
  rw [hswap, ← lintegral_add_left hmA,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, prodSym, enorm_mul]
  have h1 : ‖((cF * (wt s k)⁻¹ : ℝ) : ℂ)‖ₑ = ENNReal.ofReal (cF * (wt s k)⁻¹) := by
    rw [← ofReal_norm, Complex.norm_of_nonneg hc]
  rw [h1]
  refine (mul_le_mul_right (enorm_conv_le _ _ k) _).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun l => ?_
  have h := ENNReal.ofReal_le_ofReal (prod_integrand_le f g k l)
  rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_mul (cP_nonneg s), ENNReal.ofReal_add (by positivity)
    (by positivity), ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_mul (norm_nonneg _),
    ENNReal.ofReal_mul (norm_nonneg _)] at h
  simpa only [ofReal_norm] using h

lemma eLpNorm_two_sq {φ : Vec3 → ℂ} (hφ : AEStronglyMeasurable φ volume) :
    eLpNorm φ 2 (volume : Measure Vec3) ^ 2 = ∫⁻ k : Vec3, ‖φ k‖ₑ ^ 2 := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) hφ
  simpa using h

lemma prodSym_aesm {s : ℕ} (hs : 2 ≤ s) (f g : Hs s) :
    AEStronglyMeasurable (prodSym f g) (volume : Measure Vec3) := by
  have h1 : Continuous fun k : Vec3 => ((cF * (wt s k)⁻¹ : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_const.mul
      ((continuous_wt s).inv₀ fun k => (wt_pos s k).ne'))
  exact h1.aestronglyMeasurable.mul
    (conv_integrable (hatFn_integrable hs f) (hatFn_integrable hs g)).aestronglyMeasurable

/-- The constant of the product. -/
noncomputable def cM (s : ℕ) : ℝ := 3 * cP s * wtNorm s

lemma cM_nonneg (s : ℕ) : 0 ≤ cM s :=
  mul_nonneg (mul_nonneg (by norm_num) (cP_nonneg s)) ENNReal.toReal_nonneg

lemma lintegral_prodSym_sq_le {s : ℕ} (hs : 2 ≤ s) (f g : Hs s) :
    ∫⁻ k : Vec3, ‖prodSym f g k‖ₑ ^ 2 ≤ (ENNReal.ofReal (cM s) * (‖f‖ₑ * ‖g‖ₑ)) ^ 2 := by
  have hsf : ∀ f : Hs s, ∫⁻ k : Vec3, ‖f.symbol k‖ₑ ^ 2 = ‖f‖ₑ ^ 2 := fun f => by
    rw [enorm_eq, eLpNorm_two_sq (symbol_memLp f).aestronglyMeasurable]
  set P := ENNReal.ofReal (cP s) with hP
  set W := ENNReal.ofReal (wtNorm s) with hW
  have hY : ∀ f g : Hs s, ∫⁻ k : Vec3, (∫⁻ l : Vec3, ‖hatFn g l‖ₑ * ‖f.symbol (k - l)‖ₑ) ^ 2 ≤
      (W * ‖g‖ₑ) ^ 2 * ‖f‖ₑ ^ 2 := fun f g => by
    refine (young_sq _ (fun k => ‖f.symbol k‖ₑ) (hatFn_measurable g).enorm (symbol_measurable f).enorm).trans ?_
    rw [hsf f]
    exact mul_le_mul_left (pow_le_pow_left₀ zero_le (lintegral_hatFn_le hs g) 2) _
  have hmA : Measurable fun k : Vec3 => (∫⁻ l : Vec3, ‖hatFn g l‖ₑ * ‖f.symbol (k - l)‖ₑ) ^ 2 := by
    have hm : Measurable fun q : Vec3 × Vec3 => ‖hatFn g q.2‖ₑ * ‖f.symbol (q.1 - q.2)‖ₑ :=
      ((hatFn_measurable g).enorm.comp measurable_snd).mul
        ((symbol_measurable f).enorm.comp (measurable_fst.sub measurable_snd))
    exact hm.lintegral_prod_right'.pow_const 2
  calc ∫⁻ k : Vec3, ‖prodSym f g k‖ₑ ^ 2
      ≤ ∫⁻ k : Vec3, (P ^ 2 * 4) * ((∫⁻ l : Vec3, ‖hatFn g l‖ₑ * ‖f.symbol (k - l)‖ₑ) ^ 2 +
          (∫⁻ l : Vec3, ‖hatFn f l‖ₑ * ‖g.symbol (k - l)‖ₑ) ^ 2) := by
        refine lintegral_mono fun k => ?_
        refine (pow_le_pow_left₀ zero_le (enorm_prodSym_le f g k) 2).trans ?_
        rw [mul_pow, mul_assoc]
        exact mul_le_mul_right (add_sq_le_four _ _) _
    _ = (P ^ 2 * 4) * ((∫⁻ k : Vec3, (∫⁻ l : Vec3, ‖hatFn g l‖ₑ * ‖f.symbol (k - l)‖ₑ) ^ 2) +
          ∫⁻ k : Vec3, (∫⁻ l : Vec3, ‖hatFn f l‖ₑ * ‖g.symbol (k - l)‖ₑ) ^ 2) := by
        rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
          (by norm_num)), lintegral_add_left hmA]
    _ ≤ (P ^ 2 * 4) * ((W * ‖g‖ₑ) ^ 2 * ‖f‖ₑ ^ 2 + (W * ‖f‖ₑ) ^ 2 * ‖g‖ₑ ^ 2) :=
        mul_le_mul_right (add_le_add (hY f g) (hY g f)) _
    _ = 8 * (P * W * (‖f‖ₑ * ‖g‖ₑ)) ^ 2 := by ring
    _ ≤ 9 * (P * W * (‖f‖ₑ * ‖g‖ₑ)) ^ 2 := mul_le_mul_left (by norm_num) _
    _ = _ := by
        have h3 : ENNReal.ofReal (cM s) = 3 * P * W := by
          rw [cM, ENNReal.ofReal_mul (mul_nonneg (by norm_num) (cP_nonneg s)),
            ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
        rw [h3]
        ring

lemma eLpNorm_prodSym_le {s : ℕ} (hs : 2 ≤ s) (f g : Hs s) :
    eLpNorm (prodSym f g) 2 (volume : Measure Vec3) ≤ ENNReal.ofReal (cM s * ‖f‖ * ‖g‖) := by
  have h := lintegral_prodSym_sq_le hs f g
  rw [← eLpNorm_two_sq (prodSym_aesm hs f g)] at h
  rw [mul_assoc, ENNReal.ofReal_mul (cM_nonneg s), ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm,
    ofReal_norm]
  exact (ENNReal.pow_le_pow_left_iff two_ne_zero).mp h

lemma prodSym_memLp {s : ℕ} (hs : 2 ≤ s) (f g : Hs s) :
    MemLp (prodSym f g) 2 (volume : Measure Vec3) :=
  (eLpNorm_prodSym_le hs f g).trans_lt ENNReal.ofReal_lt_top

lemma prodSym_neg {s : ℕ} (f g : Hs s) (k : Vec3) :
    prodSym f g (-k) = starRingEnd ℂ (prodSym f g k) := by
  rw [prodSym, prodSym, conv_neg (hatFn_neg f) (hatFn_neg g), wt_neg, map_mul, Complex.conj_ofReal]

/-- The product `f g` in `H^s`. -/
noncomputable def prodEl {s : ℕ} (hs : 2 ≤ s) (f g : Hs s) : Hs s :=
  ofSymbol s (prodSym f g) (prodSym_memLp hs f g) (Eventually.of_forall (prodSym_neg f g))

lemma norm_prodEl_le {s : ℕ} (hs : 2 ≤ s) (f g : Hs s) : ‖prodEl hs f g‖ ≤ cM s * ‖f‖ * ‖g‖ := by
  have hc := cM_nonneg s
  refine norm_le_of_enorm_le (by positivity) ?_
  rw [prodEl, eLpNorm_congr_ae (symbol_ofSymbol s _ _ _)]
  exact eLpNorm_prodSym_le hs f g

lemma eval_prodEl {s : ℕ} (hs : 2 ≤ s) (f g : Hs s) (x : Vec3) :
    (prodEl hs f g).eval x = f.eval x * g.eval x := by
  have h : hatFn (prodEl hs f g) =ᵐ[volume] fun k => (cF : ℂ) * conv (hatFn f) (hatFn g) k := by
    filter_upwards [symbol_ofSymbol s _ (prodSym_memLp hs f g) (Eventually.of_forall (prodSym_neg f g))]
      with k hk
    have h0 : (wt s k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (wt_pos s k).ne'
    rw [hatFn, prodEl, hk, prodSym]
    push_cast
    field_simp
  rw [eval_eq, eval_eq, eval_eq, expInt_congr h, expInt_const_mul,
    expInt_conv (hatFn_integrable hs f) (hatFn_integrable hs g), Complex.re_ofReal_mul, Complex.mul_re,
    expInt_im (hatFn_neg f), expInt_im (hatFn_neg g)]
  ring

/-- The product as a bounded bilinear map. -/
noncomputable def prodL {s : ℕ} (hs : 2 ≤ s) : Hs s →L[ℝ] Hs s →L[ℝ] Hs s :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (prodEl hs)
      (fun f f' g => eval_inj hs fun x => by
        simp only [eval_add hs, eval_prodEl]; ring)
      (fun c f g => eval_inj hs fun x => by
        simp only [eval_smul, eval_prodEl]; ring)
      (fun f g g' => eval_inj hs fun x => by
        simp only [eval_add hs, eval_prodEl]; ring)
      (fun c f g => eval_inj hs fun x => by
        simp only [eval_smul, eval_prodEl]; ring)) (cM s) fun f g => norm_prodEl_le hs f g

lemma eval_prodL {s : ℕ} (hs : 2 ≤ s) (f g : Hs s) (x : Vec3) :
    (prodL hs f g).eval x = f.eval x * g.eval x := eval_prodEl hs f g x

end HardSphereFluctuations.Proofs.Background.SobolevAlgebraAux
