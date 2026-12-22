-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Background.Setting
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-!
# Symbols of elements of `H^s(ℝ³)` and Fourier multipliers
-/

namespace HardSphereFluctuations.Proofs.Background.SobolevAlgebraAux

open scoped BigOperators ENNReal Topology
open MeasureTheory Filter

/-! ### The symbol -/

section Symbol

variable {s t : ℕ}

lemma symbol_memLp (f : Hs s) : MemLp f.symbol 2 (volume : Measure Vec3) := Lp.memLp _

lemma symbol_measurable (f : Hs s) : Measurable f.symbol := (Lp.stronglyMeasurable _).measurable

lemma symbol_neg (f : Hs s) : ∀ᵐ k : Vec3, f.symbol (-k) = starRingEnd ℂ (f.symbol k) := f.2

lemma symbol_add (f g : Hs s) :
    (f + g).symbol =ᵐ[volume] fun k => f.symbol k + g.symbol k := Lp.coeFn_add _ _

lemma symbol_sub (f g : Hs s) :
    (f - g).symbol =ᵐ[volume] fun k => f.symbol k - g.symbol k := Lp.coeFn_sub _ _

lemma symbol_smul (c : ℝ) (f : Hs s) :
    (c • f).symbol =ᵐ[volume] fun k => (c : ℂ) * f.symbol k := by
  have h : (c • f).symbol =ᵐ[volume] fun k => c • f.symbol k := Lp.coeFn_smul _ _
  filter_upwards [h] with k hk
  rw [hk, Complex.real_smul]

lemma symbol_neg' (f : Hs s) : (-f).symbol =ᵐ[volume] fun k => -f.symbol k := Lp.coeFn_neg _

lemma symbol_ext {f g : Hs s} (h : f.symbol =ᵐ[volume] g.symbol) : f = g := Subtype.ext (Lp.ext h)

lemma enorm_eq (f : Hs s) : ‖f‖ₑ = eLpNorm f.symbol 2 (volume : Measure Vec3) :=
  Lp.enorm_def (Subtype.val f : Lp ℂ 2 (volume : Measure Vec3))

lemma norm_eq (f : Hs s) : ‖f‖ = (eLpNorm f.symbol 2 (volume : Measure Vec3)).toReal :=
  Lp.norm_def (Subtype.val f : Lp ℂ 2 (volume : Measure Vec3))

lemma norm_sq_eq (f : Hs s) : ‖f‖ ^ 2 = ∫ k : Vec3, ‖f.symbol k‖ ^ 2 := by
  have h := (symbol_memLp f).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
  have h0 : 0 ≤ ∫ k : Vec3, ‖f.symbol k‖ ^ 2 := integral_nonneg fun k => by positivity
  have h1 : ‖f‖ = Real.sqrt (∫ k : Vec3, ‖f.symbol k‖ ^ 2) := by
    rw [norm_eq, h, ENNReal.toReal_ofReal (by positivity), Real.sqrt_eq_rpow]
    norm_num
  rw [h1, Real.sq_sqrt h0]

lemma norm_le_of_enorm_le {f : Hs s} {C : ℝ} (hC : 0 ≤ C)
    (h : eLpNorm f.symbol 2 (volume : Measure Vec3) ≤ ENNReal.ofReal C) : ‖f‖ ≤ C := by
  rw [norm_eq]
  exact ENNReal.toReal_le_of_le_ofReal hC h

/-- An element of `H^s` from its symbol. -/
noncomputable def ofSymbol (s : ℕ) (φ : Vec3 → ℂ) (hφ : MemLp φ 2 (volume : Measure Vec3))
    (hh : ∀ᵐ k : Vec3, φ (-k) = starRingEnd ℂ (φ k)) : Hs s :=
  ⟨hφ.toLp φ, by
    have h := hφ.coeFn_toLp
    have h' := (Measure.measurePreserving_neg (volume : Measure Vec3)).quasiMeasurePreserving.ae h
    change ∀ᵐ k : Vec3, (hφ.toLp φ) (-k) = starRingEnd ℂ ((hφ.toLp φ) k)
    filter_upwards [h, h', hh] with k h1 h2 h3
    rw [h1, h2, h3]⟩

lemma symbol_ofSymbol (s : ℕ) (φ : Vec3 → ℂ) (hφ : MemLp φ 2 (volume : Measure Vec3))
    (hh : ∀ᵐ k : Vec3, φ (-k) = starRingEnd ℂ (φ k)) :
    (ofSymbol s φ hφ hh).symbol =ᵐ[volume] φ := hφ.coeFn_toLp

end Symbol

/-! ### Fourier multipliers -/

/-- A bounded measurable multiplier with `m(-k) = conj m(k)`. -/
structure IsMultiplier (m : Vec3 → ℂ) (C : ℝ) : Prop where
  meas : Measurable m
  bound : ∀ k, ‖m k‖ ≤ C
  herm : ∀ k, m (-k) = starRingEnd ℂ (m k)

section Multiplier

variable {s t : ℕ} {m : Vec3 → ℂ} {C : ℝ}

lemma IsMultiplier.nonneg (hm : IsMultiplier m C) : 0 ≤ C := (norm_nonneg _).trans (hm.bound 0)

lemma IsMultiplier.memLp (hm : IsMultiplier m C) (f : Hs s) :
    MemLp (fun k => m k * f.symbol k) 2 (volume : Measure Vec3) := by
  refine (symbol_memLp f).of_le_mul (c := C)
    (hm.meas.mul (symbol_measurable f)).aestronglyMeasurable (Eventually.of_forall fun k => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hm.bound k) (norm_nonneg _)

lemma IsMultiplier.herm_mul (hm : IsMultiplier m C) (f : Hs s) :
    ∀ᵐ k : Vec3, m (-k) * f.symbol (-k) = starRingEnd ℂ (m k * f.symbol k) := by
  filter_upwards [symbol_neg f] with k hk
  rw [hk, hm.herm, map_mul]

/-- The element of `H^t` with the symbol `m φ`. -/
noncomputable def IsMultiplier.apply (t : ℕ) (hm : IsMultiplier m C) (f : Hs s) : Hs t :=
  ofSymbol t _ (hm.memLp f) (hm.herm_mul f)

lemma IsMultiplier.symbol_apply (hm : IsMultiplier m C) (f : Hs s) :
    (hm.apply t f).symbol =ᵐ[volume] fun k => m k * f.symbol k :=
  symbol_ofSymbol t _ (hm.memLp f) (hm.herm_mul f)

lemma IsMultiplier.norm_apply_le (hm : IsMultiplier m C) (f : Hs s) : ‖hm.apply t f‖ ≤ C * ‖f‖ := by
  have hC := hm.nonneg
  refine norm_le_of_enorm_le (by positivity) ?_
  rw [eLpNorm_congr_ae (hm.symbol_apply f), ENNReal.ofReal_mul hC, ofReal_norm, enorm_eq]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hm.meas.mul (symbol_measurable f)).aestronglyMeasurable
    (Eventually.of_forall fun k => ?_) 2
  rw [Pi.mul_apply, norm_mul]
  exact mul_le_mul_of_nonneg_right (hm.bound k) (norm_nonneg _)

/-- The multiplier as a bounded linear map `H^s → H^t`. -/
noncomputable def IsMultiplier.clm (s t : ℕ) (hm : IsMultiplier m C) : Hs s →L[ℝ] Hs t :=
  LinearMap.mkContinuous
    { toFun := fun f => hm.apply t f
      map_add' := fun f g => by
        refine symbol_ext ?_
        filter_upwards [hm.symbol_apply (t := t) (f + g), symbol_add (hm.apply t f) (hm.apply t g),
          hm.symbol_apply (t := t) f, hm.symbol_apply (t := t) g, symbol_add f g] with k h1 h2 h3 h4 h5
        rw [h1, h2, h3, h4, h5, mul_add]
      map_smul' := fun c f => by
        refine symbol_ext ?_
        filter_upwards [hm.symbol_apply (t := t) (c • f), symbol_smul c (hm.apply t f),
          hm.symbol_apply (t := t) f, symbol_smul c f] with k h1 h2 h3 h4
        simp only [RingHom.id_apply]
        rw [h1, h2, h3, h4]
        ring } C fun f => hm.norm_apply_le f

lemma IsMultiplier.symbol_clm (hm : IsMultiplier m C) (f : Hs s) :
    (hm.clm s t f).symbol =ᵐ[volume] fun k => m k * f.symbol k := hm.symbol_apply f

/-- Dominated convergence in `H^t` for symbols `M_i φ` with bounded multipliers `M_i → 0`. -/
lemma tendsto_zero_of_symbol {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] (f : Hs s)
    (M : ι → Vec3 → ℂ) (h : ι → Hs t) (C : ℝ)
    (hsym : ∀ i, (h i).symbol =ᵐ[volume] fun k => M i k * f.symbol k)
    (hbound : ∀ᶠ i in l, ∀ k, ‖M i k‖ ≤ C)
    (hlim : ∀ k, Tendsto (fun i => M i k) l (𝓝 0)) : Tendsto h l (𝓝 0) := by
  have hsq : ∀ i, ‖h i‖ ^ 2 = ∫ k : Vec3, ‖M i k * f.symbol k‖ ^ 2 := fun i => by
    rw [norm_sq_eq]
    refine integral_congr_ae ?_
    filter_upwards [hsym i] with k hk
    rw [hk]
  have hint : Integrable (fun k : Vec3 => C ^ 2 * ‖f.symbol k‖ ^ 2) volume :=
    ((symbol_memLp f).integrable_norm_pow (by norm_num)).const_mul _
  have hI : Tendsto (fun i => ∫ k : Vec3, ‖M i k * f.symbol k‖ ^ 2) l (𝓝 (∫ _ : Vec3, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall fun i => ?_)
      (hbound.mono fun i hi => Eventually.of_forall fun k => ?_) hint
      (Eventually.of_forall fun k => ?_)
    · exact (((symbol_measurable (h i)).aestronglyMeasurable.congr (hsym i)).norm.pow 2)
    · rw [Real.norm_of_nonneg (by positivity), norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hi k) 2) (by positivity)
    · have h1 := (((hlim k).mul_const (f.symbol k)).norm).pow 2
      simpa using h1
  rw [integral_zero] at hI
  have h2 := hI.sqrt
  rw [Real.sqrt_zero] at h2
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (h2.congr fun i => ?_)
  rw [← hsq i, Real.sqrt_sq (norm_nonneg _)]

end Multiplier

end HardSphereFluctuations.Proofs.Background.SobolevAlgebraAux
