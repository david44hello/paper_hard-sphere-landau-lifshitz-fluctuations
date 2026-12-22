-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.MildEnergySolution.Slices
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic

@[expose] public section

/-!
# Continuity in time from the integrated equation along free flights

At a fixed velocity the free flight is a translation in `x`. So the integrated equation compares
`h_s(·, v)` with a translate of `h_{s₀}(·, v)`, up to an error of size `|s - s₀|` in `H¹(dx)`.
-/

namespace HardSphereFluctuations.Lemma62.MildEvolution.MildEnergySolutionAux

open scoped BigOperators ENNReal
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62

/-! ### Time integrals in `L²(dx)` -/

lemma sq_lintegral_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ≥0∞}
    (hf : AEMeasurable f μ) : (∫⁻ a, f a ∂μ) ^ 2 ≤ μ univ * ∫⁻ a, f a ^ 2 ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf
    (aemeasurable_const (b := (1 : ℝ≥0∞)))
  have hr : ∀ y : ℝ≥0∞, (y ^ (1 / (2 : ℝ))) ^ 2 = y := fun y => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul] at h
  calc (∫⁻ a, f a ∂μ) ^ 2 ≤ ((∫⁻ a, f a ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) *
        μ univ ^ (1 / (2 : ℝ))) ^ 2 := pow_le_pow_left' h 2
    _ = μ univ * ∫⁻ a, f a ^ (2 : ℝ) ∂μ := by rw [mul_pow, hr, hr, mul_comm]
    _ = _ := by
        congr 1
        exact lintegral_congr fun a => by norm_cast

lemma ofReal_sq_eq_enorm (y : ℝ) : ENNReal.ofReal (y ^ 2) = ‖y‖ₑ ^ 2 := by
  rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg _), ← Real.enorm_eq_ofReal_abs]

/-- The norm in `L²(dx)` of a time integral. -/
lemma lintegral_sq_intervalIntegral_le {a b B : ℝ} {u : ℝ → Vec3 → ℝ}
    (hu : Measurable (Function.uncurry u))
    (hB : ∀ r ∈ uIoc a b, ∫⁻ x : Vec3, ENNReal.ofReal (u r x ^ 2) ≤ ENNReal.ofReal B) :
    ∫⁻ x : Vec3, ENNReal.ofReal ((∫ r in a..b, u r x) ^ 2) ≤
      ENNReal.ofReal |b - a| * (ENNReal.ofReal |b - a| * ENNReal.ofReal B) := by
  have hvol : (volume.restrict (uIoc a b)) univ = ENNReal.ofReal |b - a| := by
    rw [Measure.restrict_apply_univ, Real.volume_uIoc]
  have hux : ∀ x, Measurable fun r => u r x := fun x => hu.comp (measurable_id.prodMk measurable_const)
  have hpt : ∀ x : Vec3, ENNReal.ofReal ((∫ r in a..b, u r x) ^ 2) ≤
      ENNReal.ofReal |b - a| * ∫⁻ r in uIoc a b, ENNReal.ofReal (u r x ^ 2) := fun x => by
    have h1 : ‖∫ r in a..b, u r x‖ₑ ≤ ∫⁻ r in uIoc a b, ‖u r x‖ₑ := by
      have h2 : ‖∫ r in a..b, u r x‖ₑ = ‖∫ r in uIoc a b, u r x‖ₑ := by
        rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs, ← Real.norm_eq_abs,
          ← Real.norm_eq_abs, intervalIntegral.norm_intervalIntegral_eq]
      rw [h2]
      exact enorm_integral_le_lintegral_enorm _
    rw [ofReal_sq_eq_enorm]
    refine (pow_le_pow_left' h1 2).trans ((sq_lintegral_le (hux x).enorm.aemeasurable).trans_eq ?_)
    rw [hvol]
    simp only [ofReal_sq_eq_enorm]
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine mul_le_mul_right ?_ _
  have hm : Measurable (Function.uncurry fun (x : Vec3) (r : ℝ) => ENNReal.ofReal (u r x ^ 2)) :=
    ((hu.comp measurable_swap).pow_const 2).ennreal_ofReal
  rw [lintegral_lintegral_swap hm.aemeasurable]
  refine (setLIntegral_mono' measurableSet_uIoc hB).trans_eq ?_
  rw [lintegral_const, hvol, mul_comm]

/-! ### Translations in `L²(dx)` -/

/-- Translations are strongly continuous in `L²(dx)`. -/
lemma tendsto_translate {p : Vec3 → ℝ} (hp : Measurable p)
    (hfin : ∫⁻ x : Vec3, ENNReal.ofReal (p x ^ 2) < ⊤) :
    Tendsto (fun y : Vec3 => ∫⁻ x : Vec3, ENNReal.ofReal ((p (x + y) - p x) ^ 2)) (𝓝 0) (𝓝 0) := by
  have hmem : MemLp p 2 (volume : Measure Vec3) := by
    change eLpNorm p 2 volume < ⊤
    rw [← Operators.eLpNorm_two_sq hp.aestronglyMeasurable] at hfin
    by_contra hc
    rw [top_le_iff.mp (not_lt.mp hc)] at hfin
    simp at hfin
  let tr : Vec3 → C(Vec3, Vec3) := fun y => ⟨fun x => x + y, by fun_prop⟩
  have htr : Continuous tr := ContinuousMap.continuous_of_continuous_uncurry _
    (show Continuous fun q : Vec3 × Vec3 => q.2 + q.1 by fun_prop)
  have hmp : ∀ y, MeasurePreserving (tr y) (volume : Measure Vec3) volume := fun y =>
    measurePreserving_add_right volume y
  have hF : Continuous fun y => Lp.compMeasurePreserving (tr y) (hmp y) (hmem.toLp p) :=
    Continuous.compMeasurePreservingLp continuous_const htr hmp (by norm_num)
  have hG : ∀ y : Vec3, ∫⁻ x : Vec3, ENNReal.ofReal ((p (x + y) - p x) ^ 2) =
      ‖Lp.compMeasurePreserving (tr y) (hmp y) (hmem.toLp p) - hmem.toLp p‖ₑ ^ 2 := fun y => by
    rw [Lp.enorm_def, Operators.eLpNorm_two_sq (Lp.aestronglyMeasurable _)]
    refine lintegral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (Lp.compMeasurePreserving (tr y) (hmp y) (hmem.toLp p))
      (hmem.toLp p), Lp.coeFn_compMeasurePreserving (hmem.toLp p) (hmp y), hmem.coeFn_toLp,
      (hmp y).quasiMeasurePreserving.ae hmem.coeFn_toLp] with x h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, h3, Function.comp_apply, h4]
    rfl
  have hGc : Continuous fun y : Vec3 => ∫⁻ x : Vec3, ENNReal.ofReal ((p (x + y) - p x) ^ 2) := by
    simp only [hG]
    exact (ENNReal.continuous_pow 2).comp (hF.sub continuous_const).enorm
  have h0 := hGc.tendsto 0
  simpa using h0

/-- Convergence of one component at a fixed velocity. Here `w` is the velocity in units of `κ`. -/
lemma slice_tendsto {t c B s₀ : ℝ} {w : Vec3} {P A : ℝ → Vec3 → ℝ}
    (hPm : Measurable (P s₀)) (hPfin : ∫⁻ x : Vec3, ENNReal.ofReal (P s₀ x ^ 2) < ⊤)
    (hAm : Measurable (Function.uncurry A))
    (hA : ∀ r, ∫⁻ x : Vec3, ENNReal.ofReal (A r x ^ 2) ≤ ENNReal.ofReal B)
    (hP : ∀ s ∈ Icc (0 : ℝ) t, ∀ x, P s x =
      P s₀ (x + (s₀ - s) • w) + c * ∫ r in s..s₀, A r (x + (r - s) • w)) :
    Tendsto (fun s => ∫⁻ x : Vec3, ENNReal.ofReal ((P s x - P s₀ x) ^ 2))
      (𝓝[Icc (0 : ℝ) t] s₀) (𝓝 0) := by
  set T : Vec3 → ℝ≥0∞ := fun y => ∫⁻ x : Vec3, ENNReal.ofReal ((P s₀ (x + y) - P s₀ x) ^ 2) with hT
  have hle : ∀ s ∈ Icc (0 : ℝ) t, ∫⁻ x : Vec3, ENNReal.ofReal ((P s x - P s₀ x) ^ 2) ≤
      ENNReal.ofReal 2 * T ((s₀ - s) • w) + ENNReal.ofReal (2 * c ^ 2) *
        (ENNReal.ofReal |s₀ - s| * (ENNReal.ofReal |s₀ - s| * ENNReal.ofReal B)) := by
    intro s hs
    have hu : Measurable (Function.uncurry fun (r : ℝ) (x : Vec3) => A r (x + (r - s) • w)) := by
      have h1 : Measurable fun q : ℝ × Vec3 => (q.1, q.2 + (q.1 - s) • w) := by fun_prop
      exact hAm.comp h1
    have hB : ∀ r ∈ uIoc s s₀, ∫⁻ x : Vec3, ENNReal.ofReal (A r (x + (r - s) • w) ^ 2) ≤
        ENNReal.ofReal B := fun r _ =>
      (lintegral_add_right_eq_self (fun x => ENNReal.ofReal (A r x ^ 2)) _).trans_le (hA r)
    have h1 := lintegral_sq_intervalIntegral_le hu hB
    have hm : Measurable fun x : Vec3 =>
        ENNReal.ofReal ((P s₀ (x + (s₀ - s) • w) - P s₀ x) ^ 2) :=
      (((hPm.comp (measurable_id.add_const _)).sub hPm).pow_const 2).ennreal_ofReal
    refine le_trans ?_ (add_le_add_right (mul_le_mul_right h1 (ENNReal.ofReal (2 * c ^ 2))) _)
    rw [hT, ← lintegral_const_mul _ hm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_add_left (hm.const_mul _)]
    refine lintegral_mono fun x => ?_
    rw [← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hP s hs x]
    nlinarith [sq_nonneg (P s₀ (x + (s₀ - s) • w) - P s₀ x -
      c * ∫ r in s..s₀, A r (x + (r - s) • w))]
  have hlim : Tendsto (fun s : ℝ => ENNReal.ofReal 2 * T ((s₀ - s) • w) + ENNReal.ofReal (2 * c ^ 2) *
      (ENNReal.ofReal |s₀ - s| * (ENNReal.ofReal |s₀ - s| * ENNReal.ofReal B)))
      (𝓝[Icc (0 : ℝ) t] s₀) (𝓝 0) := by
    have hy : Tendsto (fun s : ℝ => (s₀ - s) • w) (𝓝[Icc (0 : ℝ) t] s₀) (𝓝 0) := by
      have h1 : Continuous fun s : ℝ => (s₀ - s) • w := by fun_prop
      have h2 := h1.tendsto s₀
      rw [sub_self, zero_smul] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    have ha : Tendsto (fun s : ℝ => ENNReal.ofReal |s₀ - s|) (𝓝[Icc (0 : ℝ) t] s₀) (𝓝 0) := by
      have h1 : Continuous fun s : ℝ => ENNReal.ofReal |s₀ - s| :=
        ENNReal.continuous_ofReal.comp (by fun_prop)
      have h2 := h1.tendsto s₀
      rw [sub_self, abs_zero, ENNReal.ofReal_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    have h1 := ENNReal.Tendsto.const_mul ((tendsto_translate hPm hPfin).comp hy)
      (Or.inr (ENNReal.ofReal_ne_top (r := 2)))
    have h2 := ENNReal.Tendsto.mul_const ha (Or.inr (ENNReal.ofReal_ne_top (r := B)))
    rw [zero_mul] at h2
    have h3 := ENNReal.Tendsto.mul ha (Or.inr ENNReal.zero_ne_top) h2 (Or.inr ENNReal.zero_ne_top)
    rw [zero_mul] at h3
    have h4 := ENNReal.Tendsto.const_mul h3 (Or.inr (ENNReal.ofReal_ne_top (r := 2 * c ^ 2)))
    have h5 := h1.add h4
    rw [mul_zero, mul_zero, add_zero] at h5
    exact h5
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun s => zero_le) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs using hle s hs

/-! ### Derivatives in `x` with a parameter -/

lemma hasDerivAt_line {h : Vec3 → Vec3 → ℝ} (hh : IsC1X h) (j : Fin 3) (z v : Vec3) (ε : ℝ) :
    HasDerivAt (fun η : ℝ => h (z + η • Pi.single j (1 : ℝ)) v)
      (gradX h j (z + ε • Pi.single j (1 : ℝ)) v) ε := by
  have h1 : HasDerivAt (fun η : ℝ => z + η • (Pi.single j (1 : ℝ) : Vec3)) (Pi.single j (1 : ℝ)) ε := by
    simpa using ((hasDerivAt_id ε).smul_const (Pi.single j (1 : ℝ) : Vec3)).const_add z
  have h2 := (hasFDerivAt_slice hh (z + ε • Pi.single j (1 : ℝ)) v).comp_hasDerivAt ε h1
  rwa [diffX_apply] at h2

lemma measurable_gradX_param {a : ℝ → Vec3 → Vec3 → ℝ}
    (hm : Measurable fun q : ℝ × Vec3 × Vec3 => a q.1 q.2.1 q.2.2) (hC : ∀ r, IsC1X (a r))
    (j : Fin 3) : Measurable fun q : ℝ × Vec3 × Vec3 => gradX (a q.1) j q.2.1 q.2.2 := by
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε : Tendsto ε atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => (Nat.one_div_pos_of_nat (α := ℝ)).ne'⟩
  refine measurable_of_tendsto_metrizable (f := fun (n : ℕ) (q : ℝ × Vec3 × Vec3) =>
    (ε n)⁻¹ • (a q.1 (q.2.1 + ε n • Pi.single j (1 : ℝ)) q.2.2 - a q.1 q.2.1 q.2.2))
    (fun n => ?_) (tendsto_pi_nhds.mpr fun q => ?_)
  · have h1 : Measurable fun q : ℝ × Vec3 × Vec3 =>
        (q.1, q.2.1 + ε n • (Pi.single j (1 : ℝ) : Vec3), q.2.2) := by fun_prop
    exact measurable_const.mul ((hm.comp h1).sub hm)
  · have h1 := (hasDerivAt_line (hC q.1) j q.2.1 q.2.2 0).tendsto_slope_zero.comp hε
    simpa [Function.comp_def] using h1

/-! ### The integrated equation -/

/-- `h` solves the integrated equation with source `a` along free flights on `[0, t]`. -/
structure IsDuhamel (κ t b C b' C' : ℝ) (h a : ℝ → Vec3 → Vec3 → ℝ) : Prop where
  growth : ∀ r, HasGaussianGrowth b C (h r)
  growth_src : ∀ r, HasGaussianGrowth b' C' (a r)
  measurable : Measurable fun q : ℝ × Vec3 × Vec3 => h q.1 q.2.1 q.2.2
  measurable_src : Measurable fun q : ℝ × Vec3 × Vec3 => a q.1 q.2.1 q.2.2
  eq : ∀ s ∈ Icc (0 : ℝ) t, ∀ s' ∈ Icc (0 : ℝ) t, ∀ x v : Vec3,
    h s x v = h s' (x + ((s' - s) / κ) • v) v +
      (κ ^ 2)⁻¹ * ∫ r in s..s', a r (x + ((r - s) / κ) • v) v

section Duhamel

variable {κ t b C b' C' : ℝ} {h a : ℝ → Vec3 → Vec3 → ℝ} (H : IsDuhamel κ t b C b' C' h a)

include H

/-- The integrated equation for the gradient. -/
lemma IsDuhamel.eq_grad (j : Fin 3) {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) t) (hs' : s' ∈ Icc (0 : ℝ) t)
    (x v : Vec3) :
    gradX (h s) j x v = gradX (h s') j (x + ((s' - s) / κ) • v) v +
      (κ ^ 2)⁻¹ * ∫ r in s..s', gradX (a r) j (x + ((r - s) / κ) • v) v := by
  set e : Vec3 := Pi.single j (1 : ℝ) with he
  have hC := fun r => isC1X_of_growth (H.growth_src r)
  have hswap : ∀ (η d : ℝ), x + η • e + d • v = x + d • v + η • e := fun η d => by abel
  have h1 : HasDerivAt (fun η : ℝ => h s (x + η • e) v) (gradX (h s) j x v) 0 := by
    simpa using hasDerivAt_line (isC1X_of_growth (H.growth s)) j x v 0
  have h2 : HasDerivAt (fun η : ℝ => h s' (x + η • e + ((s' - s) / κ) • v) v)
      (gradX (h s') j (x + ((s' - s) / κ) • v) v) 0 := by
    simp only [hswap]
    simpa using hasDerivAt_line (isC1X_of_growth (H.growth s')) j (x + ((s' - s) / κ) • v) v 0
  have hmF : ∀ η : ℝ, Measurable fun r : ℝ => a r (x + η • e + ((r - s) / κ) • v) v := fun η => by
    have h3 : Measurable fun r : ℝ => (r, x + η • e + ((r - s) / κ) • v, v) := by fun_prop
    exact H.measurable_src.comp h3
  have hmF' : Measurable fun r : ℝ => gradX (a r) j (x + (0 : ℝ) • e + ((r - s) / κ) • v) v := by
    have h3 : Measurable fun r : ℝ => (r, x + (0 : ℝ) • e + ((r - s) / κ) • v, v) := by fun_prop
    exact (measurable_gradX_param H.measurable_src hC j).comp h3
  have hcI : IntervalIntegrable (fun _ : ℝ => C' * Real.exp (b' * normSq3 v)) volume s s' :=
    intervalIntegrable_const
  have h3 := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (η r : ℝ) => a r (x + η • e + ((r - s) / κ) • v) v)
    (F' := fun (η r : ℝ) => gradX (a r) j (x + η • e + ((r - s) / κ) • v) v)
    (x₀ := (0 : ℝ)) (s := univ) (a := s) (b := s') (μ := volume)
    (bound := fun _ => C' * Real.exp (b' * normSq3 v)) univ_mem
    (Eventually.of_forall fun η => (hmF η).aestronglyMeasurable)
    (hcI.mono_fun (hmF 0).aestronglyMeasurable (ae_of_all _ fun r => by
      simp only [Real.norm_eq_abs]
      exact ((H.growth_src r).bound _ v).trans (le_abs_self _)))
    hmF'.aestronglyMeasurable
    (ae_of_all _ fun r _ η _ => (H.growth_src r).bound_grad j _ v) hcI
    (ae_of_all _ fun r _ η _ => by
      simp only [hswap]
      exact hasDerivAt_line (hC r) j _ v η)
  have h4 := h2.add (h3.2.const_mul (κ ^ 2)⁻¹)
  have h5 : (fun η : ℝ => h s (x + η • e) v) = fun η : ℝ => h s' (x + η • e + ((s' - s) / κ) • v) v +
      (κ ^ 2)⁻¹ * ∫ r in s..s', a r (x + η • e + ((r - s) / κ) • v) v :=
    funext fun η => H.eq s hs s' hs' _ v
  rw [h5] at h1
  have h6 := h1.unique h4
  simpa using h6

end Duhamel

/-! ### Convergence in the energy norm -/

lemma sq_add_le_two (a b : ℝ) : (a - b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a + b)]

lemma gradX_sub {f g : Vec3 → Vec3 → ℝ} (hf : IsC1X f) (hg : IsC1X g) (j : Fin 3) (x v : Vec3) :
    gradX (fun x v => f x v - g x v) j x v = gradX f j x v - gradX g j x v := by
  rw [Operators.gradX_eq_of_hasFDerivAt (h := fun x v => f x v - g x v)
    ((hasFDerivAt_slice hf x v).sub (hasFDerivAt_slice hg x v)) j, _root_.sub_apply, diffX_apply,
    diffX_apply]

/-- The class of functions with Gaussian growth is closed under differences. -/
lemma growth_sub {b C : ℝ} {f g : Vec3 → Vec3 → ℝ} (hf : HasGaussianGrowth b C f)
    (hg : HasGaussianGrowth b C g) :
    HasGaussianGrowth b (2 * C) fun x v => f x v - g x v := by
  have hf1 := isC1X_of_growth hf
  have hg1 := isC1X_of_growth hg
  have hgr := gradX_sub hf1 hg1
  have hb : ∀ {a b E : ℝ}, |a| ≤ C * E → |b| ≤ C * E → |a - b| ≤ 2 * C * E := fun {a b E} h1 h2 => by
    have h3 := abs_sub a b
    linarith
  have hint : ∀ {p q : Vec3 → ℝ}, Continuous p → Continuous q → Integrable (fun x => p x ^ 2) →
      Integrable (fun x => q x ^ 2) → Integrable (fun x => (p x - q x) ^ 2) ∧
        ∫ x, (p x - q x) ^ 2 ≤ 2 * (∫ x, p x ^ 2) + 2 * ∫ x, q x ^ 2 := by
    intro p q hp hq hpI hqI
    have hd := (hpI.const_mul 2).add (hqI.const_mul 2)
    have hI : Integrable fun x => (p x - q x) ^ 2 := by
      refine hd.mono' ((hp.sub hq).pow 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact sq_add_le_two _ _
    refine ⟨hI, ?_⟩
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hpI.const_mul 2) (hqI.const_mul 2)]
    exact integral_mono hI hd fun x => sq_add_le_two _ _
  have hsl : ∀ {k : Vec3 → Vec3 → ℝ}, Continuous (Function.uncurry k) → ∀ v,
      Continuous fun x => k x v := fun hk v => hk.comp (continuous_id.prodMk continuous_const)
  have i0 := fun v => hint (hsl hf.continuous v) (hsl hg.continuous v) (hf.integrable_sq v)
    (hg.integrable_sq v)
  have ij := fun j v => hint (hsl (hf.continuous_grad j) v) (hsl (hg.continuous_grad j) v)
    (hf.integrable_sq_grad j v) (hg.integrable_sq_grad j v)
  refine ⟨hf.continuous.sub hg.continuous, fun v => (hf.contDiff v).sub (hg.contDiff v),
    fun j => ?_, fun x v => hb (hf.bound x v) (hg.bound x v), fun j x v => ?_, fun v => (i0 v).1,
    fun j v => ?_, fun v => ?_⟩
  · exact ((hf.continuous_grad j).sub (hg.continuous_grad j)).congr fun p => (hgr j p.1 p.2).symm
  · rw [hgr]
    exact hb (hf.bound_grad j x v) (hg.bound_grad j x v)
  · simp only [hgr]
    exact (ij j v).1
  · simp only [hgr]
    have h1 := hf.bound_sq v
    have h2 := hg.bound_sq v
    have h3 : ∑ j : Fin 3, ∫ x : Vec3, (gradX f j x v - gradX g j x v) ^ 2 ≤
        2 * (∑ j : Fin 3, ∫ x : Vec3, gradX f j x v ^ 2) +
          2 * ∑ j : Fin 3, ∫ x : Vec3, gradX g j x v ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ => (ij j v).2
    have h4 := (i0 v).2
    calc _ ≤ 2 * (C * Real.exp (b * normSq3 v)) ^ 2 + 2 * (C * Real.exp (b * normSq3 v)) ^ 2 := by
          linarith
      _ = _ := by ring

lemma sliceSq_le_of_growth {b C : ℝ} {h : Vec3 → Vec3 → ℝ} (hh : HasGaussianGrowth b C h)
    (v : Vec3) : sliceSq h v ≤ ENNReal.ofReal ((C * Real.exp (b * normSq3 v)) ^ 2) ∧
      ∀ j, sliceSq (gradX h j) v ≤ ENNReal.ofReal ((C * Real.exp (b * normSq3 v)) ^ 2) := by
  have h1 := sliceH1_le_of_growth hh v
  refine ⟨le_self_add.trans h1, fun j => le_trans ?_ h1⟩
  exact (Finset.single_le_sum (f := fun j => sliceSq (gradX h j) v) (fun _ _ => zero_le)
    (Finset.mem_univ j)).trans le_add_self

section Conv

variable {κ t b C b' C' : ℝ} {h a : ℝ → Vec3 → Vec3 → ℝ} (H : IsDuhamel κ t b C b' C' h a)

include H

/-- Convergence in `H¹(dx)` at every velocity. -/
lemma IsDuhamel.sliceH1_tendsto {s₀ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) t) (v : Vec3) :
    Tendsto (fun s => sliceH1 (fun x v => h s x v - h s₀ x v) v) (𝓝[Icc (0 : ℝ) t] s₀) (𝓝 0) := by
  have hC := fun r => isC1X_of_growth (H.growth r)
  have hCa := fun r => isC1X_of_growth (H.growth_src r)
  have hw : ∀ (d : ℝ), (d / κ) • v = d • (κ⁻¹ • v) := fun d => by rw [smul_smul, div_eq_mul_inv]
  have hsec : Measurable fun q : ℝ × Vec3 => (q.1, q.2, v) := by fun_prop
  have hv : Measurable fun x : Vec3 => (x, v) := by fun_prop
  have t0 : Tendsto (fun s => sliceSq (fun x v => h s x v - h s₀ x v) v)
      (𝓝[Icc (0 : ℝ) t] s₀) (𝓝 0) := by
    refine slice_tendsto (P := fun s x => h s x v) (A := fun r x => a r x v) (c := (κ ^ 2)⁻¹)
      (w := κ⁻¹ • v) (B := (C' * Real.exp (b' * normSq3 v)) ^ 2)
      ((hC s₀).continuous.measurable.comp hv)
      (((sliceSq_le_of_growth (H.growth s₀) v).1).trans_lt ENNReal.ofReal_lt_top)
      (H.measurable_src.comp hsec) (fun r => (sliceSq_le_of_growth (H.growth_src r) v).1)
      fun s hs x => ?_
    have h1 := H.eq s hs s₀ hs₀ x v
    simpa only [hw] using h1
  have tj : ∀ j, Tendsto (fun s => sliceSq (gradX (fun x v => h s x v - h s₀ x v) j) v)
      (𝓝[Icc (0 : ℝ) t] s₀) (𝓝 0) := fun j => by
    have e1 : ∀ s, sliceSq (gradX (fun x v => h s x v - h s₀ x v) j) v =
        ∫⁻ x : Vec3, ENNReal.ofReal ((gradX (h s) j x v - gradX (h s₀) j x v) ^ 2) := fun s => by
      unfold sliceSq
      simp only [gradX_sub (hC s) (hC s₀)]
    simp only [e1]
    refine slice_tendsto (P := fun s x => gradX (h s) j x v) (A := fun r x => gradX (a r) j x v)
      (c := (κ ^ 2)⁻¹) (w := κ⁻¹ • v) (B := (C' * Real.exp (b' * normSq3 v)) ^ 2)
      (((hC s₀).continuous_grad j).measurable.comp hv)
      (((sliceSq_le_of_growth (H.growth s₀) v).2 j).trans_lt ENNReal.ofReal_lt_top)
      ((measurable_gradX_param H.measurable_src hCa j).comp hsec)
      (fun r => (sliceSq_le_of_growth (H.growth_src r) v).2 j) fun s hs x => ?_
    have h1 := H.eq_grad j hs hs₀ x v
    simpa only [hw] using h1
  have h1 := t0.add (tendsto_finsetSum Finset.univ fun j _ => tj j)
  simpa [sliceH1] using h1

/-- The solution of the integrated equation is continuous in time for the energy norm. -/
theorem IsDuhamel.energy_tendsto (hb : b < 1 / 8) (δ : ℝ) {s₀ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) t) :
    Tendsto (fun s => adjointEnergy δ fun x v => h s x v - h s₀ x v)
      (𝓝[Icc (0 : ℝ) t] s₀) (𝓝 0) := by
  obtain ⟨K, _, hE⟩ := energy_le_topNorm δ
  have hd := fun s => growth_sub (H.growth s) (H.growth s₀)
  have hWm : Measurable fun v => ENNReal.ofReal (topW v) := measurable_topW.ennreal_ofReal
  have h1 : Tendsto (fun s => topNorm fun x v => h s x v - h s₀ x v)
      (𝓝[Icc (0 : ℝ) t] s₀) (𝓝 (∫⁻ _ : Vec3, 0)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence
      (fun v => ENNReal.ofReal (topW v) * ENNReal.ofReal ((2 * C * Real.exp (b * normSq3 v)) ^ 2))
      (Eventually.of_forall fun s => hWm.mul (measurable_sliceH1 (isC1X_of_growth (hd s))))
      (Eventually.of_forall fun s => ae_of_all _ fun v =>
        mul_le_mul_right (sliceH1_le_of_growth (hd s) v) _) ?_ (ae_of_all _ fun v => ?_)
    · rw [lintegral_topW_exp hb]
      exact ENNReal.ofReal_ne_top
    · have h2 := ENNReal.Tendsto.const_mul (H.sliceH1_tendsto hs₀ v)
        (Or.inr (ENNReal.ofReal_ne_top (r := topW v)))
      rwa [mul_zero] at h2
  rw [lintegral_zero] at h1
  have h3 := ENNReal.Tendsto.const_mul h1 (Or.inr (ENNReal.ofReal_ne_top (r := K)))
  rw [mul_zero] at h3
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun s => zero_le)
    fun s => (hE b (2 * C) _ hb (hd s)).1

end Conv

end HardSphereFluctuations.Lemma62.MildEvolution.MildEnergySolutionAux
