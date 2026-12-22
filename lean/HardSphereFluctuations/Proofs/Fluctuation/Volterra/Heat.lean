-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Background.SobolevAlgebra.Shift

@[expose] public section

/-!
# The heat flow in `H^n(ℝ³)` as a Fourier multiplier
-/

namespace HardSphereFluctuations.Proofs.Fluctuation.VolterraAux

open scoped BigOperators Topology
open MeasureTheory Set Filter
open HardSphereFluctuations.Proofs.Background HardSphereFluctuations.Proofs.Background.SobolevAlgebraAux

/-! ### Calculus of multipliers -/

section Calculus

variable {s t u u' : ℕ} {m₁ m₂ m₃ m₄ : Vec3 → ℂ} {C₁ C₂ C₃ C₄ : ℝ}

lemma norm_clm_le (h₁ : IsMultiplier m₁ C₁) : ‖h₁.clm s t‖ ≤ C₁ :=
  LinearMap.mkContinuous_norm_le _ h₁.nonneg _

lemma symbol_clm_clm (h₁ : IsMultiplier m₁ C₁) (h₂ : IsMultiplier m₂ C₂) (f : Hs s) :
    (h₁.clm u t (h₂.clm s u f)).symbol =ᵐ[volume] fun k => m₁ k * m₂ k * f.symbol k := by
  filter_upwards [h₁.symbol_clm (t := t) (h₂.clm s u f), h₂.symbol_clm (t := u) f] with k e₁ e₂
  rw [e₁, e₂, mul_assoc]

lemma clm_clm (h₁ : IsMultiplier m₁ C₁) (h₂ : IsMultiplier m₂ C₂) (h₃ : IsMultiplier m₃ C₃)
    (h : ∀ k, m₁ k * m₂ k = m₃ k) (f : Hs s) : h₁.clm u t (h₂.clm s u f) = h₃.clm s t f := by
  refine symbol_ext ?_
  filter_upwards [symbol_clm_clm (t := t) (u := u) h₁ h₂ f, h₃.symbol_clm (t := t) f] with k e₁ e₂
  rw [e₁, e₂, h]

lemma clm_comm (h₁ : IsMultiplier m₁ C₁) (h₂ : IsMultiplier m₂ C₂) (f : Hs s) :
    h₁.clm s t (h₂.clm s s f) = h₂.clm t t (h₁.clm s t f) := by
  refine symbol_ext ?_
  filter_upwards [symbol_clm_clm (t := t) (u := s) h₁ h₂ f, symbol_clm_clm (t := t) (u := t) h₂ h₁ f]
    with k e₁ e₂
  rw [e₁, e₂, mul_comm (m₁ k)]

lemma clm_eq_self (h₁ : IsMultiplier m₁ C₁) (h : ∀ k, m₁ k = 1) (f : Hs s) : h₁.clm s s f = f := by
  refine symbol_ext ?_
  filter_upwards [h₁.symbol_clm (t := s) f] with k e
  rw [e, h, one_mul]

/-- Strong continuity of a family of multipliers with a common bound. -/
lemma tendsto_clm {m : ℝ → Vec3 → ℂ} {B : ℝ → ℝ} (hm : ∀ r, IsMultiplier (m r) (B r)) {l : Filter ℝ}
    [l.IsCountablyGenerated] {r₀ C : ℝ} (hB : ∀ᶠ r in l, B r ≤ C)
    (hlim : ∀ k, Tendsto (fun r => m r k) l (𝓝 (m r₀ k))) (f : Hs s) :
    Tendsto (fun r => (hm r).clm s t f) l (𝓝 ((hm r₀).clm s t f)) := by
  refine tendsto_sub_nhds_zero_iff.mp ?_
  refine tendsto_zero_of_symbol f (fun r k => m r k - m r₀ k) _ (C + B r₀) (fun r => ?_)
    (hB.mono fun r hr k => ?_) fun k => tendsto_sub_nhds_zero_iff.mpr (hlim k)
  · filter_upwards [symbol_sub ((hm r).clm s t f) ((hm r₀).clm s t f), (hm r).symbol_clm (t := t) f,
      (hm r₀).symbol_clm (t := t) f] with k h1 h2 h3
    rw [h1, h2, h3, sub_mul]
  · exact (norm_sub_le _ _).trans (add_le_add (((hm r).bound k).trans hr) ((hm r₀).bound k))

end Calculus

/-! ### The heat factor -/

/-- The multiplier `e^{-a r |k|²}` for `r ≥ 0`, and `1` for `r < 0`. -/
noncomputable def heatM (a r : ℝ) (k : Vec3) : ℂ := (Real.exp (-(a * max r 0 * normSq3 k)) : ℂ)

lemma heatM_isMultiplier {a : ℝ} (ha : 0 < a) (r : ℝ) : IsMultiplier (heatM a r) 1 where
  meas := (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
    (continuous_const.mul continuous_normSq3_sa).neg)).measurable
  bound k := by
    rw [heatM, Complex.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_nonpos]
    exact mul_nonneg (mul_nonneg ha.le (le_max_right _ _)) (normSq3_nonneg_sa k)
  herm k := by rw [heatM, heatM, normSq3_neg_sa, Complex.conj_ofReal]

lemma heatM_zero (a : ℝ) (k : Vec3) : heatM a 0 k = 1 := by simp [heatM]

lemma heatM_add (a : ℝ) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (k : Vec3) :
    heatM a r k * heatM a s k = heatM a (r + s) k := by
  rw [heatM, heatM, heatM, max_eq_left hr, max_eq_left hs, max_eq_left (add_nonneg hr hs), ← Complex.ofReal_mul,
    ← Real.exp_add]
  congr 2
  ring

lemma continuous_heatM (a : ℝ) (k : Vec3) : Continuous fun r => heatM a r k := by
  unfold heatM
  fun_prop

/-- The heat flow on `H^n`. -/
noncomputable def heatS {a : ℝ} (ha : 0 < a) (n : ℕ) (r : ℝ) : Hs n →L[ℝ] Hs n := (heatM_isMultiplier ha r).clm n n

lemma continuous_heatS {a : ℝ} (ha : 0 < a) (n : ℕ) (f : Hs n) : Continuous fun r => heatS ha n r f :=
  continuous_iff_continuousAt.mpr fun _ => tendsto_clm (B := fun _ => 1) (heatM_isMultiplier ha)
    (Eventually.of_forall fun _ => le_rfl) (fun k => (continuous_heatM a k).continuousAt) f

/-! ### The gain of one derivative -/

/-- The multiplier `(1 + |k|²)^{1/2} e^{-a r |k|²}` for `r > 0`, and `0` for `r ≤ 0`. -/
noncomputable def gainM (a r : ℝ) (k : Vec3) : ℂ :=
  if 0 < r then ((Real.sqrt (1 + normSq3 k) * Real.exp (-(a * r * normSq3 k)) : ℝ) : ℂ) else 0

/-- The bound `(1 + a^{-1/2}) (1 + r^{-1/2})`. -/
noncomputable def gainB (a r : ℝ) : ℝ := (1 + 1 / Real.sqrt a) * (1 + 1 / Real.sqrt r)

lemma gainB_nonneg (a r : ℝ) : 0 ≤ gainB a r := by
  unfold gainB
  positivity

lemma mul_exp_neg_sq_le_one (x : ℝ) : x * Real.exp (-(x ^ 2)) ≤ 1 := by
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
  nlinarith [Real.add_one_le_exp (x ^ 2), sq_nonneg (x - 1)]

lemma sqrt_mul_exp_le {b p : ℝ} (hb : 0 < b) (hp : 0 ≤ p) : Real.sqrt p * Real.exp (-(b * p)) ≤ 1 / Real.sqrt b := by
  have h := mul_exp_neg_sq_le_one (Real.sqrt b * Real.sqrt p)
  rw [mul_pow, Real.sq_sqrt hb.le, Real.sq_sqrt hp, mul_assoc] at h
  rwa [le_div_iff₀' (Real.sqrt_pos.mpr hb)]

lemma sqrt_one_add_mul_exp_le {b p : ℝ} (hb : 0 < b) (hp : 0 ≤ p) :
    Real.sqrt (1 + p) * Real.exp (-(b * p)) ≤ 1 + 1 / Real.sqrt b := by
  have h1 : Real.sqrt (1 + p) ≤ 1 + Real.sqrt p := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt hp, Real.sqrt_nonneg p]
  have h2 : Real.exp (-(b * p)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have h3 := sqrt_mul_exp_le hb hp
  have h4 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(b * p))).le
  linarith

lemma gain_le {a r p : ℝ} (ha : 0 < a) (hr : 0 < r) (hp : 0 ≤ p) :
    Real.sqrt (1 + p) * Real.exp (-(a * r * p)) ≤ gainB a r := by
  refine (sqrt_one_add_mul_exp_le (mul_pos ha hr) hp).trans ?_
  have h1 : 0 ≤ 1 / Real.sqrt a := by positivity
  have h2 : 0 ≤ 1 / Real.sqrt r := by positivity
  have h3 : 1 / Real.sqrt (a * r) = 1 / Real.sqrt a * (1 / Real.sqrt r) := by
    rw [Real.sqrt_mul ha.le]
    ring
  rw [h3, gainB]
  linarith

lemma gainM_isMultiplier {a : ℝ} (ha : 0 < a) (r : ℝ) : IsMultiplier (gainM a r) (gainB a r) where
  meas := by
    unfold gainM
    split_ifs
    · exact (Complex.continuous_ofReal.comp ((continuous_const.add continuous_normSq3_sa).sqrt.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_normSq3_sa).neg))).measurable
    · exact measurable_const
  bound k := by
    unfold gainM
    split_ifs with hr
    · rw [Complex.norm_of_nonneg (by positivity)]
      exact gain_le ha hr (normSq3_nonneg_sa k)
    · rw [norm_zero]
      exact gainB_nonneg a r
  herm k := by
    unfold gainM
    split_ifs
    · rw [normSq3_neg_sa, Complex.conj_ofReal]
    · rw [map_zero]

lemma wt_one_eq (k : Vec3) : wt 1 k = (Real.sqrt (1 + normSq3 k))⁻¹ := by
  rw [wt, Real.rpow_neg (one_add_normSq3_pos k).le, Real.sqrt_eq_rpow]
  norm_num

lemma inclM_mul_gainM (a : ℝ) {r : ℝ} (hr : 0 < r) (k : Vec3) : inclM k * gainM a r k = heatM a r k := by
  have h : Real.sqrt (1 + normSq3 k) ≠ 0 := (Real.sqrt_pos.mpr (one_add_normSq3_pos k)).ne'
  rw [inclM, gainM, ite_eq_left hr, heatM, max_eq_left hr.le, wt_one_eq, ← Complex.ofReal_mul,
    inv_mul_cancel_left₀ h]

lemma continuousAt_gainM (a : ℝ) {r : ℝ} (hr : 0 < r) (k : Vec3) : ContinuousAt (fun r => gainM a r k) r := by
  have h : Continuous fun r : ℝ =>
      ((Real.sqrt (1 + normSq3 k) * Real.exp (-(a * r * normSq3 k)) : ℝ) : ℂ) := by fun_prop
  refine h.continuousAt.congr ?_
  filter_upwards [Ioi_mem_nhds hr] with q hq
  exact (ite_eq_left hq).symm

lemma gainB_anti (a : ℝ) {r q : ℝ} (hr : 0 < r) (h : r ≤ q) : gainB a q ≤ gainB a r := by
  have h1 : 1 / Real.sqrt q ≤ 1 / Real.sqrt r :=
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr hr) (Real.sqrt_le_sqrt h)
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- The heat flow as a map `H^n → H^{n+1}`. -/
noncomputable def heatG {a : ℝ} (ha : 0 < a) (n : ℕ) (r : ℝ) : Hs n →L[ℝ] Hs (n + 1) :=
  (gainM_isMultiplier ha r).clm n (n + 1)

lemma continuousOn_heatG {a : ℝ} (ha : 0 < a) (n : ℕ) (f : Hs n) : ContinuousOn (fun r => heatG ha n r f) (Ioi 0) := by
  intro r hr
  have hr' : 0 < r := hr
  refine ContinuousAt.continuousWithinAt ?_
  refine tendsto_clm (C := gainB a (r / 2)) (gainM_isMultiplier ha) ?_ (fun k => continuousAt_gainM a hr' k) f
  filter_upwards [Ioi_mem_nhds (half_lt_self hr')] with q hq
  exact gainB_anti a (half_pos hr') (le_of_lt hq)

/-! ### The heat equation -/

/-- The difference quotient of the heat factor minus its limit. -/
noncomputable def heatQ (a r q : ℝ) (k : Vec3) : ℂ :=
  (((q - r)⁻¹ : ℝ) : ℂ) * (heatM a q k - heatM a r k) + ((a * normSq3 k : ℝ) : ℂ) * heatM a r k

lemma abs_exp_neg_sub_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : |Real.exp (-x) - Real.exp (-y)| ≤ |x - y| := by
  have key : ∀ p q : ℝ, 0 ≤ p → p ≤ q → |Real.exp (-p) - Real.exp (-q)| ≤ |p - q| := fun p q hp hpq => by
    have h1 : Real.exp (-q) ≤ Real.exp (-p) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-q) = Real.exp (-p) * Real.exp (p - q) := by rw [← Real.exp_add]; congr 1; ring
    have h3 := Real.add_one_le_exp (p - q)
    have h4 : Real.exp (-p) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h5 := Real.exp_pos (-p)
    rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith), h2]
    nlinarith
  rcases le_total x y with h | h
  · exact key x y hx h
  · rw [abs_sub_comm, abs_sub_comm x]
    exact key y x hy h

lemma norm_heatM_sub_le {a : ℝ} (ha : 0 < a) (r q : ℝ) (k : Vec3) :
    ‖heatM a q k - heatM a r k‖ ≤ |q - r| * (a * normSq3 k) := by
  have hk := normSq3_nonneg_sa k
  rw [heatM, heatM, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  refine (abs_exp_neg_sub_le (by positivity) (by positivity)).trans ?_
  have h1 : a * max q 0 * normSq3 k - a * max r 0 * normSq3 k = (max q 0 - max r 0) * (a * normSq3 k) := by ring
  rw [h1, abs_mul, abs_of_nonneg (mul_nonneg ha.le hk)]
  exact mul_le_mul_of_nonneg_right (abs_max_sub_max_le_abs q r 0) (by positivity)

lemma norm_heatQ_le {a : ℝ} (ha : 0 < a) (r q : ℝ) (k : Vec3) : ‖heatQ a r q k‖ ≤ 2 * a * normSq3 k := by
  have hk := normSq3_nonneg_sa k
  have h1 : ‖(((q - r)⁻¹ : ℝ) : ℂ) * (heatM a q k - heatM a r k)‖ ≤ a * normSq3 k := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv]
    rcases eq_or_ne q r with rfl | hr
    · simpa using mul_nonneg ha.le hk
    · rw [inv_mul_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hr))]
      exact norm_heatM_sub_le ha r q k
  have h2 : ‖((a * normSq3 k : ℝ) : ℂ) * heatM a r k‖ ≤ a * normSq3 k := by
    rw [norm_mul, Complex.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) ((heatM_isMultiplier ha r).bound k)
  refine (norm_add_le _ _).trans ?_
  linarith

lemma normSq3_mul_wt_sq_le (k : Vec3) : normSq3 k * (wt 1 k * wt 1 k) ≤ 1 := by
  have h := one_add_normSq3_pos k
  rw [wt_one_eq, ← mul_inv, Real.mul_self_sqrt h.le, ← div_eq_mul_inv, div_le_one h]
  linarith

lemma hasDerivWithinAt_heatM (a : ℝ) {r : ℝ} (hr : 0 ≤ r) (k : Vec3) :
    HasDerivWithinAt (fun q => heatM a q k) (-(((a * normSq3 k : ℝ) : ℂ) * heatM a r k)) (Ici 0) r := by
  have h1 : HasDerivAt (fun q : ℝ => -(a * q * normSq3 k)) (-(a * 1 * normSq3 k)) r :=
    ((((hasDerivAt_id r).const_mul a).mul_const (normSq3 k)).neg)
  have h2 := h1.exp.ofReal_comp.hasDerivWithinAt (s := Ici 0)
  have h3 : ∀ q ∈ Ici (0 : ℝ), heatM a q k = ((Real.exp (-(a * q * normSq3 k)) : ℝ) : ℂ) := fun q hq => by
    rw [heatM, max_eq_left hq]
  refine (h2.congr h3 (h3 r hr)).congr_deriv ?_
  rw [h3 r hr]
  push_cast
  ring

lemma tendsto_heatQ (a : ℝ) {r : ℝ} (hr : 0 ≤ r) (k : Vec3) :
    Tendsto (fun q => heatQ a r q k) (𝓝[Ici 0 \ {r}] r) (𝓝 0) := by
  have h := (hasDerivWithinAt_iff_tendsto_slope.mp (hasDerivWithinAt_heatM a hr k)).add_const
    (((a * normSq3 k : ℝ) : ℂ) * heatM a r k)
  rw [neg_add_cancel] at h
  refine h.congr fun q => ?_
  rw [heatQ, slope_def_module, Complex.real_smul]

lemma symbol_laplace {n : ℕ} (a : ℝ) (f : Hs (n + 2)) :
    (a • ∑ j : Fin 3, derivL n j (derivL (n + 1) j f)).symbol =ᵐ[volume]
      fun k => -(((a * normSq3 k : ℝ) : ℂ) * (inclM k * inclM k)) * f.symbol k := by
  have hd := fun j : Fin 3 => symbol_clm_clm (s := n + 1 + 1) (u := n + 1) (t := n) (derivM_isMultiplier j)
    (derivM_isMultiplier j) f
  rw [Fin.sum_univ_three]
  filter_upwards [symbol_smul a (derivL n 0 (derivL (n + 1) 0 f) + derivL n 1 (derivL (n + 1) 1 f) +
      derivL n 2 (derivL (n + 1) 2 f)),
    symbol_add (derivL n 0 (derivL (n + 1) 0 f) + derivL n 1 (derivL (n + 1) 1 f)) (derivL n 2 (derivL (n + 1) 2 f)),
    symbol_add (derivL n 0 (derivL (n + 1) 0 f)) (derivL n 1 (derivL (n + 1) 1 f)), hd 0, hd 1, hd 2]
    with k h1 h2 h3 h4 h5 h6
  unfold derivL at h1 h2 h3 ⊢
  rw [h1, h2, h3, h4, h5, h6]
  simp only [derivM, inclM, normSq3, dot3, Fin.sum_univ_three]
  push_cast
  linear_combination ((a : ℂ) * (wt 1 k : ℂ) ^ 2 * ((k 0 : ℂ) ^ 2 + (k 1 : ℂ) ^ 2 + (k 2 : ℂ) ^ 2) *
    f.symbol k) * Complex.I_sq

lemma symbol_heat_quot {a : ℝ} (ha : 0 < a) {n : ℕ} (f : Hs (n + 2)) (r q : ℝ) :
    (slope (fun r => heatS ha n r (inclL n (inclL (n + 1) f))) r q -
      heatS ha n r (a • ∑ j : Fin 3, derivL n j (derivL (n + 1) j f))).symbol =ᵐ[volume]
      fun k => (heatQ a r q k * (inclM k * inclM k)) * f.symbol k := by
  rw [slope_def_module]
  set g : Hs n := inclL n (inclL (n + 1) f) with hg
  set h : Hs n := a • ∑ j : Fin 3, derivL n j (derivL (n + 1) j f) with hh
  have e0 : g.symbol =ᵐ[volume] fun k => inclM k * inclM k * f.symbol k :=
    symbol_clm_clm (s := n + 1 + 1) (u := n + 1) (t := n) inclM_isMultiplier inclM_isMultiplier f
  filter_upwards [symbol_sub ((q - r)⁻¹ • (heatS ha n q g - heatS ha n r g)) (heatS ha n r h),
    symbol_smul (q - r)⁻¹ (heatS ha n q g - heatS ha n r g), symbol_sub (heatS ha n q g) (heatS ha n r g),
    (heatM_isMultiplier ha q).symbol_clm (t := n) g, (heatM_isMultiplier ha r).symbol_clm (t := n) g,
    (heatM_isMultiplier ha r).symbol_clm (t := n) h, e0, symbol_laplace a f] with k h1 h2 h3 h4 h5 h6 h7 h8
  unfold heatS at h1 h2 h3 ⊢
  rw [h1, h2, h3, h4, h5, h6, h7, h8, heatQ]
  ring

lemma hasDerivWithinAt_heatS {a : ℝ} (ha : 0 < a) {n : ℕ} (f : Hs (n + 2)) {r : ℝ} (hr : 0 ≤ r) :
    HasDerivWithinAt (fun r => heatS ha n r (inclL n (inclL (n + 1) f)))
      (heatS ha n r (a • ∑ j : Fin 3, derivL n j (derivL (n + 1) j f))) (Ici 0) r := by
  rw [hasDerivWithinAt_iff_tendsto_slope, ← tendsto_sub_nhds_zero_iff]
  refine tendsto_zero_of_symbol (s := n + 2) f (fun q k => heatQ a r q k * (inclM k * inclM k)) _ (2 * a)
    (fun q => symbol_heat_quot ha f r q) (Eventually.of_forall fun q k => ?_) fun k => ?_
  · have hw := wt_pos 1 k
    rw [norm_mul, norm_mul, inclM, Complex.norm_of_nonneg hw.le]
    calc ‖heatQ a r q k‖ * (wt 1 k * wt 1 k) ≤ 2 * a * normSq3 k * (wt 1 k * wt 1 k) :=
          mul_le_mul_of_nonneg_right (norm_heatQ_le ha r q k) (by positivity)
      _ = 2 * a * (normSq3 k * (wt 1 k * wt 1 k)) := by ring
      _ ≤ 2 * a * 1 := mul_le_mul_of_nonneg_left (normSq3_mul_wt_sq_le k) (by positivity)
      _ = 2 * a := mul_one _
  · simpa using (tendsto_heatQ a hr k).mul_const (inclM k * inclM k)

end HardSphereFluctuations.Proofs.Fluctuation.VolterraAux
