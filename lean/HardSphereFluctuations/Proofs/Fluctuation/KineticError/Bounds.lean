-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Fluctuation.KineticError.Density
public import HardSphereFluctuations.Lemma62.FieldFeatures

@[expose] public section

/-!
# Square integrals of the integrands

Both components of a feature are compared in `L²`. A change of the density costs a factor `c` against the density `√M`,
and a change of the function is bounded by the energy or by the norm of `Q h` in `V_ϖ`.
-/

namespace HardSphereFluctuations.Proofs.Fluctuation.KineticErrorAux

open scoped BigOperators ENNReal
open MeasureTheory Set
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Assembly
open HardSphereFluctuations.Lemma62.Spaces HardSphereFluctuations.Lemma62.Operators
open HardSphereFluctuations.Lemma62.FunctionSolutions
open HardSphereFluctuations.Lemma62.FunctionSolutions.FieldFeaturesAux
open HardSphereFluctuations.Lemma62.H3 (CollT collM)

/-! ### Bounds of square integrals -/

/-- The integral of `f²` is at most `K`. -/
def SqBound {β : Type*} [MeasurableSpace β] (μ : Measure β) (f : β → ℝ) (K : ℝ) : Prop :=
  0 ≤ K ∧ ∫⁻ y, ENNReal.ofReal (f y ^ 2) ∂μ ≤ ENNReal.ofReal K

section

variable {β : Type*} [MeasurableSpace β] {μ : Measure β} {a b f : β → ℝ} {K L c : ℝ}

lemma SqBound.mono (h : SqBound μ f K) (hKL : K ≤ L) : SqBound μ f L :=
  ⟨h.1.trans hKL, h.2.trans (ENNReal.ofReal_le_ofReal hKL)⟩

lemma SqBound.memLp (h : SqBound μ f K) (hf : Measurable f) : MemLp f 2 μ :=
  memLp_of_lintegral_sq hf (h.2.trans_lt ENNReal.ofReal_lt_top)

lemma SqBound.of_abs_le (h : SqBound μ b K) (hf : ∀ y, |f y| ≤ c * |b y|) : SqBound μ f (c ^ 2 * K) := by
  refine ⟨mul_nonneg (sq_nonneg c) h.1, ?_⟩
  calc ∫⁻ y, ENNReal.ofReal (f y ^ 2) ∂μ
      ≤ ∫⁻ y, ENNReal.ofReal (c ^ 2) * ENNReal.ofReal (b y ^ 2) ∂μ := by
        refine lintegral_mono fun y => ?_
        rw [← ENNReal.ofReal_mul (sq_nonneg c)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 := pow_le_pow_left₀ (abs_nonneg _) (hf y) 2
        rwa [mul_pow, sq_abs, sq_abs] at h1
    _ = ENNReal.ofReal (c ^ 2) * ∫⁻ y, ENNReal.ofReal (b y ^ 2) ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (c ^ 2) * ENNReal.ofReal K := mul_le_mul_right h.2 _
    _ = ENNReal.ofReal (c ^ 2 * K) := (ENNReal.ofReal_mul (sq_nonneg c)).symm

lemma SqBound.of_abs_le_add (ha : SqBound μ a K) (hb : SqBound μ b L) (hm : Measurable a)
    (hf : ∀ y, |f y| ≤ |a y| + |b y|) : SqBound μ f (2 * K + 2 * L) := by
  have hK := ha.1
  have hL := hb.1
  refine ⟨by positivity, ?_⟩
  calc ∫⁻ y, ENNReal.ofReal (f y ^ 2) ∂μ
      ≤ ∫⁻ y, (ENNReal.ofReal 2 * ENNReal.ofReal (a y ^ 2) +
          ENNReal.ofReal 2 * ENNReal.ofReal (b y ^ 2)) ∂μ := by
        refine lintegral_mono fun y => ?_
        rw [← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul zero_le_two,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 := pow_le_pow_left₀ (abs_nonneg _) (hf y) 2
        rw [sq_abs] at h1
        have h2 := sq_abs (a y)
        have h3 := sq_abs (b y)
        nlinarith [sq_nonneg (|a y| - |b y|)]
    _ = ENNReal.ofReal 2 * ∫⁻ y, ENNReal.ofReal (a y ^ 2) ∂μ +
          ENNReal.ofReal 2 * ∫⁻ y, ENNReal.ofReal (b y ^ 2) ∂μ := by
        rw [lintegral_add_left ((hm.pow_const 2).ennreal_ofReal.const_mul _),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal K + ENNReal.ofReal 2 * ENNReal.ofReal L :=
        add_le_add (mul_le_mul_right ha.2 _) (mul_le_mul_right hb.2 _)
    _ = ENNReal.ofReal (2 * K + 2 * L) := by
        rw [← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul zero_le_two,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]

lemma toL2_eq (h : MemLp f 2 μ) : toL2 μ f = h.toLp f := by
  unfold toL2
  exact dite_eq_left h

/-- The distance of two classes in `L²`. The second function is square integrable since the first one and the
difference are. -/
lemma norm_toL2_sub_sq_le (ha : SqBound μ a L) (hma : Measurable a) (hmb : Measurable b)
    (h : SqBound μ (fun y => a y - b y) K) : ‖toL2 μ a - toL2 μ b‖ ^ 2 ≤ K := by
  have h1 := ha.memLp hma
  have h2 := h.memLp (hma.sub hmb)
  have h3 : MemLp b 2 μ := by
    have e : b = fun y => a y - (a y - b y) := by
      funext y
      ring
    rw [e]
    exact h1.sub h2
  have e : toL2 μ a - toL2 μ b = lpClass μ fun y => a y - b y := by
    rw [toL2_eq h1, toL2_eq h3, lpClass_eq h2]
    exact (MemLp.toLp_sub h1 h3).symm
  rw [e]
  refine (ENNReal.ofReal_le_ofReal_iff h.1).mp ?_
  rw [ofReal_norm_lpClass_sq h2]
  exact h.2

end

/-- The distance of two features from the two square integrals. -/
lemma norm_fieldFeature_sub_sq_le {F G : ℝ → Vec3 → Vec3 → ℝ} {h₀ k₀ : Vec3 → Vec3 → ℝ}
    {h k : ℝ → Vec3 → Vec3 → ℝ} {t K₁ K₂ L₁ L₂ : ℝ}
    (ha : SqBound phaseVol (initialIntegrand (F 0) h₀) L₁) (hma : Measurable (initialIntegrand (F 0) h₀))
    (hmb : Measurable (initialIntegrand (G 0) k₀)) (ha' : SqBound noiseVol (noiseIntegrand F h t) L₂)
    (hma' : Measurable (noiseIntegrand F h t)) (hmb' : Measurable (noiseIntegrand G k t))
    (h₁ : SqBound phaseVol (fun y => initialIntegrand (F 0) h₀ y - initialIntegrand (G 0) k₀ y) K₁)
    (h₂ : SqBound noiseVol (fun y => noiseIntegrand F h t y - noiseIntegrand G k t y) K₂) :
    ‖fieldFeature F h₀ h t - fieldFeature G k₀ k t‖ ^ 2 ≤ K₁ + K₂ := by
  have e := WithLp.prod_norm_sq_eq_of_L2 (fieldFeature F h₀ h t - fieldFeature G k₀ k t)
  rw [e]
  exact add_le_add (norm_toL2_sub_sq_le ha hma hmb h₁) (norm_toL2_sub_sq_le ha' hma' hmb' h₂)

/-! ### Pointwise identities of the integrands -/

/-- The density `√M`. -/
noncomputable def halfDensity (_ : ℝ) (_ v : Vec3) : ℝ := halfMaxwellian v

/-- The density `M`. -/
noncomputable def fullDensity (_ : ℝ) (_ v : Vec3) : ℝ := unitMaxwellian v

lemma noiseIntegrand_eq (F h : ℝ → Vec3 → Vec3 → ℝ) (t : ℝ) :
    noiseIntegrand F h t = noiseFeature 1 t F h := by
  funext q
  unfold noiseIntegrand noiseFeature
  congr 1
  funext r
  unfold noiseSlice noiseWeight
  change Real.sqrt (Bk q.2 * F r q.2.1.1 q.2.1.2 * F r q.2.1.1 q.2.2.1 / 2) * pdT (h r) q.2 = _
  congr 2
  ring

lemma noiseSlice_scale {κ : ℝ} (hκ : 0 < κ) (F₀ h : Vec3 → Vec3 → ℝ) (y : CollT) :
    noiseSlice 1 F₀ (fun x v => κ⁻¹ * h x v) y = noiseSlice κ F₀ h y := by
  have e1 : noiseWeight κ F₀ y = (κ⁻¹) ^ 2 * noiseWeight 1 F₀ y := by
    unfold noiseWeight
    field_simp
  have e2 : pdT (fun x v => κ⁻¹ * h x v) y = κ⁻¹ * pdT h y := by
    unfold pdT pairDiff
    ring
  unfold noiseSlice
  rw [e1, e2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_pos.mpr hκ).le]
  ring

lemma noiseFeature_scale {κ : ℝ} (hκ : 0 < κ) (t : ℝ) (F h : ℝ → Vec3 → Vec3 → ℝ) :
    noiseFeature 1 t F (fun r x v => κ⁻¹ * h r x v) = noiseFeature κ t F h := by
  funext y
  unfold noiseFeature
  congr 1
  funext r
  exact noiseSlice_scale hκ (F r) (h r) y.2

lemma initialFeature_half (h : Vec3 → Vec3 → ℝ) (z : Vec3 × Vec3) :
    |initialFeature (halfDensity 0) h z| = unitMaxwellian z.2 ^ ((1 : ℝ) / 4) * |h z.1 z.2| := by
  unfold initialFeature halfDensity
  rw [abs_mul, sqrt_halfMaxwellian, abs_of_nonneg (quarter_nonneg _)]

/-- The change of the density in the initial integrand. -/
lemma initial_density_change {c : ℝ} {F₀ : Vec3 → Vec3 → ℝ}
    (hd : ∀ x v, |Real.sqrt (F₀ x v) - Real.sqrt (unitMaxwellian v)| ≤ c * unitMaxwellian v ^ ((1 : ℝ) / 4))
    (k : Vec3 → Vec3 → ℝ) (z : Vec3 × Vec3) :
    |initialFeature F₀ k z - initialFeature (fullDensity 0) k z| ≤ c * |initialFeature (halfDensity 0) k z| := by
  rw [initialFeature_half, ← mul_assoc]
  have e : initialFeature F₀ k z - initialFeature (fullDensity 0) k z =
      (Real.sqrt (F₀ z.1 z.2) - Real.sqrt (unitMaxwellian z.2)) * k z.1 z.2 := by
    unfold initialFeature fullDensity
    ring
  rw [e, abs_mul]
  exact mul_le_mul_of_nonneg_right (hd z.1 z.2) (abs_nonneg _)

lemma sqrt_noiseWeight {F₀ : Vec3 → Vec3 → ℝ} (y : CollT) : Real.sqrt (noiseWeight 1 F₀ y) =
    Real.sqrt (1 / (2 * 1 ^ 2) * Bk y) * Real.sqrt (F₀ y.1.1 y.1.2 * F₀ y.1.1 y.2.1) := by
  rw [← Real.sqrt_mul (mul_nonneg (by norm_num) (Bk_nn y))]
  unfold noiseWeight
  congr 1
  ring

lemma sqrt_half_mul_half (v w : Vec3) : Real.sqrt (halfMaxwellian v * halfMaxwellian w) =
    (unitMaxwellian v * unitMaxwellian w) ^ ((1 : ℝ) / 4) := by
  have h : 0 ≤ halfMaxwellian v := Real.sqrt_nonneg _
  rw [Real.sqrt_mul h, sqrt_halfMaxwellian, sqrt_halfMaxwellian,
    Real.mul_rpow (maxwellian_pos v).le (maxwellian_pos w).le]

/-- The change of the density in the noise integrand at one time. -/
lemma slice_density_change {c : ℝ} {F₀ : Vec3 → Vec3 → ℝ} (s : ℝ)
    (hd : ∀ x v w, |Real.sqrt (F₀ x v * F₀ x w) - Real.sqrt (unitMaxwellian v * unitMaxwellian w)| ≤
      c * (unitMaxwellian v * unitMaxwellian w) ^ ((1 : ℝ) / 4))
    (k : Vec3 → Vec3 → ℝ) (y : CollT) :
    |noiseSlice 1 F₀ k y - noiseSlice 1 (fullDensity s) k y| ≤ c * |noiseSlice 1 (halfDensity s) k y| := by
  have hB : 0 ≤ Real.sqrt (1 / (2 * 1 ^ 2) * Bk y) := Real.sqrt_nonneg _
  have e : noiseSlice 1 F₀ k y - noiseSlice 1 (fullDensity s) k y =
      Real.sqrt (1 / (2 * 1 ^ 2) * Bk y) * (Real.sqrt (F₀ y.1.1 y.1.2 * F₀ y.1.1 y.2.1) -
        Real.sqrt (unitMaxwellian y.1.2 * unitMaxwellian y.2.1)) * pdT k y := by
    unfold noiseSlice
    rw [sqrt_noiseWeight, sqrt_noiseWeight]
    unfold fullDensity
    ring
  have e' : |noiseSlice 1 (halfDensity s) k y| = Real.sqrt (1 / (2 * 1 ^ 2) * Bk y) *
      (unitMaxwellian y.1.2 * unitMaxwellian y.2.1) ^ ((1 : ℝ) / 4) * |pdT k y| := by
    unfold noiseSlice
    rw [sqrt_noiseWeight, abs_mul, abs_mul, abs_of_nonneg hB, abs_of_nonneg (Real.sqrt_nonneg _)]
    unfold halfDensity
    rw [sqrt_half_mul_half]
  rw [e, e', abs_mul, abs_mul, abs_of_nonneg hB]
  have h1 := mul_le_mul_of_nonneg_left (hd y.1.1 y.1.2 y.2.1) hB
  have h2 := mul_le_mul_of_nonneg_right h1 (abs_nonneg (pdT k y))
  exact h2.trans (le_of_eq (by ring))

lemma noise_density_change {c t : ℝ} {F : ℝ → Vec3 → Vec3 → ℝ}
    (hd : ∀ s ∈ Icc 0 t, ∀ x v w, |Real.sqrt (F s x v * F s x w) -
      Real.sqrt (unitMaxwellian v * unitMaxwellian w)| ≤
      c * (unitMaxwellian v * unitMaxwellian w) ^ ((1 : ℝ) / 4))
    (k : ℝ → Vec3 → Vec3 → ℝ) (y : ℝ × CollT) :
    |noiseFeature 1 t F k y - noiseFeature 1 t fullDensity k y| ≤ c * |noiseFeature 1 t halfDensity k y| := by
  unfold noiseFeature
  by_cases hy : y.1 ∈ Ioo (0 : ℝ) t
  · rw [indicator_of_mem hy, indicator_of_mem hy, indicator_of_mem hy]
    exact slice_density_change y.1 (hd y.1 (Ioo_subset_Icc_self hy)) (k y.1) y.2
  · rw [indicator_of_notMem hy, indicator_of_notMem hy, indicator_of_notMem hy]
    simp

/-! ### The two basic bounds -/

lemma halfDensity_bounds (s : ℝ) (x v : Vec3) :
    0 ≤ halfDensity s x v ∧ halfDensity s x v ≤ 1 * halfMaxwellian v :=
  ⟨Real.sqrt_nonneg _, (one_mul (halfMaxwellian v)).ge⟩

lemma isMeasurableOn_halfDensity (t : ℝ) : IsMeasurableOn t halfDensity :=
  (continuous_halfMaxwellian.comp
    (by fun_prop : Continuous fun q : Icc (0 : ℝ) t × Vec3 × Vec3 => q.2.2)).measurable

lemma isMeasurableOn_fullDensity (t : ℝ) : IsMeasurableOn t fullDensity :=
  (continuous_unitMaxwellian.comp
    (by fun_prop : Continuous fun q : Icc (0 : ℝ) t × Vec3 × Vec3 => q.2.2)).measurable

/-- The energy controls `H_ϖ`, with the constant `C_e`. -/
def EnergyControls (δ C_e : ℝ) : Prop :=
  0 < C_e ∧ ∀ h : Vec3 → Vec3 → ℝ, Measurable (Function.uncurry h) → adjointEnergy δ h < ⊤ →
    weightedSqNorm halfMaxwellian h ≤ ENNReal.ofReal C_e * adjointEnergy δ h

/-- `√F₀ h` is bounded by the energy of `h`. -/
lemma initial_sqBound {δ C_e C_F E : ℝ} (he : EnergyControls δ C_e) (hCF : 0 ≤ C_F) (hE : 0 ≤ E)
    {F₀ h : Vec3 → Vec3 → ℝ} (hF : ∀ x v, 0 ≤ F₀ x v ∧ F₀ x v ≤ C_F * halfMaxwellian v)
    (hm : Measurable (Function.uncurry h)) (hh : adjointEnergy δ h ≤ ENNReal.ofReal E) :
    SqBound phaseVol (initialFeature F₀ h) (C_F * (C_e * E)) := by
  refine ⟨mul_nonneg hCF (mul_nonneg he.1.le hE), ?_⟩
  rw [ENNReal.ofReal_mul hCF, ENNReal.ofReal_mul he.1.le]
  exact (lintegral_initialFeature_le hCF hF h).trans (mul_le_mul_right
    ((he.2 h hm (hh.trans_lt ENNReal.ofReal_lt_top)).trans (mul_le_mul_right hh _)) _)

/-- A finite time integral of `‖Q h‖²` in `V_ϖ` is finite at almost every time. -/
lemma ae_orthNorm_lt_top_of_lintegral {t : ℝ} {h : ℝ → Vec3 → Vec3 → ℝ} (hm : IsMeasurableOn t h)
    (hI : ∫⁻ s in Icc (0 : ℝ) t, orthNorm (h s) < ⊤) :
    ∀ᵐ s : ℝ, s ∈ Icc (0 : ℝ) t → orthNorm (h s) < ⊤ := by
  have h1 : AEMeasurable (fun s => orthNorm (h s)) (volume.restrict (Icc (0 : ℝ) t)) :=
    aemeasurable_restrict_of_measurable_subtype measurableSet_Icc
      (measurable_weightedSqNorm continuous_freq_mul_halfMaxwellian (isMeasurableOn_projOrthXV hm).1)
  exact (ae_restrict_iff' measurableSet_Icc).mp (ae_lt_top' h1 hI.ne)

/-- `√(B F F_* / 2) Δh / κ` is bounded by `κ⁻¹ Q h` in `L²(V_ϖ)`. -/
lemma noise_sqBound {κ t C_F C_b K : ℝ} (hκ : 0 < κ) (hCF : 0 ≤ C_F) (hCb : 0 < C_b)
    (hb : BracketBound C_b) (hK : 0 ≤ K) {F h : ℝ → Vec3 → Vec3 → ℝ} (hFm : IsMeasurableOn t F)
    (hF : ∀ r ∈ Icc (0 : ℝ) t, ∀ x v, 0 ≤ F r x v ∧ F r x v ≤ C_F * halfMaxwellian v)
    (hm : IsMeasurableOn t h)
    (hI : ENNReal.ofReal (κ ^ 2)⁻¹ * ∫⁻ s in Icc (0 : ℝ) t, orthNorm (h s) ≤ ENNReal.ofReal K) :
    SqBound noiseVol (noiseFeature κ t F h) (C_b * C_F ^ 2 * K) := by
  have hκ' : 0 < (κ ^ 2)⁻¹ := by positivity
  have hfin : ∫⁻ s in Icc (0 : ℝ) t, orthNorm (h s) < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun h0 => ?_
    rw [h0, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hκ').ne'] at hI
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hI)
  have h0 : 0 ≤ C_b * C_F ^ 2 := by positivity
  refine ⟨mul_nonneg h0 hK, ?_⟩
  refine (lintegral_noiseFeature_le hκ hCF hb hFm hF hm (ae_orthNorm_lt_top_of_lintegral hm hfin)).trans ?_
  rw [ENNReal.ofReal_mul h0, ENNReal.ofReal_mul h0, mul_assoc]
  exact mul_le_mul_right hI _

/-! ### The errors of the two integrands -/

/-- The error of the initial integrand, for `h` close to `k` in the energy. -/
lemma initial_error {δ C_e C_F E₁ E₂ c : ℝ} (he : EnergyControls δ C_e) (hCF : 0 ≤ C_F) (hE₁ : 0 ≤ E₁)
    (hE₂ : 0 ≤ E₂) {F₀ h k : Vec3 → Vec3 → ℝ} (hFm : Measurable (Function.uncurry F₀))
    (hF : ∀ x v, 0 ≤ F₀ x v ∧ F₀ x v ≤ C_F * halfMaxwellian v)
    (hd : ∀ x v, |Real.sqrt (F₀ x v) - Real.sqrt (unitMaxwellian v)| ≤ c * unitMaxwellian v ^ ((1 : ℝ) / 4))
    (hh : Measurable (Function.uncurry h)) (hk : Measurable (Function.uncurry k))
    (h₁ : adjointEnergy δ (fun x v => h x v - k x v) ≤ ENNReal.ofReal E₁)
    (h₂ : adjointEnergy δ h ≤ ENNReal.ofReal E₂) :
    SqBound phaseVol (fun z => initialFeature F₀ h z - initialFeature (fullDensity 0) k z)
      (2 * (C_F * (C_e * E₁)) + 2 * (c ^ 2 * (2 * (1 * (C_e * E₂)) + 2 * (1 * (C_e * E₁))))) := by
  have hd' : Measurable (Function.uncurry fun x v => h x v - k x v) := hh.sub hk
  have b1 := initial_sqBound he hCF hE₁ hF hd' h₁
  have b2 := initial_sqBound he zero_le_one hE₂ (halfDensity_bounds 0) hh h₂
  have b3 := initial_sqBound he zero_le_one hE₁ (halfDensity_bounds 0) hd' h₁
  have hSm : Measurable (Function.uncurry (halfDensity 0)) :=
    (continuous_halfMaxwellian.comp continuous_snd).measurable
  have b4 : SqBound phaseVol (initialFeature (halfDensity 0) k)
      (2 * (1 * (C_e * E₂)) + 2 * (1 * (C_e * E₁))) := by
    refine b2.of_abs_le_add b3 (measurable_initialFeature hSm hh) fun z => ?_
    have e : initialFeature (halfDensity 0) k z = initialFeature (halfDensity 0) h z -
        initialFeature (halfDensity 0) (fun x v => h x v - k x v) z := by
      rw [initialFeature_sub]
      ring
    rw [e]
    exact abs_sub _ _
  refine b1.of_abs_le_add (b4.of_abs_le (initial_density_change hd k)) (measurable_initialFeature hFm hd')
    fun z => ?_
  have e : initialFeature F₀ h z - initialFeature (fullDensity 0) k z =
      initialFeature F₀ (fun x v => h x v - k x v) z +
        (initialFeature F₀ k z - initialFeature (fullDensity 0) k z) := by
    rw [initialFeature_sub]
    ring
  rw [e]
  exact abs_add_le _ _

/-- The error of the noise integrand, for `κ⁻¹ Q h` close to `Q k` in `L²(V_ϖ)`. -/
lemma noise_error {κ t C_F C_b K₁ K₂ c : ℝ} (hκ : 0 < κ) (hCF : 0 ≤ C_F) (hCb : 0 < C_b)
    (hb : BracketBound C_b) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) {F h k : ℝ → Vec3 → Vec3 → ℝ}
    (hFm : IsMeasurableOn t F)
    (hF : ∀ r ∈ Icc (0 : ℝ) t, ∀ x v, 0 ≤ F r x v ∧ F r x v ≤ C_F * halfMaxwellian v)
    (hd : ∀ s ∈ Icc 0 t, ∀ x v w, |Real.sqrt (F s x v * F s x w) -
      Real.sqrt (unitMaxwellian v * unitMaxwellian w)| ≤
      c * (unitMaxwellian v * unitMaxwellian w) ^ ((1 : ℝ) / 4))
    (hh : IsMeasurableOn t h) (hk : IsMeasurableOn t k)
    (h₁ : ∫⁻ s in Icc (0 : ℝ) t, orthNorm (fun x v => κ⁻¹ * h s x v - k s x v) ≤ ENNReal.ofReal K₁)
    (h₂ : ENNReal.ofReal (κ ^ 2)⁻¹ * ∫⁻ s in Icc (0 : ℝ) t, orthNorm (h s) ≤ ENNReal.ofReal K₂) :
    SqBound noiseVol (fun y => noiseFeature 1 t F (fun r x v => κ⁻¹ * h r x v) y -
        noiseFeature 1 t fullDensity k y)
      (2 * (C_b * C_F ^ 2 * K₁) +
        2 * (c ^ 2 * (2 * (C_b * 1 ^ 2 * K₂) + 2 * (C_b * 1 ^ 2 * K₁)))) := by
  have hh' : IsMeasurableOn t fun r x v => κ⁻¹ * h r x v := Measurable.const_mul hh κ⁻¹
  have hD : IsMeasurableOn t fun r x v => κ⁻¹ * h r x v - k r x v := isMeasurableOn_sub hh' hk
  have h₁' : ENNReal.ofReal ((1 : ℝ) ^ 2)⁻¹ *
      ∫⁻ s in Icc (0 : ℝ) t, orthNorm (fun x v => κ⁻¹ * h s x v - k s x v) ≤ ENNReal.ofReal K₁ := by
    simpa using h₁
  have hSm := isMeasurableOn_halfDensity t
  have b1 := noise_sqBound one_pos hCF hCb hb hK₁ hFm hF hD h₁'
  have b2 := noise_sqBound hκ zero_le_one hCb hb hK₂ hSm (fun r _ => halfDensity_bounds r) hh h₂
  have b3 := noise_sqBound one_pos zero_le_one hCb hb hK₁ hSm (fun r _ => halfDensity_bounds r) hD h₁'
  rw [← noiseFeature_scale hκ] at b2
  have b4 : SqBound noiseVol (noiseFeature 1 t halfDensity k)
      (2 * (C_b * 1 ^ 2 * K₂) + 2 * (C_b * 1 ^ 2 * K₁)) := by
    refine b2.of_abs_le_add b3 (measurable_noiseFeature hSm hh') fun y => ?_
    have e : noiseFeature 1 t halfDensity k y =
        noiseFeature 1 t halfDensity (fun r x v => κ⁻¹ * h r x v) y -
          noiseFeature 1 t halfDensity (fun r x v => κ⁻¹ * h r x v - k r x v) y := by
      rw [noiseFeature_sub 1 t halfDensity (fun r x v => κ⁻¹ * h r x v) k]
      ring
    rw [e]
    exact abs_sub _ _
  refine b1.of_abs_le_add (b4.of_abs_le (noise_density_change hd k)) (measurable_noiseFeature hFm hD)
    fun y => ?_
  have e : noiseFeature 1 t F (fun r x v => κ⁻¹ * h r x v) y - noiseFeature 1 t fullDensity k y =
      noiseFeature 1 t F (fun r x v => κ⁻¹ * h r x v - k r x v) y +
        (noiseFeature 1 t F k y - noiseFeature 1 t fullDensity k y) := by
    rw [noiseFeature_sub 1 t F (fun r x v => κ⁻¹ * h r x v) k]
    ring
  rw [e]
  exact abs_add_le _ _

end HardSphereFluctuations.Proofs.Fluctuation.KineticErrorAux
