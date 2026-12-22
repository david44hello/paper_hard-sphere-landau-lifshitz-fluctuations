-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Volume.Features.Terms
import Mathlib.Tactic

@[expose] public section

/-!
# The norm of the isonormal integrands

The two integrands of a density below `A e^{-γ |v|²}` and of a function `h` with `|h| ≤ |H|` are dominated by the
integrands `√(A e^{-γ |v|²}) |H|` and `𝟏_{0 < r < t} (B A² e^{-γ (|v|² + |v_*|²)} / (2 κ²))^{1/2}` times the four absolute
values of `H`. If `H` grows slower than `e^{b |v|²}` in `L²(dx)` with `2 b < γ`, these have a finite norm. The integral
over `x` is taken first, at fixed velocities, so no change of variables is needed.
-/

namespace HardSphereFluctuations.Proofs.Volume.FeaturesAux

open scoped BigOperators ENNReal
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62.MildEvolution.MildEstimatesAux
open HardSphereFluctuations.Lemma62.FunctionSolutions.FieldFeaturesAux
open HardSphereFluctuations.Lemma62.Operators
open HardSphereFluctuations.Lemma62 (H3.sphere_finite H3.sphere_normSq)
open HardSphereFluctuations.Lemma62.H3 (CollT collM swapT exchT mp_swapT mp_exchT)

attribute [local instance] H3.sphere_finite

variable {κ T γ A b M t : ℝ}

/-! ### The dominating integrands -/

/-- The density `A e^{-γ |v|²}`. -/
noncomputable def gaussBound (γ A : ℝ) (_x v : Vec3) : ℝ := A * Real.exp (-(γ * normSq3 v))

lemma gaussBound_nonneg (hA : 0 ≤ A) (x v : Vec3) : 0 ≤ gaussBound γ A x v :=
  mul_nonneg hA (Real.exp_pos _).le

lemma continuous_gaussBound : Continuous (Function.uncurry (gaussBound γ A)) :=
  continuous_const.mul
    (Real.continuous_exp.comp (continuous_const.mul (continuous_nsq.comp continuous_snd)).neg)

/-- The four absolute values of `H` on the collision space. -/
noncomputable def fourT (H : Vec3 → Vec3 → ℝ) (y : CollT) : ℝ := fourSum (H y.1.1) y.1.2 y.2.1 (om y)

/-- The dominating integrand of the noise at one time. -/
noncomputable def noiseSliceBound (κ γ A : ℝ) (H : Vec3 → Vec3 → ℝ) (y : CollT) : ℝ :=
  Real.sqrt (noiseWeight κ (gaussBound γ A) y) * fourT H y

/-- The dominating integrand of the noise. -/
noncomputable def noiseBound (κ γ A t : ℝ) (H : ℝ → Vec3 → Vec3 → ℝ) (y : ℝ × CollT) : ℝ :=
  (Ioo (0 : ℝ) t).indicator (fun r => noiseSliceBound κ γ A (H r) y.2) y.1

/-! ### Domination -/

lemma abs_initialFeature_le {F₀ h H : Vec3 → Vec3 → ℝ} (hF : ∀ x v, F₀ x v ≤ gaussBound γ A x v)
    (hh : ∀ x v, |h x v| ≤ |H x v|) (z : Vec3 × Vec3) :
    |initialFeature F₀ h z| ≤ |initialFeature (gaussBound γ A) H z| := by
  unfold initialFeature
  rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul (Real.sqrt_le_sqrt (hF _ _)) (hh _ _) (abs_nonneg _) (Real.sqrt_nonneg _)

lemma noiseWeight_mono {F₀ F₁ : Vec3 → Vec3 → ℝ} (h0 : ∀ x v, 0 ≤ F₀ x v) (h1 : ∀ x v, F₀ x v ≤ F₁ x v)
    (y : CollT) : noiseWeight κ F₀ y ≤ noiseWeight κ F₁ y := by
  have hB := Bk_nn y
  have h2 := (h0 y.1.1 y.1.2).trans (h1 _ _)
  unfold noiseWeight
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (h1 _ _) hB) (h1 _ _) (h0 _ _) (mul_nonneg hB h2)

lemma noiseSliceBound_nonneg (H : Vec3 → Vec3 → ℝ) (y : CollT) : 0 ≤ noiseSliceBound κ γ A H y :=
  mul_nonneg (Real.sqrt_nonneg _) (fourSum_nonneg _ _ _ _)

lemma abs_noiseSlice_le {F₀ h H : Vec3 → Vec3 → ℝ} (h0 : ∀ x v, 0 ≤ F₀ x v)
    (hF : ∀ x v, F₀ x v ≤ gaussBound γ A x v) (hh : ∀ x v, |h x v| ≤ |H x v|) (y : CollT) :
    |noiseSlice κ F₀ h y| ≤ noiseSliceBound κ γ A H y := by
  unfold noiseSlice noiseSliceBound
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul (Real.sqrt_le_sqrt (noiseWeight_mono h0 hF y))
    ((abs_pairDiff_le_fourSum _ _ _ _).trans (fourSum_mono (hh _) _ _ _)) (abs_nonneg _) (Real.sqrt_nonneg _)

lemma noiseBound_nonneg (H : ℝ → Vec3 → Vec3 → ℝ) (y : ℝ × CollT) : 0 ≤ noiseBound κ γ A t H y :=
  indicator_nonneg (fun _ _ => noiseSliceBound_nonneg _ _) _

lemma abs_noiseFeature_le {F h H : ℝ → Vec3 → Vec3 → ℝ} (h0 : ∀ r ∈ Icc 0 t, ∀ x v, 0 ≤ F r x v)
    (hF : ∀ r ∈ Icc 0 t, ∀ x v, F r x v ≤ gaussBound γ A x v)
    (hh : ∀ r ∈ Icc 0 t, ∀ x v, |h r x v| ≤ |H r x v|) (y : ℝ × CollT) :
    |noiseFeature κ t F h y| ≤ noiseBound κ γ A t H y := by
  unfold noiseFeature noiseBound
  by_cases hy : y.1 ∈ Ioo (0 : ℝ) t
  · have hI := Ioo_subset_Icc_self hy
    rw [indicator_of_mem hy, indicator_of_mem hy]
    exact abs_noiseSlice_le (h0 _ hI) (hF _ hI) (hh _ hI) y.2
  · rw [indicator_of_notMem hy, indicator_of_notMem hy, abs_zero]

/-! ### Measurability -/

lemma measurable_fourT_param {α : Type*} [MeasurableSpace α] {h : α → Vec3 → Vec3 → ℝ}
    (hm : Measurable fun q : α × Vec3 × Vec3 => h q.1 q.2.1 q.2.2) :
    Measurable fun y : α × CollT => fourT (h y.1) y.2 := by
  have key : ∀ m : CollT → CollT, Measurable m →
      Measurable fun y : α × CollT => |h y.1 (m y.2).1.1 (m y.2).1.2| := fun m hm' =>
    continuous_abs.measurable.comp (hm.comp (measurable_fst.prodMk (hm'.comp measurable_snd).fst))
  exact (((key swapT mp_swapT.measurable).add
    (key (exchT ∘ swapT) (mp_exchT.measurable.comp mp_swapT.measurable))).add
    (key id measurable_id)).add (key exchT mp_exchT.measurable)

lemma measurable_noiseWeight_gauss : Measurable (noiseWeight κ (gaussBound γ A)) := by
  have h1 : Measurable fun y : CollT => gaussBound γ A y.1.1 y.1.2 :=
    continuous_gaussBound.measurable.comp measurable_fst
  have h2 : Measurable fun y : CollT => gaussBound γ A y.1.1 y.2.1 :=
    continuous_gaussBound.measurable.comp mp_exchT.measurable.fst
  exact ((continuous_Bk.measurable.mul h1).mul h2).const_mul _

lemma measurable_noiseSliceBound {H : Vec3 → Vec3 → ℝ} (hm : Measurable (Function.uncurry H)) :
    Measurable (noiseSliceBound κ γ A H) :=
  measurable_noiseWeight_gauss.sqrt.mul
    ((measurable_fourT_param (α := Unit) (h := fun _ => H) (hm.comp measurable_snd)).comp
      (f := fun y : CollT => ((), y)) (measurable_const.prodMk measurable_id))

lemma measurable_noiseBound {H : ℝ → Vec3 → Vec3 → ℝ} (hm : IsMeasurableOn t H) :
    Measurable (noiseBound κ γ A t H) := by
  have h1 := measurable_fourT_param (h := fun s : Icc (0 : ℝ) t => H s) hm
  exact measurable_indicator_time (f := fun r y => noiseSliceBound κ γ A (H r) y)
    ((measurable_noiseWeight_gauss.comp measurable_snd).sqrt.mul h1)

/-! ### Finite norms -/

lemma lintegral_slice_sq_le {f : Vec3 → Vec3 → ℝ} (hf : HasSlowGrowth b M f) (v : Vec3) :
    ∫⁻ x : Vec3, ENNReal.ofReal (f x v ^ 2) ≤ ENNReal.ofReal ((M * Real.exp (b * normSq3 v)) ^ 2) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (hf.integrable_sq v) (ae_of_all _ fun _ => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (hf.bound_sq v)

/-- The constant of the initial integrand. -/
noncomputable def initialConst (γ A b : ℝ) : ℝ := A * ∫ v : Vec3, Real.exp (-((γ - 2 * b) * normSq3 v))

lemma initialConst_nonneg (hA : 0 ≤ A) : 0 ≤ initialConst γ A b :=
  mul_nonneg hA (integral_nonneg fun _ => (Real.exp_pos _).le)

lemma initialFeature_gauss_sq (hA : 0 ≤ A) (H : Vec3 → Vec3 → ℝ) (x v : Vec3) :
    initialFeature (gaussBound γ A) H (x, v) ^ 2 = A * Real.exp (-(γ * normSq3 v)) * H x v ^ 2 := by
  rw [sq, initialFeature_mul (gaussBound_nonneg hA)]
  unfold gaussBound
  ring

theorem lintegral_initialFeature_gauss_le (hA : 0 ≤ A) (hbγ : 2 * b < γ) {H : Vec3 → Vec3 → ℝ}
    (hH : HasSlowGrowth b M H) :
    ∫⁻ z, ENNReal.ofReal (initialFeature (gaussBound γ A) H z ^ 2) ∂phM ≤
      ENNReal.ofReal (initialConst γ A b * M ^ 2) := by
  have hm : Measurable fun z => ENNReal.ofReal (initialFeature (gaussBound γ A) H z ^ 2) :=
    ((measurable_initialFeature continuous_gaussBound.measurable hH.continuous.measurable).pow_const 2).ennreal_ofReal
  have hI : Integrable fun v : Vec3 => A * M ^ 2 * Real.exp (-((γ - 2 * b) * normSq3 v)) :=
    (integrable_gauss (sub_pos.mpr hbγ)).const_mul _
  rw [lintegral_prod_symm' _ hm]
  calc _ ≤ ∫⁻ v : Vec3, ENNReal.ofReal (A * M ^ 2 * Real.exp (-((γ - 2 * b) * normSq3 v))) := by
        refine lintegral_mono fun v => ?_
        have hc : 0 ≤ A * Real.exp (-(γ * normSq3 v)) := mul_nonneg hA (Real.exp_pos _).le
        simp only [initialFeature_gauss_sq hA, ENNReal.ofReal_mul hc]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine (mul_le_mul_right (lintegral_slice_sq_le hH v) _).trans (le_of_eq ?_)
        rw [← ENNReal.ofReal_mul hc]
        congr 1
        rw [mul_pow, ← Real.exp_nat_mul, show -((γ - 2 * b) * normSq3 v) =
          -(γ * normSq3 v) + ((2 : ℕ) : ℝ) * (b * normSq3 v) by push_cast; ring, Real.exp_add]
        ring
    _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun v => by positivity), integral_const_mul]
        unfold initialConst
        congr 1
        ring

/-- The weight of the dominating noise integrand at one pair of velocities. -/
lemma noiseWeight_gauss_le (x v w : Vec3) (ω : UnitSphere3) :
    noiseWeight κ (gaussBound γ A) ((x, v), (w, ω)) * (16 * (M * (Real.exp (b * normSq3 v) *
      Real.exp (b * normSq3 w))) ^ 2) ≤
      8 * (κ ^ 2)⁻¹ * A ^ 2 * M ^ 2 * speedDecay (γ - 2 * b) w * speedDecay (γ - 2 * b) v := by
  have hE : ∀ u : Vec3, Real.exp (-(γ * normSq3 u)) * Real.exp (b * normSq3 u) ^ 2 =
      Real.exp (-((γ - 2 * b) * normSq3 u)) := fun u => by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  have hB : Bk ((x, v), (w, ω)) ≤ (1 + norm3 v) * (1 + norm3 w) := kernelB_le v w ω
  have hD : 0 ≤ 8 * (κ ^ 2)⁻¹ * A ^ 2 * M ^ 2 * (Real.exp (-((γ - 2 * b) * normSq3 v)) *
      Real.exp (-((γ - 2 * b) * normSq3 w))) := by positivity
  calc _ = Bk ((x, v), (w, ω)) * (8 * (κ ^ 2)⁻¹ * A ^ 2 * M ^ 2 * (Real.exp (-((γ - 2 * b) * normSq3 v)) *
        Real.exp (-((γ - 2 * b) * normSq3 w)))) := by
        rw [← hE v, ← hE w]
        unfold noiseWeight gaussBound
        rw [one_div, mul_inv]
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hB hD
    _ = _ := by
        unfold speedDecay
        ring

lemma fourSum_sq_le (g : Vec3 → ℝ) (v w ω : Vec3) :
    fourSum g v w ω ^ 2 ≤ 4 * (g (postCollisionV v w ω) ^ 2 + g (postCollisionVStar v w ω) ^ 2 + g v ^ 2 +
      g w ^ 2) := by
  unfold fourSum
  rw [← sq_abs (g (postCollisionV v w ω)), ← sq_abs (g (postCollisionVStar v w ω)), ← sq_abs (g v),
    ← sq_abs (g w)]
  generalize |g (postCollisionV v w ω)| = a₁
  generalize |g (postCollisionVStar v w ω)| = a₂
  generalize |g v| = a₃
  generalize |g w| = a₄
  nlinarith [sq_nonneg (a₁ - a₂), sq_nonneg (a₁ - a₃), sq_nonneg (a₁ - a₄), sq_nonneg (a₂ - a₃),
    sq_nonneg (a₂ - a₄), sq_nonneg (a₃ - a₄)]

/-- The integral over `x` of the squared four absolute values, at fixed velocities. -/
lemma lintegral_fourSum_sq_le (hb : 0 ≤ b) {H : Vec3 → Vec3 → ℝ} (hH : HasSlowGrowth b M H) (v w : Vec3)
    {ω : Vec3} (hω : normSq3 ω = 1) :
    ∫⁻ x : Vec3, ENNReal.ofReal (fourSum (H x) v w ω ^ 2) ≤
      ENNReal.ofReal (16 * (M * (Real.exp (b * normSq3 v) * Real.exp (b * normSq3 w))) ^ 2) := by
  set E : ℝ := (M * (Real.exp (b * normSq3 v) * Real.exp (b * normSq3 w))) ^ 2 with hE
  have hM := hH.nonneg
  have hE0 : 0 ≤ E := sq_nonneg _
  have hmeas : ∀ u, Measurable fun x : Vec3 => ENNReal.ofReal (H x u ^ 2) := fun u =>
    ((hH.continuous.comp (continuous_id.prodMk continuous_const)).measurable.pow_const 2).ennreal_ofReal
  obtain ⟨h1, h2, h3, h4⟩ := four_le (φ := fun u => ∫⁻ x : Vec3, ENNReal.ofReal (H x u ^ 2)) (v := v) (w := w)
    (E := ENNReal.ofReal E) hω fun u hu => (lintegral_slice_sq_le hH u).trans
      (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (mul_nonneg hM (Real.exp_pos _).le) (growth_le_pair hb hM hu) 2))
  calc _ ≤ ∫⁻ x : Vec3, ENNReal.ofReal 4 * (ENNReal.ofReal (H x (postCollisionV v w ω) ^ 2) +
        ENNReal.ofReal (H x (postCollisionVStar v w ω) ^ 2) + ENNReal.ofReal (H x v ^ 2) +
        ENNReal.ofReal (H x w ^ 2)) := by
        refine lintegral_mono fun x => (ENNReal.ofReal_le_ofReal (fourSum_sq_le (H x) v w ω)).trans (le_of_eq ?_)
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ ENNReal.ofReal 4 * (ENNReal.ofReal E + ENNReal.ofReal E + ENNReal.ofReal E + ENNReal.ofReal E) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_right _ (hmeas _),
          lintegral_add_right _ (hmeas _), lintegral_add_right _ (hmeas _)]
        gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_add hE0 hE0, ← ENNReal.ofReal_add (by positivity) hE0,
          ← ENNReal.ofReal_add (by positivity) hE0, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        ring

lemma noiseSliceBound_sq (hA : 0 ≤ A) (H : Vec3 → Vec3 → ℝ) (x v w : Vec3) (ω : UnitSphere3) :
    noiseSliceBound κ γ A H ((x, v), (w, ω)) ^ 2 =
      noiseWeight κ (gaussBound γ A) ((0, v), (w, ω)) * fourSum (H x) v w (WithLp.ofLp ω.1) ^ 2 := by
  unfold noiseSliceBound
  rw [mul_pow, Real.sq_sqrt (noiseWeight_nonneg (gaussBound_nonneg hA) _)]
  rfl

/-- The squared noise integrand, integrated over `x` at fixed velocities. -/
lemma lintegral_noiseSliceBound_position (hA : 0 ≤ A) (hb : 0 ≤ b) {H : Vec3 → Vec3 → ℝ}
    (hH : HasSlowGrowth b M H) (v w : Vec3) (ω : UnitSphere3) :
    ∫⁻ x : Vec3, ENNReal.ofReal (noiseSliceBound κ γ A H ((x, v), (w, ω)) ^ 2) ≤
      ENNReal.ofReal (8 * (κ ^ 2)⁻¹ * A ^ 2 * M ^ 2 * speedDecay (γ - 2 * b) w * speedDecay (γ - 2 * b) v) := by
  have h0 := noiseWeight_nonneg (κ := κ) (gaussBound_nonneg (γ := γ) hA) ((0, v), (w, ω))
  simp only [noiseSliceBound_sq hA, ENNReal.ofReal_mul h0]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right (lintegral_fourSum_sq_le hb hH v w (H3.sphere_normSq ω)) _).trans ?_
  rw [← ENNReal.ofReal_mul h0]
  exact ENNReal.ofReal_le_ofReal (noiseWeight_gauss_le 0 v w ω)

/-- The constant of the noise integrand at one time. -/
noncomputable def noiseConst (κ γ A b : ℝ) : ℝ :=
  8 * (κ ^ 2)⁻¹ * A ^ 2 * (∫ v, speedDecay (γ - 2 * b) v) ^ 2 * sphereMeasure3.real univ

lemma noiseConst_nonneg : 0 ≤ noiseConst κ γ A b := by
  unfold noiseConst
  positivity

lemma lintegral_mul_speedDecay {c K : ℝ} (hc : 0 < c) (hK : 0 ≤ K) :
    ∫⁻ v, ENNReal.ofReal (K * speedDecay c v) = ENNReal.ofReal (K * ∫ v, speedDecay c v) := by
  rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_speedDecay hc).const_mul K)
    (ae_of_all _ fun v => mul_nonneg hK (speedDecay_nonneg c v)), integral_const_mul]

theorem lintegral_noiseSliceBound_le (hA : 0 ≤ A) (hb : 0 ≤ b) (hbγ : 2 * b < γ) {H : Vec3 → Vec3 → ℝ}
    (hH : HasSlowGrowth b M H) :
    ∫⁻ y, ENNReal.ofReal (noiseSliceBound κ γ A H y ^ 2) ∂collM ≤
      ENNReal.ofReal (noiseConst κ γ A b * M ^ 2) := by
  have : SFinite sphereMeasure3 := sfinite_sphere
  have hc : 0 < γ - 2 * b := sub_pos.mpr hbγ
  have hm : Measurable fun y => ENNReal.ofReal (noiseSliceBound κ γ A H y ^ 2) :=
    ((measurable_noiseSliceBound hH.continuous.measurable).pow_const 2).ennreal_ofReal
  set K : ℝ := 8 * (κ ^ 2)⁻¹ * A ^ 2 * M ^ 2 with hK
  set J : ℝ := ∫ v, speedDecay (γ - 2 * b) v with hJ
  have hK0 : 0 ≤ K := by positivity
  have hJ0 : 0 ≤ J := integral_nonneg (speedDecay_nonneg _)
  have hin : ∀ q : Vec3 × UnitSphere3,
      ∫⁻ p : Vec3 × Vec3, ENNReal.ofReal (noiseSliceBound κ γ A H (p, q) ^ 2) ∂phM ≤
        ENNReal.ofReal (K * J * speedDecay (γ - 2 * b) q.1) := fun q => by
    have hq : 0 ≤ K * speedDecay (γ - 2 * b) q.1 := mul_nonneg hK0 (speedDecay_nonneg _ _)
    rw [lintegral_prod_symm' (fun p => ENNReal.ofReal (noiseSliceBound κ γ A H (p, q) ^ 2))
      (hm.comp measurable_prodMk_right)]
    refine (lintegral_mono fun v => lintegral_noiseSliceBound_position hA hb hH v q.1 q.2).trans ?_
    rw [lintegral_mul_speedDecay hc hq]
    exact le_of_eq (congrArg ENNReal.ofReal (by ring))
  calc _ = ∫⁻ q, ∫⁻ p, ENNReal.ofReal (noiseSliceBound κ γ A H (p, q) ^ 2) ∂phM
          ∂((volume : Measure Vec3).prod sphereMeasure3) := lintegral_prod_symm' _ hm
    _ ≤ ∫⁻ q : Vec3 × UnitSphere3, ENNReal.ofReal (K * J * speedDecay (γ - 2 * b) q.1)
          ∂((volume : Measure Vec3).prod sphereMeasure3) := lintegral_mono hin
    _ ≤ ∫⁻ w : Vec3, ∫⁻ _ω : UnitSphere3, ENNReal.ofReal (K * J * speedDecay (γ - 2 * b) w) ∂sphereMeasure3 :=
        lintegral_prod_le _
    _ = ENNReal.ofReal (K * J * J) * sphereMeasure3 univ := by
        simp only [lintegral_const]
        rw [lintegral_mul_const' _ _ (measure_ne_top _ _), lintegral_mul_speedDecay hc (by positivity)]
    _ = _ := by
        rw [← ofReal_measureReal (measure_ne_top _ _), ← ENNReal.ofReal_mul (by positivity)]
        unfold noiseConst
        congr 1
        rw [hK, ← hJ]
        ring

theorem lintegral_noiseBound_le (hA : 0 ≤ A) (hb : 0 ≤ b) (hbγ : 2 * b < γ) (ht : t ∈ Icc 0 T)
    {H : ℝ → Vec3 → Vec3 → ℝ} (hH : ∀ r ∈ Icc 0 t, HasSlowGrowth b M (H r)) :
    ∫⁻ y, ENNReal.ofReal (noiseBound κ γ A t H y ^ 2) ∂noiseMeasure ≤
      ENNReal.ofReal (noiseConst κ γ A b * T * M ^ 2) := by
  have hN : 0 ≤ noiseConst κ γ A b * M ^ 2 := mul_nonneg noiseConst_nonneg (sq_nonneg _)
  calc _ ≤ ∫⁻ r : ℝ, ∫⁻ y, ENNReal.ofReal (noiseBound κ γ A t H (r, y) ^ 2) ∂collM := lintegral_prod_le _
    _ ≤ ∫⁻ r : ℝ, (Icc 0 t).indicator (fun _ => ENNReal.ofReal (noiseConst κ γ A b * M ^ 2)) r := by
        refine lintegral_mono fun r => ?_
        by_cases hr : r ∈ Ioo (0 : ℝ) t
        · have hI := Ioo_subset_Icc_self hr
          have e : ∀ y, noiseBound κ γ A t H (r, y) = noiseSliceBound κ γ A (H r) y := fun y =>
            indicator_of_mem hr _
          simp only [e, indicator_of_mem hI]
          exact lintegral_noiseSliceBound_le hA hb hbγ (hH r hI)
        · have e : ∀ y, noiseBound κ γ A t H (r, y) = 0 := fun y => indicator_of_notMem hr _
          simp only [e, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, ENNReal.ofReal_zero,
            lintegral_zero]
          exact zero_le
    _ = ENNReal.ofReal (noiseConst κ γ A b * M ^ 2) * ENNReal.ofReal (t - 0) := by
        rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc]
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul hN]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [sub_zero]
        have h1 := mul_le_mul_of_nonneg_left ht.2 hN
        linarith

/-! ### Dominated convergence in `L²` -/

section Dominated

variable {β ι : Type*} [MeasurableSpace β] {μ : Measure β} {l : Filter ι} [l.IsCountablyGenerated]

/-- Pointwise convergence below one square integrable function gives convergence of the classes in `L²`. -/
theorem lpClass_tendsto {fs : ι → β → ℝ} {f g : β → ℝ} (hfs : ∀ i, Measurable (fs i)) (hf : Measurable f)
    (hg : Measurable g) (hgi : ∫⁻ y, ENNReal.ofReal (g y ^ 2) ∂μ < ⊤) (hfsb : ∀ i y, |fs i y| ≤ |g y|)
    (hfb : ∀ y, |f y| ≤ |g y|) (hlim : ∀ y, Tendsto (fun i => fs i y) l (𝓝 (f y))) :
    Tendsto (fun i => lpClass μ (fs i)) l (𝓝 (lpClass μ f)) := by
  have hgL : MemLp g 2 μ := memLp_of_lintegral_sq hg hgi
  have hfsL : ∀ i, MemLp (fs i) 2 μ := fun i => hgL.mono (hfs i).aestronglyMeasurable (ae_of_all _ (hfsb i))
  have hfL : MemLp f 2 μ := hgL.mono hf.aestronglyMeasurable (ae_of_all _ hfb)
  have hsq : ∀ i, ‖lpClass μ (fs i) - lpClass μ f‖ ^ 2 = ∫ y, (fs i y - f y) * (fs i y - f y) ∂μ := fun i => by
    rw [lpClass_sub (hfsL i) hfL, ← real_inner_self_eq_norm_sq]
    exact inner_lpClass ((hfsL i).sub hfL) ((hfsL i).sub hfL)
  have h1 : Tendsto (fun i => ∫ y, (fs i y - f y) * (fs i y - f y) ∂μ) l
      (𝓝 (∫ y, (f y - f y) * (f y - f y) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y => 4 * g y ^ 2)
      (Eventually.of_forall fun i => (((hfs i).sub hf).mul ((hfs i).sub hf)).aestronglyMeasurable)
      (Eventually.of_forall fun i => ae_of_all _ fun y => ?_) (hgL.integrable_sq.const_mul 4)
      (ae_of_all _ fun y => ((hlim y).sub_const _).mul ((hlim y).sub_const _))
    have h2 : |fs i y - f y| ≤ 2 * |g y| := (abs_sub _ _).trans (by linarith [hfsb i y, hfb y])
    rw [Real.norm_eq_abs, abs_mul]
    calc _ ≤ (2 * |g y|) * (2 * |g y|) := mul_le_mul h2 h2 (abs_nonneg _) (by positivity)
      _ = 4 * |g y| ^ 2 := by ring
      _ = _ := by rw [sq_abs]
  simp only [sub_self, mul_zero, integral_zero] at h1
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h3 := h1.sqrt
  rw [Real.sqrt_zero] at h3
  refine h3.congr fun i => ?_
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

end Dominated

/-! ### Pointwise limits of the integrands -/

section Limits

variable {ι : Type*} {l : Filter ι} {Fs hs : ι → ℝ → Vec3 → Vec3 → ℝ} {F h : ℝ → Vec3 → Vec3 → ℝ}

lemma tendsto_initialFeature (hF : ∀ x v, Tendsto (fun i => Fs i 0 x v) l (𝓝 (F 0 x v)))
    (hh : ∀ x v, Tendsto (fun i => hs i 0 x v) l (𝓝 (h 0 x v))) (z : Vec3 × Vec3) :
    Tendsto (fun i => initialFeature (Fs i 0) (hs i 0) z) l (𝓝 (initialFeature (F 0) (h 0) z)) :=
  (hF z.1 z.2).sqrt.mul (hh z.1 z.2)

lemma tendsto_noiseFeature (hF : ∀ r ∈ Icc 0 t, ∀ x v, Tendsto (fun i => Fs i r x v) l (𝓝 (F r x v)))
    (hh : ∀ r ∈ Icc 0 t, ∀ x v, Tendsto (fun i => hs i r x v) l (𝓝 (h r x v))) (y : ℝ × CollT) :
    Tendsto (fun i => noiseFeature κ t (Fs i) (hs i) y) l (𝓝 (noiseFeature κ t F h y)) := by
  unfold noiseFeature
  by_cases hy : y.1 ∈ Ioo (0 : ℝ) t
  · have hI := Ioo_subset_Icc_self hy
    simp only [indicator_of_mem hy]
    exact ((((hF _ hI _ _).const_mul _).mul (hF _ hI _ _)).const_mul _).sqrt.mul
      ((((hh _ hI _ _).add (hh _ hI _ _)).sub (hh _ hI _ _)).sub (hh _ hI _ _))
  · simp only [indicator_of_notMem hy]
    exact tendsto_const_nhds

end Limits

end HardSphereFluctuations.Proofs.Volume.FeaturesAux
