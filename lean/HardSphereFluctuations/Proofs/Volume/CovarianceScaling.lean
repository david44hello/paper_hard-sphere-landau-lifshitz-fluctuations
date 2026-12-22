-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Volume.Majorant
public import HardSphereFluctuations.Proofs.Volume.Tests
import HardSphereFluctuations.Proofs.Volume.Features
import Mathlib.Algebra.Order.Field.Pointwise
import Mathlib.Tactic

@[expose] public section

/-!
# The rescaling of the covariance [O, (2.23)] into (5.2)

With `m l² = κ` the first term has the factor `m l³ (κ l)⁻¹ = 1` and the bracket has the factor
`m l³ (l / κ) (κ l)⁻² = κ⁻²`.
-/

namespace HardSphereFluctuations.Proofs.Volume

open scoped BigOperators
open MeasureTheory Set

variable {κ T γ A l : ℝ} {G : ℝ → Vec3 → Vec3 → ℝ}

namespace CovarianceScalingAux

open HardSphereFluctuations.Lemma62
open HardSphereFluctuations.Lemma62.MildEvolution.MildEstimatesAux

attribute [local instance] H3.sphere_finite

/-! ### Changes of variables -/

/-- A change of variables with a constant Jacobian. No integrability is needed. -/
lemma integral_of_map {X : Type*} [MeasurableSpace X] {μ : Measure X} (e : X ≃ᵐ X) {c : ℝ} (hc : 0 < c)
    (he : μ.map e = ENNReal.ofReal c⁻¹ • μ) (g : X → ℝ) : ∫ q, g q ∂μ = c * ∫ q, g (e q) ∂μ := by
  rw [← integral_map_equiv e g, he, integral_smul_measure, ENNReal.toReal_ofReal (inv_pos.mpr hc).le,
    smul_eq_mul, mul_inv_cancel_left₀ hc.ne']

/-- The dilation `(x, v) ↦ (l x, v)` of phase space. -/
noncomputable def dilatePhase (hl : l ≠ 0) : Phase ≃ᵐ Phase :=
  (MeasurableEquiv.smul₀ l hl).prodCongr (MeasurableEquiv.refl Vec3)

lemma map_dilatePhase (hl : 0 < l) :
    (volume : Measure Phase).map (dilatePhase hl.ne') = ENNReal.ofReal (l ^ 3)⁻¹ • volume := by
  have h2 := Measure.map_prod_map (volume : Measure Vec3) (volume : Measure Vec3)
    (measurable_const_smul l) measurable_id
  rw [Measure.map_addHaar_smul (volume : Measure Vec3) hl.ne', Measure.map_id, Measure.prod_smul_left] at h2
  have h3 : |(l ^ Module.finrank ℝ Vec3)⁻¹| = (l ^ 3)⁻¹ := by
    rw [abs_of_pos (by positivity)]
    simp
  rw [h3] at h2
  exact h2.symm

/-- `∫ g(x, v) dx dv = l³ ∫ g(l x, v) dx dv`. -/
lemma integral_dilate (hl : 0 < l) (g : Phase → ℝ) :
    ∫ z : Phase, g z = l ^ 3 * ∫ z : Phase, g (l • z.1, z.2) :=
  integral_of_map (dilatePhase hl.ne') (pow_pos hl 3) (map_dilatePhase hl) g

/-- The dilation of the position with further variables. -/
lemma integral_dilate_prod {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [SFinite ν] (hl : 0 < l)
    (g : Phase × Y → ℝ) : ∫ q, g q ∂((volume : Measure Phase).prod ν) =
      l ^ 3 * ∫ q : Phase × Y, g ((l • q.1.1, q.1.2), q.2) ∂((volume : Measure Phase).prod ν) := by
  refine integral_of_map ((dilatePhase hl.ne').prodCongr (MeasurableEquiv.refl Y)) (pow_pos hl 3) ?_ g
  have h := Measure.map_prod_map (volume : Measure Phase) ν (dilatePhase hl.ne').measurable measurable_id
  rw [map_dilatePhase hl, Measure.map_id, Measure.prod_smul_left] at h
  exact h.symm

open scoped Pointwise in
/-- The change of time `τ = l s / κ`. -/
lemma integral_time (hκ : 0 < κ) (hl : 0 < l) (r t : ℝ) (g : ℝ → ℝ) :
    ∫ τ in Ioo (l * (r / κ)) (l * (t / κ)), g τ = l / κ * ∫ s in Ioo r t, g (l * (s / κ)) := by
  have ha : 0 < l / κ := div_pos hl hκ
  have h := Measure.setIntegral_comp_smul_of_pos (volume : Measure ℝ) g (Ioo r t) ha
  have e : ∀ s : ℝ, l * (s / κ) = l / κ * s := fun s => by ring
  rw [LinearOrderedField.smul_Ioo ha] at h
  simp only [smul_eq_mul, Module.finrank_self, pow_one] at h
  simp only [e]
  rw [h, mul_inv_cancel_left₀ ha.ne']

/-! ### The rescaled density and test at a rescaled point -/

lemma inv_smul_dilate (hl : 0 < l) (x : Vec3) : l⁻¹ • l • x = x := inv_smul_smul₀ hl.ne' x

lemma scaledFlow_apply (hκ : 0 < κ) (hl : 0 < l) (s : ℝ) (x v : Vec3) :
    scaledFlow κ l G (l * (s / κ)) (l • x) v = (κ * l)⁻¹ * G s x v := by
  have e : κ / l * (l * (s / κ)) = s := by field_simp
  rw [scaledFlow, e, inv_smul_dilate hl]

lemma scaledObs_apply (hl : 0 < l) (f : Vec3 → Vec3 → ℝ) (x v : Vec3) :
    scaledObs l (fun z : Phase => f z.1 z.2) (l • x, v) = f x v := by
  change f (l⁻¹ • l • x) v = f x v
  rw [inv_smul_dilate hl]

lemma flight_dilate (x v : Vec3) (s r : ℝ) :
    l • x + (l * (s / κ) - l * (r / κ)) • v = l • (x + ((s - r) / κ) • v) := by
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-! ### Absolute convergence of one collision -/

lemma density_const_nonneg (hG : IsGaussianDensity T γ A G) {t : ℝ} (ht : t ∈ Icc 0 T) : 0 ≤ A :=
  nonneg_of_mul_nonneg_left ((hG.nonneg t ht 0 0).trans (hG.bound t ht 0 0)) (Real.exp_pos _)

lemma kernel_le (v w ω : Vec3) (hω : normSq3 ω = 1) : collisionKernelB v w ω ≤ norm3 (sub3 v w) := by
  refine max_le (nrm_nonneg _) ((le_abs_self _).trans (Real.abs_le_sqrt ?_))
  have hcs : dot3 (sub3 v w) ω ^ 2 ≤ normSq3 (sub3 v w) * normSq3 ω := by
    simp only [normSq3, dot3, Fin.sum_univ_three]
    nlinarith [sq_nonneg (sub3 v w 0 * ω 1 - sub3 v w 1 * ω 0), sq_nonneg (sub3 v w 0 * ω 2 - sub3 v w 2 * ω 0),
      sq_nonneg (sub3 v w 1 * ω 2 - sub3 v w 2 * ω 1)]
  rwa [hω, mul_one] at hcs

variable {b C : ℝ} {k : Vec3 → Vec3 → ℝ}

lemma pairDiff_le (hk : HasSlowGrowth b C k) (hb : 0 ≤ b) (x v w ω : Vec3) (hω : normSq3 ω = 1) :
    |pairDiff (k x) v w ω| ≤ 4 * (C * (Real.exp (b * normSq3 v) * Real.exp (b * normSq3 w))) := by
  have hE := energy_conserved v w ω hω
  have hterm : ∀ u : Vec3, normSq3 u ≤ normSq3 v + normSq3 w →
      |k x u| ≤ C * (Real.exp (b * normSq3 v) * Real.exp (b * normSq3 w)) := by
    intro u hu
    refine (hk.bound x u).trans (mul_le_mul_of_nonneg_left ?_ hk.nonneg)
    rw [← Real.exp_add, ← mul_add]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu hb)
  have h1 := abs_le.mp (hterm (postCollisionV v w ω) (by linarith [nsq_nonneg (postCollisionVStar v w ω)]))
  have h2 := abs_le.mp (hterm (postCollisionVStar v w ω) (by linarith [nsq_nonneg (postCollisionV v w ω)]))
  have h3 := abs_le.mp (hterm v (by linarith [nsq_nonneg w]))
  have h4 := abs_le.mp (hterm w (by linarith [nsq_nonneg v]))
  unfold pairDiff
  exact abs_le.mpr ⟨by linarith [h1.1, h2.1, h3.2, h4.2], by linarith [h1.2, h2.2, h3.1, h4.1]⟩

/-- The dominating function of one collision in the velocity of the partner. -/
noncomputable def partnerBound (γ A b C : ℝ) (v w : Vec3) : ℝ :=
  8 * A * C * (1 + norm3 v) * Real.exp (b * normSq3 v) * ((1 + norm3 w) * Real.exp (-((γ - b) * normSq3 w)))

lemma integrable_partnerBound (hbγ : b < γ) (v : Vec3) : Integrable (partnerBound γ A b C v) := by
  have hΔ : 0 < (γ - b) / 2 := by linarith
  refine Integrable.const_mul (((integrable_gauss hΔ).const_mul (1 + (Real.sqrt ((γ - b) / 2))⁻¹)).mono' ?_
    (ae_of_all _ fun w => ?_)) _
  · exact ((continuous_const.add continuous_nrm).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_nsq).neg)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (mul_nonneg (by linarith [nrm_nonneg w]) (Real.exp_pos _).le)]
    refine (mul_le_mul_of_nonneg_right (one_add_nrm_le hΔ w) (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring

lemma abs_colI_le_partnerBound (hG : IsGaussianDensity T γ A G) {s : ℝ} (hs : s ∈ Icc 0 T)
    (hk : HasSlowGrowth b C k) (hb : 0 ≤ b) (x v w : Vec3) (ω : UnitSphere3) :
    |colI (G s) k x v w ω| ≤ partnerBound γ A b C v w := by
  have hω := H3.sphere_normSq ω
  have hA := density_const_nonneg hG hs
  have hC := hk.nonneg
  have hv := nrm_nonneg v
  have hw := nrm_nonneg w
  have hB0 : 0 ≤ collisionKernelB v w (WithLp.ofLp ω.1) := le_max_left 0 _
  have hB := (kernel_le v w (WithLp.ofLp ω.1) hω).trans (nrm_sub_le v w)
  have hG0 := hG.nonneg s hs x w
  have hGb := hG.bound s hs x w
  have hD := pairDiff_le hk hb x v w (WithLp.ofLp ω.1) hω
  unfold colI
  rw [abs_mul, abs_of_nonneg (mul_nonneg hB0 hG0)]
  calc _ ≤ 2 * ((1 + norm3 v) * (1 + norm3 w)) * (A * Real.exp (-(γ * normSq3 w))) *
        (4 * (C * (Real.exp (b * normSq3 v) * Real.exp (b * normSq3 w)))) :=
        mul_le_mul (mul_le_mul hB hGb hG0 (by positivity)) hD (abs_nonneg _) (by positivity)
    _ = 8 * A * C * (1 + norm3 v) * Real.exp (b * normSq3 v) *
        ((1 + norm3 w) * (Real.exp (-(γ * normSq3 w)) * Real.exp (b * normSq3 w))) := by ring
    _ = _ := by
        rw [← Real.exp_add, partnerBound]
        congr 4
        ring

lemma continuous_density (hG : IsGaussianDensity T γ A G) {s : ℝ} (hs : s ∈ Icc 0 T) :
    Continuous (Function.uncurry (G s)) :=
  continuous_slice hG.continuousOn hs

/-- The collision integrand is integrable on the product of the velocities and the sphere. -/
lemma integrable_colI_prod (hG : IsGaussianDensity T γ A G) {s : ℝ} (hs : s ∈ Icc 0 T)
    (hk : HasSlowGrowth b C k) (hb : 0 ≤ b) (hbγ : b < γ) (x v : Vec3) :
    Integrable (fun p : Vec3 × UnitSphere3 => colI (G s) k x v p.1 p.2)
      ((volume : Measure Vec3).prod sphereMeasure3) := by
  have hω : Continuous fun p : Vec3 × UnitSphere3 => (WithLp.ofLp p.2.1 : Vec3) :=
    continuous_sphere_coe.comp continuous_snd
  have hc : Continuous fun p : Vec3 × UnitSphere3 => colI (G s) k x v p.1 p.2 := by
    unfold colI
    refine ((continuous_kernelB continuous_const continuous_fst hω).mul ?_).mul
      (continuous_pairDiff (h := fun _ => k x) ?_ continuous_const continuous_fst hω)
    · exact (continuous_density hG hs).comp (continuous_const.prodMk continuous_fst)
    · exact hk.continuous.comp (continuous_const.prodMk continuous_snd)
  exact ((integrable_partnerBound hbγ v).comp_fst sphereMeasure3).mono' hc.aestronglyMeasurable
    (ae_of_all _ fun p => abs_colI_le_partnerBound hG hs hk hb x v p.1 p.2)

/-! ### The backward series -/

/-- Each term of the mild series grows slowly, with an exponent below `γ`. -/
lemma mildTerm_growth (hκ : 0 < κ) (hG : IsGaussianDensity T γ A G) (hb : 0 ≤ b) (hbγ : b < γ)
    (hk : HasSlowGrowth b C k) {t : ℝ} (ht : t ∈ Icc 0 T) (n : ℕ) {s : ℝ} (hs : s ∈ Icc 0 t) :
    ∃ b₁ C₁ : ℝ, 0 ≤ b₁ ∧ b₁ < γ ∧ HasSlowGrowth b₁ C₁ (mildTerm κ G t k n s) := by
  obtain ⟨b₁, hb₁, hb₁γ⟩ := exists_between hbγ
  obtain ⟨a, -, -, hgr⟩ := exists_majorantTerm_growth (T := T) hκ (density_const_nonneg hG ht) hb hb₁ hb₁γ
  exact ⟨b₁, C * a n, hb.trans hb₁.le, hb₁γ, ((hgr C k hk t ht n).2 s hs).of_abs_le
    (continuous_slice (mildTerm_continuousOn hκ hG hb hbγ hk ht n) hs)
    fun x v => abs_mildTerm_le hκ hG hb hbγ hk ht n hs x v⟩

/-- One collision at a rescaled point. -/
lemma backwardCollision_scaled {F F' : Vec3 → Vec3 → ℝ} {c : ℝ} {h' : Phase → ℝ} {x v : Vec3}
    (hF : ∀ w, F' (l • x) w = c * F x w) (hh : ∀ w, h' (l • x, w) = k x w)
    (hI : Integrable (fun p : Vec3 × UnitSphere3 => colI F k x v p.1 p.2)
      ((volume : Measure Vec3).prod sphereMeasure3)) :
    backwardCollision F' h' (l • x, v) = c * adjointCollision F k x v := by
  have e : adjointCollision F k x v =
      ∫ p : Vec3 × UnitSphere3, colI F k x v p.1 p.2 ∂((volume : Measure Vec3).prod sphereMeasure3) :=
    (integral_prod _ hI).symm
  rw [e, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [testDiff, pairDiff, colI, hF, hh]
  ring

end CovarianceScalingAux

open CovarianceScalingAux

/-- The terms of the backward series in the rescaled variables. -/
theorem backwardTerm_scaled (hκ : 0 < κ) (hl : 0 < l) (hG : IsGaussianDensity T γ A G) {b C : ℝ} (hb : 0 ≤ b)
    (hbγ : b < γ) {f : Vec3 → Vec3 → ℝ} (hf : HasSlowGrowth b C f) {t : ℝ} (ht : t ∈ Icc 0 T) (n : ℕ) {r : ℝ}
    (hr : r ∈ Icc 0 t) (x v : Vec3) :
    backwardTerm (scaledFlow κ l G) (l * (t / κ)) (scaledObs l fun z : Phase => f z.1 z.2) n (l * (r / κ))
      (l • x, v) = mildTerm κ G t f n r x v := by
  induction n generalizing r x v with
  | zero =>
      change scaledObs l (fun z : Phase => f z.1 z.2) (l • x + (l * (t / κ) - l * (r / κ)) • v, v) =
        f (x + ((t - r) / κ) • v) v
      rw [flight_dilate, scaledObs_apply hl]
  | succ n ih =>
      change ∫ τ in Ioo (l * (r / κ)) (l * (t / κ)), backwardCollision (scaledFlow κ l G τ)
          (backwardTerm (scaledFlow κ l G) (l * (t / κ)) (scaledObs l fun z : Phase => f z.1 z.2) n τ)
          (l • x + (τ - l * (r / κ)) • v, v) =
        (κ ^ 2)⁻¹ * ∫ s in Icc r t, adjointCollision (G s) (mildTerm κ G t f n s) (x + ((s - r) / κ) • v) v
      rw [integral_time hκ hl, integral_Icc_eq_integral_Ioo]
      have e : ∀ s ∈ Ioo r t, backwardCollision (scaledFlow κ l G (l * (s / κ)))
          (backwardTerm (scaledFlow κ l G) (l * (t / κ)) (scaledObs l fun z : Phase => f z.1 z.2) n
            (l * (s / κ))) (l • x + (l * (s / κ) - l * (r / κ)) • v, v) =
          (κ * l)⁻¹ * adjointCollision (G s) (mildTerm κ G t f n s) (x + ((s - r) / κ) • v) v := by
        intro s hs
        have hs' : s ∈ Icc 0 t := ⟨hr.1.trans hs.1.le, hs.2.le⟩
        obtain ⟨b₁, C₁, hb₁, hb₁γ, hgr⟩ := mildTerm_growth hκ hG hb hbγ hf ht n hs'
        rw [flight_dilate]
        exact backwardCollision_scaled (fun w => scaledFlow_apply hκ hl s _ w) (fun w => ih hs' _ w)
          (integrable_colI_prod hG ⟨hs'.1, hs'.2.trans ht.2⟩ hgr hb₁ hb₁γ _ v)
      rw [setIntegral_congr_fun measurableSet_Ioo e, integral_const_mul]
      field_simp

namespace CovarianceScalingAux

open HardSphereFluctuations.Lemma62
open HardSphereFluctuations.Lemma62.FunctionSolutions.FieldFeaturesAux
open HardSphereFluctuations.Lemma62.H3 (CollT collM)
open HardSphereFluctuations.Lemma62.Operators (sfinite_collM)

attribute [local instance] H3.sphere_finite

/-! ### The backward evolution and the bracket -/

/-- The backward propagator in the rescaled variables is the mild evolution. -/
lemma backwardPropagator_scaled (hκ : 0 < κ) (hl : 0 < l) (hG : IsGaussianDensity T γ A G) {b C : ℝ}
    (hb : 0 ≤ b) (hbγ : b < γ) {f : Vec3 → Vec3 → ℝ} (hf : HasSlowGrowth b C f) {t : ℝ} (ht : t ∈ Icc 0 T)
    {r : ℝ} (hr : r ∈ Icc 0 t) (x v : Vec3) :
    backwardPropagator (scaledFlow κ l G) (l * (r / κ)) (l * (t / κ)) (scaledObs l fun z : Phase => f z.1 z.2)
      (l • x, v) = mildEvolution κ G t f r x v :=
  tsum_congr fun n => backwardTerm_scaled hκ hl hG hb hbγ hf ht n hr x v

/-- The collision covariance at one time in the rescaled variables. -/
lemma noiseCovariance_scaled (hκ : 0 < κ) (hl : 0 < l) {F F' h k : Vec3 → Vec3 → ℝ} {h' k' : Phase → ℝ} {c : ℝ}
    (hF : ∀ x w, F' (l • x) w = c * F x w) (hh : ∀ x w, h' (l • x, w) = h x w)
    (hk : ∀ x w, k' (l • x, w) = k x w) (hI : Integrable (bracketDensity F h k) collM) :
    noiseCovariance F' h' k' = l ^ 3 * c ^ 2 * κ ^ 2 * instantBracket κ F h k := by
  have e : ∀ q : CollT, collisionKernelB q.1.2 q.2.1 (WithLp.ofLp q.2.2.1) * F' (l • q.1.1) q.1.2 *
      F' (l • q.1.1) q.2.1 * testDiff h' (l • q.1.1, q.1.2) q.2 * testDiff k' (l • q.1.1, q.1.2) q.2 =
      c ^ 2 * bracketDensity F h k q := fun q => by
    simp only [testDiff, pairDiff, bracketDensity, hF, hh, hk]
    ring
  have h1 : noiseCovariance F' h' k' = 1 / 2 * (l ^ 3 * ∫ q, c ^ 2 * bracketDensity F h k q ∂collM) := by
    unfold noiseCovariance
    rw [integral_dilate_prod _ hl]
    simp only [e]
    rfl
  rw [h1, instantBracket_eq _ _ _ hI, integral_const_mul, integral_const_mul]
  field_simp

/-- At almost every time the bracket of two square integrable features converges absolutely. -/
lemma ae_integrable_bracket (hκ : 0 < κ) {t t' : ℝ} {F h k : ℝ → Vec3 → Vec3 → ℝ}
    (hF : ∀ r ∈ Ioo 0 (min t t'), ∀ x v, 0 ≤ F r x v) (hh : FeatureMem κ t F h) (hk : FeatureMem κ t' F k) :
    ∀ᵐ r : ℝ, r ∈ Ioo 0 (min t t') → Integrable (bracketDensity (F r) (h r) (k r)) collM := by
  have : SFinite collM := sfinite_collM
  have hI : Integrable (fun y => noiseFeature κ t F h y * noiseFeature κ t' F k y)
    ((volume : Measure ℝ).prod collM) := hh.2.integrable_mul hk.2
  filter_upwards [hI.prod_right_ae] with r hr hmem
  have e : ∀ y, noiseFeature κ t F h (r, y) * noiseFeature κ t' F k (r, y) = _ := fun y =>
    noiseFeature_mul (hF r) h k y
  simp only [e, indicator_of_mem hmem] at hr
  exact (integrable_const_mul_iff (by positivity : (1 / (2 * κ ^ 2)) ≠ 0).isUnit _).mp hr

lemma min_time (hκ : 0 < κ) (hl : 0 < l) (t s : ℝ) :
    min (l * (t / κ)) (l * (s / κ)) = l * (min t s / κ) := by
  rw [← mul_min_of_nonneg _ _ hl.le, min_div_div_right hκ.le]

end CovarianceScalingAux

/-- `m` times the covariance [O, (2.23)] of the rescaled solution is the covariance (5.2). -/
theorem fluctuationCov_scaled (hκ : 0 < κ) (hl : 0 < l) {m : ℝ} (hm : m * l ^ 2 = κ) (hγ : 0 < γ) (hA : 0 ≤ A)
    (hG : IsGaussianDensity T γ A G) {h k : Vec3 → Vec3 → ℝ} (hh : IsInvariantTest h) (hk : IsInvariantTest k)
    {s t : ℝ} (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T) :
    m * fluctuationCov (scaledFlow κ l G) (l * (t / κ), scaledObs l fun z : Phase => h z.1 z.2)
      (l * (s / κ), scaledObs l fun z : Phase => k z.1 z.2) = kineticCov κ G (t, h) (s, k) := by
  have hb : 0 < γ / 4 := by linarith
  have hbγ : γ / 4 < γ := by linarith
  have h2b : 2 * (γ / 4) < γ := by linarith
  obtain ⟨C, hC⟩ := IsInvariantTest.slowGrowth hh hb
  obtain ⟨D, hD⟩ := IsInvariantTest.slowGrowth hk hb
  obtain ⟨K, -, hK⟩ := exists_cloudFeature_bound (T := T) hκ hA hb.le h2b
  have hU := fun {r : ℝ} (hr : r ∈ Icc 0 t) => backwardPropagator_scaled hκ hl hG hb.le hbγ hC ht hr
  have hV := fun {r : ℝ} (hr : r ∈ Icc 0 s) => backwardPropagator_scaled hκ hl hG hb.le hbγ hD hs hr
  set U := backwardPropagator (scaledFlow κ l G)
  set f' : Phase → ℝ := scaledObs l fun z : Phase => h z.1 z.2
  set k' : Phase → ℝ := scaledObs l fun z : Phase => k z.1 z.2
  have h0 : l * (0 / κ) = 0 := by simp
  -- the initial term
  have e1 : ∫ z : Phase, scaledFlow κ l G 0 z.1 z.2 * U 0 (l * (t / κ)) f' z * U 0 (l * (s / κ)) k' z =
      l ^ 3 * ((κ * l)⁻¹ * ∫ z : Phase, G 0 z.1 z.2 * mildEvolution κ G t h 0 z.1 z.2 *
        mildEvolution κ G s k 0 z.1 z.2) := by
    rw [integral_dilate hl]
    refine congrArg (l ^ 3 * ·) (Eq.trans ?_ (integral_const_mul (κ * l)⁻¹ _))
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    have a1 := scaledFlow_apply (G := G) hκ hl 0 z.1 z.2
    have a2 := hU ⟨le_rfl, ht.1⟩ z.1 z.2
    have a3 := hV ⟨le_rfl, hs.1⟩ z.1 z.2
    rw [h0] at a1 a2 a3
    change scaledFlow κ l G 0 (l • z.1) z.2 * U 0 (l * (t / κ)) f' (l • z.1, z.2) *
      U 0 (l * (s / κ)) k' (l • z.1, z.2) = _
    rw [a1, a2, a3]
    ring
  -- the bracket
  have hae := ae_integrable_bracket hκ
    (fun r hr => hG.nonneg r ⟨hr.1.le, (hr.2.le.trans (min_le_left _ _)).trans ht.2⟩)
    (hK G hG C h hC t ht).1 (hK G hG D k hD s hs).1
  have e2 : ∫ r in Ioo 0 (min (l * (t / κ)) (l * (s / κ))),
      noiseCovariance (scaledFlow κ l G r) (U r (l * (t / κ)) f') (U r (l * (s / κ)) k') =
      l / κ * (l ^ 3 * ((κ * l)⁻¹) ^ 2 * κ ^ 2 * ∫ r in Ioo 0 (min t s),
        Lemma62.instantBracket κ (G r) (mildEvolution κ G t h r) (mildEvolution κ G s k r)) := by
    have h1 := integral_time hκ hl 0 (min t s) fun r =>
      noiseCovariance (scaledFlow κ l G r) (U r (l * (t / κ)) f') (U r (l * (s / κ)) k')
    rw [h0, ← min_time hκ hl] at h1
    rw [h1]
    refine congrArg (l / κ * ·) (Eq.trans ?_ (integral_const_mul (l ^ 3 * ((κ * l)⁻¹) ^ 2 * κ ^ 2) _))
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [hae] with r hr hmem
    exact noiseCovariance_scaled hκ hl (fun x w => scaledFlow_apply hκ hl r x w)
      (hU ⟨hmem.1.le, hmem.2.le.trans (min_le_left _ _)⟩)
      (hV ⟨hmem.1.le, hmem.2.le.trans (min_le_right _ _)⟩) (hr hmem)
  change m * ((∫ z : Phase, scaledFlow κ l G 0 z.1 z.2 * U 0 (l * (t / κ)) f' z * U 0 (l * (s / κ)) k' z) +
      ∫ r in Ioo 0 (min (l * (t / κ)) (l * (s / κ))),
        noiseCovariance (scaledFlow κ l G r) (U r (l * (t / κ)) f') (U r (l * (s / κ)) k')) =
    (∫ z : Phase, G 0 z.1 z.2 * mildEvolution κ G t h 0 z.1 z.2 * mildEvolution κ G s k 0 z.1 z.2) +
      ∫ r in Ioo 0 (min t s),
        Lemma62.instantBracket κ (G r) (mildEvolution κ G t h r) (mildEvolution κ G s k r)
  rw [e1, e2]
  have c1 : m * (l ^ 3 * (κ * l)⁻¹) = 1 := by
    rw [← hm]
    have hm0 : m ≠ 0 := fun h => by simp [h] at hm; exact hκ.ne hm
    field_simp
  have c2 : m * (l / κ * (l ^ 3 * ((κ * l)⁻¹) ^ 2 * κ ^ 2)) = 1 := by
    rw [← c1]
    field_simp
  linear_combination (∫ z : Phase, G 0 z.1 z.2 * mildEvolution κ G t h 0 z.1 z.2 *
      mildEvolution κ G s k 0 z.1 z.2) * c1 + (∫ r in Ioo 0 (min t s),
        Lemma62.instantBracket κ (G r) (mildEvolution κ G t h r) (mildEvolution κ G s k r)) * c2

end HardSphereFluctuations.Proofs.Volume
