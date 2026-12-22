-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.ExpansionInputs
public import HardSphereFluctuations.Defs.HardSphereInputs
public import HardSphereFluctuations.Proofs.Kinetic.CovarianceConverges.Series
import HardSphereFluctuations.Proofs.Kinetic.Expansion.Elementary
import HardSphereFluctuations.Proofs.Volume.CovarianceScaling
import Mathlib.Tactic

@[expose] public section

/-!
# The collision covariance of functions with Gaussian growth

A density with a Gaussian bound that is summable in space absorbs two functions with growth `e^{b |v|²}`, `2 b < β`. The
bound of the integral depends only on the constants. So it is uniform in the time.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.CovarianceConvergesAux

open scoped BigOperators Topology ENNReal
open MeasureTheory Set Filter
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.MildEvolution.MildEstimatesAux
open HardSphereFluctuations.Proofs.Volume HardSphereFluctuations.Proofs.Volume.MajorantAux
open HardSphereFluctuations.Proofs.Volume.CovarianceScalingAux (kernel_le)
open HardSphereFluctuations.Proofs.Kinetic.ElementaryAux
  (gaussianBound_nonneg enorm_le_cells integrable_of_gaussianBound)
open HardSphereFluctuations.Proofs.Kinetic.EnsembleAux (latticePoint)

attribute [local instance] H3.sphere_finite

/-! ### Gaussian bounds -/

/-- The integral of a function with a Gaussian bound is at most a multiple of the constant in the bound. -/
lemma exists_integral_le {b : ℝ} (hb : 0 < b) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (B : ℝ) (g : Phase → ℝ), Measurable g → HasGaussianBound b B g → ∫ z, |g z| ≤ B * K := by
  have hgauss := integrable_gauss hb
  set V : ℝ≥0∞ := volume (Metric.closedBall (0 : Vec3) 1) with hV
  set E : ℝ≥0∞ := ∫⁻ v : Vec3, ENNReal.ofReal (Real.exp (-(b * normSq3 v))) with hE
  have hE' : E < ∞ := (lintegral_ofReal_le_lintegral_enorm _).trans_lt hgauss.2
  have hV' : V < ∞ := measure_closedBall_lt_top
  refine ⟨(V * E).toReal, ENNReal.toReal_nonneg, fun B g hm hg => ?_⟩
  have hB := gaussianBound_nonneg hg
  obtain ⟨S, hS0, hS, hg⟩ := hg
  have h1 : ∫⁻ z, ‖g z‖ₑ ≤ ENNReal.ofReal B * (V * E) := by
    refine (lintegral_mono (enorm_le_cells hS0 hg)).trans (le_of_eq ?_)
    set I : (Fin 3 → ℤ) → Vec3 → ℝ≥0∞ := fun a =>
      (Metric.closedBall (latticePoint a) 1).indicator fun _ => ENNReal.ofReal (S a) with hI
    have hIm : ∀ a, Measurable (I a) := fun a =>
      measurable_const.indicator Metric.isClosed_closedBall.measurableSet
    have hball : ∀ a, ∫⁻ x, I a x = ENNReal.ofReal (S a) * V := fun a => by
      rw [hI]
      simp only
      rw [lintegral_indicator Metric.isClosed_closedBall.measurableSet, setLIntegral_const,
        Measure.addHaar_closedBall_center]
    rw [Measure.volume_eq_prod, lintegral_prod_mul (f := fun x => ∑' a, I a x) (Measurable.tsum hIm).aemeasurable
      hgauss.aestronglyMeasurable.aemeasurable.ennreal_ofReal, lintegral_tsum fun a => (hIm a).aemeasurable,
      tsum_congr hball, ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg hS0 hS.summable, hS.tsum_eq,
      mul_assoc]
  have h2 : ∫ z, |g z| = (∫⁻ z, ‖g z‖ₑ).toReal := integral_norm_eq_lintegral_enorm hm.aestronglyMeasurable
  rw [h2]
  refine (ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top hV' hE')).ne
    h1).trans (le_of_eq ?_)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB]

/-- A Gaussian bound absorbs a function with a smaller growth. -/
lemma gaussianBound_mul {β b B C : ℝ} {g w : Phase → ℝ} (hg : HasGaussianBound β B g) (hC : 0 ≤ C)
    (hw : ∀ z, |w z| ≤ C * Real.exp (b * normSq3 z.2)) :
    HasGaussianBound (β - b) (B * C) fun z => g z * w z := by
  obtain ⟨S, hS0, hS, h⟩ := hg
  refine ⟨fun a => S a * C, fun a => mul_nonneg (hS0 a) hC, hS.mul_right C, fun a x v hx => ?_⟩
  have h0 := hS0 a
  rw [abs_mul]
  calc _ ≤ S a * Real.exp (-(β * normSq3 v)) * (C * Real.exp (b * normSq3 v)) :=
        mul_le_mul (h a x v hx) (hw (x, v)) (abs_nonneg _) (by positivity)
    _ = S a * C * (Real.exp (-(β * normSq3 v)) * Real.exp (b * normSq3 v)) := by ring
    _ = _ := by
        rw [← Real.exp_add]
        congr 2
        ring

/-! ### The integrand of the collision covariance -/

/-- The integrand of `noiseCovariance`. -/
noncomputable def bracketI (F : Vec3 → Vec3 → ℝ) (h k : Phase → ℝ) (q : Phase × Vec3 × UnitSphere3) : ℝ :=
  collisionKernelB q.1.2 q.2.1 (WithLp.ofLp q.2.2.1) * F q.1.1 q.1.2 * F q.1.1 q.2.1 *
    testDiff h q.1 q.2 * testDiff k q.1 q.2

/-- The weight `(1 + |v|) e^{b |v|²}`. -/
noncomputable def speedExp (b : ℝ) (z : Phase) : ℝ := (1 + norm3 z.2) * Real.exp (b * normSq3 z.2)

lemma continuous_speedExp (b : ℝ) : Continuous (speedExp b) :=
  (continuous_const.add (continuous_nrm.comp continuous_snd)).mul
    (Real.continuous_exp.comp (continuous_const.mul (continuous_nsq.comp continuous_snd)))

lemma speedExp_nonneg (b : ℝ) (z : Phase) : 0 ≤ speedExp b z :=
  mul_nonneg (by linarith [nrm_nonneg z.2]) (Real.exp_pos _).le

lemma abs_speedExp_le {Δ : ℝ} (hΔ : 0 < Δ) (b : ℝ) (z : Phase) :
    |speedExp b z| ≤ (1 + (Real.sqrt Δ)⁻¹) * Real.exp ((b + Δ) * normSq3 z.2) := by
  rw [abs_of_nonneg (speedExp_nonneg b z)]
  refine (mul_le_mul_of_nonneg_right (one_add_nrm_le hΔ z.2) (Real.exp_pos _).le).trans (le_of_eq ?_)
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

section Integrand

variable {γ A β B b C D : ℝ} {F : Vec3 → Vec3 → ℝ} {h k : Phase → ℝ}

lemma abs_testDiff_le (hb : 0 ≤ b) (hC : 0 ≤ C) (hh : ∀ z, |h z| ≤ C * Real.exp (b * normSq3 z.2)) (z : Phase)
    (p : Vec3 × UnitSphere3) :
    |testDiff h z p| ≤ 4 * (C * (Real.exp (b * normSq3 z.2) * Real.exp (b * normSq3 p.1))) := by
  have hterm : ∀ u : Vec3, normSq3 u ≤ normSq3 z.2 + normSq3 p.1 →
      |h (z.1, u)| ≤ C * (Real.exp (b * normSq3 z.2) * Real.exp (b * normSq3 p.1)) := fun u hu => by
    rw [← Real.exp_add, ← mul_add]
    exact (hh (z.1, u)).trans (growth_le_pair hb hC hu)
  have h1 := abs_le.mp (hterm _ (normSq3_postV_le z.2 p.1 p.2))
  have h2 := abs_le.mp (hterm _ (normSq3_postVStar_le z.2 p.1 p.2))
  have h3 := abs_le.mp (hterm z.2 (by linarith [nsq_nonneg p.1]))
  have h4 := abs_le.mp (hterm p.1 (by linarith [nsq_nonneg z.2]))
  unfold testDiff pairDiff
  exact abs_le.mpr ⟨by linarith [h1.1, h2.1, h3.2, h4.2], by linarith [h1.2, h2.2, h3.1, h4.1]⟩

/-- The integrand is at most a product of a function of `(x, v)` and a function of `v_*`. -/
lemma abs_bracketI_le (hF0 : ∀ x v, 0 ≤ F x v) (hF : ∀ x v, F x v ≤ A * Real.exp (-(γ * normSq3 v))) (hb : 0 ≤ b)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hh : ∀ z, |h z| ≤ C * Real.exp (b * normSq3 z.2))
    (hk : ∀ z, |k z| ≤ D * Real.exp (b * normSq3 z.2)) (q : Phase × Vec3 × UnitSphere3) :
    |bracketI F h k q| ≤ (F q.1.1 q.1.2 * speedExp (2 * b) q.1) *
      (32 * A * C * D * partnerWeight (γ - 2 * b) q.2.1) := by
  obtain ⟨⟨x, v⟩, w, ω⟩ := q
  have hv := nrm_nonneg v
  have hw := nrm_nonneg w
  have hB0 : 0 ≤ collisionKernelB v w (WithLp.ofLp ω.1) := le_max_left 0 _
  have hB := (kernel_le v w _ (H3.sphere_normSq ω)).trans (nrm_sub_le v w)
  have h1 := abs_testDiff_le hb hC hh (x, v) (w, ω)
  have h2 := abs_testDiff_le hb hD hk (x, v) (w, ω)
  have hFv := hF0 x v
  have hFw := hF0 x w
  have hA : 0 ≤ A * Real.exp (-(γ * normSq3 w)) := hFw.trans (hF x w)
  have e1 : Real.exp (2 * b * normSq3 v) = Real.exp (b * normSq3 v) * Real.exp (b * normSq3 v) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have e2 : Real.exp (-((γ - 2 * b) * normSq3 w)) =
      Real.exp (-(γ * normSq3 w)) * (Real.exp (b * normSq3 w) * Real.exp (b * normSq3 w)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  unfold bracketI speedExp partnerWeight
  simp only [e1, e2]
  rw [abs_mul, abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg hB0 hFv) hFw)]
  calc _ ≤ 2 * ((1 + norm3 v) * (1 + norm3 w)) * F x v * (A * Real.exp (-(γ * normSq3 w))) *
        (4 * (C * (Real.exp (b * normSq3 v) * Real.exp (b * normSq3 w)))) *
        (4 * (D * (Real.exp (b * normSq3 v) * Real.exp (b * normSq3 w)))) := by
        refine mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hB hFv) (hF x w) hFw
          (by positivity)) h1 (abs_nonneg _) ?_) h2 (abs_nonneg _) ?_ <;> positivity
    _ = _ := by ring

/-- Joint continuity of the integrand for families in the time. -/
lemma continuous_bracketI_family {F : ℝ → Vec3 → Vec3 → ℝ} {h k : ℝ → Phase → ℝ}
    (hF : Continuous fun q : ℝ × Vec3 × Vec3 => F q.1 q.2.1 q.2.2) (hh : Continuous fun q : ℝ × Phase => h q.1 q.2)
    (hk : Continuous fun q : ℝ × Phase => k q.1 q.2) :
    Continuous fun y : ℝ × Phase × Vec3 × UnitSphere3 => bracketI (F y.1) (h y.1) (k y.1) y.2 := by
  have hv : Continuous fun y : ℝ × Phase × Vec3 × UnitSphere3 => y.2.1.2 := by fun_prop
  have hw : Continuous fun y : ℝ × Phase × Vec3 × UnitSphere3 => y.2.2.1 := by fun_prop
  have hω : Continuous fun y : ℝ × Phase × Vec3 × UnitSphere3 => (WithLp.ofLp y.2.2.2.1 : Vec3) :=
    continuous_sphere_coe.comp (f := fun y : ℝ × Phase × Vec3 × UnitSphere3 => y.2.2.2) (by fun_prop)
  have hd : ∀ {u : ℝ → Phase → ℝ}, (Continuous fun q : ℝ × Phase => u q.1 q.2) →
      Continuous fun y : ℝ × Phase × Vec3 × UnitSphere3 => testDiff (u y.1) y.2.1 y.2.2 := fun {u} hu =>
    continuous_pairDiff (h := fun (y : ℝ × Phase × Vec3 × UnitSphere3) w => u y.1 (y.2.1.1, w))
      (hu.comp (f := fun a : (ℝ × Phase × Vec3 × UnitSphere3) × Vec3 => (a.1.1, (a.1.2.1.1, a.2))) (by fun_prop))
      hv hw hω
  have h1 := hF.comp (f := fun y : ℝ × Phase × Vec3 × UnitSphere3 => (y.1, y.2.1.1, y.2.1.2)) (by fun_prop)
  have h2 := hF.comp (f := fun y : ℝ × Phase × Vec3 × UnitSphere3 => (y.1, y.2.1.1, y.2.2.1)) (by fun_prop)
  exact ((((continuous_kernelB hv hw hω).mul h1).mul h2).mul (hd hh)).mul (hd hk)

lemma continuous_bracketI (hF : Continuous fun z : Phase => F z.1 z.2) (hh : Continuous h) (hk : Continuous k) :
    Continuous (bracketI F h k) :=
  (continuous_bracketI_family (F := fun _ => F) (h := fun _ => h) (k := fun _ => k) (hF.comp continuous_snd)
    (hh.comp continuous_snd) (hk.comp continuous_snd)).comp
      (f := fun q : Phase × Vec3 × UnitSphere3 => ((0 : ℝ), q)) (by fun_prop)

end Integrand

/-! ### Convergence with a uniform bound -/

/-- The collision covariance converges absolutely, with a bound that depends only on the constants. -/
theorem exists_bracket_bound {γ A β B b C D : ℝ} (hA : 0 ≤ A) (hb : 0 ≤ b) (hbβ : 2 * b < β) (hbγ : 2 * b < γ)
    (hC : 0 ≤ C) (hD : 0 ≤ D) :
    ∃ L : ℝ, ∀ (F : Vec3 → Vec3 → ℝ) (h k : Phase → ℝ), (Continuous fun z : Phase => F z.1 z.2) →
      (∀ x v, 0 ≤ F x v) → (∀ x v, F x v ≤ A * Real.exp (-(γ * normSq3 v))) →
      HasGaussianBound β B (fun z => F z.1 z.2) → Continuous h → Continuous k →
      (∀ z, |h z| ≤ C * Real.exp (b * normSq3 z.2)) → (∀ z, |k z| ≤ D * Real.exp (b * normSq3 z.2)) →
      Integrable (bracketI F h k) ((volume : Measure Phase).prod ((volume : Measure Vec3).prod sphereMeasure3)) ∧
      |∫ q, bracketI F h k q ∂((volume : Measure Phase).prod ((volume : Measure Vec3).prod sphereMeasure3))| ≤
        L := by
  have hΔ : 0 < (β - 2 * b) / 2 := by linarith
  have hE : 0 < β - (2 * b + (β - 2 * b) / 2) := by linarith
  have hP : 0 ≤ 1 + (Real.sqrt ((β - 2 * b) / 2))⁻¹ := by positivity
  obtain ⟨K, -, hK⟩ := exists_integral_le hE
  have hg : Integrable (fun p : Vec3 × UnitSphere3 => 32 * A * C * D * partnerWeight (γ - 2 * b) p.1)
      ((volume : Measure Vec3).prod sphereMeasure3) :=
    ((integrable_partnerWeight (sub_pos.mpr hbγ)).const_mul (32 * A * C * D)).comp_fst sphereMeasure3
  have hg0 : ∀ p : Vec3 × UnitSphere3, 0 ≤ 32 * A * C * D * partnerWeight (γ - 2 * b) p.1 := fun p =>
    mul_nonneg (by positivity) (partnerWeight_nonneg _ _)
  refine ⟨B * (1 + (Real.sqrt ((β - 2 * b) / 2))⁻¹) * K * ∫ p : Vec3 × UnitSphere3,
      32 * A * C * D * partnerWeight (γ - 2 * b) p.1 ∂((volume : Measure Vec3).prod sphereMeasure3),
    fun F h k hFc hF0 hF hFG hhc hkc hh hk => ?_⟩
  have hG := gaussianBound_mul hFG hP (abs_speedExp_le hΔ (2 * b))
  have hGm : Measurable fun z : Phase => F z.1 z.2 * speedExp (2 * b) z :=
    (hFc.mul (continuous_speedExp _)).measurable
  have hGi := integrable_of_gaussianBound hE hGm hG
  have hdom := hGi.mul_prod hg
  have hle := abs_bracketI_le hF0 hF hb hC hD hh hk
  refine ⟨hdom.mono' (continuous_bracketI hFc hhc hkc).aestronglyMeasurable (ae_of_all _ hle),
    (abs_integral_le_of_le hdom hle).trans ?_⟩
  rw [integral_prod_mul (fun z : Phase => F z.1 z.2 * speedExp (2 * b) z)
    (fun p : Vec3 × UnitSphere3 => 32 * A * C * D * partnerWeight (γ - 2 * b) p.1)]
  exact mul_le_mul_of_nonneg_right ((integral_mono hGi hGi.abs fun z => le_abs_self _).trans (hK _ _ hGm hG))
    (integral_nonneg hg0)

/-- The time integral of the collision covariance of continuous families with uniform bounds. -/
theorem integrableOn_noiseCovariance {γ A β B b C D : ℝ} (hA : 0 ≤ A) (hb : 0 ≤ b) (hbβ : 2 * b < β)
    (hbγ : 2 * b < γ) (hC : 0 ≤ C) (hD : 0 ≤ D) {F : ℝ → Vec3 → Vec3 → ℝ} {h k : ℝ → Phase → ℝ}
    (hF : GaussianFlow γ A F) (hFG : ∀ s, HasGaussianBound β B fun z => F s z.1 z.2)
    (hh : GrowingFamily b (fun _ => C) h) (hk : GrowingFamily b (fun _ => D) k) (m : ℝ) :
    IntegrableOn (fun s => noiseCovariance (F s) (h s) (k s)) (Ioo 0 m) := by
  obtain ⟨L, hL⟩ := exists_bracket_bound (γ := γ) (A := A) (β := β) (B := B) hA hb hbβ hbγ hC hD
  have hs1 : SFinite ((volume : Measure Vec3).prod sphereMeasure3) := inferInstance
  have hs2 : SFinite ((volume : Measure Phase).prod ((volume : Measure Vec3).prod sphereMeasure3)) :=
    Measure.prod.instSFinite
  have hc := continuous_bracketI_family hF.cont hh.cont hk.cont
  have hm : StronglyMeasurable fun s => ∫ q, bracketI (F s) (h s) (k s) q
      ∂((volume : Measure Phase).prod ((volume : Measure Vec3).prod sphereMeasure3)) :=
    StronglyMeasurable.integral_prod_right
      (f := fun (s : ℝ) (q : Phase × Vec3 × UnitSphere3) => bracketI (F s) (h s) (k s) q) hc.stronglyMeasurable
  have hi : IntegrableOn (fun s => ∫ q, bracketI (F s) (h s) (k s) q
      ∂((volume : Measure Phase).prod ((volume : Measure Vec3).prod sphereMeasure3))) (Ioo 0 m) :=
    Integrable.of_bound hm.aestronglyMeasurable L (ae_of_all _ fun s =>
      (hL (F s) (h s) (k s) (hF.cont.comp (f := fun z : Phase => (s, z.1, z.2)) (by fun_prop)) (hF.nonneg s)
        (hF.bound s) (hFG s) (hh.continuous_at s) (hk.continuous_at s) (hh.bound s) (hk.bound s)).2)
  exact hi.const_mul (1 / 2)

/-! ### Families on a bounded time interval -/

/-- A family on `[0, m]` with the time moved into `[0, m]`. -/
lemma clamped_growingFamily {b C m : ℝ} (hm : 0 ≤ m) {u : ℝ → Phase → ℝ}
    (hu : ContinuousOn (fun q : ℝ × Phase => u q.1 q.2) (Icc 0 m ×ˢ univ))
    (hb : ∀ r ∈ Icc 0 m, ∀ z, |u r z| ≤ C * Real.exp (b * normSq3 z.2)) :
    GrowingFamily b (fun _ => C) fun r => u (clampTime m r) :=
  ⟨continuous_const, hu.comp_continuous (f := fun q : ℝ × Phase => (clampTime m q.1, q.2))
    (((continuous_clampTime m).comp continuous_fst).prodMk continuous_snd)
    fun q => ⟨clampTime_mem hm q.1, mem_univ _⟩, fun r z => hb _ (clampTime_mem hm r) z⟩

/-- The solution with the time moved into a part `[0, m]` of `[0, T]`. -/
lemma clamped_gaussianFlow {β T m : ℝ} {f₀ : Vec3 → Vec3 → ℝ} {f : ℝ → Vec3 → Vec3 → ℝ}
    (hf : IsRegularBoltzmannFlow β T f₀ f) (hm : m ∈ Icc 0 T) :
    ∃ A : ℝ, GaussianFlow (2 * β) A fun s => f (clampTime m s) := by
  obtain ⟨A, hA⟩ := exists_gaussianFlow hf
  have e : ∀ s, clampTime T (clampTime m s) = clampTime m s := fun s =>
    clampTime_of_mem ⟨(clampTime_mem hm.1 s).1, (clampTime_mem hm.1 s).2.trans hm.2⟩
  refine ⟨A, ?_, fun s x v => ?_, fun s x v => ?_⟩
  · have h1 := hA.cont.comp (f := fun q : ℝ × Vec3 × Vec3 => (clampTime m q.1, q.2))
      (((continuous_clampTime m).comp continuous_fst).prodMk continuous_snd)
    simpa only [Function.comp_def, e] using h1
  · simpa only [e] using hA.nonneg (clampTime m s) x v
  · simpa only [e] using hA.bound (clampTime m s) x v

end HardSphereFluctuations.Proofs.Kinetic.CovarianceConvergesAux
