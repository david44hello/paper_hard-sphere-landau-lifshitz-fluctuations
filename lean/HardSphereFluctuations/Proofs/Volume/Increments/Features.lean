-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Volume.Features
public import HardSphereFluctuations.Proofs.Volume.Increments.Terms
public import HardSphereFluctuations.Proofs.Fluctuation.KineticIncrement.Features
import Mathlib.Tactic

@[expose] public section

/-!
# Increments of the isonormal integrands

The integrands of an invariant test `h` at two terminal times differ by a time integral of the integrands of `v · ∇ₓ h`.
The Cauchy-Schwarz inequality in time bounds the norm of the difference.
-/

namespace HardSphereFluctuations.Proofs.Volume.IncrementsAux

open scoped BigOperators ENNReal
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.FunctionSolutions.FieldFeaturesAux
open HardSphereFluctuations.Lemma62.Operators
open HardSphereFluctuations.Lemma62.MildEvolution.MildEstimatesAux
open HardSphereFluctuations.Lemma62.H3 (CollT collM)
open HardSphereFluctuations.Proofs.Fluctuation.KineticIncrementAux

/-! ### The norm of a difference of features at two terminal times -/

lemma ofReal_norm_feature_sub_sq {κ s t : ℝ} {F h k : ℝ → Vec3 → Vec3 → ℝ} (hh : FeatureMem κ t F h)
    (hk : FeatureMem κ s F k) : ENNReal.ofReal (‖feature κ t F h - feature κ s F k‖ ^ 2) =
      ∫⁻ z, ENNReal.ofReal ((initialFeature (F 0) (h 0) z - initialFeature (F 0) (k 0) z) ^ 2) ∂phM +
        ∫⁻ y, ENNReal.ofReal ((noiseFeature κ t F h y - noiseFeature κ s F k y) ^ 2) ∂noiseMeasure := by
  rw [WithLp.prod_norm_sq_eq_of_L2, ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  change ENNReal.ofReal (‖lpClass _ _ - lpClass _ _‖ ^ 2) + ENNReal.ofReal (‖lpClass _ _ - lpClass _ _‖ ^ 2) = _
  rw [lpClass_sub hh.1 hk.1, lpClass_sub hh.2 hk.2]
  exact congrArg₂ (· + ·) (ofReal_norm_lpClass_sq (hh.1.sub hk.1)) (ofReal_norm_lpClass_sq (hh.2.sub hk.2))

/-! ### The integrands as functions of the terminal time -/

section Pointwise

variable {κ T γ A : ℝ} {G : ℝ → Vec3 → Vec3 → ℝ} {h : Vec3 → Vec3 → ℝ}

lemma noiseFeature_of_mem {t : ℝ} {F k : ℝ → Vec3 → Vec3 → ℝ} {q : ℝ × CollT} (hq : q.1 ∈ Ioo 0 t) :
    noiseFeature κ t F k q = Real.sqrt (noiseWeight κ (F q.1) q.2) * pdT (k q.1) q.2 :=
  indicator_of_mem hq _

lemma noiseFeature_of_notMem {t : ℝ} {F k : ℝ → Vec3 → Vec3 → ℝ} {q : ℝ × CollT} (hq : q.1 ∉ Ioo 0 t) :
    noiseFeature κ t F k q = 0 :=
  indicator_of_notMem hq _

variable (hκ : 0 < κ) (hγ : 0 < γ) (hA : 0 ≤ A) (hG : IsGaussianDensity T γ A G) (hh : IsInvariantTest h)
include hκ hγ hA hG hh

/-- The difference across a collision of the evolution of an invariant test. -/
lemma pdT_evolution {r t : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t) (ht : t ≤ T) (y : CollT) :
    IntervalIntegrable (fun τ => pdT (mildEvolution κ G τ (freeTransport h) r) y) volume r t ∧
      pdT (mildEvolution κ G t h r) y = κ⁻¹ * ∫ τ in r..t, pdT (mildEvolution κ G τ (freeTransport h) r) y := by
  have h1 := mildEvolution_invariant_test hκ hγ hA hG hh hr hrt ht y.1.1
  have hi : ∀ u, IntervalIntegrable (fun τ => mildEvolution κ G τ (freeTransport h) r y.1.1 u) volume r t :=
    fun u => (h1 u).1
  refine ⟨(((hi _).add (hi _)).sub (hi _)).sub (hi _), ?_⟩
  unfold pdT
  rw [← pairDiff_intervalIntegral hi]
  have h2 : mildEvolution κ G t h r y.1.1 = fun u =>
      h y.1.1 u + κ⁻¹ * ∫ τ in r..t, mildEvolution κ G τ (freeTransport h) r y.1.1 u := funext fun u => (h1 u).2
  have h3 : pairDiff (h y.1.1) y.1.2 y.2.1 (om y) = 0 :=
    isInvariant_of_test hh _ _ _ _ (H3.sphere_normSq y.2.2)
  rw [h2, pairDiff_add_mul (h y.1.1), h3, zero_add]

/-- The noise integrand of an invariant test is a time integral of the noise integrands of its free transport. -/
lemma noiseFeature_evolution {t : ℝ} (ht : t ∈ Icc 0 T) (q : ℝ × CollT) :
    IntervalIntegrable (fun τ => noiseFeature κ τ G (mildEvolution κ G τ (freeTransport h)) q) volume 0 t ∧
      noiseFeature κ t G (mildEvolution κ G t h) q =
        κ⁻¹ * ∫ τ in (0 : ℝ)..t, noiseFeature κ τ G (mildEvolution κ G τ (freeTransport h)) q := by
  by_cases hq : q.1 ∈ Ioo 0 t
  · obtain ⟨h1, h2⟩ := pdT_evolution hκ hγ hA hG hh hq.1.le hq.2.le ht.2 q.2
    set S : ℝ := Real.sqrt (noiseWeight κ (G q.1) q.2) with hS
    have e1 : EqOn (fun _ => (0 : ℝ)) (fun τ => noiseFeature κ τ G (mildEvolution κ G τ (freeTransport h)) q)
        (uIoc 0 q.1) := by
      intro τ hτ
      rw [uIoc_of_le hq.1.le] at hτ
      exact (noiseFeature_of_notMem fun h => absurd h.2 (not_lt.mpr hτ.2)).symm
    have e2 : EqOn (fun τ => S * pdT (mildEvolution κ G τ (freeTransport h) q.1) q.2)
        (fun τ => noiseFeature κ τ G (mildEvolution κ G τ (freeTransport h)) q) (uIoc q.1 t) := by
      intro τ hτ
      rw [uIoc_of_le hq.2.le] at hτ
      exact (noiseFeature_of_mem ⟨hq.1, hτ.1⟩).symm
    have i1 := (intervalIntegrable_const (μ := volume) (a := (0 : ℝ)) (b := q.1) (c := (0 : ℝ))).congr e1
    have i2 := (h1.const_mul S).congr e2
    refine ⟨i1.trans i2, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2,
      ← intervalIntegral.integral_congr_ae (ae_of_all _ fun τ hτ => e1 hτ),
      ← intervalIntegral.integral_congr_ae (ae_of_all _ fun τ hτ => e2 hτ), noiseFeature_of_mem hq, h2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_zero]
    ring
  · have e1 : EqOn (fun _ => (0 : ℝ)) (fun τ => noiseFeature κ τ G (mildEvolution κ G τ (freeTransport h)) q)
        (uIoc 0 t) := by
      intro τ hτ
      rw [uIoc_of_le ht.1] at hτ
      exact (noiseFeature_of_notMem fun h => hq ⟨h.1, h.2.trans_le hτ.2⟩).symm
    refine ⟨(intervalIntegrable_const (μ := volume) (c := (0 : ℝ))).congr e1, ?_⟩
    rw [← intervalIntegral.integral_congr_ae (ae_of_all _ fun τ hτ => e1 hτ), noiseFeature_of_notMem hq]
    simp

/-- The increment of the noise integrand. -/
lemma noiseFeature_increment {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (q : ℝ × CollT) :
    noiseFeature κ t G (mildEvolution κ G t h) q - noiseFeature κ s G (mildEvolution κ G s h) q =
      κ⁻¹ * ∫ τ in s..t, noiseFeature κ τ G (mildEvolution κ G τ (freeTransport h)) q := by
  obtain ⟨i1, e1⟩ := noiseFeature_evolution hκ hγ hA hG hh ht q
  obtain ⟨i2, e2⟩ := noiseFeature_evolution hκ hγ hA hG hh hs q
  rw [e1, e2, ← mul_sub, intervalIntegral.integral_interval_sub_left i1 i2]

/-- The increment of the initial integrand. -/
lemma initialFeature_increment {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (z : Vec3 × Vec3) :
    initialFeature (G 0) (mildEvolution κ G t h 0) z - initialFeature (G 0) (mildEvolution κ G s h 0) z =
      κ⁻¹ * ∫ τ in s..t, initialFeature (G 0) (mildEvolution κ G τ (freeTransport h) 0) z := by
  obtain ⟨i1, e1⟩ := mildEvolution_invariant_test hκ hγ hA hG hh le_rfl ht.1 ht.2 z.1 z.2
  obtain ⟨i2, e2⟩ := mildEvolution_invariant_test hκ hγ hA hG hh le_rfl hs.1 hs.2 z.1 z.2
  unfold initialFeature
  rw [intervalIntegral.integral_const_mul, e1, e2, ← intervalIntegral.integral_interval_sub_left i1 i2]
  ring

end Pointwise

/-! ### Measurable versions -/

section Measurable

variable {κ T γ A : ℝ} {G : ℝ → Vec3 → Vec3 → ℝ}

/-- The noise integrands of a measurable family of evolutions are measurable, also in the terminal time. -/
lemma measurable_noiseFeature_family {F : ℝ → Vec3 → Vec3 → ℝ} {V : ℝ × ℝ → Vec3 → Vec3 → ℝ}
    (hF : Measurable fun q : ℝ × Vec3 × Vec3 => F q.1 q.2.1 q.2.2)
    (hV : Measurable fun q : (ℝ × ℝ) × Vec3 × Vec3 => V q.1 q.2.1 q.2.2) :
    Measurable (Function.uncurry fun (τ : ℝ) (q : ℝ × CollT) => noiseFeature κ τ F (fun r => V (τ, r)) q) := by
  set P := ℝ × (ℝ × CollT)
  have hv : Measurable fun p : P => p.2.2.1.2 := by fun_prop
  have hw : Measurable fun p : P => p.2.2.2.1 := by fun_prop
  have hω : Measurable fun p : P => (WithLp.ofLp p.2.2.2.2.1 : Vec3) :=
    continuous_sphere_coe.measurable.comp (by fun_prop)
  have hd : ∀ {y : P → Vec3}, Measurable y → Measurable fun p : P => V (p.1, p.2.1) p.2.2.1.1 (y p) :=
    fun {y} hy => hV.comp (g := fun q : (ℝ × ℝ) × Vec3 × Vec3 => V q.1 q.2.1 q.2.2)
      (f := fun p : P => ((p.1, p.2.1), p.2.2.1.1, y p)) (by fun_prop)
  have hb : ∀ {y : P → Vec3}, Measurable y → Measurable fun p : P => F p.2.1 p.2.2.1.1 (y p) :=
    fun {y} hy => hF.comp (g := fun q : ℝ × Vec3 × Vec3 => F q.1 q.2.1 q.2.2)
      (f := fun p : P => (p.2.1, p.2.2.1.1, y p)) (by fun_prop)
  have hset : MeasurableSet {p : P | p.2.1 ∈ Ioo 0 p.1} :=
    (measurableSet_lt measurable_const (by fun_prop)).inter (measurableSet_lt (by fun_prop) measurable_fst)
  have hB : Measurable fun p : P => Bk p.2.2 := continuous_Bk.measurable.comp (by fun_prop)
  exact Measurable.indicator ((((hB.mul (hb hv)).mul (hb hw)).const_mul (1 / (2 * κ ^ 2))).sqrt.mul
    ((((hd (MildEvolution.MildEnergySolutionAux.meas_postV hv hw hω)).add
      (hd (MildEvolution.MildEnergySolutionAux.meas_postVStar hv hw hω))).sub (hd hv)).sub (hd hw))) hset

/-- The integrands agree with jointly measurable functions of the terminal time and the point. -/
lemma exists_measurable_features {b C : ℝ} {k : Vec3 → Vec3 → ℝ} (hT : 0 ≤ T) (hG : IsGaussianDensity T γ A G)
    (hb : 0 ≤ b) (hbγ : b < γ) (hk : HasSlowGrowth b C k) :
    ∃ (u : ℝ → Vec3 × Vec3 → ℝ) (w : ℝ → ℝ × CollT → ℝ),
      Measurable (Function.uncurry u) ∧ Measurable (Function.uncurry w) ∧ ∀ τ ∈ Icc 0 T,
        (∀ z, initialFeature (G 0) (mildEvolution κ G τ k 0) z = u τ z) ∧
        ∀ q, noiseFeature κ τ G (mildEvolution κ G τ k) q = w τ q := by
  obtain ⟨V, hV, hVV⟩ := exists_measurable_evolution_version (κ := κ) hT hG hb hbγ hk
  have hF := (densityFlow_clamp hT hG).cont.measurable
  refine ⟨fun τ z => initialFeature (clampDensity T G 0) (V (τ, 0)) z,
    fun τ q => noiseFeature κ τ (clampDensity T G) (fun r => V (τ, r)) q, ?_, measurable_noiseFeature_family hF hV,
    fun τ hτ => ⟨fun z => ?_, fun q => ?_⟩⟩
  · exact (hF.comp (g := fun q : ℝ × Vec3 × Vec3 => clampDensity T G q.1 q.2.1 q.2.2)
      (f := fun p : ℝ × Vec3 × Vec3 => ((0 : ℝ), p.2)) (by fun_prop)).sqrt.mul
        (hV.comp (g := fun q : (ℝ × ℝ) × Vec3 × Vec3 => V q.1 q.2.1 q.2.2)
          (f := fun p : ℝ × Vec3 × Vec3 => ((p.1, (0 : ℝ)), p.2)) (by fun_prop))
  · rw [clampDensity_of_mem G ⟨le_rfl, hT⟩, hVV τ hτ 0 ⟨le_rfl, hτ.1⟩]
  · change _ = noiseFeature κ τ (clampDensity T G) (fun r => V (τ, r)) q
    by_cases hq : q.1 ∈ Ioo 0 τ
    · rw [noiseFeature_of_mem hq, noiseFeature_of_mem hq, clampDensity_of_mem G ⟨hq.1.le, hq.2.le.trans hτ.2⟩,
        hVV τ hτ q.1 ⟨hq.1.le, hq.2.le⟩]
    · rw [noiseFeature_of_notMem hq, noiseFeature_of_notMem hq]

end Measurable

/-! ### The norm of the increment -/

section Norm

variable {κ T γ A : ℝ} {G : ℝ → Vec3 → Vec3 → ℝ} {h : Vec3 → Vec3 → ℝ}

/-- If the features of `v · ∇ₓ h` have norms of at most `K`, then the increments of the feature of `h` have
squared norms of at most `2 K² (t - s)² / κ²`. -/
lemma cloudFeature_increment_sq (hκ : 0 < κ) (hγ : 0 < γ) (hA : 0 ≤ A) (hG : IsGaussianDensity T γ A G)
    (hh : IsInvariantTest h) {K : ℝ}
    (hK : ∀ τ ∈ Icc 0 T, FeatureMem κ τ G (mildEvolution κ G τ (freeTransport h)) ∧
      ‖cloudFeature κ G τ (freeTransport h)‖ ≤ K)
    (hm : ∀ τ ∈ Icc 0 T, FeatureMem κ τ G (mildEvolution κ G τ h)) {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
    (hst : s ≤ t) :
    ‖cloudFeature κ G t h - cloudFeature κ G s h‖ ^ 2 ≤ 2 * (κ⁻¹ ^ 2 * (t - s) ^ 2 * K ^ 2) := by
  have : SFinite collM := sfinite_collM
  obtain ⟨C₁, hg⟩ := IsInvariantTest.slowGrowth_transport hh (half_pos hγ)
  obtain ⟨u, w, hu, hw, huw⟩ :=
    exists_measurable_features (κ := κ) (hs.1.trans hs.2) hG (half_pos hγ).le (half_lt_self hγ) hg
  have hmem : ∀ τ ∈ Ioc s t, τ ∈ Icc 0 T := fun τ hτ => ⟨hs.1.trans hτ.1.le, hτ.2.trans ht.2⟩
  have hsum : ∀ τ ∈ Ioc s t,
      ∫⁻ z, ENNReal.ofReal (initialFeature (G 0) (mildEvolution κ G τ (freeTransport h) 0) z ^ 2) ∂phM +
        ∫⁻ q, ENNReal.ofReal (noiseFeature κ τ G (mildEvolution κ G τ (freeTransport h)) q ^ 2) ∂noiseMeasure ≤
          ENNReal.ofReal (K ^ 2) := fun τ hτ => by
    obtain ⟨h1, h2⟩ := hK τ (hmem τ hτ)
    rw [← ofReal_norm_feature_sq h1]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) h2 2)
  have e1 := lintegral_sq_average_le (m := phM) hst (initialFeature_increment hκ hγ hA hG hh hs ht) hu
    (fun τ hτ => (huw τ (hmem τ hτ)).1) fun τ hτ => le_self_add.trans (hsum τ hτ)
  have e2 := lintegral_sq_average_le (m := noiseMeasure) hst (noiseFeature_increment hκ hγ hA hG hh hs ht) hw
    (fun τ hτ => (huw τ (hmem τ hτ)).2) fun τ hτ => le_add_self.trans (hsum τ hτ)
  have e3 := (ofReal_norm_feature_sub_sq (hm t ht) (hm s hs)).trans_le (add_le_add e1 e2)
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity), ← two_mul] at e3
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp e3

end Norm

end HardSphereFluctuations.Proofs.Volume.IncrementsAux
