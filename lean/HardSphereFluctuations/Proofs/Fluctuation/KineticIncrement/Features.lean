-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Fluctuation.Setting
public import HardSphereFluctuations.Proofs.Fluctuation.KineticIncrement.Terms
public import HardSphereFluctuations.Lemma62.MildEnergySolution
import Mathlib.Tactic

@[expose] public section

/-!
# Increments of features

The integrands of the kinetic feature of an invariant at two terminal times differ by a time integral of the
integrands for `v · ∇ₓ H`. The Cauchy-Schwarz inequality in time bounds the norm of the difference.
-/

namespace HardSphereFluctuations.Proofs.Fluctuation.KineticIncrementAux

open scoped BigOperators ENNReal
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Assembly
open HardSphereFluctuations.Lemma62.MildEvolution HardSphereFluctuations.Lemma62.MildEvolution.MildEnergySolutionAux

/-! ### Norms -/

section Norms

variable {α : Type*} [MeasurableSpace α] {m : Measure α}

lemma toL2_sub {f g : α → ℝ} (hf : MemLp f 2 m) (hg : MemLp g 2 m) :
    toL2 m f - toL2 m g = toL2 m fun a => f a - g a := by
  have h : MemLp (fun a => f a - g a) 2 m := hf.sub hg
  unfold toL2
  rw [dite_eq_left hf, dite_eq_left hg, dite_eq_left h]
  exact (MemLp.toLp_sub hf hg).symm

lemma ofReal_norm_toL2_sq {f : α → ℝ} (hf : MemLp f 2 m) :
    ENNReal.ofReal (‖toL2 m f‖ ^ 2) = ∫⁻ a, ENNReal.ofReal (f a ^ 2) ∂m := by
  have h1 := eLpNorm_nnreal_pow_eq_lintegral (μ := m) (p := 2) (by norm_num) hf.aestronglyMeasurable
  unfold toL2
  rw [dite_eq_left hf, Lp.norm_toLp, ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hf.eLpNorm_ne_top]
  simp only [ofReal_sq_eq_enorm]
  simpa using h1

/-- The norm of a time integral, for integrands that agree with jointly measurable ones. -/
lemma lintegral_sq_average_le [SFinite m] {s t c K : ℝ} (hst : s ≤ t) {D : α → ℝ} {u u' : ℝ → α → ℝ}
    (hD : ∀ a, D a = c * ∫ τ in s..t, u τ a) (hu' : Measurable (Function.uncurry u'))
    (huu' : ∀ τ ∈ Ioc s t, ∀ a, u τ a = u' τ a)
    (hK : ∀ τ ∈ Ioc s t, ∫⁻ a, ENNReal.ofReal (u τ a ^ 2) ∂m ≤ ENNReal.ofReal K) :
    ∫⁻ a, ENNReal.ofReal (D a ^ 2) ∂m ≤ ENNReal.ofReal (c ^ 2 * (t - s) ^ 2) * ENNReal.ofReal K := by
  have hts : 0 ≤ t - s := sub_nonneg.mpr hst
  have hvol : (volume.restrict (Ioc s t)) univ = ENNReal.ofReal (t - s) := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
  have hux : ∀ a, Measurable fun τ => u' τ a := fun a => hu'.comp (measurable_id.prodMk measurable_const)
  have hD' : ∀ a, D a = c * ∫ τ in Ioc s t, u' τ a := fun a => by
    rw [hD, intervalIntegral.integral_of_le hst, setIntegral_congr_fun measurableSet_Ioc fun τ hτ => huu' τ hτ a]
  have hpt : ∀ a, ENNReal.ofReal (D a ^ 2) ≤
      ENNReal.ofReal (c ^ 2 * (t - s)) * ∫⁻ τ in Ioc s t, ENNReal.ofReal (u' τ a ^ 2) := fun a => by
    rw [hD', mul_pow, ENNReal.ofReal_mul (sq_nonneg c), ENNReal.ofReal_mul (sq_nonneg c), mul_assoc]
    refine mul_le_mul_right ?_ _
    simp only [ofReal_sq_eq_enorm]
    refine (pow_le_pow_left' (enorm_integral_le_lintegral_enorm _) 2).trans
      ((sq_lintegral_le (hux a).enorm.aemeasurable).trans_eq ?_)
    rw [hvol]
  have hm : Measurable (Function.uncurry fun (a : α) (τ : ℝ) => ENNReal.ofReal (u' τ a ^ 2)) :=
    ((hu'.comp measurable_swap).pow_const 2).ennreal_ofReal
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_lintegral_swap hm.aemeasurable]
  have h1 : ∫⁻ τ in Ioc s t, ∫⁻ a, ENNReal.ofReal (u' τ a ^ 2) ∂m ≤ ENNReal.ofReal (t - s) * ENNReal.ofReal K := by
    calc _ ≤ ∫⁻ _ in Ioc s t, ENNReal.ofReal K := by
          refine setLIntegral_mono' measurableSet_Ioc fun τ hτ => le_of_eq_of_le ?_ (hK τ hτ)
          exact lintegral_congr fun a => by rw [huu' τ hτ a]
      _ = _ := by rw [lintegral_const, hvol, mul_comm]
  refine (mul_le_mul_right h1 _).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  ring

end Norms

/-- The norm of a feature. -/
lemma ofReal_norm_fieldFeature_sq {F h : ℝ → Vec3 → Vec3 → ℝ} {h₀ : Vec3 → Vec3 → ℝ} {t : ℝ}
    (h1 : MemLp (initialIntegrand (F 0) h₀) 2 phaseVol) (h2 : MemLp (noiseIntegrand F h t) 2 noiseVol) :
    ENNReal.ofReal (‖fieldFeature F h₀ h t‖ ^ 2) = ∫⁻ z, ENNReal.ofReal (initialIntegrand (F 0) h₀ z ^ 2) ∂phaseVol +
      ∫⁻ q, ENNReal.ofReal (noiseIntegrand F h t q ^ 2) ∂noiseVol := by
  rw [WithLp.prod_norm_sq_eq_of_L2, ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ofReal_norm_toL2_sq h1,
    ← ofReal_norm_toL2_sq h2]
  rfl

/-- The norm of the difference of two features. -/
lemma ofReal_norm_fieldFeature_sub_sq {F h k : ℝ → Vec3 → Vec3 → ℝ} {h₀ k₀ : Vec3 → Vec3 → ℝ} {t s : ℝ}
    (h1 : MemLp (initialIntegrand (F 0) h₀) 2 phaseVol) (h2 : MemLp (noiseIntegrand F h t) 2 noiseVol)
    (h3 : MemLp (initialIntegrand (F 0) k₀) 2 phaseVol) (h4 : MemLp (noiseIntegrand F k s) 2 noiseVol) :
    ENNReal.ofReal (‖fieldFeature F h₀ h t - fieldFeature F k₀ k s‖ ^ 2) =
      ∫⁻ z, ENNReal.ofReal ((initialIntegrand (F 0) h₀ z - initialIntegrand (F 0) k₀ z) ^ 2) ∂phaseVol +
        ∫⁻ q, ENNReal.ofReal ((noiseIntegrand F h t q - noiseIntegrand F k s q) ^ 2) ∂noiseVol := by
  rw [WithLp.prod_norm_sq_eq_of_L2, ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  change ENNReal.ofReal (‖toL2 _ _ - toL2 _ _‖ ^ 2) + ENNReal.ofReal (‖toL2 _ _ - toL2 _ _‖ ^ 2) = _
  rw [toL2_sub h1 h3, toL2_sub h2 h4]
  exact congrArg₂ (· + ·) (ofReal_norm_toL2_sq (h1.sub h3)) (ofReal_norm_toL2_sq (h2.sub h4))

/-! ### The noise integrand as a function of the terminal time -/

section Noise

variable {κ T G C_F : ℝ} {F g : ℝ → Vec3 → Vec3 → ℝ} {f : Vec3 → Vec3 → ℝ}

lemma noiseIntegrand_of_mem {h : ℝ → Vec3 → Vec3 → ℝ} {t : ℝ} {q : ℝ × ((Vec3 × Vec3) × (Vec3 × UnitSphere3))}
    (hq : q.1 ∈ Ioo 0 t) : noiseIntegrand F h t q =
      Real.sqrt (collisionKernelB q.2.1.2 q.2.2.1 (WithLp.ofLp q.2.2.2.1) * F q.1 q.2.1.1 q.2.1.2 *
        F q.1 q.2.1.1 q.2.2.1 / 2) * pairDiff (h q.1 q.2.1.1) q.2.1.2 q.2.2.1 (WithLp.ofLp q.2.2.2.1) := by
  unfold noiseIntegrand
  rw [indicator_of_mem hq]

lemma noiseIntegrand_of_notMem {h : ℝ → Vec3 → Vec3 → ℝ} {t : ℝ} {q : ℝ × ((Vec3 × Vec3) × (Vec3 × UnitSphere3))}
    (hq : q.1 ∉ Ioo 0 t) : noiseIntegrand F h t q = 0 := by
  unfold noiseIntegrand
  rw [indicator_of_notMem hq]

/-- The difference across a collision of the evolution of an invariant. -/
lemma pairDiff_evolution (hκ : 0 < κ) (hF : IsTheorem41Background T G C_F κ F g) (hf : IsKineticTest f)
    (hg : IsKineticTest (freeTransport f)) (hinv : IsInvariant f) {r t : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t) (ht : t ≤ T)
    (x v w ω : Vec3) (hω : normSq3 ω = 1) :
    IntervalIntegrable (fun τ => pairDiff (fun u => κ⁻¹ * mildEvolution κ F τ (freeTransport f) r x u) v w ω) volume r t ∧
      pairDiff (fun u => κ⁻¹ * mildEvolution κ F t f r x u) v w ω =
        κ⁻¹ * ∫ τ in r..t, pairDiff (fun u => κ⁻¹ * mildEvolution κ F τ (freeTransport f) r x u) v w ω := by
  have h1 := mildEvolution_invariant hκ hF hf hg hinv hr hrt ht x
  have hi : ∀ u, IntervalIntegrable (fun τ => κ⁻¹ * mildEvolution κ F τ (freeTransport f) r x u) volume r t :=
    fun u => (h1 u).1.const_mul κ⁻¹
  refine ⟨(((hi _).add (hi _)).sub (hi _)).sub (hi _), ?_⟩
  rw [← pairDiff_intervalIntegral hi]
  have h2 : (fun u => κ⁻¹ * mildEvolution κ F t f r x u) = fun u =>
      κ⁻¹ * f x u + κ⁻¹ * ∫ τ in r..t, κ⁻¹ * mildEvolution κ F τ (freeTransport f) r x u := by
    funext u
    rw [(h1 u).2, intervalIntegral.integral_const_mul]
    ring
  have h3 : pairDiff (fun u => κ⁻¹ * f x u) v w ω = κ⁻¹ * pairDiff (f x) v w ω := by
    unfold pairDiff
    ring
  rw [h2, pairDiff_add_mul (fun u => κ⁻¹ * f x u), h3, hinv x v w ω hω]
  ring

/-- The noise integrand of an invariant is a time integral of the noise integrands of its free transport. -/
lemma noiseIntegrand_evolution (hκ : 0 < κ) (hF : IsTheorem41Background T G C_F κ F g) (hf : IsKineticTest f)
    (hg : IsKineticTest (freeTransport f)) (hinv : IsInvariant f) {t : ℝ} (ht : t ∈ Icc 0 T)
    (q : ℝ × ((Vec3 × Vec3) × (Vec3 × UnitSphere3))) :
    IntervalIntegrable (fun τ =>
        noiseIntegrand F (fun r x v => κ⁻¹ * mildEvolution κ F τ (freeTransport f) r x v) τ q) volume 0 t ∧
      noiseIntegrand F (fun r x v => κ⁻¹ * mildEvolution κ F t f r x v) t q = κ⁻¹ * ∫ τ in (0 : ℝ)..t,
        noiseIntegrand F (fun r x v => κ⁻¹ * mildEvolution κ F τ (freeTransport f) r x v) τ q := by
  by_cases hq : q.1 ∈ Ioo 0 t
  · obtain ⟨h1, h2⟩ := pairDiff_evolution hκ hF hf hg hinv hq.1.le hq.2.le ht.2 q.2.1.1 q.2.1.2 q.2.2.1
      (WithLp.ofLp q.2.2.2.1) (H3.sphere_normSq _)
    set S : ℝ := Real.sqrt (collisionKernelB q.2.1.2 q.2.2.1 (WithLp.ofLp q.2.2.2.1) * F q.1 q.2.1.1 q.2.1.2 *
        F q.1 q.2.1.1 q.2.2.1 / 2) with hS
    have e1 : EqOn (fun _ => (0 : ℝ)) (fun τ =>
        noiseIntegrand F (fun r x v => κ⁻¹ * mildEvolution κ F τ (freeTransport f) r x v) τ q) (uIoc 0 q.1) := by
      intro τ hτ
      rw [uIoc_of_le hq.1.le] at hτ
      exact (noiseIntegrand_of_notMem fun h => absurd h.2 (not_lt.mpr hτ.2)).symm
    have e2 : EqOn (fun τ => S * pairDiff (fun u => κ⁻¹ * mildEvolution κ F τ (freeTransport f) q.1 q.2.1.1 u)
        q.2.1.2 q.2.2.1 (WithLp.ofLp q.2.2.2.1)) (fun τ =>
        noiseIntegrand F (fun r x v => κ⁻¹ * mildEvolution κ F τ (freeTransport f) r x v) τ q) (uIoc q.1 t) := by
      intro τ hτ
      rw [uIoc_of_le hq.2.le] at hτ
      exact (noiseIntegrand_of_mem (F := F)
        (h := fun r x v => κ⁻¹ * mildEvolution κ F τ (freeTransport f) r x v) ⟨hq.1, hτ.1⟩).symm
    have i1 := (intervalIntegrable_const (μ := volume) (a := (0 : ℝ)) (b := q.1) (c := (0 : ℝ))).congr e1
    have i2 := (h1.const_mul S).congr e2
    refine ⟨i1.trans i2, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2,
      ← intervalIntegral.integral_congr_ae (ae_of_all _ fun τ hτ => e1 hτ),
      ← intervalIntegral.integral_congr_ae (ae_of_all _ fun τ hτ => e2 hτ), noiseIntegrand_of_mem hq, h2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_zero]
    ring
  · have e1 : EqOn (fun _ => (0 : ℝ)) (fun τ =>
        noiseIntegrand F (fun r x v => κ⁻¹ * mildEvolution κ F τ (freeTransport f) r x v) τ q) (uIoc 0 t) := by
      intro τ hτ
      rw [uIoc_of_le ht.1] at hτ
      exact (noiseIntegrand_of_notMem fun h => hq ⟨h.1, h.2.trans_le hτ.2⟩).symm
    refine ⟨(intervalIntegrable_const (μ := volume) (c := (0 : ℝ))).congr e1, ?_⟩
    rw [← intervalIntegral.integral_congr_ae (ae_of_all _ fun τ hτ => e1 hτ), noiseIntegrand_of_notMem hq]
    simp

/-- The increment of the noise integrand. -/
lemma noiseIntegrand_increment (hκ : 0 < κ) (hF : IsTheorem41Background T G C_F κ F g) (hf : IsKineticTest f)
    (hg : IsKineticTest (freeTransport f)) (hinv : IsInvariant f) {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
    (q : ℝ × ((Vec3 × Vec3) × (Vec3 × UnitSphere3))) :
    noiseIntegrand F (fun r x v => κ⁻¹ * mildEvolution κ F t f r x v) t q -
        noiseIntegrand F (fun r x v => κ⁻¹ * mildEvolution κ F s f r x v) s q = κ⁻¹ * ∫ τ in s..t,
      noiseIntegrand F (fun r x v => κ⁻¹ * mildEvolution κ F τ (freeTransport f) r x v) τ q := by
  obtain ⟨i1, e1⟩ := noiseIntegrand_evolution hκ hF hf hg hinv ht q
  obtain ⟨i2, e2⟩ := noiseIntegrand_evolution hκ hF hf hg hinv hs q
  rw [e1, e2, ← mul_sub, intervalIntegral.integral_interval_sub_left i1 i2]

/-- The increment of the initial integrand. -/
lemma initialIntegrand_increment (hκ : 0 < κ) (hF : IsTheorem41Background T G C_F κ F g) (hf : IsKineticTest f)
    (hg : IsKineticTest (freeTransport f)) (hinv : IsInvariant f) {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
    (z : Vec3 × Vec3) :
    initialIntegrand (F 0) (mildEvolution κ F t f 0) z - initialIntegrand (F 0) (mildEvolution κ F s f 0) z =
      κ⁻¹ * ∫ τ in s..t, initialIntegrand (F 0) (mildEvolution κ F τ (freeTransport f) 0) z := by
  obtain ⟨i1, e1⟩ := mildEvolution_invariant hκ hF hf hg hinv le_rfl ht.1 ht.2 z.1 z.2
  obtain ⟨i2, e2⟩ := mildEvolution_invariant hκ hF hf hg hinv le_rfl hs.1 hs.2 z.1 z.2
  unfold initialIntegrand
  rw [intervalIntegral.integral_const_mul, e1, e2, ← intervalIntegral.integral_interval_sub_left i1 i2]
  ring

/-! ### Measurable versions -/

/-- The integrands of the feature agree with jointly measurable functions of the terminal time and the point. -/
lemma exists_measurable_integrands (hT : 0 ≤ T) (hκ : 0 < κ) (hF : IsTheorem41Background T G C_F κ F g)
    {k : Vec3 → Vec3 → ℝ} (hk : IsKineticTest k) :
    ∃ (u : ℝ → Vec3 × Vec3 → ℝ) (w : ℝ → ℝ × ((Vec3 × Vec3) × (Vec3 × UnitSphere3)) → ℝ),
      Measurable (Function.uncurry u) ∧ Measurable (Function.uncurry w) ∧ ∀ τ ∈ Icc 0 T,
        (∀ z, initialIntegrand (F 0) (mildEvolution κ F τ k 0) z = u τ z) ∧
        ∀ q, noiseIntegrand F (fun r x v => κ⁻¹ * mildEvolution κ F τ k r x v) τ q = w τ q := by
  obtain ⟨F', V, hF', hV, hFF, hVV⟩ := exists_measurable_evolution hT hκ hF hk
  refine ⟨fun τ z => Real.sqrt (F' 0 z.1 z.2) * V (τ, 0) z.1 z.2,
    fun τ => noiseIntegrand F' (fun r x v => κ⁻¹ * V (τ, r) x v) τ, ?_, ?_, fun τ hτ => ⟨fun z => ?_, fun q => ?_⟩⟩
  · exact (hF'.comp (g := fun q : ℝ × Vec3 × Vec3 => F' q.1 q.2.1 q.2.2)
      (f := fun p : ℝ × Vec3 × Vec3 => ((0 : ℝ), p.2)) (by fun_prop)).sqrt.mul
        (hV.comp (g := fun q : (ℝ × ℝ) × Vec3 × Vec3 => V q.1 q.2.1 q.2.2)
          (f := fun p : ℝ × Vec3 × Vec3 => ((p.1, (0 : ℝ)), p.2)) (by fun_prop))
  · set P := ℝ × (ℝ × ((Vec3 × Vec3) × (Vec3 × UnitSphere3)))
    have hv : Measurable fun p : P => p.2.2.1.2 := by fun_prop
    have hw : Measurable fun p : P => p.2.2.2.1 := by fun_prop
    have hω : Measurable fun p : P => (WithLp.ofLp p.2.2.2.2.1 : Vec3) :=
      (MildEstimatesAux.continuous_sphere_coe.measurable).comp (by fun_prop)
    have hd : ∀ {y : P → Vec3}, Measurable y → Measurable fun p : P => κ⁻¹ * V (p.1, p.2.1) p.2.2.1.1 (y p) :=
      fun {y} hy => (hV.comp (g := fun q : (ℝ × ℝ) × Vec3 × Vec3 => V q.1 q.2.1 q.2.2)
        (f := fun p : P => ((p.1, p.2.1), p.2.2.1.1, y p)) (by fun_prop)).const_mul κ⁻¹
    have hb : ∀ {y : P → Vec3}, Measurable y → Measurable fun p : P => F' p.2.1 p.2.2.1.1 (y p) :=
      fun {y} hy => hF'.comp (g := fun q : ℝ × Vec3 × Vec3 => F' q.1 q.2.1 q.2.2)
        (f := fun p : P => (p.2.1, p.2.2.1.1, y p)) (by fun_prop)
    have hset : MeasurableSet {p : P | p.2.1 ∈ Ioo 0 p.1} :=
      (measurableSet_lt measurable_const (by fun_prop)).inter (measurableSet_lt (by fun_prop) measurable_fst)
    exact Measurable.indicator (((((meas_kernel hv hw hω).mul (hb hv)).mul (hb hw)).div_const 2).sqrt.mul
      ((((hd (meas_postV hv hw hω)).add (hd (meas_postVStar hv hw hω))).sub (hd hv)).sub (hd hw))) hset
  · unfold initialIntegrand
    rw [hFF 0 ⟨le_rfl, hT⟩, hVV τ hτ 0 ⟨le_rfl, hτ.1⟩]
  · change _ = noiseIntegrand F' (fun r x v => κ⁻¹ * V (τ, r) x v) τ q
    by_cases hq : q.1 ∈ Ioo 0 τ
    · rw [noiseIntegrand_of_mem hq, noiseIntegrand_of_mem hq, hFF q.1 ⟨hq.1.le, hq.2.le.trans hτ.2⟩,
        hVV τ hτ q.1 ⟨hq.1.le, hq.2.le⟩]
    · rw [noiseIntegrand_of_notMem hq, noiseIntegrand_of_notMem hq]

end Noise

end HardSphereFluctuations.Proofs.Fluctuation.KineticIncrementAux
