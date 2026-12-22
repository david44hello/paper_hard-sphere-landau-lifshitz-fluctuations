-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.LionsTheorem.Energy
public import HardSphereFluctuations.Proofs.LionsTheorem.FormFamily
public import HardSphereFluctuations.Lemma62.H2_Gronwall
import Mathlib.Tactic

@[expose] public section

/-!
# Weak solutions and the energy estimate

A weak solution is a curve `y`, continuous into `H`, with `y = ι u` almost everywhere for a square
integrable `u`, such that `ι† y` is a primitive of `F - A u`. The energy identity and Gronwall's lemma
bound the solution by the data.
-/

namespace HardSphereFluctuations.Proofs.LionsTheorem

open MeasureTheory Set Filter Topology ContinuousLinearMap

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Weak solutions of `(ι† ι u)' + A u = F` with initial value `y₀`, in integrated form. -/
structure IsWeakSolution (ι : V →L[ℝ] H) (t : ℝ) (A : ℝ → V →L[ℝ] V) (y₀ : H) (F u : ℝ → V)
    (y : ℝ → H) : Prop where
  memLp : MemLp u 2 (volume.restrict (Icc 0 t))
  cont : ContinuousOn y (Icc 0 t)
  compat : ∀ᵐ r ∂(volume.restrict (Icc 0 t)), ι (u r) = y r
  eq : ∀ τ ∈ Icc (0 : ℝ) t, adjoint ι (y τ) = adjoint ι y₀ + ∫ r in (0 : ℝ)..τ, (F r - A r (u r))

variable {ι : V →L[ℝ] H} {t : ℝ} {A : ℝ → V →L[ℝ] V} {M α ω : ℝ} {y₀ : H} {F u : ℝ → V} {y : ℝ → H}

omit [InnerProductSpace ℝ V] [CompleteSpace V] in
/-- Subintervals of `[0, t]`. -/
lemma memLp_sub {g : ℝ → V} (hg : MemLp g 2 (volume.restrict (Icc 0 t))) {a b : ℝ} (ha : 0 ≤ a)
    (hb : b ≤ t) : MemLp g 2 (volume.restrict (Icc a b)) :=
  hg.mono_measure (Measure.restrict_mono (Icc_subset_Icc ha hb) le_rfl)

namespace IsWeakSolution

/-- The equation on a subinterval. -/
lemma eq_sub (s : IsWeakSolution ι t A y₀ F u y)
    (hz : MemLp (fun r => F r - A r (u r)) 2 (volume.restrict (Icc 0 t)))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ t) :
    adjoint ι (y b) = adjoint ι (y a) + ∫ r in a..b, (F r - A r (u r)) := by
  have h0t : (0 : ℝ) ≤ t := ha.trans (hab.trans hb)
  have h1 := primitive_split (intervalIntegrable_of_memLp h0t hz) (x := a) (y := b)
    ⟨ha, hab.trans hb⟩ ⟨ha.trans hab, hb⟩
  rw [s.eq b ⟨ha.trans hab, hb⟩, s.eq a ⟨ha, hab.trans hb⟩, ← h1, add_assoc]

/-- The initial value. -/
lemma initial (s : IsWeakSolution ι t A y₀ F u y) (hd : DenseRange ι) (ht : 0 ≤ t) : y 0 = y₀ := by
  refine adjoint_injective_of_denseRange ι hd ?_
  rw [s.eq 0 ⟨le_rfl, ht⟩, intervalIntegral.integral_same, add_zero]

variable [TopologicalSpace.SeparableSpace V]

/-- The energy identity of a weak solution. -/
theorem energy (s : IsWeakSolution ι t A y₀ F u y) (h : CoerciveFamily ι t A M α ω)
    (hd : DenseRange ι) (hι : Function.Injective ι) (hF : MemLp F 2 (volume.restrict (Icc 0 t)))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ t) :
    ‖y b‖ ^ 2 - ‖y a‖ ^ 2 = 2 * ∫ r in a..b, inner ℝ (F r - A r (u r)) (u r) := by
  have hz := hF.sub (h.memLp_apply s.memLp)
  refine energy_identity ι hd hι hab (memLp_sub s.memLp ha hb) (memLp_sub hz ha hb) ?_
    (s.eq_sub hz ha hab hb)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc ha hb) s.compat,
    ae_restrict_mem measurableSet_Icc] with r h1 h2
  rw [h1]
  exact s.eq_sub hz ha h2.1 (h2.2.trans hb)

/-- The difference of two weak solutions. -/
lemma sub {y₀' : H} {F' u' : ℝ → V} {y' : ℝ → H} (s : IsWeakSolution ι t A y₀ F u y)
    (s' : IsWeakSolution ι t A y₀' F' u' y') (h : CoerciveFamily ι t A M α ω)
    (hF : MemLp F 2 (volume.restrict (Icc 0 t))) (hF' : MemLp F' 2 (volume.restrict (Icc 0 t))) :
    IsWeakSolution ι t A (y₀ - y₀') (F - F') (u - u') (y - y') where
  memLp := s.memLp.sub s'.memLp
  cont := s.cont.sub s'.cont
  compat := by
    filter_upwards [s.compat, s'.compat] with r h1 h2
    rw [Pi.sub_apply, Pi.sub_apply, map_sub, h1, h2]
  eq := fun τ hτ => by
    have i1 := intervalIntegrable_of_memLp hτ.1
      (memLp_sub (hF.sub (h.memLp_apply s.memLp)) le_rfl hτ.2)
    have i2 := intervalIntegrable_of_memLp hτ.1
      (memLp_sub (hF'.sub (h.memLp_apply s'.memLp)) le_rfl hτ.2)
    have e : ∀ r, (F - F') r - A r ((u - u') r) = (F r - A r (u r)) - (F' r - A r (u' r)) := by
      intro r
      simp only [Pi.sub_apply, map_sub]
      abel
    simp only [e]
    have e1 := intervalIntegral.integral_sub i1 i2
    simp only [Pi.sub_apply] at e1
    rw [e1, Pi.sub_apply, map_sub, map_sub, s.eq τ hτ, s'.eq τ hτ]
    abel

end IsWeakSolution

omit [CompleteSpace V] [CompleteSpace H] in
/-- The dissipation absorbs the source. -/
lemma CoerciveFamily.pointwise_bound (h : CoerciveFamily ι t A M α ω) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) t) (f v : V) :
    2 * inner ℝ (f - A r v) v ≤ α⁻¹ * ‖f‖ ^ 2 - α * ‖v‖ ^ 2 + 2 * |ω| * ‖ι v‖ ^ 2 := by
  have h1 := h.coercive r hr v
  have h2 := real_inner_le_norm f v
  have h3 : 2 * (‖f‖ * ‖v‖) ≤ α⁻¹ * ‖f‖ ^ 2 + α * ‖v‖ ^ 2 := by
    have h4 : 0 ≤ α⁻¹ * (‖f‖ - α * ‖v‖) ^ 2 := mul_nonneg (inv_nonneg.mpr h.pos.le) (sq_nonneg _)
    have h5 : α⁻¹ * (‖f‖ - α * ‖v‖) ^ 2 =
        α⁻¹ * ‖f‖ ^ 2 - 2 * (‖f‖ * ‖v‖) + α * ‖v‖ ^ 2 := by
      have := h.pos.ne'
      field_simp
      ring
    linarith
  have h6 : ω * ‖ι v‖ ^ 2 ≤ |ω| * ‖ι v‖ ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self ω) (sq_nonneg _)
  rw [inner_sub_left]
  linarith

/-- The square of the norm of a square integrable curve is integrable. -/
lemma intervalIntegrable_norm_sq {E : Type*} [NormedAddCommGroup E] {g : ℝ → E}
    {a b : ℝ} (hab : a ≤ b) (hg : MemLp g 2 (volume.restrict (Icc a b))) :
    IntervalIntegrable (fun r => ‖g r‖ ^ 2) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  exact (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg

/-- The constant of the energy estimate. -/
noncomputable def energyConst (t ω : ℝ) : ℝ := (1 + 2 * |ω| * t) * Real.exp (2 * |ω| * t)

/-- **Energy estimate**: the solution is bounded by the initial value and the source. -/
theorem IsWeakSolution.estimate [TopologicalSpace.SeparableSpace V]
    (s : IsWeakSolution ι t A y₀ F u y) (h : CoerciveFamily ι t A M α ω)
    (hd : DenseRange ι) (hι : Function.Injective ι) (hF : MemLp F 2 (volume.restrict (Icc 0 t)))
    (ht : 0 ≤ t) :
    (∀ τ ∈ Icc (0 : ℝ) t, ‖y τ‖ ^ 2 ≤
      energyConst t ω * (‖y₀‖ ^ 2 + α⁻¹ * ∫ r in (0 : ℝ)..t, ‖F r‖ ^ 2)) ∧
    α * ∫ r in (0 : ℝ)..t, ‖u r‖ ^ 2 ≤
      energyConst t ω * (‖y₀‖ ^ 2 + α⁻¹ * ∫ r in (0 : ℝ)..t, ‖F r‖ ^ 2) := by
  set K := ‖y₀‖ ^ 2 + α⁻¹ * ∫ r in (0 : ℝ)..t, ‖F r‖ ^ 2 with hK
  have hα := h.pos
  have hFt : ∀ τ ∈ Icc (0 : ℝ) t, ∫ r in (0 : ℝ)..τ, ‖F r‖ ^ 2 ≤ ∫ r in (0 : ℝ)..t, ‖F r‖ ^ 2 :=
    fun τ hτ => intervalIntegral.integral_mono_interval le_rfl hτ.1 hτ.2
      (ae_of_all _ fun r => sq_nonneg _) (intervalIntegrable_norm_sq ht hF)
  have hK0 : 0 ≤ K := by
    have : 0 ≤ ∫ r in (0 : ℝ)..t, ‖F r‖ ^ 2 :=
      intervalIntegral.integral_nonneg ht fun r _ => sq_nonneg _
    positivity
  have hyc : ContinuousOn (fun r => ‖y r‖ ^ 2) (Icc 0 t) := s.cont.norm.pow 2
  have main : ∀ τ ∈ Icc (0 : ℝ) t, ‖y τ‖ ^ 2 + α * ∫ r in (0 : ℝ)..τ, ‖u r‖ ^ 2 ≤
      K + 2 * |ω| * ∫ r in (0 : ℝ)..τ, ‖y r‖ ^ 2 := by
    intro τ hτ
    have h1 := s.energy h hd hι hF le_rfl hτ.1 hτ.2
    rw [s.initial hd ht] at h1
    have iF := intervalIntegrable_norm_sq hτ.1 (memLp_sub hF le_rfl hτ.2)
    have iu := intervalIntegrable_norm_sq hτ.1 (memLp_sub s.memLp le_rfl hτ.2)
    have iy : IntervalIntegrable (fun r => ‖y r‖ ^ 2) volume 0 τ :=
      (hyc.mono (Icc_subset_Icc_right hτ.2)).intervalIntegrable_of_Icc hτ.1
    have iz := intervalIntegrable_inner hτ.1
      (memLp_sub (hF.sub (h.memLp_apply s.memLp)) le_rfl hτ.2) (memLp_sub s.memLp le_rfl hτ.2)
    have h2 : ∫ r in (0 : ℝ)..τ, 2 * inner ℝ (F r - A r (u r)) (u r) ≤
        ∫ r in (0 : ℝ)..τ, (α⁻¹ * ‖F r‖ ^ 2 - α * ‖u r‖ ^ 2 + 2 * |ω| * ‖y r‖ ^ 2) := by
      refine intervalIntegral.integral_mono_ae_restrict hτ.1 (iz.const_mul 2)
        (((iF.const_mul _).sub (iu.const_mul _)).add (iy.const_mul _)) ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hτ.2) s.compat,
        ae_restrict_mem measurableSet_Icc] with r h3 h4
      have h5 := h.pointwise_bound ⟨h4.1, h4.2.trans hτ.2⟩ (F r) (u r)
      rw [h3] at h5
      exact h5
    rw [intervalIntegral.integral_const_mul, ← h1,
      intervalIntegral.integral_add ((iF.const_mul _).sub (iu.const_mul _)) (iy.const_mul _),
      intervalIntegral.integral_sub (iF.const_mul _) (iu.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at h2
    have h3 := mul_le_mul_of_nonneg_left (hFt τ hτ) (inv_nonneg.mpr hα.le)
    rw [hK]
    linarith
  have hω : 0 ≤ 2 * |ω| := by positivity
  have hun : ∀ τ ∈ Icc (0 : ℝ) t, 0 ≤ α * ∫ r in (0 : ℝ)..τ, ‖u r‖ ^ 2 := fun τ hτ =>
    mul_nonneg hα.le (intervalIntegral.integral_nonneg hτ.1 fun r _ => sq_nonneg _)
  have hy1 : ∀ τ ∈ Icc (0 : ℝ) t, ‖y τ‖ ^ 2 ≤ Real.exp (2 * |ω| * τ) * K :=
    Lemma62.H2.integral_gronwall_Icc ht hω hyc fun τ hτ => by
      have h1 := main τ hτ
      rw [intervalIntegral.integral_of_le hτ.1 (f := fun r => ‖y r‖ ^ 2),
        ← integral_Icc_eq_integral_Ioc] at h1
      linarith [hun τ hτ]
  have hy2 : ∀ τ ∈ Icc (0 : ℝ) t, ‖y τ‖ ^ 2 ≤ Real.exp (2 * |ω| * t) * K := fun τ hτ =>
    (hy1 τ hτ).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτ.2 hω)) hK0)
  have hexp : 1 ≤ Real.exp (2 * |ω| * t) := Real.one_le_exp (by positivity)
  have hc : 0 ≤ 2 * |ω| * t * (Real.exp (2 * |ω| * t) * K) := by positivity
  have e : energyConst t ω * K =
      Real.exp (2 * |ω| * t) * K + 2 * |ω| * t * (Real.exp (2 * |ω| * t) * K) := by
    rw [energyConst]; ring
  refine ⟨fun τ hτ => ?_, ?_⟩
  · rw [e]; linarith [hy2 τ hτ]
  · have h1 := main t ⟨ht, le_rfl⟩
    have h2 : ∫ r in (0 : ℝ)..t, ‖y r‖ ^ 2 ≤ ∫ _r in (0 : ℝ)..t, Real.exp (2 * |ω| * t) * K :=
      intervalIntegral.integral_mono_on ht (hyc.intervalIntegrable_of_Icc ht)
        intervalIntegrable_const fun r hr => hy2 r hr
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 hω
    have h4 : K ≤ Real.exp (2 * |ω| * t) * K := le_mul_of_one_le_left hK0 hexp
    rw [e]
    nlinarith [sq_nonneg ‖y t‖]

/-- Two weak solutions with the same data agree. -/
theorem IsWeakSolution.unique [TopologicalSpace.SeparableSpace V] {u' : ℝ → V} {y' : ℝ → H}
    (s : IsWeakSolution ι t A y₀ F u y) (s' : IsWeakSolution ι t A y₀ F u' y')
    (h : CoerciveFamily ι t A M α ω) (hd : DenseRange ι) (hι : Function.Injective ι)
    (hF : MemLp F 2 (volume.restrict (Icc 0 t))) (ht : 0 ≤ t) :
    ∀ τ ∈ Icc (0 : ℝ) t, y τ = y' τ := by
  intro τ hτ
  have h1 := ((s.sub s' h hF hF).estimate h hd hι (hF.sub hF) ht).1 τ hτ
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, intervalIntegral.integral_zero, mul_zero, add_zero, Pi.sub_apply] at h1
  exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp
    (le_antisymm h1 (sq_nonneg _))))

end HardSphereFluctuations.Proofs.LionsTheorem
