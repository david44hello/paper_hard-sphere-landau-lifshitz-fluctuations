-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.LionsTheorem.WeakSolution
import Mathlib.Tactic

@[expose] public section

/-!
# The data of regular solutions are dense

A curve `∫₀ p` with square integrable `p` solves the equation with source `ι† ι p + A ∫₀ p`. These sources
are dense in `L²(0, t; V)`: a curve orthogonal to all of them solves the adjoint equation backwards from
the value zero at `t`, so it vanishes by the energy identity and Gronwall's lemma.
-/

namespace HardSphereFluctuations.Proofs.LionsTheorem

open MeasureTheory Set Filter Topology ContinuousLinearMap

/-- Gronwall's lemma backwards in time, for an integrable function. -/
lemma backward_gronwall {φ : ℝ → ℝ} {t C : ℝ} (ht : 0 ≤ t) (hC : 0 ≤ C)
    (hφ : IntervalIntegrable φ volume 0 t)
    (hb : ∀ᵐ r ∂(volume.restrict (Icc 0 t)), φ r ≤ C * ∫ s in r..t, φ s) :
    ∫ r in (0 : ℝ)..t, φ r ≤ 0 := by
  have hsub : ∀ {r}, r ∈ Icc (0 : ℝ) t → IntervalIntegrable φ volume r t := fun {r} hr =>
    hφ.mono_set (by rw [uIcc_of_le ht, uIcc_of_le hr.2]; exact Icc_subset_Icc_left hr.1)
  set E : ℝ → ℝ := fun r => ∫ s in r..t, φ s with hE
  have hEc : ContinuousOn E (Icc 0 t) := by
    have h1 := (intervalIntegral.continuousOn_primitive_interval' (a := t) hφ right_mem_uIcc).neg
    rw [uIcc_of_le ht] at h1
    exact h1.congr fun r _ => intervalIntegral.integral_symm t r
  have hmap : ∀ s ∈ Icc (0 : ℝ) t, t - s ∈ Icc (0 : ℝ) t := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hG : ContinuousOn (fun s => E (t - s)) (Icc 0 t) :=
    hEc.comp (by fun_prop) hmap
  have key := Lemma62.H2.integral_gronwall_Icc (K := 0) ht hC hG (fun τ hτ => ?_) t ⟨ht, le_rfl⟩
  · simpa [hE] using key
  · have hr := hmap τ hτ
    rw [zero_add, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hτ.1,
      intervalIntegral.integral_comp_sub_left (fun s => E s), sub_zero,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_ae_restrict hr.2 (hsub hr)
      (((hEc.mono (Icc_subset_Icc_left hr.1)).intervalIntegrable_of_Icc hr.2).const_mul C) ?_
    exact ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left hr.1) hb

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Integration by parts for a primitive from the left and a primitive from the right. -/
lemma integral_inner_primitives {p q : ℝ → V} {t : ℝ} (ht : 0 ≤ t)
    (hp : IntervalIntegrable p volume 0 t) (hq : IntervalIntegrable q volume 0 t) :
    ∫ r in (0 : ℝ)..t, inner ℝ (p r) (∫ s in r..t, q s) =
      ∫ r in (0 : ℝ)..t, inner ℝ (∫ s in (0 : ℝ)..r, p s) (q r) := by
  have hQ : ∀ r ∈ Icc (0 : ℝ) t,
      (∫ s in (0 : ℝ)..t, q s) + ∫ s in (0 : ℝ)..r, -q s = ∫ s in r..t, q s := by
    intro r hr
    rw [intervalIntegral.integral_neg, ← primitive_split hq hr ⟨ht, le_rfl⟩]
    abel
  have hc1 : ContinuousOn (fun r => ∫ s in (0 : ℝ)..r, p s) (Icc 0 t) := by
    simpa using continuousOn_primitive_add ht hp 0
  have hc2 : ContinuousOn (fun r => ∫ s in r..t, q s) (Icc 0 t) :=
    (continuousOn_primitive_add ht hq.neg (∫ s in (0 : ℝ)..t, q s)).congr fun r hr => (hQ r hr).symm
  have h := inner_primitives ht hp hq.neg 0 (∫ s in (0 : ℝ)..t, q s)
  simp only [Pi.neg_apply] at h
  rw [hQ t ⟨ht, le_rfl⟩, intervalIntegral.integral_same, inner_zero_right, inner_zero_left,
    sub_zero] at h
  have h2 : ∫ r in (0 : ℝ)..t, (inner ℝ (p r) (∫ s in r..t, q s) -
      inner ℝ (∫ s in (0 : ℝ)..r, p s) (q r)) = 0 := by
    refine (intervalIntegral.integral_congr fun r hr => ?_).trans h.symm
    rw [uIcc_of_le ht] at hr
    rw [hQ r hr, zero_add, inner_neg_right]
    ring
  rw [intervalIntegral.integral_sub (intervalIntegrable_inner_left ht hp hc2)
    (intervalIntegrable_inner_right ht hq hc1)] at h2
  exact sub_eq_zero.mp h2

omit [InnerProductSpace ℝ V] [CompleteSpace V] in
/-- A continuous curve on `[0, t]` is square integrable. -/
lemma memLp_of_continuousOn {g : ℝ → V} {t : ℝ} (hg : ContinuousOn g (Icc 0 t)) :
    MemLp g 2 (volume.restrict (Icc 0 t)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  refine MemLp.of_bound (hg.aestronglyMeasurable measurableSet_Icc) C ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr using hC r hr

/-- The source of the regular solution `∫₀ p`. -/
noncomputable def regularSource (ι : V →L[ℝ] H) (A : ℝ → V →L[ℝ] V) (p : ℝ → V) (r : ℝ) : V :=
  adjoint ι (ι (p r)) + A r (∫ s in (0 : ℝ)..r, p s)

variable [TopologicalSpace.SeparableSpace V] {ι : V →L[ℝ] H} {t : ℝ} {A : ℝ → V →L[ℝ] V} {M α ω : ℝ}

lemma memLp_regularSource (h : CoerciveFamily ι t A M α ω) (ht : 0 ≤ t) {p : ℝ → V}
    (hp : MemLp p 2 (volume.restrict (Icc 0 t))) :
    MemLp (regularSource ι A p) 2 (volume.restrict (Icc 0 t)) := by
  have hc : ContinuousOn (fun r => ∫ s in (0 : ℝ)..r, p s) (Icc 0 t) := by
    simpa using continuousOn_primitive_add ht (intervalIntegrable_of_memLp ht hp) 0
  exact ((adjoint ι ∘L ι).comp_memLp' hp).add (h.memLp_apply (memLp_of_continuousOn hc))

/-- A curve orthogonal to all regular sources solves the adjoint equation backwards in time. -/
lemma adjoint_equation (h : CoerciveFamily ι t A M α ω) (ht : 0 ≤ t) {v : ℝ → V}
    (hv : MemLp v 2 (volume.restrict (Icc 0 t)))
    (horth : ∀ p : ℝ → V, MemLp p 2 (volume.restrict (Icc 0 t)) →
      ∫ r in (0 : ℝ)..t, inner ℝ (regularSource ι A p r) (v r) = 0) :
    ∀ᵐ r ∂(volume.restrict (Icc 0 t)),
      adjoint ι (ι (v r)) + ∫ s in r..t, adjoint (A s) (v s) = 0 := by
  have hq := h.memLp_adjoint hv
  have hqi := intervalIntegrable_of_memLp ht hq
  have hQc : ContinuousOn (fun r => ∫ s in r..t, adjoint (A s) (v s)) (Icc 0 t) := by
    have h1 := (intervalIntegral.continuousOn_primitive_interval' (a := t) hqi right_mem_uIcc).neg
    rw [uIcc_of_le ht] at h1
    exact h1.congr fun r _ => intervalIntegral.integral_symm t r
  have hBv : MemLp (fun r => adjoint ι (ι (v r))) 2 (volume.restrict (Icc 0 t)) :=
    (adjoint ι ∘L ι).comp_memLp' hv
  have hQ := memLp_of_continuousOn hQc
  set W : ℝ → V := fun r => adjoint ι (ι (v r)) + ∫ s in r..t, adjoint (A s) (v s) with hW
  have hWm : MemLp W 2 (volume.restrict (Icc 0 t)) := hBv.add hQ
  have hWi := intervalIntegrable_of_memLp ht hWm
  have hPc : ContinuousOn (fun r => ∫ s in (0 : ℝ)..r, W s) (Icc 0 t) := by
    simpa using continuousOn_primitive_add ht hWi 0
  have h0 : ∫ r in (0 : ℝ)..t, inner ℝ (W r) (W r) = 0 := by
    have e1 : ∀ r, inner ℝ (W r) (W r) = inner ℝ (W r) (adjoint ι (ι (v r))) +
        inner ℝ (W r) (∫ s in r..t, adjoint (A s) (v s)) := fun r => by rw [← inner_add_right]
    have e2 : ∀ r, inner ℝ (regularSource ι A W r) (v r) = inner ℝ (W r) (adjoint ι (ι (v r))) +
        inner ℝ (∫ s in (0 : ℝ)..r, W s) (adjoint (A r) (v r)) := fun r => by
      rw [regularSource, inner_add_left, inner_adjoint_self, adjoint_inner_right, adjoint_inner_right]
    have h1 := horth W hWm
    simp only [e2] at h1
    rw [intervalIntegral.integral_add (intervalIntegrable_inner ht hWm hBv)
      (intervalIntegrable_inner_right ht hqi hPc), ← integral_inner_primitives ht hWi hqi] at h1
    simp only [e1]
    rw [intervalIntegral.integral_add (intervalIntegrable_inner ht hWm hBv)
      (intervalIntegrable_inner ht hWm hQ), h1]
  have h2 := intervalIntegrable_inner ht hWm hWm
  rw [intervalIntegral.integral_of_le ht, ← integral_Icc_eq_integral_Ioc,
    integral_eq_zero_iff_of_nonneg (fun r => real_inner_self_nonneg)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht).mp h2)] at h0
  filter_upwards [h0] with r hr
  exact inner_self_eq_zero.mp hr

/-- A curve orthogonal to all regular sources vanishes. -/
lemma eq_zero_of_orthogonal (h : CoerciveFamily ι t A M α ω) (hd : DenseRange ι)
    (hι : Function.Injective ι) (ht : 0 ≤ t) {v : ℝ → V}
    (hv : MemLp v 2 (volume.restrict (Icc 0 t)))
    (horth : ∀ p : ℝ → V, MemLp p 2 (volume.restrict (Icc 0 t)) →
      ∫ r in (0 : ℝ)..t, inner ℝ (regularSource ι A p r) (v r) = 0) :
    ∀ᵐ r ∂(volume.restrict (Icc 0 t)), v r = 0 := by
  have hq := h.memLp_adjoint hv
  have hqi := intervalIntegrable_of_memLp ht hq
  have hae := adjoint_equation h ht hv horth
  have hιv : MemLp (fun r => ι (v r)) 2 (volume.restrict (Icc 0 t)) := ι.comp_memLp' hv
  have hφ := intervalIntegrable_norm_sq ht hιv
  have hb : ∀ᵐ r ∂(volume.restrict (Icc 0 t)),
      ‖ι (v r)‖ ^ 2 ≤ 2 * |ω| * ∫ s in r..t, ‖ι (v s)‖ ^ 2 := by
    filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with r hr hrt
    have hsplit : ∀ s ∈ Icc r t, (∫ x in r..s, adjoint (A x) (v x)) +
        ∫ x in s..t, adjoint (A x) (v x) = ∫ x in r..t, adjoint (A x) (v x) := fun s hs =>
      primitive_split (intervalIntegrable_of_memLp hrt.2 (memLp_sub hq hrt.1 le_rfl)) hs
        ⟨hrt.2, le_rfl⟩
    have hE := energy_identity ι hd hι hrt.2 (u := v) (z := fun s => adjoint (A s) (v s))
      (y₁ := ι (v r)) (y₂ := 0) (memLp_sub hv hrt.1 le_rfl) (memLp_sub hq hrt.1 le_rfl)
      (by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left hrt.1) hae,
          ae_restrict_mem measurableSet_Icc] with s hs hs'
        rw [eq_neg_of_add_eq_zero_left hs, eq_neg_of_add_eq_zero_left hr, ← hsplit s hs']
        abel)
      (by rw [map_zero, hr])
    have i1 := intervalIntegrable_inner hrt.2 (memLp_sub hq hrt.1 le_rfl) (memLp_sub hv hrt.1 le_rfl)
    have i2 := intervalIntegrable_norm_sq hrt.2 (memLp_sub hιv hrt.1 le_rfl)
    have h1 : ∫ s in r..t, -|ω| * ‖ι (v s)‖ ^ 2 ≤ ∫ s in r..t, inner ℝ (adjoint (A s) (v s)) (v s) := by
      refine intervalIntegral.integral_mono_on hrt.2 (i2.const_mul _) i1 fun s hs => ?_
      have h2 := h.coercive s ⟨hrt.1.trans hs.1, hs.2⟩ (v s)
      have h3 : ω * ‖ι (v s)‖ ^ 2 ≤ |ω| * ‖ι (v s)‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (le_abs_self ω) (sq_nonneg _)
      have h4 : 0 ≤ α * ‖v s‖ ^ 2 := mul_nonneg h.pos.le (sq_nonneg _)
      rw [adjoint_inner_left, real_inner_comm]
      linarith
    rw [intervalIntegral.integral_const_mul] at h1
    rw [norm_zero] at hE
    linarith
  have h1 := backward_gronwall ht (by positivity) hφ hb
  have h2 : ∫ r in (0 : ℝ)..t, ‖ι (v r)‖ ^ 2 = 0 :=
    le_antisymm h1 (intervalIntegral.integral_nonneg ht fun r _ => sq_nonneg _)
  rw [intervalIntegral.integral_of_le ht, ← integral_Icc_eq_integral_Ioc,
    integral_eq_zero_iff_of_nonneg (fun r => sq_nonneg _)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht).mp hφ)] at h2
  filter_upwards [h2] with r hr
  have h3 : ι (v r) = 0 := norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hr)
  exact hι (by rw [h3, map_zero])

/-- The regular sources as a subspace of `L²(0, t; V)`. -/
noncomputable def regularSources (ι : V →L[ℝ] H) (A : ℝ → V →L[ℝ] V) (t : ℝ) :
    Submodule ℝ (Lp V 2 (volume.restrict (Icc (0 : ℝ) t))) where
  carrier := {G | ∃ p : ℝ → V, MemLp p 2 (volume.restrict (Icc 0 t)) ∧
    ⇑G =ᵐ[volume.restrict (Icc 0 t)] regularSource ι A p}
  zero_mem' := ⟨0, MemLp.zero, by
    filter_upwards [Lp.coeFn_zero V 2 (volume.restrict (Icc (0 : ℝ) t))] with r hr
    rw [hr]; simp [regularSource]⟩
  add_mem' := by
    rintro G G' ⟨p, hp, hG⟩ ⟨p', hp', hG'⟩
    refine ⟨p + p', hp.add hp', ?_⟩
    filter_upwards [Lp.coeFn_add G G', hG, hG', ae_restrict_mem measurableSet_Icc] with r h1 h2 h3 hr
    have i1 := intervalIntegrable_of_memLp hr.1 (memLp_sub hp le_rfl hr.2)
    have i2 := intervalIntegrable_of_memLp hr.1 (memLp_sub hp' le_rfl hr.2)
    rw [h1, Pi.add_apply, h2, h3]
    simp only [regularSource, Pi.add_apply]
    rw [intervalIntegral.integral_add i1 i2]
    simp only [map_add]
    abel
  smul_mem' := by
    rintro c G ⟨p, hp, hG⟩
    refine ⟨c • p, hp.const_smul c, ?_⟩
    filter_upwards [Lp.coeFn_smul c G, hG] with r h1 h2
    rw [h1, Pi.smul_apply, h2]
    simp only [regularSource, Pi.smul_apply]
    rw [intervalIntegral.integral_smul]
    simp only [map_smul, smul_add]

/-- **Density** of the regular sources. -/
theorem exists_regularSource_near (h : CoerciveFamily ι t A M α ω) (hd : DenseRange ι)
    (hι : Function.Injective ι) (ht : 0 ≤ t) {G : ℝ → V}
    (hG : MemLp G 2 (volume.restrict (Icc 0 t))) {ε : ℝ} (hε : 0 < ε) :
    ∃ (p : ℝ → V) (hp : MemLp p 2 (volume.restrict (Icc 0 t))),
      ‖hG.toLp G - (memLp_regularSource h ht hp).toLp _‖ < ε := by
  have h1 : (regularSources ι A t).topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro v hv
    have h2 := eq_zero_of_orthogonal h hd hι ht (Lp.memLp v) fun p hp => by
      have hS := memLp_regularSource h ht hp
      have h3 := (Submodule.mem_orthogonal _ _).mp hv (hS.toLp _) ⟨p, hp, hS.coeFn_toLp⟩
      rw [L2.inner_def] at h3
      rw [intervalIntegral.integral_of_le ht, ← integral_Icc_eq_integral_Ioc]
      refine (integral_congr_ae ?_).trans h3
      filter_upwards [hS.coeFn_toLp] with r hr
      rw [hr]
    exact (Lp.eq_zero_iff_ae_eq_zero).mpr h2
  have h2 : Dense (regularSources ι A t : Set (Lp V 2 (volume.restrict (Icc (0 : ℝ) t)))) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr h1
  obtain ⟨R, ⟨p, hp, hR⟩, hlt⟩ := h2.exists_dist_lt (hG.toLp G) hε
  refine ⟨p, hp, ?_⟩
  have h3 : R = (memLp_regularSource h ht hp).toLp _ :=
    Lp.ext (hR.trans (memLp_regularSource h ht hp).coeFn_toLp.symm)
  rwa [h3, dist_eq_norm] at hlt

end HardSphereFluctuations.Proofs.LionsTheorem
