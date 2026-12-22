-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

/-!
Pointwise Young bounds and the continuous integral Gronwall lemma
-/

namespace HardSphereFluctuations.Lemma62.H2

open MeasureTheory Set

/-- Continuous integral Gronwall: `E(τ) ≤ K + A ∫₀^τ E` on `[0, t]` gives `E(τ) ≤ K e^{Aτ}`. -/
lemma integral_gronwall_Icc {t A K : ℝ} {E : ℝ → ℝ} (ht : 0 ≤ t) (hA : 0 ≤ A)
    (hE : ContinuousOn E (Set.Icc 0 t))
    (hB : ∀ τ ∈ Set.Icc 0 t, E τ ≤ K + A * ∫ r in Set.Icc 0 τ, E r) :
    ∀ τ ∈ Set.Icc 0 t, E τ ≤ Real.exp (A * τ) * K := by
  set G : ℝ → ℝ := Set.IccExtend ht ((Set.Icc 0 t).domRestrict E) with hG
  have hGc : Continuous G := (continuousOn_iff_continuous_domRestrict.mp hE).Icc_extend'
  have hGE : ∀ r ∈ Set.Icc 0 t, G r = E r := fun r hr => by
    rw [hG, Set.IccExtend_of_mem _ _ hr]; rfl
  set F : ℝ → ℝ := fun τ => ∫ r in (0 : ℝ)..τ, G r with hF
  have hFd : ∀ τ, HasDerivAt F (G τ) τ := fun τ =>
    intervalIntegral.integral_hasDerivAt_right (hGc.intervalIntegrable _ _)
      (hGc.stronglyMeasurableAtFilter _ _) hGc.continuousAt
  have hFE : ∀ τ ∈ Set.Icc 0 t, (∫ r in Set.Icc 0 τ, E r) = F τ := fun τ hτ => by
    rw [hF]
    simp only
    rw [intervalIntegral.integral_of_le hτ.1, ← integral_Icc_eq_integral_Ioc]
    exact setIntegral_congr_fun measurableSet_Icc fun r hr => (hGE r ⟨hr.1, hr.2.trans hτ.2⟩).symm
  set g : ℝ → ℝ := fun τ => Real.exp (-(A * τ)) * (K + A * F τ) with hg
  have hgd : ∀ τ, HasDerivAt g
      (Real.exp (-(A * τ)) * (-(A * 1)) * (K + A * F τ) + Real.exp (-(A * τ)) * (A * G τ)) τ := fun τ =>
    (((hasDerivAt_id τ).const_mul A).neg.exp).mul (((hFd τ).const_mul A).const_add K)
  have hanti : AntitoneOn g (Set.Icc 0 t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
      (fun τ _ => (hgd τ).continuousAt.continuousWithinAt)
      (fun τ _ => (hgd τ).differentiableAt.differentiableWithinAt) fun τ hτ => ?_
    have hτ' : τ ∈ Set.Icc 0 t := interior_subset hτ
    rw [(hgd τ).deriv]
    have h1 := hB τ hτ'
    rw [hFE τ hτ', ← hGE τ hτ'] at h1
    have h2 : A * (G τ - (K + A * F τ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hA (by linarith)
    have h3 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (-(A * τ))).le h2
    linarith
  intro τ hτ
  have h1 : g τ ≤ g 0 := hanti ⟨le_rfl, ht⟩ hτ hτ.1
  have h0 : g 0 = K := by simp [hg, hF]
  rw [h0] at h1
  have h2 := hB τ hτ
  rw [hFE τ hτ] at h2
  have h3 : K + A * F τ = Real.exp (A * τ) * g τ := by
    rw [hg]; simp only
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  calc E τ ≤ K + A * F τ := h2
    _ = Real.exp (A * τ) * g τ := h3
    _ ≤ Real.exp (A * τ) * K := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le

/-- Young absorption: `(p/κ) √(x y) ≤ (a/κ²) x + (p²/(4a)) y`. -/
lemma young_sqrt_absorb {p κ a x y : ℝ} (ha : 0 < a) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (p / κ) * Real.sqrt (x * y) ≤ (a / κ ^ 2) * x + (p ^ 2 / (4 * a)) * y := by
  have hs : Real.sqrt (x * y) = Real.sqrt x * Real.sqrt y := Real.sqrt_mul hx y
  have hx2 := Real.sq_sqrt hx
  have hy2 := Real.sq_sqrt hy
  set u := Real.sqrt x
  set w := Real.sqrt y
  have hsa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  have hsa0 : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have key : 0 ≤ (Real.sqrt a / κ * u - p / (2 * Real.sqrt a) * w) ^ 2 := sq_nonneg _
  have e1 : (Real.sqrt a / κ * u - p / (2 * Real.sqrt a) * w) ^ 2 =
      (Real.sqrt a ^ 2 / κ ^ 2) * u ^ 2 - (p / κ) * (u * w) * (Real.sqrt a / Real.sqrt a) +
        (p ^ 2 / (4 * Real.sqrt a ^ 2)) * w ^ 2 := by
    ring
  rw [e1, hsa, hx2, hy2, div_self hsa0, mul_one] at key
  rw [hs]; linarith

/-- Linear absorption: `(p/κ) x ≤ (a/κ²) x` once `p κ ≤ a`. -/
lemma linear_absorb {p κ a x : ℝ} (hκ : 0 < κ) (hpa : p * κ ≤ a) (hx : 0 ≤ x) :
    (p / κ) * x ≤ (a / κ ^ 2) * x := by
  refine mul_le_mul_of_nonneg_right ?_ hx
  rw [div_le_div_iff₀ hκ (by positivity)]
  nlinarith

/-- `√(x y)` is integrable when `x, y ≥ 0` are. -/
lemma integrableOn_sqrt_mul {s : Set ℝ} (hs : MeasurableSet s) {x y : ℝ → ℝ}
    (hx : IntegrableOn x s) (hy : IntegrableOn y s) (h0 : ∀ r ∈ s, 0 ≤ x r ∧ 0 ≤ y r) :
    IntegrableOn (fun r => Real.sqrt (x r * y r)) s := by
  refine Integrable.mono' (hx.add hy)
    (Real.continuous_sqrt.comp_aestronglyMeasurable
      (hx.aestronglyMeasurable.mul hy.aestronglyMeasurable)) ?_
  filter_upwards [ae_restrict_mem hs] with r hr
  obtain ⟨h1, h2⟩ := h0 r hr
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Pi.add_apply]
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg h1 h2, ?_⟩
  nlinarith [mul_nonneg h1 h2, sq_nonneg (x r), sq_nonneg (y r)]

/-- Pointwise bound for the `H_M¹` right-hand side. -/
lemma rhs_HM_pointwise {b p κ d h s s' : ℝ} (hb : 0 < b) (hκ : 0 < κ) (hpκ : p * κ ≤ b / 4)
    (hd : 0 ≤ d) (hh : 0 ≤ h) :
    (p / κ) * (d + Real.sqrt (d * h)) + h + s + (b / (2 * κ ^ 2)) * d + (2 * κ ^ 2 / b) * s' ≤
      (b * (κ ^ 2)⁻¹) * d + (p ^ 2 * b⁻¹ + 1) * h + s + (2 * b⁻¹ * κ ^ 2) * s' := by
  have h1 := linear_absorb hκ hpκ hd
  have h2 := young_sqrt_absorb (p := p) (κ := κ) (a := b / 4) (by positivity) hd hh
  have e1 : (b / 4 / κ ^ 2) * d + ((b / 4 / κ ^ 2) * d + (p ^ 2 / (4 * (b / 4))) * h) + h + s +
      (b / (2 * κ ^ 2)) * d + (2 * κ ^ 2 / b) * s' =
      (b * (κ ^ 2)⁻¹) * d + (p ^ 2 * b⁻¹ + 1) * h + s + (2 * b⁻¹ * κ ^ 2) * s' := by
    field_simp; ring
  rw [← e1, mul_add]
  linarith

/-- Pointwise bound for the `H_ϖ` right-hand side. -/
lemma rhs_Hvarpi_pointwise {C p₂ p₃ κ d D h s' : ℝ} (hκ : 0 < κ) (hpκ : p₃ * κ ≤ 1 / 4)
    (hD : 0 ≤ D) (hh : 0 ≤ h) :
    (2 * C / κ ^ 2) * d + (p₂ / κ) * Real.sqrt (D * h) + (p₃ / κ) * D + (1 / (4 * κ ^ 2)) * D +
        4 * κ ^ 2 * s' ≤
      (2 * C * (κ ^ 2)⁻¹) * d + p₂ ^ 2 * h + (3 / 4 * (κ ^ 2)⁻¹) * D + (4 * κ ^ 2) * s' := by
  have h1 := linear_absorb hκ hpκ hD
  have h2 := young_sqrt_absorb (p := p₂) (κ := κ) (a := 1 / 4) (by norm_num) hD hh
  have e1 : (2 * C / κ ^ 2) * d + ((1 / 4 / κ ^ 2) * D + (p₂ ^ 2 / (4 * (1 / 4))) * h) +
      (1 / 4 / κ ^ 2) * D + (1 / (4 * κ ^ 2)) * D + 4 * κ ^ 2 * s' =
      (2 * C * (κ ^ 2)⁻¹) * d + p₂ ^ 2 * h + (3 / 4 * (κ ^ 2)⁻¹) * D + (4 * κ ^ 2) * s' := by
    field_simp; ring
  rw [← e1]
  linarith

/-- Linear combination of the two bounds in the two-weight energy inequality. -/
lemma two_weight_bookkeeping {b C δ p₁ p₂ c S A k κ2 h h0 q q0 Id ID Ih Iq I0 I1 I2 J0 J12 : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hδ2 : δ * (2 * C) ≤ b / 2)
    (hc1 : c ≤ b / 2) (hc2 : c ≤ 1 / 4) (hA : A = p₁ ^ 2 * b⁻¹ + 1 + p₂ ^ 2)
    (hS : S = 2 * b⁻¹ + 4) (hb : 0 < b) (hk : 0 ≤ k) (hκ2 : 0 ≤ κ2)
    (hId : 0 ≤ Id) (hID : 0 ≤ ID) (hIh : 0 ≤ Ih) (hIq : 0 ≤ Iq) (hI1 : 0 ≤ I1) (hI2 : 0 ≤ I2)
    (hJ0 : I0 ≤ J0) (hJ12 : I1 + I2 ≤ J12)
    (e1 : (h - h0) + (2 * b * k) * Id ≤
      (b * k) * Id + (p₁ ^ 2 * b⁻¹ + 1) * Ih + I0 + (2 * b⁻¹ * κ2) * I1)
    (e2 : (q - q0) + k * ID ≤
      (2 * C * k) * Id + p₂ ^ 2 * Ih + (3 / 4 * k) * ID + (4 * κ2) * I2) :
    (h + δ * q) + c * k * (Id + δ * ID) ≤
      (h0 + δ * q0) + J0 + S * κ2 * J12 + A * (Ih + δ * Iq) := by
  have hbi : 0 < b⁻¹ := inv_pos.mpr hb
  have e2' := mul_le_mul_of_nonneg_left e2 hδ0.le
  have hX : 0 ≤ k * Id := mul_nonneg hk hId
  have hY : 0 ≤ δ * (k * ID) := mul_nonneg hδ0.le (mul_nonneg hk hID)
  have f1 := mul_le_mul_of_nonneg_right hδ2 hX
  have f2 := mul_le_mul_of_nonneg_right hc1 hX
  have f3 := mul_le_mul_of_nonneg_right hc2 hY
  have f4 : δ * (p₂ ^ 2 * Ih) ≤ 1 * (p₂ ^ 2 * Ih) :=
    mul_le_mul_of_nonneg_right hδ1 (mul_nonneg (sq_nonneg _) hIh)
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have f5 : 0 ≤ A * (δ * Iq) := mul_nonneg hA0 (mul_nonneg hδ0.le hIq)
  have f6 : δ * (κ2 * I2) ≤ 1 * (κ2 * I2) := mul_le_mul_of_nonneg_right hδ1 (mul_nonneg hκ2 hI2)
  have hS0 : 0 ≤ S * κ2 := by rw [hS]; positivity
  have f7 := mul_le_mul_of_nonneg_left hJ12 hS0
  have f8 : 0 ≤ b⁻¹ * (κ2 * I2) := mul_nonneg hbi.le (mul_nonneg hκ2 hI2)
  have f9 : 0 ≤ κ2 * I1 := mul_nonneg hκ2 hI1
  subst hA hS
  nlinarith [e1, e2', f1, f2, f3, f4, f5, f6, f7, f8, f9]

/-- Two-weight integral Gronwall closure. -/
theorem two_weight_closure_aux
    (T b_coer C_coer C_p1 C_p2 C_p3 : ℝ)
    (hT : 0 < T) (hb : 0 < b_coer) (hCcoer : 0 ≤ C_coer)
    (hCp1 : 0 ≤ C_p1) (hCp3 : 0 ≤ C_p3) :
    ∃ δ C_T κ_e : ℝ, 0 < δ ∧ 0 < C_T ∧ 0 < κ_e ∧
      ∀ (κ t : ℝ), 0 < κ → κ ≤ κ_e → 0 < t → t ≤ T →
        ∀ (eHM1 eQHvarpi dVM1 dVvarpi srcPR srcQR_VM srcQR_Vvarpi : ℝ → ℝ),
          ContinuousOn eHM1 (Set.Icc 0 t) →
          ContinuousOn eQHvarpi (Set.Icc 0 t) →
          (∀ τ ∈ Set.Icc 0 t,
            0 ≤ eHM1 τ ∧ 0 ≤ eQHvarpi τ ∧ 0 ≤ dVM1 τ ∧ 0 ≤ dVvarpi τ ∧
            0 ≤ srcPR τ ∧ 0 ≤ srcQR_VM τ ∧ 0 ≤ srcQR_Vvarpi τ) →
          IntegrableOn dVM1 (Set.Icc 0 t) →
          IntegrableOn dVvarpi (Set.Icc 0 t) →
          IntegrableOn srcPR (Set.Icc 0 t) →
          IntegrableOn srcQR_VM (Set.Icc 0 t) →
          IntegrableOn srcQR_Vvarpi (Set.Icc 0 t) →
          (∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
            (eHM1 τ₂ - eHM1 τ₁) + (2 * b_coer / κ ^ 2) * ∫ r in Set.Icc τ₁ τ₂, dVM1 r ≤
              ∫ r in Set.Icc τ₁ τ₂,
                ((C_p1 / κ) * (dVM1 r + Real.sqrt (dVM1 r * eHM1 r)) +
                  eHM1 r + srcPR r +
                  (b_coer / (2 * κ ^ 2)) * dVM1 r + (2 * κ ^ 2 / b_coer) * srcQR_VM r) ∧
            (eQHvarpi τ₂ - eQHvarpi τ₁) + (1 / κ ^ 2) * ∫ r in Set.Icc τ₁ τ₂, dVvarpi r ≤
              ∫ r in Set.Icc τ₁ τ₂,
                ((2 * C_coer / κ ^ 2) * dVM1 r +
                  (C_p2 / κ) * Real.sqrt (dVvarpi r * eHM1 r) +
                  (C_p3 / κ) * dVvarpi r +
                  (1 / (4 * κ ^ 2)) * dVvarpi r + 4 * κ ^ 2 * srcQR_Vvarpi r)) →
          (∀ τ ∈ Set.Icc 0 t,
            eHM1 τ + δ * eQHvarpi τ ≤
              C_T * ((eHM1 0 + δ * eQHvarpi 0) +
                (∫ r in Set.Icc 0 t, srcPR r) +
                κ ^ 2 * (∫ r in Set.Icc 0 t, (srcQR_VM r + srcQR_Vvarpi r)))) ∧
          (κ ^ 2)⁻¹ * (∫ r in Set.Icc 0 t, (dVM1 r + δ * dVvarpi r)) ≤
            C_T * ((eHM1 0 + δ * eQHvarpi 0) +
              (∫ r in Set.Icc 0 t, srcPR r) +
              κ ^ 2 * (∫ r in Set.Icc 0 t, (srcQR_VM r + srcQR_Vvarpi r))) := by
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min 1 (b_coer / (4 * (C_coer + 1))) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = C_p1 ^ 2 * b_coer⁻¹ + 1 + C_p2 ^ 2 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = min (b_coer / 2) (1 / 4) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = 2 * b_coer⁻¹ + 4 := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδ1 : δ ≤ 1 := by rw [hδ]; exact min_le_left _ _
  have hδ2 : δ * (2 * C_coer) ≤ b_coer / 2 := by
    have h1 : δ ≤ b_coer / (4 * (C_coer + 1)) := by rw [hδ]; exact min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hc0 : 0 < c := by rw [hc]; positivity
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  refine ⟨δ, (1 + S) * (Real.exp (A * T) + (1 + A * (T * Real.exp (A * T))) / c),
    min (b_coer / (4 * (C_p1 + 1))) (1 / (4 * (C_p3 + 1))), hδ0, by positivity, by positivity, ?_⟩
  intro κ t hκ hκe ht htT h q d D s0 s1 s2 hh hq hnn id iD i0 i1 i2 hineq
  have hκ1 : C_p1 * κ ≤ b_coer / 4 := by
    have h1 := hκe.trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have hκ3 : C_p3 * κ ≤ 1 / 4 := by
    have h1 := hκe.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have ih : IntegrableOn h (Set.Icc 0 t) := hh.integrableOn_compact isCompact_Icc
  have iq : IntegrableOn q (Set.Icc 0 t) := hq.integrableOn_compact isCompact_Icc
  have hk0 : 0 ≤ (κ ^ 2)⁻¹ := by positivity
  have hκ20 : 0 ≤ κ ^ 2 := by positivity
  have h0mem : (0 : ℝ) ∈ Set.Icc 0 t := ⟨le_rfl, ht.le⟩
  set J0 := ∫ r in Set.Icc 0 t, s0 r with hJ0
  set J12 := ∫ r in Set.Icc 0 t, (s1 r + s2 r) with hJ12
  have hJ0nn : 0 ≤ J0 := setIntegral_nonneg measurableSet_Icc fun r hr => (hnn r hr).2.2.2.2.1
  have hJ12nn : 0 ≤ J12 := setIntegral_nonneg measurableSet_Icc fun r hr =>
    add_nonneg (hnn r hr).2.2.2.2.2.1 (hnn r hr).2.2.2.2.2.2
  set K := (h 0 + δ * q 0) + J0 + S * κ ^ 2 * J12 with hK
  have hE0 : 0 ≤ h 0 + δ * q 0 :=
    add_nonneg (hnn 0 h0mem).1 (mul_nonneg hδ0.le (hnn 0 h0mem).2.1)
  have key : ∀ τ ∈ Set.Icc 0 t,
      (h τ + δ * q τ) + c * (κ ^ 2)⁻¹ * (∫ r in Set.Icc 0 τ, (d r + δ * D r)) ≤
        K + A * ∫ r in Set.Icc 0 τ, (h r + δ * q r) := by
    intro τ hτ
    have hsub : Set.Icc 0 τ ⊆ Set.Icc 0 t := Set.Icc_subset_Icc_right hτ.2
    have nn : ∀ r ∈ Set.Icc 0 τ, 0 ≤ h r ∧ 0 ≤ q r ∧ 0 ≤ d r ∧ 0 ≤ D r ∧
        0 ≤ s0 r ∧ 0 ≤ s1 r ∧ 0 ≤ s2 r := fun r hr => hnn r (hsub hr)
    have jh := ih.mono_set hsub
    have jq := iq.mono_set hsub
    have jd := id.mono_set hsub
    have jD := iD.mono_set hsub
    have j0 := i0.mono_set hsub
    have j1 := i1.mono_set hsub
    have j2 := i2.mono_set hsub
    have jdh := integrableOn_sqrt_mul measurableSet_Icc jd jh fun r hr => ⟨(nn r hr).2.2.1, (nn r hr).1⟩
    have jDh := integrableOn_sqrt_mul measurableSet_Icc jD jh fun r hr => ⟨(nn r hr).2.2.2.1, (nn r hr).1⟩
    obtain ⟨e1, e2⟩ := hineq 0 τ le_rfl hτ.1 hτ.2
    have b1 := e1.trans (setIntegral_mono_on
      (((((jd.add jdh).const_mul (C_p1 / κ)).add jh).add j0).add
        (jd.const_mul (b_coer / (2 * κ ^ 2))) |>.add (j1.const_mul (2 * κ ^ 2 / b_coer)))
      ((((jd.const_mul (b_coer * (κ ^ 2)⁻¹)).add (jh.const_mul (C_p1 ^ 2 * b_coer⁻¹ + 1))).add j0).add
        (j1.const_mul (2 * b_coer⁻¹ * κ ^ 2))) measurableSet_Icc
      fun r hr => rhs_HM_pointwise hb hκ hκ1 (nn r hr).2.2.1 (nn r hr).1)
    have b2 := e2.trans (setIntegral_mono_on
      ((((jd.const_mul (2 * C_coer / κ ^ 2)).add (jDh.const_mul (C_p2 / κ))).add
        (jD.const_mul (C_p3 / κ))).add (jD.const_mul (1 / (4 * κ ^ 2))) |>.add
          (j2.const_mul (4 * κ ^ 2)))
      ((((jd.const_mul (2 * C_coer * (κ ^ 2)⁻¹)).add (jh.const_mul (C_p2 ^ 2))).add
        (jD.const_mul (3 / 4 * (κ ^ 2)⁻¹))).add (j2.const_mul (4 * κ ^ 2))) measurableSet_Icc
      fun r hr => rhs_Hvarpi_pointwise hκ hκ3 (nn r hr).2.2.2.1 (nn r hr).1)
    rw [integral_add' (((jd.const_mul _).add (jh.const_mul _)).add j0) (j1.const_mul _),
      integral_add' ((jd.const_mul _).add (jh.const_mul _)) j0,
      integral_add' (jd.const_mul _) (jh.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul] at b1
    rw [integral_add' (((jd.const_mul _).add (jh.const_mul _)).add (jD.const_mul _)) (j2.const_mul _),
      integral_add' ((jd.const_mul _).add (jh.const_mul _)) (jD.const_mul _),
      integral_add' (jd.const_mul _) (jh.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul] at b2
    rw [integral_add jd (jD.const_mul _), integral_const_mul,
      integral_add jh (jq.const_mul _), integral_const_mul]
    have hI0J : (∫ r in Set.Icc 0 τ, s0 r) ≤ J0 :=
      setIntegral_mono_set i0 ((ae_restrict_mem measurableSet_Icc).mono fun r hr => (hnn r hr).2.2.2.2.1)
        hsub.eventuallyLE
    have hI12J : (∫ r in Set.Icc 0 τ, s1 r) + (∫ r in Set.Icc 0 τ, s2 r) ≤ J12 := by
      rw [← integral_add j1 j2]
      exact setIntegral_mono_set (i1.add i2) ((ae_restrict_mem measurableSet_Icc).mono fun r hr =>
        add_nonneg (hnn r hr).2.2.2.2.2.1 (hnn r hr).2.2.2.2.2.2) hsub.eventuallyLE
    rw [hK]
    refine two_weight_bookkeeping hδ0 hδ1 hδ2 (hc ▸ min_le_left _ _) (hc ▸ min_le_right _ _) hA hS hb hk0
      hκ20 ?_ ?_ ?_ ?_ ?_ ?_ hI0J hI12J ?_ ?_
    · exact setIntegral_nonneg measurableSet_Icc fun r hr => (nn r hr).2.2.1
    · exact setIntegral_nonneg measurableSet_Icc fun r hr => (nn r hr).2.2.2.1
    · exact setIntegral_nonneg measurableSet_Icc fun r hr => (nn r hr).1
    · exact setIntegral_nonneg measurableSet_Icc fun r hr => (nn r hr).2.1
    · exact setIntegral_nonneg measurableSet_Icc fun r hr => (nn r hr).2.2.2.2.2.1
    · exact setIntegral_nonneg measurableSet_Icc fun r hr => (nn r hr).2.2.2.2.2.2
    · rw [div_eq_mul_inv] at b1; exact b1
    · rw [one_div] at b2; exact b2
  have hdnn : ∀ τ ∈ Set.Icc 0 t, 0 ≤ ∫ r in Set.Icc 0 τ, (d r + δ * D r) := fun τ hτ =>
    setIntegral_nonneg measurableSet_Icc fun r hr =>
      have hr' : r ∈ Set.Icc 0 t := ⟨hr.1, hr.2.trans hτ.2⟩
      add_nonneg (hnn r hr').2.2.1 (mul_nonneg hδ0.le (hnn r hr').2.2.2.1)
  have hgron : ∀ τ ∈ Set.Icc 0 t, h τ + δ * q τ ≤ Real.exp (A * τ) * K :=
    integral_gronwall_Icc (E := fun r => h r + δ * q r) ht.le hA0
      (hh.add (continuousOn_const.mul hq)) fun τ hτ => by
        have h1 := key τ hτ
        have h2 := mul_nonneg (mul_nonneg hc0.le hk0) (hdnn τ hτ)
        linarith
  have hKnn : 0 ≤ K := by rw [hK]; positivity
  have hexpT : ∀ τ ∈ Set.Icc 0 t, h τ + δ * q τ ≤ Real.exp (A * T) * K := fun τ hτ =>
    (hgron τ hτ).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hτ.2.trans htT) hA0)) hKnn)
  set X := (h 0 + δ * q 0) + J0 + κ ^ 2 * J12 with hX
  have hKX : K ≤ (1 + S) * X := by
    rw [hK, hX]
    have h1 : 0 ≤ S * (h 0 + δ * q 0) := mul_nonneg hS0 hE0
    have h2 : 0 ≤ S * J0 := mul_nonneg hS0 hJ0nn
    have h3 : 0 ≤ κ ^ 2 * J12 := mul_nonneg hκ20 hJ12nn
    linarith
  have hXnn : 0 ≤ X := by rw [hX]; positivity
  have hexp0 := Real.exp_pos (A * T)
  have hc' : 0 ≤ (1 + A * (T * Real.exp (A * T))) / c := by positivity
  refine ⟨fun τ hτ => ?_, ?_⟩
  · calc h τ + δ * q τ ≤ Real.exp (A * T) * K := hexpT τ hτ
      _ ≤ Real.exp (A * T) * ((1 + S) * X) := mul_le_mul_of_nonneg_left hKX hexp0.le
      _ ≤ (1 + S) * (Real.exp (A * T) + (1 + A * (T * Real.exp (A * T))) / c) * X := by
        have : 0 ≤ (1 + S) * ((1 + A * (T * Real.exp (A * T))) / c) * X := by positivity
        linarith
  · have htmem : t ∈ Set.Icc 0 t := ⟨ht.le, le_rfl⟩
    have h1 := key t htmem
    have hEt : 0 ≤ h t + δ * q t := add_nonneg (hnn t htmem).1 (mul_nonneg hδ0.le (hnn t htmem).2.1)
    have hInt : (∫ r in Set.Icc 0 t, (h r + δ * q r)) ≤ T * (Real.exp (A * T) * K) := by
      have h2 : (∫ r in Set.Icc 0 t, (h r + δ * q r)) ≤ ∫ _ in Set.Icc 0 t, Real.exp (A * T) * K :=
        setIntegral_mono_on (ih.add (iq.const_mul δ)) (integrableOn_const (by simp)) measurableSet_Icc hexpT
      rw [setIntegral_const, Real.volume_real_Icc_of_le ht.le, sub_zero, smul_eq_mul] at h2
      exact h2.trans (mul_le_mul_of_nonneg_right htT (by positivity))
    have h3 : c * ((κ ^ 2)⁻¹ * ∫ r in Set.Icc 0 t, (d r + δ * D r)) ≤
        (1 + A * (T * Real.exp (A * T))) * K := by
      have h4 := mul_le_mul_of_nonneg_left hInt hA0
      linarith
    have h5 : (κ ^ 2)⁻¹ * (∫ r in Set.Icc 0 t, (d r + δ * D r)) ≤
        (1 + A * (T * Real.exp (A * T))) / c * K := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc0]; linarith
    calc (κ ^ 2)⁻¹ * (∫ r in Set.Icc 0 t, (d r + δ * D r))
        ≤ (1 + A * (T * Real.exp (A * T))) / c * K := h5
      _ ≤ (1 + A * (T * Real.exp (A * T))) / c * ((1 + S) * X) := mul_le_mul_of_nonneg_left hKX hc'
      _ ≤ (1 + S) * (Real.exp (A * T) + (1 + A * (T * Real.exp (A * T))) / c) * X := by
        have : 0 ≤ (1 + S) * Real.exp (A * T) * X := by positivity
        linarith

end HardSphereFluctuations.Lemma62.H2
