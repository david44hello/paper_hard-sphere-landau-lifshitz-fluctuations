-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.AdjointCompletedTools
import Mathlib.Tactic

@[expose] public section

/-!
The weak equations in `(V_M^1, H_M^1)` and `(V_ϖ, H_ϖ)` extend by density from the regular data to the whole
space of energy data.
-/

namespace HardSphereFluctuations.Lemma62.CompletedTools

open scoped BigOperators ENNReal Topology
open MeasureTheory Set Filter
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Spaces
open HardSphereFluctuations.Lemma62.Operators HardSphereFluctuations.Lemma62.EnergySpaces

lemma dualPairVvarpi_le (ξ : VvarpiDual) (v : Vvarpi) :
    |dualPairVvarpi ξ v| ≤ ‖ξ‖ * ‖v‖ :=
  dualPairHW_le halfMaxwellian continuous_halfMaxwellian halfMaxwellian_pos ξ v

lemma dualPairVM1_le (ξ : VMDual1) (v : VM1) :
    |dualPairVM1 ξ v| ≤ 4 * ‖ξ‖ * ‖v‖ := by
  unfold dualPairVM1
  simp only [_root_.add_apply, _root_.sum_apply, ContinuousLinearMap.bilinearComp_apply]
  have h0 : |dualPairHW unitMaxwellian continuous_unitMaxwellian unitMaxwellian_pos
      (c0 continuous_unitMaxwellian_div_freq ξ) (c0 continuous_freq_mul_unitMaxwellian v)| ≤
      ‖ξ‖ * ‖v‖ :=
    (dualPairHW_le unitMaxwellian continuous_unitMaxwellian unitMaxwellian_pos _ _).trans
      (mul_le_mul (c0_norm_le _ ξ) (c0_norm_le _ v) (norm_nonneg _) (norm_nonneg _))
  have hj : ∀ j : Fin 3, |dualPairHW unitMaxwellian continuous_unitMaxwellian unitMaxwellian_pos
      (cG continuous_unitMaxwellian_div_freq j ξ) (cG continuous_freq_mul_unitMaxwellian j v)| ≤
      ‖ξ‖ * ‖v‖ := fun j =>
    (dualPairHW_le unitMaxwellian continuous_unitMaxwellian unitMaxwellian_pos _ _).trans
      (mul_le_mul (cG_norm_le _ j ξ) (cG_norm_le _ j v) (norm_nonneg _) (norm_nonneg _))
  have hsum : |∑ j : Fin 3, dualPairHW unitMaxwellian continuous_unitMaxwellian unitMaxwellian_pos
      (cG continuous_unitMaxwellian_div_freq j ξ) (cG continuous_freq_mul_unitMaxwellian j v)| ≤
      3 * (‖ξ‖ * ‖v‖) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hle := Finset.sum_le_sum (s := Finset.univ) fun (j : Fin 3) _ => hj j
    simpa using hle
  have htri := abs_add_le
    (dualPairHW unitMaxwellian continuous_unitMaxwellian unitMaxwellian_pos
      (c0 continuous_unitMaxwellian_div_freq ξ) (c0 continuous_freq_mul_unitMaxwellian v))
    (∑ j : Fin 3, dualPairHW unitMaxwellian continuous_unitMaxwellian unitMaxwellian_pos
      (cG continuous_unitMaxwellian_div_freq j ξ) (cG continuous_freq_mul_unitMaxwellian j v))
  linarith

lemma l1_le_sqrt_mul_lp2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t τ₁ τ₂ : ℝ} (h1 : 0 ≤ τ₁) (h12 : τ₁ ≤ τ₂) (h2 : τ₂ ≤ t)
    (f : Lp E 2 (volume.restrict (Set.Icc (0 : ℝ) t))) :
    ∫ r in Set.Icc τ₁ τ₂, ‖(f : ℝ → E) r‖ ≤ Real.sqrt t * ‖f‖ := by
  have hsub : Set.Icc τ₁ τ₂ ⊆ Set.Icc (0 : ℝ) t := Set.Icc_subset_Icc h1 h2
  have hμ : volume.restrict (Set.Icc τ₁ τ₂) ≤ volume.restrict (Set.Icc (0 : ℝ) t) :=
    Measure.restrict_mono hsub le_rfl
  have hf2 : MemLp (f : ℝ → E) 2 (volume.restrict (Set.Icc τ₁ τ₂)) :=
    (Lp.memLp f).mono_measure hμ
  have h1int : IntegrableOn (fun r => ‖(f : ℝ → E) r‖) (Set.Icc τ₁ τ₂) volume :=
    (hf2.integrable one_le_two).norm
  have h2int : IntegrableOn (fun r => ‖(f : ℝ → E) r‖ ^ 2) (Set.Icc τ₁ τ₂) volume :=
    hf2.norm.integrable_sq
  have hC : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Icc τ₁ τ₂) volume :=
    integrableOn_const (by simp)
  set I₁ : ℝ := ∫ r in Set.Icc τ₁ τ₂, ‖(f : ℝ → E) r‖
  set I₂ : ℝ := ∫ r in Set.Icc τ₁ τ₂, ‖(f : ℝ → E) r‖ ^ 2
  set L : ℝ := ∫ _r in Set.Icc τ₁ τ₂, (1 : ℝ)
  have hL_eq : L = τ₂ - τ₁ := by
    simp only [L, setIntegral_const, Measure.real, Real.volume_Icc, smul_eq_mul, mul_one,
      ENNReal.toReal_ofReal (sub_nonneg.mpr h12)]
  have hCS : I₁ ^ 2 ≤ L * I₂ := by
    by_cases hL0 : L = 0
    · have heq : τ₁ = τ₂ := by linarith
      subst heq
      have hI10 : I₁ = 0 := by simp [I₁]
      rw [hI10, zero_pow two_ne_zero]
      exact mul_nonneg (integral_nonneg fun _ => zero_le_one) (integral_nonneg fun _ => sq_nonneg _)
    · have hLpos : 0 < L := lt_of_le_of_ne (by linarith) (Ne.symm hL0)
      set c : ℝ := I₁ / L
      have hnn : 0 ≤ ∫ r in Set.Icc τ₁ τ₂, (c - ‖(f : ℝ → E) r‖) ^ 2 :=
        integral_nonneg fun _ => sq_nonneg _
      have h1i : IntegrableOn (fun _ : ℝ => c ^ 2 * (1 : ℝ)) (Set.Icc τ₁ τ₂) volume :=
        hC.const_mul (c ^ 2)
      have h2i : IntegrableOn (fun r => 2 * c * ‖(f : ℝ → E) r‖) (Set.Icc τ₁ τ₂) volume :=
        h1int.const_mul (2 * c)
      have h12i : IntegrableOn (fun r => c ^ 2 * (1 : ℝ) - 2 * c * ‖(f : ℝ → E) r‖)
          (Set.Icc τ₁ τ₂) volume := h1i.sub h2i
      have hexp : (∫ r in Set.Icc τ₁ τ₂, (c - ‖(f : ℝ → E) r‖) ^ 2) =
          c ^ 2 * L - 2 * c * I₁ + I₂ := by
        have hfeq : (fun r => (c - ‖(f : ℝ → E) r‖) ^ 2) =
            fun r => (c ^ 2 * (1 : ℝ) - 2 * c * ‖(f : ℝ → E) r‖) + ‖(f : ℝ → E) r‖ ^ 2 := by
          funext r; ring
        rw [hfeq, integral_add h12i h2int, integral_sub h1i h2i,
          integral_const_mul, integral_const_mul]
      rw [hexp] at hnn
      have hmul := mul_nonneg hLpos.le hnn
      have hsimp : L * (c ^ 2 * L - 2 * c * I₁ + I₂) = L * I₂ - I₁ ^ 2 := by
        dsimp only [c]; field_simp [hLpos.ne']; ring
      linarith
  have hnorm2 : I₂ ≤ ‖f‖ ^ 2 := by
    have hfull : ∫ r in Set.Icc (0 : ℝ) t, ‖(f : ℝ → E) r‖ ^ 2 = ‖f‖ ^ 2 := by
      have h0 : 0 ≤ ∫ r in Set.Icc (0 : ℝ) t, ‖(f : ℝ → E) r‖ ^ 2 :=
        integral_nonneg fun _ => sq_nonneg _
      rw [Lp.norm_def, (Lp.memLp f).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
      simp only [ENNReal.toReal_ofNat, Real.rpow_two]
      rw [ENNReal.toReal_ofReal (Real.rpow_nonneg h0 _), ← one_div, ← Real.sqrt_eq_rpow,
        Real.sq_sqrt h0]
    rw [← hfull]
    exact setIntegral_mono_set (Lp.memLp f).norm.integrable_sq
      (ae_of_all _ fun _ => sq_nonneg _) hsub.eventuallyLE
  have hsq : I₁ ^ 2 ≤ (Real.sqrt t * ‖f‖) ^ 2 := by
    have ht0 : 0 ≤ t := by linarith
    have hLt : L ≤ t := by linarith
    rw [mul_pow, Real.sq_sqrt ht0]
    exact hCS.trans (mul_le_mul hLt hnorm2 (integral_nonneg fun _ => sq_nonneg _) ht0)
  have hnn1 : 0 ≤ I₁ := integral_nonneg fun _ => norm_nonneg _
  have hnn2 : 0 ≤ Real.sqrt t * ‖f‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  nlinarith

/-- A map with a Lipschitz bound that vanishes on a dense subspace `S ⊆ D` vanishes on `D`. -/
theorem dense_zero_of_sub_and_bound
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (S : Submodule ℝ D) (hDense : Dense (S : Set D))
    (Φ : D → ℝ) (hSub : ∀ x y : D, Φ x - Φ y = Φ (x - y))
    (C : ℝ) (hBd : ∀ z : D, |Φ z| ≤ C * ‖z‖)
    (hOnS : ∀ d ∈ S, Φ d = 0) :
    ∀ d : D, Φ d = 0 := by
  have hCont : Continuous Φ := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε / (max C 0 + 1), by positivity, fun y hy => ?_⟩
    rw [Real.dist_eq, hSub]
    rw [dist_eq_norm] at hy
    calc |Φ (y - x)| ≤ C * ‖y - x‖ := hBd (y - x)
      _ ≤ (max C 0 + 1) * ‖y - x‖ := by gcongr; linarith [le_max_left C 0]
      _ < (max C 0 + 1) * (ε / (max C 0 + 1)) := mul_lt_mul_of_pos_left hy (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have hClosed : IsClosed {d : D | Φ d = 0} := isClosed_eq hCont continuous_const
  intro d
  have hAll : Set.univ ⊆ {d : D | Φ d = 0} := by
    rw [← hDense.closure_eq]
    exact closure_minimal (fun x hx => hOnS x hx) hClosed
  exact hAll (Set.mem_univ d)

/-- Density extension of an identity with five terms: if `f₁, …, f₅ : D → ℝ` are subtractive and bounded by
`C_i * ‖z‖`, and `f₁ d - f₂ d + f₃ d = f₄ d + f₅ d` on a dense `S ⊆ D`, then the equality holds on `D`. -/
theorem completed_weak_five_of_dense
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (S : Submodule ℝ D) (hDense : Dense (S : Set D))
    (f₁ f₂ f₃ f₄ f₅ : D → ℝ)
    (h1 : (∀ x y, f₁ x - f₁ y = f₁ (x - y)) ∧ ∃ C, ∀ z, |f₁ z| ≤ C * ‖z‖)
    (h2 : (∀ x y, f₂ x - f₂ y = f₂ (x - y)) ∧ ∃ C, ∀ z, |f₂ z| ≤ C * ‖z‖)
    (h3 : (∀ x y, f₃ x - f₃ y = f₃ (x - y)) ∧ ∃ C, ∀ z, |f₃ z| ≤ C * ‖z‖)
    (h4 : (∀ x y, f₄ x - f₄ y = f₄ (x - y)) ∧ ∃ C, ∀ z, |f₄ z| ≤ C * ‖z‖)
    (h5 : (∀ x y, f₅ x - f₅ y = f₅ (x - y)) ∧ ∃ C, ∀ z, |f₅ z| ≤ C * ‖z‖)
    (hOnS : ∀ d ∈ S, f₁ d - f₂ d + f₃ d = f₄ d + f₅ d) :
    ∀ d : D, f₁ d - f₂ d + f₃ d = f₄ d + f₅ d := by
  obtain ⟨h1s, C₁, h1b⟩ := h1
  obtain ⟨h2s, C₂, h2b⟩ := h2
  obtain ⟨h3s, C₃, h3b⟩ := h3
  obtain ⟨h4s, C₄, h4b⟩ := h4
  obtain ⟨h5s, C₅, h5b⟩ := h5
  have hΦ := dense_zero_of_sub_and_bound S hDense
    (fun d => (f₁ d - f₂ d + f₃ d) - (f₄ d + f₅ d))
    (fun x y => by linarith [h1s x y, h2s x y, h3s x y, h4s x y, h5s x y])
    (C₁ + C₂ + C₃ + C₄ + C₅)
    (fun z => by
      have t1 := abs_sub (f₁ z - f₂ z + f₃ z) (f₄ z + f₅ z)
      have t2 := abs_add_le (f₁ z - f₂ z) (f₃ z)
      have t3 := abs_sub (f₁ z) (f₂ z)
      have t4 := abs_add_le (f₄ z) (f₅ z)
      linarith [h1b z, h2b z, h3b z, h4b z, h5b z])
    (fun d hd => sub_eq_zero.mpr (hOnS d hd))
  exact fun d => sub_eq_zero.mp (hΦ d)

/-- Subtractivity and a Lipschitz bound for `d ↦ ∫ r in Icc τ₁ τ₂, g r ((F d) r)` where
`F : D →L[ℝ] Lp E 2 (volume.restrict (Icc 0 t))` and `g r` is pointwise subtractive and bounded. -/
lemma lp_integral_sub_and_bound
    {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t τ₁ τ₂ K : ℝ} (h1 : 0 ≤ τ₁) (h12 : τ₁ ≤ τ₂) (h2 : τ₂ ≤ t) (hK : 0 ≤ K)
    (F : D →L[ℝ] Lp E 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    (g : ℝ → E → ℝ)
    (hgSub : ∀ r u v, g r u - g r v = g r (u - v))
    (hgBd : ∀ r v, |g r v| ≤ K * ‖v‖)
    (hInt : ∀ d : D, IntegrableOn (fun r => g r ((F d : ℝ → E) r)) (Set.Icc τ₁ τ₂) volume) :
    (∀ x y : D,
      (∫ r in Set.Icc τ₁ τ₂, g r ((F x : ℝ → E) r)) -
        (∫ r in Set.Icc τ₁ τ₂, g r ((F y : ℝ → E) r)) =
        ∫ r in Set.Icc τ₁ τ₂, g r ((F (x - y) : ℝ → E) r)) ∧
    ∃ C : ℝ, ∀ z : D, |∫ r in Set.Icc τ₁ τ₂, g r ((F z : ℝ → E) r)| ≤ C * ‖z‖ := by
  have hsub : Set.Icc τ₁ τ₂ ⊆ Set.Icc (0 : ℝ) t := Set.Icc_subset_Icc h1 h2
  obtain ⟨CF, _, hCF⟩ := F.bound
  refine ⟨fun x y => ?_, K * Real.sqrt t * CF, fun z => ?_⟩
  · rw [← integral_sub (hInt x) (hInt y)]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (Lp.coeFn_sub (F x) (F y))] with r hr
    rw [map_sub, hr, Pi.sub_apply, hgSub]
  · have hint : IntegrableOn (fun r => K * ‖(F z : ℝ → E) r‖) (Set.Icc τ₁ τ₂) volume :=
      (((Lp.memLp (F z)).mono_measure (Measure.restrict_mono hsub le_rfl)).integrable
        one_le_two).norm.const_mul K
    calc |∫ r in Set.Icc τ₁ τ₂, g r ((F z : ℝ → E) r)|
        ≤ ∫ r in Set.Icc τ₁ τ₂, K * ‖(F z : ℝ → E) r‖ := by
          rw [← Real.norm_eq_abs]
          refine norm_integral_le_of_norm_le hint (ae_of_all _ fun r => ?_)
          rw [Real.norm_eq_abs]; exact hgBd r _
      _ = K * ∫ r in Set.Icc τ₁ τ₂, ‖(F z : ℝ → E) r‖ := integral_const_mul K _
      _ ≤ K * (Real.sqrt t * ‖F z‖) := mul_le_mul_of_nonneg_left (l1_le_sqrt_mul_lp2 h1 h12 h2 (F z)) hK
      _ ≤ K * (Real.sqrt t * (CF * ‖z‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hCF z) (Real.sqrt_nonneg _)) hK
      _ = K * Real.sqrt t * CF * ‖z‖ := by ring

/-- Subtractivity and a Lipschitz bound for a boundary inner product `d ↦ inner ℝ (L (H d p)) v`. -/
lemma bcf_inner_sub_and_bound
    {D H : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {t : ℝ} (H_of : D →L[ℝ] BoundedContinuousFunction (Set.Icc (0 : ℝ) t) H)
    (p : Set.Icc (0 : ℝ) t) (L : H →L[ℝ] H) (hL : ∀ u, ‖L u‖ = ‖u‖) (v : H) :
    (∀ x y : D, inner ℝ (L (H_of x p)) v - inner ℝ (L (H_of y p)) v =
      inner ℝ (L (H_of (x - y) p)) v) ∧
    ∃ C : ℝ, ∀ z : D, |inner ℝ (L (H_of z p)) v| ≤ C * ‖z‖ := by
  obtain ⟨CH, _, hCH⟩ := H_of.bound
  refine ⟨fun x y => ?_, ‖v‖ * CH, fun z => ?_⟩
  · rw [← inner_sub_left, ← map_sub]; congr 2; rw [map_sub]; rfl
  · calc |inner ℝ (L (H_of z p)) v|
        ≤ ‖L (H_of z p)‖ * ‖v‖ := abs_real_inner_le_norm _ _
      _ = ‖H_of z p‖ * ‖v‖ := by rw [hL]
      _ ≤ ‖H_of z‖ * ‖v‖ := mul_le_mul_of_nonneg_right (BoundedContinuousFunction.norm_coe_le_norm _ _) (norm_nonneg _)
      _ ≤ (CH * ‖z‖) * ‖v‖ := mul_le_mul_of_nonneg_right (hCH z) (norm_nonneg _)
      _ = ‖v‖ * CH * ‖z‖ := by ring

/-- Subtractivity and a Lipschitz bound for `d ↦ ∫ r in Icc τ₁ τ₂, g r (H_of d (clampT t r))`. -/
lemma bcf_integral_sub_and_bound
    {D H : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {t τ₁ τ₂ K : ℝ} (ht : 0 < t) (h1 : 0 ≤ τ₁) (h12 : τ₁ ≤ τ₂) (h2 : τ₂ ≤ t) (hK : 0 ≤ K)
    (H_of : D →L[ℝ] BoundedContinuousFunction (Set.Icc (0 : ℝ) t) H)
    (g : ℝ → H → ℝ)
    (hgSub : ∀ r u v, g r u - g r v = g r (u - v))
    (hgBd : ∀ r v, |g r v| ≤ K * ‖v‖)
    (hInt : ∀ d : D, IntegrableOn (fun r => g r (H_of d ⟨clampT t r, clampT_mem ht r⟩))
      (Set.Icc τ₁ τ₂) volume) :
    (∀ x y : D,
      (∫ r in Set.Icc τ₁ τ₂, g r (H_of x ⟨clampT t r, clampT_mem ht r⟩)) -
        (∫ r in Set.Icc τ₁ τ₂, g r (H_of y ⟨clampT t r, clampT_mem ht r⟩)) =
        ∫ r in Set.Icc τ₁ τ₂, g r (H_of (x - y) ⟨clampT t r, clampT_mem ht r⟩)) ∧
    ∃ C : ℝ, ∀ z : D, |∫ r in Set.Icc τ₁ τ₂, g r (H_of z ⟨clampT t r, clampT_mem ht r⟩)| ≤ C * ‖z‖ := by
  obtain ⟨CH, hCH0, hCH⟩ := H_of.bound
  refine ⟨fun x y => ?_, K * t * CH, fun z => ?_⟩
  · rw [← integral_sub (hInt x) (hInt y)]
    refine setIntegral_congr_fun measurableSet_Icc fun r _ => ?_
    have hhm : H_of (x - y) ⟨clampT t r, clampT_mem ht r⟩ =
        H_of x ⟨clampT t r, clampT_mem ht r⟩ - H_of y ⟨clampT t r, clampT_mem ht r⟩ := by
      rw [map_sub]; rfl
    rw [hhm, hgSub]
  · have hlen : (volume (Set.Icc τ₁ τ₂)).toReal ≤ t := by
      rw [Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr h12)]; linarith
    have hconst : IntegrableOn (fun _ : ℝ => K * (CH * ‖z‖)) (Set.Icc τ₁ τ₂) volume :=
      integrableOn_const (by simp)
    have ha : 0 ≤ K * (CH * ‖z‖) := mul_nonneg hK (mul_nonneg hCH0.le (norm_nonneg z))
    calc |∫ r in Set.Icc τ₁ τ₂, g r (H_of z ⟨clampT t r, clampT_mem ht r⟩)|
        ≤ ∫ _r in Set.Icc τ₁ τ₂, K * (CH * ‖z‖) := by
          rw [← Real.norm_eq_abs]
          refine norm_integral_le_of_norm_le hconst (ae_of_all _ fun r => ?_)
          rw [Real.norm_eq_abs]
          exact (hgBd r _).trans (mul_le_mul_of_nonneg_left
            ((BoundedContinuousFunction.norm_coe_le_norm _ _).trans (hCH z)) hK)
      _ = (volume (Set.Icc τ₁ τ₂)).toReal * (K * (CH * ‖z‖)) := by
          rw [setIntegral_const, Measure.real, smul_eq_mul]
      _ ≤ t * (K * (CH * ‖z‖)) := mul_le_mul_of_nonneg_right hlen ha
      _ = K * t * CH * ‖z‖ := by ring

private lemma form0_M_bd_pt {G κ : ℝ} (hκ : 0 < κ) {g : Vec3 → Vec3 → ℝ}
    (hg : GB G g) (hgj : ∀ j, GB G (gradX g j)) (r : ℝ) (v w : VM1) :
    |form0 collW_M κ hg hgj v (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w)| ≤
      (((κ ^ 2)⁻¹ * (4 * CL) + κ⁻¹ * (7 * (Cb * G))) * ‖w‖) * ‖v‖ := by
  have hf := form0_le collW_M κ hg hgj hκ v (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w)
  rw [sh1L_norm] at hf
  calc _ ≤ ((κ ^ 2)⁻¹ * (4 * CL) + κ⁻¹ * (7 * (Cb * G))) * (‖v‖ * ‖w‖) := hf
    _ = (((κ ^ 2)⁻¹ * (4 * CL) + κ⁻¹ * (7 * (Cb * G))) * ‖w‖) * ‖v‖ := by ring

private lemma inner_M_bd_pt (κ r : ℝ) (v : HM1) (w : VM1) :
    |inner ℝ v (sh1L continuous_unitMaxwellian (-r / κ) (ι_M w))| ≤ ‖ι_M w‖ * ‖v‖ := by
  have := abs_real_inner_le_norm v (sh1L continuous_unitMaxwellian (-r / κ) (ι_M w))
  rw [sh1L_norm, mul_comm] at this
  exact this

private lemma dualPair_M_bd_pt {κ : ℝ} (hκ : 0 < κ) (r : ℝ) (v : VMDual1) (w : VM1) :
    |κ⁻¹ * dualPairVM1 v (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w)| ≤
      (4 * κ⁻¹ * ‖w‖) * ‖v‖ := by
  rw [abs_mul, abs_of_pos (inv_pos.mpr hκ)]
  have h1 := dualPairVM1_le v (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w)
  rw [sh1L_norm] at h1
  calc κ⁻¹ * |dualPairVM1 v (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w)|
      ≤ κ⁻¹ * (4 * ‖v‖ * ‖w‖) := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hκ).le
    _ = (4 * κ⁻¹ * ‖w‖) * ‖v‖ := by ring

private lemma form2_q_bd_pt {G κ : ℝ} (hκ : 0 < κ) {g : Vec3 → Vec3 → ℝ}
    (hg : GB G g) (r : ℝ) (v w : Vvarpi) :
    |form2 κ hg v (shL continuous_freq_mul_halfMaxwellian (-r / κ) w)| ≤
      (((κ ^ 2)⁻¹ * CL + κ⁻¹ * (Cb * G * Cs)) * ‖w‖) * ‖v‖ := by
  have hf := form2_le hκ hg v (shL continuous_freq_mul_halfMaxwellian (-r / κ) w)
  rw [shL_norm] at hf
  calc _ ≤ ((κ ^ 2)⁻¹ * CL + κ⁻¹ * (Cb * G * Cs)) * (‖v‖ * ‖w‖) := hf
    _ = (((κ ^ 2)⁻¹ * CL + κ⁻¹ * (Cb * G * Cs)) * ‖w‖) * ‖v‖ := by ring

private lemma comm_q_bd_pt {κ δ : ℝ} (hκ : 0 < κ) (r : ℝ) (v : HM1) (w : Vvarpi) :
    |Real.sqrt δ * (κ⁻¹ * inner ℝ (commL v) (shL continuous_halfMaxwellian (-r / κ) (ι0_varpi w)))| ≤
      (Real.sqrt δ * κ⁻¹ * ‖commL‖ * ‖ι0_varpi w‖) * ‖v‖ := by
  rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg δ), abs_of_pos (inv_pos.mpr hκ)]
  have hi := abs_real_inner_le_norm (commL v) (shL continuous_halfMaxwellian (-r / κ) (ι0_varpi w))
  rw [shL_norm] at hi
  have hc := commL.le_opNorm v
  calc Real.sqrt δ * (κ⁻¹ * |inner ℝ (commL v) (shL continuous_halfMaxwellian (-r / κ) (ι0_varpi w))|)
      ≤ Real.sqrt δ * (κ⁻¹ * (‖commL‖ * ‖v‖ * ‖ι0_varpi w‖)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (hi.trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))) (inv_pos.mpr hκ).le)
          (Real.sqrt_nonneg δ)
    _ = (Real.sqrt δ * κ⁻¹ * ‖commL‖ * ‖ι0_varpi w‖) * ‖v‖ := by ring

private lemma dualPair_q_bd_pt {κ δ : ℝ} (hκ : 0 < κ) (r : ℝ) (v : VvarpiDual) (w : Vvarpi) :
    |Real.sqrt δ * (κ⁻¹ * dualPairVvarpi v (shL continuous_freq_mul_halfMaxwellian (-r / κ) w))| ≤
      (Real.sqrt δ * κ⁻¹ * ‖w‖) * ‖v‖ := by
  rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg δ), abs_of_pos (inv_pos.mpr hκ)]
  have h1 := dualPairVvarpi_le v (shL continuous_freq_mul_halfMaxwellian (-r / κ) w)
  rw [shL_norm] at h1
  calc Real.sqrt δ * (κ⁻¹ * |dualPairVvarpi v (shL continuous_freq_mul_halfMaxwellian (-r / κ) w)|)
      ≤ Real.sqrt δ * (κ⁻¹ * (‖v‖ * ‖w‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hκ).le)
          (Real.sqrt_nonneg δ)
    _ = (Real.sqrt δ * κ⁻¹ * ‖w‖) * ‖v‖ := by ring

private lemma completed_weak_M_term_A
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {G κ t : ℝ} (hκ : 0 < κ) {g : ℝ → Vec3 → Vec3 → ℝ}
    (hG0 : ∀ τ, GB G (g (clampT t (t - τ))))
    (hGj : ∀ τ j, GB G (gradX (g (clampT t (t - τ))) j))
    (dM_of : D →L[ℝ] Lp VM1 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    (w : VM1) (τ₁ τ₂ : ℝ) (h1 : 0 ≤ τ₁) (h12 : τ₁ ≤ τ₂) (h2 : τ₂ ≤ t)
    (hIntA : ∀ d : D, IntegrableOn (fun r =>
      form0 collW_M κ (hG0 r) (hGj r) ((dM_of d : ℝ → VM1) r)
        (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w)) (Set.Icc τ₁ τ₂) volume) :
    (∀ x y : D,
      (∫ r in Set.Icc τ₁ τ₂, form0 collW_M κ (hG0 r) (hGj r) ((dM_of x : ℝ → VM1) r)
          (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w)) -
        (∫ r in Set.Icc τ₁ τ₂, form0 collW_M κ (hG0 r) (hGj r) ((dM_of y : ℝ → VM1) r)
          (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w)) =
        ∫ r in Set.Icc τ₁ τ₂, form0 collW_M κ (hG0 r) (hGj r) ((dM_of (x - y) : ℝ → VM1) r)
          (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w)) ∧
    ∃ C : ℝ, ∀ z : D,
      |∫ r in Set.Icc τ₁ τ₂, form0 collW_M κ (hG0 r) (hGj r) ((dM_of z : ℝ → VM1) r)
        (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w)| ≤ C * ‖z‖ := by
  have hMf : 0 ≤ ((κ ^ 2)⁻¹ * (4 * CL) + κ⁻¹ * (7 * (Cb * G))) * ‖w‖ := by
    have := (hG0 0).nn; have := CL_nn; have := Cb_nn; positivity
  exact @lp_integral_sub_and_bound D ↥VM1 _ _ _ _ t τ₁ τ₂ _ h1 h12 h2 hMf dM_of
    (fun r v => form0 collW_M κ (hG0 r) (hGj r) v (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w))
    (fun r u v => by rw [map_sub, sub_apply])
    (fun r v => form0_M_bd_pt hκ (hG0 r) (hGj r) r v w)
    hIntA

private lemma completed_weak_M_term_QRM
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {κ t : ℝ} (hκ : 0 < κ)
    (dQRM_of : D →L[ℝ] Lp VMDual1 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    (w : VM1) (τ₁ τ₂ : ℝ) (h1 : 0 ≤ τ₁) (h12 : τ₁ ≤ τ₂) (h2 : τ₂ ≤ t)
    (hIntQRM : ∀ d : D, IntegrableOn (fun r =>
      κ⁻¹ * dualPairVM1 ((dQRM_of d : ℝ → VMDual1) r)
        (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w)) (Set.Icc τ₁ τ₂) volume) :
    (∀ x y : D,
      (∫ r in Set.Icc τ₁ τ₂, κ⁻¹ * dualPairVM1 ((dQRM_of x : ℝ → VMDual1) r)
          (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w)) -
        (∫ r in Set.Icc τ₁ τ₂, κ⁻¹ * dualPairVM1 ((dQRM_of y : ℝ → VMDual1) r)
          (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w)) =
        ∫ r in Set.Icc τ₁ τ₂, κ⁻¹ * dualPairVM1 ((dQRM_of (x - y) : ℝ → VMDual1) r)
          (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w)) ∧
    ∃ C : ℝ, ∀ z : D,
      |∫ r in Set.Icc τ₁ τ₂, κ⁻¹ * dualPairVM1 ((dQRM_of z : ℝ → VMDual1) r)
        (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w)| ≤ C * ‖z‖ :=
  @lp_integral_sub_and_bound D ↥VMDual1 _ _ _ _ t τ₁ τ₂ (4 * κ⁻¹ * ‖w‖) h1 h12 h2
    (by positivity) dQRM_of
    (fun r v => κ⁻¹ * dualPairVM1 v (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w))
    (fun r u v => by rw [map_sub, sub_apply]; ring)
    (fun r v => dualPair_M_bd_pt hκ r v w)
    hIntQRM

private lemma completed_weak_M_term_B
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (κ : ℝ) {t : ℝ} (hM_of : D →L[ℝ] BoundedContinuousFunction (Set.Icc (0 : ℝ) t) HM1)
    (C_hM : ℝ) (hChM : ∀ z : D, ‖hM_of z‖ ≤ C_hM * ‖z‖)
    (w : VM1) (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) t) :
    (∀ x y : D,
      inner ℝ (sh1L continuous_unitMaxwellian (τ / κ) (hM_of x ⟨τ, hτ⟩)) (ι_M w) -
        inner ℝ (sh1L continuous_unitMaxwellian (τ / κ) (hM_of y ⟨τ, hτ⟩)) (ι_M w) =
        inner ℝ (sh1L continuous_unitMaxwellian (τ / κ) (hM_of (x - y) ⟨τ, hτ⟩)) (ι_M w)) ∧
    ∃ C : ℝ, ∀ z : D,
      |inner ℝ (sh1L continuous_unitMaxwellian (τ / κ) (hM_of z ⟨τ, hτ⟩)) (ι_M w)| ≤ C * ‖z‖ := by
  refine ⟨fun x y => ?_, ‖ι_M w‖ * C_hM, fun z => ?_⟩
  · rw [← inner_sub_left, ← map_sub]; congr 2; rw [map_sub]; rfl
  · have h1 := abs_real_inner_le_norm (sh1L continuous_unitMaxwellian (τ / κ) (hM_of z ⟨τ, hτ⟩)) (ι_M w)
    rw [sh1L_norm] at h1
    have h2 : ‖hM_of z ⟨τ, hτ⟩‖ ≤ C_hM * ‖z‖ :=
      (BoundedContinuousFunction.norm_coe_le_norm (hM_of z) ⟨τ, hτ⟩).trans (hChM z)
    nlinarith [norm_nonneg (ι_M w)]

private lemma completed_weak_M_term_PR
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {κ t : ℝ} (dPR_of : D →L[ℝ] Lp HM1 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    (w : VM1) (τ₁ τ₂ : ℝ) (h1 : 0 ≤ τ₁) (h12 : τ₁ ≤ τ₂) (h2 : τ₂ ≤ t)
    (hIntPR : ∀ d : D, IntegrableOn (fun r =>
      inner ℝ ((dPR_of d : ℝ → HM1) r) (sh1L continuous_unitMaxwellian (-r / κ) (ι_M w)))
      (Set.Icc τ₁ τ₂) volume) :
    (∀ x y : D,
      (∫ r in Set.Icc τ₁ τ₂, inner ℝ ((dPR_of x : ℝ → HM1) r)
          (sh1L continuous_unitMaxwellian (-r / κ) (ι_M w))) -
        (∫ r in Set.Icc τ₁ τ₂, inner ℝ ((dPR_of y : ℝ → HM1) r)
          (sh1L continuous_unitMaxwellian (-r / κ) (ι_M w))) =
        ∫ r in Set.Icc τ₁ τ₂, inner ℝ ((dPR_of (x - y) : ℝ → HM1) r)
          (sh1L continuous_unitMaxwellian (-r / κ) (ι_M w))) ∧
    ∃ C : ℝ, ∀ z : D,
      |∫ r in Set.Icc τ₁ τ₂, inner ℝ ((dPR_of z : ℝ → HM1) r)
        (sh1L continuous_unitMaxwellian (-r / κ) (ι_M w))| ≤ C * ‖z‖ :=
  @lp_integral_sub_and_bound D ↥HM1 _ _ _ _ t τ₁ τ₂ ‖ι_M w‖ h1 h12 h2
    (norm_nonneg (ι_M w)) dPR_of
    (fun r v => inner ℝ v (sh1L continuous_unitMaxwellian (-r / κ) (ι_M w)))
    (fun _ u v => (inner_sub_left u v _).symm)
    (fun r v => inner_M_bd_pt κ r v w)
    hIntPR

/-- Density extension of the `(V_M^1, H_M^1)` weak equation from a dense subspace `S ⊆ D` to the data space `D`. -/
theorem completed_weak_M_of_dense
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (S : Submodule ℝ D) (hDense : Dense (S : Set D))
    {G κ t : ℝ} (hκ : 0 < κ) (ht : 0 < t) {g : ℝ → Vec3 → Vec3 → ℝ}
    (hG0 : ∀ τ, GB G (g (clampT t (t - τ))))
    (hGj : ∀ τ j, GB G (gradX (g (clampT t (t - τ))) j))
    (hM_of : D →L[ℝ] BoundedContinuousFunction (Set.Icc (0 : ℝ) t) HM1)
    (C_hM : ℝ) (hChM : ∀ z : D, ‖hM_of z‖ ≤ C_hM * ‖z‖)
    (dM_of : D →L[ℝ] Lp VM1 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    (dPR_of : D →L[ℝ] Lp HM1 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    (dQRM_of : D →L[ℝ] Lp VMDual1 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    (w : VM1) (τ₁ τ₂ : ℝ) (h1 : 0 ≤ τ₁) (h12 : τ₁ ≤ τ₂) (h2 : τ₂ ≤ t)
    (hIntA : ∀ d : D, IntegrableOn (fun r =>
      form0 collW_M κ (hG0 r) (hGj r) ((dM_of d : ℝ → VM1) r)
        (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w)) (Set.Icc τ₁ τ₂) volume)
    (hIntPR : ∀ d : D, IntegrableOn (fun r =>
      inner ℝ ((dPR_of d : ℝ → HM1) r) (sh1L continuous_unitMaxwellian (-r / κ) (ι_M w)))
      (Set.Icc τ₁ τ₂) volume)
    (hIntQRM : ∀ d : D, IntegrableOn (fun r =>
      κ⁻¹ * dualPairVM1 ((dQRM_of d : ℝ → VMDual1) r)
        (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w)) (Set.Icc τ₁ τ₂) volume)
    (hOnS : ∀ d ∈ S,
      inner ℝ (sh1L continuous_unitMaxwellian (τ₂ / κ) (hM_of d ⟨τ₂, ⟨h1.trans h12, h2⟩⟩)) (ι_M w) -
        inner ℝ (sh1L continuous_unitMaxwellian (τ₁ / κ) (hM_of d ⟨τ₁, ⟨h1, h12.trans h2⟩⟩)) (ι_M w) +
        ∫ r in Set.Icc τ₁ τ₂,
          form0 collW_M κ (hG0 r) (hGj r) ((dM_of d : ℝ → VM1) r)
            (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w) =
        ∫ r in Set.Icc τ₁ τ₂,
          (inner ℝ ((dPR_of d : ℝ → HM1) r) (sh1L continuous_unitMaxwellian (-r / κ) (ι_M w)) +
            κ⁻¹ * dualPairVM1 ((dQRM_of d : ℝ → VMDual1) r)
              (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w))) :
    ∀ d : D,
      inner ℝ (sh1L continuous_unitMaxwellian (τ₂ / κ) (hM_of d ⟨τ₂, ⟨h1.trans h12, h2⟩⟩)) (ι_M w) -
        inner ℝ (sh1L continuous_unitMaxwellian (τ₁ / κ) (hM_of d ⟨τ₁, ⟨h1, h12.trans h2⟩⟩)) (ι_M w) +
        ∫ r in Set.Icc τ₁ τ₂,
          form0 collW_M κ (hG0 r) (hGj r) ((dM_of d : ℝ → VM1) r)
            (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w) =
        ∫ r in Set.Icc τ₁ τ₂,
          (inner ℝ ((dPR_of d : ℝ → HM1) r) (sh1L continuous_unitMaxwellian (-r / κ) (ι_M w)) +
            κ⁻¹ * dualPairVM1 ((dQRM_of d : ℝ → VMDual1) r)
              (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w)) := by
  have _ := ht
  have h1' := completed_weak_M_term_B κ hM_of C_hM hChM w τ₂ ⟨h1.trans h12, h2⟩
  have h2' := completed_weak_M_term_B κ hM_of C_hM hChM w τ₁ ⟨h1, h12.trans h2⟩
  have h3' := completed_weak_M_term_A hκ hG0 hGj dM_of w τ₁ τ₂ h1 h12 h2 hIntA
  have h4' := completed_weak_M_term_PR dPR_of w τ₁ τ₂ h1 h12 h2 hIntPR
  have h5' := completed_weak_M_term_QRM hκ dQRM_of w τ₁ τ₂ h1 h12 h2 hIntQRM
  have hRes := completed_weak_five_of_dense S hDense
    (fun d => inner ℝ (sh1L continuous_unitMaxwellian (τ₂ / κ) (hM_of d ⟨τ₂, ⟨h1.trans h12, h2⟩⟩)) (ι_M w))
    (fun d => inner ℝ (sh1L continuous_unitMaxwellian (τ₁ / κ) (hM_of d ⟨τ₁, ⟨h1, h12.trans h2⟩⟩)) (ι_M w))
    (fun d => ∫ r in Set.Icc τ₁ τ₂,
      form0 collW_M κ (hG0 r) (hGj r) ((dM_of d : ℝ → VM1) r)
        (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w))
    (fun d => ∫ r in Set.Icc τ₁ τ₂,
      inner ℝ ((dPR_of d : ℝ → HM1) r) (sh1L continuous_unitMaxwellian (-r / κ) (ι_M w)))
    (fun d => ∫ r in Set.Icc τ₁ τ₂,
      κ⁻¹ * dualPairVM1 ((dQRM_of d : ℝ → VMDual1) r)
        (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w))
    h1' h2' h3' h4' h5'
    (fun d hd => (hOnS d hd).trans (integral_add (hIntPR d) (hIntQRM d)))
  exact fun d => (hRes d).trans (integral_add (hIntPR d) (hIntQRM d)).symm

/-- Density extension of the projected `(V_ϖ, H_ϖ)` weak equation from a dense subspace `S ⊆ D` to the data
space `D`. -/
theorem completed_weak_q_of_dense
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (S : Submodule ℝ D) (hDense : Dense (S : Set D))
    {G κ t δ : ℝ} (hκ : 0 < κ) (ht : 0 < t) {g : ℝ → Vec3 → Vec3 → ℝ}
    (hG0 : ∀ τ, GB G (g (clampT t (t - τ))))
    (hM_of : D →L[ℝ] BoundedContinuousFunction (Set.Icc (0 : ℝ) t) HM1)
    (hq_of : D →L[ℝ] BoundedContinuousFunction (Set.Icc (0 : ℝ) t) Hvarpi)
    (dq_of : D →L[ℝ] Lp Vvarpi 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    (dQRV_of : D →L[ℝ] Lp VvarpiDual 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    (w : Vvarpi) (τ₁ τ₂ : ℝ) (h1 : 0 ≤ τ₁) (h12 : τ₁ ≤ τ₂) (h2 : τ₂ ≤ t)
    (hIntA : ∀ d : D, IntegrableOn (fun r =>
      form2 κ (hG0 r) ((dq_of d : ℝ → Vvarpi) r)
        (shL continuous_freq_mul_halfMaxwellian (-r / κ) w)) (Set.Icc τ₁ τ₂) volume)
    (hIntC : ∀ d : D, IntegrableOn (fun r =>
      Real.sqrt δ * (κ⁻¹ * inner ℝ (commL (hM_of d ⟨clampT t r, clampT_mem ht r⟩))
        (shL continuous_halfMaxwellian (-r / κ) (ι0_varpi w)))) (Set.Icc τ₁ τ₂) volume)
    (hIntQRV : ∀ d : D, IntegrableOn (fun r =>
      Real.sqrt δ * (κ⁻¹ * dualPairVvarpi ((dQRV_of d : ℝ → VvarpiDual) r)
        (shL continuous_freq_mul_halfMaxwellian (-r / κ) w))) (Set.Icc τ₁ τ₂) volume)
    (hOnS : ∀ d ∈ S,
      inner ℝ (shL continuous_halfMaxwellian (τ₂ / κ) (hq_of d ⟨τ₂, ⟨h1.trans h12, h2⟩⟩)) (ι0_varpi w) -
        inner ℝ (shL continuous_halfMaxwellian (τ₁ / κ) (hq_of d ⟨τ₁, ⟨h1, h12.trans h2⟩⟩)) (ι0_varpi w) +
        ∫ r in Set.Icc τ₁ τ₂,
          form2 κ (hG0 r) ((dq_of d : ℝ → Vvarpi) r)
            (shL continuous_freq_mul_halfMaxwellian (-r / κ) w) =
        ∫ r in Set.Icc τ₁ τ₂,
          Real.sqrt δ * (κ⁻¹ * inner ℝ (commL (hM_of d ⟨clampT t r, clampT_mem ht r⟩))
              (shL continuous_halfMaxwellian (-r / κ) (ι0_varpi w)) +
            κ⁻¹ * dualPairVvarpi ((dQRV_of d : ℝ → VvarpiDual) r)
              (shL continuous_freq_mul_halfMaxwellian (-r / κ) w))) :
    ∀ d : D,
      inner ℝ (shL continuous_halfMaxwellian (τ₂ / κ) (hq_of d ⟨τ₂, ⟨h1.trans h12, h2⟩⟩)) (ι0_varpi w) -
        inner ℝ (shL continuous_halfMaxwellian (τ₁ / κ) (hq_of d ⟨τ₁, ⟨h1, h12.trans h2⟩⟩)) (ι0_varpi w) +
        ∫ r in Set.Icc τ₁ τ₂,
          form2 κ (hG0 r) ((dq_of d : ℝ → Vvarpi) r)
            (shL continuous_freq_mul_halfMaxwellian (-r / κ) w) =
        ∫ r in Set.Icc τ₁ τ₂,
          Real.sqrt δ * (κ⁻¹ * inner ℝ (commL (hM_of d ⟨clampT t r, clampT_mem ht r⟩))
              (shL continuous_halfMaxwellian (-r / κ) (ι0_varpi w)) +
            κ⁻¹ * dualPairVvarpi ((dQRV_of d : ℝ → VvarpiDual) r)
              (shL continuous_freq_mul_halfMaxwellian (-r / κ) w)) := by
  set Mf : ℝ := (κ ^ 2)⁻¹ * CL + κ⁻¹ * (Cb * G * Cs)
  have hMf : 0 ≤ Mf := by
    have := (hG0 0).nn; have := CL_nn; have := Cb_nn; have := Cs_nn; dsimp only [Mf]; positivity
  have h1' := @bcf_inner_sub_and_bound D ↥Hvarpi _ _ _ _ t hq_of ⟨τ₂, ⟨h1.trans h12, h2⟩⟩
    (shL continuous_halfMaxwellian (τ₂ / κ)) (shL_norm _ _) (ι0_varpi w)
  have h2' := @bcf_inner_sub_and_bound D ↥Hvarpi _ _ _ _ t hq_of ⟨τ₁, ⟨h1, h12.trans h2⟩⟩
    (shL continuous_halfMaxwellian (τ₁ / κ)) (shL_norm _ _) (ι0_varpi w)
  have h3' := @lp_integral_sub_and_bound D ↥Vvarpi _ _ _ _ t τ₁ τ₂ (Mf * ‖w‖) h1 h12 h2
    (mul_nonneg hMf (norm_nonneg w)) dq_of
    (fun r v => form2 κ (hG0 r) v (shL continuous_freq_mul_halfMaxwellian (-r / κ) w))
    (fun r u v => by rw [map_sub, sub_apply])
    (fun r v => form2_q_bd_pt hκ (hG0 r) r v w)
    hIntA
  have h4' := @bcf_integral_sub_and_bound D ↥HM1 _ _ _ _ t τ₁ τ₂
    (Real.sqrt δ * κ⁻¹ * ‖commL‖ * ‖ι0_varpi w‖) ht h1 h12 h2 (by positivity) hM_of
    (fun r v => Real.sqrt δ * (κ⁻¹ * inner ℝ (commL v)
      (shL continuous_halfMaxwellian (-r / κ) (ι0_varpi w))))
    (fun r u v => by rw [map_sub, inner_sub_left]; ring)
    (fun r v => comm_q_bd_pt hκ r v w)
    hIntC
  have h5' := @lp_integral_sub_and_bound D ↥VvarpiDual _ _ _ _ t τ₁ τ₂
    (Real.sqrt δ * κ⁻¹ * ‖w‖) h1 h12 h2 (by positivity) dQRV_of
    (fun r v => Real.sqrt δ * (κ⁻¹ * dualPairVvarpi v (shL continuous_freq_mul_halfMaxwellian (-r / κ) w)))
    (fun r u v => by rw [map_sub, sub_apply]; ring)
    (fun r v => dualPair_q_bd_pt hκ r v w)
    hIntQRV
  have hRes := completed_weak_five_of_dense S hDense _ _ _ _ _ h1' h2' h3' h4' h5'
    (fun d hd => by
      have heq : (fun r => Real.sqrt δ * (κ⁻¹ * inner ℝ (commL (hM_of d ⟨clampT t r, clampT_mem ht r⟩))
            (shL continuous_halfMaxwellian (-r / κ) (ι0_varpi w)) +
          κ⁻¹ * dualPairVvarpi ((dQRV_of d : ℝ → VvarpiDual) r)
            (shL continuous_freq_mul_halfMaxwellian (-r / κ) w))) =
        fun r => Real.sqrt δ * (κ⁻¹ * inner ℝ (commL (hM_of d ⟨clampT t r, clampT_mem ht r⟩))
            (shL continuous_halfMaxwellian (-r / κ) (ι0_varpi w))) +
          Real.sqrt δ * (κ⁻¹ * dualPairVvarpi ((dQRV_of d : ℝ → VvarpiDual) r)
            (shL continuous_freq_mul_halfMaxwellian (-r / κ) w)) := funext fun _ => mul_add _ _ _
      rw [← integral_add (hIntC d) (hIntQRV d), ← heq]
      exact hOnS d hd)
  intro d
  have heq : (fun r => Real.sqrt δ * (κ⁻¹ * inner ℝ (commL (hM_of d ⟨clampT t r, clampT_mem ht r⟩))
        (shL continuous_halfMaxwellian (-r / κ) (ι0_varpi w)) +
      κ⁻¹ * dualPairVvarpi ((dQRV_of d : ℝ → VvarpiDual) r)
        (shL continuous_freq_mul_halfMaxwellian (-r / κ) w))) =
    fun r => Real.sqrt δ * (κ⁻¹ * inner ℝ (commL (hM_of d ⟨clampT t r, clampT_mem ht r⟩))
        (shL continuous_halfMaxwellian (-r / κ) (ι0_varpi w))) +
      Real.sqrt δ * (κ⁻¹ * dualPairVvarpi ((dQRV_of d : ℝ → VvarpiDual) r)
        (shL continuous_freq_mul_halfMaxwellian (-r / κ) w)) := funext fun _ => mul_add _ _ _
  rw [heq, integral_add (hIntC d) (hIntQRV d)]
  exact hRes d

end HardSphereFluctuations.Lemma62.CompletedTools
