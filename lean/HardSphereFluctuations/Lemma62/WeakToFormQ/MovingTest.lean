-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.AdjointQProjection_Deriv
import HardSphereFluctuations.Lemma62.H2_Basic
import HardSphereFluctuations.Lemma62.H2_Proj
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic

@[expose] public section

/-!
# The moving test of the projected equation

For a test `f` of class `C¹` with compact support, the function `ϖ (1 - P*) f(x + (t - s) v / κ, v)` is
`C¹` in `(s, x, v)`, has bounded support in `x` for bounded `s`, and is at most `C e^{-|v|²/3}` together
with its derivatives in `s` and `x`. Its derivative along the free flight is the commutator of `P*` with
the transport.
-/

namespace HardSphereFluctuations.Lemma62.FunctionSolutions.WeakToFormQAux

open scoped BigOperators ENNReal Topology
open MeasureTheory Set Filter
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Spaces
open HardSphereFluctuations.Lemma62.Operators HardSphereFluctuations.Lemma62.QProjection

/-! ### Admissible tests -/

/-- The decay `e^{-|v|²/3}`. -/
noncomputable def wexp (v : Vec3) : ℝ := Real.exp (-(normSq3 v) / 3)

lemma wexp_pos (v : Vec3) : 0 < wexp v := Real.exp_pos _

lemma continuous_wexp : Continuous wexp := by
  have h := H2.continuous_normSq3
  unfold wexp
  fun_prop

/-- `C¹` functions of `((s, x), v)` with bounded support in `x` and with decay `e^{-|v|²/3}` of the
function and of its derivative in `(s, x)`. -/
structure Good (F : (ℝ × Vec3) × Vec3 → ℝ) : Prop where
  smooth : ContDiff ℝ 1 F
  supp : ∃ ρ : ℝ, ∀ (s : ℝ) (x v : Vec3), ρ < ‖x‖ → F ((s, x), v) = 0
  dec : ∃ C : ℝ, ∀ (y : ℝ × Vec3) (v : Vec3), |F (y, v)| ≤ C * wexp v ∧
    ‖fderiv ℝ (fun z => F (z, v)) y‖ ≤ C * wexp v

lemma slice_diff {F : (ℝ × Vec3) × Vec3 → ℝ} (hF : ContDiff ℝ 1 F) (v : Vec3) :
    Differentiable ℝ fun z => F (z, v) :=
  (hF.comp (contDiff_prodMk_left v)).differentiable (by simp)

lemma Good.zero : Good fun _ => 0 where
  smooth := contDiff_const
  supp := ⟨0, fun _ _ _ _ => rfl⟩
  dec := ⟨0, fun y v => by simp⟩

lemma Good.add {F F' : (ℝ × Vec3) × Vec3 → ℝ} (h : Good F) (h' : Good F') :
    Good fun q => F q + F' q := by
  obtain ⟨ρ, hρ⟩ := h.supp
  obtain ⟨ρ', hρ'⟩ := h'.supp
  obtain ⟨C, hC⟩ := h.dec
  obtain ⟨C', hC'⟩ := h'.dec
  refine ⟨h.smooth.add h'.smooth, ⟨max ρ ρ', fun s x v hx => ?_⟩, ⟨C + C', fun y v => ⟨?_, ?_⟩⟩⟩
  · rw [hρ s x v ((le_max_left _ _).trans_lt hx), hρ' s x v ((le_max_right _ _).trans_lt hx), add_zero]
  · rw [add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hC y v).1 (hC' y v).1)
  · rw [fderiv_fun_add (slice_diff h.smooth v y) (slice_diff h'.smooth v y), add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hC y v).2 (hC' y v).2)

lemma Good.neg {F : (ℝ × Vec3) × Vec3 → ℝ} (h : Good F) : Good fun q => -F q := by
  obtain ⟨ρ, hρ⟩ := h.supp
  obtain ⟨C, hC⟩ := h.dec
  refine ⟨h.smooth.neg, ⟨ρ, fun s x v hx => by rw [hρ s x v hx, neg_zero]⟩, ⟨C, fun y v => ⟨?_, ?_⟩⟩⟩
  · rw [abs_neg]; exact (hC y v).1
  · rw [fderiv_fun_neg, norm_neg]; exact (hC y v).2

lemma Good.sub {F F' : (ℝ × Vec3) × Vec3 → ℝ} (h : Good F) (h' : Good F') :
    Good fun q => F q - F' q := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

lemma Good.sum {ι : Type*} (S : Finset ι) {F : ι → (ℝ × Vec3) × Vec3 → ℝ} (h : ∀ i, Good (F i)) :
    Good fun q => ∑ i ∈ S, F i q := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Good.zero
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a).add ih

lemma slice_fderiv {F : (ℝ × Vec3) × Vec3 → ℝ} (hF : ContDiff ℝ 1 F) (y : ℝ × Vec3) (v : Vec3) :
    fderiv ℝ (fun z => F (z, v)) y =
      (fderiv ℝ F (y, v)).comp (ContinuousLinearMap.inl ℝ (ℝ × Vec3) Vec3) := by
  have h1 : HasFDerivAt F (fderiv ℝ F (y, v)) (y, v) :=
    (hF.differentiable (by simp) (y, v)).hasFDerivAt
  have h2 : HasFDerivAt (fun z : ℝ × Vec3 => (z, v)) (ContinuousLinearMap.inl ℝ (ℝ × Vec3) Vec3) y :=
    (hasFDerivAt_id y).prodMk (hasFDerivAt_const v y)
  exact (h1.comp y h2).fderiv

/-- A `C¹` function of compact support is admissible. -/
lemma Good.of_compact {F : (ℝ × Vec3) × Vec3 → ℝ} (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F) :
    Good F := by
  have hw : Continuous fun q : (ℝ × Vec3) × Vec3 => (wexp q.2)⁻¹ :=
    (continuous_wexp.comp continuous_snd).inv₀ fun q => (wexp_pos _).ne'
  have hd : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by simp)
  have hw0 : Continuous fun q : (ℝ × Vec3) × Vec3 => (wexp q.2)⁻¹ * F q := hw.mul hF.continuous
  have hw1 : Continuous fun q : (ℝ × Vec3) × Vec3 =>
      (wexp q.2)⁻¹ • (fderiv ℝ F q).comp (ContinuousLinearMap.inl ℝ (ℝ × Vec3) Vec3) :=
    hw.smul (hd.clm_comp continuous_const)
  obtain ⟨C₀, h0⟩ := hw0.bounded_above_of_compact_support hc.mul_left
  obtain ⟨C₁, h1⟩ := hw1.bounded_above_of_compact_support (by
      refine HasCompactSupport.of_support_subset_isCompact (hc.fderiv (𝕜 := ℝ)) fun q hq => ?_
      refine subset_tsupport _ fun h0 => hq ?_
      change (wexp q.2)⁻¹ • (fderiv ℝ F q).comp _ = 0
      rw [h0, ContinuousLinearMap.zero_comp, smul_zero])
  refine ⟨hF, ?_, ⟨max C₀ C₁, fun y v => ⟨?_, ?_⟩⟩⟩
  · obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : (ℝ × Vec3) × Vec3)
    refine ⟨R, fun s x v hx => image_eq_zero_of_notMem_tsupport fun hmem => ?_⟩
    have h2 := hR hmem
    rw [mem_closedBall_zero_iff] at h2
    have h3 : ‖x‖ ≤ ‖((s, x), v)‖ := (norm_snd_le (s, x)).trans (norm_fst_le ((s, x), v))
    linarith
  · have h2 := (h0 (y, v)).trans (le_max_left C₀ C₁)
    rw [norm_mul, norm_inv, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (wexp_pos v),
      inv_mul_eq_div, div_le_iff₀ (wexp_pos v)] at h2
    exact h2
  · have h2 := (h1 (y, v)).trans (le_max_right C₀ C₁)
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (wexp_pos v),
      inv_mul_eq_div, div_le_iff₀ (wexp_pos v)] at h2
    rw [slice_fderiv hF]
    exact h2

/-- A product of a `C¹` function of compact support in `(s, x)` and a decaying profile in `v`. -/
lemma Good.of_prod {m : ℝ × Vec3 → ℝ} (hm : ContDiff ℝ 1 m) (hc : HasCompactSupport m) {N : Vec3 → ℝ}
    (hN : ContDiff ℝ 1 N) (hNb : ∃ C : ℝ, ∀ v, |N v| ≤ C * wexp v) :
    Good fun q => m q.1 * N q.2 := by
  obtain ⟨C, hC⟩ := hNb
  obtain ⟨C₀, h0⟩ := hm.continuous.bounded_above_of_compact_support hc
  obtain ⟨C₁, h1⟩ := (hm.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hc.fderiv (𝕜 := ℝ))
  have hC0 : 0 ≤ C₀ := (norm_nonneg _).trans (h0 0)
  have hCw : ∀ v, 0 ≤ C * wexp v := fun v => (abs_nonneg _).trans (hC v)
  refine ⟨(hm.comp contDiff_fst).mul (hN.comp contDiff_snd), ?_, ⟨max C₀ C₁ * C, fun y v => ⟨?_, ?_⟩⟩⟩
  · obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : ℝ × Vec3)
    refine ⟨R, fun s x v hx => ?_⟩
    have h2 : m (s, x) = 0 := image_eq_zero_of_notMem_tsupport fun hmem => by
      have h2 := hR hmem
      rw [mem_closedBall_zero_iff] at h2
      have h3 := norm_snd_le (s, x)
      simp only at h3
      linarith
    simp only [h2, zero_mul]
  · rw [abs_mul, mul_assoc]
    exact mul_le_mul ((h0 y).trans (le_max_left _ _)) (hC v) (abs_nonneg _)
      (hC0.trans (le_max_left _ _))
  · have h2 : fderiv ℝ (fun z => m z * N v) y = N v • fderiv ℝ m y :=
      ((hm.differentiable (by simp) y).hasFDerivAt.mul_const (N v)).fderiv
    simp only
    rw [h2, norm_smul, mul_comm, mul_assoc]
    exact mul_le_mul ((h1 y).trans (le_max_right _ _)) (hC v) (norm_nonneg _)
      (hC0.trans (le_max_left _ _))

/-! ### Admissible tests in the form of the moving weak equation -/

lemma Good.contDiff_flat {F : (ℝ × Vec3) × Vec3 → ℝ} (h : Good F) :
    ContDiff ℝ 1 fun q : ℝ × Vec3 × Vec3 => F ((q.1, q.2.1), q.2.2) :=
  h.smooth.comp (by fun_prop)

lemma Good.hasDerivAt_time {F : (ℝ × Vec3) × Vec3 → ℝ} (h : Good F) (s : ℝ) (x v : Vec3) :
    HasDerivAt (fun r => F ((r, x), v)) (fderiv ℝ (fun z => F (z, v)) (s, x) (1, 0)) s := by
  have h1 : HasDerivAt (fun r : ℝ => r) 1 s := hasDerivAt_id s
  have h2 : HasDerivAt (fun _ : ℝ => x) 0 s := hasDerivAt_const s x
  have h3 : HasDerivAt (fun r : ℝ => (r, x)) ((1, 0) : ℝ × Vec3) s := h1.prodMk h2
  exact HasFDerivAt.comp_hasDerivAt (f := fun r : ℝ => (r, x)) s
    (slice_diff h.smooth v (s, x)).hasFDerivAt h3

lemma Good.gradX_eq {F : (ℝ × Vec3) × Vec3 → ℝ} (h : Good F) (s : ℝ) (j : Fin 3) (x v : Vec3) :
    gradX (fun x v => F ((s, x), v)) j x v =
      fderiv ℝ (fun z => F (z, v)) (s, x) (0, Pi.single j 1) := by
  have h2 : HasFDerivAt (fun y : Vec3 => (s, y)) (ContinuousLinearMap.inr ℝ ℝ Vec3) x :=
    (hasFDerivAt_const s x).prodMk (hasFDerivAt_id x)
  exact gradX_eq_of_hasFDerivAt (h := fun x v => F ((s, x), v))
    ((slice_diff h.smooth v (s, x)).hasFDerivAt.comp x h2) j

lemma norm_single_le (j : Fin 3) : ‖(Pi.single j 1 : Vec3)‖ ≤ 1 := by
  rw [Pi.norm_single]; simp

lemma Good.bounds {F : (ℝ × Vec3) × Vec3 → ℝ} (h : Good F) :
    ∃ C : ℝ, ∀ (s : ℝ) (x v : Vec3), |F ((s, x), v)| ≤ C * Real.exp (-(normSq3 v) / 3) ∧
      |deriv (fun r => F ((r, x), v)) s| ≤ C * Real.exp (-(normSq3 v) / 3) ∧
      ∀ j, |gradX (fun x v => F ((s, x), v)) j x v| ≤ C * Real.exp (-(normSq3 v) / 3) := by
  obtain ⟨C, hC⟩ := h.dec
  have hop : ∀ (s : ℝ) (x v : Vec3) (e : ℝ × Vec3), ‖e‖ ≤ 1 →
      |fderiv ℝ (fun z => F (z, v)) (s, x) e| ≤ C * wexp v := fun s x v e he => by
    rw [← Real.norm_eq_abs]
    refine ((fderiv ℝ (fun z => F (z, v)) (s, x)).le_opNorm e).trans ?_
    exact (mul_le_of_le_one_right (norm_nonneg _) he).trans (hC (s, x) v).2
  refine ⟨C, fun s x v => ⟨(hC (s, x) v).1, ?_, fun j => ?_⟩⟩
  · rw [(h.hasDerivAt_time s x v).deriv]
    exact hop s x v _ (by simp [Prod.norm_def])
  · rw [h.gradX_eq]
    refine hop s x v _ ?_
    rw [Prod.norm_def]
    exact max_le (by simp) (norm_single_le j)

/-! ### Moments in `v` with parameters -/

section moment
variable {Ψ : (ℝ × Vec3) × Vec3 → ℝ} (hΨ : ContDiff ℝ 1 Ψ) (hc : HasCompactSupport Ψ)
  {k : Vec3 → ℝ} (hk : Integrable k volume)

include hΨ hc hk in
lemma moment_contDiff : ContDiff ℝ 1 fun y => ∫ u, Ψ (y, u) * k u := by
  have hd : Continuous (fderiv ℝ Ψ) := hΨ.continuous_fderiv (by simp)
  have hd' : Continuous fun q : (ℝ × Vec3) × Vec3 =>
      (fderiv ℝ Ψ q).comp (ContinuousLinearMap.inl ℝ (ℝ × Vec3) Vec3) := hd.clm_comp continuous_const
  obtain ⟨C₀, h0⟩ := hΨ.continuous.bounded_above_of_compact_support hc
  obtain ⟨C₁, h1⟩ := hd'.bounded_above_of_compact_support (by
      refine HasCompactSupport.of_support_subset_isCompact (hc.fderiv (𝕜 := ℝ)) fun q hq => ?_
      refine subset_tsupport _ fun h0 => hq ?_
      simp only
      rw [h0, ContinuousLinearMap.zero_comp])
  have hm : ∀ y, AEStronglyMeasurable (fun u => Ψ (y, u) * k u) volume := fun y =>
    (hΨ.continuous.comp (Continuous.prodMk_right y)).aestronglyMeasurable.mul hk.aestronglyMeasurable
  have hm' : ∀ y, AEStronglyMeasurable (fun u => k u • (fderiv ℝ Ψ (y, u)).comp
      (ContinuousLinearMap.inl ℝ (ℝ × Vec3) Vec3)) volume := fun y =>
    hk.aestronglyMeasurable.smul (hd'.comp (Continuous.prodMk_right y)).aestronglyMeasurable
  have hb' : ∀ y u, ‖k u • (fderiv ℝ Ψ (y, u)).comp (ContinuousLinearMap.inl ℝ (ℝ × Vec3) Vec3)‖ ≤
      C₁ * ‖k u‖ := fun y u => by
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (h1 (y, u)) (norm_nonneg _)
  have hD : ∀ y, HasFDerivAt (fun y => ∫ u, Ψ (y, u) * k u)
      (∫ u, k u • (fderiv ℝ Ψ (y, u)).comp (ContinuousLinearMap.inl ℝ (ℝ × Vec3) Vec3)) y := fun y => by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun y u => Ψ (y, u) * k u)
      (F' := fun y u => k u • (fderiv ℝ Ψ (y, u)).comp (ContinuousLinearMap.inl ℝ (ℝ × Vec3) Vec3))
      (bound := fun u => C₁ * ‖k u‖) Filter.univ_mem (Eventually.of_forall hm) ?_ (hm' y)
      (ae_of_all _ fun u z _ => hb' z u) (hk.norm.const_mul C₁) (ae_of_all _ fun u z _ => ?_)
    · refine (hk.norm.const_mul C₀).mono' (hm y) (ae_of_all _ fun u => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (h0 _) (norm_nonneg _)
    · have h2 := (slice_diff hΨ u z).hasFDerivAt.mul_const (k u)
      rwa [slice_fderiv hΨ] at h2
  refine contDiff_one_iff_fderiv.mpr ⟨fun y => (hD y).differentiableAt, ?_⟩
  rw [funext fun y => (hD y).fderiv]
  exact continuous_of_dominated (bound := fun u => C₁ * ‖k u‖) hm' (fun y => ae_of_all _ (hb' y))
    (hk.norm.const_mul C₁) (ae_of_all _ fun u =>
      (continuous_const (y := k u)).smul (hd'.comp (Continuous.prodMk_left u)))

include hc in
lemma moment_hasCompactSupport (k : Vec3 → ℝ) : HasCompactSupport fun y => ∫ u, Ψ (y, u) * k u := by
  refine HasCompactSupport.intro (hc.isCompact.image continuous_fst) fun y hy => ?_
  have h0 : ∀ u, Ψ (y, u) = 0 := fun u =>
    image_eq_zero_of_notMem_tsupport fun hu => hy ⟨(y, u), hu, rfl⟩
  simp [h0]

end moment

/-! ### The moving test -/

section test
variable (χ : ℝ → ℝ) (t κ : ℝ) (f : SmoothCore)

/-- `χ(s) f(x + (t - s) v / κ, v)`. -/
noncomputable def Psi (q : (ℝ × Vec3) × Vec3) : ℝ :=
  χ q.1.1 * f.fn (q.1.2 - (-(t - q.1.1) / κ) • q.2, q.2)

/-- `ϖ (1 - P*)` applied to `Psi`. -/
noncomputable def tst (q : (ℝ × Vec3) × Vec3) : ℝ :=
  Psi χ t κ f q * halfMaxwellian q.2 -
    ∑ i : Fin 5, (∫ u, Psi χ t κ f (q.1, u) * hb i u) * (halfMaxwellian q.2 * hb i q.2)

variable {χ}

lemma Psi_contDiff (hχ : ContDiff ℝ 1 χ) : ContDiff ℝ 1 (Psi χ t κ f) := by
  unfold Psi
  refine (hχ.comp (contDiff_fst.comp contDiff_fst)).mul (f.contDiff.comp ?_)
  simp only [div_eq_mul_inv]
  fun_prop

lemma Psi_hasCompactSupport (hχc : HasCompactSupport χ) : HasCompactSupport (Psi χ t κ f) := by
  obtain ⟨R, hR, hz⟩ := core_radius f
  obtain ⟨A, hA⟩ := hχc.isCompact.exists_bound_of_continuousOn (f := fun s : ℝ => -(t - s) / κ)
    (by fun_prop)
  refine HasCompactSupport.intro ((hχc.isCompact.prod (isCompact_closedBall (0 : Vec3) (R + A * R))).prod
    (isCompact_closedBall (0 : Vec3) R)) fun q hq => ?_
  unfold Psi
  by_cases h1 : q.1.1 ∈ tsupport χ
  · by_cases h2 : ‖q.2‖ ≤ R
    · have h3 : R + A * R < ‖q.1.2‖ := by
        by_contra h
        exact hq ⟨⟨h1, mem_closedBall_zero_iff.mpr (not_lt.mp h)⟩, mem_closedBall_zero_iff.mpr h2⟩
      have h4 : ‖(-(t - q.1.1) / κ) • q.2‖ ≤ A * R := by
        rw [norm_smul]
        exact mul_le_mul (hA _ h1) h2 (norm_nonneg _) ((norm_nonneg _).trans (hA _ h1))
      have h5 := norm_sub_norm_le q.1.2 ((-(t - q.1.1) / κ) • q.2)
      rw [(hz _ _ (Or.inl (by linarith))).1, mul_zero]
    · rw [(hz _ _ (Or.inr (not_le.mp h2))).1, mul_zero]
  · rw [image_eq_zero_of_notMem_tsupport h1, zero_mul]

lemma profile_bound (i : Fin 5) : ∃ C : ℝ, ∀ v, |halfMaxwellian v * hb i v| ≤ C * wexp v := by
  obtain ⟨C, hC, h1⟩ := H2.one_add_pow_le_exp 1 (show (0 : ℝ) < 1 / 6 by norm_num)
  refine ⟨3 * C, fun v => ?_⟩
  have h0 := normSq3_nonneg v
  have h2 := abs_invBasis_le i v
  have h3 := h1 _ h0
  rw [pow_one] at h3
  have hh := halfMaxwellian_pos v
  have h4 : halfMaxwellian v * halfMaxwellian v ≤ Real.exp (-(normSq3 v) / 2) := by
    refine (mul_le_mul (H2.hM_le_exp v) (H2.hM_le_exp v) hh.le (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [← Real.exp_add]; congr 1; ring
  unfold hb
  rw [← mul_assoc, abs_mul, abs_of_pos (mul_pos hh hh), mul_comm]
  calc |invBasis i v| * (halfMaxwellian v * halfMaxwellian v)
      ≤ (3 * (C * Real.exp (1 / 6 * normSq3 v))) * Real.exp (-(normSq3 v) / 2) :=
        mul_le_mul (h2.trans (mul_le_mul_of_nonneg_left h3 (by norm_num))) h4 (mul_pos hh hh).le
          (by positivity)
    _ = 3 * C * wexp v := by
        unfold wexp
        rw [mul_assoc, mul_assoc, ← Real.exp_add, ← mul_assoc]; congr 2; ring

lemma contDiff_hb (i : Fin 5) : ContDiff ℝ 1 (hb i) := by
  have h1 : ContDiff ℝ 1 (invBasis i) := by
    fin_cases i
    · exact contDiff_const
    · change ContDiff ℝ 1 fun v : Vec3 => v 0
      fun_prop
    · change ContDiff ℝ 1 fun v : Vec3 => v 1
      fun_prop
    · change ContDiff ℝ 1 fun v : Vec3 => v 2
      fun_prop
    · change ContDiff ℝ 1 fun v : Vec3 => Real.sqrt (2 / 3 : ℝ) * (energyMode v + 1)
      unfold energyMode normSq3 dot3
      fun_prop
  exact contDiff_varpi.mul h1

/-- The moving test is admissible. -/
lemma tst_good (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ) : Good (tst χ t κ f) := by
  have h1 := Psi_contDiff t κ f hχ
  have h2 := Psi_hasCompactSupport t κ f hχc
  refine Good.sub (Good.of_compact (h1.mul (contDiff_varpi.comp contDiff_snd)) h2.mul_right)
    (Good.sum _ fun i => ?_)
  exact Good.of_prod (moment_contDiff h1 h2 (integrable_hb i)) (moment_hasCompactSupport h2 _)
    (contDiff_varpi.mul (contDiff_hb i)) (profile_bound i)

/-- At the times where the cut-off is `1` the moving test is `ϖ (1 - P*)` of the translated function. -/
lemma tst_eq {s : ℝ} (hs : χ s = 1) (x v : Vec3) :
    tst χ t κ f ((s, x), v) = halfMaxwellian v *
      ((coreShift (-(t - s) / κ) f).fn (x, v) -
        psF (fun x v => (coreShift (-(t - s) / κ) f).fn (x, v)) x v) := by
  have h1 : ∀ u, Psi χ t κ f ((s, x), u) = (coreShift (-(t - s) / κ) f).fn (x, u) := fun u => by
    unfold Psi; simp only [hs, one_mul]; rfl
  unfold tst psF fcoef
  simp only [h1]
  rw [mul_sub, Finset.mul_sum, mul_comm]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  unfold hb
  ring

/-- The derivative of the moving test along the free flight. -/
lemma tst_transport (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ) {s : ℝ}
    (hs : ∀ᶠ r in 𝓝 s, χ r = 1) (x v : Vec3) :
    deriv (fun r => tst χ t κ f ((r, x), v)) s +
        κ⁻¹ * freeTransport (fun x v => tst χ t κ f ((s, x), v)) x v =
      κ⁻¹ * (halfMaxwellian v *
        ∑ i : Fin 5, mV' (coreShift (-(t - s) / κ) f) i 0 (x, v) * hb i v) := by
  have hG := tst_good t κ f hχ hχc
  set k := coreShift (-(t - s) / κ) f with hk
  set L := fderiv ℝ (fun z => tst χ t κ f (z, v)) (s, x) with hL
  -- the derivative along the line `θ ↦ (s + θ, x + θ v / κ)`
  have hline : HasDerivAt (fun θ : ℝ => (s + θ, x + (κ⁻¹ * θ) • v)) (1, κ⁻¹ • v) 0 := by
    have h1 : HasDerivAt (fun θ : ℝ => s + θ) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add s
    have h2 : HasDerivAt (fun θ : ℝ => x + (κ⁻¹ * θ) • v) (κ⁻¹ • v) 0 := by
      have h3 := (((hasDerivAt_id (0 : ℝ)).const_mul κ⁻¹).smul_const v).const_add x
      simpa using h3
    exact h1.prodMk h2
  have hd1 : HasDerivAt (fun θ : ℝ => tst χ t κ f ((s + θ, x + (κ⁻¹ * θ) • v), v))
      (L (1, κ⁻¹ • v)) 0 := by
    have h0 : HasFDerivAt (fun z => tst χ t κ f (z, v)) L (s + 0, x + (κ⁻¹ * 0) • v) := by
      have e : ((s + 0, x + (κ⁻¹ * 0) • v) : ℝ × Vec3) = (s, x) := by simp
      rw [e]
      exact (slice_diff hG.smooth v (s, x)).hasFDerivAt
    exact h0.comp_hasDerivAt (0 : ℝ) hline
  -- the same function in terms of the moving moments of `k`
  have hpsi : ∀ θ u, χ (s + θ) = 1 → Psi χ t κ f ((s + θ, x + (κ⁻¹ * θ) • v), u) =
      k.fn (pt (-(κ⁻¹ * θ)) (x, v) u, u) := fun θ u h1 => by
    unfold Psi pt
    simp only [h1, one_mul]
    refine congrArg f.fn (Prod.ext (funext fun j => ?_) rfl)
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hpt : ∀ c, pt c (x, v) v = x := fun c => by
    unfold pt; simp
  have hev : (fun θ : ℝ => tst χ t κ f ((s + θ, x + (κ⁻¹ * θ) • v), v)) =ᶠ[𝓝 0] fun θ =>
      k.fn (x, v) * halfMaxwellian v -
        ∑ i : Fin 5, mV k i (-(κ⁻¹ * θ)) (x, v) * (halfMaxwellian v * hb i v) := by
    have h1 : Tendsto (fun θ : ℝ => s + θ) (𝓝 0) (𝓝 s) := by
      have h2 : Continuous fun θ : ℝ => s + θ := by fun_prop
      simpa using h2.tendsto 0
    filter_upwards [h1.eventually hs] with θ hθ
    unfold tst mV
    simp only [hpsi θ _ hθ, hpt]
  have hd2 : HasDerivAt (fun θ : ℝ => k.fn (x, v) * halfMaxwellian v -
      ∑ i : Fin 5, mV k i (-(κ⁻¹ * θ)) (x, v) * (halfMaxwellian v * hb i v))
      (-∑ i : Fin 5, (mV' k i 0 (x, v) * -κ⁻¹) * (halfMaxwellian v * hb i v)) 0 := by
    refine (HasDerivAt.fun_sum fun i _ => ?_).const_sub _
    have h1 : HasDerivAt (fun θ : ℝ => -(κ⁻¹ * θ)) (-κ⁻¹) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul κ⁻¹).fun_neg
    have h2 : HasDerivAt (fun c => mV k i c (x, v)) (mV' k i 0 (x, v)) (-(κ⁻¹ * 0)) := by
      have e : -(κ⁻¹ * 0) = (0 : ℝ) := by ring
      rw [e]
      exact mV_deriv k i (x, v) 0
    exact (h2.comp (0 : ℝ) h1).mul_const _
  have hu := (hd2.congr_of_eventuallyEq hev).unique hd1
  have hsplit : L (1, κ⁻¹ • v) = L (1, 0) + κ⁻¹ * ∑ j : Fin 3, v j * L (0, Pi.single j 1) := by
    have e1 : ((1, κ⁻¹ • v) : ℝ × Vec3) = (1, 0) + κ⁻¹ • ((0, v) : ℝ × Vec3) := by
      ext <;> simp
    have e2 : L ((0, v) : ℝ × Vec3) = ∑ j : Fin 3, v j * L (0, Pi.single j 1) :=
      clm_vec_sum (L.comp (ContinuousLinearMap.inr ℝ ℝ Vec3)) v
    rw [e1, map_add, map_smul, e2, smul_eq_mul]
  rw [(hG.hasDerivAt_time s x v).deriv]
  unfold freeTransport
  simp only [hG.gradX_eq]
  rw [← hsplit, ← hu, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

end test

end HardSphereFluctuations.Lemma62.FunctionSolutions.WeakToFormQAux
