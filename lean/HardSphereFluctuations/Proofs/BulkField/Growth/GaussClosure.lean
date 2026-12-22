-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.RestFluid
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The closed span of a centered Gaussian family in `L²`

Every element of the closed span is a centered Gaussian variable whose variance is its squared norm.
A Bochner integral of elements of a closed subspace stays in the subspace, so it is Gaussian as well.
-/

namespace HardSphereFluctuations.Proofs.BulkField.Growth

open scoped BigOperators NNReal ENNReal
open MeasureTheory ProbabilityTheory Filter Topology Set

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The second moment of a centered Gaussian variable is its variance. -/
lemma integral_sq_of_hasLaw_gaussian {X : Ω → ℝ} {v : ℝ≥0} (h : HasLaw X (gaussianReal 0 v) μ) :
    ∫ ω, X ω ^ 2 ∂μ = v := by
  have hEq := integral_map h.aemeasurable
    (by fun_prop : Continuous fun x : ℝ => x ^ 2).aestronglyMeasurable
  rw [h.map_eq] at hEq
  have hV := variance_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral measurable_id.aemeasurable] at hV
  simp only [integral_id_gaussianReal, id_eq, sub_zero] at hV
  rw [← hEq, hV]

/-- The squared norm in `L²` is the second moment. -/
lemma lp_norm_sq_eq_integral (x : Lp ℝ 2 μ) : ‖x‖ ^ 2 = ∫ ω, x ω ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp [sq]

/-- A finite linear combination in `Lp` is the pointwise linear combination. -/
lemma lp_coeFn_sum_smul {ι : Type*} (s : Finset ι) (c : ι → ℝ) (F : ι → Lp ℝ 2 μ) :
    (∑ i ∈ s, c i • F i : Lp ℝ 2 μ) =ᵐ[μ] fun ω => ∑ i ∈ s, c i * F i ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with ω hω
    simpa using hω
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (c a • F a) (∑ i ∈ s, c i • F i), Lp.coeFn_smul (c a) (F a), ih]
      with ω h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3, Finset.sum_insert ha, Pi.smul_apply, smul_eq_mul]

/-- The element `x` of `L²` is a centered Gaussian variable with variance `‖x‖²`. -/
def IsGaussL2 (x : Lp ℝ 2 μ) : Prop := HasLaw (fun ω => x ω) (gaussianReal 0 (‖x‖₊ ^ 2)) μ

lemma isGaussL2_of_hasLaw {x : Lp ℝ 2 μ} {v : ℝ≥0} (h : HasLaw (fun ω => x ω) (gaussianReal 0 v) μ) :
    IsGaussL2 x ∧ ‖x‖ ^ 2 = v := by
  have hv : ‖x‖ ^ 2 = v := by rw [lp_norm_sq_eq_integral, integral_sq_of_hasLaw_gaussian h]
  have hv' : ‖x‖₊ ^ 2 = v := by ext; simpa using hv
  refine ⟨?_, hv⟩
  unfold IsGaussL2
  rwa [hv']

lemma isGaussL2_iff_charFun [IsProbabilityMeasure μ] (x : Lp ℝ 2 μ) :
    IsGaussL2 x ↔ ∀ ξ : ℝ, ∫ ω, Complex.exp (Complex.I * ((ξ * x ω : ℝ) : ℂ)) ∂μ =
      Complex.exp (((-(‖x‖ ^ 2 * ξ ^ 2 / 2) : ℝ) : ℂ)) := by
  have hm : AEMeasurable (fun ω => x ω) μ := (Lp.aestronglyMeasurable x).aemeasurable
  have hchar : ∀ ξ : ℝ, charFun (μ.map (fun ω => x ω)) ξ =
      ∫ ω, Complex.exp (Complex.I * ((ξ * x ω : ℝ) : ℂ)) ∂μ := by
    intro ξ
    rw [charFun_apply_real, integral_map hm (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    dsimp only
    congr 1
    push_cast
    ring
  have hgauss : ∀ ξ : ℝ, charFun (gaussianReal 0 (‖x‖₊ ^ 2)) ξ =
      Complex.exp (((-(‖x‖ ^ 2 * ξ ^ 2 / 2) : ℝ) : ℂ)) := by
    intro ξ
    rw [charFun_gaussianReal]
    congr 1
    push_cast
    ring
  constructor
  · intro h ξ
    rw [← hchar, ← hgauss, h.map_eq]
  · intro h
    refine ⟨hm, ?_⟩
    have : IsProbabilityMeasure (μ.map fun ω => x ω) :=
      (Measure.isProbabilityMeasure_map_iff hm).mpr inferInstance
    refine Measure.ext_of_charFun (funext fun ξ => ?_)
    rw [hchar, hgauss, h]

lemma integral_abs_le_lp_norm [IsProbabilityMeasure μ] (z : Lp ℝ 2 μ) : ∫ ω, |z ω| ∂μ ≤ ‖z‖ := by
  have hm := Lp.aestronglyMeasurable z
  have h1 : ∫ ω, |z ω| ∂μ = (eLpNorm z 1 μ).toReal := by
    rw [eLpNorm_one_eq_lintegral_enorm hm, ← integral_norm_eq_lintegral_enorm hm]
    rfl
  rw [h1, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top z)
    (eLpNorm_le_eLpNorm_of_exponent_le one_le_two)

lemma lp_integrable [IsProbabilityMeasure μ] (z : Lp ℝ 2 μ) : Integrable (fun ω => z ω) μ :=
  (Lp.memLp z).integrable (by norm_num)

lemma integrable_exp_lp [IsProbabilityMeasure μ] (x : Lp ℝ 2 μ) (ξ : ℝ) :
    Integrable (fun ω => Complex.exp (Complex.I * ((ξ * x ω : ℝ) : ℂ))) μ := by
  have hm := Lp.aestronglyMeasurable x
  refine Integrable.of_bound (C := 1) ?_ (ae_of_all _ fun ω => ?_)
  · exact (by fun_prop : Continuous fun y : ℝ => Complex.exp (Complex.I * ((ξ * y : ℝ) : ℂ)))
      |>.comp_aestronglyMeasurable hm
  · rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

/-- The characteristic function at a fixed frequency is Lipschitz on `L²`. -/
lemma norm_charFun_sub_le [IsProbabilityMeasure μ] (x y : Lp ℝ 2 μ) (ξ : ℝ) :
    ‖(∫ ω, Complex.exp (Complex.I * ((ξ * x ω : ℝ) : ℂ)) ∂μ) -
      ∫ ω, Complex.exp (Complex.I * ((ξ * y ω : ℝ) : ℂ)) ∂μ‖ ≤ |ξ| * ‖x - y‖ := by
  rw [← integral_sub (integrable_exp_lp x ξ) (integrable_exp_lp y ξ)]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hpt : ∀ a b : ℝ, ‖Complex.exp (Complex.I * ((ξ * a : ℝ) : ℂ)) -
      Complex.exp (Complex.I * ((ξ * b : ℝ) : ℂ))‖ ≤ |ξ| * |a - b| := by
    intro a b
    have hfac : Complex.exp (Complex.I * ((ξ * a : ℝ) : ℂ)) -
        Complex.exp (Complex.I * ((ξ * b : ℝ) : ℂ)) =
        Complex.exp (((ξ * b : ℝ) : ℂ) * Complex.I) *
          (Complex.exp (Complex.I * ((ξ * (a - b) : ℝ) : ℂ)) - 1) := by
      rw [mul_sub, ← Complex.exp_add, mul_one]
      congr 2 <;> push_cast <;> ring
    rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, ← abs_mul]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  have hint : Integrable (fun ω => |ξ| * |(x - y : Lp ℝ 2 μ) ω|) μ :=
    ((lp_integrable (x - y)).abs).const_mul _
  calc ∫ ω, ‖Complex.exp (Complex.I * ((ξ * x ω : ℝ) : ℂ)) -
        Complex.exp (Complex.I * ((ξ * y ω : ℝ) : ℂ))‖ ∂μ
      ≤ ∫ ω, |ξ| * |(x - y : Lp ℝ 2 μ) ω| ∂μ := by
        refine integral_mono_ae ((integrable_exp_lp x ξ).sub (integrable_exp_lp y ξ)).norm hint ?_
        filter_upwards [Lp.coeFn_sub x y] with ω hω
        rw [hω, Pi.sub_apply]
        exact hpt _ _
    _ = |ξ| * ∫ ω, |(x - y : Lp ℝ 2 μ) ω| ∂μ := integral_const_mul _ _
    _ ≤ |ξ| * ‖x - y‖ := mul_le_mul_of_nonneg_left (integral_abs_le_lp_norm _) (abs_nonneg _)

lemma isClosed_isGaussL2 [IsProbabilityMeasure μ] : IsClosed {x : Lp ℝ 2 μ | IsGaussL2 x} := by
  have hset : {x : Lp ℝ 2 μ | IsGaussL2 x} = ⋂ ξ : ℝ, {x : Lp ℝ 2 μ |
      ∫ ω, Complex.exp (Complex.I * ((ξ * x ω : ℝ) : ℂ)) ∂μ =
        Complex.exp (((-(‖x‖ ^ 2 * ξ ^ 2 / 2) : ℝ) : ℂ))} := by
    ext x
    simp only [mem_iInter]
    exact isGaussL2_iff_charFun x
  rw [hset]
  refine isClosed_iInter fun ξ => isClosed_eq ?_ (by fun_prop)
  refine (LipschitzWith.of_dist_le_mul (K := ‖ξ‖₊) fun x y => ?_).continuous
  rw [dist_eq_norm, dist_eq_norm]
  exact norm_charFun_sub_le x y ξ

/-- A closed subspace contains the Bochner integrals of its elements. -/
lemma bochnerIntegral_mem_closedSubmodule {α H : Type*} [MeasurableSpace α] {ρ : Measure α}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (S : Submodule ℝ H)
    (hS : IsClosed (S : Set H)) {f : α → H} (hf : ∀ᵐ a ∂ρ, f a ∈ S) : ∫ a, f a ∂ρ ∈ S := by
  by_cases hint : Integrable f ρ
  · have : CompleteSpace S := hS.completeSpace_coe
    rw [← Submodule.orthogonal_orthogonal S, Submodule.mem_orthogonal]
    intro u hu
    rw [← integral_inner hint u]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hf] with a ha
    exact Submodule.inner_left_of_mem_orthogonal ha hu
  · rw [integral_undef hint]
    exact S.zero_mem

/-- The inner product of two Bochner integrals. -/
lemma inner_integral_integral {α β H : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ρ : Measure α} {σ : Measure β} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : α → H} {h : β → H} (hf : Integrable f ρ) (hh : Integrable h σ) :
    inner ℝ (∫ a, f a ∂ρ) (∫ b, h b ∂σ) = ∫ a, ∫ b, inner ℝ (f a) (h b) ∂σ ∂ρ := by
  rw [real_inner_comm, ← integral_inner hf]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  dsimp only
  rw [real_inner_comm, ← integral_inner hh]

/-! ### Families -/

variable {ι : Type*} {T : Set ι} {C : ι → ι → ℝ} {F : ι → Lp ℝ 2 μ}

/-- The finite combinations of a centered Gaussian family with values in `L²`. -/
lemma gaussianFamily_isGaussL2_sum
    (h : IsCenteredGaussianFamily μ T C (fun p ω => F p ω)) {n : ℕ} (x : Fin n → ι) (c : Fin n → ℝ)
    (hx : ∀ i, x i ∈ T) :
    IsGaussL2 (∑ i, c i • F (x i)) ∧
      ‖∑ i, c i • F (x i)‖ ^ 2 = ∑ i, ∑ j, c i * c j * C (x i) (x j) := by
  obtain ⟨v, hv, hL⟩ := h n x c hx
  have hL' := hL.congr (lp_coeFn_sum_smul Finset.univ c fun i => F (x i))
  obtain ⟨h1, h2⟩ := isGaussL2_of_hasLaw hL'
  exact ⟨h1, h2.trans hv⟩

/-- For a symmetric covariance the inner products are the covariances. -/
lemma gaussianFamily_inner_eq
    (h : IsCenteredGaussianFamily μ T C (fun p ω => F p ω)) {p q : ι} (hp : p ∈ T) (hq : q ∈ T)
    (hsym : C p q = C q p) : inner ℝ (F p) (F q) = C p q := by
  have h2 := (gaussianFamily_isGaussL2_sum h ![p, q] ![1, 1] (by intro i; fin_cases i <;> simpa)).2
  have hp1 := (gaussianFamily_isGaussL2_sum h ![p] ![1] (by intro i; fin_cases i; simpa)).2
  have hq1 := (gaussianFamily_isGaussL2_sum h ![q] ![1] (by intro i; fin_cases i; simpa)).2
  simp only [Fin.sum_univ_two, Fin.sum_univ_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_smul, one_mul, Matrix.cons_val_fin_one] at h2 hp1 hq1
  rw [norm_add_sq_real, hp1, hq1] at h2
  linarith

/-- Elements of the closed span of a centered Gaussian family are Gaussian. -/
lemma gaussianFamily_isGaussL2_of_mem_closure [IsProbabilityMeasure μ]
    (h : IsCenteredGaussianFamily μ T C (fun p ω => F p ω)) {z : Lp ℝ 2 μ}
    (hz : z ∈ (Submodule.span ℝ (F '' T)).topologicalClosure) : IsGaussL2 z := by
  have hsub : ((Submodule.span ℝ (F '' T)).topologicalClosure : Set (Lp ℝ 2 μ)) ⊆
      {x : Lp ℝ 2 μ | IsGaussL2 x} := by
    rw [Submodule.topologicalClosure_coe]
    refine closure_minimal (fun x hx => ?_) isClosed_isGaussL2
    obtain ⟨n, c, y, rfl⟩ := Submodule.mem_span_set'.mp hx
    choose p hpT hpy using fun i => (y i).2
    have hsum := (gaussianFamily_isGaussL2_sum h p c hpT).1
    simp only [hpy] at hsum
    exact hsum
  exact hsub hz

/-- A family in a subspace of Gaussian elements is a centered Gaussian family. -/
lemma isCenteredGaussianFamily_of_mem {S : Submodule ℝ (Lp ℝ 2 μ)} (hS : ∀ z ∈ S, IsGaussL2 z)
    {κ : Type*} {T' : Set κ} {R : κ → Lp ℝ 2 μ} (hR : ∀ k ∈ T', R k ∈ S) {C' : κ → κ → ℝ}
    (hC : ∀ j ∈ T', ∀ k ∈ T', inner ℝ (R j) (R k) = C' j k) :
    IsCenteredGaussianFamily μ T' C' (fun k ω => R k ω) := by
  intro n x c hx
  have hmem : ∑ i, c i • R (x i) ∈ S := S.sum_mem fun i _ => S.smul_mem _ (hR _ (hx i))
  refine ⟨‖∑ i, c i • R (x i)‖₊ ^ 2, ?_, ?_⟩
  · push_cast
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right, hC _ (hx i) _ (hx j)]
    ring
  · exact (hS _ hmem).congr (lp_coeFn_sum_smul Finset.univ c fun i => R (x i)).symm

/-- Multiplication by deterministic factors. -/
lemma gaussianFamily_const_mul {Y : ι → Ω → ℝ} (h : IsCenteredGaussianFamily μ T C Y)
    (a : ι → ℝ) :
    IsCenteredGaussianFamily μ T (fun p q => a p * a q * C p q) (fun p ω => a p * Y p ω) := by
  intro n x c hx
  obtain ⟨v, hv, hL⟩ := h n x (fun i => c i * a (x i)) hx
  refine ⟨v, hv.trans ?_, ?_⟩
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  · refine hL.congr (ae_of_all _ fun ω => Finset.sum_congr rfl fun i _ => ?_)
    ring

end HardSphereFluctuations.Proofs.BulkField.Growth
