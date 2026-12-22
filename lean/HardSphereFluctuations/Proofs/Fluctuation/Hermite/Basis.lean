-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Fluctuation.Hermite.Ladder
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
import HardSphereFluctuations.Proofs.BulkField.Features.Analysis
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

/-!
# The Hermite functions are an orthonormal basis of `L²(ℝ³)`

Orthogonality and the norms follow from the ladder relations by partial integration. A function that is orthogonal
to all Hermite functions is orthogonal to all products of polynomials with the Gaussian. So the Fourier transform of
its product with the Gaussian vanishes, and it is zero.
-/

namespace HardSphereFluctuations.Proofs.Fluctuation.HermiteAux

open scoped BigOperators LineDeriv SchwartzMap ENNReal
open MeasureTheory Filter Topology

/-- `L²(ℝ³)`. -/
noncomputable abbrev LTwo := Lp ℝ 2 (volume : Measure Vec3)

/-- The class of a Schwartz function in `L²`. -/
noncomputable def cl : 𝓢(Vec3, ℝ) →ₗ[ℝ] LTwo := (SchwartzMap.toLpCLM ℝ ℝ 2 volume).toLinearMap

lemma cl_coe (f : 𝓢(Vec3, ℝ)) : ⇑(cl f) =ᵐ[volume] f := f.coeFn_toLp 2 volume

lemma inner_cl (f g : 𝓢(Vec3, ℝ)) : inner ℝ (cl f) (cl g) = ∫ x, f x * g x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [cl_coe f, cl_coe g] with x hf hg
  rw [hf, hg, RCLike.inner_apply, conj_trivial, mul_comm]

lemma inner_cl_right (f : 𝓢(Vec3, ℝ)) (g : LTwo) : inner ℝ (cl f) g = ∫ x, f x * g x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [cl_coe f] with x hf
  rw [hf, RCLike.inner_apply, conj_trivial, mul_comm]

lemma norm_cl_sq (f : 𝓢(Vec3, ℝ)) : ‖cl f‖ ^ 2 = ∫ x, f x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_cl]
  exact integral_congr_ae (ae_of_all _ fun x => (sq (f x)).symm)

/-! ### Adjoints -/

lemma inner_mulX (i : Fin 3) (f g : 𝓢(Vec3, ℝ)) :
    inner ℝ (cl (mulX i f)) (cl g) = inner ℝ (cl f) (cl (mulX i g)) := by
  rw [inner_cl, inner_cl]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [mulX_apply]; ring

lemma inner_dX (i : Fin 3) (f g : 𝓢(Vec3, ℝ)) :
    inner ℝ (cl (dX i f)) (cl g) = -inner ℝ (cl f) (cl (dX i g)) := by
  rw [inner_cl, inner_cl, dX_eq, dX_eq, SchwartzMap.integral_mul_lineDerivOp_right_eq_neg_left, neg_neg]

lemma inner_up (i : Fin 3) (f g : 𝓢(Vec3, ℝ)) :
    inner ℝ (cl (up i f)) (cl g) = inner ℝ (cl f) (cl (dn i g)) := by
  have h1 : cl (up i f) = cl (mulX i f) - cl (dX i f) := by rw [← map_sub]; rfl
  have h2 : cl (dn i g) = cl (mulX i g) + cl (dX i g) := by rw [← map_add]; rfl
  rw [h1, h2, inner_sub_left, inner_add_right, inner_mulX, inner_dX, sub_neg_eq_add]

lemma inner_dn (i : Fin 3) (f g : 𝓢(Vec3, ℝ)) :
    inner ℝ (cl (dn i f)) (cl g) = inner ℝ (cl f) (cl (up i g)) := by
  rw [real_inner_comm, ← inner_up, real_inner_comm]

lemma inner_up_dn (i : Fin 3) (f g : 𝓢(Vec3, ℝ)) :
    inner ℝ (cl (up i (dn i f))) (cl g) = inner ℝ (cl f) (cl (up i (dn i g))) := by
  rw [inner_up, inner_dn]

/-! ### Orthonormality -/

lemma up_dn_hS (i : Fin 3) (j : Fin 3 → ℕ) : up i (dn i (hS j)) = (2 * (j i : ℝ)) • hS j := by
  rw [dn_hS, map_smul, up_hS, smul_smul]
  by_cases h : j i = 0
  · simp [h]
  · have h1 : 1 ≤ j i := Nat.one_le_iff_ne_zero.mpr h
    have e : j - Pi.single i 1 + Pi.single i 1 = j := by
      funext l
      by_cases hl : l = i
      · subst hl; simp [h1]
      · simp [hl]
    have e2 : (((j - Pi.single i 1 : Fin 3 → ℕ) i : ℕ) : ℝ) + 1 = j i := by
      have := congrFun e i
      simp only [Pi.add_apply, Pi.single_eq_same] at this
      exact_mod_cast this
    rw [e, e2, Real.mul_self_sqrt (by positivity)]

lemma dn_up_hS (i : Fin 3) (j : Fin 3 → ℕ) : dn i (up i (hS j)) = (2 * ((j i : ℝ) + 1)) • hS j := by
  have e : j + Pi.single i 1 - Pi.single i 1 = j := by funext l; simp
  have e2 : (((j + Pi.single i 1 : Fin 3 → ℕ) i : ℕ) : ℝ) = j i + 1 := by simp
  rw [up_hS, map_smul, dn_hS, smul_smul, e, e2, Real.mul_self_sqrt (by positivity)]

lemma inner_hS_of_ne {j k : Fin 3 → ℕ} (h : j ≠ k) : inner ℝ (cl (hS j)) (cl (hS k)) = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  have h1 := inner_up_dn i (hS j) (hS k)
  rw [up_dn_hS, up_dn_hS, map_smul, map_smul, real_inner_smul_left, real_inner_smul_right] at h1
  have h2 : ((j i : ℝ) - k i) * inner ℝ (cl (hS j)) (cl (hS k)) = 0 := by linear_combination h1 / 2
  refine (mul_eq_zero.mp h2).resolve_left ?_
  exact sub_ne_zero.mpr (by exact_mod_cast hi)

lemma integral_hermiteFn_zero_sq : ∫ t : ℝ, hermiteFn 0 t ^ 2 = 1 := by
  have h1 : ∀ t : ℝ, hermiteFn 0 t ^ 2 = (Real.sqrt Real.pi)⁻¹ * Real.exp (-1 * t ^ 2) := by
    intro t
    have h2 : cn 0 ^ 2 = (Real.sqrt Real.pi)⁻¹ := by
      unfold cn
      rw [inv_pow, Real.sq_sqrt (by positivity)]
      simp
    rw [hermiteFn_eq, mul_pow, mul_pow, h2, ← Real.exp_nat_mul]
    simp only [He, Polynomial.hermite_zero, map_one, one_pow, mul_one]
    congr 2
    push_cast; ring
  simp_rw [h1]
  rw [integral_const_mul, integral_gaussian, div_one, inv_mul_cancel₀]
  exact (Real.sqrt_pos.mpr Real.pi_pos).ne'

lemma inner_hS_zero : inner ℝ (cl (hS 0)) (cl (hS 0)) = 1 := by
  rw [inner_cl]
  have h : ∀ x : Vec3, hS 0 x * hS 0 x = ∏ i : Fin 3, hermiteFn 0 (x i) ^ 2 := by
    intro x
    rw [hS_apply, hermiteFn3, Finset.prod_pow, sq]; rfl
  simp_rw [h]
  rw [integral_fintype_prod_volume_eq_prod (fun _ : Fin 3 => fun t : ℝ => hermiteFn 0 t ^ 2)]
  simp [integral_hermiteFn_zero_sq]

lemma inner_hS_self (j : Fin 3 → ℕ) : inner ℝ (cl (hS j)) (cl (hS j)) = 1 := by
  refine index_induction (P := fun j => inner ℝ (cl (hS j)) (cl (hS j)) = 1) inner_hS_zero ?_ j
  intro j i ih
  have h1 := inner_up i (hS j) (up i (hS j))
  rw [dn_up_hS, map_smul, real_inner_smul_right, ih, up_hS, map_smul, real_inner_smul_left,
    real_inner_smul_right, ← mul_assoc, Real.mul_self_sqrt (by positivity)] at h1
  have h2 : (2 * ((j i : ℝ) + 1)) ≠ 0 := by positivity
  exact mul_left_cancel₀ h2 h1

lemma inner_hS (j k : Fin 3 → ℕ) : inner ℝ (cl (hS j)) (cl (hS k)) = if j = k then 1 else 0 := by
  split_ifs with h
  · subst h; exact inner_hS_self j
  · exact inner_hS_of_ne h

lemma orthonormal_hS : Orthonormal ℝ (fun j : Fin 3 → ℕ => cl (hS j)) := by
  classical
  rw [orthonormal_iff_ite]
  intro j k
  rw [inner_hS]

lemma norm_cl_hS (j : Fin 3 → ℕ) : ‖cl (hS j)‖ = 1 := orthonormal_hS.1 j

/-! ### Completeness -/

/-- The linear span of the Hermite functions. -/
noncomputable def hSpan : Submodule ℝ 𝓢(Vec3, ℝ) := Submodule.span ℝ (Set.range hS)

lemma hS_mem (j : Fin 3 → ℕ) : hS j ∈ hSpan := Submodule.subset_span ⟨j, rfl⟩

lemma mulX_mem (i : Fin 3) {f : 𝓢(Vec3, ℝ)} (hf : f ∈ hSpan) : mulX i f ∈ hSpan := by
  refine Submodule.span_induction (p := fun f _ => mulX i f ∈ hSpan) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨j, rfl⟩
    have h : mulX i (hS j) = (1 / 2 : ℝ) • (up i (hS j) + dn i (hS j)) := by
      ext x
      change _ = (1 / 2 : ℝ) * (up i (hS j) x + dn i (hS j) x)
      rw [up_apply, dn_apply, mulX_apply]; ring
    rw [h, up_hS, dn_hS]
    exact hSpan.smul_mem _ (hSpan.add_mem (hSpan.smul_mem _ (hS_mem _)) (hSpan.smul_mem _ (hS_mem _)))
  · rw [map_zero]; exact hSpan.zero_mem
  · intro f g _ _ hf hg
    rw [map_add]; exact hSpan.add_mem hf hg
  · intro a f _ hf
    rw [map_smul]; exact hSpan.smul_mem a hf

/-- Multiplication with `k · x`. -/
noncomputable def dotX (k : Vec3) : 𝓢(Vec3, ℝ) →ₗ[ℝ] 𝓢(Vec3, ℝ) := ∑ i : Fin 3, k i • mulX i

lemma dotX_apply (k : Vec3) (f : 𝓢(Vec3, ℝ)) (x : Vec3) : dotX k f x = dot3 k x * f x := by
  have h : dotX k f = k 0 • mulX 0 f + k 1 • mulX 1 f + k 2 • mulX 2 f := by
    simp [dotX, Fin.sum_univ_three]
  rw [h]
  change k 0 * mulX 0 f x + k 1 * mulX 1 f x + k 2 * mulX 2 f x = _
  simp only [mulX_apply, dot3, Fin.sum_univ_three]
  ring

lemma dotX_mem (k : Vec3) {f : 𝓢(Vec3, ℝ)} (hf : f ∈ hSpan) : dotX k f ∈ hSpan := by
  have h : dotX k f = ∑ i : Fin 3, k i • mulX i f := by simp [dotX]
  rw [h]
  exact hSpan.sum_mem fun i _ => hSpan.smul_mem _ (mulX_mem i hf)

lemma exists_dot_pow (k : Vec3) (n : ℕ) : ∃ f ∈ hSpan, ∀ x, f x = dot3 k x ^ n * hS 0 x := by
  induction n with
  | zero => exact ⟨hS 0, hS_mem 0, fun x => by simp⟩
  | succ n ih =>
    obtain ⟨f, hf, h⟩ := ih
    exact ⟨dotX k f, dotX_mem k hf, fun x => by rw [dotX_apply, h]; ring⟩

lemma inner_eq_zero_of_mem {g : LTwo} (hg : ∀ j, inner ℝ (cl (hS j)) g = 0) {f : 𝓢(Vec3, ℝ)}
    (hf : f ∈ hSpan) : inner ℝ (cl f) g = 0 := by
  refine Submodule.span_induction (p := fun f _ => inner ℝ (cl f) g = 0) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨j, rfl⟩; exact hg j
  · rw [map_zero, inner_zero_left]
  · intro f g _ _ hf hg
    rw [map_add, inner_add_left, hf, hg, add_zero]
  · intro a f _ hf
    rw [map_smul, real_inner_smul_left, hf, mul_zero]

lemma integral_dot_pow {g : LTwo} (hg : ∀ j, inner ℝ (cl (hS j)) g = 0) (k : Vec3) (n : ℕ) :
    ∫ x, dot3 k x ^ n * (hS 0 x * g x) = 0 := by
  obtain ⟨f, hf, h⟩ := exists_dot_pow k n
  have h1 := inner_eq_zero_of_mem hg hf
  rw [inner_cl_right] at h1
  rw [← h1]
  exact integral_congr_ae (ae_of_all _ fun x => by simp only [h]; ring)

lemma hS_zero_apply (x : Vec3) : hS 0 x = cn 0 ^ 3 * Real.exp (gaussExp x) := by
  rw [hS_apply, hermiteFn3_zero]

lemma cn_pos (n : ℕ) : 0 < cn n := by
  unfold cn
  have : 0 < Real.pi := Real.pi_pos
  positivity

lemma hS_zero_pos (x : Vec3) : 0 < hS 0 x := by
  rw [hS_zero_apply]
  have := cn_pos 0
  positivity

/-- A linear exponential times the Gaussian is a translated Gaussian. -/
lemma exp_mul_hS_zero (k x : Vec3) :
    Real.exp (dot3 k x) * hS 0 x = Real.exp (dot3 k k / 2) * hS 0 (x - k) := by
  have h : dot3 k x + gaussExp x = dot3 k k / 2 + gaussExp (x - k) := by
    simp only [dot3, gaussExp, Fin.sum_univ_three, Pi.sub_apply]; ring
  rw [hS_zero_apply, hS_zero_apply]
  calc Real.exp (dot3 k x) * (cn 0 ^ 3 * Real.exp (gaussExp x))
      = cn 0 ^ 3 * Real.exp (dot3 k x + gaussExp x) := by rw [Real.exp_add]; ring
    _ = _ := by rw [h, Real.exp_add]; ring

lemma memLp_exp_dot (k : Vec3) : MemLp (fun x : Vec3 => Real.exp (dot3 k x) * hS 0 x) 2 volume := by
  simp_rw [exp_mul_hS_zero]
  have h := (SchwartzMap.compSubConstCLM ℝ k (hS 0)).memLp 2 (volume : Measure Vec3)
  refine MemLp.const_mul (h.ae_eq (ae_of_all _ fun x => ?_)) _
  rw [SchwartzMap.compSubConstCLM_apply]

lemma dot3_continuous (k : Vec3) : Continuous fun x : Vec3 => dot3 k x := by
  unfold dot3; fun_prop

lemma memLp_exp_abs_dot (k : Vec3) :
    MemLp (fun x : Vec3 => Real.exp |dot3 k x| * hS 0 x) 2 volume := by
  refine ((memLp_exp_dot k).add (memLp_exp_dot (-k))).mono' ?_ (ae_of_all _ fun x => ?_)
  · exact ((Real.continuous_exp.comp (dot3_continuous k).abs).mul (hS 0).continuous).aestronglyMeasurable
  · have h0 := hS_zero_pos x
    have h1 : dot3 (-k) x = -dot3 k x := by simp [dot3, Finset.sum_neg_distrib]
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    change _ ≤ Real.exp (dot3 k x) * hS 0 x + Real.exp (dot3 (-k) x) * hS 0 x
    rw [h1, ← add_mul]
    exact mul_le_mul_of_nonneg_right (Real.exp_abs_le _) h0.le

/-- The Fourier transform of `ψ₀ g` vanishes for `g` orthogonal to all Hermite functions. -/
lemma fourier_eq_zero {g : LTwo} (hg : ∀ j, inner ℝ (cl (hS j)) g = 0) (k : Vec3) :
    fourierTransform3D (fun x => hS 0 x * g x) k = 0 := by
  set G : Vec3 → ℝ := fun x => hS 0 x * g x with hG
  have hGm : AEStronglyMeasurable G volume :=
    (hS 0).continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g)
  have hz : ∀ x : Vec3, Continuous fun x : Vec3 => -(Complex.I * (dot3 k x : ℂ)) := fun _ =>
    (continuous_const.mul (Complex.continuous_ofReal.comp (dot3_continuous k))).neg
  have hzn : ∀ x : Vec3, ‖-(Complex.I * (dot3 k x : ℂ))‖ = |dot3 k x| := fun x => by
    rw [norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hexp : ∀ x : Vec3, HasSum (fun n : ℕ => |dot3 k x| ^ n / n.factorial) (Real.exp |dot3 k x|) :=
    fun x => by rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp _
  have h := hasSum_integral_of_dominated_convergence (μ := (volume : Measure Vec3))
    (F := fun (n : ℕ) (x : Vec3) => (-(Complex.I * (dot3 k x : ℂ))) ^ n / (n.factorial : ℂ) * (G x : ℂ))
    (f := fun x => Complex.exp (-(Complex.I * (dot3 k x : ℂ))) * (G x : ℂ))
    (fun n x => |dot3 k x| ^ n / n.factorial * |G x|)
    (fun n => (((hz 0).pow n).div_const _).aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hGm))
    (fun n => ae_of_all _ fun x => by
      rw [norm_mul, norm_div, norm_pow, hzn, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs])
    (ae_of_all _ fun x => ((hexp x).mul_right _).summable)
    (by
      have h1 : (fun x => ∑' n : ℕ, |dot3 k x| ^ n / n.factorial * |G x|) =
          fun x => (Real.exp |dot3 k x| * hS 0 x) * |g x| := by
        funext x
        rw [((hexp x).mul_right _).tsum_eq, hG, abs_mul, abs_of_pos (hS_zero_pos x), mul_assoc]
      rw [h1]
      exact (memLp_exp_abs_dot k).integrable_mul (Lp.memLp g).norm)
    (ae_of_all _ fun x => by
      have h1 : HasSum (fun n : ℕ => (-(Complex.I * (dot3 k x : ℂ))) ^ n / (n.factorial : ℂ))
          (Complex.exp (-(Complex.I * (dot3 k x : ℂ)))) := by
        rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.expSeries_div_hasSum_exp _
      exact h1.mul_right _)
  have h0 : ∀ n : ℕ, ∫ x : Vec3, (-(Complex.I * (dot3 k x : ℂ))) ^ n / (n.factorial : ℂ) * (G x : ℂ) = 0 := by
    intro n
    have h1 : ∀ x : Vec3, (-(Complex.I * (dot3 k x : ℂ))) ^ n / (n.factorial : ℂ) * (G x : ℂ) =
        (-Complex.I) ^ n / (n.factorial : ℂ) * ((dot3 k x ^ n * (hS 0 x * g x) : ℝ) : ℂ) := by
      intro x
      rw [show -(Complex.I * (dot3 k x : ℂ)) = -Complex.I * (dot3 k x : ℂ) by ring, mul_pow]
      push_cast [hG]; ring
    simp_rw [h1]
    rw [integral_const_mul, integral_complex_ofReal, integral_dot_pow hg]
    simp
  simp_rw [h0] at h
  exact (hasSum_zero.unique h).symm

theorem eq_zero_of_orthogonal {g : LTwo} (hg : ∀ j, inner ℝ (cl (hS j)) g = 0) : g = 0 := by
  have h1 : Integrable (fun x => hS 0 x * g x) volume :=
    ((hS 0).memLp 2 volume).integrable_mul (Lp.memLp g)
  have h2 : MemLp (fun x => hS 0 x * g x) 2 volume := by
    have h3 : MemLp (⇑(hS 0) • ⇑g) 2 volume :=
      MemLp.smul ((hS 0).memLp ⊤ volume) (Lp.memLp g)
    exact h3
  have h3 := BulkField.FeatureAux.ft_plancherel h1 h2
  simp only [fourier_eq_zero hg, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    integral_zero, mul_zero] at h3
  have h4 := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) h2.integrable_sq).mp h3.symm
  rw [Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [h4] with x hx
  have h5 : hS 0 x * g x = 0 := by simpa using hx
  exact (mul_eq_zero.mp h5).resolve_left (hS_zero_pos x).ne'

/-- The Hermite functions as a Hilbert basis of `L²`. -/
noncomputable def hBasis : HilbertBasis (Fin 3 → ℕ) ℝ LTwo :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_hS (by
    rw [Submodule.eq_bot_iff]
    intro g hg
    exact eq_zero_of_orthogonal fun j =>
      (Submodule.mem_orthogonal _ g).mp hg _ (Submodule.subset_span ⟨j, rfl⟩))

/-- The coefficient of `f` at `ψ_j`. -/
noncomputable def coef (f : 𝓢(Vec3, ℝ)) (j : Fin 3 → ℕ) : ℝ := inner ℝ (cl (hS j)) (cl f)

theorem hasSum_coef (f : 𝓢(Vec3, ℝ)) : HasSum (fun j => coef f j • cl (hS j)) (cl f) := by
  have h := hBasis.hasSum_repr (cl f)
  have h1 : ∀ j, hBasis j = cl (hS j) := fun j =>
    congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot orthonormal_hS _) j
  simp only [HilbertBasis.repr_apply_apply, h1] at h
  exact h

/-! ### Decay of the coefficients -/

/-- The operator with the eigenvalue `1 + |j|` at `ψ_j`. -/
noncomputable def numOp : 𝓢(Vec3, ℝ) →ₗ[ℝ] 𝓢(Vec3, ℝ) :=
  LinearMap.id + (1 / 2 : ℝ) • ∑ i : Fin 3, up i ∘ₗ dn i

/-- `1 + |j|`. -/
noncomputable def wt (j : Fin 3 → ℕ) : ℝ := 1 + ((j 0 + j 1 + j 2 : ℕ) : ℝ)

lemma one_le_wt (j : Fin 3 → ℕ) : 1 ≤ wt j := by
  unfold wt; exact le_add_of_nonneg_right (Nat.cast_nonneg _)

lemma wt_pos (j : Fin 3 → ℕ) : 0 < wt j := zero_lt_one.trans_le (one_le_wt j)

lemma numOp_eq (f : 𝓢(Vec3, ℝ)) : numOp f =
    f + (1 / 2 : ℝ) • (up 0 (dn 0 f) + up 1 (dn 1 f) + up 2 (dn 2 f)) := by
  simp [numOp, Fin.sum_univ_three]

lemma coef_up_dn (i : Fin 3) (f : 𝓢(Vec3, ℝ)) (j : Fin 3 → ℕ) :
    coef (up i (dn i f)) j = 2 * (j i : ℝ) * coef f j := by
  unfold coef
  rw [← inner_up_dn, up_dn_hS, map_smul, real_inner_smul_left]

lemma coef_numOp (f : 𝓢(Vec3, ℝ)) (j : Fin 3 → ℕ) : coef (numOp f) j = wt j * coef f j := by
  have h : coef (numOp f) j = coef f j + (1 / 2 : ℝ) *
      (coef (up 0 (dn 0 f)) j + coef (up 1 (dn 1 f)) j + coef (up 2 (dn 2 f)) j) := by
    unfold coef
    rw [numOp_eq, map_add, map_smul, map_add, map_add, inner_add_right, real_inner_smul_right,
      inner_add_right, inner_add_right]
  rw [h, coef_up_dn, coef_up_dn, coef_up_dn]
  unfold wt
  push_cast; ring

lemma coef_numOp_pow (f : 𝓢(Vec3, ℝ)) (n : ℕ) (j : Fin 3 → ℕ) :
    coef ((numOp ^ n) f) j = wt j ^ n * coef f j := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Module.End.mul_apply, coef_numOp, ih]; ring

theorem coef_decay (f : 𝓢(Vec3, ℝ)) (n : ℕ) (j : Fin 3 → ℕ) :
    |coef f j| ≤ ‖cl ((numOp ^ n) f)‖ * (wt j ^ n)⁻¹ := by
  have h0 : 0 < wt j ^ n := pow_pos (wt_pos j) n
  have h1 : |coef ((numOp ^ n) f) j| ≤ ‖cl ((numOp ^ n) f)‖ := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [norm_cl_hS, one_mul]
  rw [coef_numOp_pow, abs_mul, abs_of_pos h0] at h1
  rw [← div_eq_mul_inv, le_div_iff₀ h0, mul_comm]
  exact h1

end HardSphereFluctuations.Proofs.Fluctuation.HermiteAux
