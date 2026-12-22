-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Fluctuation.Hermite.Basis
import HardSphereFluctuations.Proofs.BulkField.Features.Analysis
import HardSphereFluctuations.Proofs.FluidAndCoupling
import Mathlib.MeasureTheory.Integral.MeanInequalities

@[expose] public section

/-!
# Hermite functions in `H⁵(ℝ³)`

The square of the norm in `H⁵` is at most `‖f‖ ‖(1 - Δ)⁵ f‖` with norms in `L²`. By the ladder relations
`‖(1 - Δ)ⁿ ψ_j‖ ≤ C (1 + |j|)ⁿ`. So a series that converges in `L²`, with summable terms `(1 - Δ)⁵ u_i`, converges
in `H⁵`.
-/

namespace HardSphereFluctuations.Proofs.Fluctuation.HermiteAux

open scoped BigOperators SchwartzMap ENNReal
open MeasureTheory Filter Topology

/-- The square of the norm in `H⁵(ℝ³)`. -/
noncomputable def h5 (f : 𝓢(Vec3, ℝ)) : ℝ :=
  (2 * Real.pi) ^ (-(3 : ℝ)) * ∫ k : Vec3, (1 + normSq3 k) ^ 5 * ‖fourierTransform3D (fun x => f x) k‖ ^ 2

lemma normSq3_nonneg_h (k : Vec3) : 0 ≤ normSq3 k := by
  unfold normSq3 dot3
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (k i)

lemma h5_nonneg (f : 𝓢(Vec3, ℝ)) : 0 ≤ h5 f := by
  have h : 0 < Real.pi := Real.pi_pos
  refine mul_nonneg (by positivity) (integral_nonneg fun k => ?_)
  have := normSq3_nonneg_h k
  positivity

lemma h5_zero : h5 0 = 0 := by
  simp [h5, fourierTransform3D]

/-! ### The operator `1 - Δ` -/

/-- The operator `1 - Δ`. -/
noncomputable def opD : 𝓢(Vec3, ℝ) →ₗ[ℝ] 𝓢(Vec3, ℝ) := LinearMap.id - ∑ i : Fin 3, dX i ∘ₗ dX i

lemma opD_eq (f : 𝓢(Vec3, ℝ)) : opD f = f - dX 0 (dX 0 f) - dX 1 (dX 1 f) - dX 2 (dX 2 f) := by
  simp only [opD, Fin.sum_univ_three, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.add_apply,
    LinearMap.comp_apply]
  abel

lemma ft_sub_S (f g : 𝓢(Vec3, ℝ)) (k : Vec3) : fourierTransform3D (fun x => (f - g) x) k =
    fourierTransform3D (fun x => f x) k - fourierTransform3D (fun x => g x) k :=
  BulkField.FeatureAux.ft_sub (f.integrable (μ := volume)) (g.integrable (μ := volume)) k

lemma ft_dX_dX (i : Fin 3) (f : 𝓢(Vec3, ℝ)) (k : Vec3) :
    fourierTransform3D (fun x => dX i (dX i f) x) k = -((k i : ℂ) ^ 2 * fourierTransform3D (fun x => f x) k) := by
  have h1 : fourierTransform3D (fun x => dX i (dX i f) x) k =
      Complex.I * (k i : ℂ) * fourierTransform3D (fun x => dX i f x) k :=
    BulkField.FeatureAux.ft_partial (dX i f) i k
  have h2 : fourierTransform3D (fun x => dX i f x) k =
      Complex.I * (k i : ℂ) * fourierTransform3D (fun x => f x) k :=
    BulkField.FeatureAux.ft_partial f i k
  rw [h1, h2]
  linear_combination ((k i : ℂ) ^ 2 * fourierTransform3D (fun x => f x) k) * Complex.I_sq

lemma ft_opD (f : 𝓢(Vec3, ℝ)) (k : Vec3) : fourierTransform3D (fun x => opD f x) k =
    ((1 + normSq3 k : ℝ) : ℂ) * fourierTransform3D (fun x => f x) k := by
  rw [opD_eq, ft_sub_S, ft_sub_S, ft_sub_S, ft_dX_dX, ft_dX_dX, ft_dX_dX]
  simp only [normSq3, dot3, Fin.sum_univ_three]
  push_cast; ring

lemma ft_opD_pow (n : ℕ) (f : 𝓢(Vec3, ℝ)) (k : Vec3) : fourierTransform3D (fun x => (opD ^ n) f x) k =
    (((1 + normSq3 k) ^ n : ℝ) : ℂ) * fourierTransform3D (fun x => f x) k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ft_opD, ih]
    push_cast; ring

/-! ### The interpolation inequality -/

lemma integral_mul_le_sqrt {f g : Vec3 → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    ∫ x, f x * g x ≤ Real.sqrt (∫ x, f x ^ 2) * Real.sqrt (∫ x, g x ^ 2) := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := (volume : Measure Vec3)) Real.HolderConjugate.two_two
    (ae_of_all _ hf0) (ae_of_all _ hg0) (by simpa using hf) (by simpa using hg)
  simpa only [Real.rpow_ofNat, ← Real.sqrt_eq_rpow] using h

lemma ft_memLp (f : 𝓢(Vec3, ℝ)) : MemLp (fun k => ‖fourierTransform3D (fun x => f x) k‖) 2 volume := by
  have h1 := f.integrable (μ := (volume : Measure Vec3))
  have h2 := BulkField.FeatureAux.ft_sq_integrable h1 (f.memLp 2)
  exact (memLp_two_iff_integrable_sq (BulkField.FeatureAux.ft_continuous h1).norm.aestronglyMeasurable).mpr h2

lemma ft_norm (f : 𝓢(Vec3, ℝ)) :
    (2 * Real.pi) ^ (-(3 : ℝ)) * ∫ k, ‖fourierTransform3D (fun x => f x) k‖ ^ 2 = ‖cl f‖ ^ 2 := by
  rw [norm_cl_sq]
  exact BulkField.FeatureAux.ft_plancherel (f.integrable (μ := volume)) (f.memLp 2)

/-- `‖f‖²` in `H⁵` is at most `‖f‖ ‖(1 - Δ)⁵ f‖`. -/
theorem h5_le (f : 𝓢(Vec3, ℝ)) : h5 f ≤ ‖cl f‖ * ‖cl ((opD ^ 5) f)‖ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  set c : ℝ := (2 * Real.pi) ^ (-(3 : ℝ)) with hc
  have hc0 : 0 ≤ c := by positivity
  set a := fun k : Vec3 => ‖fourierTransform3D (fun x => f x) k‖ with ha
  set b := fun k : Vec3 => ‖fourierTransform3D (fun x => (opD ^ 5) f x) k‖ with hb
  have h1 : ∀ k : Vec3, (1 + normSq3 k) ^ 5 * a k ^ 2 = a k * b k := by
    intro k
    have h0 := normSq3_nonneg_h k
    simp only [ha, hb]
    rw [ft_opD_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    ring
  have h2 := integral_mul_le_sqrt (fun k => norm_nonneg _) (fun k => norm_nonneg _) (ft_memLp f)
    (ft_memLp ((opD ^ 5) f))
  have h3 : ‖cl f‖ = Real.sqrt c * Real.sqrt (∫ k, a k ^ 2) := by
    rw [← Real.sqrt_mul hc0, hc, ft_norm, Real.sqrt_sq (norm_nonneg _)]
  have h4 : ‖cl ((opD ^ 5) f)‖ = Real.sqrt c * Real.sqrt (∫ k, b k ^ 2) := by
    rw [← Real.sqrt_mul hc0, hc, ft_norm, Real.sqrt_sq (norm_nonneg _)]
  calc h5 f = c * ∫ k, a k * b k := by
        unfold h5
        rw [← hc]
        congr 1
        exact integral_congr_ae (ae_of_all _ h1)
    _ ≤ c * (Real.sqrt (∫ k, a k ^ 2) * Real.sqrt (∫ k, b k ^ 2)) := mul_le_mul_of_nonneg_left h2 hc0
    _ = (Real.sqrt c * Real.sqrt c) * (Real.sqrt (∫ k, a k ^ 2) * Real.sqrt (∫ k, b k ^ 2)) := by
        rw [Real.mul_self_sqrt hc0]
    _ = ‖cl f‖ * ‖cl ((opD ^ 5) f)‖ := by rw [h3, h4]; ring

/-! ### Growth of the derivatives of the Hermite functions -/

/-- `A ψ_j` has a norm of at most `C (1 + |j|)^{p/2}` in `L²`. -/
def HasOrder (A : 𝓢(Vec3, ℝ) →ₗ[ℝ] 𝓢(Vec3, ℝ)) (p : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ j : Fin 3 → ℕ, ‖cl (A (hS j))‖ ≤ C * Real.sqrt (wt j) ^ p

lemma one_le_sqrt_wt (j : Fin 3 → ℕ) : 1 ≤ Real.sqrt (wt j) := Real.one_le_sqrt.mpr (one_le_wt j)

lemma HasOrder.mono {A : 𝓢(Vec3, ℝ) →ₗ[ℝ] 𝓢(Vec3, ℝ)} {p q : ℕ} (h : HasOrder A p) (hpq : p ≤ q) :
    HasOrder A q := by
  obtain ⟨C, hC, hb⟩ := h
  exact ⟨C, hC, fun j => (hb j).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_sqrt_wt j) hpq) hC)⟩

lemma HasOrder.sub {A B : 𝓢(Vec3, ℝ) →ₗ[ℝ] 𝓢(Vec3, ℝ)} {p : ℕ} (hA : HasOrder A p) (hB : HasOrder B p) :
    HasOrder (A - B) p := by
  obtain ⟨C, hC, h1⟩ := hA
  obtain ⟨C', hC', h2⟩ := hB
  refine ⟨C + C', add_nonneg hC hC', fun j => ?_⟩
  rw [LinearMap.sub_apply, map_sub, add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (h1 j) (h2 j))

lemma le_wt (i : Fin 3) (j : Fin 3 → ℕ) : (j i : ℝ) + 1 ≤ wt j := by
  unfold wt
  push_cast
  have h0 : ∀ l, (0 : ℝ) ≤ j l := fun l => Nat.cast_nonneg _
  have := h0 0; have := h0 1; have := h0 2
  fin_cases i <;> simp <;> linarith

lemma wt_sub_le (i : Fin 3) (j : Fin 3 → ℕ) : wt (j - Pi.single i 1) ≤ wt j := by
  unfold wt
  have h : ∀ l, (j - Pi.single i 1 : Fin 3 → ℕ) l ≤ j l := fun l => Nat.sub_le _ _
  have := h 0; have := h 1; have := h 2
  gcongr

lemma wt_add_le (i : Fin 3) (j : Fin 3 → ℕ) : wt (j + Pi.single i 1) ≤ 2 * wt j := by
  have h : wt (j + Pi.single i 1) = wt j + 1 := by
    unfold wt
    fin_cases i <;> simp <;> ring
  have := one_le_wt j
  linarith

lemma dX_hS (i : Fin 3) (j : Fin 3 → ℕ) : dX i (hS j) =
    (1 / 2 : ℝ) • (Real.sqrt (2 * j i) • hS (j - Pi.single i 1) -
      Real.sqrt (2 * (j i + 1)) • hS (j + Pi.single i 1)) := by
  rw [← dn_hS, ← up_hS]
  ext x
  change _ = (1 / 2 : ℝ) * (dn i (hS j) x - up i (hS j) x)
  rw [up_apply, dn_apply]; ring

lemma HasOrder.comp_dX {A : 𝓢(Vec3, ℝ) →ₗ[ℝ] 𝓢(Vec3, ℝ)} {p : ℕ} (h : HasOrder A p) (i : Fin 3) :
    HasOrder (A ∘ₗ dX i) (p + 1) := by
  obtain ⟨C, hC, hb⟩ := h
  refine ⟨Real.sqrt 2 * C * (1 + Real.sqrt 2 ^ p), by positivity, fun j => ?_⟩
  set w := Real.sqrt (wt j) with hw
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  have h1 : Real.sqrt (2 * j i) ≤ Real.sqrt 2 * w := by
    rw [hw, ← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by have := le_wt i j; linarith)
  have h2 : Real.sqrt (2 * (j i + 1)) ≤ Real.sqrt 2 * w := by
    rw [hw, ← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by have := le_wt i j; linarith)
  have h3 : ‖cl (A (hS (j - Pi.single i 1)))‖ ≤ C * w ^ p := by
    refine (hb _).trans ?_
    gcongr
    exact Real.sqrt_le_sqrt (wt_sub_le i j)
  have h4 : ‖cl (A (hS (j + Pi.single i 1)))‖ ≤ C * (Real.sqrt 2 * w) ^ p := by
    refine (hb _).trans ?_
    gcongr
    rw [hw, ← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (wt_add_le i j)
  rw [LinearMap.comp_apply, dX_hS, map_smul, map_sub, map_smul, map_smul, map_smul, map_sub, map_smul,
    map_smul, norm_smul]
  have h5 := norm_sub_le (Real.sqrt (2 * j i) • cl (A (hS (j - Pi.single i 1))))
    (Real.sqrt (2 * (j i + 1)) • cl (A (hS (j + Pi.single i 1))))
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)] at h5
  have h6 : Real.sqrt (2 * j i) * ‖cl (A (hS (j - Pi.single i 1)))‖ ≤ (Real.sqrt 2 * w) * (C * w ^ p) := by
    gcongr
  have h7 : Real.sqrt (2 * (j i + 1)) * ‖cl (A (hS (j + Pi.single i 1)))‖ ≤
      (Real.sqrt 2 * w) * (C * (Real.sqrt 2 * w) ^ p) := by
    gcongr
  have h8 : (Real.sqrt 2 * w) * (C * w ^ p) + (Real.sqrt 2 * w) * (C * (Real.sqrt 2 * w) ^ p) =
      Real.sqrt 2 * C * (1 + Real.sqrt 2 ^ p) * w ^ (p + 1) := by
    rw [mul_pow, pow_succ]; ring
  have h9 : ‖(1 / 2 : ℝ)‖ = 1 / 2 := by norm_num
  rw [h9, ← h8]
  have h10 := h5.trans (add_le_add h6 h7)
  have h11 := norm_nonneg (Real.sqrt (2 * j i) • cl (A (hS (j - Pi.single i 1))) -
    Real.sqrt (2 * (j i + 1)) • cl (A (hS (j + Pi.single i 1))))
  linarith

lemma HasOrder.comp_opD {A : 𝓢(Vec3, ℝ) →ₗ[ℝ] 𝓢(Vec3, ℝ)} {p : ℕ} (h : HasOrder A p) :
    HasOrder (A ∘ₗ opD) (p + 2) := by
  have e : A ∘ₗ opD = A - (A ∘ₗ dX 0) ∘ₗ dX 0 - (A ∘ₗ dX 1) ∘ₗ dX 1 - (A ∘ₗ dX 2) ∘ₗ dX 2 := by
    ext1 f
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, opD_eq, map_sub]
  rw [e]
  exact (((h.mono (by omega)).sub ((h.comp_dX 0).comp_dX 0)).sub ((h.comp_dX 1).comp_dX 1)).sub
    ((h.comp_dX 2).comp_dX 2)

lemma hasOrder_opD_pow (n : ℕ) : HasOrder (opD ^ n) (2 * n) := by
  induction n with
  | zero => exact ⟨1, zero_le_one, fun j => by simp [norm_cl_hS]⟩
  | succ n ih => rw [pow_succ]; exact ih.comp_opD

/-- `‖(1 - Δ)⁵ ψ_j‖ ≤ C (1 + |j|)⁵`. -/
theorem exists_opD_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ j : Fin 3 → ℕ, ‖cl ((opD ^ 5) (hS j))‖ ≤ C * wt j ^ 5 := by
  obtain ⟨C, hC, h⟩ := hasOrder_opD_pow 5
  refine ⟨C, hC, fun j => (h j).trans (le_of_eq ?_)⟩
  rw [pow_mul, Real.sq_sqrt (wt_pos j).le]

/-! ### Convergence of series -/

/-- A series that converges in `L²`, with summable terms `(1 - Δ)⁵ u_i`, converges in `H⁵`. -/
theorem tendsto_h5 {ι : Type*} {f : 𝓢(Vec3, ℝ)} {u : ι → 𝓢(Vec3, ℝ)} (h2 : HasSum (fun i => cl (u i)) (cl f))
    (hb : Summable fun i => ‖cl ((opD ^ 5) (u i))‖) :
    Tendsto (fun s : Finset ι => h5 (f - ∑ i ∈ s, u i)) atTop (𝓝 0) := by
  set K : ℝ := ‖cl ((opD ^ 5) f)‖ + ∑' i, ‖cl ((opD ^ 5) (u i))‖ with hK
  have h1 : ∀ s : Finset ι, h5 (f - ∑ i ∈ s, u i) ≤ ‖cl f - ∑ i ∈ s, cl (u i)‖ * K := by
    intro s
    refine (h5_le _).trans ?_
    have h3 : cl (f - ∑ i ∈ s, u i) = cl f - ∑ i ∈ s, cl (u i) := by rw [map_sub, map_sum]
    rw [h3]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [map_sub, map_sum, map_sub, map_sum]
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans ?_))
    exact hb.sum_le_tsum s fun i _ => norm_nonneg _
  have h4 : Tendsto (fun s : Finset ι => ‖cl f - ∑ i ∈ s, cl (u i)‖ * K) atTop (𝓝 0) := by
    have h5 : Tendsto (fun s : Finset ι => ∑ i ∈ s, cl (u i)) atTop (𝓝 (cl f)) := by
      simpa only [HasSum, SummationFilter.unconditional_filter] using h2
    have h6 := ((tendsto_const_nhds (x := cl f)).sub h5).norm.mul_const K
    simpa using h6
  exact squeeze_zero (fun s => h5_nonneg _) h1 h4

lemma summable_wt : Summable fun j : Fin 3 → ℕ => (wt j ^ 5)⁻¹ := by
  refine (hermite_series_summable_proof).congr fun j => ?_
  have h := wt_pos j
  change (wt j ^ 10)⁻¹ * wt j ^ 5 = _
  field_simp

/-- The terms `(1 - Δ)⁵` of the Hermite series are summable. -/
lemma summable_opD_coef (f : 𝓢(Vec3, ℝ)) : Summable fun j => ‖cl ((opD ^ 5) (coef f j • hS j))‖ := by
  obtain ⟨C, hC, hb⟩ := exists_opD_bound
  refine Summable.of_nonneg_of_le (fun j => norm_nonneg _) (fun j => ?_)
    (summable_wt.mul_left (‖cl ((numOp ^ 10) f)‖ * C))
  have h0 := wt_pos j
  rw [map_smul, map_smul, norm_smul, Real.norm_eq_abs]
  calc |coef f j| * ‖cl ((opD ^ 5) (hS j))‖
      ≤ (‖cl ((numOp ^ 10) f)‖ * (wt j ^ 10)⁻¹) * (C * wt j ^ 5) := by
        gcongr
        · exact coef_decay f 10 j
        · exact hb j
    _ = ‖cl ((numOp ^ 10) f)‖ * C * (wt j ^ 5)⁻¹ := by field_simp

end HardSphereFluctuations.Proofs.Fluctuation.HermiteAux
