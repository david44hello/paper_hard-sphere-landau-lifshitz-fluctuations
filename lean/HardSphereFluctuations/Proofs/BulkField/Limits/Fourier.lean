-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.RestFluid
public import HardSphereFluctuations.Proofs.EquilibriumFluidField
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import HardSphereFluctuations.Proofs.BulkHeatAndPath
import HardSphereFluctuations.Proofs.BulkSpatialFourier
import HardSphereFluctuations.Proofs.BulkVelocityHeatIntegral
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Fourier bounds for Schwartz tests and the time increments of the heat evolution

The transform of a Schwartz function has the moments `|k|² |φ̂|²` and `|k|⁴ |φ̂|²` in `L¹`. With the
Plancherel identity this bounds `‖e^{D (r + h) Δ} φ - e^{D r Δ} φ‖₂` by `C h (1 + r)^{-7/4}`.
-/

namespace HardSphereFluctuations.Proofs.BulkField

open scoped BigOperators NNReal LineDeriv
open MeasureTheory Filter Topology Set

lemma normSq3_nonneg_lim (k : Vec3) : 0 ≤ normSq3 k := by
  unfold normSq3 dot3
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

lemma continuous_normSq3_lim : Continuous normSq3 := by
  unfold normSq3 dot3
  fun_prop

lemma norm_phase_lim (θ : ℝ) : ‖Complex.exp (-(Complex.I * (θ : ℂ)))‖ = 1 := by
  rw [show -(Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

lemma continuous_phase_lim (k : Vec3) :
    Continuous (fun x : Vec3 => Complex.exp (-(Complex.I * (dot3 k x : ℂ)))) := by
  unfold dot3
  fun_prop

lemma integrable_phase_mul_lim {f : Vec3 → ℝ} (hf : Integrable f) (k : Vec3) :
    Integrable (fun x : Vec3 => Complex.exp (-(Complex.I * (dot3 k x : ℂ))) * (f x : ℂ)) := by
  refine hf.norm.mono' ((continuous_phase_lim k).aestronglyMeasurable.mul
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable))
    (ae_of_all _ fun x => ?_)
  rw [norm_mul, norm_phase_lim, one_mul, Complex.norm_real]

lemma fourierTransform3D_norm_le_lim (f : Vec3 → ℝ) (k : Vec3) :
    ‖fourierTransform3D f k‖ ≤ ∫ x : Vec3, |f x| := by
  unfold fourierTransform3D
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (ae_of_all _ fun x => ?_))
  dsimp only
  rw [norm_mul, norm_phase_lim, one_mul, Complex.norm_real, Real.norm_eq_abs]

lemma fourierTransform3D_continuous_lim {f : Vec3 → ℝ} (hf : Integrable f) :
    Continuous (fourierTransform3D f) := by
  unfold fourierTransform3D
  refine continuous_of_dominated (bound := fun x => |f x|)
    (fun k => (integrable_phase_mul_lim hf k).aestronglyMeasurable)
    (fun k => ae_of_all _ fun x => ?_) hf.norm (ae_of_all _ fun x => ?_)
  · rw [norm_mul, norm_phase_lim, one_mul, Complex.norm_real, Real.norm_eq_abs]
  · unfold dot3
    fun_prop

lemma fourierTransform3D_sub_lim {f g : Vec3 → ℝ} (hf : Integrable f) (hg : Integrable g)
    (k : Vec3) :
    fourierTransform3D (fun x => f x - g x) k = fourierTransform3D f k - fourierTransform3D g k := by
  unfold fourierTransform3D
  rw [← integral_sub (integrable_phase_mul_lim hf k) (integrable_phase_mul_lim hg k)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  push_cast
  ring

/-! ### Derivatives -/

lemma hasLineDerivAt_phase_lim (k x : Vec3) (i : Fin 3) :
    HasLineDerivAt ℝ (fun y : Vec3 => Complex.exp (-(Complex.I * (dot3 k y : ℂ))))
      (-(Complex.I * (k i : ℂ)) * Complex.exp (-(Complex.I * (dot3 k x : ℂ)))) x
      (Pi.single i (1 : ℝ)) := by
  unfold HasLineDerivAt
  have hdot : ∀ t : ℝ, dot3 k (x + t • Pi.single i (1 : ℝ)) = dot3 k x + t * k i := by
    intro t
    unfold dot3
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single i]
    · simp [mul_comm]
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  simp only [hdot]
  have h1 : HasDerivAt (fun t : ℝ => ((dot3 k x + t * k i : ℝ) : ℂ)) ((k i : ℝ) : ℂ) 0 := by
    refine HasDerivAt.ofReal_comp ?_
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (k i)).const_add (dot3 k x)
  have h2 := ((h1.const_mul Complex.I).neg).cexp
  convert h2 using 1
  simp
  ring

/-- The transform of a partial derivative. -/
lemma fourierTransform3D_lineDeriv_lim (φ : SchwartzMap Vec3 ℝ) (i : Fin 3) (k : Vec3) :
    fourierTransform3D (fun x => (∂_{(Pi.single i (1 : ℝ) : Vec3)} φ : SchwartzMap Vec3 ℝ) x) k =
      Complex.I * (k i : ℂ) * fourierTransform3D (fun x => φ x) k := by
  set ψ : SchwartzMap Vec3 ℝ := ∂_{(Pi.single i (1 : ℝ) : Vec3)} φ with hψ
  have hφi : Integrable (fun x : Vec3 => φ x) := φ.integrable
  have hψi : Integrable (fun x : Vec3 => ψ x) := ψ.integrable
  have hd : ∀ x : Vec3, HasLineDerivAt ℝ (fun y : Vec3 => ((φ y : ℝ) : ℂ)) ((ψ x : ℝ) : ℂ) x
      (Pi.single i (1 : ℝ)) := by
    intro x
    have h1 : HasLineDerivAt ℝ (fun y : Vec3 => φ y) (ψ x) x (Pi.single i (1 : ℝ)) := by
      rw [hψ, SchwartzMap.lineDerivOp_apply_eq_fderiv]
      exact (φ.hasFDerivAt x).hasLineDerivAt _
    exact HasDerivAt.ofReal_comp h1
  have hibp := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := (volume : Measure Vec3)) (B := ContinuousLinearMap.mul ℝ ℂ)
    (f := fun y : Vec3 => Complex.exp (-(Complex.I * (dot3 k y : ℂ))))
    (f' := fun x => -(Complex.I * (k i : ℂ)) * Complex.exp (-(Complex.I * (dot3 k x : ℂ))))
    (g := fun y : Vec3 => ((φ y : ℝ) : ℂ)) (g' := fun x => ((ψ x : ℝ) : ℂ))
    (v := Pi.single i (1 : ℝ))
    (by
      simp only [ContinuousLinearMap.mul_apply', mul_assoc]
      exact (integrable_phase_mul_lim hφi k).const_mul _)
    (by simpa only [ContinuousLinearMap.mul_apply'] using integrable_phase_mul_lim hψi k)
    (by simpa only [ContinuousLinearMap.mul_apply'] using integrable_phase_mul_lim hφi k)
    (fun x _ => hasLineDerivAt_phase_lim k x i) (fun x _ => hd x)
  simp only [ContinuousLinearMap.mul_apply', mul_assoc] at hibp
  rw [integral_const_mul] at hibp
  unfold fourierTransform3D
  rw [hibp]
  ring

/-! ### Moments of the transform of a Schwartz function -/

lemma schwartz_fourier_sq_integrable (φ : SchwartzMap Vec3 ℝ) :
    Integrable (fun k : Vec3 => ‖fourierTransform3D (fun x => φ x) k‖ ^ 2) :=
  (EqFluidField.fourierTransform3D_plancherel_L1_L2 (φ := fun x => φ x) φ.integrable
    (φ.memLp 2)).2.1

lemma schwartz_fourier_four_integrable (φ : SchwartzMap Vec3 ℝ) (i : Fin 3) :
    Integrable (fun k : Vec3 => (k i) ^ 4 * ‖fourierTransform3D (fun x => φ x) k‖ ^ 2) := by
  refine (schwartz_fourier_sq_integrable (∂_{(Pi.single i (1 : ℝ) : Vec3)}
    (∂_{(Pi.single i (1 : ℝ) : Vec3)} φ : SchwartzMap Vec3 ℝ))).congr (ae_of_all _ fun k => ?_)
  dsimp only
  rw [fourierTransform3D_lineDeriv_lim, fourierTransform3D_lineDeriv_lim]
  simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

lemma schwartz_fourier_lap_integrable (φ : SchwartzMap Vec3 ℝ) :
    Integrable (fun k : Vec3 => (normSq3 k) ^ 2 * ‖fourierTransform3D (fun x => φ x) k‖ ^ 2) := by
  have hc := fourierTransform3D_continuous_lim (f := fun x => φ x) φ.integrable
  refine ((integrable_finsetSum Finset.univ fun (i : Fin 3) _ =>
    schwartz_fourier_four_integrable φ i).const_mul 3).mono'
    (((continuous_normSq3_lim.pow 2).mul (hc.norm.pow 2)).aestronglyMeasurable)
    (ae_of_all _ fun k => ?_)
  rw [Real.norm_of_nonneg (by positivity), ← Finset.sum_mul, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  simp only [normSq3, dot3, Fin.sum_univ_three]
  nlinarith [sq_nonneg (k 0 ^ 2 - k 1 ^ 2), sq_nonneg (k 0 ^ 2 - k 2 ^ 2),
    sq_nonneg (k 1 ^ 2 - k 2 ^ 2)]

lemma schwartz_fourier_grad_integrable (φ : SchwartzMap Vec3 ℝ) :
    Integrable (fun k : Vec3 => normSq3 k * ‖fourierTransform3D (fun x => φ x) k‖ ^ 2) := by
  have hc := fourierTransform3D_continuous_lim (f := fun x => φ x) φ.integrable
  refine ((schwartz_fourier_sq_integrable φ).add (schwartz_fourier_lap_integrable φ)).mono'
    ((continuous_normSq3_lim.mul (hc.norm.pow 2)).aestronglyMeasurable) (ae_of_all _ fun k => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (normSq3_nonneg_lim k) (sq_nonneg _)), Pi.add_apply]
  have h := sq_nonneg ‖fourierTransform3D (fun x => φ x) k‖
  nlinarith [mul_nonneg h (sq_nonneg (normSq3 k - 1)), mul_nonneg h (sq_nonneg (normSq3 k))]

/-! ### The heat evolution -/

lemma heatEvol_zero_lim (φ : Vec3 → ℝ) : heatEvol 0 φ = φ := by
  simp [heatEvol]

lemma heatEvol_pos_lim {a : ℝ} (ha : 0 < a) (φ : Vec3 → ℝ) : heatEvol a φ = heatConv3D a φ := by
  simp [heatEvol, not_le.mpr ha]

lemma heatEvol_fourier_lim {a : ℝ} (ha : 0 ≤ a) {φ : Vec3 → ℝ} (hφ : Integrable φ) :
    Integrable (heatEvol a φ) ∧ ∀ k : Vec3, fourierTransform3D (heatEvol a φ) k =
      fourierTransform3D φ k * ((Real.exp (-(a * normSq3 k)) : ℝ) : ℂ) := by
  rcases ha.eq_or_lt with rfl | ha
  · rw [heatEvol_zero_lim]
    exact ⟨hφ, fun k => by simp⟩
  · rw [heatEvol_pos_lim ha]
    exact ⟨(BulkVelHeat.fourierTransform3D_heatConv3D ha φ hφ 0).1,
      fun k => (BulkVelHeat.fourierTransform3D_heatConv3D ha φ hφ k).2⟩

lemma heatEvol_memLp_lim {a : ℝ} (ha : 0 ≤ a) {φ : Vec3 → ℝ} (hφ : Integrable φ)
    (hφ2 : MemLp φ 2) : MemLp (heatEvol a φ) 2 := by
  rcases ha.eq_or_lt with rfl | ha
  · rwa [heatEvol_zero_lim]
  · have hm := (heatEvol_fourier_lim ha.le hφ).1.aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq hm, heatEvol_pos_lim ha]
    exact (heatConv3D_L2_eq_fourier_plancherel ha φ hφ).1

/-- Plancherel for the difference of two heat evolutions. -/
lemma heatEvol_sub_sq_lim {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {φ : Vec3 → ℝ} (hφ : Integrable φ)
    (hφ2 : MemLp φ 2) :
    Integrable (fun k : Vec3 => ‖fourierTransform3D φ k‖ ^ 2 *
      (Real.exp (-(a * normSq3 k)) - Real.exp (-(b * normSq3 k))) ^ 2) ∧
    ∫ x : Vec3, (heatEvol a φ x - heatEvol b φ x) ^ 2 =
      (2 * Real.pi) ^ (-(3 : ℝ)) * ∫ k : Vec3, ‖fourierTransform3D φ k‖ ^ 2 *
        (Real.exp (-(a * normSq3 k)) - Real.exp (-(b * normSq3 k))) ^ 2 := by
  have hA := heatEvol_fourier_lim ha hφ
  have hB := heatEvol_fourier_lim hb hφ
  have hP := EqFluidField.fourierTransform3D_plancherel_L1_L2
    (φ := fun x => heatEvol a φ x - heatEvol b φ x) (hA.1.sub hB.1)
    ((heatEvol_memLp_lim ha hφ hφ2).sub (heatEvol_memLp_lim hb hφ hφ2))
  have hEq : (fun k : Vec3 =>
      ‖fourierTransform3D (fun x => heatEvol a φ x - heatEvol b φ x) k‖ ^ 2) =
      fun k => ‖fourierTransform3D φ k‖ ^ 2 *
        (Real.exp (-(a * normSq3 k)) - Real.exp (-(b * normSq3 k))) ^ 2 := by
    funext k
    rw [fourierTransform3D_sub_lim hA.1 hB.1, hA.2 k, hB.2 k, ← mul_sub, ← Complex.ofReal_sub,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hEq] at hP
  exact ⟨hP.2.1, hP.2.2.symm⟩

lemma exp_sub_sq_le_lim {D r h q : ℝ} (hD : 0 < D) (hh : 0 ≤ h) (hq : 0 ≤ q) :
    (Real.exp (-(D * (r + h) * q)) - Real.exp (-(D * r * q))) ^ 2 ≤
      (D * h) ^ 2 * (q ^ 2 * Real.exp (-(2 * D * r * q))) := by
  have h1 : Real.exp (-(D * (r + h) * q)) = Real.exp (-(D * r * q)) * Real.exp (-(D * h * q)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-(2 * D * r * q)) = Real.exp (-(D * r * q)) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hx : 0 ≤ D * h * q := by positivity
  have h3 : 1 - Real.exp (-(D * h * q)) ≤ D * h * q := by
    linarith [Real.add_one_le_exp (-(D * h * q))]
  have h4 : 0 ≤ 1 - Real.exp (-(D * h * q)) := by
    linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)]
  rw [h1, h2]
  calc (Real.exp (-(D * r * q)) * Real.exp (-(D * h * q)) - Real.exp (-(D * r * q))) ^ 2
      = Real.exp (-(D * r * q)) ^ 2 * (1 - Real.exp (-(D * h * q))) ^ 2 := by ring
    _ ≤ Real.exp (-(D * r * q)) ^ 2 * (D * h * q) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h4 h3 2) (sq_nonneg _)
    _ = _ := by ring

/-- `‖e^{D (r + h) Δ} φ - e^{D r Δ} φ‖₂ ≤ C h (1 + r)^{-7/4}`. -/
theorem heatEvol_increment_L2_le {D : ℝ} (hD : 0 < D) (φ : SchwartzMap Vec3 ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r h : ℝ, 0 ≤ r → 0 ≤ h →
      Real.sqrt (∫ x : Vec3, (heatEvol (D * (r + h)) (fun x => φ x) x -
        heatEvol (D * r) (fun x => φ x) x) ^ 2) ≤ C * h * (1 + r) ^ (-((7 : ℝ) / 4)) := by
  have hi : Integrable (fun x : Vec3 => φ x) := φ.integrable
  have hM : ∀ k : Vec3, ‖fourierTransform3D (fun x => φ x) k‖ ^ 2 ≤ (∫ x : Vec3, |φ x|) ^ 2 :=
    fun k => pow_le_pow_left₀ (norm_nonneg _) (fourierTransform3D_norm_le_lim _ k) 2
  obtain ⟨C, hC, hdec⟩ := (laplacian_heat_decay_L2_proof hD (sq_nonneg (∫ x : Vec3, |φ x|))
    (fun k => ‖fourierTransform3D (fun x => φ x) k‖ ^ 2) (fun _ => sq_nonneg _) hM
    (schwartz_fourier_lap_integrable φ)).1
  refine ⟨D * C, by positivity, fun r h hr hh => ?_⟩
  obtain ⟨hint, hbd⟩ := hdec r hr
  obtain ⟨hint', heq⟩ := heatEvol_sub_sq_lim (a := D * (r + h)) (b := D * r) (by positivity)
    (by positivity) hi (φ.memLp 2)
  set I : ℝ := ∫ k : Vec3, (normSq3 k) ^ 2 * ‖fourierTransform3D (fun x => φ x) k‖ ^ 2 *
    Real.exp (-(2 * D * r * normSq3 k)) with hI
  have hle : ∫ x : Vec3, (heatEvol (D * (r + h)) (fun x => φ x) x -
      heatEvol (D * r) (fun x => φ x) x) ^ 2 ≤ (D * h) ^ 2 * ((2 * Real.pi) ^ (-(3 : ℝ)) * I) := by
    rw [heq, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [hI, ← integral_const_mul]
    refine integral_mono hint' (hint.const_mul _) fun k => ?_
    dsimp only
    calc ‖fourierTransform3D (fun x => φ x) k‖ ^ 2 *
          (Real.exp (-(D * (r + h) * normSq3 k)) - Real.exp (-(D * r * normSq3 k))) ^ 2
        ≤ ‖fourierTransform3D (fun x => φ x) k‖ ^ 2 *
          ((D * h) ^ 2 * (normSq3 k ^ 2 * Real.exp (-(2 * D * r * normSq3 k)))) :=
          mul_le_mul_of_nonneg_left (exp_sub_sq_le_lim hD hh (normSq3_nonneg_lim k)) (sq_nonneg _)
      _ = _ := by ring
  calc Real.sqrt _ ≤ Real.sqrt ((D * h) ^ 2 * ((2 * Real.pi) ^ (-(3 : ℝ)) * I)) :=
        Real.sqrt_le_sqrt hle
    _ = D * h * Real.sqrt ((2 * Real.pi) ^ (-(3 : ℝ)) * I) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    _ ≤ D * h * (C * (1 + r) ^ (-((7 : ℝ) / 4))) := mul_le_mul_of_nonneg_left hbd (by positivity)
    _ = _ := by ring

/-! ### Integrable powers of the age -/

lemma integrableOn_one_add_rpow_lim {p : ℝ} (hp : p < -1) :
    IntegrableOn (fun r : ℝ => (1 + r) ^ p) (Ioi 0) := by
  have h1 : IntegrableOn (fun u : ℝ => u ^ p) (Ioi 1) := integrableOn_Ioi_rpow_of_lt hp zero_lt_one
  have hcomp := ((integrable_indicator_iff measurableSet_Ioi).mpr h1).comp_add_left (1 : ℝ)
  rw [← integrable_indicator_iff measurableSet_Ioi]
  refine hcomp.congr (Eventually.of_forall fun r => ?_)
  by_cases hr : r ∈ Ioi (0 : ℝ)
  · have h1r : 1 + r ∈ Ioi (1 : ℝ) := by simp only [mem_Ioi] at hr ⊢; linarith
    simp [indicator_of_mem hr, indicator_of_mem h1r]
  · have h1r : 1 + r ∉ Ioi (1 : ℝ) := by simp only [mem_Ioi] at hr ⊢; linarith
    simp [indicator_of_notMem hr, indicator_of_notMem h1r]

end HardSphereFluctuations.Proofs.BulkField
