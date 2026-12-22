-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.FluctuatingFluid
public import HardSphereFluctuations.Proofs.Volume.Setting
import Mathlib.Tactic

@[expose] public section

/-!
# Gaussian bounds for a density and its gradient in `x`

A function `g(x, v)` with `|g| + |∇_x g| ≤ K e^{b |v|²}` for `x` in a fixed set `s`. Such bounds are stable under sums, and
under products with addition of the exponents. So `w(x) M(v) (1 + κ a + κ² a² / 2)` with `a = u(x) · v + θ(x) e(v)` has the
exponent `-1/4` on every compact set. If it vanishes for `|x| ≥ r`, the sums in [O, (1.5)] are finite sums.
-/

namespace HardSphereFluctuations.Proofs.Volume.RegularFlowAux

open scoped BigOperators ContDiff
open MeasureTheory Set
open HardSphereFluctuations.Lemma62.MildEvolution.MildEstimatesAux

/-- `g` is differentiable in `x`, and `g` and its derivative in `x` are at most `K e^{b |v|²}` for `x ∈ s`. -/
def GrowthOn (s : Set Vec3) (b : ℝ) (g : Vec3 → Vec3 → ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ s, ∀ v : Vec3, DifferentiableAt ℝ (fun y => g y v) x ∧
    |g x v| ≤ K * Real.exp (b * normSq3 v) ∧ ‖fderiv ℝ (fun y => g y v) x‖ ≤ K * Real.exp (b * normSq3 v)

variable {s : Set Vec3} {b b' : ℝ} {g h : Vec3 → Vec3 → ℝ}

lemma GrowthOn.mono (hg : GrowthOn s b g) (hb : b ≤ b') : GrowthOn s b' g := by
  obtain ⟨K, hK, H⟩ := hg
  refine ⟨K, hK, fun x hx v => ?_⟩
  have hE : K * Real.exp (b * normSq3 v) ≤ K * Real.exp (b' * normSq3 v) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hb (nsq_nonneg v))) hK
  exact ⟨(H x hx v).1, (H x hx v).2.1.trans hE, (H x hx v).2.2.trans hE⟩

lemma GrowthOn.add (hg : GrowthOn s b g) (hh : GrowthOn s b h) : GrowthOn s b fun x v => g x v + h x v := by
  obtain ⟨K, hK, H⟩ := hg
  obtain ⟨L, hL, J⟩ := hh
  refine ⟨K + L, add_nonneg hK hL, fun x hx v => ?_⟩
  obtain ⟨h1, h2, h3⟩ := H x hx v
  obtain ⟨j1, j2, j3⟩ := J x hx v
  have e : fderiv ℝ (fun y => g y v + h y v) x = fderiv ℝ (fun y => g y v) x + fderiv ℝ (fun y => h y v) x :=
    (h1.hasFDerivAt.add j1.hasFDerivAt).fderiv
  refine ⟨h1.add j1, ?_, ?_⟩
  · rw [add_mul]
    exact (abs_add_le _ _).trans (add_le_add h2 j2)
  · rw [e, add_mul]
    exact (norm_add_le _ _).trans (add_le_add h3 j3)

lemma GrowthOn.mul (hg : GrowthOn s b g) (hh : GrowthOn s b' h) :
    GrowthOn s (b + b') fun x v => g x v * h x v := by
  obtain ⟨K, hK, H⟩ := hg
  obtain ⟨L, hL, J⟩ := hh
  refine ⟨2 * (K * L), by positivity, fun x hx v => ?_⟩
  obtain ⟨h1, h2, h3⟩ := H x hx v
  obtain ⟨j1, j2, j3⟩ := J x hx v
  have e : fderiv ℝ (fun y => g y v * h y v) x =
      g x v • fderiv ℝ (fun y => h y v) x + h x v • fderiv ℝ (fun y => g y v) x :=
    (h1.hasFDerivAt.mul j1.hasFDerivAt).fderiv
  have hE : Real.exp ((b + b') * normSq3 v) = Real.exp (b * normSq3 v) * Real.exp (b' * normSq3 v) := by
    rw [← Real.exp_add, add_mul]
  have hKL : 0 ≤ K * Real.exp (b * normSq3 v) * (L * Real.exp (b' * normSq3 v)) := by positivity
  have m1 : |g x v| * |h x v| ≤ K * Real.exp (b * normSq3 v) * (L * Real.exp (b' * normSq3 v)) :=
    mul_le_mul h2 j2 (abs_nonneg _) (by positivity)
  have m2 : |g x v| * ‖fderiv ℝ (fun y => h y v) x‖ ≤
      K * Real.exp (b * normSq3 v) * (L * Real.exp (b' * normSq3 v)) :=
    mul_le_mul h2 j3 (norm_nonneg _) (by positivity)
  have m3 : ‖fderiv ℝ (fun y => g y v) x‖ * |h x v| ≤
      K * Real.exp (b * normSq3 v) * (L * Real.exp (b' * normSq3 v)) :=
    mul_le_mul h3 j2 (abs_nonneg _) (by positivity)
  refine ⟨h1.mul j1, ?_, ?_⟩
  · rw [abs_mul, hE]
    linarith
  · rw [e, hE]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    linarith

/-- A function of `v` alone. -/
lemma growthOn_velocity {q : Vec3 → ℝ} {K : ℝ} (hq : ∀ v, |q v| ≤ K * Real.exp (b * normSq3 v)) :
    GrowthOn s b fun _ v => q v := by
  have hK : 0 ≤ K := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hq 0)) (Real.exp_pos _)
  refine ⟨K, hK, fun x _ v => ⟨differentiableAt_const _, hq v, ?_⟩⟩
  rw [fderiv_fun_const, Pi.zero_apply, norm_zero]
  positivity

lemma growthOn_const (c : ℝ) : GrowthOn s 0 fun _ _ => c :=
  growthOn_velocity (K := |c|) fun v => by simp

/-- A smooth function of `x` alone, on a compact set. -/
lemma growthOn_space (hs : IsCompact s) {w : Vec3 → ℝ} (hw : ContDiff ℝ ∞ w) : GrowthOn s 0 fun x _ => w x := by
  obtain ⟨K, hK⟩ := hs.exists_bound_of_continuousOn hw.continuous.continuousOn
  obtain ⟨L, hL⟩ := hs.exists_bound_of_continuousOn (hw.continuous_fderiv (by simp)).continuousOn
  refine ⟨max 0 (max K L), le_max_left _ _, fun x hx v => ⟨hw.differentiable (by simp) x, ?_, ?_⟩⟩
  · rw [zero_mul, Real.exp_zero, mul_one]
    exact (hK x hx).trans ((le_max_left _ _).trans (le_max_right _ _))
  · rw [zero_mul, Real.exp_zero, mul_one]
    exact (hL x hx).trans ((le_max_right _ _).trans (le_max_right _ _))

/-! ### The fluid datum -/

lemma nsq_add_le_exp (v : Vec3) : 32 + normSq3 v ≤ 32 * Real.exp (1 / 32 * normSq3 v) := by
  linarith [Real.add_one_le_exp (1 / 32 * normSq3 v)]

lemma growthOn_coord (i : Fin 3) : GrowthOn s (1 / 32) fun _ v => v i := by
  refine growthOn_velocity (K := 32) fun v => ?_
  have h1 : v i * v i ≤ normSq3 v :=
    Finset.single_le_sum (f := fun j : Fin 3 => v j * v j) (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
  refine le_trans ?_ (nsq_add_le_exp v)
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (v i + 1)], by nlinarith [sq_nonneg (v i - 1)]⟩

lemma growthOn_energyMode : GrowthOn s (1 / 32) fun _ v => energyMode v := by
  refine growthOn_velocity (K := 32) fun v => ?_
  have h0 := nsq_nonneg v
  refine le_trans ?_ (nsq_add_le_exp v)
  unfold energyMode
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma growthOn_unitMaxwellian : GrowthOn s (-(1 / 2)) fun _ v => unitMaxwellian v := by
  refine growthOn_velocity (K := (2 * Real.pi) ^ (-(3 : ℝ) / 2)) fun v => ?_
  have h0 : 0 ≤ (2 * Real.pi) ^ (-(3 : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
  unfold unitMaxwellian
  rw [abs_of_nonneg (mul_nonneg h0 (Real.exp_pos _).le)]
  refine le_of_eq ?_
  congr 2
  ring

lemma growthOn_hydroAmplitude (hs : IsCompact s) {u : Vec3 → Vec3} {θ : Vec3 → ℝ} (hu : ContDiff ℝ ∞ u)
    (hθ : ContDiff ℝ ∞ θ) : GrowthOn s (1 / 32) fun x v => hydroAmplitude (u x) (θ x) v := by
  have h1 : ∀ i : Fin 3, GrowthOn s (1 / 32) fun x v => u x i * v i := fun i =>
    ((growthOn_space hs (contDiff_pi.mp hu i)).mul (growthOn_coord i)).mono (by norm_num)
  have h2 : GrowthOn s (1 / 32) fun x v => θ x * energyMode v :=
    ((growthOn_space hs hθ).mul growthOn_energyMode).mono (by norm_num)
  have e : (fun x v => hydroAmplitude (u x) (θ x) v) =
      fun x v => u x 0 * v 0 + u x 1 * v 1 + u x 2 * v 2 + θ x * energyMode v := by
    funext x v
    rw [hydroAmplitude, dot3, Fin.sum_univ_three]
  rw [e]
  exact (((h1 0).add (h1 1)).add (h1 2)).add h2

lemma growthOn_secondOrderFactor {κ : ℝ} {a : Vec3 → Vec3 → ℝ} (ha : GrowthOn s (1 / 32) a) :
    GrowthOn s (1 / 16) fun x v => secondOrderFactor κ (a x v) := by
  have h1 : GrowthOn s (1 / 16) fun _ _ => (1 : ℝ) := (growthOn_const 1).mono (by norm_num)
  have h2 : GrowthOn s (1 / 16) fun x v => κ * a x v := ((growthOn_const κ).mul ha).mono (by norm_num)
  have h3 : GrowthOn s (1 / 16) fun x v => 1 / 2 * κ ^ 2 * (a x v * a x v) :=
    ((growthOn_const (1 / 2 * κ ^ 2)).mul (ha.mul ha)).mono (by norm_num)
  have e : (fun x v => secondOrderFactor κ (a x v)) =
      fun x v => 1 + κ * a x v + 1 / 2 * κ ^ 2 * (a x v * a x v) := by
    funext x v
    rw [secondOrderFactor, sq (a x v)]
  rw [e]
  exact (h1.add h2).add h3

/-- The density (4.3) times a smooth function of `x` has the exponent `-1/4` on every compact set. -/
theorem growthOn_fluidDatum (hs : IsCompact s) (κ : ℝ) {w : Vec3 → ℝ} {u : Vec3 → Vec3} {θ : Vec3 → ℝ}
    (hw : ContDiff ℝ ∞ w) (hu : ContDiff ℝ ∞ u) (hθ : ContDiff ℝ ∞ θ) :
    GrowthOn s (-(1 / 4)) fun x v =>
      w x * (unitMaxwellian v * secondOrderFactor κ (hydroAmplitude (u x) (θ x) v)) :=
  ((growthOn_space hs hw).mul (growthOn_unitMaxwellian.mul
    (growthOn_secondOrderFactor (growthOn_hydroAmplitude hs hu hθ)))).mono (by norm_num)

/-! ### The Euclidean balls -/

lemma abs_coord_le_norm3 (x : Vec3) (i : Fin 3) : |x i| ≤ norm3 x := by
  refine Real.abs_le_sqrt ?_
  have h1 := Finset.single_le_sum (f := fun j : Fin 3 => x j * x j) (fun j _ => mul_self_nonneg _)
    (Finset.mem_univ i)
  simpa [normSq3, dot3, sq] using h1

lemma isCompact_norm3_le (r : ℝ) : IsCompact {x : Vec3 | norm3 x ≤ r} := by
  refine (isCompact_closedBall (0 : Vec3) r).of_isClosed_subset
    (isClosed_le continuous_nrm continuous_const) fun x hx => ?_
  rw [mem_closedBall_zero_iff]
  exact (pi_norm_le_iff_of_nonneg ((nrm_nonneg x).trans hx)).mpr fun i => (abs_coord_le_norm3 x i).trans hx

lemma norm3_gradScalar3D_le (f : Vec3 → ℝ) (x : Vec3) : norm3 (gradScalar3D f x) ≤ 2 * ‖fderiv ℝ f x‖ := by
  have h1 : ∀ i, gradScalar3D f x i * gradScalar3D f x i ≤ ‖fderiv ℝ f x‖ ^ 2 := fun i => by
    have h2 := (fderiv ℝ f x).le_opNorm (Pi.single i (1 : ℝ))
    rw [Pi.norm_single, norm_one, mul_one] at h2
    rw [← sq]
    exact sq_le_sq' (abs_le.mp h2).1 (abs_le.mp h2).2
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [normSq3, dot3, Fin.sum_univ_three]
  nlinarith [h1 0, h1 1, h1 2, sq_nonneg ‖fderiv ℝ f x‖]

/-! ### The sums over the lattice -/

/-- The gradient vanishes in the interior of the zero set. -/
lemma norm3_grad_eq_zero {r : ℝ} (h0 : ∀ x v : Vec3, r ≤ norm3 x → g x v = 0) {x : Vec3} (hx : r < norm3 x)
    (v : Vec3) : norm3 (gradScalar3D (fun y => g y v) x) = 0 := by
  have h1 : (fun y => g y v) =ᶠ[nhds x] fun _ => 0 :=
    Filter.mem_of_superset ((isOpen_lt continuous_const continuous_nrm).mem_nhds hx) fun y hy => h0 y v (le_of_lt hy)
  have h2 : fderiv ℝ (fun y => g y v) x = 0 := by
    rw [h1.fderiv_eq, fderiv_fun_const, Pi.zero_apply]
  refine le_antisymm ((norm3_gradScalar3D_le _ x).trans ?_) (nrm_nonneg _)
  rw [h2, norm_zero, mul_zero]

/-- The weighted density and gradient are bounded in all of space. -/
lemma GrowthOn.weighted_le {r β : ℝ} (hg : GrowthOn {x | norm3 x ≤ r} (-b) g)
    (h0 : ∀ x v : Vec3, r ≤ norm3 x → g x v = 0) (hβ : 2 * β ≤ b) : ∃ K : ℝ, 0 ≤ K ∧ ∀ x v : Vec3,
      Real.exp (2 * β * normSq3 v) * (g x v + norm3 (gradScalar3D (fun y => g y v) x)) ≤ K := by
  obtain ⟨K, hK, H⟩ := hg
  refine ⟨3 * K, by positivity, fun x v => ?_⟩
  rcases le_or_gt (norm3 x) r with hx | hx
  · obtain ⟨-, h2, h3⟩ := H x hx v
    have h4 := norm3_gradScalar3D_le (fun y => g y v) x
    have h5 : g x v + norm3 (gradScalar3D (fun y => g y v) x) ≤ 3 * K * Real.exp (-b * normSq3 v) := by
      linarith [le_abs_self (g x v)]
    refine (mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le).trans ?_
    have h6 : Real.exp (2 * β * normSq3 v) * Real.exp (-b * normSq3 v) ≤ 1 := by
      rw [← Real.exp_add]
      exact Real.exp_le_one_iff.mpr (by nlinarith [nsq_nonneg v])
    calc _ = 3 * K * (Real.exp (2 * β * normSq3 v) * Real.exp (-b * normSq3 v)) := by ring
      _ ≤ 3 * K * 1 := mul_le_mul_of_nonneg_left h6 (by positivity)
      _ = 3 * K := mul_one _
  · rw [h0 x v hx.le, norm3_grad_eq_zero h0 hx, add_zero, mul_zero]
    positivity

/-- The sums in [O, (1.5)] for a density that vanishes for `|x| ≥ r`: only finitely many lattice points contribute. -/
theorem GrowthOn.lattice_decay {r β : ℝ} (hg : GrowthOn {x | norm3 x ≤ r} (-b) g)
    (h0 : ∀ x v : Vec3, r ≤ norm3 x → g x v = 0) (hβ : 2 * β ≤ b) :
    ∃ S : (Fin 3 → ℤ) → ℝ, Summable S ∧
      ∀ (a : Fin 3 → ℤ) (x v : Vec3), norm3 (sub3 x fun i => (a i : ℝ)) ≤ 1 →
        Real.exp (2 * β * normSq3 v) * (g x v + norm3 (gradScalar3D (fun y => g y v) x)) ≤ S a := by
  obtain ⟨K, hK, H⟩ := hg.weighted_le h0 hβ
  set B : Finset (Fin 3 → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-⌈r + 1⌉) ⌈r + 1⌉ with hB
  refine ⟨fun a => if a ∈ B then K else 0, summable_of_ne_finset_zero (s := B) fun a ha => ite_eq_right ha,
    fun a x v hax => ?_⟩
  by_cases ha : a ∈ B
  · simpa only [ite_eq_left ha] using H x v
  · have hx : r < norm3 x := by
      by_contra hcon
      refine ha (Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_)
      have h1 := abs_le.mp ((abs_coord_le_norm3 x i).trans (not_lt.mp hcon))
      have h2 : |x i - (a i : ℝ)| ≤ 1 := (abs_coord_le_norm3 (sub3 x fun i => (a i : ℝ)) i).trans hax
      have h3 := abs_le.mp h2
      have h4 := Int.le_ceil (r + 1)
      have h5 : -(⌈r + 1⌉ : ℝ) ≤ (a i : ℝ) := by linarith [h1.1, h3.2]
      have h6 : (a i : ℝ) ≤ (⌈r + 1⌉ : ℝ) := by linarith [h1.2, h3.1]
      exact ⟨by exact_mod_cast h5, by exact_mod_cast h6⟩
    simp only [ite_eq_right ha]
    rw [h0 x v hx.le, norm3_grad_eq_zero h0 hx, add_zero, mul_zero]

/-! ### Integrability -/

lemma integrable_exp_quarter : Integrable (fun v : Vec3 => Real.exp (-(1 / 4) * normSq3 v)) := by
  have h1 : Integrable (fun y : ℝ => Real.exp (-(1 / 4 : ℝ) * y ^ 2)) := integrable_exp_neg_mul_sq (by norm_num)
  have h3 : Integrable (fun v : Fin 3 → ℝ => ∏ i : Fin 3, Real.exp (-(1 / 4 : ℝ) * (v i) ^ 2)) :=
    Integrable.fintype_prod (fun _ => h1)
  refine h3.congr (ae_of_all _ fun v => ?_)
  simp only [Fin.prod_univ_three, ← Real.exp_add, normSq3, dot3, Fin.sum_univ_three]
  congr 1
  ring

/-- A continuous density with the exponent `-1/4` and bounded support in `x` is integrable. -/
theorem GrowthOn.integrable {r : ℝ} (hg : GrowthOn {x | norm3 x ≤ r} (-(1 / 4)) g)
    (h0 : ∀ x v : Vec3, r ≤ norm3 x → g x v = 0) (hc : Continuous fun z : Phase => g z.1 z.2) :
    Integrable fun z : Phase => g z.1 z.2 := by
  obtain ⟨K, hK, H⟩ := hg
  have hB : MeasurableSet {x : Vec3 | norm3 x ≤ r} := (isCompact_norm3_le r).measurableSet
  have h1 : Integrable ({x : Vec3 | norm3 x ≤ r}.indicator fun _ => K) :=
    (integrable_indicator_iff hB).mpr (integrableOn_const (isCompact_norm3_le r).measure_lt_top.ne)
  refine (h1.mul_prod integrable_exp_quarter).mono' hc.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs]
  by_cases hz : norm3 z.1 ≤ r
  · rw [indicator_of_mem (s := {x : Vec3 | norm3 x ≤ r}) hz]
    exact (H z.1 hz z.2).2.1
  · rw [indicator_of_notMem (s := {x : Vec3 | norm3 x ≤ r}) hz, zero_mul, h0 _ _ (not_le.mp hz).le, abs_zero]

end HardSphereFluctuations.Proofs.Volume.RegularFlowAux
