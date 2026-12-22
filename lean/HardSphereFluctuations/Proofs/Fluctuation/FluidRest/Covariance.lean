-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Fluctuation.FluidRest.Plancherel
public import HardSphereFluctuations.Proofs.Fluctuation.FluidRest.Transform
public import HardSphereFluctuations.Proofs.Fluctuation.FluidRest.Duhamel
public import HardSphereFluctuations.Defs.FluctuatingFluid

@[expose] public section

/-!
# Covariances in `x` and in `k`

`HasHat n f g` says that `f` is the function of an element of `H^n(ℝ³)` and `g` is its transform
`∫ e^{-i k·x} f(x) dx`. Bilinear expressions in such functions have the same integral on both sides, up to `(2π)^{-3}`.
-/

namespace HardSphereFluctuations.Proofs.Fluctuation.FluidRestAux

open scoped BigOperators ENNReal Topology
open MeasureTheory Filter Set
open HardSphereFluctuations.Proofs.Background.SobolevAlgebraAux

/-- `f` lies in `H^n` and has the transform `g`. -/
def HasHat (n : ℕ) (f : Vec3 → ℝ) (g : Vec3 → ℂ) : Prop :=
  ∃ r : Hs n, (∀ x, r.eval x = f x) ∧ hatFn r =ᵐ[volume] fun k => (cF : ℂ) * g k

/-- The transform of a partial derivative. -/
lemma HasHat.grad {n : ℕ} (hn : 2 ≤ n) {f : Vec3 → ℝ} {g : Vec3 → ℂ} (h : HasHat (n + 1) f g) (j : Fin 3) :
    HasHat n (fun x => gradScalar3D f x j) (fun k => Complex.I * ((k j : ℂ) * g k)) := by
  obtain ⟨r, hr, hg⟩ := h
  have hf : f = r.eval := funext fun x => (hr x).symm
  refine ⟨derivL n j r, fun x => ?_, ?_⟩
  · rw [hf]
    exact (grad_eval hn r x j).symm
  · filter_upwards [hatFn_derivL j r, hg] with k h1 h2
    rw [h1, h2]
    ring

/-- `F` and `A` are integrable and `∫ F dx = (2π)^{-3} Re ∫ A dk`. -/
structure SameIntegral (F : Vec3 → ℝ) (A : Vec3 → ℂ) : Prop where
  left : Integrable F
  right : Integrable A
  eq : ∫ x, F x = cF ^ 2 * (∫ k, A k).re

namespace SameIntegral

variable {F G : Vec3 → ℝ} {A B : Vec3 → ℂ}

lemma add (h : SameIntegral F A) (h' : SameIntegral G B) :
    SameIntegral (fun x => F x + G x) (fun k => A k + B k) where
  left := h.left.add h'.left
  right := h.right.add h'.right
  eq := by rw [integral_add h.left h'.left, integral_add h.right h'.right, h.eq, h'.eq, Complex.add_re, mul_add]

lemma const_mul (h : SameIntegral F A) (a : ℝ) : SameIntegral (fun x => a * F x) (fun k => (a : ℂ) * A k) where
  left := h.left.const_mul a
  right := h.right.const_mul _
  eq := by rw [integral_const_mul, integral_const_mul, h.eq, Complex.re_ofReal_mul]; ring

lemma sum {F : Fin 3 → Vec3 → ℝ} {A : Fin 3 → Vec3 → ℂ} (h : ∀ i, SameIntegral (F i) (A i)) :
    SameIntegral (fun x => ∑ i, F i x) (fun k => ∑ i, A i k) where
  left := integrable_finsetSum _ fun i _ => (h i).left
  right := integrable_finsetSum _ fun i _ => (h i).right
  eq := by
    rw [integral_finsetSum _ fun i _ => (h i).left, integral_finsetSum _ fun i _ => (h i).right, Complex.re_sum,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (h i).eq

lemma congr (h : SameIntegral F A) (hF : ∀ x, G x = F x) (hA : ∀ k, B k = A k) : SameIntegral G B := by
  rwa [funext hF, funext hA]

/-- The form with the real part inside. -/
lemma integral_eq (h : SameIntegral F A) :
    ∫ x, F x = (2 * Real.pi) ^ (-(3 : ℝ)) * ∫ k, (A k).re := by
  have h1 : (∫ k, A k).re = ∫ k, (A k).re := (integral_re h.right).symm
  rw [h.eq, cF_sq, h1]

end SameIntegral

/-- Parseval for two functions with transforms. -/
lemma HasHat.sameIntegral {n : ℕ} (hn : 2 ≤ n) {f f' : Vec3 → ℝ} {g g' : Vec3 → ℂ} (h : HasHat n f g)
    (h' : HasHat n f' g') : SameIntegral (fun x => f x * f' x) (fun k => g k * starRingEnd ℂ (g' k)) := by
  obtain ⟨r, hr, hg⟩ := h
  obtain ⟨r', hr', hg'⟩ := h'
  have hcF : (cF : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr cF_pos.ne'
  have h1 : (fun k => hatFn r k * starRingEnd ℂ (hatFn r' k)) =ᵐ[volume]
      fun k => ((cF ^ 2 : ℝ) : ℂ) * (g k * starRingEnd ℂ (g' k)) := by
    filter_upwards [hg, hg'] with k e1 e2
    rw [e1, e2, map_mul, Complex.conj_ofReal]
    push_cast
    ring
  have h2 := (integrable_hatFn_mul_conj r r').congr h1
  have h3 : Integrable fun k => g k * starRingEnd ℂ (g' k) := by
    refine (h2.const_mul (((cF ^ 2 : ℝ) : ℂ))⁻¹).congr (ae_of_all _ fun k => ?_)
    exact inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 cF_pos.ne')) _
  have h4 := integrable_eval_mul hn r r'
  have h5 := integral_eval_mul hn r r'
  simp only [hr, hr'] at h4 h5
  refine ⟨h4, h3, h5.trans ?_⟩
  have h6 : ∫ k, (hatFn r k * starRingEnd ℂ (hatFn r' k)).re = (∫ k, hatFn r k * starRingEnd ℂ (hatFn r' k)).re :=
    integral_re (integrable_hatFn_mul_conj r r')
  rw [h6, integral_congr_ae h1, integral_const_mul, Complex.re_ofReal_mul]

/-! ### The two covariances -/

section

variable {a b : BackwardPair} {α β : Vec3 → Fin 3 → ℂ} {ζ ξ : Vec3 → ℂ}

/-- The covariance of the initial fields. -/
lemma initial_sameIntegral (ha : ∀ i, HasHat 4 (fun x => a.w 0 x i) fun k => α k i)
    (hb : ∀ i, HasHat 4 (fun x => b.w 0 x i) fun k => β k i) (ha' : HasHat 4 (a.φ 0) ζ) (hb' : HasHat 4 (b.φ 0) ξ) :
    fluidInitialCov a b = (2 * Real.pi) ^ (-(3 : ℝ)) * ∫ k : Vec3,
      ((∑ i : Fin 3, α k i * starRingEnd ℂ (β k i)).re +
        1 / thermalHeatCapacity * (ζ k * starRingEnd ℂ (ξ k)).re) := by
  have h := (SameIntegral.sum fun i => (ha i).sameIntegral (by norm_num) (hb i)).add
    ((ha'.sameIntegral (by norm_num) hb').const_mul (1 / thermalHeatCapacity))
  refine Eq.trans ?_ (h.integral_eq.trans ?_)
  · rfl
  · congr 1
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    dsimp only
    rw [Complex.add_re, Complex.re_ofReal_mul]

lemma I_mul_conj_I_mul (z w : ℂ) : Complex.I * z * starRingEnd ℂ (Complex.I * w) = z * starRingEnd ℂ w := by
  rw [map_mul, Complex.conj_I]
  linear_combination -(z * starRingEnd ℂ w) * Complex.I_sq

/-- The covariance density of the fluxes at a time. -/
lemma noise_sameIntegral (ν D s : ℝ) (ha : ∀ i, HasHat 4 (fun x => a.w s x i) fun k => α k i)
    (hb : ∀ i, HasHat 4 (fun x => b.w s x i) fun k => β k i) (ha' : HasHat 4 (a.φ s) ζ) (hb' : HasHat 4 (b.φ s) ξ) :
    ∫ x : Vec3, fluxNoiseIntegrand ν D a b s x = (2 * Real.pi) ^ (-(3 : ℝ)) * ∫ k : Vec3,
      ((∑ i : Fin 3, ∑ j : Fin 3, ∑ i' : Fin 3, ∑ j' : Fin 3,
        ((2 * ν * isotropicRank4 i j i' j' : ℝ) : ℂ) * ((k j : ℂ) * α k i) * starRingEnd ℂ ((k j' : ℂ) * β k i')).re +
      (∑ i : Fin 3, ∑ j : Fin 3, ((2 * D / thermalHeatCapacity * kroneckerDelta i j : ℝ) : ℂ) *
        ((k i : ℂ) * ζ k) * starRingEnd ℂ ((k j : ℂ) * ξ k)).re) := by
  have h3 : (2 : ℕ) ≤ 3 := by norm_num
  have h1 : ∀ i j i' j' : Fin 3, SameIntegral
      (fun x => 2 * ν * isotropicRank4 i j i' j' * gradScalar3D (fun y => a.w s y i) x j *
        gradScalar3D (fun y => b.w s y i') x j')
      (fun k => ((2 * ν * isotropicRank4 i j i' j' : ℝ) : ℂ) * ((k j : ℂ) * α k i) *
        starRingEnd ℂ ((k j' : ℂ) * β k i')) := fun i j i' j' =>
    ((((ha i).grad h3 j).sameIntegral h3 ((hb i').grad h3 j')).const_mul (2 * ν * isotropicRank4 i j i' j')).congr
      (fun x => mul_assoc _ _ _) fun k => by rw [I_mul_conj_I_mul, mul_assoc]
  have h2 : ∀ i j : Fin 3, SameIntegral
      (fun x => 2 * D / thermalHeatCapacity * kroneckerDelta i j * gradScalar3D (a.φ s) x i * gradScalar3D (b.φ s) x j)
      (fun k => ((2 * D / thermalHeatCapacity * kroneckerDelta i j : ℝ) : ℂ) * ((k i : ℂ) * ζ k) *
        starRingEnd ℂ ((k j : ℂ) * ξ k)) := fun i j =>
    (((ha'.grad h3 i).sameIntegral h3 (hb'.grad h3 j)).const_mul (2 * D / thermalHeatCapacity * kroneckerDelta i j)).congr
      (fun x => mul_assoc _ _ _) fun k => by rw [I_mul_conj_I_mul, mul_assoc]
  have h := (SameIntegral.sum fun i => SameIntegral.sum fun j => SameIntegral.sum fun i' =>
    SameIntegral.sum fun j' => h1 i j i' j').add (SameIntegral.sum fun i => SameIntegral.sum fun j => h2 i j)
  refine Eq.trans ?_ (h.integral_eq.trans ?_)
  · rfl
  · congr 1

end

end HardSphereFluctuations.Proofs.Fluctuation.FluidRestAux
