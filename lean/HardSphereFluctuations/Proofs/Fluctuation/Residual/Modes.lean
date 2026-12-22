-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Fluctuation.Residual.Phase
public import HardSphereFluctuations.Proofs.Fluctuation.Corrector
public import HardSphereFluctuations.Proofs.Fluctuation.BackwardFluid
import HardSphereFluctuations.Lemma62.H2_Basic

@[expose] public section

/-!
# The terms of the expansion as finite sums `∑ c_i(s, x) ψ_i(v)`

The velocity functions are `1, e, v_i` and the correctors `L⁻¹A_{ij}`, `L⁻¹J_i`. The coefficients of `h₀` are the fields
`w, φ / c`, those of `χ + p_ac` are `q`, `-(D ∇φ + u φ) / c`, `∇w` and `∇φ / c`.
-/

namespace HardSphereFluctuations.Proofs.Fluctuation.ResidualAux

open scoped BigOperators ENNReal
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Proofs.Background
open HardSphereFluctuations.Lemma62.MildEvolution.MildEstimatesAux
open HardSphereFluctuations.Lemma62.MildEvolution.MildEnergySolutionAux
open HardSphereFluctuations.Proofs.Background.FluxCorrectorsAux (IsTame isTame_energyMode)

/-- Index set of the velocity functions. -/
abbrev Idx := (Unit ⊕ Unit ⊕ Fin 3) ⊕ ((Fin 3 × Fin 3) ⊕ Fin 3)

/-- The velocity functions `1, e, v_i, M^{-1/2} χA_{ij}, M^{-1/2} χJ_i`. -/
noncomputable def modeFn (χA : Fin 3 → Fin 3 → Vec3 → ℝ) (χJ : Fin 3 → Vec3 → ℝ) : Idx → Vec3 → ℝ
  | .inl (.inl _) => fun _ => 1
  | .inl (.inr (.inl _)) => energyMode
  | .inl (.inr (.inr i)) => fun v => v i
  | .inr (.inl p) => fun v => (Real.sqrt (unitMaxwellian v))⁻¹ * χA p.1 p.2 v
  | .inr (.inr i) => fun v => (Real.sqrt (unitMaxwellian v))⁻¹ * χJ i v

/-- The coefficients of `α + b · v + d e(v) + L⁻¹(G : A + J · ψ / c)`. -/
noncomputable def coefOf (α : ℝ) (b : Vec3) (d : ℝ) (G : Fin 3 → Fin 3 → ℝ) (ψ : Vec3) : Idx → ℝ
  | .inl (.inl _) => α
  | .inl (.inr (.inl _)) => d
  | .inl (.inr (.inr i)) => b i
  | .inr (.inl p) => G p.1 p.2
  | .inr (.inr i) => ψ i / thermalHeatCapacity

section Modes

variable {ν D : ℝ} {χA : Fin 3 → Fin 3 → Vec3 → ℝ} {χJ : Fin 3 → Vec3 → ℝ}

lemma sum_coefOf (α : ℝ) (b : Vec3) (d : ℝ) (G : Fin 3 → Fin 3 → ℝ) (ψ v : Vec3) :
    ∑ i, coefOf α b d G ψ i * modeFn χA χJ i v = collisionInvariant α b d v + correctorVel χA χJ G ψ v := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, coefOf, modeFn, Finset.univ_unique, Finset.sum_singleton,
    collisionInvariant, correctorVel, dot3, mul_one, mul_add, Finset.mul_sum]
  have e : ∀ a b c : ℝ, a * (b * c) = b * (a * c) := fun a b c => by ring
  simp only [e]
  ring

/-- `M^{1/4} / √M` is a multiple of `e^{|v|²/8}`. -/
lemma quarter_div_sqrt : ∃ K : ℝ, 0 < K ∧ ∀ v : Vec3,
    (Real.sqrt (unitMaxwellian v))⁻¹ * unitMaxwellian v ^ ((1 : ℝ) / 4) = K * Real.exp (1 / 8 * normSq3 v) := by
  have hp : (0 : ℝ) < (2 * Real.pi) ^ (-(3 : ℝ) / 2) := by positivity
  refine ⟨((2 * Real.pi) ^ (-(3 : ℝ) / 2)) ^ (-(1 : ℝ) / 4), by positivity, fun v => ?_⟩
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (H2.M_pos v).le, ← Real.rpow_add (H2.M_pos v), unitMaxwellian,
    Real.mul_rpow hp.le (Real.exp_pos _).le, ← Real.exp_mul,
    show -((1 : ℝ) / 2) + 1 / 4 = -(1 : ℝ) / 4 by norm_num,
    show -(normSq3 v) / 2 * (-(1 : ℝ) / 4) = 1 / 8 * normSq3 v by ring]

lemma velTame_of_decay {f : Vec3 → ℝ} (hc : Continuous f)
    (h : ∀ n : ℕ, ∃ C : ℝ, ∀ v, weightM v ^ n * |f v| ≤ C * unitMaxwellian v ^ ((1 : ℝ) / 4)) :
    VelTame fun v => (Real.sqrt (unitMaxwellian v))⁻¹ * f v := by
  have hs : ∀ v, 0 < Real.sqrt (unitMaxwellian v) := fun v => Real.sqrt_pos.mpr (H2.M_pos v)
  refine ⟨((Real.continuous_sqrt.comp H2.continuous_M).inv₀ fun v => (hs v).ne').mul hc, fun k => ?_⟩
  obtain ⟨C, hC⟩ := h (2 * k)
  obtain ⟨K, hK, hq⟩ := quarter_div_sqrt
  refine ⟨|C| * K, by positivity, fun v => ?_⟩
  have hw : weightM v ^ (2 * k) = (1 + normSq3 v) ^ k := by
    rw [pow_mul, weightM, Real.sq_sqrt (one_add_pos v).le]
  have hp := pow_pos (one_add_pos v) k
  have h1 := hC v
  rw [hw] at h1
  have hr : 0 ≤ unitMaxwellian v ^ ((1 : ℝ) / 4) := Real.rpow_nonneg (H2.M_pos v).le _
  have h2 : |f v| ≤ ((1 + normSq3 v) ^ k)⁻¹ * (|C| * unitMaxwellian v ^ ((1 : ℝ) / 4)) := by
    rw [le_inv_mul_iff₀ hp]
    exact h1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hr)
  rw [abs_mul, abs_of_pos (inv_pos.mpr (hs v))]
  calc (Real.sqrt (unitMaxwellian v))⁻¹ * |f v|
      ≤ (Real.sqrt (unitMaxwellian v))⁻¹ * (((1 + normSq3 v) ^ k)⁻¹ * (|C| * unitMaxwellian v ^ ((1 : ℝ) / 4))) :=
        mul_le_mul_of_nonneg_left h2 (inv_pos.mpr (hs v)).le
    _ = |C| * (((1 + normSq3 v) ^ k)⁻¹ *
          ((Real.sqrt (unitMaxwellian v))⁻¹ * unitMaxwellian v ^ ((1 : ℝ) / 4))) := by ring
    _ = _ := by rw [hq, ew]; ring

theorem modeFn_tame (hχ : IsWeightedCorrector ν D χA χJ) (i : Idx) : VelTame (modeFn χA χJ i) := by
  match i with
  | .inl (.inl _) => exact VelTame.one
  | .inl (.inr (.inl _)) => exact .of_poly isTame_energyMode
  | .inl (.inr (.inr i)) => exact .of_poly (IsTame.coord i)
  | .inr (.inl p) =>
    exact velTame_of_decay (hχ.continuous_A p.1 p.2) fun n => (hχ.decay_A n).imp fun C h v => h p.1 p.2 v
  | .inr (.inr i) => exact velTame_of_decay (hχ.continuous_J i) fun n => (hχ.decay_J n).imp fun C h v => h i v

lemma velTame_invariant (α : ℝ) (b : Vec3) (d : ℝ) : VelTame (collisionInvariant α b d) :=
  .of_poly (FluxCorrectorsAux.isTame_collisionInvariant α d b)

lemma velTame_correctorVel (hχ : IsWeightedCorrector ν D χA χJ) (G : Fin 3 → Fin 3 → ℝ) (ψ : Vec3) :
    VelTame (correctorVel χA χJ G ψ) := by
  have h : correctorVel χA χJ G ψ = fun v => ∑ i, coefOf 0 0 0 G ψ i * modeFn χA χJ i v := funext fun v => by
    rw [sum_coefOf]
    simp [collisionInvariant, dot3]
  rw [h]
  exact .sum _ fun i => (modeFn_tame hχ i).const_mul _

end Modes

/-! ### The coefficients -/

/-- Coefficients of `H(w, φ)`. -/
noncomputable def leadCoef (w : Vec3 → Vec3) (φ : Vec3 → ℝ) (i : Idx) (x : Vec3) : ℝ :=
  coefOf 0 (w x) (φ x / thermalHeatCapacity) 0 0 i

/-- Coefficients of `L⁻¹(∇w : A + J · ∇φ / c) + q - v · (D ∇φ + m) / c`. -/
noncomputable def corrCoef (D : ℝ) (w m : Vec3 → Vec3) (φ q : Vec3 → ℝ) (i : Idx) (x : Vec3) : ℝ :=
  coefOf (q x) (fun k => -(1 / thermalHeatCapacity) * (D * gradScalar3D φ x k + m x k)) 0
    (fun k l => gradScalar3D (fun y => w y k) x l) (gradScalar3D φ x) i

section Coefficients

variable {ν D : ℝ} {χA : Fin 3 → Fin 3 → Vec3 → ℝ} {χJ : Fin 3 → Vec3 → ℝ}

lemma comb_leadCoef (w : Vec3 → Vec3) (φ : Vec3 → ℝ) (x v : Vec3) :
    comb (leadCoef w φ) (modeFn χA χJ) x v = collisionInvariant 0 (w x) (φ x / thermalHeatCapacity) v := by
  unfold comb leadCoef
  rw [sum_coefOf]
  simp [correctorVel]

lemma comb_corrCoef (D : ℝ) (w m : Vec3 → Vec3) (φ q : Vec3 → ℝ) (x v : Vec3) :
    comb (corrCoef D w m φ q) (modeFn χA χJ) x v =
      collisionInvariant (q x) (fun k => -(1 / thermalHeatCapacity) * (D * gradScalar3D φ x k + m x k)) 0 v +
        correctorVel χA χJ (fun k l => gradScalar3D (fun y => w y k) x l) (gradScalar3D φ x) v :=
  sum_coefOf _ _ _ _ _ _

lemma hydroTest_eq_invariant (w : Vec3) (φ : ℝ) (v : Vec3) :
    hydroTest w φ v = collisionInvariant 0 w (φ / thermalHeatCapacity) v := by
  have h : dot3 v w = dot3 w v := by simp only [dot3, mul_comm]
  rw [hydroTest, collisionInvariant, h]
  ring

/-- `h₀` and `χ + p_ac` as combinations. -/
lemma approxTerm_parts (D : ℝ) (u : ℝ → Vec3 → Vec3) (z : BackwardPair) (s : ℝ) (x v : Vec3) :
    leadingTerm z s x v = comb (leadCoef (z.w s) (z.φ s)) (modeFn χA χJ) x v ∧
      microTerm χA χJ z s x v + acousticTerm D u z s x v =
        comb (corrCoef D (z.w s) (fun y k => u s y k * z.φ s y) (z.φ s) (z.q s)) (modeFn χA χJ) x v := by
  refine ⟨?_, ?_⟩
  · rw [comb_leadCoef, leadingTerm, hydroTest_eq_invariant]
  · rw [comb_corrCoef, microTerm, acousticTerm, collisionInvariant]
    simp only [dot3, Fin.sum_univ_three]
    ring

/-! ### Time curves and sizes -/

variable {t : ℝ}

lemma IsCurve.div_heat {f f' : ℝ → Vec3 → ℝ} (h : IsCurve t f f') :
    IsCurve t (fun s x => f s x / thermalHeatCapacity) (fun s x => f' s x / thermalHeatCapacity) :=
  (h.const_mul thermalHeatCapacity⁻¹).congr (fun _ _ _ => (div_eq_inv_mul _ _).symm)
    fun _ _ _ => (div_eq_inv_mul _ _).symm

lemma leadCoef_curve {w w' : ℝ → Vec3 → Vec3} {φ φ' : ℝ → Vec3 → ℝ}
    (hw : ∀ k : Fin 3, IsCurve t (fun s x => w s x k) (fun s x => w' s x k)) (hφ : IsCurve t φ φ') (i : Idx) :
    IsCurve t (fun s => leadCoef (w s) (φ s) i) (fun s => leadCoef (w' s) (φ' s) i) := by
  match i with
  | .inl (.inl _) => exact hφ.zero
  | .inl (.inr (.inl _)) => exact hφ.div_heat
  | .inl (.inr (.inr i)) => exact hw i
  | .inr (.inl p) => exact hφ.zero
  | .inr (.inr i) => exact hφ.zero.div_heat

lemma corrCoef_curve (D : ℝ) {w w' m m' : ℝ → Vec3 → Vec3} {φ φ' q q' : ℝ → Vec3 → ℝ}
    (hw : ∀ k : Fin 3, IsCurve t (fun s x => w s x k) (fun s x => w' s x k))
    (hm : ∀ k : Fin 3, IsCurve t (fun s x => m s x k) (fun s x => m' s x k)) (hφ : IsCurve t φ φ')
    (hq : IsCurve t q q') (i : Idx) :
    IsCurve t (fun s => corrCoef D (w s) (m s) (φ s) (q s) i)
      (fun s => corrCoef D (w' s) (m' s) (φ' s) (q' s) i) := by
  match i with
  | .inl (.inl _) => exact hq
  | .inl (.inr (.inl _)) => exact hφ.zero
  | .inl (.inr (.inr i)) => exact (((hφ.grad i).const_mul D).add (hm i)).const_mul _
  | .inr (.inl p) => exact (hw p.1).grad p.2
  | .inr (.inr i) => exact (hφ.grad i).div_heat

variable {n : ℕ} {C C' : ℝ}

lemma Size.div_heat {f : Vec3 → ℝ} (h : Size n f C) : Size n (fun x => f x / thermalHeatCapacity) C := by
  refine ((h.const_mul thermalHeatCapacity⁻¹).congr fun x => (div_eq_inv_mul _ _).symm).mono le_rfl ?_
  have h1 : |thermalHeatCapacity⁻¹| ≤ 1 := by unfold thermalHeatCapacity; norm_num [abs_of_pos]
  exact mul_le_of_le_one_left h.nonneg h1

lemma leadCoef_size {w : Vec3 → Vec3} {φ : Vec3 → ℝ} (hw : ∀ k : Fin 3, Size n (fun x => w x k) C)
    (hφ : Size n φ C) (i : Idx) : Size n (leadCoef w φ i) C := by
  have h0 := hφ.nonneg
  match i with
  | .inl (.inl _) => exact hφ.zero.mono le_rfl h0
  | .inl (.inr (.inl _)) => exact hφ.div_heat
  | .inl (.inr (.inr i)) => exact hw i
  | .inr (.inl p) => exact hφ.zero.mono le_rfl h0
  | .inr (.inr i) => exact hφ.zero.div_heat.mono le_rfl h0

lemma corrCoef_size (D : ℝ) {w m : Vec3 → Vec3} {φ q : Vec3 → ℝ} (hw : ∀ k : Fin 3, Size (n + 1) (fun x => w x k) C)
    (hm : ∀ k : Fin 3, Size n (fun x => m x k) C') (hφ : Size (n + 1) φ C) (hq : Size n q C) (i : Idx) :
    Size n (corrCoef D w m φ q i) ((1 + |D|) * C + C') := by
  have h0 := hφ.nonneg
  have h0' := (hm 0).nonneg
  have h1 : 0 ≤ |D| * C := mul_nonneg (abs_nonneg D) h0
  have h2 : C ≤ (1 + |D|) * C + C' := by rw [add_mul, one_mul]; linarith
  match i with
  | .inl (.inl _) => exact hq.mono le_rfl h2
  | .inl (.inr (.inl _)) => exact hq.zero.mono le_rfl (h0.trans h2)
  | .inl (.inr (.inr i)) =>
    refine ((((hφ.grad i).const_mul D).add (hm i)).const_mul _).mono le_rfl ?_
    have h3 : |-(1 / thermalHeatCapacity)| ≤ 1 := by unfold thermalHeatCapacity; norm_num [abs_of_pos]
    refine (mul_le_of_le_one_left (add_nonneg h1 h0') h3).trans ?_
    rw [add_mul, one_mul]; linarith
  | .inr (.inl p) => exact ((hw p.1).grad p.2).mono le_rfl h2
  | .inr (.inr i) => exact (hφ.grad i).div_heat.mono le_rfl h2

end Coefficients

end HardSphereFluctuations.Proofs.Fluctuation.ResidualAux
