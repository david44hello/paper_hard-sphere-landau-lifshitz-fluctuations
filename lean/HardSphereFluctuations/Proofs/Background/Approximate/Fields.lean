-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Background.Approximate.Profile
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The second order term of the fluid fields and the solvability condition

The coefficients of `√M b`, `√M ∂_t b`, `√M ∂_k b` as profiles, and the three identities in `H` behind
`𝒫 (√M ∂_t a + v · ∇(√M b)) = 0`: the heat equation, the momentum equation and again the heat equation.
-/

namespace HardSphereFluctuations.Proofs.Background.ApproximateAux

open scoped BigOperators
open MeasureTheory Set Filter

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {A : SpaceAlgebra H} {ν D T : ℝ}
  {χA : Fin 3 → Fin 3 → Vec3 → ℝ} {χJ : Fin 3 → Vec3 → ℝ}

/-! ### The coefficients of the amplitude -/

/-- The coefficients of `a` in the modes: `u_i` and `θ`. -/
def coef (Φ : FluidCurves A ν D T) (α : Option (Fin 3)) (t : ℝ) : H :=
  match α with
  | none => Φ.Θ t
  | some i => Φ.U i t

/-- The coefficients of `∂_t a`. -/
def coefT (Φ : FluidCurves A ν D T) (α : Option (Fin 3)) (t : ℝ) : H :=
  match α with
  | none => Φ.Θt t
  | some i => Φ.Ut i t

/-- The coefficients of `∂_k a`. -/
def coefX (Φ : FluidCurves A ν D T) (α : Option (Fin 3)) (t : ℝ) (k : Fin 3) : H :=
  match α with
  | none => Φ.Θx t k
  | some i => Φ.Ux i t k

lemma coef_c1 (Φ : FluidCurves A ν D T) (α : Option (Fin 3)) :
    IsSpaceTimeC1 A T (coef Φ α) (coefT Φ α) (coefX Φ α) := by
  cases α with
  | none => exact Φ.c1_Θ
  | some i => exact Φ.c1_U i

lemma amp_eq (Φ : FluidCurves A ν D T) (t : ℝ) (v : Vec3) :
    Φ.amp t v = ∑ α, mode α v • coef Φ α t := by
  rw [Fintype.sum_option, add_comm]; rfl

lemma ampT_eq (Φ : FluidCurves A ν D T) (t : ℝ) (v : Vec3) :
    ∑ i : Fin 3, v i • Φ.Ut i t + energyMode v • Φ.Θt t = ∑ α, mode α v • coefT Φ α t := by
  rw [Fintype.sum_option, add_comm]; rfl

lemma ampX_eq (Φ : FluidCurves A ν D T) (t : ℝ) (v : Vec3) (k : Fin 3) :
    ∑ i : Fin 3, v i • Φ.Ux i t k + energyMode v • Φ.Θx t k = ∑ α, mode α v • coefX Φ α t k := by
  rw [Fintype.sum_option, add_comm]; rfl

/-! ### The second order term as a profile -/

/-- The profile of `√M b`. -/
noncomputable def secondProf (Φ : FluidCurves A ν D T) (χA : Fin 3 → Fin 3 → Vec3 → ℝ)
    (χJ : Fin 3 → Vec3 → ℝ) (t : ℝ) : Vec3 → H :=
  prof χA χJ (fun α β => (1 / 2 : ℝ) • A.mul (coef Φ α t) (coef Φ β t))
    (fun i => D • Φ.Θx t i - A.mul (Φ.U i t) (Φ.Θ t))
    (Φ.P t - (1 / 2 : ℝ) • ∑ i : Fin 3, A.mul (Φ.U i t) (Φ.U i t) -
      (thermalHeatCapacity / 2) • A.mul (Φ.Θ t) (Φ.Θ t))
    (fun i j => Φ.Ux j t i) (fun i => Φ.Θx t i)

/-- The profile of `√M ∂_t b`. -/
noncomputable def secondProfT (Φ : FluidCurves A ν D T) (χA : Fin 3 → Fin 3 → Vec3 → ℝ)
    (χJ : Fin 3 → Vec3 → ℝ) (t : ℝ) : Vec3 → H :=
  prof χA χJ
    (fun α β => (1 / 2 : ℝ) • (A.mul (coefT Φ α t) (coef Φ β t) + A.mul (coef Φ α t) (coefT Φ β t)))
    (fun i => D • Φ.Θxt i t - (A.mul (Φ.Ut i t) (Φ.Θ t) + A.mul (Φ.U i t) (Φ.Θt t)))
    (Φ.Pt t - (1 / 2 : ℝ) • ∑ i : Fin 3, (A.mul (Φ.Ut i t) (Φ.U i t) + A.mul (Φ.U i t) (Φ.Ut i t)) -
      (thermalHeatCapacity / 2) • (A.mul (Φ.Θt t) (Φ.Θ t) + A.mul (Φ.Θ t) (Φ.Θt t)))
    (fun i j => Φ.Uxt j i t) (fun i => Φ.Θxt i t)

/-- The profile of `√M ∂_k b`. -/
noncomputable def secondProfX (Φ : FluidCurves A ν D T) (χA : Fin 3 → Fin 3 → Vec3 → ℝ)
    (χJ : Fin 3 → Vec3 → ℝ) (t : ℝ) (k : Fin 3) : Vec3 → H :=
  prof χA χJ
    (fun α β => (1 / 2 : ℝ) • (A.mul (coefX Φ α t k) (coef Φ β t) + A.mul (coef Φ α t) (coefX Φ β t k)))
    (fun i => D • Φ.Θxx i t k - (A.mul (Φ.Ux i t k) (Φ.Θ t) + A.mul (Φ.U i t) (Φ.Θx t k)))
    (Φ.Px t k - (1 / 2 : ℝ) • ∑ i : Fin 3, (A.mul (Φ.Ux i t k) (Φ.U i t) + A.mul (Φ.U i t) (Φ.Ux i t k)) -
      (thermalHeatCapacity / 2) • (A.mul (Φ.Θx t k) (Φ.Θ t) + A.mul (Φ.Θ t) (Φ.Θx t k)))
    (fun i j => Φ.Uxx j i t k) (fun i => Φ.Θxx i t k)

lemma quad_c1 (Φ : FluidCurves A ν D T) (α β : Option (Fin 3)) :
    IsSpaceTimeC1 A T (fun t => (1 / 2 : ℝ) • A.mul (coef Φ α t) (coef Φ β t))
      (fun t => (1 / 2 : ℝ) • (A.mul (coefT Φ α t) (coef Φ β t) + A.mul (coef Φ α t) (coefT Φ β t)))
      (fun t k => (1 / 2 : ℝ) • (A.mul (coefX Φ α t k) (coef Φ β t) + A.mul (coef Φ α t) (coefX Φ β t k))) :=
  (c1_mul (coef_c1 Φ α) (coef_c1 Φ β)).const_smul _

lemma flux_c1 (Φ : FluidCurves A ν D T) (i : Fin 3) :
    IsSpaceTimeC1 A T (fun t => D • Φ.Θx t i - A.mul (Φ.U i t) (Φ.Θ t))
      (fun t => D • Φ.Θxt i t - (A.mul (Φ.Ut i t) (Φ.Θ t) + A.mul (Φ.U i t) (Φ.Θt t)))
      (fun t k => D • Φ.Θxx i t k - (A.mul (Φ.Ux i t k) (Φ.Θ t) + A.mul (Φ.U i t) (Φ.Θx t k))) :=
  c1_sub ((Φ.c1_Θx i).const_smul D) (c1_mul (Φ.c1_U i) Φ.c1_Θ)

lemma const_c1 (Φ : FluidCurves A ν D T) :
    IsSpaceTimeC1 A T
      (fun t => Φ.P t - (1 / 2 : ℝ) • ∑ i : Fin 3, A.mul (Φ.U i t) (Φ.U i t) -
        (thermalHeatCapacity / 2) • A.mul (Φ.Θ t) (Φ.Θ t))
      (fun t => Φ.Pt t - (1 / 2 : ℝ) • ∑ i : Fin 3, (A.mul (Φ.Ut i t) (Φ.U i t) + A.mul (Φ.U i t) (Φ.Ut i t)) -
        (thermalHeatCapacity / 2) • (A.mul (Φ.Θt t) (Φ.Θ t) + A.mul (Φ.Θ t) (Φ.Θt t)))
      (fun t k => Φ.Px t k -
        (1 / 2 : ℝ) • ∑ i : Fin 3, (A.mul (Φ.Ux i t k) (Φ.U i t) + A.mul (Φ.U i t) (Φ.Ux i t k)) -
        (thermalHeatCapacity / 2) • (A.mul (Φ.Θx t k) (Φ.Θ t) + A.mul (Φ.Θ t) (Φ.Θx t k))) :=
  c1_sub (c1_sub Φ.c1_P ((c1_sum _ fun i => c1_mul (Φ.c1_U i) (Φ.c1_U i)).const_smul _))
    ((c1_mul Φ.c1_Θ Φ.c1_Θ).const_smul _)

lemma secondProf_c1 (Φ : FluidCurves A ν D T) (v : Vec3) :
    IsSpaceTimeC1 A T (fun t => secondProf Φ χA χJ t v) (fun t => secondProfT Φ χA χJ t v)
      (fun t k => secondProfX Φ χA χJ t k v) :=
  prof_c1 (quad_c1 Φ) (flux_c1 Φ) (const_c1 Φ) (fun i j => Φ.c1_Ux j i) (fun i => Φ.c1_Θx i) v

lemma secondProf_path (Φ : FluidCurves A ν D T) (hχ : IsFluxCorrector ν D χA χJ) :
    PathY T (secondProf Φ χA χJ) := by
  have h := prof_path hχ (polyGrowth_const 1) (fun α β => c1_continuousOn (quad_c1 Φ α β))
    (fun i => c1_continuousOn (flux_c1 Φ i)) (c1_continuousOn (const_c1 Φ))
    (fun i j => c1_continuousOn (Φ.c1_Ux j i)) (fun i => c1_continuousOn (Φ.c1_Θx i))
  exact h.congr fun t _ v => (one_smul ℝ _).symm

lemma secondProfT_path (Φ : FluidCurves A ν D T) (hχ : IsFluxCorrector ν D χA χJ) :
    PathY T (secondProfT Φ χA χJ) := by
  have h := prof_path hχ (polyGrowth_const 1) (fun α β => (quad_c1 Φ α β).continuousOn_deriv)
    (fun i => (flux_c1 Φ i).continuousOn_deriv) (const_c1 Φ).continuousOn_deriv
    (fun i j => (Φ.c1_Ux j i).continuousOn_deriv) (fun i => (Φ.c1_Θx i).continuousOn_deriv)
  exact h.congr fun t _ v => (one_smul ℝ _).symm

lemma secondProfX_path (Φ : FluidCurves A ν D T) (hχ : IsFluxCorrector ν D χA χJ) :
    PathY T (fun t v => ∑ k : Fin 3, v k • secondProfX Φ χA χJ t k v) :=
  path_sum _ fun k => prof_path hχ (polyGrowth_coord k)
    (fun α β => continuousOn_pi.mp (quad_c1 Φ α β).continuousOn_grad k)
    (fun i => continuousOn_pi.mp (flux_c1 Φ i).continuousOn_grad k)
    (continuousOn_pi.mp (const_c1 Φ).continuousOn_grad k)
    (fun i j => continuousOn_pi.mp (Φ.c1_Ux j i).continuousOn_grad k)
    (fun i => continuousOn_pi.mp (Φ.c1_Θx i).continuousOn_grad k)

/-! ### Contractions of the moment tensors -/

lemma momTwo_sum (j k : Fin 3) (Q : Option (Fin 3) → Option (Fin 3) → H) :
    ∑ α, ∑ β, momTwo j k α β • Q α β =
      kroneckerDelta j k • (∑ a : Fin 3, Q (some a) (some a) + thermalHeatCapacity • Q none none) +
        Q (some j) (some k) + Q (some k) (some j) := by
  simp only [Fintype.sum_option, momTwo, Fin.sum_univ_three]
  fin_cases j <;> fin_cases k <;> simp [kroneckerDelta] <;> module

lemma momHeat_sum (k : Fin 3) (Q : Option (Fin 3) → Option (Fin 3) → H) :
    ∑ α, ∑ β, momHeat k α β • Q α β = thermalHeatCapacity • (Q (some k) none + Q none (some k)) := by
  simp only [Fintype.sum_option, momHeat, Fin.sum_univ_three]
  fin_cases k <;> simp [kroneckerDelta] <;> module

lemma isotropic_sum (c : ℝ) (j k : Fin 3) (X : Fin 3 → Fin 3 → H) :
    ∑ a, ∑ b, (c * isotropicRank4 j k a b) • X a b =
      c • (X j k + X k j - ((2 / 3 : ℝ) * kroneckerDelta j k) • ∑ a, X a a) := by
  simp only [Fin.sum_univ_three, isotropicRank4]
  fin_cases j <;> fin_cases k <;> simp [kroneckerDelta] <;> module

/-! ### The identities behind the solvability condition -/

/-- `∇(∇ · u) = 0`. -/
lemma grad_div (Φ : FluidCurves A ν D T) {t : ℝ} (ht : t ∈ Icc 0 T) (k : Fin 3) :
    ∑ i : Fin 3, Φ.Uxx i i t k = 0 := by
  have h := (c1_sum Finset.univ fun i => Φ.c1_Ux i i).hasGrad t ht
  simp only [Φ.div_free t ht] at h
  exact congrFun (gradient_unique h gradient_zero) k

lemma mul_div (Φ : FluidCurves A ν D T) {t : ℝ} (ht : t ∈ Icc 0 T) (x : H) :
    ∑ k : Fin 3, A.mul x (Φ.Ux k t k) = 0 := by
  rw [← map_sum, Φ.div_free t ht, map_zero]

/-- Test function `1`: `-∂_t θ + ∇ · d = 0`. -/
lemma solve_mass (Φ : FluidCurves A ν D T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    -Φ.Θt t + ∑ k : Fin 3,
      (D • Φ.Θxx k t k - (A.mul (Φ.Ux k t k) (Φ.Θ t) + A.mul (Φ.U k t) (Φ.Θx t k))) = 0 := by
  have h1 := Φ.heat t ht
  have h2 := mul_div Φ ht (Φ.Θ t)
  simp only [Fin.sum_univ_three, A.mul_comm _ (Φ.Θ t)] at h1 h2 ⊢
  linear_combination (norm := module) -h1 - h2

/-- Test function `v_j`: the momentum equation. -/
lemma solve_momentum (Φ : FluidCurves A ν D T) {t : ℝ} (ht : t ∈ Icc 0 T) (j : Fin 3) :
    Φ.Ut j t + ∑ k : Fin 3,
      (∑ α, ∑ β, momTwo j k α β •
          ((1 / 2 : ℝ) • (A.mul (coefX Φ α t k) (coef Φ β t) + A.mul (coef Φ α t) (coefX Φ β t k))) +
        kroneckerDelta j k • (Φ.Px t k -
          (1 / 2 : ℝ) • ∑ i : Fin 3, (A.mul (Φ.Ux i t k) (Φ.U i t) + A.mul (Φ.U i t) (Φ.Ux i t k)) -
          (thermalHeatCapacity / 2) • (A.mul (Φ.Θx t k) (Φ.Θ t) + A.mul (Φ.Θ t) (Φ.Θx t k))) -
        ∑ a, ∑ b, (ν * isotropicRank4 j k a b) • Φ.Uxx b a t k) = 0 := by
  have h1 := Φ.momentum t ht j
  have h2 := mul_div Φ ht (Φ.U j t)
  have h3 := grad_div Φ ht j
  have h4 : ∑ k : Fin 3, Φ.Uxx k j t k = 0 := by
    rw [← h3]; exact Finset.sum_congr rfl fun k _ => Φ.hess_symm t ht k j k
  have e : ∀ k : Fin 3, (∑ α, ∑ β, momTwo j k α β •
          ((1 / 2 : ℝ) • (A.mul (coefX Φ α t k) (coef Φ β t) + A.mul (coef Φ α t) (coefX Φ β t k))) +
        kroneckerDelta j k • (Φ.Px t k -
          (1 / 2 : ℝ) • ∑ i : Fin 3, (A.mul (Φ.Ux i t k) (Φ.U i t) + A.mul (Φ.U i t) (Φ.Ux i t k)) -
          (thermalHeatCapacity / 2) • (A.mul (Φ.Θx t k) (Φ.Θ t) + A.mul (Φ.Θ t) (Φ.Θx t k))) -
        ∑ a, ∑ b, (ν * isotropicRank4 j k a b) • Φ.Uxx b a t k) =
      kroneckerDelta j k • (Φ.Px t k + ((2 / 3 : ℝ) * ν) • ∑ a : Fin 3, Φ.Uxx a a t k) +
        A.mul (Φ.U j t) (Φ.Ux k t k) + A.mul (Φ.U k t) (Φ.Ux j t k) -
          ν • (Φ.Uxx k j t k + Φ.Uxx j k t k) := fun k => by
    rw [momTwo_sum, isotropic_sum ν j k fun a b => Φ.Uxx b a t k]
    simp only [coef, coefX, ← Finset.smul_sum, A.mul_comm (Φ.Ux _ t _) (Φ.U _ t),
      A.mul_comm (Φ.Θx t k) (Φ.Θ t)]
    module
  have h5 : ∑ k : Fin 3, kroneckerDelta j k • (Φ.Px t k + ((2 / 3 : ℝ) * ν) • ∑ a : Fin 3, Φ.Uxx a a t k) =
      Φ.Px t j := by
    simp only [kroneckerDelta, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, h3,
      smul_zero, add_zero]
  rw [Finset.sum_congr rfl fun k _ => e k]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, h5, h2, ← Finset.smul_sum, h4]
  linear_combination (norm := module) h1

/-- Test function `e`: `c` times the heat equation. -/
lemma solve_heat (Φ : FluidCurves A ν D T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    thermalHeatCapacity • Φ.Θt t + ∑ k : Fin 3,
      (∑ α, ∑ β, momHeat k α β •
          ((1 / 2 : ℝ) • (A.mul (coefX Φ α t k) (coef Φ β t) + A.mul (coef Φ α t) (coefX Φ β t k))) -
        (thermalHeatCapacity * D) • Φ.Θxx k t k) = 0 := by
  have h1 := Φ.heat t ht
  have h2 := mul_div Φ ht (Φ.Θ t)
  simp only [momHeat_sum, coef, coefX, A.mul_comm (Φ.Ux _ t _) (Φ.Θ t), A.mul_comm (Φ.Θx t _) (Φ.U _ t)]
  simp only [Fin.sum_univ_three] at h1 h2 ⊢
  linear_combination (norm := module) thermalHeatCapacity • h1 + thermalHeatCapacity • h2

/-! ### The moments of the order-one residual -/

section Solvability

variable [CompleteSpace H] (Φ : FluidCurves A ν D T) (hχ : IsFluxCorrector ν D χA χJ)

/-- `√M ∂_t a + v · ∇(√M b)`. -/
noncomputable def residual (Φ : FluidCurves A ν D T) (χA : Fin 3 → Fin 3 → Vec3 → ℝ)
    (χJ : Fin 3 → Vec3 → ℝ) (t : ℝ) (v : Vec3) : H :=
  Real.sqrt (unitMaxwellian v) • ∑ α, mode α v • coefT Φ α t + ∑ k : Fin 3, v k • secondProfX Φ χA χJ t k v

lemma residual_test {t : ℝ} {g : Vec3 → ℝ} (hg : PolyGrowth g) {m : Option (Fin 3) → ℝ}
    (hm : ∀ α, ∫ v : Vec3, unitMaxwellian v * (g v * mode α v) = m α) {n : Fin 3 → H}
    (hn : ∀ k, HasInt (fun v => (Real.sqrt (unitMaxwellian v) * (g v * v k)) • secondProfX Φ χA χJ t k v) (n k))
    (hs : ∑ α, m α • coefT Φ α t + ∑ k, n k = 0) :
    HasInt (fun v => (Real.sqrt (unitMaxwellian v) * g v) • residual Φ χA χJ t v) 0 := by
  have h1 := hasInt_sum Finset.univ fun α =>
    hasInt_smul (rapidDecay_maxwellian_mul (hg.mul (polyGrowth_mode α))) (hm α) (coefT Φ α t)
  refine (h1.add (hasInt_sum Finset.univ hn)).congr (fun v => ?_) hs.symm
  simp only [residual, smul_add, Finset.smul_sum, smul_smul, ← sqrtM_test, mul_assoc]

include hχ

lemma residual_mass {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasInt (fun v => (Real.sqrt (unitMaxwellian v) * 1) • residual Φ χA χJ t v) 0 := by
  have hn : ∀ k, HasInt (fun v => (Real.sqrt (unitMaxwellian v) * (1 * v k)) • secondProfX Φ χA χJ t k v)
      (D • Φ.Θxx k t k - (A.mul (Φ.Ux k t k) (Φ.Θ t) + A.mul (Φ.U k t) (Φ.Θx t k))) := fun k =>
    (prof_mass hχ _ (fun i => D • Φ.Θxx i t k - (A.mul (Φ.Ux i t k) (Φ.Θ t) + A.mul (Φ.U i t) (Φ.Θx t k)))
      _ _ _ k).congr (fun v => by rw [one_mul]; rfl) rfl
  refine residual_test Φ (polyGrowth_const 1) (m := fun α => match α with | none => -1 | some _ => 0)
    (fun α => ?_) hn ?_
  · rcases α with _ | i <;> simp only [mode, one_mul]
    · exact mom_energy
    · exact mom_odd fun v => rfl
  · simpa [Fintype.sum_option, coefT] using solve_mass Φ ht

lemma residual_momentum {t : ℝ} (ht : t ∈ Icc 0 T) (j : Fin 3) :
    HasInt (fun v => (Real.sqrt (unitMaxwellian v) * v j) • residual Φ χA χJ t v) 0 := by
  refine residual_test Φ (polyGrowth_coord j)
    (m := fun α => match α with | none => 0 | some i => kroneckerDelta j i)
    (fun α => ?_) (fun k => prof_stress hχ _ _ _ _ _ j k) ?_
  · rcases α with _ | i <;> simp only [mode]
    · exact mom_odd fun v => by rw [energyMode_neg, Pi.neg_apply]; ring
    · exact mom_vv j i
  · have h := solve_momentum Φ ht j
    simpa [Fintype.sum_option, coefT, kroneckerDelta, ite_smul] using h

lemma residual_heat {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasInt (fun v => (Real.sqrt (unitMaxwellian v) * energyMode v) • residual Φ χA χJ t v) 0 := by
  refine residual_test Φ polyGrowth_energyMode
    (m := fun α => match α with | none => thermalHeatCapacity | some _ => 0)
    (fun α => ?_) (fun k => prof_heat hχ _ _ _ _ _ k) ?_
  · rcases α with _ | i <;> simp only [mode]
    · exact mom_energy_sq
    · exact mom_odd fun v => by rw [energyMode_neg, Pi.neg_apply]; ring
  · simpa [Fintype.sum_option, coefT] using solve_heat Φ ht

/-- The order-one residual is orthogonal to the collision invariants. -/
lemma residual_orth {t : ℝ} (ht : t ∈ Icc 0 T) (i : Fin 5) :
    ∫ v : Vec3, invMode i v • residual Φ χA χJ t v = 0 := by
  fin_cases i
  · exact (residual_mass Φ hχ ht).2
  · exact (residual_momentum Φ hχ ht 0).2
  · exact (residual_momentum Φ hχ ht 1).2
  · exact (residual_momentum Φ hχ ht 2).2
  · have h := ((residual_heat Φ hχ ht).add (residual_mass Φ hχ ht)).const_smul (Real.sqrt (2 / 3))
    refine (h.congr (g := fun v => invMode 4 v • residual Φ χA χJ t v) (n := 0) (fun v => ?_) (by simp)).2
    have e : invMode 4 v = Real.sqrt (unitMaxwellian v) * (Real.sqrt (2 / 3) * (energyMode v + 1)) := rfl
    rw [e]
    module

end Solvability

end HardSphereFluctuations.Proofs.Background.ApproximateAux
