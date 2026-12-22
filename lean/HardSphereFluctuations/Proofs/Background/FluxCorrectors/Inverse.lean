-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Background.Setting
import HardSphereFluctuations.Lemma62.H2_Basic
import HardSphereFluctuations.Proofs.CarlemanCollisionIdentity
import HardSphereFluctuations.Proofs.CollisionInvariantsAndOperators
import HardSphereFluctuations.Proofs.ConcreteCollisionRealization
import HardSphereFluctuations.Proofs.ConcreteCollisionSystem
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The inverse of `𝓛 = λ - 𝒦` on `L²(dv)`

The bounded inverse on the complement of the invariants, its values on the fluxes, and the solution in the larger
space `L²(M^{1/2})`, which gives the decay `𝓛⁻¹(√M f) = M^{1/4} x` with `x ∈ L²(dv)`.
-/

namespace HardSphereFluctuations.Proofs.Background.FluxCorrectorsAux

open scoped BigOperators
open MeasureTheory Set HardSphereFluctuations.Lemma62.H2

/-- `F ∈ L²(dv)` is orthogonal to the five modes `√M (1, v, √(2/3)(e+1))`. -/
def OrthModes (F : Vec3 → ℝ) : Prop := ∀ n : Fin 5, ∫ v : Vec3, invMode n v * F v = 0

/-- `u` solves `λ u - 𝒦 u = F` almost everywhere. -/
def SolvesL (u F : Vec3 → ℝ) : Prop :=
  (fun v : Vec3 => collisionFreq v * u v - ∫ w : Vec3, carlemanKernel 1 v w * u w) =ᵐ[volume] F

lemma OrthModes.congr {F G : Vec3 → ℝ} (h : OrthModes F) (hFG : F =ᵐ[volume] G) : OrthModes G := fun n => by
  rw [← h n]
  exact integral_congr_ae (by filter_upwards [hFG] with v hv; rw [hv])

lemma SolvesL.congr {u u' F F' : Vec3 → ℝ} (h : SolvesL u F) (hu : u =ᵐ[volume] u') (hF : F =ᵐ[volume] F') :
    SolvesL u' F' := by
  have hint : ∀ v : Vec3, (∫ w : Vec3, carlemanKernel 1 v w * u' w) =
      ∫ w : Vec3, carlemanKernel 1 v w * u w := fun v =>
    integral_congr_ae (by filter_upwards [hu] with w hw; rw [hw])
  unfold SolvesL at h ⊢
  filter_upwards [h, hu, hF] with v h1 h2 h3
  rw [hint, ← h2, h1, h3]

section Modes

variable {ψ : Fin 5 → L2Vec3} {P : L2Vec3 →L[ℝ] L2Vec3}

lemma inner_mode_eq
    (hψ : ∀ i : Fin 5, (ψ i : Vec3 → ℝ) =ᵐ[volume] fun v => (unitMaxwellian v) ^ ((1 : ℝ) / 2) * invBasis i v)
    (n : Fin 5) (F : L2Vec3) : inner ℝ (ψ n) F = ∫ v : Vec3, invMode n v * (F : Vec3 → ℝ) v := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hψ n] with v hv
  simp only [RCLike.inner_apply, conj_trivial]
  rw [hv, invMode, Real.sqrt_eq_rpow]
  ring

/-- The kernel of the projection on the modes is their orthogonal complement. -/
lemma proj_eq_zero_iff
    (hψ : ∀ i : Fin 5, (ψ i : Vec3 → ℝ) =ᵐ[volume] fun v => (unitMaxwellian v) ^ ((1 : ℝ) / 2) * invBasis i v)
    (hP : P = ∑ i : Fin 5, (innerSL ℝ (ψ i)).smulRight (ψ i)) (F : L2Vec3) :
    P F = 0 ↔ OrthModes (F : Vec3 → ℝ) := by
  have hPF : P F = ∑ i : Fin 5, inner ℝ (ψ i) F • ψ i := by
    simp only [hP, sum_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  constructor
  · intro h0 n
    have h1 : inner ℝ (P F) F = ∑ i : Fin 5, inner ℝ (ψ i) F ^ 2 := by
      rw [hPF, sum_inner]
      exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_left, sq]
    rw [h0, inner_zero_left] at h1
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).mp h1.symm n (Finset.mem_univ n)
    rw [← inner_mode_eq hψ n F]
    exact pow_eq_zero_iff two_ne_zero |>.mp h2
  · intro h
    rw [hPF]
    exact Finset.sum_eq_zero fun i _ => by rw [inner_mode_eq hψ i F, h i, zero_smul]

end Modes

/-- `R` is the inverse of `𝓛` on the complement of the modes. -/
structure IsInverseOperator (R : L2Vec3 →L[ℝ] L2Vec3) : Prop where
  orth : ∀ F : L2Vec3, OrthModes F → OrthModes (R F)
  solves : ∀ F : L2Vec3, OrthModes F → SolvesL (R F) F
  unique : ∀ F u : L2Vec3, OrthModes F → OrthModes u → SolvesL u F → u = R F

/-- The products of the fluxes in `⟨f, 𝓛⁻¹ g⟩`, (3.2), with positive coefficients. -/
structure HasIsotropicProducts (R : L2Vec3 →L[ℝ] L2Vec3) (ν D : ℝ) (FA : Fin 3 → Fin 3 → L2Vec3)
    (FJ : Fin 3 → L2Vec3) : Prop where
  pos_ν : 0 < ν
  pos_D : 0 < D
  viscosity : ν = (1 / 10 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3, inner ℝ (FA i j) (R (FA i j))
  diffusivity : D = (1 / (3 * thermalHeatCapacity)) * ∑ i : Fin 3, inner ℝ (FJ i) (R (FJ i))
  AA : ∀ i j k l, inner ℝ (FA i j) (R (FA k l)) = ν * isotropicRank4 i j k l
  JJ : ∀ i j, inner ℝ (FJ i) (R (FJ j)) = thermalHeatCapacity * D * kroneckerDelta i j
  AJ : ∀ i j k, inner ℝ (FA i j) (R (FJ k)) = 0
  JA : ∀ i j k, inner ℝ (FJ k) (R (FA i j)) = 0

/-- `(𝓛 + 𝒫) λ⁻¹` is injective on `L²(dv)`. -/
lemma injective_fredholm {K P invF sqrtInv : L2Vec3 →L[ℝ] L2Vec3} {ψ : Fin 5 → L2Vec3}
    (hK : ∀ f : L2Vec3, (K f : Vec3 → ℝ) =ᵐ[volume] fun v => ∫ w : Vec3, carlemanKernel 1 v w * f w)
    (hψ : ∀ i : Fin 5, (ψ i : Vec3 → ℝ) =ᵐ[volume] fun v => (unitMaxwellian v) ^ ((1 : ℝ) / 2) * invBasis i v)
    (hP : P = ∑ i : Fin 5, (innerSL ℝ (ψ i)).smulRight (ψ i))
    (hinv : ∀ f : L2Vec3, (invF f : Vec3 → ℝ) =ᵐ[volume] fun v => (collisionFreq v)⁻¹ * f v)
    (hsq : ∀ f : L2Vec3, (sqrtInv f : Vec3 → ℝ) =ᵐ[volume] fun v => (Real.sqrt (collisionFreq v))⁻¹ * f v) :
    Function.Injective (ContinuousLinearMap.id ℝ L2Vec3 - (K - P).comp invF) := by
  obtain ⟨_, _, K', P', invF', _, _, _, ψ', _, _, _, _, _, _, _, _, _, _, hK', hψ', hP', hinv', _, _, _, _, _,
    _, hprem⟩ := concrete_weighted_fredholm_intertwining_and_inversion_proof 1 zero_lt_one le_rfl
  have eK : K' = K := by
    ext1 f; apply Lp.ext_iff.mpr
    filter_upwards [hK' f, hK f] with v h1 h2; rw [h1, h2]
  have eI : invF' = invF := by
    ext1 f; apply Lp.ext_iff.mpr
    filter_upwards [hinv' f, hinv f] with v h1 h2; rw [h1, h2]
  have eψ : ψ' = ψ := by
    funext i; apply Lp.ext_iff.mpr
    filter_upwards [hψ' i, hψ i] with v h1 h2; rw [h1, h2]
  have eP : P' = P := by rw [hP', hP, eψ]
  subst eK eI eψ eP
  have h := carleman_three_b1_premises_proof K' sqrtInv ψ' hK hψ hsq
  exact (hprem ⟨h.1, h.2.2⟩).1

/-- The library operators at `b = 1`: the inverse of `𝓛`, symmetric, with the products (3.2). -/
theorem exists_inverse_operator :
    ∃ R : L2Vec3 →L[ℝ] L2Vec3, IsInverseOperator R ∧
      ∀ (FA : Fin 3 → Fin 3 → L2Vec3) (FJ : Fin 3 → L2Vec3),
        (∀ i j, MemLp (fun v => Real.sqrt (collisionFreq v) * Real.sqrt (unitMaxwellian v) *
          tracelessStress v i j) 2 volume) →
        (∀ i, MemLp (fun v => Real.sqrt (collisionFreq v) * Real.sqrt (unitMaxwellian v) *
          heatFluxMode v i) 2 volume) →
        (∀ i j, (FA i j : Vec3 → ℝ) =ᵐ[volume] fun v => Real.sqrt (unitMaxwellian v) * tracelessStress v i j) →
        (∀ i, (FJ i : Vec3 → ℝ) =ᵐ[volume] fun v => Real.sqrt (unitMaxwellian v) * heatFluxMode v i) →
        ∃ ν D : ℝ, HasIsotropicProducts R ν D FA FJ := by
  obtain ⟨K_1, P_1, invF, sqrtInv, ψ_1, O, S_equiv, R, _, _, hK1, hψ1, hP1, _, hSq, _, hS, hR,
    _, _, hDom, hPair, _, _, _, _, hν, hD, hAA, hJJ, hAJ⟩ :=
    concrete_collision_operator_system_realization_unconditional_proof
  obtain ⟨K', P', invF', sqrtInv', ψ', _, _, _, _, _, hK', hψ', hP', hInv', hSq', hrest⟩ :=
    concrete_L2_boltzmann_spectral_gap_and_inverse_proof
  -- the operators of the two theorems agree
  have eK : K' = K_1 := by
    ext1 f; apply Lp.ext_iff.mpr
    filter_upwards [hK' f, hK1 f] with v h1 h2; rw [h1, h2]
  have eS : sqrtInv' = sqrtInv := by
    ext1 f; apply Lp.ext_iff.mpr
    filter_upwards [hSq' f, hSq f] with v h1 h2; rw [h1, h2]
  have eψ : ψ' = ψ_1 := by
    funext i; apply Lp.ext_iff.mpr
    filter_upwards [hψ' i, hψ1 i] with v h1 h2; rw [h1, h2]
  have eP : P' = P_1 := by rw [hP', hP1, eψ]
  subst eK eS eψ eP
  have hprem := carleman_three_b1_premises_proof K' sqrtInv' ψ' hK' hψ' hSq'
  obtain ⟨S', R', _, _, hS', hR', _, _, hsymm, _, hker⟩ :=
    hrest.2 (injective_fredholm hK' hψ' hP' hInv' hSq') hprem.2.1
  have eSe : S' = S_equiv := ContinuousLinearEquiv.coe_injective (hS'.trans hS.symm)
  have eR : R' = R := by rw [hR', hR, eSe]
  subst eR
  have hsol : ∀ F : L2Vec3, OrthModes F → _ := fun F hF =>
    hker hprem.1 F ((proj_eq_zero_iff hψ' hP' F).mpr hF)
  refine ⟨R', ⟨fun F hF => (proj_eq_zero_iff hψ' hP' _).mp (hsol F hF).1, fun F hF => (hsol F hF).2.1,
    fun F u hF hu hs => (hsol F hF).2.2 u ((proj_eq_zero_iff hψ' hP' u).mpr hu) hs⟩, ?_⟩
  intro FA FJ hdA hdJ hFA hFJ
  have dA : ∀ i j, O.InvDomain (fun v => tracelessStress v i j) := fun i j => (hDom _).mpr (hdA i j)
  have dJ : ∀ i, O.InvDomain (fun v => heatFluxMode v i) := fun i => (hDom _).mpr (hdJ i)
  have pAA : ∀ i j k l, inner ℝ (FA i j) (R' (FA k l)) = O.viscosity * isotropicRank4 i j k l :=
    fun i j k l => by rw [← hAA, hPair _ _ _ _ (dA i j) (dA k l) (hFA i j) (hFA k l)]
  have pJJ : ∀ i j, inner ℝ (FJ i) (R' (FJ j)) = thermalHeatCapacity * O.diffusivity * kroneckerDelta i j :=
    fun i j => by rw [← hJJ, hPair _ _ _ _ (dJ i) (dJ j) (hFJ i) (hFJ j)]
  have pAJ : ∀ i j k, inner ℝ (FA i j) (R' (FJ k)) = 0 :=
    fun i j k => by rw [← hAJ i j k, hPair _ _ _ _ (dA i j) (dJ k) (hFA i j) (hFJ k)]
  refine ⟨O.viscosity, O.diffusivity, hν, hD, ?_, ?_, pAA, pJJ, pAJ, fun i j k => ?_⟩
  · unfold CollisionOperatorSystem.viscosity
    congr 1
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      hPair _ _ _ _ (dA i j) (dA i j) (hFA i j) (hFA i j)
  · unfold CollisionOperatorSystem.diffusivity
    congr 1
    exact Finset.sum_congr rfl fun i _ => hPair _ _ _ _ (dJ i) (dJ i) (hFJ i) (hFJ i)
  · rw [← hsymm, real_inner_comm]; exact pAJ i j k

/-- `𝒦` acts on `L²(dv)`. -/
lemma memLp_kernel {u : Vec3 → ℝ} (hu : MemLp u 2 volume) :
    MemLp (fun v => ∫ w : Vec3, carlemanKernel 1 v w * u w) 2 volume := by
  obtain ⟨K, _, _, _, _, _, hK, _⟩ := concrete_hard_sphere_L2_operators_proof 1 zero_lt_one one_lt_two
  refine (Lp.memLp (K (hu.toLp u))).ae_eq ((hK _).trans (ae_of_all _ fun v => ?_))
  exact integral_congr_ae (by filter_upwards [hu.coeFn_toLp] with w hw; rw [hw])

/-- The solution of `λ u - 𝒦 u = √M f` in `L²(dv)` orthogonal to the modes is `M^{1/4} x` with `x ∈ L²(dv)`. -/
theorem half_weight_solution {f u : Vec3 → ℝ}
    (hf : MemLp (fun v => (unitMaxwellian v) ^ ((1 : ℝ) / 4) * f v) 2 volume)
    (hu : MemLp u 2 volume) (ho : OrthModes u)
    (hs : SolvesL u (fun v => Real.sqrt (unitMaxwellian v) * f v)) :
    ∃ x : Vec3 → ℝ, MemLp x 2 volume ∧ u =ᵐ[volume] fun v => (unitMaxwellian v) ^ ((1 : ℝ) / 4) * x v := by
  obtain ⟨K_b, P_b, K_1, P_1, invF, J, _, _, ψ_1, _, _, _, _, _, _, _, _, _, _, hK1, hψ1, hP1, hinv, hJ, _, _,
    hJI, hJT, _, hprem⟩ :=
    concrete_weighted_fredholm_intertwining_and_inversion_proof (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨_, _, _, sqrtInv, _, _, _, _, _, _, _, _, _, _, hSq, _⟩ :=
    concrete_L2_boltzmann_spectral_gap_and_inverse_proof
  have h3 := carleman_three_b1_premises_proof K_1 sqrtInv ψ_1 hK1 hψ1 hSq
  obtain ⟨hInj, hUnit⟩ := hprem ⟨h3.1, h3.2.2⟩
  have e4 : ((1 : ℝ) - 1 / 2) / 2 = 1 / 4 := by norm_num
  rw [e4] at hJ
  obtain ⟨W, hW⟩ := hUnit
  set Fb : L2Vec3 := hf.toLp _
  set U : L2Vec3 := hu.toLp u
  have hU : (U : Vec3 → ℝ) =ᵐ[volume] u := hu.coeFn_toLp
  set G : L2Vec3 := W.inv Fb
  have hG : (ContinuousLinearMap.id ℝ L2Vec3 - (K_b - P_b).comp invF) G = Fb := by
    rw [← hW]
    have h := congrFun (congrArg DFunLike.coe W.val_inv) Fb
    exact h
  -- `λ u = √M f + 𝒦 u` as an element of `L²`
  set L : L2Vec3 := J Fb + K_1 U
  have hL : (L : Vec3 → ℝ) =ᵐ[volume] fun v => collisionFreq v * u v := by
    filter_upwards [Lp.coeFn_add (J Fb) (K_1 U), hJ Fb, hf.coeFn_toLp, hK1 U, hs] with v h1 h2 h4 h5 h6
    have h7 : (∫ w : Vec3, carlemanKernel 1 v w * (U : Vec3 → ℝ) w) =
        ∫ w : Vec3, carlemanKernel 1 v w * u w :=
      integral_congr_ae (by filter_upwards [hU] with w hw; rw [hw])
    have h8 : (unitMaxwellian v) ^ ((1 : ℝ) / 4) * (unitMaxwellian v) ^ ((1 : ℝ) / 4) =
        Real.sqrt (unitMaxwellian v) := by
      rw [← Real.rpow_add (M_pos v), Real.sqrt_eq_rpow]; norm_num
    rw [h1, Pi.add_apply, h2, h4, h5, h7, ← mul_assoc, h8]
    linarith
  have hIL : invF L = U := by
    apply Lp.ext_iff.mpr
    filter_upwards [hinv L, hL, hU] with v h1 h2 h4
    rw [h1, h2, h4, inv_mul_cancel_left₀ (freq_pos v).ne']
  have hPU : P_1 U = 0 := (proj_eq_zero_iff hψ1 hP1 U).mpr (ho.congr hU.symm)
  have hTL : (ContinuousLinearMap.id ℝ L2Vec3 - (K_1 - P_1).comp invF) L = J Fb := by
    simp only [sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, hIL, hPU, sub_zero]
    exact add_sub_cancel_right _ _
  have hTJ : (ContinuousLinearMap.id ℝ L2Vec3 - (K_1 - P_1).comp invF) (J G) = J Fb := by
    have h := congrFun (congrArg DFunLike.coe hJT) G
    simp only [ContinuousLinearMap.comp_apply] at h
    rw [hG] at h
    exact h.symm
  have hLG : L = J G := hInj (hTL.trans hTJ.symm)
  have hUx : U = J (invF G) := by
    have h := congrFun (congrArg DFunLike.coe hJI) G
    simp only [ContinuousLinearMap.comp_apply] at h
    rw [← hIL, hLG, h]
  refine ⟨invF G, Lp.memLp _, hU.symm.trans ?_⟩
  rw [hUx]
  exact hJ (invF G)

end HardSphereFluctuations.Proofs.Background.FluxCorrectorsAux
