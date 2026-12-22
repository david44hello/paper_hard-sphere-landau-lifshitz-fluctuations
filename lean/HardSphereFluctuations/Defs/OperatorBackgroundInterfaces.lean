-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.CoreSpaces
public import HardSphereFluctuations.Defs.AnalysisCore
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Order.Filter.Basic

@[expose] public section

namespace HardSphereFluctuations

open scoped BigOperators
open Filter Topology MeasureTheory

/-! ### Section 3: an abstract record for the linearized operator and its fluxes -/

/-- An abstract form of Lemma 3.1 for the linearized hard-sphere operator `L = λ - K`.

The record is abstract. Its fields are data with the listed laws and nothing more. The names say what the data stand
for in the intended example:
1. `FormFn` is any type. No law identifies it with `L²(λ M)`. `dirichletForm` is not assumed bilinear or symmetric.
   `orthFormNormSq`, `compactForm`, `IsZeroOrth` and `smulForm` have only the laws listed.
2. `L2Mb b` is any real Banach space, and `conjEquiv b` is any linear homeomorphism onto `L²(ℝ³)`. No pointwise
   formula is given for them. `K_op b` is tied to the kernel (3.3) through `conjEquiv b` for `0 < b < 2`.
3. `P_op b` is a sum of five maps of rank at most one. It is not said to be a projection.
4. `invFreqOp b` is any bounded operator. No law says that it multiplies by `λ⁻¹`.
5. `SelfAdjointOnL2M` is a free proposition.
6. `InvDomain` has closure and membership laws only.
7. `invPairing` is tied to `dirichletForm` only for functions orthogonal to the collision invariants.

`op_lem` in `Paper/Statements.lean` holds for every such record. The operators of the paper are in two other theorems
of that file. `concrete_collision_operator_system_realization_unconditional` gives a record in which `K_op`, `P_op`,
`invFreqOp`, `InvDomain` and `invPairing` have the formulas of the paper, and it states the spectral gap for the
operators on `L²(ℝ³)`. `concrete_unbounded_L_self_adjoint` states the self-adjointness of `L`. -/
structure CollisionOperatorSystem where
  /-- Any type. It stands for the form domain `L²(λ M)`. -/
  FormFn : Type
  /-- Any real function of two arguments. It stands for `⟨h, L k⟩`. -/
  dirichletForm : FormFn → FormFn → ℝ
  /-- Stands for `⟨λ |Q h|²⟩`, where `Q h` is the part of `h` orthogonal to the collision invariants. -/
  orthFormNormSq : FormFn → ℝ
  /-- Stands for `⟨Q h, K Q h⟩`. It is constrained by `dirichlet_eq_sub` and `weakCompactMinimizer` only. -/
  compactForm : FormFn → ℝ
  /-- Stands for `Q h = 0`. -/
  IsZeroOrth : FormFn → Prop
  /-- Stands for the multiplication of `h` by a number. Only the two scaling laws below use it. -/
  smulForm : ℝ → FormFn → FormFn
  /-- Laws of the data above: sign, zero set, `⟨h, L h⟩ = ⟨λ |Q h|²⟩ - ⟨Q h, K Q h⟩`, `⟨h, L h⟩ ≥ 0`, and
  quadratic scaling. -/
  orthFormNormSq_nonneg : ∀ h : FormFn, 0 ≤ orthFormNormSq h
  orthFormNormSq_zero_iff : ∀ h : FormFn, orthFormNormSq h = 0 ↔ IsZeroOrth h
  dirichlet_eq_sub : ∀ h : FormFn, dirichletForm h h = orthFormNormSq h - compactForm h
  dirichlet_nonneg : ∀ h : FormFn, 0 ≤ dirichletForm h h
  dirichlet_smul : ∀ c : ℝ, ∀ h : FormFn, dirichletForm (smulForm c h) (smulForm c h) = c ^ 2 * dirichletForm h h
  orthNormSq_smul : ∀ c : ℝ, ∀ h : FormFn, orthFormNormSq (smulForm c h) = c ^ 2 * orthFormNormSq h
  /-- If `⟨h, L h⟩ = 0` then `Q h = 0`. The converse is not a law. -/
  ker_eq_invariants : ∀ h : FormFn, dirichletForm h h = 0 → IsZeroOrth h
  /-- Stands for the weighted space `L²(M^b)`. The record gives a Banach space for every real `b`. -/
  L2Mb : ℝ → BanachSpaceR
  /-- Stands for the map `h ↦ M^{b/2} h` from `L²(M^b)` onto `L²(ℝ³)`, `0 < b < 2`. -/
  conjEquiv : ∀ b : ℝ, 0 < b → b < 2 → (L2Mb b).Carrier ≃L[ℝ] L2Vec3
  /-- Stands for the operator `K` on `L²(M^b)`. -/
  K_op : ∀ b : ℝ, (L2Mb b).Carrier →L[ℝ] (L2Mb b).Carrier
  /-- For `0 < b < 2` the operator `K_op b`, carried to `L²(ℝ³)` by `conjEquiv b`, is the integral operator with the
  kernel `carlemanKernel b` of (3.3). -/
  K_op_carleman_rep :
    ∀ b : ℝ, (hb0 : 0 < b) → (hb2 : b < 2) → ∀ f : L2Vec3,
      ((conjEquiv b hb0 hb2) (K_op b ((conjEquiv b hb0 hb2).symm f)) : Vec3 → ℝ) =ᵐ[volume]
        fun v : Vec3 => ∫ w : Vec3, carlemanKernel b v w * f w
  /-- Stands for the projection `P` onto the collision invariants, on `L²(M^b)`. -/
  P_op : ∀ b : ℝ, (L2Mb b).Carrier →L[ℝ] (L2Mb b).Carrier
  /-- For `0 < b < 2`, `P_op b` is a sum of five bounded maps of rank at most one. -/
  P_op_finiteRank :
    ∀ b : ℝ, 0 < b → b < 2 →
      ∃ (φ : Fin 5 → (L2Mb b).Carrier →L[ℝ] ℝ) (ψ : Fin 5 → (L2Mb b).Carrier),
        P_op b = ∑ i : Fin 5, (φ i).smulRight (ψ i)
  /-- Stands for the multiplication by `λ⁻¹` on `L²(M^b)`. -/
  invFreqOp : ∀ b : ℝ, (L2Mb b).Carrier →L[ℝ] (L2Mb b).Carrier
  /-- A free proposition. It stands for the self-adjointness of `L` on `L²(M)`. -/
  SelfAdjointOnL2M : Prop
  /-- The compactness step in the proof of the spectral gap, as a law. If `K_op 1` is compact, `SelfAdjointOnL2M` holds,
  `orthFormNormSq (seq n) = 1` and `dirichletForm (seq n) (seq n) → 0`, there is an `h` with `dirichletForm h h ≤ 0`
  and `compactForm h = 1`. -/
  weakCompactMinimizer :
    IsCompactOperator (K_op 1) → SelfAdjointOnL2M →
    ∀ seq : ℕ → FormFn,
      (∀ n : ℕ, orthFormNormSq (seq n) = 1) →
      Tendsto (fun n => dirichletForm (seq n) (seq n)) atTop (nhds 0) →
      ∃ h : FormFn, dirichletForm h h ≤ 0 ∧ compactForm h = 1
  /-- If `K_op 1` is compact, the proposition `SelfAdjointOnL2M` holds. -/
  selfAdjointFromBoundedSymm : IsCompactOperator (K_op 1) → SelfAdjointOnL2M
  /-- For `0 < b ≤ 1`, the bound `M ≤ M^b` implies that `I - (K - P) λ⁻¹` is injective on `L²(M^b)`. The bound
  always holds, so this law assumes the injectivity. -/
  injectiveFromEmbedding :
    ∀ b : ℝ, 0 < b → b ≤ 1 →
      (∀ v : Vec3, unitMaxwellian v ≤ (unitMaxwellian v) ^ b) →
      Function.Injective
        (ContinuousLinearMap.id ℝ (L2Mb b).Carrier - (K_op b - P_op b).comp (invFreqOp b))
  /-- A set of functions of `v`. It stands for the domain of the pairing `⟨f, L⁻¹ g⟩`. The laws say that it contains the
  components of `A` and `J` and is closed under sums, multiples and orthogonal maps of `v`. -/
  InvDomain : (Vec3 → ℝ) → Prop
  invDomain_stress : ∀ i j : Fin 3, InvDomain (fun v => tracelessStress v i j)
  invDomain_heat : ∀ i : Fin 3, InvDomain (fun v => heatFluxMode v i)
  invDomain_add : ∀ f g : Vec3 → ℝ, InvDomain f → InvDomain g → InvDomain (fun v => f v + g v)
  invDomain_smul : ∀ c : ℝ, ∀ f : Vec3 → ℝ, InvDomain f → InvDomain (fun v => c * f v)
  invDomain_orth : ∀ R : Fin 3 → Fin 3 → ℝ, IsOrthogonal3 R → ∀ f : Vec3 → ℝ,
    InvDomain f → InvDomain (fun v => f (applyMat3 R v))
  /-- Stands for the inclusion of functions of `v` into the form domain. No law describes it alone. -/
  embedForm : (Vec3 → ℝ) → FormFn
  /-- Stands for `L⁻¹` on the functions in `InvDomain` that are orthogonal to the collision invariants. -/
  invL : (Vec3 → ℝ) → (Vec3 → ℝ)
  invL_mem : ∀ f : Vec3 → ℝ, InvDomain f → IsOrthToInvariants f →
    InvDomain (invL f) ∧ IsOrthToInvariants (invL f)
  /-- For `h`, `f` in `InvDomain` and `f` orthogonal to the invariants, `⟨h, L (L⁻¹ f)⟩ = ⟨h f⟩`. -/
  invL_orth_relation :
    ∀ h f : Vec3 → ℝ, InvDomain h → InvDomain f → IsOrthToInvariants f →
      dirichletForm (embedForm h) (embedForm (invL f)) = gaussianExpect3D (fun v => h v * f v)
  /-- Stands for `⟨f, L⁻¹ g⟩`. -/
  invPairing : (Vec3 → ℝ) → (Vec3 → ℝ) → ℝ
  /-- `⟨f, L⁻¹ g⟩ = ⟨L⁻¹ f, L (L⁻¹ g)⟩`, only for `f` and `g` orthogonal to the invariants. -/
  invPairing_eq_dirichlet :
    ∀ f g : Vec3 → ℝ, InvDomain f → InvDomain g → IsOrthToInvariants f → IsOrthToInvariants g →
      invPairing f g = dirichletForm (embedForm (invL f)) (embedForm (invL g))
  /-- On `InvDomain` the pairing is symmetric, additive and homogeneous in the first argument, and invariant under
  orthogonal maps of `v`. It is positive on functions `f` orthogonal to the invariants with `⟨f²⟩ > 0`. -/
  invPairingSymm : ∀ f g : Vec3 → ℝ, InvDomain f → InvDomain g → invPairing f g = invPairing g f
  invPairingAddLeft : ∀ f₁ f₂ g : Vec3 → ℝ,
    InvDomain f₁ → InvDomain f₂ → InvDomain g →
    invPairing (fun v => f₁ v + f₂ v) g = invPairing f₁ g + invPairing f₂ g
  invPairingSmulLeft : ∀ c : ℝ, ∀ f g : Vec3 → ℝ,
    InvDomain f → InvDomain g →
    invPairing (fun v => c * f v) g = c * invPairing f g
  invPairingOrthogonal :
    ∀ R : Fin 3 → Fin 3 → ℝ, IsOrthogonal3 R → ∀ f g : Vec3 → ℝ,
      InvDomain f → InvDomain g →
      invPairing (fun v => f (applyMat3 R v)) (fun v => g (applyMat3 R v)) = invPairing f g
  invPairingPosOnOrth :
    ∀ f : Vec3 → ℝ, InvDomain f → IsOrthToInvariants f → 0 < gaussianExpect3D (fun v => (f v) ^ 2) →
      0 < invPairing f f

/-- The operator `(K - P) λ⁻¹` on `L²(M^b)`, formed from the data of the record. In the intended example
`(L + P) λ⁻¹ = I - compactPert b`. -/
noncomputable def CollisionOperatorSystem.compactPert
    (O : CollisionOperatorSystem) (b : ℝ) : (O.L2Mb b).Carrier →L[ℝ] (O.L2Mb b).Carrier :=
  (O.K_op b - O.P_op b).comp (O.invFreqOp b)

/-- The viscosity `ν = (1/10) ⟨A : L⁻¹ A⟩` of (3.1), with the pairing of the record. -/
noncomputable def CollisionOperatorSystem.viscosity (O : CollisionOperatorSystem) : ℝ :=
  (1 / 10 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
    O.invPairing (fun v => tracelessStress v i j) (fun v => tracelessStress v i j)

/-- The heat diffusivity `D = (1/(3c)) ⟨J · L⁻¹ J⟩` of (3.1), with the pairing of the record. -/
noncomputable def CollisionOperatorSystem.diffusivity (O : CollisionOperatorSystem) : ℝ :=
  (1 / (3 * thermalHeatCapacity)) * ∑ i : Fin 3,
    O.invPairing (fun v => heatFluxMode v i) (fun v => heatFluxMode v i)

end HardSphereFluctuations
