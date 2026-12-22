-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.AdjointEnergyAssembly_Solver
import Mathlib.Tactic

@[expose] public section

/-!
Component maps of the energy solution and data spaces, stated for arbitrary normed spaces, and
the pointwise identities behind the `M` and `q` weak equations on regular data.
-/

namespace HardSphereFluctuations.Lemma62.Assembly

open scoped BigOperators
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Spaces
open HardSphereFluctuations.Lemma62.LionsTools HardSphereFluctuations.Lemma62.Operators
open HardSphereFluctuations.Lemma62.MildSeries HardSphereFluctuations.Lemma62.EnergySpaces
open HardSphereFluctuations.Lemma62.QProjection HardSphereFluctuations.Lemma62.CompletedTools
open HardSphereFluctuations.Lemma62.SolutionAndVariance

/-! ### 1. Component maps, for arbitrary normed spaces -/

lemma setIntegral_congr_of_ae_superset {s S : Set ℝ} (hsub : s ⊆ S) {f g : ℝ → ℝ}
    (h : ∀ᵐ r ∂(volume.restrict S), f r = g r) : ∫ r in s, f r = ∫ r in s, g r :=
  integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub h)

lemma four_term_eq {a a' b b' c c' e e' : ℝ} (ha : a = a') (hb : b = b') (hc : c = c')
    (he : e = e') (h : a' - b' + c' = e') : a - b + c = e := by
  rw [ha, hb, hc, he]; exact h

lemma clampT_eq_self {t r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) t) : clampT t r = r := by
  unfold clampT; rw [min_eq_right hr.2, max_eq_right hr.1]

lemma bcf_clm_bound {K D H : Type*} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (L : D →L[ℝ] BoundedContinuousFunction K H) : ∃ C : ℝ, ∀ z : D, ‖L z‖ ≤ C * ‖z‖ :=
  ⟨‖L‖, L.le_opNorm⟩

/-- The normed-space structure of a submodule, with the ambient structure passed by unification. -/
noncomputable abbrev submoduleNormedSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Submodule ℝ E) : NormedSpace ℝ A := inferInstance

section ComponentMaps

variable {K D E F Z : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Z] [AddCommGroup Z] [Module ℝ Z]

/-- First component `d ↦ (k ↦ ((U d).1 k).1)` of the curve part of a solution map. -/
noncomputable def curveFst
    (U : D →L[ℝ] WithLp 2 (BoundedContinuousFunction K (WithLp 2 (E × F)) × Z)) :
    D →L[ℝ] BoundedContinuousFunction K E :=
  (bcfPostComp (WithLp.fstL 2 ℝ E F)).comp ((WithLp.fstL 2 ℝ _ Z).comp U)

/-- Second component `d ↦ (k ↦ ((U d).1 k).2)` of the curve part of a solution map. -/
noncomputable def curveSnd
    (U : D →L[ℝ] WithLp 2 (BoundedContinuousFunction K (WithLp 2 (E × F)) × Z)) :
    D →L[ℝ] BoundedContinuousFunction K F :=
  (bcfPostComp (WithLp.sndL 2 ℝ E F)).comp ((WithLp.fstL 2 ℝ _ Z).comp U)

lemma curveFst_apply (U : D →L[ℝ] WithLp 2 (BoundedContinuousFunction K (WithLp 2 (E × F)) × Z))
    (d : D) (k : K) :
    curveFst U d k = (WithLp.ofLp ((WithLp.ofLp (U d)).1 k)).1 := rfl

lemma curveSnd_apply (U : D →L[ℝ] WithLp 2 (BoundedContinuousFunction K (WithLp 2 (E × F)) × Z))
    (d : D) (k : K) :
    curveSnd U d k = (WithLp.ofLp ((WithLp.ofLp (U d)).1 k)).2 := rfl

/-- First component of the dissipation part of a solution map. -/
noncomputable def dissFst {μ : Measure ℝ}
    (U : D →L[ℝ] WithLp 2 (Z × Lp (WithLp 2 (E × F)) 2 μ)) : D →L[ℝ] Lp E 2 μ :=
  ((WithLp.fstL 2 ℝ E F).compLpL 2 μ).comp ((WithLp.sndL 2 ℝ Z _).comp U)

/-- Second component of the dissipation part of a solution map. -/
noncomputable def dissSnd {μ : Measure ℝ}
    (U : D →L[ℝ] WithLp 2 (Z × Lp (WithLp 2 (E × F)) 2 μ)) : D →L[ℝ] Lp F 2 μ :=
  ((WithLp.sndL 2 ℝ E F).compLpL 2 μ).comp ((WithLp.sndL 2 ℝ Z _).comp U)

lemma dissFst_ae {μ : Measure ℝ} (U : D →L[ℝ] WithLp 2 (Z × Lp (WithLp 2 (E × F)) 2 μ)) (d : D) :
    ∀ᵐ r ∂μ, (dissFst U d : ℝ → E) r =
      (WithLp.ofLp (((WithLp.ofLp (U d)).2 : ℝ → WithLp 2 (E × F)) r)).1 :=
  (WithLp.fstL 2 ℝ E F).coeFn_compLpL (WithLp.ofLp (U d)).2

lemma dissSnd_ae {μ : Measure ℝ} (U : D →L[ℝ] WithLp 2 (Z × Lp (WithLp 2 (E × F)) 2 μ)) (d : D) :
    ∀ᵐ r ∂μ, (dissSnd U d : ℝ → F) r =
      (WithLp.ofLp (((WithLp.ofLp (U d)).2 : ℝ → WithLp 2 (E × F)) r)).2 :=
  (WithLp.sndL 2 ℝ E F).coeFn_compLpL (WithLp.ofLp (U d)).2

/-- An integrand may use the first dissipation component or its `Lp` version. -/
lemma setIntegral_dissFst {t : ℝ} (U : D →L[ℝ] WithLp 2 (Z × Lp (WithLp 2 (E × F)) 2
      (volume.restrict (Set.Icc (0 : ℝ) t)))) (d : D) (B : ℝ → E → ℝ)
    {τ₁ τ₂ : ℝ} (hsub : Set.Icc τ₁ τ₂ ⊆ Set.Icc (0 : ℝ) t) :
    (∫ r in Set.Icc τ₁ τ₂,
        B r (WithLp.ofLp (((WithLp.ofLp (U d)).2 : ℝ → WithLp 2 (E × F)) r)).1) =
      ∫ r in Set.Icc τ₁ τ₂, B r ((dissFst U d : ℝ → E) r) :=
  setIntegral_congr_of_ae_superset hsub
    ((dissFst_ae U d).mono fun r hr => congrArg (B r) hr.symm)

/-- An integrand may use the second dissipation component or its `Lp` version. -/
lemma setIntegral_dissSnd {t : ℝ} (U : D →L[ℝ] WithLp 2 (Z × Lp (WithLp 2 (E × F)) 2
      (volume.restrict (Set.Icc (0 : ℝ) t)))) (d : D) (B : ℝ → F → ℝ)
    {τ₁ τ₂ : ℝ} (hsub : Set.Icc τ₁ τ₂ ⊆ Set.Icc (0 : ℝ) t) :
    (∫ r in Set.Icc τ₁ τ₂,
        B r (WithLp.ofLp (((WithLp.ofLp (U d)).2 : ℝ → WithLp 2 (E × F)) r)).2) =
      ∫ r in Set.Icc τ₁ τ₂, B r ((dissSnd U d : ℝ → F) r) :=
  setIntegral_congr_of_ae_superset hsub
    ((dissSnd_ae U d).mono fun r hr => congrArg (B r) hr.symm)

end ComponentMaps

section DataMaps

variable {D X A B C : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup C] [NormedSpace ℝ C]

/-- First source component of a data map. -/
noncomputable def srcComp₁ (J : D →L[ℝ] WithLp 2 (X × WithLp 2 (A × WithLp 2 (B × C)))) :
    D →L[ℝ] A :=
  (WithLp.fstL 2 ℝ A (WithLp 2 (B × C))).comp
    ((WithLp.sndL 2 ℝ X (WithLp 2 (A × WithLp 2 (B × C)))).comp J)

/-- Second source component of a data map. -/
noncomputable def srcComp₂ (J : D →L[ℝ] WithLp 2 (X × WithLp 2 (A × WithLp 2 (B × C)))) :
    D →L[ℝ] B :=
  (WithLp.fstL 2 ℝ B C).comp ((WithLp.sndL 2 ℝ A (WithLp 2 (B × C))).comp
    ((WithLp.sndL 2 ℝ X (WithLp 2 (A × WithLp 2 (B × C)))).comp J))

/-- Third source component of a data map. -/
noncomputable def srcComp₃ (J : D →L[ℝ] WithLp 2 (X × WithLp 2 (A × WithLp 2 (B × C)))) :
    D →L[ℝ] C :=
  (WithLp.sndL 2 ℝ B C).comp ((WithLp.sndL 2 ℝ A (WithLp 2 (B × C))).comp
    ((WithLp.sndL 2 ℝ X (WithLp 2 (A × WithLp 2 (B × C)))).comp J))

lemma srcComp₁_apply (J : D →L[ℝ] WithLp 2 (X × WithLp 2 (A × WithLp 2 (B × C)))) (d : D) :
    srcComp₁ J d = (WithLp.ofLp (WithLp.ofLp (J d)).2).1 := rfl

lemma srcComp₂_apply (J : D →L[ℝ] WithLp 2 (X × WithLp 2 (A × WithLp 2 (B × C)))) (d : D) :
    srcComp₂ J d = (WithLp.ofLp (WithLp.ofLp (WithLp.ofLp (J d)).2).2).1 := rfl

lemma srcComp₃_apply (J : D →L[ℝ] WithLp 2 (X × WithLp 2 (A × WithLp 2 (B × C)))) (d : D) :
    srcComp₃ J d = (WithLp.ofLp (WithLp.ofLp (WithLp.ofLp (J d)).2).2).2 := rfl

end DataMaps

/-! ### 2. Component maps of the energy solution space and of the data space -/

section SolutionComponents

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] {t : ℝ}

/-- The `H_M^1` curve of an energy solution map. -/
noncomputable def solHM (U : D →L[ℝ] EnergySolSpace t) :
    D →L[ℝ] BoundedContinuousFunction (Set.Icc (0 : ℝ) t) HM1 :=
  @curveFst ↥(Set.Icc (0 : ℝ) t) D ↥HM1 ↥Hvarpi
    ↥(Lp DissAmbient 2 (volume.restrict (Set.Icc (0 : ℝ) t))) _ _ _ _ _ _ _ _ _ _ _ U

/-- The `H_ϖ` curve of an energy solution map. -/
noncomputable def solHq (U : D →L[ℝ] EnergySolSpace t) :
    D →L[ℝ] BoundedContinuousFunction (Set.Icc (0 : ℝ) t) Hvarpi :=
  @curveSnd ↥(Set.Icc (0 : ℝ) t) D ↥HM1 ↥Hvarpi
    ↥(Lp DissAmbient 2 (volume.restrict (Set.Icc (0 : ℝ) t))) _ _ _ _ _ _ _ _ _ _ _ U

/-- The `V_M^1` dissipation component of an energy solution map. -/
noncomputable def solDM (U : D →L[ℝ] EnergySolSpace t) :
    D →L[ℝ] Lp VM1 2 (volume.restrict (Set.Icc (0 : ℝ) t)) :=
  @dissFst D ↥VM1 ↥Vvarpi (BoundedContinuousFunction ↥(Set.Icc (0 : ℝ) t) EnergyAmbient)
    _ _ _ _ _ _ _ _ _ _ U

/-- The `V_ϖ` dissipation component of an energy solution map. -/
noncomputable def solDq (U : D →L[ℝ] EnergySolSpace t) :
    D →L[ℝ] Lp Vvarpi 2 (volume.restrict (Set.Icc (0 : ℝ) t)) :=
  @dissSnd D ↥VM1 ↥Vvarpi (BoundedContinuousFunction ↥(Set.Icc (0 : ℝ) t) EnergyAmbient)
    _ _ _ _ _ _ _ _ _ _ U

/-- The `P R` source component of a data map. -/
noncomputable def datPR (J : D →L[ℝ] DataAmbient t) :
    D →L[ℝ] Lp HM1 2 (volume.restrict (Set.Icc (0 : ℝ) t)) :=
  @srcComp₁ D EnergyAmbient ↥(Lp HM1 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    ↥(Lp VMDual1 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    ↥(Lp VvarpiDual 2 (volume.restrict (Set.Icc (0 : ℝ) t))) _ _ _ _ _ _ _ _ _ _ J

/-- The `κ Q R` source component of a data map in `(V_M')^1`. -/
noncomputable def datQRM (J : D →L[ℝ] DataAmbient t) :
    D →L[ℝ] Lp VMDual1 2 (volume.restrict (Set.Icc (0 : ℝ) t)) :=
  @srcComp₂ D EnergyAmbient ↥(Lp HM1 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    ↥(Lp VMDual1 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    ↥(Lp VvarpiDual 2 (volume.restrict (Set.Icc (0 : ℝ) t))) _ _ _ _ _ _ _ _ _ _ J

/-- The `κ Q R` source component of a data map in `V_ϖ'`. -/
noncomputable def datQRV (J : D →L[ℝ] DataAmbient t) :
    D →L[ℝ] Lp VvarpiDual 2 (volume.restrict (Set.Icc (0 : ℝ) t)) :=
  @srcComp₃ D EnergyAmbient ↥(Lp HM1 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    ↥(Lp VMDual1 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    ↥(Lp VvarpiDual 2 (volume.restrict (Set.Icc (0 : ℝ) t))) _ _ _ _ _ _ _ _ _ _ J

lemma solHM_apply (U : D →L[ℝ] EnergySolSpace t) (d : D) (τ : Set.Icc (0 : ℝ) t) :
    solHM U d τ = (WithLp.ofLp ((WithLp.ofLp (U d)).1 τ)).1 := rfl

lemma solHq_apply (U : D →L[ℝ] EnergySolSpace t) (d : D) (τ : Set.Icc (0 : ℝ) t) :
    solHq U d τ = (WithLp.ofLp ((WithLp.ofLp (U d)).1 τ)).2 := rfl

lemma datPR_apply (J : D →L[ℝ] DataAmbient t) (d : D) :
    datPR J d = (WithLp.ofLp (WithLp.ofLp (J d)).2).1 := rfl

lemma datQRM_apply (J : D →L[ℝ] DataAmbient t) (d : D) :
    datQRM J d = (WithLp.ofLp (WithLp.ofLp (WithLp.ofLp (J d)).2).2).1 := rfl

lemma datQRV_apply (J : D →L[ℝ] DataAmbient t) (d : D) :
    datQRV J d = (WithLp.ofLp (WithLp.ofLp (WithLp.ofLp (J d)).2).2).2 := rfl

/-- An integrand may use the `V_M^1` dissipation component or its `Lp` version. -/
lemma setIntegral_solDM (U : D →L[ℝ] EnergySolSpace t) (d : D) (B : ℝ → VM1 → ℝ)
    {τ₁ τ₂ : ℝ} (hsub : Set.Icc τ₁ τ₂ ⊆ Set.Icc (0 : ℝ) t) :
    (∫ r in Set.Icc τ₁ τ₂,
        B r (WithLp.ofLp (((WithLp.ofLp (U d)).2 : ℝ → DissAmbient) r)).1) =
      ∫ r in Set.Icc τ₁ τ₂, B r ((solDM U d : ℝ → VM1) r) :=
  @setIntegral_dissFst D ↥VM1 ↥Vvarpi (BoundedContinuousFunction ↥(Set.Icc (0 : ℝ) t) EnergyAmbient)
    _ _ _ _ _ _ _ _ _ t U d B τ₁ τ₂ hsub

/-- An integrand may use the `V_ϖ` dissipation component or its `Lp` version. -/
lemma setIntegral_solDq (U : D →L[ℝ] EnergySolSpace t) (d : D) (B : ℝ → Vvarpi → ℝ)
    {τ₁ τ₂ : ℝ} (hsub : Set.Icc τ₁ τ₂ ⊆ Set.Icc (0 : ℝ) t) :
    (∫ r in Set.Icc τ₁ τ₂,
        B r (WithLp.ofLp (((WithLp.ofLp (U d)).2 : ℝ → DissAmbient) r)).2) =
      ∫ r in Set.Icc τ₁ τ₂, B r ((solDq U d : ℝ → Vvarpi) r) :=
  @setIntegral_dissSnd D ↥VM1 ↥Vvarpi (BoundedContinuousFunction ↥(Set.Icc (0 : ℝ) t) EnergyAmbient)
    _ _ _ _ _ _ _ _ _ t U d B τ₁ τ₂ hsub

end SolutionComponents

/-! ### 3. Source components of the regular data -/

lemma embedRegularData_src₁ (κ t δ : ℝ) (u₀ : Hvarpi1)
    (R : Lp Hvarpi1 2 (volume.restrict (Set.Icc (0 : ℝ) t))) :
    (WithLp.ofLp (WithLp.ofLp (embedRegularData κ t δ (u₀, R))).2).1 =
      ((P1L niceW_M).comp j_varpi_to_M).compLpL 2 (volume.restrict (Set.Icc (0 : ℝ) t)) R := rfl

lemma embedRegularData_src₂ (κ t δ : ℝ) (u₀ : Hvarpi1)
    (R : Lp Hvarpi1 2 (volume.restrict (Set.Icc (0 : ℝ) t))) :
    (WithLp.ofLp (WithLp.ofLp (WithLp.ofLp (embedRegularData κ t δ (u₀, R))).2).2).1 =
      κ • ((hm1ToVMDual1'.comp ((Q1L niceW_M).comp j_varpi_to_M)).compLpL 2
        (volume.restrict (Set.Icc (0 : ℝ) t)) R) := rfl

lemma embedRegularData_src₃ (κ t δ : ℝ) (u₀ : Hvarpi1)
    (R : Lp Hvarpi1 2 (volume.restrict (Set.Icc (0 : ℝ) t))) :
    (WithLp.ofLp (WithLp.ofLp (WithLp.ofLp (embedRegularData κ t δ (u₀, R))).2).2).2 =
      κ • ((hvarpiToVvarpiDual'.comp ((QL niceW_h).comp (c0 continuous_halfMaxwellian))).compLpL 2
        (volume.restrict (Set.Icc (0 : ℝ) t)) R) := rfl

lemma embedRegularData_src₁_ae (κ t δ : ℝ) (u₀ : Hvarpi1)
    (R : Lp Hvarpi1 2 (volume.restrict (Set.Icc (0 : ℝ) t))) :
    ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) t)),
      ((WithLp.ofLp (WithLp.ofLp (embedRegularData κ t δ (u₀, R))).2).1 : ℝ → HM1) r =
        P1L niceW_M (j_varpi_to_M ((R : ℝ → Hvarpi1) r)) := by
  rw [embedRegularData_src₁]
  exact ((P1L niceW_M).comp j_varpi_to_M).coeFn_compLpL R

lemma embedRegularData_src₂_ae (κ t δ : ℝ) (u₀ : Hvarpi1)
    (R : Lp Hvarpi1 2 (volume.restrict (Set.Icc (0 : ℝ) t))) :
    ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) t)),
      ((WithLp.ofLp (WithLp.ofLp (WithLp.ofLp (embedRegularData κ t δ (u₀, R))).2).2).1 :
          ℝ → VMDual1) r =
        κ • hm1ToVMDual1' (Q1L niceW_M (j_varpi_to_M ((R : ℝ → Hvarpi1) r))) := by
  rw [embedRegularData_src₂]
  filter_upwards [Lp.coeFn_smul κ ((hm1ToVMDual1'.comp ((Q1L niceW_M).comp j_varpi_to_M)).compLpL 2
      (volume.restrict (Set.Icc (0 : ℝ) t)) R),
    (hm1ToVMDual1'.comp ((Q1L niceW_M).comp j_varpi_to_M)).coeFn_compLpL R] with r h1 h2
  exact h1.trans (congrArg (fun x : VMDual1 => κ • x) h2)

lemma embedRegularData_src₃_ae (κ t δ : ℝ) (u₀ : Hvarpi1)
    (R : Lp Hvarpi1 2 (volume.restrict (Set.Icc (0 : ℝ) t))) :
    ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) t)),
      ((WithLp.ofLp (WithLp.ofLp (WithLp.ofLp (embedRegularData κ t δ (u₀, R))).2).2).2 :
          ℝ → VvarpiDual) r =
        κ • hvarpiToVvarpiDual' (QL niceW_h (c0 continuous_halfMaxwellian ((R : ℝ → Hvarpi1) r))) := by
  rw [embedRegularData_src₃]
  filter_upwards [Lp.coeFn_smul κ ((hvarpiToVvarpiDual'.comp ((QL niceW_h).comp
      (c0 continuous_halfMaxwellian))).compLpL 2 (volume.restrict (Set.Icc (0 : ℝ) t)) R),
    (hvarpiToVvarpiDual'.comp ((QL niceW_h).comp (c0 continuous_halfMaxwellian))).coeFn_compLpL
      R] with r h1 h2
  exact h1.trans (congrArg (fun x : VvarpiDual => κ • x) h2)

/-! ### 4. Pointwise identities on regular data -/

lemma clm_bilin_smul_apply {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (B : V →L[ℝ] W →L[ℝ] ℝ) (c : ℝ) (u : V) (w : W) :
    B (c • u) w = c * B u w := by
  rw [B.map_smul, smul_apply, smul_eq_mul]

lemma clm_bilin_sub_apply {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (B : V →L[ℝ] W →L[ℝ] ℝ) (u₁ u₂ : V) (w : W) :
    B (u₁ - u₂) w = B u₁ w - B u₂ w := by
  rw [B.map_sub, sub_apply]

lemma sh1L_inner_shift {W : Vec3 → ℝ} (hW : Continuous W) (κ r : ℝ) (u w : HW1 W hW) :
    inner ℝ u (sh1L hW (-r / κ) w) = inner ℝ (sh1L hW (r / κ) u) w := by
  have h := sh1L_inner_pres hW (r / κ) u (sh1L hW (-r / κ) w)
  rw [neg_div, sh1L_cancel_neg] at h
  rw [neg_div]
  exact h.symm

lemma shL_inner_shift {W : Vec3 → ℝ} (hW : Continuous W) (κ r : ℝ) (u w : HW W) :
    inner ℝ u (shL hW (-r / κ) w) = inner ℝ (shL hW (r / κ) u) w := by
  have h : inner ℝ (shL hW (r / κ) u) (shL hW (r / κ) (shL hW (-r / κ) w)) =
      inner ℝ u (shL hW (-r / κ) w) :=
    (shE hW (r / κ)).inner_map_map u (shL hW (-r / κ) w)
  rw [neg_div, shL_cancel_neg] at h
  rw [neg_div]
  exact h.symm

lemma j_varpi_to_M_sh (c : ℝ) (u : Hvarpi1) :
    j_varpi_to_M (sh1L continuous_halfMaxwellian c u) =
      sh1L continuous_unitMaxwellian c (j_varpi_to_M u) :=
  hw1Embed_sh _ _ _ _ _ _ c u

lemma dualPairVM1_hm1 (u : HM1) (v : VM1) :
    dualPairVM1 (hm1ToVMDual1' u) v = inner ℝ u (ι_M v) :=
  dualPairVM1_eq_inner u v _ _

lemma dualPairVvarpi_hvarpi (u : Hvarpi) (v : Vvarpi) :
    dualPairVvarpi (hvarpiToVvarpiDual' u) v = inner ℝ u (ι0_varpi v) :=
  dualPairVvarpi_eq_inner u v _ _

/-- Left side of the `M` equation: `Q` drops out of `form0` and the shears give `aW`. -/
lemma form0_M_regular_pt {G κ : ℝ} {g : Vec3 → Vec3 → ℝ} (hg : GB G g)
    (hgj : ∀ j, GB G (gradX g j)) (r : ℝ) (v w : VM1) :
    form0 collW_M κ hg hgj
        (Q1L niceW_freqM (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) v))
        (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w) =
      aW collW_M κ hg hgj (-r / κ) v w :=
  (form0_Q1L collW_M κ hg hgj _ _).trans (aW_apply collW_M κ hg hgj (-r / κ) v w).symm

lemma dual_M_regular_pt {κ : ℝ} (hκ : 0 < κ) (r : ℝ) (u : HM1) (w : VM1) :
    κ⁻¹ * dualPairVM1 (κ • hm1ToVMDual1' (Q1L niceW_M u))
        (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w) =
      inner ℝ (Q1L niceW_M u) (sh1L continuous_unitMaxwellian (-r / κ) (ι_M w)) := by
  have h1 := @clm_bilin_smul_apply ↥VMDual1 ↥VM1 _ _ _ _ dualPairVM1 κ
    (hm1ToVMDual1' (Q1L niceW_M u)) (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w)
  have h2 := dualPairVM1_hm1 (Q1L niceW_M u) (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w)
  have h3 : inner ℝ (Q1L niceW_M u) (ι_M (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w)) =
      inner ℝ (Q1L niceW_M u) (sh1L continuous_unitMaxwellian (-r / κ) (ι_M w)) :=
    congrArg (fun y : HM1 => inner ℝ (Q1L niceW_M u) y) (ι_M_sh (-r / κ) w)
  exact (congrArg (fun z : ℝ => κ⁻¹ * z) h1).trans
    ((inv_mul_cancel_left₀ hκ.ne' _).trans (h2.trans h3))

/-- Right side of the `M` equation on regular data. -/
lemma source_M_regular_pt {κ : ℝ} (hκ : 0 < κ) (r : ℝ) (x : Hvarpi1) (w : VM1) :
    inner ℝ (P1L niceW_M (j_varpi_to_M x)) (sh1L continuous_unitMaxwellian (-r / κ) (ι_M w)) +
        κ⁻¹ * dualPairVM1 (κ • hm1ToVMDual1' (Q1L niceW_M (j_varpi_to_M x)))
          (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w) =
      inner ℝ (sh1L continuous_halfMaxwellian (r / κ) x) (ι_varpi (mulV1 w)) := by
  have h1 := dual_M_regular_pt hκ r (j_varpi_to_M x) w
  have h2 : inner ℝ (P1L niceW_M (j_varpi_to_M x) + Q1L niceW_M (j_varpi_to_M x))
      (sh1L continuous_unitMaxwellian (-r / κ) (ι_M w)) =
      inner ℝ (j_varpi_to_M x) (sh1L continuous_unitMaxwellian (-r / κ) (ι_M w)) :=
    congrArg (fun y : HM1 => inner ℝ y (sh1L continuous_unitMaxwellian (-r / κ) (ι_M w)))
      (P1L_add_Q1L niceW_M (j_varpi_to_M x))
  have h3 := sh1L_inner_shift continuous_unitMaxwellian κ r (j_varpi_to_M x) (ι_M w)
  have h4 : inner ℝ (sh1L continuous_unitMaxwellian (r / κ) (j_varpi_to_M x)) (ι_M w) =
      inner ℝ (j_varpi_to_M (sh1L continuous_halfMaxwellian (r / κ) x)) (ι_M w) :=
    congrArg (fun y : HM1 => inner ℝ y (ι_M w)) (j_varpi_to_M_sh (r / κ) x).symm
  exact (congrArg (fun z : ℝ => inner ℝ (P1L niceW_M (j_varpi_to_M x))
      (sh1L continuous_unitMaxwellian (-r / κ) (ι_M w)) + z) h1).trans
    ((inner_add_left _ _ _).symm.trans (h2.trans (h3.trans (h4.trans
      (inner_mulV1 (sh1L continuous_halfMaxwellian (r / κ) x) w).symm))))

/-- Right side of the `q` equation on regular data. -/
lemma source_q_regular_pt {κ : ℝ} (hκ : 0 < κ) (δ : ℝ) (uH R : ℝ → Hvarpi1) (r : ℝ) (w : Vvarpi) :
    Real.sqrt δ * (κ⁻¹ * inner ℝ
          (commL (sh1L continuous_unitMaxwellian (-r / κ) (j_varpi_to_M (uH r))))
          (shL continuous_halfMaxwellian (-r / κ) (ι0_varpi w)) +
        κ⁻¹ * dualPairVvarpi
          (κ • hvarpiToVvarpiDual' (QL niceW_h (c0 continuous_halfMaxwellian (R r))))
          (shL continuous_freq_mul_halfMaxwellian (-r / κ) w)) =
      Real.sqrt δ * f_q_of_sol_R κ uH R r w := by
  have h1 := clm_bilin_smul_apply dualPairVvarpi κ
    (hvarpiToVvarpiDual' (QL niceW_h (c0 continuous_halfMaxwellian (R r))))
    (shL continuous_freq_mul_halfMaxwellian (-r / κ) w)
  rw [h1, ← mul_assoc κ⁻¹ κ, inv_mul_cancel₀ hκ.ne', one_mul, dualPairVvarpi_hvarpi, ι0_sh,
    shL_inner_shift, shL_inner_shift]
  rfl

/-- Left side of the `q` equation on regular data. -/
lemma form2_q_regular_pt {G κ : ℝ} {g : Vec3 → Vec3 → ℝ} (hg : GB G g) (s r : ℝ) (v w : Vvarpi) :
    form2 κ hg (s • shL continuous_freq_mul_halfMaxwellian (-r / κ) v)
        (shL continuous_freq_mul_halfMaxwellian (-r / κ) w) =
      s * aP κ hg (-r / κ) v w := by
  rw [aP_apply]
  exact clm_bilin_smul_apply (form2 κ hg) s _ _

end HardSphereFluctuations.Lemma62.Assembly
