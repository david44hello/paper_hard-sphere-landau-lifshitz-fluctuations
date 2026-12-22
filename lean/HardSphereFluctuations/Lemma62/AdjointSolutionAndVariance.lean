-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.AdjointCommon
public import HardSphereFluctuations.Lemma62.AdjointSpaces
public import HardSphereFluctuations.Lemma62.H1
public import HardSphereFluctuations.Lemma62.AdjointMildSeries
public import HardSphereFluctuations.Lemma62.AdjointEnergySpaces
public import HardSphereFluctuations.Lemma62.AdjointOperators
public import HardSphereFluctuations.Lemma62.AdjointOperators_Final
public import HardSphereFluctuations.Lemma62.AdjointSolutionAndVariance_Tools

@[expose] public section

/-!
The space of data and the space of solutions of Lemma 6.2, the unique extension of the solver for regular data to
the closure of the regular data with the bound (6.8), the bounds for the solution with `R = 0`, and the extension of
the fluctuation field with the variance bound (6.9b).
-/

namespace HardSphereFluctuations.Lemma62.SolutionAndVariance

open scoped BigOperators
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Spaces
open HardSphereFluctuations.Lemma62.Operators HardSphereFluctuations.Lemma62.MildSeries
open HardSphereFluctuations.Lemma62.EnergySpaces

/-! ### 1. The spaces of data and of solutions -/

private lemma inv_freq_le (v : Vec3) :
    (collisionFreq v)⁻¹ ≤ (Classical.choose collisionFreq_lower_bound)⁻¹ :=
  inv_anti₀ (Classical.choose_spec collisionFreq_lower_bound).1
    ((Classical.choose_spec collisionFreq_lower_bound).2 v)

/-- Canonical continuous inclusion `H_M^1 →L[ℝ] (V_M')^1 = H^1_{M / λ}`. -/
noncomputable def hm1ToVMDual1' : HM1 →L[ℝ] VMDual1 :=
  hw1Embed continuous_unitMaxwellian continuous_unitMaxwellian_div_freq
    unitMaxwellian_pos (fun v => div_pos (unitMaxwellian_pos v) (collisionFreq_pos v))
    (inv_nonneg.mpr (Classical.choose_spec collisionFreq_lower_bound).1.le)
    (fun v => by
      rw [div_eq_mul_inv, mul_comm]
      exact mul_le_mul_of_nonneg_right (inv_freq_le v) (unitMaxwellian_pos v).le)

/-- Canonical continuous inclusion `H_ϖ →L[ℝ] V_ϖ' = L²_{ϖ / λ}`. -/
noncomputable def hvarpiToVvarpiDual' : Hvarpi →L[ℝ] VvarpiDual :=
  lpEmbed continuous_halfMaxwellian continuous_halfMaxwellian_div_freq
    halfMaxwellian_pos (fun v => div_pos (halfMaxwellian_pos v) (collisionFreq_pos v))
    (inv_nonneg.mpr (Classical.choose_spec collisionFreq_lower_bound).1.le)
    (fun v => by
      rw [div_eq_mul_inv, mul_comm]
      exact mul_le_mul_of_nonneg_right (inv_freq_le v) (halfMaxwellian_pos v).le)

/-- The projected solution `(qH, qV)` in the translating frame, defined from `(uH, uV)`. -/
noncomputable def qHTrace (κ : ℝ) (uH : ℝ → Hvarpi1) (τ : ℝ) : Hvarpi :=
  shL continuous_halfMaxwellian (τ / κ)
    (QL niceW_h (shL continuous_halfMaxwellian (-τ / κ) (c0 continuous_halfMaxwellian (uH τ))))

noncomputable def qVTrace (κ : ℝ) (uV : ℝ → Vvarpi1) (τ : ℝ) : Vvarpi :=
  shL continuous_freq_mul_halfMaxwellian (τ / κ)
    (QL niceW_freqh (shL continuous_freq_mul_halfMaxwellian (-τ / κ)
      (c0 continuous_freq_mul_halfMaxwellian (uV τ))))

/-- The embedding `H_ϖ^1 →L[ℝ] EnergyAmbient = H_M^1 × H_ϖ`:
`u ↦ (j_varpi_to_M u, √δ • Q (c0 u))`. -/
noncomputable def embedHvarpi1ToEnergyAmbient (δ : ℝ) : Hvarpi1 →L[ℝ] EnergyAmbient :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ HM1 Hvarpi).symm.toContinuousLinearMap.comp
    (j_varpi_to_M.prod
      ((Real.sqrt δ • ((QL niceW_h).comp (c0 continuous_halfMaxwellian)))))

/-- The span of the smooth core in `H_ϖ^1`. -/
noncomputable def smoothCoreSpanHvarpi1 : Submodule ℝ Hvarpi1 :=
  Submodule.span ℝ (Set.range fun f : SmoothCore => sE halfMaxwellian continuous_halfMaxwellian f)

/-- The span of the smooth core in `EnergySpaceX δ`. -/
noncomputable def smoothCoreSpanX' (δ : ℝ) : Submodule ℝ (EnergySpaceX δ) :=
  Submodule.span ℝ (Set.range fun f : SmoothCore =>
    (⟨smoothEmbedX δ f, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨f, rfl⟩)⟩ :
      EnergySpaceX δ))

/-- The ambient space for the data `(u₀, P R, κ Q R_M, κ Q R_ϖ)` of `(6.8)`. The squared norm is
`(‖u₀_M‖_{H_M^1}² + δ ‖u₀_q‖_{H_ϖ}²) + ∫ ‖P R‖_{H_M^1}² + κ² ∫ (‖Q R‖_{(V_M')^1}² + ‖Q R‖_{V_ϖ'}²)`. -/
noncomputable abbrev DataAmbient (t : ℝ) :=
  WithLp 2 (EnergyAmbient ×
    WithLp 2 (Lp HM1 2 (volume.restrict (Set.Icc (0 : ℝ) t)) ×
      WithLp 2 (Lp VMDual1 2 (volume.restrict (Set.Icc (0 : ℝ) t)) ×
        Lp VvarpiDual 2 (volume.restrict (Set.Icc (0 : ℝ) t)))))

/-! Shortcut instances on `DataAmbient t`: all structure is routed through its (standard) normed group,
because direct synthesis through the nested `WithLp` topologies is too slow. -/

noncomputable instance instNormedAddCommGroupDataAmbient (t : ℝ) :
    NormedAddCommGroup (DataAmbient t) := WithLp.instProdNormedAddCommGroup 2 _ _

noncomputable instance instNormedSpaceDataAmbient (t : ℝ) : NormedSpace ℝ (DataAmbient t) :=
  WithLp.instProdNormedSpace 2 ℝ _ _

noncomputable instance instTopologicalSpaceDataAmbient (t : ℝ) : TopologicalSpace (DataAmbient t) :=
  (instNormedAddCommGroupDataAmbient t).toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

noncomputable instance instModuleDataAmbient (t : ℝ) : Module ℝ (DataAmbient t) :=
  (instNormedSpaceDataAmbient t).toModule

instance instContinuousConstSMulDataAmbient (t : ℝ) : ContinuousConstSMul ℝ (DataAmbient t) :=
  continuousConstSMul_of_normedSpace

instance instContinuousAddDataAmbient (t : ℝ) : ContinuousAdd (DataAmbient t) :=
  continuousAdd_of_normed

/-- The space of energy solutions `C([0, t], EnergyAmbient) × L²([0, t], DissAmbient)`. -/
noncomputable abbrev EnergySolSpace (t : ℝ) :=
  WithLp 2 (BoundedContinuousFunction (Set.Icc (0 : ℝ) t) EnergyAmbient ×
    Lp DissAmbient 2 (volume.restrict (Set.Icc (0 : ℝ) t)))

/-- The embedding of regular data `H_ϖ^1 × L²([0, t], H_ϖ^1) →L[ℝ] DataAmbient t`. Its squared norm is the
right-hand side of `(6.8)`. -/
noncomputable def embedRegularData (κ t δ : ℝ) :
    Hvarpi1 × Lp Hvarpi1 2 (volume.restrict (Set.Icc (0 : ℝ) t)) →L[ℝ] DataAmbient t :=
  let μt := volume.restrict (Set.Icc (0 : ℝ) t)
  let L_PR : Lp Hvarpi1 2 μt →L[ℝ] Lp HM1 2 μt :=
    ((P1L niceW_M).comp j_varpi_to_M).compLpL 2 μt
  let L_QRM : Lp Hvarpi1 2 μt →L[ℝ] Lp VMDual1 2 μt :=
    κ • ((hm1ToVMDual1'.comp ((Q1L niceW_M).comp j_varpi_to_M)).compLpL 2 μt)
  let L_QRV : Lp Hvarpi1 2 μt →L[ℝ] Lp VvarpiDual 2 μt :=
    κ • ((hvarpiToVvarpiDual'.comp ((QL niceW_h).comp (c0 continuous_halfMaxwellian))).compLpL 2 μt)
  let L_pairQ : Lp Hvarpi1 2 μt →L[ℝ] WithLp 2 (Lp VMDual1 2 μt × Lp VvarpiDual 2 μt) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (Lp VMDual1 2 μt) (Lp VvarpiDual 2 μt)).symm.toContinuousLinearMap.comp
      (L_QRM.prod L_QRV)
  let L_src : Lp Hvarpi1 2 μt →L[ℝ]
      WithLp 2 (Lp HM1 2 μt × WithLp 2 (Lp VMDual1 2 μt × Lp VvarpiDual 2 μt)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp (L_PR.prod L_pairQ)
  (WithLp.prodContinuousLinearEquiv 2 ℝ EnergyAmbient _).symm.toContinuousLinearMap.comp
    (((embedHvarpi1ToEnergyAmbient δ).comp (ContinuousLinearMap.fst ℝ Hvarpi1 (Lp Hvarpi1 2 μt))).prod
      (L_src.comp (ContinuousLinearMap.snd ℝ Hvarpi1 (Lp Hvarpi1 2 μt))))

/-- The subspace of regular data in `DataAmbient t`. -/
noncomputable def RegularDataSpan (κ t δ : ℝ) : Submodule ℝ (DataAmbient t) :=
  LinearMap.range (embedRegularData κ t δ).toLinearMap

/-- The space of data of Lemma 6.2: the closure of `RegularDataSpan κ t δ`. -/
noncomputable def AdjointDataSpace (κ t δ : ℝ) : Submodule ℝ (DataAmbient t) :=
  (RegularDataSpan κ t δ).topologicalClosure

/-- A solver for regular data `(u₀, R)`: solutions that are linear in the data, start at `u₀` and satisfy the bound
`(6.8)` with constant `C_T`. `build_regular_adjoint_solver` constructs one from Lions' theorem. -/
structure RegularAdjointSolver (κ t δ C_T : ℝ) where
  uH : Hvarpi1 → Lp Hvarpi1 2 (volume.restrict (Set.Icc (0 : ℝ) t)) → ℝ → Hvarpi1
  uV : Hvarpi1 → Lp Hvarpi1 2 (volume.restrict (Set.Icc (0 : ℝ) t)) → ℝ → Vvarpi1
  huV_mem : ∀ u₀ R, MemLp (uV u₀ R) 2 (volume.restrict (Set.Icc (0 : ℝ) t))
  huH_cont : ∀ u₀ R, ContinuousOn (uH u₀ R) (Set.Icc (0 : ℝ) t)
  huH_zero : ∀ u₀ R, uH u₀ R 0 = u₀
  hu_compat : ∀ u₀ R, ∀ᵐ τ ∂(volume.restrict (Set.Icc (0 : ℝ) t)), ι_varpi (uV u₀ R τ) = uH u₀ R τ
  huH_add : ∀ u₁ u₂ R₁ R₂, ∀ τ ∈ Set.Icc (0 : ℝ) t,
    uH (u₁ + u₂) (R₁ + R₂) τ = uH u₁ R₁ τ + uH u₂ R₂ τ
  huH_smul : ∀ (c : ℝ) u₀ R, ∀ τ ∈ Set.Icc (0 : ℝ) t,
    uH (c • u₀) (c • R) τ = c • uH u₀ R τ
  huV_add : ∀ u₁ u₂ R₁ R₂, ∀ᵐ τ ∂(volume.restrict (Set.Icc (0 : ℝ) t)),
    uV (u₁ + u₂) (R₁ + R₂) τ = uV u₁ R₁ τ + uV u₂ R₂ τ
  huV_smul : ∀ (c : ℝ) u₀ R, ∀ᵐ τ ∂(volume.restrict (Set.Icc (0 : ℝ) t)),
    uV (c • u₀) (c • R) τ = c • uV u₀ R τ
  energy_bound : ∀ (u₀ : Hvarpi1) (R : Lp Hvarpi1 2 (volume.restrict (Set.Icc (0 : ℝ) t))),
    let rhs : ℝ :=
      (‖j_varpi_to_M u₀‖ ^ 2 + δ * ‖QL niceW_h (c0 continuous_halfMaxwellian u₀)‖ ^ 2) +
      (∫ r in Set.Icc (0 : ℝ) t, ‖P1L niceW_M (j_varpi_to_M ((R : ℝ → Hvarpi1) r))‖ ^ 2) +
      κ ^ 2 * ∫ r in Set.Icc (0 : ℝ) t,
        (‖hm1ToVMDual1' (Q1L niceW_M (j_varpi_to_M ((R : ℝ → Hvarpi1) r)))‖ ^ 2 +
          ‖hvarpiToVvarpiDual' (QL niceW_h (c0 continuous_halfMaxwellian ((R : ℝ → Hvarpi1) r)))‖ ^ 2)
    (∀ τ ∈ Set.Icc (0 : ℝ) t,
      ‖j_varpi_to_M (uH u₀ R τ)‖ ^ 2 + δ * ‖qHTrace κ (uH u₀ R) τ‖ ^ 2 ≤ C_T * rhs) ∧
    (κ ^ 2)⁻¹ * ∫ r in Set.Icc (0 : ℝ) t,
      (‖Q1L niceW_freqM (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) (jV_varpi_to_M (uV u₀ R r)))‖ ^ 2 +
        δ * ‖qVTrace κ (uV u₀ R) r‖ ^ 2) ≤ C_T * rhs

/-! ### 2. Control of the `H_ϖ` norm on `H_ϖ^1` -/

private lemma embed_real_bound {N x j q δ : ℝ} (hδ : 0 < δ) (hx : 0 ≤ x)
    (h : x ≤ N * j + q) :
    x ^ 2 ≤ (2 * N ^ 2 + 2) * (1 + δ⁻¹) * (j ^ 2 + δ * q ^ 2) := by
  have h1 : x ^ 2 ≤ (N * j + q) ^ 2 := pow_le_pow_left₀ hx h 2
  have h2 : (N * j + q) ^ 2 ≤ 2 * (N * j) ^ 2 + 2 * q ^ 2 := by nlinarith [sq_nonneg (N * j - q)]
  have h3 : 2 * (N * j) ^ 2 + 2 * q ^ 2 ≤ (2 * N ^ 2 + 2) * (j ^ 2 + q ^ 2) := by
    nlinarith [mul_nonneg (sq_nonneg N) (sq_nonneg q), sq_nonneg j]
  have h4 : j ^ 2 + q ^ 2 ≤ (1 + δ⁻¹) * (j ^ 2 + δ * q ^ 2) := by
    have e : (1 + δ⁻¹) * (j ^ 2 + δ * q ^ 2) =
        j ^ 2 + q ^ 2 + (δ * q ^ 2 + δ⁻¹ * j ^ 2) := by field_simp; ring
    rw [e]
    exact le_add_of_nonneg_right (by positivity)
  calc x ^ 2 ≤ (2 * N ^ 2 + 2) * (j ^ 2 + q ^ 2) := h1.trans (h2.trans h3)
    _ ≤ (2 * N ^ 2 + 2) * ((1 + δ⁻¹) * (j ^ 2 + δ * q ^ 2)) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := by ring

/-- The two-weight energy controls the `H_ϖ` norm of every element of `H_ϖ^1`. -/
theorem hvarpi_norm_sq_le_two_weight_energy_ambient :
    ∃ C_emb : ℝ, 0 < C_emb ∧
      ∀ (δ : ℝ), 0 < δ → ∀ u : Hvarpi1,
        ‖c0 continuous_halfMaxwellian u‖ ^ 2 ≤
          C_emb * (1 + δ⁻¹) *
            (‖j_varpi_to_M u‖ ^ 2 + δ * ‖QL niceW_h (c0 continuous_halfMaxwellian u)‖ ^ 2) := by
  refine ⟨2 * ‖PL niceW_M niceW_h‖ ^ 2 + 2, by positivity, fun δ hδ u => ?_⟩
  have hP : PL niceW_h niceW_h (c0 continuous_halfMaxwellian u) =
      PL niceW_M niceW_h (c0 continuous_unitMaxwellian (j_varpi_to_M u)) :=
    HW_ext ((PL_coe_of niceW_h niceW_h (u := c0 continuous_halfMaxwellian u)
      (U := fun x v => (c0 continuous_halfMaxwellian u : Vec3 × Vec3 → ℝ) (x, v))
      (ae_of_all _ fun _ => rfl)).trans (PL_coe_of niceW_M niceW_h
        (u := c0 continuous_unitMaxwellian (j_varpi_to_M u))
        (U := fun x v => (c0 continuous_halfMaxwellian u : Vec3 × Vec3 → ℝ) (x, v))
        (j_comp0 u)).symm)
  have h1 : ‖PL niceW_h niceW_h (c0 continuous_halfMaxwellian u)‖ ≤
      ‖PL niceW_M niceW_h‖ * ‖j_varpi_to_M u‖ := by
    rw [hP]
    exact ((PL niceW_M niceW_h).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (c0_norm_le _ _) (norm_nonneg _))
  have h2 : ‖c0 continuous_halfMaxwellian u‖ ≤
      ‖PL niceW_h niceW_h (c0 continuous_halfMaxwellian u)‖ +
        ‖QL niceW_h (c0 continuous_halfMaxwellian u)‖ := by
    refine le_trans (le_of_eq ?_) (norm_add_le _ _)
    rw [QL_apply, add_sub_cancel]
  exact embed_real_bound hδ (norm_nonneg _) (h2.trans
    (add_le_add_left h1 _))

/-! ### The two energy embeddings and the right-hand side of `(6.8)` -/

private lemma embed_apply (δ : ℝ) (u : Hvarpi1) : embedHvarpi1ToEnergyAmbient δ u =
    WithLp.toLp 2 (j_varpi_to_M u,
      Real.sqrt δ • QL niceW_h (c0 continuous_halfMaxwellian u)) := rfl

private lemma norm_pair_sq {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {δ : ℝ} (hδ : 0 ≤ δ) (x : E) (y : F) :
    ‖WithLp.toLp 2 (x, Real.sqrt δ • y)‖ ^ 2 = ‖x‖ ^ 2 + δ * ‖y‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖x‖ ^ 2 + ‖Real.sqrt δ • y‖ ^ 2 = _
  rw [norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg δ), Real.sq_sqrt hδ]

private lemma embed_norm_sq {δ : ℝ} (hδ : 0 ≤ δ) (u : Hvarpi1) :
    ‖embedHvarpi1ToEnergyAmbient δ u‖ ^ 2 =
      ‖j_varpi_to_M u‖ ^ 2 + δ * ‖QL niceW_h (c0 continuous_halfMaxwellian u)‖ ^ 2 := by
  rw [embed_apply, norm_pair_sq hδ]

private lemma sh1L_zero {W : Vec3 → ℝ} (hW : Continuous W) (u : HW1 W hW) : sh1L hW 0 u = u :=
  Subtype.ext (amb_ext (shL_zero hW _) fun _ => shL_zero hW _)

private lemma j_sh (c : ℝ) (u : Hvarpi1) : j_varpi_to_M (sh1L continuous_halfMaxwellian c u) =
    sh1L continuous_unitMaxwellian c (j_varpi_to_M u) := by
  unfold j_varpi_to_M; exact hw1Embed_sh _ _ _ _ _ _ c u

private lemma j_ι (w : Vvarpi1) : ι_M (jV_varpi_to_M w) = j_varpi_to_M (ι_varpi w) :=
  Subtype.ext (amb_ext
    (HW_ext (((ι_M_comp0 _).trans (jV_comp0 w)).trans
      ((j_comp0 _).trans (ι_varpi_comp0 w)).symm))
    fun j => HW_ext (((ι_M_compG _ j).trans (jV_compG w j)).trans
      ((j_compG _ j).trans (ι_varpi_compG w j)).symm))

private lemma ι0_c0 (w : Vvarpi1) : ι0_varpi (c0 continuous_freq_mul_halfMaxwellian w) =
    c0 continuous_halfMaxwellian (ι_varpi w) :=
  HW_ext ((ι0_coe _).trans (ι_varpi_comp0 w).symm)

private lemma QL_idem {W : Vec3 → ℝ} (hW : NiceW W) (u : HW W) : QL hW (QL hW u) = QL hW u := by
  rw [QL_apply hW (QL hW u), PL_QL, sub_zero]

private lemma Q1L_idem {W : Vec3 → ℝ} (hW : NiceW W) (u : HW1 W hW.cont) :
    Q1L hW (Q1L hW u) = Q1L hW u := by
  refine Subtype.ext (amb_ext ?_ fun j => ?_)
  · rw [Q1L_comp0, Q1L_comp0, QL_idem]
  · rw [Q1L_compG, Q1L_compG, QL_idem]

/-- The dissipation embedding `V_ϖ^1 → V_M^1 × V_ϖ`, `w ↦ (Q w, √δ • Q w)`. -/
private noncomputable def embedDiss (δ : ℝ) : Vvarpi1 →L[ℝ] DissAmbient :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ VM1 Vvarpi).symm.toContinuousLinearMap.comp
    (((Q1L niceW_freqM).comp jV_varpi_to_M).prod
      (Real.sqrt δ • ((QL niceW_freqh).comp (c0 continuous_freq_mul_halfMaxwellian))))

private lemma embedDiss_apply (δ : ℝ) (w : Vvarpi1) : embedDiss δ w =
    WithLp.toLp 2 (Q1L niceW_freqM (jV_varpi_to_M w),
      Real.sqrt δ • QL niceW_freqh (c0 continuous_freq_mul_halfMaxwellian w)) := rfl

private lemma embedDiss_norm_sq {δ : ℝ} (hδ : 0 ≤ δ) (w : Vvarpi1) :
    ‖embedDiss δ w‖ ^ 2 = ‖Q1L niceW_freqM (jV_varpi_to_M w)‖ ^ 2 +
      δ * ‖QL niceW_freqh (c0 continuous_freq_mul_halfMaxwellian w)‖ ^ 2 := by
  rw [embedDiss_apply, norm_pair_sq hδ]

private lemma sh_qH (κ : ℝ) (uH : ℝ → Hvarpi1) (τ : ℝ) :
    shL continuous_halfMaxwellian (-τ / κ) (qHTrace κ uH τ) =
      QL niceW_h (c0 continuous_halfMaxwellian (sh1L continuous_halfMaxwellian (-τ / κ) (uH τ))) := by
  have h : ∀ x : Hvarpi, shL continuous_halfMaxwellian (-τ / κ)
      (shL continuous_halfMaxwellian (τ / κ) x) = x := fun x => by
    rw [neg_div]; exact shL_neg_cancel _ _ _
  exact h _

private lemma sh_qV (κ : ℝ) (uV : ℝ → Vvarpi1) (τ : ℝ) :
    shL continuous_freq_mul_halfMaxwellian (-τ / κ) (qVTrace κ uV τ) =
      QL niceW_freqh (c0 continuous_freq_mul_halfMaxwellian
        (sh1L continuous_freq_mul_halfMaxwellian (-τ / κ) (uV τ))) := by
  have h : ∀ x : Vvarpi, shL continuous_freq_mul_halfMaxwellian (-τ / κ)
      (shL continuous_freq_mul_halfMaxwellian (τ / κ) x) = x := fun x => by
    rw [neg_div]; exact shL_neg_cancel _ _ _
  exact h _

private lemma norm_qH (κ : ℝ) (uH : ℝ → Hvarpi1) (τ : ℝ) :
    ‖QL niceW_h (c0 continuous_halfMaxwellian
      (sh1L continuous_halfMaxwellian (-τ / κ) (uH τ)))‖ = ‖qHTrace κ uH τ‖ := by
  rw [← sh_qH, shL_norm]

private lemma norm_qV (κ : ℝ) (uV : ℝ → Vvarpi1) (τ : ℝ) :
    ‖QL niceW_freqh (c0 continuous_freq_mul_halfMaxwellian
      (sh1L continuous_freq_mul_halfMaxwellian (-τ / κ) (uV τ)))‖ = ‖qVTrace κ uV τ‖ := by
  rw [← sh_qV, shL_norm]

/-- The energy pair in the original frame is the energy embedding of the sheared solution. -/
private lemma solH_eq (κ δ : ℝ) (uH : ℝ → Hvarpi1) (τ : ℝ) :
    WithLp.toLp 2 (sh1L continuous_unitMaxwellian (-τ / κ) (j_varpi_to_M (uH τ)),
      Real.sqrt δ • shL continuous_halfMaxwellian (-τ / κ) (qHTrace κ uH τ)) =
      embedHvarpi1ToEnergyAmbient δ (sh1L continuous_halfMaxwellian (-τ / κ) (uH τ)) := by
  rw [embed_apply, sh_qH, j_sh]

/-- The dissipation pair in the original frame is the dissipation embedding of the sheared solution. -/
private lemma solV_eq (κ δ : ℝ) (uV : ℝ → Vvarpi1) (r : ℝ) :
    WithLp.toLp 2 (Q1L niceW_freqM (sh1L continuous_freq_mul_unitMaxwellian (-r / κ)
        (jV_varpi_to_M (uV r))),
      Real.sqrt δ • shL continuous_freq_mul_halfMaxwellian (-r / κ) (qVTrace κ uV r)) =
      embedDiss δ (sh1L continuous_freq_mul_halfMaxwellian (-r / κ) (uV r)) := by
  rw [embedDiss_apply, sh_qV, jV_sh]

private lemma solH_norm_sq {κ δ : ℝ} (hδ : 0 ≤ δ) (uH : ℝ → Hvarpi1) (τ : ℝ) :
    ‖embedHvarpi1ToEnergyAmbient δ (sh1L continuous_halfMaxwellian (-τ / κ) (uH τ))‖ ^ 2 =
      ‖j_varpi_to_M (uH τ)‖ ^ 2 + δ * ‖qHTrace κ uH τ‖ ^ 2 := by
  rw [embed_norm_sq hδ, norm_qH, j_sh, sh1L_norm]

private lemma solV_norm_sq {κ δ : ℝ} (hδ : 0 ≤ δ) (uV : ℝ → Vvarpi1) (r : ℝ) :
    ‖embedDiss δ (sh1L continuous_freq_mul_halfMaxwellian (-r / κ) (uV r))‖ ^ 2 =
      ‖Q1L niceW_freqM (sh1L continuous_freq_mul_unitMaxwellian (-r / κ)
        (jV_varpi_to_M (uV r)))‖ ^ 2 + δ * ‖qVTrace κ uV r‖ ^ 2 := by
  rw [embedDiss_norm_sq hδ, norm_qV, jV_sh]

private lemma embedRegularData_eq (κ t δ : ℝ) : embedRegularData κ t δ =
    dataEmbed (volume.restrict (Set.Icc (0 : ℝ) t)) κ (embedHvarpi1ToEnergyAmbient δ)
      ((P1L niceW_M).comp j_varpi_to_M) (hm1ToVMDual1'.comp ((Q1L niceW_M).comp j_varpi_to_M))
      (hvarpiToVvarpiDual'.comp ((QL niceW_h).comp (c0 continuous_halfMaxwellian))) := rfl

/-- The squared data norm is the right-hand side of `(6.8)`. -/
private lemma embedRegularData_rhs (κ t : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (u₀ : Hvarpi1)
    (R : Lp Hvarpi1 2 (volume.restrict (Set.Icc (0 : ℝ) t))) :
    ‖embedRegularData κ t δ (u₀, R)‖ ^ 2 =
    (‖j_varpi_to_M u₀‖ ^ 2 + δ * ‖QL niceW_h (c0 continuous_halfMaxwellian u₀)‖ ^ 2) +
      (∫ r in Set.Icc (0 : ℝ) t, ‖P1L niceW_M (j_varpi_to_M ((R : ℝ → Hvarpi1) r))‖ ^ 2) +
      κ ^ 2 * ∫ r in Set.Icc (0 : ℝ) t,
        (‖hm1ToVMDual1' (Q1L niceW_M (j_varpi_to_M ((R : ℝ → Hvarpi1) r)))‖ ^ 2 +
          ‖hvarpiToVvarpiDual' (QL niceW_h (c0 continuous_halfMaxwellian ((R : ℝ → Hvarpi1) r)))‖ ^ 2) := by
  have h := dataEmbed_norm_sq (E := Hvarpi1) (X := EnergyAmbient) (A := HM1) (B := VMDual1) (C := VvarpiDual)
    (volume.restrict (Set.Icc (0 : ℝ) t)) κ (embedHvarpi1ToEnergyAmbient δ)
    ((P1L niceW_M).comp j_varpi_to_M) (hm1ToVMDual1'.comp ((Q1L niceW_M).comp j_varpi_to_M))
    (hvarpiToVvarpiDual'.comp ((QL niceW_h).comp (c0 continuous_halfMaxwellian))) u₀ R
  exact h.trans (congrArg (fun z => z + _ + _) (embed_norm_sq hδ u₀))

/-- With zero source, the data norm is the initial energy norm. -/
private lemma embedRegularData_zero (κ t : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (u₀ : Hvarpi1)
    (R : Lp Hvarpi1 2 (volume.restrict (Set.Icc (0 : ℝ) t))) (hR : R = 0) :
    ‖embedRegularData κ t δ (u₀, R)‖ ^ 2 = ‖embedHvarpi1ToEnergyAmbient δ u₀‖ ^ 2 := by
  have i1 := integral_sq_zero (E := Hvarpi1) (F := HM1) ((P1L niceW_M).comp j_varpi_to_M) R hR
  have i2 := integral_sq_add_zero (E := Hvarpi1) (F := VMDual1) (G := VvarpiDual)
    (hm1ToVMDual1'.comp ((Q1L niceW_M).comp j_varpi_to_M))
    (hvarpiToVvarpiDual'.comp ((QL niceW_h).comp (c0 continuous_halfMaxwellian))) R hR
  have e : ∀ a : ℝ, a + 0 + κ ^ 2 * 0 = a := fun a => by ring
  exact (embedRegularData_rhs κ t hδ u₀ R).trans
    ((congrArg₂ (fun a b => _ + a + κ ^ 2 * b) i1 i2).trans
      ((e _).trans (embed_norm_sq hδ u₀).symm))

private lemma RegularAdjointSolver.bound {κ t δ C_T : ℝ} (hδ : 0 ≤ δ)
    (S : RegularAdjointSolver κ t δ C_T) (u₀ : Hvarpi1)
    (R : Lp Hvarpi1 2 (volume.restrict (Set.Icc (0 : ℝ) t))) :
    (∀ τ ∈ Set.Icc (0 : ℝ) t,
      ‖embedHvarpi1ToEnergyAmbient δ (sh1L continuous_halfMaxwellian (-τ / κ) (S.uH u₀ R τ))‖ ^ 2 ≤
        C_T * ‖embedRegularData κ t δ (u₀, R)‖ ^ 2) ∧
    (κ ^ 2)⁻¹ * (∫ r in Set.Icc (0 : ℝ) t,
      ‖embedDiss δ (sh1L continuous_freq_mul_halfMaxwellian (-r / κ) (S.uV u₀ R r))‖ ^ 2) ≤
        C_T * ‖embedRegularData κ t δ (u₀, R)‖ ^ 2 := by
  rw [embedRegularData_rhs κ t hδ u₀ R]
  have h := S.energy_bound u₀ R
  refine ⟨fun τ hτ => (solH_norm_sq hδ (S.uH u₀ R) τ).trans_le (h.1 τ hτ), ?_⟩
  simp only [solV_norm_sq hδ]
  exact h.2

private lemma embed_sE (δ : ℝ) (f : SmoothCore) :
    embedHvarpi1ToEnergyAmbient δ (sE halfMaxwellian continuous_halfMaxwellian f) =
      smoothEmbedX δ f := by
  have h1 : j_varpi_to_M (sE halfMaxwellian continuous_halfMaxwellian f) =
      sE unitMaxwellian continuous_unitMaxwellian f := by
    unfold j_varpi_to_M; exact hw1Embed_sE _ _ _ _ _ _ f
  have h2 : QL niceW_h (c0 continuous_halfMaxwellian (sE halfMaxwellian continuous_halfMaxwellian f)) =
      (memLp_projOrthXV f).toLp
        (fun p : Vec3 × Vec3 => projOrthXV (fun x v => f.fn (x, v)) p.1 p.2) := by
    refine HW_ext ?_
    filter_upwards [QL_coe_of niceW_h (U := fun x v => f.fn (x, v))
      (c0_sE continuous_halfMaxwellian halfMaxwellian_pos f),
      ae_of_phW continuous_halfMaxwellian halfMaxwellian_pos (memLp_projOrthXV f).coeFn_toLp]
      with p e1 e2
    rw [e1, e2]
  rw [embed_apply, h1, h2]
  rfl

private lemma isClosed_X (δ : ℝ) : IsClosed (EnergySpaceX δ : Set EnergyAmbient) :=
  Submodule.isClosed_topologicalClosure _

/-- `embed δ` maps all of `H_ϖ^1` into the energy space `X`. -/
private lemma embed_mem_X (δ : ℝ) (u : Hvarpi1) :
    embedHvarpi1ToEnergyAmbient δ u ∈ EnergySpaceX δ := by
  refine hw1_mem_of_core (F := EnergyAmbient) (embedHvarpi1ToEnergyAmbient δ) (EnergySpaceX δ)
    (isClosed_X δ) (fun f => ?_) u
  have h : smoothEmbedX δ f ∈ EnergySpaceX δ :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨f, rfl⟩)
  rw [embed_sE]
  exact h

/-- The energy curve, in the original frame, of the regular solution with data `p = (u₀, R)`. -/
private noncomputable def RegularAdjointSolver.curveH {κ t δ C_T : ℝ}
    (S : RegularAdjointSolver κ t δ C_T)
    (p : Hvarpi1 × Lp Hvarpi1 2 (volume.restrict (Set.Icc (0 : ℝ) t))) (τ : ℝ) : EnergyAmbient :=
  embedHvarpi1ToEnergyAmbient δ (sh1L continuous_halfMaxwellian (-τ / κ) (S.uH p.1 p.2 τ))

/-- The dissipation curve, in the original frame, of the regular solution with data `p = (u₀, R)`. -/
private noncomputable def RegularAdjointSolver.curveV {κ t δ C_T : ℝ}
    (S : RegularAdjointSolver κ t δ C_T)
    (p : Hvarpi1 × Lp Hvarpi1 2 (volume.restrict (Set.Icc (0 : ℝ) t))) (r : ℝ) : DissAmbient :=
  embedDiss δ (sh1L continuous_freq_mul_halfMaxwellian (-r / κ) (S.uV p.1 p.2 r))

section curves

variable {κ t δ C_T : ℝ} (S : RegularAdjointSolver κ t δ C_T)

private lemma curveH_cont (p : Hvarpi1 × Lp Hvarpi1 2 (volume.restrict (Set.Icc (0 : ℝ) t))) :
    ContinuousOn (S.curveH p) (Set.Icc (0 : ℝ) t) := by
  have h := (embedHvarpi1ToEnergyAmbient δ).continuous.comp_continuousOn
    (continuousOn_sh1L continuous_halfMaxwellian κ (S.huH_cont p.1 p.2))
  exact h

private lemma curveH_add (p q : Hvarpi1 × Lp Hvarpi1 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) t) : S.curveH (p + q) τ = S.curveH p τ + S.curveH q τ :=
  (congrArg (fun w => embedHvarpi1ToEnergyAmbient δ (sh1L continuous_halfMaxwellian (-τ / κ) w))
    (S.huH_add p.1 q.1 p.2 q.2 τ hτ)).trans
    ((congrArg (embedHvarpi1ToEnergyAmbient δ)
      (map_add (sh1L continuous_halfMaxwellian (-τ / κ)) _ _)).trans
      (map_add (embedHvarpi1ToEnergyAmbient δ) _ _))

private lemma curveH_smul (c : ℝ) (p : Hvarpi1 × Lp Hvarpi1 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) t) : S.curveH (c • p) τ = c • S.curveH p τ :=
  (congrArg (fun w => embedHvarpi1ToEnergyAmbient δ (sh1L continuous_halfMaxwellian (-τ / κ) w))
    (S.huH_smul c p.1 p.2 τ hτ)).trans
    ((congrArg (embedHvarpi1ToEnergyAmbient δ)
      (map_smul (sh1L continuous_halfMaxwellian (-τ / κ)) c _)).trans
      (map_smul (embedHvarpi1ToEnergyAmbient δ) c _))

private lemma curveV_mem (p : Hvarpi1 × Lp Hvarpi1 2 (volume.restrict (Set.Icc (0 : ℝ) t))) :
    MemLp (S.curveV p) 2 (volume.restrict (Set.Icc (0 : ℝ) t)) := by
  have h := memLp_clm (E := Vvarpi1) (F := DissAmbient) (embedDiss δ)
    (memLp_sh1L continuous_freq_mul_halfMaxwellian κ (S.huV_mem p.1 p.2))
  exact h

private lemma curveV_add (p q : Hvarpi1 × Lp Hvarpi1 2 (volume.restrict (Set.Icc (0 : ℝ) t))) :
    ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) t)),
      S.curveV (p + q) r = S.curveV p r + S.curveV q r :=
  (S.huV_add p.1 q.1 p.2 q.2).mono fun r h =>
    (congrArg (fun w => embedDiss δ (sh1L continuous_freq_mul_halfMaxwellian (-r / κ) w)) h).trans
      ((congrArg (embedDiss δ)
        (map_add (sh1L continuous_freq_mul_halfMaxwellian (-r / κ)) _ _)).trans
        (map_add (embedDiss δ) _ _))

private lemma curveV_smul (c : ℝ)
    (p : Hvarpi1 × Lp Hvarpi1 2 (volume.restrict (Set.Icc (0 : ℝ) t))) :
    ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) t)), S.curveV (c • p) r = c • S.curveV p r :=
  (S.huV_smul c p.1 p.2).mono fun r h =>
    (congrArg (fun w => embedDiss δ (sh1L continuous_freq_mul_halfMaxwellian (-r / κ) w)) h).trans
      ((congrArg (embedDiss δ)
        (map_smul (sh1L continuous_freq_mul_halfMaxwellian (-r / κ)) c _)).trans
        (map_smul (embedDiss δ) c _))

/-- The regular solution family in the form required by `RegSol.exists_extension`. -/
private lemma RegularAdjointSolver.regSol (hδ : 0 ≤ δ) :
    RegSol (V := Hvarpi1 × Lp Hvarpi1 2 (volume.restrict (Set.Icc (0 : ℝ) t))) (X := EnergyAmbient)
      (Y := DissAmbient) (D := DataAmbient t) t κ C_T (embedRegularData κ t δ).toLinearMap
      S.curveH S.curveV where
  a_cont := curveH_cont S
  a_add := curveH_add S
  a_smul := curveH_smul S
  b_mem := curveV_mem S
  b_add := curveV_add S
  b_smul := curveV_smul S
  a_le p := (S.bound hδ p.1 p.2).1
  b_le p := (S.bound hδ p.1 p.2).2

end curves

/-- Left-hand side of the graph identities. -/
private noncomputable def graphD : DissAmbient →L[ℝ] (HM1 × Hvarpi) × (VM1 × Vvarpi) :=
  ((ι_M.comp (WithLp.fstL 2 ℝ VM1 Vvarpi)).prod (ι0_varpi.comp (WithLp.sndL 2 ℝ VM1 Vvarpi))).prod
    (((Q1L niceW_freqM).comp (WithLp.fstL 2 ℝ VM1 Vvarpi) - WithLp.fstL 2 ℝ VM1 Vvarpi).prod
      ((QL niceW_freqh).comp (WithLp.sndL 2 ℝ VM1 Vvarpi) - WithLp.sndL 2 ℝ VM1 Vvarpi))

/-- Right-hand side of the graph identities. -/
private noncomputable def graphH : EnergyAmbient →L[ℝ] (HM1 × Hvarpi) × (VM1 × Vvarpi) :=
  (((Q1L niceW_M).comp (WithLp.fstL 2 ℝ HM1 Hvarpi)).prod (WithLp.sndL 2 ℝ HM1 Hvarpi)).prod 0

private lemma graph_embed (δ : ℝ) (w : Vvarpi1) :
    graphD (embedDiss δ w) = graphH (embedHvarpi1ToEnergyAmbient δ (ι_varpi w)) := by
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · change ι_M (Q1L niceW_freqM (jV_varpi_to_M w)) = Q1L niceW_M (j_varpi_to_M (ι_varpi w))
    rw [ι_M_Q, j_ι]
  · change ι0_varpi (Real.sqrt δ • QL niceW_freqh (c0 continuous_freq_mul_halfMaxwellian w)) =
      Real.sqrt δ • QL niceW_h (c0 continuous_halfMaxwellian (ι_varpi w))
    rw [map_smul, ι0_Q, ι0_c0]
  · change Q1L niceW_freqM (Q1L niceW_freqM (jV_varpi_to_M w)) - Q1L niceW_freqM (jV_varpi_to_M w) = 0
    rw [Q1L_idem, sub_self]
  · change QL niceW_freqh (Real.sqrt δ • QL niceW_freqh (c0 continuous_freq_mul_halfMaxwellian w)) -
      Real.sqrt δ • QL niceW_freqh (c0 continuous_freq_mul_halfMaxwellian w) = 0
    rw [map_smul, QL_idem, sub_self]

private lemma graph_iff (y : DissAmbient) (x : EnergyAmbient) (h : graphD y = graphH x) :
    ι_M (WithLp.ofLp y).1 = Q1L niceW_M (WithLp.ofLp x).1 ∧
      ι0_varpi (WithLp.ofLp y).2 = (WithLp.ofLp x).2 ∧
      Q1L niceW_freqM (WithLp.ofLp y).1 = (WithLp.ofLp y).1 ∧
      QL niceW_freqh (WithLp.ofLp y).2 = (WithLp.ofLp y).2 :=
  ⟨congrArg (fun z => z.1.1) h, congrArg (fun z => z.1.2) h,
    sub_eq_zero.mp (congrArg (fun z => z.2.1) h), sub_eq_zero.mp (congrArg (fun z => z.2.2) h)⟩

section extension

variable {κ t δ C_T : ℝ} (S : RegularAdjointSolver κ t δ C_T)

private lemma curveH_zero (p : Hvarpi1 × Lp Hvarpi1 2 (volume.restrict (Set.Icc (0 : ℝ) t))) :
    S.curveH p 0 = WithLp.fstL 2 ℝ EnergyAmbient _ (embedRegularData κ t δ p) := by
  have h : sh1L continuous_halfMaxwellian (-0 / κ) (S.uH p.1 p.2 0) = p.1 := by
    rw [neg_zero, zero_div, S.huH_zero]
    exact sh1L_zero _ _
  exact congrArg (embedHvarpi1ToEnergyAmbient δ) h

private lemma curve_graph (p : Hvarpi1 × Lp Hvarpi1 2 (volume.restrict (Set.Icc (0 : ℝ) t))) :
    ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) t)),
      graphD (S.curveV p r) = graphH (S.curveH p r) := by
  filter_upwards [S.hu_compat p.1 p.2] with r hr
  have h1 := graph_embed δ (sh1L continuous_freq_mul_halfMaxwellian (-r / κ) (S.uV p.1 p.2 r))
  have h2 : ι_varpi (sh1L continuous_freq_mul_halfMaxwellian (-r / κ) (S.uV p.1 p.2 r)) =
      sh1L continuous_halfMaxwellian (-r / κ) (S.uH p.1 p.2 r) :=
    (ι_varpi_sh _ _).trans (congrArg _ hr)
  exact h1.trans (congrArg (fun w => graphH (embedHvarpi1ToEnergyAmbient δ w)) h2)

/-- The clamp `ℝ → [0, t]` as a continuous map. -/
private noncomputable def clampC (ht : 0 < t) : C(ℝ, Set.Icc (0 : ℝ) t) :=
  ⟨fun r => ⟨clampT t r, clampT_mem ht r⟩, Continuous.subtype_mk (by unfold clampT; fun_prop) _⟩

private lemma clampC_eq (ht : 0 < t) (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) t) : (clampC ht r : ℝ) = r := by
  change max 0 (min t r) = r
  rw [min_eq_right hr.2, max_eq_right hr.1]

/-- The extended solution operator, in terms of the curves in the original frame. -/
private lemma energy_extension (hκ : 0 < κ) (ht : 0 < t) (hδ : 0 < δ) (hCT : 0 < C_T) :
    ∃ U : AdjointDataSpace κ t δ →L[ℝ] EnergySolSpace t,
      (∀ p, (∀ τ : Set.Icc (0 : ℝ) t, (WithLp.ofLp (U ⟨embedRegularData κ t δ p,
          Submodule.le_topologicalClosure (RegularDataSpan κ t δ) ⟨p, rfl⟩⟩)).1 τ = S.curveH p τ.1) ∧
        ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) t)), ((WithLp.ofLp (U ⟨embedRegularData κ t δ p,
          Submodule.le_topologicalClosure (RegularDataSpan κ t δ) ⟨p, rfl⟩⟩)).2 : ℝ → DissAmbient) r =
            S.curveV p r) ∧
      (∀ d : AdjointDataSpace κ t δ,
        (WithLp.ofLp (U d)).1 ⟨0, ⟨le_rfl, ht.le⟩⟩ = (WithLp.ofLp (d : DataAmbient t)).1) ∧
      (∀ d : AdjointDataSpace κ t δ, ∀ τ : Set.Icc (0 : ℝ) t,
        (WithLp.ofLp (U d)).1 τ ∈ (EnergySpaceX δ : Set EnergyAmbient)) ∧
      (∀ d : AdjointDataSpace κ t δ, ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) t)),
        graphD (((WithLp.ofLp (U d)).2 : ℝ → DissAmbient) r) =
          graphH ((WithLp.ofLp (U d)).1 ⟨clampT t r, clampT_mem ht r⟩)) ∧
      (∀ d : AdjointDataSpace κ t δ, ∀ τ : Set.Icc (0 : ℝ) t,
        ‖(WithLp.ofLp (U d)).1 τ‖ ^ 2 +
          (κ ^ 2)⁻¹ * (∫ r in Set.Icc (0 : ℝ) t, ‖((WithLp.ofLp (U d)).2 : ℝ → DissAmbient) r‖ ^ 2) ≤
          (2 * C_T) * ‖d‖ ^ 2) ∧
      ∀ U' : AdjointDataSpace κ t δ →L[ℝ] EnergySolSpace t,
        (∀ p, (∀ τ : Set.Icc (0 : ℝ) t, (WithLp.ofLp (U' ⟨embedRegularData κ t δ p,
          Submodule.le_topologicalClosure (RegularDataSpan κ t δ) ⟨p, rfl⟩⟩)).1 τ = S.curveH p τ.1) ∧
        ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) t)), ((WithLp.ofLp (U' ⟨embedRegularData κ t δ p,
          Submodule.le_topologicalClosure (RegularDataSpan κ t δ) ⟨p, rfl⟩⟩)).2 : ℝ → DissAmbient) r =
            S.curveV p r) → U' = U := by
  have hHM1 : CompleteSpace HM1 := completeSpace_HW1 _ _
  have hVM1 : CompleteSpace VM1 := completeSpace_HW1 _ _
  have hX : CompleteSpace EnergyAmbient := inferInstance
  have hY : CompleteSpace DissAmbient := inferInstance
  exact (S.regSol hδ.le).exists_extension (X := EnergyAmbient) (Y := DissAmbient)
    (D := DataAmbient t) (F := (HM1 × Hvarpi) × (VM1 × Vvarpi)) ht hκ hCT.le
    (WithLp.fstL 2 ℝ EnergyAmbient _) (curveH_zero S) (EnergySpaceX δ : Set EnergyAmbient)
    (isClosed_X δ) (fun p τ _ => embed_mem_X δ _) graphD graphH (curve_graph S) (clampC ht)
    (clampC_eq ht)

private lemma completeSpace_adjointDataSpace (κ t δ : ℝ) : CompleteSpace (AdjointDataSpace κ t δ) := by
  have hHM1 : CompleteSpace HM1 := completeSpace_HW1 _ _
  have hVMD : CompleteSpace VMDual1 := completeSpace_HW1 _ _
  have hD : CompleteSpace (DataAmbient t) := inferInstance
  exact (Submodule.isClosed_topologicalClosure (RegularDataSpan κ t δ)).completeSpace_coe

end extension

/-! ### 3. The solution operator on the closure of the regular data -/

/-- The solution operator of a `RegularAdjointSolver κ t δ C_T`, in the original frame, extends uniquely from the regular
data to a continuous linear map `U : AdjointDataSpace κ t δ →L[ℝ] EnergySolSpace t` such that:
1. `U` agrees with the regular solutions on all regular data `(u₀, R)`,
2. `(U d).1 0 = d.1` for every `d`,
3. the graph identities and the bound `(6.8)` with constant `2 * C_T` hold for every `d`. -/
theorem concrete_energy_solution_operator_and_uniqueness
    (κ t δ C_T : ℝ) (hκ : 0 < κ) (ht : 0 < t) (hδ : 0 < δ) (hCT : 0 < C_T)
    (S : RegularAdjointSolver κ t δ C_T) :
    let μt : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) t)
    CompleteSpace (AdjointDataSpace κ t δ) ∧
    ∃! U : AdjointDataSpace κ t δ →L[ℝ] EnergySolSpace t,
      (∀ (u₀ : Hvarpi1) (R : Lp Hvarpi1 2 μt),
        let d : AdjointDataSpace κ t δ :=
          ⟨embedRegularData κ t δ (u₀, R),
            Submodule.le_topologicalClosure _ ⟨(u₀, R), rfl⟩⟩
        (∀ τ : Set.Icc (0 : ℝ) t,
          (WithLp.ofLp (U d)).1 τ =
            WithLp.toLp 2
              (sh1L continuous_unitMaxwellian (-τ.1 / κ) (j_varpi_to_M (S.uH u₀ R τ.1)),
               Real.sqrt δ • shL continuous_halfMaxwellian (-τ.1 / κ)
                 (qHTrace κ (S.uH u₀ R) τ.1))) ∧
        (∀ᵐ r ∂μt,
          ((WithLp.ofLp (U d)).2 : ℝ → DissAmbient) r =
            WithLp.toLp 2
              (Q1L niceW_freqM (sh1L continuous_freq_mul_unitMaxwellian (-r / κ)
                (jV_varpi_to_M (S.uV u₀ R r))),
               Real.sqrt δ • shL continuous_freq_mul_halfMaxwellian (-r / κ)
                 (qVTrace κ (S.uV u₀ R) r)))) ∧
      (∀ d : AdjointDataSpace κ t δ,
        (WithLp.ofLp (U d)).1 ⟨0, ⟨le_rfl, ht.le⟩⟩ = (WithLp.ofLp (d : DataAmbient t)).1) ∧
      -- the graph identities
      (∀ d : AdjointDataSpace κ t δ, ∀ τ : Set.Icc (0 : ℝ) t,
        (WithLp.ofLp (U d)).1 τ ∈ (EnergySpaceX δ : Set EnergyAmbient)) ∧
      (∀ d : AdjointDataSpace κ t δ,
        ∀ᵐ r ∂μt,
          let hPair := WithLp.ofLp ((WithLp.ofLp (U d)).1 ⟨clampT t r, clampT_mem ht r⟩)
          let dPair := WithLp.ofLp (((WithLp.ofLp (U d)).2 : ℝ → DissAmbient) r)
          ι_M dPair.1 = Q1L niceW_M hPair.1 ∧
          ι0_varpi dPair.2 = hPair.2 ∧
          Q1L niceW_freqM dPair.1 = dPair.1 ∧
          QL niceW_freqh dPair.2 = dPair.2) ∧
      (∀ d : AdjointDataSpace κ t δ, ∀ τ : Set.Icc (0 : ℝ) t,
        ‖(WithLp.ofLp (U d)).1 τ‖ ^ 2 +
          (κ ^ 2)⁻¹ * (∫ r in Set.Icc (0 : ℝ) t, ‖((WithLp.ofLp (U d)).2 : ℝ → DissAmbient) r‖ ^ 2) ≤
          (2 * C_T) * ‖d‖ ^ 2) := by
  intro μt
  refine ⟨completeSpace_adjointDataSpace κ t δ, ?_⟩
  refine Exists.elim (energy_extension S hκ ht hδ hCT) fun U hU => ?_
  refine ExistsUnique.intro U ?_ ?_
  · refine And.intro (fun u₀ R => And.intro (fun τ => ?_) ?_) (And.intro hU.2.1
      (And.intro hU.2.2.1 (And.intro (fun d => ?_) hU.2.2.2.2.1)))
    · exact ((hU.1 (u₀, R)).1 τ).trans (solH_eq κ δ (S.uH u₀ R) τ.1).symm
    · exact (hU.1 (u₀, R)).2.mono fun r hr => hr.trans (solV_eq κ δ (S.uV u₀ R) r).symm
    · exact (hU.2.2.2.1 d).mono fun r hr => graph_iff _ _ hr
  · intro U' hU'
    refine hU.2.2.2.2.2 U' fun p => And.intro (fun τ => ?_) ?_
    · exact ((hU'.1 p.1 p.2).1 τ).trans (solH_eq κ δ (S.uH p.1 p.2) τ.1)
    · exact (hU'.1 p.1 p.2).2.mono fun r hr => hr.trans (solV_eq κ δ (S.uV p.1 p.2) r)

/-! ### 4. Bounds for the solution with `R = 0`, and the variance bound `(6.9b)` -/

/-- On `SmoothCore` the embedding `embedHvarpi1ToEnergyAmbient δ` agrees with `smoothEmbedX δ`. -/
theorem embedHvarpi1_smoothCore_eq_smoothEmbedX
    (δ : ℝ) (f : SmoothCore) :
    embedHvarpi1ToEnergyAmbient δ (sE halfMaxwellian continuous_halfMaxwellian f) =
      smoothEmbedX δ f :=
  embed_sE δ f

/-- `embedHvarpi1ToEnergyAmbient δ` maps `smoothCoreSpanHvarpi1` into `EnergySpaceX δ`, and every element of
`smoothCoreSpanX' δ` is the image of an element of `smoothCoreSpanHvarpi1`. -/
theorem embedHvarpi1_maps_smoothCoreSpan_onto_smoothCoreSpanX (δ : ℝ) :
    (∀ u₀ : smoothCoreSpanHvarpi1,
      embedHvarpi1ToEnergyAmbient δ u₀.1 ∈ (EnergySpaceX δ : Set EnergyAmbient)) ∧
    (∀ x : smoothCoreSpanX' δ, ∃ u₀ : smoothCoreSpanHvarpi1,
      embedHvarpi1ToEnergyAmbient δ u₀.1 = (x : EnergyAmbient)) := by
  refine ⟨fun u₀ => embed_mem_X δ u₀.1, fun x => ?_⟩
  obtain ⟨x, hx⟩ := x
  change ∃ u₀ : smoothCoreSpanHvarpi1, embedHvarpi1ToEnergyAmbient δ u₀.1 = (x : EnergyAmbient)
  unfold smoothCoreSpanX' at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨f, rfl⟩ := hy
    exact ⟨⟨sE halfMaxwellian continuous_halfMaxwellian f, Submodule.subset_span ⟨f, rfl⟩⟩,
      embed_sE δ f⟩
  | zero => exact ⟨0, map_zero (embedHvarpi1ToEnergyAmbient δ)⟩
  | add y z _ _ hy hz =>
    obtain ⟨u, hu⟩ := hy
    obtain ⟨w, hw⟩ := hz
    exact ⟨u + w, (map_add (embedHvarpi1ToEnergyAmbient δ) u.1 w.1).trans
      (congrArg₂ (· + ·) hu hw)⟩
  | smul c y _ hy =>
    obtain ⟨u, hu⟩ := hy
    exact ⟨c • u, (map_smul (embedHvarpi1ToEnergyAmbient δ) c u.1).trans (congrArg (c • ·) hu)⟩

section homogeneous

/-- `Q` of the zeroth component, in terms of the pointwise representative. -/
private lemma orth_rep (w : Vvarpi1) :
    (QL niceW_freqh (c0 continuous_freq_mul_halfMaxwellian w) : Vec3 × Vec3 → ℝ) =ᵐ[phM]
      fun p => projOrthXV (fun x v =>
        (c0 continuous_freq_mul_halfMaxwellian w : Vec3 × Vec3 → ℝ) (x, v)) p.1 p.2 :=
  QL_coe_of niceW_freqh (ae_of_all _ fun _ => rfl)

private lemma orth_norm (w : Vvarpi1) :
    phaseVNormSq halfMaxwellian (projOrthXV (fun x v =>
      (c0 continuous_freq_mul_halfMaxwellian w : Vec3 × Vec3 → ℝ) (x, v))) =
      ‖QL niceW_freqh (c0 continuous_freq_mul_halfMaxwellian w)‖ ^ 2 := by
  refine Eq.trans ?_ (norm_sq_HW continuous_freq_mul_halfMaxwellian freqh_pos _).symm
  refine integral_congr_ae ((orth_rep w).mono fun p hp => ?_)
  exact congrArg (fun z => collisionFreq p.2 * halfMaxwellian p.2 * z ^ 2) hp.symm

private lemma orth_integrable (w : Vvarpi1) :
    Integrable (fun p : Vec3 × Vec3 => collisionFreq p.2 * halfMaxwellian p.2 *
      (projOrthXV (fun x v =>
        (c0 continuous_freq_mul_halfMaxwellian w : Vec3 × Vec3 → ℝ) (x, v)) p.1 p.2) ^ 2) phM :=
  (integrable_sq_rep continuous_freq_mul_halfMaxwellian freqh_pos
    (QL niceW_freqh (c0 continuous_freq_mul_halfMaxwellian w))).congr
    ((orth_rep w).mono fun p hp =>
      congrArg (fun z => collisionFreq p.2 * halfMaxwellian p.2 * z ^ 2) hp)

variable {κ t δ C_T : ℝ} (S : RegularAdjointSolver κ t δ C_T) (u₀ : Hvarpi1)
  (R : Lp Hvarpi1 2 (volume.restrict (Set.Icc (0 : ℝ) t)))

private lemma hom_terminal :
    sh1L continuous_halfMaxwellian (-(t - t) / κ) (S.uH u₀ R (t - t)) = u₀ := by
  have h : ∀ c s : ℝ, c = 0 → s = 0 → sh1L continuous_halfMaxwellian c (S.uH u₀ R s) = u₀ := by
    rintro _ _ rfl rfl
    exact (sh1L_zero _ _).trans (S.huH_zero u₀ R)
  exact h _ _ (by rw [sub_self, neg_zero, zero_div]) (sub_self t)

private lemma qV_integrable : Integrable (fun r => ‖qVTrace κ (S.uV u₀ R) r‖ ^ 2)
    (volume.restrict (Set.Icc (0 : ℝ) t)) := by
  have h := integrable_sq_comp (E := Vvarpi1) (F := Vvarpi)
    ((QL niceW_freqh).comp (c0 continuous_freq_mul_halfMaxwellian))
    (memLp_sh1L continuous_freq_mul_halfMaxwellian κ (S.huV_mem u₀ R))
  exact h.congr (ae_of_all _ fun r => congrArg (· ^ 2) (norm_qV κ (S.uV u₀ R) r))

private lemma qV_diss_le (hκ : 0 < κ) (hδ : 0 ≤ δ) :
    (κ ^ 2)⁻¹ * (δ * ∫ r in Set.Icc (0 : ℝ) t, ‖qVTrace κ (S.uV u₀ R) r‖ ^ 2) ≤
      C_T * ‖embedRegularData κ t δ (u₀, R)‖ ^ 2 := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (S.bound hδ u₀ R).2
  rw [← integral_const_mul]
  have h := integrable_sq_comp (E := Vvarpi1) (F := DissAmbient) (embedDiss δ)
    (memLp_sh1L continuous_freq_mul_halfMaxwellian κ (S.huV_mem u₀ R))
  exact integral_mono ((qV_integrable S u₀ R).const_mul δ) h fun r =>
    (le_add_of_nonneg_left (sq_nonneg _)).trans_eq (solV_norm_sq hδ (S.uV u₀ R) r).symm

private lemma hom_initial_le {C_emb : ℝ} (ht : 0 < t) (hδ : 0 < δ) (hCemb : 0 < C_emb)
    (hEmb : ∀ u : Hvarpi1,
      ‖c0 continuous_halfMaxwellian u‖ ^ 2 ≤
        C_emb * (1 + δ⁻¹) *
          (‖j_varpi_to_M u‖ ^ 2 + δ * ‖QL niceW_h (c0 continuous_halfMaxwellian u)‖ ^ 2)) :
    ‖c0 continuous_halfMaxwellian
      (sh1L continuous_halfMaxwellian (-t / κ) (S.uH u₀ R t))‖ ^ 2 ≤
      C_emb * (1 + δ⁻¹) * (C_T * ‖embedRegularData κ t δ (u₀, R)‖ ^ 2) :=
  ((hEmb _).trans_eq (congrArg (fun z => C_emb * (1 + δ⁻¹) * z) (embed_norm_sq hδ.le _).symm)).trans
    (mul_le_mul_of_nonneg_left ((S.bound hδ.le u₀ R).1 t ⟨ht.le, le_rfl⟩) (by positivity))

end homogeneous

/-- Bounds for the backward solution with `R = 0`. For `u₀ : Hvarpi1` and a solver `S` let
`(uH, uV) = (S.uH u₀ 0, S.uV u₀ 0)`, `hH s = Φ_{-(t-s)} (uH (t-s))` and `hV s = Φ_{-(t-s)} (uV (t-s))`. Then:
1. `hH t = u₀`,
2. the `H_ϖ` norm of `hH 0` is bounded by the energy norm of `u₀`,
3. the `V_ϖ` norm of `Q hV s` is the norm of the projected solution at time `t - s`, and its integral over `[0, t]` is
   bounded by the energy norm of `u₀`. -/
theorem actual_homogeneous_backward_bounds
    (κ t δ C_T C_emb : ℝ) (hκ : 0 < κ) (ht : 0 < t) (hδ : 0 < δ) (hCT : 0 < C_T) (hCemb : 0 < C_emb)
    (hEmb : ∀ u : Hvarpi1,
      ‖c0 continuous_halfMaxwellian u‖ ^ 2 ≤
        C_emb * (1 + δ⁻¹) *
          (‖j_varpi_to_M u‖ ^ 2 + δ * ‖QL niceW_h (c0 continuous_halfMaxwellian u)‖ ^ 2))
    (S : RegularAdjointSolver κ t δ C_T) (u₀ : Hvarpi1) :
    let uH := S.uH u₀ 0
    let uV := S.uV u₀ 0
    let hH : ℝ → Hvarpi1 := fun s => sh1L continuous_halfMaxwellian (-(t - s) / κ) (uH (t - s))
    let hV : ℝ → Vvarpi1 := fun s => sh1L continuous_freq_mul_halfMaxwellian (-(t - s) / κ) (uV (t - s))
    let hRep : ℝ → Vec3 → Vec3 → ℝ := fun s x v =>
      (c0 continuous_freq_mul_halfMaxwellian (hV s) : Vec3 × Vec3 → ℝ) (x, v)
    hH t = u₀ ∧
    ‖c0 continuous_halfMaxwellian (hH 0)‖ ^ 2 ≤
      C_emb * (1 + δ⁻¹) * C_T * ‖embedHvarpi1ToEnergyAmbient δ u₀‖ ^ 2 ∧
    (∀ s ∈ Set.Icc (0 : ℝ) t,
      Measurable (Function.uncurry (hRep s)) ∧
      Integrable (fun p : Vec3 × Vec3 =>
        collisionFreq p.2 * halfMaxwellian p.2 * (projOrthXV (hRep s) p.1 p.2) ^ 2) phM ∧
      phaseVNormSq halfMaxwellian (projOrthXV (hRep s)) = ‖qVTrace κ uV (t - s)‖ ^ 2) ∧
    IntegrableOn (fun s => phaseVNormSq halfMaxwellian (projOrthXV (hRep s))) (Set.Icc (0 : ℝ) t) ∧
    (κ ^ 2)⁻¹ * (δ * ∫ s in Set.Icc (0 : ℝ) t, phaseVNormSq halfMaxwellian (projOrthXV (hRep s))) ≤
      C_T * ‖embedHvarpi1ToEnergyAmbient δ u₀‖ ^ 2 := by
  -- `0 < C_T` is not needed for these bounds
  have _ := hCT
  intro uH uV hH hV hRep
  have hN := embedRegularData_zero κ t hδ.le u₀ 0 rfl
  have hnorm : ∀ s, phaseVNormSq halfMaxwellian (projOrthXV (hRep s)) =
      ‖qVTrace κ uV (t - s)‖ ^ 2 := fun s =>
    (orth_norm (hV s)).trans (congrArg (· ^ 2) (norm_qV κ uV (t - s)))
  have hq := qV_integrable S u₀ 0
  refine ⟨hom_terminal S u₀ 0, ?_, fun s _ => ⟨measurable_rep _, orth_integrable (hV s), hnorm s⟩,
    ?_, ?_⟩
  · have h1 := hom_initial_le S u₀ 0 ht hδ hCemb hEmb
    rw [hN, ← mul_assoc] at h1
    have h0 : hH 0 = sh1L continuous_halfMaxwellian (-t / κ) (S.uH u₀ 0 t) :=
      congrArg (fun z : ℝ => sh1L continuous_halfMaxwellian (-z / κ) (S.uH u₀ 0 z)) (sub_zero t)
    rw [h0]
    exact h1
  · exact (integrable_reflect hq).congr (ae_of_all _ fun s => (hnorm s).symm)
  · have h1 := qV_diss_le S u₀ 0 hκ hδ.le
    have h2 : ∫ s in Set.Icc (0 : ℝ) t, phaseVNormSq halfMaxwellian (projOrthXV (hRep s)) =
        ∫ r in Set.Icc (0 : ℝ) t, ‖qVTrace κ uV r‖ ^ 2 :=
      (integral_congr_ae (ae_of_all _ hnorm)).trans
        (integral_reflect t fun r => ‖qVTrace κ uV r‖ ^ 2)
    rw [h2]
    rw [hN] at h1
    exact h1

/-- `constructive_banach_field_variance_extension` on a subspace of a normed space. -/
private lemma variance_extension_submodule {A L2Prob : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup L2Prob] [NormedSpace ℝ L2Prob] [CompleteSpace L2Prob]
    (K : Submodule ℝ A) (S_smooth : Submodule ℝ K) (hDense : Dense (S_smooth : Set K))
    (T δ C_0 C_δ C_E C_br κ : ℝ)
    (hT : 0 < T) (hδ : 0 < δ) (hC0 : 0 ≤ C_0) (hCδ : 0 ≤ C_δ)
    (hCE : 0 < C_E) (hCbr : 0 ≤ C_br) (hκ : 0 < κ)
    (Z_smooth : ℝ → S_smooth →ₗ[ℝ] L2Prob)
    (hSmoothCov : ∀ f : S_smooth,
      ‖Z_smooth 0 f‖ ^ 2 ≤ C_0 * C_δ * ‖(f : K)‖ ^ 2 ∧
      ∀ t ∈ Set.Ioc (0 : ℝ) T,
        ∃ (initForm bracketInt dissInt : ℝ),
          ‖Z_smooth t f‖ ^ 2 = initForm + bracketInt ∧
          initForm ≤ C_0 * C_δ * (C_E * ‖(f : K)‖ ^ 2) ∧
          bracketInt ≤ C_br * (κ ^ 2)⁻¹ * dissInt ∧
          (κ ^ 2)⁻¹ * (δ * dissInt) ≤ C_E * ‖(f : K)‖ ^ 2) :
    0 ≤ C_0 * C_δ * max 1 C_E + C_br * δ⁻¹ * C_E ∧
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      ∃! Z_ext : K →L[ℝ] L2Prob,
        (∀ f : S_smooth, Z_ext f = Z_smooth t f) ∧
        Continuous (fun f : K => ‖Z_ext f‖ ^ 2) ∧
        ∀ f : K, ‖Z_ext f‖ ^ 2 ≤ (C_0 * C_δ * max 1 C_E + C_br * δ⁻¹ * C_E) * ‖f‖ ^ 2 :=
  constructive_banach_field_variance_extension S_smooth hDense T δ C_0 C_δ C_E C_br κ hT hδ hC0 hCδ
    hCE hCbr hκ Z_smooth hSmoothCov

/-- The initial covariance integral is controlled by the `H_ϖ` norm. -/
private lemma init_integral_le {C_F : ℝ} {F₀ : Vec3 → Vec3 → ℝ}
    (hF : ∀ x v : Vec3, 0 ≤ F₀ x v ∧ F₀ x v ≤ C_F * halfMaxwellian v) (w : Hvarpi) :
    ∫ p : Vec3 × Vec3, F₀ p.1 p.2 * ((w : Vec3 × Vec3 → ℝ) p) ^ 2 ∂phM ≤ C_F * ‖w‖ ^ 2 := by
  rw [norm_sq_HW continuous_halfMaxwellian halfMaxwellian_pos, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun p => mul_nonneg (hF _ _).1 (sq_nonneg _))
    ((integrable_sq_rep continuous_halfMaxwellian halfMaxwellian_pos w).const_mul C_F)
    (ae_of_all _ fun p => ?_)
  change F₀ p.1 p.2 * _ ≤ C_F * (halfMaxwellian p.2 * _)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hF _ _).2 (sq_nonneg _)

/-- The variance bound `(6.9b)` on `EnergySpaceX δ`. Assume a solver `S_of_t t` for every `t ∈ (0, T]`, the bracket bound
`(6.9a)`, and the covariance formula of Proposition 5.1: for smooth data, `‖Z_smooth t x‖²` is the sum of `∫ F_κ 0 * h₀²`
and the time integral of the bracket along the backward solution with `R = 0` that ends at the data. Then `Z_smooth t`
extends uniquely to a continuous linear map `Z_ext : EnergySpaceX δ →L[ℝ] L2Prob`, and `‖Z_ext x‖ ^ 2 ≤ C_var * ‖x‖ ^ 2`
for all `x` and all `t ∈ [0, T]`. -/
theorem field_variance_extension_from_actual_solution
    (T κ δ C_F C_br C_emb C_T : ℝ)
    (hT : 0 < T) (hκ : 0 < κ) (hδ : 0 < δ) (hCF : 0 ≤ C_F)
    (hCbr : 0 < C_br) (hCemb : 0 < C_emb) (hCT : 0 < C_T)
    (hEmb : ∀ u : Hvarpi1,
      ‖c0 continuous_halfMaxwellian u‖ ^ 2 ≤
        C_emb * (1 + δ⁻¹) *
          (‖j_varpi_to_M u‖ ^ 2 + δ * ‖QL niceW_h (c0 continuous_halfMaxwellian u)‖ ^ 2))
    (F_κ : ℝ → Vec3 → Vec3 → ℝ)
    (hF0_meas : Measurable (Function.uncurry (F_κ 0)))
    (hF0_bd : ∀ x v : Vec3, 0 ≤ F_κ 0 x v ∧ F_κ 0 x v ≤ C_F * halfMaxwellian v)
    (hBracket : ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ h : Vec3 → Vec3 → ℝ,
      Measurable (Function.uncurry h) →
      Integrable (fun p : Vec3 × Vec3 =>
        collisionFreq p.2 * halfMaxwellian p.2 * (projOrthXV h p.1 p.2) ^ 2) phM →
      instantBracket κ (F_κ s) h h ≤
        C_br * C_F ^ 2 * (κ ^ 2)⁻¹ * phaseVNormSq halfMaxwellian (projOrthXV h))
    (S_of_t : ∀ t : ℝ, 0 < t → t ≤ T → RegularAdjointSolver κ t δ C_T)
    {L2Prob : Type} [NormedAddCommGroup L2Prob] [NormedSpace ℝ L2Prob] [CompleteSpace L2Prob]
    (Z_smooth : ℝ → smoothCoreSpanX' δ →ₗ[ℝ] L2Prob)
    (hZ0 : ∀ (u₀ : smoothCoreSpanHvarpi1) (x : smoothCoreSpanX' δ),
      embedHvarpi1ToEnergyAmbient δ u₀.1 = (x : EnergyAmbient) →
      ‖Z_smooth 0 x‖ ^ 2 =
        ∫ p : Vec3 × Vec3,
          F_κ 0 p.1 p.2 * ((c0 continuous_halfMaxwellian u₀.1 : Vec3 × Vec3 → ℝ) p) ^ 2 ∂phM)
    (hZcov : ∀ (t : ℝ) (ht : 0 < t) (htT : t ≤ T)
      (u₀ : smoothCoreSpanHvarpi1) (x : smoothCoreSpanX' δ),
      embedHvarpi1ToEnergyAmbient δ u₀.1 = (x : EnergyAmbient) →
      let S := S_of_t t ht htT
      let hH0 : Hvarpi1 := sh1L continuous_halfMaxwellian (-t / κ) (S.uH u₀.1 0 t)
      let hRep : ℝ → Vec3 → Vec3 → ℝ := fun s y v =>
        (c0 continuous_freq_mul_halfMaxwellian
          (sh1L continuous_freq_mul_halfMaxwellian (-(t - s) / κ) (S.uV u₀.1 0 (t - s))) :
          Vec3 × Vec3 → ℝ) (y, v)
      IntegrableOn (fun s => instantBracket κ (F_κ s) (hRep s) (hRep s)) (Set.Icc (0 : ℝ) t) ∧
      ‖Z_smooth t x‖ ^ 2 =
        (∫ p : Vec3 × Vec3,
          F_κ 0 p.1 p.2 * ((c0 continuous_halfMaxwellian hH0 : Vec3 × Vec3 → ℝ) p) ^ 2 ∂phM) +
        ∫ s in Set.Icc (0 : ℝ) t, instantBracket κ (F_κ s) (hRep s) (hRep s)) :
    let C_δ : ℝ := C_emb * (1 + δ⁻¹)
    let C_var : ℝ := C_F * C_δ * max 1 C_T + (C_br * C_F ^ 2) * δ⁻¹ * C_T
    0 ≤ C_var ∧
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      ∃! Z_ext : EnergySpaceX δ →L[ℝ] L2Prob,
        (∀ x : smoothCoreSpanX' δ, Z_ext x = Z_smooth t x) ∧
        Continuous (fun x : EnergySpaceX δ => ‖Z_ext x‖ ^ 2) ∧
        ∀ x : EnergySpaceX δ, ‖Z_ext x‖ ^ 2 ≤ C_var * ‖x‖ ^ 2 := by
  -- measurability of `F_κ 0` is not needed for the bound
  have _ := hF0_meas
  have hCδ : 0 ≤ C_emb * (1 + δ⁻¹) := by positivity
  refine variance_extension_submodule (A := EnergyAmbient) (L2Prob := L2Prob) (EnergySpaceX δ)
    (smoothCoreSpanX' δ)
    (smoothCore_energy_embed_and_X_complete δ hδ).2.2.1 T δ C_F (C_emb * (1 + δ⁻¹)) C_T
    (C_br * C_F ^ 2) κ hT hδ hCF hCδ hCT (by positivity) hκ Z_smooth fun x =>
      Exists.elim ((embedHvarpi1_maps_smoothCoreSpan_onto_smoothCoreSpanX δ).2 x) fun u₀ hu₀ => ?_
  have hx : ‖embedHvarpi1ToEnergyAmbient δ u₀.1‖ ^ 2 = ‖(x : EnergySpaceX δ)‖ ^ 2 :=
    congrArg (fun z => ‖z‖ ^ 2) hu₀
  refine And.intro ?_ fun t ht => ?_
  · refine ((hZ0 u₀ x hu₀).trans_le (init_integral_le hF0_bd _)).trans
      (le_trans (mul_le_mul_of_nonneg_left ?_ hCF) (mul_assoc C_F _ _).ge)
    exact (hEmb u₀.1).trans_eq (congrArg (fun z => C_emb * (1 + δ⁻¹) * z)
      ((embed_norm_sq hδ.le u₀.1).symm.trans hx))
  · have hZ := hZcov t ht.1 ht.2 u₀ x hu₀
    have hA := actual_homogeneous_backward_bounds κ t δ C_T C_emb hκ ht.1 hδ hCT
      hCemb hEmb (S_of_t t ht.1 ht.2) u₀.1
    have hN := (embedRegularData_zero κ t hδ.le u₀.1 0 rfl).trans hx
    have h2 := hom_initial_le (S_of_t t ht.1 ht.2) u₀.1 0 ht.1 hδ hCemb hEmb
    refine ⟨_, _, _, hZ.2, ?_, ?_, hA.2.2.2.2.trans_eq (congrArg (fun z => C_T * z) hx)⟩
    · refine (init_integral_le hF0_bd _).trans
        (le_trans (mul_le_mul_of_nonneg_left ?_ hCF) (mul_assoc C_F _ _).ge)
      exact h2.trans_eq (congrArg (fun z => C_emb * (1 + δ⁻¹) * (C_T * z)) hN)
    · refine (setIntegral_mono_on hZ.1 (hA.2.2.2.1.const_mul (C_br * C_F ^ 2 * (κ ^ 2)⁻¹))
        measurableSet_Icc fun s hs => ?_).trans_eq (integral_const_mul _ _)
      exact hBracket s ⟨hs.1, hs.2.trans ht.2⟩ _ (hA.2.2.1 s hs).1 (hA.2.2.1 s hs).2.1

end HardSphereFluctuations.Lemma62.SolutionAndVariance
