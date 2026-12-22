-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.AdjointCommon
public import HardSphereFluctuations.Lemma62.AdjointSpaces
public import HardSphereFluctuations.Lemma62.H1
public import HardSphereFluctuations.Lemma62.H2
public import HardSphereFluctuations.Lemma62.H3
public import HardSphereFluctuations.Lemma62.H3_Collision
import HardSphereFluctuations.Lemma62.AdjointOperators_Ops
import HardSphereFluctuations.Lemma62.AdjointOperators_Diff
import HardSphereFluctuations.Lemma62.AdjointOperators_Maps
import HardSphereFluctuations.Lemma62.AdjointOperators_Proj
import HardSphereFluctuations.Lemma62.AdjointOperators_ProjH1
import HardSphereFluctuations.Lemma62.AdjointOperators_Coll
import HardSphereFluctuations.Lemma62.AdjointOperators_Coer
import HardSphereFluctuations.Lemma62.AdjointOperators_PStar
import HardSphereFluctuations.Lemma62.AdjointOperators_Forms
import HardSphereFluctuations.Lemma62.AdjointOperators_Bounds
import HardSphereFluctuations.Lemma62.AdjointOperators_Time
import HardSphereFluctuations.Lemma62.AdjointOperators_Final
import Mathlib.Tactic

@[expose] public section

/-!
The operators of the adjoint problem: product rules on the smooth core, the shears `Φ_τ`, multiplication by `ϖ`,
the projections `P` and `Q`, the transport commutator, and the time-dependent forms `a_ϖ1`, `a_M1`, `a_ϖ0`.
-/

namespace HardSphereFluctuations.Lemma62.Operators

open scoped BigOperators
open MeasureTheory Set HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Spaces

/-! ### 0. Shifts and multiplication by `ϖ` on the smooth core -/

lemma contDiff_halfMaxwellian : ContDiff ℝ 1 halfMaxwellian := by
  have heq : halfMaxwellian = fun v : Vec3 =>
      Real.sqrt ((2 * Real.pi) ^ (-(3 : ℝ) / 2)) * Real.exp (-(normSq3 v) / 4) := by
    funext v
    unfold halfMaxwellian unitMaxwellian
    rw [Real.sqrt_mul (by positivity), ← Real.exp_half]
    congr 2; ring
  rw [heq]
  unfold normSq3 dot3
  fun_prop

/-- Shifted smooth compact test `(Φ_τ f)(x, v) = f(x - (τ/κ)•v, v)`. -/
noncomputable def smoothCoreShift (κ τ : ℝ) (f : SmoothCore) : SmoothCore where
  fn := fun p => f.fn (p.1 - (τ / κ) • p.2, p.2)
  contDiff := f.contDiff.comp (by fun_prop)
  compactSupport := by
    let hEquiv : Homeomorph (Vec3 × Vec3) (Vec3 × Vec3) :=
      { toFun := fun p => (p.1 - (τ / κ) • p.2, p.2)
        invFun := fun p => (p.1 + (τ / κ) • p.2, p.2)
        left_inv := fun p => by simp
        right_inv := fun p => by simp
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    exact f.compactSupport.comp_homeomorph hEquiv

/-- `ϖ`-multiplied smooth compact test `(ϖ f)(x, v) = ϖ(v) f(x, v)`. -/
noncomputable def smoothCoreMulVarpi (f : SmoothCore) : SmoothCore where
  fn := fun p => halfMaxwellian p.2 * f.fn p
  contDiff := (contDiff_halfMaxwellian.comp contDiff_snd).mul f.contDiff
  compactSupport := f.compactSupport.mul_left

/-! ### 1. Differentiation under the integral sign on the smooth core (`∂P = P∂`, product rule for `∂B_g`) -/

/-- On `SmoothCore` the spatial derivative `gradX` commutes with `P` and `Q`. -/
theorem smoothCore_gradX_proj_commute (f : SmoothCore) (j : Fin 3) (x v : Vec3) :
    gradX (projInvariantsXV (fun y u => f.fn (y, u))) j x v =
      projInvariantsXV (gradX (fun y u => f.fn (y, u)) j) x v ∧
    gradX (projOrthXV (fun y u => f.fn (y, u))) j x v =
      projOrthXV (gradX (fun y u => f.fn (y, u)) j) x v := by
  exact ⟨gradX_proj f j x v, gradX_projOrth f j x v⟩

/-- On `SmoothCore`, for a background `g` that is `C¹` in `x` with `(1+|v|)⁴ (|g| + |∇_x g|) ≤ G`,
the spatial derivative `gradX` satisfies the product rule on `adjointPerturbXV g f`. -/
theorem smoothCore_gradX_adjointPerturb_product_rule
    {G : ℝ} (hG : 0 ≤ G) (g : Vec3 → Vec3 → ℝ)
    (hgContDiff : ∀ v : Vec3, ContDiff ℝ 1 (fun x : Vec3 => g x v))
    (hgMeas : Measurable (Function.uncurry g))
    (hgGradMeas : ∀ j : Fin 3, Measurable (Function.uncurry (gradX g j)))
    (hgBound : ∀ x v : Vec3, (1 + norm3 v) ^ 4 * |g x v| ≤ G)
    (hgGradBound : ∀ j : Fin 3, ∀ x v : Vec3, (1 + norm3 v) ^ 4 * |gradX g j x v| ≤ G)
    (f : SmoothCore) (j : Fin 3) (x v : Vec3) :
    gradX (adjointPerturbXV g (fun y u => f.fn (y, u))) j x v =
      adjointPerturbXV (gradX g j) (fun y u => f.fn (y, u)) x v +
      adjointPerturbXV g (gradX (fun y u => f.fn (y, u)) j) x v := by
  exact gradX_adjointPerturb hG g hgContDiff hgMeas hgGradMeas
    (fun x v => abs_le_of_weight4 (hgBound x v)) (fun j x v => abs_le_of_weight4 (hgGradBound j x v))
    f j x v

/-! ### 2. The shear isometries `Φ_τ` and multiplication by `ϖ` -/

/-- The linear isometry `Φ_τ` on `HW W` (`(Φ_τ u)(x, v) = u(x - (τ/κ)•v, v)`). It agrees with
`transportConj κ τ` a.e. and is strongly continuous in `τ` for `κ ≠ 0`. -/
theorem shear_isometry_HW_and_HW1
    (W : Vec3 → ℝ) (hW : Continuous W) (hWpos : ∀ v, 0 < W v) (κ : ℝ) (hκ : κ ≠ 0) :
    ∃ (Φ0 : ℝ → HW W ≃ₗᵢ[ℝ] HW W) (Φ1 : ℝ → HW1 W hW ≃ₗᵢ[ℝ] HW1 W hW),
      (∀ τ : ℝ, ∀ u : HW W,
        ((Φ0 τ u : HW W) : Vec3 × Vec3 → ℝ) =ᵐ[phaseMeasureW W]
          fun p => (u : Vec3 × Vec3 → ℝ) (p.1 - (τ / κ) • p.2, p.2)) ∧
      (∀ τ : ℝ, ∀ f : SmoothCore,
        (Φ1 τ ⟨smoothEmbed W hW f,
          Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨f, rfl⟩)⟩).1 =
          smoothEmbed W hW (smoothCoreShift κ τ f)) ∧
      (∀ u : HW W, Continuous (fun τ : ℝ => Φ0 τ u)) ∧
      (∀ u : HW1 W hW, Continuous (fun τ : ℝ => Φ1 τ u)) := by
  have _hWpos := hWpos
  have _hκ := hκ
  refine ⟨fun τ => shE hW (τ / κ), fun τ => sh1E hW (τ / κ), fun τ u => shL_coe hW (τ / κ) u,
    fun τ f => ambL_shL_smooth hW (τ / κ) f, fun u => ?_, fun u => ?_⟩
  · exact (shL_continuous hW u).comp (continuous_id.div_const κ)
  · exact (sh1L_continuous hW u).comp (continuous_id.div_const κ)

/-- Multiplication by `ϖ(v)` defines continuous linear maps `VM1 →L[ℝ] Vvarpi1` and `HM1 →L[ℝ] Hvarpi1` with
`⟨u, ι_varpi (mulV w)⟩_{H_ϖ^1} = ⟨j_varpi_to_M u, ι_M w⟩_{H_M^1}`. This transfers a
`(V_ϖ^1, H_ϖ^1)` weak solution to a `(V_M^1, H_M^1)` weak solution. -/
theorem mulVarpi_compatibility :
    ∃ (mulV : VM1 →L[ℝ] Vvarpi1) (mulH : HM1 →L[ℝ] Hvarpi1),
      (∀ w : VM1, ι_varpi (mulV w) = mulH (ι_M w)) ∧
      (∀ u : Hvarpi1, ∀ w : VM1,
        inner ℝ u (ι_varpi (mulV w)) = inner ℝ (j_varpi_to_M u) (ι_M w)) ∧
      (∀ f : SmoothCore,
        (mulV ⟨smoothEmbed _ continuous_freq_mul_unitMaxwellian f,
          Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨f, rfl⟩)⟩).1 =
          smoothEmbed _ continuous_freq_mul_halfMaxwellian (smoothCoreMulVarpi f)) := by
  exact ⟨mulV1, mulH1, ι_mulV1, inner_mulV1, fun f => congrArg Subtype.val (mulV1_sE f)⟩

/-! ### 3. The projections `P`, `Q` and the bilinear forms `a_ϖ1`, `a_M1`, `a_ϖ0` -/

/-- The projections `P, Q = I - P` as continuous linear maps on `HM1, VM1, Hvarpi, Vvarpi` (`P_HM1` is
orthogonal in `HM1`), and the bounded commutator `T_v P - P T_v : HM1 →L[ℝ] Hvarpi`. -/
theorem bounded_projections_and_commutator :
    ∃ (P_HM1 Q_HM1 : HM1 →L[ℝ] HM1) (P_VM1 Q_VM1 : VM1 →L[ℝ] VM1)
      (P_Hvarpi Q_Hvarpi : Hvarpi →L[ℝ] Hvarpi) (P_Vvarpi Q_Vvarpi : Vvarpi →L[ℝ] Vvarpi)
      (commOp : HM1 →L[ℝ] Hvarpi) (C_comm C_Q : ℝ),
      0 < C_comm ∧ 0 < C_Q ∧
      (∀ u : HM1, P_HM1 u + Q_HM1 u = u) ∧
      (∀ u : HM1, inner ℝ (P_HM1 u) (Q_HM1 u) = 0) ∧
      (∀ u : HM1, ‖u‖ ^ 2 = ‖P_HM1 u‖ ^ 2 + ‖Q_HM1 u‖ ^ 2) ∧
      (∀ u : VM1, P_VM1 u + Q_VM1 u = u) ∧
      (∀ u : VM1, ι_M (P_VM1 u) = P_HM1 (ι_M u) ∧ ι_M (Q_VM1 u) = Q_HM1 (ι_M u)) ∧
      (∀ u : Hvarpi, P_Hvarpi u + Q_Hvarpi u = u) ∧
      (∀ u : Vvarpi, P_Vvarpi u + Q_Vvarpi u = u) ∧
      (∀ u : Vvarpi, ι0_varpi (P_Vvarpi u) = P_Hvarpi (ι0_varpi u) ∧
        ι0_varpi (Q_Vvarpi u) = Q_Hvarpi (ι0_varpi u)) ∧
      (∀ u : HM1, ‖commOp u‖ ≤ C_comm * ‖u‖) ∧
      (∀ u : Hvarpi, ‖Q_Hvarpi u‖ ≤ C_Q * ‖u‖) ∧
      (∀ u : Vvarpi, ‖Q_Vvarpi u‖ ≤ C_Q * ‖u‖) ∧
      (∀ f : SmoothCore,
        let uHM1 : HM1 := ⟨smoothEmbed unitMaxwellian continuous_unitMaxwellian f,
          Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨f, rfl⟩)⟩
        let uVM1 : VM1 := ⟨smoothEmbed _ continuous_freq_mul_unitMaxwellian f,
          Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨f, rfl⟩)⟩
        (((WithLp.ofLp (Q_HM1 uHM1).1).1 : HW unitMaxwellian) : Vec3 × Vec3 → ℝ)
            =ᵐ[phaseMeasureW unitMaxwellian]
          (fun p => projOrthXV (fun x v => f.fn (x, v)) p.1 p.2) ∧
        (∀ j : Fin 3,
          (((WithLp.ofLp (Q_HM1 uHM1).1).2 j : HW unitMaxwellian) : Vec3 × Vec3 → ℝ)
              =ᵐ[phaseMeasureW unitMaxwellian]
            fun p => projOrthXV (gradX (fun x v => f.fn (x, v)) j) p.1 p.2) ∧
        (((WithLp.ofLp (Q_VM1 uVM1).1).1 : HW (fun v => collisionFreq v * unitMaxwellian v)) :
            Vec3 × Vec3 → ℝ)
            =ᵐ[phaseMeasureW (fun v => collisionFreq v * unitMaxwellian v)]
          (fun p => projOrthXV (fun x v => f.fn (x, v)) p.1 p.2) ∧
        (∀ j : Fin 3,
          (((WithLp.ofLp (Q_VM1 uVM1).1).2 j : HW (fun v => collisionFreq v * unitMaxwellian v)) :
              Vec3 × Vec3 → ℝ)
              =ᵐ[phaseMeasureW (fun v => collisionFreq v * unitMaxwellian v)]
            fun p => projOrthXV (gradX (fun x v => f.fn (x, v)) j) p.1 p.2) ∧
        ((Q_Hvarpi ((f.memLp_phaseMeasureW halfMaxwellian continuous_halfMaxwellian).toLp f.fn) :
            Hvarpi) : Vec3 × Vec3 → ℝ)
            =ᵐ[phaseMeasureW halfMaxwellian]
          (fun p => projOrthXV (fun x v => f.fn (x, v)) p.1 p.2) ∧
        ((Q_Vvarpi ((f.memLp_phaseMeasureW _ continuous_freq_mul_halfMaxwellian).toLp f.fn) :
            Vvarpi) : Vec3 × Vec3 → ℝ)
            =ᵐ[phaseMeasureW (fun v => collisionFreq v * halfMaxwellian v)]
          (fun p => projOrthXV (fun x v => f.fn (x, v)) p.1 p.2) ∧
        ((commOp uHM1 : Hvarpi) : Vec3 × Vec3 → ℝ)
            =ᵐ[phaseMeasureW halfMaxwellian]
          fun p => freeTransport (projInvariantsXV (fun x v => f.fn (x, v))) p.1 p.2 -
            projInvariantsXV (freeTransport (fun x v => f.fn (x, v))) p.1 p.2) := by
  refine ⟨P1L niceW_M, Q1L niceW_M, P1L niceW_freqM, Q1L niceW_freqM, PL niceW_h niceW_h, QL niceW_h,
    PL niceW_freqh niceW_freqh, QL niceW_freqh, commL, ‖commL‖ + 1,
    ‖QL niceW_h‖ + ‖QL niceW_freqh‖ + 1, by positivity, by positivity, P1L_add_Q1L niceW_M,
    inner_P1_Q1, norm_sq_P1_Q1, P1L_add_Q1L niceW_freqM, fun u => ⟨ι_M_P u, ι_M_Q u⟩,
    fun u => by rw [QL_apply, add_sub_cancel], fun u => by rw [QL_apply, add_sub_cancel],
    fun u => ⟨ι0_P u, ι0_Q u⟩, fun u => ?_, fun u => ?_, fun u => ?_, fun f => ?_⟩
  · exact (commL.le_opNorm u).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  · refine ((QL niceW_h).le_opNorm u).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    linarith [norm_nonneg (QL niceW_freqh)]
  · refine ((QL niceW_freqh).le_opNorm u).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    linarith [norm_nonneg (QL niceW_h)]
  · intro uHM1 uVM1
    refine ⟨ae_to_phW _ (Q1L_sE_comp0 niceW_M f), fun j => ae_to_phW _ (Q1L_sE_compG niceW_M f j),
      ae_to_phW _ (Q1L_sE_comp0 niceW_freqM f), fun j => ae_to_phW _ (Q1L_sE_compG niceW_freqM f j),
      ae_to_phW _ ?_, ae_to_phW _ ?_, ae_to_phW _ (commL_sE f)⟩
    · exact QL_coe_of niceW_h (U := fun x v => f.fn (x, v)) (ae_of_phW continuous_halfMaxwellian
        halfMaxwellian_pos (f.memLp_phaseMeasureW halfMaxwellian continuous_halfMaxwellian).coeFn_toLp)
    · exact QL_coe_of niceW_freqh (U := fun x v => f.fn (x, v))
        (ae_of_phW continuous_freq_mul_halfMaxwellian freqh_pos
          (f.memLp_phaseMeasureW _ continuous_freq_mul_halfMaxwellian).coeFn_toLp)

/-- The bilinear forms `a_ϖ1`, `a_M1`, `a_ϖ0` of the translating-frame adjoint operator
`Φ_τ (κ⁻² L - κ⁻¹ B_{g(t - τ)}) Φ_τ⁻¹`. They satisfy the hypotheses `haMeas`, `haBound`, `haGarding` of
`CitedLionsHilbertTriple`, the forms `a_ϖ1` and `a_M1` are compatible under `mulV`, and `a_M1`, `a_ϖ0` have the
coercivity bounds that `H2.two_weight_integral_gronwall_closure` needs. -/
theorem concrete_adjoint_hilbert_triple_forms
    {G : ℝ} (hG : 0 ≤ G) :
    ∃ (κ₀ b_coer C_coer C_p1 C_p3 : ℝ),
      0 < κ₀ ∧ 0 < b_coer ∧ 0 ≤ C_coer ∧ 0 ≤ C_p1 ∧ 0 ≤ C_p3 ∧
      ∀ (κ t : ℝ), 0 < κ → κ ≤ κ₀ → 0 < t →
        ∀ (g : ℝ → Vec3 → Vec3 → ℝ),
          Continuous (fun p : ℝ × Vec3 × Vec3 => g p.1 p.2.1 p.2.2) →
          (∀ s v, ContDiff ℝ 1 (fun x : Vec3 => g s x v)) →
          (∀ j : Fin 3, Continuous (fun p : ℝ × Vec3 × Vec3 => gradX (g p.1) j p.2.1 p.2.2)) →
          (∀ s ∈ Set.Icc (0 : ℝ) t, ∀ x v : Vec3, (1 + norm3 v) ^ 4 * |g s x v| ≤ G) →
          (∀ s ∈ Set.Icc (0 : ℝ) t, ∀ j : Fin 3, ∀ x v : Vec3,
            (1 + norm3 v) ^ 4 * |gradX (g s) j x v| ≤ G) →
          ∃ (a_ϖ1 : ℝ → Vvarpi1 →L[ℝ] Vvarpi1 →L[ℝ] ℝ)
            (a_M1 : ℝ → VM1 →L[ℝ] VM1 →L[ℝ] ℝ)
            (a_ϖ0 : ℝ → Vvarpi →L[ℝ] Vvarpi →L[ℝ] ℝ)
            (M_κ α_κ ω_κ : ℝ),
            0 ≤ M_κ ∧ 0 < α_κ ∧
            -- (1) measurability, boundedness and Gårding inequality on the three Hilbert triples
            (∀ u w : Vvarpi1, Measurable (fun τ => a_ϖ1 τ u w)) ∧
            (∀ τ ∈ Set.Icc (0 : ℝ) t, ∀ u w : Vvarpi1, |a_ϖ1 τ u w| ≤ M_κ * ‖u‖ * ‖w‖) ∧
            (∀ τ ∈ Set.Icc (0 : ℝ) t, ∀ u : Vvarpi1,
              α_κ * ‖u‖ ^ 2 ≤ a_ϖ1 τ u u + ω_κ * ‖ι_varpi u‖ ^ 2) ∧
            (∀ u w : VM1, Measurable (fun τ => a_M1 τ u w)) ∧
            (∀ τ ∈ Set.Icc (0 : ℝ) t, ∀ u w : VM1, |a_M1 τ u w| ≤ M_κ * ‖u‖ * ‖w‖) ∧
            (∀ τ ∈ Set.Icc (0 : ℝ) t, ∀ u : VM1,
              α_κ * ‖u‖ ^ 2 ≤ a_M1 τ u u + ω_κ * ‖ι_M u‖ ^ 2) ∧
            (∀ u w : Vvarpi, Measurable (fun τ => a_ϖ0 τ u w)) ∧
            (∀ τ ∈ Set.Icc (0 : ℝ) t, ∀ u w : Vvarpi, |a_ϖ0 τ u w| ≤ M_κ * ‖u‖ * ‖w‖) ∧
            (∀ τ ∈ Set.Icc (0 : ℝ) t, ∀ u : Vvarpi,
              α_κ * ‖u‖ ^ 2 ≤ a_ϖ0 τ u u + ω_κ * ‖ι0_varpi u‖ ^ 2) ∧
            -- (2) action of `a_ϖ1`, `a_M1` and `a_ϖ0` on the smooth core
            (∀ τ ∈ Set.Icc (0 : ℝ) t, ∀ f₁ f₂ : SmoothCore,
              let u₁ : Vvarpi1 := ⟨smoothEmbed _ continuous_freq_mul_halfMaxwellian f₁,
                Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨f₁, rfl⟩)⟩
              let u₂ : Vvarpi1 := ⟨smoothEmbed _ continuous_freq_mul_halfMaxwellian f₂,
                Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨f₂, rfl⟩)⟩
              let v₁ : VM1 := ⟨smoothEmbed _ continuous_freq_mul_unitMaxwellian f₁,
                Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨f₁, rfl⟩)⟩
              let v₂ : VM1 := ⟨smoothEmbed _ continuous_freq_mul_unitMaxwellian f₂,
                Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨f₂, rfl⟩)⟩
              let q₁ : Vvarpi := (f₁.memLp_phaseMeasureW _ continuous_freq_mul_halfMaxwellian).toLp f₁.fn
              let q₂ : Vvarpi := (f₂.memLp_phaseMeasureW _ continuous_freq_mul_halfMaxwellian).toLp f₂.fn
              let h0 := transportConj κ (-τ) (fun x v => f₁.fn (x, v))
              let k0 := transportConj κ (-τ) (fun x v => f₂.fn (x, v))
              a_ϖ1 τ u₁ u₂ =
                (∫ p : Vec3 × Vec3, halfMaxwellian p.2 *
                  ((κ ^ 2)⁻¹ * linBoltzOpXV h0 p.1 p.2 -
                    κ⁻¹ * adjointPerturbXV (g (t - τ)) h0 p.1 p.2) * k0 p.1 p.2
                  ∂((volume : Measure Vec3).prod (volume : Measure Vec3))) +
                (∑ j : Fin 3, ∫ p : Vec3 × Vec3, halfMaxwellian p.2 *
                  ((κ ^ 2)⁻¹ * linBoltzOpXV (gradX h0 j) p.1 p.2 -
                    κ⁻¹ * (adjointPerturbXV (gradX (g (t - τ)) j) h0 p.1 p.2 +
                      adjointPerturbXV (g (t - τ)) (gradX h0 j) p.1 p.2)) *
                  gradX k0 j p.1 p.2 ∂((volume : Measure Vec3).prod (volume : Measure Vec3))) ∧
              a_M1 τ v₁ v₂ =
                (∫ p : Vec3 × Vec3, unitMaxwellian p.2 *
                  ((κ ^ 2)⁻¹ * linBoltzOpXV h0 p.1 p.2 -
                    κ⁻¹ * adjointPerturbXV (g (t - τ)) h0 p.1 p.2) * k0 p.1 p.2
                  ∂((volume : Measure Vec3).prod (volume : Measure Vec3))) +
                (∑ j : Fin 3, ∫ p : Vec3 × Vec3, unitMaxwellian p.2 *
                  ((κ ^ 2)⁻¹ * linBoltzOpXV (gradX h0 j) p.1 p.2 -
                    κ⁻¹ * (adjointPerturbXV (gradX (g (t - τ)) j) h0 p.1 p.2 +
                      adjointPerturbXV (g (t - τ)) (gradX h0 j) p.1 p.2)) *
                  gradX k0 j p.1 p.2 ∂((volume : Measure Vec3).prod (volume : Measure Vec3))) ∧
              a_ϖ0 τ q₁ q₂ =
                ∫ p : Vec3 × Vec3, halfMaxwellian p.2 *
                  ((κ ^ 2)⁻¹ * linBoltzOpXV h0 p.1 p.2 -
                    κ⁻¹ * projOrthXV (adjointPerturbXV (g (t - τ)) h0) p.1 p.2) * k0 p.1 p.2
                  ∂((volume : Measure Vec3).prod (volume : Measure Vec3))) ∧
            -- (3) compatibility of `a_ϖ1` and `a_M1` under `mulV`
            (∀ mulV : VM1 →L[ℝ] Vvarpi1,
              (∀ f : SmoothCore,
                (mulV ⟨smoothEmbed _ continuous_freq_mul_unitMaxwellian f,
                  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨f, rfl⟩)⟩).1 =
                  smoothEmbed _ continuous_freq_mul_halfMaxwellian (smoothCoreMulVarpi f)) →
              ∀ τ ∈ Set.Icc (0 : ℝ) t, ∀ u : Vvarpi1, ∀ w : VM1,
                a_ϖ1 τ u (mulV w) = a_M1 τ (jV_varpi_to_M u) w) ∧
            -- (4) coercivity of `a_M1` in terms of the norm `‖Q_VM1 (Φ1_VM1 (-τ) u)‖` in the original frame,
            --     because `Φ_τ` does not commute with `Q`
            (∀ (Q_VM1 : VM1 →L[ℝ] VM1) (Φ1_VM1 : ℝ → VM1 ≃ₗᵢ[ℝ] VM1),
              (∀ f : SmoothCore,
                let v : VM1 := ⟨smoothEmbed _ continuous_freq_mul_unitMaxwellian f,
                  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨f, rfl⟩)⟩
                (((WithLp.ofLp (Q_VM1 v).1).1 : HW (fun v => collisionFreq v * unitMaxwellian v)) :
                    Vec3 × Vec3 → ℝ)
                    =ᵐ[phaseMeasureW (fun v => collisionFreq v * unitMaxwellian v)]
                  (fun p => projOrthXV (fun x v => f.fn (x, v)) p.1 p.2) ∧
                (∀ j : Fin 3,
                  (((WithLp.ofLp (Q_VM1 v).1).2 j : HW (fun v => collisionFreq v * unitMaxwellian v)) :
                      Vec3 × Vec3 → ℝ)
                      =ᵐ[phaseMeasureW (fun v => collisionFreq v * unitMaxwellian v)]
                    fun p => projOrthXV (gradX (fun x v => f.fn (x, v)) j) p.1 p.2)) →
              (∀ r : ℝ, ∀ f : SmoothCore,
                (Φ1_VM1 r ⟨smoothEmbed _ continuous_freq_mul_unitMaxwellian f,
                  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨f, rfl⟩)⟩).1 =
                  smoothEmbed _ continuous_freq_mul_unitMaxwellian (smoothCoreShift κ r f)) →
              ∀ τ ∈ Set.Icc (0 : ℝ) t, ∀ u : VM1,
                let qPhys : VM1 := Q_VM1 (Φ1_VM1 (-τ) u)
                (b_coer / κ ^ 2) * ‖qPhys‖ ^ 2 -
                  (C_p1 / (2 * κ)) * (‖qPhys‖ ^ 2 + ‖qPhys‖ * ‖ι_M u‖) ≤ a_M1 τ u u) ∧
            -- (5) coercivity of `a_ϖ0` in `H_ϖ`
            (∀ τ ∈ Set.Icc (0 : ℝ) t, ∀ q : Vvarpi,
              (1 / (2 * κ ^ 2)) * ‖q‖ ^ 2 -
                (C_coer / κ ^ 2) * ‖lpEmbed continuous_freq_mul_halfMaxwellian continuous_unitMaxwellian
                  (fun v => mul_pos (collisionFreq_pos v) (halfMaxwellian_pos v)) unitMaxwellian_pos
                  (inv_nonneg.mpr (Classical.choose_spec collisionFreq_lower_bound).1.le)
                  (fun v => by
                    have hc := Classical.choose_spec collisionFreq_lower_bound
                    have h1 : Classical.choose collisionFreq_lower_bound * unitMaxwellian v ≤
                        collisionFreq v * halfMaxwellian v := by
                      have hM := unitMaxwellian_le_halfMaxwellian v
                      have hf := hc.2 v
                      nlinarith [unitMaxwellian_pos v, hc.1]
                    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc.1.le)
                    rwa [← mul_assoc, inv_mul_cancel₀ hc.1.ne', one_mul] at h2) q‖ ^ 2 -
                (C_p3 / (2 * κ)) * ‖q‖ ^ 2 ≤ a_ϖ0 τ q q) := by
  refine ⟨kap0 G, bM, Ch, 2 * Dd G, 2 * X3 G, kap0_pos hG, bM_pos, Ch_pos.le,
    mul_nonneg zero_le_two (Dd_nn hG), mul_nonneg zero_le_two (X3_nn hG), ?_⟩
  intro κ t hκ hκ0 ht g hgc _ hgjc hgb hgjb
  -- the background clamped to `[0, t]`
  have hG0 : ∀ τ, GB G (g (clampT t (t - τ))) := fun τ =>
    gb_of_continuous hgc _ (hgb _ (clampT_mem ht _))
  have hGj : ∀ τ j, GB G (gradX (g (clampT t (t - τ))) j) := fun τ j =>
    gb_of_continuous (g := fun s => gradX (g s) j) (hgjc j) _ (hgjb _ (clampT_mem ht _) j)
  have hm := measurable_clamped t hgc
  have hmj := fun j => measurable_clamped (g := fun s => gradX (g s) j) t (hgjc j)
  refine ⟨fun τ => aW collW_h κ (hG0 τ) (hGj τ) (-τ / κ),
    fun τ => aW collW_M κ (hG0 τ) (hGj τ) (-τ / κ), fun τ => aP κ (hG0 τ) (-τ / κ), Mk G κ, ak κ, ok G κ,
    (Mk_parts hG hκ).2.2, (ak_parts hκ).1,
    fun u w => meas_form0 collW_h κ hG0 hGj hm hmj u w,
    fun τ _ => aW_bdd collW_h hκ (hG0 τ) (hGj τ) (-τ / κ),
    fun τ _ => aW_h_garding hκ hκ0 (hG0 τ) (hGj τ) (-τ / κ),
    fun u w => meas_form0 collW_M κ hG0 hGj hm hmj u w,
    fun τ _ => aW_bdd collW_M hκ (hG0 τ) (hGj τ) (-τ / κ),
    fun τ _ => aW_M_garding hκ hκ0 (hG0 τ) (hGj τ) (-τ / κ),
    fun u w => meas_form2 κ hG0 hm u w, fun τ _ => aP_bdd hκ (hG0 τ) (-τ / κ),
    fun τ _ => aP_garding hκ hκ0 (hG0 τ) (-τ / κ), ?_, ?_, ?_, ?_⟩
  · -- (2) action on the smooth core
    intro τ hτ f₁ f₂ u₁ u₂ v₁ v₂ q₁ q₂ h0 k0
    have hgeq : g (t - τ) = g (clampT t (t - τ)) := by rw [clampT_eq hτ]
    rw [hgeq]
    exact ⟨aW_core collW_h κ τ (hG0 τ) (hGj τ) f₁ f₂ rfl rfl,
      aW_core collW_M κ τ (hG0 τ) (hGj τ) f₁ f₂ rfl rfl, aP_core κ τ (hG0 τ) f₁ f₂ rfl rfl⟩
  · -- (3) compatibility under multiplication by `ϖ`
    intro mulV hmulV τ _ u w
    have e : mulV = mulV1 := hw1_clm_ext _ _ fun f =>
      Subtype.ext ((hmulV f).trans (congrArg Subtype.val (mulV1_sE f)).symm)
    rw [e]
    exact aW_compat κ (hG0 τ) (hGj τ) (-τ / κ) u w
  · -- (4) `Q`-coercivity of `a_M1`
    intro Q_VM1 Φ1_VM1 hQ hΦ τ _ u qPhys
    have eQ : Q_VM1 = Q1L niceW_freqM := Q_unique Q_VM1 hQ
    have eΦ : Φ1_VM1 (-τ) u = sh1L continuous_freq_mul_unitMaxwellian (-τ / κ) u := by
      have h : ((Φ1_VM1 (-τ)).toContinuousLinearEquiv : VM1 →L[ℝ] VM1) =
          sh1L continuous_freq_mul_unitMaxwellian (-τ / κ) := hw1_clm_ext _ _ fun f =>
        Subtype.ext ((hΦ (-τ) f).trans
          (congrArg Subtype.val (sh1L_sE continuous_freq_mul_unitMaxwellian (-τ / κ) f)).symm)
      exact congrArg (fun T => T u) h
    have eq : qPhys = Q1L niceW_freqM (sh1L continuous_freq_mul_unitMaxwellian (-τ / κ) u) := by
      change Q_VM1 (Φ1_VM1 (-τ) u) = _
      rw [eQ, eΦ]
    have h := aW_M_lower hκ (hG0 τ) (hGj τ) (-τ / κ) u
    rw [← eq] at h
    refine le_trans (le_of_eq ?_) h
    unfold Dd
    field_simp
  · -- (5) coercivity of `a_ϖ0`
    intro τ _ q
    have hc := Classical.choose_spec collisionFreq_lower_bound
    have hle : ∀ v, unitMaxwellian v ≤ (Classical.choose collisionFreq_lower_bound)⁻¹ *
        (collisionFreq v * halfMaxwellian v) := fun v => by
      have h1 := mul_le_mul (hc.2 v) (unitMaxwellian_le_halfMaxwellian v) (unitMaxwellian_pos v).le
        (collisionFreq_pos v).le
      rw [inv_mul_eq_div, le_div_iff₀ hc.1]
      linarith
    have h := aP_lower hκ (hG0 τ) (-τ / κ) (inv_nonneg.mpr hc.1.le) hle q
    have e : ∀ x l X : ℝ, 1 / (2 * κ ^ 2) * x ^ 2 - Ch / κ ^ 2 * l ^ 2 - 2 * X / (2 * κ) * x ^ 2 =
        (κ ^ 2)⁻¹ * (1 / 2 * x ^ 2 - Ch * l ^ 2) - κ⁻¹ * (X * x ^ 2) := fun x l X => by field_simp
    exact (le_of_eq (e _ _ (X3 G))).trans h

end HardSphereFluctuations.Lemma62.Operators
