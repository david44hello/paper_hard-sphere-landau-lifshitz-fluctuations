-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.MovingTests
public import HardSphereFluctuations.Lemma62.FormToWeak.ZeroOrder
public import HardSphereFluctuations.Lemma62.FormToWeak.Transport
import Mathlib.Tactic

@[expose] public section

/-!
# Curve solutions are energy solutions

The function of a curve solution satisfies the distributional equation. Only the equation in `H_M^1` is
needed: a test `(1 - Δₓ) k` of the zero-order form is a test `k` of the Sobolev form.
-/

namespace HardSphereFluctuations.Lemma62.FunctionSolutions

open scoped BigOperators ENNReal
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Spaces
open HardSphereFluctuations.Lemma62.Operators HardSphereFluctuations.Lemma62.EnergySpaces
open HardSphereFluctuations.Lemma62.SolutionAndVariance

namespace FormToWeakAux

/-! ### The second component in `X` -/

/-- The embedding of `H_ϖ` into `H_M`. -/
noncomputable def jhM : Hvarpi →L[ℝ] HW unitMaxwellian :=
  lpEmbed continuous_halfMaxwellian continuous_unitMaxwellian halfMaxwellian_pos unitMaxwellian_pos
    zero_le_one fun v => by simpa using unitMaxwellian_le_halfMaxwellian v

lemma jhM_coe (q : Hvarpi) : (jhM q : Vec3 × Vec3 → ℝ) =ᵐ[phM] q :=
  lpEmbed_coe continuous_halfMaxwellian continuous_unitMaxwellian halfMaxwellian_pos
    unitMaxwellian_pos _ _ q

/-- The defect of the relation `q = √δ Q u` in `H_M`. -/
noncomputable def graphDefect (δ : ℝ) : EnergyAmbient →L[ℝ] HW unitMaxwellian :=
  (jhM.comp (ContinuousLinearMap.snd ℝ HM1 Hvarpi) -
    Real.sqrt δ • ((QL niceW_M).comp (c0 continuous_unitMaxwellian)).comp
      (ContinuousLinearMap.fst ℝ HM1 Hvarpi)).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ HM1 Hvarpi : EnergyAmbient →L[ℝ] HM1 × Hvarpi)

lemma graphDefect_apply (δ : ℝ) (x : EnergyAmbient) :
    graphDefect δ x = jhM (WithLp.ofLp x).2 -
      Real.sqrt δ • QL niceW_M (c0 continuous_unitMaxwellian (WithLp.ofLp x).1) := rfl

/-- The class of `√δ Q u`. -/
lemma coe_smul_QL {δ : ℝ} {a : HW unitMaxwellian} {U : Vec3 → Vec3 → ℝ}
    (ha : (a : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => U p.1 p.2) :
    ((Real.sqrt δ • QL niceW_M a : HW unitMaxwellian) : Vec3 × Vec3 → ℝ) =ᵐ[phM]
      fun p => Real.sqrt δ * projOrthXV U p.1 p.2 := by
  filter_upwards [ae_of_phW continuous_unitMaxwellian unitMaxwellian_pos
    (Lp.coeFn_smul (Real.sqrt δ) (QL niceW_M a)), QL_coe_of niceW_M ha] with p h1 h2
  rw [h1, Pi.smul_apply, h2, smul_eq_mul]

lemma graphDefect_core (δ : ℝ) (f : SmoothCore) : graphDefect δ (smoothEmbedX δ f) = 0 := by
  rw [graphDefect_apply, sub_eq_zero]
  refine HW_ext ((jhM_coe _).trans ?_)
  have h1 := ae_of_phW continuous_halfMaxwellian halfMaxwellian_pos (smoothEmbedX_components δ f).2
  have h2 : (WithLp.ofLp (smoothEmbedX δ f)).1 = sE unitMaxwellian continuous_unitMaxwellian f := rfl
  rw [h2]
  exact EventuallyEq.trans h1 (coe_smul_QL (U := fun x v => f.fn (x, v))
    (c0_sE continuous_unitMaxwellian unitMaxwellian_pos f)).symm

lemma graphDefect_eq_zero {δ : ℝ} {x : EnergyAmbient} (hx : x ∈ EnergySpaceX δ) :
    graphDefect δ x = 0 := by
  have hle : EnergySpaceX δ ≤ (graphDefect δ).ker := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) (graphDefect δ).isClosed_ker
    rintro _ ⟨f, rfl⟩
    exact graphDefect_core δ f
  exact hle hx

/-! ### Reversal of time -/

lemma integral_reverse_Icc (t s₁ s₂ : ℝ) (K : ℝ → ℝ) :
    ∫ r in Set.Icc (t - s₂) (t - s₁), K (t - r) = ∫ s in Set.Icc s₁ s₂, K s := by
  have h := (Measure.measurePreserving_sub_left (volume : Measure ℝ) t).restrict_preimage
    (measurableSet_Icc (a := s₁) (b := s₂))
  rw [Set.preimage_const_sub_Icc] at h
  exact h.integral_comp (MeasurableEquiv.subLeft t).measurableEmbedding K

/-! ### The weak equation at a fixed time -/

/-- The collision form on the class of `M⁻¹ φ` is the collision integral against `φ`. -/
lemma colF_eq {G κ : ℝ} (hκ : κ ≠ 0) {g₀ F₀ h φ : Vec3 → Vec3 → ℝ} (hg : GB G g₀)
    (hF : ∀ x v, F₀ x v = unitMaxwellian v + κ * halfMaxwellian v * g₀ x v) {u : HW unitMaxwellian}
    {q w : VW unitMaxwellian} (hu : (u : Vec3 × Vec3 → ℝ) =ᵐ[phM] Function.uncurry h)
    (hq : (q : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => projOrthXV h p.1 p.2)
    (hw : (w : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => (unitMaxwellian p.2)⁻¹ * φ p.1 p.2) :
    colF κ hg q w =
      -((κ ^ 2)⁻¹ * ∫ p : Vec3 × Vec3, adjointCollision F₀ h p.1 p.2 * φ p.1 p.2 ∂phM) := by
  have h1 := (collision_pairing collW_M hg hF (ψ := fun x v => (unitMaxwellian v)⁻¹ * φ x v)
    u hu q w hq hw).2
  have h2 : ∫ p : Vec3 × Vec3, unitMaxwellian p.2 * adjointCollision F₀ h p.1 p.2 *
      ((unitMaxwellian p.2)⁻¹ * φ p.1 p.2) ∂phM =
      ∫ p : Vec3 × Vec3, adjointCollision F₀ h p.1 p.2 * φ p.1 p.2 ∂phM :=
    integral_congr_ae (ae_of_all _ fun p => (mul_assoc _ _ _).trans (cancelM p.2 _ _))
  rw [← h2, h1, colF_apply]
  field_simp
  ring

end FormToWeakAux

open FormToWeakAux

/-- In `X` the second component is `√δ Q` of the first. -/
theorem energySpaceX_snd {δ : ℝ} {u : HM1} {q : Hvarpi}
    (hX : (WithLp.toLp 2 (u, q) : EnergyAmbient) ∈ EnergySpaceX δ) :
    (q : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => Real.sqrt δ * projOrthXV
      (fun x v => (c0 continuous_unitMaxwellian u : Vec3 × Vec3 → ℝ) (x, v)) p.1 p.2 := by
  have h := graphDefect_eq_zero hX
  rw [graphDefect_apply, sub_eq_zero] at h
  have h1 : jhM q = Real.sqrt δ • QL niceW_M (c0 continuous_unitMaxwellian u) := h
  refine (jhM_coe q).symm.trans ?_
  rw [h1]
  exact coe_smul_QL (ae_of_all _ fun _ => rfl)

/-- A curve in `X` with its dissipation is given by one measurable function of `(s, x, v)`. -/
theorem exists_function_of_curve {t δ : ℝ} {hM : ℝ → HM1} {hq : ℝ → Hvarpi} {dM : ℝ → VM1}
    {dq : ℝ → Vvarpi} (hc : ContinuousOn hM (Set.Icc (0 : ℝ) t))
    (hX : ∀ τ ∈ Set.Icc (0 : ℝ) t, (WithLp.toLp 2 (hM τ, hq τ) : EnergyAmbient) ∈ EnergySpaceX δ)
    (hgM : ∀ᵐ r ∂(timeVol t), ι_M (dM r) = Q1L niceW_M (hM r))
    (hgq : ∀ᵐ r ∂(timeVol t), ι0_varpi (dq r) = hq r) :
    ∃ h : ℝ → Vec3 → Vec3 → ℝ, IsMeasurableOn t h ∧ RepresentsCurve t δ h hM hq dM dq := by
  have hmaps : MapsTo (fun s : ℝ => t - s) (Set.Icc (0 : ℝ) t) (Set.Icc (0 : ℝ) t) := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hcr : ContinuousOn (fun s : ℝ => t - s) (Set.Icc (0 : ℝ) t) := by fun_prop
  obtain ⟨h, hm, hh⟩ := exists_measurable_rep continuous_unitMaxwellian unitMaxwellian_pos
    (u := fun s => c0 continuous_unitMaxwellian (hM (t - s)))
    ((c0 continuous_unitMaxwellian).continuous.comp_continuousOn (hc.comp hcr hmaps))
  have repM : ∀ τ ∈ Set.Icc (0 : ℝ) t,
      (c0 continuous_unitMaxwellian (hM τ) : Vec3 × Vec3 → ℝ) =ᵐ[phM] Function.uncurry (h (t - τ)) := by
    intro τ hτ
    have h1 := hh (t - τ) (hmaps hτ)
    simp only [sub_sub_cancel] at h1
    exact h1
  have repq : ∀ τ ∈ Set.Icc (0 : ℝ) t,
      (hq τ : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => Real.sqrt δ * projOrthXV (h (t - τ)) p.1 p.2 :=
    fun τ hτ => (energySpaceX_snd (hX τ hτ)).trans
      ((projOrthXV_congr (h := fun x v => (c0 continuous_unitMaxwellian (hM τ) : Vec3 × Vec3 → ℝ) (x, v))
        (repM τ hτ)).mono fun p hp => congrArg (Real.sqrt δ * ·) hp)
  refine ⟨h, hm, repM, repq, ?_, ?_⟩
  · filter_upwards [hgM, ae_restrict_mem measurableSet_Icc] with r hr hmem
    have h1 : c0 continuous_unitMaxwellian (Q1L niceW_M (hM r)) =
        QL niceW_M (c0 continuous_unitMaxwellian (hM r)) := Q1L_comp0 niceW_M (hM r)
    have h2 := ι_M_comp0 (dM r)
    rw [hr] at h2
    refine EventuallyEq.trans h2.symm ?_
    change (c0 continuous_unitMaxwellian (Q1L niceW_M (hM r)) : Vec3 × Vec3 → ℝ) =ᵐ[phM] _
    rw [h1]
    exact QL_coe_of niceW_M (repM r hmem)
  · filter_upwards [hgq, ae_restrict_mem measurableSet_Icc] with r hr hmem
    have h2 := ι0_coe (dq r)
    rw [hr] at h2
    exact h2.symm.trans (repq r hmem)

namespace FormToWeakAux

/-- The value of the curve on the free flight of `M⁻¹ φ` is the integral of its function against `φ`. -/
lemma lhsF_flight {κ τ : ℝ} {hM : ℝ → HM1} {h₀ φ : Vec3 → Vec3 → ℝ} {w : VW unitMaxwellian}
    (hrep : (c0 continuous_unitMaxwellian (hM τ) : Vec3 × Vec3 → ℝ) =ᵐ[phM] Function.uncurry h₀)
    (hw : (w : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => (unitMaxwellian p.2)⁻¹ * φ p.1 p.2) :
    lhsF κ hM τ (shL continuous_freq_mul_unitMaxwellian (τ / κ) w) =
      ∫ p : Vec3 × Vec3, h₀ p.1 p.2 * φ p.1 p.2 ∂phM := by
  rw [lhsF_apply, jVM_sh, QProjection.shL_inner, shL_neg_cancel]
  exact (inner_jVM_eq hrep hw).2

/-- The right side on the free flight is the right side in the frame at rest. -/
lemma rhsF_flight {G κ : ℝ} {γ : ℝ → Vec3 → Vec3 → ℝ} (hg : ∀ r, GB G (γ r)) (dM : ℝ → VM1)
    (P : ℝ → HM1) (S : ℝ → VMDual1) (r : ℝ) (w : VW unitMaxwellian) :
    rhsF κ hg dM P S r (shL continuous_freq_mul_unitMaxwellian (r / κ) w) =
      srcF κ (c0 continuous_unitMaxwellian (P r)) (c0 continuous_unitMaxwellian_div_freq (S r)) w -
        colF κ (hg r) (c0 continuous_freq_mul_unitMaxwellian (dM r)) w := by
  rw [rhsF_apply, neg_div, shL_neg_cancel]

/-- The class of `M⁻¹ φ` in `V_M`. -/
noncomputable def testV {φ : Vec3 → Vec3 → ℝ} (hφ : IsTestFunction φ) : VW unitMaxwellian :=
  c0 continuous_freq_mul_unitMaxwellian (sE _ continuous_freq_mul_unitMaxwellian (divCore hφ))

lemma testV_coe {φ : Vec3 → Vec3 → ℝ} (hφ : IsTestFunction φ) :
    (testV hφ : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => (unitMaxwellian p.2)⁻¹ * φ p.1 p.2 :=
  c0_sE continuous_freq_mul_unitMaxwellian freqM_pos (divCore hφ)

/-- The class of `M⁻¹ (v · ∇ₓ φ)` in `V_M`. -/
noncomputable def testT {φ : Vec3 → Vec3 → ℝ} (hφ : IsTestFunction φ) : VW unitMaxwellian :=
  trL continuous_freq_mul_unitMaxwellian (divCore hφ)

lemma testT_coe {φ : Vec3 → Vec3 → ℝ} (hφ : IsTestFunction φ) :
    (testT hφ : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => (unitMaxwellian p.2)⁻¹ * freeTransport φ p.1 p.2 :=
  (trL_coe continuous_freq_mul_unitMaxwellian freqM_pos (divCore hφ)).trans
    (ae_of_all _ fun p => transport_divCore hφ p.1 p.2)

/-- The integrand of the weak equation at one time, in terms of the functionals on `V_M`. -/
lemma integrand_eq {G κ r : ℝ} (hκ : κ ≠ 0) {γ : ℝ → Vec3 → Vec3 → ℝ} (hg : ∀ r, GB G (γ r))
    {F₀ h₀ R₀ φ : Vec3 → Vec3 → ℝ} (hφ : IsTestFunction φ) {hM : ℝ → HM1} {dM : ℝ → VM1}
    {P : ℝ → HM1} {S : ℝ → VMDual1}
    (hF : ∀ x v, F₀ x v = unitMaxwellian v + κ * halfMaxwellian v * γ r x v)
    (hu : (c0 continuous_unitMaxwellian (hM r) : Vec3 × Vec3 → ℝ) =ᵐ[phM] Function.uncurry h₀)
    (hq : (c0 continuous_freq_mul_unitMaxwellian (dM r) : Vec3 × Vec3 → ℝ) =ᵐ[phM]
      fun p => projOrthXV h₀ p.1 p.2)
    (hP : (c0 continuous_unitMaxwellian (P r) : Vec3 × Vec3 → ℝ) =ᵐ[phM]
      fun p => projInvariantsXV R₀ p.1 p.2)
    (hS : (c0 continuous_unitMaxwellian_div_freq (S r) : Vec3 × Vec3 → ℝ) =ᵐ[phM]
      fun p => κ * projOrthXV R₀ p.1 p.2) :
    rhsF κ hg dM P S r (shL continuous_freq_mul_unitMaxwellian (r / κ) (testV hφ)) +
        lhsF κ hM r (-(κ⁻¹ • shL continuous_freq_mul_unitMaxwellian (r / κ) (testT hφ))) =
      -(κ⁻¹ * (∫ p : Vec3 × Vec3, h₀ p.1 p.2 * freeTransport φ p.1 p.2 ∂phM) -
        (κ ^ 2)⁻¹ * (∫ p : Vec3 × Vec3, adjointCollision F₀ h₀ p.1 p.2 * φ p.1 p.2 ∂phM) -
        ∫ p : Vec3 × Vec3, R₀ p.1 p.2 * φ p.1 p.2 ∂phM) := by
  rw [rhsF_flight, (lhsF κ hM r).map_neg, (lhsF κ hM r).map_smul, lhsF_flight hu (testT_coe hφ),
    srcF_eq hκ hP hS (testV_coe hφ), colF_eq hκ (hg r) hF hu hq (testV_coe hφ), smul_eq_mul]
  ring

end FormToWeakAux

/-- The function of a curve solution satisfies the weak equation for static test functions. -/
theorem weak_of_curve {T G C_F κ t δ : ℝ} (hκ : 0 < κ) (ht : 0 < t) (htT : t ≤ T)
    {F g : ℝ → Vec3 → Vec3 → ℝ} (hBG : Assembly.IsTheorem41Background T G C_F κ F g)
    {hG0 : ∀ τ, GB G (g (clampT t (t - τ)))} {hGj : ∀ τ j, GB G (gradX (g (clampT t (t - τ))) j)}
    {d : AdjointDataSpace κ t δ} {f : Vec3 → Vec3 → ℝ} {R h : ℝ → Vec3 → Vec3 → ℝ}
    {hM : ℝ → HM1} {hq : ℝ → Hvarpi} {dM : ℝ → VM1} {dq : ℝ → Vvarpi}
    (hR : IsMeasurableOn t R) (hh : IsMeasurableOn t h) (hd : RepresentsData f R d)
    (hS : IsCurveSolution hG0 hGj d hM hq dM dq) (hr : RepresentsCurve t δ h hM hq dM dq)
    {φ : Vec3 → Vec3 → ℝ} (hφ : IsTestFunction φ) {s₁ s₂ : ℝ} (h1 : 0 ≤ s₁) (h12 : s₁ ≤ s₂)
    (h2 : s₂ ≤ t) :
    (∫ p : Vec3 × Vec3, h s₂ p.1 p.2 * φ p.1 p.2 ∂phaseVol) -
        ∫ p : Vec3 × Vec3, h s₁ p.1 p.2 * φ p.1 p.2 ∂phaseVol =
      ∫ s in Set.Icc s₁ s₂,
        (κ⁻¹ * (∫ p : Vec3 × Vec3, h s p.1 p.2 * freeTransport φ p.1 p.2 ∂phaseVol) -
          (κ ^ 2)⁻¹ * (∫ p : Vec3 × Vec3, adjointCollision (F s) (h s) p.1 p.2 * φ p.1 p.2 ∂phaseVol) -
          ∫ p : Vec3 × Vec3, R s p.1 p.2 * φ p.1 p.2 ∂phaseVol) := by
  have hκ0 := hκ.ne'
  have a1 : 0 ≤ t - s₂ := by linarith
  have a2 : t - s₁ ≤ t := by linarith
  have hsub : Set.Icc (t - s₂) (t - s₁) ⊆ Set.Icc (0 : ℝ) t := Set.Icc_subset_Icc a1 a2
  have hμ : volume.restrict (Set.Icc (t - s₂) (t - s₁)) ≤ timeVol t := Measure.restrict_mono hsub le_rfl
  have hm := measurable_clamped t hBG.2.2.2.1
  have hP := Lp.memLp (dataPR d)
  have hQ := Lp.memLp (dataQM d)
  have hV := continuous_freq_mul_unitMaxwellian
  have key := (weak_product_rule (V := VW unitMaxwellian) (a := t - s₂) (b := t - s₁) (by linarith)
    (u := lhsF κ hM) (l := rhsF κ hG0 dM (dataPR d) (dataQM d))
    (lhsF_continuousOn (hS.contM.mono hsub))
    (fun w => ((intOn_rhsF hκ hG0 hm hS.memM hP hQ w).mono_set hsub).aestronglyMeasurable)
    ((rhsB_integrable hS.memM hP hQ).mono_set hsub)
    (ae_of_all _ fun r => rhsF_norm_le hκ hG0 dM _ _ r)
    (fun w τ₁ τ₂ b1 b12 b2 => zero_order_equation hκ hG0 hGj
      (fun r => hBG.2.2.2.2.1 (clampT t (t - r))) hm hS.memM hP hQ (a1.trans b1) (b2.trans a2)
      (fun w => hS.weakM w τ₁ τ₂ (a1.trans b1) b12 (b2.trans a2)) w)
    (w := fun r => shL hV (r / κ) (testV hφ)) (w' := fun r => -(κ⁻¹ • shL hV (r / κ) (testT hφ)))
    (fun r _ => (flight_hasDerivAt hV freqM_pos (divCore hφ) κ r).hasDerivWithinAt)
    (flight_deriv_continuous hV (divCore hφ) κ).continuousOn).2
  have e1 := hr.repM (t - s₁) ⟨by linarith, a2⟩
  have e2 := hr.repM (t - s₂) ⟨a1, by linarith⟩
  rw [sub_sub_cancel] at e1 e2
  rw [lhsF_flight e1 (testV_coe hφ), lhsF_flight e2 (testV_coe hφ)] at key
  rw [← neg_sub, key, ← integral_neg, ← integral_reverse_Icc t s₁ s₂]
  refine integral_congr_ae ?_
  filter_upwards [ae_mono hμ hr.repdM, ae_mono hμ hd.sourceP, ae_mono hμ hd.sourceM,
    ae_restrict_mem measurableSet_Icc] with r c1 c2 c3 hmem
  have hr0 := hsub hmem
  have hF : ∀ x v, F (t - r) x v =
      unitMaxwellian v + κ * halfMaxwellian v * g (clampT t (t - r)) x v := fun x v => by
    rw [clampT_eq hr0]
    exact hBG.1 (t - r) ⟨by linarith [hr0.2], by linarith [hr0.1]⟩ x v
  rw [integrand_eq hκ0 hG0 hφ hF (hr.repM r hr0) c1 c2 c3, neg_neg]

end HardSphereFluctuations.Lemma62.FunctionSolutions
