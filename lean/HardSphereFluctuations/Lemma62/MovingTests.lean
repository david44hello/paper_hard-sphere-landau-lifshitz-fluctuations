-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.CurveSolutions
public import HardSphereFluctuations.Lemma62.WeakGradient
public import HardSphereFluctuations.Lemma62.DataRepresentation
public import HardSphereFluctuations.Lemma62.MovingTests.ProductRule
public import HardSphereFluctuations.Lemma62.MovingTests.Functional
public import HardSphereFluctuations.Lemma62.MovingTests.Collision
public import HardSphereFluctuations.Lemma62.MovingTests.TestSpace
public import HardSphereFluctuations.Lemma62.MovingTests.TestCurves
public import HardSphereFluctuations.Lemma62.MovingTests.SolutionCurves

@[expose] public section

/-!
# Weak equations with tests that move in time, and the collision term as a bounded form
-/

namespace HardSphereFluctuations.Lemma62.FunctionSolutions

open scoped BigOperators ENNReal
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Spaces
open HardSphereFluctuations.Lemma62.Operators

/-- Product rule for a weak equation and a continuously differentiable curve of tests. -/
theorem weak_product_rule {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {a b : ℝ} (hab : a ≤ b)
    {u l : ℝ → StrongDual ℝ V} {m : ℝ → ℝ} (hu : ContinuousOn u (Set.Icc a b))
    (hl : ∀ w : V, AEStronglyMeasurable (fun r => l r w) (volume.restrict (Set.Icc a b)))
    (hm : IntegrableOn m (Set.Icc a b)) (hlm : ∀ᵐ r ∂(volume.restrict (Set.Icc a b)), ‖l r‖ ≤ m r)
    (hweak : ∀ w : V, ∀ s₁ s₂ : ℝ, a ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ b →
      u s₂ w - u s₁ w = ∫ r in Set.Icc s₁ s₂, l r w)
    {w w' : ℝ → V} (hw : ∀ r ∈ Set.Icc a b, HasDerivWithinAt w (w' r) (Set.Icc a b) r)
    (hw' : ContinuousOn w' (Set.Icc a b)) :
    IntegrableOn (fun r => l r (w r) + u r (w' r)) (Set.Icc a b) ∧
      u b (w b) - u a (w a) = ∫ r in Set.Icc a b, (l r (w r) + u r (w' r)) :=
  MovingTestsAux.product_rule_pair (ContinuousLinearMap.id ℝ V) hab hu hl hm hlm
    (fun r hr => (hw r hr).continuousWithinAt) hw hw' fun s _ => hweak (w s)

set_option linter.unusedVariables false in
/-- The collision operator sees only `Q h`, and its pairing in `L²(W dx dv)` is a combination of the
bounded forms of `B_g` and `L`. -/
theorem collision_pairing {W : Vec3 → ℝ} (hW : CollW W) {G κ : ℝ} {g₀ F₀ : Vec3 → Vec3 → ℝ}
    (hg : GB G g₀) (hF : ∀ x v, F₀ x v = unitMaxwellian v + κ * halfMaxwellian v * g₀ x v)
    {h ψ : Vec3 → Vec3 → ℝ} (u : HW unitMaxwellian)
    (hu : (u : Vec3 × Vec3 → ℝ) =ᵐ[phM] Function.uncurry h) (q w : VW W)
    (hq : (q : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => projOrthXV h p.1 p.2)
    (hw : (w : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => ψ p.1 p.2) :
    Integrable (fun p : Vec3 × Vec3 => W p.2 * adjointCollision F₀ h p.1 p.2 * ψ p.1 p.2) phM ∧
      ∫ p : Vec3 × Vec3, W p.2 * adjointCollision F₀ h p.1 p.2 * ψ p.1 p.2 ∂phM =
        κ * pF hW hg q w - lF hW q w := by
  have h1 := MovingTestsAux.pairing_split hW hg hF (Q := projOrthXV h) (ψ := ψ) hq hw
  simp only [MovingTestsAux.adjointCollision_projOrth] at h1
  exact h1

namespace MovingTestsAux

/-- The functional of the weak equation in terms of the functions. -/
lemma lFun_eval {κ s ρ D : ℝ} {F R h : ℝ → Vec3 → Vec3 → ℝ}
    {TM : HW testW →L[ℝ] HW unitMaxwellian}
    (hTM : ∀ (a : HW unitMaxwellian) (ψ : HW testW) (A k : Vec3 × Vec3 → ℝ),
      (a : Vec3 × Vec3 → ℝ) =ᵐ[phM] A → (ψ : Vec3 × Vec3 → ℝ) =ᵐ[phM] k →
      Integrable (fun p => A p * k p) phM ∧ inner ℝ a (TM ψ) = ∫ p, A p * k p ∂phM)
    {TR : HW testW →L[ℝ] HW (fun v => unitMaxwellian v / collisionFreq v)}
    (hTR : ∀ (a : HW (fun v => unitMaxwellian v / collisionFreq v)) (ψ : HW testW)
      (A k : Vec3 × Vec3 → ℝ), (a : Vec3 × Vec3 → ℝ) =ᵐ[phM] A → (ψ : Vec3 × Vec3 → ℝ) =ᵐ[phM] k →
      Integrable (fun p => A p * k p) phM ∧ inner ℝ a (TR ψ) = ∫ p, A p * k p ∂phM)
    {TV : HW testW →L[ℝ] VW unitMaxwellian}
    (hTV : ∀ (ψ : HW testW) (k : Vec3 × Vec3 → ℝ), (ψ : Vec3 × Vec3 → ℝ) =ᵐ[phM] k →
      (TV ψ : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => (unitMaxwellian p.2)⁻¹ * k p)
    {b : VW unitMaxwellian →L[ℝ] VW unitMaxwellian →L[ℝ] ℝ}
    {q : VW unitMaxwellian} {a p : HW unitMaxwellian}
    {r : HW (fun v => unitMaxwellian v / collisionFreq v)}
    (hb : ∀ (ψ : Vec3 → Vec3 → ℝ) (w : VW unitMaxwellian),
      (w : Vec3 × Vec3 → ℝ) =ᵐ[phM] (fun p => ψ p.1 p.2) →
      ∫ p : Vec3 × Vec3, unitMaxwellian p.2 * adjointCollision (F s) (h s) p.1 p.2 * ψ p.1 p.2 ∂phM =
        b q w)
    (ha : (a : Vec3 × Vec3 → ℝ) =ᵐ[phM] Function.uncurry (h s))
    (hp : (p : Vec3 × Vec3 → ℝ) =ᵐ[phM] Function.uncurry (projInvariantsXV (R s)))
    (hr : (r : Vec3 × Vec3 → ℝ) =ᵐ[phM] Function.uncurry (projOrthXV (R s)))
    {k θ : Vec3 × Vec3 → ℝ} (hk : IsDecaying ρ D k) (hθ : IsDecaying ρ D θ) :
    lFun TM TV TR κ b a q p r (cls k, cls θ) =
      κ⁻¹ * (∫ p : Vec3 × Vec3, h s p.1 p.2 * θ p ∂phM) -
        (κ ^ 2)⁻¹ * (∫ p : Vec3 × Vec3, adjointCollision (F s) (h s) p.1 p.2 * k p ∂phM) -
        ∫ p : Vec3 × Vec3, R s p.1 p.2 * k p ∂phM := by
  obtain ⟨-, j1⟩ := hTM a (cls θ) _ θ ha (cls_coe hθ)
  obtain ⟨i2, j2⟩ := hTM p (cls k) _ k hp (cls_coe hk)
  obtain ⟨i3, j3⟩ := hTR r (cls k) _ k hr (cls_coe hk)
  have j4 := hb (fun x v => (unitMaxwellian v)⁻¹ * k (x, v)) (TV (cls k)) (hTV _ k (cls_coe hk))
  have e1 : ∫ p : Vec3 × Vec3, unitMaxwellian p.2 * adjointCollision (F s) (h s) p.1 p.2 *
      ((unitMaxwellian p.2)⁻¹ * k (p.1, p.2)) ∂phM =
      ∫ p : Vec3 × Vec3, adjointCollision (F s) (h s) p.1 p.2 * k p ∂phM := by
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    have hM := mul_inv_cancel₀ (unitMaxwellian_pos p.2).ne'
    change unitMaxwellian p.2 * adjointCollision (F s) (h s) p.1 p.2 *
      ((unitMaxwellian p.2)⁻¹ * k p) = adjointCollision (F s) (h s) p.1 p.2 * k p
    linear_combination (adjointCollision (F s) (h s) p.1 p.2 * k p) * hM
  have e2 : (∫ p, Function.uncurry (projInvariantsXV (R s)) p * k p ∂phM) +
      ∫ p, Function.uncurry (projOrthXV (R s)) p * k p ∂phM =
      ∫ p : Vec3 × Vec3, R s p.1 p.2 * k p ∂phM := by
    rw [← integral_add i2 i3]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    change projInvariants (R s p.1) p.2 * k p +
      (R s p.1 p.2 - projInvariants (R s p.1) p.2) * k p = R s p.1 p.2 * k p
    ring
  rw [lFun_apply, j1, j2, j3, e2, ← j4, e1]
  rfl

end MovingTestsAux

set_option linter.unusedVariables false in
open MovingTestsAux in
/-- The weak equation of an energy solution with a test function that moves in time. The test is `C¹`,
has bounded support in `x` and decays faster than `ϖ` in `v`. -/
theorem weak_moving_test {T G C_F κ t δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ) (htT : t ≤ T)
    {F g : ℝ → Vec3 → Vec3 → ℝ} (hBG : Assembly.IsTheorem41Background T G C_F κ F g)
    {f : Vec3 → Vec3 → ℝ} {R h : ℝ → Vec3 → Vec3 → ℝ} (hR : IsMeasurableOn t R)
    (hcost : adjointSourceCost κ t R < ⊤) (hh : IsEnergySolution κ t δ F f R h)
    {φ : ℝ → Vec3 → Vec3 → ℝ} (hφ : ContDiff ℝ 1 fun q : ℝ × Vec3 × Vec3 => φ q.1 q.2.1 q.2.2)
    (hsupp : ∃ ρ : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) t, ∀ x v, ρ < ‖x‖ → φ s x v = 0)
    (hdec : ∃ C : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) t, ∀ x v,
      |φ s x v| ≤ C * Real.exp (-(normSq3 v) / 3) ∧
      |deriv (fun r => φ r x v) s| ≤ C * Real.exp (-(normSq3 v) / 3) ∧
      ∀ j, |gradX (φ s) j x v| ≤ C * Real.exp (-(normSq3 v) / 3)) :
    ∀ s₁ s₂ : ℝ, 0 ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ t →
      (∫ p : Vec3 × Vec3, h s₂ p.1 p.2 * φ s₂ p.1 p.2 ∂phM) -
          ∫ p : Vec3 × Vec3, h s₁ p.1 p.2 * φ s₁ p.1 p.2 ∂phM =
        ∫ s in Set.Icc s₁ s₂,
          ((∫ p : Vec3 × Vec3, h s p.1 p.2 * deriv (fun r => φ r p.1 p.2) s ∂phM) +
            κ⁻¹ * (∫ p : Vec3 × Vec3, h s p.1 p.2 * freeTransport (φ s) p.1 p.2 ∂phM) -
            (κ ^ 2)⁻¹ * (∫ p : Vec3 × Vec3,
              adjointCollision (F s) (h s) p.1 p.2 * φ s p.1 p.2 ∂phM) -
            ∫ p : Vec3 × Vec3, R s p.1 p.2 * φ s p.1 p.2 ∂phM) := by
  intro s₁ s₂ h1 h12 h2
  have ht : 0 ≤ t := h1.trans (h12.trans h2)
  rcases ht.eq_or_lt with ht0 | ht0
  · obtain rfl : s₂ = s₁ := le_antisymm (h2.trans (ht0.symm.le.trans h1)) h12
    rw [sub_self, Set.Icc_self, integral_singleton, measureReal_def, Real.volume_singleton,
      ENNReal.toReal_zero, zero_smul]
  obtain ⟨ρ, hρ⟩ := hsupp
  obtain ⟨C, hC⟩ := hdec
  obtain ⟨D, hD⟩ := exists_decay ht0 hφ hρ hC
  obtain ⟨u, huc, hu⟩ := exists_solution_curve hh
  obtain ⟨q, hqm, hq⟩ := exists_dissipation_curve hh
  obtain ⟨p, r, hpm, hrm, hp, hr⟩ := exists_source_curves hκ hR hcost
  obtain ⟨b, K, hK, hbK, hbm, hb⟩ := exists_collision_form ht htT hBG
  obtain ⟨TM, hTM⟩ := exists_pairing_M
  obtain ⟨TR, hTR⟩ := exists_pairing_dual
  obtain ⟨TV, hTV⟩ := exists_div_M
  set L : ℝ → StrongDual ℝ (HW testW × HW testW) := fun s =>
    lFun TM TV TR κ (b s) (u s) (q s) (p s) (r s) with hL
  have evalU : ∀ s ∈ Set.Icc (0 : ℝ) t, ∀ k : Vec3 × Vec3 → ℝ, IsDecaying ρ D k →
      uFun TM (u s) (cls k) = ∫ p : Vec3 × Vec3, h s p.1 p.2 * k p ∂phM := fun s hs k hk =>
    (hTM (u s) (cls k) _ k (hu s hs) (cls_coe hk)).2
  have evalL : ∀ᵐ s ∂(timeVol t), ∀ k θ : Vec3 × Vec3 → ℝ, IsDecaying ρ D k → IsDecaying ρ D θ →
      L s (cls k, cls θ) = κ⁻¹ * (∫ p : Vec3 × Vec3, h s p.1 p.2 * θ p ∂phM) -
        (κ ^ 2)⁻¹ * (∫ p : Vec3 × Vec3, adjointCollision (F s) (h s) p.1 p.2 * k p ∂phM) -
        ∫ p : Vec3 × Vec3, R s p.1 p.2 * k p ∂phM := by
    filter_upwards [hq, hp, hr, ae_restrict_mem measurableSet_Icc] with s e1 e2 e3 hs k θ hk hθ
    exact lFun_eval hTM hTR hTV (fun ψ w hw => hb s hs (h s) ψ (q s) w e1 hw) (hu s hs) e2 e3 hk hθ
  have hum : MemLp u 2 (timeVol t) := by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn huc
    exact MemLp.of_bound (huc.aestronglyMeasurable measurableSet_Icc) B
      ((ae_restrict_mem measurableSet_Icc).mono hB)
  have hLm : ∀ w, AEStronglyMeasurable (fun s => L s w) (timeVol t) :=
    lFun_meas TM TV TR (fun x y => (hbm x y).aestronglyMeasurable) hum.aestronglyMeasurable
      hqm.aestronglyMeasurable hpm.aestronglyMeasurable hrm.aestronglyMeasurable
  have hmi : IntegrableOn (lBound TM TV TR κ K u p q r) (Set.Icc 0 t) :=
    lBound_integrable TM TV TR hum hqm hpm hrm
  have hLb : ∀ s, ‖L s‖ ≤ lBound TM TV TR κ K u p q r s := fun s =>
    lFun_norm_le TM TV TR hK (hbK s) (u s) (q s) (p s) (r s)
  have hstat : ∀ s ∈ Set.Icc (0 : ℝ) t, ∀ σ₁ σ₂ : ℝ, 0 ≤ σ₁ → σ₁ ≤ σ₂ → σ₂ ≤ t →
      uFun TM (u σ₂) (cls fun p => φ s p.1 p.2) - uFun TM (u σ₁) (cls fun p => φ s p.1 p.2) =
        ∫ r in Set.Icc σ₁ σ₂,
          L r (cls fun p => φ s p.1 p.2, cls fun p => freeTransport (φ s) p.1 p.2) := by
    intro s hs σ₁ σ₂ g1 g2 g3
    have hsub : Set.Icc σ₁ σ₂ ⊆ Set.Icc 0 t := Set.Icc_subset_Icc g1 g3
    have hcd : ContDiff ℝ 1 (Function.uncurry (φ s)) :=
      hφ.comp (contDiff_const.prodMk (contDiff_fst.prodMk contDiff_snd) :
        ContDiff ℝ 1 fun p : Vec3 × Vec3 => (s, p.1, p.2))
    obtain ⟨d1, -, d3⟩ := hD s hs
    refine static_limit (ContinuousLinearMap.fst ℝ (HW testW) (HW testW))
      (w := fun n => (cls fun p => cut n p.2 * φ s p.1 p.2,
        cls fun p => cut n p.2 * freeTransport (φ s) p.1 p.2))
      (fun w => (hLm w).mono_set hsub) (hmi.mono_set hsub) (ae_of_all _ hLb)
      ((cut_tendsto_cls d1).prodMk_nhds (cut_tendsto_cls d3)) fun n => ?_
    have hw := hh.weak _ (cut_isTestFunction hcd (hρ s hs) n) σ₁ σ₂ g1 g2 g3
    simp only [cut_transport hcd n] at hw
    change uFun TM (u σ₂) (cls fun p => cut n p.2 * φ s p.1 p.2) -
      uFun TM (u σ₁) (cls fun p => cut n p.2 * φ s p.1 p.2) = _
    rw [evalU σ₂ ⟨g1.trans g2, g3⟩ _ (d1.cut n), evalU σ₁ ⟨g1, g2.trans g3⟩ _ (d1.cut n), hw]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub evalL] with r hr
    exact (hr _ _ (d1.cut n) (d3.cut n)).symm
  have hsub : Set.Icc s₁ s₂ ⊆ Set.Icc 0 t := Set.Icc_subset_Icc h1 h2
  have hcurve : ∀ p : Vec3 × Vec3, Continuous fun s : ℝ => (s, p.1, p.2) := fun p => by fun_prop
  have hfin := (product_rule_pair (ContinuousLinearMap.fst ℝ (HW testW) (HW testW)) h12
    (u := fun s => uFun TM (u s)) (l := L)
    (w := fun s => (cls fun p => φ s p.1 p.2, cls fun p => freeTransport (φ s) p.1 p.2))
    (w' := fun s => cls fun p => deriv (fun r => φ r p.1 p.2) s)
    (uFun_continuousOn TM (huc.mono hsub)) (fun w => (hLm w).mono_set hsub) (hmi.mono_set hsub)
    (ae_of_all _ hLb)
    ((cls_continuousOn (fun s hs => (hD s (hsub hs)).1)
        fun p => (hφ.continuous.comp (hcurve p)).continuousOn).prodMk
      (cls_continuousOn (fun s hs => (hD s (hsub hs)).2.2)
        fun p => ((continuous_transport hφ).comp (hcurve p)).continuousOn))
    (fun s hs => cls_hasDerivWithinAt (fun s hs => (hD s (hsub hs)).1)
      (fun s hs => (hD s (hsub hs)).2.1)
      (fun p s _ => (hasDerivAt_time hφ s p.1 p.2).differentiableAt.hasDerivAt.hasDerivWithinAt) hs)
    (cls_continuousOn (fun s hs => (hD s (hsub hs)).2.1)
      fun p => ((continuous_time_deriv hφ).comp (hcurve p)).continuousOn)
    (fun s hs σ₁ σ₂ g1 g2 g3 => hstat s (hsub hs) σ₁ σ₂ (h1.trans g1) g2 (g3.trans h2))).2
  have m1 : s₁ ∈ Set.Icc 0 t := hsub ⟨le_rfl, h12⟩
  have m2 : s₂ ∈ Set.Icc 0 t := hsub ⟨h12, le_rfl⟩
  rw [← evalU s₂ m2 _ (hD s₂ m2).1, ← evalU s₁ m1 _ (hD s₁ m1).1]
  refine hfin.trans (integral_congr_ae ?_)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub evalL,
    ae_restrict_mem measurableSet_Icc] with s hs hsm
  obtain ⟨d1, d2, d3⟩ := hD s (hsub hsm)
  change L s (cls fun p => φ s p.1 p.2, cls fun p => freeTransport (φ s) p.1 p.2) +
    uFun TM (u s) (cls fun p => deriv (fun r => φ r p.1 p.2) s) = _
  rw [hs _ _ d1 d3, evalU s (hsub hsm) _ d2]
  ring

end HardSphereFluctuations.Lemma62.FunctionSolutions
