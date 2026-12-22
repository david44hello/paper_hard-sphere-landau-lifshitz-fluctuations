-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.AdjointCommon
public import HardSphereFluctuations.Lemma62.AdjointSpaces
public import HardSphereFluctuations.Lemma62.AdjointLionsTools
public import HardSphereFluctuations.Lemma62.H1
public import HardSphereFluctuations.Lemma62.H2
public import HardSphereFluctuations.Lemma62.H3
public import HardSphereFluctuations.Lemma62.H4
public import HardSphereFluctuations.Lemma62.AdjointOperators
public import HardSphereFluctuations.Lemma62.AdjointOperators_Final
public import HardSphereFluctuations.Lemma62.AdjointMildSeries
public import HardSphereFluctuations.Lemma62.AdjointEnergySpaces
public import HardSphereFluctuations.Lemma62.AdjointQProjection
public import HardSphereFluctuations.Lemma62.AdjointCompletedTools
public import HardSphereFluctuations.Lemma62.AdjointCompletedWeak
public import HardSphereFluctuations.Lemma62.AdjointSolutionAndVariance
public import HardSphereFluctuations.Lemma62.AdjointEnergyAssembly_Part2
import Mathlib.Tactic

@[expose] public section

/-!
The solver for regular data `(u₀, R)`, built from the unique weak solutions of Lions' theorem, and the uniqueness
of solutions of the `M` and `q` equations in the energy class. Lions' theorem is the hypothesis `LionsTripleInput`.
-/

namespace HardSphereFluctuations.Lemma62.Assembly

open scoped BigOperators
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Spaces
open HardSphereFluctuations.Lemma62.LionsTools HardSphereFluctuations.Lemma62.Operators
open HardSphereFluctuations.Lemma62.MildSeries HardSphereFluctuations.Lemma62.EnergySpaces
open HardSphereFluctuations.Lemma62.QProjection HardSphereFluctuations.Lemma62.CompletedTools
open HardSphereFluctuations.Lemma62.SolutionAndVariance

/-! ### 1. Composition with continuous linear maps, and linearity -/

lemma comp_memLp_apply' {α E F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {f : α → E} {p : ENNReal} (hf : MemLp f p μ) :
    MemLp (fun r => L (f r)) p μ :=
  L.comp_memLp' hf

noncomputable def bcfPostComp {K X Y : Type*} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : X →L[ℝ] Y) :
    BoundedContinuousFunction K X →L[ℝ] BoundedContinuousFunction K Y :=
  LinearMap.mkContinuous
    { toFun := fun f => BoundedContinuousFunction.mkOfCompact
        ⟨fun k => L (f k), L.continuous.comp f.continuous⟩
      map_add' := fun f g => BoundedContinuousFunction.ext fun k => L.map_add (f k) (g k)
      map_smul' := fun c f => BoundedContinuousFunction.ext fun k => L.map_smul c (f k) }
    ‖L‖ fun f => (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg L) (norm_nonneg f))).mpr
      fun k => (L.le_opNorm (f k)).trans
        (mul_le_mul_of_nonneg_left (BoundedContinuousFunction.norm_coe_le_norm f k) (norm_nonneg L))

lemma bcfPostComp_apply {K X Y : Type*} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : X →L[ℝ] Y) (f : BoundedContinuousFunction K X) (k : K) :
    bcfPostComp L f k = L (f k) := rfl

private lemma dense_submodule_in_closure {E : Type*} [TopologicalSpace E] [AddCommMonoid E]
    [Module ℝ E] [ContinuousAdd E] [ContinuousConstSMul ℝ E] (S : Submodule ℝ E) :
    Dense ((S.comap S.topologicalClosure.subtype : Submodule ℝ S.topologicalClosure) :
      Set S.topologicalClosure) := by
  rw [dense_iff_inter_open]
  intro U hU hUne
  obtain ⟨⟨x, hx⟩, hxU⟩ := hUne
  rw [isOpen_induced_iff] at hU
  obtain ⟨V, hV, rfl⟩ := hU
  have hxcl : x ∈ closure (S : Set E) := hx
  rw [mem_closure_iff] at hxcl
  obtain ⟨y, hyV, hyS⟩ := hxcl V hV hxU
  exact ⟨⟨y, Submodule.le_topologicalClosure S hyS⟩, hyV, hyS⟩

lemma dense_regularData_in_adjointDataSpace (κ t δ : ℝ) :
    Dense (((RegularDataSpan κ t δ).comap (AdjointDataSpace κ t δ).subtype :
      Submodule ℝ (AdjointDataSpace κ t δ)) : Set (AdjointDataSpace κ t δ)) :=
  dense_submodule_in_closure (RegularDataSpan κ t δ)

private lemma f1_add_ae (κ t : ℝ) (R₁ R₂ : Lp Hvarpi1 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    (w : Vvarpi1) :
    ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) t)),
      f_ϖ1_of_R κ (R₁ + R₂ : Lp Hvarpi1 2 (volume.restrict (Set.Icc (0 : ℝ) t))) r w =
        f_ϖ1_of_R κ R₁ r w + f_ϖ1_of_R κ R₂ r w := by
  filter_upwards [Lp.coeFn_add R₁ R₂] with r hr
  exact (congrArg (fun x : Hvarpi1 =>
      inner ℝ (sh1L continuous_halfMaxwellian (r / κ) x) (ι_varpi w)) hr).trans
    (by
      rw [Pi.add_apply, (sh1L continuous_halfMaxwellian (r / κ)).map_add, inner_add_left]
      rfl)

private lemma f1_smul_ae (κ t c : ℝ) (R : Lp Hvarpi1 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    (w : Vvarpi1) :
    ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) t)),
      f_ϖ1_of_R κ (c • R : Lp Hvarpi1 2 (volume.restrict (Set.Icc (0 : ℝ) t))) r w =
        c * f_ϖ1_of_R κ R r w := by
  filter_upwards [Lp.coeFn_smul c R] with r hr
  exact (congrArg (fun x : Hvarpi1 =>
      inner ℝ (sh1L continuous_halfMaxwellian (r / κ) x) (ι_varpi w)) hr).trans
    (by
      rw [Pi.smul_apply, (sh1L continuous_halfMaxwellian (r / κ)).map_smul]
      exact real_inner_smul_left (sh1L continuous_halfMaxwellian (r / κ) ((R : ℝ → Hvarpi1) r)) (ι_varpi w) c)

lemma integrableOn_form_w {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {t M : ℝ} {a : ℝ → V →L[ℝ] V →L[ℝ] ℝ}
    (haMeas : ∀ u w : V, Measurable (fun r => a r u w))
    (haBd : ∀ r ∈ Set.Icc (0 : ℝ) t, ∀ u w : V, |a r u w| ≤ M * ‖u‖ * ‖w‖)
    {u : ℝ → V} (hu : MemLp u 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    (w : V) {τ₁ τ₂ : ℝ} (hsub : Set.Icc τ₁ τ₂ ⊆ Set.Icc (0 : ℝ) t) :
    IntegrableOn (fun r => a r (u r) w) (Set.Icc τ₁ τ₂) volume := by
  have hSM : AEStronglyMeasurable (fun r => a r (u r) w)
      (volume.restrict (Set.Icc τ₁ τ₂)) := by
    let g := hu.aestronglyMeasurable.mk u
    have hgSM : StronglyMeasurable g := hu.aestronglyMeasurable.stronglyMeasurable_mk
    have hgAE := ae_restrict_of_ae_restrict_of_subset hsub hu.aestronglyMeasurable.ae_eq_mk
    let sn := hgSM.approx
    have hMeas_sn : ∀ n : ℕ, Measurable (fun r => a r (sn n r) w) := fun n => by
      have hEq : (fun r => a r (sn n r) w) =
          fun r => ∑ y ∈ (sn n).range, Set.indicator (sn n ⁻¹' {y}) (fun r => a r y w) r := by
        funext r
        rw [Finset.sum_eq_single (sn n r)]
        · simp [Set.indicator]
        · intro y _ hy; simp [Set.indicator, Ne.symm hy]
        · intro hnot; exact absurd (SimpleFunc.mem_range_self _ _) hnot
      rw [hEq]
      exact Finset.measurable_sum _ fun y _ =>
        (haMeas y w).indicator ((sn n).measurableSet_fiber y)
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hMeas_sn n).aestronglyMeasurable) ?_
    filter_upwards [hgAE] with r hr
    rw [hr]
    have hcont : Continuous (fun v : V => a r v w) :=
      (a r).continuous₂.comp (continuous_id.prodMk continuous_const)
    exact hcont.continuousAt.tendsto.comp (hgSM.tendsto_approx r)
  have hL1 : IntegrableOn (fun r => ‖u r‖) (Set.Icc τ₁ τ₂) volume :=
    IntegrableOn.mono_set (hu.norm.integrable one_le_two) hsub
  refine (hL1.const_mul (M * ‖w‖)).mono' hSM ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
  rw [Real.norm_eq_abs]
  calc |a r (u r) w| ≤ M * ‖u r‖ * ‖w‖ := haBd r (hsub hr) (u r) w
    _ = M * ‖w‖ * ‖u r‖ := by ring

private lemma integrableOn_dual_w {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {t : ℝ} {f : ℝ → StrongDual ℝ V}
    (hf : MemLp f 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    (w : V) {τ₁ τ₂ : ℝ} (hsub : Set.Icc τ₁ τ₂ ⊆ Set.Icc (0 : ℝ) t) :
    IntegrableOn (fun r => f r w) (Set.Icc τ₁ τ₂) volume := by
  have hSM : AEStronglyMeasurable (fun r => f r w) (volume.restrict (Set.Icc τ₁ τ₂)) := by
    have h1 := hf.aestronglyMeasurable.mono_measure (Measure.restrict_mono hsub le_rfl)
    exact (ContinuousLinearMap.apply ℝ ℝ w).continuous.comp_aestronglyMeasurable h1
  have hL1 : IntegrableOn (fun r => ‖f r‖) (Set.Icc τ₁ τ₂) volume :=
    IntegrableOn.mono_set (hf.norm.integrable one_le_two) hsub
  refine (hL1.const_mul ‖w‖).mono' hSM (ae_of_all _ fun r => ?_)
  rw [Real.norm_eq_abs, mul_comm]
  exact (f r).le_opNorm w

private lemma integrableOn_f1_w {κ t : ℝ} (R : Lp Hvarpi1 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    (w : Vvarpi1) {τ₁ τ₂ : ℝ} (hsub : Set.Icc τ₁ τ₂ ⊆ Set.Icc (0 : ℝ) t) :
    IntegrableOn (fun r => f_ϖ1_of_R κ R r w) (Set.Icc τ₁ τ₂) volume := by
  have h1 : IntegrableOn (fun r =>
      (@innerSL ℝ ↥Hvarpi1 _ _ _ (ι_varpi w))
        (sh1L continuous_halfMaxwellian (r / κ) ((R : ℝ → Hvarpi1) r)))
      (Set.Icc τ₁ τ₂) volume := by
    have hsh : MemLp (fun r => sh1L continuous_halfMaxwellian (r / κ) ((R : ℝ → Hvarpi1) r)) 2
        (volume.restrict (Set.Icc (0 : ℝ) t)) := by
      have hf := Lp.memLp R
      have hSM : AEStronglyMeasurable (fun r => sh1L continuous_halfMaxwellian (r / κ) ((R : ℝ → Hvarpi1) r))
          (volume.restrict (Set.Icc (0 : ℝ) t)) := by
        let g := hf.aestronglyMeasurable.mk R
        have hgSM : StronglyMeasurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk
        have hgAE := hf.aestronglyMeasurable.ae_eq_mk
        let sn := hgSM.approx
        have hMeas_sn : ∀ n : ℕ, StronglyMeasurable (fun r => sh1L continuous_halfMaxwellian (r / κ) (sn n r)) := fun n => by
          have hEq : (fun r => sh1L continuous_halfMaxwellian (r / κ) (sn n r)) =
              fun r => ∑ y ∈ (sn n).range,
                Set.indicator (sn n ⁻¹' {y}) (fun r => sh1L continuous_halfMaxwellian (r / κ) y) r := by
            funext r
            rw [Finset.sum_eq_single (sn n r)]
            · simp [Set.indicator]
            · intro y _ hy; simp [Set.indicator, Ne.symm hy]
            · intro hnot; exact absurd (SimpleFunc.mem_range_self _ _) hnot
          rw [hEq]
          refine Finset.stronglyMeasurable_fun_sum _ fun y _ => ?_
          have : SecondCountableTopologyEither ℝ Hvarpi1 := ⟨Or.inl inferInstance⟩
          exact ((sh1L_continuous continuous_halfMaxwellian y).comp (continuous_id.div_const κ)).stronglyMeasurable.indicator
            ((sn n).measurableSet_fiber y)
        refine aestronglyMeasurable_of_tendsto_ae atTop
          (fun n => (hMeas_sn n).aestronglyMeasurable) ?_
        filter_upwards [hgAE] with r hr
        rw [hr]
        exact (sh1L continuous_halfMaxwellian (r / κ)).continuous.continuousAt.tendsto.comp (hgSM.tendsto_approx r)
      refine hf.norm.mono' hSM (ae_of_all _ fun r => ?_)
      rw [sh1L_norm]
    exact IntegrableOn.mono_set
      ((comp_memLp_apply' (@innerSL ℝ ↥Hvarpi1 _ _ _ (ι_varpi w)) hsh).integrable one_le_two) hsub
  refine h1.congr_fun (fun r _ => ?_) measurableSet_Icc
  change inner ℝ (ι_varpi w) (sh1L continuous_halfMaxwellian (r / κ) ((R : ℝ → Hvarpi1) r)) =
    inner ℝ (sh1L continuous_halfMaxwellian (r / κ) ((R : ℝ → Hvarpi1) r)) (ι_varpi w)
  exact real_inner_comm _ _

/-! ### 2. The solver for regular data and its three weak equations -/

private lemma clm_bilin_add_left {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) (u₁ u₂ w : V) :
    B (u₁ + u₂) w = B u₁ w + B u₂ w := by
  rw [B.map_add, add_apply]

private lemma clm_bilin_smul_left {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) (c : ℝ) (u w : V) :
    B (c • u) w = c * B u w := by
  rw [B.map_smul, smul_apply, smul_eq_mul]

private lemma regular_solver_add_uniq
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ι : V → H) (hι_add : ∀ x y : V, ι (x + y) = ι x + ι y)
    {t : ℝ} (a : ℝ → V → V → ℝ)
    (ha_add : ∀ r u₁ u₂ w, a r (u₁ + u₂) w = a r u₁ w + a r u₂ w)
    (hIntA : ∀ (u : ℝ → V), MemLp u 2 (volume.restrict (Set.Icc (0 : ℝ) t)) →
      ∀ w : V, ∀ τ₁ τ₂ : ℝ, Set.Icc τ₁ τ₂ ⊆ Set.Icc (0 : ℝ) t →
        IntegrableOn (fun r => a r (u r) w) (Set.Icc τ₁ τ₂) volume)
    (f₁ f₂ f₁₂ : ℝ → V → ℝ)
    (hIntF₁ : ∀ w : V, ∀ τ₁ τ₂ : ℝ, Set.Icc τ₁ τ₂ ⊆ Set.Icc (0 : ℝ) t →
      IntegrableOn (fun r => f₁ r w) (Set.Icc τ₁ τ₂) volume)
    (hIntF₂ : ∀ w : V, ∀ τ₁ τ₂ : ℝ, Set.Icc τ₁ τ₂ ⊆ Set.Icc (0 : ℝ) t →
      IntegrableOn (fun r => f₂ r w) (Set.Icc τ₁ τ₂) volume)
    (hFadd : ∀ w : V, ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) t)), f₁₂ r w = f₁ r w + f₂ r w)
    (u₁ u₂ : H) (uH₁ uH₂ uH₁₂ : ℝ → H) (uV₁ uV₂ : ℝ → V)
    (hMem₁ : MemLp uV₁ 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    (hMem₂ : MemLp uV₂ 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    (hCont₁ : ContinuousOn uH₁ (Set.Icc (0 : ℝ) t))
    (hCont₂ : ContinuousOn uH₂ (Set.Icc (0 : ℝ) t))
    (hZ₁ : uH₁ 0 = u₁) (hZ₂ : uH₂ 0 = u₂)
    (hC₁ : ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) t)), ι (uV₁ r) = uH₁ r)
    (hC₂ : ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) t)), ι (uV₂ r) = uH₂ r)
    (hW₁ : ∀ w : V, ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
      inner ℝ (uH₁ τ₂) (ι w) - inner ℝ (uH₁ τ₁) (ι w) +
        ∫ r in Set.Icc τ₁ τ₂, a r (uV₁ r) w = ∫ r in Set.Icc τ₁ τ₂, f₁ r w)
    (hW₂ : ∀ w : V, ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
      inner ℝ (uH₂ τ₂) (ι w) - inner ℝ (uH₂ τ₁) (ι w) +
        ∫ r in Set.Icc τ₁ τ₂, a r (uV₂ r) w = ∫ r in Set.Icc τ₁ τ₂, f₂ r w)
    (hUniq : ∀ (uH' : ℝ → H) (uV' : ℝ → V),
      MemLp uV' 2 (volume.restrict (Set.Icc (0 : ℝ) t)) →
      ContinuousOn uH' (Set.Icc (0 : ℝ) t) →
      uH' 0 = u₁ + u₂ →
      (∀ᵐ τ ∂(volume.restrict (Set.Icc (0 : ℝ) t)), ι (uV' τ) = uH' τ) →
      (∀ w : V, ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
        inner ℝ (uH' τ₂) (ι w) - inner ℝ (uH' τ₁) (ι w) +
          ∫ r in Set.Icc τ₁ τ₂, a r (uV' r) w = ∫ r in Set.Icc τ₁ τ₂, f₁₂ r w) →
      ∀ τ ∈ Set.Icc (0 : ℝ) t, uH' τ = uH₁₂ τ) :
    ∀ τ ∈ Set.Icc (0 : ℝ) t, uH₁₂ τ = uH₁ τ + uH₂ τ := by
  intro τ hτ
  refine (hUniq (fun r => uH₁ r + uH₂ r) (fun r => uV₁ r + uV₂ r)
    (hMem₁.add hMem₂) (hCont₁.add hCont₂) (congrArg₂ (· + ·) hZ₁ hZ₂)
    (by filter_upwards [hC₁, hC₂] with r h1 h2; rw [hι_add, h1, h2])
    (fun w τ₁ τ₂ h1 h12 h2 => by
      have hsub : Set.Icc τ₁ τ₂ ⊆ Set.Icc (0 : ℝ) t := Set.Icc_subset_Icc h1 h2
      have hA1 := hIntA uV₁ hMem₁ w τ₁ τ₂ hsub
      have hA2 := hIntA uV₂ hMem₂ w τ₁ τ₂ hsub
      have hF1 := hIntF₁ w τ₁ τ₂ hsub
      have hF2 := hIntF₂ w τ₁ τ₂ hsub
      have hAeq : (∫ r in Set.Icc τ₁ τ₂, a r (uV₁ r + uV₂ r) w) =
          (∫ r in Set.Icc τ₁ τ₂, a r (uV₁ r) w) + (∫ r in Set.Icc τ₁ τ₂, a r (uV₂ r) w) :=
        (congrArg (fun F : ℝ → ℝ => ∫ r in Set.Icc τ₁ τ₂, F r)
          (funext fun r => ha_add r (uV₁ r) (uV₂ r) w)).trans (integral_add hA1 hA2)
      have hFeq : (∫ r in Set.Icc τ₁ τ₂, f₁₂ r w) =
          (∫ r in Set.Icc τ₁ τ₂, f₁ r w) + (∫ r in Set.Icc τ₁ τ₂, f₂ r w) :=
        (integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub (hFadd w))).trans (integral_add hF1 hF2)
      have e1 := hW₁ w τ₁ τ₂ h1 h12 h2
      have e2 := hW₂ w τ₁ τ₂ h1 h12 h2
      rw [inner_add_left, inner_add_left, hAeq, hFeq]
      linarith) τ hτ).symm

private lemma regular_solver_smul_uniq
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ι : V → H) (hι_smul : ∀ (c : ℝ) (x : V), ι (c • x) = c • ι x)
    {t : ℝ} (a : ℝ → V → V → ℝ)
    (ha_smul : ∀ r (c : ℝ) u w, a r (c • u) w = c * a r u w)
    (c : ℝ) (f fc : ℝ → V → ℝ)
    (hFsmul : ∀ w : V, ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) t)), fc r w = c * f r w)
    (u₀ : H) (uH uHc : ℝ → H) (uV : ℝ → V)
    (hMem : MemLp uV 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    (hCont : ContinuousOn uH (Set.Icc (0 : ℝ) t))
    (hZ : uH 0 = u₀)
    (hC : ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) t)), ι (uV r) = uH r)
    (hW : ∀ w : V, ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
      inner ℝ (uH τ₂) (ι w) - inner ℝ (uH τ₁) (ι w) +
        ∫ r in Set.Icc τ₁ τ₂, a r (uV r) w = ∫ r in Set.Icc τ₁ τ₂, f r w)
    (hUniq : ∀ (uH' : ℝ → H) (uV' : ℝ → V),
      MemLp uV' 2 (volume.restrict (Set.Icc (0 : ℝ) t)) →
      ContinuousOn uH' (Set.Icc (0 : ℝ) t) →
      uH' 0 = c • u₀ →
      (∀ᵐ τ ∂(volume.restrict (Set.Icc (0 : ℝ) t)), ι (uV' τ) = uH' τ) →
      (∀ w : V, ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
        inner ℝ (uH' τ₂) (ι w) - inner ℝ (uH' τ₁) (ι w) +
          ∫ r in Set.Icc τ₁ τ₂, a r (uV' r) w = ∫ r in Set.Icc τ₁ τ₂, fc r w) →
      ∀ τ ∈ Set.Icc (0 : ℝ) t, uH' τ = uHc τ) :
    ∀ τ ∈ Set.Icc (0 : ℝ) t, uHc τ = c • uH τ := by
  intro τ hτ
  refine (hUniq (fun r => c • uH r) (fun r => c • uV r)
    (hMem.const_smul c) (hCont.const_smul c) (congrArg (c • ·) hZ)
    (by filter_upwards [hC] with r hr; rw [hι_smul, hr])
    (fun w τ₁ τ₂ h1 h12 h2 => by
      have hsub : Set.Icc τ₁ τ₂ ⊆ Set.Icc (0 : ℝ) t := Set.Icc_subset_Icc h1 h2
      have hAeq : (∫ r in Set.Icc τ₁ τ₂, a r (c • uV r) w) = c * (∫ r in Set.Icc τ₁ τ₂, a r (uV r) w) :=
        (congrArg (fun F : ℝ → ℝ => ∫ r in Set.Icc τ₁ τ₂, F r)
          (funext fun r => ha_smul r c (uV r) w)).trans (integral_const_mul c _)
      have hFeq : (∫ r in Set.Icc τ₁ τ₂, fc r w) = c * (∫ r in Set.Icc τ₁ τ₂, f r w) :=
        (integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub (hFsmul w))).trans (integral_const_mul c _)
      have e0 := hW w τ₁ τ₂ h1 h12 h2
      rw [real_inner_smul_left, real_inner_smul_left, hAeq, hFeq]
      have hmul := congrArg (c * ·) e0
      linarith) τ hτ).symm

private lemma hm1_eq_prime (u : HM1) : hm1ToVMDual1 u = hm1ToVMDual1' u := rfl
private lemma hv_eq_prime (u : Hvarpi) : hvarpiToVvarpiDual u = hvarpiToVvarpiDual' u := rfl

private lemma singleSourceRhs_eq (κ t δ : ℝ) (u₀ : Hvarpi1)
    (R : Lp Hvarpi1 2 (volume.restrict (Set.Icc (0 : ℝ) t))) :
    singleSourceRhs κ t δ u₀ R =
      (‖j_varpi_to_M u₀‖ ^ 2 + δ * ‖QL niceW_h (c0 continuous_halfMaxwellian u₀)‖ ^ 2) +
      (∫ r in Set.Icc (0 : ℝ) t, ‖P1L niceW_M (j_varpi_to_M ((R : ℝ → Hvarpi1) r))‖ ^ 2) +
      κ ^ 2 * ∫ r in Set.Icc (0 : ℝ) t,
        (‖hm1ToVMDual1' (Q1L niceW_M (j_varpi_to_M ((R : ℝ → Hvarpi1) r)))‖ ^ 2 +
          ‖hvarpiToVvarpiDual' (QL niceW_h (c0 continuous_halfMaxwellian ((R : ℝ → Hvarpi1) r)))‖ ^ 2) :=
  rfl

private lemma energy_bound_cast {κ t δ C_T : ℝ} {u₀ : Hvarpi1}
    {R : Lp Hvarpi1 2 (volume.restrict (Set.Icc (0 : ℝ) t))}
    {uH : ℝ → Hvarpi1} {uV : ℝ → Vvarpi1}
    (hb : (∀ τ ∈ Set.Icc (0 : ℝ) t,
        ‖j_varpi_to_M (uH τ)‖ ^ 2 + δ * ‖qH_of_uH κ uH τ‖ ^ 2 ≤ C_T * singleSourceRhs κ t δ u₀ R) ∧
      (κ ^ 2)⁻¹ * ∫ r in Set.Icc (0 : ℝ) t,
        (‖Q1L niceW_freqM (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) (jV_varpi_to_M (uV r)))‖ ^ 2 +
          δ * ‖qV_of_uV κ uV r‖ ^ 2) ≤ C_T * singleSourceRhs κ t δ u₀ R) :
    let rhs : ℝ :=
      (‖j_varpi_to_M u₀‖ ^ 2 + δ * ‖QL niceW_h (c0 continuous_halfMaxwellian u₀)‖ ^ 2) +
      (∫ r in Set.Icc (0 : ℝ) t, ‖P1L niceW_M (j_varpi_to_M ((R : ℝ → Hvarpi1) r))‖ ^ 2) +
      κ ^ 2 * ∫ r in Set.Icc (0 : ℝ) t,
        (‖hm1ToVMDual1' (Q1L niceW_M (j_varpi_to_M ((R : ℝ → Hvarpi1) r)))‖ ^ 2 +
          ‖hvarpiToVvarpiDual' (QL niceW_h (c0 continuous_halfMaxwellian ((R : ℝ → Hvarpi1) r)))‖ ^ 2)
    (∀ τ ∈ Set.Icc (0 : ℝ) t,
      ‖j_varpi_to_M (uH τ)‖ ^ 2 + δ * ‖qHTrace κ uH τ‖ ^ 2 ≤ C_T * rhs) ∧
    (κ ^ 2)⁻¹ * ∫ r in Set.Icc (0 : ℝ) t,
      (‖Q1L niceW_freqM (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) (jV_varpi_to_M (uV r)))‖ ^ 2 +
        δ * ‖qVTrace κ uV r‖ ^ 2) ≤ C_T * rhs := by
  intro rhs
  have hr : singleSourceRhs κ t δ u₀ R = rhs := singleSourceRhs_eq κ t δ u₀ R
  rw [hr] at hb
  exact hb

/-- There is a `RegularAdjointSolver κ t δ C_T` whose solutions satisfy the three weak equations with the forms `a_ϖ1`,
`a_M1` and `a_ϖ0`. The solution of the first equation is unique. -/
theorem build_regular_adjoint_solver
    {T G κ t δ C_T : ℝ} (hG : 0 ≤ G) (hκ : 0 < κ) (hκ0 : κ ≤ lemma62_kappa0 G)
    (ht : 0 < t) (htT : t ≤ T)
    (hGron : TwoWeightGronwallHyp G κ t δ C_T)
    (hLions : LionsTripleInput)
    (g : ℝ → Vec3 → Vec3 → ℝ)
    (hgc : Continuous (fun p : ℝ × Vec3 × Vec3 => g p.1 p.2.1 p.2.2))
    (hgcd : ∀ s v, ContDiff ℝ 1 (fun x : Vec3 => g s x v))
    (hgjc : ∀ j : Fin 3, Continuous (fun p : ℝ × Vec3 × Vec3 => gradX (g p.1) j p.2.1 p.2.2))
    (hgb : ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ x v : Vec3, (1 + norm3 v) ^ 4 * |g s x v| ≤ G)
    (hgjb : ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ j : Fin 3, ∀ x v : Vec3,
      (1 + norm3 v) ^ 4 * |gradX (g s) j x v| ≤ G) :
    let μt : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) t)
    let hG0 : ∀ τ, GB G (g (clampT t (t - τ))) := fun τ =>
      gb_of_continuous hgc (clampT t (t - τ))
        (hgb (clampT t (t - τ)) ⟨(clampT_mem ht (t - τ)).1, (clampT_mem ht (t - τ)).2.trans htT⟩)
    let hGj : ∀ τ j, GB G (gradX (g (clampT t (t - τ))) j) := fun τ j =>
      gb_of_continuous (g := fun s => gradX (g s) j) (hgjc j) (clampT t (t - τ))
        (hgjb (clampT t (t - τ)) ⟨(clampT_mem ht (t - τ)).1, (clampT_mem ht (t - τ)).2.trans htT⟩ j)
    ∃ S : RegularAdjointSolver κ t δ C_T,
      (∀ (u₀ : Hvarpi1) (R : Lp Hvarpi1 2 μt),
        (∀ w : Vvarpi1, ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
          inner ℝ (S.uH u₀ R τ₂) (ι_varpi w) - inner ℝ (S.uH u₀ R τ₁) (ι_varpi w) +
            ∫ r in Set.Icc τ₁ τ₂, aW collW_h κ (hG0 r) (hGj r) (-r / κ) (S.uV u₀ R r) w =
            ∫ r in Set.Icc τ₁ τ₂, f_ϖ1_of_R κ R r w) ∧
        (∀ (uH' : ℝ → Hvarpi1) (uV' : ℝ → Vvarpi1),
          MemLp uV' 2 μt → ContinuousOn uH' (Set.Icc (0 : ℝ) t) → uH' 0 = u₀ →
          (∀ᵐ τ ∂μt, ι_varpi (uV' τ) = uH' τ) →
          (∀ w : Vvarpi1, ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
            inner ℝ (uH' τ₂) (ι_varpi w) - inner ℝ (uH' τ₁) (ι_varpi w) +
              ∫ r in Set.Icc τ₁ τ₂, aW collW_h κ (hG0 r) (hGj r) (-r / κ) (uV' r) w =
              ∫ r in Set.Icc τ₁ τ₂, f_ϖ1_of_R κ R r w) →
          ∀ τ ∈ Set.Icc (0 : ℝ) t, uH' τ = S.uH u₀ R τ) ∧
        (∀ w : VM1, ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
          inner ℝ (j_varpi_to_M (S.uH u₀ R τ₂)) (ι_M w) -
            inner ℝ (j_varpi_to_M (S.uH u₀ R τ₁)) (ι_M w) +
            ∫ r in Set.Icc τ₁ τ₂, aW collW_M κ (hG0 r) (hGj r) (-r / κ) (jV_varpi_to_M (S.uV u₀ R r)) w =
            ∫ r in Set.Icc τ₁ τ₂, f_ϖ1_of_R κ R r (mulV1 w)) ∧
        (∀ w : Vvarpi, ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
          inner ℝ (qHTrace κ (S.uH u₀ R) τ₂) (ι0_varpi w) -
            inner ℝ (qHTrace κ (S.uH u₀ R) τ₁) (ι0_varpi w) +
            ∫ r in Set.Icc τ₁ τ₂, aP κ (hG0 r) (-r / κ) (qVTrace κ (S.uV u₀ R) r) w =
            ∫ r in Set.Icc τ₁ τ₂, f_q_of_sol_R κ (S.uH u₀ R) R r w)) := by
  intro μt hG0 hGj
  have hEx := fun (u₀ : Hvarpi1) (R : Lp Hvarpi1 2 μt) =>
    single_source_adjoint_solution_and_6_8 hG hκ hκ0 ht htT hGron hLions
      g hgc hgcd hgjc hgb hgjb u₀ R (Lp.memLp R)
  have hCho : ∃ (uH_fn : Hvarpi1 → Lp Hvarpi1 2 μt → ℝ → Hvarpi1)
      (uV_fn : Hvarpi1 → Lp Hvarpi1 2 μt → ℝ → Vvarpi1),
      ∀ (u₀ : Hvarpi1) (R : Lp Hvarpi1 2 μt),
        MemLp (uV_fn u₀ R) 2 (volume.restrict (Set.Icc (0 : ℝ) t)) ∧
        ContinuousOn (uH_fn u₀ R) (Set.Icc (0 : ℝ) t) ∧
        uH_fn u₀ R 0 = u₀ ∧
        (∀ᵐ τ ∂(volume.restrict (Set.Icc (0 : ℝ) t)), ι_varpi (uV_fn u₀ R τ) = uH_fn u₀ R τ) ∧
        (∀ w : Vvarpi1, ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
          inner ℝ (uH_fn u₀ R τ₂) (ι_varpi w) - inner ℝ (uH_fn u₀ R τ₁) (ι_varpi w) +
            ∫ r in Set.Icc τ₁ τ₂, aW collW_h κ (hG0 r) (hGj r) (-r / κ) (uV_fn u₀ R r) w =
            ∫ r in Set.Icc τ₁ τ₂, f_ϖ1_of_R κ R r w) ∧
        (∀ (uH' : ℝ → Hvarpi1) (uV' : ℝ → Vvarpi1),
          MemLp uV' 2 (volume.restrict (Set.Icc (0 : ℝ) t)) →
          ContinuousOn uH' (Set.Icc (0 : ℝ) t) →
          uH' 0 = u₀ →
          (∀ᵐ τ ∂(volume.restrict (Set.Icc (0 : ℝ) t)), ι_varpi (uV' τ) = uH' τ) →
          (∀ w : Vvarpi1, ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
            inner ℝ (uH' τ₂) (ι_varpi w) - inner ℝ (uH' τ₁) (ι_varpi w) +
              ∫ r in Set.Icc τ₁ τ₂, aW collW_h κ (hG0 r) (hGj r) (-r / κ) (uV' r) w =
              ∫ r in Set.Icc τ₁ τ₂, f_ϖ1_of_R κ R r w) →
          ∀ τ ∈ Set.Icc (0 : ℝ) t, uH' τ = uH_fn u₀ R τ) ∧
        (∀ w : VM1, ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
          inner ℝ (j_varpi_to_M (uH_fn u₀ R τ₂)) (ι_M w) - inner ℝ (j_varpi_to_M (uH_fn u₀ R τ₁)) (ι_M w) +
            ∫ r in Set.Icc τ₁ τ₂, aW collW_M κ (hG0 r) (hGj r) (-r / κ) (jV_varpi_to_M (uV_fn u₀ R r)) w =
            ∫ r in Set.Icc τ₁ τ₂, f_ϖ1_of_R κ R r (mulV1 w)) ∧
        (∀ w : Vvarpi, ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
          inner ℝ (qH_of_uH κ (uH_fn u₀ R) τ₂) (ι0_varpi w) - inner ℝ (qH_of_uH κ (uH_fn u₀ R) τ₁) (ι0_varpi w) +
            ∫ r in Set.Icc τ₁ τ₂, aP κ (hG0 r) (-r / κ) (qV_of_uV κ (uV_fn u₀ R) r) w =
            ∫ r in Set.Icc τ₁ τ₂, f_q_of_sol_R κ (uH_fn u₀ R) R r w) ∧
        ((∀ τ ∈ Set.Icc (0 : ℝ) t,
           ‖j_varpi_to_M (uH_fn u₀ R τ)‖ ^ 2 + δ * ‖qH_of_uH κ (uH_fn u₀ R) τ‖ ^ 2 ≤
             C_T * singleSourceRhs κ t δ u₀ R) ∧
         (κ ^ 2)⁻¹ * ∫ r in Set.Icc (0 : ℝ) t,
           (‖Q1L niceW_freqM (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) (jV_varpi_to_M (uV_fn u₀ R r)))‖ ^ 2 +
             δ * ‖qV_of_uV κ (uV_fn u₀ R) r‖ ^ 2) ≤ C_T * singleSourceRhs κ t δ u₀ R) :=
    ⟨fun u₀ R => Classical.choose (hEx u₀ R),
     fun u₀ R => Classical.choose (Classical.choose_spec (hEx u₀ R)),
     fun u₀ R => Classical.choose_spec (Classical.choose_spec (hEx u₀ R))⟩
  obtain ⟨uH_fn, uV_fn, hSpec⟩ := hCho
  have hm := measurable_clamped t hgc
  have hmj := fun j => measurable_clamped (g := fun s => gradX (g s) j) t (hgjc j)
  have huH_add : ∀ u₁ u₂ R₁ R₂, ∀ τ ∈ Set.Icc (0 : ℝ) t,
      uH_fn (u₁ + u₂) (R₁ + R₂) τ = uH_fn u₁ R₁ τ + uH_fn u₂ R₂ τ := fun u₁ u₂ R₁ R₂ =>
    regular_solver_add_uniq (fun x => ι_varpi x) (fun x y => ι_varpi.map_add x y)
      (fun r u w => aW collW_h κ (hG0 r) (hGj r) (-r / κ) u w)
      (fun r u₁ u₂ w => @clm_bilin_add_left ↥Vvarpi1 _ _ (aW collW_h κ (hG0 r) (hGj r) (-r / κ)) u₁ u₂ w)
      (fun u hu w τ₁ τ₂ hsub => @integrableOn_form_w ↥Vvarpi1 _ _ t (Mk G κ)
        (fun r => aW collW_h κ (hG0 r) (hGj r) (-r / κ))
        (meas_form0 collW_h κ hG0 hGj hm hmj)
        (fun r _ => aW_bdd collW_h hκ (hG0 r) (hGj r) (-r / κ)) u hu w τ₁ τ₂ hsub)
      (fun r w => f_ϖ1_of_R κ R₁ r w) (fun r w => f_ϖ1_of_R κ R₂ r w)
      (fun r w => f_ϖ1_of_R κ (R₁ + R₂ : Lp Hvarpi1 2 μt) r w)
      (fun w _ _ hsub => integrableOn_f1_w (κ := κ) R₁ w hsub)
      (fun w _ _ hsub => integrableOn_f1_w (κ := κ) R₂ w hsub)
      (fun w => f1_add_ae κ t R₁ R₂ w)
      u₁ u₂ (uH_fn u₁ R₁) (uH_fn u₂ R₂) (uH_fn (u₁ + u₂) (R₁ + R₂)) (uV_fn u₁ R₁) (uV_fn u₂ R₂)
      (hSpec u₁ R₁).1 (hSpec u₂ R₂).1 (hSpec u₁ R₁).2.1 (hSpec u₂ R₂).2.1
      (hSpec u₁ R₁).2.2.1 (hSpec u₂ R₂).2.2.1 (hSpec u₁ R₁).2.2.2.1 (hSpec u₂ R₂).2.2.2.1
      (hSpec u₁ R₁).2.2.2.2.1 (hSpec u₂ R₂).2.2.2.2.1 (hSpec (u₁ + u₂) (R₁ + R₂)).2.2.2.2.2.1
  have huH_smul : ∀ (c : ℝ) u₀ R, ∀ τ ∈ Set.Icc (0 : ℝ) t,
      uH_fn (c • u₀) (c • R) τ = c • uH_fn u₀ R τ := fun c u₀ R =>
    regular_solver_smul_uniq (fun x => ι_varpi x) (fun c x => ι_varpi.map_smul c x)
      (fun r u w => aW collW_h κ (hG0 r) (hGj r) (-r / κ) u w)
      (fun r c u w => @clm_bilin_smul_left ↥Vvarpi1 _ _ (aW collW_h κ (hG0 r) (hGj r) (-r / κ)) c u w)
      c (fun r w => f_ϖ1_of_R κ R r w)
      (fun r w => f_ϖ1_of_R κ (c • R : Lp Hvarpi1 2 μt) r w)
      (fun w => f1_smul_ae κ t c R w)
      u₀ (uH_fn u₀ R) (uH_fn (c • u₀) (c • R)) (uV_fn u₀ R)
      (hSpec u₀ R).1 (hSpec u₀ R).2.1 (hSpec u₀ R).2.2.1 (hSpec u₀ R).2.2.2.1
      (hSpec u₀ R).2.2.2.2.1 (hSpec (c • u₀) (c • R)).2.2.2.2.2.1
  have huV_add : ∀ u₁ u₂ R₁ R₂, ∀ᵐ τ ∂μt,
      uV_fn (u₁ + u₂) (R₁ + R₂) τ = uV_fn u₁ R₁ τ + uV_fn u₂ R₂ τ := by
    intro u₁ u₂ R₁ R₂
    filter_upwards [(hSpec (u₁ + u₂) (R₁ + R₂)).2.2.2.1, (hSpec u₁ R₁).2.2.2.1,
      (hSpec u₂ R₂).2.2.2.1, ae_restrict_mem measurableSet_Icc] with r h12 h1 h2 hmem
    apply ι_varpi_injective
    exact h12.trans ((huH_add u₁ u₂ R₁ R₂ r hmem).trans
      ((congrArg₂ (· + ·) h1.symm h2.symm).trans (ι_varpi.map_add _ _).symm))
  have huV_smul : ∀ (c : ℝ) u₀ R, ∀ᵐ τ ∂μt,
      uV_fn (c • u₀) (c • R) τ = c • uV_fn u₀ R τ := by
    intro c u₀ R
    filter_upwards [(hSpec (c • u₀) (c • R)).2.2.2.1, (hSpec u₀ R).2.2.2.1,
      ae_restrict_mem measurableSet_Icc] with r hc h0 hmem
    apply ι_varpi_injective
    exact hc.trans ((huH_smul c u₀ R r hmem).trans
      ((congrArg (c • ·) h0.symm).trans (ι_varpi.map_smul _ _).symm))
  let S : RegularAdjointSolver κ t δ C_T :=
    { uH := uH_fn
      uV := uV_fn
      huV_mem := fun u₀ R => (hSpec u₀ R).1
      huH_cont := fun u₀ R => (hSpec u₀ R).2.1
      huH_zero := fun u₀ R => (hSpec u₀ R).2.2.1
      hu_compat := fun u₀ R => (hSpec u₀ R).2.2.2.1
      huH_add := huH_add
      huH_smul := huH_smul
      huV_add := huV_add
      huV_smul := huV_smul
      energy_bound := fun u₀ R => energy_bound_cast (hSpec u₀ R).2.2.2.2.2.2.2.2 }
  exact ⟨S, fun u₀ R => ⟨(hSpec u₀ R).2.2.2.2.1, (hSpec u₀ R).2.2.2.2.2.1,
    (hSpec u₀ R).2.2.2.2.2.2.1, (hSpec u₀ R).2.2.2.2.2.2.2.1⟩⟩

/-! ### 3. Integrability of the terms of the weak equations, and uniqueness in the energy class -/

lemma memLp_sh1L_aux {W : Vec3 → ℝ} (hW : Continuous W) {κ t : ℝ}
    {f : ℝ → HW1 W hW} (hf : MemLp f 2 (volume.restrict (Set.Icc (0 : ℝ) t))) :
    MemLp (fun r => sh1L hW (r / κ) (f r)) 2 (volume.restrict (Set.Icc (0 : ℝ) t)) := by
  have hSM : AEStronglyMeasurable (fun r => sh1L hW (r / κ) (f r))
      (volume.restrict (Set.Icc (0 : ℝ) t)) := by
    let g := hf.aestronglyMeasurable.mk f
    have hgSM : StronglyMeasurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk
    have hgAE := hf.aestronglyMeasurable.ae_eq_mk
    let sn := hgSM.approx
    have hMeas_sn : ∀ n : ℕ, StronglyMeasurable (fun r => sh1L hW (r / κ) (sn n r)) := fun n => by
      have hEq : (fun r => sh1L hW (r / κ) (sn n r)) =
          fun r => ∑ y ∈ (sn n).range,
            Set.indicator (sn n ⁻¹' {y}) (fun r => sh1L hW (r / κ) y) r := by
        funext r
        rw [Finset.sum_eq_single (sn n r)]
        · simp [Set.indicator]
        · intro y _ hy; simp [Set.indicator, Ne.symm hy]
        · intro hnot; exact absurd (SimpleFunc.mem_range_self _ _) hnot
      rw [hEq]
      refine Finset.stronglyMeasurable_fun_sum _ fun y _ => ?_
      have : SecondCountableTopologyEither ℝ (HW1 W hW) := ⟨Or.inl inferInstance⟩
      exact ((sh1L_continuous hW y).comp (continuous_id.div_const κ)).stronglyMeasurable.indicator
        ((sn n).measurableSet_fiber y)
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => (hMeas_sn n).aestronglyMeasurable) ?_
    filter_upwards [hgAE] with r hr
    rw [hr]
    exact (sh1L hW (r / κ)).continuous.continuousAt.tendsto.comp (hgSM.tendsto_approx r)
  refine hf.norm.mono' hSM (ae_of_all _ fun r => ?_)
  rw [sh1L_norm]

lemma memLp_shL_aux {W : Vec3 → ℝ} (hW : Continuous W) {κ t : ℝ}
    {f : ℝ → HW W} (hf : MemLp f 2 (volume.restrict (Set.Icc (0 : ℝ) t))) :
    MemLp (fun r => shL hW (r / κ) (f r)) 2 (volume.restrict (Set.Icc (0 : ℝ) t)) := by
  have hSM : AEStronglyMeasurable (fun r => shL hW (r / κ) (f r))
      (volume.restrict (Set.Icc (0 : ℝ) t)) := by
    let g := hf.aestronglyMeasurable.mk f
    have hgSM : StronglyMeasurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk
    have hgAE := hf.aestronglyMeasurable.ae_eq_mk
    let sn := hgSM.approx
    have hMeas_sn : ∀ n : ℕ, AEStronglyMeasurable (fun r => shL hW (r / κ) (sn n r))
        (volume.restrict (Set.Icc (0 : ℝ) t)) := fun n => by
      have hEq : (fun r => shL hW (r / κ) (sn n r)) =
          fun r => ∑ y ∈ (sn n).range,
            Set.indicator (sn n ⁻¹' {y}) (fun r => shL hW (r / κ) y) r := by
        funext r
        rw [Finset.sum_eq_single (sn n r)]
        · simp [Set.indicator]
        · intro y _ hy; simp [Set.indicator, Ne.symm hy]
        · intro hnot; exact absurd (SimpleFunc.mem_range_self _ _) hnot
      rw [hEq]
      refine Finset.aestronglyMeasurable_fun_sum _ fun y _ => ?_
      exact (((shL_continuous hW y).comp (continuous_id.div_const κ)).aestronglyMeasurable).indicator
        ((sn n).measurableSet_fiber y)
    refine aestronglyMeasurable_of_tendsto_ae atTop hMeas_sn ?_
    filter_upwards [hgAE] with r hr
    rw [hr]
    exact (shL hW (r / κ)).continuous.continuousAt.tendsto.comp (hgSM.tendsto_approx r)
  refine hf.norm.mono' hSM (ae_of_all _ fun r => ?_)
  rw [shL_norm]

lemma integrableOn_form0_M_lp
    {G κ t : ℝ} (hκ : 0 < κ) {g : ℝ → Vec3 → Vec3 → ℝ}
    (hgc : Continuous (fun p : ℝ × Vec3 × Vec3 => g p.1 p.2.1 p.2.2))
    (hgjc : ∀ j : Fin 3, Continuous (fun p : ℝ × Vec3 × Vec3 => gradX (g p.1) j p.2.1 p.2.2))
    (hG0 : ∀ τ, GB G (g (clampT t (t - τ))))
    (hGj : ∀ τ j, GB G (gradX (g (clampT t (t - τ))) j))
    (v : Lp VM1 2 (volume.restrict (Set.Icc (0 : ℝ) t))) (w : VM1)
    {τ₁ τ₂ : ℝ} (hsub : Set.Icc τ₁ τ₂ ⊆ Set.Icc (0 : ℝ) t) :
    IntegrableOn (fun r =>
      form0 collW_M κ (hG0 r) (hGj r) ((v : ℝ → VM1) r)
        (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w)) (Set.Icc τ₁ τ₂) volume := by
  have hm := measurable_clamped t hgc
  have hmj := fun j => measurable_clamped (g := fun s => gradX (g s) j) t (hgjc j)
  have hInt := @integrableOn_form_w ↥VM1 _ _ t (Mk G κ)
    (fun r => aW collW_M κ (hG0 r) (hGj r) (-r / κ))
    (meas_form0 collW_M κ hG0 hGj hm hmj)
    (fun r _ => aW_bdd collW_M hκ (hG0 r) (hGj r) (-r / κ)) _
    (memLp_sh1L_aux continuous_freq_mul_unitMaxwellian (κ := κ) (Lp.memLp v)) w _ _ hsub
  refine hInt.congr_fun (fun r _ => ?_) measurableSet_Icc
  dsimp only
  rw [aW_apply, neg_div, sh1L_neg_cancel]

lemma integrableOn_form2_q_lp
    {G κ t : ℝ} (hκ : 0 < κ) {g : ℝ → Vec3 → Vec3 → ℝ}
    (hgc : Continuous (fun p : ℝ × Vec3 × Vec3 => g p.1 p.2.1 p.2.2))
    (hG0 : ∀ τ, GB G (g (clampT t (t - τ))))
    (v : Lp Vvarpi 2 (volume.restrict (Set.Icc (0 : ℝ) t))) (w : Vvarpi)
    {τ₁ τ₂ : ℝ} (hsub : Set.Icc τ₁ τ₂ ⊆ Set.Icc (0 : ℝ) t) :
    IntegrableOn (fun r =>
      form2 κ (hG0 r) ((v : ℝ → Vvarpi) r)
        (shL continuous_freq_mul_halfMaxwellian (-r / κ) w)) (Set.Icc τ₁ τ₂) volume := by
  have hm := measurable_clamped t hgc
  have hInt := integrableOn_form_w (M := Mk G κ)
    (meas_form2 κ hG0 hm) (fun r _ => aP_bdd hκ (hG0 r) (-r / κ))
    (memLp_shL_aux continuous_freq_mul_halfMaxwellian (κ := κ) (Lp.memLp v)) w hsub
  refine hInt.congr_fun (fun r _ => ?_) measurableSet_Icc
  dsimp only
  rw [aP_apply, neg_div, shL_neg_cancel]

lemma sh1L_inner_pres {W : Vec3 → ℝ} (hW : Continuous W) (c : ℝ) (u w : HW1 W hW) :
    inner ℝ (sh1L hW c u) (sh1L hW c w) = inner ℝ u w := by
  have h1 : ‖sh1L hW c u + sh1L hW c w‖ ^ 2 = ‖u + w‖ ^ 2 := by
    rw [← map_add, sh1L_norm]
  have h2 : ‖sh1L hW c u - sh1L hW c w‖ ^ 2 = ‖u - w‖ ^ 2 := by
    rw [← map_sub, sh1L_norm]
  rw [norm_add_sq_real, norm_add_sq_real] at h1
  rw [norm_sub_sq_real, norm_sub_sq_real] at h2
  linarith

lemma integrableOn_inner_M_lp {κ t : ℝ}
    (v : Lp HM1 2 (volume.restrict (Set.Icc (0 : ℝ) t))) (w : VM1)
    {τ₁ τ₂ : ℝ} (hsub : Set.Icc τ₁ τ₂ ⊆ Set.Icc (0 : ℝ) t) :
    IntegrableOn (fun r =>
      inner ℝ ((v : ℝ → HM1) r) (sh1L continuous_unitMaxwellian (-r / κ) (ι_M w)))
      (Set.Icc τ₁ τ₂) volume := by
  have h1 : IntegrableOn (fun r =>
      (@innerSL ℝ ↥HM1 _ _ _ (ι_M w)) (sh1L continuous_unitMaxwellian (r / κ) ((v : ℝ → HM1) r)))
      (Set.Icc τ₁ τ₂) volume :=
    IntegrableOn.mono_set
      ((comp_memLp_apply' (@innerSL ℝ ↥HM1 _ _ _ (ι_M w))
        (memLp_sh1L_aux continuous_unitMaxwellian (κ := κ) (Lp.memLp v))).integrable one_le_two) hsub
  refine h1.congr_fun (fun r _ => ?_) measurableSet_Icc
  change inner ℝ (ι_M w) (sh1L continuous_unitMaxwellian (r / κ) ((v : ℝ → HM1) r)) = _
  rw [real_inner_comm]
  have hsh := sh1L_inner_pres continuous_unitMaxwellian (-r / κ)
    (sh1L continuous_unitMaxwellian (r / κ) ((v : ℝ → HM1) r)) (ι_M w)
  rw [neg_div, sh1L_neg_cancel] at hsh
  rw [neg_div]
  exact hsh.symm

lemma integrableOn_dualPair_M_lp {κ t : ℝ}
    (v : Lp VMDual1 2 (volume.restrict (Set.Icc (0 : ℝ) t))) (w : VM1)
    {τ₁ τ₂ : ℝ} (hsub : Set.Icc τ₁ τ₂ ⊆ Set.Icc (0 : ℝ) t) :
    IntegrableOn (fun r =>
      κ⁻¹ * dualPairVM1 ((v : ℝ → VMDual1) r)
        (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w))
      (Set.Icc τ₁ τ₂) volume := by
  let L : VMDual1 →L[ℝ] ℝ := (ContinuousLinearMap.flip dualPairVM1) w
  have h1 : IntegrableOn (fun r =>
      κ⁻¹ * L (sh1L continuous_unitMaxwellian_div_freq (r / κ) ((v : ℝ → VMDual1) r)))
      (Set.Icc τ₁ τ₂) volume :=
    (IntegrableOn.mono_set
      ((comp_memLp_apply' L (memLp_sh1L_aux continuous_unitMaxwellian_div_freq (κ := κ) (Lp.memLp v))).integrable
        one_le_two) hsub).const_mul κ⁻¹
  refine h1.congr_fun (fun r _ => ?_) measurableSet_Icc
  dsimp only [L, ContinuousLinearMap.flip_apply]
  congr 1
  have hsh := dualPairVM1_sh (-r / κ) (sh1L continuous_unitMaxwellian_div_freq (r / κ) ((v : ℝ → VMDual1) r)) w
  rw [neg_div, sh1L_neg_cancel] at hsh
  rw [neg_div]
  exact hsh.symm

lemma integrableOn_dualPair_q_lp {κ t δ : ℝ}
    (v : Lp VvarpiDual 2 (volume.restrict (Set.Icc (0 : ℝ) t))) (w : Vvarpi)
    {τ₁ τ₂ : ℝ} (hsub : Set.Icc τ₁ τ₂ ⊆ Set.Icc (0 : ℝ) t) :
    IntegrableOn (fun r =>
      Real.sqrt δ * (κ⁻¹ * dualPairVvarpi ((v : ℝ → VvarpiDual) r)
        (shL continuous_freq_mul_halfMaxwellian (-r / κ) w)))
      (Set.Icc τ₁ τ₂) volume := by
  let L : VvarpiDual →L[ℝ] ℝ := (ContinuousLinearMap.flip dualPairVvarpi) w
  have h1 : IntegrableOn (fun r =>
      Real.sqrt δ * (κ⁻¹ * L (shL continuous_halfMaxwellian_div_freq (r / κ) ((v : ℝ → VvarpiDual) r))))
      (Set.Icc τ₁ τ₂) volume :=
    ((IntegrableOn.mono_set
      ((comp_memLp_apply' L (memLp_shL_aux continuous_halfMaxwellian_div_freq (κ := κ) (Lp.memLp v))).integrable
        one_le_two) hsub).const_mul κ⁻¹).const_mul (Real.sqrt δ)
  refine h1.congr_fun (fun r _ => ?_) measurableSet_Icc
  dsimp only [L, ContinuousLinearMap.flip_apply]
  congr 2
  have hsh := dualPairVvarpi_sh (-r / κ) (shL continuous_halfMaxwellian_div_freq (r / κ) ((v : ℝ → VvarpiDual) r)) w
  rw [neg_div, shL_neg_cancel] at hsh
  rw [neg_div]
  exact hsh.symm

lemma integrableOn_comm_q_bcf {κ t δ : ℝ} (ht : 0 < t)
    (hM : BoundedContinuousFunction (Set.Icc (0 : ℝ) t) HM1) (w : Vvarpi)
    {τ₁ τ₂ : ℝ} :
    IntegrableOn (fun r =>
      Real.sqrt δ * (κ⁻¹ * inner ℝ (commL (hM ⟨clampT t r, clampT_mem ht r⟩))
        (shL continuous_halfMaxwellian (-r / κ) (ι0_varpi w))))
      (Set.Icc τ₁ τ₂) volume := by
  have hcont_clamp : Continuous (fun r : ℝ => (⟨clampT t r, clampT_mem ht r⟩ : Set.Icc (0 : ℝ) t)) :=
    Continuous.subtype_mk (by unfold clampT; fun_prop) _
  have hcont1 : Continuous (fun r : ℝ => commL (hM ⟨clampT t r, clampT_mem ht r⟩)) :=
    commL.continuous.comp (hM.continuous.comp hcont_clamp)
  have hcont2 : Continuous (fun r : ℝ => shL continuous_halfMaxwellian (-r / κ) (ι0_varpi w)) :=
    (shL_continuous continuous_halfMaxwellian (ι0_varpi w)).comp (continuous_neg.div_const κ)
  exact ((continuous_const.mul (continuous_const.mul (hcont1.inner hcont2))).continuousOn).integrableOn_Icc

private lemma hLions_zero_on_submodules
    {EV EH : Type} [NormedAddCommGroup EV] [InnerProductSpace ℝ EV] [CompleteSpace EV]
    [NormedAddCommGroup EH] [InnerProductSpace ℝ EH] [CompleteSpace EH]
    (SV : Submodule ℝ EV) (hSV : IsClosed (SV : Set EV)) [TopologicalSpace.SeparableSpace ↥SV]
    (SH : Submodule ℝ EH) (hSH : IsClosed (SH : Set EH)) [TopologicalSpace.SeparableSpace ↥SH]
    (hLions : LionsTripleInput)
    (ι : ↥SV →L[ℝ] ↥SH) (t : ℝ) (a : ℝ → ↥SV →L[ℝ] ↥SV →L[ℝ] ℝ)
    (hDense : DenseRange ι) (hInj : Function.Injective ι) (ht : 0 < t)
    (hForm : ∃ M α ω : ℝ, 0 ≤ M ∧ 0 < α ∧
      (∀ u w : ↥SV, Measurable (fun τ => a τ u w)) ∧
      (∀ τ ∈ Set.Icc (0 : ℝ) t, ∀ u w : ↥SV, |a τ u w| ≤ M * ‖u‖ * ‖w‖) ∧
      (∀ τ ∈ Set.Icc (0 : ℝ) t, ∀ u : ↥SV, α * ‖u‖ ^ 2 ≤ a τ u u + ω * ‖ι u‖ ^ 2)) :
    @Nonempty (@CitedLionsHilbertTriple ↥SV ↥SH _ _
      (completeSpace_closed_submodule SV hSV) _ _ _
      (completeSpace_closed_submodule SH hSH) _ ι t a (fun _ => 0)) :=
  @hLions ↥SV ↥SH _ _ (completeSpace_closed_submodule SV hSV) _ _ _
    (completeSpace_closed_submodule SH hSH) _ ι t a (fun _ => 0) hDense hInj ht hForm (memLp_const 0)

lemma full_class_uniqueness_via_hLions
    {G κ t δ : ℝ} (hG : 0 ≤ G) (hκ : 0 < κ) (hκ0 : κ ≤ kap0 G) (ht : 0 < t)
    (hLions : LionsTripleInput)
    {g : ℝ → Vec3 → Vec3 → ℝ}
    (hgc : Continuous (fun p : ℝ × Vec3 × Vec3 => g p.1 p.2.1 p.2.2))
    (hgjc : ∀ j : Fin 3, Continuous (fun p : ℝ × Vec3 × Vec3 => gradX (g p.1) j p.2.1 p.2.2))
    (hG0 : ∀ τ, GB G (g (clampT t (t - τ))))
    (hGj : ∀ τ j, GB G (gradX (g (clampT t (t - τ))) j))
    (ΔhM : ℝ → HM1) (Δhq : ℝ → Hvarpi) (ΔdM : ℝ → VM1) (Δdq : ℝ → Vvarpi)
    (hContM : ContinuousOn ΔhM (Set.Icc (0 : ℝ) t))
    (hContq : ContinuousOn Δhq (Set.Icc (0 : ℝ) t))
    (hMemM : MemLp ΔdM 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    (hMemq : MemLp Δdq 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    (hZeroM : ΔhM 0 = 0) (hZeroq : Δhq 0 = 0)
    (hGraphM : ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) t)), ι_M (ΔdM r) = Q1L niceW_M (ΔhM r))
    (hGraphq : ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) t)), ι0_varpi (Δdq r) = Δhq r)
    (hIdemM : ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) t)), Q1L niceW_freqM (ΔdM r) = ΔdM r)
    (hWeakM : ∀ w : VM1, ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
      inner ℝ (sh1L continuous_unitMaxwellian (τ₂ / κ) (ΔhM τ₂)) (ι_M w) -
        inner ℝ (sh1L continuous_unitMaxwellian (τ₁ / κ) (ΔhM τ₁)) (ι_M w) +
        ∫ r in Set.Icc τ₁ τ₂,
          form0 collW_M κ (hG0 r) (hGj r) (ΔdM r)
            (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w) = 0)
    (hWeakq : ∀ w : Vvarpi, ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
      inner ℝ (shL continuous_halfMaxwellian (τ₂ / κ) (Δhq τ₂)) (ι0_varpi w) -
        inner ℝ (shL continuous_halfMaxwellian (τ₁ / κ) (Δhq τ₁)) (ι0_varpi w) +
        ∫ r in Set.Icc τ₁ τ₂,
          form2 κ (hG0 r) (Δdq r) (shL continuous_freq_mul_halfMaxwellian (-r / κ) w) =
        ∫ r in Set.Icc τ₁ τ₂,
          Real.sqrt δ * (κ⁻¹ *
            inner ℝ (commL (ΔhM r))
              (shL continuous_halfMaxwellian (-r / κ) (ι0_varpi w)))) :
    (∀ τ ∈ Set.Icc (0 : ℝ) t, ΔhM τ = 0 ∧ Δhq τ = 0) ∧
    (∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) t)), ΔdM r = 0 ∧ Δdq r = 0) := by
  have hM0 : 0 ≤ Mk G κ := (Mk_parts hG hκ).2.2
  have hα0 : 0 < ak κ := (ak_parts hκ).1
  have hm := measurable_clamped t hgc
  have hmj := fun j => measurable_clamped (g := fun s => gradX (g s) j) t (hgjc j)
  have hSepVM1 : TopologicalSpace.SeparableSpace VM1 := separableSpace_HW1 _ continuous_freq_mul_unitMaxwellian
  have hSepHM1 : TopologicalSpace.SeparableSpace HM1 := separableSpace_HW1 _ continuous_unitMaxwellian
  have hSepVv : TopologicalSpace.SeparableSpace Vvarpi := separableSpace_HW _ continuous_freq_mul_halfMaxwellian
  have hSepHv : TopologicalSpace.SeparableSpace Hvarpi := separableSpace_HW _ continuous_halfMaxwellian
  let LM0 := Classical.choice
    (hLions_zero_on_submodules
      (HW1Submodule _ continuous_freq_mul_unitMaxwellian) (Submodule.isClosed_topologicalClosure _)
      (HW1Submodule _ continuous_unitMaxwellian) (Submodule.isClosed_topologicalClosure _)
      hLions ι_M t (fun τ => aW collW_M κ (hG0 τ) (hGj τ) (-τ / κ))
      ι_M_denseRange ι_M_injective ht
      ⟨Mk G κ, ak κ, ok G κ, hM0, hα0, meas_form0 collW_M κ hG0 hGj hm hmj,
        fun τ _ => aW_bdd collW_M hκ (hG0 τ) (hGj τ) (-τ / κ),
        fun τ _ => aW_M_garding hκ hκ0 (hG0 τ) (hGj τ) (-τ / κ)⟩)
  let L00 := Classical.choice
    (hLions Vvarpi Hvarpi ι0_varpi t (fun τ => aP κ (hG0 τ) (-τ / κ)) (fun _ => 0)
      ι0_varpi_denseRange ι0_varpi_injective ht
      ⟨Mk G κ, ak κ, ok G κ, hM0, hα0, meas_form2 κ hG0 hm,
        fun τ _ => aP_bdd hκ (hG0 τ) (-τ / κ),
        fun τ _ => aP_garding hκ hκ0 (hG0 τ) (-τ / κ)⟩ (memLp_const 0))
  exact @full_class_energy_solution_uniqueness G κ t δ g hG0 hGj
    (completeSpace_closed_submodule _ (Submodule.isClosed_topologicalClosure _)) hSepVM1
    (completeSpace_closed_submodule _ (Submodule.isClosed_topologicalClosure _)) hSepHM1
    hSepVv hSepHv LM0 L00 ΔhM Δhq ΔdM Δdq hContM hContq hMemM hMemq hZeroM hZeroq
    hGraphM hGraphq hIdemM hWeakM hWeakq


end HardSphereFluctuations.Lemma62.Assembly
