-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.TopStatement
public import HardSphereFluctuations.Lemma62.CurveSolutions

@[expose] public section

/-!
# Existence, uniqueness and the estimate for curve solutions

The part of the completed theorem that the passage to functions uses, for all data in the closure of the
regular data.
-/

namespace HardSphereFluctuations.Lemma62.FunctionSolutions

open scoped BigOperators ENNReal
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Spaces
open HardSphereFluctuations.Lemma62.Operators HardSphereFluctuations.Lemma62.EnergySpaces
open HardSphereFluctuations.Lemma62.SolutionAndVariance HardSphereFluctuations.Lemma62.CompletedTools

section pairs
variable {E E' : Type*} [NormedAddCommGroup E] [NormedAddCommGroup E']

lemma pair_norm_sq (x : WithLp 2 (E × E')) :
    ‖(WithLp.ofLp x).1‖ ^ 2 + ‖(WithLp.ofLp x).2‖ ^ 2 = ‖x‖ ^ 2 :=
  (WithLp.prod_norm_sq_eq_of_L2 x).symm

lemma continuous_pair_fst : Continuous fun x : WithLp 2 (E × E') => (WithLp.ofLp x).1 :=
  continuous_fst.comp (WithLp.prod_continuous_ofLp 2 E E')

lemma continuous_pair_snd : Continuous fun x : WithLp 2 (E × E') => (WithLp.ofLp x).2 :=
  continuous_snd.comp (WithLp.prod_continuous_ofLp 2 E E')

lemma memLp_pair {μ : Measure ℝ} {u : ℝ → WithLp 2 (E × E')} (hu : MemLp u 2 μ) :
    MemLp (fun r => (WithLp.ofLp (u r)).1) 2 μ ∧ MemLp (fun r => (WithLp.ofLp (u r)).2) 2 μ := by
  refine ⟨hu.mono (continuous_pair_fst.comp_aestronglyMeasurable hu.aestronglyMeasurable)
      (ae_of_all _ fun r => ?_),
    hu.mono (continuous_pair_snd.comp_aestronglyMeasurable hu.aestronglyMeasurable)
      (ae_of_all _ fun r => ?_)⟩
  · refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [← pair_norm_sq (u r)]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [← pair_norm_sq (u r)]
    exact le_add_of_nonneg_left (sq_nonneg _)

end pairs

/-- The point of `[0, t]` next to `τ`. -/
noncomputable def clampPt {t : ℝ} (ht : 0 < t) (τ : ℝ) : Set.Icc (0 : ℝ) t :=
  ⟨clampT t τ, clampT_mem ht τ⟩

lemma clampPt_eq {t : ℝ} (ht : 0 < t) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) t) :
    clampPt ht τ = ⟨τ, hτ⟩ := by
  refine Subtype.ext ?_
  change clampT t τ = τ
  unfold clampT
  rw [min_eq_right hτ.2, max_eq_right hτ.1]

lemma continuous_clampPt {t : ℝ} (ht : 0 < t) : Continuous (clampPt ht) :=
  Continuous.subtype_mk (by unfold clampT; fun_prop) _

/-- The clamped curve is a curve solution. -/
theorem isCurveSolution_of_pair {G κ t δ : ℝ} {g : ℝ → Vec3 → Vec3 → ℝ} (ht : 0 < t)
    (hG0 : ∀ τ, GB G (g (clampT t (t - τ)))) (hGj : ∀ τ j, GB G (gradX (g (clampT t (t - τ))) j))
    (d : AdjointDataSpace κ t δ) (x : Set.Icc (0 : ℝ) t → EnergyAmbient) (hx : Continuous x)
    (y : ℝ → DissAmbient) (hy : MemLp y 2 (timeVol t))
    (hinit : (WithLp.ofLp (x ⟨0, ⟨le_rfl, ht.le⟩⟩)).1 = dataM d ∧
      (WithLp.ofLp (x ⟨0, ⟨le_rfl, ht.le⟩⟩)).2 = dataq d)
    (hgraph : ∀ᵐ r ∂(timeVol t),
      ι_M (WithLp.ofLp (y r)).1 = Q1L niceW_M (WithLp.ofLp (x ⟨clampT t r, clampT_mem ht r⟩)).1 ∧
      ι0_varpi (WithLp.ofLp (y r)).2 = (WithLp.ofLp (x ⟨clampT t r, clampT_mem ht r⟩)).2 ∧
      Q1L niceW_freqM (WithLp.ofLp (y r)).1 = (WithLp.ofLp (y r)).1)
    (hweakM : ∀ (w : VM1) (τ₁ τ₂ : ℝ) (h1 : 0 ≤ τ₁) (h12 : τ₁ ≤ τ₂) (h2 : τ₂ ≤ t),
      inner ℝ (sh1L continuous_unitMaxwellian (τ₂ / κ)
          (WithLp.ofLp (x ⟨τ₂, ⟨h1.trans h12, h2⟩⟩)).1) (ι_M w) -
        inner ℝ (sh1L continuous_unitMaxwellian (τ₁ / κ)
          (WithLp.ofLp (x ⟨τ₁, ⟨h1, h12.trans h2⟩⟩)).1) (ι_M w) +
        ∫ r in Set.Icc τ₁ τ₂, form0 collW_M κ (hG0 r) (hGj r) (WithLp.ofLp (y r)).1
          (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w) =
        ∫ r in Set.Icc τ₁ τ₂,
          (inner ℝ ((dataPR d : ℝ → HM1) r) (sh1L continuous_unitMaxwellian (-r / κ) (ι_M w)) +
            κ⁻¹ * dualPairVM1 ((dataQM d : ℝ → VMDual1) r)
              (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w)))
    (hweakq : ∀ (w : Vvarpi) (τ₁ τ₂ : ℝ) (h1 : 0 ≤ τ₁) (h12 : τ₁ ≤ τ₂) (h2 : τ₂ ≤ t),
      inner ℝ (shL continuous_halfMaxwellian (τ₂ / κ)
          (WithLp.ofLp (x ⟨τ₂, ⟨h1.trans h12, h2⟩⟩)).2) (ι0_varpi w) -
        inner ℝ (shL continuous_halfMaxwellian (τ₁ / κ)
          (WithLp.ofLp (x ⟨τ₁, ⟨h1, h12.trans h2⟩⟩)).2) (ι0_varpi w) +
        ∫ r in Set.Icc τ₁ τ₂, form2 κ (hG0 r) (WithLp.ofLp (y r)).2
          (shL continuous_freq_mul_halfMaxwellian (-r / κ) w) =
        ∫ r in Set.Icc τ₁ τ₂,
          Real.sqrt δ * (κ⁻¹ * inner ℝ
              (commL (WithLp.ofLp (x ⟨clampT t r, clampT_mem ht r⟩)).1)
              (shL continuous_halfMaxwellian (-r / κ) (ι0_varpi w)) +
            κ⁻¹ * dualPairVvarpi ((dataQV d : ℝ → VvarpiDual) r)
              (shL continuous_freq_mul_halfMaxwellian (-r / κ) w))) :
    IsCurveSolution hG0 hGj d (fun τ => (WithLp.ofLp (x (clampPt ht τ))).1)
      (fun τ => (WithLp.ofLp (x (clampPt ht τ))).2) (fun r => (WithLp.ofLp (y r)).1)
      (fun r => (WithLp.ofLp (y r)).2) := by
  have hc : Continuous fun τ => x (clampPt ht τ) := hx.comp (continuous_clampPt ht)
  have h0 : x (clampPt ht 0) = x ⟨0, ⟨le_rfl, ht.le⟩⟩ := congrArg x (clampPt_eq ht ⟨le_rfl, ht.le⟩)
  exact
    { contM := (continuous_pair_fst.comp hc).continuousOn
      contq := (continuous_pair_snd.comp hc).continuousOn
      memM := (memLp_pair hy).1
      memq := (memLp_pair hy).2
      initM := (congrArg (fun z : EnergyAmbient => (WithLp.ofLp z).1) h0).trans hinit.1
      initq := (congrArg (fun z : EnergyAmbient => (WithLp.ofLp z).2) h0).trans hinit.2
      graphM := hgraph.mono fun r hr => hr.1
      graphq := hgraph.mono fun r hr => hr.2.1
      idemM := hgraph.mono fun r hr => hr.2.2
      weakM := fun w τ₁ τ₂ h1 h12 h2 => by
        rw [clampPt_eq ht ⟨h1, h12.trans h2⟩, clampPt_eq ht ⟨h1.trans h12, h2⟩]
        exact hweakM w τ₁ τ₂ h1 h12 h2
      weakq := fun w τ₁ τ₂ h1 h12 h2 => by
        have e1 : (WithLp.ofLp (x (clampPt ht τ₁))).2 = (WithLp.ofLp (x ⟨τ₁, h1, h12.trans h2⟩)).2 :=
          congrArg (fun s => (WithLp.ofLp (x s)).2) (clampPt_eq ht ⟨h1, h12.trans h2⟩)
        have e2 : (WithLp.ofLp (x (clampPt ht τ₂))).2 = (WithLp.ofLp (x ⟨τ₂, h1.trans h12, h2⟩)).2 :=
          congrArg (fun s => (WithLp.ofLp (x s)).2) (clampPt_eq ht ⟨h1.trans h12, h2⟩)
        refine Eq.trans ?_ (hweakq w τ₁ τ₂ h1 h12 h2)
        exact congrArg₂ (fun a b : Hvarpi =>
          inner ℝ (shL continuous_halfMaxwellian (τ₂ / κ) a) (ι0_varpi w) -
            inner ℝ (shL continuous_halfMaxwellian (τ₁ / κ) b) (ι0_varpi w) +
            ∫ r in Set.Icc τ₁ τ₂, form2 κ (hG0 r) (WithLp.ofLp (y r)).2
              (shL continuous_freq_mul_halfMaxwellian (-r / κ) w)) e2 e1 }

/-- The curves read off from a continuous curve `x` in `X` on `[0, t]` and its dissipation `y`. -/
theorem curve_theory_of_pair {G κ t δ B : ℝ} {g : ℝ → Vec3 → Vec3 → ℝ} (ht : 0 < t)
    (hG0 : ∀ τ, GB G (g (clampT t (t - τ)))) (hGj : ∀ τ j, GB G (gradX (g (clampT t (t - τ))) j))
    (d : AdjointDataSpace κ t δ) (x : Set.Icc (0 : ℝ) t → EnergyAmbient) (hx : Continuous x)
    (y : ℝ → DissAmbient) (hy : MemLp y 2 (timeVol t))
    (hinit : (WithLp.ofLp (x ⟨0, ⟨le_rfl, ht.le⟩⟩)).1 = dataM d ∧
      (WithLp.ofLp (x ⟨0, ⟨le_rfl, ht.le⟩⟩)).2 = dataq d)
    (hX : ∀ τ, x τ ∈ EnergySpaceX δ)
    (hgraph : ∀ᵐ r ∂(timeVol t),
      ι_M (WithLp.ofLp (y r)).1 = Q1L niceW_M (WithLp.ofLp (x ⟨clampT t r, clampT_mem ht r⟩)).1 ∧
      ι0_varpi (WithLp.ofLp (y r)).2 = (WithLp.ofLp (x ⟨clampT t r, clampT_mem ht r⟩)).2 ∧
      Q1L niceW_freqM (WithLp.ofLp (y r)).1 = (WithLp.ofLp (y r)).1)
    (hbound : ∀ τ, ‖x τ‖ ^ 2 + (κ ^ 2)⁻¹ * (∫ r in Set.Icc (0 : ℝ) t, ‖y r‖ ^ 2) ≤ B)
    (hweakM : ∀ (w : VM1) (τ₁ τ₂ : ℝ) (h1 : 0 ≤ τ₁) (h12 : τ₁ ≤ τ₂) (h2 : τ₂ ≤ t),
      inner ℝ (sh1L continuous_unitMaxwellian (τ₂ / κ)
          (WithLp.ofLp (x ⟨τ₂, ⟨h1.trans h12, h2⟩⟩)).1) (ι_M w) -
        inner ℝ (sh1L continuous_unitMaxwellian (τ₁ / κ)
          (WithLp.ofLp (x ⟨τ₁, ⟨h1, h12.trans h2⟩⟩)).1) (ι_M w) +
        ∫ r in Set.Icc τ₁ τ₂, form0 collW_M κ (hG0 r) (hGj r) (WithLp.ofLp (y r)).1
          (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w) =
        ∫ r in Set.Icc τ₁ τ₂,
          (inner ℝ ((dataPR d : ℝ → HM1) r) (sh1L continuous_unitMaxwellian (-r / κ) (ι_M w)) +
            κ⁻¹ * dualPairVM1 ((dataQM d : ℝ → VMDual1) r)
              (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w)))
    (hweakq : ∀ (w : Vvarpi) (τ₁ τ₂ : ℝ) (h1 : 0 ≤ τ₁) (h12 : τ₁ ≤ τ₂) (h2 : τ₂ ≤ t),
      inner ℝ (shL continuous_halfMaxwellian (τ₂ / κ)
          (WithLp.ofLp (x ⟨τ₂, ⟨h1.trans h12, h2⟩⟩)).2) (ι0_varpi w) -
        inner ℝ (shL continuous_halfMaxwellian (τ₁ / κ)
          (WithLp.ofLp (x ⟨τ₁, ⟨h1, h12.trans h2⟩⟩)).2) (ι0_varpi w) +
        ∫ r in Set.Icc τ₁ τ₂, form2 κ (hG0 r) (WithLp.ofLp (y r)).2
          (shL continuous_freq_mul_halfMaxwellian (-r / κ) w) =
        ∫ r in Set.Icc τ₁ τ₂,
          Real.sqrt δ * (κ⁻¹ * inner ℝ
              (commL (WithLp.ofLp (x ⟨clampT t r, clampT_mem ht r⟩)).1)
              (shL continuous_halfMaxwellian (-r / κ) (ι0_varpi w)) +
            κ⁻¹ * dualPairVvarpi ((dataQV d : ℝ → VvarpiDual) r)
              (shL continuous_freq_mul_halfMaxwellian (-r / κ) w)))
    (huniq : ∀ (hM' : ℝ → HM1) (hq' : ℝ → Hvarpi) (dM' : ℝ → VM1) (dq' : ℝ → Vvarpi),
      IsCurveSolution hG0 hGj d hM' hq' dM' dq' →
      (∀ τ : Set.Icc (0 : ℝ) t,
        hM' τ.1 = (WithLp.ofLp (x τ)).1 ∧ hq' τ.1 = (WithLp.ofLp (x τ)).2) ∧
      ∀ᵐ r ∂(timeVol t), dM' r = (WithLp.ofLp (y r)).1 ∧ dq' r = (WithLp.ofLp (y r)).2) :
    ∃ (hM : ℝ → HM1) (hq : ℝ → Hvarpi) (dM : ℝ → VM1) (dq : ℝ → Vvarpi),
      IsCurveSolution hG0 hGj d hM hq dM dq ∧
      (∀ τ ∈ Set.Icc (0 : ℝ) t,
        (WithLp.toLp 2 (hM τ, hq τ) : EnergyAmbient) ∈ EnergySpaceX δ) ∧
      (∀ τ ∈ Set.Icc (0 : ℝ) t, ‖hM τ‖ ^ 2 + ‖hq τ‖ ^ 2 +
        (κ ^ 2)⁻¹ * ∫ r in Set.Icc (0 : ℝ) t, (‖dM r‖ ^ 2 + ‖dq r‖ ^ 2) ≤ B) ∧
      ∀ (hM' : ℝ → HM1) (hq' : ℝ → Hvarpi) (dM' : ℝ → VM1) (dq' : ℝ → Vvarpi),
        IsCurveSolution hG0 hGj d hM' hq' dM' dq' →
        (∀ τ ∈ Set.Icc (0 : ℝ) t, hM' τ = hM τ ∧ hq' τ = hq τ) ∧
          ∀ᵐ r ∂(timeVol t), dM' r = dM r ∧ dq' r = dq r := by
  refine ⟨_, _, _, _, isCurveSolution_of_pair ht hG0 hGj d x hx y hy hinit hgraph hweakM hweakq,
    fun τ _ => hX (clampPt ht τ), fun τ _ => ?_, fun hM' hq' dM' dq' hS => ?_⟩
  · refine le_trans (le_of_eq ?_) (hbound (clampPt ht τ))
    exact congrArg₂ (· + ·) (pair_norm_sq _)
      (congrArg _ (integral_congr_ae (ae_of_all _ fun r => pair_norm_sq _)))
  · have h := huniq hM' hq' dM' dq' hS
    refine ⟨fun τ hτ => ?_, h.2⟩
    have e := clampPt_eq ht hτ
    exact ⟨(h.1 ⟨τ, hτ⟩).1.trans (congrArg (fun s => (WithLp.ofLp (x s)).1) e.symm),
      (h.1 ⟨τ, hτ⟩).2.trans (congrArg (fun s => (WithLp.ofLp (x s)).2) e.symm)⟩

/-- The completed theorem for curve solutions. -/
theorem exists_curve_solution_theory {T G C_F : ℝ} (hT : 0 < T) (hG : 0 ≤ G) (hCF : 0 ≤ C_F)
    (hLions : Assembly.LionsTripleInput) :
    ∃ δ κ₀ C : ℝ, 0 < δ ∧ 0 < κ₀ ∧ 1 ≤ C ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∀ F g : ℝ → Vec3 → Vec3 → ℝ, Assembly.IsTheorem41Background T G C_F κ F g →
      ∀ t : ℝ, 0 < t → t ≤ T →
      ∃ (hG0 : ∀ τ, GB G (g (clampT t (t - τ)))) (hGj : ∀ τ j, GB G (gradX (g (clampT t (t - τ))) j)),
      ∀ d : AdjointDataSpace κ t δ,
        ∃ (hM : ℝ → HM1) (hq : ℝ → Hvarpi) (dM : ℝ → VM1) (dq : ℝ → Vvarpi),
          IsCurveSolution hG0 hGj d hM hq dM dq ∧
          (∀ τ ∈ Set.Icc (0 : ℝ) t,
            (WithLp.toLp 2 (hM τ, hq τ) : EnergyAmbient) ∈ EnergySpaceX δ) ∧
          (∀ τ ∈ Set.Icc (0 : ℝ) t, ‖hM τ‖ ^ 2 + ‖hq τ‖ ^ 2 +
            (κ ^ 2)⁻¹ * ∫ r in Set.Icc (0 : ℝ) t, (‖dM r‖ ^ 2 + ‖dq r‖ ^ 2) ≤ C * ‖d‖ ^ 2) ∧
          ∀ (hM' : ℝ → HM1) (hq' : ℝ → Hvarpi) (dM' : ℝ → VM1) (dq' : ℝ → Vvarpi),
            IsCurveSolution hG0 hGj d hM' hq' dM' dq' →
            (∀ τ ∈ Set.Icc (0 : ℝ) t, hM' τ = hM τ ∧ hq' τ = hq τ) ∧
              ∀ᵐ r ∂(timeVol t), dM' r = dM r ∧ dq' r = dq r := by
  refine Exists.elim (TopStatement.lemma_6_2_two_weight_adjoint_energy_and_variance hT hG hCF hLions)
    fun δ h => h.elim fun C_T h => h.elim fun κ₀ h => h.elim fun C_br h => h.elim fun C_emb h => ?_
  refine ⟨δ, κ₀, max 1 (2 * C_T), h.1, h.2.2.1, le_max_left _ _, fun κ hκ hκle F g hBG t ht htT => ?_⟩
  refine Exists.elim (h.2.2.2.2.2 κ hκ hκle F g hBG) fun S_of_t hS => ?_
  refine Exists.elim (hS.1 t ht htT).2.2 fun U hU => ?_
  refine ⟨fun τ => gb_of_continuous hBG.2.2.2.1 (clampT t (t - τ))
      (hBG.2.2.2.2.2.2.1 (clampT t (t - τ))
        ⟨(clampT_mem ht (t - τ)).1, (clampT_mem ht (t - τ)).2.trans htT⟩),
    fun τ j => gb_of_continuous (g := fun s => gradX (g s) j) (hBG.2.2.2.2.2.1 j) (clampT t (t - τ))
      (hBG.2.2.2.2.2.2.2 (clampT t (t - τ))
        ⟨(clampT_mem ht (t - τ)).1, (clampT_mem ht (t - τ)).2.trans htT⟩ j), fun d => ?_⟩
  have h1 := hU.1.2.1 d
  have h2 := hU.1.2.2.1 d
  have h3 := hU.1.2.2.2.1 d
  have h4 := hU.1.2.2.2.2.1 d
  have h5 := hU.1.2.2.2.2.2.1 d
  have h6 := hU.1.2.2.2.2.2.2.1 d
  have h7 := hU.1.2.2.2.2.2.2.2 d
  clear hU hS h
  refine curve_theory_of_pair ht _ _ d (fun τ => (WithLp.ofLp (U d)).1 τ)
    (WithLp.ofLp (U d)).1.continuous (((WithLp.ofLp (U d)).2 : ℝ → DissAmbient)) (Lp.memLp _)
    ⟨congrArg (fun x : EnergyAmbient => (WithLp.ofLp x).1) h1,
      congrArg (fun x : EnergyAmbient => (WithLp.ofLp x).2) h1⟩ h2
    (h3.mono fun r hr => ⟨hr.1, hr.2.1, hr.2.2.1⟩)
    (fun τ => (h4 τ).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))) h5 h6
    fun hM' hq' dM' dq' hS => h7 hM' hq' dM' dq' hS.contM hS.contq hS.memM hS.memq hS.initM hS.initq
      hS.graphM hS.graphq hS.idemM hS.weakM hS.weakq

end HardSphereFluctuations.Lemma62.FunctionSolutions
