-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.CurveTheory
public import HardSphereFluctuations.Lemma62.DataRepresentation
public import HardSphereFluctuations.Lemma62.FormToWeak
public import HardSphereFluctuations.Lemma62.WeakToForm
public import HardSphereFluctuations.Lemma62.WeakToFormQ
public import HardSphereFluctuations.Lemma62.FieldFeatures
import HardSphereFluctuations.Lemma62.AdjointQProjection_Pair

@[expose] public section

/-!
# Existence, uniqueness and the two-weight estimate for energy solutions as functions
-/

namespace HardSphereFluctuations.Lemma62.FunctionSolutions

open scoped BigOperators ENNReal
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Spaces
open HardSphereFluctuations.Lemma62.Operators HardSphereFluctuations.Lemma62.EnergySpaces
open HardSphereFluctuations.Lemma62.SolutionAndVariance HardSphereFluctuations.Lemma62.QProjection

/-! ### Reversal of time -/

theorem measurePreserving_reverse (t : ℝ) :
    MeasurePreserving (fun s : ℝ => t - s) (timeVol t) (timeVol t) := by
  have h := (Measure.measurePreserving_sub_left (volume : Measure ℝ) t).restrict_preimage
    (measurableSet_Icc (a := (0 : ℝ)) (b := t))
  rwa [Set.preimage_const_sub_Icc, sub_self, sub_zero] at h

theorem lintegral_reverse (t : ℝ) (φ : ℝ → ℝ≥0∞) :
    ∫⁻ s in Set.Icc (0 : ℝ) t, φ (t - s) = ∫⁻ s in Set.Icc (0 : ℝ) t, φ s :=
  (measurePreserving_reverse t).lintegral_comp_emb (MeasurableEquiv.subLeft t).measurableEmbedding φ

theorem mem_reverse {t s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) t) : t - s ∈ Set.Icc (0 : ℝ) t :=
  ⟨by linarith [hs.2], by linarith [hs.1]⟩

/-! ### Energy and dissipation of a represented function -/

theorem RepresentsCurve.energy_eq {t δ : ℝ} (hδ : 0 < δ) {h : ℝ → Vec3 → Vec3 → ℝ} {hM : ℝ → HM1}
    {hq : ℝ → Hvarpi} {dM : ℝ → VM1} {dq : ℝ → Vvarpi} (hr : RepresentsCurve t δ h hM hq dM dq)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) t) :
    adjointEnergy δ (h s) = ENNReal.ofReal (‖hM (t - s)‖ ^ 2 + ‖hq (t - s)‖ ^ 2) := by
  have h1 := hr.repM (t - s) (mem_reverse hs)
  have h2 := hr.repq (t - s) (mem_reverse hs)
  simp only [sub_sub_cancel] at h1 h2
  exact adjointEnergy_eq hδ _ _ h1 h2

theorem RepresentsCurve.lintegral_dissipation {t δ : ℝ} (hδ : 0 < δ) {h : ℝ → Vec3 → Vec3 → ℝ}
    {hM : ℝ → HM1} {hq : ℝ → Hvarpi} {dM : ℝ → VM1} {dq : ℝ → Vvarpi}
    (hr : RepresentsCurve t δ h hM hq dM dq) (hdM : MemLp dM 2 (timeVol t))
    (hdq : MemLp dq 2 (timeVol t)) :
    ∫⁻ s in Set.Icc (0 : ℝ) t, adjointDissipation δ (h s) =
      ENNReal.ofReal (∫ r in Set.Icc (0 : ℝ) t, (‖dM r‖ ^ 2 + ‖dq r‖ ^ 2)) := by
  rw [← lintegral_reverse t fun s => adjointDissipation δ (h s),
    ofReal_integral_eq_lintegral_ofReal (f := fun r => ‖dM r‖ ^ 2 + ‖dq r‖ ^ 2)
      (hdM.norm.integrable_sq.add hdq.norm.integrable_sq)
      (ae_of_all _ fun r => add_nonneg (sq_nonneg _) (sq_nonneg _))]
  refine lintegral_congr_ae ?_
  filter_upwards [hr.repdM, hr.repdq] with r h1 h2
  exact adjointDissipation_eq hδ _ _ h1 h2

/-- The energy of a difference of two functions in terms of their classes. -/
theorem adjointEnergy_sub_eq {δ : ℝ} (hδ : 0 < δ) {h k : Vec3 → Vec3 → ℝ} {u w : HM1} {q r : Hvarpi}
    (hu : (c0 continuous_unitMaxwellian u : Vec3 × Vec3 → ℝ) =ᵐ[phM] Function.uncurry h)
    (hw : (c0 continuous_unitMaxwellian w : Vec3 × Vec3 → ℝ) =ᵐ[phM] Function.uncurry k)
    (hq : (q : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => Real.sqrt δ * projOrthXV h p.1 p.2)
    (hr : (r : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => Real.sqrt δ * projOrthXV k p.1 p.2) :
    adjointEnergy δ (fun x v => h x v - k x v) = ENNReal.ofReal (‖u - w‖ ^ 2 + ‖q - r‖ ^ 2) := by
  have hM := continuous_unitMaxwellian
  have hsub : (c0 hM (u - w) : Vec3 × Vec3 → ℝ) =ᵐ[phM]
      Function.uncurry fun x v => h x v - k x v := by
    rw [map_sub]
    filter_upwards [coe_sub_ae hM unitMaxwellian_pos (c0 hM u) (c0 hM w), hu, hw] with p h1 h2 h3
    rw [h1, h2, h3]
    rfl
  refine adjointEnergy_eq hδ _ _ hsub ?_
  have e1 := QL_coe_of niceW_M (U := fun x v => h x v - k x v) hsub
  rw [map_sub, map_sub] at e1
  filter_upwards [coe_sub_ae continuous_halfMaxwellian halfMaxwellian_pos q r, hq, hr, e1,
    coe_sub_ae hM unitMaxwellian_pos (QL niceW_M (c0 hM u)) (QL niceW_M (c0 hM w)),
    QL_coe_of niceW_M hu, QL_coe_of niceW_M hw] with p h1 h2 h3 h4 h5 h6 h7
  rw [h1, h2, h3, ← mul_sub, ← h6, ← h7, ← h5, h4]

/-- The function of a curve solution is an energy solution. -/
theorem isEnergySolution_of_curve {T G C_F κ t δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ) (ht : 0 < t)
    (htT : t ≤ T) {F g : ℝ → Vec3 → Vec3 → ℝ} (hBG : Assembly.IsTheorem41Background T G C_F κ F g)
    {hG0 : ∀ τ, GB G (g (clampT t (t - τ)))} {hGj : ∀ τ j, GB G (gradX (g (clampT t (t - τ))) j)}
    {d : AdjointDataSpace κ t δ} {f : Vec3 → Vec3 → ℝ} {R h : ℝ → Vec3 → Vec3 → ℝ}
    {hM : ℝ → HM1} {hq : ℝ → Hvarpi} {dM : ℝ → VM1} {dq : ℝ → Vvarpi}
    (hR : IsMeasurableOn t R) (hh : IsMeasurableOn t h) (hd : RepresentsData f R d)
    (hS : IsCurveSolution hG0 hGj d hM hq dM dq) (hr : RepresentsCurve t δ h hM hq dM dq) :
    IsEnergySolution κ t δ F f R h := by
  refine ⟨hh, fun s hs => ?_, fun s₀ hs₀ => ?_, ?_, ?_, fun φ hφ s₁ s₂ h1 h12 h2 =>
    weak_of_curve hκ ht htT hBG hR hh hd hS hr hφ h1 h12 h2⟩
  · rw [hr.energy_eq hδ hs]
    exact ENNReal.ofReal_lt_top
  · have hmaps : MapsTo (fun s : ℝ => t - s) (Set.Icc (0 : ℝ) t) (Set.Icc (0 : ℝ) t) :=
      fun s hs => mem_reverse hs
    have hcr : ContinuousOn (fun s : ℝ => t - s) (Set.Icc (0 : ℝ) t) := by fun_prop
    have h1 := (((hS.contM.comp hcr hmaps).sub continuousOn_const).norm.pow 2).add
      (((hS.contq.comp hcr hmaps).sub continuousOn_const).norm.pow 2)
        (f := fun s => ‖hM (t - s) - hM (t - s₀)‖ ^ 2) (g := fun s => ‖hq (t - s) - hq (t - s₀)‖ ^ 2)
    have h2 : Tendsto (fun s => ENNReal.ofReal
        (‖hM (t - s) - hM (t - s₀)‖ ^ 2 + ‖hq (t - s) - hq (t - s₀)‖ ^ 2))
        (𝓝[Set.Icc (0 : ℝ) t] s₀) (𝓝 0) := by
      have h3 := ENNReal.tendsto_ofReal (h1 s₀ hs₀).tendsto
      have e : ENNReal.ofReal
          (‖hM (t - s₀) - hM (t - s₀)‖ ^ 2 + ‖hq (t - s₀) - hq (t - s₀)‖ ^ 2) = 0 := by simp
      rw [← e]
      exact h3
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have a1 := hr.repM (t - s) (mem_reverse hs)
    have a2 := hr.repq (t - s) (mem_reverse hs)
    have b1 := hr.repM (t - s₀) (mem_reverse hs₀)
    have b2 := hr.repq (t - s₀) (mem_reverse hs₀)
    simp only [sub_sub_cancel] at a1 a2 b1 b2
    exact (adjointEnergy_sub_eq hδ a1 b1 a2 b2).symm
  · rw [hr.lintegral_dissipation hδ hS.memM hS.memq]
    exact ENNReal.ofReal_lt_top
  · have h1 := hr.repM 0 ⟨le_rfl, ht.le⟩
    simp only [sub_zero] at h1
    rw [hS.initM] at h1
    exact h1.symm.trans hd.initM

/-- Reversal of time in the dissipation integral and the supremum of the energy. -/
theorem estimate_of_represents {κ t δ C D : ℝ} (hδ : 0 < δ) (ht : 0 < t)
    {h : ℝ → Vec3 → Vec3 → ℝ} {hM : ℝ → HM1} {hq : ℝ → Hvarpi} {dM : ℝ → VM1} {dq : ℝ → Vvarpi}
    (hr : RepresentsCurve t δ h hM hq dM dq) (hdM : MemLp dM 2 (timeVol t))
    (hdq : MemLp dq 2 (timeVol t))
    (hb : ∀ τ ∈ Set.Icc (0 : ℝ) t, ‖hM τ‖ ^ 2 + ‖hq τ‖ ^ 2 +
      (κ ^ 2)⁻¹ * ∫ r in Set.Icc (0 : ℝ) t, (‖dM r‖ ^ 2 + ‖dq r‖ ^ 2) ≤ C * D) (hC : 0 ≤ C) :
    (⨆ s ∈ Set.Icc (0 : ℝ) t, adjointEnergy δ (h s)) +
        ENNReal.ofReal (κ ^ 2)⁻¹ * ∫⁻ s in Set.Icc (0 : ℝ) t, adjointDissipation δ (h s) ≤
      ENNReal.ofReal C * ENNReal.ofReal D := by
  have hI : 0 ≤ ∫ r in Set.Icc (0 : ℝ) t, (‖dM r‖ ^ 2 + ‖dq r‖ ^ 2) :=
    integral_nonneg fun r => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hκ2 : 0 ≤ (κ ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg κ)
  have hne : (Set.Icc (0 : ℝ) t).Nonempty := ⟨0, le_rfl, ht.le⟩
  rw [hr.lintegral_dissipation hδ hdM hdq, ENNReal.biSup_add hne,
    ← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_mul hκ2]
  refine iSup₂_le fun s hs => ?_
  rw [hr.energy_eq hδ hs, ← ENNReal.ofReal_add (add_nonneg (sq_nonneg _) (sq_nonneg _))
    (mul_nonneg hκ2 hI)]
  exact ENNReal.ofReal_le_ofReal (hb _ (mem_reverse hs))

/-- If `u` is the class of `h` in `H_M^1` and `w` the class of `Q h` in `V_M^1`, then `w = Q u`. -/
theorem graph_of_classes {h : Vec3 → Vec3 → ℝ} {u : HM1} {w : VM1}
    (hu : (c0 continuous_unitMaxwellian u : Vec3 × Vec3 → ℝ) =ᵐ[phM] Function.uncurry h)
    (hw : (c0 continuous_freq_mul_unitMaxwellian w : Vec3 × Vec3 → ℝ) =ᵐ[phM]
      fun p => projOrthXV h p.1 p.2) : ι_M w = Q1L niceW_M u := by
  refine hw1_ext_c0 _ unitMaxwellian_pos ?_
  have h1 : (c0 continuous_unitMaxwellian (ι_M w) : Vec3 × Vec3 → ℝ) =ᵐ[phM]
      fun p => projOrthXV h p.1 p.2 := (ι_M_comp0 w).trans hw
  have h2 : (QL niceW_M (c0 continuous_unitMaxwellian u) : Vec3 × Vec3 → ℝ) =ᵐ[phM]
      fun p => projOrthXV h p.1 p.2 := QL_coe_of niceW_M hu
  have h3 : c0 continuous_unitMaxwellian (Q1L niceW_M u) =
      QL niceW_M (c0 continuous_unitMaxwellian u) := Q1L_comp0 niceW_M u
  rw [h3]
  exact h1.trans h2.symm

/-- `Q w = w` for an element `w` of `V_M^1` that equals `Q u` in `H_M^1`. -/
theorem idem_of_graph {u : HM1} {w : VM1} (h : ι_M w = Q1L niceW_M u) : Q1L niceW_freqM w = w := by
  refine ι_M_injective ?_
  rw [ι_M_Q, h]
  have hP := P1L_Q1L u
  have h1 : Q1L niceW_M (Q1L niceW_M u) = Q1L niceW_M u - P1L niceW_M (Q1L niceW_M u) := rfl
  rw [h1, hP, sub_zero]

/-- Every energy solution is the curve solution of its data. -/
theorem exists_curveSolution_of_solution {T G C_F κ t δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ) (ht : 0 < t)
    (htT : t ≤ T) {F g : ℝ → Vec3 → Vec3 → ℝ} (hBG : Assembly.IsTheorem41Background T G C_F κ F g)
    (hG0 : ∀ τ, GB G (g (clampT t (t - τ)))) (hGj : ∀ τ j, GB G (gradX (g (clampT t (t - τ))) j))
    {d : AdjointDataSpace κ t δ} {f : Vec3 → Vec3 → ℝ} {R h : ℝ → Vec3 → Vec3 → ℝ}
    (hR : IsMeasurableOn t R) (hcost : adjointSourceCost κ t R < ⊤) (hd : RepresentsData f R d)
    (hh : IsEnergySolution κ t δ F f R h) :
    ∃ (hM : ℝ → HM1) (hq : ℝ → Hvarpi) (dM : ℝ → VM1) (dq : ℝ → Vvarpi),
      RepresentsCurve t δ h hM hq dM dq ∧ IsCurveSolution hG0 hGj d hM hq dM dq := by
  obtain ⟨hM, hq, dM, dq, hr, hcM, hcq, hdM, hdq⟩ := exists_curve_of_solution ht hδ hh
  refine ⟨hM, hq, dM, dq, hr, ⟨hcM, hcq, hdM, hdq, ?_, ?_, ?_, ?_, ?_,
    fun w τ₁ τ₂ h1 h12 h2 =>
      weakM_of_solution hκ hδ ht htT hBG hG0 hGj hR hcost hd hh hr hcM hdM w h1 h12 h2,
    fun w τ₁ τ₂ h1 h12 h2 =>
      weakq_of_solution hκ hδ ht htT hBG hG0 hR hcost hd hh hr hcM hcq hdq w h1 h12 h2⟩⟩
  · have h1 := hr.repM 0 ⟨le_rfl, ht.le⟩
    simp only [sub_zero] at h1
    exact hw1_ext_c0 _ unitMaxwellian_pos (h1.trans (hh.terminal.trans hd.initM.symm))
  · have h1 := hr.repq 0 ⟨le_rfl, ht.le⟩
    simp only [sub_zero] at h1
    have h2 : (fun p : Vec3 × Vec3 => Real.sqrt δ * projOrthXV (h t) p.1 p.2) =ᵐ[phM]
        fun p => Real.sqrt δ * projOrthXV f p.1 p.2 :=
      (projOrthXV_congr hh.terminal).mono fun p hp => congrArg (Real.sqrt δ * ·) hp
    exact HW_ext (h1.trans (h2.trans hd.initq.symm))
  · filter_upwards [hr.repdM, ae_restrict_mem measurableSet_Icc] with r h1 hmem
    exact graph_of_classes (hr.repM r hmem) h1
  · filter_upwards [hr.repdq, ae_restrict_mem measurableSet_Icc] with r h1 hmem
    exact HW_ext ((ι0_coe _).trans (h1.trans (hr.repq r hmem).symm))
  · filter_upwards [hr.repdM, ae_restrict_mem measurableSet_Icc] with r h1 hmem
    exact idem_of_graph (graph_of_classes (hr.repM r hmem) h1)

/-- Two functions that represent the same curve agree at every time up to null sets. -/
theorem ae_eq_of_represents {t δ : ℝ} {h h' : ℝ → Vec3 → Vec3 → ℝ} {hM hM' : ℝ → HM1}
    {hq hq' : ℝ → Hvarpi} {dM dM' : ℝ → VM1} {dq dq' : ℝ → Vvarpi}
    (hr : RepresentsCurve t δ h hM hq dM dq) (hr' : RepresentsCurve t δ h' hM' hq' dM' dq')
    (he : ∀ τ ∈ Set.Icc (0 : ℝ) t, hM τ = hM' τ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) t) :
    Function.uncurry (h s) =ᵐ[phM] Function.uncurry (h' s) := by
  have hτ : t - s ∈ Set.Icc (0 : ℝ) t := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hts : t - (t - s) = s := sub_sub_cancel t s
  have h1 := hr.repM (t - s) hτ
  have h2 := hr'.repM (t - s) hτ
  have e : (c0 continuous_unitMaxwellian (hM (t - s)) : Vec3 × Vec3 → ℝ) =
      (c0 continuous_unitMaxwellian (hM' (t - s)) : Vec3 × Vec3 → ℝ) :=
    congrArg (fun x : HM1 => (c0 continuous_unitMaxwellian x : Vec3 × Vec3 → ℝ)) (he _ hτ)
  have e1 : Function.uncurry (h (t - (t - s))) = Function.uncurry (h s) :=
    congrArg (fun r => Function.uncurry (h r)) hts
  have e2 : Function.uncurry (h' (t - (t - s))) = Function.uncurry (h' s) :=
    congrArg (fun r => Function.uncurry (h' r)) hts
  exact (Filter.EventuallyEq.of_eq e1.symm).trans
    (h1.symm.trans ((Filter.EventuallyEq.of_eq e).trans
      (h2.trans (Filter.EventuallyEq.of_eq e2))))

/-- The energy bound carries over to an equal curve. -/
theorem bound_of_eq {κ t B : ℝ} {hM hM' : ℝ → HM1} {hq hq' : ℝ → Hvarpi} {dM dM' : ℝ → VM1}
    {dq dq' : ℝ → Vvarpi}
    (he : ∀ τ ∈ Set.Icc (0 : ℝ) t, hM' τ = hM τ ∧ hq' τ = hq τ)
    (hd : ∀ᵐ r ∂(timeVol t), dM' r = dM r ∧ dq' r = dq r)
    (hb : ∀ τ ∈ Set.Icc (0 : ℝ) t, ‖hM τ‖ ^ 2 + ‖hq τ‖ ^ 2 +
      (κ ^ 2)⁻¹ * ∫ r in Set.Icc (0 : ℝ) t, (‖dM r‖ ^ 2 + ‖dq r‖ ^ 2) ≤ B) :
    ∀ τ ∈ Set.Icc (0 : ℝ) t, ‖hM' τ‖ ^ 2 + ‖hq' τ‖ ^ 2 +
      (κ ^ 2)⁻¹ * ∫ r in Set.Icc (0 : ℝ) t, (‖dM' r‖ ^ 2 + ‖dq' r‖ ^ 2) ≤ B := by
  intro τ hτ
  refine le_trans (le_of_eq ?_) (hb τ hτ)
  have e1 : ‖hM' τ‖ = ‖hM τ‖ := congrArg _ (he τ hτ).1
  have e2 : ‖hq' τ‖ = ‖hq τ‖ := congrArg _ (he τ hτ).2
  have e3 : ∫ r in Set.Icc (0 : ℝ) t, (‖dM' r‖ ^ 2 + ‖dq' r‖ ^ 2) =
      ∫ r in Set.Icc (0 : ℝ) t, (‖dM r‖ ^ 2 + ‖dq r‖ ^ 2) :=
    integral_congr_ae (hd.mono fun r hr =>
      congrArg₂ (fun (x : VM1) (y : Vvarpi) => ‖x‖ ^ 2 + ‖y‖ ^ 2) hr.1 hr.2)
  rw [e1, e2, e3]

/-- Existence, uniqueness and (6.8) for positive times. -/
theorem exists_function_solution_theory {T G C_F : ℝ} (hT : 0 < T) (hG : 0 ≤ G) (hCF : 0 ≤ C_F)
    (hLions : Assembly.LionsTripleInput) :
    ∃ δ κ₀ C : ℝ, 0 < δ ∧ 0 < κ₀ ∧ 1 ≤ C ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∀ F g : ℝ → Vec3 → Vec3 → ℝ, Assembly.IsTheorem41Background T G C_F κ F g →
      ∀ t : ℝ, 0 < t → t ≤ T → ∀ (f : Vec3 → Vec3 → ℝ) (R : ℝ → Vec3 → Vec3 → ℝ),
        Measurable (Function.uncurry f) → IsMeasurableOn t R →
        (adjointEnergy δ f + adjointSourceCost κ t R < ⊤ →
          (∃ h, IsEnergySolution κ t δ F f R h) ∧
          ∀ h h', IsEnergySolution κ t δ F f R h → IsEnergySolution κ t δ F f R h' →
            ∀ s ∈ Set.Icc (0 : ℝ) t, Function.uncurry (h s) =ᵐ[phM] Function.uncurry (h' s)) ∧
        ∀ h, IsEnergySolution κ t δ F f R h →
          (⨆ s ∈ Set.Icc (0 : ℝ) t, adjointEnergy δ (h s)) +
              ENNReal.ofReal (κ ^ 2)⁻¹ * ∫⁻ s in Set.Icc (0 : ℝ) t, adjointDissipation δ (h s) ≤
            ENNReal.ofReal C * (adjointEnergy δ f + adjointSourceCost κ t R) := by
  refine Exists.elim (exists_curve_solution_theory hT hG hCF hLions) fun δ h => h.elim fun κ₀ h =>
    h.elim fun C h => ?_
  have hδ := h.1
  refine ⟨δ, κ₀, C, hδ, h.2.1, h.2.2.1, fun κ hκ hκle F g hBG t ht htT f R hf hR => ?_⟩
  refine Exists.elim (h.2.2.2 κ hκ hκle F g hBG t ht htT) fun hG0 h' => h'.elim fun hGj hcurve => ?_
  refine ⟨fun hfin => ⟨?_, fun h₁ h₂ hh₁ hh₂ s hs => ?_⟩, fun h₁ hh₁ => ?_⟩
  · obtain ⟨d, hd, -⟩ := exists_data_of_finite_cost hκ ht hδ hf hR hfin
    obtain ⟨hM, hq, dM, dq, hS, hX, -, -⟩ := hcurve d
    obtain ⟨h₁, hhm, hr⟩ := exists_function_of_curve hS.contM hX hS.graphM hS.graphq
    exact ⟨h₁, isEnergySolution_of_curve hκ hδ ht htT hBG hR hhm hd hS hr⟩
  · have hcost := (le_add_of_nonneg_left zero_le).trans_lt hfin
    obtain ⟨d, hd, -⟩ := exists_data_of_finite_cost hκ ht hδ hf hR hfin
    obtain ⟨hM, hq, dM, dq, -, -, -, huniq⟩ := hcurve d
    obtain ⟨hM₁, hq₁, dM₁, dq₁, hr₁, hS₁⟩ :=
      exists_curveSolution_of_solution hκ hδ ht htT hBG hG0 hGj hR hcost hd hh₁
    obtain ⟨hM₂, hq₂, dM₂, dq₂, hr₂, hS₂⟩ :=
      exists_curveSolution_of_solution hκ hδ ht htT hBG hG0 hGj hR hcost hd hh₂
    exact ae_eq_of_represents hr₁ hr₂ (fun τ hτ =>
      ((huniq _ _ _ _ hS₁).1 τ hτ).1.trans ((huniq _ _ _ _ hS₂).1 τ hτ).1.symm) hs
  · by_cases hfin : adjointEnergy δ f + adjointSourceCost κ t R < ⊤
    · have hcost := (le_add_of_nonneg_left zero_le).trans_lt hfin
      obtain ⟨d, hd, hdn⟩ := exists_data_of_finite_cost hκ ht hδ hf hR hfin
      obtain ⟨hM, hq, dM, dq, -, -, hb, huniq⟩ := hcurve d
      obtain ⟨hM₁, hq₁, dM₁, dq₁, hr₁, hS₁⟩ :=
        exists_curveSolution_of_solution hκ hδ ht htT hBG hG0 hGj hR hcost hd hh₁
      have hu := huniq _ _ _ _ hS₁
      rw [← hdn]
      exact estimate_of_represents hδ ht hr₁ hS₁.memM hS₁.memq
        (bound_of_eq hu.1 hu.2 hb) (zero_le_one.trans h.2.2.1)
    · rw [not_lt, top_le_iff] at hfin
      rw [hfin, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le h.2.2.1)).ne']
      exact le_top

/-- The equation without source on `[0, t]` for all `0 ≤ t ≤ T`. At `t = 0` the solution is `f`. -/
theorem homogeneousTheory_of_positive {κ T δ C : ℝ} {F : ℝ → Vec3 → Vec3 → ℝ} (hC : 1 ≤ C)
    (H : ∀ t : ℝ, 0 < t → t ≤ T → ∀ (f : Vec3 → Vec3 → ℝ) (R : ℝ → Vec3 → Vec3 → ℝ),
        Measurable (Function.uncurry f) → IsMeasurableOn t R →
        (adjointEnergy δ f + adjointSourceCost κ t R < ⊤ →
          (∃ h, IsEnergySolution κ t δ F f R h) ∧
          ∀ h h', IsEnergySolution κ t δ F f R h → IsEnergySolution κ t δ F f R h' →
            ∀ s ∈ Set.Icc (0 : ℝ) t, Function.uncurry (h s) =ᵐ[phM] Function.uncurry (h' s)) ∧
        ∀ h, IsEnergySolution κ t δ F f R h →
          (⨆ s ∈ Set.Icc (0 : ℝ) t, adjointEnergy δ (h s)) +
              ENNReal.ofReal (κ ^ 2)⁻¹ * ∫⁻ s in Set.Icc (0 : ℝ) t, adjointDissipation δ (h s) ≤
            ENNReal.ofReal C * (adjointEnergy δ f + adjointSourceCost κ t R)) :
    HomogeneousTheory κ T δ C F := by
  have h0m : ∀ t : ℝ, IsMeasurableOn t 0 := fun t => measurable_const
  have hterm : ∀ {t : ℝ} {f : Vec3 → Vec3 → ℝ} {h : ℝ → Vec3 → Vec3 → ℝ}, t = 0 →
      IsEnergySolution κ t δ F f 0 h → Function.uncurry (h 0) =ᵐ[phM] Function.uncurry f := by
    intro t f h ht hh
    have := hh.terminal
    rwa [ht] at this
  refine ⟨fun t ht f hf hfin => ?_, fun t ht f hf h h' hh hh' s hs => ?_, fun t ht f hf h hh => ?_⟩
  · rcases ht.1.eq_or_lt with h0 | h0
    · subst h0
      have hs0 : ∀ s ∈ Set.Icc (0 : ℝ) 0, s = 0 := fun s hs => le_antisymm hs.2 hs.1
      refine ⟨fun _ => f, hf.comp measurable_snd, fun _ _ => hfin, fun s₀ _ => ?_, ?_,
        Filter.EventuallyEq.rfl, fun φ _ s₁ s₂ h1 h12 h2 => ?_⟩
      · have e : (fun x v => f x v - f x v) = (0 : Vec3 → Vec3 → ℝ) := by funext x v; simp
        simp only [e, adjointEnergy_zero]
        exact tendsto_const_nhds
      · simp
      · have e1 : s₁ = 0 := le_antisymm (h12.trans h2) h1
        have e2 : s₂ = 0 := le_antisymm h2 (h1.trans h12)
        subst e1 e2
        simp
    · refine ((H t h0 ht.2 f 0 hf (h0m t)).1 ?_).1
      rw [adjointSourceCost_zero, add_zero]
      exact hfin
  · rcases ht.1.eq_or_lt with h0 | h0
    · have hs' : s = 0 := le_antisymm (hs.2.trans_eq h0.symm) hs.1
      rw [hs']
      exact (hterm h0.symm hh).trans (hterm h0.symm hh').symm
    · refine ((H t h0 ht.2 f 0 hf (h0m t)).1 ?_).2 h h' hh hh' s hs
      rw [adjointSourceCost_zero, add_zero, ← adjointEnergy_congr hh.terminal]
      exact hh.energy_lt_top t ⟨ht.1, le_rfl⟩
  · rcases ht.1.eq_or_lt with h0 | h0
    · subst h0
      have hC' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal C := by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hC
      have hI : ∫⁻ s in Set.Icc (0 : ℝ) 0, adjointDissipation δ (h s) = 0 := by simp
      rw [hI, mul_zero, add_zero]
      refine iSup₂_le fun s hs => ?_
      rw [le_antisymm hs.2 hs.1, adjointEnergy_congr hh.terminal]
      exact le_mul_of_one_le_left zero_le hC'
    · have h1 := (H t h0 ht.2 f 0 hf (h0m t)).2 h hh
      rwa [adjointSourceCost_zero, add_zero] at h1

end HardSphereFluctuations.Lemma62.FunctionSolutions
