-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.MovingTests
public import HardSphereFluctuations.Lemma62.WeakToForm.Extension
public import HardSphereFluctuations.Lemma62.WeakToForm.Curve
import HardSphereFluctuations.Lemma62.AdjointQProjection_Deriv

@[expose] public section

/-!
# The equation of order zero for smooth tests along the free flight

The test `M(v) ψ(x + (t - s) v / κ, v)` is constant along the free flight, so the transport term cancels
the time derivative.
-/

namespace HardSphereFluctuations.Lemma62.FunctionSolutions.WeakToFormAux

open scoped BigOperators ENNReal
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Spaces
open HardSphereFluctuations.Lemma62.Operators HardSphereFluctuations.Lemma62.EnergySpaces
open HardSphereFluctuations.Lemma62.QProjection HardSphereFluctuations.Lemma62.SolutionAndVariance

/-! ### The moving test -/

/-- The free flight from the time `s` to the time `t`. -/
noncomputable def flight (κ t s : ℝ) : ℝ := (t - s) / κ

theorem flight_contDiff (κ t : ℝ) : ContDiff ℝ 1 (flight κ t) := by
  unfold flight
  fun_prop

theorem flight_deriv (κ t s : ℝ) : HasDerivAt (flight κ t) (-κ⁻¹) s := by
  refine (((hasDerivAt_id s).const_sub t).div_const κ).congr_deriv ?_
  rw [neg_div, one_div]

theorem flight_bound {κ : ℝ} (hκ : 0 < κ) {t s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) t) :
    |flight κ t s| ≤ t / κ := by
  unfold flight
  rw [abs_of_nonneg (div_nonneg (by linarith [hs.2]) hκ.le)]
  exact div_le_div_of_nonneg_right (by linarith [hs.1]) hκ.le

/-- The test `M(v) ψ(x + c(s) v, v)`. -/
noncomputable def mov (c : ℝ → ℝ) (ψ : SmoothCore) (s : ℝ) (x v : Vec3) : ℝ :=
  unitMaxwellian v * ψ.fn (x + c s • v, v)

theorem contDiff_M : ContDiff ℝ 1 unitMaxwellian := by
  unfold unitMaxwellian normSq3 dot3
  fun_prop

section mov
variable {c : ℝ → ℝ} (ψ : SmoothCore)

theorem mov_contDiff (hc : ContDiff ℝ 1 c) :
    ContDiff ℝ 1 fun q : ℝ × Vec3 × Vec3 => mov c ψ q.1 q.2.1 q.2.2 := by
  have h1 : ContDiff ℝ 1 fun q : ℝ × Vec3 × Vec3 => (q.2.1 + c q.1 • q.2.2, q.2.2) :=
    ((contDiff_fst.comp contDiff_snd).add ((hc.comp contDiff_fst).smul
      (contDiff_snd.comp contDiff_snd))).prodMk (contDiff_snd.comp contDiff_snd)
  exact (contDiff_M.comp (contDiff_snd.comp contDiff_snd)).mul (ψ.contDiff.comp h1)

theorem mov_support {B : ℝ} (hB0 : 0 ≤ B) {I : Set ℝ} (hB : ∀ s ∈ I, |c s| ≤ B) :
    ∃ ρ : ℝ, ∀ s ∈ I, ∀ x v, ρ < ‖x‖ → mov c ψ s x v = 0 := by
  obtain ⟨R, hR, hz⟩ := core_radius ψ
  refine ⟨R + B * R, fun s hs x v hx => ?_⟩
  unfold mov
  by_cases hv : R < ‖v‖
  · rw [(hz _ v (Or.inr hv)).1, mul_zero]
  · rw [not_lt] at hv
    have h1 : ‖c s • v‖ ≤ B * R := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hB s hs) hv (norm_nonneg _) hB0
    have h2 : ‖x‖ ≤ ‖x + c s • v‖ + ‖c s • v‖ := by
      have h3 := norm_sub_le (x + c s • v) (c s • v)
      rwa [add_sub_cancel_right] at h3
    rw [(hz _ v (Or.inl (by linarith))).1, mul_zero]

theorem mov_grad (s : ℝ) (j : Fin 3) (x v : Vec3) : gradX (mov c ψ s) j x v =
    unitMaxwellian v * dX ψ (x + c s • v) v (Pi.single j 1) := by
  have h0 := (hasFDerivAt_core ψ (x + c s • v) v).comp x ((hasFDerivAt_id x).add_const (c s • v))
  rw [ContinuousLinearMap.comp_id] at h0
  have h1 : HasFDerivAt (fun y : Vec3 => ψ.fn (y + c s • v, v)) (dX ψ (x + c s • v) v) x := h0
  exact gradX_eq_of_hasFDerivAt (h := mov c ψ s) (h1.const_mul (unitMaxwellian v)) j

theorem mov_transport (s : ℝ) (x v : Vec3) : freeTransport (mov c ψ s) x v =
    unitMaxwellian v * dX ψ (x + c s • v) v v := by
  unfold freeTransport
  rw [clm_vec_sum (dX ψ (x + c s • v) v) v, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mov_grad]
  ring

theorem mov_deriv {s a : ℝ} (hc : HasDerivAt c a s) (x v : Vec3) :
    deriv (fun r => mov c ψ r x v) s = a * freeTransport (mov c ψ s) x v := by
  have h1 : HasDerivAt (fun r : ℝ => x + c r • v) (a • v) s := (hc.smul_const v).const_add x
  have h0 := (hasFDerivAt_core ψ (x + c s • v) v).comp_hasDerivAt s h1
  have h2 : HasDerivAt (fun r : ℝ => ψ.fn (x + c r • v, v)) (dX ψ (x + c s • v) v (a • v)) s := h0
  have h3 := (h2.const_mul (unitMaxwellian v)).deriv
  change deriv (fun r => unitMaxwellian v * ψ.fn (x + c r • v, v)) s = _
  rw [h3, mov_transport, map_smul, smul_eq_mul]
  ring

theorem M_le_exp (v : Vec3) : unitMaxwellian v ≤ Real.exp (-(normSq3 v) / 3) := by
  have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have h1 : (2 * Real.pi) ^ (-(3 : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hpi (by norm_num)
  have h2 : Real.exp (-(normSq3 v) / 2) ≤ Real.exp (-(normSq3 v) / 3) :=
    Real.exp_le_exp.mpr (by linarith [normSq3_nonneg v])
  unfold unitMaxwellian
  exact (mul_le_of_le_one_left (Real.exp_nonneg _) h1).trans h2

theorem M_mul_le {a C : ℝ} (ha : |a| ≤ C) (v : Vec3) :
    |unitMaxwellian v * a| ≤ C * Real.exp (-(normSq3 v) / 3) := by
  rw [abs_mul, abs_of_pos (unitMaxwellian_pos v), mul_comm C]
  exact mul_le_mul (M_le_exp v) ha (abs_nonneg _) (Real.exp_nonneg _)

theorem mov_decay {κ : ℝ} {I : Set ℝ} (hc : ∀ s, HasDerivAt c (-κ⁻¹) s) :
    ∃ C : ℝ, ∀ s ∈ I, ∀ x v,
      |mov c ψ s x v| ≤ C * Real.exp (-(normSq3 v) / 3) ∧
      |deriv (fun r => mov c ψ r x v) s| ≤ C * Real.exp (-(normSq3 v) / 3) ∧
      ∀ j, |gradX (mov c ψ s) j x v| ≤ C * Real.exp (-(normSq3 v) / 3) := by
  obtain ⟨C, hC, h0, h1⟩ := core_bounds ψ
  obtain ⟨R, hR, hz⟩ := core_radius ψ
  have hk : 0 ≤ |κ⁻¹| * (C * R) := by positivity
  have hv : ∀ x v : Vec3, |dX ψ x v v| ≤ C * R := fun x v => by
    by_cases hv : R < ‖v‖
    · rw [(hz x v (Or.inr hv)).2, _root_.zero_apply, abs_zero]
      positivity
    · exact ((dX ψ x v).le_opNorm v).trans
        (mul_le_mul (h1 x v) (not_lt.mp hv) (norm_nonneg _) hC)
  refine ⟨C + |κ⁻¹| * (C * R), fun s _ x v => ⟨?_, ?_, fun j => ?_⟩⟩
  · exact M_mul_le ((h0 _).trans (le_add_of_nonneg_right hk)) v
  · rw [mov_deriv ψ (hc s), mov_transport, mul_left_comm]
    refine M_mul_le ?_ v
    rw [abs_mul, abs_neg]
    exact (mul_le_mul_of_nonneg_left (hv _ _) (abs_nonneg _)).trans (le_add_of_nonneg_left hC)
  · rw [mov_grad]
    refine M_mul_le ?_ v
    have h2 := (dX ψ (x + c s • v) v).le_opNorm (Pi.single j 1)
    rw [Pi.norm_single, norm_one, mul_one, Real.norm_eq_abs] at h2
    exact (h2.trans (h1 _ _)).trans (le_add_of_nonneg_right hk)

/-- The test at the time `t - r` is `M` times the sheared core function. -/
theorem mov_eq_shift {κ r : ℝ} {s : ℝ} (hc : c s = r / κ) (x v : Vec3) :
    mov c ψ s x v = unitMaxwellian v * (coreShift (-r / κ) ψ).fn (x, v) := by
  change _ = unitMaxwellian v * ψ.fn (x - (-r / κ) • v, v)
  unfold mov
  rw [hc, neg_div, neg_smul, sub_neg_eq_add]

end mov

/-! ### The terms of the equation at a fixed time -/

/-- The class of a core function in `H_M`. -/
noncomputable abbrev cH (ψ : SmoothCore) : H0 :=
  c0 continuous_unitMaxwellian (sE _ continuous_unitMaxwellian ψ)

/-- The class of a core function in `V_M`. -/
noncomputable abbrev cV (ψ : SmoothCore) : V0 :=
  c0 continuous_freq_mul_unitMaxwellian (sE _ continuous_freq_mul_unitMaxwellian ψ)

theorem cH_sh (c : ℝ) (ψ : SmoothCore) :
    shL continuous_unitMaxwellian c (cH ψ) = cH (coreShift c ψ) := by
  unfold cH
  rw [← c0_sh, sh1L_sE]

theorem cV_sh (c : ℝ) (ψ : SmoothCore) :
    shL continuous_freq_mul_unitMaxwellian c (cV ψ) = cV (coreShift c ψ) := by
  unfold cV
  rw [← c0_sh, sh1L_sE]

section terms
variable {κ : ℝ} {φ : Vec3 → Vec3 → ℝ} {ψ : SmoothCore} {r : ℝ}

/-- The pairing of the solution with the test. -/
theorem term_time (hφ : ∀ x v, φ x v = unitMaxwellian v * (coreShift (-r / κ) ψ).fn (x, v))
    {h : Vec3 → Vec3 → ℝ} (u : HM1)
    (hu : (c0 continuous_unitMaxwellian u : Vec3 × Vec3 → ℝ) =ᵐ[phM] Function.uncurry h) :
    ∫ p : Vec3 × Vec3, h p.1 p.2 * φ p.1 p.2 ∂phM =
      inner ℝ (c0 continuous_unitMaxwellian (sh1L continuous_unitMaxwellian (r / κ) u)) (cH ψ) := by
  rw [c0_sh, shL_inner, ← neg_div, cH_sh, inner_HW continuous_unitMaxwellian unitMaxwellian_pos]
  refine integral_congr_ae ?_
  filter_upwards [hu, c0_sE continuous_unitMaxwellian unitMaxwellian_pos (coreShift (-r / κ) ψ)]
    with p h1 h2
  rw [h1, h2, hφ]
  simp only [Function.uncurry]
  ring

/-- The collision term. -/
theorem term_collision (hκ : 0 < κ)
    (hφ : ∀ x v, φ x v = unitMaxwellian v * (coreShift (-r / κ) ψ).fn (x, v))
    {G : ℝ} {g₀ F₀ : Vec3 → Vec3 → ℝ} (hg : GB G g₀)
    (hF : ∀ x v, F₀ x v = unitMaxwellian v + κ * halfMaxwellian v * g₀ x v)
    {h : Vec3 → Vec3 → ℝ} (u : HM1)
    (hu : (c0 continuous_unitMaxwellian u : Vec3 × Vec3 → ℝ) =ᵐ[phM] Function.uncurry h) (q : VM1)
    (hq : (c0 continuous_freq_mul_unitMaxwellian q : Vec3 × Vec3 → ℝ) =ᵐ[phM]
      fun p => projOrthXV h p.1 p.2) :
    (κ ^ 2)⁻¹ * ∫ p : Vec3 × Vec3, adjointCollision F₀ h p.1 p.2 * φ p.1 p.2 ∂phM =
      -a00 κ hg (-r / κ) (c0 continuous_freq_mul_unitMaxwellian
        (sh1L continuous_freq_mul_unitMaxwellian (r / κ) q)) (cV ψ) := by
  have h1 := (collision_pairing collW_M hg hF (h := h)
    (ψ := fun x v => (coreShift (-r / κ) ψ).fn (x, v)) (c0 continuous_unitMaxwellian u) hu
    (c0 continuous_freq_mul_unitMaxwellian q) (cV (coreShift (-r / κ) ψ)) hq
    (c0_sE continuous_freq_mul_unitMaxwellian freqM_pos (coreShift (-r / κ) ψ))).2
  have h2 : ∫ p : Vec3 × Vec3, adjointCollision F₀ h p.1 p.2 * φ p.1 p.2 ∂phM =
      ∫ p : Vec3 × Vec3, unitMaxwellian p.2 * adjointCollision F₀ h p.1 p.2 *
        (fun x v => (coreShift (-r / κ) ψ).fn (x, v)) p.1 p.2 ∂phM := by
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [hφ]
    ring
  rw [h2, h1, a00_apply, form00_apply, c0_sh, neg_div, shL_neg_cancel, ← neg_div, cV_sh]
  have hk := hκ.ne'
  field_simp
  ring

/-- The source term. -/
theorem term_source (hφ : ∀ x v, φ x v = unitMaxwellian v * (coreShift (-r / κ) ψ).fn (x, v))
    {R : Vec3 → Vec3 → ℝ} (ξ : VMDual1)
    (hξ : (c0 continuous_unitMaxwellian_div_freq ξ : Vec3 × Vec3 → ℝ) =ᵐ[phM] Function.uncurry R) :
    ∫ p : Vec3 × Vec3, R p.1 p.2 * φ p.1 p.2 ∂phM =
      pair0 (c0 continuous_unitMaxwellian_div_freq
        (sh1L continuous_unitMaxwellian_div_freq (r / κ) ξ)) (cV ψ) := by
  have h1 := pair0_sh (r / κ) (c0 continuous_unitMaxwellian_div_freq ξ) (cV (coreShift (-r / κ) ψ))
  rw [← cV_sh, neg_div, shL_cancel_neg] at h1
  rw [c0_sh, h1, ← neg_div, cV_sh, pair0_eq]
  refine integral_congr_ae ?_
  filter_upwards [hξ, c0_sE continuous_freq_mul_unitMaxwellian freqM_pos (coreShift (-r / κ) ψ)]
    with p h1 h2
  rw [h1, h2, hφ]
  simp only [Function.uncurry]
  ring

/-- The transport term cancels the time derivative of the test. -/
theorem term_transport {c : ℝ → ℝ} {s : ℝ} (hc : HasDerivAt c (-κ⁻¹) s)
    (h : Vec3 → Vec3 → ℝ) :
    (∫ p : Vec3 × Vec3, h p.1 p.2 * deriv (fun r => mov c ψ r p.1 p.2) s ∂phM) +
      κ⁻¹ * ∫ p : Vec3 × Vec3, h p.1 p.2 * freeTransport (mov c ψ s) p.1 p.2 ∂phM = 0 := by
  rw [← integral_const_mul]
  have e : ∀ p : Vec3 × Vec3, h p.1 p.2 * deriv (fun r => mov c ψ r p.1 p.2) s =
      -(κ⁻¹ * (h p.1 p.2 * freeTransport (mov c ψ s) p.1 p.2)) := fun p => by
    rw [mov_deriv ψ hc]
    ring
  simp only [e]
  rw [integral_neg, neg_add_cancel]

end terms

/-! ### The equation of order zero -/

/-- The equation of order zero, in the translating frame, for the classes of smooth tests. -/
theorem core_equation {T G C_F κ t δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ) (ht : 0 < t) (htT : t ≤ T)
    {F g : ℝ → Vec3 → Vec3 → ℝ} (hBG : Assembly.IsTheorem41Background T G C_F κ F g)
    (hG0 : ∀ τ, GB G (g (clampT t (t - τ)))) {f : Vec3 → Vec3 → ℝ} {R h : ℝ → Vec3 → Vec3 → ℝ}
    (hR : IsMeasurableOn t R) (hcost : adjointSourceCost κ t R < ⊤)
    (hh : IsEnergySolution κ t δ F f R h) {hM : ℝ → HM1} {dM : ℝ → VM1} {S : ℝ → VMDual1}
    (hrM : ∀ τ ∈ Set.Icc (0 : ℝ) t,
      (c0 continuous_unitMaxwellian (hM τ) : Vec3 × Vec3 → ℝ) =ᵐ[phM] Function.uncurry (h (t - τ)))
    (hrd : ∀ᵐ τ ∂(timeVol t),
      (c0 continuous_freq_mul_unitMaxwellian (dM τ) : Vec3 × Vec3 → ℝ) =ᵐ[phM]
        fun p => projOrthXV (h (t - τ)) p.1 p.2)
    (hrS : ∀ᵐ τ ∂(timeVol t), (c0 continuous_unitMaxwellian_div_freq (S τ) : Vec3 × Vec3 → ℝ)
      =ᵐ[phM] Function.uncurry (R (t - τ)))
    (hm : Measurable fun q : ℝ × (Vec3 × Vec3) => g (clampT t (t - q.1)) q.2.1 q.2.2)
    (hu : MemLp (fun r => c0 continuous_freq_mul_unitMaxwellian
      (sh1L continuous_freq_mul_unitMaxwellian (r / κ) (dM r))) 2 (timeVol t))
    (hξ : MemLp (fun r => c0 continuous_unitMaxwellian_div_freq
      (sh1L continuous_unitMaxwellian_div_freq (r / κ) (S r))) 2 (timeVol t))
    (ψ : SmoothCore) {τ₁ τ₂ : ℝ} (h1 : 0 ≤ τ₁) (h12 : τ₁ ≤ τ₂) (h2 : τ₂ ≤ t) :
    inner ℝ (c0 continuous_unitMaxwellian (sh1L continuous_unitMaxwellian (τ₂ / κ) (hM τ₂))) (cH ψ) -
        inner ℝ (c0 continuous_unitMaxwellian (sh1L continuous_unitMaxwellian (τ₁ / κ) (hM τ₁)))
          (cH ψ) +
        ∫ r in Set.Icc τ₁ τ₂, a00 κ (hG0 r) (-r / κ) (c0 continuous_freq_mul_unitMaxwellian
          (sh1L continuous_freq_mul_unitMaxwellian (r / κ) (dM r))) (cV ψ) =
      ∫ r in Set.Icc τ₁ τ₂, pair0 (c0 continuous_unitMaxwellian_div_freq
        (sh1L continuous_unitMaxwellian_div_freq (r / κ) (S r))) (cV ψ) := by
  have hsub : Set.Icc τ₁ τ₂ ⊆ Set.Icc (0 : ℝ) t := Set.Icc_subset_Icc h1 h2
  have hsc : SecondCountableTopology V0 := secondCountable_HW _ continuous_freq_mul_unitMaxwellian
  have hφ : ∀ r x v, mov (flight κ t) ψ (t - r) x v =
      unitMaxwellian v * (coreShift (-r / κ) ψ).fn (x, v) := fun r =>
    mov_eq_shift ψ (by rw [flight, sub_sub_cancel])
  have m1 : τ₁ ∈ Set.Icc (0 : ℝ) t := ⟨h1, h12.trans h2⟩
  have m2 : τ₂ ∈ Set.Icc (0 : ℝ) t := ⟨h1.trans h12, h2⟩
  have key := weak_moving_test hκ hδ htT hBG hR hcost hh (mov_contDiff ψ (flight_contDiff κ t))
    (mov_support ψ (by positivity) fun s hs => flight_bound hκ hs)
    (mov_decay ψ (flight_deriv κ t)) (t - τ₂) (t - τ₁) (by linarith) (by linarith) (by linarith)
  rw [term_time (hφ τ₁) (hM τ₁) (hrM τ₁ m1), term_time (hφ τ₂) (hM τ₂) (hrM τ₂ m2),
    integral_flip] at key
  have iA := (intOn_form (fun r => a00 κ (hG0 r) (-r / κ)) (a00_measurable κ hG0 hm)
    (B00_nonneg hκ (hG0 0).nn) (fun r _ => a00_le hκ (hG0 r) (-r / κ)) hu
    (aestronglyMeasurable_const (b := cV ψ)) (fun _ => le_rfl)).mono_set hsub
  have iS := (intOn_dual (memLp_fun pair0 hξ) (aestronglyMeasurable_const (b := cV ψ))
    (fun _ => le_rfl)).mono_set hsub
  have hint := integral_sub iA iS
  rw [← sub_eq_iff_eq_add'.mpr (sub_eq_iff_eq_add.mp (hint.symm.trans (Eq.trans ?_ key.symm)))]
  · ring
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hrd,
    ae_restrict_of_ae_restrict_of_subset hsub hrS, ae_restrict_mem measurableSet_Icc] with r e1 e2 hr
  have hr' := hsub hr
  have hs := reverse_mem hr'
  have hF : ∀ x v, F (t - r) x v = unitMaxwellian v +
      κ * halfMaxwellian v * g (clampT t (t - r)) x v := fun x v => by
    rw [clampT_eq hr']
    exact hBG.1 _ ⟨hs.1, hs.2.trans htT⟩ x v
  rw [term_transport (flight_deriv κ t _), term_collision hκ (hφ r) (hG0 r) hF (hM r) (hrM r hr') (dM r) e1,
    term_source (hφ r) (S r) e2]
  ring

end HardSphereFluctuations.Lemma62.FunctionSolutions.WeakToFormAux
