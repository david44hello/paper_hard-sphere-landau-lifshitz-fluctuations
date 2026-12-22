-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.FieldFeatures.Differences

@[expose] public section

/-!
# The difference of two energy solutions is an energy solution

Every term of the weak equation is a bounded linear functional of the classes of `h` and `Q h`, and the
right side is integrable in time. So the weak equations of two solutions can be subtracted.
-/

namespace HardSphereFluctuations.Lemma62.FunctionSolutions.FieldFeaturesAux

open scoped BigOperators ENNReal
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Spaces
open HardSphereFluctuations.Lemma62.Operators
open HardSphereFluctuations.Lemma62.H3 (CollT collM swapT exchT mp_swapT mp_exchT)

/-! ### Joint measurability of collision integrands -/

section parameters

variable {α : Type*} [MeasurableSpace α]

theorem measurable_pdT_param {h : α → Vec3 → Vec3 → ℝ}
    (hm : Measurable fun q : α × Vec3 × Vec3 => h q.1 q.2.1 q.2.2) :
    Measurable fun y : α × CollT => pdT (h y.1) y.2 := by
  have key : ∀ m : CollT → CollT, Measurable m →
      Measurable fun y : α × CollT => h y.1 (m y.2).1.1 (m y.2).1.2 := fun m hm' =>
    hm.comp (measurable_fst.prodMk (hm'.comp measurable_snd).fst)
  exact (((key swapT mp_swapT.measurable).add
    (key (exchT ∘ swapT) (mp_exchT.measurable.comp mp_swapT.measurable))).sub
    (key id measurable_id)).sub (key exchT mp_exchT.measurable)

theorem measurable_star_param {F : α → Vec3 → Vec3 → ℝ}
    (hF : Measurable fun q : α × Vec3 × Vec3 => F q.1 q.2.1 q.2.2) :
    Measurable fun y : α × CollT => F y.1 y.2.1.1 y.2.2.1 :=
  hF.comp (measurable_fst.prodMk (mp_exchT.measurable.comp measurable_snd).fst)

theorem measurable_adjointCollision_param {F h : α → Vec3 → Vec3 → ℝ}
    (hF : Measurable fun q : α × Vec3 × Vec3 => F q.1 q.2.1 q.2.2)
    (hm : Measurable fun q : α × Vec3 × Vec3 => h q.1 q.2.1 q.2.2) :
    Measurable fun q : α × (Vec3 × Vec3) => adjointCollision (F q.1) (h q.1) q.2.1 q.2.2 := by
  have : SFinite sphereMeasure3 := sfinite_sphere
  have h1 : Measurable fun y : α × CollT =>
      Bk y.2 * F y.1 y.2.1.1 y.2.2.1 * pdT (h y.1) y.2 :=
    ((continuous_Bk.measurable.comp measurable_snd).mul (measurable_star_param hF)).mul
      (measurable_pdT_param hm)
  have h2 : Measurable fun z : ((α × (Vec3 × Vec3)) × Vec3) × UnitSphere3 =>
      ((z.1.1.1, (z.1.1.2, (z.1.2, z.2))) : α × CollT) := by fun_prop
  have h3 := (h1.comp h2).stronglyMeasurable
  exact (h3.integral_prod_right' (ν := sphereMeasure3)).integral_prod_right'.measurable

theorem measurable_collision_pairing_param {F h : α → Vec3 → Vec3 → ℝ} {φ : Vec3 → Vec3 → ℝ}
    (hF : Measurable fun q : α × Vec3 × Vec3 => F q.1 q.2.1 q.2.2)
    (hm : Measurable fun q : α × Vec3 × Vec3 => h q.1 q.2.1 q.2.2)
    (hφ : Measurable (Function.uncurry φ)) :
    Measurable fun a : α =>
      ∫ p : Vec3 × Vec3, adjointCollision (F a) (h a) p.1 p.2 * φ p.1 p.2 ∂phaseVol := by
  have h1 : Measurable fun q : α × (Vec3 × Vec3) =>
      adjointCollision (F q.1) (h q.1) q.2.1 q.2.2 * φ q.2.1 q.2.2 :=
    (measurable_adjointCollision_param hF hm).mul (hφ.comp measurable_snd)
  exact h1.stronglyMeasurable.integral_prod_right'.measurable

end parameters

/-! ### The background -/

theorem isMeasurableOn_background {T G C_F κ t : ℝ} {F g : ℝ → Vec3 → Vec3 → ℝ}
    (hBG : Assembly.IsTheorem41Background T G C_F κ F g) (htT : t ≤ T) : IsMeasurableOn t F := by
  have e : (fun q : Set.Icc (0 : ℝ) t × Vec3 × Vec3 => F q.1 q.2.1 q.2.2) = fun q =>
      unitMaxwellian q.2.2 + κ * halfMaxwellian q.2.2 * g q.1 q.2.1 q.2.2 :=
    funext fun q => hBG.1 q.1 ⟨q.1.2.1, q.1.2.2.trans htT⟩ q.2.1 q.2.2
  have hv : Continuous fun q : Set.Icc (0 : ℝ) t × Vec3 × Vec3 => q.2.2 := by fun_prop
  have hg : Continuous fun q : Set.Icc (0 : ℝ) t × Vec3 × Vec3 => g q.1 q.2.1 q.2.2 :=
    hBG.2.2.2.1.comp (f := fun q : Set.Icc (0 : ℝ) t × Vec3 × Vec3 => ((q.1 : ℝ), q.2)) (by fun_prop)
  unfold IsMeasurableOn
  rw [e]
  exact ((continuous_unitMaxwellian.comp hv).add
    ((continuous_const.mul (continuous_halfMaxwellian.comp hv)).mul hg)).measurable

theorem gb_background {T G C_F κ : ℝ} {F g : ℝ → Vec3 → Vec3 → ℝ}
    (hBG : Assembly.IsTheorem41Background T G C_F κ F g) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) :
    GB G (g s) :=
  gb_of_continuous hBG.2.2.2.1 s (hBG.2.2.2.2.2.2.1 s hs)

/-! ### Test functions as elements of the weighted spaces -/

theorem freeTransport_eq (φ : Vec3 → Vec3 → ℝ) : Function.uncurry (freeTransport φ) =
    fun p : Vec3 × Vec3 =>
      p.2 0 * gradX φ 0 p.1 p.2 + p.2 1 * gradX φ 1 p.1 p.2 + p.2 2 * gradX φ 2 p.1 p.2 := by
  funext p
  change ∑ j : Fin 3, p.2 j * gradX φ j p.1 p.2 = _
  rw [Fin.sum_univ_three]

theorem continuous_freeTransport {φ : Vec3 → Vec3 → ℝ} (hφ : IsTestFunction φ) :
    Continuous (Function.uncurry (freeTransport φ)) := by
  have h1 : ∀ j : Fin 3, Continuous fun p : Vec3 × Vec3 => p.2 j * gradX φ j p.1 p.2 := fun j =>
    (by fun_prop : Continuous fun p : Vec3 × Vec3 => p.2 j).mul
      (SmoothCore.gradX_continuous ⟨Function.uncurry φ, hφ.1, hφ.2⟩ j)
  rw [freeTransport_eq]
  exact ((h1 0).add (h1 1)).add (h1 2)

theorem hasCompactSupport_freeTransport {φ : Vec3 → Vec3 → ℝ} (hφ : IsTestFunction φ) :
    HasCompactSupport (Function.uncurry (freeTransport φ)) := by
  have h1 : ∀ j : Fin 3, HasCompactSupport fun p : Vec3 × Vec3 => p.2 j * gradX φ j p.1 p.2 :=
    fun j => HasCompactSupport.mul_left
      (SmoothCore.gradX_hasCompactSupport ⟨Function.uncurry φ, hφ.1, hφ.2⟩ j)
  rw [freeTransport_eq]
  exact ((h1 0).add (h1 1)).add (h1 2)

theorem weightedSqNorm_lt_top_of_compact {W : Vec3 → ℝ} (hW : Continuous W) {θ : Vec3 → Vec3 → ℝ}
    (hc : Continuous (Function.uncurry θ)) (hs : HasCompactSupport (Function.uncurry θ)) :
    weightedSqNorm W θ < ⊤ := by
  have h1 : Continuous fun p : Vec3 × Vec3 => W p.2 * θ p.1 p.2 ^ 2 :=
    (hW.comp continuous_snd).mul (hc.pow 2)
  have h2 : HasCompactSupport fun p : Vec3 × Vec3 => θ p.1 p.2 ^ 2 :=
    hs.comp_left (g := fun z : ℝ => z ^ 2) (by simp)
  exact (h1.integrable_of_hasCompactSupport h2.mul_left).lintegral_lt_top

/-- The class of `θ / M` for a continuous function `θ` of compact support. -/
theorem exists_quotient_class {W : Vec3 → ℝ} (hW : Continuous W) (hpos : ∀ v, 0 < W v)
    {θ : Vec3 → Vec3 → ℝ} (hc : Continuous (Function.uncurry θ))
    (hs : HasCompactSupport (Function.uncurry θ)) :
    ∃ w : HW W, (w : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => θ p.1 p.2 / unitMaxwellian p.2 := by
  have h1 : Continuous (Function.uncurry fun x v => θ x v / unitMaxwellian v) :=
    hc.div (continuous_unitMaxwellian.comp continuous_snd) fun p => (unitMaxwellian_pos p.2).ne'
  have h2 : HasCompactSupport (Function.uncurry fun x v => θ x v / unitMaxwellian v) :=
    HasCompactSupport.mul_right (f' := fun p : Vec3 × Vec3 => (unitMaxwellian p.2)⁻¹) hs
  exact exists_hw_of_finite hW hpos h1.measurable (weightedSqNorm_lt_top_of_compact hW h1 h2)

/-! ### The two pairings -/

theorem pairing_eq_inner {u w : HW unitMaxwellian} {h θ : Vec3 → Vec3 → ℝ}
    (hu : (u : Vec3 × Vec3 → ℝ) =ᵐ[phM] Function.uncurry h)
    (hw : (w : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => θ p.1 p.2 / unitMaxwellian p.2) :
    ∫ p : Vec3 × Vec3, h p.1 p.2 * θ p.1 p.2 ∂phaseVol = inner ℝ u w := by
  rw [inner_HW continuous_unitMaxwellian unitMaxwellian_pos]
  refine integral_congr_ae ?_
  filter_upwards [hu, hw] with p h1 h2
  have h3 : (u : Vec3 × Vec3 → ℝ) p = h p.1 p.2 := h1
  have h4 := (unitMaxwellian_pos p.2).ne'
  rw [h3, h2]
  field_simp

/-- The collision term against a test function, as a bounded form of `Q h` and `φ / M`. -/
theorem collision_pairing_test {G κ : ℝ} {g₀ F₀ : Vec3 → Vec3 → ℝ} (hg : GB G g₀)
    (hF : ∀ x v, F₀ x v = unitMaxwellian v + κ * halfMaxwellian v * g₀ x v)
    {h φ : Vec3 → Vec3 → ℝ} {u : HW unitMaxwellian}
    (hu : (u : Vec3 × Vec3 → ℝ) =ᵐ[phM] Function.uncurry h) {q w : VW unitMaxwellian}
    (hq : (q : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => projOrthXV h p.1 p.2)
    (hw : (w : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => φ p.1 p.2 / unitMaxwellian p.2) :
    ∫ p : Vec3 × Vec3, adjointCollision F₀ h p.1 p.2 * φ p.1 p.2 ∂phaseVol =
      κ * pF collW_M hg q w - lF collW_M q w := by
  rw [← (collision_pairing collW_M hg hF (ψ := fun x v => φ x v / unitMaxwellian v) u hu q w hq hw).2]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  have h4 := (unitMaxwellian_pos p.2).ne'
  change _ = unitMaxwellian p.2 * adjointCollision F₀ h p.1 p.2 * (φ p.1 p.2 / unitMaxwellian p.2)
  field_simp

/-- The bounded form of `collision_pairing_test` is linear in `Q h`. -/
theorem form_sub {G κ : ℝ} {g₀ : Vec3 → Vec3 → ℝ} (hg : GB G g₀) (q r w : VW unitMaxwellian) :
    κ * pF collW_M hg (q - r) w - lF collW_M (q - r) w =
      (κ * pF collW_M hg q w - lF collW_M q w) - (κ * pF collW_M hg r w - lF collW_M r w) := by
  have h1 : pF collW_M hg (q - r) w = pF collW_M hg q w - pF collW_M hg r w := by
    rw [(pF collW_M hg).map_sub]; rfl
  have h2 : lF collW_M (q - r) w = lF collW_M q w - lF collW_M r w := by
    rw [(lF collW_M).map_sub]; rfl
  rw [h1, h2]
  ring

theorem form_abs_le {G κ : ℝ} {g₀ : Vec3 → Vec3 → ℝ} (hg : GB G g₀) (q w : VW unitMaxwellian) :
    |κ * pF collW_M hg q w - lF collW_M q w| ≤ (|κ| * (Cb * G) + CL) * ‖w‖ * ‖q‖ := by
  have h1 := pF_le collW_M hg q w
  have h2 := lF_le collW_M q w
  have h3 : |κ * pF collW_M hg q w| ≤ |κ| * (Cb * G * ‖q‖ * ‖w‖) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  refine (abs_sub _ _).trans ((add_le_add h3 h2).trans (le_of_eq ?_))
  ring

/-! ### The right side of the weak equation -/

/-- The transport and the collision part of the weak equation. -/
noncomputable def weakRate (κ : ℝ) (F h : ℝ → Vec3 → Vec3 → ℝ) (φ : Vec3 → Vec3 → ℝ) (s : ℝ) : ℝ :=
  κ⁻¹ * (∫ p : Vec3 × Vec3, h s p.1 p.2 * freeTransport φ p.1 p.2 ∂phaseVol) -
    (κ ^ 2)⁻¹ * (∫ p : Vec3 × Vec3, adjointCollision (F s) (h s) p.1 p.2 * φ p.1 p.2 ∂phaseVol)

section rate

variable {T G C_F κ t δ : ℝ} {F g : ℝ → Vec3 → Vec3 → ℝ}
  {h k : ℝ → Vec3 → Vec3 → ℝ} {u u' : ℝ → HW unitMaxwellian} {d d' : ℝ → VM1} {q q' : ℝ → Vvarpi}
  {φ : Vec3 → Vec3 → ℝ}

theorem integrableOn_transport (hh : ForwardClasses t δ h u d q) (hφ : IsTestFunction φ) :
    IntegrableOn (fun s => ∫ p : Vec3 × Vec3, h s p.1 p.2 * freeTransport φ p.1 p.2 ∂phaseVol)
      (Set.Icc (0 : ℝ) t) := by
  obtain ⟨w, hw⟩ := exists_quotient_class continuous_unitMaxwellian unitMaxwellian_pos
    (continuous_freeTransport hφ) (hasCompactSupport_freeTransport hφ)
  have h1 : ContinuousOn (fun s => inner ℝ (u s) w) (Set.Icc (0 : ℝ) t) :=
    hh.cont.inner continuousOn_const
  exact h1.integrableOn_Icc.congr_fun (fun s hs => (pairing_eq_inner (hh.repu s hs) hw).symm)
    measurableSet_Icc

theorem integrableOn_collision (hBG : Assembly.IsTheorem41Background T G C_F κ F g) (htT : t ≤ T)
    (hm : IsMeasurableOn t h) (hh : ForwardClasses t δ h u d q) (hφ : IsTestFunction φ) :
    IntegrableOn (fun s =>
      ∫ p : Vec3 × Vec3, adjointCollision (F s) (h s) p.1 p.2 * φ p.1 p.2 ∂phaseVol)
      (Set.Icc (0 : ℝ) t) := by
  obtain ⟨w, hw⟩ := exists_quotient_class continuous_freq_mul_unitMaxwellian freqM_pos
    hφ.1.continuous hφ.2
  have hmeas : AEMeasurable (fun s =>
      ∫ p : Vec3 × Vec3, adjointCollision (F s) (h s) p.1 p.2 * φ p.1 p.2 ∂phaseVol)
      (volume.restrict (Set.Icc (0 : ℝ) t)) :=
    aemeasurable_restrict_of_measurable_subtype measurableSet_Icc
      (measurable_collision_pairing_param (F := fun s : Set.Icc (0 : ℝ) t => F s)
        (h := fun s : Set.Icc (0 : ℝ) t => h s) (isMeasurableOn_background hBG htT) hm
        hφ.1.continuous.measurable)
  have hd : Integrable (fun s => (|κ| * (Cb * G) + CL) * ‖w‖ * ‖d s‖) (timeVol t) :=
    (hh.memd.norm.integrable one_le_two).const_mul _
  refine hd.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [hh.repd, ae_restrict_mem measurableSet_Icc] with s h1 hs
  have hsT : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans htT⟩
  have hg := gb_background hBG hsT
  rw [collision_pairing_test hg (hBG.1 s hsT) (hh.repu s hs) h1 hw, Real.norm_eq_abs]
  refine (form_abs_le hg _ _).trans (mul_le_mul_of_nonneg_left (c0_norm_le _ _) ?_)
  have h2 := Cb_nn
  have h3 := CL_nn
  have h4 := hg.nn
  positivity

theorem integrableOn_weakRate (hBG : Assembly.IsTheorem41Background T G C_F κ F g) (htT : t ≤ T)
    (hm : IsMeasurableOn t h) (hh : ForwardClasses t δ h u d q) (hφ : IsTestFunction φ) :
    IntegrableOn (weakRate κ F h φ) (Set.Icc (0 : ℝ) t) :=
  ((integrableOn_transport hh hφ).const_mul _).sub
    ((integrableOn_collision hBG htT hm hh hφ).const_mul _)

theorem weakRate_sub_ae (hBG : Assembly.IsTheorem41Background T G C_F κ F g) (htT : t ≤ T)
    (hh : ForwardClasses t δ h u d q) (hk : ForwardClasses t δ k u' d' q') (hφ : IsTestFunction φ) :
    ∀ᵐ s ∂(timeVol t), weakRate κ F (fun s x v => h s x v - k s x v) φ s =
      weakRate κ F h φ s - weakRate κ F k φ s := by
  obtain ⟨w, hw⟩ := exists_quotient_class continuous_unitMaxwellian unitMaxwellian_pos
    (continuous_freeTransport hφ) (hasCompactSupport_freeTransport hφ)
  obtain ⟨w', hw'⟩ := exists_quotient_class continuous_freq_mul_unitMaxwellian freqM_pos
    hφ.1.continuous hφ.2
  filter_upwards [hh.repd, hk.repd, ae_restrict_mem measurableSet_Icc] with s h1 h2 hs
  have hsT : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans htT⟩
  have hg := gb_background hBG hsT
  have hF := hBG.1 s hsT
  have a1 := hh.repu s hs
  have a2 := hk.repu s hs
  have a3 := class_sub continuous_unitMaxwellian unitMaxwellian_pos a1 a2
  have a4 := class_projOrth_sub_one continuous_freq_mul_unitMaxwellian freqM_pos a1 a2 h1 h2
  unfold weakRate
  rw [pairing_eq_inner a1 hw, pairing_eq_inner a2 hw, pairing_eq_inner a3 hw,
    collision_pairing_test hg hF a1 h1 hw', collision_pairing_test hg hF a2 h2 hw',
    collision_pairing_test hg hF a3 a4 hw', form_sub, inner_sub_left]
  ring

theorem pairing_sub (hh : ForwardClasses t δ h u d q) (hk : ForwardClasses t δ k u' d' q')
    (hφ : IsTestFunction φ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) t) :
    ∫ p : Vec3 × Vec3, (h s p.1 p.2 - k s p.1 p.2) * φ p.1 p.2 ∂phaseVol =
      (∫ p : Vec3 × Vec3, h s p.1 p.2 * φ p.1 p.2 ∂phaseVol) -
        ∫ p : Vec3 × Vec3, k s p.1 p.2 * φ p.1 p.2 ∂phaseVol := by
  obtain ⟨w, hw⟩ := exists_quotient_class continuous_unitMaxwellian unitMaxwellian_pos
    hφ.1.continuous hφ.2
  have a1 := hh.repu s hs
  have a2 := hk.repu s hs
  have a3 := class_sub continuous_unitMaxwellian unitMaxwellian_pos a1 a2
  rw [pairing_eq_inner a1 hw, pairing_eq_inner a2 hw, ← inner_sub_left]
  exact pairing_eq_inner a3 hw

end rate

/-! ### The difference of two solutions -/

/-- The weak equation without source in terms of `weakRate`. -/
theorem weak_rate_eq {κ t δ : ℝ} {F h : ℝ → Vec3 → Vec3 → ℝ} {f φ : Vec3 → Vec3 → ℝ}
    (hh : IsEnergySolution κ t δ F f 0 h) (hφ : IsTestFunction φ) {s₁ s₂ : ℝ} (h1 : 0 ≤ s₁)
    (h12 : s₁ ≤ s₂) (h2 : s₂ ≤ t) :
    (∫ p : Vec3 × Vec3, h s₂ p.1 p.2 * φ p.1 p.2 ∂phaseVol) -
        ∫ p : Vec3 × Vec3, h s₁ p.1 p.2 * φ p.1 p.2 ∂phaseVol =
      ∫ s in Set.Icc s₁ s₂, weakRate κ F h φ s := by
  rw [hh.weak φ hφ s₁ s₂ h1 h12 h2]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  simp [weakRate]

theorem weak_sub {T G C_F κ t δ : ℝ} (hδ : 0 < δ) (ht : 0 < t) (htT : t ≤ T)
    {F g : ℝ → Vec3 → Vec3 → ℝ} (hBG : Assembly.IsTheorem41Background T G C_F κ F g)
    {f f' φ : Vec3 → Vec3 → ℝ} {h k : ℝ → Vec3 → Vec3 → ℝ} (hh : IsEnergySolution κ t δ F f 0 h)
    (hk : IsEnergySolution κ t δ F f' 0 k) (hφ : IsTestFunction φ) {s₁ s₂ : ℝ} (h1 : 0 ≤ s₁)
    (h12 : s₁ ≤ s₂) (h2 : s₂ ≤ t) :
    (∫ p : Vec3 × Vec3, (h s₂ p.1 p.2 - k s₂ p.1 p.2) * φ p.1 p.2 ∂phaseVol) -
        ∫ p : Vec3 × Vec3, (h s₁ p.1 p.2 - k s₁ p.1 p.2) * φ p.1 p.2 ∂phaseVol =
      ∫ s in Set.Icc s₁ s₂, weakRate κ F (fun s x v => h s x v - k s x v) φ s := by
  obtain ⟨u, d, q, hc⟩ := exists_forwardClasses ht hδ hh
  obtain ⟨u', d', q', hc'⟩ := exists_forwardClasses ht hδ hk
  have hsub : Set.Icc s₁ s₂ ⊆ Set.Icc (0 : ℝ) t := Set.Icc_subset_Icc h1 h2
  have e : ∫ s in Set.Icc s₁ s₂, weakRate κ F (fun s x v => h s x v - k s x v) φ s =
      ∫ s in Set.Icc s₁ s₂, (weakRate κ F h φ s - weakRate κ F k φ s) :=
    integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub (weakRate_sub_ae hBG htT hc hc' hφ))
  rw [e, integral_sub ((integrableOn_weakRate hBG htT hh.measurable hc hφ).mono_set hsub)
    ((integrableOn_weakRate hBG htT hk.measurable hc' hφ).mono_set hsub),
    ← weak_rate_eq hh hφ h1 h12 h2, ← weak_rate_eq hk hφ h1 h12 h2,
    pairing_sub hc hc' hφ ⟨h1.trans h12, h2⟩, pairing_sub hc hc' hφ ⟨h1, h12.trans h2⟩]
  ring

/-- The energy of increments of a difference tends to zero. -/
theorem tendsto_energy_sub {κ t δ : ℝ} (hδ : 0 < δ) {F h k : ℝ → Vec3 → Vec3 → ℝ}
    {f f' : Vec3 → Vec3 → ℝ} (hh : IsEnergySolution κ t δ F f 0 h)
    (hk : IsEnergySolution κ t δ F f' 0 k) {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Icc (0 : ℝ) t) :
    Tendsto (fun s => adjointEnergy δ fun x v => (h s x v - k s x v) - (h s₀ x v - k s₀ x v))
      (𝓝[Set.Icc (0 : ℝ) t] s₀) (𝓝 0) := by
  have h1 := hh.continuous s₀ hs₀
  have h2 := hk.continuous s₀ hs₀
  have h3 : Tendsto (fun s => 2 * adjointEnergy δ (fun x v => h s x v - h s₀ x v) +
      2 * adjointEnergy δ (fun x v => k s x v - k s₀ x v)) (𝓝[Set.Icc (0 : ℝ) t] s₀) (𝓝 0) := by
    have h4 := (ENNReal.Tendsto.const_mul (a := 2) h1 (Or.inr ENNReal.ofNat_ne_top)).add
      (ENNReal.Tendsto.const_mul (a := 2) h2 (Or.inr ENNReal.ofNat_ne_top))
    simpa using h4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [self_mem_nhdsWithin, h1.eventually_lt_const ENNReal.zero_lt_top,
    h2.eventually_lt_const ENNReal.zero_lt_top] with s hs l1 l2
  have e : (fun x v => (h s x v - k s x v) - (h s₀ x v - k s₀ x v)) =
      fun x v => (h s x v - h s₀ x v) - (k s x v - k s₀ x v) := by funext x v; ring
  rw [e]
  exact energy_sub_le hδ ((measurable_slice hh.measurable hs).sub (measurable_slice hh.measurable hs₀))
    ((measurable_slice hk.measurable hs).sub (measurable_slice hk.measurable hs₀)) l1 l2

/-- The difference of two energy solutions without source is the energy solution of the difference of
the terminal values. -/
theorem isEnergySolution_sub {T G C_F κ t δ : ℝ} (hδ : 0 < δ) (ht : t ∈ Set.Icc (0 : ℝ) T)
    {F g : ℝ → Vec3 → Vec3 → ℝ} (hBG : Assembly.IsTheorem41Background T G C_F κ F g)
    {f f' : Vec3 → Vec3 → ℝ} {h k : ℝ → Vec3 → Vec3 → ℝ} (hh : IsEnergySolution κ t δ F f 0 h)
    (hk : IsEnergySolution κ t δ F f' 0 k) :
    IsEnergySolution κ t δ F (fun x v => f x v - f' x v) 0 fun s x v => h s x v - k s x v where
  measurable := isMeasurableOn_sub hh.measurable hk.measurable
  energy_lt_top s hs := by
    refine (energy_sub_le hδ (measurable_slice hh.measurable hs) (measurable_slice hk.measurable hs)
      (hh.energy_lt_top s hs) (hk.energy_lt_top s hs)).trans_lt ?_
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofNat_lt_top (hh.energy_lt_top s hs),
      ENNReal.mul_lt_top ENNReal.ofNat_lt_top (hk.energy_lt_top s hs)⟩
  continuous s₀ hs₀ := tendsto_energy_sub hδ hh hk hs₀
  dissipation_lt_top := by
    rcases ht.1.eq_or_lt with h0 | h0
    · rw [← h0]
      simp
    · obtain ⟨u, d, q, hc⟩ := exists_forwardClasses h0 hδ hh
      obtain ⟨u', d', q', hc'⟩ := exists_forwardClasses h0 hδ hk
      exact lintegral_dissipation_sub_lt_top hδ hc hc'
  terminal := by
    filter_upwards [hh.terminal, hk.terminal] with p h1 h2
    exact congrArg₂ (· - ·) h1 h2
  weak φ hφ s₁ s₂ h1 h12 h2 := by
    have e : ∀ s : ℝ, κ⁻¹ * (∫ p : Vec3 × Vec3,
          (h s p.1 p.2 - k s p.1 p.2) * freeTransport φ p.1 p.2 ∂phaseVol) -
          (κ ^ 2)⁻¹ * (∫ p : Vec3 × Vec3,
            adjointCollision (F s) (fun x v => h s x v - k s x v) p.1 p.2 * φ p.1 p.2 ∂phaseVol) -
          ∫ p : Vec3 × Vec3, (0 : ℝ → Vec3 → Vec3 → ℝ) s p.1 p.2 * φ p.1 p.2 ∂phaseVol =
        weakRate κ F (fun s x v => h s x v - k s x v) φ s := fun s => by simp [weakRate]
    simp only [e]
    rcases ht.1.eq_or_lt with h0 | h0
    · have e1 : s₁ = 0 := le_antisymm (h12.trans (h2.trans_eq h0.symm)) h1
      have e2 : s₂ = 0 := le_antisymm (h2.trans_eq h0.symm) (h1.trans h12)
      subst e1 e2
      simp
    · exact weak_sub hδ h0 ht.2 hBG hh hk hφ h1 h12 h2

end HardSphereFluctuations.Lemma62.FunctionSolutions.FieldFeaturesAux
