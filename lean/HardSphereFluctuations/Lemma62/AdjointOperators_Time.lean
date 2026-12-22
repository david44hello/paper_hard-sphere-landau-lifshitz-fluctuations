-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.AdjointOperators_Bounds
import Mathlib.Tactic

@[expose] public section

/-!
Measurability in time of the sheared forms with a time-dependent background, the
clamped background, and identification of operators from their action on the smooth core.
-/

namespace HardSphereFluctuations.Lemma62.Operators

open scoped BigOperators ENNReal Topology
open MeasureTheory Set Filter HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Spaces

/-! ### Clamped time and backgrounds -/

/-- Projection of `s` onto `[0, t]`. -/
noncomputable def clampT (t s : ℝ) : ℝ := max 0 (min t s)

lemma clampT_mem {t : ℝ} (ht : 0 < t) (s : ℝ) : clampT t s ∈ Set.Icc (0 : ℝ) t :=
  ⟨le_max_left _ _, max_le ht.le (min_le_left _ _)⟩

lemma clampT_eq {t τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) t) : clampT t (t - τ) = t - τ := by
  unfold clampT
  rw [min_eq_right (by linarith [hτ.1]), max_eq_right (by linarith [hτ.2])]

lemma continuous_clampT (t : ℝ) : Continuous fun τ => clampT t (t - τ) := by
  unfold clampT; fun_prop

lemma gb_of_continuous {G : ℝ} {g : ℝ → Vec3 → Vec3 → ℝ}
    (hc : Continuous (fun p : ℝ × Vec3 × Vec3 => g p.1 p.2.1 p.2.2)) (s : ℝ)
    (hb : ∀ x v : Vec3, (1 + norm3 v) ^ 4 * |g s x v| ≤ G) : GB G (g s) where
  meas := (hc.comp (Continuous.prodMk_right s)).measurable
  bound := hb

lemma measurable_clamped {g : ℝ → Vec3 → Vec3 → ℝ} (t : ℝ)
    (hc : Continuous (fun p : ℝ × Vec3 × Vec3 => g p.1 p.2.1 p.2.2)) :
    Measurable fun q : ℝ × (Vec3 × Vec3) => g (clampT t (t - q.1)) q.2.1 q.2.2 :=
  (hc.comp (((continuous_clampT t).comp continuous_fst).prodMk continuous_snd)).measurable

/-! ### Measurability of the sheared forms -/

lemma continuous_shearTime (κ : ℝ) : Continuous fun τ : ℝ => -τ / κ := by fun_prop

lemma meas_lF {W : Vec3 → ℝ} (hW : CollW W) {u w : ℝ → VW W} (hu : Continuous u) (hw : Continuous w) :
    Measurable fun τ => lF hW (u τ) (w τ) := by
  have h := meas_pF hW (gτ := fun _ _ => halfMaxwellian) (fun _ => Classical.choose_spec gb_half)
    ((continuous_halfMaxwellian.comp (continuous_snd.comp continuous_snd)).measurable) hu hw
  exact h.neg

lemma meas_form0 {W : Vec3 → ℝ} (hW : CollW W) {G : ℝ} (κ : ℝ) {gτ : ℝ → Vec3 → Vec3 → ℝ}
    (hg : ∀ τ, GB G (gτ τ)) (hgj : ∀ τ j, GB G (gradX (gτ τ) j))
    (hm : Measurable fun q : ℝ × (Vec3 × Vec3) => gτ q.1 q.2.1 q.2.2)
    (hmj : ∀ j, Measurable fun q : ℝ × (Vec3 × Vec3) => gradX (gτ q.1) j q.2.1 q.2.2)
    (u w : HW1 (fun v => collisionFreq v * W v) hW.nice.cont) :
    Measurable fun τ => form0 hW κ (hg τ) (hgj τ) (sh1L hW.nice.cont (-τ / κ) u)
      (sh1L hW.nice.cont (-τ / κ) w) := by
  have hc := hW.nice.cont
  have hs : ∀ u : HW1 (fun v => collisionFreq v * W v) hc, Continuous fun τ : ℝ =>
      sh1L hc (-τ / κ) u := fun u => (sh1L_continuous hc u).comp (continuous_shearTime κ)
  have h0 : ∀ u, Continuous fun τ : ℝ => c0 hc (sh1L hc (-τ / κ) u) := fun u =>
    (c0 hc).continuous.comp (hs u)
  have hj : ∀ j u, Continuous fun τ : ℝ => cG hc j (sh1L hc (-τ / κ) u) := fun j u =>
    (cG hc j).continuous.comp (hs u)
  simp only [form0_apply]
  refine Measurable.sub (Measurable.const_mul ((meas_lF hW (h0 u) (h0 w)).add
    (Finset.measurable_sum _ fun j _ => meas_lF hW (hj j u) (hj j w))) _)
    (Measurable.const_mul ((meas_pF hW hg hm (h0 u) (h0 w)).add
      (Finset.measurable_sum _ fun j _ => ?_)) _)
  exact (meas_pF hW (gτ := fun τ => gradX (gτ τ) j) (fun τ => hgj τ j) (hmj j) (h0 u) (hj j w)).add
    (meas_pF hW hg hm (hj j u) (hj j w))

lemma meas_form2 {G : ℝ} (κ : ℝ) {gτ : ℝ → Vec3 → Vec3 → ℝ} (hg : ∀ τ, GB G (gτ τ))
    (hm : Measurable fun q : ℝ × (Vec3 × Vec3) => gτ q.1 q.2.1 q.2.2) (u w : Vvarpi) :
    Measurable fun τ => form2 κ (hg τ) (shL continuous_freq_mul_halfMaxwellian (-τ / κ) u)
      (shL continuous_freq_mul_halfMaxwellian (-τ / κ) w) := by
  have hs : ∀ u : Vvarpi, Continuous fun τ : ℝ => shL continuous_freq_mul_halfMaxwellian (-τ / κ) u :=
    fun u => (shL_continuous _ u).comp (continuous_shearTime κ)
  simp only [form2_apply]
  exact ((meas_lF collW_h (hs u) (hs w)).const_mul _).sub
    ((meas_pF collW_h hg hm (hs u) ((hs w).sub (PS.continuous.comp (hs w)))).const_mul _)

/-! ### Identification of operators from the smooth core -/

lemma Q_unique (Q : VM1 →L[ℝ] VM1)
    (h : ∀ f : SmoothCore,
      (comp0 _ (Q (sE _ continuous_freq_mul_unitMaxwellian f)).1 : Vec3 × Vec3 → ℝ)
        =ᵐ[phaseMeasureW (fun v => collisionFreq v * unitMaxwellian v)]
        (fun p => projOrthXV (fun x v => f.fn (x, v)) p.1 p.2) ∧
      (∀ j : Fin 3, (compG _ j (Q (sE _ continuous_freq_mul_unitMaxwellian f)).1 : Vec3 × Vec3 → ℝ)
        =ᵐ[phaseMeasureW (fun v => collisionFreq v * unitMaxwellian v)]
        fun p => projOrthXV (gradX (fun x v => f.fn (x, v)) j) p.1 p.2)) :
    Q = Q1L niceW_freqM := by
  have hc := continuous_freq_mul_unitMaxwellian
  refine hw1_clm_ext _ _ fun f => Subtype.ext (amb_ext (HW_ext ?_) fun j => HW_ext ?_)
  · exact EventuallyEq.trans (ae_of_phW hc freqM_pos (h f).1) (Q1L_sE_comp0 niceW_freqM f).symm
  · exact EventuallyEq.trans (ae_of_phW hc freqM_pos ((h f).2 j))
      (Q1L_sE_compG niceW_freqM f j).symm

lemma int_M_eq {C : ℝ} (hC : 0 ≤ C)
    (hle : ∀ v, unitMaxwellian v ≤ C * (collisionFreq v * halfMaxwellian v)) (q : Vvarpi) :
    ∫ p, unitMaxwellian p.2 * (q : Vec3 × Vec3 → ℝ) p ^ 2 ∂phM =
      ‖lpEmbed continuous_freq_mul_halfMaxwellian continuous_unitMaxwellian freqh_pos
        unitMaxwellian_pos hC hle q‖ ^ 2 := by
  rw [norm_sq_HW continuous_unitMaxwellian unitMaxwellian_pos]
  refine integral_congr_ae ?_
  filter_upwards [lpEmbed_coe continuous_freq_mul_halfMaxwellian continuous_unitMaxwellian freqh_pos
    unitMaxwellian_pos hC hle q] with p hp
  rw [hp]

lemma shL_core {W : Vec3 → ℝ} (hW : Continuous W) (hpos : ∀ v, 0 < W v) (c : ℝ) (f : SmoothCore) :
    (shL hW c ((f.memLp_phaseMeasureW W hW).toLp f.fn) : Vec3 × Vec3 → ℝ) =ᵐ[phM]
      fun p => (fun x v => (coreShift c f).fn (x, v)) p.1 p.2 := by
  have h := c0_sE hW hpos (coreShift c f)
  rw [← sh1L_sE] at h
  exact h

end HardSphereFluctuations.Lemma62.Operators
