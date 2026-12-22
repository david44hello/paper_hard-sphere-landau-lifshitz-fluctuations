-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.AdjointOperators_Proj
public import HardSphereFluctuations.Lemma62.H3_Collision
import HardSphereFluctuations.Lemma62.H2_Basic
import HardSphereFluctuations.Lemma62.H2_Proj
import HardSphereFluctuations.Proofs.OperatorAndBackground
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Tactic

@[expose] public section

/-!
The collision forms `∫ W (B_g u) w` and `∫ W (L u) w` for `W = M, ϖ`, written as
`L²` inner products on the collision space `dx dv dv_* dσ(ω)`; this gives bilinearity and the
bound `C G ‖u‖_{V_W} ‖w‖_{V_W}`.
-/

namespace HardSphereFluctuations.Lemma62.Operators

open scoped BigOperators ENNReal Topology
open MeasureTheory Set Filter HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Spaces
open HardSphereFluctuations.Lemma62.H3 (CollT collM swapT exchT mp_swapT mp_exchT)

/-! ### Admissible weights and kernels -/

/-- The two weights `W = M` and `W = ϖ`. -/
structure CollW (W : Vec3 → ℝ) : Prop where
  cont : Continuous W
  pos : ∀ v, 0 < W v
  lo : ∀ v, unitMaxwellian v ≤ W v
  hi : ∀ v, W v ≤ halfMaxwellian v
  inv : ∀ v w v' w', normSq3 v' + normSq3 w' = normSq3 v + normSq3 w → W v' * W w' = W v * W w

lemma M_mul_inv (v w v' w' : Vec3) (h : normSq3 v' + normSq3 w' = normSq3 v + normSq3 w) :
    unitMaxwellian v' * unitMaxwellian w' = unitMaxwellian v * unitMaxwellian w := by
  have hexp : Real.exp (-(normSq3 v') / 2) * Real.exp (-(normSq3 w') / 2) =
      Real.exp (-(normSq3 v) / 2) * Real.exp (-(normSq3 w) / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; linarith
  unfold unitMaxwellian
  linear_combination ((2 * Real.pi) ^ (-(3 : ℝ) / 2)) ^ 2 * hexp

lemma collW_M : CollW unitMaxwellian where
  cont := continuous_unitMaxwellian
  pos := unitMaxwellian_pos
  lo := fun _ => le_rfl
  hi := unitMaxwellian_le_halfMaxwellian
  inv := M_mul_inv

lemma collW_h : CollW halfMaxwellian where
  cont := continuous_halfMaxwellian
  pos := halfMaxwellian_pos
  lo := unitMaxwellian_le_halfMaxwellian
  hi := fun _ => le_rfl
  inv := fun v w v' w' h => by
    unfold halfMaxwellian
    rw [← Real.sqrt_mul (unitMaxwellian_pos _).le, ← Real.sqrt_mul (unitMaxwellian_pos _).le,
      M_mul_inv v w v' w' h]

lemma CollW.nice {W : Vec3 → ℝ} (h : CollW W) : NiceW (fun v => collisionFreq v * W v) :=
  niceW_freq h.cont h.pos h.lo h.hi

/-- The collision parameter `ω` as a vector. -/
noncomputable def om (t : CollT) : Vec3 := WithLp.ofLp t.2.2.1

/-- `|(v - v_*) · ω|`. -/
noncomputable def adot (t : CollT) : ℝ := |dot3 (sub3 t.1.2 t.2.1) (om t)|

/-- `B(v, v_*, ω)`. -/
noncomputable def Bk (t : CollT) : ℝ := collisionKernelB t.1.2 t.2.1 (om t)

lemma om_sq (t : CollT) : normSq3 (om t) = 1 := H3.sphere_normSq t.2.2

lemma continuous_adot : Continuous adot := H3.continuous_dotω.abs

lemma continuous_Bk : Continuous Bk := continuous_const.max H3.continuous_dotω

lemma Bk_nn (t : CollT) : 0 ≤ Bk t := le_max_left _ _

lemma adot_nn (t : CollT) : 0 ≤ adot t := abs_nonneg _

lemma Bk_le (t : CollT) : Bk t ≤ adot t := max_le (abs_nonneg _) (le_abs_self _)

/-- The polynomial weight `(1 + |w|)^{-8}`. -/
noncomputable def J8 (w : Vec3) : ℝ := ((1 + norm3 w) ^ 8)⁻¹

lemma J8_nn (w : Vec3) : 0 ≤ J8 w := by
  have := norm3_nonneg w
  unfold J8; positivity

lemma continuous_norm3 : Continuous norm3 := Real.continuous_sqrt.comp H2.continuous_normSq3

lemma continuous_J8 : Continuous J8 := by
  refine ((continuous_const.add continuous_norm3).pow 8).inv₀ fun w => ?_
  have h : 0 < 1 + norm3 w := by linarith [norm3_nonneg w]
  exact pow_ne_zero 8 h.ne'

lemma norm_le_norm3 (v : Vec3) : ‖v‖ ≤ norm3 v := by
  refine (pi_norm_le_iff_of_nonneg (norm3_nonneg v)).mpr fun i => ?_
  rw [Real.norm_eq_abs]
  refine Real.abs_le_sqrt ?_
  simp only [normSq3, dot3, Fin.sum_univ_three]
  fin_cases i <;> simp <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]

lemma integrable_J8 : Integrable (fun w : Vec3 => (1 + norm3 w) * J8 w) volume := by
  have h := integrable_one_add_norm (E := Vec3) (μ := volume) (r := 4) (by simp; norm_num)
  refine h.mono' ((continuous_const.add continuous_norm3).mul continuous_J8).aestronglyMeasurable
    (ae_of_all _ fun v => ?_)
  have hn := norm3_nonneg v
  have hL : 1 ≤ 1 + norm3 v := by linarith
  rw [Real.norm_of_nonneg (mul_nonneg (by linarith) (J8_nn v)), Real.rpow_neg (by positivity),
    show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h1 : 1 + ‖v‖ ≤ 1 + norm3 v := by linarith [norm_le_norm3 v]
  have h2 : (1 + norm3 v) * J8 v = ((1 + norm3 v) ^ 7)⁻¹ := by
    unfold J8; field_simp
  rw [h2]
  refine inv_anti₀ (by positivity) ?_
  calc (1 + ‖v‖) ^ 4 ≤ (1 + norm3 v) ^ 4 := pow_le_pow_left₀ (by positivity) h1 4
    _ ≤ (1 + norm3 v) ^ 7 := pow_le_pow_right₀ hL (by norm_num)

lemma one_add_norm3_le_freq : ∃ c : ℝ, 0 < c ∧ ∀ v, 1 + norm3 v ≤ c * collisionFreq v := by
  obtain ⟨c₁, _, hc₁, _, hF⟩ := Proofs.collision_freq_comparable_proof
  refine ⟨2 / c₁, by positivity, fun v => ?_⟩
  have h1 : 1 ≤ weightM v := weightM_ge_one v
  have h2 : norm3 v ≤ weightM v := Real.sqrt_le_sqrt (by linarith)
  have h4 : 2 / c₁ * (c₁ * weightM v) ≤ 2 / c₁ * collisionFreq v :=
    mul_le_mul_of_nonneg_left (hF v).1 (by positivity)
  have h5 : 2 / c₁ * (c₁ * weightM v) = 2 * weightM v := by field_simp
  linarith

lemma adot_le (t : CollT) : adot t ≤ (1 + norm3 t.1.2) * (1 + norm3 t.2.1) := by
  have hv := norm3_nonneg t.1.2
  have hw := norm3_nonneg t.2.1
  have hω : om t 0 * om t 0 + om t 1 * om t 1 + om t 2 * om t 2 = 1 := by
    simpa [normSq3, dot3, Fin.sum_univ_three] using om_sq t
  have e1 : norm3 t.1.2 ^ 2 = normSq3 t.1.2 := H2.norm3_sq_eq _
  have e2 : norm3 t.2.1 ^ 2 = normSq3 t.2.1 := H2.norm3_sq_eq _
  have hcs : (dot3 (sub3 t.1.2 t.2.1) (om t)) ^ 2 ≤ normSq3 (sub3 t.1.2 t.2.1) := by
    have h : (dot3 (sub3 t.1.2 t.2.1) (om t)) ^ 2 ≤ normSq3 (sub3 t.1.2 t.2.1) *
        (om t 0 * om t 0 + om t 1 * om t 1 + om t 2 * om t 2) := by
      simp only [normSq3, dot3, Fin.sum_univ_three]
      nlinarith [sq_nonneg (sub3 t.1.2 t.2.1 0 * om t 1 - sub3 t.1.2 t.2.1 1 * om t 0),
        sq_nonneg (sub3 t.1.2 t.2.1 0 * om t 2 - sub3 t.1.2 t.2.1 2 * om t 0),
        sq_nonneg (sub3 t.1.2 t.2.1 1 * om t 2 - sub3 t.1.2 t.2.1 2 * om t 1)]
    rwa [hω, mul_one] at h
  have hdot : -(norm3 t.1.2 * norm3 t.2.1) ≤ dot3 t.1.2 t.2.1 := by
    refine (abs_le.mp (abs_le_of_sq_le_sq ?_ (mul_nonneg hv hw))).1
    rw [mul_pow, e1, e2]
    simp only [normSq3, dot3, Fin.sum_univ_three]
    nlinarith [sq_nonneg (t.1.2 0 * t.2.1 1 - t.1.2 1 * t.2.1 0),
      sq_nonneg (t.1.2 0 * t.2.1 2 - t.1.2 2 * t.2.1 0),
      sq_nonneg (t.1.2 1 * t.2.1 2 - t.1.2 2 * t.2.1 1)]
  have hexp : normSq3 (sub3 t.1.2 t.2.1) =
      normSq3 t.1.2 - 2 * dot3 t.1.2 t.2.1 + normSq3 t.2.1 := by
    simp only [normSq3, dot3, sub3, Fin.sum_univ_three]; ring
  unfold adot
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  calc (dot3 (sub3 t.1.2 t.2.1) (om t)) ^ 2 ≤ (norm3 t.1.2 + norm3 t.2.1) ^ 2 := by
        refine hcs.trans ?_
        rw [hexp, add_sq, e1, e2]; linarith
    _ ≤ ((1 + norm3 t.1.2) * (1 + norm3 t.2.1)) ^ 2 := by
        refine pow_le_pow_left₀ (by positivity) ?_ 2
        nlinarith [mul_nonneg hv hw]

/-- `∫ |(v - v_*) · ω| (1 + |v_*|)^{-8} dv_* dσ ≤ K λ(v)`. -/
lemma vel_int : ∃ K : ℝ, 0 < K ∧ ∀ p : Vec3 × Vec3,
    ∫⁻ q, ENNReal.ofReal (adot (p, q) * J8 q.1) ∂vsM ≤ ENNReal.ofReal (K * collisionFreq p.2) := by
  have := H3.sphere_finite
  obtain ⟨c, hc, hF⟩ := one_add_norm3_le_freq
  have hI : Integrable (fun q : Vec3 × UnitSphere3 => (1 + norm3 q.1) * J8 q.1) vsM := by
    have h := integrable_J8.mul_prod (integrable_const (μ := sphereMeasure3) (1 : ℝ))
    simpa using h
  have hn : ∀ q : Vec3 × UnitSphere3, 0 ≤ (1 + norm3 q.1) * J8 q.1 := fun q =>
    mul_nonneg (by linarith [norm3_nonneg q.1]) (J8_nn _)
  set I := ∫ q : Vec3 × UnitSphere3, (1 + norm3 q.1) * J8 q.1 ∂vsM with hIdef
  have hI0 : 0 ≤ I := integral_nonneg hn
  refine ⟨c * (I + 1), by positivity, fun p => ?_⟩
  have hv : 0 ≤ 1 + norm3 p.2 := by linarith [norm3_nonneg p.2]
  calc ∫⁻ q, ENNReal.ofReal (adot (p, q) * J8 q.1) ∂vsM
      ≤ ∫⁻ q : Vec3 × UnitSphere3, ENNReal.ofReal (1 + norm3 p.2) *
          ENNReal.ofReal ((1 + norm3 q.1) * J8 q.1) ∂vsM := by
        refine lintegral_mono fun q => ?_
        rw [← ENNReal.ofReal_mul hv]
        refine ENNReal.ofReal_le_ofReal ?_
        calc adot (p, q) * J8 q.1 ≤ ((1 + norm3 p.2) * (1 + norm3 q.1)) * J8 q.1 :=
              mul_le_mul_of_nonneg_right (adot_le (p, q)) (J8_nn _)
          _ = _ := by ring
    _ = ENNReal.ofReal ((1 + norm3 p.2) * I) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ hn), ← ENNReal.ofReal_mul hv]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc (1 + norm3 p.2) * I ≤ (c * collisionFreq p.2) * (I + 1) :=
              mul_le_mul (hF _) (by linarith) hI0 (mul_pos hc (collisionFreq_pos _)).le
          _ = _ := by ring

/-- The constant of `vel_int`. -/
noncomputable def Kc : ℝ := Classical.choose vel_int

lemma Kc_pos : 0 < Kc := (Classical.choose_spec vel_int).1

lemma Kc_spec (p : Vec3 × Vec3) :
    ∫⁻ q, ENNReal.ofReal (adot (p, q) * J8 q.1) ∂vsM ≤ ENNReal.ofReal (Kc * collisionFreq p.2) :=
  (Classical.choose_spec vel_int).2 p

lemma hM_le_J8 : ∃ A : ℝ, 0 < A ∧ ∀ v, halfMaxwellian v ≤ A * J8 v := by
  obtain ⟨C, hC, hle⟩ := H2.one_add_pow_le_exp 4 (show (0 : ℝ) < 1 / 4 by norm_num)
  refine ⟨16 * C, by positivity, fun v => ?_⟩
  have hn := norm3_nonneg v
  have h0 := normSq3_nonneg v
  have e1 : norm3 v ^ 2 = normSq3 v := H2.norm3_sq_eq _
  have h1 : (1 + norm3 v) ^ 8 ≤ 16 * (1 + normSq3 v) ^ 4 := by
    have h2 : (1 + norm3 v) ^ 2 ≤ 2 * (1 + normSq3 v) := by nlinarith [sq_nonneg (norm3 v - 1)]
    calc (1 + norm3 v) ^ 8 = ((1 + norm3 v) ^ 2) ^ 4 := by ring
      _ ≤ (2 * (1 + normSq3 v)) ^ 4 := pow_le_pow_left₀ (by positivity) h2 4
      _ = _ := by ring
  unfold J8
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have h3 := H2.hM_le_exp v
  calc halfMaxwellian v * (1 + norm3 v) ^ 8
      ≤ Real.exp (-(1 / 4 * normSq3 v)) * (16 * (C * Real.exp (1 / 4 * normSq3 v))) :=
        mul_le_mul h3 (h1.trans (by linarith [hle _ h0])) (by positivity) (Real.exp_pos _).le
    _ = 16 * C * (Real.exp (-(1 / 4 * normSq3 v)) * Real.exp (1 / 4 * normSq3 v)) := by ring
    _ = 16 * C := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-- The constant of `hM_le_J8`. -/
noncomputable def Ac : ℝ := Classical.choose hM_le_J8

lemma Ac_pos : 0 < Ac := (Classical.choose_spec hM_le_J8).1

lemma Ac_spec (v : Vec3) : halfMaxwellian v ≤ Ac * J8 v := (Classical.choose_spec hM_le_J8).2 v

/-! ### The basic weighted marginal -/

lemma collM_marginal {W h : Vec3 → ℝ} (hW : CollW W) (hh : Continuous h)
    {A : ℝ} (hA : 0 ≤ A) (hle : ∀ v, h v ≤ A * J8 v) {f : Vec3 × Vec3 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ t, ENNReal.ofReal (W t.1.2 * h t.2.1 * adot t) * f t.1 ∂collM ≤
      ENNReal.ofReal (A * Kc) * ∫⁻ p, f p ∂phaseMeasureW (fun v => collisionFreq v * W v) := by
  have := sfinite_sphere
  have hWv : Continuous fun t : CollT => W t.1.2 :=
    hW.cont.comp (continuous_snd.comp continuous_fst)
  have hhs : Continuous fun t : CollT => h t.2.1 := hh.comp (continuous_fst.comp continuous_snd)
  have hm : Measurable fun t : CollT => ENNReal.ofReal (W t.1.2 * h t.2.1 * adot t) * f t.1 :=
    ((hWv.mul hhs).mul continuous_adot).measurable.ennreal_ofReal.mul (hf.comp measurable_fst)
  unfold collM
  rw [lintegral_prod _ hm.aemeasurable, lintegral_phW hW.nice.cont _ hf,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun p => ?_
  have hWp := (hW.pos p.2).le
  calc ∫⁻ q, ENNReal.ofReal (W p.2 * h q.1 * adot (p, q)) * f p ∂vsM
      ≤ ∫⁻ q, (ENNReal.ofReal (W p.2 * A) * f p) *
          ENNReal.ofReal (adot (p, q) * J8 q.1) ∂vsM := by
        refine lintegral_mono fun q => ?_
        have e : ENNReal.ofReal (W p.2 * h q.1 * adot (p, q)) ≤
            ENNReal.ofReal (W p.2 * A) * ENNReal.ofReal (adot (p, q) * J8 q.1) := by
          rw [← ENNReal.ofReal_mul (mul_nonneg hWp hA)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 := mul_le_mul_of_nonneg_left (hle q.1) (mul_nonneg hWp (adot_nn (p, q)))
          calc W p.2 * h q.1 * adot (p, q) = W p.2 * adot (p, q) * h q.1 := by ring
            _ ≤ _ := h1
            _ = _ := by ring
        calc _ ≤ (ENNReal.ofReal (W p.2 * A) * ENNReal.ofReal (adot (p, q) * J8 q.1)) * f p :=
              mul_le_mul_left e _
          _ = _ := by ring
    _ = (ENNReal.ofReal (W p.2 * A) * f p) *
          ∫⁻ q, ENNReal.ofReal (adot (p, q) * J8 q.1) ∂vsM := by
        refine lintegral_const_mul _ ?_
        exact ((continuous_adot.comp (Continuous.prodMk_right p)).mul
          (continuous_J8.comp continuous_fst)).measurable.ennreal_ofReal
    _ ≤ (ENNReal.ofReal (W p.2 * A) * f p) * ENNReal.ofReal (Kc * collisionFreq p.2) :=
        mul_le_mul_right (Kc_spec p) _
    _ = _ := by
        have h1 : ENNReal.ofReal (W p.2 * A) * ENNReal.ofReal (Kc * collisionFreq p.2) =
            ENNReal.ofReal (A * Kc) * ENNReal.ofReal (collisionFreq p.2 * W p.2) := by
          rw [← ENNReal.ofReal_mul (mul_nonneg hWp hA),
            ← ENNReal.ofReal_mul (mul_nonneg hA Kc_pos.le)]
          congr 1; ring
        calc _ = (ENNReal.ofReal (W p.2 * A) * ENNReal.ofReal (Kc * collisionFreq p.2)) * f p := by
              ring
          _ = _ := by rw [h1]; ring

lemma adot_swapT (t : CollT) : adot (swapT t) = adot t := by
  have hω : om t 0 * om t 0 + om t 1 * om t 1 + om t 2 * om t 2 = 1 := by
    simpa [normSq3, dot3, Fin.sum_univ_three] using om_sq t
  have h1 : dot3 (sub3 (postCollisionV t.1.2 t.2.1 (om t)) (postCollisionVStar t.1.2 t.2.1 (om t)))
      (om t) = -dot3 (sub3 t.1.2 t.2.1) (om t) := by
    simp only [postCollisionV, postCollisionVStar, dot3, sub3, Fin.sum_univ_three]
    linear_combination -2 * ((t.1.2 0 - t.2.1 0) * om t 0 + (t.1.2 1 - t.2.1 1) * om t 1 +
      (t.1.2 2 - t.2.1 2) * om t 2) * hω
  change |dot3 (sub3 (postCollisionV t.1.2 t.2.1 (om t)) (postCollisionVStar t.1.2 t.2.1 (om t)))
    (om t)| = _
  rw [h1, abs_neg]; rfl

lemma adot_exchT (t : CollT) : adot (exchT t) = adot t := by
  have h1 : dot3 (sub3 t.2.1 t.1.2) (om t) = -dot3 (sub3 t.1.2 t.2.1) (om t) := by
    simp only [dot3, sub3, Fin.sum_univ_three]; ring
  change |dot3 (sub3 t.2.1 t.1.2) (om t)| = _
  rw [h1, abs_neg]; rfl

/-- Symmetric weight `W(v) W(v_*) |(v - v_*) · ω|`. -/
noncomputable def symK (W : Vec3 → ℝ) (t : CollT) : ℝ := W t.1.2 * W t.2.1 * adot t

lemma symK_swapT {W : Vec3 → ℝ} (hW : CollW W) (t : CollT) : symK W (swapT t) = symK W t := by
  unfold symK
  rw [adot_swapT]
  congr 1
  exact hW.inv _ _ _ _ (Proofs.elastic_collision_invariants_proof t.1.2 t.2.1 (om t) (om_sq t)).2.1

lemma symK_exchT (W : Vec3 → ℝ) (t : CollT) : symK W (exchT t) = symK W t := by
  unfold symK
  rw [adot_exchT]
  congr 1
  exact mul_comm _ _

/-! ### The two factors -/

/-- `√(W W_* B)`. -/
noncomputable def rD (W : Vec3 → ℝ) (t : CollT) : ℝ := Real.sqrt (W t.1.2 * W t.2.1 * Bk t)

/-- `√(W (M_*/W_*) B) g_*`. -/
noncomputable def rE (W : Vec3 → ℝ) (g : Vec3 → Vec3 → ℝ) (t : CollT) : ℝ :=
  Real.sqrt (W t.1.2 * (unitMaxwellian t.2.1 / W t.2.1) * Bk t) * g t.1.1 t.2.1

lemma cont_v : Continuous fun t : CollT => t.1.2 := continuous_snd.comp continuous_fst

lemma cont_vs : Continuous fun t : CollT => t.2.1 := continuous_fst.comp continuous_snd

lemma qmp_collM {W : Vec3 → ℝ} (hW : NiceW W) {σ : CollT → CollT} (hσ : MeasurePreserving σ collM collM) :
    QuasiMeasurePreserving (fun t => (σ t).1) collM (phaseMeasureW W) := by
  have := sfinite_sphere
  have h1 : QuasiMeasurePreserving (Prod.fst : CollT → Vec3 × Vec3) collM phM :=
    Measure.quasiMeasurePreserving_fst
  have h2 := h1.comp hσ.quasiMeasurePreserving
  exact ⟨h2.measurable, h2.absolutelyContinuous.trans (phM_ac hW.cont hW.pos)⟩

lemma wcomp_D {W : Vec3 → ℝ} (hW : CollW W) {σ : CollT → CollT}
    (hσ : MeasurePreserving σ collM collM) (hk : ∀ t, symK W (σ t) = symK W t) :
    WComp (fun v => collisionFreq v * W v) collM (rD W) (fun t => (σ t).1) (Ac * Kc) where
  hρ := (((hW.cont.comp cont_v).mul (hW.cont.comp cont_vs)).mul continuous_Bk).measurable.sqrt
  hΘ := qmp_collM hW.nice hσ
  bound := fun f hf => by
    have hm : Measurable fun t : CollT => ENNReal.ofReal (symK W t) * f t.1 :=
      (((hW.cont.comp cont_v).mul (hW.cont.comp cont_vs)).mul
        continuous_adot).measurable.ennreal_ofReal.mul (hf.comp measurable_fst)
    calc ∫⁻ t, ENNReal.ofReal (rD W t ^ 2) * f (σ t).1 ∂collM
        ≤ ∫⁻ t, ENNReal.ofReal (symK W (σ t)) * f (σ t).1 ∂collM := by
          refine lintegral_mono fun t => mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
          have hWW := (mul_pos (hW.pos t.1.2) (hW.pos t.2.1)).le
          unfold rD
          rw [Real.sq_sqrt (mul_nonneg hWW (Bk_nn t)), hk]
          exact mul_le_mul_of_nonneg_left (Bk_le t) hWW
      _ = ∫⁻ t, ENNReal.ofReal (symK W t) * f t.1 ∂collM :=
          hσ.lintegral_comp (f := fun t : CollT => ENNReal.ofReal (symK W t) * f t.1) hm
      _ ≤ _ := collM_marginal hW hW.cont Ac_pos.le
          (fun v => (hW.hi v).trans (Ac_spec v)) hf

/-- Admissible backgrounds: jointly measurable with `(1 + |v|)⁴ |g| ≤ G`. -/
structure GB (G : ℝ) (g : Vec3 → Vec3 → ℝ) : Prop where
  meas : Measurable (Function.uncurry g)
  bound : ∀ x v : Vec3, (1 + norm3 v) ^ 4 * |g x v| ≤ G

lemma GB.nn {G : ℝ} {g : Vec3 → Vec3 → ℝ} (h : GB G g) : 0 ≤ G := by
  refine le_trans ?_ (h.bound 0 0)
  have := norm3_nonneg 0
  positivity

lemma GB.sq_le {G : ℝ} {g : Vec3 → Vec3 → ℝ} (h : GB G g) (x v : Vec3) :
    g x v ^ 2 ≤ G ^ 2 * J8 v := by
  have hn := norm3_nonneg v
  unfold J8
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have h1 := pow_le_pow_left₀ (by positivity) (h.bound x v) 2
  rw [mul_pow, sq_abs] at h1
  calc g x v ^ 2 * (1 + norm3 v) ^ 8 = ((1 + norm3 v) ^ 4) ^ 2 * g x v ^ 2 := by ring
    _ ≤ _ := h1

lemma measurable_g_vs {G : ℝ} {g : Vec3 → Vec3 → ℝ} (h : GB G g) :
    Measurable fun t : CollT => g t.1.1 t.2.1 :=
  h.meas.comp ((continuous_fst.comp continuous_fst).prodMk cont_vs).measurable

lemma wcomp_E {W : Vec3 → ℝ} (hW : CollW W) {G : ℝ} {g : Vec3 → Vec3 → ℝ} (hg : GB G g) :
    WComp (fun v => collisionFreq v * W v) collM (rE W g) (fun t => t.1) (G ^ 2 * Kc) where
  hρ := (((hW.cont.comp cont_v).measurable.mul ((continuous_unitMaxwellian.comp cont_vs).measurable.div
    (hW.cont.comp cont_vs).measurable)).mul continuous_Bk.measurable).sqrt.mul (measurable_g_vs hg)
  hΘ := qmp_collM hW.nice (MeasurePreserving.id _)
  bound := fun f hf => by
    refine le_trans (lintegral_mono fun t => mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
      (collM_marginal hW (h := fun v => G ^ 2 * J8 v) (continuous_const.mul continuous_J8)
        (sq_nonneg G) (fun _ => le_rfl) hf)
    have hWv := (hW.pos t.1.2).le
    have hr0 : 0 ≤ unitMaxwellian t.2.1 / W t.2.1 :=
      div_nonneg (unitMaxwellian_pos _).le (hW.pos _).le
    have hr1 : unitMaxwellian t.2.1 / W t.2.1 ≤ 1 := (div_le_one (hW.pos _)).mpr (hW.lo _)
    unfold rE
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (mul_nonneg hWv hr0) (Bk_nn t))]
    have h1 : W t.1.2 * (unitMaxwellian t.2.1 / W t.2.1) * Bk t ≤ W t.1.2 * adot t := by
      have := mul_le_mul (mul_le_of_le_one_right hWv hr1) (Bk_le t) (Bk_nn t) hWv
      exact this
    calc _ ≤ (W t.1.2 * adot t) * (G ^ 2 * J8 t.2.1) :=
          mul_le_mul h1 (hg.sq_le _ _) (sq_nonneg _) (mul_nonneg hWv (adot_nn t))
      _ = _ := by ring

/-! ### The collision forms as inner products -/

/-- The bilinear form `(u, w) ↦ ⟪D u, E w⟫`. -/
noncomputable def innerB {V₁ V₂ L : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    (D : V₁ →L[ℝ] L) (E : V₂ →L[ℝ] L) : V₁ →L[ℝ] V₂ →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun u w => inner ℝ (D u) (E w))
      (fun u u' w => by rw [map_add, inner_add_left])
      (fun c u w => by rw [map_smul, real_inner_smul_left, smul_eq_mul])
      (fun u w w' => by rw [map_add, inner_add_right])
      (fun c u w => by rw [map_smul, real_inner_smul_right, smul_eq_mul])) (‖D‖ * ‖E‖)
    (fun u w => by
      change ‖inner ℝ (D u) (E w)‖ ≤ _
      refine (norm_inner_le_norm _ _).trans ?_
      calc ‖D u‖ * ‖E w‖ ≤ (‖D‖ * ‖u‖) * (‖E‖ * ‖w‖) :=
            mul_le_mul (D.le_opNorm u) (E.le_opNorm w) (norm_nonneg _) (by positivity)
        _ = _ := by ring)

@[simp] lemma innerB_apply {V₁ V₂ L : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    (D : V₁ →L[ℝ] L) (E : V₂ →L[ℝ] L) (u : V₁) (w : V₂) :
    innerB D E u w = inner ℝ (D u) (E w) := rfl

/-- The weighted velocity space `V_W = L²(λ W dx dv)`. -/
noncomputable abbrev VW (W : Vec3 → ℝ) := HW (fun v => collisionFreq v * W v)

section forms

variable {W : Vec3 → ℝ} (hW : CollW W)

/-- `u ↦ √(W W_* B) Δu`. -/
noncomputable def DL : VW W →L[ℝ] Lp ℝ 2 collM :=
  wcompL (wcomp_D hW mp_swapT (symK_swapT hW)) +
  wcompL (wcomp_D hW (mp_exchT.comp mp_swapT)
    (fun t => (symK_exchT W (swapT t)).trans (symK_swapT hW t))) -
  wcompL (wcomp_D hW (MeasurePreserving.id _) (fun _ => rfl)) -
  wcompL (wcomp_D hW mp_exchT (symK_exchT W))

/-- `w ↦ √(W (M_*/W_*) B) g_* w`. -/
noncomputable def EL {G : ℝ} {g : Vec3 → Vec3 → ℝ} (hg : GB G g) : VW W →L[ℝ] Lp ℝ 2 collM :=
  wcompL (wcomp_E hW hg)

/-- `Δu` on the collision space. -/
noncomputable def pdT (U : Vec3 → Vec3 → ℝ) (t : CollT) : ℝ := pairDiff (U t.1.1) t.1.2 t.2.1 (om t)

lemma DL_coe_of {u : VW W} {U : Vec3 → Vec3 → ℝ}
    (hU : (u : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => U p.1 p.2) :
    (DL hW u : CollT → ℝ) =ᵐ[collM] fun t => rD W t * pdT U t := by
  have hU' := ae_to_phW (fun v => collisionFreq v * W v) hU
  have e : DL hW u = wcompL (wcomp_D hW mp_swapT (symK_swapT hW)) u +
    wcompL (wcomp_D hW (mp_exchT.comp mp_swapT)
      (fun t => (symK_exchT W (swapT t)).trans (symK_swapT hW t))) u -
    wcompL (wcomp_D hW (MeasurePreserving.id _) (fun _ => rfl)) u -
    wcompL (wcomp_D hW mp_exchT (symK_exchT W)) u := rfl
  rw [e]
  filter_upwards [Lp.coeFn_sub (wcompL (wcomp_D hW mp_swapT (symK_swapT hW)) u +
      wcompL (wcomp_D hW (mp_exchT.comp mp_swapT)
        (fun t => (symK_exchT W (swapT t)).trans (symK_swapT hW t))) u -
      wcompL (wcomp_D hW (MeasurePreserving.id _) (fun _ => rfl)) u)
      (wcompL (wcomp_D hW mp_exchT (symK_exchT W)) u),
    Lp.coeFn_sub (wcompL (wcomp_D hW mp_swapT (symK_swapT hW)) u +
      wcompL (wcomp_D hW (mp_exchT.comp mp_swapT)
        (fun t => (symK_exchT W (swapT t)).trans (symK_swapT hW t))) u)
      (wcompL (wcomp_D hW (MeasurePreserving.id _) (fun _ => rfl)) u),
    Lp.coeFn_add (wcompL (wcomp_D hW mp_swapT (symK_swapT hW)) u)
      (wcompL (wcomp_D hW (mp_exchT.comp mp_swapT)
        (fun t => (symK_exchT W (swapT t)).trans (symK_swapT hW t))) u),
    wcompL_coe_of (wcomp_D hW mp_swapT (symK_swapT hW)) hU',
    wcompL_coe_of (wcomp_D hW (mp_exchT.comp mp_swapT)
      (fun t => (symK_exchT W (swapT t)).trans (symK_swapT hW t))) hU',
    wcompL_coe_of (wcomp_D hW (MeasurePreserving.id _) (fun _ => rfl)) hU',
    wcompL_coe_of (wcomp_D hW mp_exchT (symK_exchT W)) hU'] with t h1 h2 h3 h4 h5 h6 h7
  rw [h1, Pi.sub_apply, h2, Pi.sub_apply, h3, Pi.add_apply, h4, h5, h6, h7]
  change rD W t * U t.1.1 (postCollisionV t.1.2 t.2.1 (om t)) +
    rD W t * U t.1.1 (postCollisionVStar t.1.2 t.2.1 (om t)) - rD W t * U t.1.1 t.1.2 -
    rD W t * U t.1.1 t.2.1 = _
  unfold pdT pairDiff
  ring

lemma EL_coe_of {G : ℝ} {g : Vec3 → Vec3 → ℝ} (hg : GB G g) {w : VW W} {V : Vec3 → Vec3 → ℝ}
    (hV : (w : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => V p.1 p.2) :
    (EL hW hg w : CollT → ℝ) =ᵐ[collM] fun t => rE W g t * V t.1.1 t.1.2 :=
  wcompL_coe_of (wcomp_E hW hg) (ae_to_phW _ hV)

/-- `(u, w) ↦ ∫ W (B_g u) w`. -/
noncomputable def pF {G : ℝ} {g : Vec3 → Vec3 → ℝ} (hg : GB G g) : VW W →L[ℝ] VW W →L[ℝ] ℝ :=
  innerB (DL hW) (EL hW hg)

/-- Integrand of the collision form. -/
noncomputable def fW (W : Vec3 → ℝ) (g U V : Vec3 → Vec3 → ℝ) (t : CollT) : ℝ :=
  W t.1.2 * (Bk t * halfMaxwellian t.2.1 * g t.1.1 t.2.1 * pdT U t) * V t.1.1 t.1.2

include hW in
lemma rD_mul_rE (g : Vec3 → Vec3 → ℝ) (t : CollT) :
    rD W t * rE W g t = W t.1.2 * (Bk t * halfMaxwellian t.2.1 * g t.1.1 t.2.1) := by
  have hv := hW.pos t.1.2
  have hs := hW.pos t.2.1
  have hB := Bk_nn t
  have h1 : Real.sqrt (W t.1.2 * W t.2.1 * Bk t) *
      Real.sqrt (W t.1.2 * (unitMaxwellian t.2.1 / W t.2.1) * Bk t) =
      W t.1.2 * Bk t * halfMaxwellian t.2.1 := by
    rw [← Real.sqrt_mul (by positivity)]
    have e : W t.1.2 * W t.2.1 * Bk t * (W t.1.2 * (unitMaxwellian t.2.1 / W t.2.1) * Bk t) =
        (W t.1.2 * Bk t) ^ 2 * unitMaxwellian t.2.1 := by
      field_simp
    rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    rfl
  unfold rD rE
  rw [← mul_assoc, h1]; ring

lemma pF_eq {G : ℝ} {g : Vec3 → Vec3 → ℝ} (hg : GB G g) {u w : VW W} {U V : Vec3 → Vec3 → ℝ}
    (hU : (u : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => U p.1 p.2)
    (hV : (w : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => V p.1 p.2) :
    Integrable (fW W g U V) collM ∧ pF hW hg u w = ∫ t, fW W g U V t ∂collM := by
  have hae : (fun t => inner ℝ ((DL hW u : CollT → ℝ) t) ((EL hW hg w : CollT → ℝ) t)) =ᵐ[collM]
      fW W g U V := by
    filter_upwards [DL_coe_of hW hU, EL_coe_of hW hg hV] with t h1 h2
    rw [h1, h2]
    simp only [RCLike.inner_apply, conj_trivial]
    have := rD_mul_rE hW g t
    unfold fW
    linear_combination (pdT U t * V t.1.1 t.1.2) * this
  refine ⟨(L2.integrable_inner (𝕜 := ℝ) (DL hW u) (EL hW hg w)).congr hae, ?_⟩
  unfold pF
  rw [innerB_apply, L2.inner_def]
  exact integral_congr_ae hae

/-- Fubini: the collision form is the phase-space integral of `W (B_g u) w`. -/
lemma pF_phase {G : ℝ} {g : Vec3 → Vec3 → ℝ} (hg : GB G g) {u w : VW W} {U V : Vec3 → Vec3 → ℝ}
    (hU : (u : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => U p.1 p.2)
    (hV : (w : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => V p.1 p.2) :
    Integrable (fun p : Vec3 × Vec3 => W p.2 * adjointPerturbXV g U p.1 p.2 * V p.1 p.2) phM ∧
    ∫ p : Vec3 × Vec3, W p.2 * adjointPerturbXV g U p.1 p.2 * V p.1 p.2 ∂phM = pF hW hg u w := by
  have := H3.sphere_finite
  obtain ⟨h1, h2⟩ := pF_eq hW hg hU hV
  have hae : (fun p : Vec3 × Vec3 => ∫ q, fW W g U V (p, q) ∂vsM) =ᵐ[phM]
      fun p => W p.2 * adjointPerturbXV g U p.1 p.2 * V p.1 p.2 := by
    have h3 : ∀ᵐ p ∂phM, Integrable (fun q => fW W g U V (p, q)) vsM := h1.prod_right_ae
    filter_upwards [h3] with p hp
    rw [integral_prod _ hp]
    simp only [fW, integral_mul_const, integral_const_mul]
    rfl
  have h4 : Integrable (fun p : Vec3 × Vec3 => ∫ q, fW W g U V (p, q) ∂vsM) phM :=
    h1.integral_prod_left
  refine ⟨h4.congr hae, ?_⟩
  rw [← integral_congr_ae hae, h2]
  exact (integral_prod _ h1).symm

lemma gb_half : ∃ G : ℝ, GB G (fun _ : Vec3 => halfMaxwellian) := by
  refine ⟨Ac, (continuous_halfMaxwellian.comp continuous_snd).measurable, fun x v => ?_⟩
  have hn := norm3_nonneg v
  have h1 := Ac_spec v
  have h2 : J8 v ≤ ((1 + norm3 v) ^ 4)⁻¹ := by
    unfold J8
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
  rw [abs_of_pos (halfMaxwellian_pos v)]
  calc (1 + norm3 v) ^ 4 * halfMaxwellian v ≤ (1 + norm3 v) ^ 4 * (Ac * ((1 + norm3 v) ^ 4)⁻¹) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 Ac_pos.le)) (by positivity)
    _ = Ac := by field_simp

/-- `(u, w) ↦ ∫ W (L u) w`, with `L = -B_ϖ`. -/
noncomputable def lF : VW W →L[ℝ] VW W →L[ℝ] ℝ := -pF hW (Classical.choose_spec gb_half)

lemma lF_apply (u w : VW W) : lF hW u w = -pF hW (Classical.choose_spec gb_half) u w := rfl

lemma lF_phase {u w : VW W} {U V : Vec3 → Vec3 → ℝ}
    (hU : (u : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => U p.1 p.2)
    (hV : (w : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => V p.1 p.2) :
    Integrable (fun p : Vec3 × Vec3 => W p.2 * linBoltzOpXV U p.1 p.2 * V p.1 p.2) phM ∧
    ∫ p : Vec3 × Vec3, W p.2 * linBoltzOpXV U p.1 p.2 * V p.1 p.2 ∂phM = lF hW u w := by
  obtain ⟨h1, h2⟩ := pF_phase hW (Classical.choose_spec gb_half) hU hV
  have he : (fun p : Vec3 × Vec3 => W p.2 * linBoltzOpXV U p.1 p.2 * V p.1 p.2) =
      fun p => -(W p.2 * adjointPerturbXV (fun _ => halfMaxwellian) U p.1 p.2 * V p.1 p.2) := by
    funext p; rw [H3.linBoltz_eq_perturb]; ring
  rw [he, lF_apply, ← h2]
  exact ⟨h1.neg, integral_neg _⟩

/-! ### Bounds -/

lemma DL_norm (u : VW W) : ‖DL hW u‖ ≤ 4 * Real.sqrt (Ac * Kc) * ‖u‖ := by
  have h1 := wcompL_norm_le (wcomp_D hW mp_swapT (symK_swapT hW)) u
  have h2 := wcompL_norm_le (wcomp_D hW (mp_exchT.comp mp_swapT)
    (fun t => (symK_exchT W (swapT t)).trans (symK_swapT hW t))) u
  have h3 := wcompL_norm_le (wcomp_D hW (MeasurePreserving.id _) (fun _ => rfl)) u
  have h4 := wcompL_norm_le (wcomp_D hW mp_exchT (symK_exchT W)) u
  have e : DL hW u = wcompL (wcomp_D hW mp_swapT (symK_swapT hW)) u +
    wcompL (wcomp_D hW (mp_exchT.comp mp_swapT)
      (fun t => (symK_exchT W (swapT t)).trans (symK_swapT hW t))) u -
    wcompL (wcomp_D hW (MeasurePreserving.id _) (fun _ => rfl)) u -
    wcompL (wcomp_D hW mp_exchT (symK_exchT W)) u := rfl
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add_left (norm_sub_le _ _) _).trans ?_
  refine (add_le_add_left (add_le_add_left (norm_add_le _ _) _) _).trans ?_
  linarith

lemma EL_norm {G : ℝ} {g : Vec3 → Vec3 → ℝ} (hg : GB G g) (w : VW W) :
    ‖EL hW hg w‖ ≤ G * Real.sqrt Kc * ‖w‖ := by
  have h := wcompL_norm_le (wcomp_E hW hg) w
  rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hg.nn] at h

end forms

/-- The universal constant in the bound of the collision forms. -/
noncomputable def Cb : ℝ := 4 * Real.sqrt (Ac * Kc) * Real.sqrt Kc

lemma Cb_nn : 0 ≤ Cb := by unfold Cb; positivity

lemma pF_le {W : Vec3 → ℝ} (hW : CollW W) {G : ℝ} {g : Vec3 → Vec3 → ℝ} (hg : GB G g) (u w : VW W) :
    |pF hW hg u w| ≤ Cb * G * ‖u‖ * ‖w‖ := by
  have hG := hg.nn
  unfold pF
  rw [innerB_apply]
  refine (abs_real_inner_le_norm _ _).trans ?_
  calc ‖DL hW u‖ * ‖EL hW hg w‖ ≤ (4 * Real.sqrt (Ac * Kc) * ‖u‖) * (G * Real.sqrt Kc * ‖w‖) :=
        mul_le_mul (DL_norm hW u) (EL_norm hW hg w) (norm_nonneg _) (by positivity)
    _ = _ := by unfold Cb; ring

/-- The constant for `L`. -/
noncomputable def CL : ℝ := Cb * Classical.choose gb_half

lemma CL_nn : 0 ≤ CL := mul_nonneg Cb_nn (Classical.choose_spec gb_half).nn

lemma lF_le {W : Vec3 → ℝ} (hW : CollW W) (u w : VW W) : |lF hW u w| ≤ CL * ‖u‖ * ‖w‖ := by
  rw [lF_apply, abs_neg]
  exact pF_le hW _ u w

end HardSphereFluctuations.Lemma62.Operators
