-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.AdjointOperators_Coer
import HardSphereFluctuations.Lemma62.H2_Basic
import HardSphereFluctuations.Lemma62.H2_Proj
import Mathlib.Tactic

@[expose] public section

/-!
The `ϖ`-adjoint of `P` on `V_ϖ` (so that `∫ ϖ (Q B_g u) w = ∫ ϖ (B_g u) (w - P* w)`)
and measurability in time of the collision forms along continuous curves.
-/

namespace HardSphereFluctuations.Lemma62.Operators

open scoped BigOperators ENNReal Topology
open MeasureTheory Set Filter HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Spaces
open HardSphereFluctuations.Lemma62.H3 (CollT collM swapT exchT mp_swapT mp_exchT)

/-! ### The adjoint projection -/

lemma abs_invBasis_le (i : Fin 5) (v : Vec3) : |invBasis i v| ≤ 3 * (1 + normSq3 v) := by
  have h0 := normSq3_nonneg v
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  calc invBasis i v ^ 2 ≤ 9 * (1 + normSq3 v) ^ 2 := H2.invBasis_sq_le i v
    _ = _ := by ring

lemma rankOne_S (i : Fin 5) :
    RankOne (fun v => collisionFreq v * halfMaxwellian v) (fun v => collisionFreq v * halfMaxwellian v)
      (fun v => halfMaxwellian v * invBasis i v) (fun v => halfMaxwellian v * invBasis i v) := by
  have hN := niceW_freqh
  obtain ⟨c₁, hc₁, hF⟩ := collisionFreq_lower_bound
  obtain ⟨C, hC, hhi⟩ := hN.upper
  have hb : Continuous fun v => halfMaxwellian v * invBasis i v :=
    continuous_halfMaxwellian.mul (H2.continuous_invBasis i)
  refine ⟨hN.cont, hN.pos, hN.cont, hN.pos, hb.measurable, hb.measurable, ?_, ?_⟩
  · refine ((H2.integrable_poly_hM 2).const_mul (9 * c₁⁻¹)).mono'
      ((hb.measurable.pow_const 2).div hN.cont.measurable).aestronglyMeasurable (ae_of_all _ fun v => ?_)
    have hh := halfMaxwellian_pos v
    have hf := collisionFreq_pos v
    rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    have h1 : 1 ≤ c₁⁻¹ * collisionFreq v := by
      rw [inv_mul_eq_div, le_div_iff₀ hc₁, one_mul]; exact hF v
    have h2 := H2.invBasis_sq_le i v
    calc (halfMaxwellian v * invBasis i v) ^ 2 = halfMaxwellian v ^ 2 * (invBasis i v ^ 2 * 1) := by ring
      _ ≤ halfMaxwellian v ^ 2 * ((9 * (1 + normSq3 v) ^ 2) * (c₁⁻¹ * collisionFreq v)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h2 h1 zero_le_one ((sq_nonneg _).trans h2)) (sq_nonneg _)
      _ = _ := by ring
  · refine ((H2.integrable_poly_hM 3).const_mul (C * 9)).mono'
      (hN.cont.mul (hb.pow 2)).aestronglyMeasurable (ae_of_all _ fun v => ?_)
    have hW := hN.pos v
    have hh := halfMaxwellian_pos v
    have h1 := H2.hM_le_one v
    have h0 := normSq3_nonneg v
    have h2 : (halfMaxwellian v * invBasis i v) ^ 2 ≤ 9 * (1 + normSq3 v) ^ 2 := by
      rw [mul_pow]
      exact (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hh.le h1)).trans (H2.invBasis_sq_le i v)
    rw [Real.norm_of_nonneg (mul_nonneg hW.le (sq_nonneg _))]
    calc _ ≤ (C * ((1 + normSq3 v) * halfMaxwellian v)) * (9 * (1 + normSq3 v) ^ 2) :=
          mul_le_mul (hhi v) h2 (sq_nonneg _) (hW.le.trans (hhi v))
      _ = _ := by ring

/-- The `ϖ`-adjoint `P*` of `P` on `V_ϖ`. -/
noncomputable def PS : VW halfMaxwellian →L[ℝ] VW halfMaxwellian := ∑ i : Fin 5, rankL (rankOne_S i)

/-- `P* V` for functions. -/
noncomputable def psF (V : Vec3 → Vec3 → ℝ) (x v : Vec3) : ℝ :=
  ∑ i : Fin 5, fcoef (fun v => halfMaxwellian v * invBasis i v) (fun p => V p.1 p.2) x *
    (halfMaxwellian v * invBasis i v)

lemma PS_coe_of {w : VW halfMaxwellian} {V : Vec3 → Vec3 → ℝ}
    (hV : (w : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => V p.1 p.2) :
    (PS w : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => psF V p.1 p.2 := by
  have h1 : PS w = ∑ i : Fin 5, rankL (rankOne_S i) w := by unfold PS; rw [_root_.sum_apply]
  rw [h1]
  have h2 : ∀ᵐ p ∂phM, ∀ i : Fin 5, (rankL (rankOne_S i) w : Vec3 × Vec3 → ℝ) p =
      fcoef (fun v => halfMaxwellian v * invBasis i v) (fun p => V p.1 p.2) p.1 *
        (halfMaxwellian p.2 * invBasis i p.2) :=
    ae_all_iff.mpr fun i => rankL_coe_of (rankOne_S i) hV
  filter_upwards [coe_sum_ae niceW_freqh.cont niceW_freqh.pos Finset.univ
    (fun i => rankL (rankOne_S i) w), h2] with p e1 e2
  rw [e1]
  exact Finset.sum_congr rfl fun i _ => e2 i

/-! ### Pointwise control of `B_g U` for bounded continuous `U` -/

lemma kerB_int_le (v : Vec3) : ∫ q, kerB v q ∂vsM ≤ Ac * Kc * collisionFreq v := by
  have hR : 0 ≤ Ac * Kc * collisionFreq v :=
    mul_nonneg (mul_pos Ac_pos Kc_pos).le (collisionFreq_pos v).le
  rw [← ENNReal.ofReal_le_ofReal_iff hR,
    ofReal_integral_eq_lintegral_ofReal (integrable_kerB v) (ae_of_all _ (kerB_nn v))]
  calc ∫⁻ q, ENNReal.ofReal (kerB v q) ∂vsM
      ≤ ∫⁻ q, ENNReal.ofReal Ac * ENNReal.ofReal (adot ((0, v), q) * J8 q.1) ∂vsM := by
        refine lintegral_mono fun q => ?_
        rw [← ENNReal.ofReal_mul Ac_pos.le]
        refine ENNReal.ofReal_le_ofReal ?_
        calc kerB v q ≤ adot ((0, v), q) * (Ac * J8 q.1) :=
              mul_le_mul (Bk_le ((0, v), q)) (Ac_spec _) (halfMaxwellian_pos _).le (adot_nn _)
          _ = _ := by ring
    _ ≤ ENNReal.ofReal Ac * ENNReal.ofReal (Kc * collisionFreq v) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul_right (Kc_spec (0, v)) _
    _ = _ := by rw [← ENNReal.ofReal_mul Ac_pos.le, mul_assoc]

lemma abs_le_G {G : ℝ} {g : Vec3 → Vec3 → ℝ} (hg : GB G g) (x v : Vec3) : |g x v| ≤ G :=
  abs_le_of_weight4 (hg.bound x v)

lemma measurable_pdT {U : Vec3 → Vec3 → ℝ} (hU : Measurable (Function.uncurry U)) :
    Measurable (pdT U) := by
  have hu1 : Measurable (fun t : CollT => U t.1.1 t.1.2) := hU.comp measurable_fst
  have hu2 : Measurable (fun t : CollT => U t.1.1 t.2.1) := hU.comp (mp_exchT.measurable.fst)
  have hu3 : Measurable (fun t : CollT => U t.1.1 (postCollisionV t.1.2 t.2.1 (om t))) :=
    hU.comp (mp_swapT.measurable.fst)
  have hu4 : Measurable (fun t : CollT => U t.1.1 (postCollisionVStar t.1.2 t.2.1 (om t))) :=
    hU.comp ((mp_exchT.measurable.comp mp_swapT.measurable).fst)
  exact ((hu3.add hu4).sub hu1).sub hu2

lemma adj_control {G C : ℝ} {g U : Vec3 → Vec3 → ℝ} (hg : GB G g)
    (hUc : Continuous (Function.uncurry U)) (hUb : ∀ x v, |U x v| ≤ C) :
    Measurable (fun p : Vec3 × Vec3 => adjointPerturbXV g U p.1 p.2) ∧
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x v, |adjointPerturbXV g U x v| ≤ K * (1 + normSq3 v) := by
  have := sfinite_sphere
  have hG := hg.nn
  have hC : 0 ≤ C := (abs_nonneg _).trans (hUb 0 0)
  have hUx : ∀ x, Continuous (U x) := fun x => hUc.comp (Continuous.prodMk_right x)
  have hgx : ∀ x, Measurable (g x) := fun x => hg.meas.comp measurable_prodMk_left
  have hE := fun x v => adjointPerturb_eq (hgx x) (abs_le_G hg x) (hUx x) (hUb x) v
  constructor
  · have hm : Measurable fun t : CollT => Bk t * halfMaxwellian t.2.1 * (g t.1.1 t.2.1 * pdT U t) :=
      (continuous_Bk.mul (continuous_halfMaxwellian.comp cont_vs)).measurable.mul
        ((measurable_g_vs hg).mul (measurable_pdT hUc.measurable))
    have e : (fun p : Vec3 × Vec3 => adjointPerturbXV g U p.1 p.2) = fun p => ∫ q : Vec3 × UnitSphere3,
        Bk (p, q) * halfMaxwellian q.1 * (g p.1 q.1 * pdT U (p, q)) ∂vsM := funext fun p =>
      (hE p.1 p.2).2
    rw [e]
    exact hm.stronglyMeasurable.integral_prod_right.measurable
  · obtain ⟨_, c₂, _, hc₂, hF⟩ := H2.freq_bounds
    have hAK := (mul_pos Ac_pos Kc_pos).le
    refine ⟨(G * (4 * C)) * (Ac * Kc * c₂), by positivity, fun x v => ?_⟩
    have hpb : ∀ q : Vec3 × UnitSphere3, |pairDiff (U x) v q.1 (WithLp.ofLp q.2.1)| ≤ 4 * C := fun q => by
      have e1 := abs_le.mp (hUb x (postCollisionV v q.1 (WithLp.ofLp q.2.1)))
      have e2 := abs_le.mp (hUb x (postCollisionVStar v q.1 (WithLp.ofLp q.2.1)))
      have e3 := abs_le.mp (hUb x v)
      have e4 := abs_le.mp (hUb x q.1)
      unfold pairDiff
      rw [abs_le]
      constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, e4.1, e4.2]
    change |adjointPerturbVel (g x) (U x) v| ≤ _
    rw [(hE x v).2]
    calc |∫ q, kerB v q * (g x q.1 * pairDiff (U x) v q.1 (WithLp.ofLp q.2.1)) ∂vsM|
        ≤ ∫ q, (G * (4 * C)) * kerB v q ∂vsM := by
          rw [← Real.norm_eq_abs]
          refine norm_integral_le_of_norm_le ((integrable_kerB v).const_mul _) (ae_of_all _ fun q => ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (kerB_nn v q), mul_comm]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (abs_le_G hg _ _) (hpb q) (abs_nonneg _) hG) (kerB_nn v q)
      _ = (G * (4 * C)) * ∫ q, kerB v q ∂vsM := integral_const_mul _ _
      _ ≤ (G * (4 * C)) * (Ac * Kc * (c₂ * (1 + normSq3 v))) :=
          mul_le_mul_of_nonneg_left ((kerB_int_le v).trans
            (mul_le_mul_of_nonneg_left (hF v).2 hAK)) (by positivity)
      _ = _ := by ring

/-! ### The adjoint identity -/

lemma proj_adjoint {F V : Vec3 → Vec3 → ℝ} (hF : Measurable fun p : Vec3 × Vec3 => F p.1 p.2)
    {K : ℝ} (hK : 0 ≤ K) (hFb : ∀ x v, |F x v| ≤ K * (1 + normSq3 v))
    (hVc : Continuous (Function.uncurry V)) (hVs : HasCompactSupport (Function.uncurry V)) :
    Integrable (fun p : Vec3 × Vec3 => halfMaxwellian p.2 * projInvariantsXV F p.1 p.2 * V p.1 p.2) phM ∧
    ∫ p : Vec3 × Vec3, halfMaxwellian p.2 * projInvariantsXV F p.1 p.2 * V p.1 p.2 ∂phM =
      ∫ p : Vec3 × Vec3, halfMaxwellian p.2 * F p.1 p.2 * psF V p.1 p.2 ∂phM := by
  set d : Fin 5 → Vec3 → ℝ := fun i =>
    fcoef (fun v => halfMaxwellian v * invBasis i v) (fun p => V p.1 p.2) with hd
  set c : Fin 5 → Vec3 → ℝ := fun i x => cf (F x) i with hc
  -- the moments of `F`
  have hbd : ∀ (i : Fin 5) (x v : Vec3), ‖F x v * (invBasis i v * unitMaxwellian v)‖ ≤
      (K * 3) * ((1 + normSq3 v) ^ 2 * unitMaxwellian v) := fun i x v => by
    have h0 := normSq3_nonneg v
    have hM := unitMaxwellian_pos v
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hM]
    calc |F x v| * (|invBasis i v| * unitMaxwellian v)
        ≤ (K * (1 + normSq3 v)) * ((3 * (1 + normSq3 v)) * unitMaxwellian v) :=
          mul_le_mul (hFb x v) (mul_le_mul_of_nonneg_right (abs_invBasis_le i v) hM.le)
            (by positivity) (by positivity)
      _ = _ := by ring
  have hΦ := (H2.M_poly_integrable 2).const_mul (K * 3)
  have hFm : ∀ i, Measurable fun p : Vec3 × Vec3 => F p.1 p.2 * (invBasis i p.2 * unitMaxwellian p.2) :=
    fun i => hF.mul (((H2.continuous_invBasis i).mul continuous_unitMaxwellian).comp
      continuous_snd).measurable
  have hcm : ∀ i, Measurable (c i) := fun i =>
    (hFm i).stronglyMeasurable.integral_prod_right.measurable
  have hcb : ∀ i x, ‖c i x‖ ≤ ∫ v, (K * 3) * ((1 + normSq3 v) ^ 2 * unitMaxwellian v) := fun i x =>
    norm_integral_le_of_norm_le hΦ (ae_of_all _ (hbd i x))
  -- the moments of `V`
  have hVi : ∀ i, Integrable (fun p : Vec3 × Vec3 => V p.1 p.2 * (halfMaxwellian p.2 * invBasis i p.2))
      phM := fun i => by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact hVc.mul ((continuous_halfMaxwellian.mul (H2.continuous_invBasis i)).comp continuous_snd)
    · exact HasCompactSupport.mul_right (f := Function.uncurry V) hVs
  have hdi : ∀ i, Integrable (d i) volume := fun i => (hVi i).integral_prod_left
  -- left side
  have hL : ∀ i, Integrable (fun p : Vec3 × Vec3 =>
      c i p.1 * (V p.1 p.2 * (halfMaxwellian p.2 * invBasis i p.2))) phM := fun i =>
    (hVi i).bdd_mul ((hcm i).comp measurable_fst).aestronglyMeasurable
      (ae_of_all _ fun p => hcb i p.1)
  have hLe : ∀ i, ∫ p : Vec3 × Vec3, c i p.1 * (V p.1 p.2 * (halfMaxwellian p.2 * invBasis i p.2)) ∂phM =
      ∫ x, c i x * d i x := fun i => by
    rw [integral_prod _ (hL i)]
    simp only [integral_const_mul]
    rfl
  -- right side
  have hR : ∀ i, Integrable (fun p : Vec3 × Vec3 =>
      d i p.1 * (F p.1 p.2 * (invBasis i p.2 * unitMaxwellian p.2))) phM := fun i => by
    refine ((hdi i).norm.mul_prod hΦ).mono' ?_ (ae_of_all _ fun p => ?_)
    · exact ((hdi i).aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst).mul (hFm i).aestronglyMeasurable
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hbd i _ _) (norm_nonneg _)
  have hRe : ∀ i, ∫ p : Vec3 × Vec3, d i p.1 * (F p.1 p.2 * (invBasis i p.2 * unitMaxwellian p.2)) ∂phM =
      ∫ x, c i x * d i x := fun i => by
    rw [integral_prod _ (hR i)]
    simp only [integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
  have e1 : (fun p : Vec3 × Vec3 => halfMaxwellian p.2 * projInvariantsXV F p.1 p.2 * V p.1 p.2) =
      fun p => ∑ i : Fin 5, c i p.1 * (V p.1 p.2 * (halfMaxwellian p.2 * invBasis i p.2)) := by
    funext p
    change halfMaxwellian p.2 * projInvariants (F p.1) p.2 * V p.1 p.2 = _
    rw [proj_eq_comb, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by simp only [hc]; ring
  have e2 : (fun p : Vec3 × Vec3 => halfMaxwellian p.2 * F p.1 p.2 * psF V p.1 p.2) =
      fun p => ∑ i : Fin 5, d i p.1 * (F p.1 p.2 * (invBasis i p.2 * unitMaxwellian p.2)) := by
    funext p
    unfold psF
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← halfMaxwellian_sq p.2]
    simp only [hd]; ring
  rw [e1, e2]
  refine ⟨integrable_finsetSum _ fun i _ => hL i, ?_⟩
  rw [integral_finsetSum _ fun i _ => hL i, integral_finsetSum _ fun i _ => hR i]
  exact Finset.sum_congr rfl fun i _ => (hLe i).trans (hRe i).symm

/-- `∫ ϖ (Q B_g U) V = ⟨B_g u, w - P* w⟩`. -/
lemma pF_projOrth {G C : ℝ} {g U V : Vec3 → Vec3 → ℝ} (hg : GB G g)
    (hUc : Continuous (Function.uncurry U)) (hUb : ∀ x v, |U x v| ≤ C)
    (hVc : Continuous (Function.uncurry V)) (hVs : HasCompactSupport (Function.uncurry V))
    {u w : VW halfMaxwellian} (hU : (u : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => U p.1 p.2)
    (hV : (w : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => V p.1 p.2) :
    Integrable (fun p : Vec3 × Vec3 =>
      halfMaxwellian p.2 * projOrthXV (adjointPerturbXV g U) p.1 p.2 * V p.1 p.2) phM ∧
    ∫ p : Vec3 × Vec3, halfMaxwellian p.2 * projOrthXV (adjointPerturbXV g U) p.1 p.2 * V p.1 p.2 ∂phM =
      pF collW_h hg u (w - PS w) := by
  obtain ⟨hFm, K, hK, hFb⟩ := adj_control hg hUc hUb
  obtain ⟨i1, e1⟩ := pF_phase collW_h hg hU hV
  obtain ⟨_, e2⟩ := pF_phase collW_h hg hU (PS_coe_of hV)
  obtain ⟨i3, e3⟩ := proj_adjoint hFm hK hFb hVc hVs
  have e : (fun p : Vec3 × Vec3 =>
      halfMaxwellian p.2 * projOrthXV (adjointPerturbXV g U) p.1 p.2 * V p.1 p.2) =
      fun p => halfMaxwellian p.2 * adjointPerturbXV g U p.1 p.2 * V p.1 p.2 -
        halfMaxwellian p.2 * projInvariantsXV (adjointPerturbXV g U) p.1 p.2 * V p.1 p.2 := by
    funext p
    change halfMaxwellian p.2 * (adjointPerturbXV g U p.1 p.2 -
      projInvariantsXV (adjointPerturbXV g U) p.1 p.2) * V p.1 p.2 = _
    ring
  rw [e]
  refine ⟨i1.sub i3, ?_⟩
  rw [integral_sub i1 i3, e1, e3, e2, map_sub]

/-! ### Measurability in time -/

lemma measurable_fW_time {W : Vec3 → ℝ} (hW : CollW W) {gτ : ℝ → Vec3 → Vec3 → ℝ}
    (hm : Measurable fun q : ℝ × (Vec3 × Vec3) => gτ q.1 q.2.1 q.2.2) {U V : Vec3 → Vec3 → ℝ}
    (hU : Measurable (Function.uncurry U)) (hV : Measurable (Function.uncurry V)) :
    Measurable fun q : ℝ × CollT => fW W (gτ q.1) U V q.2 := by
  have hxs : Measurable fun t : CollT => ((t.1.1, t.2.1) : Vec3 × Vec3) :=
    ((continuous_fst.comp continuous_fst).prodMk cont_vs).measurable
  have hgm : Measurable fun q : ℝ × CollT => gτ q.1 q.2.1.1 q.2.2.1 :=
    hm.comp (measurable_fst.prodMk (hxs.comp measurable_snd))
  have h1 : Measurable fun q : ℝ × CollT => W q.2.1.2 :=
    (hW.cont.comp cont_v).measurable.comp measurable_snd
  have h2 : Measurable fun q : ℝ × CollT => Bk q.2 * halfMaxwellian q.2.2.1 :=
    (continuous_Bk.mul (continuous_halfMaxwellian.comp cont_vs)).measurable.comp measurable_snd
  have h3 : Measurable fun q : ℝ × CollT => pdT U q.2 := (measurable_pdT hU).comp measurable_snd
  have h4 : Measurable fun q : ℝ × CollT => V q.2.1.1 q.2.1.2 :=
    hV.comp (measurable_fst.comp measurable_snd)
  exact (h1.mul ((h2.mul hgm).mul h3)).mul h4

lemma measurable_cur {W : Vec3 → ℝ} (u : HW W) : Measurable (Function.uncurry (cur u)) :=
  measurable_rep u

lemma sfinite_collM : SFinite collM := by
  have := sfinite_sphere
  unfold collM; infer_instance

lemma meas_pF_fixed {W : Vec3 → ℝ} (hW : CollW W) {G : ℝ} {gτ : ℝ → Vec3 → Vec3 → ℝ}
    (hg : ∀ τ, GB G (gτ τ)) (hm : Measurable fun q : ℝ × (Vec3 × Vec3) => gτ q.1 q.2.1 q.2.2)
    (u w : VW W) : Measurable fun τ => pF hW (hg τ) u w := by
  have := sfinite_collM
  have e : (fun τ => pF hW (hg τ) u w) = fun τ => ∫ t, fW W (gτ τ) (cur u) (cur w) t ∂collM :=
    funext fun τ => (pF_eq hW (hg τ) (rep_self _) (rep_self _)).2
  rw [e]
  exact (measurable_fW_time hW hm (measurable_cur u)
    (measurable_cur w)).stronglyMeasurable.integral_prod_right.measurable

lemma pF_continuous {W : Vec3 → ℝ} (hW : CollW W) {G : ℝ} {g : Vec3 → Vec3 → ℝ} (hg : GB G g) :
    Continuous fun i : VW W × VW W => pF hW hg i.1 i.2 := by
  unfold pF
  simp only [innerB_apply]
  exact ((DL hW).continuous.comp continuous_fst).inner ((EL hW hg).continuous.comp continuous_snd)

/-- A Carathéodory function along continuous curves is measurable. -/
lemma measurable_along {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E]
    (F : ℝ → E → E → ℝ) (hc : ∀ τ, Continuous fun i : E × E => F τ i.1 i.2)
    (hm : ∀ a b, Measurable fun τ => F τ a b) {u w : ℝ → E} (hu : Continuous u) (hw : Continuous w) :
    Measurable fun τ => F τ (u τ) (w τ) := by
  let mι : MeasurableSpace (E × E) := borel _
  have hb : BorelSpace (E × E) := ⟨rfl⟩
  have hjoint := measurable_uncurry_of_continuous_of_measurable
    (u := fun (i : E × E) (τ : ℝ) => F τ i.1 i.2) hc (fun i => hm i.1 i.2)
  have hcurve : Measurable fun τ => (u τ, w τ) := (hu.prodMk hw).measurable
  exact hjoint.comp (hcurve.prodMk measurable_id)

lemma meas_pF {W : Vec3 → ℝ} (hW : CollW W) {G : ℝ} {gτ : ℝ → Vec3 → Vec3 → ℝ}
    (hg : ∀ τ, GB G (gτ τ)) (hm : Measurable fun q : ℝ × (Vec3 × Vec3) => gτ q.1 q.2.1 q.2.2)
    {uτ wτ : ℝ → VW W} (hu : Continuous uτ) (hw : Continuous wτ) :
    Measurable fun τ => pF hW (hg τ) (uτ τ) (wτ τ) := by
  have hsc : SecondCountableTopology (VW W) := secondCountable_HW _ hW.nice.cont
  exact measurable_along (fun τ a b => pF hW (hg τ) a b) (fun τ => pF_continuous hW (hg τ))
    (fun a b => meas_pF_fixed hW hg hm a b) hu hw

end HardSphereFluctuations.Lemma62.Operators
