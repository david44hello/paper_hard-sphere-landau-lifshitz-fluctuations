-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.AdjointQProjection_Base
import HardSphereFluctuations.Lemma62.H2_Basic
import HardSphereFluctuations.Lemma62.H2_Proj
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Tactic

@[expose] public section

/-!
`H_ϖ`-adjoints of the fibrewise finite-rank operators (`P`, `T_v P - P T_v`),
integration by parts in `x` against them, and `⟨L h, P* k⟩ = 0`.
-/

namespace HardSphereFluctuations.Lemma62.QProjection

open scoped BigOperators ENNReal Topology
open MeasureTheory Set Filter
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Spaces
open HardSphereFluctuations.Lemma62.Operators
open HardSphereFluctuations.Lemma62.H3 (CollT collM)

/-! ### Inner products with fibrewise tensors -/

lemma inner_tensor {W : Vec3 → ℝ} (hW : Continuous W) (hpos : ∀ v, 0 < W v) (u y : HW W)
    {c b : Vec3 → ℝ} (hy : (y : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => c p.1 * b p.2) :
    inner ℝ u y = ∫ x, fcoef (fun v => W v * b v) u x * c x := by
  have hae : (fun p : Vec3 × Vec3 => W p.2 * ((u : Vec3 × Vec3 → ℝ) p * (y : Vec3 × Vec3 → ℝ) p))
      =ᵐ[phM] fun p => c p.1 * ((u : Vec3 × Vec3 → ℝ) p * (W p.2 * b p.2)) := by
    filter_upwards [hy] with p hp
    rw [hp]; ring
  have hI : Integrable (fun p : Vec3 × Vec3 =>
      W p.2 * ((u : Vec3 × Vec3 → ℝ) p * (y : Vec3 × Vec3 → ℝ) p)) phM := by
    have h := L2.integrable_inner (𝕜 := ℝ) u y
    rw [integrable_phW hW hpos] at h
    refine h.congr (ae_of_all _ fun p => ?_)
    simp [mul_comm]
  rw [inner_HW hW hpos, integral_congr_ae hae, integral_prod _ (hI.congr hae)]
  simp only [integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)

lemma rank_adj {W₁ a b a' b' : Vec3 → ℝ} (h₁ : RankOne W₁ halfMaxwellian a b)
    (h₂ : RankOne (fun v => collisionFreq v * halfMaxwellian v)
      (fun v => collisionFreq v * halfMaxwellian v) a' b')
    (ha : ∀ v, a' v = halfMaxwellian v * b v) (hb : ∀ v, a v = halfMaxwellian v * b' v)
    (u : HW W₁) (u' : Hvarpi) (hu : (u : Vec3 × Vec3 → ℝ) =ᵐ[phM] u') (k : Vvarpi) :
    inner ℝ (rankL h₁ u) (ι0_varpi k) = inner ℝ u' (ι0_varpi (rankL h₂ k)) := by
  have hc := continuous_halfMaxwellian
  have hp := halfMaxwellian_pos
  rw [real_inner_comm, inner_tensor hc hp (ι0_varpi k) (rankL h₁ u) (rankL_coe h₁ u),
    inner_tensor hc hp u' (ι0_varpi (rankL h₂ k)) ((ι0_coe _).trans (rankL_coe h₂ k))]
  have e1 : (fun v => halfMaxwellian v * b v) = a' := funext fun v => (ha v).symm
  have e2 : (fun v => halfMaxwellian v * b' v) = a := funext fun v => (hb v).symm
  rw [e1, e2]
  refine integral_congr_ae ?_
  filter_upwards [fcoef_congr (a := a') (ι0_coe k), fcoef_congr (a := a) hu] with x h1 h2
  rw [h1, h2, mul_comm]

/-- `P*` is the `H_ϖ`-adjoint of `P`. -/
lemma adj_P (h : Hvarpi) (k : Vvarpi) :
    inner ℝ (PL niceW_h niceW_h h) (ι0_varpi k) = inner ℝ h (ι0_varpi (PS k)) := by
  have e1 : PL niceW_h niceW_h h = ∑ i : Fin 5, rankL (rankOne_P niceW_h niceW_h i) h := by
    unfold PL; rw [_root_.sum_apply]
  have e2 : PS k = ∑ i : Fin 5, rankL (rankOne_S i) k := by unfold PS; rw [_root_.sum_apply]
  rw [e1, e2, map_sum, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine rank_adj _ _ (fun v => rfl) (fun v => ?_) h h (ae_of_all _ fun _ => rfl) k
  rw [← halfMaxwellian_sq]; ring

lemma adj_Q (h : Hvarpi) (k : Vvarpi) :
    inner ℝ (QL niceW_h h) (ι0_varpi k) = inner ℝ h (ι0_varpi (k - PS k)) := by
  rw [QL_apply, inner_sub_left, adj_P, map_sub, inner_sub_right]

/-- The test curve `w - Φ_c P* Φ_{-c} w`. -/
noncomputable def psiC (w : Vvarpi) (c : ℝ) : Vvarpi :=
  w - shL continuous_freq_mul_halfMaxwellian c (PS (shL continuous_freq_mul_halfMaxwellian (-c) w))

lemma psiC_norm (w : Vvarpi) (c : ℝ) : ‖psiC w c‖ ≤ (1 + ‖PS‖) * ‖w‖ := by
  refine (norm_sub_le _ _).trans ?_
  rw [shL_norm]
  have h := PS.le_opNorm (shL continuous_freq_mul_halfMaxwellian (-c) w)
  rw [shL_norm] at h
  linarith

lemma sh_psiC (w : Vvarpi) (c : ℝ) :
    shL continuous_freq_mul_halfMaxwellian (-c) (psiC w c) =
      shL continuous_freq_mul_halfMaxwellian (-c) w -
        PS (shL continuous_freq_mul_halfMaxwellian (-c) w) := by
  unfold psiC
  rw [map_sub, shL_neg_cancel]

lemma adj_shQ (h : Hvarpi) (w : Vvarpi) (c : ℝ) :
    inner ℝ (shL continuous_halfMaxwellian c (QL niceW_h (shL continuous_halfMaxwellian (-c) h)))
      (ι0_varpi w) = inner ℝ h (ι0_varpi (psiC w c)) := by
  rw [shL_inner, ← ι0_sh, adj_Q, ← sh_psiC, ι0_sh, shL_inner, neg_neg, shL_cancel_neg]

/-! ### The commutator with `P*` -/

lemma rankOne_hpoly {a b : Vec3 → ℝ} (ha : Continuous a) (hb : Continuous b) {A B : ℝ} {k l : ℕ}
    (hA : ∀ v, a v ^ 2 ≤ A * (1 + normSq3 v) ^ k) (hB : ∀ v, b v ^ 2 ≤ B * (1 + normSq3 v) ^ l) :
    RankOne (fun v => collisionFreq v * halfMaxwellian v) (fun v => collisionFreq v * halfMaxwellian v)
      (fun v => halfMaxwellian v * a v) (fun v => halfMaxwellian v * b v) := by
  have hN := niceW_freqh
  obtain ⟨c₁, hc₁, hF⟩ := collisionFreq_lower_bound
  obtain ⟨C, hC, hhi⟩ := hN.upper
  have ha' : Continuous fun v => halfMaxwellian v * a v := continuous_halfMaxwellian.mul ha
  have hb' : Continuous fun v => halfMaxwellian v * b v := continuous_halfMaxwellian.mul hb
  refine ⟨hN.cont, hN.pos, hN.cont, hN.pos, ha'.measurable, hb'.measurable, ?_, ?_⟩
  · refine ((H2.integrable_poly_hM k).const_mul (A * c₁⁻¹)).mono'
      ((ha'.measurable.pow_const 2).div hN.cont.measurable).aestronglyMeasurable
      (ae_of_all _ fun v => ?_)
    have hh := halfMaxwellian_pos v
    have hf := collisionFreq_pos v
    rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    have h1 : 1 ≤ c₁⁻¹ * collisionFreq v := by
      rw [inv_mul_eq_div, le_div_iff₀ hc₁, one_mul]; exact hF v
    have h2 := hA v
    calc (halfMaxwellian v * a v) ^ 2 = halfMaxwellian v ^ 2 * (a v ^ 2 * 1) := by ring
      _ ≤ halfMaxwellian v ^ 2 * ((A * (1 + normSq3 v) ^ k) * (c₁⁻¹ * collisionFreq v)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h2 h1 zero_le_one ((sq_nonneg _).trans h2)) (sq_nonneg _)
      _ = _ := by ring
  · refine ((H2.integrable_poly_hM (l + 1)).const_mul (C * B)).mono'
      (hN.cont.mul (hb'.pow 2)).aestronglyMeasurable (ae_of_all _ fun v => ?_)
    have hW := hN.pos v
    have hh := halfMaxwellian_pos v
    have h1 := H2.hM_le_one v
    have h2 : (halfMaxwellian v * b v) ^ 2 ≤ B * (1 + normSq3 v) ^ l := by
      rw [mul_pow]
      exact (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hh.le h1)).trans (hB v)
    rw [Real.norm_of_nonneg (mul_nonneg hW.le (sq_nonneg _))]
    calc _ ≤ (C * ((1 + normSq3 v) * halfMaxwellian v)) * (B * (1 + normSq3 v) ^ l) :=
          mul_le_mul (hhi v) h2 (sq_nonneg _) (hW.le.trans (hhi v))
      _ = _ := by ring

lemma rankOne_Sv (j : Fin 3) (i : Fin 5) :
    RankOne (fun v => collisionFreq v * halfMaxwellian v) (fun v => collisionFreq v * halfMaxwellian v)
      (fun v => halfMaxwellian v * (v j * invBasis i v)) (fun v => halfMaxwellian v * invBasis i v) :=
  rankOne_hpoly ((continuous_apply j).mul (H2.continuous_invBasis i)) (H2.continuous_invBasis i)
    (coord_basis_sq_le i j) (H2.invBasis_sq_le i)

lemma rankOne_vS (j : Fin 3) (i : Fin 5) :
    RankOne (fun v => collisionFreq v * halfMaxwellian v) (fun v => collisionFreq v * halfMaxwellian v)
      (fun v => halfMaxwellian v * invBasis i v) (fun v => halfMaxwellian v * (v j * invBasis i v)) :=
  rankOne_hpoly (H2.continuous_invBasis i) ((continuous_apply j).mul (H2.continuous_invBasis i))
    (H2.invBasis_sq_le i) (coord_basis_sq_le i j)

/-- `P* v_j - v_j P*` as a bounded operator on `V_ϖ`. -/
noncomputable def DS (j : Fin 3) : Vvarpi →L[ℝ] Vvarpi :=
  ∑ i : Fin 5, (rankL (rankOne_Sv j i) - rankL (rankOne_vS j i))

lemma DS_apply (j : Fin 3) (k : Vvarpi) :
    DS j k = ∑ i : Fin 5, (rankL (rankOne_Sv j i) k - rankL (rankOne_vS j i) k) := by
  unfold DS; rw [_root_.sum_apply]; rfl

lemma adj_comm (j : Fin 3) (u : HW unitMaxwellian) (u' : Hvarpi)
    (hu : (u : Vec3 × Vec3 → ℝ) =ᵐ[phM] u') (k : Vvarpi) :
    inner ℝ (vPL niceW_M niceW_h j u - PvL niceW_M niceW_h j u) (ι0_varpi k) =
      inner ℝ u' (ι0_varpi (DS j k)) := by
  have e1 : vPL niceW_M niceW_h j u = ∑ i : Fin 5, rankL (rankOne_vP niceW_M niceW_h j i) u := by
    unfold vPL; rw [_root_.sum_apply]
  have e2 : PvL niceW_M niceW_h j u = ∑ i : Fin 5, rankL (rankOne_Pv niceW_M niceW_h j i) u := by
    unfold PvL; rw [_root_.sum_apply]
  rw [e1, e2, ← Finset.sum_sub_distrib, DS_apply, map_sum, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sub, inner_sub_left, inner_sub_right]
  refine congrArg₂ (· - ·) (rank_adj _ _ (fun v => rfl) (fun v => ?_) u u' hu k)
    (rank_adj _ _ (fun v => rfl) (fun v => ?_) u u' hu k)
  · rw [← halfMaxwellian_sq]; ring
  · rw [← halfMaxwellian_sq]; ring

/-! ### Integration by parts in `x` -/

lemma ibp_x {A k : Vec3 → ℝ} (hA : ContDiff ℝ 1 A) (hk : ContDiff ℝ 1 k)
    (hks : HasCompactSupport k) (e : Vec3) :
    ∫ x, A x * fderiv ℝ k x e = -∫ x, fderiv ℝ A x e * k x := by
  have hA' : Continuous fun x => fderiv ℝ A x e :=
    (hA.continuous_fderiv (by simp)).clm_apply continuous_const
  have hk' : Continuous fun x => fderiv ℝ k x e :=
    (hk.continuous_fderiv (by simp)).clm_apply continuous_const
  have hks' : HasCompactSupport fun x => fderiv ℝ k x e := hks.fderiv_apply (𝕜 := ℝ) e
  refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ?_ ?_ ?_
    (fun x _ => hA.differentiable (by simp) x) (fun x _ => hk.differentiable (by simp) x)
  · exact (hA'.mul hk.continuous).integrable_of_hasCompactSupport hks.mul_left
  · exact (hA.continuous.mul hk').integrable_of_hasCompactSupport hks'.mul_left
  · exact (hA.continuous.mul hk.continuous).integrable_of_hasCompactSupport hks.mul_left

lemma moment_compact (f : SmoothCore) (φ : Vec3 → ℝ) :
    HasCompactSupport (fun x : Vec3 => ∫ u, f.fn (x, u) * φ u) := by
  refine HasCompactSupport.intro (f.compactSupport.isCompact.image continuous_fst) fun x hx => ?_
  have h0 : ∀ u, f.fn (x, u) = 0 := fun u =>
    image_eq_zero_of_notMem_tsupport fun hu => hx ⟨(x, u), hu, rfl⟩
  simp [h0]

lemma ibp_moment (f g : SmoothCore) {φ χ : Vec3 → ℝ} (hφ : Integrable φ volume)
    (hχ : Integrable χ volume) (j : Fin 3) :
    ∫ x, fcoef φ f.fn x * fcoef χ (fun p => gradX (fun y u => g.fn (y, u)) j p.1 p.2) x =
      -∫ x, fcoef φ (fun p => gradX (fun y u => f.fn (y, u)) j p.1 p.2) x * fcoef χ g.fn x := by
  have e : ∀ (f : SmoothCore) {φ : Vec3 → ℝ} (_ : Integrable φ volume) (x : Vec3),
      fcoef φ (fun p => gradX (fun y u => f.fn (y, u)) j p.1 p.2) x =
        fderiv ℝ (fun x : Vec3 => ∫ u, f.fn (x, u) * φ u) x (Pi.single j 1) := fun f φ hφ x => by
    rw [(hasFDerivAt_moment f hφ x).fderiv, moment_deriv_apply f hφ]
    rfl
  simp only [e g hχ, e f hφ]
  exact ibp_x (contDiff_moment f hφ) (contDiff_moment g hχ) (moment_compact g χ) _

lemma ibp_rank {a b : Vec3 → ℝ} (h : RankOne unitMaxwellian halfMaxwellian a b)
    (ha : Integrable a volume) (hb : Integrable (fun v => halfMaxwellian v * b v) volume)
    (j : Fin 3) (y : HM1) (k : SmoothCore) :
    inner ℝ (ι0_varpi (cG continuous_freq_mul_halfMaxwellian j (sE _ continuous_freq_mul_halfMaxwellian k)))
      (rankL h (c0 continuous_unitMaxwellian y)) =
    -inner ℝ (ι0_varpi (c0 continuous_freq_mul_halfMaxwellian (sE _ continuous_freq_mul_halfMaxwellian k)))
      (rankL h (cG continuous_unitMaxwellian j y)) := by
  have hc := continuous_halfMaxwellian
  have hp := halfMaxwellian_pos
  have hcV := continuous_freq_mul_halfMaxwellian
  set z₀ : Hvarpi := ι0_varpi (c0 hcV (sE _ hcV k)) with hz₀
  set z₁ : Hvarpi := ι0_varpi (cG hcV j (sE _ hcV k)) with hz₁
  have key : ((innerSL ℝ z₁).comp (rankL h)).comp (c0 continuous_unitMaxwellian) =
      -((innerSL ℝ z₀).comp (rankL h)).comp (cG continuous_unitMaxwellian j) := by
    refine hw1_clm_ext _ _ fun f => ?_
    change inner ℝ z₁ (rankL h (c0 continuous_unitMaxwellian (sE _ _ f))) =
      -inner ℝ z₀ (rankL h (cG continuous_unitMaxwellian j (sE _ _ f)))
    have r0 : (z₀ : Vec3 × Vec3 → ℝ) =ᵐ[phM] k.fn := (ι0_coe _).trans (c0_sE hcV freqh_pos k)
    have r1 : (z₁ : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => gradX (fun x v => k.fn (x, v)) j p.1 p.2 :=
      (ι0_coe _).trans (cG_sE hcV freqh_pos k j)
    have s0 := rankL_coe_of h (U := f.fn) (c0_sE continuous_unitMaxwellian unitMaxwellian_pos f)
    have s1 := rankL_coe_of h (cG_sE continuous_unitMaxwellian unitMaxwellian_pos f j)
    rw [inner_tensor hc hp _ _ s0, inner_tensor hc hp _ _ s1]
    have e0 : ∫ x, fcoef (fun v => halfMaxwellian v * b v) z₁ x * fcoef a f.fn x =
        ∫ x, fcoef (fun v => halfMaxwellian v * b v)
          (fun p => gradX (fun x v => k.fn (x, v)) j p.1 p.2) x * fcoef a f.fn x := by
      refine integral_congr_ae ?_
      filter_upwards [fcoef_congr (a := fun v => halfMaxwellian v * b v) r1] with x hx
      rw [hx]
    have e1 : ∫ x, fcoef (fun v => halfMaxwellian v * b v) z₀ x *
          fcoef a (fun p => gradX (fun x v => f.fn (x, v)) j p.1 p.2) x =
        ∫ x, fcoef (fun v => halfMaxwellian v * b v) k.fn x *
          fcoef a (fun p => gradX (fun x v => f.fn (x, v)) j p.1 p.2) x := by
      refine integral_congr_ae ?_
      filter_upwards [fcoef_congr (a := fun v => halfMaxwellian v * b v) r0] with x hx
      rw [hx]
    rw [e0, e1, ibp_moment k f hb ha j, neg_neg]
  exact congrArg (fun T => T y) key

lemma integrable_of_sq_poly {φ W : Vec3 → ℝ} (hφ : Continuous φ) (hW : Continuous W)
    (hW0 : ∀ v, 0 < W v) (hWh : ∀ v, W v ≤ halfMaxwellian v) {B : ℝ} {l : ℕ}
    (hB : ∀ v, φ v ^ 2 ≤ B * (1 + normSq3 v) ^ l) : Integrable (fun v => φ v * W v) volume := by
  refine ((H2.integrable_poly_hM l).const_mul (1 + B)).mono' (hφ.mul hW).aestronglyMeasurable
    (ae_of_all _ fun v => ?_)
  have h1 := one_le_pow₀ (one_le_nsq v) (n := l)
  have h2 : |φ v| ≤ (1 + B) * (1 + normSq3 v) ^ l := by
    have h3 := hB v
    have h4 : |φ v| ≤ 1 + φ v ^ 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (φ v + 1), sq_nonneg (φ v - 1)]
    nlinarith
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hW0 v), ← mul_assoc]
  exact mul_le_mul h2 (hWh v) (hW0 v).le ((abs_nonneg _).trans h2)

/-- The derivative term: moving `∂_{x_j}` and the commutator from the test to the solution. -/
lemma comm_term (u : Hvarpi1) (k : SmoothCore) :
    ∑ j : Fin 3, inner ℝ (c0 continuous_halfMaxwellian u) (ι0_varpi (DS j
      (cG continuous_freq_mul_halfMaxwellian j (sE _ continuous_freq_mul_halfMaxwellian k)))) =
    -inner ℝ (commL (j_varpi_to_M u)) (ι0_varpi
      (c0 continuous_freq_mul_halfMaxwellian (sE _ continuous_freq_mul_halfMaxwellian k))) := by
  have hcV := continuous_freq_mul_halfMaxwellian
  set y : HM1 := j_varpi_to_M u with hy
  rw [commL_apply, sum_inner, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← adj_comm j (c0 continuous_unitMaxwellian y) (c0 continuous_halfMaxwellian u) (j_comp0 u)]
  have hv : ∀ i : Fin 5, Integrable (fun v : Vec3 => v j * invBasis i v * halfMaxwellian v) volume :=
    fun i => integrable_of_sq_poly ((continuous_apply j).mul (H2.continuous_invBasis i))
      continuous_halfMaxwellian halfMaxwellian_pos (fun _ => le_rfl) (coord_basis_sq_le i j)
  have hvM : ∀ i : Fin 5, Integrable (fun v : Vec3 => v j * invBasis i v * unitMaxwellian v) volume :=
    fun i => integrable_of_sq_poly ((continuous_apply j).mul (H2.continuous_invBasis i))
      continuous_unitMaxwellian unitMaxwellian_pos unitMaxwellian_le_halfMaxwellian
      (coord_basis_sq_le i j)
  have he : ∀ i : Fin 5, Integrable (fun v : Vec3 => invBasis i v * halfMaxwellian v) volume :=
    fun i => integrable_of_sq_poly (H2.continuous_invBasis i)
      continuous_halfMaxwellian halfMaxwellian_pos (fun _ => le_rfl) (H2.invBasis_sq_le i)
  have k1 : ∀ i, _ := fun i => ibp_rank (rankOne_vP niceW_M niceW_h j i) (integrable_invBasis_M i)
    ((hv i).congr (ae_of_all _ fun v => mul_comm _ _)) j y k
  have k2 : ∀ i, _ := fun i => ibp_rank (rankOne_Pv niceW_M niceW_h j i) (hvM i)
    ((he i).congr (ae_of_all _ fun v => mul_comm _ _)) j y k
  have e1 : ∀ z, vPL niceW_M niceW_h j z = ∑ i : Fin 5, rankL (rankOne_vP niceW_M niceW_h j i) z :=
    fun z => by unfold vPL; rw [_root_.sum_apply]
  have e2 : ∀ z, PvL niceW_M niceW_h j z = ∑ i : Fin 5, rankL (rankOne_Pv niceW_M niceW_h j i) z :=
    fun z => by unfold PvL; rw [_root_.sum_apply]
  rw [real_inner_comm, real_inner_comm (ι0_varpi _) (vPL niceW_M niceW_h j (compG unitMaxwellian j y.1) -
    PvL niceW_M niceW_h j (compG unitMaxwellian j y.1)), inner_sub_right, inner_sub_right,
    e1, e1, e2, e2, inner_sum, inner_sum, inner_sum, inner_sum, Finset.sum_congr rfl fun i _ => k1 i,
    Finset.sum_congr rfl fun i _ => k2 i]
  simp only [Finset.sum_neg_distrib, cG_apply]
  ring

/-! ### `L` is orthogonal to the range of `P*` -/

lemma lF_PS (h k : Vvarpi) : lF collW_h h (PS k) = 0 := by
  set R : Vec3 → Vec3 → ℝ := fun x v => ∑ i : Fin 5,
    fcoef (fun v => halfMaxwellian v * invBasis i v) (fun p => cur k p.1 p.2) x * invBasis i v with hR
  have hRP : projInvariantsXV R = R := by
    funext x
    change projInvariants (R x) = R x
    rw [proj_eq_comb]
    funext v
    exact Finset.sum_congr rfl fun i _ => by rw [show cf (R x) i = _ from cf_comb _ i]
  obtain ⟨h1, h2⟩ := pF_eq collW_h (Classical.choose_spec gb_half) (rep_self h)
    (PS_coe_of (rep_self k))
  have e : fW halfMaxwellian (fun _ => halfMaxwellian) (cur h) (psF (cur k)) =
      fun t : CollT => psiT (cur h) t * R t.1.1 t.1.2 := by
    funext t
    have e1 : psF (cur k) t.1.1 t.1.2 = halfMaxwellian t.1.2 * R t.1.1 t.1.2 := by
      simp only [psF, hR, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    unfold fW psiT
    rw [e1, ← halfMaxwellian_sq t.2.1, ← halfMaxwellian_sq t.1.2]; ring
  rw [e] at h1 h2
  rw [lF_apply, h2, psiT_orth _ _ (fun t => by rw [← hRP]; exact pdT_proj R t) h1, neg_zero]

/-- The full form tested with `k - P* k` is the projected form of `Q h`. -/
lemma form_Q {G : ℝ} {g : Vec3 → Vec3 → ℝ} (κ : ℝ) (hg : GB G g) (h k : Vvarpi) :
    (κ ^ 2)⁻¹ * lF collW_h h (k - PS k) - κ⁻¹ * pF collW_h hg h (k - PS k) =
      form2 κ hg (QL niceW_freqh h) k := by
  have e1 := lF_QL collW_h h k
  have e2 := pF_QL collW_h hg h (k - PS k)
  rw [form2_apply, map_sub (lF collW_h h), lF_PS, sub_zero]
  exact congrArg₂ (· - ·) (congrArg _ e1.symm) (congrArg _ e2.symm)

end HardSphereFluctuations.Lemma62.QProjection
