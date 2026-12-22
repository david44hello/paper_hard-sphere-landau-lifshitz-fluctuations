-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Background.Setting
import HardSphereFluctuations.Lemma62.H2_Basic
import HardSphereFluctuations.Lemma62.H2_LinBoltz
import HardSphereFluctuations.Proofs.CarlemanAndSpeed
import HardSphereFluctuations.Proofs.CarlemanCollisionIdentity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The collision integral of `L` in the kernel form (3.3)

The collision integral of `L h` converges at every `v` if `√M h ∈ L²(dv)`, and it does not change if `h` is
changed on a null set and not at `v`.
-/

namespace HardSphereFluctuations.Proofs.Background.FluxCorrectorsAux

open scoped BigOperators
open MeasureTheory Set HardSphereFluctuations.Lemma62.H2

/-! ### The gain kernel -/

/-- The kernel of the gain term `∫ B M_* g(v') dv_* dω = ∫ gainRow v w g(w) dw`. -/
noncomputable def gainRow (v w : Vec3) : ℝ :=
  if v = w then 0 else
    (1 / (Real.sqrt (2 * Real.pi) * norm3 (sub3 v w))) *
      Real.exp (-((dot3 w (smul3 (norm3 (sub3 v w))⁻¹ (sub3 v w))) ^ 2) / 2)

/-- The kernel of the loss term `∫ B M_* g(v_*) dv_* dω = ∫ lossRow v w g(w) dw`. -/
noncomputable def lossRow (v w : Vec3) : ℝ := Real.pi * norm3 (sub3 v w) * unitMaxwellian w

lemma gainRow_nonneg (v w : Vec3) : 0 ≤ gainRow v w := by
  unfold gainRow
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (one_div_nonneg.mpr (mul_nonneg (Real.sqrt_nonneg _) (norm3_nn _))) (Real.exp_pos _).le

/-- `2 M(v)^{b/2} G(v,w) M(w)^{-b/2} = K_b(v,w) + π |v-w| M(v)^{b/2} M(w)^{1-b/2}`. -/
lemma two_gainRow_eq (b : ℝ) (v w : Vec3) :
    2 * ((unitMaxwellian v) ^ (b / 2) * gainRow v w * (unitMaxwellian w) ^ (-(b / 2))) =
      carlemanKernel b v w +
        Real.pi * norm3 (sub3 v w) * (unitMaxwellian v) ^ (b / 2) * (unitMaxwellian w) ^ (1 - b / 2) := by
  by_cases hvw : v = w
  · subst hvw; simp [gainRow, carlemanKernel, sub3_self']
  · have hd := normSq_diff hvw
    unfold gainRow carlemanKernel
    simp only [hvw, ↓reduceIte]
    rw [sub_add_cancel, M_rpow v (b / 2), M_rpow w (-(b / 2))]
    set r := norm3 (sub3 v w)
    set n := smul3 r⁻¹ (sub3 v w)
    set k := (2 * Real.pi) ^ (-(3 : ℝ) / 2) with hk
    have hcancel : k ^ (b / 2) * k ^ (-(b / 2)) = 1 := by
      rw [← Real.rpow_add (by rw [hk]; positivity), add_neg_cancel, Real.rpow_zero]
    have hexp : Real.exp (-(b / 2 / 2 * normSq3 v)) * Real.exp (-(dot3 w n) ^ 2 / 2) *
        Real.exp (-(-(b / 2) / 2 * normSq3 w)) =
        Real.exp (-((b * (dot3 v n) ^ 2 + (2 - b) * (dot3 w n) ^ 2) / 4)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1
      linear_combination (-(b / 4)) * hd
    rw [← hexp]
    calc _ = (k ^ (b / 2) * k ^ (-(b / 2))) * (2 / (Real.sqrt (2 * Real.pi) * r)) *
          (Real.exp (-(b / 2 / 2 * normSq3 v)) * Real.exp (-(dot3 w n) ^ 2 / 2) *
            Real.exp (-(-(b / 2) / 2 * normSq3 w))) := by ring
      _ = _ := by rw [hcancel, one_mul]

lemma measurable_gainRow (v : Vec3) : Measurable (gainRow v) := by
  have h : gainRow v = fun w => ((unitMaxwellian v) ^ ((1 : ℝ) / 2))⁻¹ * ((carlemanKernel 1 v w +
      Real.pi * norm3 (sub3 v w) * (unitMaxwellian v) ^ ((1 : ℝ) / 2) *
        (unitMaxwellian w) ^ (1 - (1 : ℝ) / 2)) / 2) * (unitMaxwellian w) ^ ((1 : ℝ) / 2) := by
    funext w
    have h1 := two_gainRow_eq 1 v w
    have hv : (unitMaxwellian v) ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos (M_pos v) _).ne'
    have hw : (unitMaxwellian w) ^ (-((1 : ℝ) / 2)) * (unitMaxwellian w) ^ ((1 : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add (M_pos w), neg_add_cancel, Real.rpow_zero]
    rw [← h1]
    calc gainRow v w = gainRow v w * ((unitMaxwellian w) ^ (-((1 : ℝ) / 2)) *
          (unitMaxwellian w) ^ ((1 : ℝ) / 2)) := by rw [hw, mul_one]
      _ = _ := by field_simp
  rw [h]
  have hsub : Continuous (fun w : Vec3 => sub3 v w) :=
    continuous_pi fun i => continuous_const.sub (continuous_apply i)
  have hK : Measurable (fun w => carlemanKernel 1 v w) :=
    (measurable_carlemanKernel 1).comp (measurable_const.prodMk measurable_id)
  have hE : Measurable (fun w : Vec3 => Real.pi * norm3 (sub3 v w) * (unitMaxwellian v) ^ ((1 : ℝ) / 2) *
      (unitMaxwellian w) ^ (1 - (1 : ℝ) / 2)) :=
    ((measurable_const.mul (measurable_norm3.comp hsub.measurable)).mul measurable_const).mul
      (continuous_M.measurable.pow_const _)
  exact (measurable_const.mul ((hK.add hE).div_const 2)).mul (continuous_M.measurable.pow_const _)

/-! ### Convergence of the collision integral -/

section Convergence

variable {F q : Vec3 → ℝ}

lemma gainRow_lt_top (hF2 : Integrable (fun w => F w ^ 2) volume)
    (hFq : F =ᵐ[volume] fun w => (unitMaxwellian w) ^ ((1 : ℝ) / 2) * q w) (v : Vec3) :
    (∫⁻ w : Vec3, ENNReal.ofReal (gainRow v w) * ENNReal.ofReal |q w|) < ⊤ := by
  obtain ⟨_, _, _, _, hRow, _⟩ := carleman_kernel_schur_and_local_hs_proof 1 zero_lt_one one_lt_two
  refine lintegral_ker_lt_top (b := 1) hF2 hFq v (gainRow_nonneg v)
    (κ := fun w => (carlemanKernel 1 v w + Real.pi * norm3 (sub3 v w) * (unitMaxwellian v) ^ ((1 : ℝ) / 2) *
      (unitMaxwellian w) ^ (1 - (1 : ℝ) / 2)) / 2) (fun w => ?_) ?_
  · have := two_gainRow_eq 1 v w
    linarith
  · have hKm : Measurable (fun w => carlemanKernel 1 v w) :=
      (measurable_carlemanKernel 1).comp (measurable_const.prodMk measurable_id)
    have hsub : Continuous (fun w : Vec3 => sub3 v w) :=
      continuous_pi fun i => continuous_const.sub (continuous_apply i)
    have hEm : Measurable (fun w : Vec3 => Real.pi * norm3 (sub3 v w) *
        (unitMaxwellian v) ^ ((1 : ℝ) / 2) * (unitMaxwellian w) ^ (1 - (1 : ℝ) / 2)) :=
      ((measurable_const.mul (measurable_norm3.comp hsub.measurable)).mul measurable_const).mul
        (continuous_M.measurable.pow_const _)
    refine ((hRow v).1.add (exch_row_sq one_lt_two v)).mono'
      (((hKm.add hEm).div_const 2).pow_const 2).aestronglyMeasurable (ae_of_all _ fun w => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]
    nlinarith [sq_nonneg (carlemanKernel 1 v w - Real.pi * norm3 (sub3 v w) *
      (unitMaxwellian v) ^ ((1 : ℝ) / 2) * (unitMaxwellian w) ^ (1 - (1 : ℝ) / 2)),
      sq_nonneg (carlemanKernel 1 v w + Real.pi * norm3 (sub3 v w) *
      (unitMaxwellian v) ^ ((1 : ℝ) / 2) * (unitMaxwellian w) ^ (1 - (1 : ℝ) / 2))]

/-- The gain term with `v_*'` in the kernel form. -/
lemma gainStar_lintegral (v : Vec3) {g : Vec3 → ENNReal} (hg : Measurable g) :
    (∫⁻ vStar : Vec3, ∫⁻ ω : UnitSphere3,
      ENNReal.ofReal (collisionKernelB v vStar (WithLp.ofLp ω.1) * unitMaxwellian vStar) *
        g (postCollisionVStar v vStar (WithLp.ofLp ω.1)) ∂sphereMeasure3 ∂volume) =
      ∫⁻ w : Vec3, ENNReal.ofReal (gainRow v w) * g w := by
  refine Eq.trans (lintegral_congr fun vStar => ?_) (carleman_gain_v'_lintegral v hg)
  have hsplit : ∀ (k : UnitSphere3 → ENNReal) (ω : UnitSphere3),
      ENNReal.ofReal (collisionKernelB v vStar (WithLp.ofLp ω.1) * unitMaxwellian vStar) * k ω =
      ENNReal.ofReal (unitMaxwellian vStar) *
        (ENNReal.ofReal (collisionKernelB v vStar (WithLp.ofLp ω.1)) * k ω) := fun k ω => by
    rw [ENNReal.ofReal_mul (B_nn _ _ _)]; ring
  simp only [hsplit (fun ω => g (postCollisionVStar v vStar (WithLp.ofLp ω.1))),
    hsplit (fun ω => g (postCollisionV v vStar (WithLp.ofLp ω.1)))]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    carleman_gain_symm_lintegral v vStar hg]

lemma integrable_BM (v : Vec3) : Integrable (fun p : Vec3 × UnitSphere3 =>
    collisionKernelB v p.1 (WithLp.ofLp p.2.1) * unitMaxwellian p.1)
    ((volume : Measure Vec3).prod sphereMeasure3) := by
  have hnorm : ∀ w : Vec3, (∫ ω : UnitSphere3,
      collisionKernelB v w (WithLp.ofLp ω.1) * unitMaxwellian w ∂sphereMeasure3) =
      Real.pi * norm3 (sub3 v w) * unitMaxwellian w := fun w => by
    rw [integral_mul_const]; congr 1; exact sphere_pos_dot_integral (sub3 v w)
  rw [integrable_prod_iff (continuous_BM v).aestronglyMeasurable]
  refine ⟨ae_of_all _ fun w => ?_, ?_⟩
  · exact ((continuous_BM v).comp (Continuous.prodMk_right w)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · refine Integrable.congr (f := fun w => Real.pi * norm3 (sub3 v w) * unitMaxwellian w) ?_
      (ae_of_all _ fun w => ?_)
    · by_contra hni
      have h0 := collisionFreq_eq_integral v
      rw [integral_undef hni] at h0
      exact (freq_pos v).ne' h0
    · simp only
      rw [← hnorm w]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      exact (Real.norm_of_nonneg (mul_nonneg (B_nn _ _ _) (M_pos w).le)).symm

/-- The collision integral of `L q` converges at every `v` if `√M q ∈ L²(dv)`. -/
lemma integrable_BM_pairDiff (hq : Measurable q) (hF2 : Integrable (fun w => F w ^ 2) volume)
    (hFq : F =ᵐ[volume] fun w => (unitMaxwellian w) ^ ((1 : ℝ) / 2) * q w) (v : Vec3) :
    Integrable (fun p : Vec3 × UnitSphere3 =>
      collisionKernelB v p.1 (WithLp.ofLp p.2.1) * unitMaxwellian p.1 *
        pairDiff q v p.1 (WithLp.ofLp p.2.1)) ((volume : Measure Vec3).prod sphereMeasure3) := by
  have habs : Measurable (fun w => ENNReal.ofReal |q w|) :=
    (continuous_abs.measurable.comp hq).ennreal_ofReal
  have i1 := integrable_BM_mul (v := v) hq (T := fun p => postCollisionV v p.1 (WithLp.ofLp p.2.1))
    (continuous_postV v).measurable
    ((carleman_gain_v'_lintegral v habs).trans_lt (gainRow_lt_top hF2 hFq v))
  have i2 := integrable_BM_mul (v := v) hq (T := fun p => postCollisionVStar v p.1 (WithLp.ofLp p.2.1))
    (continuous_postVStar v).measurable
    ((gainStar_lintegral v habs).trans_lt (gainRow_lt_top hF2 hFq v))
  have i3 := integrable_BM_mul (v := v) hq (T := fun p => p.1) measurable_fst
    ((carleman_exchange_lintegral v habs).trans_lt (exch_lt_top (b := 1) one_lt_two hF2 hFq v))
  refine (((i1.add i2).sub i3).sub ((integrable_BM v).mul_const (q v))).congr (ae_of_all _ fun p => ?_)
  simp only [Pi.add_apply, Pi.sub_apply, pairDiff]
  ring

end Convergence

/-! ### Changes on null sets -/

/-- For every `v`, the points `v'`, `v_*'` and `v_*` avoid a null set at almost all collisions with `B > 0`. -/
lemma ae_collision_avoid (v : Vec3) {N : Set Vec3} (hN : MeasurableSet N) (h0 : volume N = 0) :
    ∀ᵐ p : Vec3 × UnitSphere3 ∂((volume : Measure Vec3).prod sphereMeasure3),
      collisionKernelB v p.1 (WithLp.ofLp p.2.1) = 0 ∨
        (postCollisionV v p.1 (WithLp.ofLp p.2.1) ∉ N ∧
          postCollisionVStar v p.1 (WithLp.ofLp p.2.1) ∉ N ∧ p.1 ∉ N) := by
  set g : Vec3 → ENNReal := N.indicator 1 with hg
  have hgm : Measurable g := measurable_one.indicator hN
  have hzero : ∀ k : Vec3 → ENNReal, ∫⁻ w : Vec3, k w * g w = 0 := fun k => by
    have h : (fun w => k w * g w) =ᵐ[volume] fun _ => 0 := by
      have hN' : ∀ᵐ w : Vec3, w ∉ N := measure_eq_zero_iff_ae_notMem.mp h0
      filter_upwards [hN'] with w hw
      rw [hg, indicator_of_notMem hw, mul_zero]
    rw [lintegral_congr_ae h, lintegral_zero]
  have key : ∀ T : Vec3 × UnitSphere3 → Vec3, Measurable T →
      (∫⁻ vStar : Vec3, ∫⁻ ω : UnitSphere3,
        ENNReal.ofReal (collisionKernelB v vStar (WithLp.ofLp ω.1) * unitMaxwellian vStar) *
          g (T (vStar, ω)) ∂sphereMeasure3 ∂volume) = 0 →
      ∀ᵐ p : Vec3 × UnitSphere3 ∂((volume : Measure Vec3).prod sphereMeasure3),
        collisionKernelB v p.1 (WithLp.ofLp p.2.1) = 0 ∨ T p ∉ N := fun T hT hint => by
    have hm : Measurable (fun p : Vec3 × UnitSphere3 =>
        ENNReal.ofReal (collisionKernelB v p.1 (WithLp.ofLp p.2.1) * unitMaxwellian p.1) * g (T p)) :=
      (continuous_BM v).measurable.ennreal_ofReal.mul (hgm.comp hT)
    have h1 := lintegral_prod (μ := (volume : Measure Vec3)) (ν := sphereMeasure3) _ hm.aemeasurable
    rw [hint, lintegral_eq_zero_iff hm] at h1
    filter_upwards [h1] with p hp
    rcases mul_eq_zero.mp hp with hp | hp
    · left
      have h2 := ENNReal.ofReal_eq_zero.mp hp
      have h3 := B_nn v p.1 (WithLp.ofLp p.2.1)
      by_contra hne
      exact absurd h2 (not_le.mpr (mul_pos (lt_of_le_of_ne h3 (Ne.symm hne)) (M_pos _)))
    · right
      intro hmem
      rw [hg, indicator_of_mem hmem] at hp
      exact one_ne_zero hp
  have a1 := key _ (continuous_postV v).measurable
    ((carleman_gain_v'_lintegral v hgm).trans (hzero _))
  have a2 := key _ (continuous_postVStar v).measurable ((gainStar_lintegral v hgm).trans (hzero _))
  have a3 := key (fun p => p.1) measurable_fst ((carleman_exchange_lintegral v hgm).trans (hzero _))
  filter_upwards [a1, a2, a3] with p h1 h2 h3
  rcases h1 with h1 | h1
  · exact Or.inl h1
  rcases h2 with h2 | h2
  · exact Or.inl h2
  rcases h3 with h3 | h3
  · exact Or.inl h3
  exact Or.inr ⟨h1, h2, h3⟩

/-- The integrand of `L h` at `v` changes only on a null set if `h` changes on a null set and not at `v`. -/
lemma linearizedIntegrand_congr {h k : Vec3 → ℝ} (hhk : h =ᵐ[volume] k) {v : Vec3} (hv : h v = k v) :
    linearizedIntegrand h v =ᵐ[(volume : Measure Vec3).prod sphereMeasure3] linearizedIntegrand k v := by
  obtain ⟨N, hsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hhk)
  have hout : ∀ w, w ∉ N → h w = k w := fun w hw => by
    by_contra hne
    exact hw (hsub hne)
  filter_upwards [ae_collision_avoid v hNm hN0] with p hp
  unfold linearizedIntegrand pairDiff
  rcases hp with hp | ⟨h1, h2, h3⟩
  · rw [hp]; ring
  · rw [hout _ h1, hout _ h2, hout _ h3, hv]

lemma linearizedCollision_congr {h k : Vec3 → ℝ} (hhk : h =ᵐ[volume] k) {v : Vec3} (hv : h v = k v) :
    linearizedCollision h v = linearizedCollision k v :=
  integral_congr_ae (linearizedIntegrand_congr hhk hv)

/-! ### The kernel form -/

lemma sqrtM_eq_rpow (v : Vec3) : Real.sqrt (unitMaxwellian v) = (unitMaxwellian v) ^ ((1 : ℝ) / 2) :=
  Real.sqrt_eq_rpow _

lemma sqrtM_pos (v : Vec3) : 0 < Real.sqrt (unitMaxwellian v) := Real.sqrt_pos.mpr (M_pos v)

lemma continuous_sqrtM : Continuous (fun v : Vec3 => Real.sqrt (unitMaxwellian v)) :=
  Real.continuous_sqrt.comp continuous_M

/-- `L h = λ h - M^{-1/2} 𝒦 (√M h)`, with convergence of the collision integral at every `v`. -/
theorem linearizedCollision_kernel_form {h : Vec3 → ℝ} (hm : Measurable h)
    (hL2 : MemLp (fun v => Real.sqrt (unitMaxwellian v) * h v) 2 volume) (v : Vec3) :
    Integrable (linearizedIntegrand h v) ((volume : Measure Vec3).prod sphereMeasure3) ∧
      Real.sqrt (unitMaxwellian v) * linearizedCollision h v =
        collisionFreq v * (Real.sqrt (unitMaxwellian v) * h v) -
          ∫ w : Vec3, carlemanKernel 1 v w * (Real.sqrt (unitMaxwellian w) * h w) := by
  set f : L2Vec3 := hL2.toLp _ with hf
  have hfs : (f : Vec3 → ℝ) =ᵐ[volume] fun w => Real.sqrt (unitMaxwellian w) * h w := hL2.coeFn_toLp
  have hfr : (f : Vec3 → ℝ) =ᵐ[volume] fun w => (unitMaxwellian w) ^ ((1 : ℝ) / 2) * h w :=
    hfs.trans (ae_of_all _ fun w => by simp only [sqrtM_eq_rpow])
  have hI := integrable_BM_pairDiff hm (Lp.memLp f).integrable_sq hfr v
  refine ⟨hI.neg.congr (ae_of_all _ fun p => rfl), ?_⟩
  have h1 : linearizedCollision h v = Lemma62.linBoltzOpVel h v := by
    unfold linearizedCollision linearizedIntegrand Lemma62.linBoltzOpVel
    rw [integral_neg, integral_prod _ hI]
  have h2 := linBoltzOpVel_eq zero_lt_one one_lt_two f hm hfr v
  have h3 : (∫ w : Vec3, carlemanKernel 1 v w * (f : Vec3 → ℝ) w) =
      ∫ w : Vec3, carlemanKernel 1 v w * (Real.sqrt (unitMaxwellian w) * h w) :=
    integral_congr_ae (by filter_upwards [hfs] with w hw; rw [hw])
  have h4 : Real.sqrt (unitMaxwellian v) * (unitMaxwellian v) ^ (-((1 : ℝ) / 2)) = 1 := by
    rw [sqrtM_eq_rpow, ← Real.rpow_add (M_pos v), add_neg_cancel, Real.rpow_zero]
  rw [h1, h2, h3]
  linear_combination (-∫ w : Vec3, carlemanKernel 1 v w * (Real.sqrt (unitMaxwellian w) * h w)) * h4

end HardSphereFluctuations.Proofs.Background.FluxCorrectorsAux
