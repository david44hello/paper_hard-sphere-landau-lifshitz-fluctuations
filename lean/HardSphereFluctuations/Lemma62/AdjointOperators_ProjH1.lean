-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.AdjointOperators_Proj
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import HardSphereFluctuations.Lemma62.H2_Basic
import HardSphereFluctuations.Lemma62.H2_Proj
import Mathlib.Tactic

@[expose] public section

/-!
`P` and `Q` preserve `HW1` (smooth velocity truncation of `P f`), orthogonality of
`P`, `Q` on `HM1`, and the commutator `T_v P - P T_v` as a bounded operator `HM1 → H_ϖ`.
-/

namespace HardSphereFluctuations.Lemma62.Operators

open scoped BigOperators ENNReal Topology
open MeasureTheory Set Filter HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Spaces

/-! ### Velocity cutoffs -/

/-- Smooth bump equal to `1` on the ball of radius `n + 1`. -/
noncomputable def cutB (n : ℕ) : ContDiffBump (0 : Vec3) where
  rIn := n + 1
  rOut := n + 2
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith

/-- The cutoff function. -/
noncomputable def cut (n : ℕ) (v : Vec3) : ℝ := cutB n v

lemma cut_contDiff (n : ℕ) : ContDiff ℝ 1 (cut n) := (cutB n).contDiff

lemma cut_nonneg (n : ℕ) (v : Vec3) : 0 ≤ cut n v := (cutB n).nonneg

lemma cut_le_one (n : ℕ) (v : Vec3) : cut n v ≤ 1 := (cutB n).le_one

lemma cut_compact (n : ℕ) : HasCompactSupport (cut n) := (cutB n).hasCompactSupport

lemma cut_eventually (v : Vec3) : ∀ᶠ n : ℕ in atTop, cut n v = 1 := by
  obtain ⟨N, hN⟩ := exists_nat_ge ‖v‖
  filter_upwards [eventually_ge_atTop N] with n hn
  refine (cutB n).one_of_mem_closedBall ?_
  rw [mem_closedBall_zero_iff]
  have h1 : (N : ℝ) ≤ n := by exact_mod_cast hn
  change ‖v‖ ≤ (n : ℝ) + 1
  linarith

/-! ### Truncated projections of smooth-core functions -/

lemma contDiff_moment (f : SmoothCore) {φ : Vec3 → ℝ} (hφ : Integrable φ volume) :
    ContDiff ℝ 1 (fun x : Vec3 => ∫ u, f.fn (x, u) * φ u) := by
  obtain ⟨C, _, _, h1⟩ := core_bounds f
  have hd := hasFDerivAt_moment f hφ
  refine contDiff_one_iff_fderiv.mpr ⟨fun x => (hd x).differentiableAt, ?_⟩
  have e : fderiv ℝ (fun x : Vec3 => ∫ u, f.fn (x, u) * φ u) = fun x => ∫ u, φ u • dX f x u :=
    funext fun x => (hd x).fderiv
  rw [e]
  refine continuous_of_dominated (bound := fun u => C * ‖φ u‖)
    (fun x => (integrable_core_deriv f hφ x).aestronglyMeasurable) (fun x => ae_of_all _ fun u => ?_)
    (hφ.norm.const_mul C) (ae_of_all _ fun u => ?_)
  · rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (h1 _ _) (norm_nonneg _)
  · exact (continuous_const (y := φ u)).smul ((continuous_dX f).comp (Continuous.prodMk_left u))

lemma contDiff_invBasis (i : Fin 5) : ContDiff ℝ 1 (invBasis i) := by
  fin_cases i
  · exact contDiff_const
  · change ContDiff ℝ 1 fun v : Vec3 => v 0
    fun_prop
  · change ContDiff ℝ 1 fun v : Vec3 => v 1
    fun_prop
  · change ContDiff ℝ 1 fun v : Vec3 => v 2
    fun_prop
  · change ContDiff ℝ 1 fun v : Vec3 => Real.sqrt (2 / 3 : ℝ) * (energyMode v + 1)
    unfold energyMode normSq3 dot3
    fun_prop

/-- `χ_n(v) P f`. -/
noncomputable def coreP (n : ℕ) (f : SmoothCore) : SmoothCore where
  fn := fun p => cut n p.2 * projInvariants (fun u => f.fn (p.1, u)) p.2
  contDiff := by
    simp only [H2.projInvariants_eq]
    refine ((cut_contDiff n).comp contDiff_snd).mul (ContDiff.sum fun i _ => ?_)
    exact ((contDiff_moment f (integrable_invBasis_M i)).comp contDiff_fst).mul
      ((contDiff_invBasis i).comp contDiff_snd)
  compactSupport := by
    refine HasCompactSupport.intro ((f.compactSupport.isCompact.image continuous_fst).prod
      (cut_compact n).isCompact) fun p hp => ?_
    rw [Set.mem_prod, not_and_or] at hp
    rcases hp with hp | hp
    · have h0 : ∀ u, f.fn (p.1, u) = 0 := fun u =>
        image_eq_zero_of_notMem_tsupport fun hu => hp ⟨(p.1, u), hu, rfl⟩
      rw [H2.projInvariants_eq]
      simp [h0]
    · rw [image_eq_zero_of_notMem_tsupport hp, zero_mul]

lemma gradX_coreP (n : ℕ) (f : SmoothCore) (j : Fin 3) (x v : Vec3) :
    gradX (fun y u => (coreP n f).fn (y, u)) j x v =
      cut n v * projInvariantsXV (gradX (fun y u => f.fn (y, u)) j) x v := by
  rw [← gradX_proj, gradX_eq_of_hasFDerivAt (h := fun y u => (coreP n f).fn (y, u))
    ((hasFDerivAt_projInvariants f x v).const_mul (cut n v)) j,
    gradX_eq_of_hasFDerivAt (h := projInvariantsXV (fun y u => f.fn (y, u)))
    (hasFDerivAt_projInvariants f x v) j]
  rfl

lemma tendsto_cut {W : Vec3 → ℝ} (hW : Continuous W) (hpos : ∀ v, 0 < W v) (u : ℕ → HW W)
    (w : HW W) (hu : ∀ n, (u n : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p =>
      cut n p.2 * (w : Vec3 × Vec3 → ℝ) p) : Tendsto u atTop (𝓝 w) := by
  have hwI := integrable_sq_rep hW hpos w
  have hwm := measurable_rep w
  have h1 : ∀ n, ‖u n - w‖ ^ 2 =
      ∫ p, W p.2 * ((cut n p.2 - 1) * (w : Vec3 × Vec3 → ℝ) p) ^ 2 ∂phM := fun n => by
    rw [norm_sq_HW hW hpos]
    refine integral_congr_ae ?_
    filter_upwards [coe_sub_ae hW hpos (u n) w, hu n] with p e1 e2
    rw [e1, e2]; ring
  have h2 : Tendsto (fun n => ‖u n - w‖ ^ 2) atTop (𝓝 0) := by
    simp only [h1]
    rw [show (0 : ℝ) = ∫ _p : Vec3 × Vec3, (0 : ℝ) ∂phM by simp]
    refine tendsto_integral_of_dominated_convergence
      (fun p => W p.2 * (w : Vec3 × Vec3 → ℝ) p ^ 2) (fun n => ?_) hwI (fun n => ae_of_all _ fun p => ?_)
      (ae_of_all _ fun p => ?_)
    · exact ((measurable_weight hW).mul (((((cut_contDiff n).continuous.comp
        continuous_snd).measurable.sub_const 1).mul hwm).pow_const 2)).aestronglyMeasurable
    · have hWp := (hpos p.2).le
      rw [Real.norm_of_nonneg (mul_nonneg hWp (sq_nonneg _)), mul_pow]
      refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) ?_) hWp
      nlinarith [cut_nonneg n p.2, cut_le_one n p.2]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [cut_eventually p.2] with n hn
      rw [hn]; ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h3 := (Real.continuous_sqrt.tendsto 0).comp h2
  rw [Real.sqrt_zero] at h3
  refine h3.congr fun n => ?_
  exact Real.sqrt_sq (norm_nonneg _)

lemma amb_tendsto {W : Vec3 → ℝ} {u : ℕ → HW1Ambient W} {w : HW1Ambient W}
    (h0 : Tendsto (fun n => comp0 W (u n)) atTop (𝓝 (comp0 W w)))
    (hj : ∀ j, Tendsto (fun n => compG W j (u n)) atTop (𝓝 (compG W j w))) :
    Tendsto u atTop (𝓝 w) := by
  have h1 := ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => HW W)).tendsto _).comp (tendsto_pi_nhds.mpr hj)
  exact ((WithLp.prod_continuous_toLp 2 (HW W) (PiLp 2 (fun _ : Fin 3 => HW W))).tendsto _).comp
    (h0.prodMk_nhds h1)

/-! ### `P` and `Q` on `HW1` -/

section P1

variable {W : Vec3 → ℝ} (hW : NiceW W)

lemma ambL_PL_mem (f : SmoothCore) :
    ambL (PL hW hW) (smoothEmbed W hW.cont f) ∈ HW1Submodule W hW.cont := by
  have hc := hW.cont
  have hp := hW.pos
  refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto (b := atTop)
    (f := fun n : ℕ => smoothEmbed W hc (coreP n f)) (amb_tendsto ?_ fun j => ?_)
    (Eventually.of_forall fun n => (sE W hc (coreP n f)).2)
  · refine tendsto_cut hc hp _ _ fun n => ?_
    rw [comp0_ambL, comp0_smoothEmbed, comp0_smoothEmbed]
    filter_upwards [ae_of_phW hc hp ((coreP n f).memLp_phaseMeasureW W hc).coeFn_toLp,
      PL_coe_of hW hW (U := fun x v => f.fn (x, v))
        (ae_of_phW hc hp (f.memLp_phaseMeasureW W hc).coeFn_toLp)] with p e1 e2
    rw [e1, e2]; rfl
  · refine tendsto_cut hc hp _ _ fun n => ?_
    rw [compG_ambL, compG_smoothEmbed, compG_smoothEmbed]
    filter_upwards [ae_of_phW hc hp ((coreP n f).gradX_memLp_phaseMeasureW W hc j).coeFn_toLp,
      PL_coe_of hW hW (U := gradX (fun x v => f.fn (x, v)) j)
        (ae_of_phW hc hp (f.gradX_memLp_phaseMeasureW W hc j).coeFn_toLp)] with p e1 e2
    rw [e1, e2, gradX_coreP]

/-- `P` on `HW1 W`. -/
noncomputable def P1L : HW1 W hW.cont →L[ℝ] HW1 W hW.cont := hw1L (ambL (PL hW hW)) (ambL_PL_mem hW)

/-- `Q = I - P` on `HW1 W`. -/
noncomputable def Q1L : HW1 W hW.cont →L[ℝ] HW1 W hW.cont :=
  ContinuousLinearMap.id ℝ _ - P1L hW

lemma P1L_comp0 (u : HW1 W hW.cont) : comp0 W (P1L hW u).1 = PL hW hW (comp0 W u.1) := rfl

lemma P1L_compG (u : HW1 W hW.cont) (j : Fin 3) :
    compG W j (P1L hW u).1 = PL hW hW (compG W j u.1) := rfl

lemma Q1L_comp0 (u : HW1 W hW.cont) : comp0 W (Q1L hW u).1 = QL hW (comp0 W u.1) := by
  change comp0 W (u.1 - (P1L hW u).1) = _
  rw [map_sub, P1L_comp0, QL_apply]

lemma Q1L_compG (u : HW1 W hW.cont) (j : Fin 3) :
    compG W j (Q1L hW u).1 = QL hW (compG W j u.1) := by
  change compG W j (u.1 - (P1L hW u).1) = _
  rw [map_sub, P1L_compG, QL_apply]

lemma P1L_add_Q1L (u : HW1 W hW.cont) : P1L hW u + Q1L hW u = u := by
  change P1L hW u + (u - P1L hW u) = u
  abel

lemma Q1L_sE_comp0 (f : SmoothCore) : (comp0 W (Q1L hW (sE W hW.cont f)).1 : Vec3 × Vec3 → ℝ)
    =ᵐ[phM] fun p => projOrthXV (fun x v => f.fn (x, v)) p.1 p.2 := by
  rw [Q1L_comp0]
  exact QL_coe_of hW (U := fun x v => f.fn (x, v))
    (ae_of_phW hW.cont hW.pos (f.memLp_phaseMeasureW W hW.cont).coeFn_toLp)

lemma Q1L_sE_compG (f : SmoothCore) (j : Fin 3) :
    (compG W j (Q1L hW (sE W hW.cont f)).1 : Vec3 × Vec3 → ℝ)
      =ᵐ[phM] fun p => projOrthXV (gradX (fun x v => f.fn (x, v)) j) p.1 p.2 := by
  rw [Q1L_compG]
  exact QL_coe_of hW (U := gradX (fun x v => f.fn (x, v)) j)
    (ae_of_phW hW.cont hW.pos (f.gradX_memLp_phaseMeasureW W hW.cont j).coeFn_toLp)

end P1

/-- `P` commutes with a.e.-identity embeddings. -/
lemma PL_congr {W₁ W₂ : Vec3 → ℝ} (h1 : NiceW W₁) (h2 : NiceW W₂) {u : HW W₁} {w : HW W₂}
    (h : (w : Vec3 × Vec3 → ℝ) =ᵐ[phM] u) :
    (PL h2 h2 w : Vec3 × Vec3 → ℝ) =ᵐ[phM] PL h1 h1 u := by
  filter_upwards [PL_coe_of h1 h1 (u := u) (U := fun x v => (u : Vec3 × Vec3 → ℝ) (x, v))
      (ae_of_all _ fun p => rfl),
    PL_coe_of h2 h2 (u := w) (U := fun x v => (u : Vec3 × Vec3 → ℝ) (x, v)) h] with p e1 e2
  rw [e1, e2]

lemma ι_M_P (u : VM1) : ι_M (P1L niceW_freqM u) = P1L niceW_M (ι_M u) := by
  refine Subtype.ext (amb_ext (HW_ext ?_) fun j => HW_ext ?_)
  · exact (ι_M_comp0 _).trans (PL_congr niceW_freqM niceW_M (ι_M_comp0 u)).symm
  · exact (ι_M_compG _ j).trans (PL_congr niceW_freqM niceW_M (ι_M_compG u j)).symm

lemma ι_M_Q (u : VM1) : ι_M (Q1L niceW_freqM u) = Q1L niceW_M (ι_M u) := by
  change ι_M (u - P1L niceW_freqM u) = ι_M u - P1L niceW_M (ι_M u)
  rw [map_sub, ι_M_P]

lemma ι0_P (u : Vvarpi) : ι0_varpi (PL niceW_freqh niceW_freqh u) = PL niceW_h niceW_h (ι0_varpi u) :=
  HW_ext ((ι0_coe _).trans (PL_congr niceW_freqh niceW_h (ι0_coe u)).symm)

lemma ι0_Q (u : Vvarpi) : ι0_varpi (QL niceW_freqh u) = QL niceW_h (ι0_varpi u) := by
  rw [QL_apply, QL_apply, map_sub, ι0_P]

lemma inner_P1_Q1 (u : HM1) : inner ℝ (P1L niceW_M u) (Q1L niceW_M u) = 0 := by
  change inner ℝ (P1L niceW_M u).1 (Q1L niceW_M u).1 = 0
  rw [amb_inner]
  simp only [P1L_comp0, P1L_compG, Q1L_comp0, Q1L_compG, inner_PL_QL]
  simp

lemma norm_sq_P1_Q1 (u : HM1) : ‖u‖ ^ 2 = ‖P1L niceW_M u‖ ^ 2 + ‖Q1L niceW_M u‖ ^ 2 := by
  conv_lhs => rw [← P1L_add_Q1L niceW_M u]
  rw [norm_add_sq_real, inner_P1_Q1]; ring

/-! ### The transport commutator -/

/-- `T_v P - P T_v` as a bounded operator `HM1 → H_ϖ`. -/
noncomputable def commL : HM1 →L[ℝ] Hvarpi :=
  ∑ j : Fin 3, ((vPL niceW_M niceW_h j - PvL niceW_M niceW_h j).comp (compG unitMaxwellian j)).comp
    (HW1Submodule unitMaxwellian continuous_unitMaxwellian).subtypeL

lemma commL_apply (u : HM1) : commL u =
    ∑ j : Fin 3, (vPL niceW_M niceW_h j (compG unitMaxwellian j u.1) -
      PvL niceW_M niceW_h j (compG unitMaxwellian j u.1)) := by
  unfold commL; rw [_root_.sum_apply]; rfl

lemma commL_sE (f : SmoothCore) :
    (commL (sE unitMaxwellian continuous_unitMaxwellian f) : Vec3 × Vec3 → ℝ) =ᵐ[phM]
      fun p => freeTransport (projInvariantsXV (fun x v => f.fn (x, v))) p.1 p.2 -
        projInvariantsXV (freeTransport (fun x v => f.fn (x, v))) p.1 p.2 := by
  rw [commL_apply]
  set U : Fin 3 → Vec3 → Vec3 → ℝ := fun j => gradX (fun x v => f.fn (x, v)) j with hU
  have hrep : ∀ j, (compG unitMaxwellian j (sE unitMaxwellian continuous_unitMaxwellian f).1 :
      Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => U j p.1 p.2 := fun j =>
    ae_of_phW continuous_unitMaxwellian unitMaxwellian_pos
      (f.gradX_memLp_phaseMeasureW _ continuous_unitMaxwellian j).coeFn_toLp
  have h1 : ∀ᵐ p ∂phM, ∀ j, ((vPL niceW_M niceW_h j (compG unitMaxwellian j
        (sE unitMaxwellian continuous_unitMaxwellian f).1) -
      PvL niceW_M niceW_h j (compG unitMaxwellian j
        (sE unitMaxwellian continuous_unitMaxwellian f).1) : Hvarpi) : Vec3 × Vec3 → ℝ) p =
      p.2 j * projInvariantsXV (U j) p.1 p.2 -
        projInvariantsXV (fun x v => v j * U j x v) p.1 p.2 := by
    refine ae_all_iff.mpr fun j => ?_
    filter_upwards [coe_sub_ae continuous_halfMaxwellian halfMaxwellian_pos
      (vPL niceW_M niceW_h j (compG unitMaxwellian j (sE unitMaxwellian continuous_unitMaxwellian f).1))
      (PvL niceW_M niceW_h j (compG unitMaxwellian j (sE unitMaxwellian continuous_unitMaxwellian f).1)),
      vPL_coe_of niceW_M niceW_h j (hrep j), PvL_coe_of niceW_M niceW_h j (hrep j)] with p e1 e2 e3
    rw [e1, e2, e3]
  filter_upwards [coe_sum_ae continuous_halfMaxwellian halfMaxwellian_pos Finset.univ
    (fun j => vPL niceW_M niceW_h j (compG unitMaxwellian j
        (sE unitMaxwellian continuous_unitMaxwellian f).1) -
      PvL niceW_M niceW_h j (compG unitMaxwellian j
        (sE unitMaxwellian continuous_unitMaxwellian f).1)), h1] with p e1 e2
  rw [e1, Finset.sum_congr rfl fun j _ => e2 j, Finset.sum_sub_distrib]
  congr 1
  · unfold freeTransport
    exact Finset.sum_congr rfl fun j _ => by rw [gradX_proj]
  · change ∑ j : Fin 3, projInvariants (fun v => v j * U j p.1 v) p.2 =
      projInvariants (fun v => ∑ j : Fin 3, v j * U j p.1 v) p.2
    simp only [H2.projInvariants_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul]
    congr 1
    simp only [Finset.sum_mul]
    refine (integral_finsetSum _ fun j _ => ?_).symm
    have hc : Continuous fun v => U j p.1 v :=
      (f.gradX_continuous j).comp (Continuous.prodMk_right p.1)
    have hcs : HasCompactSupport fun v => U j p.1 v := by
      refine HasCompactSupport.intro
        ((f.gradX_hasCompactSupport j).isCompact.image continuous_snd) fun v hv => ?_
      exact image_eq_zero_of_notMem_tsupport
        (f := fun p : Vec3 × Vec3 => gradX (fun x v => f.fn (x, v)) j p.1 p.2) (x := (p.1, v))
        fun hu => hv ⟨(p.1, v), hu, rfl⟩
    exact (((continuous_apply j).mul hc).mul
      ((H2.continuous_invBasis i).mul H2.continuous_M)).integrable_of_hasCompactSupport
      (hcs.mul_left.mul_right)

end HardSphereFluctuations.Lemma62.Operators
