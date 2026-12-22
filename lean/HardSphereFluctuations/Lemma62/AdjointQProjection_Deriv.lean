-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.AdjointQProjection_Core
public import HardSphereFluctuations.Lemma62.AdjointQProjection_Rank
import HardSphereFluctuations.Lemma62.H2_Basic
import HardSphereFluctuations.Lemma62.H2_Proj
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Tactic

@[expose] public section

/-!
`c ↦ Φ_c P* Φ_{-c} w` is `C¹` into `V_ϖ` for `w` in the smooth core, with derivative
`∑_j Φ_c (P* v_j - v_j P*) Φ_{-c} ∂_{x_j} w`.
-/

namespace HardSphereFluctuations.Lemma62.QProjection

open scoped BigOperators ENNReal Topology
open MeasureTheory Set Filter
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Spaces
open HardSphereFluctuations.Lemma62.Operators

/-- The profile `ϖ e_i`. -/
noncomputable def hb (i : Fin 5) (v : Vec3) : ℝ := halfMaxwellian v * invBasis i v

lemma continuous_hb (i : Fin 5) : Continuous (hb i) :=
  continuous_halfMaxwellian.mul (H2.continuous_invBasis i)

lemma integrable_hb (i : Fin 5) : Integrable (hb i) volume :=
  (integrable_of_sq_poly (H2.continuous_invBasis i) continuous_halfMaxwellian halfMaxwellian_pos
    (fun _ => le_rfl) (H2.invBasis_sq_le i)).congr (ae_of_all _ fun _ => mul_comm _ _)

/-! ### Integrability of the dominating function -/

lemma one_add_norm_pow_le (v : Vec3) : (1 + ‖v‖) ^ 10 ≤ 32 * (1 + normSq3 v) ^ 5 := by
  have h1 := norm_le_norm3 v
  have h2 : norm3 v ^ 2 = normSq3 v := H2.norm3_sq_eq v
  have h3 := norm_nonneg v
  have h4 : ‖v‖ ^ 2 ≤ normSq3 v := by rw [← h2]; exact pow_le_pow_left₀ h3 h1 2
  have h5 : (1 + ‖v‖) ^ 2 ≤ 2 * (1 + normSq3 v) := by nlinarith [sq_nonneg (‖v‖ - 1)]
  calc (1 + ‖v‖) ^ 10 = ((1 + ‖v‖) ^ 2) ^ 5 := by ring
    _ ≤ (2 * (1 + normSq3 v)) ^ 5 := pow_le_pow_left₀ (by positivity) h5 5
    _ = _ := by ring

/-- The dominating function `D (1 + |x|)⁻⁴ (1 + |v|)⁵ |ϖ e_i|`. -/
noncomputable def domB (D : ℝ) (i : Fin 5) (p : Vec3 × Vec3) : ℝ :=
  D * ((1 + ‖p.1‖) ^ 4)⁻¹ * ((1 + ‖p.2‖) ^ 5 * |hb i p.2|)

lemma integrable_domB (D : ℝ) (i : Fin 5) :
    Integrable (fun p : Vec3 × Vec3 => collisionFreq p.2 * halfMaxwellian p.2 * domB D i p ^ 2) phM := by
  have hx : Integrable (fun x : Vec3 => ((1 + ‖x‖) ^ 8)⁻¹) volume := by
    have h := integrable_one_add_norm (E := Vec3) (μ := volume) (r := 8) (by simp; norm_num)
    refine h.congr (ae_of_all _ fun x => ?_)
    have hp : (0 : ℝ) ≤ 1 + ‖x‖ := by positivity
    simp only
    rw [Real.rpow_neg hp, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hv : Integrable (fun v : Vec3 => collisionFreq v * halfMaxwellian v *
      ((1 + ‖v‖) ^ 10 * hb i v ^ 2)) volume := by
    obtain ⟨C, hC, hhi⟩ := niceW_freqh.upper
    refine ((H2.integrable_poly_hM 8).const_mul (C * (32 * 9))).mono' ?_ (ae_of_all _ fun v => ?_)
    · have hh := continuous_hb i
      exact (continuous_freq_mul_halfMaxwellian.mul
        (((continuous_const.add continuous_norm).pow 10).mul (hh.pow 2))).aestronglyMeasurable
    · have h0 := normSq3_nonneg v
      have hW := freqh_pos v
      have h1 : hb i v ^ 2 ≤ 9 * (1 + normSq3 v) ^ 2 := by
        unfold hb
        rw [mul_pow]
        exact (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (halfMaxwellian_pos v).le
          (H2.hM_le_one v))).trans (H2.invBasis_sq_le i v)
      have h2 := mul_le_mul (one_add_norm_pow_le v) h1 (sq_nonneg _) (by positivity)
      rw [Real.norm_of_nonneg (by positivity)]
      calc _ ≤ (C * ((1 + normSq3 v) * halfMaxwellian v)) *
            (32 * (1 + normSq3 v) ^ 5 * (9 * (1 + normSq3 v) ^ 2)) :=
            mul_le_mul (hhi v) h2 (by positivity) (hW.le.trans (hhi v))
        _ = _ := by ring
  refine ((hx.mul_prod hv).const_mul (D ^ 2)).congr (ae_of_all _ fun p => ?_)
  simp only [domB]
  have e1 : ((1 + ‖p.1‖) ^ 8)⁻¹ = (((1 + ‖p.1‖) ^ 4)⁻¹) ^ 2 := by rw [inv_pow]; ring_nf
  have e2 : |hb i p.2| ^ 2 = hb i p.2 ^ 2 := sq_abs _
  rw [e1, mul_pow, mul_pow, mul_pow, e2]
  ring

/-! ### The moving moment -/

/-- The base point `x - c v + c u`. -/
noncomputable def pt (c : ℝ) (p : Vec3 × Vec3) (u : Vec3) : Vec3 := p.1 - c • p.2 - (-c) • u

lemma continuous_pt (c : ℝ) (p : Vec3 × Vec3) : Continuous fun u => pt c p u := by
  unfold pt; fun_prop

lemma pt_deriv (p : Vec3 × Vec3) (u : Vec3) (c : ℝ) :
    HasDerivAt (fun c : ℝ => pt c p u) (u - p.2) c := by
  have h1 : HasDerivAt (fun c : ℝ => c • p.2) p.2 c := by
    simpa using (hasDerivAt_id c).smul_const p.2
  have h2 : HasDerivAt (fun c : ℝ => (-c) • u) (-u) c := by
    simpa using (hasDerivAt_id c).neg.smul_const u
  have h3 := (h1.const_sub p.1).sub h2
  refine h3.congr_deriv ?_
  abel

/-- `∫ f(x - c v + c u, u) (ϖ e_i)(u) du`. -/
noncomputable def mV (f : SmoothCore) (i : Fin 5) (c : ℝ) (p : Vec3 × Vec3) : ℝ :=
  ∫ u, f.fn (pt c p u, u) * hb i u

/-- Its `c`-derivative. -/
noncomputable def mV' (f : SmoothCore) (i : Fin 5) (c : ℝ) (p : Vec3 × Vec3) : ℝ :=
  ∫ u, dX f (pt c p u) u (u - p.2) * hb i u

lemma mV_deriv (f : SmoothCore) (i : Fin 5) (p : Vec3 × Vec3) (c : ℝ) :
    HasDerivAt (fun c => mV f i c p) (mV' f i c p) c := by
  obtain ⟨C, hC, h0, h1⟩ := core_bounds f
  obtain ⟨R, hR, hz⟩ := core_radius f
  have hhb := continuous_hb i
  have hm : ∀ c, AEStronglyMeasurable (fun u => f.fn (pt c p u, u) * hb i u) volume := fun c =>
    ((f.contDiff.continuous.comp ((continuous_pt c p).prodMk continuous_id)).mul
      hhb).aestronglyMeasurable
  have hm' : Continuous (fun u => dX f (pt c p u) u (u - p.2) * hb i u) :=
    (((continuous_dX f).comp ((continuous_pt c p).prodMk continuous_id)).clm_apply
      (continuous_id.sub continuous_const)).mul hhb
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ)
    (F := fun c u => f.fn (pt c p u, u) * hb i u)
    (F' := fun c u => dX f (pt c p u) u (u - p.2) * hb i u)
    (bound := fun u => (C * (R + ‖p.2‖)) * ‖hb i u‖) Filter.univ_mem
    (Eventually.of_forall hm) ?_ hm'.aestronglyMeasurable (ae_of_all _ fun u c' _ => ?_)
    ((integrable_hb i).norm.const_mul _) (ae_of_all _ fun u c' _ => ?_)).2
  · refine ((integrable_hb i).norm.const_mul C).mono' (hm c) (ae_of_all _ fun u => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (h0 _) (norm_nonneg _)
  · rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rcases le_or_gt ‖u‖ R with hu | hu
    · refine ((dX f (pt c' p u) u).le_opNorm _).trans (mul_le_mul (h1 _ _) ?_ (norm_nonneg _) hC)
      exact (norm_sub_le _ _).trans (by linarith)
    · rw [(hz (pt c' p u) u (Or.inr hu)).2]
      simp only [_root_.zero_apply, norm_zero]
      positivity
  · have h2 := (hasFDerivAt_core f (pt c' p u) u).comp_hasDerivAt c' (pt_deriv p u c')
    exact h2.mul_const (hb i u)

lemma mV'_bound (f : SmoothCore) (i : Fin 5) (c₀ : ℝ) : ∃ D : ℝ, ∀ c ∈ Metric.ball c₀ 1,
    ∀ p : Vec3 × Vec3, |mV' f i c p * hb i p.2| ≤ domB D i p := by
  obtain ⟨C, hC, _, h1⟩ := core_bounds f
  obtain ⟨R, hR, hz⟩ := core_radius f
  set C₀ : ℝ := |c₀| + 1 with hC₀
  have hC₀0 : 0 ≤ C₀ := by positivity
  set K : ℝ := 1 + R + C₀ * R + C₀ with hK
  have hK0 : 0 ≤ K := by positivity
  set A : ℝ := ∫ u, |hb i u| with hA
  refine ⟨C * (1 + R) * K ^ 4 * A, fun c hc p => ?_⟩
  have hc1 : |c| ≤ C₀ := by
    have h3 : |c - c₀| < 1 := by simpa [Real.dist_eq] using hc
    have h4 := abs_sub_abs_le_abs_sub c c₀
    linarith
  have hx0 := norm_nonneg p.1
  have hv0 := norm_nonneg p.2
  set B : ℝ := C * (1 + R) * K ^ 4 * ((1 + ‖p.1‖) ^ 4)⁻¹ * (1 + ‖p.2‖) ^ 5 with hB
  have hB0 : 0 ≤ B := by positivity
  have hpt : ∀ u, ‖dX f (pt c p u) u (u - p.2) * hb i u‖ ≤ B * |hb i u| := fun u => by
    rw [norm_mul, Real.norm_eq_abs (hb i u)]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    by_cases hu : R < ‖pt c p u‖ ∨ R < ‖u‖
    · rw [(hz (pt c p u) u hu).2]
      simpa using hB0
    · rw [not_or, not_lt, not_lt] at hu
      obtain ⟨hu1, hu2⟩ := hu
      have h5 : ‖dX f (pt c p u) u (u - p.2)‖ ≤ C * ((1 + R) * (1 + ‖p.2‖)) := by
        refine ((dX f (pt c p u) u).le_opNorm _).trans (mul_le_mul (h1 _ _) ?_ (norm_nonneg _) hC)
        refine (norm_sub_le _ _).trans ?_
        nlinarith [mul_nonneg hR hv0]
      have h6 : ‖p.1‖ ≤ R + C₀ * ‖p.2‖ + C₀ * R := by
        have e : p.1 = pt c p u + c • p.2 + (-c) • u := by unfold pt; abel
        have h7 : ‖p.1‖ ≤ ‖pt c p u‖ + ‖c • p.2‖ + ‖(-c) • u‖ := by
          conv_lhs => rw [e]
          exact norm_add₃_le
        rw [norm_smul, norm_smul, norm_neg, Real.norm_eq_abs] at h7
        have h8 := mul_le_mul_of_nonneg_right hc1 hv0
        have h9 := mul_le_mul hc1 hu2 (norm_nonneg u) hC₀0
        linarith
      have h10 : 1 + ‖p.1‖ ≤ K * (1 + ‖p.2‖) := by
        have := mul_nonneg hR hv0
        have := mul_nonneg (mul_nonneg hC₀0 hR) hv0
        rw [hK]; nlinarith
      have h11 : 1 ≤ K ^ 4 * (1 + ‖p.2‖) ^ 4 * ((1 + ‖p.1‖) ^ 4)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul, ← mul_pow]
        exact pow_le_pow_left₀ (by positivity) h10 4
      calc ‖dX f (pt c p u) u (u - p.2)‖ ≤ C * ((1 + R) * (1 + ‖p.2‖)) * 1 := by rw [mul_one]; exact h5
        _ ≤ C * ((1 + R) * (1 + ‖p.2‖)) * (K ^ 4 * (1 + ‖p.2‖) ^ 4 * ((1 + ‖p.1‖) ^ 4)⁻¹) :=
            mul_le_mul_of_nonneg_left h11 (by positivity)
        _ = B := by rw [hB]; ring
  have h12 : |mV' f i c p| ≤ B * A := by
    rw [← Real.norm_eq_abs, hA, ← integral_const_mul]
    exact norm_integral_le_of_norm_le ((integrable_hb i).norm.const_mul B) (ae_of_all _ hpt)
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_right h12 (abs_nonneg _)).trans (le_of_eq ?_)
  unfold domB
  rw [hB]; ring

/-! ### The derivative of `Φ_c P* Φ_{-c} w` -/

section
variable (f : SmoothCore)

local notation "hcV" => continuous_freq_mul_halfMaxwellian

lemma clm_vec_sum (T : Vec3 →L[ℝ] ℝ) (y : Vec3) : T y = ∑ j : Fin 3, y j * T (Pi.single j 1) := by
  conv_lhs => rw [clm_eq_sum T]
  rw [_root_.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [_root_.smul_apply, smul_eq_mul, mul_comm]
  rfl

lemma mV'_eq (i : Fin 5) (c : ℝ) (p : Vec3 × Vec3) : mV' f i c p * hb i p.2 =
    ∑ j : Fin 3,
      ((∫ u, gradX (fun x v => f.fn (x, v)) j (pt c p u) u * (halfMaxwellian u * (u j * invBasis i u))) *
        (halfMaxwellian p.2 * invBasis i p.2) -
      (∫ u, gradX (fun x v => f.fn (x, v)) j (pt c p u) u * (halfMaxwellian u * invBasis i u)) *
        (halfMaxwellian p.2 * (p.2 j * invBasis i p.2))) := by
  obtain ⟨R, _, hz⟩ := core_radius f
  have hcs : ∀ j : Fin 3, HasCompactSupport fun u => gradX (fun x v => f.fn (x, v)) j (pt c p u) u :=
    fun j => by
      refine HasCompactSupport.intro (isCompact_closedBall (0 : Vec3) R) fun u hu => ?_
      rw [mem_closedBall_zero_iff, not_le] at hu
      rw [gradX_core, (hz (pt c p u) u (Or.inr hu)).2]
      rfl
  have hcg : ∀ j : Fin 3, Continuous fun u => gradX (fun x v => f.fn (x, v)) j (pt c p u) u :=
    fun j => (f.gradX_continuous j).comp ((continuous_pt c p).prodMk continuous_id)
  have i1 : ∀ j : Fin 3, Integrable (fun u => gradX (fun x v => f.fn (x, v)) j (pt c p u) u *
      (halfMaxwellian u * (u j * invBasis i u))) volume := fun j =>
    ((hcg j).mul (continuous_halfMaxwellian.mul ((continuous_apply j).mul
      (H2.continuous_invBasis i)))).integrable_of_hasCompactSupport (hcs j).mul_right
  have i2 : ∀ j : Fin 3, Integrable (fun u => gradX (fun x v => f.fn (x, v)) j (pt c p u) u *
      (halfMaxwellian u * invBasis i u)) volume := fun j =>
    ((hcg j).mul (continuous_halfMaxwellian.mul
      (H2.continuous_invBasis i))).integrable_of_hasCompactSupport (hcs j).mul_right
  have e1 : mV' f i c p = ∑ j : Fin 3,
      ((∫ u, gradX (fun x v => f.fn (x, v)) j (pt c p u) u * (halfMaxwellian u * (u j * invBasis i u))) -
        p.2 j * ∫ u, gradX (fun x v => f.fn (x, v)) j (pt c p u) u * (halfMaxwellian u * invBasis i u)) := by
    unfold mV'
    simp only [← integral_const_mul]
    have i3 : ∀ j : Fin 3, Integrable (fun u =>
        gradX (fun x v => f.fn (x, v)) j (pt c p u) u * (halfMaxwellian u * (u j * invBasis i u)) -
          p.2 j * (gradX (fun x v => f.fn (x, v)) j (pt c p u) u *
            (halfMaxwellian u * invBasis i u))) volume := fun j =>
      (i1 j).sub ((i2 j).const_mul (p.2 j))
    rw [Finset.sum_congr rfl fun j _ => (integral_sub (i1 j) ((i2 j).const_mul (p.2 j))).symm,
      ← integral_finsetSum _ fun j _ => i3 j]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp only
    rw [clm_vec_sum (dX f (pt c p u) u) (u - p.2), Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [gradX_core, Pi.sub_apply]
    unfold hb
    ring
  rw [e1, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold hb
  ring

lemma sh_rank_rep {a b : Vec3 → ℝ} (h : RankOne (fun v => collisionFreq v * halfMaxwellian v)
      (fun v => collisionFreq v * halfMaxwellian v) a b) (c : ℝ) {y : Vvarpi} {U : Vec3 × Vec3 → ℝ}
    (hy : (y : Vec3 × Vec3 → ℝ) =ᵐ[phM] U) :
    (shL hcV c (rankL h (shL hcV (-c) y)) : Vec3 × Vec3 → ℝ) =ᵐ[phM]
      fun p => (∫ u, U (pt c p u, u) * a u) * b p.2 := by
  have h1 : (shL hcV (-c) y : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun q => U (q.1 - (-c) • q.2, q.2) := by
    filter_upwards [ae_of_phW hcV freqh_pos (shL_coe hcV (-c) y),
      (mp_shF_phM (-c)).quasiMeasurePreserving.ae hy] with q e1 e2
    rw [e1]
    exact e2
  filter_upwards [ae_of_phW hcV freqh_pos (shL_coe hcV c (rankL h (shL hcV (-c) y))),
    (mp_shF_phM c).quasiMeasurePreserving.ae (rankL_coe_of h h1)] with p e1 e2
  rw [e1]
  exact e2

lemma rank_deriv (i : Fin 5) (c₀ : ℝ) :
    HasDerivAt (fun c : ℝ => shL hcV c (rankL (rankOne_S i) (shL hcV (-c) (c0 hcV (sE _ hcV f)))))
      (∑ j : Fin 3, (shL hcV c₀ (rankL (rankOne_Sv j i) (shL hcV (-c₀) (cG hcV j (sE _ hcV f)))) -
        shL hcV c₀ (rankL (rankOne_vS j i) (shL hcV (-c₀) (cG hcV j (sE _ hcV f)))))) c₀ := by
  obtain ⟨D, hD⟩ := mV'_bound f i c₀
  refine hasDerivAt_HW hcV freqh_pos (Φ := fun c p => mV f i c p * hb i p.2)
    (Φ' := fun c p => mV' f i c p * hb i p.2) (b := domB D i)
    (fun c => sh_rank_rep (rankOne_S i) c (c0_sE hcV freqh_pos f)) ?_
    (fun c _ p => (mV_deriv f i p c).mul_const _) hD (integrable_domB D i)
  have h1 : ∀ᵐ p ∂phM, ∀ j : Fin 3,
      ((shL hcV c₀ (rankL (rankOne_Sv j i) (shL hcV (-c₀) (cG hcV j (sE _ hcV f)))) -
        shL hcV c₀ (rankL (rankOne_vS j i) (shL hcV (-c₀) (cG hcV j (sE _ hcV f)))) : Vvarpi) :
          Vec3 × Vec3 → ℝ) p =
      (∫ u, gradX (fun x v => f.fn (x, v)) j (pt c₀ p u) u * (halfMaxwellian u * (u j * invBasis i u))) *
        (halfMaxwellian p.2 * invBasis i p.2) -
      (∫ u, gradX (fun x v => f.fn (x, v)) j (pt c₀ p u) u * (halfMaxwellian u * invBasis i u)) *
        (halfMaxwellian p.2 * (p.2 j * invBasis i p.2)) := by
    refine ae_all_iff.mpr fun j => ?_
    filter_upwards [coe_sub_ae hcV freqh_pos
        (shL hcV c₀ (rankL (rankOne_Sv j i) (shL hcV (-c₀) (cG hcV j (sE _ hcV f)))))
        (shL hcV c₀ (rankL (rankOne_vS j i) (shL hcV (-c₀) (cG hcV j (sE _ hcV f))))),
      sh_rank_rep (rankOne_Sv j i) c₀ (cG_sE hcV freqh_pos f j),
      sh_rank_rep (rankOne_vS j i) c₀ (cG_sE hcV freqh_pos f j)] with p e1 e2 e3
    rw [e1, e2, e3]
  filter_upwards [coe_sum_ae hcV freqh_pos Finset.univ (fun j : Fin 3 =>
      shL hcV c₀ (rankL (rankOne_Sv j i) (shL hcV (-c₀) (cG hcV j (sE _ hcV f)))) -
        shL hcV c₀ (rankL (rankOne_vS j i) (shL hcV (-c₀) (cG hcV j (sE _ hcV f))))), h1] with p e1 e2
  rw [e1, mV'_eq]
  exact Finset.sum_congr rfl fun j _ => e2 j

/-- `d/dc Φ_c P* Φ_{-c} w`. -/
noncomputable def dPS (c : ℝ) : Vvarpi :=
  ∑ j : Fin 3, shL hcV c (DS j (shL hcV (-c) (cG hcV j (sE _ hcV f))))

lemma PS_deriv (c₀ : ℝ) :
    HasDerivAt (fun c : ℝ => shL hcV c (PS (shL hcV (-c) (c0 hcV (sE _ hcV f))))) (dPS f c₀) c₀ := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => rank_deriv f i c₀
  have e1 : (fun c : ℝ => shL hcV c (PS (shL hcV (-c) (c0 hcV (sE _ hcV f))))) = fun c =>
      ∑ i : Fin 5, shL hcV c (rankL (rankOne_S i) (shL hcV (-c) (c0 hcV (sE _ hcV f)))) := by
    funext c
    rw [← map_sum]
    exact congrArg _ (by unfold PS; rw [_root_.sum_apply])
  rw [e1]
  refine h.congr_deriv ?_
  unfold dPS
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [DS_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => (map_sub _ _ _).symm

lemma cont_comp_family {E : Type*} [TopologicalSpace E] {S : ℝ → E → E}
    (hS : Continuous fun q : ℝ × E => S q.1 q.2) {y : ℝ → E} (hy : Continuous y) :
    Continuous fun c => S c (y c) := hS.comp (continuous_id.prodMk hy)

lemma dPS_continuous : Continuous (dPS f) := by
  unfold dPS
  refine continuous_finsetSum _ fun j _ => ?_
  have h1 : Continuous fun c : ℝ => DS j (shL hcV (-c) (cG hcV j (sE _ hcV f))) :=
    (DS j).continuous.comp ((shL_continuous hcV _).comp continuous_neg)
  exact cont_comp_family (S := fun c y => shL hcV c y) (shL_cont₂ hcV) h1

end

end HardSphereFluctuations.Lemma62.QProjection
