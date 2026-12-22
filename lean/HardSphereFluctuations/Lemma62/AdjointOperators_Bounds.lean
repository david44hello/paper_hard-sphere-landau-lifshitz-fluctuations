-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.AdjointOperators_Forms
public import HardSphereFluctuations.Lemma62.AdjointOperators_PStar
import HardSphereFluctuations.Lemma62.H2_Basic
import Mathlib.Tactic

@[expose] public section

/-!
Lower bounds (Gårding and `Q`-coercivity) for the Sobolev form on `V_M^1`, `V_ϖ^1`
and for the projected form `κ⁻² L - κ⁻¹ Q B_g` on `V_ϖ`.
-/

namespace HardSphereFluctuations.Lemma62.Operators

open scoped BigOperators ENNReal Topology
open MeasureTheory Set Filter HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Spaces

/-! ### The perturbation part of the Sobolev form -/

/-- The `B_g` part of `form0`. -/
noncomputable def pert0 {W : Vec3 → ℝ} (hW : CollW W) {G : ℝ} {g : Vec3 → Vec3 → ℝ} (hg : GB G g)
    (hgj : ∀ j, GB G (gradX g j)) (u : HW1 (fun v => collisionFreq v * W v) hW.nice.cont) : ℝ :=
  pF hW hg (c0 _ u) (c0 _ u) + ∑ j : Fin 3,
    (pF hW (hgj j) (c0 _ u) (cG _ j u) + pF hW hg (cG _ j u) (cG _ j u))

/-- The `L` part of `form0`. -/
noncomputable def lin0 {W : Vec3 → ℝ} (hW : CollW W)
    (u : HW1 (fun v => collisionFreq v * W v) hW.nice.cont) : ℝ :=
  lF hW (c0 _ u) (c0 _ u) + ∑ j : Fin 3, lF hW (cG _ j u) (cG _ j u)

lemma form0_self {W : Vec3 → ℝ} (hW : CollW W) {G : ℝ} {g : Vec3 → Vec3 → ℝ} (κ : ℝ) (hg : GB G g)
    (hgj : ∀ j, GB G (gradX g j)) (u : HW1 (fun v => collisionFreq v * W v) hW.nice.cont) :
    form0 hW κ hg hgj u u = (κ ^ 2)⁻¹ * lin0 hW u - κ⁻¹ * pert0 hW hg hgj u :=
  form0_apply hW κ hg hgj u u

lemma pert_real {N D p₀ : ℝ} {p q : Fin 3 → ℝ} (hp₀ : |p₀| ≤ D * N) (hp : ∀ j, |p j| ≤ D * N)
    (hq : ∀ j, |q j| ≤ D * N) : p₀ + ∑ j, (p j + q j) ≤ 7 * D * N := by
  have h0 := (abs_le.mp hp₀).2
  have h1 := fun j => (abs_le.mp (hp j)).2
  have h2 := fun j => (abs_le.mp (hq j)).2
  simp only [Fin.sum_univ_three]
  linarith [h1 0, h1 1, h1 2, h2 0, h2 1, h2 2]

/-! ### The weight `ϖ` -/

lemma int_M_le {q : Vvarpi} {q' : Hvarpi} (h : (q' : Vec3 × Vec3 → ℝ) =ᵐ[phM] q) :
    ∫ p, unitMaxwellian p.2 * (q : Vec3 × Vec3 → ℝ) p ^ 2 ∂phM ≤ ‖q'‖ ^ 2 := by
  have hc := continuous_halfMaxwellian
  have hI := integrable_sq_rep hc halfMaxwellian_pos q'
  rw [norm_sq_HW hc halfMaxwellian_pos]
  refine integral_mono_of_nonneg (ae_of_all _ fun p =>
    mul_nonneg (unitMaxwellian_pos _).le (sq_nonneg _)) hI ?_
  filter_upwards [h] with p hp
  rw [hp]
  exact mul_le_mul_of_nonneg_right (unitMaxwellian_le_halfMaxwellian _) (sq_nonneg _)

/-- The constant of `lF_h_coercive`. -/
noncomputable def Ch : ℝ := Classical.choose lF_h_coercive

lemma Ch_pos : 0 < Ch := (Classical.choose_spec lF_h_coercive).1

lemma Ch_spec (q : VW halfMaxwellian) :
    1 / 2 * ‖q‖ ^ 2 - Ch * ∫ p, unitMaxwellian p.2 * (q : Vec3 × Vec3 → ℝ) p ^ 2 ∂phM ≤
      lF collW_h q q := (Classical.choose_spec lF_h_coercive).2 q

lemma form0_h_lower {G : ℝ} {g : Vec3 → Vec3 → ℝ} {κ : ℝ} (hκ : 0 < κ) (hg : GB G g)
    (hgj : ∀ j, GB G (gradX g j)) (u : Vvarpi1) :
    (κ ^ 2)⁻¹ * (1 / 2 * ‖u‖ ^ 2 - Ch * ‖ι_varpi u‖ ^ 2) - κ⁻¹ * (7 * (Cb * G) * ‖u‖ ^ 2) ≤
      form0 collW_h κ hg hgj u u := by
  have hc := continuous_freq_mul_halfMaxwellian
  have hG := hg.nn
  have hCb := Cb_nn
  have hL : 1 / 2 * ‖u‖ ^ 2 - Ch * ‖ι_varpi u‖ ^ 2 ≤ lin0 collW_h u := by
    have h0 := Ch_spec (c0 hc u)
    have h1 := fun j => Ch_spec (cG hc j u)
    have m0 := mul_le_mul_of_nonneg_left
      (int_M_le (q := c0 hc u) (q' := c0 continuous_halfMaxwellian (ι_varpi u)) (ι_varpi_comp0 u))
      Ch_pos.le
    have m1 := fun j => mul_le_mul_of_nonneg_left
      (int_M_le (q := cG hc j u) (q' := cG continuous_halfMaxwellian j (ι_varpi u))
        (ι_varpi_compG u j)) Ch_pos.le
    unfold lin0
    rw [hw1_norm_sq hc u, hw1_norm_sq continuous_halfMaxwellian (ι_varpi u)]
    simp only [Fin.sum_univ_three]
    linarith [h1 0, h1 1, h1 2, m1 0, m1 1, m1 2]
  have hP : pert0 collW_h hg hgj u ≤ 7 * (Cb * G) * ‖u‖ ^ 2 := by
    have hb : ∀ {g' : Vec3 → Vec3 → ℝ} (hg' : GB G g') (a b : VW halfMaxwellian), ‖a‖ ≤ ‖u‖ →
        ‖b‖ ≤ ‖u‖ → |pF collW_h hg' a b| ≤ Cb * G * ‖u‖ ^ 2 := fun hg' a b ha hb => by
      refine (pF_le collW_h hg' a b).trans ?_
      rw [mul_assoc, sq]
      exact mul_le_mul_of_nonneg_left (mul_le_mul ha hb (norm_nonneg _) (norm_nonneg _)) (by positivity)
    exact pert_real (hb hg _ _ (c0_norm_le hc u) (c0_norm_le hc u))
      (fun j => hb (hgj j) _ _ (c0_norm_le hc u) (cG_norm_le hc j u))
      (fun j => hb hg _ _ (cG_norm_le hc j u) (cG_norm_le hc j u))
  rw [form0_self]
  have k1 : 0 < κ⁻¹ := inv_pos.mpr hκ
  have k2 : 0 < (κ ^ 2)⁻¹ := by positivity
  exact sub_le_sub (mul_le_mul_of_nonneg_left hL k2.le) (mul_le_mul_of_nonneg_left hP k1.le)

/-! ### The weight `M` -/

/-- Norm of `P : H_M → V_M`. -/
noncomputable def Cp : ℝ := ‖(PL niceW_M niceW_freqM : HW unitMaxwellian →L[ℝ] VW unitMaxwellian)‖

lemma Cp_nn : 0 ≤ Cp := norm_nonneg _

lemma PL_le_ι {q : VW unitMaxwellian} {q' : HW unitMaxwellian}
    (h : (q' : Vec3 × Vec3 → ℝ) =ᵐ[phM] q) : ‖PL niceW_freqM niceW_freqM q‖ ≤ Cp * ‖q'‖ := by
  have e : PL niceW_freqM niceW_freqM q = PL niceW_M niceW_freqM q' := by
    refine HW_ext ?_
    exact (PL_coe_of niceW_freqM niceW_freqM (rep_self q)).trans
      (PL_coe_of niceW_M niceW_freqM (U := cur q) h).symm
  rw [e]
  exact (PL niceW_M niceW_freqM).le_opNorm q'

lemma P1L_le_ι (u : VM1) : ‖P1L niceW_freqM u‖ ≤ Cp * ‖ι_M u‖ := by
  have hc := continuous_freq_mul_unitMaxwellian
  have hp := Cp_nn
  refine le_of_sq_le_sq ?_ (by positivity)
  have h0 := PL_le_ι (q := c0 hc u) (q' := c0 continuous_unitMaxwellian (ι_M u)) (ι_M_comp0 u)
  have h1 := fun j => PL_le_ι (q := cG hc j u) (q' := cG continuous_unitMaxwellian j (ι_M u))
    (ι_M_compG u j)
  have s0 := pow_le_pow_left₀ (norm_nonneg _) h0 2
  have s1 := fun j => pow_le_pow_left₀ (norm_nonneg _) (h1 j) 2
  rw [mul_pow, hw1_norm_sq hc, hw1_norm_sq continuous_unitMaxwellian (ι_M u), mul_add, Finset.mul_sum]
  simp only [mul_pow] at s0 s1
  exact add_le_add s0 (Finset.sum_le_sum fun j _ => s1 j)

lemma norm_le_Q_ι (u : VM1) : ‖u‖ ≤ ‖Q1L niceW_freqM u‖ + Cp * ‖ι_M u‖ := by
  have h := norm_add_le (P1L niceW_freqM u) (Q1L niceW_freqM u)
  rw [P1L_add_Q1L] at h
  linarith [P1L_le_ι u]

/-- The constant of `lF_M_coercive`. -/
noncomputable def bM : ℝ := Classical.choose lF_M_coercive

lemma bM_pos : 0 < bM := (Classical.choose_spec lF_M_coercive).1

lemma bM_spec (u : VW unitMaxwellian) : bM * ‖QL collW_M.nice u‖ ^ 2 ≤ lF collW_M u u :=
  (Classical.choose_spec lF_M_coercive).2 u

lemma form0_M_lower {G : ℝ} {g : Vec3 → Vec3 → ℝ} {κ : ℝ} (hκ : 0 < κ) (hg : GB G g)
    (hgj : ∀ j, GB G (gradX g j)) (u : VM1) :
    (κ ^ 2)⁻¹ * (bM * ‖Q1L niceW_freqM u‖ ^ 2) - κ⁻¹ * (7 * (Cb * G) * (1 + Cp) *
      (‖Q1L niceW_freqM u‖ ^ 2 + ‖Q1L niceW_freqM u‖ * ‖ι_M u‖)) ≤ form0 collW_M κ hg hgj u u := by
  have hc := continuous_freq_mul_unitMaxwellian
  have hG := hg.nn
  have hCb := Cb_nn
  have hCp := Cp_nn
  set q := Q1L niceW_freqM u with hq
  have q0 : c0 hc q = QL niceW_freqM (c0 hc u) := Q1L_comp0 niceW_freqM u
  have qj : ∀ j, cG hc j q = QL niceW_freqM (cG hc j u) := Q1L_compG niceW_freqM u
  have hL : bM * ‖q‖ ^ 2 ≤ lin0 collW_M u := by
    unfold lin0
    rw [hw1_norm_sq hc q, mul_add, Finset.mul_sum, q0]
    refine add_le_add (bM_spec (c0 hc u)) (Finset.sum_le_sum fun j _ => ?_)
    rw [qj]
    exact bM_spec (cG hc j u)
  set N : ℝ := ‖q‖ * (‖q‖ + Cp * ‖ι_M u‖) with hN
  have hP : pert0 collW_M hg hgj u ≤ 7 * (Cb * G) * N := by
    have hu := norm_le_Q_ι u
    have hb : ∀ {g' : Vec3 → Vec3 → ℝ} (hg' : GB G g') (a b : VW unitMaxwellian),
        ‖QL niceW_freqM a‖ ≤ ‖q‖ → ‖b‖ ≤ ‖u‖ → |pF collW_M hg' a b| ≤ Cb * G * N :=
      fun hg' a b ha hb => by
        rw [← pF_QL collW_M hg' a b]
        refine (pF_le collW_M hg' _ b).trans ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul ha (hb.trans hu) (norm_nonneg _) (norm_nonneg _))
          (by positivity)
    have a0 : ‖QL niceW_freqM (c0 hc u)‖ ≤ ‖q‖ := by rw [← q0]; exact c0_norm_le hc q
    have aj : ∀ j, ‖QL niceW_freqM (cG hc j u)‖ ≤ ‖q‖ := fun j => by
      rw [← qj]; exact cG_norm_le hc j q
    exact pert_real (hb hg _ _ a0 (c0_norm_le hc u))
      (fun j => hb (hgj j) _ _ a0 (cG_norm_le hc j u))
      (fun j => hb hg _ _ (aj j) (cG_norm_le hc j u))
  have hNle : N ≤ (1 + Cp) * (‖q‖ ^ 2 + ‖q‖ * ‖ι_M u‖) := by
    have h1 : 0 ≤ Cp * ‖q‖ ^ 2 := by positivity
    have h2 : 0 ≤ ‖q‖ * ‖ι_M u‖ := by positivity
    rw [hN]; nlinarith
  have hP2 : pert0 collW_M hg hgj u ≤
      7 * (Cb * G) * (1 + Cp) * (‖q‖ ^ 2 + ‖q‖ * ‖ι_M u‖) := by
    refine hP.trans ?_
    rw [mul_assoc (7 * (Cb * G))]
    exact mul_le_mul_of_nonneg_left hNle (by positivity)
  rw [form0_self]
  have k1 : 0 < κ⁻¹ := inv_pos.mpr hκ
  have k2 : 0 < (κ ^ 2)⁻¹ := by positivity
  exact sub_le_sub (mul_le_mul_of_nonneg_left hL k2.le) (mul_le_mul_of_nonneg_left hP2 k1.le)

/-! ### The projected form on `V_ϖ` -/

/-- Norm bound of `I - P*`. -/
noncomputable def Cs : ℝ := 1 + ‖PS‖

lemma Cs_nn : 0 ≤ Cs := by unfold Cs; positivity

/-- `⟨(κ⁻² L - κ⁻¹ Q B_g) u, w⟩_{H_ϖ}`. -/
noncomputable def form2 {G : ℝ} {g : Vec3 → Vec3 → ℝ} (κ : ℝ) (hg : GB G g) :
    VW halfMaxwellian →L[ℝ] VW halfMaxwellian →L[ℝ] ℝ :=
  (κ ^ 2)⁻¹ • lF collW_h - κ⁻¹ • (pF collW_h hg).bilinearComp
    (ContinuousLinearMap.id ℝ (VW halfMaxwellian)) (ContinuousLinearMap.id ℝ (VW halfMaxwellian) - PS)

lemma form2_apply {G : ℝ} {g : Vec3 → Vec3 → ℝ} (κ : ℝ) (hg : GB G g) (u w : VW halfMaxwellian) :
    form2 κ hg u w = (κ ^ 2)⁻¹ * lF collW_h u w - κ⁻¹ * pF collW_h hg u (w - PS w) := by
  unfold form2
  simp only [_root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.bilinearComp_apply, smul_eq_mul,
    ContinuousLinearMap.id_apply]

lemma pF_PS_le {G : ℝ} {g : Vec3 → Vec3 → ℝ} (hg : GB G g) (u w : VW halfMaxwellian) :
    |pF collW_h hg u (w - PS w)| ≤ Cb * G * Cs * (‖u‖ * ‖w‖) := by
  have hG := hg.nn
  have hCb := Cb_nn
  have h1 : ‖w - PS w‖ ≤ Cs * ‖w‖ := by
    refine (norm_sub_le _ _).trans ?_
    have := PS.le_opNorm w
    unfold Cs; linarith
  refine (pF_le collW_h hg u _).trans ?_
  calc Cb * G * ‖u‖ * ‖w - PS w‖ ≤ Cb * G * ‖u‖ * (Cs * ‖w‖) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by ring

lemma form2_le {G : ℝ} {g : Vec3 → Vec3 → ℝ} {κ : ℝ} (hκ : 0 < κ) (hg : GB G g)
    (u w : VW halfMaxwellian) :
    |form2 κ hg u w| ≤ ((κ ^ 2)⁻¹ * CL + κ⁻¹ * (Cb * G * Cs)) * (‖u‖ * ‖w‖) := by
  have k1 : 0 < κ⁻¹ := inv_pos.mpr hκ
  have k2 : 0 < (κ ^ 2)⁻¹ := by positivity
  have h1 := lF_le collW_h u w
  rw [mul_assoc] at h1
  rw [form2_apply]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos k1, abs_of_pos k2]
  have m1 := mul_le_mul_of_nonneg_left h1 k2.le
  have m2 := mul_le_mul_of_nonneg_left (pF_PS_le hg u w) k1.le
  linarith

lemma form2_lower {G : ℝ} {g : Vec3 → Vec3 → ℝ} {κ : ℝ} (hκ : 0 < κ) (hg : GB G g)
    (q : VW halfMaxwellian) :
    (κ ^ 2)⁻¹ * (1 / 2 * ‖q‖ ^ 2 - Ch * ∫ p, unitMaxwellian p.2 * (q : Vec3 × Vec3 → ℝ) p ^ 2 ∂phM) -
      κ⁻¹ * (Cb * G * Cs * ‖q‖ ^ 2) ≤ form2 κ hg q q := by
  have k1 : 0 < κ⁻¹ := inv_pos.mpr hκ
  have k2 : 0 < (κ ^ 2)⁻¹ := by positivity
  have h2 := (abs_le.mp (pF_PS_le hg q q)).2
  rw [← sq] at h2
  rw [form2_apply]
  exact sub_le_sub (mul_le_mul_of_nonneg_left (Ch_spec q) k2.le) (mul_le_mul_of_nonneg_left h2 k1.le)

/-- Action of the projected form on the smooth core. -/
lemma form2_core {G : ℝ} {g : Vec3 → Vec3 → ℝ} (κ : ℝ) (hg : GB G g) (f₁ f₂ : SmoothCore)
    {u w : VW halfMaxwellian}
    (hU : (u : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => (fun x v => f₁.fn (x, v)) p.1 p.2)
    (hV : (w : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => (fun x v => f₂.fn (x, v)) p.1 p.2) :
    form2 κ hg u w = ∫ p : Vec3 × Vec3, halfMaxwellian p.2 *
      ((κ ^ 2)⁻¹ * linBoltzOpXV (fun x v => f₁.fn (x, v)) p.1 p.2 -
        κ⁻¹ * projOrthXV (adjointPerturbXV g (fun x v => f₁.fn (x, v))) p.1 p.2) *
        (fun x v => f₂.fn (x, v)) p.1 p.2 ∂phM := by
  obtain ⟨C, _, h0, _⟩ := core_bounds f₁
  obtain ⟨iL, eL⟩ := lF_phase collW_h (U := fun x v => f₁.fn (x, v)) (V := fun x v => f₂.fn (x, v)) hU hV
  obtain ⟨iB, eB⟩ := pF_projOrth hg (C := C) (U := fun x v => f₁.fn (x, v))
    (V := fun x v => f₂.fn (x, v)) f₁.contDiff.continuous (fun x v => h0 (x, v))
    f₂.contDiff.continuous f₂.compactSupport hU hV
  rw [form2_apply, ← eL, ← eB, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub (iL.const_mul _) (iB.const_mul _)]
  exact integral_congr_ae (ae_of_all _ fun p => by ring)

/-! ### Scalar inequalities for the choice of constants -/

/-- `κ⁻¹ X ≤ c κ⁻²` when `κ X ≤ c`. -/
lemma inv_absorb {κ X c : ℝ} (hκ : 0 < κ) (h : κ * X ≤ c) : κ⁻¹ * X ≤ (κ ^ 2)⁻¹ * c := by
  have e : κ⁻¹ * X = (κ ^ 2)⁻¹ * (κ * X) := by field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- Gårding inequality on `V_M^1` from the `Q`-coercivity. -/
lemma garding_M_real {k k2 b D C x q h a : ℝ} (hk : 0 ≤ k) (hk2 : 0 ≤ k2) (hb : 0 ≤ b) (hD : 0 ≤ D)
    (hx0 : 0 ≤ x)
    (hx : x ≤ q + C * h) (hs : k * (3 * D) ≤ k2 * b)
    (ha : k2 * (b * q ^ 2) - k * (D * (q ^ 2 + q * h)) ≤ a) :
    k2 * b / 4 * x ^ 2 ≤ a + (k * D / 2 + k2 * b * C ^ 2 / 2) * h ^ 2 := by
  have h1 : x ^ 2 ≤ 2 * q ^ 2 + 2 * (C ^ 2 * h ^ 2) := by
    have h2 := pow_le_pow_left₀ hx0 hx 2
    nlinarith [sq_nonneg (q - C * h)]
  have h3 : k * (D * (q ^ 2 + q * h)) ≤ k * D * (3 / 2 * q ^ 2 + 1 / 2 * h ^ 2) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (q - h)]) hD) hk
  have h4 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ k2 * b / 4 by positivity)
  have h5 := mul_le_mul_of_nonneg_right hs (sq_nonneg q)
  linarith

end HardSphereFluctuations.Lemma62.Operators
