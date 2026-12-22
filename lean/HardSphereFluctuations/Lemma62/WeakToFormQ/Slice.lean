-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.MovingTests
public import HardSphereFluctuations.Lemma62.WeakToFormQ.Pairing
import HardSphereFluctuations.Lemma62.H2_Basic
import Mathlib.Tactic

@[expose] public section

/-!
# The terms of the moving weak equation at a fixed time

At a fixed time the four terms of the weak equation with the test `ϖ (1 - P*) k` are the commutator, the
projected collision form and the source pairing of the equation in `H_ϖ`.
-/

namespace HardSphereFluctuations.Lemma62.FunctionSolutions.WeakToFormQAux

open scoped BigOperators ENNReal Topology
open MeasureTheory Set Filter
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Spaces
open HardSphereFluctuations.Lemma62.Operators HardSphereFluctuations.Lemma62.QProjection
open HardSphereFluctuations.Lemma62.EnergySpaces HardSphereFluctuations.Lemma62.CompletedTools

lemma coe_smul_ae {W : Vec3 → ℝ} (hW : Continuous W) (hpos : ∀ v, 0 < W v) (c : ℝ) (u : HW W) :
    ((c • u : HW W) : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => c * (u : Vec3 × Vec3 → ℝ) p := by
  filter_upwards [ae_of_phW hW hpos (Lp.coeFn_smul c u)] with p hp
  rw [hp]; rfl

lemma coe_add_ae {W : Vec3 → ℝ} (hW : Continuous W) (hpos : ∀ v, 0 < W v) (u w : HW W) :
    ((u + w : HW W) : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p =>
      (u : Vec3 × Vec3 → ℝ) p + (w : Vec3 × Vec3 → ℝ) p := by
  filter_upwards [ae_of_phW hW hpos (Lp.coeFn_add u w)] with p hp
  rw [hp]; rfl

/-- Removal of a factor from the function of a class. -/
lemma unscale {W : Vec3 → ℝ} (hW : Continuous W) (hpos : ∀ v, 0 < W v) {c : ℝ} (hc : c ≠ 0)
    {u : HW W} {U : Vec3 × Vec3 → ℝ} (h : (u : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => c * U p) :
    ((c⁻¹ • u : HW W) : Vec3 × Vec3 → ℝ) =ᵐ[phM] U := by
  filter_upwards [coe_smul_ae hW hpos c⁻¹ u, h] with p h1 h2
  rw [h1, h2, inv_mul_cancel_left₀ hc]

/-! ### Integrability of the transport terms -/

lemma abs_coord_le (v : Vec3) (j : Fin 3) : |v j| ≤ 1 + normSq3 v := by
  have h1 := H2.coord_sq_le v j
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (v j + 1), sq_nonneg (v j - 1)]

section transport
variable {F : (ℝ × Vec3) × Vec3 → ℝ} (hF : Good F) (s : ℝ)

include hF in
lemma continuous_dir (e : ℝ × Vec3) :
    Continuous fun p : Vec3 × Vec3 => fderiv ℝ (fun z => F (z, p.2)) (s, p.1) e := by
  have h1 : Continuous fun p : Vec3 × Vec3 => fderiv ℝ F ((s, p.1), p.2) (e, 0) :=
    ((hF.smooth.continuous_fderiv (by simp)).comp (by fun_prop)).clm_apply continuous_const
  refine h1.congr fun p => ?_
  rw [slice_fderiv hF.smooth]
  rfl

include hF in
lemma supp_dir {ρ : ℝ} (hρ : ∀ (s : ℝ) (x v : Vec3), ρ < ‖x‖ → F ((s, x), v) = 0) (x v : Vec3)
    (hx : ρ < ‖x‖) : fderiv ℝ (fun z => F (z, v)) (s, x) = 0 := by
  have h1 : (fun z : ℝ × Vec3 => F (z, v)) =ᶠ[𝓝 (s, x)] fun _ => 0 := by
    have h2 : IsOpen {z : ℝ × Vec3 | ρ < ‖z.2‖} := isOpen_lt continuous_const (by fun_prop)
    filter_upwards [h2.mem_nhds hx] with z hz
    exact hρ z.1 z.2 v hz
  have _ := hF
  rw [h1.fderiv_eq]
  simp

variable {q : Vec3 × Vec3 → ℝ} (hqm : AEStronglyMeasurable q phM)
  (hq : Integrable (fun p : Vec3 × Vec3 => unitMaxwellian p.2 * q p ^ 2) phM)

include hF hqm hq in
/-- The two transport terms of the moving equation can be added. -/
lemma transport_add (κ : ℝ) :
    (∫ p : Vec3 × Vec3, q p * deriv (fun r => F ((r, p.1), p.2)) s ∂phM) +
        κ⁻¹ * (∫ p : Vec3 × Vec3, q p * freeTransport (fun x v => F ((s, x), v)) p.1 p.2 ∂phM) =
      ∫ p : Vec3 × Vec3, q p * (deriv (fun r => F ((r, p.1), p.2)) s +
        κ⁻¹ * freeTransport (fun x v => F ((s, x), v)) p.1 p.2) ∂phM := by
  obtain ⟨ρ, hρ⟩ := hF.supp
  obtain ⟨C, hC⟩ := hF.bounds
  have hC0 : 0 ≤ C := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hC 0 0 0).1) (Real.exp_pos _)
  have i1 : Integrable (fun p : Vec3 × Vec3 => q p * deriv (fun r => F ((r, p.1), p.2)) s) phM := by
    refine integrable_mul_dec hqm hq (g := fun p => deriv (fun r => F ((r, p.1), p.2)) s) (ρ := ρ)
      (C := C) ?_ (fun x v hx => ?_) fun x v => ((hC s x v).2.1).trans (one_le_poly_wexp hC0 v)
    · refine ((continuous_dir hF s (1, 0)).congr fun p => ?_).aestronglyMeasurable
      exact (hF.hasDerivAt_time s p.1 p.2).deriv.symm
    · simp only
      rw [(hF.hasDerivAt_time s x v).deriv, supp_dir hF s hρ x v hx]
      rfl
  have i2 : Integrable (fun p : Vec3 × Vec3 =>
      q p * freeTransport (fun x v => F ((s, x), v)) p.1 p.2) phM := by
    refine integrable_mul_dec hqm hq (g := fun p => freeTransport (fun x v => F ((s, x), v)) p.1 p.2)
      (ρ := ρ) (C := 3 * C) ?_ (fun x v hx => ?_) fun x v => ?_
    · unfold freeTransport
      refine Continuous.aestronglyMeasurable (continuous_finsetSum _ fun j _ => ?_)
      refine ((continuous_apply j).comp continuous_snd).mul
        ((continuous_dir hF s (0, Pi.single j 1)).congr fun p => ?_)
      exact (hF.gradX_eq s j p.1 p.2).symm
    · unfold freeTransport
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [hF.gradX_eq, supp_dir hF s hρ x v hx]
      simp
    · unfold freeTransport
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have h1 : ∀ j ∈ (Finset.univ : Finset (Fin 3)),
          |v j * gradX (fun x v => F ((s, x), v)) j x v| ≤ C * ((1 + normSq3 v) * wexp v) :=
        fun j _ => by
          rw [abs_mul]
          refine (mul_le_mul (abs_coord_le v j) ((hC s x v).2.2 j) (abs_nonneg _)
            (zero_le_one.trans (one_le_nsq v))).trans (le_of_eq ?_)
          unfold wexp; ring
      refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
  rw [← integral_const_mul, ← integral_add i1 (i2.const_mul _)]
  exact integral_congr_ae (ae_of_all _ fun p => by ring)

end transport

/-! ### The collision term -/

lemma cl_sub_PS_coe (k : SmoothCore) : ((cl k - PS (cl k) : Vvarpi) : Vec3 × Vec3 → ℝ) =ᵐ[phM]
    fun p => (fun x v => k.fn (x, v) - psF (fun x v => k.fn (x, v)) x v) p.1 p.2 := by
  filter_upwards [coe_sub_ae continuous_freq_mul_halfMaxwellian freqh_pos (cl k) (PS (cl k)), cl_coe k,
    PS_coe_of (V := fun x v => k.fn (x, v)) (cl_coe k)] with p h1 h2 h3
  rw [h1, h2, h3]

/-- The collision term of the moving equation is the projected form. -/
lemma pair_coll {G κ : ℝ} (hκ : 0 < κ) {g₀ F₀ h : Vec3 → Vec3 → ℝ} (hg : GB G g₀)
    (hF : ∀ x v, F₀ x v = unitMaxwellian v + κ * halfMaxwellian v * g₀ x v) (k : SmoothCore)
    (u : HW unitMaxwellian) (hu : (u : Vec3 × Vec3 → ℝ) =ᵐ[phM] Function.uncurry h) (q : Vvarpi)
    (hq : (q : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => projOrthXV h p.1 p.2) :
    (κ ^ 2)⁻¹ * ∫ p : Vec3 × Vec3, adjointCollision F₀ h p.1 p.2 * stat k p ∂phM =
      -form2 κ hg q (cl k) := by
  have h1 := (collision_pairing (ψ := fun x v => k.fn (x, v) - psF (fun x v => k.fn (x, v)) x v)
    collW_h hg hF u hu q (cl k - PS (cl k)) hq (cl_sub_PS_coe k)).2
  have h2 : ∫ p : Vec3 × Vec3, adjointCollision F₀ h p.1 p.2 * stat k p ∂phM =
      ∫ p : Vec3 × Vec3, halfMaxwellian p.2 * adjointCollision F₀ h p.1 p.2 *
        (fun x v => k.fn (x, v) - psF (fun x v => k.fn (x, v)) x v) p.1 p.2 ∂phM := by
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [stat]
    ring
  have h3 : lF collW_h q (cl k - PS (cl k)) = lF collW_h q (cl k) := by
    rw [map_sub (lF collW_h q), lF_PS, sub_zero]
  rw [h2, h1, h3, form2_apply]
  field_simp
  ring

/-! ### All terms at a fixed time -/

/-- The value of the pairing of `h` with the test. -/
lemma slice_value {δ : ℝ} (hδ : 0 < δ) {h : Vec3 → Vec3 → ℝ} (k : SmoothCore) (y : HM1) (qh : Hvarpi)
    (hy : (c0 continuous_unitMaxwellian y : Vec3 × Vec3 → ℝ) =ᵐ[phM] Function.uncurry h)
    (hqh : (qh : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => Real.sqrt δ * projOrthXV h p.1 p.2) :
    ∫ p : Vec3 × Vec3, h p.1 p.2 * stat k p ∂phM =
      (Real.sqrt δ)⁻¹ * inner ℝ qh (ι0_varpi (cl k)) := by
  have hs : Real.sqrt δ ≠ 0 := (Real.sqrt_pos.mpr hδ).ne'
  rw [pair_inner k (PL niceW_M niceW_M (c0 continuous_unitMaxwellian y)) ((Real.sqrt δ)⁻¹ • qh)
    (PL_coe_of niceW_M niceW_M hy)
    (unscale continuous_halfMaxwellian halfMaxwellian_pos hs (U := fun p => projOrthXV h p.1 p.2) hqh),
    real_inner_smul_left]

/-- A function with parts in `H_M^1` and `Q h ∈ H_ϖ` has a class in `H_ϖ`. -/
lemma exists_class_varpi {δ : ℝ} (hδ : 0 < δ) {h : Vec3 → Vec3 → ℝ} (y : HM1) (qh : Hvarpi)
    (hy : (c0 continuous_unitMaxwellian y : Vec3 × Vec3 → ℝ) =ᵐ[phM] Function.uncurry h)
    (hqh : (qh : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => Real.sqrt δ * projOrthXV h p.1 p.2) :
    ∃ u : Hvarpi, (u : Vec3 × Vec3 → ℝ) =ᵐ[phM] Function.uncurry h := by
  have hs : Real.sqrt δ ≠ 0 := (Real.sqrt_pos.mpr hδ).ne'
  refine ⟨PL niceW_M niceW_h (c0 continuous_unitMaxwellian y) + (Real.sqrt δ)⁻¹ • qh, ?_⟩
  filter_upwards [coe_add_ae continuous_halfMaxwellian halfMaxwellian_pos
      (PL niceW_M niceW_h (c0 continuous_unitMaxwellian y)) ((Real.sqrt δ)⁻¹ • qh),
    PL_coe_of niceW_M niceW_h (U := h) hy,
    unscale continuous_halfMaxwellian halfMaxwellian_pos hs
      (U := fun p => projOrthXV h p.1 p.2) hqh] with p h1 h2 h3
  rw [h1, h2, h3]
  change projInvariants (h p.1) p.2 + (h p.1 p.2 - projInvariants (h p.1) p.2) = h p.1 p.2
  ring

/-- The right side of the moving equation at a fixed time. -/
lemma slice_rhs {G κ δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ) {g₀ F₀ h R₀ : Vec3 → Vec3 → ℝ} (hg : GB G g₀)
    (hF : ∀ x v, F₀ x v = unitMaxwellian v + κ * halfMaxwellian v * g₀ x v) (k : SmoothCore)
    (y : HM1) (qh : Hvarpi) (qd : Vvarpi) (pr : HM1) (qr : VvarpiDual)
    (hy : (c0 continuous_unitMaxwellian y : Vec3 × Vec3 → ℝ) =ᵐ[phM] Function.uncurry h)
    (hqh : (qh : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => Real.sqrt δ * projOrthXV h p.1 p.2)
    (hqd : (qd : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => Real.sqrt δ * projOrthXV h p.1 p.2)
    (hpr : (c0 continuous_unitMaxwellian pr : Vec3 × Vec3 → ℝ) =ᵐ[phM]
      fun p => projInvariantsXV R₀ p.1 p.2)
    (hqr : (qr : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => κ * projOrthXV R₀ p.1 p.2) :
    (∫ p : Vec3 × Vec3, h p.1 p.2 * (κ⁻¹ * (halfMaxwellian p.2 *
          ∑ i : Fin 5, mV' k i 0 p * hb i p.2)) ∂phM) -
        (κ ^ 2)⁻¹ * (∫ p : Vec3 × Vec3, adjointCollision F₀ h p.1 p.2 * stat k p ∂phM) -
        ∫ p : Vec3 × Vec3, R₀ p.1 p.2 * stat k p ∂phM =
      (Real.sqrt δ)⁻¹ * form2 κ hg qd (cl k) -
        (κ⁻¹ * inner ℝ (commL y) (ι0_varpi (cl k)) + κ⁻¹ * dualPairVvarpi qr (cl k)) := by
  have hs : Real.sqrt δ ≠ 0 := (Real.sqrt_pos.mpr hδ).ne'
  obtain ⟨u, hu⟩ := exists_class_varpi hδ y qh hy hqh
  have t1 : ∫ p : Vec3 × Vec3, h p.1 p.2 * (κ⁻¹ * (halfMaxwellian p.2 *
      ∑ i : Fin 5, mV' k i 0 p * hb i p.2)) ∂phM = κ⁻¹ * -inner ℝ (commL y) (ι0_varpi (cl k)) := by
    rw [← pair_comm k y u hy hu, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun p => by ring)
  have t2 := pair_coll hκ hg hF k (c0 continuous_unitMaxwellian y) hy ((Real.sqrt δ)⁻¹ • qd)
    (unscale continuous_freq_mul_halfMaxwellian freqh_pos hs (U := fun p => projOrthXV h p.1 p.2) hqd)
  have t3 := pair_dual k (c0 continuous_unitMaxwellian pr) (κ⁻¹ • qr) hpr
    (unscale continuous_halfMaxwellian_div_freq
      (fun v => div_pos (halfMaxwellian_pos v) (collisionFreq_pos v)) hκ.ne'
      (U := fun p => projOrthXV R₀ p.1 p.2) hqr)
  have t4 : form2 κ hg ((Real.sqrt δ)⁻¹ • qd) (cl k) = (Real.sqrt δ)⁻¹ * form2 κ hg qd (cl k) := by
    rw [(form2 κ hg).map_smul]; rfl
  have t5 : dualPairVvarpi (κ⁻¹ • qr) (cl k) = κ⁻¹ * dualPairVvarpi qr (cl k) := by
    rw [dualPairVvarpi.map_smul]; rfl
  rw [t1, t2, t3, t4, t5]
  ring

end HardSphereFluctuations.Lemma62.FunctionSolutions.WeakToFormQAux
