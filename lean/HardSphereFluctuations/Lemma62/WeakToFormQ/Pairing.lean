-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.WeakToFormQ.MovingTest
public import HardSphereFluctuations.Lemma62.AdjointCompletedTools
import HardSphereFluctuations.Lemma62.H2_Basic
import HardSphereFluctuations.Lemma62.H2_Proj
import Mathlib.Tactic

@[expose] public section

/-!
# Pairings with the test `ϖ (1 - P*) k`

The test `ϖ (1 - P*) k` is orthogonal in `v` to the collision invariants, so its pairing with a function
`H` sees only `Q H` and equals `∫ ϖ (Q H) k`. For the derivative along the free flight the pairing with
`h` is the transport commutator.
-/

namespace HardSphereFluctuations.Lemma62.FunctionSolutions.WeakToFormQAux

open scoped BigOperators ENNReal Topology
open MeasureTheory Set Filter
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Spaces
open HardSphereFluctuations.Lemma62.Operators HardSphereFluctuations.Lemma62.QProjection
open HardSphereFluctuations.Lemma62.EnergySpaces HardSphereFluctuations.Lemma62.CompletedTools

/-! ### Integrability against decaying functions -/

lemma wexp_sq_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ v, wexp v ^ 2 ≤
    C * Real.exp (-(1 / 6 * normSq3 v)) * unitMaxwellian v := by
  have h0 : 0 < (2 * Real.pi) ^ (-(3 : ℝ) / 2) := by positivity
  refine ⟨((2 * Real.pi) ^ (-(3 : ℝ) / 2))⁻¹, (inv_pos.mpr h0).le, fun v => le_of_eq ?_⟩
  unfold wexp unitMaxwellian
  rw [← Real.exp_nat_mul]
  have e : Real.exp (((2 : ℕ) : ℝ) * (-(normSq3 v) / 3)) =
      Real.exp (-(1 / 6 * normSq3 v)) * Real.exp (-(normSq3 v) / 2) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  rw [e]
  field_simp

/-- A function in `L²(M dx dv)` is integrable against functions with bounded support in `x` and the
decay `(1 + |v|²) e^{-|v|²/3}`. -/
lemma integrable_mul_dec {q g : Vec3 × Vec3 → ℝ} (hqm : AEStronglyMeasurable q phM)
    (hq : Integrable (fun p : Vec3 × Vec3 => unitMaxwellian p.2 * q p ^ 2) phM)
    (hgm : AEStronglyMeasurable g phM) {ρ C : ℝ} (hs : ∀ x v, ρ < ‖x‖ → g (x, v) = 0)
    (hb : ∀ x v, |g (x, v)| ≤ C * ((1 + normSq3 v) * wexp v)) :
    Integrable (fun p => q p * g p) phM := by
  obtain ⟨D, hD, hw⟩ := wexp_sq_le
  have hx : Integrable ((Metric.closedBall (0 : Vec3) ρ).indicator fun _ => (1 : ℝ)) volume :=
    (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).mpr
      (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
  have hv := (H2.integrable_poly_exp 2 (show (0 : ℝ) < 1 / 6 by norm_num)).const_mul (C ^ 2 * D)
  refine (hq.add (hx.mul_prod hv)).mono' (hqm.mul hgm) (ae_of_all _ fun p => ?_)
  obtain ⟨x, v⟩ := p
  have hM := unitMaxwellian_pos v
  have hR : 0 ≤ C ^ 2 * D * ((1 + normSq3 v) ^ 2 * Real.exp (-(1 / 6 * normSq3 v))) := by positivity
  rw [Real.norm_eq_abs, Pi.add_apply]
  simp only
  by_cases h : ρ < ‖x‖
  · rw [hs x v h, mul_zero, abs_zero]
    exact add_nonneg (mul_nonneg hM.le (sq_nonneg _))
      (mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _) hR)
  · rw [indicator_of_mem (mem_closedBall_zero_iff.mpr (not_lt.mp h)), one_mul]
    set E := C ^ 2 * D * ((1 + normSq3 v) ^ 2 * Real.exp (-(1 / 6 * normSq3 v))) with hE
    have h1 : g (x, v) ^ 2 ≤ E * unitMaxwellian v := by
      rw [← sq_abs]
      refine (pow_le_pow_left₀ (abs_nonneg _) (hb x v) 2).trans ?_
      calc (C * ((1 + normSq3 v) * wexp v)) ^ 2 = C ^ 2 * (1 + normSq3 v) ^ 2 * wexp v ^ 2 := by ring
        _ ≤ C ^ 2 * (1 + normSq3 v) ^ 2 *
            (D * Real.exp (-(1 / 6 * normSq3 v)) * unitMaxwellian v) :=
            mul_le_mul_of_nonneg_left (hw v) (by positivity)
        _ = _ := by rw [hE]; ring
    -- `|q g| ≤ M q² + g² / M`
    refine abs_le_of_sq_le_sq ?_ (add_nonneg (mul_nonneg hM.le (sq_nonneg _)) hR)
    have h2 : (q (x, v) * g (x, v)) ^ 2 ≤ (unitMaxwellian v * q (x, v) ^ 2) * E := by
      calc (q (x, v) * g (x, v)) ^ 2 = q (x, v) ^ 2 * g (x, v) ^ 2 := by ring
        _ ≤ q (x, v) ^ 2 * (E * unitMaxwellian v) := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
        _ = _ := by ring
    have h3 : 0 ≤ unitMaxwellian v * q (x, v) ^ 2 := mul_nonneg hM.le (sq_nonneg _)
    nlinarith [mul_nonneg h3 hR, sq_nonneg (unitMaxwellian v * q (x, v) ^ 2), sq_nonneg E]

/-- The weight `ϖ / λ` controls `M`. -/
lemma M_le_dual : ∃ C : ℝ, 0 ≤ C ∧ ∀ v, unitMaxwellian v ≤ C * (halfMaxwellian v / collisionFreq v) := by
  obtain ⟨c₁, c₂, -, h2, hF⟩ := H2.freq_bounds
  obtain ⟨C, hC, h1⟩ := H2.one_add_pow_le_exp 1 (show (0 : ℝ) < 1 / 4 by norm_num)
  refine ⟨c₂ * C, by positivity, fun v => ?_⟩
  have hh := halfMaxwellian_pos v
  have hl := collisionFreq_pos v
  have h0 := normSq3_nonneg v
  have h3 := h1 _ h0
  rw [pow_one] at h3
  have h4 : halfMaxwellian v * Real.exp (1 / 4 * normSq3 v) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right (H2.hM_le_exp v) (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [← Real.exp_add]; simp
  rw [mul_div_assoc', le_div_iff₀ hl, ← halfMaxwellian_sq]
  calc halfMaxwellian v ^ 2 * collisionFreq v
      ≤ halfMaxwellian v ^ 2 * (c₂ * (C * Real.exp (1 / 4 * normSq3 v))) :=
        mul_le_mul_of_nonneg_left ((hF v).2.trans (mul_le_mul_of_nonneg_left h3 h2.le)) (sq_nonneg _)
    _ = c₂ * C * halfMaxwellian v * (halfMaxwellian v * Real.exp (1 / 4 * normSq3 v)) := by ring
    _ ≤ c₂ * C * halfMaxwellian v * 1 := mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := mul_one _

lemma sq_of_dual (q : VvarpiDual) :
    Integrable (fun p : Vec3 × Vec3 => unitMaxwellian p.2 * (q : Vec3 × Vec3 → ℝ) p ^ 2) phM := by
  obtain ⟨C, hC, h⟩ := M_le_dual
  have hq := integrable_sq_rep continuous_halfMaxwellian_div_freq
    (fun v => div_pos (halfMaxwellian_pos v) (collisionFreq_pos v)) q
  refine (hq.const_mul C).mono' ((measurable_weight continuous_unitMaxwellian).mul
    ((measurable_rep q).pow_const 2)).aestronglyMeasurable (ae_of_all _ fun p => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (unitMaxwellian_pos _).le (sq_nonneg _)), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h p.2) (sq_nonneg _)

/-! ### Orthogonality in the velocity -/

/-- The moments of `Q f` vanish for every function `f`. -/
lemma cf_projOrth (f : Vec3 → ℝ) (i : Fin 5) : cf (projOrth f) i = 0 := by
  by_cases h : Integrable (fun u => f u * (invBasis i u * unitMaxwellian u)) volume
  · exact cf_orth h
  · refine integral_undef fun h' => h ((h'.add (integrable_proj_mul f i)).congr
      (ae_of_all _ fun u => ?_))
    simp only [Pi.add_apply, projOrth]
    ring

variable (k : SmoothCore)

/-- The function `ϖ (1 - P*) k`. -/
noncomputable def stat (p : Vec3 × Vec3) : ℝ :=
  halfMaxwellian p.2 * (k.fn p - psF (fun x v => k.fn (x, v)) p.1 p.2)

lemma stat_eq (p : Vec3 × Vec3) : stat k p = halfMaxwellian p.2 * k.fn p -
    ∑ i : Fin 5, fcoef (hb i) k.fn p.1 * (halfMaxwellian p.2 * hb i p.2) := by
  unfold stat psF
  rw [mul_sub, Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  change _ * (fcoef (hb i) k.fn p.1 * hb i p.2) = _
  ring

lemma fcoef_core_bound (i : Fin 5) : ∃ ρ C : ℝ, (∀ x, ρ < ‖x‖ → fcoef (hb i) k.fn x = 0) ∧
    ∀ x, |fcoef (hb i) k.fn x| ≤ C := by
  obtain ⟨R, _, hz⟩ := core_radius k
  obtain ⟨C, hC, h0, _⟩ := core_bounds k
  refine ⟨R, ∫ u, C * |hb i u|, fun x hx => ?_, fun x => ?_⟩
  · unfold fcoef
    simp [fun u => (hz x u (Or.inl hx)).1]
  · rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((integrable_hb i).abs.const_mul C) (ae_of_all _ fun u => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (h0 _) (abs_nonneg _)

lemma one_le_poly_wexp {C : ℝ} (hC : 0 ≤ C) (v : Vec3) : C * wexp v ≤ C * ((1 + normSq3 v) * wexp v) :=
  mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (wexp_pos v).le (one_le_nsq v)) hC

section pieces
variable {q : Vec3 × Vec3 → ℝ} (hqm : AEStronglyMeasurable q phM)
  (hq : Integrable (fun p : Vec3 × Vec3 => unitMaxwellian p.2 * q p ^ 2) phM)

include hqm hq in
lemma integrable_piece (i : Fin 5) : Integrable (fun p : Vec3 × Vec3 =>
    q p * (fcoef (hb i) k.fn p.1 * (halfMaxwellian p.2 * hb i p.2))) phM := by
  obtain ⟨ρ, C, h0, hC⟩ := fcoef_core_bound k i
  obtain ⟨D, hD⟩ := profile_bound i
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hD0 : 0 ≤ D := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hD 0)) (wexp_pos 0)
  refine integrable_mul_dec hqm hq (g := fun p => fcoef (hb i) k.fn p.1 *
    (halfMaxwellian p.2 * hb i p.2)) (ρ := ρ) (C := C * D) ?_ (fun x v hx => ?_) fun x v => ?_
  · exact (((measurable_fcoef (continuous_hb i).measurable k.contDiff.continuous.measurable).comp
      measurable_fst).mul ((continuous_halfMaxwellian.mul (continuous_hb i)).measurable.comp
      measurable_snd)).aestronglyMeasurable
  · simp only [h0 x hx, zero_mul]
  · refine le_trans ?_ (one_le_poly_wexp (mul_nonneg hC0 hD0) v)
    rw [abs_mul, mul_assoc]
    exact mul_le_mul (hC x) (hD v) (abs_nonneg _) hC0

include hqm hq in
lemma integrable_main : Integrable (fun p : Vec3 × Vec3 => q p * (halfMaxwellian p.2 * k.fn p)) phM := by
  obtain ⟨R, _, hz⟩ := core_radius k
  have hc : Continuous fun p : Vec3 × Vec3 => (wexp p.2)⁻¹ * (halfMaxwellian p.2 * k.fn p) :=
    ((continuous_wexp.comp continuous_snd).inv₀ fun p => (wexp_pos _).ne').mul
      ((continuous_halfMaxwellian.comp continuous_snd).mul k.contDiff.continuous)
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support (k.compactSupport.mul_left.mul_left)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine integrable_mul_dec hqm hq (g := fun p => halfMaxwellian p.2 * k.fn p) (ρ := R) (C := C)
    ((continuous_halfMaxwellian.comp continuous_snd).mul k.contDiff.continuous).aestronglyMeasurable
    (fun x v hx => ?_) fun x v => ?_
  · simp only [(hz x v (Or.inl hx)).1, mul_zero]
  · refine le_trans ?_ (one_le_poly_wexp hC0 v)
    have h2 := hC (x, v)
    rw [norm_mul, norm_inv, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (wexp_pos v),
      inv_mul_eq_div, div_le_iff₀ (wexp_pos v)] at h2
    exact h2

include hqm hq in
lemma integrable_stat : Integrable (fun p : Vec3 × Vec3 => q p * stat k p) phM := by
  refine ((integrable_main k hqm hq).sub (integrable_finsetSum Finset.univ fun i _ =>
    integrable_piece k hqm hq i)).congr (ae_of_all _ fun p => ?_)
  simp only [Pi.sub_apply]
  rw [stat_eq, mul_sub, Finset.mul_sum]

end pieces

/-- `ϖ (1 - P*) k` is orthogonal in `v` to the collision invariants. -/
lemma stat_orth (l : Fin 5) (x : Vec3) :
    Integrable (fun v => invBasis l v * stat k (x, v)) volume ∧
      ∫ v, invBasis l v * stat k (x, v) = 0 := by
  have i1 : Integrable (fun v => k.fn (x, v) * hb l v) volume := by
    obtain ⟨C, _, h0, _⟩ := core_bounds k
    refine ((integrable_hb l).norm.const_mul C).mono' (((k.contDiff.continuous.comp
      (Continuous.prodMk_right x)).mul (continuous_hb l)).aestronglyMeasurable) (ae_of_all _ fun v => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (h0 _) (norm_nonneg _)
  have i2 : ∀ i : Fin 5, Integrable (fun v => fcoef (hb i) k.fn x *
      (invBasis l v * (invBasis i v * unitMaxwellian v))) volume := fun i =>
    (integrable_basis_mul l i).const_mul _
  have e : ∀ v, invBasis l v * stat k (x, v) = k.fn (x, v) * hb l v -
      ∑ i : Fin 5, fcoef (hb i) k.fn x * (invBasis l v * (invBasis i v * unitMaxwellian v)) := fun v => by
    rw [stat_eq, mul_sub, Finset.mul_sum]
    refine congrArg₂ (· - ·) (by unfold hb; ring) (Finset.sum_congr rfl fun i _ => ?_)
    unfold hb
    rw [← halfMaxwellian_sq]; ring
  simp only [e]
  refine ⟨i1.sub (integrable_finsetSum _ fun i _ => i2 i), ?_⟩
  rw [integral_sub i1 (integrable_finsetSum _ fun i _ => i2 i), integral_finsetSum _ fun i _ => i2 i]
  simp only [integral_const_mul, invBasis_ortho]
  simp [fcoef]

/-- The pairing with `ϖ (1 - P*) k` sees only `Q H`. -/
lemma pair_stat {H : Vec3 → Vec3 → ℝ} {p' q : Vec3 × Vec3 → ℝ} (hpm : AEStronglyMeasurable p' phM)
    (hpI : Integrable (fun p : Vec3 × Vec3 => unitMaxwellian p.2 * p' p ^ 2) phM)
    (hqm : AEStronglyMeasurable q phM)
    (hqI : Integrable (fun p : Vec3 × Vec3 => unitMaxwellian p.2 * q p ^ 2) phM)
    (hp : p' =ᵐ[phM] fun p => projInvariantsXV H p.1 p.2)
    (hq : q =ᵐ[phM] fun p => projOrthXV H p.1 p.2) :
    ∫ p : Vec3 × Vec3, H p.1 p.2 * stat k p ∂phM =
      ∫ p : Vec3 × Vec3, halfMaxwellian p.2 * (q p * k.fn p) ∂phM := by
  have iP : Integrable (fun p : Vec3 × Vec3 => projInvariantsXV H p.1 p.2 * stat k p) phM :=
    (integrable_stat k hpm hpI).congr (hp.mono fun p h => congrArg (· * stat k p) h)
  have i0 : Integrable (fun p : Vec3 × Vec3 => projOrthXV H p.1 p.2 * (halfMaxwellian p.2 * k.fn p)) phM :=
    (integrable_main k hqm hqI).congr (hq.mono fun p h => congrArg (· * _) h)
  have ii : ∀ i : Fin 5, Integrable (fun p : Vec3 × Vec3 => projOrthXV H p.1 p.2 *
      (fcoef (hb i) k.fn p.1 * (halfMaxwellian p.2 * hb i p.2))) phM := fun i =>
    (integrable_piece k hqm hqI i).congr (hq.mono fun p h => congrArg (· * _) h)
  -- the part with `P H`
  have zP : ∫ p : Vec3 × Vec3, projInvariantsXV H p.1 p.2 * stat k p ∂phM = 0 := by
    rw [integral_prod _ iP]
    refine integral_eq_zero_of_ae (ae_of_all _ fun x => ?_)
    have e : ∀ v, projInvariantsXV H x v * stat k (x, v) =
        ∑ l : Fin 5, cf (H x) l * (invBasis l v * stat k (x, v)) := fun v => by
      change projInvariants (H x) v * _ = _
      rw [proj_eq_comb, Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => mul_assoc _ _ _
    simp only [e]
    rw [integral_finsetSum _ fun l _ => (stat_orth k l x).1.const_mul _]
    simp only [integral_const_mul, (stat_orth k _ x).2, mul_zero, Finset.sum_const_zero, Pi.zero_apply]
  -- the moments of `Q H`
  have zQ : ∀ i : Fin 5, ∫ p : Vec3 × Vec3, projOrthXV H p.1 p.2 *
      (fcoef (hb i) k.fn p.1 * (halfMaxwellian p.2 * hb i p.2)) ∂phM = 0 := fun i => by
    rw [integral_prod _ (ii i)]
    refine integral_eq_zero_of_ae (ae_of_all _ fun x => ?_)
    have e : ∀ v, projOrthXV H x v * (fcoef (hb i) k.fn x * (halfMaxwellian v * hb i v)) =
        fcoef (hb i) k.fn x * (projOrth (H x) v * (invBasis i v * unitMaxwellian v)) := fun v => by
      unfold hb projOrthXV
      rw [← halfMaxwellian_sq]; ring
    simp only [e]
    rw [integral_const_mul]
    exact mul_eq_zero_of_right _ (cf_projOrth (H x) i)
  have e : ∀ p : Vec3 × Vec3, H p.1 p.2 * stat k p = projInvariantsXV H p.1 p.2 * stat k p +
      (projOrthXV H p.1 p.2 * (halfMaxwellian p.2 * k.fn p) - ∑ i : Fin 5, projOrthXV H p.1 p.2 *
        (fcoef (hb i) k.fn p.1 * (halfMaxwellian p.2 * hb i p.2))) := fun p => by
    rw [← Finset.mul_sum, ← mul_sub, ← stat_eq, ← add_mul]
    congr 1
    unfold projOrthXV projInvariantsXV projOrth
    ring
  have iS : Integrable (fun p : Vec3 × Vec3 => ∑ i : Fin 5, projOrthXV H p.1 p.2 *
      (fcoef (hb i) k.fn p.1 * (halfMaxwellian p.2 * hb i p.2))) phM :=
    integrable_finsetSum _ fun i _ => ii i
  have iQ : Integrable (fun p : Vec3 × Vec3 => projOrthXV H p.1 p.2 * (halfMaxwellian p.2 * k.fn p) -
      ∑ i : Fin 5, projOrthXV H p.1 p.2 *
        (fcoef (hb i) k.fn p.1 * (halfMaxwellian p.2 * hb i p.2))) phM := i0.sub iS
  simp only [e]
  rw [integral_add iP iQ, zP, zero_add, integral_sub i0 iS, integral_finsetSum _ fun i _ => ii i,
    Finset.sum_congr rfl fun i _ => zQ i, Finset.sum_const_zero, sub_zero]
  refine integral_congr_ae (hq.mono fun p h => ?_)
  simp only [h]
  ring

/-! ### Pairings in the weighted spaces -/

/-- The class of `k` in `V_ϖ`. -/
noncomputable def cl : Vvarpi :=
  c0 continuous_freq_mul_halfMaxwellian (sE _ continuous_freq_mul_halfMaxwellian k)

lemma cl_coe : (cl k : Vec3 × Vec3 → ℝ) =ᵐ[phM] k.fn :=
  c0_sE continuous_freq_mul_halfMaxwellian freqh_pos k

lemma cl_shift (c : ℝ) : cl (coreShift c k) = shL continuous_freq_mul_halfMaxwellian c (cl k) := by
  unfold cl
  rw [← sh1L_sE, c0_sh]

lemma dualPair_integral (q : VvarpiDual) (w : Vvarpi) : dualPairVvarpi q w =
    ∫ p : Vec3 × Vec3, halfMaxwellian p.2 *
      ((q : Vec3 × Vec3 → ℝ) p * (w : Vec3 × Vec3 → ℝ) p) ∂phM := by
  have hW := continuous_halfMaxwellian
  have hp := halfMaxwellian_pos
  unfold dualPairVvarpi
  rw [dualPairHW_apply, inner_HW hW hp]
  refine integral_congr_ae ?_
  filter_upwards [mulInvSqrtFreq_coe _ hW hp q, mulSqrtFreq_coe _ hW hp w] with p h1 h2
  have hsq : Real.sqrt (collisionFreq p.2) ≠ 0 := (Real.sqrt_pos.mpr (collisionFreq_pos p.2)).ne'
  rw [h1, h2]
  field_simp

/-- The pairing of a function with parts `P H ∈ H_M` and `Q H ∈ V_ϖ'`. -/
lemma pair_dual {H : Vec3 → Vec3 → ℝ} (p' : HW unitMaxwellian) (q : VvarpiDual)
    (hp : (p' : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => projInvariantsXV H p.1 p.2)
    (hq : (q : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => projOrthXV H p.1 p.2) :
    ∫ p : Vec3 × Vec3, H p.1 p.2 * stat k p ∂phM = dualPairVvarpi q (cl k) := by
  rw [pair_stat k (measurable_rep p').aestronglyMeasurable
    (integrable_sq_rep continuous_unitMaxwellian unitMaxwellian_pos p')
    (measurable_rep q).aestronglyMeasurable (sq_of_dual q) hp hq, dualPair_integral]
  refine integral_congr_ae ((cl_coe k).mono fun p h => ?_)
  simp only [h]

/-- The same pairing when `Q H ∈ H_ϖ`. -/
lemma pair_inner {H : Vec3 → Vec3 → ℝ} (p' : HW unitMaxwellian) (q : Hvarpi)
    (hp : (p' : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => projInvariantsXV H p.1 p.2)
    (hq : (q : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => projOrthXV H p.1 p.2) :
    ∫ p : Vec3 × Vec3, H p.1 p.2 * stat k p ∂phM = inner ℝ q (ι0_varpi (cl k)) := by
  have hqI : Integrable (fun p : Vec3 × Vec3 => unitMaxwellian p.2 * (q : Vec3 × Vec3 → ℝ) p ^ 2) phM := by
    refine (integrable_sq_rep continuous_halfMaxwellian halfMaxwellian_pos q).mono'
      ((measurable_weight continuous_unitMaxwellian).mul
        ((measurable_rep q).pow_const 2)).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (unitMaxwellian_pos _).le (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (unitMaxwellian_le_halfMaxwellian _) (sq_nonneg _)
  rw [pair_stat k (measurable_rep p').aestronglyMeasurable
    (integrable_sq_rep continuous_unitMaxwellian unitMaxwellian_pos p')
    (measurable_rep q).aestronglyMeasurable hqI hp hq,
    inner_HW continuous_halfMaxwellian halfMaxwellian_pos]
  refine integral_congr_ae (((ι0_coe _).trans (cl_coe k)).mono fun p h => ?_)
  simp only [h]

/-! ### The commutator -/

/-- The transport commutator, moved from the test to a function with a gradient in `L²(M)`. -/
lemma comm_term_HM (y : HM1) (u : Hvarpi)
    (hu : (c0 continuous_unitMaxwellian y : Vec3 × Vec3 → ℝ) =ᵐ[phM] u) :
    ∑ j : Fin 3, inner ℝ u (ι0_varpi (DS j
      (cG continuous_freq_mul_halfMaxwellian j (sE _ continuous_freq_mul_halfMaxwellian k)))) =
    -inner ℝ (commL y) (ι0_varpi (cl k)) := by
  rw [commL_apply, sum_inner, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← adj_comm j (c0 continuous_unitMaxwellian y) u hu]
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
  unfold cl
  rw [real_inner_comm, real_inner_comm (ι0_varpi _) (vPL niceW_M niceW_h j (compG unitMaxwellian j y.1) -
    PvL niceW_M niceW_h j (compG unitMaxwellian j y.1)), inner_sub_right, inner_sub_right,
    e1, e1, e2, e2, inner_sum, inner_sum, inner_sum, inner_sum, Finset.sum_congr rfl fun i _ => k1 i,
    Finset.sum_congr rfl fun i _ => k2 i]
  simp only [Finset.sum_neg_distrib, cG_apply]
  ring

lemma pt_zero (p : Vec3 × Vec3) (u : Vec3) : pt 0 p u = p.1 := by
  unfold pt; simp

/-- The commutator of `P*` with the transport on the smooth core, as a function. -/
lemma sum_DS_coe : ((∑ j : Fin 3, DS j (cG continuous_freq_mul_halfMaxwellian j
      (sE _ continuous_freq_mul_halfMaxwellian k)) : Vvarpi) : Vec3 × Vec3 → ℝ) =ᵐ[phM]
    fun p => ∑ i : Fin 5, mV' k i 0 p * hb i p.2 := by
  have hcV := continuous_freq_mul_halfMaxwellian
  have h1 : ∀ᵐ p ∂phM, ∀ (j : Fin 3) (i : Fin 5),
      ((rankL (rankOne_Sv j i) (cG hcV j (sE _ hcV k)) -
        rankL (rankOne_vS j i) (cG hcV j (sE _ hcV k)) : Vvarpi) : Vec3 × Vec3 → ℝ) p =
      (∫ u, gradX (fun x v => k.fn (x, v)) j p.1 u * (halfMaxwellian u * (u j * invBasis i u))) *
        (halfMaxwellian p.2 * invBasis i p.2) -
      (∫ u, gradX (fun x v => k.fn (x, v)) j p.1 u * (halfMaxwellian u * invBasis i u)) *
        (halfMaxwellian p.2 * (p.2 j * invBasis i p.2)) := by
    refine ae_all_iff.mpr fun j => ae_all_iff.mpr fun i => ?_
    filter_upwards [coe_sub_ae hcV freqh_pos (rankL (rankOne_Sv j i) (cG hcV j (sE _ hcV k)))
        (rankL (rankOne_vS j i) (cG hcV j (sE _ hcV k))),
      rankL_coe_of (rankOne_Sv j i) (cG_sE hcV freqh_pos k j),
      rankL_coe_of (rankOne_vS j i) (cG_sE hcV freqh_pos k j)] with p e1 e2 e3
    rw [e1, e2, e3]
    rfl
  have h2 : ∀ᵐ p ∂phM, ∀ j : Fin 3, (DS j (cG hcV j (sE _ hcV k)) : Vec3 × Vec3 → ℝ) p =
      ∑ i : Fin 5, ((rankL (rankOne_Sv j i) (cG hcV j (sE _ hcV k)) -
        rankL (rankOne_vS j i) (cG hcV j (sE _ hcV k)) : Vvarpi) : Vec3 × Vec3 → ℝ) p := by
    refine ae_all_iff.mpr fun j => ?_
    rw [DS_apply]
    exact coe_sum_ae hcV freqh_pos Finset.univ _
  filter_upwards [coe_sum_ae hcV freqh_pos Finset.univ
    (fun j : Fin 3 => DS j (cG hcV j (sE _ hcV k))), h1, h2] with p e1 e2 e3
  rw [e1, Finset.sum_congr rfl fun j _ => e3 j, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mV'_eq]
  simp only [pt_zero]
  exact Finset.sum_congr rfl fun j _ => e2 j i

/-- The pairing of `h` with the commutator of the test. -/
lemma pair_comm {h : Vec3 → Vec3 → ℝ} (y : HM1) (u : Hvarpi)
    (hy : (c0 continuous_unitMaxwellian y : Vec3 × Vec3 → ℝ) =ᵐ[phM] Function.uncurry h)
    (hu : (u : Vec3 × Vec3 → ℝ) =ᵐ[phM] Function.uncurry h) :
    ∫ p : Vec3 × Vec3, h p.1 p.2 * (halfMaxwellian p.2 *
      ∑ i : Fin 5, mV' k i 0 p * hb i p.2) ∂phM = -inner ℝ (commL y) (ι0_varpi (cl k)) := by
  rw [← comm_term_HM k y u (hy.trans hu.symm), ← inner_sum, ← map_sum,
    inner_HW continuous_halfMaxwellian halfMaxwellian_pos]
  refine integral_congr_ae ?_
  filter_upwards [hu, (ι0_coe _).trans (sum_DS_coe k)] with p h1 h2
  rw [h1, h2]
  change h p.1 p.2 * _ = _ * (h p.1 p.2 * _)
  ring

end HardSphereFluctuations.Lemma62.FunctionSolutions.WeakToFormQAux
