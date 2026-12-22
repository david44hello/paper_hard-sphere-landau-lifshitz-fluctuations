-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.CoreSpaces
public import HardSphereFluctuations.Defs.AnalysisCore
public import HardSphereFluctuations.Proofs.CarlemanAndSpeed
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace HardSphereFluctuations.Proofs

open scoped BigOperators ENNReal Classical
open MeasureTheory Set Filter Topology Real

/-! ### Schur's test and the Hilbert-Schmidt bound on `L²(ℝ³)` -/

/-- Weighted Cauchy–Schwarz on `(ℝ³, dv)`: if `0 ≤ w`, `w`, `w * g²`, and `w * |g|` are integrable,
then `(∫ w * g)² ≤ (∫ w) * (∫ w * g²)`. -/
private lemma sq_integral_weighted_le
    (w g : Vec3 → ℝ)
    (hw_nn : ∀ x, 0 ≤ w x)
    (hw : Integrable w volume)
    (hwg : Integrable (fun x => w x * g x) volume)
    (hwg2 : Integrable (fun x => w x * (g x) ^ 2) volume) :
    (∫ x, w x * g x) ^ 2 ≤ (∫ x, w x) * (∫ x, w x * (g x) ^ 2) := by
  set a : ℝ := ∫ x, w x
  set b : ℝ := ∫ x, w x * (g x) ^ 2
  set c : ℝ := ∫ x, w x * g x
  have ha : 0 ≤ a := integral_nonneg hw_nn
  have hb : 0 ≤ b := integral_nonneg fun x => mul_nonneg (hw_nn x) (sq_nonneg _)
  have hquad : ∀ t : ℝ, 0 ≤ a * t ^ 2 + 2 * c * t + b := by
    intro t
    have hnn : 0 ≤ ∫ x, w x * (t + g x) ^ 2 :=
      integral_nonneg fun x => mul_nonneg (hw_nn x) (sq_nonneg _)
    have hexp : (fun x => w x * (t + g x) ^ 2) =
        fun x => (t ^ 2 * w x + (2 * t) * (w x * g x)) + w x * (g x) ^ 2 := by
      funext x; ring
    have h12 : Integrable (fun x => t ^ 2 * w x + (2 * t) * (w x * g x)) volume :=
      (hw.const_mul (t ^ 2)).add (hwg.const_mul (2 * t))
    rw [hexp, integral_add h12 hwg2,
      integral_add (hw.const_mul (t ^ 2)) (hwg.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at hnn
    linarith
  by_cases ha0 : a = 0
  · have hc0 : c = 0 := by
      by_contra hcne
      have h1 := hquad (-(b + 1) / (2 * c))
      rw [ha0, zero_mul, zero_add] at h1
      have h2 : 2 * c * (-(b + 1) / (2 * c)) = -(b + 1) := by field_simp [hcne]
      linarith
    rw [hc0, ha0]; norm_num
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have h1 := hquad (-c / a)
    have h2 : a * (-c / a) ^ 2 + 2 * c * (-c / a) + b = b - c ^ 2 / a := by
      field_simp [ha_pos.ne']; ring
    have h3 : c ^ 2 / a ≤ b := by linarith
    exact (div_le_iff₀ ha_pos).mp h3 |>.trans_eq (mul_comm b a)

/-- Helper: `eLpNorm f 2 volume` squared equals `∫⁻ x, ENNReal.ofReal ((f x)²)` for `f : Vec3 → ℝ`. -/
private lemma lintegral_ofReal_sq_eq_eLpNorm_sq (f : Vec3 → ℝ) (hf : AEStronglyMeasurable f volume) :
    (∫⁻ x : Vec3, ENNReal.ofReal ((f x) ^ 2)) = (eLpNorm f 2 (volume : Measure Vec3)) ^ 2 := by
  rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hf]
  simp only [ENNReal.toReal_ofNat]
  unfold eLpNorm'
  simp only [one_div]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num
  refine lintegral_congr fun x => ?_
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

/-- Helper: `‖f‖ ^ 2 = ∫ x, (f x) ^ 2` for `f : L2Vec3`. -/
private lemma L2Vec3_norm_sq_eq_integral (f : L2Vec3) :
    ‖f‖ ^ 2 = ∫ x : Vec3, (f x) ^ 2 := by
  have hf2 : MemLp f 2 (volume : Measure Vec3) := Lp.memLp f
  have hInt : Integrable (fun x : Vec3 => (f x) ^ 2) volume := by
    have h := hf2.integrable_sq
    simpa [Real.norm_eq_abs, sq_abs] using h
  have h1 : (∫⁻ x : Vec3, ENNReal.ofReal ((f x) ^ 2)) = ENNReal.ofReal (∫ x : Vec3, (f x) ^ 2) :=
    (ofReal_integral_eq_lintegral_ofReal hInt (.of_forall fun x => sq_nonneg _)).symm
  have h2 : (eLpNorm (f : Vec3 → ℝ) 2 volume) ^ 2 = ENNReal.ofReal (‖f‖ ^ 2) := by
    rw [Lp.norm_def, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (ne_of_lt hf2.eLpNorm_lt_top)]
  have h3 := lintegral_ofReal_sq_eq_eLpNorm_sq (f : Vec3 → ℝ) hf2.aestronglyMeasurable
  rw [h1, h2] at h3
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)).mp h3 |>.symm

/-- Schur's test. Let the kernel `K` be measurable, and let `|K|` have row integrals at most `A` and column integrals at most `B`.
Then there is a bounded operator `T` on `L²(ℝ³)` with `‖T‖ ≤ √(A * B)` and `(T f)(v) = ∫ w, K v w * f w` for almost every `v`. -/
private lemma schur_integral_op_exists
    (K : Vec3 → Vec3 → ℝ) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hMeas : Measurable (fun p : Vec3 × Vec3 => K p.1 p.2))
    (hRow : ∀ v : Vec3, Integrable (fun w : Vec3 => |K v w|) ∧ (∫ w : Vec3, |K v w|) ≤ A)
    (hCol : ∀ w : Vec3, Integrable (fun v : Vec3 => |K v w|) ∧ (∫ v : Vec3, |K v w|) ≤ B) :
    ∃ T : L2Vec3 →L[ℝ] L2Vec3,
      ‖T‖ ≤ Real.sqrt (A * B) ∧
      ∀ f : L2Vec3,
        (∀ᵐ v : Vec3 ∂volume, Integrable (fun w : Vec3 => K v w * f w)) ∧
        (T f : Vec3 → ℝ) =ᵐ[volume] fun v : Vec3 => ∫ w : Vec3, K v w * f w := by
  have hMem : ∀ f : L2Vec3,
      (∀ᵐ v : Vec3 ∂volume, Integrable (fun w : Vec3 => K v w * f w)) ∧
      MemLp (fun v : Vec3 => ∫ w : Vec3, K v w * f w) 2 volume ∧
      (eLpNorm (fun v : Vec3 => ∫ w : Vec3, K v w * f w) 2 volume) ≤
        ENNReal.ofReal (Real.sqrt (A * B)) * eLpNorm (f : Vec3 → ℝ) 2 volume := by
    intro f
    have hf_lp : MemLp (f : Vec3 → ℝ) 2 volume := Lp.memLp f
    have hf_meas : AEStronglyMeasurable (f : Vec3 → ℝ) volume := hf_lp.aestronglyMeasurable
    -- Replace f by a measurable function f0 that is equal to f almost everywhere, for Tonelli
    set f0 : Vec3 → ℝ := hf_meas.mk f
    have hf0_meas : Measurable f0 := hf_meas.stronglyMeasurable_mk.measurable
    have hf0_ae : (f : Vec3 → ℝ) =ᵐ[volume] f0 := hf_meas.ae_eq_mk
    have hf0_sq_int : Integrable (fun w : Vec3 => (f0 w) ^ 2) volume := by
      have h := hf_lp.integrable_sq
      refine h.congr ?_
      filter_upwards [hf0_ae] with w hw
      simp [hw]
    -- Tonelli on (v, w) ↦ |K v w| * (f0 w)²
    have hTonelli :
        (∫⁻ v : Vec3, ∫⁻ w : Vec3, ENNReal.ofReal (|K v w| * (f0 w) ^ 2)) ≤
          ENNReal.ofReal B * (eLpNorm (f : Vec3 → ℝ) 2 volume) ^ 2 := by
      have hm_prod : Measurable (fun p : Vec3 × Vec3 => ENNReal.ofReal (|K p.1 p.2| * (f0 p.2) ^ 2)) :=
        ENNReal.measurable_ofReal.comp ((hMeas.norm).mul ((hf0_meas.comp measurable_snd).pow_const 2))
      rw [lintegral_lintegral_swap hm_prod.aemeasurable]
      have hinner : ∀ w : Vec3,
          (∫⁻ v : Vec3, ENNReal.ofReal (|K v w| * (f0 w) ^ 2)) ≤
            ENNReal.ofReal B * ENNReal.ofReal ((f0 w) ^ 2) := by
        intro w
        have hrew : (fun v : Vec3 => ENNReal.ofReal (|K v w| * (f0 w) ^ 2)) =
            fun v : Vec3 => ENNReal.ofReal ((f0 w) ^ 2) * ENNReal.ofReal |K v w| := by
          funext v; rw [mul_comm, ENNReal.ofReal_mul (sq_nonneg _)]
        have hmKw : Measurable (fun v : Vec3 => ENNReal.ofReal |K v w|) :=
          ENNReal.measurable_ofReal.comp ((hMeas.comp (measurable_id.prodMk (measurable_const (a := w)))).norm)
        rw [hrew, lintegral_const_mul _ hmKw]
        rw [← ofReal_integral_eq_lintegral_ofReal (hCol w).1 (.of_forall fun _ => abs_nonneg _)]
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hCol w).2) zero_le
      calc (∫⁻ w : Vec3, ∫⁻ v : Vec3, ENNReal.ofReal (|K v w| * (f0 w) ^ 2))
          ≤ ∫⁻ w : Vec3, ENNReal.ofReal B * ENNReal.ofReal ((f0 w) ^ 2) :=
            lintegral_mono hinner
        _ = ENNReal.ofReal B * ∫⁻ w : Vec3, ENNReal.ofReal ((f0 w) ^ 2) :=
            lintegral_const_mul _ (ENNReal.measurable_ofReal.comp (hf0_meas.pow_const 2))
        _ = ENNReal.ofReal B * (eLpNorm (f : Vec3 → ℝ) 2 volume) ^ 2 := by
            congr 1
            rw [← lintegral_ofReal_sq_eq_eLpNorm_sq (f : Vec3 → ℝ) hf_meas]
            refine lintegral_congr_ae ?_
            filter_upwards [hf0_ae] with w hw; rw [hw]
    have hTonelli_lt : (∫⁻ v : Vec3, ∫⁻ w : Vec3, ENNReal.ofReal (|K v w| * (f0 w) ^ 2)) < ⊤ :=
      lt_of_le_of_lt hTonelli (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.pow_lt_top hf_lp.eLpNorm_lt_top))
    have hae_fin : ∀ᵐ v : Vec3 ∂volume,
        (∫⁻ w : Vec3, ENNReal.ofReal (|K v w| * (f0 w) ^ 2)) < ⊤ :=
      ae_lt_top (Measurable.lintegral_prod_right'
        (ENNReal.measurable_ofReal.comp ((hMeas.norm).mul ((hf0_meas.comp measurable_snd).pow_const 2))))
        hTonelli_lt.ne
    have hae_int : ∀ᵐ v : Vec3 ∂volume,
        Integrable (fun w : Vec3 => K v w * f w) ∧
        Integrable (fun w : Vec3 => |K v w| * (f0 w) ^ 2) ∧
        (∫ w : Vec3, K v w * f w) ^ 2 ≤ A * (∫ w : Vec3, |K v w| * (f0 w) ^ 2) := by
      filter_upwards [hae_fin] with v hv_fin
      have hKv_meas : Measurable (fun w : Vec3 => K v w) :=
        hMeas.comp ((measurable_const (a := v)).prodMk measurable_id)
      have hInt_sq : Integrable (fun w : Vec3 => |K v w| * (f0 w) ^ 2) := by
        refine ⟨(hKv_meas.norm.mul (hf0_meas.pow_const 2)).aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_ofReal (.of_forall fun w => mul_nonneg (abs_nonneg _) (sq_nonneg _))]
        exact hv_fin
      have hInt_Kf0 : Integrable (fun w : Vec3 => K v w * f0 w) := by
        have hdom : Integrable (fun w : Vec3 => (1 / 2 : ℝ) * |K v w| + (1 / 2 : ℝ) * (|K v w| * (f0 w) ^ 2)) :=
          ((hRow v).1.const_mul _).add (hInt_sq.const_mul _)
        refine hdom.mono' (hKv_meas.mul hf0_meas).aestronglyMeasurable (.of_forall fun w => ?_)
        rw [Real.norm_eq_abs, abs_mul]
        nlinarith [sq_nonneg (|f0 w| - 1), abs_nonneg (K v w), sq_abs (f0 w)]
      have hInt_Kf : Integrable (fun w : Vec3 => K v w * f w) := by
        refine hInt_Kf0.congr ?_
        filter_upwards [hf0_ae] with w hw; rw [hw]
      have hInt_absKf0 : Integrable (fun w : Vec3 => |K v w| * |f0 w|) := by
        have h := hInt_Kf0.abs
        refine h.congr (.of_forall fun w => by simp [abs_mul])
      have hInt_eq : (∫ w, K v w * f w) = ∫ w, K v w * f0 w := by
        refine integral_congr_ae ?_; filter_upwards [hf0_ae] with w hw; rw [hw]
      have hcs : (∫ w, K v w * f0 w) ^ 2 ≤ A * (∫ w, |K v w| * (f0 w) ^ 2) := by
        have h1 : |∫ w, K v w * f0 w| ≤ ∫ w, |K v w| * |f0 w| := by
          calc |∫ w, K v w * f0 w| ≤ ∫ w, |K v w * f0 w| := abs_integral_le_integral_abs
            _ = ∫ w, |K v w| * |f0 w| := integral_congr_ae (.of_forall fun w => abs_mul _ _)
        have h2 : (∫ w, K v w * f0 w) ^ 2 ≤ (∫ w, |K v w| * |f0 w|) ^ 2 := by
          rw [← sq_abs (∫ w, K v w * f0 w)]
          exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        have h3 := sq_integral_weighted_le (fun w => |K v w|) (fun w => |f0 w|)
          (fun w => abs_nonneg _) (hRow v).1 hInt_absKf0 (by
            refine hInt_sq.congr (.of_forall fun w => by dsimp only; rw [sq_abs]))
        have h3' : (∫ w, |K v w| * |f0 w|) ^ 2 ≤ A * (∫ w, |K v w| * (f0 w) ^ 2) := by
          have heq : (∫ w, |K v w| * |f0 w| ^ 2) = ∫ w, |K v w| * (f0 w) ^ 2 :=
            integral_congr_ae (.of_forall fun w => by dsimp only; rw [sq_abs])
          rw [heq] at h3
          exact le_trans h3 (mul_le_mul_of_nonneg_right (hRow v).2
            (integral_nonneg fun w => mul_nonneg (abs_nonneg _) (sq_nonneg _)))
        exact le_trans h2 h3'
      rw [hInt_eq]
      exact ⟨hInt_Kf, hInt_sq, hcs⟩
    have hg_meas : AEStronglyMeasurable (fun v : Vec3 => ∫ w : Vec3, K v w * f w) volume := by
      have hm : StronglyMeasurable (fun v : Vec3 => ∫ w : Vec3, K v w * f0 w) :=
        ((hMeas.mul (hf0_meas.comp measurable_snd)).stronglyMeasurable).integral_prod_right'
      refine hm.aestronglyMeasurable.congr ?_
      refine .of_forall fun v => ?_
      refine integral_congr_ae ?_
      filter_upwards [hf0_ae] with w hw; rw [hw]
    have heLp_sq : (eLpNorm (fun v : Vec3 => ∫ w : Vec3, K v w * f w) 2 volume) ^ 2 ≤
        ENNReal.ofReal (A * B) * (eLpNorm (f : Vec3 → ℝ) 2 volume) ^ 2 := by
      rw [← lintegral_ofReal_sq_eq_eLpNorm_sq _ hg_meas]
      calc (∫⁻ v : Vec3, ENNReal.ofReal ((∫ w : Vec3, K v w * f w) ^ 2))
          ≤ ∫⁻ v : Vec3, ENNReal.ofReal A * ∫⁻ w : Vec3, ENNReal.ofReal (|K v w| * (f0 w) ^ 2) := by
            refine lintegral_mono_ae ?_
            filter_upwards [hae_int] with v ⟨_, hInt_sq, hcs⟩
            rw [← ofReal_integral_eq_lintegral_ofReal hInt_sq
              (.of_forall fun w => mul_nonneg (abs_nonneg _) (sq_nonneg _)),
              ← ENNReal.ofReal_mul hA]
            exact ENNReal.ofReal_le_ofReal hcs
        _ = ENNReal.ofReal A * ∫⁻ v : Vec3, ∫⁻ w : Vec3, ENNReal.ofReal (|K v w| * (f0 w) ^ 2) :=
            lintegral_const_mul _ (Measurable.lintegral_prod_right'
              (ENNReal.measurable_ofReal.comp ((hMeas.norm).mul ((hf0_meas.comp measurable_snd).pow_const 2))))
        _ ≤ ENNReal.ofReal A * (ENNReal.ofReal B * (eLpNorm (f : Vec3 → ℝ) 2 volume) ^ 2) :=
            mul_le_mul_of_nonneg_left hTonelli zero_le
        _ = ENNReal.ofReal (A * B) * (eLpNorm (f : Vec3 → ℝ) 2 volume) ^ 2 := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul hA]
    have heLp_le : eLpNorm (fun v : Vec3 => ∫ w : Vec3, K v w * f w) 2 volume ≤
        ENNReal.ofReal (Real.sqrt (A * B)) * eLpNorm (f : Vec3 → ℝ) 2 volume := by
      have hsq : (ENNReal.ofReal (Real.sqrt (A * B)) * eLpNorm (f : Vec3 → ℝ) 2 volume) ^ 2 =
          ENNReal.ofReal (A * B) * (eLpNorm (f : Vec3 → ℝ) 2 volume) ^ 2 := by
        rw [mul_pow, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (mul_nonneg hA hB)]
      rw [← hsq] at heLp_sq
      have h1 := ENNReal.rpow_le_rpow heLp_sq (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul] at h1
      simpa using h1
    have hMemLp : MemLp (fun v : Vec3 => ∫ w : Vec3, K v w * f w) 2 volume :=
      lt_of_le_of_lt heLp_le (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf_lp.eLpNorm_lt_top)
    exact ⟨hae_int.mono fun v hv => hv.1, hMemLp, heLp_le⟩
  -- Build the linear map and ContinuousLinearMap on L2Vec3
  let toFun : L2Vec3 → L2Vec3 := fun f => (hMem f).2.1.toLp (fun v => ∫ w, K v w * f w)
  have hMapAdd : ∀ f g : L2Vec3, toFun (f + g) = toFun f + toFun g := by
    intro f g
    apply Lp.ext_iff.mpr
    have hfg := Lp.coeFn_add f g
    have h1 := (hMem (f + g)).2.1.coeFn_toLp
    have h2 := Lp.coeFn_add (toFun f) (toFun g)
    have h3 := (hMem f).2.1.coeFn_toLp
    have h4 := (hMem g).2.1.coeFn_toLp
    filter_upwards [h1, h2, h3, h4, (hMem f).1, (hMem g).1] with v hv1 hv2 hv3 hv4 hif hig
    rw [hv1, hv2, Pi.add_apply, hv3, hv4]
    have hcongr : (∫ w, K v w * (f + g : L2Vec3) w) = ∫ w, (K v w * f w + K v w * g w) := by
      refine integral_congr_ae ?_
      filter_upwards [hfg] with w hw; rw [hw, Pi.add_apply, mul_add]
    rw [hcongr, integral_add hif hig]
  have hMapSmul : ∀ (c : ℝ) (f : L2Vec3), toFun (c • f) = c • toFun f := by
    intro c f
    apply Lp.ext_iff.mpr
    have hcf := Lp.coeFn_smul c f
    have h1 := (hMem (c • f)).2.1.coeFn_toLp
    have h2 := Lp.coeFn_smul c (toFun f)
    have h3 := (hMem f).2.1.coeFn_toLp
    filter_upwards [h1, h2, h3] with v hv1 hv2 hv3
    rw [hv1, hv2, Pi.smul_apply, smul_eq_mul, hv3]
    have hcongr : (∫ w, K v w * (c • f : L2Vec3) w) = ∫ w, c * (K v w * f w) := by
      refine integral_congr_ae ?_
      filter_upwards [hcf] with w hw; rw [hw, Pi.smul_apply, smul_eq_mul]; ring
    rw [hcongr, integral_const_mul]
  let L : L2Vec3 →ₗ[ℝ] L2Vec3 :=
    { toFun := toFun
      map_add' := hMapAdd
      map_smul' := hMapSmul }
  have hBound : ∀ f : L2Vec3, ‖L f‖ ≤ Real.sqrt (A * B) * ‖f‖ := by
    intro f
    change ‖toFun f‖ ≤ Real.sqrt (A * B) * ‖f‖
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (hMem f).2.1.coeFn_toLp]
    have hle := (hMem f).2.2
    have hfin : ENNReal.ofReal (Real.sqrt (A * B)) * eLpNorm (f : Vec3 → ℝ) 2 volume ≠ ⊤ :=
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.memLp f).eLpNorm_lt_top).ne
    have htr := ENNReal.toReal_mono hfin hle
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at htr
    exact htr
  let T : L2Vec3 →L[ℝ] L2Vec3 := L.mkContinuous (Real.sqrt (A * B)) hBound
  refine ⟨T, ContinuousLinearMap.opNorm_le_bound T (Real.sqrt_nonneg _) hBound, fun f => ?_⟩
  exact ⟨(hMem f).1, (hMem f).2.1.coeFn_toLp⟩

/-- Hilbert-Schmidt bound. If `T` is given by the kernel `K` and `K²` is integrable on `ℝ³ × ℝ³`, then
`‖T‖ ≤ √(∫ p, (K p.1 p.2)²)`. -/
private lemma opNorm_le_hilbertSchmidt
    (K : Vec3 → Vec3 → ℝ) (T : L2Vec3 →L[ℝ] L2Vec3)
    (hHS : Integrable (fun p : Vec3 × Vec3 => (K p.1 p.2) ^ 2) (volume.prod volume))
    (hRep : ∀ f : L2Vec3,
      (∀ᵐ v : Vec3 ∂volume, Integrable (fun w : Vec3 => K v w * f w)) ∧
      (T f : Vec3 → ℝ) =ᵐ[volume] fun v : Vec3 => ∫ w : Vec3, K v w * f w) :
    ‖T‖ ≤ Real.sqrt (∫ p : Vec3 × Vec3, (K p.1 p.2) ^ 2 ∂(volume.prod volume)) := by
  have hHS_nn : 0 ≤ ∫ p : Vec3 × Vec3, (K p.1 p.2) ^ 2 ∂(volume.prod volume) :=
    integral_nonneg fun _ => sq_nonneg _
  refine ContinuousLinearMap.opNorm_le_bound T (Real.sqrt_nonneg _) fun f => ?_
  have hf_lp : MemLp (f : Vec3 → ℝ) 2 volume := Lp.memLp f
  have hf_sq_int : Integrable (fun w : Vec3 => (f w) ^ 2) volume := by
    have h := hf_lp.integrable_sq; simpa [Real.norm_eq_abs, sq_abs] using h
  have hTf_sq_int : Integrable (fun v : Vec3 => (T f v) ^ 2) volume := by
    have h := (Lp.memLp (T f)).integrable_sq; simpa [Real.norm_eq_abs, sq_abs] using h
  have hae_Ksq : ∀ᵐ v : Vec3 ∂volume, Integrable (fun w : Vec3 => (K v w) ^ 2) volume :=
    (integrable_prod_iff hHS.aestronglyMeasurable).mp hHS |>.1
  have hSq_le : ‖T f‖ ^ 2 ≤ (∫ p : Vec3 × Vec3, (K p.1 p.2) ^ 2 ∂(volume.prod volume)) * ‖f‖ ^ 2 := by
    rw [L2Vec3_norm_sq_eq_integral (T f), L2Vec3_norm_sq_eq_integral f]
    have hOuter : Integrable (fun v : Vec3 => (∫ w : Vec3, (K v w) ^ 2) * (∫ w : Vec3, (f w) ^ 2)) volume :=
      (hHS.integral_prod_left).mul_const _
    have hMono : (∫ v : Vec3, (T f v) ^ 2) ≤
        ∫ v : Vec3, (∫ w : Vec3, (K v w) ^ 2) * (∫ w : Vec3, (f w) ^ 2) := by
      refine integral_mono_ae hTf_sq_int hOuter ?_
      filter_upwards [(hRep f).1, (hRep f).2, hae_Ksq] with v hvInt hvRep hvKsq
      rw [hvRep]
      -- Standard Cauchy-Schwarz on ∫ K v w * f w
      set a := ∫ w : Vec3, (K v w) ^ 2
      set b := ∫ w : Vec3, (f w) ^ 2
      set c := ∫ w : Vec3, K v w * f w
      have ha : 0 ≤ a := integral_nonneg fun _ => sq_nonneg _
      have hb : 0 ≤ b := integral_nonneg fun _ => sq_nonneg _
      have hquad : ∀ t : ℝ, 0 ≤ a * t ^ 2 + 2 * c * t + b := by
        intro t
        have hnn : 0 ≤ ∫ w : Vec3, (t * K v w + f w) ^ 2 := integral_nonneg fun _ => sq_nonneg _
        have hexp : (fun w : Vec3 => (t * K v w + f w) ^ 2) =
            fun w => (t ^ 2 * (K v w) ^ 2 + (2 * t) * (K v w * f w)) + (f w) ^ 2 := by
          funext w; ring
        have h12 : Integrable (fun w : Vec3 => t ^ 2 * (K v w) ^ 2 + (2 * t) * (K v w * f w)) volume :=
          (hvKsq.const_mul (t ^ 2)).add (hvInt.const_mul (2 * t))
        rw [hexp, integral_add h12 hf_sq_int,
          integral_add (hvKsq.const_mul (t ^ 2)) (hvInt.const_mul (2 * t)),
          integral_const_mul, integral_const_mul] at hnn
        linarith
      by_cases ha0 : a = 0
      · have hc0 : c = 0 := by
          by_contra hcne
          have h1 := hquad (-(b + 1) / (2 * c))
          rw [ha0, zero_mul, zero_add] at h1
          have h2 : 2 * c * (-(b + 1) / (2 * c)) = -(b + 1) := by field_simp [hcne]
          linarith
        rw [hc0, ha0]; norm_num
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have h1 := hquad (-c / a)
        have h2 : a * (-c / a) ^ 2 + 2 * c * (-c / a) + b = b - c ^ 2 / a := by
          field_simp [ha_pos.ne']; ring
        have h3 : c ^ 2 / a ≤ b := by linarith
        exact (div_le_iff₀ ha_pos).mp h3 |>.trans_eq (mul_comm b a)
    have hEq : (∫ v : Vec3, (∫ w : Vec3, (K v w) ^ 2) * (∫ w : Vec3, (f w) ^ 2)) =
        (∫ p : Vec3 × Vec3, (K p.1 p.2) ^ 2 ∂(volume.prod volume)) * (∫ w : Vec3, (f w) ^ 2) := by
      rw [integral_mul_const, integral_prod _ hHS]
    linarith
  have hRHS_nn : 0 ≤ Real.sqrt (∫ p : Vec3 × Vec3, (K p.1 p.2) ^ 2 ∂(volume.prod volume)) * ‖f‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hSq2 : ‖T f‖ ^ 2 ≤ (Real.sqrt (∫ p : Vec3 × Vec3, (K p.1 p.2) ^ 2 ∂(volume.prod volume)) * ‖f‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hHS_nn]; exact hSq_le
  nlinarith [sq_nonneg (‖T f‖ - Real.sqrt (∫ p : Vec3 × Vec3, (K p.1 p.2) ^ 2 ∂(volume.prod volume)) * ‖f‖),
    norm_nonneg (T f)]

/-- If `T₁, T₂` are given by the kernels `K₁, K₂`, then `T₁ - T₂` is given by the kernel `K₁ - K₂`. -/
private lemma kernel_rep_sub
    {K₁ K₂ : Vec3 → Vec3 → ℝ} {T₁ T₂ : L2Vec3 →L[ℝ] L2Vec3}
    (h1 : ∀ f : L2Vec3,
      (∀ᵐ v : Vec3 ∂volume, Integrable (fun w : Vec3 => K₁ v w * f w)) ∧
      (T₁ f : Vec3 → ℝ) =ᵐ[volume] fun v : Vec3 => ∫ w : Vec3, K₁ v w * f w)
    (h2 : ∀ f : L2Vec3,
      (∀ᵐ v : Vec3 ∂volume, Integrable (fun w : Vec3 => K₂ v w * f w)) ∧
      (T₂ f : Vec3 → ℝ) =ᵐ[volume] fun v : Vec3 => ∫ w : Vec3, K₂ v w * f w) :
    ∀ f : L2Vec3,
      (∀ᵐ v : Vec3 ∂volume, Integrable (fun w : Vec3 => (K₁ v w - K₂ v w) * f w)) ∧
      ((T₁ - T₂) f : Vec3 → ℝ) =ᵐ[volume] fun v : Vec3 => ∫ w : Vec3, (K₁ v w - K₂ v w) * f w := by
  intro f
  refine ⟨?_, ?_⟩
  · filter_upwards [(h1 f).1, (h2 f).1] with v hv1 hv2
    have hsub : Integrable (fun w : Vec3 => K₁ v w * f w - K₂ v w * f w) volume := hv1.sub hv2
    refine hsub.congr (.of_forall fun w => by ring)
  · have hsub := Lp.coeFn_sub (T₁ f) (T₂ f)
    filter_upwards [hsub, (h1 f).1, (h2 f).1, (h1 f).2, (h2 f).2] with v hvsub hv1 hv2 hr1 hr2
    change (T₁ f - T₂ f : L2Vec3) v = _
    rw [hvsub, Pi.sub_apply, hr1, hr2, ← integral_sub hv1 hv2]
    congr 1; funext w; ring

/-! ### Step kernels, and compactness for continuous kernels on a cube -/

/-- An operator `f ↦ (φ f) • g` on `L2Vec3` is compact. -/
private lemma isCompactOperator_rankOne (φ : L2Vec3 →L[ℝ] ℝ) (g : L2Vec3) :
    IsCompactOperator (φ.smulRight g) := by
  have hφ : IsCompactOperator (φ : L2Vec3 → ℝ) :=
    (isCompactOperator_id (E := ℝ)).comp_clm φ
  have hsmul : ((ContinuousLinearMap.id ℝ ℝ).smulRight g).comp φ = φ.smulRight g := by
    ext f; simp
  rw [← hsmul]
  exact hφ.clm_comp ((ContinuousLinearMap.id ℝ ℝ).smulRight g)

/-- Finite sums of compact operators on `L2Vec3` are compact. -/
private lemma isCompactOperator_finset_sum {ι : Type*} (s : Finset ι)
    (F : ι → L2Vec3 →L[ℝ] L2Vec3) (hF : ∀ i ∈ s, IsCompactOperator (F i)) :
    IsCompactOperator ((∑ i ∈ s, F i : L2Vec3 →L[ℝ] L2Vec3) : L2Vec3 → L2Vec3) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (isCompactOperator_zero : IsCompactOperator (0 : L2Vec3 → L2Vec3))
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 : IsCompactOperator (F a) := hF a (Finset.mem_insert_self a s)
    have h2 : IsCompactOperator ((∑ i ∈ s, F i : L2Vec3 →L[ℝ] L2Vec3) : L2Vec3 → L2Vec3) :=
      ih fun i hi => hF i (Finset.mem_insert_of_mem hi)
    exact h1.add h2

/-- A step kernel `∑ α β, c α β * 1_{C α}(v) * 1_{C β}(w)` with measurable sets `C α ⊆ ℝ³` of finite volume defines a compact
operator on `L2Vec3`. -/
private lemma step_kernel_compact
    {ι : Type*} [Fintype ι]
    (C : ι → Set Vec3) (c : ι → ι → ℝ)
    (hCmeas : ∀ α, MeasurableSet (C α))
    (hCfin : ∀ α, volume (C α) < ⊤) :
    ∃ S : L2Vec3 →L[ℝ] L2Vec3,
      IsCompactOperator S ∧
      ∀ f : L2Vec3,
        (∀ᵐ v : Vec3 ∂volume,
          Integrable (fun w : Vec3 =>
            (∑ α : ι, ∑ β : ι, c α β * (C α).indicator 1 v * (C β).indicator 1 w) * f w)) ∧
        (S f : Vec3 → ℝ) =ᵐ[volume] fun v : Vec3 =>
          ∫ w : Vec3, (∑ α : ι, ∑ β : ι, c α β * (C α).indicator 1 v * (C β).indicator 1 w) * f w := by
  -- For each β, indicator of C β is in L²(ℝ³) and defines a bounded linear functional f ↦ ∫_{C β} f
  have hind_mem : ∀ α : ι, MemLp ((C α).indicator (1 : Vec3 → ℝ)) 2 volume := fun α =>
    memLp_indicator_const 2 (hCmeas α).nullMeasurableSet (1 : ℝ) (Or.inr (hCfin α).ne)
  let gLp : ι → L2Vec3 := fun α => (hind_mem α).toLp ((C α).indicator 1)
  have hfunc_int : ∀ (β : ι) (f : L2Vec3),
      Integrable (fun w : Vec3 => (C β).indicator (1 : Vec3 → ℝ) w * f w) volume := by
    intro β f
    have h1 := (hind_mem β).integrable_mul (Lp.memLp f)
    exact h1
  let φ : ι → L2Vec3 →L[ℝ] ℝ := fun β =>
    LinearMap.mkContinuous
      { toFun := fun f => ∫ w : Vec3, (C β).indicator (1 : Vec3 → ℝ) w * f w
        map_add' := fun f₁ f₂ => by
          have hadd := Lp.coeFn_add f₁ f₂
          have hcongr : (∫ w, (C β).indicator (1 : Vec3 → ℝ) w * (f₁ + f₂ : L2Vec3) w) =
              ∫ w, ((C β).indicator 1 w * f₁ w + (C β).indicator 1 w * f₂ w) := by
            refine integral_congr_ae ?_
            filter_upwards [hadd] with w hw; rw [hw, Pi.add_apply, mul_add]
          rw [hcongr, integral_add (hfunc_int β f₁) (hfunc_int β f₂)]
        map_smul' := fun r f => by
          have hsmul := Lp.coeFn_smul r f
          have hcongr : (∫ w, (C β).indicator (1 : Vec3 → ℝ) w * (r • f : L2Vec3) w) =
              ∫ w, r * ((C β).indicator 1 w * f w) := by
            refine integral_congr_ae ?_
            filter_upwards [hsmul] with w hw; rw [hw, Pi.smul_apply, smul_eq_mul]; ring
          rw [hcongr, integral_const_mul]; rfl }
      ‖gLp β‖
      (fun f => by
        change |∫ w : Vec3, (C β).indicator (1 : Vec3 → ℝ) w * f w| ≤ ‖gLp β‖ * ‖f‖
        have hcs : |∫ w : Vec3, (C β).indicator (1 : Vec3 → ℝ) w * f w| ^ 2 ≤ ‖gLp β‖ ^ 2 * ‖f‖ ^ 2 := by
          rw [L2Vec3_norm_sq_eq_integral (gLp β), L2Vec3_norm_sq_eq_integral f]
          have hgeq : (∫ w : Vec3, (gLp β w) ^ 2) = ∫ w : Vec3, ((C β).indicator (1 : Vec3 → ℝ) w) ^ 2 := by
            refine integral_congr_ae ?_
            filter_upwards [(hind_mem β).coeFn_toLp] with w hw; rw [hw]
          rw [hgeq]
          have h1 : Integrable (fun w : Vec3 => ((C β).indicator (1 : Vec3 → ℝ) w) ^ 2) volume := by
            have h := (hind_mem β).integrable_sq; simpa [Real.norm_eq_abs, sq_abs] using h
          have h2 : Integrable (fun w : Vec3 => (f w) ^ 2) volume := by
            have h := (Lp.memLp f).integrable_sq; simpa [Real.norm_eq_abs, sq_abs] using h
          have h3 := hfunc_int β f
          set a := ∫ w : Vec3, ((C β).indicator (1 : Vec3 → ℝ) w) ^ 2
          set b := ∫ w : Vec3, (f w) ^ 2
          set c' := ∫ w : Vec3, (C β).indicator (1 : Vec3 → ℝ) w * f w
          have ha : 0 ≤ a := integral_nonneg fun _ => sq_nonneg _
          have hb : 0 ≤ b := integral_nonneg fun _ => sq_nonneg _
          have hquad : ∀ t : ℝ, 0 ≤ a * t ^ 2 + 2 * c' * t + b := by
            intro t
            have hnn : 0 ≤ ∫ w : Vec3, (t * (C β).indicator (1 : Vec3 → ℝ) w + f w) ^ 2 :=
              integral_nonneg fun _ => sq_nonneg _
            have hexp : (fun w : Vec3 => (t * (C β).indicator (1 : Vec3 → ℝ) w + f w) ^ 2) =
                fun w => (t ^ 2 * ((C β).indicator 1 w) ^ 2 + (2 * t) * ((C β).indicator 1 w * f w)) + (f w) ^ 2 := by
              funext w; ring
            have h12 : Integrable (fun w : Vec3 => t ^ 2 * ((C β).indicator 1 w) ^ 2 + (2 * t) * ((C β).indicator 1 w * f w)) volume :=
              (h1.const_mul (t ^ 2)).add (h3.const_mul (2 * t))
            rw [hexp, integral_add h12 h2,
              integral_add (h1.const_mul (t ^ 2)) (h3.const_mul (2 * t)),
              integral_const_mul, integral_const_mul] at hnn
            linarith
          rw [sq_abs]
          by_cases ha0 : a = 0
          · have hc0 : c' = 0 := by
              by_contra hcne
              have hq := hquad (-(b + 1) / (2 * c'))
              rw [ha0, zero_mul, zero_add] at hq
              have hq2 : 2 * c' * (-(b + 1) / (2 * c')) = -(b + 1) := by field_simp [hcne]
              linarith
            rw [hc0, ha0]; norm_num
          · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
            have hq := hquad (-c' / a)
            have hq2 : a * (-c' / a) ^ 2 + 2 * c' * (-c' / a) + b = b - c' ^ 2 / a := by
              field_simp [ha_pos.ne']; ring
            have hq3 : c' ^ 2 / a ≤ b := by linarith
            exact (div_le_iff₀ ha_pos).mp hq3 |>.trans_eq (mul_comm b a)
        have hnn : 0 ≤ ‖gLp β‖ * ‖f‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
        rw [← mul_pow] at hcs
        nlinarith [sq_nonneg (|∫ w : Vec3, (C β).indicator (1 : Vec3 → ℝ) w * f w| - ‖gLp β‖ * ‖f‖),
          abs_nonneg (∫ w : Vec3, (C β).indicator (1 : Vec3 → ℝ) w * f w)])
  let S : L2Vec3 →L[ℝ] L2Vec3 :=
    ∑ α : ι, ∑ β : ι, (c α β • φ β).smulRight (gLp α)
  have hS_comp : IsCompactOperator S := by
    refine isCompactOperator_finset_sum Finset.univ _ fun α _ => ?_
    refine isCompactOperator_finset_sum Finset.univ _ fun β _ => ?_
    exact isCompactOperator_rankOne (c α β • φ β) (gLp α)
  refine ⟨S, hS_comp, fun f => ?_⟩
  have hInt_all : ∀ v : Vec3,
      Integrable (fun w : Vec3 =>
        (∑ α : ι, ∑ β : ι, c α β * (C α).indicator 1 v * (C β).indicator 1 w) * f w) := by
    intro v
    have hrew : (fun w : Vec3 =>
        (∑ α : ι, ∑ β : ι, c α β * (C α).indicator 1 v * (C β).indicator 1 w) * f w) =
        fun w : Vec3 => ∑ α : ι, ∑ β : ι, (c α β * (C α).indicator 1 v) * ((C β).indicator 1 w * f w) := by
      funext w
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun β _ => by ring
    rw [hrew]
    refine integrable_finsetSum _ fun α _ => integrable_finsetSum _ fun β _ => ?_
    exact (hfunc_int β f).const_mul _
  refine ⟨.of_forall hInt_all, ?_⟩
  -- Pointwise a.e. equality for finite sum in Lp
  have hsum_ae : ∀ (s : Finset ι) (F : ι → L2Vec3),
      ((∑ i ∈ s, F i : L2Vec3) : Vec3 → ℝ) =ᵐ[volume] fun v => ∑ i ∈ s, F i v := by
    intro s F
    classical
    induction s using Finset.induction_on with
    | empty =>
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure Vec3)] with v hv
      simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (F a) (∑ i ∈ s, F i), ih] with v hv1 hv2
      rw [hv1, Pi.add_apply, hv2, Finset.sum_insert ha]
  have hS_apply : S f = ∑ α : ι, ∑ β : ι, (c α β * φ β f) • gLp α := by
    simp [S, ContinuousLinearMap.smulRight_apply]
  rw [hS_apply]
  have h1 := hsum_ae Finset.univ (fun α => ∑ β : ι, (c α β * φ β f) • gLp α)
  have h2 : ∀ α : ι, ((∑ β : ι, (c α β * φ β f) • gLp α : L2Vec3) : Vec3 → ℝ) =ᵐ[volume]
      fun v => ∑ β : ι, c α β * φ β f * (C α).indicator 1 v := by
    intro α
    have hs1 := hsum_ae Finset.univ (fun β => (c α β * φ β f) • gLp α)
    have hs2 : ∀ β : ι, (((c α β * φ β f) • gLp α : L2Vec3) : Vec3 → ℝ) =ᵐ[volume]
        fun v => c α β * φ β f * (C α).indicator 1 v := fun β => by
      filter_upwards [Lp.coeFn_smul (c α β * φ β f) (gLp α), (hind_mem α).coeFn_toLp] with v hv1 hv2
      rw [hv1, Pi.smul_apply, smul_eq_mul, hv2]
    have hs2_all : ∀ᵐ v : Vec3 ∂volume, ∀ β : ι,
        (((c α β * φ β f) • gLp α : L2Vec3) : Vec3 → ℝ) v =
          c α β * φ β f * (C α).indicator 1 v :=
      ae_all_iff.mpr hs2
    filter_upwards [hs1, hs2_all] with v hv1 hv2
    rw [hv1]
    exact Finset.sum_congr rfl fun β _ => hv2 β
  have h2_all : ∀ᵐ v : Vec3 ∂volume, ∀ α : ι,
      ((∑ β : ι, (c α β * φ β f) • gLp α : L2Vec3) : Vec3 → ℝ) v =
        ∑ β : ι, c α β * φ β f * (C α).indicator 1 v :=
    ae_all_iff.mpr h2
  filter_upwards [h1, h2_all] with v hv1 hv2
  rw [hv1]
  have hLHS : (∑ α : ι, ((∑ β : ι, (c α β * φ β f) • gLp α : L2Vec3) : Vec3 → ℝ) v) =
      ∑ α : ι, ∑ β : ι, c α β * (C α).indicator 1 v * φ β f := by
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [hv2 α]; refine Finset.sum_congr rfl fun β _ => by ring
  rw [hLHS]
  have hrew : (fun w : Vec3 =>
      (∑ α : ι, ∑ β : ι, c α β * (C α).indicator 1 v * (C β).indicator 1 w) * f w) =
      fun w : Vec3 => ∑ α : ι, ∑ β : ι, (c α β * (C α).indicator 1 v) * ((C β).indicator 1 w * f w) := by
    funext w; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun β _ => by ring
  rw [hrew, integral_finsetSum _ fun α _ => integrable_finsetSum _ fun β _ => (hfunc_int β f).const_mul _]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [integral_finsetSum _ fun β _ => (hfunc_int β f).const_mul _]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [integral_const_mul]; rfl

/-- Closed cube `Q_R = [-R, R]³ ⊆ Vec3`. -/
private def cube3 (R : ℝ) : Set Vec3 := {v : Vec3 | ∀ i : Fin 3, v i ∈ Set.Icc (-R) R}

private lemma isCompact_cube3 (R : ℝ) : IsCompact (cube3 R) := by
  have h : cube3 R = Set.univ.pi (fun _ : Fin 3 => Set.Icc (-R) R) := by
    ext v; simp only [cube3, mem_ofPred_eq, mem_univ_pi]
  rw [h]
  exact isCompact_univ_pi fun _ => isCompact_Icc

private lemma measurableSet_cube3 (R : ℝ) : MeasurableSet (cube3 R) :=
  (isCompact_cube3 R).measurableSet

/-- A kernel that is continuous on `Q_R × Q_R` and `0` outside defines a compact operator on `L²(ℝ³)`. The proof divides the cube
into small cubes, approximates the kernel by step kernels, and passes to the limit in the operator norm. -/
private lemma continuous_cube_kernel_compact
    (R : ℝ) (hR : 0 < R)
    (G : Vec3 → Vec3 → ℝ)
    (hCont : ContinuousOn (fun p : Vec3 × Vec3 => G p.1 p.2) (cube3 R ×ˢ cube3 R))
    (hSupp : ∀ v w : Vec3, ¬(v ∈ cube3 R ∧ w ∈ cube3 R) → G v w = 0) :
    ∃ T : L2Vec3 →L[ℝ] L2Vec3,
      IsCompactOperator T ∧
      ∀ f : L2Vec3,
        (∀ᵐ v : Vec3 ∂volume, Integrable (fun w : Vec3 => G v w * f w)) ∧
        (T f : Vec3 → ℝ) =ᵐ[volume] fun v : Vec3 => ∫ w : Vec3, G v w * f w := by
  -- G is bounded on compact Q_R × Q_R
  have hCompProd : IsCompact (cube3 R ×ˢ cube3 R) := (isCompact_cube3 R).prod (isCompact_cube3 R)
  have hBdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ v w : Vec3, |G v w| ≤ M := by
    obtain ⟨M, hM⟩ := hCompProd.exists_bound_of_continuousOn hCont
    refine ⟨max M 0, le_max_right _ _, fun v w => ?_⟩
    by_cases hmem : v ∈ cube3 R ∧ w ∈ cube3 R
    · exact le_trans (by simpa [Real.norm_eq_abs] using hM (v, w) hmem) (le_max_left _ _)
    · rw [hSupp v w hmem, abs_zero]; exact le_max_right _ _
  obtain ⟨M, hM_nn, hM_le⟩ := hBdd
  have hQ_vol : volume (cube3 R) = ENNReal.ofReal ((2 * R) ^ 3) := by
    let e3 := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
      ((MeasurableEquiv.refl ℝ).prodCongr
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).trans
          ((MeasurableEquiv.refl ℝ).prodCongr
            (MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)))))
    have he3 : ∀ v : Vec3, e3 v = (v 0, (v 1, v 2)) := fun _ => rfl
    have hpre : cube3 R = e3 ⁻¹' (Set.Icc (-R) R ×ˢ (Set.Icc (-R) R ×ˢ Set.Icc (-R) R)) := by
      ext v
      simp only [cube3, mem_ofPred_eq, mem_preimage, he3, mem_prod, mem_Icc]
      constructor
      · intro hv; exact ⟨hv 0, hv 1, hv 2⟩
      · intro ⟨h0, h1, h2⟩ i; fin_cases i <;> assumption
    have hmp : MeasurePreserving e3 (volume : Measure Vec3)
        ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) := by
      refine MeasurePreserving.trans (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0) ?_
      refine MeasurePreserving.prod (MeasurePreserving.id _) ?_
      refine MeasurePreserving.trans (volume_preserving_piFinSuccAbove (fun _ : Fin 2 => ℝ) 0) ?_
      refine MeasurePreserving.prod (MeasurePreserving.id _) ?_
      exact measurePreserving_piUnique (fun _ : Fin 1 => (volume : Measure ℝ))
    rw [hpre, hmp.measure_preimage
      (measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)).nullMeasurableSet,
      Measure.prod_prod, Measure.prod_prod, Real.volume_Icc]
    have hsub : R - -R = 2 * R := by ring
    rw [hsub, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have hQ_fin : volume (cube3 R) < ⊤ := by rw [hQ_vol]; exact ENNReal.ofReal_lt_top
  -- Measurability of G (supported on compact cube3 R × cube3 R)
  have hG_meas : Measurable (fun p : Vec3 × Vec3 => G p.1 p.2) := by
    have hEq : (fun p : Vec3 × Vec3 => G p.1 p.2) =
        (cube3 R ×ˢ cube3 R).piecewise (fun p : Vec3 × Vec3 => G p.1 p.2) (fun _ => 0) := by
      funext p
      by_cases hp : p ∈ cube3 R ×ˢ cube3 R
      · simp [Set.piecewise_eq_of_mem _ _ _ hp]
      · simp [Set.piecewise_eq_of_notMem _ _ _ hp, hSupp p.1 p.2 hp]
    rw [hEq]
    exact hCont.measurable_piecewise continuousOn_const hCompProd.measurableSet
  -- Build T via Schur's test (A = B = M * (2R)^3)
  have hRowCol : ∀ (K' : Vec3 → Vec3 → ℝ),
      (∀ v w, |K' v w| ≤ M) → (∀ v w, ¬(v ∈ cube3 R ∧ w ∈ cube3 R) → K' v w = 0) →
      Measurable (fun p : Vec3 × Vec3 => K' p.1 p.2) →
      ∀ v : Vec3, Integrable (fun w : Vec3 => |K' v w|) ∧
        (∫ w : Vec3, |K' v w|) ≤ M * (2 * R) ^ 3 := by
    intro K' hK'M hK'S hK'm v
    have hdom : Integrable (fun w : Vec3 => (cube3 R).indicator (fun _ => M) w) volume :=
      (integrableOn_const hQ_fin.ne).integrable_indicator (measurableSet_cube3 R)
    have hint : Integrable (fun w : Vec3 => |K' v w|) :=
      hdom.mono' ((hK'm.comp ((measurable_const (a := v)).prodMk measurable_id)).norm).aestronglyMeasurable
        (.of_forall fun w => by
          rw [Real.norm_of_nonneg (abs_nonneg _)]
          by_cases hw : w ∈ cube3 R
          · rw [Set.indicator_of_mem hw]; exact hK'M v w
          · rw [Set.indicator_of_notMem hw, hK'S v w (fun h => hw h.2), abs_zero])
    refine ⟨hint, ?_⟩
    calc (∫ w, |K' v w|) ≤ ∫ w, (cube3 R).indicator (fun _ => M) w :=
          integral_mono hint hdom fun w => by
            by_cases hw : w ∈ cube3 R
            · rw [Set.indicator_of_mem hw]; exact hK'M v w
            · rw [Set.indicator_of_notMem hw, hK'S v w (fun h => hw h.2), abs_zero]
      _ = (volume (cube3 R)).toReal * M := by
          rw [integral_indicator (measurableSet_cube3 R), setIntegral_const, smul_eq_mul,
            Measure.real_def]
      _ = M * (2 * R) ^ 3 := by rw [hQ_vol, ENNReal.toReal_ofReal (by positivity)]; ring
  obtain ⟨T, _, hTRep⟩ := schur_integral_op_exists G (M * (2 * R) ^ 3) (M * (2 * R) ^ 3)
    (by positivity) (by positivity) hG_meas
    (hRowCol G hM_le hSupp hG_meas)
    (fun w => by
      have h := hRowCol (fun v w => G w v) (fun v w => hM_le w v)
        (fun v w h => hSupp w v (fun h' => h ⟨h'.2, h'.1⟩)) (hG_meas.comp measurable_swap) w
      exact h)
  -- For each N ≥ 1, partition [-R, R] into N disjoint intervals of width 2R/N and form step operator S_N
  let cell1D (n : ℕ) (k : Fin (n + 1)) : Set ℝ :=
    let h := 2 * R / ((n + 1 : ℕ) : ℝ)
    let a := -R + (k : ℝ) * h
    let b := -R + ((k : ℕ) + 1 : ℝ) * h
    if (k : ℕ) + 1 = n + 1 then Set.Icc a R else Set.Ico a b
  let cell3D (n : ℕ) (α : Fin 3 → Fin (n + 1)) : Set Vec3 :=
    {v : Vec3 | ∀ i : Fin 3, v i ∈ cell1D n (α i)}
  let pt3D (n : ℕ) (α : Fin 3 → Fin (n + 1)) : Vec3 :=
    fun i => -R + ((α i : ℕ) : ℝ) * (2 * R / ((n + 1 : ℕ) : ℝ))
  have hcell1D_meas : ∀ n k, MeasurableSet (cell1D n k) := fun n k => by
    dsimp only [cell1D]; split_ifs <;> [exact measurableSet_Icc; exact measurableSet_Ico]
  have hcell1D_sub : ∀ n k, cell1D n k ⊆ Set.Icc (-R) R := by
    intro n k x hx
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hk_le : ((k : ℕ) + 1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast k.isLt
    dsimp only [cell1D] at hx
    split_ifs at hx with hlast
    · exact ⟨by linarith [hx.1, show (0 : ℝ) ≤ (k : ℝ) * (2 * R / ((n + 1 : ℕ) : ℝ)) by positivity], hx.2⟩
    · have hb_le : -R + ((k : ℕ) + 1 : ℝ) * (2 * R / ((n + 1 : ℕ) : ℝ)) ≤ R := by
        have h1 : ((k : ℕ) + 1 : ℝ) * (2 * R / ((n + 1 : ℕ) : ℝ)) ≤
            ((n + 1 : ℕ) : ℝ) * (2 * R / ((n + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hk_le (by positivity)
        have h2 : ((n + 1 : ℕ) : ℝ) * (2 * R / ((n + 1 : ℕ) : ℝ)) = 2 * R := by
          field_simp [hn_pos.ne']
        linarith
      exact ⟨by linarith [hx.1, show (0 : ℝ) ≤ (k : ℝ) * (2 * R / ((n + 1 : ℕ) : ℝ)) by positivity],
        le_trans hx.2.le hb_le⟩
  have hcell1D_cover : ∀ (n : ℕ) (x : ℝ), x ∈ Set.Icc (-R) R → ∃! k : Fin (n + 1), x ∈ cell1D n k := by
    intro n x hx
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    set h := 2 * R / ((n + 1 : ℕ) : ℝ)
    have hh_pos : 0 < h := by positivity
    by_cases hxR : x = R
    · refine ⟨⟨n, Nat.lt_succ_self n⟩, ?_, ?_⟩
      · rw [hxR]; dsimp only [cell1D]; simp only [↓reduceIte, mem_Icc, le_refl, and_true]
        have hle : (n : ℝ) * h ≤ ((n + 1 : ℕ) : ℝ) * h :=
          mul_le_mul_of_nonneg_right (by push_cast; linarith) hh_pos.le
        have heq : ((n + 1 : ℕ) : ℝ) * h = 2 * R := by dsimp only [h]; field_simp [hn_pos.ne']
        linarith
      · intro k hk; rw [hxR] at hk
        by_contra hne
        have hlt : (k : ℕ) < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt) (fun heq => hne (Fin.ext heq))
        have hne_last : (k : ℕ) + 1 ≠ n + 1 := by omega
        dsimp only [cell1D] at hk; simp only [hne_last, ↓reduceIte, mem_Ico] at hk
        have hle : ((k : ℕ) + 1 : ℝ) * h ≤ ((n + 1 : ℕ) : ℝ) * h :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (show (k : ℕ) + 1 ≤ n + 1 by omega)) hh_pos.le
        have heq : ((n + 1 : ℕ) : ℝ) * h = 2 * R := by dsimp only [h]; field_simp [hn_pos.ne']
        linarith [hk.2]
    · have hx_lt : x < R := lt_of_le_of_ne hx.2 hxR
      set idx : ℕ := Nat.floor ((x + R) / h)
      have hratio_nn : 0 ≤ (x + R) / h := div_nonneg (by linarith [hx.1]) hh_pos.le
      have hratio_lt : (x + R) / h < ((n + 1 : ℕ) : ℝ) := by
        rw [div_lt_iff₀ hh_pos]
        have heq : ((n + 1 : ℕ) : ℝ) * h = 2 * R := by dsimp only [h]; field_simp [hn_pos.ne']
        linarith
      have hidx_lt : idx < n + 1 := (Nat.floor_lt hratio_nn).mpr hratio_lt
      refine ⟨⟨idx, hidx_lt⟩, ?_, ?_⟩
      · have hfl_le : (idx : ℝ) ≤ (x + R) / h := Nat.floor_le hratio_nn
        have hfl_lt : (x + R) / h < ((idx : ℝ) + 1) := Nat.lt_floor_add_one _
        have hlo : -R + (idx : ℝ) * h ≤ x := by
          have := (le_div_iff₀ hh_pos).mp hfl_le; linarith
        have hhi : x < -R + ((idx : ℕ) + 1 : ℝ) * h := by
          have := (div_lt_iff₀ hh_pos).mp hfl_lt; linarith
        dsimp only [cell1D]
        split_ifs
        · exact ⟨hlo, hx.2⟩
        · exact ⟨hlo, hhi⟩
      · intro k hk
        dsimp only [cell1D] at hk
        have hlo : (k : ℝ) ≤ (x + R) / h := by
          rw [le_div_iff₀ hh_pos]
          split_ifs at hk <;> linarith [hk.1]
        have hhi : (x + R) / h < ((k : ℕ) + 1 : ℝ) := by
          rw [div_lt_iff₀ hh_pos]
          split_ifs at hk with hlast
          · have h2 : ((k : ℕ) + 1 : ℝ) * h = 2 * R := by
              rw [show ((k : ℕ) + 1 : ℝ) = ((n + 1 : ℕ) : ℝ) by exact_mod_cast hlast]
              dsimp only [h]; field_simp [hn_pos.ne']
            linarith
          · linarith [hk.2]
        apply Fin.ext
        change (k : ℕ) = idx
        have h1 : (k : ℕ) ≤ idx := Nat.le_floor hlo
        have h2 : idx < (k : ℕ) + 1 := (Nat.floor_lt hratio_nn).mpr (by exact_mod_cast hhi)
        omega
  have hcell3D_meas : ∀ n α, MeasurableSet (cell3D n α) := fun n α => by
    have h : cell3D n α = ⋂ i : Fin 3, (fun v : Vec3 => v i) ⁻¹' cell1D n (α i) := by
      ext v; simp [cell3D]
    rw [h]
    exact MeasurableSet.iInter fun i => (measurable_pi_apply i) (hcell1D_meas n (α i))
  have hcell3D_sub : ∀ n α, cell3D n α ⊆ cube3 R := fun n α v hv i => hcell1D_sub n (α i) (hv i)
  have hcell3D_fin : ∀ n α, volume (cell3D n α) < ⊤ := fun n α =>
    lt_of_le_of_lt (measure_mono (hcell3D_sub n α)) hQ_fin
  have hpt3D_mem : ∀ n α, pt3D n α ∈ cube3 R := by
    intro n α i
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hk_le : ((α i : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (α i).isLt.le
    have h1 : 0 ≤ ((α i : ℕ) : ℝ) * (2 * R / ((n + 1 : ℕ) : ℝ)) := by positivity
    have h2 : ((α i : ℕ) : ℝ) * (2 * R / ((n + 1 : ℕ) : ℝ)) ≤ 2 * R := by
      calc _ ≤ ((n + 1 : ℕ) : ℝ) * (2 * R / ((n + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hk_le (by positivity)
        _ = 2 * R := by field_simp [hn_pos.ne']
    exact ⟨by dsimp only [pt3D]; linarith, by dsimp only [pt3D]; linarith⟩
  have hcell3D_dist : ∀ n α v, v ∈ cell3D n α →
      dist v (pt3D n α) ≤ 2 * R / ((n + 1 : ℕ) : ℝ) := by
    intro n α v hv
    rw [dist_pi_le_iff (by positivity)]
    intro i
    rw [Real.dist_eq, abs_le]
    have hvi := hv i
    dsimp only [cell1D] at hvi
    set h := 2 * R / ((n + 1 : ℕ) : ℝ)
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    split_ifs at hvi with hlast
    · have hR_eq : -R + ((α i : ℕ) + 1 : ℝ) * h = R := by
        have h1 : ((α i : ℕ) + 1 : ℝ) = ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hlast
        rw [h1]; dsimp only [h]; field_simp [hn_pos.ne']; ring
      dsimp only [pt3D]
      constructor <;> linarith [hvi.1, hvi.2, show (0 : ℝ) < h by positivity]
    · dsimp only [pt3D]
      constructor <;> linarith [hvi.1, hvi.2, show (0 : ℝ) < h by positivity]
  -- Build step operators S_n via step_kernel_compact
  have hS_ex : ∀ n : ℕ, ∃ S : L2Vec3 →L[ℝ] L2Vec3,
      IsCompactOperator S ∧
      ∀ f : L2Vec3,
        (∀ᵐ v : Vec3 ∂volume,
          Integrable (fun w : Vec3 =>
            (∑ α : Fin 3 → Fin (n + 1), ∑ β : Fin 3 → Fin (n + 1),
              G (pt3D n α) (pt3D n β) * (cell3D n α).indicator 1 v * (cell3D n β).indicator 1 w) * f w)) ∧
        (S f : Vec3 → ℝ) =ᵐ[volume] fun v : Vec3 =>
          ∫ w : Vec3, (∑ α : Fin 3 → Fin (n + 1), ∑ β : Fin 3 → Fin (n + 1),
            G (pt3D n α) (pt3D n β) * (cell3D n α).indicator 1 v * (cell3D n β).indicator 1 w) * f w :=
    fun n => step_kernel_compact (cell3D n) (fun α β => G (pt3D n α) (pt3D n β))
      (hcell3D_meas n) (hcell3D_fin n)
  choose S hS_comp hS_rep using hS_ex
  -- S n → T in operator norm, by uniform continuity on Q_R × Q_R and the Hilbert-Schmidt bound
  have hTend : Tendsto S atTop (nhds T) := by
    rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_atTop]
    intro ε hε
    have hUC : UniformContinuousOn (fun p : Vec3 × Vec3 => G p.1 p.2) (cube3 R ×ˢ cube3 R) :=
      hCompProd.uniformContinuousOn_of_continuous hCont
    set η : ℝ := ε / (2 * (2 * R) ^ 3 + 1)
    have hη_pos : 0 < η := by positivity
    rw [Metric.uniformContinuousOn_iff] at hUC
    obtain ⟨δ, hδ_pos, hδ⟩ := hUC η hη_pos
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * R / δ)
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    set Kn : Vec3 → Vec3 → ℝ := fun v w =>
      ∑ α : Fin 3 → Fin (n + 1), ∑ β : Fin 3 → Fin (n + 1),
        G (pt3D n α) (pt3D n β) * (cell3D n α).indicator 1 v * (cell3D n β).indicator 1 w
    have hStep_lt_δ : 2 * R / ((n + 1 : ℕ) : ℝ) < δ := by
      have hn1 : 2 * R / δ < ((n + 1 : ℕ) : ℝ) := by
        have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        push_cast; linarith
      exact (div_lt_iff₀ (by positivity)).mpr (by
        have := (div_lt_iff₀ hδ_pos).mp hn1; linarith)
    have hDiff_le : ∀ v w : Vec3, |Kn v w - G v w| ≤ (cube3 R ×ˢ cube3 R).indicator (fun _ => η) (v, w) := by
      intro v w
      by_cases hmem : (v, w) ∈ cube3 R ×ˢ cube3 R
      · rw [Set.indicator_of_mem hmem]
        have hα_ex : ∀ i : Fin 3, ∃! k : Fin (n + 1), v i ∈ cell1D n k := fun i =>
          hcell1D_cover n (v i) (hmem.1 i)
        have hβ_ex : ∀ i : Fin 3, ∃! k : Fin (n + 1), w i ∈ cell1D n k := fun i =>
          hcell1D_cover n (w i) (hmem.2 i)
        let α₀ : Fin 3 → Fin (n + 1) := fun i => (hα_ex i).choose
        let β₀ : Fin 3 → Fin (n + 1) := fun i => (hβ_ex i).choose
        have hv_mem : v ∈ cell3D n α₀ := fun i => (hα_ex i).choose_spec.1
        have hw_mem : w ∈ cell3D n β₀ := fun i => (hβ_ex i).choose_spec.1
        have hv_uniq : ∀ α, v ∈ cell3D n α → α = α₀ := fun α hα =>
          funext fun i => (hα_ex i).choose_spec.2 (α i) (hα i)
        have hw_uniq : ∀ β, w ∈ cell3D n β → β = β₀ := fun β hβ =>
          funext fun i => (hβ_ex i).choose_spec.2 (β i) (hβ i)
        have hKn_eq : Kn v w = G (pt3D n α₀) (pt3D n β₀) := by
          dsimp only [Kn]
          rw [Finset.sum_eq_single α₀]
          · rw [Finset.sum_eq_single β₀]
            · simp [Set.indicator_of_mem hv_mem, Set.indicator_of_mem hw_mem]
            · intro β _ hne
              have hnm : w ∉ cell3D n β := fun h => hne (hw_uniq β h)
              simp [Set.indicator_of_notMem hnm]
            · intro h; exact absurd (Finset.mem_univ β₀) h
          · intro α _ hne
            have hnm : v ∉ cell3D n α := fun h => hne (hv_uniq α h)
            simp [Set.indicator_of_notMem hnm]
          · intro h; exact absurd (Finset.mem_univ α₀) h
        rw [hKn_eq]
        have hdist : dist (pt3D n α₀, pt3D n β₀) (v, w) < δ := by
          rw [Prod.dist_eq, max_lt_iff]
          exact ⟨lt_of_le_of_lt (by rw [dist_comm]; exact hcell3D_dist n α₀ v hv_mem) hStep_lt_δ,
                 lt_of_le_of_lt (by rw [dist_comm]; exact hcell3D_dist n β₀ w hw_mem) hStep_lt_δ⟩
        have hpt_mem : (pt3D n α₀, pt3D n β₀) ∈ cube3 R ×ˢ cube3 R :=
          ⟨hpt3D_mem n α₀, hpt3D_mem n β₀⟩
        exact le_of_lt (by simpa [Real.dist_eq] using hδ _ hpt_mem _ hmem hdist)
      · rw [Set.indicator_of_notMem hmem, hSupp v w hmem, sub_zero]
        have hKn0 : Kn v w = 0 := by
          dsimp only [Kn]
          refine Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun β _ => ?_
          by_cases hv : v ∈ cell3D n α
          · have hw : w ∉ cell3D n β := fun hw => hmem ⟨hcell3D_sub n α hv, hcell3D_sub n β hw⟩
            simp [Set.indicator_of_notMem hw]
          · simp [Set.indicator_of_notMem hv]
        rw [hKn0, abs_zero]
    have hKn_meas : Measurable (fun p : Vec3 × Vec3 => Kn p.1 p.2) := by
      dsimp only [Kn]
      refine Finset.measurable_sum _ fun α _ => Finset.measurable_sum _ fun β _ => ?_
      exact (measurable_const.mul ((measurable_const.indicator (hcell3D_meas n α)).comp measurable_fst)).mul
        ((measurable_const.indicator (hcell3D_meas n β)).comp measurable_snd)
    have hQ2_fin : (volume.prod volume) (cube3 R ×ˢ cube3 R) < ⊤ := by
      rw [Measure.prod_prod]; exact ENNReal.mul_lt_top hQ_fin hQ_fin
    have hDom_sq : Integrable (fun p : Vec3 × Vec3 => (cube3 R ×ˢ cube3 R).indicator (fun _ => η ^ 2) p)
        (volume.prod volume) :=
      (integrableOn_const hQ2_fin.ne).integrable_indicator hCompProd.measurableSet
    have hHS_diff : Integrable (fun p : Vec3 × Vec3 => (Kn p.1 p.2 - G p.1 p.2) ^ 2)
        (volume.prod volume) := by
      refine hDom_sq.mono' ((hKn_meas.sub hG_meas).pow_const 2).aestronglyMeasurable (.of_forall fun p => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 := hDiff_le p.1 p.2
      by_cases hp : p ∈ cube3 R ×ˢ cube3 R
      · rw [Set.indicator_of_mem hp] at h1 ⊢
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      · rw [Set.indicator_of_notMem hp] at h1 ⊢
        have h0 : Kn p.1 p.2 - G p.1 p.2 = 0 := abs_eq_zero.mp (le_antisymm h1 (abs_nonneg _))
        rw [h0]; norm_num
    have hNorm_le := opNorm_le_hilbertSchmidt (fun v w => Kn v w - G v w) (S n - T) hHS_diff
      (kernel_rep_sub (hS_rep n) hTRep)
    have hInt_le : (∫ p : Vec3 × Vec3, (Kn p.1 p.2 - G p.1 p.2) ^ 2 ∂(volume.prod volume)) ≤
        (η * (2 * R) ^ 3) ^ 2 := by
      calc (∫ p, (Kn p.1 p.2 - G p.1 p.2) ^ 2 ∂(volume.prod volume))
          ≤ ∫ p, (cube3 R ×ˢ cube3 R).indicator (fun _ => η ^ 2) p ∂(volume.prod volume) :=
            integral_mono hHS_diff hDom_sq fun p => by
              have h1 := hDiff_le p.1 p.2
              by_cases hp : p ∈ cube3 R ×ˢ cube3 R
              · rw [Set.indicator_of_mem hp] at h1 ⊢
                rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
              · rw [Set.indicator_of_notMem hp] at h1 ⊢
                have h0 : Kn p.1 p.2 - G p.1 p.2 = 0 := abs_eq_zero.mp (le_antisymm h1 (abs_nonneg _))
                rw [h0]; norm_num
        _ = ((volume.prod volume) (cube3 R ×ˢ cube3 R)).toReal * η ^ 2 := by
            rw [integral_indicator hCompProd.measurableSet, setIntegral_const, smul_eq_mul,
              Measure.real_def]
        _ = (η * (2 * R) ^ 3) ^ 2 := by
            rw [Measure.prod_prod, hQ_vol, ENNReal.toReal_mul,
              ENNReal.toReal_ofReal (by positivity)]; ring
    have hSqrt_le : Real.sqrt (∫ p, (Kn p.1 p.2 - G p.1 p.2) ^ 2 ∂(volume.prod volume)) ≤
        η * (2 * R) ^ 3 := by
      calc _ ≤ Real.sqrt ((η * (2 * R) ^ 3) ^ 2) := Real.sqrt_le_sqrt hInt_le
        _ = η * (2 * R) ^ 3 := Real.sqrt_sq (by positivity)
    have hlt : η * (2 * R) ^ 3 < ε := by
      dsimp only [η]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [pow_pos (show (0 : ℝ) < 2 * R by positivity) 3]
    exact lt_of_le_of_lt (le_trans hNorm_le hSqrt_le) hlt
  exact ⟨T, isCompactOperator_of_tendsto hTend (.of_forall hS_comp), hTRep⟩

/-! ### Compactness of the operator with the kernel `K_b` on `L²(ℝ³)` -/

/-- Continuous cutoff `χ_δ(r) = min 1 (max 0 ((r - δ) / δ))` for `δ > 0`. It is `0` for `r ≤ δ` and `1` for `r ≥ 2δ`. -/
private noncomputable def diagRamp (δ r : ℝ) : ℝ :=
  min 1 (max 0 ((r - δ) / δ))

/-- For `0 < b < 2` the kernel `K_b` of (3.3) defines a compact operator on `L²(ℝ³)`: for every `f` the integral
`∫ K_b(v, w) f(w) dw` converges absolutely for almost every `v`, and it is the value of the operator (Lemma 3.1). -/
theorem carleman_operator_compact_on_L2_proof
    (b : ℝ) (hb0 : 0 < b) (hb2 : b < 2) :
    ∃ K_op : L2Vec3 →L[ℝ] L2Vec3,
      IsCompactOperator K_op ∧
      ∀ f : L2Vec3,
        (∀ᵐ v : Vec3 ∂volume, Integrable (fun w : Vec3 => carlemanKernel b v w * f w)) ∧
        (K_op f : Vec3 → ℝ) =ᵐ[volume] fun v : Vec3 => ∫ w : Vec3, carlemanKernel b v w * f w := by
  obtain ⟨⟨C_b, hCb_pos, hRow, hCol⟩, ⟨C_tail, hCt_pos, hTail⟩, ⟨C_hs, _, _, hLocalHS⟩⟩ :=
    carleman_kernel_schur_and_local_hs_proof b hb0 hb2
  -- Step 0: the full operator K_op on L²(ℝ³) by Schur's test (weightM ≥ 1, so C_b / weightM ≤ C_b)
  have hRowBdd : ∀ v : Vec3, Integrable (fun w : Vec3 => |carlemanKernel b v w|) ∧
      (∫ w : Vec3, |carlemanKernel b v w|) ≤ C_b := fun v =>
    ⟨(hRow v).1, le_trans (hRow v).2 (by
      have h1 : 1 ≤ weightM v := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by
          simp only [normSq3, dot3]; linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => mul_self_nonneg (v i)])
      exact (div_le_iff₀ (lt_of_lt_of_le zero_lt_one h1)).mpr (by nlinarith))⟩
  have hColBdd : ∀ w : Vec3, Integrable (fun v : Vec3 => |carlemanKernel b v w|) ∧
      (∫ v : Vec3, |carlemanKernel b v w|) ≤ C_b := fun w =>
    ⟨(hCol w).1, le_trans (hCol w).2 (by
      have h1 : 1 ≤ weightM w := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by
          simp only [normSq3, dot3]; linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => mul_self_nonneg (w i)])
      exact (div_le_iff₀ (lt_of_lt_of_le zero_lt_one h1)).mpr (by nlinarith))⟩
  have hKmeas : Measurable (fun p : Vec3 × Vec3 => carlemanKernel b p.1 p.2) := by
    unfold carlemanKernel
    have hdiag : MeasurableSet {p : Vec3 × Vec3 | p.1 = p.2} :=
      measurableSet_eq_fun measurable_fst measurable_snd
    refine Measurable.ite hdiag measurable_const ?_
    have hsub : Measurable (fun p : Vec3 × Vec3 => sub3 p.1 p.2) :=
      Measurable.of_eval fun i => ((measurable_pi_apply i).comp measurable_fst).sub
        ((measurable_pi_apply i).comp measurable_snd)
    have hnorm : Measurable (fun v : Vec3 => norm3 v) := by unfold norm3 normSq3 dot3; fun_prop
    have hr : Measurable (fun p : Vec3 × Vec3 => norm3 (sub3 p.1 p.2)) := hnorm.comp hsub
    have hn : Measurable (fun p : Vec3 × Vec3 => smul3 (norm3 (sub3 p.1 p.2))⁻¹ (sub3 p.1 p.2)) :=
      Measurable.of_eval fun i => hr.inv.mul ((measurable_pi_apply i).comp hsub)
    have hdot : Measurable (fun q : Vec3 × Vec3 => dot3 q.1 q.2) := by
      unfold dot3; refine Finset.measurable_sum _ fun i _ => ?_
      exact ((measurable_pi_apply i).comp measurable_fst).mul ((measurable_pi_apply i).comp measurable_snd)
    have hM : Measurable (fun v : Vec3 => unitMaxwellian v) := by
      unfold unitMaxwellian normSq3 dot3; fun_prop
    exact ((measurable_const.div (measurable_const.mul hr)).mul
      (Real.measurable_exp.comp
        ((((measurable_const.mul ((hdot.comp (measurable_fst.prodMk hn)).pow_const 2)).add
          (measurable_const.mul ((hdot.comp (measurable_snd.prodMk hn)).pow_const 2))).div_const 4).neg))).sub
      (((measurable_const.mul hr).mul ((hM.comp measurable_fst).pow_const _)).mul
        ((hM.comp measurable_snd).pow_const _))
  obtain ⟨K_op, _, hK_rep⟩ := schur_integral_op_exists (carlemanKernel b) C_b C_b
    hCb_pos.le hCb_pos.le hKmeas hRowBdd hColBdd
  -- Step 1: for R ≥ 1 the operator with the kernel cut off to the cube Q_R is compact, as a limit of operators with
  -- a continuous cutoff at δ = 1/(m+1) → 0
  have hCubeOpCompact : ∀ R : ℝ, 1 ≤ R →
      ∃ T_R : L2Vec3 →L[ℝ] L2Vec3,
        IsCompactOperator T_R ∧
        ∀ f : L2Vec3,
          (∀ᵐ v : Vec3 ∂volume,
            Integrable (fun w : Vec3 => (if v ∈ cube3 R ∧ w ∈ cube3 R then carlemanKernel b v w else 0) * f w)) ∧
          (T_R f : Vec3 → ℝ) =ᵐ[volume] fun v : Vec3 =>
            ∫ w : Vec3, (if v ∈ cube3 R ∧ w ∈ cube3 R then carlemanKernel b v w else 0) * f w := by
    intro R hR1
    set KR : Vec3 → Vec3 → ℝ := fun v w => if v ∈ cube3 R ∧ w ∈ cube3 R then carlemanKernel b v w else 0
    have hKR_meas : Measurable (fun p : Vec3 × Vec3 => KR p.1 p.2) :=
      Measurable.ite ((measurableSet_cube3 R).prod (measurableSet_cube3 R)) hKmeas measurable_const
    have hKR_le : ∀ v w, |KR v w| ≤ |carlemanKernel b v w| := fun v w => by
      dsimp only [KR]; split_ifs <;> simp
    obtain ⟨T_R, _, hTR_rep⟩ := schur_integral_op_exists KR C_b C_b hCb_pos.le hCb_pos.le hKR_meas
      (fun v => ⟨(hRowBdd v).1.mono' ((hKR_meas.comp ((measurable_const (a := v)).prodMk measurable_id)).norm).aestronglyMeasurable
          (.of_forall fun w => by rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hKR_le v w),
        le_trans (integral_mono ((hRowBdd v).1.mono'
          ((hKR_meas.comp ((measurable_const (a := v)).prodMk measurable_id)).norm).aestronglyMeasurable
          (.of_forall fun w => by rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hKR_le v w))
          (hRowBdd v).1 (hKR_le v)) (hRowBdd v).2⟩)
      (fun w => ⟨(hColBdd w).1.mono' ((hKR_meas.comp (measurable_id.prodMk (measurable_const (a := w)))).norm).aestronglyMeasurable
          (.of_forall fun v => by rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hKR_le v w),
        le_trans (integral_mono ((hColBdd w).1.mono'
          ((hKR_meas.comp (measurable_id.prodMk (measurable_const (a := w)))).norm).aestronglyMeasurable
          (.of_forall fun v => by rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hKR_le v w))
          (hColBdd w).1 (fun v => hKR_le v w)) (hColBdd w).2⟩)
    -- Cube Q_R ⊆ ball(0, 2 R), so KR² is integrable by hLocalHS (2 * R)
    have hKR_HS : Integrable (fun p : Vec3 × Vec3 => (KR p.1 p.2) ^ 2) (volume.prod volume) := by
      have hB : Integrable (fun p : Vec3 × Vec3 => (carlemanKernelTrunc b (2 * R) p.1 p.2) ^ 2)
          (volume.prod volume) := hLocalHS (2 * R) (by linarith)
      refine hB.mono' (hKR_meas.pow_const 2).aestronglyMeasurable (.of_forall fun p => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hcube_ball : ∀ v : Vec3, v ∈ cube3 R → norm3 v ≤ 2 * R := fun v hv => by
        unfold norm3 normSq3 dot3
        have hc : ∀ i : Fin 3, (v i) ^ 2 ≤ R ^ 2 := fun i => by
          have h1 := hv i; nlinarith [h1.1, h1.2]
        have hsum : v 0 * v 0 + v 1 * v 1 + v 2 * v 2 ≤ (2 * R) ^ 2 := by
          have := hc 0; have := hc 1; have := hc 2; nlinarith [sq_nonneg R]
        calc Real.sqrt (∑ i : Fin 3, v i * v i)
            ≤ Real.sqrt ((2 * R) ^ 2) := by
              apply Real.sqrt_le_sqrt; simpa [Fin.sum_univ_three] using hsum
          _ = 2 * R := Real.sqrt_sq (by linarith)
      dsimp only [KR]; unfold carlemanKernelTrunc
      by_cases hp : p.1 ∈ cube3 R ∧ p.2 ∈ cube3 R
      · simp [hp, hcube_ball p.1 hp.1, hcube_ball p.2 hp.2]
      · simp only [hp, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        split_ifs <;> positivity
    -- For each m : ℕ, set δ_m = 1 / (m + 1) and G_m(v, w) = diagRamp δ_m (norm3 (v - w)) * KR v w
    let δ : ℕ → ℝ := fun m => ((m + 1 : ℕ) : ℝ)⁻¹
    let G : ℕ → Vec3 → Vec3 → ℝ := fun m v w => diagRamp (δ m) (norm3 (sub3 v w)) * KR v w
    have hG_cont : ∀ m : ℕ, ContinuousOn (fun p : Vec3 × Vec3 => G m p.1 p.2) (cube3 R ×ˢ cube3 R) := by
      intro m
      have hδ_pos : 0 < δ m := by dsimp only [δ]; positivity
      have hnorm_cont : Continuous (fun p : Vec3 × Vec3 => norm3 (sub3 p.1 p.2)) := by
        unfold norm3 normSq3 dot3 sub3; fun_prop
      have hramp_cont : Continuous (fun p : Vec3 × Vec3 => diagRamp (δ m) (norm3 (sub3 p.1 p.2))) := by
        unfold diagRamp; fun_prop
      -- On Q_R × Q_R, G m agrees with a globally continuous function (0 whenever |v - w| < δ m)
      have hcont_at : ∀ p ∈ cube3 R ×ˢ cube3 R,
          ContinuousWithinAt (fun q : Vec3 × Vec3 => G m q.1 q.2) (cube3 R ×ˢ cube3 R) p := by
        intro p hp
        by_cases hlt : norm3 (sub3 p.1 p.2) < δ m
        · -- Open neighborhood U = {q | norm3 (q.1 - q.2) < δ m} where G m = 0
          have hU : {q : Vec3 × Vec3 | norm3 (sub3 q.1 q.2) < δ m} ∈ 𝓝 p :=
            (isOpen_lt hnorm_cont continuous_const).mem_nhds hlt
          have hzero : (fun q : Vec3 × Vec3 => G m q.1 q.2) =ᶠ[𝓝 p] fun _ => 0 := by
            filter_upwards [hU] with q hq
            have hle : (norm3 (sub3 q.1 q.2) - δ m) / δ m ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg (by linarith) hδ_pos.le
            have hr0 : diagRamp (δ m) (norm3 (sub3 q.1 q.2)) = 0 := by
              unfold diagRamp; rw [max_eq_left hle]; norm_num
            simp [G, hr0]
          exact (continuousAt_const.congr hzero.symm).continuousWithinAt
        · push Not at hlt
          -- On |p.1 - p.2| ≥ δ m > 0, norm3 (q.1 - q.2) > 0 on a neighborhood of p, so carlemanKernel b is continuous there
          have hpos : 0 < norm3 (sub3 p.1 p.2) := lt_of_lt_of_le hδ_pos hlt
          have hU : {q : Vec3 × Vec3 | 0 < norm3 (sub3 q.1 q.2)} ∈ 𝓝 p :=
            (isOpen_lt continuous_const hnorm_cont).mem_nhds hpos
          -- Explicit continuous formula F agreeing with G m on (Q_R × Q_R) ∩ U
          let F : Vec3 × Vec3 → ℝ := fun q =>
            let r := norm3 (sub3 q.1 q.2)
            let n := smul3 r⁻¹ (sub3 q.1 q.2)
            diagRamp (δ m) r *
              ((2 / (Real.sqrt (2 * Real.pi) * r)) *
                Real.exp (-((b * (dot3 q.1 n) ^ 2 + (2 - b) * (dot3 q.2 n) ^ 2) / 4)) -
              Real.pi * r * (unitMaxwellian q.1) ^ (b / 2) * (unitMaxwellian q.2) ^ (1 - b / 2))
          have hF_cont : ContinuousAt F p := by
            have hr_ne : norm3 (sub3 p.1 p.2) ≠ 0 := hpos.ne'
            have hM_pos : ∀ v : Vec3, 0 < unitMaxwellian v := fun v => by unfold unitMaxwellian; positivity
            have hM_cont : Continuous (fun v : Vec3 => unitMaxwellian v) := by
              unfold unitMaxwellian normSq3 dot3; fun_prop
            have hsub_cont : Continuous (fun q : Vec3 × Vec3 => sub3 q.1 q.2) :=
              continuous_pi fun i => (continuous_apply i).comp continuous_fst |>.sub
                ((continuous_apply i).comp continuous_snd)
            have hn_cont : ContinuousAt (fun q : Vec3 × Vec3 => smul3 (norm3 (sub3 q.1 q.2))⁻¹ (sub3 q.1 q.2)) p :=
              continuousAt_pi.mpr fun i =>
                ((hnorm_cont.continuousAt.inv₀ hr_ne).mul ((continuous_apply i).comp hsub_cont).continuousAt)
            have hdot_cont : ∀ g : Vec3 × Vec3 → Vec3, ContinuousAt g p →
                ContinuousAt (fun q => dot3 (g q) (smul3 (norm3 (sub3 q.1 q.2))⁻¹ (sub3 q.1 q.2))) p := by
              intro g hg
              unfold dot3
              simp only [Fin.sum_univ_three]
              exact ((((continuous_apply 0).continuousAt.comp hg).mul ((continuous_apply 0).continuousAt.comp hn_cont)).add
                (((continuous_apply 1).continuousAt.comp hg).mul ((continuous_apply 1).continuousAt.comp hn_cont))).add
                (((continuous_apply 2).continuousAt.comp hg).mul ((continuous_apply 2).continuousAt.comp hn_cont))
            have hdenom_ne : Real.sqrt (2 * Real.pi) * norm3 (sub3 p.1 p.2) ≠ 0 :=
              mul_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne' hr_ne
            have ht1 : ContinuousAt (fun q : Vec3 × Vec3 =>
                (2 / (Real.sqrt (2 * Real.pi) * norm3 (sub3 q.1 q.2))) *
                  Real.exp (-((b * (dot3 q.1 (smul3 (norm3 (sub3 q.1 q.2))⁻¹ (sub3 q.1 q.2))) ^ 2 +
                    (2 - b) * (dot3 q.2 (smul3 (norm3 (sub3 q.1 q.2))⁻¹ (sub3 q.1 q.2))) ^ 2) / 4))) p := by
              refine (continuousAt_const.div (continuousAt_const.mul hnorm_cont.continuousAt) hdenom_ne).mul ?_
              refine Real.continuous_exp.continuousAt.comp ?_
              exact (((continuousAt_const.mul ((hdot_cont Prod.fst continuous_fst.continuousAt).pow 2)).add
                (continuousAt_const.mul ((hdot_cont Prod.snd continuous_snd.continuousAt).pow 2))).div_const 4).neg
            have ht2 : ContinuousAt (fun q : Vec3 × Vec3 =>
                Real.pi * norm3 (sub3 q.1 q.2) * (unitMaxwellian q.1) ^ (b / 2) *
                  (unitMaxwellian q.2) ^ (1 - b / 2)) p :=
              (((continuousAt_const.mul hnorm_cont.continuousAt).mul
                (((hM_cont.comp continuous_fst).continuousAt).rpow_const (Or.inl (hM_pos p.1).ne'))).mul
                (((hM_cont.comp continuous_snd).continuousAt).rpow_const (Or.inl (hM_pos p.2).ne')))
            exact hramp_cont.continuousAt.mul (ht1.sub ht2)
          have heq : (fun q : Vec3 × Vec3 => G m q.1 q.2) =ᶠ[𝓝[cube3 R ×ˢ cube3 R] p] F := by
            filter_upwards [nhdsWithin_le_nhds hU, self_mem_nhdsWithin] with q hq hqmem
            have hqne : q.1 ≠ q.2 := by
              intro heq; rw [heq] at hq
              have : norm3 (sub3 q.2 q.2) = 0 := by simp [norm3, normSq3, dot3, sub3]
              linarith
            simp only [G, KR, hqmem.1, hqmem.2, and_self, ↓reduceIte, carlemanKernel, hqne, F]
          exact hF_cont.continuousWithinAt.congr_of_eventuallyEq heq (by
            have hpne : p.1 ≠ p.2 := by
              intro heq; rw [heq] at hpos
              have : norm3 (sub3 p.2 p.2) = 0 := by simp [norm3, normSq3, dot3, sub3]
              linarith
            simp only [G, KR, hp.1, hp.2, and_self, ↓reduceIte, carlemanKernel, hpne, F])
      exact hcont_at
    have hGm_ex : ∀ m : ℕ, ∃ T_m : L2Vec3 →L[ℝ] L2Vec3,
        IsCompactOperator T_m ∧
        ∀ f : L2Vec3,
          (∀ᵐ v : Vec3 ∂volume, Integrable (fun w : Vec3 => G m v w * f w)) ∧
          (T_m f : Vec3 → ℝ) =ᵐ[volume] fun v : Vec3 => ∫ w : Vec3, G m v w * f w :=
      fun m => continuous_cube_kernel_compact R (by linarith) (G m) (hG_cont m)
        (fun v w h => by simp [G, KR, h])
    choose Tm hTm_comp hTm_rep using hGm_ex
    -- Tm → T_R in operator norm by the Hilbert-Schmidt bound and dominated convergence as m → ∞
    have hTend_R : Tendsto Tm atTop (nhds T_R) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hramp_bds : ∀ m r, 0 ≤ diagRamp (δ m) r ∧ diagRamp (δ m) r ≤ 1 := fun m r =>
        ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
      have hDiff_int : ∀ m : ℕ,
          Integrable (fun p : Vec3 × Vec3 => (G m p.1 p.2 - KR p.1 p.2) ^ 2) (volume.prod volume) := by
        intro m
        have hGm_meas : Measurable (fun p : Vec3 × Vec3 => G m p.1 p.2) := by
          have hm1 : Measurable (fun p : Vec3 × Vec3 => norm3 (sub3 p.1 p.2)) := by
            unfold norm3 normSq3 dot3 sub3; fun_prop
          exact ((measurable_const.min (measurable_const.max ((hm1.sub measurable_const).div_const _))).mul hKR_meas)
        refine hKR_HS.mono' ((hGm_meas.sub hKR_meas).pow_const 2).aestronglyMeasurable (.of_forall fun p => ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have h01 := hramp_bds m (norm3 (sub3 p.1 p.2))
        have heq : G m p.1 p.2 - KR p.1 p.2 = (diagRamp (δ m) (norm3 (sub3 p.1 p.2)) - 1) * KR p.1 p.2 := by
          dsimp only [G]; ring
        rw [heq, mul_pow]
        have hsq1 : (diagRamp (δ m) (norm3 (sub3 p.1 p.2)) - 1) ^ 2 ≤ 1 := by nlinarith [h01.1, h01.2]
        nlinarith [sq_nonneg (KR p.1 p.2)]
      have hInt_tend : Tendsto
          (fun m : ℕ => ∫ p : Vec3 × Vec3, (G m p.1 p.2 - KR p.1 p.2) ^ 2 ∂(volume.prod volume))
          atTop (nhds 0) := by
        have h0 : (0 : ℝ) = ∫ _ : Vec3 × Vec3, (0 : ℝ) ∂(volume.prod volume) := by simp
        rw [h0]
        refine tendsto_integral_of_dominated_convergence (fun p : Vec3 × Vec3 => (KR p.1 p.2) ^ 2)
          (fun m => (hDiff_int m).aestronglyMeasurable) hKR_HS
          (fun m => .of_forall fun p => by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            have h01 := hramp_bds m (norm3 (sub3 p.1 p.2))
            have heq : G m p.1 p.2 - KR p.1 p.2 = (diagRamp (δ m) (norm3 (sub3 p.1 p.2)) - 1) * KR p.1 p.2 := by
              dsimp only [G]; ring
            rw [heq, mul_pow]
            have hsq1 : (diagRamp (δ m) (norm3 (sub3 p.1 p.2)) - 1) ^ 2 ≤ 1 := by nlinarith [h01.1, h01.2]
            nlinarith [sq_nonneg (KR p.1 p.2)])
          (.of_forall fun p => ?_)
        by_cases hp : p.1 = p.2
        · have hKR0 : KR p.1 p.2 = 0 := by simp [KR, carlemanKernel, hp]
          simp [G, hKR0]
        · have hr_pos : 0 < norm3 (sub3 p.1 p.2) := by
            have hne : sub3 p.1 p.2 ≠ 0 := fun h => hp (funext fun i => by
              have hi := congrFun h i; simp [sub3] at hi; linarith)
            have hsq : 0 < normSq3 (sub3 p.1 p.2) := by
              by_contra hle; push Not at hle
              have h0 : normSq3 (sub3 p.1 p.2) = 0 :=
                le_antisymm hle (by simp only [normSq3, dot3]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _)
              apply hne; funext i; simp only [normSq3, dot3, Fin.sum_univ_three] at h0
              fin_cases i
              · change sub3 p.1 p.2 0 = 0; nlinarith [sq_nonneg (sub3 p.1 p.2 0), sq_nonneg (sub3 p.1 p.2 1), sq_nonneg (sub3 p.1 p.2 2)]
              · change sub3 p.1 p.2 1 = 0; nlinarith [sq_nonneg (sub3 p.1 p.2 0), sq_nonneg (sub3 p.1 p.2 1), sq_nonneg (sub3 p.1 p.2 2)]
              · change sub3 p.1 p.2 2 = 0; nlinarith [sq_nonneg (sub3 p.1 p.2 0), sq_nonneg (sub3 p.1 p.2 1), sq_nonneg (sub3 p.1 p.2 2)]
            exact Real.sqrt_pos.mpr hsq
          obtain ⟨M0, hM0⟩ := exists_nat_gt (2 / norm3 (sub3 p.1 p.2))
          refine tendsto_atTop_of_eventually_const (i₀ := M0) fun m hm => ?_
          have h2δ : 2 * δ m ≤ norm3 (sub3 p.1 p.2) := by
            dsimp only [δ]
            have hm1 : 2 / norm3 (sub3 p.1 p.2) < ((m + 1 : ℕ) : ℝ) := by
              have : (M0 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm; push_cast; linarith
            rw [show 2 * (((m + 1 : ℕ) : ℝ))⁻¹ = 2 / ((m + 1 : ℕ) : ℝ) by ring,
              div_le_iff₀ (by positivity)]
            have := (div_lt_iff₀ hr_pos).mp hm1; linarith
          have hr1 : diagRamp (δ m) (norm3 (sub3 p.1 p.2)) = 1 := by
            unfold diagRamp
            have hge1 : 1 ≤ (norm3 (sub3 p.1 p.2) - δ m) / δ m := by
              rw [le_div_iff₀ (by dsimp only [δ]; positivity)]; linarith
            rw [max_eq_right (by linarith), min_eq_left hge1]
          simp [G, hr1]
      have hSqrtTend : Tendsto
          (fun m : ℕ => Real.sqrt (∫ p : Vec3 × Vec3, (G m p.1 p.2 - KR p.1 p.2) ^ 2 ∂(volume.prod volume)))
          atTop (nhds 0) := by
        have h := (Real.continuous_sqrt.tendsto 0).comp hInt_tend
        rw [Real.sqrt_zero] at h; exact h
      refine squeeze_zero (fun m => norm_nonneg _)
        (fun m => opNorm_le_hilbertSchmidt (fun v w => G m v w - KR v w) (Tm m - T_R)
          (hDiff_int m) (kernel_rep_sub (hTm_rep m) hTR_rep))
        hSqrtTend
    exact ⟨T_R, isCompactOperator_of_tendsto hTend_R (.of_forall hTm_comp), hTR_rep⟩
  -- Step 2: for R_n = n + 1 the operators T_{R_n} converge to K_op in operator norm, by the two tail bounds
  have hSeq_ex : ∀ n : ℕ, ∃ T_n : L2Vec3 →L[ℝ] L2Vec3,
      IsCompactOperator T_n ∧
      ∀ f : L2Vec3,
        (∀ᵐ v : Vec3 ∂volume,
          Integrable (fun w : Vec3 =>
            (if v ∈ cube3 ((n + 1 : ℕ) : ℝ) ∧ w ∈ cube3 ((n + 1 : ℕ) : ℝ) then carlemanKernel b v w else 0) * f w)) ∧
        (T_n f : Vec3 → ℝ) =ᵐ[volume] fun v : Vec3 =>
          ∫ w : Vec3, (if v ∈ cube3 ((n + 1 : ℕ) : ℝ) ∧ w ∈ cube3 ((n + 1 : ℕ) : ℝ) then carlemanKernel b v w else 0) * f w :=
    fun n => hCubeOpCompact ((n + 1 : ℕ) : ℝ) (by exact_mod_cast Nat.succ_pos n)
  choose Tn hTn_comp hTn_rep using hSeq_ex
  have hTend_full : Tendsto Tn atTop (nhds K_op) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hBound_n : ∀ n : ℕ, ‖Tn n - K_op‖ ≤ C_tail / Real.sqrt (1 + (((n + 1 : ℕ) : ℝ)) ^ 2) := by
      intro n
      set R : ℝ := ((n + 1 : ℕ) : ℝ)
      have hR1 : 1 ≤ R := by dsimp only [R]; exact_mod_cast Nat.succ_pos n
      set D : Vec3 → Vec3 → ℝ := fun v w =>
        (if v ∈ cube3 R ∧ w ∈ cube3 R then carlemanKernel b v w else 0) - carlemanKernel b v w
      -- Ball B(0, R) ⊆ cube3 R, so |D v w| ≤ |carlemanKernelTail b R v w|
      have hball_sub_cube : ∀ v : Vec3, norm3 v ≤ R → v ∈ cube3 R := fun v hv i => by
        have hsq : (v i) ^ 2 ≤ normSq3 v := by
          simp only [normSq3, dot3, Fin.sum_univ_three]
          fin_cases i
          · change (v 0) ^ 2 ≤ _; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
          · change (v 1) ^ 2 ≤ _; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
          · change (v 2) ^ 2 ≤ _; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
        have hle : (v i) ^ 2 ≤ R ^ 2 := by
          have hnsq_nn : 0 ≤ normSq3 v := by
            simp only [normSq3, dot3]; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
          have hsqn : normSq3 v = (norm3 v) ^ 2 := (Real.sq_sqrt hnsq_nn).symm
          have hnv_nn : 0 ≤ norm3 v := Real.sqrt_nonneg _
          rw [hsqn] at hsq; nlinarith
        exact abs_le.mp (abs_le_of_sq_le_sq hle (by linarith))
      have hD_le_tail : ∀ v w : Vec3, |D v w| ≤ |carlemanKernelTail b R v w| := by
        intro v w
        dsimp only [D]; unfold carlemanKernelTail carlemanKernelTrunc
        by_cases h1 : norm3 v ≤ R ∧ norm3 w ≤ R
        · have hc : v ∈ cube3 R ∧ w ∈ cube3 R := ⟨hball_sub_cube v h1.1, hball_sub_cube w h1.2⟩
          simp [h1, hc]
        · by_cases hc : v ∈ cube3 R ∧ w ∈ cube3 R
          · simp [h1, hc]
          · simp [h1, hc]
      have hD_meas : Measurable (fun p : Vec3 × Vec3 => D p.1 p.2) :=
        (Measurable.ite ((measurableSet_cube3 R).prod (measurableSet_cube3 R)) hKmeas measurable_const).sub hKmeas
      set B_R : ℝ := C_tail / Real.sqrt (1 + R ^ 2)
      have hBR_nn : 0 ≤ B_R := by dsimp only [B_R]; positivity
      have hRowD : ∀ v : Vec3, Integrable (fun w : Vec3 => |D v w|) ∧ (∫ w : Vec3, |D v w|) ≤ B_R := by
        intro v
        have ht := (hTail R hR1).1 v
        have hint : Integrable (fun w : Vec3 => |D v w|) :=
          ht.1.mono' ((hD_meas.comp ((measurable_const (a := v)).prodMk measurable_id)).norm).aestronglyMeasurable
            (.of_forall fun w => by rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hD_le_tail v w)
        exact ⟨hint, le_trans (integral_mono hint ht.1 (hD_le_tail v)) ht.2⟩
      have hColD : ∀ w : Vec3, Integrable (fun v : Vec3 => |D v w|) ∧ (∫ v : Vec3, |D v w|) ≤ B_R := by
        intro w
        have ht := (hTail R hR1).2 w
        have hint : Integrable (fun v : Vec3 => |D v w|) :=
          ht.1.mono' ((hD_meas.comp (measurable_id.prodMk (measurable_const (a := w)))).norm).aestronglyMeasurable
            (.of_forall fun v => by rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hD_le_tail v w)
        exact ⟨hint, le_trans (integral_mono hint ht.1 (fun v => hD_le_tail v w)) ht.2⟩
      obtain ⟨T_diff, hTdiff_norm, hTdiff_rep⟩ :=
        schur_integral_op_exists D B_R B_R hBR_nn hBR_nn hD_meas hRowD hColD
      have hEqOp : Tn n - K_op = T_diff := by
        ext1 f
        apply Lp.ext_iff.mpr
        have hsub := kernel_rep_sub (hTn_rep n) hK_rep f
        filter_upwards [hsub.2, (hTdiff_rep f).2] with v hv1 hv2
        rw [hv1, hv2]
      rw [hEqOp]
      calc ‖T_diff‖ ≤ Real.sqrt (B_R * B_R) := hTdiff_norm
        _ = B_R := Real.sqrt_mul_self hBR_nn
    have hUpper_tend : Tendsto (fun n : ℕ => C_tail / Real.sqrt (1 + (((n + 1 : ℕ) : ℝ)) ^ 2))
        atTop (nhds 0) := by
      refine squeeze_zero (fun n => by positivity) (fun n => ?_)
        (by simpa [mul_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat :
          Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0)).const_mul C_tail)
      have hle : ((n : ℝ) + 1) ≤ Real.sqrt (1 + (((n + 1 : ℕ) : ℝ)) ^ 2) := by
        have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        calc (n : ℝ) + 1 = Real.sqrt (((n : ℝ) + 1) ^ 2) := (Real.sqrt_sq (by positivity)).symm
          _ ≤ Real.sqrt (1 + ((n : ℝ) + 1) ^ 2) := Real.sqrt_le_sqrt (by linarith)
      have hpos : 0 < (n : ℝ) + 1 := by positivity
      calc C_tail / Real.sqrt (1 + (((n + 1 : ℕ) : ℝ)) ^ 2)
          ≤ C_tail / ((n : ℝ) + 1) := div_le_div_of_nonneg_left hCt_pos.le hpos hle
        _ = C_tail * (1 / ((n : ℝ) + 1)) := by ring
        _ = C_tail * ((n : ℝ) + 1)⁻¹ := by rw [one_div]
    exact squeeze_zero (fun n => norm_nonneg _) hBound_n hUpper_tend
  exact ⟨K_op, isCompactOperator_of_tendsto hTend_full (.of_forall hTn_comp), hK_rep⟩

end HardSphereFluctuations.Proofs
