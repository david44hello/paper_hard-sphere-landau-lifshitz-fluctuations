-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.AdjointCommon
public import HardSphereFluctuations.Proofs.CarlemanAndSpeed
public import HardSphereFluctuations.Proofs.CarlemanCollisionIdentity
public import HardSphereFluctuations.Proofs.OperatorAndBackground
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

@[expose] public section

namespace HardSphereFluctuations.Lemma62.Spaces

open scoped BigOperators
open MeasureTheory Set HardSphereFluctuations.Lemma62

/-! ### 1. Basic Positivity, Continuity, and Weight Bounds -/

lemma normSq3_nonneg (v : Vec3) : 0 ≤ normSq3 v := by
  unfold normSq3 dot3
  exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (v i))

lemma norm3_nonneg (v : Vec3) : 0 ≤ norm3 v :=
  Real.sqrt_nonneg _

lemma norm3_eq_eucNorm (v : Vec3) : norm3 v = ‖WithLp.toLp 2 v‖ := by
  rw [EuclideanSpace.norm_eq]
  unfold norm3 normSq3 dot3
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs, sq_abs, sq]

lemma norm3_sub_le (u v w : Vec3) : |norm3 (sub3 u w) - norm3 (sub3 v w)| ≤ norm3 (sub3 u v) := by
  have hsub : ∀ a b : Vec3, norm3 (sub3 a b) = ‖WithLp.toLp 2 a - WithLp.toLp 2 b‖ := by
    intro a b
    rw [norm3_eq_eucNorm]
    congr 1
  rw [hsub u w, hsub v w, hsub u v]
  simpa [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (WithLp.toLp 2 u - WithLp.toLp 2 w)
    (WithLp.toLp 2 v - WithLp.toLp 2 w)

lemma continuous_unitMaxwellian : Continuous unitMaxwellian := by
  unfold unitMaxwellian normSq3 dot3
  fun_prop

lemma unitMaxwellian_pos (v : Vec3) : 0 < unitMaxwellian v := by
  unfold unitMaxwellian
  positivity

lemma unitMaxwellian_le_one (v : Vec3) : unitMaxwellian v ≤ 1 := by
  unfold unitMaxwellian
  have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have h1 : (2 * Real.pi) ^ (-(3 : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hpi (by norm_num)
  have h2 : Real.exp (-(normSq3 v) / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [normSq3_nonneg v])
  calc
    (2 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (-(normSq3 v) / 2)
      ≤ 1 * 1 := mul_le_mul h1 h2 (Real.exp_nonneg _) zero_le_one
    _ = 1 := one_mul 1

lemma continuous_halfMaxwellian : Continuous halfMaxwellian :=
  continuous_unitMaxwellian.sqrt

lemma halfMaxwellian_pos (v : Vec3) : 0 < halfMaxwellian v :=
  Real.sqrt_pos.mpr (unitMaxwellian_pos v)

lemma halfMaxwellian_sq (v : Vec3) : (halfMaxwellian v) ^ 2 = unitMaxwellian v :=
  Real.sq_sqrt (unitMaxwellian_pos v).le

lemma unitMaxwellian_le_halfMaxwellian (v : Vec3) : unitMaxwellian v ≤ halfMaxwellian v := by
  have hpos := unitMaxwellian_pos v
  have hle1 := unitMaxwellian_le_one v
  calc
    unitMaxwellian v = Real.sqrt (unitMaxwellian v) * Real.sqrt (unitMaxwellian v) :=
      (Real.mul_self_sqrt hpos.le).symm
    _ ≤ Real.sqrt (unitMaxwellian v) * 1 := by
      gcongr
      exact Real.sqrt_le_one.mpr hle1
    _ = halfMaxwellian v := mul_one _

lemma weightM_ge_one (v : Vec3) : 1 ≤ weightM v := by
  unfold weightM
  exact Real.one_le_sqrt.mpr (by linarith [normSq3_nonneg v])

lemma collisionFreq_pos (v : Vec3) : 0 < collisionFreq v := by
  obtain ⟨c₁, _, hc₁, _, hcomp⟩ := Proofs.collision_freq_comparable_proof
  exact lt_of_lt_of_le (by nlinarith [weightM_ge_one v]) (hcomp v).1

lemma collisionFreq_lower_bound :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ v : Vec3, c₁ ≤ collisionFreq v := by
  obtain ⟨c₁, _, hc₁, _, hcomp⟩ := Proofs.collision_freq_comparable_proof
  exact ⟨c₁, hc₁, fun v => (by nlinarith [weightM_ge_one v] : c₁ ≤ c₁ * weightM v).trans (hcomp v).1⟩

lemma integrable_unitMaxwellian : Integrable unitMaxwellian (volume : Measure Vec3) := by
  have h1D : Integrable (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by norm_num)
  have hProd : Integrable (fun v : Vec3 => ∏ i : Fin 3, Real.exp (-(1 / 2 : ℝ) * (v i) ^ 2)) volume :=
    Integrable.fintype_prod (f := fun (_ : Fin 3) (x : ℝ) => Real.exp (-(1 / 2 : ℝ) * x ^ 2))
      (fun _ => h1D)
  refine (hProd.const_mul ((2 * Real.pi) ^ (-(3 : ℝ) / 2))).congr (ae_of_all _ fun v => ?_)
  dsimp only
  unfold unitMaxwellian normSq3 dot3
  congr 1
  rw [← Real.exp_sum]
  congr 1
  simp [Fin.sum_univ_three]
  ring

lemma integrable_norm3_sub_unitMaxwellian (u : Vec3) :
    Integrable (fun w : Vec3 => Real.pi * norm3 (sub3 u w) * unitMaxwellian w) volume := by
  have h1D : Integrable (fun x : ℝ => Real.exp (-(1 / 4 : ℝ) * x ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by norm_num)
  have hProd : Integrable (fun w : Vec3 => ∏ i : Fin 3, Real.exp (-(1 / 4 : ℝ) * (w i) ^ 2)) volume :=
    Integrable.fintype_prod (f := fun (_ : Fin 3) (x : ℝ) => Real.exp (-(1 / 4 : ℝ) * x ^ 2))
      (fun _ => h1D)
  have hDom : Integrable (fun w : Vec3 =>
      Real.pi * (norm3 u + 2) * (2 * Real.pi) ^ (-(3 : ℝ) / 2) *
        ∏ i : Fin 3, Real.exp (-(1 / 4 : ℝ) * (w i) ^ 2)) volume :=
    hProd.const_mul _
  refine hDom.mono' ?_ (ae_of_all _ fun w => ?_)
  · refine Continuous.aestronglyMeasurable ?_
    have hcont : Continuous (fun w : Vec3 => norm3 (sub3 u w)) := by
      unfold norm3 normSq3 dot3 sub3
      fun_prop
    exact (continuous_const.mul hcont).mul continuous_unitMaxwellian
  · rw [Real.norm_eq_abs, abs_of_nonneg (by
      exact mul_nonneg (mul_nonneg Real.pi_pos.le (norm3_nonneg _)) (unitMaxwellian_pos w).le)]
    have htri : norm3 (sub3 u w) ≤ norm3 u + norm3 w := by
      have h := norm3_sub_le u 0 w
      have h0 : norm3 (sub3 0 w) = norm3 w := by
        unfold norm3 normSq3 dot3 sub3
        congr 1; exact Finset.sum_congr rfl fun i _ => by simp
      have hu0 : sub3 u 0 = u := by funext i; simp [sub3]
      rw [h0, hu0, abs_le] at h
      linarith
    have hexp_bound : norm3 w * Real.exp (-(normSq3 w) / 4) ≤ 2 := by
      have hsq : norm3 w ^ 2 = normSq3 w := Real.sq_sqrt (normSq3_nonneg w)
      have hle : 1 + normSq3 w / 4 ≤ Real.exp (normSq3 w / 4) := by
        linarith [Real.add_one_le_exp (normSq3 w / 4)]
      have hpos : 0 < Real.exp (normSq3 w / 4) := Real.exp_pos _
      rw [show -(normSq3 w) / 4 = -(normSq3 w / 4) by ring, Real.exp_neg, ← div_eq_mul_inv,
        div_le_iff₀ hpos]
      have hn : norm3 w ≤ 1 + normSq3 w / 4 := by
        nlinarith [sq_nonneg (norm3 w - 2), hsq]
      linarith
    have hprod_eq : (∏ i : Fin 3, Real.exp (-(1 / 4 : ℝ) * (w i) ^ 2)) =
        Real.exp (-(normSq3 w) / 4) := by
      rw [← Real.exp_sum]
      congr 1
      unfold normSq3 dot3
      simp [Fin.sum_univ_three]
      ring
    rw [hprod_eq]
    unfold unitMaxwellian
    have hsplit : Real.exp (-(normSq3 w) / 2) =
        Real.exp (-(normSq3 w) / 4) * Real.exp (-(normSq3 w) / 4) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit]
    have hle1 : Real.exp (-(normSq3 w) / 4) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [normSq3_nonneg w])
    have hcore : norm3 (sub3 u w) * Real.exp (-(normSq3 w) / 4) ≤ norm3 u + 2 := by
      calc
        norm3 (sub3 u w) * Real.exp (-(normSq3 w) / 4)
          ≤ (norm3 u + norm3 w) * Real.exp (-(normSq3 w) / 4) := by
            gcongr
        _ = norm3 u * Real.exp (-(normSq3 w) / 4) + norm3 w * Real.exp (-(normSq3 w) / 4) := by
            ring
        _ ≤ norm3 u * 1 + 2 := by
            have := mul_le_mul_of_nonneg_left hle1 (norm3_nonneg u)
            linarith
        _ = norm3 u + 2 := by ring
    have hfac : 0 ≤ Real.pi * (2 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (-(normSq3 w) / 4) := by
      positivity
    calc
      Real.pi * norm3 (sub3 u w) *
          ((2 * Real.pi) ^ (-(3 : ℝ) / 2) *
            (Real.exp (-(normSq3 w) / 4) * Real.exp (-(normSq3 w) / 4)))
        = (norm3 (sub3 u w) * Real.exp (-(normSq3 w) / 4)) *
            (Real.pi * (2 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (-(normSq3 w) / 4)) := by ring
      _ ≤ (norm3 u + 2) *
            (Real.pi * (2 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (-(normSq3 w) / 4)) :=
          mul_le_mul_of_nonneg_right hcore hfac
      _ = Real.pi * (norm3 u + 2) * (2 * Real.pi) ^ (-(3 : ℝ) / 2) *
            Real.exp (-(normSq3 w) / 4) := by ring

lemma continuous_collisionFreq : Continuous collisionFreq := by
  have hLip : ∀ u v : Vec3,
      |collisionFreq u - collisionFreq v| ≤
        (Real.pi * ∫ w : Vec3, unitMaxwellian w) * norm3 (sub3 u v) := by
    intro u v
    rw [Proofs.collisionFreq_eq_integral u, Proofs.collisionFreq_eq_integral v,
      ← integral_sub (integrable_norm3_sub_unitMaxwellian u) (integrable_norm3_sub_unitMaxwellian v)]
    calc
      |∫ w : Vec3, (Real.pi * norm3 (sub3 u w) * unitMaxwellian w -
          Real.pi * norm3 (sub3 v w) * unitMaxwellian w)|
        ≤ ∫ w : Vec3, |Real.pi * norm3 (sub3 u w) * unitMaxwellian w -
            Real.pi * norm3 (sub3 v w) * unitMaxwellian w| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ w : Vec3, Real.pi * norm3 (sub3 u v) * unitMaxwellian w := by
          refine integral_mono_of_nonneg (ae_of_all _ fun w => abs_nonneg _)
            (integrable_unitMaxwellian.const_mul _) (ae_of_all _ fun w => ?_)
          dsimp only
          have hrew : Real.pi * norm3 (sub3 u w) * unitMaxwellian w -
              Real.pi * norm3 (sub3 v w) * unitMaxwellian w =
              Real.pi * (norm3 (sub3 u w) - norm3 (sub3 v w)) * unitMaxwellian w := by ring
          rw [hrew, abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (unitMaxwellian_pos w)]
          have hpos : 0 ≤ Real.pi := Real.pi_pos.le
          have hpos2 : 0 ≤ unitMaxwellian w := (unitMaxwellian_pos w).le
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (norm3_sub_le u v w) hpos) hpos2
      _ = (Real.pi * ∫ w : Vec3, unitMaxwellian w) * norm3 (sub3 u v) := by
          rw [integral_const_mul]
          ring
  rw [Metric.continuous_iff]
  intro u ε hε
  set L : ℝ := Real.pi * ∫ w : Vec3, unitMaxwellian w
  have hL : 0 ≤ L := mul_nonneg Real.pi_pos.le (integral_nonneg fun w => (unitMaxwellian_pos w).le)
  refine ⟨ε / (Real.sqrt 3 * (L + 1)), by positivity, fun v hv => ?_⟩
  rw [Real.dist_eq]
  have hnorm_le : norm3 (sub3 v u) ≤ Real.sqrt 3 * dist v u := by
    have hsq : normSq3 (sub3 v u) ≤ 3 * (dist v u) ^ 2 := by
      unfold normSq3 dot3 sub3
      have hcoord : ∀ i : Fin 3, (v i - u i) * (v i - u i) ≤ (dist v u) ^ 2 := by
        intro i
        have hi : |v i - u i| ≤ dist v u := by
          rw [← Real.dist_eq]
          exact dist_le_pi_dist v u i
        have : (v i - u i) ^ 2 ≤ (dist v u) ^ 2 := by
          rw [← sq_abs (v i - u i)]
          exact pow_le_pow_left₀ (abs_nonneg _) hi 2
        simpa [sq] using this
      calc
        ∑ i : Fin 3, (v i - u i) * (v i - u i)
          ≤ ∑ _i : Fin 3, (dist v u) ^ 2 := Finset.sum_le_sum (fun i _ => hcoord i)
        _ = 3 * (dist v u) ^ 2 := by simp
    unfold norm3
    calc
      Real.sqrt (normSq3 (sub3 v u))
        ≤ Real.sqrt (3 * (dist v u) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt 3 * dist v u := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq dist_nonneg]
  calc
    |collisionFreq v - collisionFreq u|
      ≤ L * norm3 (sub3 v u) := hLip v u
    _ ≤ (L + 1) * (Real.sqrt 3 * dist v u) := by
        have h1 : L * norm3 (sub3 v u) ≤ (L + 1) * norm3 (sub3 v u) :=
          mul_le_mul_of_nonneg_right (by linarith) (norm3_nonneg _)
        have h2 : (L + 1) * norm3 (sub3 v u) ≤ (L + 1) * (Real.sqrt 3 * dist v u) :=
          mul_le_mul_of_nonneg_left hnorm_le (by linarith)
        exact h1.trans h2
    _ < (L + 1) * (Real.sqrt 3 * (ε / (Real.sqrt 3 * (L + 1)))) := by
        have hpos : 0 < (L + 1) * Real.sqrt 3 := by positivity
        nlinarith
    _ = ε := by
        have h1 : Real.sqrt 3 ≠ 0 := by positivity
        have h2 : L + 1 ≠ 0 := by linarith
        field_simp

/-! ### 2. Weighted Phase-Space Measures, Separable `L²`, and Weak Sobolev Spaces `HW1` / `VW1` -/

/-- Weighted phase-space measure `W(v) dx dv` on `ℝ³_x × ℝ³_v`. -/
noncomputable def phaseMeasureW (W : Vec3 → ℝ) : Measure (Vec3 × Vec3) :=
  ((volume : Measure Vec3).prod (volume : Measure Vec3)).withDensity
    (fun p => ENNReal.ofReal (W p.2))

/-- Weighted `L²(W dx dv)` Hilbert space `H_W`. -/
noncomputable abbrev HW (W : Vec3 → ℝ) := MeasureTheory.Lp ℝ 2 (phaseMeasureW W)

/-- Ambient Hilbert space `H_W × (H_W)³` for weak first-order spatial Sobolev functions `H_W^1`. -/
noncomputable abbrev HW1Ambient (W : Vec3 → ℝ) :=
  WithLp 2 (HW W × PiLp 2 (fun _ : Fin 3 => HW W))

lemma continuous_phaseWeight (W : Vec3 → ℝ) (hW : Continuous W) :
    Continuous (fun p : Vec3 × Vec3 => W p.2) :=
  hW.comp continuous_snd

lemma isFiniteMeasureOnCompacts_phaseMeasureW (W : Vec3 → ℝ) (hW : Continuous W) :
    IsFiniteMeasureOnCompacts (phaseMeasureW W) := by
  refine ⟨fun K hK => ?_⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (continuous_phaseWeight W hW).continuousOn
  have hle : ∀ p ∈ K, ENNReal.ofReal (W p.2) ≤ ENNReal.ofReal (max C 0) := by
    intro p hp
    exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans ((hC p hp).trans (le_max_left _ _)))
  rw [phaseMeasureW, withDensity_apply _ hK.measurableSet]
  calc
    ∫⁻ p in K, ENNReal.ofReal (W p.2) ∂((volume : Measure Vec3).prod (volume : Measure Vec3))
      ≤ ∫⁻ _p in K, ENNReal.ofReal (max C 0) ∂((volume : Measure Vec3).prod (volume : Measure Vec3)) :=
        setLIntegral_mono' hK.measurableSet hle
    _ = ENNReal.ofReal (max C 0) * ((volume : Measure Vec3).prod (volume : Measure Vec3)) K := by
        simp
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top

lemma sigmaFinite_phaseMeasureW (W : Vec3 → ℝ) (hW : Continuous W) :
    SigmaFinite (phaseMeasureW W) := by
  have : IsFiniteMeasureOnCompacts (phaseMeasureW W) :=
    isFiniteMeasureOnCompacts_phaseMeasureW W hW
  infer_instance

lemma secondCountable_HW (W : Vec3 → ℝ) (hW : Continuous W) :
    SecondCountableTopology (HW W) := by
  have : SigmaFinite (phaseMeasureW W) := sigmaFinite_phaseMeasureW W hW
  have : MeasureTheory.IsSeparable (phaseMeasureW W) := inferInstance
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  exact MeasureTheory.Lp.SecondCountableTopology

lemma separableSpace_HW (W : Vec3 → ℝ) (hW : Continuous W) :
    TopologicalSpace.SeparableSpace (HW W) := by
  have : SecondCountableTopology (HW W) := secondCountable_HW W hW
  infer_instance

/-- Compactly supported `C¹` core on `ℝ³_x × ℝ³_v` used to define the weak spatial Sobolev
spaces `H_W^1` and `V_W^1` as graph closures in `H_W × (H_W)³` (avoiding `fderiv` defaults). -/
structure SmoothCore where
  fn : Vec3 × Vec3 → ℝ
  contDiff : ContDiff ℝ 1 fn
  compactSupport : HasCompactSupport fn

lemma SmoothCore.memLp_phaseMeasureW (W : Vec3 → ℝ) (hW : Continuous W) (f : SmoothCore) :
    MemLp f.fn 2 (phaseMeasureW W) := by
  have : IsFiniteMeasureOnCompacts (phaseMeasureW W) :=
    isFiniteMeasureOnCompacts_phaseMeasureW W hW
  exact f.contDiff.continuous.memLp_of_hasCompactSupport f.compactSupport

lemma SmoothCore.gradX_continuous (f : SmoothCore) (j : Fin 3) :
    Continuous (fun p : Vec3 × Vec3 => gradX (fun x v => f.fn (x, v)) j p.1 p.2) := by
  have hfd : Continuous (fun p : Vec3 × Vec3 => fderiv ℝ f.fn p (Pi.single j (1 : ℝ), (0 : Vec3))) :=
    ((f.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const)
  refine hfd.congr fun p => ?_
  unfold gradX
  have hcomp : (fun y : Vec3 => f.fn (y, p.2)) = f.fn ∘ (fun y : Vec3 => (y, p.2)) := rfl
  rw [hcomp]
  have hf1 : DifferentiableAt ℝ f.fn (p.1, p.2) :=
    f.contDiff.differentiable (by simp) (p.1, p.2)
  have hf2 : HasFDerivAt (fun y : Vec3 => (y, p.2))
      (ContinuousLinearMap.inl ℝ Vec3 Vec3) p.1 :=
    (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
  have hchain := (hf1.hasFDerivAt.comp p.1 hf2).fderiv
  rw [hchain]
  rfl

lemma SmoothCore.gradX_hasCompactSupport (f : SmoothCore) (j : Fin 3) :
    HasCompactSupport (fun p : Vec3 × Vec3 => gradX (fun x v => f.fn (x, v)) j p.1 p.2) := by
  refine HasCompactSupport.of_support_subset_isCompact f.compactSupport fun p hp => ?_
  by_contra hnot
  have hopen : IsOpen (tsupport f.fn)ᶜ := isClosed_tsupport f.fn |>.isOpen_compl
  have hmem : p ∈ (tsupport f.fn)ᶜ := hnot
  have hev : (fun y : Vec3 => f.fn (y, p.2)) =ᶠ[nhds p.1] fun _ => (0 : ℝ) := by
    have hnb : (tsupport f.fn)ᶜ ∈ nhds (p.1, p.2) := hopen.mem_nhds hmem
    have hcont : ContinuousAt (fun y : Vec3 => (y, p.2)) p.1 :=
      (continuous_id.prodMk continuous_const).continuousAt
    filter_upwards [hcont.preimage_mem_nhds hnb] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  have hzero : gradX (fun x v => f.fn (x, v)) j p.1 p.2 = 0 := by
    unfold gradX
    rw [hev.fderiv_eq]
    simp
  exact hp hzero

lemma SmoothCore.gradX_memLp_phaseMeasureW (W : Vec3 → ℝ) (hW : Continuous W)
    (f : SmoothCore) (j : Fin 3) :
    MemLp (fun p : Vec3 × Vec3 => gradX (fun x v => f.fn (x, v)) j p.1 p.2) 2 (phaseMeasureW W) := by
  have : IsFiniteMeasureOnCompacts (phaseMeasureW W) :=
    isFiniteMeasureOnCompacts_phaseMeasureW W hW
  exact (f.gradX_continuous j).memLp_of_hasCompactSupport (f.gradX_hasCompactSupport j)

/-- Graph embedding `f ↦ (f, ∇_x f)` of `SmoothCore` into `HW1Ambient W = H_W × (H_W)³`. -/
noncomputable def smoothEmbed (W : Vec3 → ℝ) (hW : Continuous W) (f : SmoothCore) : HW1Ambient W :=
  WithLp.toLp 2
    ((f.memLp_phaseMeasureW W hW).toLp f.fn,
     WithLp.toLp 2 fun j : Fin 3 =>
       (f.gradX_memLp_phaseMeasureW W hW j).toLp
         (fun p : Vec3 × Vec3 => gradX (fun x v => f.fn (x, v)) j p.1 p.2))

/-- The closed first-order spatial Sobolev subspace `H_W^1 ⊆ H_W × (H_W)³` generated by `SmoothCore`. It is a complete
separable real Hilbert space. -/
noncomputable def HW1Submodule (W : Vec3 → ℝ) (hW : Continuous W) : Submodule ℝ (HW1Ambient W) :=
  (Submodule.span ℝ (Set.range (smoothEmbed W hW))).topologicalClosure

/-- Bundled weak spatial Sobolev Hilbert space `H_W^1`. -/
noncomputable abbrev HW1 (W : Vec3 → ℝ) (hW : Continuous W) := HW1Submodule W hW

lemma completeSpace_HW1 (W : Vec3 → ℝ) (hW : Continuous W) : CompleteSpace (HW1 W hW) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

lemma secondCountable_HW1Ambient (W : Vec3 → ℝ) (hW : Continuous W) :
    SecondCountableTopology (HW1Ambient W) := by
  have : SecondCountableTopology (HW W) := secondCountable_HW W hW
  have h1 : SecondCountableTopology (PiLp 2 (fun _ : Fin 3 => HW W)) :=
    (PiLp.homeomorph 2 (fun _ : Fin 3 => HW W)).secondCountableTopology
  exact (WithLp.homeomorphProd 2 (HW W) (PiLp 2 (fun _ : Fin 3 => HW W))).secondCountableTopology

lemma separableSpace_HW1 (W : Vec3 → ℝ) (hW : Continuous W) :
    TopologicalSpace.SeparableSpace (HW1 W hW) := by
  have : SecondCountableTopology (HW1Ambient W) := secondCountable_HW1Ambient W hW
  infer_instance

/-! ### 3. Canonical Injective Dense-Range Embeddings Between Weighted `HW` / `HW1` Spaces -/

lemma phaseMeasureW_le_smul {W₁ W₂ : Vec3 → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hle : ∀ v : Vec3, W₂ v ≤ C * W₁ v) :
    phaseMeasureW W₂ ≤ ENNReal.ofReal C • phaseMeasureW W₁ := by
  rw [Measure.le_iff]
  intro s hs
  rw [Measure.smul_apply, smul_eq_mul, phaseMeasureW, phaseMeasureW,
    withDensity_apply _ hs, withDensity_apply _ hs, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' hs fun p _ => ?_
  rw [← ENNReal.ofReal_mul hC]
  exact ENNReal.ofReal_le_ofReal (hle p.2)

lemma phaseMeasureW_ae_iff_prod {W : Vec3 → ℝ} (hW : Continuous W) (hWpos : ∀ v, 0 < W v)
    {P : Vec3 × Vec3 → Prop} :
    (∀ᵐ p ∂phaseMeasureW W, P p) ↔
      ∀ᵐ p ∂((volume : Measure Vec3).prod (volume : Measure Vec3)), P p := by
  unfold phaseMeasureW
  rw [ae_withDensity_iff ((continuous_phaseWeight W hW).measurable.ennreal_ofReal)]
  constructor
  · intro h
    filter_upwards [h] with p hp
    exact hp (ENNReal.ofReal_pos.mpr (hWpos p.2)).ne'
  · intro h
    filter_upwards [h] with p hp _
    exact hp

lemma memLp_phaseMeasureW_mono {W₁ W₂ : Vec3 → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hle : ∀ v : Vec3, W₂ v ≤ C * W₁ v)
    {f : Vec3 × Vec3 → ℝ} (hf : MemLp f 2 (phaseMeasureW W₁)) :
    MemLp f 2 (phaseMeasureW W₂) ∧
      eLpNorm f 2 (phaseMeasureW W₂) ≤
        ENNReal.ofReal (Real.sqrt C) * eLpNorm f 2 (phaseMeasureW W₁) := by
  have hmeas_le := phaseMeasureW_le_smul hC hle
  have hmem : MemLp f 2 (phaseMeasureW W₂) := by
    have hsmul : MemLp f 2 (ENNReal.ofReal C • phaseMeasureW W₁) :=
      hf.smul_measure ENNReal.ofReal_ne_top
    exact hsmul.mono_measure hmeas_le
  refine ⟨hmem, ?_⟩
  have h1 : eLpNorm f 2 (phaseMeasureW W₂) ≤ eLpNorm f 2 (ENNReal.ofReal C • phaseMeasureW W₁) :=
    eLpNorm_mono_measure f hmeas_le
  by_cases hC0 : C = 0
  · subst hC0
    simp only [ENNReal.ofReal_zero, zero_smul, eLpNorm_measure_zero, Real.sqrt_zero,
      ENNReal.ofReal_zero, zero_mul] at h1 ⊢
    exact h1
  · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
    rw [eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_pos.mpr hCpos).ne'] at h1
    rw [smul_eq_mul, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat] at h1
    have hrpow : ENNReal.ofReal C ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt C) := by
      rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg hC (by norm_num)]
    rwa [hrpow] at h1

/-- Canonical continuous linear embedding `HW W₁ →L[ℝ] HW W₂` when `W₂ ≤ C W₁`, strictly positive
continuous weights. Injective with norm `≤ √C` and identical representatives on `SmoothCore`. -/
noncomputable def lpEmbed {W₁ W₂ : Vec3 → ℝ} {C : ℝ}
    (hW₁ : Continuous W₁) (hW₂ : Continuous W₂)
    (hW₁pos : ∀ v, 0 < W₁ v) (hW₂pos : ∀ v, 0 < W₂ v)
    (hC : 0 ≤ C) (hle : ∀ v, W₂ v ≤ C * W₁ v) :
    HW W₁ →L[ℝ] HW W₂ :=
  LinearMap.mkContinuous
    { toFun := fun u => (memLp_phaseMeasureW_mono hC hle (Lp.memLp u)).1.toLp (u : Vec3 × Vec3 → ℝ)
      map_add' := fun u v => by
        rw [Lp.ext_iff]
        filter_upwards [MemLp.coeFn_toLp (memLp_phaseMeasureW_mono hC hle (Lp.memLp (u + v))).1,
          Lp.coeFn_add ((memLp_phaseMeasureW_mono hC hle (Lp.memLp u)).1.toLp (u : Vec3 × Vec3 → ℝ))
            ((memLp_phaseMeasureW_mono hC hle (Lp.memLp v)).1.toLp (v : Vec3 × Vec3 → ℝ)),
          MemLp.coeFn_toLp (memLp_phaseMeasureW_mono hC hle (Lp.memLp u)).1,
          MemLp.coeFn_toLp (memLp_phaseMeasureW_mono hC hle (Lp.memLp v)).1,
          (phaseMeasureW_ae_iff_prod hW₂ hW₂pos).mpr
            ((phaseMeasureW_ae_iff_prod hW₁ hW₁pos).mp (Lp.coeFn_add u v))] with p hp1 hp2 hp3 hp4 hp5
        simp only [hp1, hp2, Pi.add_apply, hp3, hp4, hp5]
      map_smul' := fun c u => by
        rw [Lp.ext_iff]
        filter_upwards [MemLp.coeFn_toLp (memLp_phaseMeasureW_mono hC hle (Lp.memLp (c • u))).1,
          Lp.coeFn_smul c ((memLp_phaseMeasureW_mono hC hle (Lp.memLp u)).1.toLp (u : Vec3 × Vec3 → ℝ)),
          MemLp.coeFn_toLp (memLp_phaseMeasureW_mono hC hle (Lp.memLp u)).1,
          (phaseMeasureW_ae_iff_prod hW₂ hW₂pos).mpr
            ((phaseMeasureW_ae_iff_prod hW₁ hW₁pos).mp (Lp.coeFn_smul c u))] with p hp1 hp2 hp3 hp4
        simp only [RingHom.id_apply, hp1, hp2, Pi.smul_apply, hp3, hp4] }
    (Real.sqrt C)
    (fun u => by
      change ‖(memLp_phaseMeasureW_mono hC hle (Lp.memLp u)).1.toLp (u : Vec3 × Vec3 → ℝ)‖ ≤
        Real.sqrt C * ‖u‖
      rw [Lp.norm_toLp, Lp.norm_def]
      have hbd := (memLp_phaseMeasureW_mono hC hle (Lp.memLp u)).2
      have hfin1 : eLpNorm (u : Vec3 × Vec3 → ℝ) 2 (phaseMeasureW W₁) ≠ ⊤ :=
        (Lp.memLp u).eLpNorm_lt_top.ne
      have hfin2 : ENNReal.ofReal (Real.sqrt C) * eLpNorm (u : Vec3 × Vec3 → ℝ) 2 (phaseMeasureW W₁) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin1
      calc
        (eLpNorm (u : Vec3 × Vec3 → ℝ) 2 (phaseMeasureW W₂)).toReal
          ≤ (ENNReal.ofReal (Real.sqrt C) * eLpNorm (u : Vec3 × Vec3 → ℝ) 2 (phaseMeasureW W₁)).toReal :=
            ENNReal.toReal_mono hfin2 hbd
        _ = (ENNReal.ofReal (Real.sqrt C)).toReal *
              (eLpNorm (u : Vec3 × Vec3 → ℝ) 2 (phaseMeasureW W₁)).toReal :=
            ENNReal.toReal_mul
        _ = Real.sqrt C * (eLpNorm (u : Vec3 × Vec3 → ℝ) 2 (phaseMeasureW W₁)).toReal := by
            rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)])

lemma lpEmbed_injective {W₁ W₂ : Vec3 → ℝ} {C : ℝ}
    (hW₁ : Continuous W₁) (hW₂ : Continuous W₂)
    (hW₁pos : ∀ v, 0 < W₁ v) (hW₂pos : ∀ v, 0 < W₂ v)
    (hC : 0 ≤ C) (hle : ∀ v, W₂ v ≤ C * W₁ v) :
    Function.Injective (lpEmbed hW₁ hW₂ hW₁pos hW₂pos hC hle) := by
  intro u v huv
  have hae2 : (u : Vec3 × Vec3 → ℝ) =ᵐ[phaseMeasureW W₂] (v : Vec3 × Vec3 → ℝ) := by
    have hEq := Lp.ext_iff.mp huv
    filter_upwards [hEq,
      MemLp.coeFn_toLp (memLp_phaseMeasureW_mono hC hle (Lp.memLp u)).1,
      MemLp.coeFn_toLp (memLp_phaseMeasureW_mono hC hle (Lp.memLp v)).1] with p hp hpu hpv
    exact hpu.symm.trans (hp.trans hpv)
  have hae1 : (u : Vec3 × Vec3 → ℝ) =ᵐ[phaseMeasureW W₁] (v : Vec3 × Vec3 → ℝ) :=
    (phaseMeasureW_ae_iff_prod hW₁ hW₁pos).mpr ((phaseMeasureW_ae_iff_prod hW₂ hW₂pos).mp hae2)
  exact Lp.ext_iff.mpr hae1

lemma lpEmbed_toLp {W₁ W₂ : Vec3 → ℝ} {C : ℝ}
    (hW₁ : Continuous W₁) (hW₂ : Continuous W₂)
    (hW₁pos : ∀ v, 0 < W₁ v) (hW₂pos : ∀ v, 0 < W₂ v)
    (hC : 0 ≤ C) (hle : ∀ v, W₂ v ≤ C * W₁ v)
    {f : Vec3 × Vec3 → ℝ} (hf₁ : MemLp f 2 (phaseMeasureW W₁)) (hf₂ : MemLp f 2 (phaseMeasureW W₂)) :
    lpEmbed hW₁ hW₂ hW₁pos hW₂pos hC hle (hf₁.toLp f) = hf₂.toLp f := by
  rw [Lp.ext_iff]
  filter_upwards [MemLp.coeFn_toLp (memLp_phaseMeasureW_mono hC hle (Lp.memLp (hf₁.toLp f))).1,
    MemLp.coeFn_toLp hf₂,
    (phaseMeasureW_ae_iff_prod hW₂ hW₂pos).mpr
      ((phaseMeasureW_ae_iff_prod hW₁ hW₁pos).mp (MemLp.coeFn_toLp hf₁))] with p hp1 hp2 hp3
  exact hp1.trans (hp3.trans hp2.symm)

lemma lpEmbed_denseRange {W₁ W₂ : Vec3 → ℝ} {C : ℝ}
    (hW₁ : Continuous W₁) (hW₂ : Continuous W₂)
    (hW₁pos : ∀ v, 0 < W₁ v) (hW₂pos : ∀ v, 0 < W₂ v)
    (hC : 0 ≤ C) (hle : ∀ v, W₂ v ≤ C * W₁ v) :
    DenseRange (lpEmbed hW₁ hW₂ hW₁pos hW₂pos hC hle) := by
  have : IsFiniteMeasureOnCompacts (phaseMeasureW W₁) :=
    isFiniteMeasureOnCompacts_phaseMeasureW W₁ hW₁
  have : IsFiniteMeasureOnCompacts (phaseMeasureW W₂) :=
    isFiniteMeasureOnCompacts_phaseMeasureW W₂ hW₂
  have : (phaseMeasureW W₂).WeaklyRegular := inferInstance
  rw [Metric.denseRange_iff]
  intro u ε hε
  obtain ⟨g, hgcs, hdist, hgc, hgm2⟩ :=
    (Lp.memLp u).exists_hasCompactSupport_eLpNorm_sub_le (by norm_num : (2 : ENNReal) ≠ ⊤)
      (ENNReal.ofReal_pos.mpr (half_pos hε)).ne'
  have hgm1 : MemLp g 2 (phaseMeasureW W₁) := hgc.memLp_of_hasCompactSupport hgcs
  refine ⟨hgm1.toLp g, ?_⟩
  rw [lpEmbed_toLp hW₁ hW₂ hW₁pos hW₂pos hC hle hgm1 hgm2, dist_eq_norm, Lp.norm_def]
  have hae : ((u - hgm2.toLp g : HW W₂) : Vec3 × Vec3 → ℝ) =ᵐ[phaseMeasureW W₂]
      ((u : Vec3 × Vec3 → ℝ) - g) := by
    filter_upwards [Lp.coeFn_sub u (hgm2.toLp g), MemLp.coeFn_toLp hgm2] with p hp1 hp2
    simp only [hp1, Pi.sub_apply, hp2]
  rw [eLpNorm_congr_ae hae]
  have hfin : ENNReal.ofReal (ε / 2) ≠ ⊤ := ENNReal.ofReal_ne_top
  calc
    (eLpNorm ((u : Vec3 × Vec3 → ℝ) - g) 2 (phaseMeasureW W₂)).toReal
      ≤ (ENNReal.ofReal (ε / 2)).toReal := ENNReal.toReal_mono hfin hdist
    _ = ε / 2 := ENNReal.toReal_ofReal (half_pos hε).le
    _ < ε := half_lt_self hε

lemma lpEmbed_norm_le {W₁ W₂ : Vec3 → ℝ} {C : ℝ}
    (hW₁ : Continuous W₁) (hW₂ : Continuous W₂)
    (hW₁pos : ∀ v, 0 < W₁ v) (hW₂pos : ∀ v, 0 < W₂ v)
    (hC : 0 ≤ C) (hle : ∀ v, W₂ v ≤ C * W₁ v) (u : HW W₁) :
    ‖lpEmbed hW₁ hW₂ hW₁pos hW₂pos hC hle u‖ ≤ Real.sqrt C * ‖u‖ := by
  have hop : ‖lpEmbed hW₁ hW₂ hW₁pos hW₂pos hC hle‖ ≤ Real.sqrt C :=
    LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg C) _
  exact (lpEmbed hW₁ hW₂ hW₁pos hW₂pos hC hle).le_of_opNorm_le hop u

/-- Canonical ambient continuous linear map `HW1Ambient W₁ →L[ℝ] HW1Ambient W₂`. -/
noncomputable def hw1AmbientEmbed {W₁ W₂ : Vec3 → ℝ} {C : ℝ}
    (hW₁ : Continuous W₁) (hW₂ : Continuous W₂)
    (hW₁pos : ∀ v, 0 < W₁ v) (hW₂pos : ∀ v, 0 < W₂ v)
    (hC : 0 ≤ C) (hle : ∀ v, W₂ v ≤ C * W₁ v) :
    HW1Ambient W₁ →L[ℝ] HW1Ambient W₂ :=
  let L := lpEmbed hW₁ hW₂ hW₁pos hW₂pos hC hle
  LinearMap.mkContinuous
    { toFun := fun x =>
        WithLp.toLp 2 (L (WithLp.ofLp x).1, WithLp.toLp 2 fun j => L ((WithLp.ofLp x).2 j))
      map_add' := fun x y => by
        apply (WithLp.equiv 2 _).injective
        apply Prod.ext
        · exact map_add L _ _
        · exact PiLp.ext fun j => map_add L _ _
      map_smul' := fun c x => by
        apply (WithLp.equiv 2 _).injective
        apply Prod.ext
        · exact map_smul L c _
        · exact PiLp.ext fun j => map_smul L c _ }
    (Real.sqrt C)
    (fun x => by
      change ‖WithLp.toLp 2 (L (WithLp.ofLp x).1, WithLp.toLp 2 fun j => L ((WithLp.ofLp x).2 j))‖ ≤
        Real.sqrt C * ‖x‖
      have hL : ∀ u : HW W₁, ‖L u‖ ≤ Real.sqrt C * ‖u‖ :=
        lpEmbed_norm_le hW₁ hW₂ hW₁pos hW₂pos hC hle
      have hsq : ‖WithLp.toLp 2 (L (WithLp.ofLp x).1, WithLp.toLp 2 fun j => L ((WithLp.ofLp x).2 j))‖ ^ 2 ≤
          (Real.sqrt C * ‖x‖) ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, mul_pow,
          WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
        have h0 : ‖L (WithLp.ofLp x).1‖ ^ 2 ≤ (Real.sqrt C) ^ 2 * ‖(WithLp.ofLp x).1‖ ^ 2 := by
          have := pow_le_pow_left₀ (norm_nonneg _) (hL (WithLp.ofLp x).1) 2
          rwa [mul_pow] at this
        have hj : ∀ j : Fin 3, ‖L ((WithLp.ofLp x).2 j)‖ ^ 2 ≤
            (Real.sqrt C) ^ 2 * ‖(WithLp.ofLp x).2 j‖ ^ 2 := fun j => by
          have := pow_le_pow_left₀ (norm_nonneg _) (hL ((WithLp.ofLp x).2 j)) 2
          rwa [mul_pow] at this
        have hsum : ∑ j : Fin 3, ‖L ((WithLp.ofLp x).2 j)‖ ^ 2 ≤
            (Real.sqrt C) ^ 2 * ∑ j : Fin 3, ‖(WithLp.ofLp x).2 j‖ ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun j _ => hj j
        change ‖L (WithLp.ofLp x).1‖ ^ 2 + ∑ i : Fin 3, ‖L ((WithLp.ofLp x).2 i)‖ ^ 2 ≤
          (Real.sqrt C) ^ 2 * (‖(WithLp.ofLp x).1‖ ^ 2 + ∑ i : Fin 3, ‖(WithLp.ofLp x).2 i‖ ^ 2)
        linarith
      nlinarith [norm_nonneg (WithLp.toLp 2 (L (WithLp.ofLp x).1, WithLp.toLp 2 fun j => L ((WithLp.ofLp x).2 j))),
        mul_nonneg (Real.sqrt_nonneg C) (norm_nonneg x)])

lemma hw1AmbientEmbed_smoothEmbed {W₁ W₂ : Vec3 → ℝ} {C : ℝ}
    (hW₁ : Continuous W₁) (hW₂ : Continuous W₂)
    (hW₁pos : ∀ v, 0 < W₁ v) (hW₂pos : ∀ v, 0 < W₂ v)
    (hC : 0 ≤ C) (hle : ∀ v, W₂ v ≤ C * W₁ v) (f : SmoothCore) :
    hw1AmbientEmbed hW₁ hW₂ hW₁pos hW₂pos hC hle (smoothEmbed W₁ hW₁ f) =
      smoothEmbed W₂ hW₂ f := by
  apply (WithLp.equiv 2 _).injective
  apply Prod.ext
  · exact lpEmbed_toLp hW₁ hW₂ hW₁pos hW₂pos hC hle
      (f.memLp_phaseMeasureW W₁ hW₁) (f.memLp_phaseMeasureW W₂ hW₂)
  · exact PiLp.ext fun j => lpEmbed_toLp hW₁ hW₂ hW₁pos hW₂pos hC hle
      (f.gradX_memLp_phaseMeasureW W₁ hW₁ j) (f.gradX_memLp_phaseMeasureW W₂ hW₂ j)

private lemma clm_maps_topologicalClosure {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (S : Set E) (T : Submodule ℝ F)
    (hT : IsClosed (T : Set F)) (hS : ∀ s ∈ S, L s ∈ T) :
    ∀ x ∈ (Submodule.span ℝ S).topologicalClosure, L x ∈ T := by
  intro x hx
  have hclosed : IsClosed (L ⁻¹' (T : Set F)) := hT.preimage L.continuous
  have hsub : (Submodule.span ℝ S : Set E) ⊆ L ⁻¹' (T : Set F) := by
    intro y hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · intro s hs; exact hS s hs
    · simp only [Set.mem_preimage, SetLike.mem_coe, map_zero, Submodule.zero_mem]
    · intro a b _ _ ha hb
      simp only [Set.mem_preimage, SetLike.mem_coe, map_add] at ha hb ⊢
      exact T.add_mem ha hb
    · intro c a _ ha
      simp only [Set.mem_preimage, SetLike.mem_coe, map_smul] at ha ⊢
      exact T.smul_mem c ha
  exact closure_minimal hsub hclosed hx

private lemma clm_codRestrict_denseRange {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (S₁ : Set E) (S₂ : Set F)
    (hmaps : ∀ x : (Submodule.span ℝ S₁).topologicalClosure,
      L x.1 ∈ (Submodule.span ℝ S₂).topologicalClosure)
    (hsurj : ∀ s₂ ∈ S₂, ∃ s₁ ∈ S₁, L s₁ = s₂) :
    DenseRange ((L.comp (Submodule.span ℝ S₁).topologicalClosure.subtypeL).codRestrict
      (Submodule.span ℝ S₂).topologicalClosure hmaps) := by
  set f := (L.comp (Submodule.span ℝ S₁).topologicalClosure.subtypeL).codRestrict
    (Submodule.span ℝ S₂).topologicalClosure hmaps
  have hsub : (Submodule.span ℝ S₂ : Set F) ⊆ Subtype.val '' Set.range f := by
    intro y hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · intro s₂ hs₂
      obtain ⟨s₁, hs₁, hLs⟩ := hsurj s₂ hs₂
      let x : (Submodule.span ℝ S₁).topologicalClosure :=
        ⟨s₁, Submodule.le_topologicalClosure _ (Submodule.subset_span hs₁)⟩
      exact ⟨f x, ⟨x, rfl⟩, hLs⟩
    · exact ⟨0, ⟨0, map_zero f⟩, rfl⟩
    · rintro a b _ _ ⟨_, ⟨xa, rfl⟩, rfl⟩ ⟨_, ⟨xb, rfl⟩, rfl⟩
      exact ⟨f (xa + xb), ⟨xa + xb, rfl⟩, by simp [map_add]⟩
    · rintro c a _ ⟨_, ⟨xa, rfl⟩, rfl⟩
      exact ⟨f (c • xa), ⟨c • xa, rfl⟩, by simp [map_smul]⟩
  rw [DenseRange, dense_iff_closure_eq]
  ext ⟨y, hy⟩
  simp only [Set.mem_univ, iff_true]
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, Set.mem_preimage]
  exact closure_mono hsub hy

lemma hw1AmbientEmbed_maps {W₁ W₂ : Vec3 → ℝ} {C : ℝ}
    (hW₁ : Continuous W₁) (hW₂ : Continuous W₂)
    (hW₁pos : ∀ v, 0 < W₁ v) (hW₂pos : ∀ v, 0 < W₂ v)
    (hC : 0 ≤ C) (hle : ∀ v, W₂ v ≤ C * W₁ v) (x : HW1 W₁ hW₁) :
    hw1AmbientEmbed hW₁ hW₂ hW₁pos hW₂pos hC hle x.1 ∈ HW1Submodule W₂ hW₂ :=
  clm_maps_topologicalClosure (hw1AmbientEmbed hW₁ hW₂ hW₁pos hW₂pos hC hle)
    (Set.range (smoothEmbed W₁ hW₁)) (HW1Submodule W₂ hW₂)
    (Submodule.isClosed_topologicalClosure _)
    (by
      rintro _ ⟨f, rfl⟩
      rw [hw1AmbientEmbed_smoothEmbed]
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨f, rfl⟩))
    x.1 x.2

/-- Canonical injective, dense-range continuous linear embedding `HW1 W₁ →L[ℝ] HW1 W₂` when
`W₂ ≤ C W₁` (e.g. `V_ϖ^1 ↪ H_ϖ^1`, `V_M^1 ↪ H_M^1`, `H_ϖ^1 ↪ H_M^1`, `V_ϖ^1 ↪ V_M^1`). -/
noncomputable def hw1Embed {W₁ W₂ : Vec3 → ℝ} {C : ℝ}
    (hW₁ : Continuous W₁) (hW₂ : Continuous W₂)
    (hW₁pos : ∀ v, 0 < W₁ v) (hW₂pos : ∀ v, 0 < W₂ v)
    (hC : 0 ≤ C) (hle : ∀ v, W₂ v ≤ C * W₁ v) :
    HW1 W₁ hW₁ →L[ℝ] HW1 W₂ hW₂ :=
  ((hw1AmbientEmbed hW₁ hW₂ hW₁pos hW₂pos hC hle).comp (HW1Submodule W₁ hW₁).subtypeL).codRestrict
    (HW1Submodule W₂ hW₂) (hw1AmbientEmbed_maps hW₁ hW₂ hW₁pos hW₂pos hC hle)

lemma hw1Embed_injective {W₁ W₂ : Vec3 → ℝ} {C : ℝ}
    (hW₁ : Continuous W₁) (hW₂ : Continuous W₂)
    (hW₁pos : ∀ v, 0 < W₁ v) (hW₂pos : ∀ v, 0 < W₂ v)
    (hC : 0 ≤ C) (hle : ∀ v, W₂ v ≤ C * W₁ v) :
    Function.Injective (hw1Embed hW₁ hW₂ hW₁pos hW₂pos hC hle) := by
  intro x y hxy
  have hval : hw1AmbientEmbed hW₁ hW₂ hW₁pos hW₂pos hC hle x.1 =
      hw1AmbientEmbed hW₁ hW₂ hW₁pos hW₂pos hC hle y.1 := congrArg Subtype.val hxy
  apply Subtype.ext
  apply (WithLp.equiv 2 _).injective
  have hinj := lpEmbed_injective hW₁ hW₂ hW₁pos hW₂pos hC hle
  apply Prod.ext
  · exact hinj (congrArg (fun z => (WithLp.ofLp z).1) hval)
  · exact PiLp.ext fun j => hinj (congrArg (fun z => (WithLp.ofLp z).2 j) hval)

lemma hw1Embed_denseRange {W₁ W₂ : Vec3 → ℝ} {C : ℝ}
    (hW₁ : Continuous W₁) (hW₂ : Continuous W₂)
    (hW₁pos : ∀ v, 0 < W₁ v) (hW₂pos : ∀ v, 0 < W₂ v)
    (hC : 0 ≤ C) (hle : ∀ v, W₂ v ≤ C * W₁ v) :
    DenseRange (hw1Embed hW₁ hW₂ hW₁pos hW₂pos hC hle) :=
  clm_codRestrict_denseRange (hw1AmbientEmbed hW₁ hW₂ hW₁pos hW₂pos hC hle)
    (Set.range (smoothEmbed W₁ hW₁)) (Set.range (smoothEmbed W₂ hW₂))
    (hw1AmbientEmbed_maps hW₁ hW₂ hW₁pos hW₂pos hC hle)
    (by
      rintro _ ⟨f, rfl⟩
      exact ⟨smoothEmbed W₁ hW₁ f, ⟨f, rfl⟩,
        hw1AmbientEmbed_smoothEmbed hW₁ hW₂ hW₁pos hW₂pos hC hle f⟩)

/-! ### 4. The spaces of the three Hilbert triples of Lemma 6.2 -/

lemma continuous_freq_mul_halfMaxwellian :
    Continuous (fun v : Vec3 => collisionFreq v * halfMaxwellian v) :=
  continuous_collisionFreq.mul continuous_halfMaxwellian

lemma continuous_freq_mul_unitMaxwellian :
    Continuous (fun v : Vec3 => collisionFreq v * unitMaxwellian v) :=
  continuous_collisionFreq.mul continuous_unitMaxwellian

/-- The Hilbert space `H_ϖ^1`. -/
noncomputable abbrev Hvarpi1 := HW1 halfMaxwellian continuous_halfMaxwellian

/-- The Hilbert space `V_ϖ^1`. -/
noncomputable abbrev Vvarpi1 :=
  HW1 (fun v => collisionFreq v * halfMaxwellian v) continuous_freq_mul_halfMaxwellian

/-- The Hilbert space `H_M^1`. -/
noncomputable abbrev HM1 := HW1 unitMaxwellian continuous_unitMaxwellian

/-- The Hilbert space `V_M^1`. -/
noncomputable abbrev VM1 :=
  HW1 (fun v => collisionFreq v * unitMaxwellian v) continuous_freq_mul_unitMaxwellian

/-- The Hilbert space `H_ϖ`. -/
noncomputable abbrev Hvarpi := HW halfMaxwellian

/-- The Hilbert space `V_ϖ`. -/
noncomputable abbrev Vvarpi := HW (fun v => collisionFreq v * halfMaxwellian v)

/-- Canonical injective, dense-range embedding `ι_ϖ : V_ϖ^1 →L[ℝ] H_ϖ^1`. -/
noncomputable def ι_varpi : Vvarpi1 →L[ℝ] Hvarpi1 :=
  let c₁ := Classical.choose collisionFreq_lower_bound
  have hc₁ : 0 < c₁ ∧ ∀ v : Vec3, c₁ ≤ collisionFreq v :=
    Classical.choose_spec collisionFreq_lower_bound
  hw1Embed continuous_freq_mul_halfMaxwellian continuous_halfMaxwellian
    (fun v => mul_pos (collisionFreq_pos v) (halfMaxwellian_pos v))
    halfMaxwellian_pos
    (inv_nonneg.mpr hc₁.1.le)
    (fun v => by
      have h1 : c₁ * halfMaxwellian v ≤ collisionFreq v * halfMaxwellian v :=
        mul_le_mul_of_nonneg_right (hc₁.2 v) (halfMaxwellian_pos v).le
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc₁.1.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hc₁.1.ne', one_mul] at h2)

lemma ι_varpi_injective : Function.Injective ι_varpi := by
  unfold ι_varpi
  exact hw1Embed_injective _ _ _ _ _ _

lemma ι_varpi_denseRange : DenseRange ι_varpi := by
  unfold ι_varpi
  exact hw1Embed_denseRange _ _ _ _ _ _

/-- Canonical injective, dense-range embedding `ι_M : V_M^1 →L[ℝ] H_M^1`. -/
noncomputable def ι_M : VM1 →L[ℝ] HM1 :=
  let c₁ := Classical.choose collisionFreq_lower_bound
  have hc₁ : 0 < c₁ ∧ ∀ v : Vec3, c₁ ≤ collisionFreq v :=
    Classical.choose_spec collisionFreq_lower_bound
  hw1Embed continuous_freq_mul_unitMaxwellian continuous_unitMaxwellian
    (fun v => mul_pos (collisionFreq_pos v) (unitMaxwellian_pos v))
    unitMaxwellian_pos
    (inv_nonneg.mpr hc₁.1.le)
    (fun v => by
      have h1 : c₁ * unitMaxwellian v ≤ collisionFreq v * unitMaxwellian v :=
        mul_le_mul_of_nonneg_right (hc₁.2 v) (unitMaxwellian_pos v).le
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc₁.1.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hc₁.1.ne', one_mul] at h2)

lemma ι_M_injective : Function.Injective ι_M := by
  unfold ι_M
  exact hw1Embed_injective _ _ _ _ _ _

lemma ι_M_denseRange : DenseRange ι_M := by
  unfold ι_M
  exact hw1Embed_denseRange _ _ _ _ _ _

/-- Canonical injective, dense-range embedding `ι0_ϖ : V_ϖ →L[ℝ] H_ϖ`. -/
noncomputable def ι0_varpi : Vvarpi →L[ℝ] Hvarpi :=
  let c₁ := Classical.choose collisionFreq_lower_bound
  have hc₁ : 0 < c₁ ∧ ∀ v : Vec3, c₁ ≤ collisionFreq v :=
    Classical.choose_spec collisionFreq_lower_bound
  lpEmbed continuous_freq_mul_halfMaxwellian continuous_halfMaxwellian
    (fun v => mul_pos (collisionFreq_pos v) (halfMaxwellian_pos v))
    halfMaxwellian_pos
    (inv_nonneg.mpr hc₁.1.le)
    (fun v => by
      have h1 : c₁ * halfMaxwellian v ≤ collisionFreq v * halfMaxwellian v :=
        mul_le_mul_of_nonneg_right (hc₁.2 v) (halfMaxwellian_pos v).le
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc₁.1.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hc₁.1.ne', one_mul] at h2)

lemma ι0_varpi_injective : Function.Injective ι0_varpi := by
  unfold ι0_varpi
  exact lpEmbed_injective _ _ _ _ _ _

lemma ι0_varpi_denseRange : DenseRange ι0_varpi := by
  unfold ι0_varpi
  exact lpEmbed_denseRange _ _ _ _ _ _

/-- Canonical injective, dense-range embedding `H_ϖ^1 →L[ℝ] H_M^1` (since `M ≤ ϖ`). -/
noncomputable def j_varpi_to_M : Hvarpi1 →L[ℝ] HM1 :=
  hw1Embed continuous_halfMaxwellian continuous_unitMaxwellian
    halfMaxwellian_pos unitMaxwellian_pos zero_le_one
    (fun v => by simpa using unitMaxwellian_le_halfMaxwellian v)

/-- Canonical injective, dense-range embedding `V_ϖ^1 →L[ℝ] V_M^1` (since `λ M ≤ λ ϖ`). -/
noncomputable def jV_varpi_to_M : Vvarpi1 →L[ℝ] VM1 :=
  hw1Embed continuous_freq_mul_halfMaxwellian continuous_freq_mul_unitMaxwellian
    (fun v => mul_pos (collisionFreq_pos v) (halfMaxwellian_pos v))
    (fun v => mul_pos (collisionFreq_pos v) (unitMaxwellian_pos v))
    zero_le_one
    (fun v => by
      rw [one_mul]
      exact mul_le_mul_of_nonneg_left (unitMaxwellian_le_halfMaxwellian v) (collisionFreq_pos v).le)

end HardSphereFluctuations.Lemma62.Spaces
