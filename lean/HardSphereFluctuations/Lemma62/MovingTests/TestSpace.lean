-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.AdjointOperators_Coll
public import HardSphereFluctuations.Lemma62.AdjointOperators_ProjH1
public import HardSphereFluctuations.Lemma62.AdjointEnergySpaces
import HardSphereFluctuations.Lemma62.H2_Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

@[expose] public section

/-!
# The Hilbert space of decaying tests

Tests with bounded support in `x` and decay `e^{-5|v|²/16}` lie in `L²(N dx dv)` with the growing weight
`N = e^{9|v|²/16}`. Division by `M` maps this space into `L²(M)` and `L²(λ M)`, and multiplication by
`λ/M` maps it into `L²(M/λ)`.
-/

namespace HardSphereFluctuations.Lemma62.FunctionSolutions.MovingTestsAux

open scoped BigOperators ENNReal
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Spaces
open HardSphereFluctuations.Lemma62.Operators

/-- The growing weight of the space of tests. -/
noncomputable def testW (v : Vec3) : ℝ := Real.exp (9 / 16 * normSq3 v)

/-- The decay of the tests. -/
noncomputable def testE (v : Vec3) : ℝ := Real.exp (-(5 / 16 * normSq3 v))

lemma continuous_testW : Continuous testW :=
  Real.continuous_exp.comp (continuous_const.mul H2.continuous_normSq3)

lemma continuous_testE : Continuous testE :=
  Real.continuous_exp.comp (continuous_const.mul H2.continuous_normSq3).neg

lemma testW_pos (v : Vec3) : 0 < testW v := Real.exp_pos _

lemma testE_pos (v : Vec3) : 0 < testE v := Real.exp_pos _

lemma testW_mul_sq (v : Vec3) : testW v * testE v ^ 2 = Real.exp (-(1 / 16 * normSq3 v)) := by
  unfold testW testE
  rw [sq, ← Real.exp_add, ← Real.exp_add]
  congr 1; ring

/-- Continuous functions with support in `|x| ≤ ρ` and the decay `C e^{-5|v|²/16}`. -/
structure IsDecaying (ρ C : ℝ) (k : Vec3 × Vec3 → ℝ) : Prop where
  cont : Continuous k
  supp : ∀ p, ρ < ‖p.1‖ → k p = 0
  bd : ∀ p, |k p| ≤ C * testE p.2

/-- The integrable majorant of the squares. -/
noncomputable def majorant (ρ C : ℝ) (p : Vec3 × Vec3) : ℝ :=
  (Metric.closedBall (0 : Vec3) ρ).indicator (fun _ => C ^ 2) p.1 * Real.exp (-(1 / 16 * normSq3 p.2))

lemma integrable_majorant (ρ C : ℝ) : Integrable (majorant ρ C) phM := by
  have h1 : Integrable ((Metric.closedBall (0 : Vec3) ρ).indicator (fun _ => C ^ 2)) volume :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const measure_closedBall_lt_top.ne)
  exact h1.mul_prod (H2.integrable_exp_normSq3 (by norm_num))

lemma IsDecaying.sq_le {ρ C : ℝ} {k : Vec3 × Vec3 → ℝ} (h : IsDecaying ρ C k) (p : Vec3 × Vec3) :
    testW p.2 * k p ^ 2 ≤ majorant ρ C p := by
  unfold majorant
  by_cases hp : ρ < ‖p.1‖
  · rw [h.supp p hp, indicator_of_notMem (by simpa using hp)]
    simp
  · rw [indicator_of_mem (by simpa using hp), ← testW_mul_sq]
    have h1 : k p ^ 2 ≤ (C * testE p.2) ^ 2 := by
      rw [← sq_abs (k p)]
      exact pow_le_pow_left₀ (abs_nonneg _) (h.bd p) 2
    calc testW p.2 * k p ^ 2 ≤ testW p.2 * (C * testE p.2) ^ 2 :=
          mul_le_mul_of_nonneg_left h1 (testW_pos _).le
      _ = _ := by ring

lemma IsDecaying.memLp {ρ C : ℝ} {k : Vec3 × Vec3 → ℝ} (h : IsDecaying ρ C k) :
    MemLp k 2 (phaseMeasureW testW) := by
  refine (memLp_phW continuous_testW testW_pos h.cont.measurable).mpr ?_
  refine (integrable_majorant ρ C).mono' ?_ (ae_of_all _ fun p => ?_)
  · exact ((measurable_weight continuous_testW).mul
      (h.cont.measurable.pow_const 2)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (mul_nonneg (testW_pos _).le (sq_nonneg _))]
    exact h.sq_le p

/-- The class of a function in the space of tests, `0` if it is not square integrable. -/
noncomputable def cls (k : Vec3 × Vec3 → ℝ) : HW testW :=
  open Classical in if h : MemLp k 2 (phaseMeasureW testW) then h.toLp k else 0

lemma cls_eq {k : Vec3 × Vec3 → ℝ} (h : MemLp k 2 (phaseMeasureW testW)) : cls k = h.toLp k := by
  unfold cls
  exact dite_eq_left h

lemma cls_coe {ρ C : ℝ} {k : Vec3 × Vec3 → ℝ} (h : IsDecaying ρ C k) :
    (cls k : Vec3 × Vec3 → ℝ) =ᵐ[phM] k := by
  rw [cls_eq h.memLp]
  exact ae_of_phW continuous_testW testW_pos h.memLp.coeFn_toLp

lemma cls_smul_sub (c : ℝ) {k k' : Vec3 × Vec3 → ℝ} (h : MemLp k 2 (phaseMeasureW testW))
    (h' : MemLp k' 2 (phaseMeasureW testW)) :
    cls (fun p => c * (k p - k' p)) = c • (cls k - cls k') := by
  have h1 : MemLp (fun p => c * (k p - k' p)) 2 (phaseMeasureW testW) := (h.sub h').const_mul c
  rw [cls_eq h, cls_eq h', cls_eq h1, ← MemLp.toLp_sub, ← MemLp.toLp_const_smul]
  exact MemLp.toLp_congr _ _ (ae_of_all _ fun _ => rfl)

/-- Dominated convergence in the space of tests. -/
lemma cls_tendsto {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {ρ C : ℝ}
    {k : ι → Vec3 × Vec3 → ℝ} {k₀ : Vec3 × Vec3 → ℝ} (hk : ∀ᶠ i in l, IsDecaying ρ C (k i))
    (h0 : IsDecaying ρ C k₀) (hlim : ∀ p, Tendsto (fun i => k i p) l (𝓝 (k₀ p))) :
    Tendsto (fun i => cls (k i)) l (𝓝 (cls k₀)) := by
  have h1 : (fun i => ‖cls (k i) - cls k₀‖ ^ 2) =ᶠ[l]
      fun i => ∫ p, testW p.2 * (k i p - k₀ p) ^ 2 ∂phM := by
    filter_upwards [hk] with i hi
    rw [norm_sq_HW continuous_testW testW_pos]
    refine integral_congr_ae ?_
    filter_upwards [coe_sub_ae continuous_testW testW_pos (cls (k i)) (cls k₀), cls_coe hi,
      cls_coe h0] with p e1 e2 e3
    rw [e1, e2, e3]
  have h2 : Tendsto (fun i => ∫ p, testW p.2 * (k i p - k₀ p) ^ 2 ∂phM) l
      (𝓝 (∫ _p : Vec3 × Vec3, (0 : ℝ) ∂phM)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun p => 4 * majorant ρ C p) ?_ ?_
      ((integrable_majorant ρ C).const_mul 4) (ae_of_all _ fun p => ?_)
    · filter_upwards [hk] with i hi
      exact ((measurable_weight continuous_testW).mul
        ((hi.cont.measurable.sub h0.cont.measurable).pow_const 2)).aestronglyMeasurable
    · filter_upwards [hk] with i hi
      refine ae_of_all _ fun p => ?_
      have hW := (testW_pos p.2).le
      rw [Real.norm_of_nonneg (mul_nonneg hW (sq_nonneg _))]
      have h3 : (k i p - k₀ p) ^ 2 ≤ 2 * k i p ^ 2 + 2 * k₀ p ^ 2 := by
        nlinarith [sq_nonneg (k i p + k₀ p)]
      calc testW p.2 * (k i p - k₀ p) ^ 2 ≤ testW p.2 * (2 * k i p ^ 2 + 2 * k₀ p ^ 2) :=
            mul_le_mul_of_nonneg_left h3 hW
        _ = 2 * (testW p.2 * k i p ^ 2) + 2 * (testW p.2 * k₀ p ^ 2) := by ring
        _ ≤ _ := by linarith [hi.sq_le p, h0.sq_le p]
    · have h4 := (((hlim p).sub_const (k₀ p)).pow 2).const_mul (testW p.2)
      simpa using h4
  rw [integral_zero] at h2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h3 := (Real.continuous_sqrt.tendsto 0).comp (h2.congr' h1.symm)
  rw [Real.sqrt_zero] at h3
  exact h3.congr fun i => Real.sqrt_sq (norm_nonneg _)

/-- A pointwise continuous curve with a common bound is continuous in the space of tests. -/
lemma cls_continuousOn {ρ C : ℝ} {I : Set ℝ} {k : ℝ → Vec3 × Vec3 → ℝ}
    (hk : ∀ s ∈ I, IsDecaying ρ C (k s)) (hc : ∀ p, ContinuousOn (fun s => k s p) I) :
    ContinuousOn (fun s => cls (k s)) I := fun s hs =>
  cls_tendsto (eventually_mem_nhdsWithin.mono hk) (hk s hs) fun p => hc p s hs

/-- A pointwise differentiable curve with a common bound of the derivative is differentiable in the
space of tests. -/
lemma cls_hasDerivWithinAt {ρ C a b : ℝ} {k k' : ℝ → Vec3 × Vec3 → ℝ}
    (hk : ∀ s ∈ Icc a b, IsDecaying ρ C (k s)) (hk' : ∀ s ∈ Icc a b, IsDecaying ρ C (k' s))
    (hd : ∀ p, ∀ s ∈ Icc a b, HasDerivWithinAt (fun s => k s p) (k' s p) (Icc a b) s) {s : ℝ}
    (hs : s ∈ Icc a b) : HasDerivWithinAt (fun s => cls (k s)) (cls (k' s)) (Icc a b) s := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hmem : ∀ᶠ r in 𝓝[Icc a b \ {s}] s, r ∈ Icc a b \ {s} := eventually_mem_nhdsWithin
  have h1 : (fun r => cls (fun p => (r - s)⁻¹ * (k r p - k s p))) =ᶠ[𝓝[Icc a b \ {s}] s]
      slope (fun s => cls (k s)) s := by
    filter_upwards [hmem] with r hr
    exact cls_smul_sub _ (hk r hr.1).memLp (hk s hs).memLp
  refine Tendsto.congr' h1 (cls_tendsto (ρ := ρ) (C := C) ?_ (hk' s hs) fun p => ?_)
  · filter_upwards [hmem] with r hr
    have hrs : 0 < |r - s| := abs_pos.mpr (sub_ne_zero.mpr hr.2)
    refine ⟨continuous_const.mul ((hk r hr.1).cont.sub (hk s hs).cont), fun p hp => ?_, fun p => ?_⟩
    · rw [(hk r hr.1).supp p hp, (hk s hs).supp p hp, sub_zero, mul_zero]
    · have h2 := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun s => k s p) (hd p) (fun r hr => (hk' r hr).bd p) hs hr.1
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at h2
      rw [abs_mul, abs_inv, inv_mul_le_iff₀ hrs]
      linarith
  · exact hasDerivWithinAt_iff_tendsto_slope.mp (hd p s hs)

/-! ### Multipliers into the energy spaces -/

lemma testW_bounds : ∃ C : ℝ, 0 ≤ C ∧ ∀ v, (unitMaxwellian v)⁻¹ ≤ C * testW v ∧
    collisionFreq v * (unitMaxwellian v)⁻¹ ≤ C * testW v := by
  obtain ⟨c₁, c₂, h1, h2, hF⟩ := H2.freq_bounds
  obtain ⟨C, hC, hle⟩ := H2.one_add_pow_le_exp 1 (show (0 : ℝ) < 1 / 16 by norm_num)
  set A : ℝ := ((2 * Real.pi) ^ (-(3 : ℝ) / 2))⁻¹ with hA
  have hA0 : 0 < A := by rw [hA]; positivity
  have hM : ∀ v, (unitMaxwellian v)⁻¹ = A * Real.exp (1 / 2 * normSq3 v) := fun v => by
    unfold unitMaxwellian
    rw [mul_inv, ← Real.exp_neg]
    congr 2; ring
  have hy : ∀ v, 1 + normSq3 v ≤ C * Real.exp (1 / 16 * normSq3 v) := fun v => by
    simpa using hle _ (normSq3_nonneg v)
  have he : ∀ v, Real.exp (1 / 2 * normSq3 v) * Real.exp (1 / 16 * normSq3 v) = testW v := fun v => by
    unfold testW
    rw [← Real.exp_add]; congr 1; ring
  refine ⟨A * C * (1 + c₂), by positivity, fun v => ?_⟩
  have h0 := normSq3_nonneg v
  have hE := Real.exp_pos (1 / 2 * normSq3 v)
  have hT := testW_pos v
  have k1 : Real.exp (1 / 2 * normSq3 v) * (1 + normSq3 v) ≤ C * testW v := by
    calc _ ≤ Real.exp (1 / 2 * normSq3 v) * (C * Real.exp (1 / 16 * normSq3 v)) :=
          mul_le_mul_of_nonneg_left (hy v) hE.le
      _ = _ := by rw [← he]; ring
  have k2 : Real.exp (1 / 2 * normSq3 v) ≤ C * testW v := le_trans (by nlinarith) k1
  have k3 : 0 ≤ A * (C * testW v) := by positivity
  rw [hM]
  constructor
  · calc A * Real.exp (1 / 2 * normSq3 v) ≤ A * (C * testW v) := mul_le_mul_of_nonneg_left k2 hA0.le
      _ ≤ A * (C * testW v) * (1 + c₂) := le_mul_of_one_le_right k3 (by linarith)
      _ = _ := by ring
  · calc collisionFreq v * (A * Real.exp (1 / 2 * normSq3 v))
        ≤ (c₂ * (1 + normSq3 v)) * (A * Real.exp (1 / 2 * normSq3 v)) :=
          mul_le_mul_of_nonneg_right (hF v).2 (by positivity)
      _ = c₂ * (A * (Real.exp (1 / 2 * normSq3 v) * (1 + normSq3 v))) := by ring
      _ ≤ c₂ * (A * (C * testW v)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left k1 hA0.le) h2.le
      _ ≤ (1 + c₂) * (A * (C * testW v)) := mul_le_mul_of_nonneg_right (by linarith) k3
      _ = _ := by ring

/-- Multiplication by a function of the velocity, from the tests to a weighted space. -/
lemma wcomp_test {W ρ : Vec3 → ℝ} {C : ℝ} (hW : Continuous W) (hpos : ∀ v, 0 < W v)
    (hρ : Continuous ρ) (hC : 0 ≤ C) (hle : ∀ v, W v * ρ v ^ 2 ≤ C * testW v) :
    WComp testW (phaseMeasureW W) (fun p : Vec3 × Vec3 => ρ p.2) id C where
  hρ := measurable_weight hρ
  hΘ := ⟨measurable_id, by
    rw [Measure.map_id]; exact (phaseMeasureW_ac W).trans (phM_ac continuous_testW testW_pos)⟩
  bound := fun f hf => by
    have hm : Measurable fun p : Vec3 × Vec3 => ENNReal.ofReal (ρ p.2 ^ 2) * f (id p) :=
      ((measurable_weight hρ).pow_const 2).ennreal_ofReal.mul hf
    rw [lintegral_phW hW _ hm, lintegral_phW continuous_testW _ hf,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun p => ?_
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (hpos _).le, ← ENNReal.ofReal_mul hC]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hle p.2)) _

/-- The multiplier `ρ` represents the pairing with functions in `L²(W)` if `W ρ = 1`. -/
lemma pairing_eq {W ρ : Vec3 → ℝ} {C : ℝ} (hW : Continuous W) (hpos : ∀ v, 0 < W v)
    (hWρ : ∀ v, W v * ρ v = 1)
    (h : WComp testW (phaseMeasureW W) (fun p : Vec3 × Vec3 => ρ p.2) id C) {a : HW W} {ψ : HW testW}
    {A k : Vec3 × Vec3 → ℝ} (ha : (a : Vec3 × Vec3 → ℝ) =ᵐ[phM] A)
    (hψ : (ψ : Vec3 × Vec3 → ℝ) =ᵐ[phM] k) :
    Integrable (fun p => A p * k p) phM ∧ inner ℝ a (wcompL h ψ : HW W) = ∫ p, A p * k p ∂phM := by
  have h1 : (wcompL h ψ : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => ρ p.2 * k p :=
    ae_of_phW hW hpos (wcompL_coe_of h (ae_to_phW testW hψ))
  have h2 : (fun p => W p.2 * ((a : Vec3 × Vec3 → ℝ) p * (wcompL h ψ : Vec3 × Vec3 → ℝ) p)) =ᵐ[phM]
      fun p => A p * k p := by
    filter_upwards [ha, h1] with p e1 e2
    rw [e1, e2]
    linear_combination (A p * k p) * hWρ p.2
  have h3 : Integrable (fun p => W p.2 * ((a : Vec3 × Vec3 → ℝ) p *
      (wcompL h ψ : Vec3 × Vec3 → ℝ) p)) phM := by
    rw [← integrable_phW hW hpos]
    exact (L2.integrable_inner (𝕜 := ℝ) a (wcompL h ψ : HW W)).congr
      (ae_of_all _ fun p => by simp [mul_comm])
  exact ⟨h3.congr h2, (inner_HW hW hpos a _).trans (integral_congr_ae h2)⟩

end HardSphereFluctuations.Lemma62.FunctionSolutions.MovingTestsAux
