-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.MildEnergySolution.Translates
public import HardSphereFluctuations.Lemma62.MildEstimates
import HardSphereFluctuations.Lemma62.H2_Basic
import HardSphereFluctuations.Lemma62.H3_Collision
import Mathlib.Tactic

@[expose] public section

/-!
# The mild evolution solves the integrated equation between any two times

Outside `[0, t]` the time is replaced by the nearest point of the interval, so that the curves are defined
and measurable on the whole line.
-/

namespace HardSphereFluctuations.Lemma62.MildEvolution.MildEnergySolutionAux

open scoped BigOperators ENNReal
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Assembly

/-! ### Measurability of the collision integral -/

section Meas

variable {α : Type*} [MeasurableSpace α] {f g s : α → Vec3}

lemma meas_coord (hf : Measurable f) (i : Fin 3) : Measurable fun z => f z i :=
  (measurable_pi_apply i).comp hf

lemma meas_dot3 (hf : Measurable f) (hg : Measurable g) : Measurable fun z => dot3 (f z) (g z) :=
  Finset.measurable_sum _ fun i _ => (meas_coord hf i).mul (meas_coord hg i)

lemma meas_sub3 (hf : Measurable f) (hg : Measurable g) : Measurable fun z => sub3 (f z) (g z) :=
  measurable_pi_iff.mpr fun i => (meas_coord hf i).sub (meas_coord hg i)

lemma meas_kernel (hf : Measurable f) (hg : Measurable g) (hs : Measurable s) :
    Measurable fun z => collisionKernelB (f z) (g z) (s z) :=
  measurable_const.max (meas_dot3 (meas_sub3 hf hg) hs)

lemma meas_postV (hf : Measurable f) (hg : Measurable g) (hs : Measurable s) :
    Measurable fun z => postCollisionV (f z) (g z) (s z) :=
  measurable_pi_iff.mpr fun i =>
    (meas_coord hf i).sub ((meas_dot3 (meas_sub3 hf hg) hs).mul (meas_coord hs i))

lemma meas_postVStar (hf : Measurable f) (hg : Measurable g) (hs : Measurable s) :
    Measurable fun z => postCollisionVStar (f z) (g z) (s z) :=
  measurable_pi_iff.mpr fun i =>
    (meas_coord hg i).add ((meas_dot3 (meas_sub3 hf hg) hs).mul (meas_coord hs i))

end Meas

/-- The collision integral is measurable in time, position and velocity. -/
lemma measurable_adjointCollision {F h : ℝ → Vec3 → Vec3 → ℝ}
    (hF : Measurable fun q : ℝ × Vec3 × Vec3 => F q.1 q.2.1 q.2.2)
    (hh : Measurable fun q : ℝ × Vec3 × Vec3 => h q.1 q.2.1 q.2.2) :
    Measurable fun q : ℝ × Vec3 × Vec3 => adjointCollision (F q.1) (h q.1) q.2.1 q.2.2 := by
  have : IsFiniteMeasure sphereMeasure3 := H3.sphere_finite
  have h1 : Measurable fun z : ((ℝ × Vec3 × Vec3) × Vec3) × UnitSphere3 => z.1.1.1 := by fun_prop
  have h2 : Measurable fun z : ((ℝ × Vec3 × Vec3) × Vec3) × UnitSphere3 => z.1.1.2.1 := by fun_prop
  have h3 : Measurable fun z : ((ℝ × Vec3 × Vec3) × Vec3) × UnitSphere3 => z.1.1.2.2 := by fun_prop
  have h4 : Measurable fun z : ((ℝ × Vec3 × Vec3) × Vec3) × UnitSphere3 => z.1.2 := by fun_prop
  have h5 : Measurable fun z : ((ℝ × Vec3 × Vec3) × Vec3) × UnitSphere3 =>
      (WithLp.ofLp z.2.1 : Vec3) :=
    (((PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).comp continuous_subtype_val).measurable).comp
      measurable_snd
  have hv : ∀ {u : ((ℝ × Vec3 × Vec3) × Vec3) × UnitSphere3 → Vec3}, Measurable u →
      Measurable fun z => h z.1.1.1 z.1.1.2.1 (u z) := fun hu => hh.comp (h1.prodMk (h2.prodMk hu))
  have hI : Measurable fun z : ((ℝ × Vec3 × Vec3) × Vec3) × UnitSphere3 =>
      collisionKernelB z.1.1.2.2 z.1.2 (WithLp.ofLp z.2.1) * F z.1.1.1 z.1.1.2.1 z.1.2 *
        pairDiff (h z.1.1.1 z.1.1.2.1) z.1.1.2.2 z.1.2 (WithLp.ofLp z.2.1) :=
    ((meas_kernel h3 h4 h5).mul (hF.comp (h1.prodMk (h2.prodMk h4)))).mul
      ((((hv (meas_postV h3 h4 h5)).add (hv (meas_postVStar h3 h4 h5))).sub (hv h3)).sub (hv h4))
  have hI2 := (hI.stronglyMeasurable.integral_prod_right' (ν := sphereMeasure3))
  exact (hI2.integral_prod_right' (ν := (volume : Measure Vec3))).measurable

/-! ### The background -/

lemma background_nonneg {T G C_F κ : ℝ} {F g : ℝ → Vec3 → Vec3 → ℝ}
    (hBG : IsTheorem41Background T G C_F κ F g) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) : 0 ≤ G := by
  obtain ⟨-, -, -, -, -, -, h, -⟩ := hBG
  refine le_trans ?_ (h s hs 0 0)
  positivity

lemma background_eq {T G C_F κ : ℝ} {F g : ℝ → Vec3 → Vec3 → ℝ}
    (hBG : IsTheorem41Background T G C_F κ F g) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) :
    F s = fun x v => unitMaxwellian v + κ * halfMaxwellian v * g s x v :=
  funext fun x => funext fun v => hBG.1 s hs x v

/-- The background is an admissible density for the collision estimate. -/
lemma background_admissible {T G C_F κ : ℝ} (hκ : 0 < κ) {F g : ℝ → Vec3 → Vec3 → ℝ}
    (hBG : IsTheorem41Background T G C_F κ F g) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) :
    Continuous (Function.uncurry (F s)) ∧ (∀ v, ContDiff ℝ 1 fun x => F s x v) ∧
      (∀ j, Continuous (Function.uncurry (gradX (F s) j))) ∧
      (∀ x v, |F s x v| ≤ (1 + κ * G) * halfMaxwellian v) ∧
      ∀ j x v, |gradX (F s) j x v| ≤ (1 + κ * G) * halfMaxwellian v := by
  have hG := background_nonneg hBG hs
  have hFs := background_eq hBG hs
  obtain ⟨-, -, -, hgc, hgd, hgg, hgb, hgb'⟩ := hBG
  have hslice : Continuous fun p : Vec3 × Vec3 => ((s, p) : ℝ × Vec3 × Vec3) := by fun_prop
  have hg1 : Continuous fun p : Vec3 × Vec3 => g s p.1 p.2 := hgc.comp hslice
  have hg2 : ∀ j, Continuous fun p : Vec3 × Vec3 => gradX (g s) j p.1 p.2 := fun j =>
    (hgg j).comp hslice
  have hM : Continuous fun p : Vec3 × Vec3 => unitMaxwellian p.2 := H2.continuous_M.comp continuous_snd
  have hϖ : Continuous fun p : Vec3 × Vec3 => halfMaxwellian p.2 :=
    H2.continuous_hM.comp continuous_snd
  have hgr : ∀ j x v, gradX (F s) j x v = κ * halfMaxwellian v * gradX (g s) j x v := fun j x v => by
    have h1 := (((hgd s v).differentiable (by simp) x).hasFDerivAt.const_mul
      (κ * halfMaxwellian v)).const_add (unitMaxwellian v)
    rw [hFs, Operators.gradX_eq_of_hasFDerivAt
      (h := fun x v => unitMaxwellian v + κ * halfMaxwellian v * g s x v) h1 j]
    rfl
  refine ⟨?_, fun v => ?_, fun j => ?_, fun x v => ?_, fun j x v => ?_⟩
  · rw [hFs]
    exact hM.add ((continuous_const.mul hϖ).mul hg1)
  · rw [hFs]
    exact contDiff_const.add (contDiff_const.mul (hgd s v))
  · have h1 : Continuous fun p : Vec3 × Vec3 => κ * halfMaxwellian p.2 * gradX (g s) j p.1 p.2 :=
      (continuous_const.mul hϖ).mul (hg2 j)
    exact h1.congr fun p => (hgr j p.1 p.2).symm
  · have h1 := Operators.abs_le_of_weight4 (hgb s hs x v)
    have h0 := H2.hM_pos v
    rw [hFs]
    calc |unitMaxwellian v + κ * halfMaxwellian v * g s x v|
        ≤ unitMaxwellian v + κ * halfMaxwellian v * |g s x v| := by
          refine (abs_add_le _ _).trans_eq ?_
          rw [abs_mul, abs_of_pos (H2.M_pos v), abs_of_pos (mul_pos hκ h0)]
      _ ≤ halfMaxwellian v + κ * halfMaxwellian v * G :=
          add_le_add (H2.M_le_hM v) (mul_le_mul_of_nonneg_left h1 (mul_pos hκ h0).le)
      _ = _ := by ring
  · have h1 := Operators.abs_le_of_weight4 (hgb' s hs j x v)
    have h0 := H2.hM_pos v
    rw [hgr, abs_mul, abs_of_pos (mul_pos hκ h0)]
    calc κ * halfMaxwellian v * |gradX (g s) j x v| ≤ κ * halfMaxwellian v * G :=
          mul_le_mul_of_nonneg_left h1 (mul_pos hκ h0).le
      _ ≤ _ := by nlinarith

/-! ### The curves on the whole line -/

/-- The point of `[0, t]` nearest to `r`. -/
noncomputable def clampT (t r : ℝ) : ℝ := max 0 (min t r)

lemma clampT_mem {t : ℝ} (ht : 0 ≤ t) (r : ℝ) : clampT t r ∈ Icc (0 : ℝ) t :=
  ⟨le_max_left _ _, max_le ht (min_le_left _ _)⟩

lemma clampT_of_mem {t r : ℝ} (hr : r ∈ Icc (0 : ℝ) t) : clampT t r = r := by
  unfold clampT
  rw [min_eq_right hr.2, max_eq_right hr.1]

lemma continuous_clampT (t : ℝ) : Continuous (clampT t) :=
  continuous_const.max (continuous_const.min continuous_id)

/-- The mild evolution, continued by constants outside `[0, t]`. -/
noncomputable def evoC (κ : ℝ) (F : ℝ → Vec3 → Vec3 → ℝ) (t : ℝ) (f : Vec3 → Vec3 → ℝ) (r : ℝ) :
    Vec3 → Vec3 → ℝ := mildEvolution κ F t f (clampT t r)

/-- Its collision term. -/
noncomputable def srcC (κ : ℝ) (F : ℝ → Vec3 → Vec3 → ℝ) (t : ℝ) (f : Vec3 → Vec3 → ℝ) (r : ℝ) :
    Vec3 → Vec3 → ℝ :=
  adjointCollision (F (clampT t r)) (mildEvolution κ F t f (clampT t r))

lemma evoC_of_mem {κ t r : ℝ} {F : ℝ → Vec3 → Vec3 → ℝ} {f : Vec3 → Vec3 → ℝ}
    (hr : r ∈ Icc (0 : ℝ) t) : evoC κ F t f r = mildEvolution κ F t f r := by
  unfold evoC; rw [clampT_of_mem hr]

lemma srcC_of_mem {κ t r : ℝ} {F : ℝ → Vec3 → Vec3 → ℝ} {f : Vec3 → Vec3 → ℝ}
    (hr : r ∈ Icc (0 : ℝ) t) :
    srcC κ F t f r = adjointCollision (F r) (mildEvolution κ F t f r) := by
  unfold srcC; rw [clampT_of_mem hr]

/-- From the integrated equation up to the terminal time to any two times. -/
lemma duhamel_between {κ t c : ℝ} {f : Vec3 → Vec3 → ℝ} {h a : ℝ → Vec3 → Vec3 → ℝ}
    (H : ∀ r ∈ Icc (0 : ℝ) t, ∀ x v : Vec3,
      IntegrableOn (fun s => a s (x + ((s - r) / κ) • v) v) (Icc r t) ∧
        h r x v = f (x + ((t - r) / κ) • v) v +
          c * ∫ s in Icc r t, a s (x + ((s - r) / κ) • v) v)
    {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) t) (hs' : s' ∈ Icc (0 : ℝ) t) (x v : Vec3) :
    h s x v = h s' (x + ((s' - s) / κ) • v) v + c * ∫ r in s..s', a r (x + ((r - s) / κ) • v) v := by
  have hp : ∀ r : ℝ, x + ((s' - s) / κ) • v + ((r - s') / κ) • v = x + ((r - s) / κ) • v := fun r => by
    rw [add_assoc, ← add_smul]
    congr 2
    ring
  obtain ⟨i1, e1⟩ := H s hs x v
  obtain ⟨i2, e2⟩ := H s' hs' (x + ((s' - s) / κ) • v) v
  simp only [hp] at i2 e2
  have j1 : IntervalIntegrable (fun r => a r (x + ((r - s) / κ) • v) v) volume s t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hs.2).mpr i1
  have j2 : IntervalIntegrable (fun r => a r (x + ((r - s) / κ) • v) v) volume s' t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hs'.2).mpr i2
  have h3 := intervalIntegral.integral_add_adjacent_intervals (j1.trans j2.symm) j2
  rw [e1, e2, integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hs.2, ← intervalIntegral.integral_of_le hs'.2, ← h3]
  ring

/-- The mild evolution solves the integrated equation along free flights on `[0, t]`. -/
theorem exists_isDuhamel {T G C_F κ : ℝ} (hκ : 0 < κ) {F g : ℝ → Vec3 → Vec3 → ℝ}
    (hBG : IsTheorem41Background T G C_F κ F g) {f : Vec3 → Vec3 → ℝ} (hf : IsKineticTest f)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ∃ b C b' C' : ℝ, b < 1 / 8 ∧ IsDuhamel κ t b C b' C' (evoC κ F t f) (srcC κ F t f) := by
  obtain ⟨b, C, hb0, hb, hspec⟩ := mildEvolution_spec hκ hBG hf
  obtain ⟨hgr, hcont, -, hduh⟩ := hspec t ht
  obtain ⟨C₀, -, hcoll⟩ := adjointCollision_growth
  have hG := background_nonneg hBG ht
  have hmem : ∀ r, clampT t r ∈ Icc (0 : ℝ) t := clampT_mem ht.1
  have hmemT : ∀ r, clampT t r ∈ Icc (0 : ℝ) T := fun r => ⟨(hmem r).1, (hmem r).2.trans ht.2⟩
  have hclm : Continuous fun q : ℝ × Vec3 × Vec3 => (clampT t q.1, q.2) :=
    ((continuous_clampT t).comp continuous_fst).prodMk continuous_snd
  have hhm : Measurable fun q : ℝ × Vec3 × Vec3 => evoC κ F t f q.1 q.2.1 q.2.2 :=
    (hcont.comp_continuous hclm fun q => ⟨hmem q.1, mem_univ _⟩).measurable
  have hFm : Measurable fun q : ℝ × Vec3 × Vec3 => F (clampT t q.1) q.2.1 q.2.2 := by
    have h1 : Continuous fun q : ℝ × Vec3 × Vec3 => unitMaxwellian q.2.2 +
        κ * halfMaxwellian q.2.2 * g (clampT t q.1) q.2.1 q.2.2 :=
      (H2.continuous_M.comp (continuous_snd.comp continuous_snd)).add
        ((continuous_const.mul (H2.continuous_hM.comp (continuous_snd.comp continuous_snd))).mul
          (hBG.2.2.2.1.comp hclm))
    have h2 : (fun q : ℝ × Vec3 × Vec3 => F (clampT t q.1) q.2.1 q.2.2) = fun q =>
        unitMaxwellian q.2.2 + κ * halfMaxwellian q.2.2 * g (clampT t q.1) q.2.1 q.2.2 :=
      funext fun q => hBG.1 _ (hmemT q.1) q.2.1 q.2.2
    rw [h2]
    exact h1.measurable
  refine ⟨b, C, b + (1 / 8 - b) / 2,
    C₀ * (1 + κ * G) * (1 + (Real.sqrt ((1 / 8 - b) / 2))⁻¹) * C, hb,
    fun r => hgr _ (hmem r), fun r => ?_, hhm,
    measurable_adjointCollision (F := fun r => F (clampT t r)) (h := evoC κ F t f) hFm hhm, ?_⟩
  · obtain ⟨p1, p2, p3, p4, p5⟩ := background_admissible hκ hBG (hmemT r)
    exact (hcoll b ((1 / 8 - b) / 2) (1 + κ * G) C hb0.le (by linarith) (by linarith)
      (by positivity) _ _ p1 p2 p3 p4 p5 (hgr _ (hmem r))).1
  · intro s hs s' hs' x v
    refine duhamel_between (f := f) (fun r hr x v => ?_) hs hs' x v
    have hsub : ∀ s ∈ Icc r t, s ∈ Icc (0 : ℝ) t := fun s hs => ⟨hr.1.trans hs.1, hs.2⟩
    have heq : ∀ s ∈ Icc r t, srcC κ F t f s (x + ((s - r) / κ) • v) v =
        adjointCollision (F s) (mildEvolution κ F t f s) (x + ((s - r) / κ) • v) v := fun s hs => by
      rw [srcC_of_mem (hsub s hs)]
    obtain ⟨q1, q2⟩ := hduh r hr x v
    refine ⟨q1.congr_fun (fun s hs => (heq s hs).symm) measurableSet_Icc, ?_⟩
    rw [evoC_of_mem hr, q2, setIntegral_congr_fun measurableSet_Icc heq]

end HardSphereFluctuations.Lemma62.MildEvolution.MildEnergySolutionAux
