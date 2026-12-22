-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.Background
import HardSphereFluctuations.Lemma62.H2_Basic
import HardSphereFluctuations.Lemma62.H2_LinBoltz
import HardSphereFluctuations.Proofs.OperatorAndBackground
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Pointwise bounds of the products in the collision integral

By conservation of energy a product of a Gaussian at `v'` and a Gaussian at `v_*'` is a product of Gaussians at `v` and
`v_*`. The remaining inequalities are about real numbers: the negative part of a product, and a difference
of two products.
-/

namespace HardSphereFluctuations.Proofs.Background.PositivityAux

open scoped BigOperators
open MeasureTheory Set HardSphereFluctuations.Lemma62

lemma sqrtM_le {α : ℝ} (hα : α ≤ 1 / 4) (w : Vec3) :
    Real.sqrt (unitMaxwellian w) ≤ Real.exp (-(α * normSq3 w)) := by
  refine (H2.hM_le_exp w).trans (Real.exp_le_exp.mpr ?_)
  nlinarith [H2.normSq3_nn w]

lemma sphere_normSq3 (ω : UnitSphere3) : normSq3 (WithLp.ofLp ω.1) = 1 := by
  have h1 : ‖ω.1‖ = 1 := by simp
  have h2 := EuclideanSpace.real_norm_sq_eq ω.1
  rw [h1] at h2
  simp only [normSq3, dot3, Fin.sum_univ_three] at h2 ⊢
  linarith

/-- `B ≤ 2 m(v) m(v_*)`. -/
lemma collisionKernelB_le (v w ω : Vec3) (hω : normSq3 ω = 1) :
    collisionKernelB v w ω ≤ 2 * (weightM v * weightM w) := by
  have hv := H2.normSq3_nn v
  have hw := H2.normSq3_nn w
  have hmv : 0 ≤ weightM v := Real.sqrt_nonneg _
  have hmw : 0 ≤ weightM w := Real.sqrt_nonneg _
  refine max_le (by positivity) ((le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (by positivity)))
  have hcs : dot3 (sub3 v w) ω ^ 2 ≤ normSq3 (sub3 v w) * normSq3 ω := by
    simp only [normSq3, dot3, Fin.sum_univ_three]
    nlinarith [sq_nonneg (sub3 v w 0 * ω 1 - sub3 v w 1 * ω 0), sq_nonneg (sub3 v w 0 * ω 2 - sub3 v w 2 * ω 0),
      sq_nonneg (sub3 v w 1 * ω 2 - sub3 v w 2 * ω 1)]
  have hsub : normSq3 (sub3 v w) ≤ 2 * normSq3 v + 2 * normSq3 w := by
    simp only [normSq3, dot3, sub3, Fin.sum_univ_three]
    nlinarith [sq_nonneg (v 0 + w 0), sq_nonneg (v 1 + w 1), sq_nonneg (v 2 + w 2)]
  have e1 : weightM v ^ 2 = 1 + normSq3 v := Real.sq_sqrt (by linarith)
  have e2 : weightM w ^ 2 = 1 + normSq3 w := Real.sq_sqrt (by linarith)
  rw [hω, mul_one] at hcs
  calc dot3 (sub3 v w) ω ^ 2 ≤ 2 * normSq3 v + 2 * normSq3 w := hcs.trans hsub
    _ ≤ 4 * ((1 + normSq3 v) * (1 + normSq3 w)) := by nlinarith [mul_nonneg hv hw]
    _ = (2 * (weightM v * weightM w)) ^ 2 := by rw [← e1, ← e2]; ring

/-- The four products are at most `8 m(v) e^{-α |v|²} m(v_*) e^{-|v_*|²/10}`. -/
lemma products_le {α : ℝ} (hα : 1 / 10 ≤ α) (hα' : α ≤ 1 / 4) (v w ω : Vec3) (hω : normSq3 ω = 1) :
    collisionKernelB v w ω *
      (Real.exp (-(α * normSq3 (postCollisionV v w ω))) * Real.sqrt (unitMaxwellian (postCollisionVStar v w ω)) +
        Real.exp (-(α * normSq3 (postCollisionVStar v w ω))) * Real.sqrt (unitMaxwellian (postCollisionV v w ω)) +
        Real.exp (-(α * normSq3 v)) * Real.sqrt (unitMaxwellian w) +
        Real.exp (-(α * normSq3 w)) * Real.sqrt (unitMaxwellian v)) ≤
      8 * weightM v * Real.exp (-(α * normSq3 v)) * (weightM w * Real.exp (-(1 / 10 * normSq3 w))) := by
  have hE := (HardSphereFluctuations.Proofs.elastic_collision_invariants_proof v w ω hω).2.1
  set E := Real.exp (-(α * normSq3 v)) * Real.exp (-(1 / 10 * normSq3 w)) with hEdef
  have hprod : ∀ y z : Vec3, normSq3 y + normSq3 z = normSq3 v + normSq3 w →
      Real.exp (-(α * normSq3 y)) * Real.sqrt (unitMaxwellian z) ≤ E := fun y z hyz => by
    refine (mul_le_mul_of_nonneg_left (sqrtM_le hα' z) (Real.exp_pos _).le).trans ?_
    rw [hEdef, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 : α * normSq3 y + α * normSq3 z = α * normSq3 v + α * normSq3 w := by rw [← mul_add, hyz, mul_add]
    nlinarith [H2.normSq3_nn w]
  have h1 := hprod _ _ hE
  have h2 := hprod _ _ ((add_comm _ _).trans hE)
  have h3 := hprod v w rfl
  have h4 := hprod w v (add_comm _ _)
  have hE0 : 0 < E := by positivity
  have hm : 0 ≤ weightM v * weightM w := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  calc _ ≤ collisionKernelB v w ω * (4 * E) :=
        mul_le_mul_of_nonneg_left (by linarith) (le_max_left _ _)
    _ ≤ 2 * (weightM v * weightM w) * (4 * E) :=
        mul_le_mul_of_nonneg_right (collisionKernelB_le v w ω hω) (by positivity)
    _ = _ := by rw [hEdef]; ring

lemma integrable_weight_exp :
    Integrable (fun w : Vec3 => weightM w * Real.exp (-(1 / 10 * normSq3 w))) volume := by
  have hc : Continuous weightM := Real.continuous_sqrt.comp (continuous_const.add H2.continuous_normSq3)
  refine (H2.integrable_poly_exp 1 (a := 1 / 10) (by norm_num)).mono'
    (hc.mul (Real.continuous_exp.comp (continuous_const.mul H2.continuous_normSq3).neg)).aestronglyMeasurable
    (ae_of_all _ fun w => ?_)
  have h0 := H2.normSq3_nn w
  have hm : 0 ≤ weightM w := Real.sqrt_nonneg _
  have h1 : weightM w ≤ 1 + normSq3 w := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  rw [Real.norm_of_nonneg (mul_nonneg hm (Real.exp_pos _).le), pow_one]
  exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le

/-- `m(v_*) e^{-|v_*|²/10}` is integrable over `ℝ³ × S²`. -/
lemma integrable_weight_exp_prod :
    Integrable (fun p : Vec3 × UnitSphere3 => weightM p.1 * Real.exp (-(1 / 10 * normSq3 p.1)))
      ((volume : Measure Vec3).prod sphereMeasure3) := by
  simpa using integrable_weight_exp.mul_prod (integrable_const (1 : ℝ) (μ := sphereMeasure3))

/-- The loss and gain terms in the equation of the negative part. -/
lemma neg_collision_le {C B a b c d ea eb ec ed ma mb mc md : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hea : 0 ≤ ea) (heb : 0 ≤ eb) (hec : 0 ≤ ec) (hed : 0 ≤ ed) (hma : 0 ≤ ma) (hmb : 0 ≤ mb)
    (hmc : 0 ≤ mc) (hmd : 0 ≤ md) (ha : |a| ≤ C * ma) (hb : |b| ≤ C * mb) (hd : |d| ≤ C * md)
    (hna : max (-a) 0 ≤ B * ea) (hnb : max (-b) 0 ≤ B * eb) (hnc : max (-c) 0 ≤ B * ec) (hc : c ≤ 0) :
    -(a * b - c * d) ≤ C * B * (ea * mb + eb * ma + ec * md + ed * mc) := by
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  have hd' := abs_le.mp hd
  have h1 := (le_max_left _ _).trans hna
  have h2 := (le_max_left _ _).trans hnb
  have h3 := (le_max_left _ _).trans hnc
  have hBa := mul_nonneg hB hea
  have hBb := mul_nonneg hB heb
  have hBc := mul_nonneg hB hec
  have hgain : -(a * b) ≤ B * ea * (C * mb) + B * eb * (C * ma) := by
    have hCa := mul_nonneg hC hma
    have hCb := mul_nonneg hC hmb
    rcases le_total 0 a with h | h <;> rcases le_total 0 b with h' | h'
    · nlinarith [mul_nonneg h h', mul_nonneg hBa hCb, mul_nonneg hBb hCa]
    · nlinarith [mul_le_mul h2 ha'.2 h hBb, mul_nonneg hBa hCb]
    · nlinarith [mul_le_mul h1 hb'.2 h' hBa, mul_nonneg hBb hCa]
    · nlinarith [mul_nonneg (neg_nonneg.mpr h) (neg_nonneg.mpr h'), mul_nonneg hBa hCb, mul_nonneg hBb hCa]
  have hloss : c * d ≤ B * ec * (C * md) := by
    have h4 : -c * -d ≤ B * ec * (C * md) :=
      (mul_le_mul_of_nonneg_left (by linarith [hd'.1] : -d ≤ C * md) (neg_nonneg.mpr hc)).trans
        (mul_le_mul_of_nonneg_right h3 (mul_nonneg hC hmd))
    linarith [neg_mul_neg c d]
  have h5 : 0 ≤ C * B * (ed * mc) := by positivity
  linarith

/-- A difference of two products of bounded factors. -/
lemma abs_mul_sub_mul_le {C B a₁ b₁ a₂ b₂ ea eb ma mb : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B) (hea : 0 ≤ ea)
    (hma : 0 ≤ ma) (hb : |b₁| ≤ C * mb) (ha : |a₂| ≤ C * ma)
    (hda : |a₁ - a₂| ≤ B * ea) (hdb : |b₁ - b₂| ≤ B * eb) :
    |a₁ * b₁ - a₂ * b₂| ≤ C * B * (ea * mb + eb * ma) := by
  have e : a₁ * b₁ - a₂ * b₂ = (a₁ - a₂) * b₁ + a₂ * (b₁ - b₂) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h1 := mul_le_mul hda hb (abs_nonneg _) (mul_nonneg hB hea)
  have h2 := mul_le_mul ha hdb (abs_nonneg _) (mul_nonneg hC hma)
  linarith

end HardSphereFluctuations.Proofs.Background.PositivityAux
