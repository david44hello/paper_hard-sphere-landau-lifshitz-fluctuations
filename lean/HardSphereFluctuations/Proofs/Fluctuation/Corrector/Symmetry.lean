-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Background.FluxCorrectors.Moments
public import HardSphereFluctuations.Proofs.Background.GammaBounds.Orth
import HardSphereFluctuations.Lemma62.H2_Basic
import HardSphereFluctuations.Proofs.OperatorAndBackground
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The collision symmetries for functions of growth `e^{|v|²/8}`

The weight `B M M_*` keeps its value under `(v, v_*, ω) ↦ (v_*, v, -ω)` and under `(v, v_*, ω) ↦ (v_*', v', ω)`.
The first map keeps `Δχ`, the second one changes its sign. This gives `∫ B M M_* Δφ Δχ = 4 ⟨φ L χ⟩` and, for
collision invariants `r` and `a`, `⟨r B_{√M a} χ⟩ = ⟨r a L χ⟩`.
-/

namespace HardSphereFluctuations.Proofs.Fluctuation.CorrectorAux

open scoped BigOperators
open MeasureTheory Set HardSphereFluctuations.Lemma62.H2
open HardSphereFluctuations.Lemma62 (halfMaxwellian adjointPerturbVel)
open HardSphereFluctuations.Lemma62.H3 (sphere_normSq)
open HardSphereFluctuations.Lemma62.Operators (negS)
open HardSphereFluctuations.Proofs.Background
open HardSphereFluctuations.Proofs.Background.FluxCorrectorsAux (IsTame one_le_one_add)
open HardSphereFluctuations.Proofs.Background.GammaBoundsAux (CollV collP collV om flipV revV wK qK mp_flipV
  mp_revV wK_flipV wK_revV half_post postV_flip postVStar_flip dot_exch dot_post normSq_post
  integral_transfer integrable_collV absDot_le_mul kernelB_le_absDot kernelB_nonneg continuous_kernelV
  continuous_postV continuous_postVStar)

attribute [local instance] HardSphereFluctuations.Lemma62.H3.sphere_finite

/-! ### The weight and the difference -/

/-- The weight `B M M_*`. -/
noncomputable def wM (t : CollV) : ℝ :=
  collisionKernelB t.1 t.2.1 (om t.2.2) * unitMaxwellian t.1 * unitMaxwellian t.2.1

/-- The difference `Δχ` on the collision space. -/
noncomputable def pdV (χ : Vec3 → ℝ) (t : CollV) : ℝ := pairDiff χ t.1 t.2.1 (om t.2.2)

/-- The energy `|v|² + |v_*|²`. -/
noncomputable def enV (t : CollV) : ℝ := normSq3 t.1 + normSq3 t.2.1

lemma wM_eq (t : CollV) : wM t = wK t * (halfMaxwellian t.1 * halfMaxwellian t.2.1) := by
  unfold wM wK qK
  rw [← hM_sq t.1, ← hM_sq t.2.1]; ring

lemma wM_flipV (t : CollV) : wM (flipV t) = wM t := by
  rw [wM_eq, wM_eq, wK_flipV]
  change wK t * (halfMaxwellian t.2.1 * halfMaxwellian t.1) = _
  ring

lemma wM_revV (t : CollV) : wM (revV t) = wM t := by
  rw [wM_eq, wM_eq, wK_revV]
  obtain ⟨v, w, ω⟩ := t
  change wK (v, w, ω) * (halfMaxwellian (postCollisionVStar v w (om ω)) *
    halfMaxwellian (postCollisionV v w (om ω))) = wK (v, w, ω) * (halfMaxwellian v * halfMaxwellian w)
  rw [mul_comm (halfMaxwellian (postCollisionVStar v w (om ω))), half_post]

lemma pdV_flipV (χ : Vec3 → ℝ) (t : CollV) : pdV χ (flipV t) = pdV χ t := by
  obtain ⟨v, w, ω⟩ := t
  change χ (postCollisionV w v (om (negS ω))) + χ (postCollisionVStar w v (om (negS ω))) - χ w - χ v =
    χ (postCollisionV v w (om ω)) + χ (postCollisionVStar v w (om ω)) - χ v - χ w
  rw [postV_flip, postVStar_flip]; ring

lemma dot_rev (v w : Vec3) (ω : UnitSphere3) :
    dot3 (sub3 (postCollisionVStar v w (om ω)) (postCollisionV v w (om ω))) (om ω) =
      dot3 (sub3 v w) (om ω) := by
  rw [dot_exch, dot_post, neg_neg]

lemma postV_rev (v w : Vec3) (ω : UnitSphere3) :
    postCollisionV (postCollisionVStar v w (om ω)) (postCollisionV v w (om ω)) (om ω) = w := by
  funext i
  change postCollisionVStar v w (om ω) i - dot3 (sub3 (postCollisionVStar v w (om ω))
    (postCollisionV v w (om ω))) (om ω) * om ω i = w i
  rw [dot_rev]; unfold postCollisionVStar; ring

lemma postVStar_rev (v w : Vec3) (ω : UnitSphere3) :
    postCollisionVStar (postCollisionVStar v w (om ω)) (postCollisionV v w (om ω)) (om ω) = v := by
  funext i
  change postCollisionV v w (om ω) i + dot3 (sub3 (postCollisionVStar v w (om ω))
    (postCollisionV v w (om ω))) (om ω) * om ω i = v i
  rw [dot_rev]; unfold postCollisionV; ring

lemma pdV_revV (χ : Vec3 → ℝ) (t : CollV) : pdV χ (revV t) = -pdV χ t := by
  obtain ⟨v, w, ω⟩ := t
  change χ (postCollisionV (postCollisionVStar v w (om ω)) (postCollisionV v w (om ω)) (om ω)) +
      χ (postCollisionVStar (postCollisionVStar v w (om ω)) (postCollisionV v w (om ω)) (om ω)) -
      χ (postCollisionVStar v w (om ω)) - χ (postCollisionV v w (om ω)) =
    -(χ (postCollisionV v w (om ω)) + χ (postCollisionVStar v w (om ω)) - χ v - χ w)
  rw [postV_rev, postVStar_rev]; ring

/-! ### Growth -/

/-- A continuous function of growth `e^{|v|²/8}`. -/
structure Slow (φ : Vec3 → ℝ) : Prop where
  cont : Continuous φ
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ v, |φ v| ≤ C * Real.exp (normSq3 v / 8)

/-- A continuous function on the collision space of growth `e^{(|v|² + |v_*|²)/8}`. -/
structure SlowV (Φ : CollV → ℝ) : Prop where
  cont : Continuous Φ
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ t, |Φ t| ≤ C * Real.exp (enV t / 8)

lemma Slow.of_tame {φ : Vec3 → ℝ} (h : IsTame φ) : Slow φ := by
  obtain ⟨C, n, hC, hb⟩ := h.bound
  obtain ⟨K, hK, hE⟩ := one_add_pow_le_exp n (show (0 : ℝ) < 1 / 8 by norm_num)
  refine ⟨h.cont, C * K, mul_nonneg hC hK.le, fun v => (hb v).trans ?_⟩
  rw [mul_assoc, show normSq3 v / 8 = 1 / 8 * normSq3 v by ring]
  exact mul_le_mul_of_nonneg_left (hE _ (normSq3_nn v)) hC

/-- A function of growth `e^{|v|²/8}` at a velocity of at most the total energy. -/
lemma Slow.comp {φ : Vec3 → ℝ} (h : Slow φ) {Θ : CollV → Vec3} (hΘ : Continuous Θ)
    (hE : ∀ t, normSq3 (Θ t) ≤ enV t) : SlowV (fun t => φ (Θ t)) := by
  obtain ⟨C, hC, hb⟩ := h.bound
  refine ⟨h.cont.comp hΘ, C, hC, fun t => (hb _).trans (mul_le_mul_of_nonneg_left ?_ hC)⟩
  exact Real.exp_le_exp.mpr (by linarith [hE t])

lemma Slow.at_v {φ : Vec3 → ℝ} (h : Slow φ) : SlowV (fun t => φ t.1) :=
  h.comp continuous_fst fun _ => le_add_of_nonneg_right (normSq3_nn _)

lemma Slow.at_vStar {φ : Vec3 → ℝ} (h : Slow φ) : SlowV (fun t => φ t.2.1) :=
  h.comp (continuous_fst.comp continuous_snd) fun _ => le_add_of_nonneg_left (normSq3_nn _)

lemma Slow.at_post {φ : Vec3 → ℝ} (h : Slow φ) :
    SlowV (fun t => φ (postCollisionV t.1 t.2.1 (om t.2.2))) :=
  h.comp continuous_postV fun t => by
    have h1 := normSq_post t.1 t.2.1 t.2.2
    have h2 := normSq3_nn (postCollisionVStar t.1 t.2.1 (om t.2.2))
    unfold enV; linarith

lemma Slow.at_postStar {φ : Vec3 → ℝ} (h : Slow φ) :
    SlowV (fun t => φ (postCollisionVStar t.1 t.2.1 (om t.2.2))) :=
  h.comp continuous_postVStar fun t => by
    have h1 := normSq_post t.1 t.2.1 t.2.2
    have h2 := normSq3_nn (postCollisionV t.1 t.2.1 (om t.2.2))
    unfold enV; linarith

lemma SlowV.add {Φ Ψ : CollV → ℝ} (h : SlowV Φ) (k : SlowV Ψ) : SlowV (fun t => Φ t + Ψ t) := by
  obtain ⟨C, hC, hb⟩ := h.bound
  obtain ⟨K, hK, kb⟩ := k.bound
  refine ⟨h.cont.add k.cont, C + K, add_nonneg hC hK, fun t => (abs_add_le _ _).trans ?_⟩
  rw [add_mul]; exact add_le_add (hb t) (kb t)

lemma SlowV.sub {Φ Ψ : CollV → ℝ} (h : SlowV Φ) (k : SlowV Ψ) : SlowV (fun t => Φ t - Ψ t) := by
  obtain ⟨C, hC, hb⟩ := h.bound
  obtain ⟨K, hK, kb⟩ := k.bound
  refine ⟨h.cont.sub k.cont, C + K, add_nonneg hC hK, fun t => (abs_sub _ _).trans ?_⟩
  rw [add_mul]; exact add_le_add (hb t) (kb t)

lemma Slow.pdV {χ : Vec3 → ℝ} (h : Slow χ) : SlowV (pdV χ) :=
  ((h.at_post.add h.at_postStar).sub h.at_v).sub h.at_vStar

/-- The product `r(v) a(v_*)`. -/
lemma Slow.mul_two {r a : Vec3 → ℝ} (hr : Slow r) (ha : Slow a) : SlowV (fun t => r t.1 * a t.2.1) := by
  obtain ⟨C, hC, hb⟩ := hr.bound
  obtain ⟨K, hK, kb⟩ := ha.bound
  refine ⟨(hr.cont.comp continuous_fst).mul (ha.cont.comp (continuous_fst.comp continuous_snd)), C * K,
    mul_nonneg hC hK, fun t => ?_⟩
  rw [abs_mul]
  calc |r t.1| * |a t.2.1| ≤ (C * Real.exp (normSq3 t.1 / 8)) * (K * Real.exp (normSq3 t.2.1 / 8)) :=
        mul_le_mul (hb _) (kb _) (abs_nonneg _) (mul_nonneg hC (Real.exp_pos _).le)
    _ = C * K * Real.exp (enV t / 8) := by
        rw [show enV t / 8 = normSq3 t.1 / 8 + normSq3 t.2.1 / 8 by unfold enV; ring, Real.exp_add]; ring

lemma continuous_wM : Continuous wM :=
  (continuous_kernelV.mul (continuous_M.comp continuous_fst)).mul
    (continuous_M.comp (continuous_fst.comp continuous_snd))

lemma wM_nonneg (t : CollV) : 0 ≤ wM t :=
  mul_nonneg (mul_nonneg (kernelB_nonneg _ _ _) (M_pos _).le) (M_pos _).le

/-- `m M e^{|v|²/4} ≤ (1 + |v|²) e^{-|v|²/4}`. -/
lemma weight_M_exp_le (v : Vec3) : weightM v * unitMaxwellian v * Real.exp (normSq3 v / 4) ≤
    (1 + normSq3 v) ^ 1 * Real.exp (-(1 / 4 * normSq3 v)) := by
  have h0 := normSq3_nn v
  have h1 : weightM v ≤ (1 + normSq3 v) ^ 1 := by
    unfold weightM; exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have h2 : unitMaxwellian v * Real.exp (normSq3 v / 4) ≤ Real.exp (-(1 / 4 * normSq3 v)) := by
    have h3 : (2 * Real.pi) ^ (-(3 : ℝ) / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.two_le_pi]) (by norm_num)
    unfold unitMaxwellian
    rw [mul_assoc, ← Real.exp_add]
    refine (mul_le_of_le_one_left (Real.exp_pos _).le h3).trans (le_of_eq ?_)
    congr 1; ring
  rw [mul_assoc]
  exact mul_le_mul h1 h2 (mul_nonneg (M_pos v).le (Real.exp_pos _).le) (by positivity)

/-- The weight `B M M_*` integrates the product of two functions of growth `e^{(|v|² + |v_*|²)/8}`. -/
lemma integrable_wM_mul {Φ Ψ : CollV → ℝ} (h : SlowV Φ) (k : SlowV Ψ) :
    Integrable (fun t => wM t * (Φ t * Ψ t)) collV := by
  obtain ⟨C, hC, hb⟩ := h.bound
  obtain ⟨K, hK, kb⟩ := k.bound
  have hI := integrable_poly_exp 1 (show (0 : ℝ) < 1 / 4 by norm_num)
  refine integrable_collV (continuous_wM.mul (h.cont.mul k.cont)) (hI.const_mul (4 * C * K)) hI fun t => ?_
  have hm1 := (weightM_pos t.1).le
  have hm2 := (weightM_pos t.2.1).le
  have hM1 := (M_pos t.1).le
  have hM2 := (M_pos t.2.1).le
  have hB : wM t ≤ 4 * (weightM t.1 * weightM t.2.1) * unitMaxwellian t.1 * unitMaxwellian t.2.1 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((kernelB_le_absDot t).trans (absDot_le_mul t)) hM1) hM2
  have hP : |Φ t * Ψ t| ≤ C * K * (Real.exp (normSq3 t.1 / 4) * Real.exp (normSq3 t.2.1 / 4)) := by
    rw [abs_mul]
    refine (mul_le_mul (hb t) (kb t) (abs_nonneg _) (mul_nonneg hC (Real.exp_pos _).le)).trans (le_of_eq ?_)
    have e : Real.exp (enV t / 8) * Real.exp (enV t / 8) =
        Real.exp (normSq3 t.1 / 4) * Real.exp (normSq3 t.2.1 / 4) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; unfold enV; ring
    rw [← e]; ring
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (wM_nonneg t)]
  calc wM t * |Φ t * Ψ t|
      ≤ (4 * (weightM t.1 * weightM t.2.1) * unitMaxwellian t.1 * unitMaxwellian t.2.1) *
          (C * K * (Real.exp (normSq3 t.1 / 4) * Real.exp (normSq3 t.2.1 / 4))) :=
        mul_le_mul hB hP (abs_nonneg _) (by positivity)
    _ = 4 * C * K * ((weightM t.1 * unitMaxwellian t.1 * Real.exp (normSq3 t.1 / 4)) *
          (weightM t.2.1 * unitMaxwellian t.2.1 * Real.exp (normSq3 t.2.1 / 4))) := by ring
    _ ≤ 4 * C * K * (((1 + normSq3 t.1) ^ 1 * Real.exp (-(1 / 4 * normSq3 t.1))) *
          ((1 + normSq3 t.2.1) ^ 1 * Real.exp (-(1 / 4 * normSq3 t.2.1)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (weight_M_exp_le _) (weight_M_exp_le _)
          (by positivity) ((by positivity : (0 : ℝ) ≤ _).trans (weight_M_exp_le _))) (by positivity)
    _ = _ := by ring

/-! ### The two symmetries -/

lemma integral_wM_flipV {Φ : CollV → ℝ} (h : Integrable (fun t => wM t * Φ t) collV) :
    ∫ t, wM t * Φ (flipV t) ∂collV = ∫ t, wM t * Φ t ∂collV := by
  rw [← (integral_transfer mp_flipV h).2]
  exact integral_congr_ae (ae_of_all _ fun t => by simp only [wM_flipV])

lemma integral_wM_revV {Φ : CollV → ℝ} (h : Integrable (fun t => wM t * Φ t) collV) :
    ∫ t, wM t * Φ (revV t) ∂collV = ∫ t, wM t * Φ t ∂collV := by
  rw [← (integral_transfer mp_revV h).2]
  exact integral_congr_ae (ae_of_all _ fun t => by simp only [wM_revV])

lemma integral_four {F f₁ f₂ f₃ f₄ : CollV → ℝ} (h₁ : Integrable f₁ collV) (h₂ : Integrable f₂ collV)
    (h₃ : Integrable f₃ collV) (h₄ : Integrable f₄ collV) (e : ∀ t, F t = f₁ t + f₂ t + f₃ t + f₄ t) :
    ∫ t, F t ∂collV = ∫ t, f₁ t ∂collV + ∫ t, f₂ t ∂collV + ∫ t, f₃ t ∂collV + ∫ t, f₄ t ∂collV := by
  rw [integral_congr_ae (ae_of_all _ e),
    integral_add (f := fun t => f₁ t + f₂ t + f₃ t) ((h₁.add h₂).add h₃) h₄,
    integral_add (f := fun t => f₁ t + f₂ t) (h₁.add h₂) h₃, integral_add h₁ h₂]

/-- `∫ B M M_* Δφ Δχ = -4 ∫ B M M_* φ Δχ`. -/
theorem integral_pdV_pdV {φ χ : Vec3 → ℝ} (hφ : Slow φ) (hχ : Slow χ) :
    ∫ t, wM t * (pdV φ t * pdV χ t) ∂collV = -4 * ∫ t, wM t * (φ t.1 * pdV χ t) ∂collV := by
  have i1 := integrable_wM_mul hφ.at_v hχ.pdV
  have i2 := integrable_wM_mul hφ.at_vStar hχ.pdV
  have i3 := integrable_wM_mul hφ.at_post hχ.pdV
  have i4 := integrable_wM_mul hφ.at_postStar hχ.pdV
  have e2 : ∫ t, wM t * (φ t.2.1 * pdV χ t) ∂collV = ∫ t, wM t * (φ t.1 * pdV χ t) ∂collV := by
    rw [← integral_wM_flipV i1]
    exact integral_congr_ae (ae_of_all _ fun t => by simp only [pdV_flipV]; rfl)
  have e4 : ∫ t, wM t * (φ (postCollisionVStar t.1 t.2.1 (om t.2.2)) * pdV χ t) ∂collV =
      -∫ t, wM t * (φ t.1 * pdV χ t) ∂collV := by
    rw [← integral_wM_revV i1, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [pdV_revV]
    change _ = -(wM t * (φ (postCollisionVStar t.1 t.2.1 (om t.2.2)) * -pdV χ t))
    ring
  have e3 : ∫ t, wM t * (φ (postCollisionV t.1 t.2.1 (om t.2.2)) * pdV χ t) ∂collV =
      -∫ t, wM t * (φ t.2.1 * pdV χ t) ∂collV := by
    rw [← integral_wM_revV i2, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [pdV_revV]
    change _ = -(wM t * (φ (postCollisionV t.1 t.2.1 (om t.2.2)) * -pdV χ t))
    ring
  have hs := integral_four (F := fun t => wM t * (pdV φ t * pdV χ t)) i3 i4 i1.neg i2.neg fun t => by
    simp only [Pi.neg_apply]
    unfold pdV pairDiff; ring
  simp only [Pi.neg_apply, integral_neg] at hs
  rw [hs, e3, e4, e2]; ring

/-- `∫ B M M_* r a_* Δχ = -∫ B M M_* r a Δχ` for collision invariants `r` and `a`. -/
theorem integral_invariants {r a χ : Vec3 → ℝ} (hr : Slow r) (ha : Slow a)
    (hra : Slow (fun v => r v * a v)) (hχ : Slow χ) (hr0 : ∀ t, pdV r t = 0) (ha0 : ∀ t, pdV a t = 0) :
    ∫ t, wM t * (r t.1 * a t.2.1 * pdV χ t) ∂collV = -∫ t, wM t * (r t.1 * a t.1 * pdV χ t) ∂collV := by
  have i1 := integrable_wM_mul (hr.mul_two ha) hχ.pdV
  have i2 := integrable_wM_mul hra.at_v hχ.pdV
  have e1 := integral_wM_flipV i1
  have e2 := integral_wM_flipV i2
  have j1 : Integrable (fun t => wM t * (r t.2.1 * a t.1 * pdV χ t)) collV :=
    (integral_transfer mp_flipV i1).1.congr (ae_of_all _ fun t => by simp only [wM_flipV, pdV_flipV]; rfl)
  have j2 : Integrable (fun t => wM t * (r t.2.1 * a t.2.1 * pdV χ t)) collV :=
    integrable_wM_mul hra.at_vStar hχ.pdV
  simp only [pdV_flipV] at e1 e2
  change ∫ t, wM t * (r t.2.1 * a t.1 * pdV χ t) ∂collV = _ at e1
  change ∫ t, wM t * (r t.2.1 * a t.2.1 * pdV χ t) ∂collV = _ at e2
  -- the symmetric product `(r + r_*) (a + a_*) Δχ` changes its sign
  set Φ : CollV → ℝ := fun t => (r t.1 + r t.2.1) * (a t.1 + a t.2.1) * pdV χ t with hΦ
  have eΦ : ∀ t, wM t * Φ t = wM t * (r t.1 * a t.1 * pdV χ t) + wM t * (r t.1 * a t.2.1 * pdV χ t) +
      wM t * (r t.2.1 * a t.1 * pdV χ t) + wM t * (r t.2.1 * a t.2.1 * pdV χ t) := fun t => by
    rw [hΦ]; ring
  have hI : Integrable (fun t => wM t * Φ t) collV :=
    (((i2.add i1).add j1).add j2).congr (ae_of_all _ fun t => (eΦ t).symm)
  have hrev : ∀ t, Φ (revV t) = -Φ t := fun t => by
    have h1 := hr0 t
    have h2 := ha0 t
    unfold pdV pairDiff at h1 h2
    have h3 : r (postCollisionVStar t.1 t.2.1 (om t.2.2)) + r (postCollisionV t.1 t.2.1 (om t.2.2)) =
        r t.1 + r t.2.1 := by linarith
    have h4 : a (postCollisionVStar t.1 t.2.1 (om t.2.2)) + a (postCollisionV t.1 t.2.1 (om t.2.2)) =
        a t.1 + a t.2.1 := by linarith
    simp only [hΦ, pdV_revV]
    change (r (postCollisionVStar t.1 t.2.1 (om t.2.2)) + r (postCollisionV t.1 t.2.1 (om t.2.2))) *
      (a (postCollisionVStar t.1 t.2.1 (om t.2.2)) + a (postCollisionV t.1 t.2.1 (om t.2.2))) * -pdV χ t = _
    rw [h3, h4]; ring
  have h0 := integral_wM_revV hI
  simp only [hrev, mul_neg, integral_neg] at h0
  have hs := integral_four i2 i1 j1 j2 eΦ
  linarith

/-! ### Iterated integrals -/

lemma integral_iter {F : CollV → ℝ} (hF : Integrable F collV) :
    ∫ v : Vec3, ∫ w : Vec3, ∫ ω : UnitSphere3, F (v, (w, ω)) ∂sphereMeasure3 = ∫ t, F t ∂collV := by
  rw [integral_prod _ hF]
  refine integral_congr_ae ?_
  filter_upwards [hF.prod_right_ae] with v hv
  exact (integral_prod _ hv).symm

/-- `⟨φ L χ⟩ = -∫ B M M_* φ Δχ`. -/
theorem integral_mul_linearizedCollision {φ χ : Vec3 → ℝ} (hφ : Slow φ) (hχ : Slow χ) :
    ∫ v : Vec3, unitMaxwellian v * (φ v * linearizedCollision χ v) =
      -∫ t, wM t * (φ t.1 * pdV χ t) ∂collV := by
  rw [integral_prod _ (integrable_wM_mul hφ.at_v hχ.pdV), ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only
  unfold linearizedCollision
  rw [← mul_assoc, ← integral_const_mul, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [linearizedIntegrand, wM, pdV]
  ring

/-- `⟨r B_{√M a} χ⟩ = ∫ B M M_* r a_* Δχ`. -/
theorem integral_mul_adjointPerturb {r a χ : Vec3 → ℝ} (hr : Slow r) (ha : Slow a) (hχ : Slow χ) :
    ∫ v : Vec3, unitMaxwellian v *
        (r v * adjointPerturbVel (fun w => halfMaxwellian w * a w) χ v) =
      ∫ t, wM t * (r t.1 * a t.2.1 * pdV χ t) ∂collV := by
  rw [← integral_iter (integrable_wM_mul (hr.mul_two ha) hχ.pdV)]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only
  unfold adjointPerturbVel
  rw [← mul_assoc, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [wM, pdV]
  rw [← hM_sq w]; ring

/-- `½ ∫ B M M_* Δφ Δχ = 2 ⟨φ L χ⟩`. -/
theorem half_bracket_eq {φ χ : Vec3 → ℝ} (hφ : Slow φ) (hχ : Slow χ) :
    (1 / 2 : ℝ) * ∫ t, wM t * (pdV φ t * pdV χ t) ∂collV =
      2 * ∫ v : Vec3, unitMaxwellian v * (φ v * linearizedCollision χ v) := by
  rw [integral_pdV_pdV hφ hχ, integral_mul_linearizedCollision hφ hχ]; ring

/-- `⟨r B_{√M a} χ⟩ = ⟨r a L χ⟩` for collision invariants `r` and `a`. -/
theorem integral_flux_eq {r a χ : Vec3 → ℝ} (hr : IsTame r) (ha : IsTame a) (hχ : Slow χ)
    (hr0 : ∀ t, pdV r t = 0) (ha0 : ∀ t, pdV a t = 0) :
    ∫ v : Vec3, unitMaxwellian v * (r v * adjointPerturbVel (fun w => halfMaxwellian w * a w) χ v) =
      ∫ v : Vec3, unitMaxwellian v * (r v * a v * linearizedCollision χ v) := by
  have hra := Slow.of_tame (hr.mul ha)
  rw [integral_mul_adjointPerturb (Slow.of_tame hr) (Slow.of_tame ha) hχ,
    integral_invariants (Slow.of_tame hr) (Slow.of_tame ha) hra hχ hr0 ha0,
    integral_mul_linearizedCollision hra hχ]

/-- `L χ` is orthogonal to the collision invariants. -/
theorem integral_invariant_mul_linearizedCollision {a χ : Vec3 → ℝ} (ha : IsTame a) (hχ : Slow χ)
    (ha0 : ∀ t, pdV a t = 0) : ∫ v : Vec3, unitMaxwellian v * (a v * linearizedCollision χ v) = 0 := by
  have h := half_bracket_eq (Slow.of_tame ha) hχ
  simp only [ha0, zero_mul, mul_zero, integral_zero] at h
  linarith

lemma pdV_collisionInvariant (α d : ℝ) (b : Vec3) (t : CollV) : pdV (collisionInvariant α b d) t = 0 :=
  (HardSphereFluctuations.Proofs.elastic_collision_invariants_proof t.1 t.2.1 (om t.2.2)
    (sphere_normSq t.2.2)).2.2.2.2 α d b

end HardSphereFluctuations.Proofs.Fluctuation.CorrectorAux
