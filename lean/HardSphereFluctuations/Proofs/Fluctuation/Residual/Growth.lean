-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Fluctuation.Setting
public import HardSphereFluctuations.Lemma62.MildEstimates.Collision
public import HardSphereFluctuations.Lemma62.MildEnergySolution.Slices
public import HardSphereFluctuations.Proofs.Background.FluxCorrectors.Moments
import HardSphereFluctuations.Lemma62.H2_Basic

@[expose] public section

/-!
# The growth `(1 + |v|²)^{-k} e^{|v|²/8}` and one collision

The correctors grow like `M^{-1/4}` with every power of `|v|` gained. This growth is the borderline of `L²(λ √M dv)`, and
the powers make the integrals converge. The function `r ↦ (1 + r)^{-k} e^{r/8}` is increasing up to a constant, so by the
conservation of energy a collision keeps the gain: `|Δψ| ≤ C (1 + |v|²)^{-k} e^{|v|²/8} e^{|v_*|²/8}`.
-/

namespace HardSphereFluctuations.Proofs.Fluctuation.ResidualAux

open scoped BigOperators ENNReal
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62
open HardSphereFluctuations.Lemma62.MildEvolution.MildEstimatesAux
open HardSphereFluctuations.Lemma62.MildEvolution.MildEnergySolutionAux
open HardSphereFluctuations.Proofs.Background.FluxCorrectorsAux (IsTame)

/-! ### The weight -/

/-- `(1 + |v|²)^{-k} e^{|v|²/8}`. -/
noncomputable def ew (k : ℕ) (v : Vec3) : ℝ := ((1 + normSq3 v) ^ k)⁻¹ * Real.exp (1 / 8 * normSq3 v)

lemma one_add_pos (v : Vec3) : 0 < 1 + normSq3 v := by linarith [H2.normSq3_nn v]

lemma ew_pos (k : ℕ) (v : Vec3) : 0 < ew k v :=
  mul_pos (inv_pos.mpr (pow_pos (one_add_pos v) k)) (Real.exp_pos _)

lemma ew_zero (v : Vec3) : ew 0 v = Real.exp (1 / 8 * normSq3 v) := by simp [ew]

lemma pow_mul_ew (k n : ℕ) (v : Vec3) : (1 + normSq3 v) ^ n * ew (k + n) v = ew k v := by
  have h := (pow_pos (one_add_pos v) n).ne'
  have h' := (pow_pos (one_add_pos v) k).ne'
  rw [ew, ew, pow_add]
  field_simp

lemma ew_le_zero (k : ℕ) (v : Vec3) : ew k v ≤ Real.exp (1 / 8 * normSq3 v) := by
  rw [ew]
  exact mul_le_of_le_one_left (Real.exp_pos _).le
    (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [H2.normSq3_nn v])))

lemma continuous_ew (k : ℕ) : Continuous (ew k) :=
  (((continuous_const.add H2.continuous_normSq3).pow k).inv₀ fun v => (pow_pos (one_add_pos v) k).ne').mul
    (Real.continuous_exp.comp (continuous_const.mul H2.continuous_normSq3))

/-- The gain in powers survives a collision. -/
lemma ew_collision (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ u v w : Vec3, normSq3 u ≤ normSq3 v + normSq3 w →
    ew k u ≤ C * (ew k v * Real.exp (1 / 8 * normSq3 w)) := by
  obtain ⟨C, hC, h⟩ := H2.one_add_pow_le_exp k (show (0 : ℝ) < 1 / 8 by norm_num)
  refine ⟨C, hC, fun u v w hu => ?_⟩
  have hu0 := H2.normSq3_nn u
  have hv0 := H2.normSq3_nn v
  have hw0 := H2.normSq3_nn w
  have hpu := pow_pos (one_add_pos u) k
  have hpv := pow_pos (one_add_pos v) k
  have h1 : (1 + normSq3 v) ^ k ≤ (1 + normSq3 u) ^ k * (1 + (normSq3 v + normSq3 w - normSq3 u)) ^ k := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (one_add_pos v).le ?_ k
    nlinarith [mul_nonneg hu0 (sub_nonneg.mpr hu)]
  have h2 := h _ (sub_nonneg.mpr hu)
  have h3 : (1 + normSq3 v) ^ k * Real.exp (1 / 8 * normSq3 u) ≤
      (1 + normSq3 u) ^ k * (C * (Real.exp (1 / 8 * normSq3 v) * Real.exp (1 / 8 * normSq3 w))) := by
    calc (1 + normSq3 v) ^ k * Real.exp (1 / 8 * normSq3 u)
        ≤ (1 + normSq3 u) ^ k * (C * Real.exp (1 / 8 * (normSq3 v + normSq3 w - normSq3 u))) *
            Real.exp (1 / 8 * normSq3 u) :=
          mul_le_mul_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_left h2 hpu.le)) (Real.exp_pos _).le
      _ = (1 + normSq3 u) ^ k * (C * (Real.exp (1 / 8 * (normSq3 v + normSq3 w - normSq3 u)) *
            Real.exp (1 / 8 * normSq3 u))) := by ring
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 3; ring_nf
  rw [ew, ew, inv_mul_le_iff₀ hpu]
  refine le_of_mul_le_mul_left ?_ hpv
  refine h3.trans (le_of_eq ?_)
  field_simp

/-! ### Velocity functions of this growth -/

/-- Continuous, and at most `C_k (1 + |v|²)^{-k} e^{|v|²/8}` for every `k`. -/
structure VelTame (ψ : Vec3 → ℝ) : Prop where
  cont : Continuous ψ
  bound : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ v, |ψ v| ≤ C * ew k v

namespace VelTame

variable {ψ χ p : Vec3 → ℝ}

lemma poly_mul (hp : IsTame p) (hψ : VelTame ψ) : VelTame fun v => p v * ψ v := by
  refine ⟨hp.cont.mul hψ.cont, fun k => ?_⟩
  obtain ⟨A, n, hA, hpb⟩ := hp.bound
  obtain ⟨C, hC, h⟩ := hψ.bound (k + n)
  refine ⟨A * C, mul_nonneg hA hC, fun v => ?_⟩
  rw [abs_mul]
  calc |p v| * |ψ v| ≤ (A * (1 + normSq3 v) ^ n) * (C * ew (k + n) v) :=
        mul_le_mul (hpb v) (h v) (abs_nonneg _) ((abs_nonneg _).trans (hpb v))
    _ = A * C * ((1 + normSq3 v) ^ n * ew (k + n) v) := by ring
    _ = _ := by rw [pow_mul_ew]

lemma one : VelTame fun _ => 1 := by
  refine ⟨continuous_const, fun k => ?_⟩
  obtain ⟨C, hC, h⟩ := H2.one_add_pow_le_exp k (show (0 : ℝ) < 1 / 8 by norm_num)
  refine ⟨C, hC.le, fun v => ?_⟩
  rw [abs_one, ew, mul_left_comm, le_inv_mul_iff₀ (pow_pos (one_add_pos v) k), mul_one]
  exact h _ (H2.normSq3_nn v)

lemma of_poly (hp : IsTame p) : VelTame p := by
  have h := one.poly_mul hp
  simpa using h

lemma add (hψ : VelTame ψ) (hχ : VelTame χ) : VelTame fun v => ψ v + χ v := by
  refine ⟨hψ.cont.add hχ.cont, fun k => ?_⟩
  obtain ⟨A, hA, ha⟩ := hψ.bound k
  obtain ⟨B, hB, hb⟩ := hχ.bound k
  exact ⟨A + B, add_nonneg hA hB, fun v => (abs_add_le _ _).trans
    ((add_le_add (ha v) (hb v)).trans_eq (add_mul _ _ _).symm)⟩

lemma const_mul (c : ℝ) (hψ : VelTame ψ) : VelTame fun v => c * ψ v := hψ.poly_mul (IsTame.const c)

lemma sum {ι : Type*} (S : Finset ι) {ψ : ι → Vec3 → ℝ} (h : ∀ i, VelTame (ψ i)) :
    VelTame fun v => ∑ i ∈ S, ψ i v := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using one.const_mul 0
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a).add ih

lemma growth (hψ : VelTame ψ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ v, |ψ v| ≤ C * Real.exp (1 / 8 * normSq3 v) := by
  obtain ⟨C, hC, h⟩ := hψ.bound 0
  exact ⟨C, hC, fun v => by rw [← ew_zero]; exact h v⟩

end VelTame

lemma integrable_exp_mul_maxwellian (n : ℕ) :
    Integrable fun v : Vec3 => (1 + normSq3 v) ^ n * (Real.exp (1 / 8 * normSq3 v) * unitMaxwellian v) := by
  have hc : Continuous fun v : Vec3 => (1 + normSq3 v) ^ n * (Real.exp (1 / 8 * normSq3 v) * unitMaxwellian v) :=
    ((continuous_const.add H2.continuous_normSq3).pow n).mul
      ((Real.continuous_exp.comp (continuous_const.mul H2.continuous_normSq3)).mul H2.continuous_M)
  refine (H2.integrable_poly_exp n (show (0 : ℝ) < 1 / 8 by norm_num)).mono' hc.aestronglyMeasurable
    (ae_of_all _ fun v => ?_)
  have h0 := (pow_pos (one_add_pos v) n).le
  rw [Real.norm_of_nonneg (mul_nonneg h0 (mul_nonneg (Real.exp_pos _).le (H2.M_pos v).le))]
  refine mul_le_mul_of_nonneg_left ?_ h0
  calc Real.exp (1 / 8 * normSq3 v) * unitMaxwellian v
      ≤ Real.exp (1 / 8 * normSq3 v) * Real.exp (-(1 / 4 * normSq3 v)) :=
        mul_le_mul_of_nonneg_left ((H2.M_le_hM v).trans (H2.hM_le_exp v)) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- Growth `e^{|v|²/8}` times a polynomial is integrable against `M dv`. -/
lemma integrable_of_growth {f p : Vec3 → ℝ} (hf : AEStronglyMeasurable f volume) (hp : IsTame p) {C : ℝ}
    (h : ∀ v, |f v| ≤ C * Real.exp (1 / 8 * normSq3 v)) :
    Integrable fun v : Vec3 => f v * (p v * unitMaxwellian v) := by
  obtain ⟨A, n, hA, hpb⟩ := hp.bound
  refine ((integrable_exp_mul_maxwellian n).const_mul (C * A)).mono'
    (hf.mul (hp.cont.mul H2.continuous_M).aestronglyMeasurable) (ae_of_all _ fun v => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (H2.M_pos v)]
  calc |f v| * (|p v| * unitMaxwellian v)
      ≤ (C * Real.exp (1 / 8 * normSq3 v)) * ((A * (1 + normSq3 v) ^ n) * unitMaxwellian v) :=
        mul_le_mul (h v) (mul_le_mul_of_nonneg_right (hpb v) (H2.M_pos v).le)
          (mul_nonneg (abs_nonneg _) (H2.M_pos v).le) ((abs_nonneg _).trans (h v))
    _ = _ := by ring

lemma VelTame.integrable {ψ : Vec3 → ℝ} (hψ : VelTame ψ) : Integrable fun v : Vec3 => ψ v * unitMaxwellian v := by
  obtain ⟨C, _, h⟩ := hψ.growth
  simpa using integrable_of_growth hψ.cont.aestronglyMeasurable (IsTame.const 1) h

lemma VelTame.integrable' {ψ : Vec3 → ℝ} (hψ : VelTame ψ) : Integrable fun v : Vec3 => unitMaxwellian v * ψ v := by
  simpa only [mul_comm] using hψ.integrable

/-! ### One collision -/

/-- A density in `C¹(dx)` that is at most `G √M` with its gradient. -/
structure IsDensity (G : ℝ) (F : Vec3 → Vec3 → ℝ) : Prop where
  c1 : IsC1X F
  bound : ∀ x v, |F x v| ≤ G * halfMaxwellian v
  bound_grad : ∀ j x v, |gradX F j x v| ≤ G * halfMaxwellian v

lemma IsDensity.nonneg {G : ℝ} {F : Vec3 → Vec3 → ℝ} (h : IsDensity G F) : 0 ≤ G :=
  nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (h.bound 0 0)) (H2.hM_pos 0)

lemma VelTame.abs_pairDiff_le {ψ : Vec3 → ℝ} (hψ : VelTame ψ) (k : ℕ) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ v w ω : Vec3, normSq3 ω = 1 → |pairDiff ψ v w ω| ≤ A * (ew k v * Real.exp (1 / 8 * normSq3 w)) := by
  obtain ⟨C, hC, h⟩ := hψ.bound k
  obtain ⟨C', hC', h'⟩ := ew_collision k
  refine ⟨4 * (C * C'), by positivity, fun v w ω hω => ?_⟩
  have hE := energy_conserved v w ω hω
  have ht : ∀ u : Vec3, normSq3 u ≤ normSq3 v + normSq3 w →
      |ψ u| ≤ C * C' * (ew k v * Real.exp (1 / 8 * normSq3 w)) := fun u hu =>
    (h u).trans ((mul_le_mul_of_nonneg_left (h' u v w hu) hC).trans_eq (by ring))
  have h1 := abs_le.mp (ht (postCollisionV v w ω) (by linarith [nsq_nonneg (postCollisionVStar v w ω)]))
  have h2 := abs_le.mp (ht (postCollisionVStar v w ω) (by linarith [nsq_nonneg (postCollisionV v w ω)]))
  have h3 := abs_le.mp (ht v (by linarith [nsq_nonneg w]))
  have h4 := abs_le.mp (ht w (by linarith [nsq_nonneg v]))
  unfold pairDiff
  exact abs_le.mpr ⟨by linarith [h1.1, h2.1, h3.2, h4.2], by linarith [h1.2, h2.2, h3.1, h4.1]⟩

section Bound

variable {G A : ℝ} {F h : Vec3 → Vec3 → ℝ} {k : ℕ}

lemma abs_colJ_le_ew (hF : ∀ x v, |F x v| ≤ G * halfMaxwellian v) (hG : 0 ≤ G) (hA : 0 ≤ A) {x : Vec3}
    (hh : ∀ v w ω : Vec3, normSq3 ω = 1 → |pairDiff (h x) v w ω| ≤ A * (ew k v * Real.exp (1 / 8 * normSq3 w)))
    (v w : Vec3) :
    |colJ F h x v w| ≤ 2 * Real.pi * G * A * ((1 + norm3 v) * ew k v) * speedGauss w := by
  have := H3.sphere_finite
  have he := (ew_pos k v).le
  have hv := nrm_nonneg v
  have hw := nrm_nonneg w
  have hpi := Real.pi_pos
  set K : ℝ := G * halfMaxwellian w * (A * (ew k v * Real.exp (1 / 8 * normSq3 w))) with hK
  have hK0 : 0 ≤ K := by have := (H2.hM_pos w).le; positivity
  have h1 : ∀ ω : UnitSphere3, |colI F h x v w ω| ≤ collisionKernelB v w (WithLp.ofLp ω.1) * K := fun ω => by
    have hB : 0 ≤ collisionKernelB v w (WithLp.ofLp ω.1) := le_max_left 0 _
    unfold colI
    rw [abs_mul, abs_mul, abs_of_nonneg hB, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hF x w) (hh v w _ (H3.sphere_normSq ω)) (abs_nonneg _)
      ((abs_nonneg _).trans (hF x w))) hB
  refine (abs_integral_le_of_le ((integrable_kernelB v w).mul_const K) h1).trans ?_
  have h2 : ∫ ω : UnitSphere3, collisionKernelB v w (WithLp.ofLp ω.1) ∂sphereMeasure3 =
      Real.pi * norm3 (sub3 v w) := HardSphereFluctuations.Proofs.sphere_pos_dot_integral (sub3 v w)
  have h3 : K ≤ G * A * ew k v * Real.exp (-(normSq3 w / 8)) := by
    have h4 : halfMaxwellian w * Real.exp (1 / 8 * normSq3 w) ≤ Real.exp (-(normSq3 w / 8)) := by
      refine (mul_le_mul_of_nonneg_right (halfMaxwellian_le_exp w) (Real.exp_pos _).le).trans (le_of_eq ?_)
      rw [← Real.exp_add]; congr 1; ring
    calc K = G * A * ew k v * (halfMaxwellian w * Real.exp (1 / 8 * normSq3 w)) := by rw [hK]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)
  rw [integral_mul_const, h2]
  calc Real.pi * norm3 (sub3 v w) * K
      ≤ Real.pi * (2 * ((1 + norm3 v) * (1 + norm3 w))) * (G * A * ew k v * Real.exp (-(normSq3 w / 8))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (nrm_sub_le v w) hpi.le) h3 hK0 (by positivity)
    _ = _ := by unfold speedGauss; ring

lemma speed_mul_ew_le (k : ℕ) (v : Vec3) : (1 + norm3 v) * ew (k + 1) v ≤ 2 * ew k v := by
  have h1 : 1 + norm3 v ≤ 2 * (1 + normSq3 v) := by
    nlinarith [nrm_sq v, sq_nonneg (norm3 v - 1), nrm_nonneg v]
  calc (1 + norm3 v) * ew (k + 1) v ≤ 2 * (1 + normSq3 v) * ew (k + 1) v :=
        mul_le_mul_of_nonneg_right h1 (ew_pos _ v).le
    _ = 2 * ((1 + normSq3 v) ^ 1 * ew (k + 1) v) := by ring
    _ = _ := by rw [pow_mul_ew]

lemma abs_adjointCollision_le_ew (hF : ∀ x v, |F x v| ≤ G * halfMaxwellian v) (hG : 0 ≤ G) (hA : 0 ≤ A) {x : Vec3}
    (hh : ∀ v w ω : Vec3, normSq3 ω = 1 →
      |pairDiff (h x) v w ω| ≤ A * (ew (k + 1) v * Real.exp (1 / 8 * normSq3 w))) (v : Vec3) :
    |adjointCollision F h x v| ≤ (4 * Real.pi * ∫ w, speedGauss w) * G * A * ew k v := by
  have hJ : 0 ≤ ∫ w, speedGauss w := integral_nonneg speedGauss_nonneg
  have hpi := Real.pi_pos
  rw [adjointCollision_eq]
  refine (abs_integral_le_of_le (integrable_speedGauss.const_mul _)
    fun w => abs_colJ_le_ew hF hG hA hh v w).trans ?_
  rw [integral_const_mul]
  calc 2 * Real.pi * G * A * ((1 + norm3 v) * ew (k + 1) v) * ∫ w, speedGauss w
      ≤ 2 * Real.pi * G * A * (2 * ew k v) * ∫ w, speedGauss w :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (speed_mul_ew_le k v) (by positivity)) hJ
    _ = _ := by ring

end Bound

/-- The collision operator with any density `|F| ≤ G √M` maps tame functions to tame functions. -/
theorem adjointCollision_tame_bound {ψ : Vec3 → ℝ} (hψ : VelTame ψ) (k : ℕ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (G : ℝ) (F : Vec3 → Vec3 → ℝ), (∀ x v, |F x v| ≤ G * halfMaxwellian v) →
      ∀ x v, |adjointCollision F (fun _ => ψ) x v| ≤ K * G * ew k v := by
  obtain ⟨A, hA, h⟩ := hψ.abs_pairDiff_le (k + 1)
  have hJ : 0 ≤ ∫ w, speedGauss w := integral_nonneg speedGauss_nonneg
  refine ⟨(4 * Real.pi * ∫ w, speedGauss w) * A, by have := Real.pi_pos; positivity, fun G F hF x v => ?_⟩
  have hG : 0 ≤ G := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hF 0 0)) (H2.hM_pos 0)
  refine (abs_adjointCollision_le_ew (h := fun _ => ψ) hF hG hA h v).trans (le_of_eq (by ring))

end HardSphereFluctuations.Proofs.Fluctuation.ResidualAux
