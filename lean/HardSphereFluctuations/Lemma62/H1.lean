-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.AdjointCommon
import HardSphereFluctuations.Proofs.CarlemanCollisionIdentity
import HardSphereFluctuations.Proofs.OperatorAndBackground
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

@[expose] public section

/-!
Bounds for the adjoint perturbation `B_g` in the weighted spaces (6.10), and the bound (6.9a) for the instantaneous
bracket.
-/

namespace HardSphereFluctuations.Lemma62.H1

open scoped BigOperators
open MeasureTheory Set HardSphereFluctuations.Lemma62

/-! ### Weights, elementary bounds, measurability -/

private noncomputable def wt (b : Bool) : Vec3 → ℝ :=
  if b then halfMaxwellian else unitMaxwellian

private noncomputable def Lam (v : Vec3) : ℝ := 1 + norm3 v

private lemma nsq_nonneg (v : Vec3) : 0 ≤ normSq3 v := by
  simp only [normSq3, dot3, Fin.sum_univ_three]
  nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]

private lemma n_nonneg (v : Vec3) : 0 ≤ norm3 v := Real.sqrt_nonneg _

private lemma n_sq (v : Vec3) : norm3 v ^ 2 = normSq3 v := Real.sq_sqrt (nsq_nonneg v)

private lemma one_le_Lam (v : Vec3) : 1 ≤ Lam v := by
  unfold Lam; linarith [n_nonneg v]

private lemma Lam_pos (v : Vec3) : 0 < Lam v := lt_of_lt_of_le one_pos (one_le_Lam v)

private lemma n_sub_le (v w : Vec3) : norm3 (sub3 v w) ≤ norm3 v + norm3 w := by
  have hcs : (dot3 v w) ^ 2 ≤ (norm3 v * norm3 w) ^ 2 := by
    rw [mul_pow, n_sq, n_sq]
    simp only [normSq3, dot3, Fin.sum_univ_three]
    nlinarith [sq_nonneg (v 0 * w 1 - v 1 * w 0), sq_nonneg (v 0 * w 2 - v 2 * w 0),
      sq_nonneg (v 1 * w 2 - v 2 * w 1)]
  have habs := abs_le_of_sq_le_sq hcs (mul_nonneg (n_nonneg v) (n_nonneg w))
  have hexp : normSq3 (sub3 v w) = normSq3 v - 2 * dot3 v w + normSq3 w := by
    simp only [normSq3, dot3, sub3, Fin.sum_univ_three]; ring
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (n_nonneg v) (n_nonneg w), ?_⟩
  rw [hexp, add_sq, n_sq, n_sq]
  linarith [(abs_le.mp habs).1]

private lemma n_sub_le_Lam (v w : Vec3) : norm3 (sub3 v w) ≤ Lam v * Lam w := by
  have h := n_sub_le v w
  unfold Lam
  nlinarith [mul_nonneg (n_nonneg v) (n_nonneg w)]

private lemma norm_le_n (v : Vec3) : ‖v‖ ≤ norm3 v := by
  refine (pi_norm_le_iff_of_nonneg (n_nonneg v)).mpr fun i => ?_
  rw [Real.norm_eq_abs]
  refine Real.abs_le_sqrt ?_
  simp only [normSq3, dot3, Fin.sum_univ_three]
  fin_cases i <;> simp <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]

private lemma M_pos (v : Vec3) : 0 < unitMaxwellian v := by
  unfold unitMaxwellian; positivity

private lemma c_le_one : (2 * Real.pi) ^ (-(3 : ℝ) / 2) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.two_le_pi]) (by norm_num)

private lemma M_le_exp (v : Vec3) : unitMaxwellian v ≤ Real.exp (-(normSq3 v) / 2) := by
  unfold unitMaxwellian
  exact mul_le_of_le_one_left (Real.exp_pos _).le c_le_one

private lemma M_le_one (v : Vec3) : unitMaxwellian v ≤ 1 :=
  (M_le_exp v).trans (Real.exp_le_one_iff.mpr (by linarith [nsq_nonneg v]))

private lemma half_pos (v : Vec3) : 0 < halfMaxwellian v := Real.sqrt_pos.mpr (M_pos v)

private lemma half_sq (v : Vec3) : halfMaxwellian v ^ 2 = unitMaxwellian v :=
  Real.sq_sqrt (M_pos v).le

private lemma M_le_half (v : Vec3) : unitMaxwellian v ≤ halfMaxwellian v := by
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith [M_pos v, M_le_one v]

private lemma half_le_exp (v : Vec3) : halfMaxwellian v ≤ Real.exp (-(normSq3 v) / 4) := by
  refine Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le, ?_⟩
  rw [← Real.exp_nat_mul]
  refine (M_le_exp v).trans (le_of_eq ?_)
  congr 1; push_cast; ring

private lemma wt_pos (b : Bool) (v : Vec3) : 0 < wt b v := by
  cases b
  · exact M_pos v
  · exact half_pos v

private lemma M_le_wt (b : Bool) (v : Vec3) : unitMaxwellian v ≤ wt b v := by
  cases b
  · exact le_refl _
  · exact M_le_half v

private lemma wt_le_half (b : Bool) (v : Vec3) : wt b v ≤ halfMaxwellian v := by
  cases b
  · exact M_le_half v
  · exact le_refl _

private lemma M_mul_congr {v w v' w' : Vec3} (h : normSq3 v' + normSq3 w' = normSq3 v + normSq3 w) :
    unitMaxwellian v' * unitMaxwellian w' = unitMaxwellian v * unitMaxwellian w := by
  have key : ∀ a b : Vec3, unitMaxwellian a * unitMaxwellian b =
      ((2 * Real.pi) ^ (-(3 : ℝ) / 2)) ^ 2 * Real.exp (-(normSq3 a + normSq3 b) / 2) := by
    intro a b
    have : Real.exp (-(normSq3 a + normSq3 b) / 2) =
        Real.exp (-(normSq3 a) / 2) * Real.exp (-(normSq3 b) / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    unfold unitMaxwellian; rw [this]; ring
  rw [key, key, h]

private lemma wt_mul_congr (b : Bool) {v w v' w' : Vec3}
    (h : normSq3 v' + normSq3 w' = normSq3 v + normSq3 w) :
    wt b v' * wt b w' = wt b v * wt b w := by
  cases b
  · exact M_mul_congr h
  · change Real.sqrt _ * Real.sqrt _ = Real.sqrt _ * Real.sqrt _
    rw [← Real.sqrt_mul (M_pos _).le, ← Real.sqrt_mul (M_pos _).le, M_mul_congr h]

@[fun_prop] private lemma meas_normSq3 : Measurable normSq3 := by
  have h : Continuous normSq3 := by unfold normSq3 dot3; fun_prop
  exact h.measurable

@[fun_prop] private lemma meas_norm3 : Measurable norm3 := meas_normSq3.sqrt

@[fun_prop] private lemma meas_Lam : Measurable Lam := by unfold Lam; fun_prop

@[fun_prop] private lemma meas_M : Measurable unitMaxwellian := by
  unfold unitMaxwellian; fun_prop

@[fun_prop] private lemma meas_half : Measurable halfMaxwellian := meas_M.sqrt

@[fun_prop] private lemma meas_wt (b : Bool) : Measurable (wt b) := by
  cases b
  · exact meas_M
  · exact meas_half

@[fun_prop] private lemma meas_sph :
    Measurable (fun ω : UnitSphere3 => (WithLp.ofLp ω.1 : Vec3)) :=
  ((PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).comp continuous_subtype_val).measurable

section Meas
variable {α : Type*} [MeasurableSpace α] {f g s : α → Vec3}

private lemma meas_apply (hf : Measurable f) (i : Fin 3) : Measurable fun a => f a i :=
  (measurable_pi_apply i).comp hf

private lemma meas_dot3 (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a => dot3 (f a) (g a) :=
  Finset.measurable_sum _ fun i _ => (meas_apply hf i).mul (meas_apply hg i)

private lemma meas_sub3 (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a => sub3 (f a) (g a) :=
  Measurable.of_eval fun i => (meas_apply hf i).sub (meas_apply hg i)

private lemma meas_B (hf : Measurable f) (hg : Measurable g) (hs : Measurable s) :
    Measurable fun a => collisionKernelB (f a) (g a) (s a) :=
  measurable_const.max (meas_dot3 (meas_sub3 hf hg) hs)

private lemma meas_post (hf : Measurable f) (hg : Measurable g) (hs : Measurable s) :
    Measurable fun a => postCollisionV (f a) (g a) (s a) :=
  Measurable.of_eval fun i =>
    (meas_apply hf i).sub ((meas_dot3 (meas_sub3 hf hg) hs).mul (meas_apply hs i))

private lemma meas_postStar (hf : Measurable f) (hg : Measurable g) (hs : Measurable s) :
    Measurable fun a => postCollisionVStar (f a) (g a) (s a) :=
  Measurable.of_eval fun i =>
    (meas_apply hg i).add ((meas_dot3 (meas_sub3 hf hg) hs).mul (meas_apply hs i))

private lemma meas_pairDiff {q : Vec3 → ℝ} (hq : Measurable q)
    (hf : Measurable f) (hg : Measurable g) (hs : Measurable s) :
    Measurable fun a => pairDiff q (f a) (g a) (s a) :=
  (((hq.comp (meas_post hf hg hs)).add (hq.comp (meas_postStar hf hg hs))).sub
    (hq.comp hf)).sub (hq.comp hg)

end Meas

private lemma B_nonneg (v w ω : Vec3) : 0 ≤ collisionKernelB v w ω := le_max_left _ _

private lemma sph_unit (ω : UnitSphere3) : normSq3 (WithLp.ofLp ω.1) = 1 := by
  have h1 : ‖ω.1‖ = 1 := mem_sphere_zero_iff_norm.mp ω.2
  have h2 := EuclideanSpace.norm_sq_eq ω.1
  rw [h1] at h2
  simp only [normSq3, dot3]
  simp only [Real.norm_eq_abs, sq_abs, one_pow] at h2
  rw [h2]
  exact Finset.sum_congr rfl fun i _ => (sq _).symm

private instance sphFinite : IsFiniteMeasure sphereMeasure3 := by
  refine ⟨?_⟩
  unfold sphereMeasure3
  rw [Measure.toSphere_apply_univ']
  exact ENNReal.mul_lt_top (by simp)
    (lt_of_le_of_lt (measure_mono Set.sdiff_subset) measure_ball_lt_top)

/-! ### Projection onto the collision invariants -/

private lemma projInvariants_eq (h : Vec3 → ℝ) :
    ∃ (α d : ℝ) (b : Vec3), projInvariants h = collisionInvariant α b d := by
  refine ⟨(∫ u : Vec3, h u * unitMaxwellian u) +
      (∫ u : Vec3, h u * invBasisE u * unitMaxwellian u) * (2 / Real.sqrt 6),
    (∫ u : Vec3, h u * invBasisE u * unitMaxwellian u) * (2 / Real.sqrt 6),
    fun i => ∫ u : Vec3, h u * u i * unitMaxwellian u, ?_⟩
  funext v
  unfold projInvariants collisionInvariant energyMode dot3
  have h6 : Real.sqrt 6 ≠ 0 := by positivity
  conv_lhs => rw [show invBasisE v = (normSq3 v - 3) / Real.sqrt 6 from rfl]
  generalize (∫ u : Vec3, h u * invBasisE u * unitMaxwellian u) = e
  field_simp
  ring

private lemma meas_projOrth {h : Vec3 → ℝ} (hh : Measurable h) : Measurable (projOrth h) := by
  obtain ⟨α, d, b, hP⟩ := projInvariants_eq h
  have h1 : projOrth h = fun v => h v - collisionInvariant α b d v := by
    funext v; unfold projOrth; rw [hP]
  rw [h1]
  refine hh.sub ?_
  unfold collisionInvariant energyMode
  exact (measurable_const.add (meas_dot3 measurable_const measurable_id)).add
    (measurable_const.mul ((meas_normSq3.sub_const 5).div_const 2))

private lemma pairDiff_projOrth (h : Vec3 → ℝ) (v w ω : Vec3) (hω : normSq3 ω = 1) :
    pairDiff h v w ω = pairDiff (projOrth h) v w ω := by
  obtain ⟨α, d, b, hP⟩ := projInvariants_eq h
  have h0 := (Proofs.elastic_collision_invariants_proof v w ω hω).2.2.2.2 α d b
  rw [← hP] at h0
  unfold pairDiff at h0 ⊢
  unfold projOrth
  linarith

private lemma adjoint_projOrth (g h : Vec3 → ℝ) (v : Vec3) :
    adjointPerturbVel g h v = adjointPerturbVel g (projOrth h) v := by
  unfold adjointPerturbVel
  refine integral_congr_ae (ae_of_all _ fun w => integral_congr_ae (ae_of_all _ fun ω => ?_))
  dsimp only
  rw [pairDiff_projOrth h v w _ (sph_unit ω)]

/-! ### Scalar `lintegral` bounds -/

private lemma integrable_inv_Lam4 : Integrable (fun v : Vec3 => (Lam v ^ 4)⁻¹) volume := by
  have h := integrable_one_add_norm (E := Vec3) (μ := volume) (r := 4) (by simp; norm_num)
  refine h.mono' ((meas_Lam.pow_const 4).inv).aestronglyMeasurable (ae_of_all _ fun v => ?_)
  have hL := Lam_pos v
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg (by positivity),
    show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h1 : 1 + ‖v‖ ≤ Lam v := by unfold Lam; linarith [norm_le_n v]
  gcongr

private lemma lint_inv_Lam4 : ∃ J : ℝ, 0 < J ∧
    ∫⁻ v : Vec3, ENNReal.ofReal ((Lam v ^ 4)⁻¹) ≤ ENNReal.ofReal J := by
  have h0 : ∀ v : Vec3, 0 ≤ (Lam v ^ 4)⁻¹ := fun v => by have := Lam_pos v; positivity
  refine ⟨(∫ v : Vec3, (Lam v ^ 4)⁻¹) + 1, ?_, ?_⟩
  · have h1 : 0 ≤ ∫ v : Vec3, (Lam v ^ 4)⁻¹ := integral_nonneg fun v => h0 v
    linarith
  rw [← ofReal_integral_eq_lintegral_ofReal integrable_inv_Lam4 (ae_of_all _ h0)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

private lemma Lam_pow_half_le (n : ℕ) (v : Vec3) :
    Lam v ^ n * halfMaxwellian v ≤ (n.factorial : ℝ) * Real.exp 2 := by
  have hL := Lam_pos v
  have h1 : Lam v ^ n ≤ n.factorial * Real.exp (Lam v) := by
    have := Real.pow_div_factorial_le_exp (Lam v) hL.le n
    rwa [div_le_iff₀ (by positivity), mul_comm] at this
  calc Lam v ^ n * halfMaxwellian v
      ≤ (n.factorial * Real.exp (Lam v)) * Real.exp (-(normSq3 v) / 4) :=
        mul_le_mul h1 (half_le_exp v) (half_pos v).le (by positivity)
    _ = n.factorial * Real.exp (Lam v + -(normSq3 v) / 4) := by rw [Real.exp_add]; ring
    _ ≤ n.factorial * Real.exp 2 := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        rw [← n_sq]; unfold Lam
        nlinarith [sq_nonneg (norm3 v - 2)]

private lemma lint_wt (k : ℕ) : ∃ J : ℝ, 0 < J ∧ ∀ b : Bool,
    ∫⁻ v : Vec3, ENNReal.ofReal (Lam v ^ k * wt b v) ≤ ENNReal.ofReal J := by
  obtain ⟨J, hJ, hJi⟩ := lint_inv_Lam4
  refine ⟨((k + 4).factorial * Real.exp 2) * J, by positivity, fun b => ?_⟩
  calc ∫⁻ v : Vec3, ENNReal.ofReal (Lam v ^ k * wt b v)
      ≤ ∫⁻ v : Vec3, ENNReal.ofReal ((k + 4).factorial * Real.exp 2) *
          ENNReal.ofReal ((Lam v ^ 4)⁻¹) := by
        refine lintegral_mono fun v => ?_
        have hL := Lam_pos v
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 := Lam_pow_half_le (k + 4) v
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        calc Lam v ^ k * wt b v * Lam v ^ 4 = Lam v ^ (k + 4) * wt b v := by ring
          _ ≤ Lam v ^ (k + 4) * halfMaxwellian v :=
              mul_le_mul_of_nonneg_left (wt_le_half b v) (by positivity)
          _ ≤ _ := h1
    _ = ENNReal.ofReal ((k + 4).factorial * Real.exp 2) *
          ∫⁻ v : Vec3, ENNReal.ofReal ((Lam v ^ 4)⁻¹) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := by
        rw [ENNReal.ofReal_mul (p := (k + 4).factorial * Real.exp 2) (q := J) (by positivity)]
        exact mul_le_mul_right hJi _

private lemma lint_B_mul_le (v w : Vec3) {c : ℝ} (hc : 0 ≤ c) :
    ∫⁻ ω : UnitSphere3, ENNReal.ofReal (collisionKernelB v w (WithLp.ofLp ω.1) * c)
      ∂sphereMeasure3 ≤ ENNReal.ofReal (Real.pi * (Lam v * Lam w) * c) := by
  have h1 : ∀ ω : UnitSphere3, ENNReal.ofReal (collisionKernelB v w (WithLp.ofLp ω.1) * c) =
      ENNReal.ofReal (max 0 (dot3 (sub3 v w) (WithLp.ofLp ω.1))) * ENNReal.ofReal c :=
    fun ω => ENNReal.ofReal_mul (B_nonneg _ _ _)
  simp_rw [h1]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, Proofs.sphere_pos_dot_lintegral,
    ← ENNReal.ofReal_mul (mul_nonneg Real.pi_pos.le (n_nonneg _))]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hc)
  exact mul_le_mul_of_nonneg_left (n_sub_le_Lam v w) Real.pi_pos.le

/-! ### Collision symmetries as measure-preserving maps on `S² × (ℝ³ × ℝ³)` -/

private noncomputable abbrev colMeas : Measure (UnitSphere3 × (Vec3 × Vec3)) :=
  sphereMeasure3.prod ((volume : Measure Vec3).prod (volume : Measure Vec3))

private noncomputable def negS (ω : UnitSphere3) : UnitSphere3 :=
  ⟨-ω.1, by simp [mem_sphere_zero_iff_norm.mp ω.2]⟩

private lemma ofLp_negS (ω : UnitSphere3) (i : Fin 3) :
    (WithLp.ofLp (negS ω).1 : Vec3) i = -(WithLp.ofLp ω.1 : Vec3) i := rfl

open scoped Pointwise in
private lemma mp_negS : MeasurePreserving negS sphereMeasure3 sphereMeasure3 := by
  have hmeas : Measurable negS := (measurable_neg.comp measurable_subtype_coe).subtype_mk
  refine ⟨hmeas, ?_⟩
  unfold sphereMeasure3
  ext s hs
  rw [Measure.map_apply hmeas hs,
    Measure.toSphere_apply' _ (hmeas hs), Measure.toSphere_apply' _ hs]
  congr 1
  have hpre : Set.Ioo (0 : ℝ) 1 • (Subtype.val '' (negS ⁻¹' s)) =
      Neg.neg ⁻¹' (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
    ext x
    simp only [Set.mem_smul, Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨r, hr, _, ⟨ω, hω, rfl⟩, rfl⟩
      exact ⟨r, hr, -ω.1, ⟨negS ω, hω, rfl⟩, by simp [smul_neg]⟩
    · rintro ⟨r, hr, y, ⟨ω, hω, rfl⟩, hrx⟩
      refine ⟨r, hr, -ω.1, ⟨negS ω, ?_, rfl⟩, ?_⟩
      · have : negS (negS ω) = ω := Subtype.ext (neg_neg ω.1)
        rwa [this]
      · rw [smul_neg, hrx, neg_neg]
  rw [hpre]
  exact Measure.measure_preimage_neg volume _

private lemma mp_collisionSwap (ω : Vec3) (hω : normSq3 ω = 1) :
    MeasurePreserving (collisionSwap ω) ((volume : Measure Vec3).prod (volume : Measure Vec3))
      ((volume : Measure Vec3).prod (volume : Measure Vec3)) := by
  have hinvol : ∀ p, collisionSwap ω (collisionSwap ω p) = p := fun p =>
    Prod.ext (Proofs.elastic_collision_invariants_proof p.1 p.2 ω hω).2.2.1
      (Proofs.elastic_collision_invariants_proof p.1 p.2 ω hω).2.2.2.1
  let e : (Vec3 × Vec3) →ₗ[ℝ] (Vec3 × Vec3) :=
    { toFun := collisionSwap ω
      map_add' := fun p q => by
        ext i <;> simp [collisionSwap, postCollisionV, postCollisionVStar, dot3, sub3,
          Fin.sum_univ_three] <;> ring
      map_smul' := fun c p => by
        ext i <;> simp [collisionSwap, postCollisionV, postCollisionVStar, dot3, sub3,
          Fin.sum_univ_three] <;> ring }
  have hcomp : e.comp e = LinearMap.id := LinearMap.ext hinvol
  have hdet_sq : (LinearMap.det e) ^ 2 = 1 := by
    rw [sq, ← LinearMap.det_comp, hcomp, LinearMap.det_id]
  have habs : |LinearMap.det e| = 1 := by
    rcases sq_eq_one_iff.mp hdet_sq with h | h <;> simp [h]
  have hne : LinearMap.det e ≠ 0 := fun h0 => by simp [h0] at habs
  have hinv : Measure.IsAddLeftInvariant (volume : Measure (Vec3 × Vec3)) := by
    change Measure.IsAddLeftInvariant ((volume : Measure Vec3).prod (volume : Measure Vec3))
    infer_instance
  have : Measure.IsAddHaarMeasure (volume : Measure (Vec3 × Vec3)) := ⟨⟩
  have hem : Measurable (collisionSwap ω) := e.continuous_of_finiteDimensional.measurable
  refine ⟨hem, ?_⟩
  ext s hs
  rw [Measure.map_apply hem hs]
  have hpre := Measure.addHaar_preimage_linearMap (volume : Measure (Vec3 × Vec3)) hne s
  rw [abs_inv, habs, inv_one, ENNReal.ofReal_one, one_mul] at hpre
  exact hpre

private lemma mp_exch : MeasurePreserving
    (fun z : UnitSphere3 × (Vec3 × Vec3) => (negS z.1, (z.2.2, z.2.1))) colMeas colMeas :=
  mp_negS.prod Measure.measurePreserving_swap

private lemma mp_coll : MeasurePreserving
    (fun z : UnitSphere3 × (Vec3 × Vec3) => (negS z.1, collisionSwap (WithLp.ofLp z.1.1) z.2))
    colMeas colMeas := by
  refine mp_negS.skew_product (g := fun ω p => collisionSwap (WithLp.ofLp ω.1) p) ?_
    (ae_of_all _ fun ω => (mp_collisionSwap _ (sph_unit ω)).map_eq)
  have h1 : Measurable fun z : UnitSphere3 × (Vec3 × Vec3) => z.2.1 := by fun_prop
  have h2 : Measurable fun z : UnitSphere3 × (Vec3 × Vec3) => z.2.2 := by fun_prop
  have h3 : Measurable fun z : UnitSphere3 × (Vec3 × Vec3) => (WithLp.ofLp z.1.1 : Vec3) :=
    meas_sph.comp measurable_fst
  exact (meas_post h1 h2 h3).prodMk (meas_postStar h1 h2 h3)

private lemma B_exch (v w : Vec3) (ω : UnitSphere3) :
    collisionKernelB w v (WithLp.ofLp (negS ω).1) = collisionKernelB v w (WithLp.ofLp ω.1) := by
  unfold collisionKernelB dot3 sub3
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ofLp_negS]; ring

private lemma B_coll (v w : Vec3) (ω : UnitSphere3) :
    collisionKernelB (postCollisionV v w (WithLp.ofLp ω.1))
      (postCollisionVStar v w (WithLp.ofLp ω.1)) (WithLp.ofLp (negS ω).1) =
      collisionKernelB v w (WithLp.ofLp ω.1) := by
  have hu := sph_unit ω
  have h1 : dot3 (sub3 (postCollisionV v w (WithLp.ofLp ω.1))
      (postCollisionVStar v w (WithLp.ofLp ω.1))) (WithLp.ofLp (negS ω).1) =
      2 * dot3 (sub3 v w) (WithLp.ofLp ω.1) * normSq3 (WithLp.ofLp ω.1) -
        dot3 (sub3 v w) (WithLp.ofLp ω.1) := by
    simp only [normSq3, dot3, postCollisionV, postCollisionVStar, sub3, Fin.sum_univ_three,
      ofLp_negS]
    ring
  unfold collisionKernelB
  rw [h1, hu]
  congr 1; ring

/-- Iterated integral `∫ v ∫ w ∫ ω` as an integral over `S² × (ℝ³ × ℝ³)`. -/
private lemma iter_eq {F : UnitSphere3 × (Vec3 × Vec3) → ENNReal} (hF : Measurable F) :
    ∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ ω : UnitSphere3, F (ω, (v, w)) ∂sphereMeasure3 =
      ∫⁻ z, F z ∂colMeas := by
  rw [lintegral_prod_symm _ hF.aemeasurable,
    lintegral_prod _ (hF.lintegral_prod_left').aemeasurable]

/-- Four-term symmetrization with an exchange- and collision-invariant weight `R`. -/
private lemma sym_bound (R : Vec3 × Vec3 → ℝ) (hR0 : ∀ p, 0 ≤ R p) (hRm : Measurable R)
    (hRswap : ∀ v w, R (w, v) = R (v, w))
    (hRcoll : ∀ v w ω, normSq3 ω = 1 →
      R (postCollisionV v w ω, postCollisionVStar v w ω) = R (v, w))
    {q : Vec3 → ℝ} (hq : Measurable q) :
    ∫⁻ z, ENNReal.ofReal (collisionKernelB z.2.1 z.2.2 (WithLp.ofLp z.1.1) * R z.2 *
        (pairDiff q z.2.1 z.2.2 (WithLp.ofLp z.1.1)) ^ 2) ∂colMeas ≤
      16 * ∫⁻ z, ENNReal.ofReal (collisionKernelB z.2.1 z.2.2 (WithLp.ofLp z.1.1) * R z.2 *
        (q z.2.1) ^ 2) ∂colMeas := by
  have h1 : Measurable fun z : UnitSphere3 × (Vec3 × Vec3) => z.2.1 := by fun_prop
  have h2 : Measurable fun z : UnitSphere3 × (Vec3 × Vec3) => z.2.2 := by fun_prop
  have h3 : Measurable fun z : UnitSphere3 × (Vec3 × Vec3) => (WithLp.ofLp z.1.1 : Vec3) :=
    meas_sph.comp measurable_fst
  let F : (UnitSphere3 × (Vec3 × Vec3) → ℝ) → UnitSphere3 × (Vec3 × Vec3) → ENNReal :=
    fun u z => ENNReal.ofReal (collisionKernelB z.2.1 z.2.2 (WithLp.ofLp z.1.1) * R z.2 * (u z) ^ 2)
  have hFm : ∀ u, Measurable u → Measurable (F u) := fun u hu =>
    (((meas_B h1 h2 h3).mul (hRm.comp measurable_snd)).mul (hu.pow_const 2)).ennreal_ofReal
  let u1 : UnitSphere3 × (Vec3 × Vec3) → ℝ := fun z => q z.2.1
  let u2 : UnitSphere3 × (Vec3 × Vec3) → ℝ := fun z => q z.2.2
  let u3 : UnitSphere3 × (Vec3 × Vec3) → ℝ :=
    fun z => q (postCollisionV z.2.1 z.2.2 (WithLp.ofLp z.1.1))
  let u4 : UnitSphere3 × (Vec3 × Vec3) → ℝ :=
    fun z => q (postCollisionVStar z.2.1 z.2.2 (WithLp.ofLp z.1.1))
  have hu1 : Measurable u1 := hq.comp h1
  have hu2 : Measurable u2 := hq.comp h2
  have hu3 : Measurable u3 := hq.comp (meas_post h1 h2 h3)
  have hu4 : Measurable u4 := hq.comp (meas_postStar h1 h2 h3)
  have e2 : ∫⁻ z, F u2 z ∂colMeas = ∫⁻ z, F u1 z ∂colMeas := by
    rw [← mp_exch.lintegral_comp (hFm u1 hu1)]
    refine lintegral_congr fun z => ?_
    simp only [F, u1, u2]
    rw [B_exch, hRswap]
  have e3 : ∫⁻ z, F u3 z ∂colMeas = ∫⁻ z, F u1 z ∂colMeas := by
    rw [← mp_coll.lintegral_comp (hFm u1 hu1)]
    refine lintegral_congr fun z => ?_
    simp only [F, u1, u3, collisionSwap]
    rw [B_coll, hRcoll _ _ _ (sph_unit _)]
  have e4 : ∫⁻ z, F u4 z ∂colMeas = ∫⁻ z, F u1 z ∂colMeas := by
    rw [← e2, ← mp_coll.lintegral_comp (hFm u2 hu2)]
    refine lintegral_congr fun z => ?_
    simp only [F, u2, u4, collisionSwap]
    rw [B_coll, hRcoll _ _ _ (sph_unit _)]
  calc _ ≤ ∫⁻ z, 4 * (F u3 z + F u4 z + F u1 z + F u2 z) ∂colMeas := by
        refine lintegral_mono fun z => ?_
        have hBR : 0 ≤ collisionKernelB z.2.1 z.2.2 (WithLp.ofLp z.1.1) * R z.2 :=
          mul_nonneg (B_nonneg _ _ _) (hR0 _)
        simp only [F]
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          show (4 : ENNReal) = ENNReal.ofReal 4 by simp, ← ENNReal.ofReal_mul (by norm_num)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hsq : (pairDiff q z.2.1 z.2.2 (WithLp.ofLp z.1.1)) ^ 2 ≤
            4 * (u3 z ^ 2 + u4 z ^ 2 + u1 z ^ 2 + u2 z ^ 2) := by
          change (u3 z + u4 z - u1 z - u2 z) ^ 2 ≤ _
          nlinarith [sq_nonneg (u3 z - u4 z), sq_nonneg (u3 z + u1 z), sq_nonneg (u3 z + u2 z),
            sq_nonneg (u4 z + u1 z), sq_nonneg (u4 z + u2 z), sq_nonneg (u1 z - u2 z)]
        nlinarith [mul_le_mul_of_nonneg_left hsq hBR]
    _ = 4 * (∫⁻ z, F u3 z ∂colMeas + ∫⁻ z, F u4 z ∂colMeas + ∫⁻ z, F u1 z ∂colMeas +
          ∫⁻ z, F u2 z ∂colMeas) := by
        rw [lintegral_const_mul' _ _ (by simp),
          lintegral_add_right _ (hFm u2 hu2), lintegral_add_right _ (hFm u1 hu1),
          lintegral_add_right _ (hFm u4 hu4)]
    _ = 16 * ∫⁻ z, F u1 z ∂colMeas := by
        rw [e2, e3, e4]; ring

/-! ### Dirichlet-form bound -/

private lemma Lam_le_freq : ∃ c : ℝ, 0 < c ∧ ∀ v, Lam v ≤ c * collisionFreq v := by
  obtain ⟨c₁, _, hc₁, _, hF⟩ := Proofs.collision_freq_comparable_proof
  refine ⟨2 / c₁, by positivity, fun v => ?_⟩
  have h1 : 1 ≤ weightM v := by
    unfold weightM; exact Real.one_le_sqrt.mpr (by linarith [nsq_nonneg v])
  have h2 : norm3 v ≤ weightM v := Real.sqrt_le_sqrt (by linarith)
  have h3 := (hF v).1
  have h4 : 2 / c₁ * (c₁ * weightM v) ≤ 2 / c₁ * collisionFreq v :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  have h5 : 2 / c₁ * (c₁ * weightM v) = 2 * weightM v := by field_simp
  unfold Lam; linarith

private lemma freq_pos (v : Vec3) : 0 < collisionFreq v := by
  obtain ⟨c, hc, h⟩ := Lam_le_freq
  exact (mul_pos_iff_of_pos_left hc).mp ((Lam_pos v).trans_le (h v))

/-- Collision-invariant, exchange-invariant substitute for the velocity weight. -/
private noncomputable def Sv (p : Vec3 × Vec3) : ℝ := Real.sqrt (1 + (normSq3 p.1 + normSq3 p.2))

private lemma Sv_nonneg (p : Vec3 × Vec3) : 0 ≤ Sv p := Real.sqrt_nonneg _

private lemma Lam_le_Sv (v w : Vec3) : Lam v ≤ 2 * Sv (v, w) := by
  have h1 : 1 ≤ Sv (v, w) :=
    Real.one_le_sqrt.mpr (by dsimp only; linarith [nsq_nonneg v, nsq_nonneg w])
  have h2 : norm3 v ≤ Sv (v, w) :=
    Real.sqrt_le_sqrt (by dsimp only; linarith [nsq_nonneg v, nsq_nonneg w])
  unfold Lam; linarith

private lemma Sv_le_Lam (v w : Vec3) : Sv (v, w) ≤ Lam v * Lam w := by
  have hv := n_nonneg v
  have hw := n_nonneg w
  refine Real.sqrt_le_iff.mpr ⟨(mul_pos (Lam_pos v) (Lam_pos w)).le, ?_⟩
  dsimp only
  rw [← n_sq v, ← n_sq w]
  unfold Lam
  have h : (1 + norm3 v) * (1 + norm3 w) = 1 + norm3 v + norm3 w + norm3 v * norm3 w := by ring
  rw [h]
  nlinarith [mul_nonneg hv hw, mul_nonneg hv (mul_nonneg hv hw), mul_nonneg hw (mul_nonneg hv hw),
    sq_nonneg (norm3 v * norm3 w)]

private lemma dir_bound (k : ℕ) : ∃ K : ℝ, 0 < K ∧ ∀ (b : Bool) (q : Vec3 → ℝ), Measurable q →
    ∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ ω : UnitSphere3,
      ENNReal.ofReal (Lam v ^ k * (collisionKernelB v w (WithLp.ofLp ω.1) * (wt b v * wt b w) *
        (pairDiff q v w (WithLp.ofLp ω.1)) ^ 2)) ∂sphereMeasure3 ≤
      ENNReal.ofReal K *
        ∫⁻ v : Vec3, ENNReal.ofReal (collisionFreq v ^ (k + 1) * wt b v * q v ^ 2) := by
  obtain ⟨J, hJ, hJi⟩ := lint_wt (k + 1)
  obtain ⟨c, hc, hcF⟩ := Lam_le_freq
  refine ⟨2 ^ k * (16 * (Real.pi * c ^ (k + 1) * J)), by positivity, fun b q hq => ?_⟩
  let R : Vec3 × Vec3 → ℝ := fun p => Sv p ^ k * (wt b p.1 * wt b p.2)
  have hR0 : ∀ p, 0 ≤ R p := fun p =>
    mul_nonneg (pow_nonneg (Sv_nonneg p) k) (mul_pos (wt_pos b _) (wt_pos b _)).le
  have hSm : Measurable Sv := by unfold Sv; fun_prop
  have hRm : Measurable R := by
    refine (hSm.pow_const k).mul ?_
    exact ((meas_wt b).comp measurable_fst).mul ((meas_wt b).comp measurable_snd)
  have hRswap : ∀ v w, R (w, v) = R (v, w) := fun v w => by
    simp only [R, Sv]; rw [add_comm (normSq3 w), mul_comm (wt b w)]
  have hRcoll : ∀ v w ω, normSq3 ω = 1 →
      R (postCollisionV v w ω, postCollisionVStar v w ω) = R (v, w) := fun v w ω hω => by
    have hE := (Proofs.elastic_collision_invariants_proof v w ω hω).2.1
    simp only [R, Sv]; rw [hE, wt_mul_congr b hE]
  have h1 : Measurable fun z : UnitSphere3 × (Vec3 × Vec3) => z.2.1 := by fun_prop
  have h2 : Measurable fun z : UnitSphere3 × (Vec3 × Vec3) => z.2.2 := by fun_prop
  have h3 : Measurable fun z : UnitSphere3 × (Vec3 × Vec3) => (WithLp.ofLp z.1.1 : Vec3) :=
    meas_sph.comp measurable_fst
  have hsym := sym_bound R hR0 hRm hRswap hRcoll hq
  have hmL : Measurable fun z : UnitSphere3 × (Vec3 × Vec3) => ENNReal.ofReal
      (collisionKernelB z.2.1 z.2.2 (WithLp.ofLp z.1.1) * R z.2 *
        (pairDiff q z.2.1 z.2.2 (WithLp.ofLp z.1.1)) ^ 2) :=
    (((meas_B h1 h2 h3).mul (hRm.comp measurable_snd)).mul
      ((meas_pairDiff hq h1 h2 h3).pow_const 2)).ennreal_ofReal
  have hmR : Measurable fun z : UnitSphere3 × (Vec3 × Vec3) => ENNReal.ofReal
      (collisionKernelB z.2.1 z.2.2 (WithLp.ofLp z.1.1) * R z.2 * (q z.2.1) ^ 2) :=
    (((meas_B h1 h2 h3).mul (hRm.comp measurable_snd)).mul
      ((hq.comp h1).pow_const 2)).ennreal_ofReal
  rw [← iter_eq hmL, ← iter_eq hmR] at hsym
  have hinner : ∀ v : Vec3, ∫⁻ w : Vec3, ∫⁻ ω : UnitSphere3,
      ENNReal.ofReal (collisionKernelB v w (WithLp.ofLp ω.1) * R (v, w) * q v ^ 2)
        ∂sphereMeasure3 ≤ ENNReal.ofReal (Real.pi * c ^ (k + 1) * J) *
          ENNReal.ofReal (collisionFreq v ^ (k + 1) * wt b v * q v ^ 2) := by
    intro v
    have hLv := Lam_pos v
    have hWv := wt_pos b v
    calc _ ≤ ∫⁻ w : Vec3, ENNReal.ofReal (Real.pi * Lam v ^ (k + 1) * wt b v * q v ^ 2) *
          ENNReal.ofReal (Lam w ^ (k + 1) * wt b w) := by
          refine lintegral_mono fun w => ?_
          have hLw := Lam_pos w
          have hWw := wt_pos b w
          have hR0' := hR0 (v, w)
          simp_rw [mul_assoc (collisionKernelB _ _ _)]
          refine (lint_B_mul_le v w (by positivity)).trans ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hS : Sv (v, w) ^ k ≤ (Lam v * Lam w) ^ k :=
            pow_le_pow_left₀ (Sv_nonneg _) (Sv_le_Lam v w) k
          calc Real.pi * (Lam v * Lam w) * (R (v, w) * q v ^ 2)
              = Real.pi * (Lam v * Lam w) * (wt b v * wt b w) * q v ^ 2 * Sv (v, w) ^ k := by
                simp only [R]; ring
            _ ≤ Real.pi * (Lam v * Lam w) * (wt b v * wt b w) * q v ^ 2 * (Lam v * Lam w) ^ k :=
                mul_le_mul_of_nonneg_left hS (by positivity)
            _ = _ := by rw [mul_pow]; ring
      _ = ENNReal.ofReal (Real.pi * Lam v ^ (k + 1) * wt b v * q v ^ 2) *
          ∫⁻ w : Vec3, ENNReal.ofReal (Lam w ^ (k + 1) * wt b w) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (Real.pi * Lam v ^ (k + 1) * wt b v * q v ^ 2) * ENNReal.ofReal J := by
          gcongr; exact hJi b
      _ ≤ _ := by
          have hfv := freq_pos v
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hP : Lam v ^ (k + 1) ≤ (c * collisionFreq v) ^ (k + 1) :=
            pow_le_pow_left₀ hLv.le (hcF v) _
          calc Real.pi * Lam v ^ (k + 1) * wt b v * q v ^ 2 * J
              = (Real.pi * wt b v * q v ^ 2 * J) * Lam v ^ (k + 1) := by ring
            _ ≤ (Real.pi * wt b v * q v ^ 2 * J) * (c * collisionFreq v) ^ (k + 1) :=
                mul_le_mul_of_nonneg_left hP (by positivity)
            _ = _ := by rw [mul_pow]; ring
  calc _ ≤ ∫⁻ v : Vec3, ∫⁻ w : Vec3, ENNReal.ofReal (2 ^ k) * ∫⁻ ω : UnitSphere3,
        ENNReal.ofReal (collisionKernelB v w (WithLp.ofLp ω.1) * R (v, w) *
          (pairDiff q v w (WithLp.ofLp ω.1)) ^ 2) ∂sphereMeasure3 := by
        refine lintegral_mono fun v => lintegral_mono fun w => ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun ω => ?_
        have hB := B_nonneg v w (WithLp.ofLp ω.1)
        have hWv := wt_pos b v
        have hWw := wt_pos b w
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hS : Lam v ^ k ≤ (2 * Sv (v, w)) ^ k :=
          pow_le_pow_left₀ (Lam_pos v).le (Lam_le_Sv v w) k
        refine (mul_le_mul_of_nonneg_right hS (by positivity)).trans (le_of_eq ?_)
        simp only [R]; rw [mul_pow]; ring
    _ = ENNReal.ofReal (2 ^ k) * ∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ ω : UnitSphere3,
        ENNReal.ofReal (collisionKernelB v w (WithLp.ofLp ω.1) * R (v, w) *
          (pairDiff q v w (WithLp.ofLp ω.1)) ^ 2) ∂sphereMeasure3 := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact lintegral_congr fun v => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (2 ^ k) * (16 * ∫⁻ v : Vec3, ENNReal.ofReal (Real.pi * c ^ (k + 1) * J) *
          ENNReal.ofReal (collisionFreq v ^ (k + 1) * wt b v * q v ^ 2)) := by
        gcongr
        exact hsym.trans (mul_le_mul_right (lintegral_mono hinner) _)
    _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ENNReal.ofReal_mul (p := 2 ^ k) (by positivity),
          ENNReal.ofReal_mul (p := 16) (by norm_num), show ENNReal.ofReal 16 = 16 by simp]
        ring

/-! ### Cauchy–Schwarz bound for `B_g` -/

private lemma cs_bound : ∃ C0 : ℝ, 0 < C0 ∧ ∀ (b : Bool) (G : ℝ), 0 ≤ G → ∀ g h : Vec3 → ℝ,
    Measurable g → Measurable h → (∀ v : Vec3, (1 + norm3 v) ^ 4 * |g v| ≤ G) → ∀ v : Vec3,
    ENNReal.ofReal ((adjointPerturbVel g h v) ^ 2) ≤ ENNReal.ofReal (C0 * G ^ 2 * Lam v) *
      ∫⁻ w : Vec3, ∫⁻ ω : UnitSphere3, ENNReal.ofReal
        (collisionKernelB v w (WithLp.ofLp ω.1) * wt b w *
          (pairDiff (projOrth h) v w (WithLp.ofLp ω.1)) ^ 2) ∂sphereMeasure3 := by
  obtain ⟨J, hJ, hJi⟩ := lint_inv_Lam4
  refine ⟨Real.pi * J, by positivity, fun b G hG g h hg hh hb v => ?_⟩
  have hq : Measurable (projOrth h) := meas_projOrth hh
  rw [adjoint_projOrth]
  generalize projOrth h = q at hq ⊢
  have h1 : Measurable fun _ : Vec3 × UnitSphere3 => v := measurable_const
  have h2 : Measurable fun z : Vec3 × UnitSphere3 => z.1 := measurable_fst
  have h3 : Measurable fun z : Vec3 × UnitSphere3 => (WithLp.ofLp z.2.1 : Vec3) :=
    meas_sph.comp measurable_snd
  have hBm := meas_B h1 h2 h3
  have hDm := meas_pairDiff hq h1 h2 h3
  have hWm : Measurable fun z : Vec3 × UnitSphere3 => wt b z.1 := (meas_wt b).comp h2
  let a : Vec3 × UnitSphere3 → ENNReal := fun z =>
    ENNReal.ofReal (Real.sqrt (collisionKernelB v z.1 (WithLp.ofLp z.2.1)) *
      (halfMaxwellian z.1 / Real.sqrt (wt b z.1)) * |g z.1|)
  let d : Vec3 × UnitSphere3 → ENNReal := fun z =>
    ENNReal.ofReal (Real.sqrt (collisionKernelB v z.1 (WithLp.ofLp z.2.1)) *
      Real.sqrt (wt b z.1) * |pairDiff q v z.1 (WithLp.ofLp z.2.1)|)
  have ha : Measurable a :=
    ((hBm.sqrt.mul ((meas_half.comp h2).div hWm.sqrt)).mul (continuous_abs.measurable.comp (hg.comp h2))).ennreal_ofReal
  have hd : Measurable d := ((hBm.sqrt.mul hWm.sqrt).mul (continuous_abs.measurable.comp hDm)).ennreal_ofReal
  have hA : ‖adjointPerturbVel g q v‖ₑ ≤ ∫⁻ z, a z * d z ∂(volume.prod sphereMeasure3) := by
    have had : Measurable fun z => a z * d z := ha.mul hd
    rw [lintegral_prod _ had.aemeasurable]
    unfold adjointPerturbVel
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun w => ?_)
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun ω => ?_)
    have hB := B_nonneg v w (WithLp.ofLp ω.1)
    have hW := Real.sqrt_pos.mpr (wt_pos b w)
    have hH := half_pos w
    simp only [a, d]
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hB, abs_of_pos hH]
    conv_lhs => rw [← Real.mul_self_sqrt hB]
    field_simp
  have hH := hA.trans (ENNReal.lintegral_mul_le_Lp_mul_Lq _ Real.HolderConjugate.two_two
    ha.aemeasurable hd.aemeasurable)
  have hsqrt : ∀ X : ENNReal, (X ^ (1 / (2 : ℝ))) ^ 2 = X := fun X => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  have hSq := pow_le_pow_left₀ zero_le hH 2
  rw [mul_pow, hsqrt, hsqrt] at hSq
  have hLHS : ENNReal.ofReal ((adjointPerturbVel g q v) ^ 2) = ‖adjointPerturbVel g q v‖ₑ ^ 2 := by
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  rw [hLHS]
  refine hSq.trans (mul_le_mul' ?_ (le_of_eq ?_))
  · rw [lintegral_prod _ (ha.pow_const _).aemeasurable]
    have hLv := Lam_pos v
    calc _ ≤ ∫⁻ w : Vec3, ENNReal.ofReal (Real.pi * Lam v * G ^ 2) *
          ENNReal.ofReal ((Lam w ^ 4)⁻¹) := by
          refine lintegral_mono fun w => ?_
          have hLw := Lam_pos w
          have hW := wt_pos b w
          calc _ ≤ ∫⁻ ω : UnitSphere3, ENNReal.ofReal
                (collisionKernelB v w (WithLp.ofLp ω.1) * (G ^ 2 * (Lam w ^ 8)⁻¹))
                  ∂sphereMeasure3 := by
                refine lintegral_mono fun ω => ?_
                have hB := B_nonneg v w (WithLp.ofLp ω.1)
                have hH0 := half_pos w
                simp only [a]
                rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (by positivity)]
                refine ENNReal.ofReal_le_ofReal ?_
                rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt hB, Real.sq_sqrt hW.le, half_sq,
                  sq_abs, mul_assoc]
                refine mul_le_mul_of_nonneg_left ?_ hB
                have hr : unitMaxwellian w / wt b w ≤ 1 := (div_le_one hW).mpr (M_le_wt b w)
                have hg2 : g w ^ 2 ≤ G ^ 2 * (Lam w ^ 8)⁻¹ := by
                  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
                  have h0 : 0 ≤ (1 + norm3 w) ^ 4 * |g w| := by
                    have := hLw; unfold Lam at this; positivity
                  have := pow_le_pow_left₀ h0 (hb w) 2
                  rw [mul_pow, sq_abs] at this
                  unfold Lam
                  linarith [this, show g w ^ 2 * (1 + norm3 w) ^ 8 =
                    ((1 + norm3 w) ^ 4) ^ 2 * g w ^ 2 by ring]
                calc unitMaxwellian w / wt b w * g w ^ 2 ≤ 1 * g w ^ 2 :=
                      mul_le_mul_of_nonneg_right hr (sq_nonneg _)
                  _ ≤ _ := by rw [one_mul]; exact hg2
            _ ≤ _ := by
                refine (lint_B_mul_le v w (by positivity)).trans ?_
                rw [← ENNReal.ofReal_mul (by positivity)]
                refine ENNReal.ofReal_le_ofReal ?_
                have h78 : Lam w * (Lam w ^ 8)⁻¹ ≤ (Lam w ^ 4)⁻¹ := by
                  have : Lam w * (Lam w ^ 8)⁻¹ = (Lam w ^ 7)⁻¹ := by field_simp
                  rw [this]
                  exact inv_anti₀ (by positivity)
                    (pow_le_pow_right₀ (one_le_Lam w) (by norm_num))
                calc Real.pi * (Lam v * Lam w) * (G ^ 2 * (Lam w ^ 8)⁻¹)
                    = Real.pi * Lam v * G ^ 2 * (Lam w * (Lam w ^ 8)⁻¹) := by ring
                  _ ≤ _ := mul_le_mul_of_nonneg_left h78 (by positivity)
      _ = ENNReal.ofReal (Real.pi * Lam v * G ^ 2) * ∫⁻ w : Vec3, ENNReal.ofReal ((Lam w ^ 4)⁻¹) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (Real.pi * Lam v * G ^ 2) * ENNReal.ofReal J := by gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  · rw [lintegral_prod _ (hd.pow_const _).aemeasurable]
    refine lintegral_congr fun w => lintegral_congr fun ω => ?_
    have hB := B_nonneg v w (WithLp.ofLp ω.1)
    simp only [d]
    rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (by positivity), mul_pow, mul_pow,
      Real.sq_sqrt hB, Real.sq_sqrt (wt_pos b w).le, sq_abs]

/-! ### Fiberwise `lintegral` bounds and conversion to Bochner integrals -/

private lemma fiber_bound : ∃ K : ℝ, 0 < K ∧ ∀ (b : Bool) (G : ℝ), 0 ≤ G → ∀ g h : Vec3 → ℝ,
    Measurable g → Measurable h → (∀ v : Vec3, (1 + norm3 v) ^ 4 * |g v| ≤ G) →
    (∫⁻ v : Vec3, ENNReal.ofReal (wt b v / collisionFreq v * (adjointPerturbVel g h v) ^ 2) ≤
      ENNReal.ofReal (K * G ^ 2) *
        ∫⁻ v : Vec3, ENNReal.ofReal (collisionFreq v * wt b v * (projOrth h v) ^ 2)) ∧
    (∫⁻ v : Vec3, ENNReal.ofReal (wt b v * (adjointPerturbVel g h v) ^ 2) ≤
      ENNReal.ofReal (K * G ^ 2) *
        ∫⁻ v : Vec3, ENNReal.ofReal (collisionFreq v ^ 2 * wt b v * (projOrth h v) ^ 2)) := by
  obtain ⟨C0, hC0, hCS⟩ := cs_bound
  obtain ⟨K0, hK0, hD0⟩ := dir_bound 0
  obtain ⟨K1, hK1, hD1⟩ := dir_bound 1
  obtain ⟨c, hc, hcF⟩ := Lam_le_freq
  have key : ∀ (b : Bool) (G : ℝ), 0 ≤ G → ∀ g h : Vec3 → ℝ, Measurable g → Measurable h →
      (∀ v : Vec3, (1 + norm3 v) ^ 4 * |g v| ≤ G) → ∀ (k : ℕ) (r : Vec3 → ℝ) (A : ℝ), 0 ≤ A →
      (∀ v, 0 ≤ r v) → (∀ v, r v * Lam v ≤ A * Lam v ^ k * wt b v) →
      ∫⁻ v : Vec3, ENNReal.ofReal (r v * (adjointPerturbVel g h v) ^ 2) ≤
        ENNReal.ofReal (A * C0 * G ^ 2) * ∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ ω : UnitSphere3,
          ENNReal.ofReal (Lam v ^ k * (collisionKernelB v w (WithLp.ofLp ω.1) *
            (wt b v * wt b w) * (pairDiff (projOrth h) v w (WithLp.ofLp ω.1)) ^ 2))
            ∂sphereMeasure3 := by
    intro b G hG g h hg hh hb k r A hA hr hrA
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun v => ?_
    have hLv := Lam_pos v
    have hWv := wt_pos b v
    have hrv := hr v
    rw [ENNReal.ofReal_mul (hr v)]
    refine (mul_le_mul_right (hCS b G hG g h hg hh hb v) _).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (hr v)]
    calc _ ≤ ENNReal.ofReal ((A * C0 * G ^ 2) * (Lam v ^ k * wt b v)) *
          ∫⁻ w : Vec3, ∫⁻ ω : UnitSphere3, ENNReal.ofReal
            (collisionKernelB v w (WithLp.ofLp ω.1) * wt b w *
              (pairDiff (projOrth h) v w (WithLp.ofLp ω.1)) ^ 2) ∂sphereMeasure3 := by
          refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
          calc r v * (C0 * G ^ 2 * Lam v) = C0 * G ^ 2 * (r v * Lam v) := by ring
            _ ≤ C0 * G ^ 2 * (A * Lam v ^ k * wt b v) :=
                mul_le_mul_of_nonneg_left (hrA v) (by positivity)
            _ = _ := by ring
      _ = _ := by
          rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
          congr 1
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun w => ?_
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun ω => ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  refine ⟨c * C0 * K0 + C0 * K1, by positivity, fun b G hG g h hg hh hb => ⟨?_, ?_⟩⟩
  · have hk := key b G hG g h hg hh hb 0 (fun v => wt b v / collisionFreq v) c hc.le
      (fun v => (div_pos (wt_pos b v) (freq_pos v)).le) (fun v => by
        rw [pow_zero, mul_one, div_mul_eq_mul_div, div_le_iff₀ (freq_pos v)]
        nlinarith [mul_le_mul_of_nonneg_left (hcF v) (wt_pos b v).le])
    refine hk.trans ((mul_le_mul_right (hD0 b _ (meas_projOrth hh)) _).trans ?_)
    simp only [zero_add, pow_one]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have : 0 ≤ C0 * K1 * G ^ 2 := by positivity
    linarith [show c * C0 * G ^ 2 * K0 + C0 * K1 * G ^ 2 = (c * C0 * K0 + C0 * K1) * G ^ 2 by ring]
  · have hk := key b G hG g h hg hh hb 1 (fun v => wt b v) 1 zero_le_one
      (fun v => (wt_pos b v).le) (fun v => by rw [pow_one]; linarith)
    refine hk.trans ((mul_le_mul_right (hD1 b _ (meas_projOrth hh)) _).trans ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have : 0 ≤ c * C0 * K0 * G ^ 2 := by positivity
    linarith [show 1 * C0 * G ^ 2 * K1 + c * C0 * K0 * G ^ 2 =
      (c * C0 * K0 + C0 * K1) * G ^ 2 by ring]

section Conversion
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ} {C : ℝ}

private lemma integrable_of_lint (hfm : AEStronglyMeasurable f μ) (hf : ∀ a, 0 ≤ f a)
    (hg : Integrable g μ)
    (h : ∫⁻ a, ENNReal.ofReal (f a) ∂μ ≤ ENNReal.ofReal C * ∫⁻ a, ENNReal.ofReal (g a) ∂μ) :
    Integrable f μ := by
  refine ⟨hfm, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hf)]
  refine h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
  refine lt_of_le_of_lt (lintegral_mono fun a => ?_) hg.2
  rw [Real.enorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (le_abs_self _)

private lemma integral_le_of_lint (hC : 0 ≤ C) (hf : ∀ a, 0 ≤ f a) (hg0 : ∀ a, 0 ≤ g a)
    (hg : Integrable g μ)
    (h : ∫⁻ a, ENNReal.ofReal (f a) ∂μ ≤ ENNReal.ofReal C * ∫⁻ a, ENNReal.ofReal (g a) ∂μ) :
    ∫ a, f a ∂μ ≤ C * ∫ a, g a ∂μ := by
  have hR : 0 ≤ C * ∫ a, g a ∂μ := mul_nonneg hC (integral_nonneg hg0)
  by_cases hfi : Integrable f μ
  · rw [← ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ hf),
      ← ofReal_integral_eq_lintegral_ofReal hg (ae_of_all _ hg0), ← ENNReal.ofReal_mul hC] at h
    exact (ENNReal.ofReal_le_ofReal_iff hR).mp h
  · rw [integral_undef hfi]; exact hR

end Conversion

private lemma meas_adjoint {g h : Vec3 → ℝ} (hg : Measurable g) (hh : Measurable h) :
    Measurable (adjointPerturbVel g h) := by
  have h1 : Measurable fun z : (Vec3 × Vec3) × UnitSphere3 => z.1.1 := by fun_prop
  have h2 : Measurable fun z : (Vec3 × Vec3) × UnitSphere3 => z.1.2 := by fun_prop
  have h3 : Measurable fun z : (Vec3 × Vec3) × UnitSphere3 => (WithLp.ofLp z.2.1 : Vec3) :=
    meas_sph.comp measurable_snd
  have hF : StronglyMeasurable (Function.uncurry fun (p : Vec3 × Vec3) (ω : UnitSphere3) =>
      collisionKernelB p.1 p.2 (WithLp.ofLp ω.1) * halfMaxwellian p.2 * g p.2 *
        pairDiff h p.1 p.2 (WithLp.ofLp ω.1)) :=
    ((((meas_B h1 h2 h3).mul (meas_half.comp h2)).mul (hg.comp h2)).mul
      (meas_pairDiff hh h1 h2 h3)).stronglyMeasurable
  have hF2 : StronglyMeasurable (Function.uncurry fun (v w : Vec3) => ∫ ω : UnitSphere3,
      collisionKernelB v w (WithLp.ofLp ω.1) * halfMaxwellian w * g w *
        pairDiff h v w (WithLp.ofLp ω.1) ∂sphereMeasure3) :=
    hF.integral_prod_right (ν := sphereMeasure3)
  exact (hF2.integral_prod_right (ν := (volume : Measure Vec3))).measurable

private lemma meas_freq : Measurable collisionFreq := by
  have h : collisionFreq = fun v => ∫ w : Vec3, Real.pi * norm3 (sub3 v w) * unitMaxwellian w :=
    funext Proofs.collisionFreq_eq_integral
  rw [h]
  have h1 : Measurable fun p : Vec3 × Vec3 => p.1 := measurable_fst
  have h2 : Measurable fun p : Vec3 × Vec3 => p.2 := measurable_snd
  have hF : StronglyMeasurable (Function.uncurry fun v w : Vec3 =>
      Real.pi * norm3 (sub3 v w) * unitMaxwellian w) :=
    ((measurable_const.mul (meas_norm3.comp (meas_sub3 h1 h2))).mul
      (meas_M.comp h2)).stronglyMeasurable
  exact (hF.integral_prod_right (ν := (volume : Measure Vec3))).measurable

private lemma const_le_sq {K G : ℝ} (hK : 0 < K) : K * G ^ 2 ≤ ((1 + K) * G) ^ 2 := by
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg G)

/-! ### Phase-space (`x`-integrated) bounds -/

private noncomputable abbrev phMeas : Measure (Vec3 × Vec3) :=
  (volume : Measure Vec3).prod (volume : Measure Vec3)

private lemma lint_prod_eq {n : Vec3 × Vec3 → ℝ} (hn : Integrable n phMeas) :
    ∫⁻ p, ENNReal.ofReal (n p) ∂phMeas = ∫⁻ x : Vec3, ∫⁻ v : Vec3, ENNReal.ofReal (n (x, v)) :=
  lintegral_prod _ hn.aestronglyMeasurable.aemeasurable.ennreal_ofReal

private lemma H1_aux : ∃ C : ℝ, 0 < C ∧ ∀ (b : Bool) (G : ℝ), 0 ≤ G → ∀ (g h : Vec3 → Vec3 → ℝ),
    (∀ x v : Vec3, (1 + norm3 v) ^ 4 * |g x v| ≤ G) →
    (∀ j : Fin 3, ∀ x v : Vec3, (1 + norm3 v) ^ 4 * |gradX g j x v| ≤ G) →
    (∀ j : Fin 3, ∀ x v : Vec3,
      gradX (adjointPerturbXV g h) j x v =
        adjointPerturbXV (gradX g j) h x v + adjointPerturbXV g (gradX h j) x v) →
    (∀ j : Fin 3, ∀ x v : Vec3, gradX (projOrthXV h) j x v = projOrthXV (gradX h j) x v) →
    Measurable (Function.uncurry g) → Measurable (Function.uncurry h) →
    (∀ j : Fin 3, Measurable (Function.uncurry (gradX g j)) ∧
      Measurable (Function.uncurry (gradX h j))) →
    Integrable (fun p : Vec3 × Vec3 =>
      collisionFreq p.2 * wt b p.2 * (projOrthXV h p.1 p.2) ^ 2) phMeas →
    (∀ j : Fin 3, Integrable (fun p : Vec3 × Vec3 =>
      collisionFreq p.2 * wt b p.2 * (projOrthXV (gradX h j) p.1 p.2) ^ 2) phMeas) →
    phaseVDual1NormSq (wt b) (adjointPerturbXV g h) ≤
      (C * G) ^ 2 * phaseV1NormSq (wt b) (projOrthXV h) := by
  obtain ⟨K, hK, hF⟩ := fiber_bound
  refine ⟨1 + 7 * K, by positivity, ?_⟩
  intro b G hG g h hgb hdgb hprod hcomm hgm hhm hdm hI0 hIj
  have hKG : 0 ≤ K * G ^ 2 := by positivity
  have hr : ∀ v : Vec3, 0 ≤ wt b v / collisionFreq v := fun v =>
    (div_pos (wt_pos b v) (freq_pos v)).le
  have hs : ∀ v : Vec3, 0 ≤ collisionFreq v * wt b v := fun v =>
    (mul_pos (freq_pos v) (wt_pos b v)).le
  have hfib : ∀ {u : Vec3 → Vec3 → ℝ}, Measurable (Function.uncurry u) → ∀ x, Measurable (u x) :=
    fun hu x => hu.comp measurable_prodMk_left
  -- the undifferentiated term
  have hX0 : phaseVDualNormSq (wt b) (adjointPerturbXV g h) ≤
      (K * G ^ 2) * phaseVNormSq (wt b) (projOrthXV h) := by
    refine integral_le_of_lint hKG (fun p => mul_nonneg (hr _) (sq_nonneg _))
      (fun p => mul_nonneg (hs _) (sq_nonneg _)) hI0 ?_
    rw [lint_prod_eq hI0, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact (lintegral_prod_le _).trans (lintegral_mono fun x =>
      (hF b G hG (g x) (h x) (hfib hgm x) (hfib hhm x) (hgb x)).1)
  -- the differentiated terms
  have hXj : ∀ j : Fin 3, phaseVDualNormSq (wt b) (gradX (adjointPerturbXV g h) j) ≤
      (2 * (K * G ^ 2)) * (phaseVNormSq (wt b) (projOrthXV h) +
        phaseVNormSq (wt b) (gradX (projOrthXV h) j)) := by
    intro j
    have hcj : gradX (projOrthXV h) j = projOrthXV (gradX h j) :=
      funext fun x => funext fun v => hcomm j x v
    rw [hcj]
    have hadd : phaseVNormSq (wt b) (projOrthXV h) + phaseVNormSq (wt b) (projOrthXV (gradX h j)) =
        ∫ p, (collisionFreq p.2 * wt b p.2 * (projOrthXV h p.1 p.2) ^ 2 +
          collisionFreq p.2 * wt b p.2 * (projOrthXV (gradX h j) p.1 p.2) ^ 2) ∂phMeas :=
      (integral_add hI0 (hIj j)).symm
    rw [hadd]
    have hIs : Integrable (fun p : Vec3 × Vec3 =>
        collisionFreq p.2 * wt b p.2 * (projOrthXV h p.1 p.2) ^ 2 +
          collisionFreq p.2 * wt b p.2 * (projOrthXV (gradX h j) p.1 p.2) ^ 2) phMeas :=
      hI0.add (hIj j)
    refine integral_le_of_lint (by positivity) (fun p => mul_nonneg (hr _) (sq_nonneg _))
      (fun p => add_nonneg (mul_nonneg (hs _) (sq_nonneg _)) (mul_nonneg (hs _) (sq_nonneg _)))
      hIs ?_
    have hsum : ∫⁻ p, ENNReal.ofReal
        (collisionFreq p.2 * wt b p.2 * (projOrthXV h p.1 p.2) ^ 2 +
          collisionFreq p.2 * wt b p.2 * (projOrthXV (gradX h j) p.1 p.2) ^ 2) ∂phMeas =
        ∫⁻ x : Vec3, ((∫⁻ v : Vec3, ENNReal.ofReal
            (collisionFreq v * wt b v * (projOrth (h x) v) ^ 2)) +
          ∫⁻ v : Vec3, ENNReal.ofReal
            (collisionFreq v * wt b v * (projOrth (gradX h j x) v) ^ 2)) := by
      rw [lint_prod_eq hIs]
      refine lintegral_congr fun x => ?_
      rw [← lintegral_add_left]
      · refine lintegral_congr fun v => ?_
        exact ENNReal.ofReal_add (mul_nonneg (hs _) (sq_nonneg _))
          (mul_nonneg (hs _) (sq_nonneg _))
      · exact ((meas_freq.mul (meas_wt b)).mul
          ((meas_projOrth (hfib hhm x)).pow_const 2)).ennreal_ofReal
    rw [hsum, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (lintegral_prod_le _).trans (lintegral_mono fun x => ?_)
    have h1 := (hF b G hG (gradX g j x) (h x) (hfib (hdm j).1 x) (hfib hhm x) (hdgb j x)).1
    have h2 := (hF b G hG (g x) (gradX h j x) (hfib hgm x) (hfib (hdm j).2 x) (hgb x)).1
    have hm1 : Measurable fun v : Vec3 => ENNReal.ofReal
        (wt b v / collisionFreq v * (adjointPerturbVel (gradX g j x) (h x) v) ^ 2) :=
      (((meas_wt b).div meas_freq).mul
        ((meas_adjoint (hfib (hdm j).1 x) (hfib hhm x)).pow_const 2)).ennreal_ofReal
    calc _ ≤ ∫⁻ v : Vec3, ENNReal.ofReal 2 * (ENNReal.ofReal
            (wt b v / collisionFreq v * (adjointPerturbVel (gradX g j x) (h x) v) ^ 2) +
          ENNReal.ofReal
            (wt b v / collisionFreq v * (adjointPerturbVel (g x) (gradX h j x) v) ^ 2)) := by
          refine lintegral_mono fun v => ?_
          have hrv := hr v
          dsimp only
          rw [hprod j x v, ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by norm_num)]
          refine ENNReal.ofReal_le_ofReal ?_
          unfold adjointPerturbXV
          have hsq := add_sq_le (a := adjointPerturbVel (gradX g j x) (h x) v)
            (b := adjointPerturbVel (g x) (gradX h j x) v)
          calc _ ≤ wt b v / collisionFreq v * (2 * (adjointPerturbVel (gradX g j x) (h x) v ^ 2 +
                adjointPerturbVel (g x) (gradX h j x) v ^ 2)) :=
                mul_le_mul_of_nonneg_left hsq hrv
            _ = _ := by ring
      _ = ENNReal.ofReal 2 * ((∫⁻ v : Vec3, ENNReal.ofReal
            (wt b v / collisionFreq v * (adjointPerturbVel (gradX g j x) (h x) v) ^ 2)) +
          ∫⁻ v : Vec3, ENNReal.ofReal
            (wt b v / collisionFreq v * (adjointPerturbVel (g x) (gradX h j x) v) ^ 2)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hm1]
      _ ≤ _ := by
          refine (mul_le_mul_right (add_le_add h1 h2) _).trans (le_of_eq ?_)
          rw [← mul_add, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
  -- summation
  have hN0 : 0 ≤ phaseVNormSq (wt b) (projOrthXV h) :=
    integral_nonneg fun p => mul_nonneg (hs _) (sq_nonneg _)
  have hNj : ∀ j, 0 ≤ phaseVNormSq (wt b) (gradX (projOrthXV h) j) := fun j =>
    integral_nonneg fun p => mul_nonneg (hs _) (sq_nonneg _)
  have hTot : 0 ≤ phaseV1NormSq (wt b) (projOrthXV h) :=
    add_nonneg hN0 (Finset.sum_nonneg fun j _ => hNj j)
  have hC : 7 * K * G ^ 2 ≤ ((1 + 7 * K) * G) ^ 2 := const_le_sq (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hC hTot)
  unfold phaseVDual1NormSq phaseV1NormSq
  simp only [Fin.sum_univ_three]
  have e0 := hXj 0
  have e1 := hXj 1
  have e2 := hXj 2
  have p0 := mul_nonneg hKG (hNj 0)
  have p1 := mul_nonneg hKG (hNj 1)
  have p2 := mul_nonneg hKG (hNj 2)
  linarith

/-! ### Main theorems -/

/-- (6.10) part 1: `B_g P = 0` — the adjoint perturbation annihilates every collision invariant. -/
theorem adjoint_perturbation_annihilates_invariants
    (g : Vec3 → ℝ) (α d : ℝ) (b : Vec3) (v : Vec3) :
    adjointPerturbVel g (collisionInvariant α b d) v = 0 := by
  unfold adjointPerturbVel
  have h0 : ∀ (w : Vec3) (ω : UnitSphere3),
      collisionKernelB v w (WithLp.ofLp ω.1) * halfMaxwellian w * g w *
        pairDiff (collisionInvariant α b d) v w (WithLp.ofLp ω.1) = 0 := fun w ω => by
    rw [(Proofs.elastic_collision_invariants_proof v w _ (sph_unit ω)).2.2.2.2 α d b, mul_zero]
  simp only [h0, integral_zero]

/-- (6.10) part 2 (both weights `W = M` and `W = ϖ`):
`‖B_g h‖_{V_W'}² ≤ (C G)² ‖Q h‖_{V_W}²` for every `g` with `(1 + |v|)⁴ |g(v)| ≤ G`. -/
theorem adjoint_perturbation_Vw_dual_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ (isSqrt : Bool),
        let W : Vec3 → ℝ := if isSqrt then halfMaxwellian else unitMaxwellian
        ∀ (G : ℝ), 0 ≤ G → ∀ (g h : Vec3 → ℝ),
          Measurable g → Measurable h →
          (∀ v : Vec3, (1 + norm3 v) ^ 4 * |g v| ≤ G) →
          Integrable (fun v : Vec3 => collisionFreq v * W v * (projOrth h v) ^ 2) volume →
          Integrable (fun v : Vec3 => (W v / collisionFreq v) * (adjointPerturbVel g h v) ^ 2) volume ∧
          velVDualNormSq W (adjointPerturbVel g h) ≤ (C * G) ^ 2 * velVNormSq W (projOrth h) := by
  obtain ⟨K, hK, hF⟩ := fiber_bound
  refine ⟨1 + K, by positivity, fun b => ?_⟩
  change ∀ G : ℝ, 0 ≤ G → ∀ g h : Vec3 → ℝ, Measurable g → Measurable h →
    (∀ v : Vec3, (1 + norm3 v) ^ 4 * |g v| ≤ G) →
    Integrable (fun v : Vec3 => collisionFreq v * wt b v * (projOrth h v) ^ 2) volume →
    Integrable (fun v : Vec3 =>
      (wt b v / collisionFreq v) * (adjointPerturbVel g h v) ^ 2) volume ∧
    velVDualNormSq (wt b) (adjointPerturbVel g h) ≤
      ((1 + K) * G) ^ 2 * velVNormSq (wt b) (projOrth h)
  intro G hG g h hg hh hb hI
  have hr : ∀ v : Vec3, 0 ≤ wt b v / collisionFreq v * (adjointPerturbVel g h v) ^ 2 := fun v =>
    mul_nonneg (div_pos (wt_pos b v) (freq_pos v)).le (sq_nonneg _)
  have hs : ∀ v : Vec3, 0 ≤ collisionFreq v * wt b v * (projOrth h v) ^ 2 := fun v =>
    mul_nonneg (mul_pos (freq_pos v) (wt_pos b v)).le (sq_nonneg _)
  have hL := (hF b G hG g h hg hh hb).1
  refine ⟨integrable_of_lint (((meas_wt b).div meas_freq).mul
    ((meas_adjoint hg hh).pow_const 2)).aestronglyMeasurable hr hI hL, ?_⟩
  exact (integral_le_of_lint (by positivity) hr hs hI hL).trans
    (mul_le_mul_of_nonneg_right (const_le_sq hK) (integral_nonneg hs))

/-- (6.10) part 3 (both weights `W = M` and `W = ϖ`):
`‖B_g h‖_{H_W}² ≤ (C G)² ‖λ Q h‖_{H_W}²` for every `g` with `(1 + |v|)⁴ |g(v)| ≤ G`. -/
theorem adjoint_perturbation_Hw_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ (isSqrt : Bool),
        let W : Vec3 → ℝ := if isSqrt then halfMaxwellian else unitMaxwellian
        ∀ (G : ℝ), 0 ≤ G → ∀ (g h : Vec3 → ℝ),
          Measurable g → Measurable h →
          (∀ v : Vec3, (1 + norm3 v) ^ 4 * |g v| ≤ G) →
          Integrable (fun v : Vec3 => (collisionFreq v) ^ 2 * W v * (projOrth h v) ^ 2) volume →
          Integrable (fun v : Vec3 => W v * (adjointPerturbVel g h v) ^ 2) volume ∧
          velNormSq W (adjointPerturbVel g h) ≤
            (C * G) ^ 2 * ∫ v : Vec3, (collisionFreq v) ^ 2 * W v * (projOrth h v) ^ 2 := by
  obtain ⟨K, hK, hF⟩ := fiber_bound
  refine ⟨1 + K, by positivity, fun b => ?_⟩
  change ∀ G : ℝ, 0 ≤ G → ∀ g h : Vec3 → ℝ, Measurable g → Measurable h →
    (∀ v : Vec3, (1 + norm3 v) ^ 4 * |g v| ≤ G) →
    Integrable (fun v : Vec3 => (collisionFreq v) ^ 2 * wt b v * (projOrth h v) ^ 2) volume →
    Integrable (fun v : Vec3 => wt b v * (adjointPerturbVel g h v) ^ 2) volume ∧
    velNormSq (wt b) (adjointPerturbVel g h) ≤
      ((1 + K) * G) ^ 2 * ∫ v : Vec3, (collisionFreq v) ^ 2 * wt b v * (projOrth h v) ^ 2
  intro G hG g h hg hh hb hI
  have hr : ∀ v : Vec3, 0 ≤ wt b v * (adjointPerturbVel g h v) ^ 2 := fun v =>
    mul_nonneg (wt_pos b v).le (sq_nonneg _)
  have hs : ∀ v : Vec3, 0 ≤ (collisionFreq v) ^ 2 * wt b v * (projOrth h v) ^ 2 := fun v =>
    mul_nonneg (mul_nonneg (sq_nonneg _) (wt_pos b v).le) (sq_nonneg _)
  have hL := (hF b G hG g h hg hh hb).2
  refine ⟨integrable_of_lint ((meas_wt b).mul
    ((meas_adjoint hg hh).pow_const 2)).aestronglyMeasurable hr hI hL, ?_⟩
  exact (integral_le_of_lint (by positivity) hr hs hI hL).trans
    (mul_le_mul_of_nonneg_right (const_le_sq hK) (integral_nonneg hs))

/-- Spatial `H^1_x` product-rule extension of (6.10) for `W = M` and `W = ϖ`:
if `(1 + |v|)⁴ (|g(x,v)| + |∂_{x_j} g(x,v)|) ≤ G`, then
`‖B_g h‖_{(V_W')^1}² ≤ (C G)² ‖Q h‖_{V_W^1}²`. -/
theorem adjoint_perturbation_Vw_dual_H1_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ (isSqrt : Bool),
        let W : Vec3 → ℝ := if isSqrt then halfMaxwellian else unitMaxwellian
        ∀ (G : ℝ), 0 ≤ G → ∀ (g h : Vec3 → Vec3 → ℝ),
          (∀ x v : Vec3, (1 + norm3 v) ^ 4 * |g x v| ≤ G) →
          (∀ j : Fin 3, ∀ x v : Vec3, (1 + norm3 v) ^ 4 * |gradX g j x v| ≤ G) →
          (∀ j : Fin 3, ∀ x v : Vec3,
            gradX (adjointPerturbXV g h) j x v =
              adjointPerturbXV (gradX g j) h x v + adjointPerturbXV g (gradX h j) x v) →
          (∀ j : Fin 3, ∀ x v : Vec3,
            gradX (projOrthXV h) j x v = projOrthXV (gradX h j) x v) →
          Measurable (Function.uncurry g) → Measurable (Function.uncurry h) →
          (∀ j : Fin 3, Measurable (Function.uncurry (gradX g j)) ∧ Measurable (Function.uncurry (gradX h j))) →
          Integrable (fun p : Vec3 × Vec3 => collisionFreq p.2 * W p.2 * (projOrthXV h p.1 p.2) ^ 2)
            ((volume : Measure Vec3).prod (volume : Measure Vec3)) →
          (∀ j : Fin 3, Integrable (fun p : Vec3 × Vec3 =>
            collisionFreq p.2 * W p.2 * (projOrthXV (gradX h j) p.1 p.2) ^ 2)
            ((volume : Measure Vec3).prod (volume : Measure Vec3))) →
          phaseVDual1NormSq W (adjointPerturbXV g h) ≤
            (C * G) ^ 2 * phaseV1NormSq W (projOrthXV h) := by
  obtain ⟨C, hC, h⟩ := H1_aux
  exact ⟨C, hC, fun b => h b⟩

/-- (6.9a) Instantaneous bracket bound:
for jointly measurable `0 ≤ F(x, v) ≤ C_F ϖ(v)` and `h ∈ V_ϖ` (product-measure integrable),
`C^κ(F; h, h) ≤ C C_F² κ⁻² ‖Q h‖_{V_ϖ}²`. -/
theorem instantaneous_bracket_Vvarpi_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ (κ C_F : ℝ), 0 < κ → 0 ≤ C_F →
        ∀ (F h : Vec3 → Vec3 → ℝ),
          Measurable (Function.uncurry F) →
          Measurable (Function.uncurry h) →
          (∀ x v : Vec3, 0 ≤ F x v ∧ F x v ≤ C_F * halfMaxwellian v) →
          Integrable (fun p : Vec3 × Vec3 =>
            collisionFreq p.2 * halfMaxwellian p.2 * (projOrthXV h p.1 p.2) ^ 2)
            ((volume : Measure Vec3).prod (volume : Measure Vec3)) →
          instantBracket κ F h h ≤ C * C_F ^ 2 * (κ ^ 2)⁻¹ * phaseVNormSq halfMaxwellian (projOrthXV h) := by
  obtain ⟨K, hK, hD⟩ := dir_bound 0
  refine ⟨K, hK, ?_⟩
  intro κ C_F hκ hCF F h hFm hhm hFb hI
  have hs : ∀ v : Vec3, 0 ≤ collisionFreq v * halfMaxwellian v := fun v =>
    (mul_pos (freq_pos v) (half_pos v)).le
  have hP : 0 ≤ phaseVNormSq halfMaxwellian (projOrthXV h) :=
    integral_nonneg fun p => mul_nonneg (hs _) (sq_nonneg _)
  have hfib : ∀ x, Measurable (h x) := fun x => hhm.comp measurable_prodMk_left
  have hmain : ‖∫ x : Vec3, ∫ v : Vec3, ∫ vStar : Vec3, ∫ ω : UnitSphere3,
      collisionKernelB v vStar (WithLp.ofLp ω.1) * F x v * F x vStar *
        pairDiff (h x) v vStar (WithLp.ofLp ω.1) *
        pairDiff (h x) v vStar (WithLp.ofLp ω.1) ∂sphereMeasure3‖ₑ ≤
      ENNReal.ofReal (C_F ^ 2 * K * phaseVNormSq halfMaxwellian (projOrthXV h)) := by
    calc _ ≤ ∫⁻ x : Vec3, ENNReal.ofReal (C_F ^ 2 * K) * ∫⁻ v : Vec3,
          ENNReal.ofReal (collisionFreq v * halfMaxwellian v * (projOrthXV h x v) ^ 2) := by
          refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun x => ?_)
          have hDx := hD true (projOrth (h x)) (meas_projOrth (hfib x))
          simp only [zero_add, pow_one] at hDx
          rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
          refine le_trans ?_ (mul_le_mul_right hDx _)
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun v => ?_)
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun w => ?_)
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun ω => ?_)
          have hB := B_nonneg v w (WithLp.ofLp ω.1)
          have hHv := half_pos v
          have hHw := half_pos w
          obtain ⟨hv0, hv1⟩ := hFb x v
          obtain ⟨hw0, hw1⟩ := hFb x w
          rw [pairDiff_projOrth (h x) v w _ (sph_unit ω), ← ENNReal.ofReal_mul (by positivity),
            Real.enorm_eq_ofReal_abs]
          refine ENNReal.ofReal_le_ofReal ?_
          change _ ≤ C_F ^ 2 * (Lam v ^ 0 * (collisionKernelB v w (WithLp.ofLp ω.1) *
            (halfMaxwellian v * halfMaxwellian w) *
              (pairDiff (projOrth (h x)) v w (WithLp.ofLp ω.1)) ^ 2))
          generalize pairDiff (projOrth (h x)) v w (WithLp.ofLp ω.1) = D
          have hFF : F x v * F x w ≤ (C_F * halfMaxwellian v) * (C_F * halfMaxwellian w) :=
            mul_le_mul hv1 hw1 hw0 (by positivity)
          rw [abs_of_nonneg (by
            rw [mul_assoc]; exact mul_nonneg (by positivity) (mul_self_nonneg D))]
          calc collisionKernelB v w (WithLp.ofLp ω.1) * F x v * F x w * D * D
              = (collisionKernelB v w (WithLp.ofLp ω.1) * D ^ 2) * (F x v * F x w) := by ring
            _ ≤ (collisionKernelB v w (WithLp.ofLp ω.1) * D ^ 2) *
                ((C_F * halfMaxwellian v) * (C_F * halfMaxwellian w)) :=
                mul_le_mul_of_nonneg_left hFF (by positivity)
            _ = _ := by ring
      _ = ENNReal.ofReal (C_F ^ 2 * K) *
          ENNReal.ofReal (phaseVNormSq halfMaxwellian (projOrthXV h)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          unfold phaseVNormSq
          rw [ofReal_integral_eq_lintegral_ofReal hI
            (ae_of_all _ fun p => mul_nonneg (hs _) (sq_nonneg _)), lint_prod_eq hI]
      _ = _ := (ENNReal.ofReal_mul (by positivity)).symm
  rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hmain
  have hle := (le_abs_self _).trans hmain
  unfold instantBracket
  have hκ2 : 0 < κ ^ 2 := by positivity
  refine (mul_le_mul_of_nonneg_left hle (by positivity)).trans ?_
  have hN : 0 ≤ C_F ^ 2 * K * phaseVNormSq halfMaxwellian (projOrthXV h) := by positivity
  have hhalf : 1 / (2 * κ ^ 2) ≤ (κ ^ 2)⁻¹ := by
    rw [one_div]; exact inv_anti₀ hκ2 (by linarith)
  refine (mul_le_mul_of_nonneg_right hhalf hN).trans (le_of_eq ?_)
  ring

end HardSphereFluctuations.Lemma62.H1
