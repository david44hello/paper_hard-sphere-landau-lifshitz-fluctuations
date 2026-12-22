-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.Cutoff
import HardSphereFluctuations.Lemma62.H2_Basic
import HardSphereFluctuations.Proofs.Background.Bridge
import HardSphereFluctuations.Proofs.Background.SobolevAlgebra
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The background tends to `M` at spatial infinity

The values of an element of `H^s`, `s ≥ 2`, tend to zero at infinity, uniformly on compact subsets of `H^s`. A path in
`C₀(ℝ³_v, H^s_x)` on `[0, T]` takes its values, over all `t` and `v`, in a compact set.
-/

namespace HardSphereFluctuations.Proofs.Cutoff

open scoped BigOperators ZeroAtInfty
open MeasureTheory Set Filter
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Proofs.Background

/-- The linear form `k ↦ (2π)⁻¹ k · x`, as a linear function of `x`. -/
noncomputable def pairing : Vec3 →ₗ[ℝ] (StrongDual ℝ Vec3) where
  toFun x := (2 * Real.pi)⁻¹ • ∑ i : Fin 3, x i • (ContinuousLinearMap.proj i : Vec3 →L[ℝ] ℝ)
  map_add' x y := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, smul_add]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, RingHom.id_apply]
    rw [smul_comm]

lemma pairing_apply (x k : Vec3) : pairing x k = (2 * Real.pi)⁻¹ * dot3 k x := by
  simp only [pairing, LinearMap.coe_mk, AddHom.coe_mk, smul_apply, smul_eq_mul, Fin.sum_univ_three, add_apply,
    ContinuousLinearMap.proj_apply, dot3]
  ring

lemma pairing_injective : LinearMap.ker pairing = ⊥ := by
  refine LinearMap.ker_eq_bot'.mpr fun x hx => ?_
  funext i
  have h := congrArg (fun L : StrongDual ℝ Vec3 => L (Pi.single i 1)) hx
  simp only [pairing_apply, dot3, zero_apply] at h
  have hpi : (2 * Real.pi)⁻¹ ≠ 0 := by positivity
  simpa [Pi.single_apply, hpi, Real.pi_ne_zero] using h

/-- The set `|x| ≥ R` leaves every compact set as `R → ∞`. -/
lemma exists_radius {P : Vec3 → Prop} (h : ∀ᶠ x in cocompact Vec3, P x) :
    ∃ R₀ : ℝ, ∀ x : Vec3, R₀ ≤ norm3 x → P x := by
  obtain ⟨K, hK, hKP⟩ := mem_cocompact.mp h
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (f := norm3)
    (Real.continuous_sqrt.comp H2.continuous_normSq3).continuousOn
  refine ⟨C + 1, fun x hx => hKP fun hxK => ?_⟩
  have h1 := (le_abs_self _).trans (hC x hxK)
  linarith

/-- The values of an element of `H^s` tend to zero at infinity, by the Riemann-Lebesgue lemma. -/
theorem hs_eval_decay {s : ℕ} (f : Hs s) (ε : ℝ) (hε : 0 < ε) :
    ∃ R₀ : ℝ, ∀ x : Vec3, R₀ ≤ norm3 x → |f.eval x| ≤ ε := by
  have h1 := tendsto_integral_exp_smul_cocompact (SobolevAlgebraAux.hatFn f) (volume : Measure Vec3)
  have h2 : Tendsto (fun x : Vec3 => pairing (-x)) (cocompact Vec3) (cocompact (StrongDual ℝ Vec3)) :=
    (LinearMap.isClosedEmbedding_of_injective pairing_injective).tendsto_cocompact.comp
      (Homeomorph.neg Vec3).isClosedEmbedding.tendsto_cocompact
  have h3 := h1.comp h2
  have h4 : ∀ x : Vec3, ∫ k : Vec3, Real.fourierChar (-(pairing (-x) k)) • SobolevAlgebraAux.hatFn f k =
      SobolevAlgebraAux.expInt (SobolevAlgebraAux.hatFn f) x := fun x => by
    unfold SobolevAlgebraAux.expInt
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    have h5 : dot3 k (-x) = -dot3 k x := by simp [dot3]
    simp only [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, pairing_apply, h5]
    congr 2
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast
    field_simp
  have h5 : Tendsto (fun x : Vec3 => f.eval x) (cocompact Vec3) (nhds 0) := by
    have h6 : Tendsto (fun x : Vec3 => SobolevAlgebraAux.cF *
        (SobolevAlgebraAux.expInt (SobolevAlgebraAux.hatFn f) x).re) (cocompact Vec3) (nhds 0) := by
      have h7 := ((Complex.continuous_re.tendsto 0).comp (h3.congr h4)).const_mul SobolevAlgebraAux.cF
      simpa using h7
    exact h6.congr fun x => (SobolevAlgebraAux.eval_eq f x).symm
  refine exists_radius ?_
  filter_upwards [Metric.tendsto_nhds.mp h5 ε hε] with x hx
  rw [Real.dist_eq, sub_zero] at hx
  exact hx.le

/-- The values of the elements of a compact set tend to zero at infinity uniformly. -/
lemma compact_eval_decay {s : ℕ} (hs : 2 ≤ s) {K : Set (Hs s)} (hK : IsCompact K) (ε : ℝ) (hε : 0 < ε) :
    ∃ R₀ : ℝ, ∀ f ∈ K, ∀ x : Vec3, R₀ ≤ norm3 x → |f.eval x| ≤ ε := by
  obtain ⟨C, E, hC, hE, hEb⟩ := exists_evalCLM hs
  have hδ : 0 < ε / (2 * (C + 1)) := by positivity
  obtain ⟨t, _, ht⟩ := hK.elim_nhds_subcover (fun f => Metric.ball f (ε / (2 * (C + 1))))
    fun f _ => Metric.ball_mem_nhds f hδ
  choose R hR using fun f : Hs s => hs_eval_decay f (ε / 2) (by positivity)
  refine ⟨∑ f ∈ t, |R f|, fun f hf x hx => ?_⟩
  obtain ⟨g, hg, hfg⟩ := mem_iUnion₂.mp (ht hf)
  have h1 : R g ≤ norm3 x := (le_abs_self _).trans
    ((Finset.single_le_sum (f := fun f => |R f|) (fun _ _ => abs_nonneg _) hg).trans hx)
  have h2 := hR g x h1
  have h3 : |f.eval x - g.eval x| ≤ ε / 2 := by
    rw [← hE, ← hE, ← map_sub, ← Real.norm_eq_abs]
    have h4 : ‖f - g‖ ≤ ε / (2 * (C + 1)) := by
      rw [← dist_eq_norm]; exact (Metric.mem_ball.mp hfg).le
    calc ‖E x (f - g)‖ ≤ C * ‖f - g‖ := (E x).le_of_opNorm_le (hEb x) _
      _ ≤ (C + 1) * (ε / (2 * (C + 1))) := mul_le_mul (by linarith) h4 (norm_nonneg _) (by positivity)
      _ = ε / 2 := by field_simp
  have h5 : |f.eval x| ≤ |f.eval x - g.eval x| + |g.eval x| := by
    simpa using abs_add_le (f.eval x - g.eval x) (g.eval x)
  linarith

/-- The values of a path in `C₀(ℝ³_v, H^s_x)` tend to zero as `|x| → ∞`, uniformly in `t` and `v`. -/
theorem path_eval_decay {T : ℝ} {s : ℕ} (hs : 2 ≤ s) (G : C(Icc (0 : ℝ) T, C₀(Vec3, Hs s))) (ε : ℝ)
    (hε : 0 < ε) :
    ∃ R₀ : ℝ, ∀ (t : Icc (0 : ℝ) T) (x : Vec3), R₀ ≤ norm3 x → ∀ v : Vec3, |(G t v).eval x| ≤ ε := by
  obtain ⟨C, E, hC, hE, hEb⟩ := exists_evalCLM hs
  have hδ : 0 < ε / (2 * (C + 1)) := by positivity
  -- one time
  have hone : ∀ g : C₀(Vec3, Hs s), ∃ R₀ : ℝ, ∀ x : Vec3, R₀ ≤ norm3 x → ∀ v : Vec3, |(g v).eval x| ≤ ε / 2 := by
    intro g
    have h1 := Metric.tendsto_nhds.mp g.zero_at_infty' _ hδ
    obtain ⟨K, hK, hKv⟩ := mem_cocompact.mp h1
    obtain ⟨R₀, hR₀⟩ := compact_eval_decay hs (hK.image g.continuous) (ε / 2) (by positivity)
    refine ⟨R₀, fun x hx v => ?_⟩
    by_cases hv : v ∈ K
    · exact hR₀ _ (mem_image_of_mem _ hv) x hx
    · have h2 : ‖g v‖ ≤ ε / (2 * (C + 1)) := by
        have h3 : dist (g v) 0 < ε / (2 * (C + 1)) := hKv hv
        rw [dist_zero_right] at h3
        exact h3.le
      rw [← hE, ← Real.norm_eq_abs]
      calc ‖E x (g v)‖ ≤ C * ‖g v‖ := (E x).le_of_opNorm_le (hEb x) _
        _ ≤ (C + 1) * (ε / (2 * (C + 1))) := mul_le_mul (by linarith) h2 (norm_nonneg _) (by positivity)
        _ = ε / 2 := by field_simp
  choose R hR using fun t : Icc (0 : ℝ) T => hone (G t)
  -- finitely many times
  obtain ⟨S, _, hS⟩ := (isCompact_univ (X := Icc (0 : ℝ) T)).elim_nhds_subcover
    (fun t => G ⁻¹' Metric.ball (G t) (ε / (2 * (C + 1))))
    fun t _ => G.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hδ)
  refine ⟨∑ t ∈ S, |R t|, fun t x hx v => ?_⟩
  obtain ⟨r, hr, hrt⟩ := mem_iUnion₂.mp (hS (mem_univ t))
  have h1 : R r ≤ norm3 x := (le_abs_self _).trans
    ((Finset.single_le_sum (f := fun t => |R t|) (fun _ _ => abs_nonneg _) hr).trans hx)
  have h2 := hR r x h1 v
  have h3 : |(G t v).eval x - (G r v).eval x| ≤ ε / 2 := by
    rw [← hE, ← hE, ← map_sub, ← Real.norm_eq_abs]
    have h4 : ‖G t v - G r v‖ ≤ ε / (2 * (C + 1)) := by
      rw [← dist_eq_norm]
      have h5 : dist (G t v) (G r v) ≤ dist (G t) (G r) := by
        rw [← ZeroAtInftyContinuousMap.dist_toBCF_eq_dist]
        exact BoundedContinuousFunction.dist_coe_le_dist (f := (G t).toBCF) (g := (G r).toBCF) v
      exact h5.trans (Metric.mem_ball.mp hrt).le
    calc ‖E x (G t v - G r v)‖ ≤ C * ‖G t v - G r v‖ := (E x).le_of_opNorm_le (hEb x) _
      _ ≤ (C + 1) * (ε / (2 * (C + 1))) := mul_le_mul (by linarith) h4 (norm_nonneg _) (by positivity)
      _ = ε / 2 := by field_simp
  have h5 : |(G t v).eval x| ≤ |(G t v).eval x - (G r v).eval x| + |(G r v).eval x| := by
    simpa using abs_add_le ((G t v).eval x - (G r v).eval x) ((G r v).eval x)
  linarith

/-- A nonnegative classical solution `F = M + κ √M g` with `m⁴ g` a continuous path in `C₀(ℝ³_v, H^s_x)`, `s ≥ 3`, has
the properties `IsDecayingBackground`. -/
theorem isDecayingBackground_of_path {κ T : ℝ} {s : ℕ} (hs : 3 ≤ s)
    {F g : ℝ → Vec3 → Vec3 → ℝ} (hF : IsClassicalBoltzmannSolution κ T F)
    (hpos : ∀ t ∈ Icc 0 T, ∀ x v : Vec3, 0 ≤ F t x v)
    (hexp : ∀ t ∈ Icc 0 T, ∀ x v : Vec3,
      F t x v = unitMaxwellian v + κ * Real.sqrt (unitMaxwellian v) * g t x v)
    (G : C(Icc (0 : ℝ) T, C₀(Vec3, Hs s)))
    (hG : ∀ (t : Icc (0 : ℝ) T) (x v : Vec3), (G t v).eval x = weightM v ^ 4 * g t x v) :
    ∃ A : ℝ, IsDecayingBackground κ T A F := by
  obtain ⟨n, rfl⟩ : ∃ n, s = n + 1 := ⟨s - 1, by omega⟩
  obtain ⟨C, hC, hev⟩ := BridgeAux.exists_eval_bound (n := n) (by omega)
  have hsq0 : ∀ v : Vec3, 0 < Real.sqrt (unitMaxwellian v) := H2.hM_pos
  have hsqM : ∀ v : Vec3, unitMaxwellian v ≤ Real.sqrt (unitMaxwellian v) := H2.M_le_hM
  have hw1 : ∀ v : Vec3, 1 ≤ weightM v ^ 4 := fun v =>
    one_le_pow₀ (Real.one_le_sqrt.mpr (by linarith [H2.normSq3_nn v]))
  have hw0 : ∀ v : Vec3, 0 < weightM v ^ 4 := fun v => one_pos.trans_le (hw1 v)
  have hwinv : ∀ v : Vec3, (weightM v ^ 4)⁻¹ ≤ 1 := fun v => inv_le_one_of_one_le₀ (hw1 v)
  have hgG : ∀ (t : Icc (0 : ℝ) T) (x v : Vec3), g t x v = (weightM v ^ 4)⁻¹ * (G t v).eval x := fun t x v => by
    rw [hG, inv_mul_cancel_left₀ (hw0 v).ne']
  -- a bound of the path
  obtain ⟨K, hK⟩ := (isCompact_univ (X := Icc (0 : ℝ) T)).exists_bound_of_continuousOn G.continuous.continuousOn
  have hK' : ∀ (t : Icc (0 : ℝ) T) (v : Vec3), C * ‖G t v‖ ≤ C * |K| := fun t v => by
    refine mul_le_mul_of_nonneg_left (((BoundedContinuousFunction.norm_coe_le_norm (G t).toBCF v).trans ?_).trans
      (le_abs_self K)) hC
    rw [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    exact hK t (mem_univ _)
  have hCK : 0 ≤ C * |K| := mul_nonneg hC (abs_nonneg _)
  have hscale : ∀ {a b : ℝ} (v : Vec3), 0 ≤ b → |a| ≤ b → |(weightM v ^ 4)⁻¹ * a| ≤ b := fun {a b} v hb hab => by
    rw [abs_mul, abs_of_pos (inv_pos.mpr (hw0 v))]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hwinv v)).trans hab
  have hcoef : ∀ (v : Vec3) {a b : ℝ}, |a| ≤ b →
      |κ * Real.sqrt (unitMaxwellian v) * a| ≤ |κ| * b * Real.sqrt (unitMaxwellian v) := fun v {a b} hab => by
    rw [abs_mul, abs_mul, abs_of_pos (hsq0 v)]
    have h1 := mul_le_mul_of_nonneg_left hab (mul_nonneg (abs_nonneg κ) (hsq0 v).le)
    linarith
  refine ⟨1 + |κ| * (C * |K|), hF, hpos, fun t ht x v => ?_, fun t ht x v j => ?_, fun ε hε => ?_⟩
  · have h1 : |g t x v| ≤ C * |K| := by
      rw [show g t x v = _ from hgG ⟨t, ht⟩ x v]
      exact hscale v hCK (((hev (G ⟨t, ht⟩ v) x).1).trans (hK' _ v))
    have h2 := hcoef v h1
    rw [hexp t ht]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos (H2.M_pos v)]
    linarith [hsqM v]
  · have hfun : (fun y => F t y v) = fun y => unitMaxwellian v +
        κ * Real.sqrt (unitMaxwellian v) * ((weightM v ^ 4)⁻¹ * (G ⟨t, ht⟩ v).eval y) := funext fun y => by
      rw [hexp t ht, show g t y v = _ from hgG ⟨t, ht⟩ y v]
    obtain ⟨-, hd, hj⟩ := hev (G ⟨t, ht⟩ v) x
    have h1 : gradScalar3D (fun y => F t y v) x j = κ * Real.sqrt (unitMaxwellian v) *
        ((weightM v ^ 4)⁻¹ * fderiv ℝ (G ⟨t, ht⟩ v).eval x (Pi.single j 1)) := by
      rw [gradScalar3D, hfun, ((((hd.hasFDerivAt).const_mul (weightM v ^ 4)⁻¹).const_mul
        (κ * Real.sqrt (unitMaxwellian v))).const_add (unitMaxwellian v)).fderiv]
      simp only [smul_apply, smul_eq_mul]
    rw [h1]
    have h2 := hcoef v (hscale v hCK ((hj j).trans (hK' _ v)))
    linarith [hsq0 v]
  · obtain ⟨R₀, hR₀⟩ := path_eval_decay (by omega) G (ε / (|κ| + 1)) (by positivity)
    refine ⟨R₀, fun t ht x hx v => ?_⟩
    have h1 : |g t x v| ≤ ε / (|κ| + 1) := by
      rw [show g t x v = _ from hgG ⟨t, ht⟩ x v]
      exact hscale v (by positivity) (hR₀ ⟨t, ht⟩ x hx v)
    have h2 := hcoef v h1
    rw [hexp t ht, add_sub_cancel_left]
    refine h2.trans (mul_le_mul_of_nonneg_right ?_ (hsq0 v).le)
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg κ]

end HardSphereFluctuations.Proofs.Cutoff
