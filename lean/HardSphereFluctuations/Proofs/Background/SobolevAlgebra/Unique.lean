-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Background.SobolevAlgebra.Eval

@[expose] public section

/-!
# The values determine the element
-/

namespace HardSphereFluctuations.Proofs.Background.SobolevAlgebraAux

open scoped BigOperators ENNReal Topology
open MeasureTheory Filter

/-- A bounded linear form on `ℝ³` is `k ↦ k · x`. -/
lemma dual_eq_dot3 (L : StrongDual ℝ Vec3) (k : Vec3) :
    L k = dot3 k (fun i => L (Pi.single i 1)) := by
  have h : k = ∑ i : Fin 3, k i • (Pi.single i (1 : ℝ) : Vec3) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [h]
  simp [dot3, map_sum]

lemma integral_exp_withDensity {u : Vec3 → ℝ} (hu : Measurable u) (x : Vec3) :
    ∫ k : Vec3, Complex.exp ((dot3 k x : ℂ) * Complex.I) ∂(volume.withDensity fun k => ENNReal.ofReal (u k)) =
      ∫ k : Vec3, Complex.exp (Complex.I * (dot3 k x : ℂ)) * ((max (u k) 0 : ℝ) : ℂ) := by
  rw [integral_withDensity_eq_integral_toReal_smul hu.ennreal_ofReal
    (Eventually.of_forall fun k => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun k => ?_)
  change (ENNReal.ofReal (u k)).toReal • Complex.exp ((dot3 k x : ℂ) * Complex.I) =
    Complex.exp (Complex.I * (dot3 k x : ℂ)) * ((max (u k) 0 : ℝ) : ℂ)
  rw [ENNReal.toReal_ofReal', Complex.real_smul, mul_comm (dot3 k x : ℂ), mul_comm]

lemma real_ae_zero {u : Vec3 → ℝ} (hu : Measurable u) (hi : Integrable u)
    (h : ∀ x, expInt (fun k => (u k : ℂ)) x = 0) : u =ᵐ[volume] 0 := by
  have := isFiniteMeasure_withDensity_ofReal hi.2
  have := isFiniteMeasure_withDensity_ofReal hi.neg.2
  have hp : Integrable (fun k => ((max (u k) 0 : ℝ) : ℂ)) := hi.pos_part.ofReal
  have hn : Integrable (fun k => ((max (-u k) 0 : ℝ) : ℂ)) := hi.neg.pos_part.ofReal
  have heq : (volume : Measure Vec3).withDensity (fun k => ENNReal.ofReal (u k)) =
      volume.withDensity (fun k => ENNReal.ofReal (-u k)) := by
    refine Measure.ext_of_charFunDual (funext fun L => ?_)
    rw [charFunDual_apply, charFunDual_apply]
    obtain ⟨x, hx⟩ : ∃ x : Vec3, ∀ k, L k = dot3 k x := ⟨_, dual_eq_dot3 L⟩
    simp only [hx]
    have hneg := integral_exp_withDensity hu.neg x
    simp only [Pi.neg_apply] at hneg
    rw [integral_exp_withDensity hu, hneg, ← sub_eq_zero, ← h x, expInt]
    refine (integral_sub (integrable_exp_mul hp _) (integrable_exp_mul hn _)).symm.trans ?_
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    change _ * _ - _ * _ = _ * _
    rw [← mul_sub, ← Complex.ofReal_sub, max_zero_sub_max_neg_zero_eq_self]
  have hae := (withDensity_eq_iff_of_sigmaFinite hu.ennreal_ofReal.aemeasurable
    hu.neg.ennreal_ofReal.aemeasurable).mp heq
  filter_upwards [hae] with k hk
  have h1 := congrArg ENNReal.toReal hk
  rw [ENNReal.toReal_ofReal', ENNReal.toReal_ofReal', Pi.neg_apply] at h1
  have h2 := max_zero_sub_max_neg_zero_eq_self (u k)
  rw [h1, sub_self] at h2
  exact h2.symm

lemma expInt_conj (h : Vec3 → ℂ) (x : Vec3) :
    expInt (fun k => starRingEnd ℂ (h k)) x = starRingEnd ℂ (expInt h (-x)) := by
  rw [expInt, expInt, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun k => ?_)
  change _ * _ = starRingEnd ℂ (_ * _)
  rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  have h1 : dot3 k (-x) = -dot3 k x := by simp [dot3]
  rw [h1]
  push_cast
  ring_nf

lemma expInt_comb {h : Vec3 → ℂ} (hi : Integrable h) (h0 : ∀ x, expInt h x = 0) (a b : ℂ) (x : Vec3) :
    expInt (fun k => a * h k + b * starRingEnd ℂ (h k)) x = 0 := by
  have hc : Integrable (fun k => starRingEnd ℂ (h k)) :=
    (Complex.conjCLE.toContinuousLinearMap.integrable_comp hi)
  rw [expInt_add (hi.const_mul a) (hc.const_mul b), expInt_const_mul, expInt_const_mul, expInt_conj,
    h0, h0]
  simp

/-- An integrable function with vanishing Fourier integral is zero. -/
lemma ae_zero_of_expInt {h : Vec3 → ℂ} (hm : Measurable h) (hi : Integrable h)
    (h0 : ∀ x, expInt h x = 0) : h =ᵐ[volume] 0 := by
  have hre := real_ae_zero (Complex.measurable_re.comp hm) hi.re fun x => by
    rw [← expInt_comb hi h0 (1 / 2) (1 / 2) x]
    congr 1
    funext k
    apply Complex.ext
    · simp
      ring
    · simp
  have him := real_ae_zero (Complex.measurable_im.comp hm) hi.im fun x => by
    rw [← expInt_comb hi h0 (-Complex.I / 2) (Complex.I / 2) x]
    congr 1
    funext k
    apply Complex.ext <;> simp <;> ring
  filter_upwards [hre, him] with k h1 h2
  exact Complex.ext h1 h2

lemma eq_zero_of_eval {s : ℕ} (hs : 2 ≤ s) {f : Hs s} (h : ∀ x, f.eval x = 0) : f = 0 := by
  have h0 : ∀ x, expInt (hatFn f) x = 0 := fun x => by
    have h1 := h x
    rw [eval_eq] at h1
    rw [← expInt_hatFn_re, (mul_eq_zero.mp h1).resolve_left cF_pos.ne', Complex.ofReal_zero]
  have h1 := ae_zero_of_expInt (hatFn_measurable f) (hatFn_integrable hs f) h0
  have h2 : f.symbol =ᵐ[volume] 0 := by
    filter_upwards [h1] with k hk
    exact (mul_eq_zero.mp hk).resolve_left (Complex.ofReal_ne_zero.mpr (wt_pos s k).ne')
  have h3 : ‖f‖ₑ = 0 := by rw [enorm_eq, eLpNorm_congr_ae h2, eLpNorm_zero]
  exact enorm_eq_zero.mp h3

lemma eval_inj {s : ℕ} (hs : 2 ≤ s) {f g : Hs s} (h : ∀ x, f.eval x = g.eval x) : f = g := by
  refine sub_eq_zero.mp (eq_zero_of_eval hs fun x => ?_)
  rw [← evalL_apply hs, map_sub, evalL_apply, evalL_apply, h x, sub_self]

end HardSphereFluctuations.Proofs.Background.SobolevAlgebraAux
