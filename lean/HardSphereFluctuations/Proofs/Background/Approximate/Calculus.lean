-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Background.Setting
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Space-time `C¹` curves and Duhamel's formula

Finite sums and products of space-time `C¹` curves are space-time `C¹`. The derivative along the free flight
`r ↦ shift(((t - r)/κ) v) f(r)` gives Duhamel's formula.
-/

namespace HardSphereFluctuations.Proofs.Background.ApproximateAux

open scoped BigOperators
open MeasureTheory Set Filter

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {A : SpaceAlgebra H} {T : ℝ}

/-! ### Closure of the class of `C¹` curves -/

lemma gradient_unique {f : H} {g₁ g₂ : Fin 3 → H} (h₁ : HasShiftGradient A f g₁)
    (h₂ : HasShiftGradient A f g₂) : g₁ = g₂ := by
  funext k
  have h := (h₁ (Pi.single k 1)).unique (h₂ (Pi.single k 1))
  simpa [Pi.single_apply, ite_smul] using h

lemma gradient_zero : HasShiftGradient A (0 : H) (fun _ => 0) := fun y => by
  simpa using hasDerivAt_const (0 : ℝ) (0 : H)

lemma gradient_mul {f g : H} {gf gg : Fin 3 → H} (hf : HasShiftGradient A f gf)
    (hg : HasShiftGradient A g gg) :
    HasShiftGradient A (A.mul f g) (fun k => A.mul (gf k) g + A.mul f (gg k)) := by
  intro y
  have h := A.mul.hasDerivWithinAt_of_bilinear (s := univ) (hf y).hasDerivWithinAt (hg y).hasDerivWithinAt
  rw [hasDerivWithinAt_univ] at h
  simp only [zero_smul, A.shift_zero] at h
  simp only [A.shift_mul]
  refine h.congr_deriv ?_
  simp only [map_neg, map_sum, map_smul, neg_apply, sum_apply, smul_apply,
    smul_add, Finset.sum_add_distrib, neg_add]
  abel

lemma c1_mul {f g ft gt : ℝ → H} {fx gx : ℝ → Fin 3 → H} (hf : IsSpaceTimeC1 A T f ft fx)
    (hg : IsSpaceTimeC1 A T g gt gx) :
    IsSpaceTimeC1 A T (fun t => A.mul (f t) (g t)) (fun t => A.mul (ft t) (g t) + A.mul (f t) (gt t))
      (fun t k => A.mul (fx t k) (g t) + A.mul (f t) (gx t k)) := by
  have cf : ContinuousOn f (Icc 0 T) := fun t ht => (hf.hasDeriv t ht).continuousWithinAt
  have cg : ContinuousOn g (Icc 0 T) := fun t ht => (hg.hasDeriv t ht).continuousWithinAt
  have cm : ∀ {p q : ℝ → H}, ContinuousOn p (Icc 0 T) → ContinuousOn q (Icc 0 T) →
      ContinuousOn (fun t => A.mul (p t) (q t)) (Icc 0 T) := fun hp hq =>
    (A.mul.continuous.comp_continuousOn hp).clm_apply hq
  refine ⟨(cm hf.continuousOn_deriv cg).add (cm cf hg.continuousOn_deriv), ?_, fun t ht => ?_,
    fun t ht => gradient_mul (hf.hasGrad t ht) (hg.hasGrad t ht)⟩
  · refine continuousOn_pi.mpr fun k => ?_
    exact (cm (continuousOn_pi.mp hf.continuousOn_grad k) cg).add
      (cm cf (continuousOn_pi.mp hg.continuousOn_grad k))
  · refine (A.mul.hasDerivWithinAt_of_bilinear (hf.hasDeriv t ht) (hg.hasDeriv t ht)).congr_deriv ?_
    abel

lemma c1_zero : IsSpaceTimeC1 A T (fun _ => (0 : H)) (fun _ => 0) (fun _ _ => 0) :=
  ⟨continuousOn_const, continuousOn_const, fun t _ => hasDerivWithinAt_const t _ _, fun _ _ => gradient_zero⟩

lemma c1_sub {f g ft gt : ℝ → H} {fx gx : ℝ → Fin 3 → H} (hf : IsSpaceTimeC1 A T f ft fx)
    (hg : IsSpaceTimeC1 A T g gt gx) :
    IsSpaceTimeC1 A T (fun t => f t - g t) (fun t => ft t - gt t) (fun t k => fx t k - gx t k) := by
  have h := hf.add (hg.const_smul (-1))
  simpa only [neg_one_smul, ← sub_eq_add_neg] using h

lemma c1_sum {ι : Type} (s : Finset ι) {f ft : ι → ℝ → H} {fx : ι → ℝ → Fin 3 → H}
    (h : ∀ i, IsSpaceTimeC1 A T (f i) (ft i) (fx i)) :
    IsSpaceTimeC1 A T (fun t => ∑ i ∈ s, f i t) (fun t => ∑ i ∈ s, ft i t)
      (fun t k => ∑ i ∈ s, fx i t k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using c1_zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a).add ih

lemma c1_continuousOn {f ft : ℝ → H} {fx : ℝ → Fin 3 → H} (hf : IsSpaceTimeC1 A T f ft fx) :
    ContinuousOn f (Icc 0 T) := fun t ht => (hf.hasDeriv t ht).continuousWithinAt

/-! ### The derivative along the free flight -/

/-- The derivative of `r ↦ f(x - ((t - r)/κ) v)` for a fixed `f` is `κ⁻¹ v · ∇f` at the shifted point. -/
lemma hasDerivAt_flight {κ : ℝ} (t : ℝ) (v : Vec3) {f : H} {gf : Fin 3 → H}
    (hf : HasShiftGradient A f gf) (r : ℝ) :
    HasDerivAt (fun r' : ℝ => A.shift (((t - r') / κ) • v) f)
      (A.shift (((t - r) / κ) • v) (κ⁻¹ • ∑ k : Fin 3, v k • gf k)) r := by
  have e : ∀ r' : ℝ, A.shift (((t - r') / κ) • v) f =
      A.shift (((t - r) / κ) • v) (A.shift ((-(r' - r) / κ) • v) f) := fun r' => by
    rw [← A.shift_add, ← add_smul, show (t - r) / κ + -(r' - r) / κ = (t - r') / κ by ring]
  simp only [e]
  have h1 : HasDerivAt (fun r' : ℝ => -(r' - r) / κ) (-κ⁻¹) r := by
    have h := (((hasDerivAt_id r).sub_const r).neg).div_const κ
    refine h.congr_deriv ?_
    rw [neg_div, one_div]
  have h2 : HasDerivAt (fun s : ℝ => A.shift (s • v) f) (-∑ k : Fin 3, v k • gf k) (-(r - r) / κ) := by
    simpa using hf v
  have h3 := (A.shift (((t - r) / κ) • v)).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt r
    (h2.scomp r h1)
  refine h3.congr_deriv ?_
  change A.shift _ _ = A.shift _ _
  rw [neg_smul_neg]

/-- The product rule along the free flight. Only strong continuity of the translations is used. -/
lemma hasDerivWithinAt_flight {κ : ℝ} (t : ℝ) (v : Vec3) {f : ℝ → H} {f' : H} {gf : Fin 3 → H}
    {s : Set ℝ} {r : ℝ} (hd : HasDerivWithinAt f f' s r) (hf : HasShiftGradient A (f r) gf) :
    HasDerivWithinAt (fun r' : ℝ => A.shift (((t - r') / κ) • v) (f r'))
      (A.shift (((t - r) / κ) • v) (f' + κ⁻¹ • ∑ k : Fin 3, v k • gf k)) s r := by
  have h2 := (hasDerivAt_flight (κ := κ) t v hf r).hasDerivWithinAt (s := s)
  rw [hasDerivWithinAt_iff_tendsto_slope] at hd h2 ⊢
  have hy : Tendsto (fun r' : ℝ => ((t - r') / κ) • v) (nhdsWithin r (s \ {r}))
      (nhds (((t - r) / κ) • v)) := by
    have hc : Continuous (fun r' : ℝ => ((t - r') / κ) • v) := by fun_prop
    exact (hc.tendsto r).mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun r' => A.shift (((t - r') / κ) • v) (slope f r r')) (nhdsWithin r (s \ {r}))
      (nhds (A.shift (((t - r) / κ) • v) f')) :=
    ((continuous_shift_uncurry A).tendsto (f', ((t - r) / κ) • v)).comp (hd.prodMk_nhds hy)
  rw [map_add]
  refine (h1.add h2).congr fun r' => ?_
  simp only [slope_def_module, map_smul, map_sub]
  module

lemma continuousOn_flight {κ : ℝ} (t : ℝ) (v : Vec3) {f : ℝ → H} {s : Set ℝ} (hf : ContinuousOn f s) :
    ContinuousOn (fun r : ℝ => A.shift (((t - r) / κ) • v) (f r)) s := by
  have hc : Continuous (fun r' : ℝ => ((t - r') / κ) • v) := by fun_prop
  exact (continuous_shift_uncurry A).comp_continuousOn (hf.prodMk hc.continuousOn)

/-- Duhamel's formula for one curve in `H` along the free flight with a constant damping `μ`. -/
lemma duhamel_curve [CompleteSpace H] {κ μ t : ℝ} (v : Vec3) (h0 : 0 ≤ t) (htT : t ≤ T) {f ft S : ℝ → H}
    {fx : ℝ → Fin 3 → H} (hf : IsSpaceTimeC1 A T f ft fx)
    (heq : ∀ r ∈ Icc 0 T, ft r + κ⁻¹ • ∑ k : Fin 3, v k • fx r k + μ • f r = S r) :
    f t = Real.exp (-(μ * t)) • A.shift ((t / κ) • v) (f 0) +
      ∫ r in (0 : ℝ)..t, Real.exp (-(μ * (t - r))) • A.shift (((t - r) / κ) • v) (S r) := by
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right htT
  have hE : Continuous (fun r : ℝ => Real.exp (-(μ * (t - r)))) := by fun_prop
  have hEd : ∀ r : ℝ, HasDerivAt (fun r : ℝ => Real.exp (-(μ * (t - r)))) (Real.exp (-(μ * (t - r))) * μ) r :=
    fun r => by
      have h := (((hasDerivAt_id r).const_sub t).const_mul μ).neg.exp
      refine h.congr_deriv ?_
      simp
  have hSc : ContinuousOn S (Icc 0 T) := by
    have hc : ContinuousOn (fun r => ft r + κ⁻¹ • ∑ k : Fin 3, v k • fx r k + μ • f r) (Icc 0 T) :=
      (hf.continuousOn_deriv.add ((continuousOn_finsetSum _ fun k _ =>
        (continuousOn_pi.mp hf.continuousOn_grad k).const_smul (v k)).const_smul κ⁻¹)).add
        ((c1_continuousOn hf).const_smul μ)
    exact hc.congr fun r hr => (heq r hr).symm
  have key : ∀ r ∈ Icc 0 t, HasDerivWithinAt
      (fun r' : ℝ => Real.exp (-(μ * (t - r'))) • A.shift (((t - r') / κ) • v) (f r'))
      (Real.exp (-(μ * (t - r))) • A.shift (((t - r) / κ) • v) (S r)) (Icc 0 T) r := fun r hr => by
    have h := (hEd r).hasDerivWithinAt.smul (hasDerivWithinAt_flight (κ := κ) t v
      (hf.hasDeriv r (hsub hr)) (hf.hasGrad r (hsub hr)))
    refine h.congr_deriv ?_
    rw [← heq r (hsub hr), map_add _ (ft r + _) (μ • f r), map_smul _ μ]
    module
  have hcont : ContinuousOn (fun r' : ℝ => Real.exp (-(μ * (t - r'))) • A.shift (((t - r') / κ) • v) (f r'))
      (Icc 0 t) := hE.continuousOn.smul (continuousOn_flight t v ((c1_continuousOn hf).mono hsub))
  have hint : IntervalIntegrable (fun r : ℝ => Real.exp (-(μ * (t - r))) • A.shift (((t - r) / κ) • v) (S r))
      volume 0 t := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le h0]
    exact hE.continuousOn.smul (continuousOn_flight t v (hSc.mono hsub))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h0 hcont (fun r hr =>
    (key r (Ioo_subset_Icc_self hr)).hasDerivAt (Icc_mem_nhds hr.1 (hr.2.trans_le htT))) hint
  rw [hFTC]
  simp [A.shift_zero]

end HardSphereFluctuations.Proofs.Background.ApproximateAux
