-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Cutoff.Perturbation
public import HardSphereFluctuations.Proofs.Cutoff.Residual
public import HardSphereFluctuations.Proofs.Cutoff.Dilation
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The solution with a spatial cutoff, from the pieces
-/

namespace HardSphereFluctuations.Proofs.Cutoff

open scoped BigOperators
open MeasureTheory Set Filter

/-- A property that holds with every `ε > 0` from some `R` on holds along one null sequence of errors. -/
lemma exists_modulus {P : ℝ → ℝ → Prop} (hmono : ∀ R ε ε', ε ≤ ε' → P R ε → P R ε')
    (h : ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R → P R ε) :
    ∃ (e : ℝ → ℝ) (R₀ : ℝ), Tendsto e atTop (nhds 0) ∧ ∀ R : ℝ, R₀ ≤ R → 0 < e R ∧ P R (e R) := by
  set s : ℝ → Set ℝ := fun R => {ε | 0 < ε ∧ P R ε} with hs
  have hbdd : ∀ R, BddBelow (s R) := fun R => ⟨0, fun ε hε => hε.1.le⟩
  have h0 : ∀ R, 0 ≤ sInf (s R) := fun R => Real.sInf_nonneg fun ε hε => hε.1.le
  obtain ⟨R₁, hR₁⟩ := h 1 one_pos
  refine ⟨fun R => sInf (s R) + R⁻¹, max R₁ 1, ?_, fun R hR => ?_⟩
  · have h1 : Tendsto (fun R => sInf (s R)) atTop (nhds 0) := by
      refine Metric.tendsto_atTop.mpr fun ε hε => ?_
      obtain ⟨R₂, hR₂⟩ := h (ε / 2) (by positivity)
      refine ⟨R₂, fun R hR => ?_⟩
      have h2 := csInf_le (hbdd R) (show ε / 2 ∈ s R from ⟨by positivity, hR₂ R hR⟩)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (h0 R)]
      linarith
    simpa using h1.add tendsto_inv_atTop_zero
  · have hRpos : 0 < R⁻¹ := inv_pos.mpr (one_pos.trans_le ((le_max_right _ _).trans hR))
    refine ⟨by linarith [h0 R], ?_⟩
    obtain ⟨ε, hε, hεlt⟩ := (csInf_lt_iff (hbdd R) ⟨1, one_pos, hR₁ R ((le_max_left _ _).trans hR)⟩).mp
      (show sInf (s R) < sInf (s R) + R⁻¹ by linarith)
    exact hmono R ε _ hεlt.le hε.2

/-- `H + h` is a classical solution when `H` solves the equation up to `S` and `h` solves the equation of the
difference. -/
lemma classical_of_perturbation {κ T A B : ℝ} {H S h Ht : Field} {dH dh : Fin 3 → Field}
    (hH : IsSpaceC1 T H dH) (hh : IsSpaceC1 T h dh) (hHt : JointCont T Ht) (hsrc : JointCont T (src κ H S h))
    (hbH : ∀ t ∈ Icc 0 T, ∀ x v : Vec3, |H t x v| ≤ A * gauss (1 / 4) v)
    (hbh : ∀ t ∈ Icc 0 T, ∀ x v : Vec3, |h t x v| ≤ B * gauss (1 / 10) v)
    (heqH : ∀ t ∈ Icc 0 T, ∀ x v : Vec3, HasDerivWithinAt (fun r => H r x v) (Ht t x v) (Icc 0 T) t ∧
      Ht t x v + κ⁻¹ * dot3 v (fun i => dH i t x v) =
        (κ ^ 2)⁻¹ * collisionIntegral (H t x) v - S t x v)
    (heqh : ∀ t ∈ Icc 0 T, ∀ x v : Vec3, HasDerivWithinAt (fun r => h r x v)
      (src κ H S h t x v - κ⁻¹ * dot3 v (fun i => dh i t x v)) (Icc 0 T) t) :
    IsClassicalBoltzmannSolution κ T (fun t x v => H t x v + h t x v) := by
  have hgH : ∀ t ∈ Icc 0 T, ∀ x, IsGauss (H t x) := fun t ht x =>
    IsGauss.of_le (by norm_num) (hH.cont.continuous_velocity ht x) (hbH t ht x)
  have hgh : ∀ t ∈ Icc 0 T, ∀ x, IsGauss (h t x) := fun t ht x =>
    ⟨hh.cont.continuous_velocity ht x, B, hbh t ht x⟩
  have hdot : ContinuousOn (fun q : ℝ × Vec3 × Vec3 => dot3 q.2.2 (fun i => dh i q.1 q.2.1 q.2.2))
      (Icc 0 T ×ˢ univ) := by
    refine continuousOn_finsetSum _ fun i _ => ContinuousOn.mul ?_ (hh.cont_grad i)
    exact (show Continuous (fun q : ℝ × Vec3 × Vec3 => q.2.2 i) by fun_prop).continuousOn
  refine ⟨hH.cont.add hh.cont, fun t ht x v => ?_,
    fun t x v => Ht t x v + (src κ H S h t x v - κ⁻¹ * dot3 v (fun i => dh i t x v)),
    fun t x v i => dH i t x v + dh i t x v, ?_, ?_, fun t ht x v => ⟨?_, ?_, ?_⟩⟩
  · exact ((hgH t ht x).add (hgh t ht x)).integrable ((hgH t ht x).add (hgh t ht x)) v
  · exact ContinuousOn.add hHt (ContinuousOn.sub hsrc (continuousOn_const.mul hdot))
  · exact continuousOn_pi.mpr fun i => (hH.cont_grad i).add (hh.cont_grad i)
  · exact (heqH t ht x v).1.add (heqh t ht x v)
  · refine ((hH.hasGrad t ht x v).add (hh.hasGrad t ht x v)).congr_fderiv ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (add_smul _ _ _).symm
  · have h1 := (heqH t ht x v).2
    have h2 := collisionIntegral_add (hgH t ht x) (hgh t ht x) v
    have h3 : dot3 v (fun i => dH i t x v + dh i t x v) =
        dot3 v (fun i => dH i t x v) + dot3 v (fun i => dh i t x v) := by
      simp only [dot3, mul_add, Finset.sum_add_distrib]
    rw [h3, h2]
    unfold src
    linear_combination h1

/-- The solution of (4.1) with the datum `ρ_R F(0)`: it exists on `[0, T]` for all large `R`, it is nonnegative with a
Gaussian bound independent of `R`, and it is close to `ρ_R F`. The exponent is `γ = 1/10`. -/
theorem cutoff_background_proof {κ T A : ℝ} (hκ : 0 < κ) (hT : 0 < T) {F : ℝ → Vec3 → Vec3 → ℝ}
    (hF : IsDecayingBackground κ T A F) {ρ : Vec3 → ℝ} (hρ : IsCutoffProfile ρ) :
    ∃ (γ C R₀ : ℝ) (FR : ℝ → ℝ → Vec3 → Vec3 → ℝ), 0 < γ ∧ 0 < R₀ ∧
      (∀ R : ℝ, R₀ ≤ R → IsClassicalBoltzmannSolution κ T (FR R) ∧
        (∀ t ∈ Icc 0 T, ∀ x v : Vec3, 0 ≤ FR R t x v) ∧
        (∀ x v : Vec3, FR R 0 x v = cutoffAt ρ R x * F 0 x v) ∧
        ∀ t ∈ Icc 0 T, ∀ x v : Vec3, |FR R t x v| ≤ C * Real.exp (-(γ * normSq3 v))) ∧
      ∀ ε : ℝ, 0 < ε → ∃ R₁ : ℝ, R₀ ≤ R₁ ∧ ∀ R : ℝ, R₁ ≤ R → ∀ t ∈ Icc 0 T, ∀ x v : Vec3,
        Real.exp (γ * normSq3 v) * |FR R t x v - cutoffAt ρ R x * F t x v| ≤ ε := by
  obtain ⟨A₁, hA₁, hcut⟩ := cutoff_spaceC1 hF hρ
  obtain ⟨D, hD, hres⟩ := residual_small hF hρ
  obtain ⟨r₀, C₁, hr₀, hC₁, hpert⟩ := exists_perturbation hκ hT hA₁
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  -- one null family of errors
  obtain ⟨e, R₁, he, hR₁⟩ := exists_modulus
    (P := fun R ε => ∃ dS : Fin 3 → Field, IsSpaceC1 T (cutResidual κ (cutoffAt ρ R) F) dS ∧
      ∀ t ∈ Icc 0 T, ∀ x v : Vec3,
        |cutResidual κ (cutoffAt ρ R) F t x v| ≤ ε * (weightM v * gauss (1 / 5) v) ∧
        ∀ i, |dS i t x v| ≤ D * (weightM v * gauss (1 / 5) v))
    (fun R ε ε' hle ⟨dS, h1, h2⟩ => ⟨dS, h1, fun t ht x v => ⟨(h2 t ht x v).1.trans
      (mul_le_mul_of_nonneg_right hle (mul_pos (weightM_pos v) (gauss_pos _ v)).le), (h2 t ht x v).2⟩⟩)
    fun ε hε => (hres ε hε).imp fun R₀ h => h.2
  obtain ⟨R₂, hR₂⟩ := eventually_atTop.mp (he.eventually (gt_mem_nhds hr₀))
  set R₀ : ℝ := max (max R₁ R₂) 1 with hR₀
  have hsol : ∀ R : ℝ, R₀ ≤ R → ∃ f : Field, IsClassicalBoltzmannSolution κ T f ∧
      (∀ x v : Vec3, f 0 x v = cutoffAt ρ R x * F 0 x v) ∧
      ∀ t ∈ Icc 0 T, ∀ x v : Vec3,
        |f t x v - cutoffAt ρ R x * F t x v| ≤ C₁ * e R * gauss (1 / 10) v := fun R hR => by
    have hR1 : 1 ≤ R := (le_max_right _ _).trans hR
    have hRR₁ : R₁ ≤ R := ((le_max_left _ _).trans (le_max_left _ _)).trans hR
    have hRR₂ : R₂ ≤ R := ((le_max_right _ _).trans (le_max_left _ _)).trans hR
    obtain ⟨hepos, dS, hdS, hSb⟩ := hR₁ R hRR₁
    obtain ⟨hHC1, hHb⟩ := hcut R hR1
    obtain ⟨Ht, hHt, heqH⟩ := cutoff_equation hF hρ R
    obtain ⟨h, dh, hh, hsrc, hinit, hbh, heqh⟩ := hpert (e R) D hepos (hR₂ R hRR₂).le hD _ _ _ _ hHC1 hdS hHb hSb
    refine ⟨fun t x v => cutoffAt ρ R x * F t x v + h t x v,
      classical_of_perturbation hHC1 hh hHt hsrc (fun t ht x v => (hHb t ht x v).1) hbh heqH heqh,
      fun x v => by simp only [hinit, add_zero], fun t ht x v => ?_⟩
    rw [add_sub_cancel_left]
    exact hbh t ht x v
  choose! FR hFR using hsol
  have hbound : ∀ R : ℝ, R₀ ≤ R → ∀ t ∈ Icc 0 T, ∀ x v : Vec3,
      |FR R t x v| ≤ (A₁ + C₁ * r₀) * Real.exp (-(1 / 10 * normSq3 v)) := fun R hR t ht x v => by
    have hR1 : 1 ≤ R := (le_max_right _ _).trans hR
    have hRR₂ : R₂ ≤ R := ((le_max_right _ _).trans (le_max_left _ _)).trans hR
    have h1 := (hFR R hR).2.2 t ht x v
    have h2 := ((hcut R hR1).2 t ht x v).1.trans (mul_le_mul_of_nonneg_left
      (gauss_anti (show (1 : ℝ) / 10 ≤ 1 / 4 by norm_num) v) hA₁)
    have h3 : C₁ * e R * gauss (1 / 10) v ≤ C₁ * r₀ * gauss (1 / 10) v :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hR₂ R hRR₂).le hC₁) (gauss_pos _ _).le
    have h4 : |FR R t x v| ≤ |FR R t x v - cutoffAt ρ R x * F t x v| + |cutoffAt ρ R x * F t x v| := by
      simpa using abs_add_le (FR R t x v - cutoffAt ρ R x * F t x v) (cutoffAt ρ R x * F t x v)
    change _ ≤ (A₁ + C₁ * r₀) * gauss (1 / 10) v
    linarith
  refine ⟨1 / 10, A₁ + C₁ * r₀, R₀, FR, by norm_num, one_pos.trans_le (le_max_right _ _), fun R hR =>
    ⟨(hFR R hR).1, ?_, (hFR R hR).2.1, hbound R hR⟩, fun ε hε => ?_⟩
  · refine classical_nonneg_of_gaussian hκ hT (by norm_num) (hFR R hR).1 (hbound R hR) fun x v => ?_
    rw [(hFR R hR).2.1]
    exact mul_nonneg (hρ.nonneg _) (hF.nonneg 0 h0T x v)
  · have hlim : Tendsto (fun R => C₁ * e R) atTop (nhds 0) := by simpa using he.const_mul C₁
    obtain ⟨R₃, hR₃⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hε))
    refine ⟨max R₀ R₃, le_max_left _ _, fun R hR t ht x v => ?_⟩
    have h1 := (hFR R ((le_max_left _ _).trans hR)).2.2 t ht x v
    have h2 := (hR₃ R ((le_max_right _ _).trans hR)).le
    have h3 : Real.exp (1 / 10 * normSq3 v) * gauss (1 / 10) v = 1 := by
      unfold gauss
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc Real.exp (1 / 10 * normSq3 v) * |FR R t x v - cutoffAt ρ R x * F t x v|
        ≤ Real.exp (1 / 10 * normSq3 v) * (C₁ * e R * gauss (1 / 10) v) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = C₁ * e R * (Real.exp (1 / 10 * normSq3 v) * gauss (1 / 10) v) := by ring
      _ ≤ ε := by rw [h3, mul_one]; exact h2

end HardSphereFluctuations.Proofs.Cutoff
