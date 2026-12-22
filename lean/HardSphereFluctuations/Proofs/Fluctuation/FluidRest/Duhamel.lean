-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Fluctuation.FluidRest.Heat
public import HardSphereFluctuations.Proofs.Background.FluidFields
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# The Duhamel formula in `H^n(ℝ³)`

A curve in `H^{n+2}` with `V' = -(c Δ V + G)` satisfies `V(s) = S_{t-s} V(t) + ∫_s^t S_{r-s} G(r) dr` in `H^n`, where `S`
is the heat flow.
-/

namespace HardSphereFluctuations.Proofs.Fluctuation.FluidRestAux

open scoped BigOperators ENNReal Topology
open MeasureTheory Filter Set
open HardSphereFluctuations.Proofs.Background HardSphereFluctuations.Proofs.Background.SobolevAlgebraAux

/-! ### The Duhamel formula -/

/-- The product rule for a strongly continuous family of operators. -/
lemma hasDerivAt_flow {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {S : ℝ → X →L[ℝ] X}
    (hS : Continuous fun q : ℝ × X => S q.1 q.2) {y : ℝ → X} {y' z : X} {s r : ℝ} (hy : HasDerivAt y y' r)
    (hz : HasDerivAt (fun ρ => S (ρ - s) (y r)) z r) :
    HasDerivAt (fun ρ => S (ρ - s) (y ρ)) (S (r - s) y' + z) r := by
  rw [hasDerivAt_iff_tendsto_slope] at hy hz ⊢
  have hρ : Tendsto (fun ρ : ℝ => ρ - s) (𝓝[≠] r) (𝓝 (r - s)) :=
    ((continuous_sub_right s).tendsto r).mono_left nhdsWithin_le_nhds
  have h3 : Tendsto (fun ρ => S (ρ - s) (slope y r ρ)) (𝓝[≠] r) (𝓝 (S (r - s) y')) :=
    (hS.tendsto (r - s, y')).comp (hρ.prodMk_nhds hy)
  refine (h3.add hz).congr fun ρ => ?_
  rw [slope_def_module, slope_def_module, slope_def_module, map_smul, ← smul_add, map_sub]
  congr 1
  abel

/-- The Duhamel formula for a strongly continuous family of operators. -/
lemma flow_duhamel {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {S : ℝ → X →L[ℝ] X}
    (hS : Continuous fun q : ℝ × X => S q.1 q.2) (hS0 : ∀ y, S 0 y = y) {s t : ℝ} (hst : s ≤ t)
    {y y' z G : ℝ → X} (hyc : ContinuousOn y (Icc s t)) (hG : ContinuousOn G (Icc s t))
    (hy : ∀ r ∈ Ioo s t, HasDerivAt y (y' r) r)
    (hz : ∀ r ∈ Ioo s t, HasDerivAt (fun ρ => S (ρ - s) (y r)) (S (r - s) (z r)) r)
    (heq : ∀ r ∈ Ioo s t, y' r + z r = -G r) :
    y s = S (t - s) (y t) + ∫ r in s..t, S (r - s) (G r) := by
  have hsub : ContinuousOn (fun r : ℝ => r - s) (Icc s t) := (continuous_sub_right s).continuousOn
  have hc1 : ContinuousOn (fun r => S (r - s) (y r)) (Icc s t) := hS.comp_continuousOn (hsub.prodMk hyc)
  have hc2 : ContinuousOn (fun r => S (r - s) (G r)) (Icc s t) := hS.comp_continuousOn (hsub.prodMk hG)
  have hd : ∀ r ∈ Ioo s t, HasDerivAt (fun r => S (r - s) (y r)) (-S (r - s) (G r)) r := fun r hr => by
    have h := hasDerivAt_flow hS (hy r hr) (hz r hr)
    rwa [← map_add, heq r hr, map_neg] at h
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst hc1 hd (hc2.neg.intervalIntegrable_of_Icc hst)
  rw [intervalIntegral.integral_neg, sub_self, hS0] at h
  rw [neg_eq_iff_eq_neg.mp h]
  abel

/-! ### Curves of functions that satisfy the equation at every point -/

lemma grad_eval {n : ℕ} (hn : 2 ≤ n) (f : Hs (n + 1)) (x : Vec3) (j : Fin 3) :
    gradScalar3D f.eval x j = (derivL n j f).eval x :=
  FluidFieldsAux.gradScalar3D_eq (c := fun i => (derivL n i f).eval x) (hasFDerivAt_eval hn f x) j

lemma lap_eval {n : ℕ} (hn : 2 ≤ n) (f : Hs (n + 1 + 1)) (x : Vec3) :
    laplacian3D f.eval x = (lapL n f).eval x := by
  have h1 : ∀ j : Fin 3, (fun z => gradScalar3D f.eval z j) = (derivL (n + 1) j f).eval := fun j =>
    funext fun z => grad_eval (by omega) f z j
  have h2 : ∀ j : Fin 3, fderiv ℝ (fun z => gradScalar3D f.eval z j) x (Pi.single j (1 : ℝ)) =
      (derivL n j (derivL (n + 1) j f)).eval x := fun j => by
    rw [h1 j]
    exact grad_eval hn (derivL (n + 1) j f) x j
  rw [laplacian3D, Finset.sum_congr rfl fun j _ => h2 j, lapL_apply, eval_add hn, eval_add hn, Fin.sum_univ_three]

theorem curve_duhamel {c : ℝ} (hc : 0 ≤ c) {n : ℕ} (hn : 2 ≤ n) {t : ℝ} {f : ℝ → Vec3 → ℝ}
    {V : ℝ → Hs (n + 1 + 1)} (hV : ContDiffOn ℝ 1 V (Icc 0 t))
    (hVf : ∀ r ∈ Icc 0 t, ∀ x : Vec3, (V r).eval x = f r x) {G : ℝ → Hs n} (hG : ContinuousOn G (Icc 0 t))
    (hpde : ∀ r ∈ Icc 0 t, ∀ x : Vec3,
      HasDerivWithinAt (fun r => f r x) (-(c * laplacian3D (f r) x + (G r).eval x)) (Icc 0 t) r)
    {s : ℝ} (hs : s ∈ Icc 0 t) :
    inclTwo n (V s) = heatS hc n (t - s) (inclTwo n (V t)) + ∫ r in s..t, heatS hc n (r - s) (G r) := by
  rcases hs.2.eq_or_lt with rfl | hst
  · rw [sub_self, heatS_zero, intervalIntegral.integral_same, add_zero]
  have h0t : 0 < t := hs.1.trans_lt hst
  obtain ⟨V', hV', -⟩ := FluidFieldsAux.exists_deriv_curve h0t hV
  have hsub : Icc s t ⊆ Icc 0 t := Icc_subset_Icc_left hs.1
  have hIoo : ∀ r ∈ Ioo s t, r ∈ Icc 0 t ∧ Icc 0 t ∈ 𝓝 r := fun r hr =>
    ⟨⟨hs.1.trans hr.1.le, hr.2.le⟩, Icc_mem_nhds (hs.1.trans_lt hr.1) hr.2⟩
  refine flow_duhamel (S := heatS hc n) (y := fun r => inclTwo n (V r)) (y' := fun r => inclTwo n (V' r))
    (z := fun r => c • lapL n (V r)) (continuous_heatS hc) (heatS_zero hc) hst.le
    ((inclTwo n).continuous.comp_continuousOn (hV.continuousOn.mono hsub)) (hG.mono hsub)
    (fun r hr => (inclTwo n).hasFDerivAt.comp_hasDerivAt r ((hV' r (hIoo r hr).1).hasDerivAt (hIoo r hr).2))
    (fun r hr => (hasDerivAt_heatS hc (V r) (sub_pos.mpr hr.1)).comp_sub_const r s) (fun r hr => ?_)
  have hr' := (hIoo r hr).1
  rw [← eq_sub_iff_add_eq, ← neg_add']
  refine eval_inj hn fun x => ?_
  have h1 : HasDerivWithinAt (fun r => f r x) ((inclTwo n (V' r)).eval x) (Icc 0 t) r := by
    have h2 := ((evalL hn x).comp (inclTwo n)).hasFDerivAt.comp_hasDerivWithinAt r (hV' r hr')
    refine h2.congr (fun ρ hρ => ?_) ?_
    · exact ((eval_inclTwo (V ρ) x).trans (hVf ρ hρ x)).symm
    · exact ((eval_inclTwo (V r) x).trans (hVf r hr' x)).symm
  have h3 := (uniqueDiffOn_Icc h0t r hr').eq_deriv _ h1 (hpde r hr' x)
  have h4 : f r = (V r).eval := funext fun y => (hVf r hr' y).symm
  rw [h3, h4, lap_eval hn, ← evalL_apply hn x (-_), map_neg, map_add, map_smul, smul_eq_mul, add_comm]
  rfl

end HardSphereFluctuations.Proofs.Fluctuation.FluidRestAux
