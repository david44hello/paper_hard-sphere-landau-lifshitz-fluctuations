-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.WeakToForm.Extension

@[expose] public section

/-!
# The source as one curve in the dual of `V_M^1`

The two components `P R` and `κ Q R` of the data combine to the class of `R`.
-/

namespace HardSphereFluctuations.Lemma62.FunctionSolutions.WeakToFormAux

open scoped BigOperators ENNReal
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Spaces
open HardSphereFluctuations.Lemma62.Operators HardSphereFluctuations.Lemma62.EnergySpaces
open HardSphereFluctuations.Lemma62.QProjection HardSphereFluctuations.Lemma62.CompletedTools
open HardSphereFluctuations.Lemma62.SolutionAndVariance

theorem memLp_add_smul {E D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D]
    [NormedSpace ℝ D] (T : E →L[ℝ] D) {μ : Measure ℝ} {x : ℝ → E} {y : ℝ → D} (hx : MemLp x 2 μ)
    (hy : MemLp y 2 μ) (c : ℝ) : MemLp (fun r => T (x r) + c • y r) 2 μ :=
  (T.comp_memLp' hx).add (hy.const_smul c)

theorem pair_add_smul {E D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D]
    [NormedSpace ℝ D] (T : D →L[ℝ] E →L[ℝ] ℝ) (x y : D) (c : ℝ) (w : E) :
    T (x + c • y) w = T x w + c * T y w := by
  rw [map_add, map_smul]
  rfl

/-- The source as one curve in the dual of `V_M^1`. -/
noncomputable def srcS {κ t δ : ℝ} (d : AdjointDataSpace κ t δ) (r : ℝ) : VMDual1 :=
  toDual1 ((dataPR d : ℝ → HM1) r) + κ⁻¹ • (dataQM d : ℝ → VMDual1) r

theorem srcS_memLp {κ t δ : ℝ} (d : AdjointDataSpace κ t δ) : MemLp (srcS d) 2 (timeVol t) :=
  memLp_add_smul (E := HM1) (D := VMDual1) toDual1 (Lp.memLp (dataPR d)) (Lp.memLp (dataQM d)) κ⁻¹

theorem c0_add_smul_ae {W : Vec3 → ℝ} (hW : Continuous W) (hpos : ∀ v, 0 < W v) (c : ℝ)
    (u w : HW1 W hW) : (c0 hW (u + c • w) : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p =>
      (c0 hW u : Vec3 × Vec3 → ℝ) p + c * (c0 hW w : Vec3 × Vec3 → ℝ) p := by
  rw [(c0 hW).map_add, (c0 hW).map_smul]
  filter_upwards [ae_of_phW hW hpos (Lp.coeFn_add (c0 hW u) (c • c0 hW w)),
    ae_of_phW hW hpos (Lp.coeFn_smul c (c0 hW w))] with p h1 h2
  rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul]

/-- A class with the parts `P R` and `κ Q R` is the class of `R`. -/
theorem source_rep {κ : ℝ} (hκ : 0 < κ) (a : HM1) (b : VMDual1) {R : Vec3 → Vec3 → ℝ}
    (ha : (c0 continuous_unitMaxwellian a : Vec3 × Vec3 → ℝ) =ᵐ[phM]
      fun p => projInvariantsXV R p.1 p.2)
    (hb : (c0 continuous_unitMaxwellian_div_freq b : Vec3 × Vec3 → ℝ) =ᵐ[phM]
      fun p => κ * projOrthXV R p.1 p.2) :
    (c0 continuous_unitMaxwellian_div_freq (toDual1 a + κ⁻¹ • b) : Vec3 × Vec3 → ℝ) =ᵐ[phM]
      Function.uncurry R := by
  filter_upwards [c0_add_smul_ae continuous_unitMaxwellian_div_freq divM_pos κ⁻¹ (toDual1 a) b,
    toDual1_c0 a, ha, hb] with p h1 h2 h3 h4
  rw [h1, h2, h3, h4, ← mul_assoc, inv_mul_cancel₀ hκ.ne', one_mul]
  exact add_sub_cancel _ _

/-- The source curve is the class of the function `R`. -/
theorem srcS_rep {κ t δ : ℝ} (hκ : 0 < κ) {d : AdjointDataSpace κ t δ} {f : Vec3 → Vec3 → ℝ}
    {R : ℝ → Vec3 → Vec3 → ℝ} (hd : RepresentsData f R d) : ∀ᵐ τ ∂(timeVol t),
      (c0 continuous_unitMaxwellian_div_freq (srcS d τ) : Vec3 × Vec3 → ℝ) =ᵐ[phM]
        Function.uncurry (R (t - τ)) := by
  filter_upwards [hd.sourceP, hd.sourceM] with τ e1 e2
  exact source_rep hκ _ _ e1 e2

theorem dualPairVM1_unshift (c : ℝ) (ξ : VMDual1) (w : VM1) :
    dualPairVM1 (sh1L continuous_unitMaxwellian_div_freq c ξ) w =
      dualPairVM1 ξ (sh1L continuous_freq_mul_unitMaxwellian (-c) w) := by
  have h1 := dualPairVM1_sh c ξ (sh1L continuous_freq_mul_unitMaxwellian (-c) w)
  have h2 := sh1L_cancel_neg continuous_freq_mul_unitMaxwellian c w
  exact (congrArg (dualPairVM1 (sh1L continuous_unitMaxwellian_div_freq c ξ)) h2.symm).trans h1

theorem dualPairVM1_add_smul (x y : VMDual1) (c : ℝ) (w : VM1) :
    dualPairVM1 (x + c • y) w = dualPairVM1 x w + c * dualPairVM1 y w :=
  pair_add_smul (E := VM1) (D := VMDual1) dualPairVM1 x y c w

theorem source_pair (κ c : ℝ) (a : HM1) (b : VMDual1) (w : VM1) :
    dualPairVM1 (sh1L continuous_unitMaxwellian_div_freq c (toDual1 a + κ⁻¹ • b)) w =
      inner ℝ a (sh1L continuous_unitMaxwellian (-c) (ι_M w)) +
        κ⁻¹ * dualPairVM1 b (sh1L continuous_freq_mul_unitMaxwellian (-c) w) := by
  have h2 := dualPairVM1_add_smul (toDual1 a) b κ⁻¹
    (sh1L continuous_freq_mul_unitMaxwellian (-c) w)
  have h3 := (toDual1_pair a (sh1L continuous_freq_mul_unitMaxwellian (-c) w)).trans
    (congrArg (inner ℝ a) (ι_M_sh (-c) w))
  exact (dualPairVM1_unshift c _ w).trans (h2.trans (congrArg₂ (· + ·) h3 rfl))

theorem srcS_pair {κ t δ : ℝ} (d : AdjointDataSpace κ t δ) (r c : ℝ) (w : VM1) :
    dualPairVM1 (sh1L continuous_unitMaxwellian_div_freq c (srcS d r)) w =
      inner ℝ ((dataPR d : ℝ → HM1) r) (sh1L continuous_unitMaxwellian (-c) (ι_M w)) +
        κ⁻¹ * dualPairVM1 ((dataQM d : ℝ → VMDual1) r)
          (sh1L continuous_freq_mul_unitMaxwellian (-c) w) := source_pair κ c _ _ w

end HardSphereFluctuations.Lemma62.FunctionSolutions.WeakToFormAux
