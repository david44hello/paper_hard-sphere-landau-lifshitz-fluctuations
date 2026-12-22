-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.AdjointSolutionAndVariance_Tools
import Mathlib.Tactic

@[expose] public section

/-!
# Limits in the space of the data

Operators that converge along a square integrable curve with a square integrable bound converge in
`L²` of the time. This gives regular data that converge to given data in every component.
-/

namespace HardSphereFluctuations.Lemma62.FunctionSolutions.FiniteCostDataAux

open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62.SolutionAndVariance

section time

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {μ : Measure ℝ}

/-- Dominated convergence for operators applied to a curve in `L²`. -/
lemma tendsto_compLpL_of_dominated {T : ℕ → E →L[ℝ] F} {u : Lp E 2 μ} {v : Lp F 2 μ} {g : ℝ → ℝ}
    (hg : MemLp g 2 μ) (hb : ∀ᵐ s ∂μ, ∀ n, ‖T n ((u : ℝ → E) s)‖ ≤ g s)
    (hl : ∀ᵐ s ∂μ, Tendsto (fun n => T n ((u : ℝ → E) s)) atTop (𝓝 ((v : ℝ → F) s))) :
    Tendsto (fun n => (T n).compLpL 2 μ u) atTop (𝓝 v) := by
  have h1 : ∀ n, ‖(T n).compLpL 2 μ u - v‖ ^ 2 =
      ∫ s, ‖T n ((u : ℝ → E) s) - (v : ℝ → F) s‖ ^ 2 ∂μ := fun n => by
    rw [norm_sq_Lp_two]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub ((T n).compLpL 2 μ u) v, (T n).coeFn_compLpL u] with s e1 e2
    rw [e1, Pi.sub_apply, e2]
  have h2 : Tendsto (fun n => ‖(T n).compLpL 2 μ u - v‖ ^ 2) atTop (𝓝 0) := by
    simp only [h1]
    rw [show (0 : ℝ) = ∫ _s, (0 : ℝ) ∂μ by simp]
    refine tendsto_integral_of_dominated_convergence (fun s => (g s + ‖(v : ℝ → F) s‖) ^ 2)
      (fun n => ?_) ?_ (fun n => ?_) ?_
    · exact (((T n).comp_memLp' (Lp.memLp u)).sub (Lp.memLp v)).aestronglyMeasurable.norm.pow 2
    · exact (hg.add (Lp.memLp v).norm).integrable_sq
    · filter_upwards [hb] with s hs
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((norm_sub_le _ _).trans (add_le_add (hs n) le_rfl)) 2
    · filter_upwards [hl] with s hs
      simpa using (hs.sub_const ((v : ℝ → F) s)).norm.pow 2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h3 := (Real.continuous_sqrt.tendsto 0).comp h2
  rw [Real.sqrt_zero] at h3
  exact h3.congr fun n => Real.sqrt_sq (norm_nonneg _)

lemma compLpL_compLpL (T : F →L[ℝ] G) (S : E →L[ℝ] F) (u : Lp E 2 μ) :
    T.compLpL 2 μ (S.compLpL 2 μ u) = (T.comp S).compLpL 2 μ u := by
  refine Lp.ext ?_
  filter_upwards [T.coeFn_compLpL (S.compLpL 2 μ u), S.coeFn_compLpL u,
    (T.comp S).coeFn_compLpL u] with s e1 e2 e3
  rw [e1, e2, e3]
  rfl

lemma compLpL_eq_of_ae (T : E →L[ℝ] F) {u : Lp E 2 μ} {v : Lp F 2 μ}
    (h : ∀ᵐ s ∂μ, T ((u : ℝ → E) s) = (v : ℝ → F) s) : T.compLpL 2 μ u = v := by
  refine Lp.ext ?_
  filter_upwards [T.coeFn_compLpL u, h] with s e1 e2
  rw [e1, e2]

lemma compLpL_eq_zero_of_ae (T : E →L[ℝ] F) {u : Lp E 2 μ}
    (h : ∀ᵐ s ∂μ, T ((u : ℝ → E) s) = 0) : T.compLpL 2 μ u = 0 := by
  refine compLpL_eq_of_ae T ?_
  filter_upwards [h, Lp.coeFn_zero F 2 μ] with s e1 e2
  rw [e1, e2, Pi.zero_apply]

end time

section data

variable {E A B C : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
  {μ : Measure ℝ} {κ : ℝ} {TA : E →L[ℝ] A} {TB : E →L[ℝ] B} {TC : E →L[ℝ] C}

lemma tendsto_toLp {Y Z : Type*} [NormedAddCommGroup Y] [NormedAddCommGroup Z] {y : ℕ → Y} {z : ℕ → Z}
    {y₀ : Y} {z₀ : Z} (hy : Tendsto y atTop (𝓝 y₀)) (hz : Tendsto z atTop (𝓝 z₀)) :
    Tendsto (fun n => WithLp.toLp 2 (y n, z n)) atTop (𝓝 (WithLp.toLp 2 (y₀, z₀))) :=
  ((WithLp.prod_continuous_toLp 2 Y Z).tendsto _).comp (hy.prodMk_nhds hz)

/-- The topology of the norm. -/
noncomputable abbrev normTop (D : Type*) [inst : NormedAddCommGroup D] : TopologicalSpace D :=
  inst.toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

/-- Convergence of four components, for the topology of the norm of the nested product. -/
lemma tendsto_toLp4 {Y₁ Y₂ Y₃ Y₄ : Type*} [NormedAddCommGroup Y₁] [NormedAddCommGroup Y₂]
    [NormedAddCommGroup Y₃] [NormedAddCommGroup Y₄] {y₁ : ℕ → Y₁} {y₂ : ℕ → Y₂} {y₃ : ℕ → Y₃}
    {y₄ : ℕ → Y₄} {z₁ : Y₁} {z₂ : Y₂} {z₃ : Y₃} {z₄ : Y₄} (h1 : Tendsto y₁ atTop (𝓝 z₁))
    (h2 : Tendsto y₂ atTop (𝓝 z₂)) (h3 : Tendsto y₃ atTop (𝓝 z₃)) (h4 : Tendsto y₄ atTop (𝓝 z₄)) :
    Tendsto (fun n => WithLp.toLp 2 (y₁ n, WithLp.toLp 2 (y₂ n, WithLp.toLp 2 (y₃ n, y₄ n)))) atTop
      (@nhds _ (@normTop _ (WithLp.instProdNormedAddCommGroup 2 _ _))
        (WithLp.toLp 2 (z₁, WithLp.toLp 2 (z₂, WithLp.toLp 2 (z₃, z₄))))) :=
  tendsto_toLp h1 (tendsto_toLp h2 (tendsto_toLp h3 h4))

/-- A source component along the approximating sources `S r_P + κ⁻¹ χₙ r_M`. -/
lemma tendsto_component {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F)
    (S : A →L[ℝ] E) (χ : ℕ → B →L[ℝ] E) {rP : Lp A 2 μ} {rM : Lp B 2 μ} {a b : Lp F 2 μ} {g : ℝ → ℝ}
    (hS : ∀ᵐ s ∂μ, T (S ((rP : ℝ → A) s)) = (a : ℝ → F) s) (hg : MemLp g 2 μ)
    (hb : ∀ᵐ s ∂μ, ∀ n, ‖T (χ n ((rM : ℝ → B) s))‖ ≤ g s)
    (hl : ∀ᵐ s ∂μ, Tendsto (fun n => T (χ n ((rM : ℝ → B) s))) atTop (𝓝 ((b : ℝ → F) s))) :
    Tendsto (fun n => T.compLpL 2 μ (S.compLpL 2 μ rP + κ⁻¹ • (χ n).compLpL 2 μ rM)) atTop
      (𝓝 (a + κ⁻¹ • b)) := by
  have h1 : ∀ n, T.compLpL 2 μ (S.compLpL 2 μ rP + κ⁻¹ • (χ n).compLpL 2 μ rM) =
      a + κ⁻¹ • (T.comp (χ n)).compLpL 2 μ rM := fun n => by
    rw [(T.compLpL 2 μ).map_add, (T.compLpL 2 μ).map_smul, compLpL_compLpL, compLpL_compLpL,
      compLpL_eq_of_ae (T.comp S) (v := a) hS]
  simp only [h1]
  exact ((tendsto_compLpL_of_dominated (T := fun n => T.comp (χ n)) hg hb hl).const_smul
    κ⁻¹).const_add a

/-- The source `(r_P, r_M, r_V)` is the limit, in every component, of regular sources `Rₙ`. -/
def HasApprox (μ : Measure ℝ) (κ : ℝ) (TA : E →L[ℝ] A) (TB : E →L[ℝ] B) (TC : E →L[ℝ] C)
    (rP : Lp A 2 μ) (rM : Lp B 2 μ) (rV : Lp C 2 μ) : Prop :=
  ∃ R : ℕ → Lp E 2 μ,
    Tendsto (fun n => TA.compLpL 2 μ (R n)) atTop (𝓝 rP) ∧
    Tendsto (fun n => κ • TB.compLpL 2 μ (R n)) atTop (𝓝 rM) ∧
    Tendsto (fun n => κ • TC.compLpL 2 μ (R n)) atTop (𝓝 rV)

/-- A source with a part that `S` lifts, and a part that the operators `χₙ` approximate in both slots,
is a limit of regular sources in every component. -/
lemma hasApprox_of_ae (hκ : κ ≠ 0) (S : A →L[ℝ] E) (χ : ℕ → B →L[ℝ] E)
    {rP : Lp A 2 μ} {rM : Lp B 2 μ} {rV : Lp C 2 μ} {K : ℝ}
    (hS : ∀ᵐ s ∂μ, TA (S ((rP : ℝ → A) s)) = (rP : ℝ → A) s ∧ TB (S ((rP : ℝ → A) s)) = 0 ∧
      TC (S ((rP : ℝ → A) s)) = 0)
    (hb : ∀ᵐ s ∂μ, ∀ n, ‖TA (χ n ((rM : ℝ → B) s))‖ ≤ K * ‖(rM : ℝ → B) s‖ + ‖(rV : ℝ → C) s‖ ∧
      ‖TB (χ n ((rM : ℝ → B) s))‖ ≤ K * ‖(rM : ℝ → B) s‖ + ‖(rV : ℝ → C) s‖ ∧
      ‖TC (χ n ((rM : ℝ → B) s))‖ ≤ K * ‖(rM : ℝ → B) s‖ + ‖(rV : ℝ → C) s‖)
    (hl : ∀ᵐ s ∂μ, Tendsto (fun n => TA (χ n ((rM : ℝ → B) s))) atTop (𝓝 0) ∧
      Tendsto (fun n => TB (χ n ((rM : ℝ → B) s))) atTop (𝓝 ((rM : ℝ → B) s)) ∧
      Tendsto (fun n => TC (χ n ((rM : ℝ → B) s))) atTop (𝓝 ((rV : ℝ → C) s))) :
    HasApprox μ κ TA TB TC rP rM rV := by
  have hg : MemLp (fun s => K * ‖(rM : ℝ → B) s‖ + ‖(rV : ℝ → C) s‖) 2 μ :=
    ((Lp.memLp rM).norm.const_mul K).add (Lp.memLp rV).norm
  have tA := tendsto_component (κ := κ) TA S χ (a := rP) (b := 0)
    (hS.mono fun s hs => hs.1) hg (hb.mono fun s hs n => (hs n).1) (by
    filter_upwards [hl, Lp.coeFn_zero A 2 μ] with s e1 e2
    rw [e2, Pi.zero_apply]
    exact e1.1)
  have tB := tendsto_component (κ := κ) TB S χ (a := 0) (b := rM) (by
    filter_upwards [hS, Lp.coeFn_zero B 2 μ] with s e1 e2
    rw [e1.2.1, e2, Pi.zero_apply])
    hg (hb.mono fun s hs n => (hs n).2.1) (hl.mono fun s hs => hs.2.1)
  have tC := tendsto_component (κ := κ) TC S χ (a := 0) (b := rV) (by
    filter_upwards [hS, Lp.coeFn_zero C 2 μ] with s e1 e2
    rw [e1.2.2, e2, Pi.zero_apply])
    hg (hb.mono fun s hs n => (hs n).2.2) (hl.mono fun s hs => hs.2.2)
  rw [smul_zero, add_zero] at tA
  have tB' := tB.const_smul κ
  have tC' := tC.const_smul κ
  rw [zero_add, smul_inv_smul₀ hκ] at tB' tC'
  exact ⟨_, tA, tB', tC'⟩

end data

end HardSphereFluctuations.Lemma62.FunctionSolutions.FiniteCostDataAux
