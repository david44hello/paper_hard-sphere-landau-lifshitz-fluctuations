-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.WeakGradient
public import HardSphereFluctuations.Lemma62.AdjointSolutionAndVariance
import HardSphereFluctuations.Lemma62.H2_Basic
import HardSphereFluctuations.Lemma62.H2_Proj
import Mathlib.Tactic

@[expose] public section

/-!
# The projection and the velocity cut-off between different weights

`PR` is the fibrewise projection `P` as a bounded operator from `HW W₁` to `HW W₂`, and `P1R` is its lift
to `HW1`. The case `W₁ = M / λ`, `W₂ = M` bounds `P` from `(V_M')^1` to `H_M^1`. `cutL` and `cut1L` are the
multiplication by `cut n` between two weights.
-/

namespace HardSphereFluctuations.Lemma62.FunctionSolutions.FiniteCostDataAux

open scoped BigOperators ENNReal
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Spaces
open HardSphereFluctuations.Lemma62.Operators HardSphereFluctuations.Lemma62.EnergySpaces
open HardSphereFluctuations.Lemma62.SolutionAndVariance

/-! ### The projection between two weights -/

/-- Weights for which the projection `P` is bounded from `HW W₁` to `HW W₂`. -/
def ProjW (W₁ W₂ : Vec3 → ℝ) : Prop :=
  ∀ i : Fin 5, RankOne W₁ W₂ (fun v => invBasis i v * unitMaxwellian v) (invBasis i)

/-- The weight `M / λ`. -/
noncomputable abbrev dualM (v : Vec3) : ℝ := unitMaxwellian v / collisionFreq v

/-- The weight `ϖ / λ`. -/
noncomputable abbrev dualh (v : Vec3) : ℝ := halfMaxwellian v / collisionFreq v

lemma dualM_pos (v : Vec3) : 0 < dualM v := div_pos (unitMaxwellian_pos v) (collisionFreq_pos v)

lemma dualh_pos (v : Vec3) : 0 < dualh v := div_pos (halfMaxwellian_pos v) (collisionFreq_pos v)

lemma integrable_basis_dual (i : Fin 5) :
    Integrable (fun v => (invBasis i v * unitMaxwellian v) ^ 2 / dualM v) volume := by
  obtain ⟨c₁, c₂, -, hc₂, hF⟩ := H2.freq_bounds
  have hm : Measurable fun v => (invBasis i v * unitMaxwellian v) ^ 2 / dualM v :=
    (((H2.continuous_invBasis i).mul continuous_unitMaxwellian).measurable.pow_const 2).div
      continuous_unitMaxwellian_div_freq.measurable
  refine ((H2.M_poly_integrable 3).const_mul (9 * c₂)).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun v => ?_)
  have hM := unitMaxwellian_pos v
  have hl := collisionFreq_pos v
  have h0 := one_le_nsq v
  have e : (invBasis i v * unitMaxwellian v) ^ 2 / dualM v =
      invBasis i v ^ 2 * (collisionFreq v * unitMaxwellian v) := by
    unfold dualM
    field_simp
  rw [e, Real.norm_of_nonneg (by positivity)]
  calc invBasis i v ^ 2 * (collisionFreq v * unitMaxwellian v)
      ≤ (9 * (1 + normSq3 v) ^ 2) * ((c₂ * (1 + normSq3 v)) * unitMaxwellian v) :=
        mul_le_mul (H2.invBasis_sq_le i v) (mul_le_mul_of_nonneg_right (hF v).2 hM.le)
          (by positivity) (by positivity)
    _ = _ := by ring

/-- `P` is bounded from `L²(M / λ)` into every admissible weight. -/
lemma projW_dual {W : Vec3 → ℝ} (hW : NiceW W) : ProjW dualM W := fun i =>
  { hW₁ := continuous_unitMaxwellian_div_freq
    h1 := dualM_pos
    hW₂ := hW.cont
    h2 := hW.pos
    ha := (rankOne_P niceW_M hW i).ha
    hb := (rankOne_P niceW_M hW i).hb
    hIa := integrable_basis_dual i
    hIb := (rankOne_P niceW_M hW i).hIb }

lemma projW_nice {W₁ W₂ : Vec3 → ℝ} (h1 : NiceW W₁) (h2 : NiceW W₂) : ProjW W₁ W₂ :=
  rankOne_P h1 h2

section PR

variable {W₁ W₂ : Vec3 → ℝ} (h : ProjW W₁ W₂)

/-- `P` as a bounded operator `HW W₁ → HW W₂`. -/
noncomputable def PR : HW W₁ →L[ℝ] HW W₂ := ∑ i : Fin 5, rankL (h i)

lemma PR_coe_of {u : HW W₁} {U : Vec3 → Vec3 → ℝ}
    (hU : (u : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => U p.1 p.2) :
    (PR h u : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => projInvariantsXV U p.1 p.2 := by
  have h1 : PR h u = ∑ i : Fin 5, rankL (h i) u := by
    unfold PR; rw [_root_.sum_apply]
  rw [h1]
  have h2 : ∀ᵐ p ∂phM, ∀ i : Fin 5, (rankL (h i) u : Vec3 × Vec3 → ℝ) p =
      fcoef (fun v => invBasis i v * unitMaxwellian v) (fun p => U p.1 p.2) p.1 * invBasis i p.2 :=
    ae_all_iff.mpr fun i => rankL_coe_of (h i) hU
  filter_upwards [coe_sum_ae (h 0).hW₂ (h 0).h2 Finset.univ (fun i => rankL (h i) u), h2]
    with p e1 e2
  rw [e1]
  change _ = projInvariants (U p.1) p.2
  rw [H2.projInvariants_eq]
  exact Finset.sum_congr rfl fun i _ => e2 i

/-- The projection of a class, with the canonical representative. -/
lemma PR_coe (u : HW W₁) : (PR h u : Vec3 × Vec3 → ℝ) =ᵐ[phM]
    fun p => projInvariantsXV (fun x v => (u : Vec3 × Vec3 → ℝ) (x, v)) p.1 p.2 :=
  PR_coe_of h (ae_of_all _ fun _ => rfl)

/-- The projections of the same function in different weights agree. -/
lemma PR_congr {W₃ W₄ : Vec3 → ℝ} (h' : ProjW W₃ W₄) {u : HW W₁} {w : HW W₃}
    (huw : (u : Vec3 × Vec3 → ℝ) =ᵐ[phM] w) :
    (PR h u : Vec3 × Vec3 → ℝ) =ᵐ[phM] PR h' w :=
  (PR_coe_of h (U := fun x v => (w : Vec3 × Vec3 → ℝ) (x, v)) huw).trans (PR_coe h' w).symm

lemma PR_eq_zero {u : HW W₁} (hu : (fun p : Vec3 × Vec3 => projInvariantsXV
    (fun x v => (u : Vec3 × Vec3 → ℝ) (x, v)) p.1 p.2) =ᵐ[phM] 0) : PR h u = 0 := by
  refine HW_ext ?_
  filter_upwards [PR_coe h u, hu,
    ae_of_phW (h 0).hW₂ (h 0).h2 (Lp.coeFn_zero ℝ 2 (phaseMeasureW W₂))] with p e1 e2 e3
  exact e1.trans (e2.trans e3.symm)

lemma ambL_PR_mem (hc₁ : Continuous W₁) (hc₂ : Continuous W₂) (f : SmoothCore) :
    ambL (PR h) (smoothEmbed W₁ hc₁ f) ∈ HW1Submodule W₂ hc₂ := by
  have h1 := (h 0).h1
  have h2 := (h 0).h2
  refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto (b := atTop)
    (f := fun n : ℕ => smoothEmbed W₂ hc₂ (coreP n f)) (amb_tendsto ?_ fun j => ?_)
    (Eventually.of_forall fun n => (sE W₂ hc₂ (coreP n f)).2)
  · refine tendsto_cut hc₂ h2 _ _ fun n => ?_
    rw [comp0_ambL, comp0_smoothEmbed, comp0_smoothEmbed]
    filter_upwards [ae_of_phW hc₂ h2 ((coreP n f).memLp_phaseMeasureW W₂ hc₂).coeFn_toLp,
      PR_coe_of h (U := fun x v => f.fn (x, v))
        (ae_of_phW hc₁ h1 (f.memLp_phaseMeasureW W₁ hc₁).coeFn_toLp)] with p e1 e2
    rw [e1, e2]; rfl
  · refine tendsto_cut hc₂ h2 _ _ fun n => ?_
    rw [compG_ambL, compG_smoothEmbed, compG_smoothEmbed]
    filter_upwards [ae_of_phW hc₂ h2 ((coreP n f).gradX_memLp_phaseMeasureW W₂ hc₂ j).coeFn_toLp,
      PR_coe_of h (U := gradX (fun x v => f.fn (x, v)) j)
        (ae_of_phW hc₁ h1 (f.gradX_memLp_phaseMeasureW W₁ hc₁ j).coeFn_toLp)] with p e1 e2
    rw [e1, e2, gradX_coreP]

/-- `P` as a bounded operator `HW1 W₁ → HW1 W₂`. -/
noncomputable def P1R (hc₁ : Continuous W₁) (hc₂ : Continuous W₂) : HW1 W₁ hc₁ →L[ℝ] HW1 W₂ hc₂ :=
  hw1L (ambL (PR h)) (ambL_PR_mem h hc₁ hc₂)

lemma P1R_c0 (hc₁ : Continuous W₁) (hc₂ : Continuous W₂) (u : HW1 W₁ hc₁) :
    c0 hc₂ (P1R h hc₁ hc₂ u) = PR h (c0 hc₁ u) := rfl

lemma P1R_cG (hc₁ : Continuous W₁) (hc₂ : Continuous W₂) (u : HW1 W₁ hc₁) (j : Fin 3) :
    cG hc₂ j (P1R h hc₁ hc₂ u) = PR h (cG hc₁ j u) := rfl

end PR

/-! ### Multiplication by the velocity cut-off -/

lemma exists_cut_bound (n : ℕ) {W₁ W₂ : Vec3 → ℝ} (hW₁ : Continuous W₁) (h1 : ∀ v, 0 < W₁ v)
    (hW₂ : Continuous W₂) : ∃ C : ℝ, 0 ≤ C ∧ ∀ v, cut n v ^ 2 * W₂ v ≤ C * W₁ v := by
  have hc : Continuous fun v => cut n v * (cut n v * W₂ v / W₁ v) :=
    (cut_contDiff n).continuous.mul
      ((((cut_contDiff n).continuous).mul hW₂).div hW₁ fun v => (h1 v).ne')
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support (cut_compact n).mul_right
  refine ⟨C, (norm_nonneg _).trans (hC 0), fun v => ?_⟩
  rw [← div_le_iff₀ (h1 v)]
  refine le_trans (le_of_eq ?_) ((le_abs_self _).trans (hC v))
  ring

lemma wcomp_cut (n : ℕ) {W₁ W₂ : Vec3 → ℝ} {C : ℝ} (hW₁ : Continuous W₁) (h1 : ∀ v, 0 < W₁ v)
    (hW₂ : Continuous W₂) (h2 : ∀ v, 0 < W₂ v) (hC : 0 ≤ C)
    (hle : ∀ v, cut n v ^ 2 * W₂ v ≤ C * W₁ v) :
    WComp W₁ (phaseMeasureW W₂) (fun p : Vec3 × Vec3 => cut n p.2) id C where
  hρ := measurable_weight (cut_contDiff n).continuous
  hΘ := ⟨measurable_id, by
    rw [Measure.map_id]; exact (phaseMeasureW_ac W₂).trans (phM_ac hW₁ h1)⟩
  bound := fun f hf => by
    have hm : Measurable fun p : Vec3 × Vec3 => ENNReal.ofReal (cut n p.2 ^ 2) * f (id p) :=
      ((measurable_weight (cut_contDiff n).continuous).pow_const 2).ennreal_ofReal.mul hf
    rw [lintegral_phW hW₂ _ hm, lintegral_phW hW₁ _ hf, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun p => ?_
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (h2 _).le, ← ENNReal.ofReal_mul hC]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    rw [mul_comm]; exact hle p.2

/-- `cut n · f` in the smooth core. -/
noncomputable def coreCut (n : ℕ) (f : SmoothCore) : SmoothCore where
  fn := fun p => cut n p.2 * f.fn p
  contDiff := ((cut_contDiff n).comp contDiff_snd).mul f.contDiff
  compactSupport := f.compactSupport.mul_left

lemma gradX_coreCut (n : ℕ) (f : SmoothCore) (j : Fin 3) (x v : Vec3) :
    gradX (fun y u => (coreCut n f).fn (y, u)) j x v =
      cut n v * gradX (fun y u => f.fn (y, u)) j x v := by
  rw [gradX_eq_of_hasFDerivAt (h := fun y u => (coreCut n f).fn (y, u))
    ((hasFDerivAt_core f x v).const_mul (cut n v)) j, gradX_core]
  rfl

section cutoff

variable (n : ℕ) {W₁ W₂ : Vec3 → ℝ} (hW₁ : Continuous W₁) (h1 : ∀ v, 0 < W₁ v)
    (hW₂ : Continuous W₂) (h2 : ∀ v, 0 < W₂ v)

/-- Multiplication by `cut n` from `HW W₁` to `HW W₂`. -/
noncomputable def cutL : HW W₁ →L[ℝ] HW W₂ :=
  wcompL (wcomp_cut n hW₁ h1 hW₂ h2 (Classical.choose_spec (exists_cut_bound n hW₁ h1 hW₂)).1
    (Classical.choose_spec (exists_cut_bound n hW₁ h1 hW₂)).2)

lemma cutL_coe (u : HW W₁) : (cutL n hW₁ h1 hW₂ h2 u : Vec3 × Vec3 → ℝ) =ᵐ[phM]
    fun p => cut n p.2 * (u : Vec3 × Vec3 → ℝ) p :=
  ae_of_phW hW₂ h2 (wcompL_coe _ u)

lemma ambL_cutL_smooth (f : SmoothCore) :
    ambL (cutL n hW₁ h1 hW₂ h2) (smoothEmbed W₁ hW₁ f) = smoothEmbed W₂ hW₂ (coreCut n f) := by
  refine amb_ext ?_ fun j => ?_
  · rw [comp0_ambL, comp0_smoothEmbed, comp0_smoothEmbed]
    refine HW_ext ?_
    filter_upwards [cutL_coe n hW₁ h1 hW₂ h2 ((f.memLp_phaseMeasureW W₁ hW₁).toLp f.fn),
      ae_of_phW hW₁ h1 (f.memLp_phaseMeasureW W₁ hW₁).coeFn_toLp,
      ae_of_phW hW₂ h2 ((coreCut n f).memLp_phaseMeasureW W₂ hW₂).coeFn_toLp] with p e1 e2 e3
    rw [e1, e2, e3]; rfl
  · rw [compG_ambL, compG_smoothEmbed, compG_smoothEmbed]
    refine HW_ext ?_
    filter_upwards [cutL_coe n hW₁ h1 hW₂ h2 ((f.gradX_memLp_phaseMeasureW W₁ hW₁ j).toLp _),
      ae_of_phW hW₁ h1 (f.gradX_memLp_phaseMeasureW W₁ hW₁ j).coeFn_toLp,
      ae_of_phW hW₂ h2 ((coreCut n f).gradX_memLp_phaseMeasureW W₂ hW₂ j).coeFn_toLp] with p e1 e2 e3
    rw [e1, e2, e3, gradX_coreCut]

/-- Multiplication by `cut n` from `HW1 W₁` to `HW1 W₂`. -/
noncomputable def cut1L : HW1 W₁ hW₁ →L[ℝ] HW1 W₂ hW₂ :=
  hw1L (ambL (cutL n hW₁ h1 hW₂ h2)) (fun f => by
    rw [ambL_cutL_smooth]; exact (sE W₂ hW₂ _).2)

lemma cut1L_c0 (u : HW1 W₁ hW₁) :
    (c0 hW₂ (cut1L n hW₁ h1 hW₂ h2 u) : Vec3 × Vec3 → ℝ) =ᵐ[phM]
      fun p => cut n p.2 * (c0 hW₁ u : Vec3 × Vec3 → ℝ) p :=
  cutL_coe n hW₁ h1 hW₂ h2 _

lemma cut1L_cG (u : HW1 W₁ hW₁) (j : Fin 3) :
    (cG hW₂ j (cut1L n hW₁ h1 hW₂ h2 u) : Vec3 × Vec3 → ℝ) =ᵐ[phM]
      fun p => cut n p.2 * (cG hW₁ j u : Vec3 × Vec3 → ℝ) p :=
  cutL_coe n hW₁ h1 hW₂ h2 _

end cutoff

/-! ### Norms and limits of cut-off functions -/

section limits

variable {W : Vec3 → ℝ} (hW : Continuous W) (hpos : ∀ v, 0 < W v)

include hW hpos in
lemma norm_cut_le {n : ℕ} {u w : HW W} (hu : (u : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p =>
    cut n p.2 * (w : Vec3 × Vec3 → ℝ) p) : ‖u‖ ≤ ‖w‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_sq_HW hW hpos, norm_sq_HW hW hpos]
  refine integral_mono_ae (integrable_sq_rep hW hpos u) (integrable_sq_rep hW hpos w) ?_
  filter_upwards [hu] with p hp
  simp only [hp, mul_pow]
  refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) ?_) (hpos p.2).le
  exact pow_le_one₀ (cut_nonneg n p.2) (cut_le_one n p.2)

include hpos in
lemma norm_cut1_le {n : ℕ} {u w : HW1 W hW}
    (h0 : (c0 hW u : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => cut n p.2 * (c0 hW w : Vec3 × Vec3 → ℝ) p)
    (hj : ∀ j, (cG hW j u : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p =>
      cut n p.2 * (cG hW j w : Vec3 × Vec3 → ℝ) p) : ‖u‖ ≤ ‖w‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [hw1_norm_sq hW u, hw1_norm_sq hW w]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (norm_cut_le hW hpos h0) 2)
    (Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (norm_cut_le hW hpos (hj j)) 2)

include hpos in
lemma tendsto_cut1 {u : ℕ → HW1 W hW} {w : HW1 W hW}
    (h0 : ∀ n, (c0 hW (u n) : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p =>
      cut n p.2 * (c0 hW w : Vec3 × Vec3 → ℝ) p)
    (hj : ∀ n j, (cG hW j (u n) : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p =>
      cut n p.2 * (cG hW j w : Vec3 × Vec3 → ℝ) p) : Tendsto u atTop (𝓝 w) :=
  tendsto_subtype_rng.mpr (amb_tendsto (tendsto_cut hW hpos _ _ h0)
    fun j => tendsto_cut hW hpos _ _ fun n => hj n j)

end limits

end HardSphereFluctuations.Lemma62.FunctionSolutions.FiniteCostDataAux
