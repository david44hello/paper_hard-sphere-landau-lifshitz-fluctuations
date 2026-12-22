-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.AdjointQProjection_Base
import Mathlib.Tactic

@[expose] public section

/-!
`C²` elements of the smooth core, their `x`-derivatives and `(1 - Δ_x) f` in `HW W`.
-/

namespace HardSphereFluctuations.Lemma62.QProjection

open scoped BigOperators ENNReal Topology
open MeasureTheory Set Filter
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Spaces
open HardSphereFluctuations.Lemma62.Operators

/-- `∂_{x_j} f` for a `C²` element of the smooth core. -/
noncomputable def dj (j : Fin 3) (f : SmoothCore) (hf : ContDiff ℝ 2 f.fn) : SmoothCore where
  fn := fun p => gradX (fun x v => f.fn (x, v)) j p.1 p.2
  contDiff := by
    have h1 : ContDiff ℝ 1 (fderiv ℝ f.fn) := hf.fderiv_right (m := 1) (by norm_num)
    have h2 : (fun p : Vec3 × Vec3 => gradX (fun x v => f.fn (x, v)) j p.1 p.2) =
        fun p => fderiv ℝ f.fn p (Pi.single j (1 : ℝ), (0 : Vec3)) := by
      funext p
      rw [gradX_core]
      rfl
    rw [h2]
    exact h1.clm_apply contDiff_const
  compactSupport := f.gradX_hasCompactSupport j

section
variable {W : Vec3 → ℝ} (hW : Continuous W)

lemma cG_eq_c0 (j : Fin 3) (f : SmoothCore) (hf : ContDiff ℝ 2 f.fn) :
    cG hW j (sE W hW f) = c0 hW (sE W hW (dj j f hf)) := rfl

/-- `(1 - Δ_x) f` in `HW W`. -/
noncomputable def eL (f : SmoothCore) (hf : ContDiff ℝ 2 f.fn) : HW W :=
  c0 hW (sE W hW f) - ∑ j : Fin 3, cG hW j (sE W hW (dj j f hf))

lemma coreShift_c2 (c : ℝ) (f : SmoothCore) (hf : ContDiff ℝ 2 f.fn) :
    ContDiff ℝ 2 (coreShift c f).fn := hf.comp (by fun_prop)

lemma dj_shift (j : Fin 3) (c : ℝ) (f : SmoothCore) (hf : ContDiff ℝ 2 f.fn) :
    dj j (coreShift c f) (coreShift_c2 c f hf) = coreShift c (dj j f hf) :=
  core_ext (funext fun p => gradX_coreShift c f j p.1 p.2)

lemma eL_shift (c : ℝ) (f : SmoothCore) (hf : ContDiff ℝ 2 f.fn) :
    shL hW c (eL hW f hf) = eL hW (coreShift c f) (coreShift_c2 c f hf) := by
  unfold eL
  rw [map_sub, map_sum, ← c0_sh, sh1L_sE]
  refine congrArg₂ (· - ·) rfl (Finset.sum_congr rfl fun j _ => ?_)
  rw [← cG_sh, sh1L_sE, dj_shift]

end

lemma ι_varpi_sE (f : SmoothCore) : ι_varpi (sE _ continuous_freq_mul_halfMaxwellian f) =
    sE _ continuous_halfMaxwellian f := by
  unfold ι_varpi; exact hw1Embed_sE _ _ _ _ _ _ f

lemma ι0_cG (j : Fin 3) (u : Vvarpi1) : ι0_varpi (cG continuous_freq_mul_halfMaxwellian j u) =
    cG continuous_halfMaxwellian j (ι_varpi u) :=
  HW_ext ((ι0_coe _).trans (ι_varpi_compG u j).symm)

lemma ι0_eL (f : SmoothCore) (hf : ContDiff ℝ 2 f.fn) :
    ι0_varpi (eL continuous_freq_mul_halfMaxwellian f hf) = eL continuous_halfMaxwellian f hf := by
  unfold eL
  rw [map_sub, map_sum, ι0_c0, ι_varpi_sE]
  refine congrArg₂ (· - ·) rfl (Finset.sum_congr rfl fun j _ => ?_)
  rw [ι0_cG, ι_varpi_sE]

/-- Uniform support radius of a core function and its `x`-derivative. -/
lemma core_radius (f : SmoothCore) : ∃ R : ℝ, 0 ≤ R ∧ ∀ x u : Vec3, (R < ‖x‖ ∨ R < ‖u‖) →
    f.fn (x, u) = 0 ∧ dX f x u = 0 := by
  obtain ⟨R, hR⟩ := f.compactSupport.isCompact.isBounded.subset_closedBall (0 : Vec3 × Vec3)
  refine ⟨max R 0, le_max_right _ _, fun x u h => ?_⟩
  have hn : (x, u) ∉ tsupport f.fn := fun hmem => by
    have h1 := hR hmem
    rw [mem_closedBall_zero_iff, Prod.norm_def] at h1
    have h2 := le_max_left R 0
    have h3 := le_max_left ‖x‖ ‖u‖
    have h4 := le_max_right ‖x‖ ‖u‖
    simp only at h1
    rcases h with h | h <;> linarith
  refine ⟨image_eq_zero_of_notMem_tsupport hn, ?_⟩
  unfold dX
  rw [fderiv_of_notMem_tsupport (𝕜 := ℝ) hn, ContinuousLinearMap.zero_comp]

end HardSphereFluctuations.Lemma62.QProjection
