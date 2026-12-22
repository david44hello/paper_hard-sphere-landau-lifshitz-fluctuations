-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.PathSpace
public import Mathlib.Analysis.Normed.Operator.NNNorm
public import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Tactic

@[expose] public section

/-!
# Linear maps and changes of the time unit on `D([0, T], E)`

For a continuous linear map `π : E → F` and an increasing bijection `a : [0, T] → [0, T']` with a Lipschitz inverse the
map `x ↦ π ∘ x ∘ a` from `D([0, T'], E)` to `D([0, T], F)` is Lipschitz for the Skorokhod distances.
-/

namespace HardSphereFluctuations.Proofs.Volume

open scoped ENNReal NNReal Topology
open Set Filter

variable {T T' : ℝ} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

omit [NormedSpace ℝ E] in
lemma isCadlag_comp_orderIso {x : Icc (0 : ℝ) T' → E} (hx : IsCadlag x) (a : Icc (0 : ℝ) T ≃o Icc (0 : ℝ) T') :
    IsCadlag fun t => x (a t) := by
  refine ⟨fun t => ?_, fun t => ?_⟩
  · exact (hx.isRightContinuous (a t)).comp a.continuous.continuousWithinAt fun s hs => a.strictMono hs
  · obtain ⟨y, hy⟩ := hx.tendsto_nhdsLT (a t)
    refine ⟨y, hy.comp ?_⟩
    exact tendsto_nhdsWithin_iff.mpr ⟨a.continuous.continuousWithinAt,
      eventually_nhdsWithin_of_forall fun s hs => a.strictMono hs⟩

/-- The map `x ↦ π ∘ x ∘ a` on càdlàg paths. -/
def mapPath (a : Icc (0 : ℝ) T ≃o Icc (0 : ℝ) T') (π : E →L[ℝ] F) (x : CadlagPath T' E) : CadlagPath T F :=
  ⟨fun t => π (x (a t)), (isCadlag_comp_orderIso x.2 a).continuous_comp π.continuous⟩

/-- The map `x ↦ π ∘ x ∘ a` on continuous paths. -/
def mapCont (a : Icc (0 : ℝ) T ≃o Icc (0 : ℝ) T') (π : E →L[ℝ] F) (x : C(Icc (0 : ℝ) T', E)) :
    C(Icc (0 : ℝ) T, F) :=
  ⟨fun t => π (x (a t)), π.continuous.comp (x.continuous.comp a.continuous)⟩

lemma mapPath_ofContinuous (a : Icc (0 : ℝ) T ≃o Icc (0 : ℝ) T') (π : E →L[ℝ] F) (x : C(Icc (0 : ℝ) T', E)) :
    mapPath a π (CadlagPath.ofContinuous x) = CadlagPath.ofContinuous (mapCont a π x) := rfl

lemma mapPath_ofFun (a : Icc (0 : ℝ) T ≃o Icc (0 : ℝ) T') (π : E →L[ℝ] F) {x : Icc (0 : ℝ) T' → E}
    (hx : IsCadlag x) : mapPath a π (CadlagPath.ofFun x) = CadlagPath.ofFun fun t => π (x (a t)) := by
  have hy : IsCadlag fun t => π (x (a t)) := (isCadlag_comp_orderIso hx a).continuous_comp π.continuous
  refine Subtype.ext (funext fun t => ?_)
  change π (CadlagPath.ofFun x (a t)) = CadlagPath.ofFun (fun t => π (x (a t))) t
  rw [CadlagPath.ofFun_apply hx, CadlagPath.ofFun_apply hy]

lemma continuous_mapCont (a : Icc (0 : ℝ) T ≃o Icc (0 : ℝ) T') (π : E →L[ℝ] F) :
    Continuous (mapCont a π) := by
  have h1 := ContinuousMap.continuous_precomp (Z := E) (⟨a, a.continuous⟩ : C(Icc (0 : ℝ) T, Icc (0 : ℝ) T'))
  have h2 := ContinuousMap.continuous_postcomp (X := Icc (0 : ℝ) T) (⟨π, π.continuous⟩ : C(E, F))
  exact h2.comp h1

lemma continuous_mapPath (a : Icc (0 : ℝ) T ≃o Icc (0 : ℝ) T') {K : ℝ≥0} (ha : LipschitzWith K a.symm)
    (π : E →L[ℝ] F) : Continuous (mapPath a π) := by
  have hπ : LipschitzWith ‖π‖₊ π := π.lipschitzWith
  set L : ℝ≥0 := max 1 (max K ‖π‖₊) with hL
  have hKL : (K : ℝ≥0∞) ≤ L := ENNReal.coe_le_coe.mpr ((le_max_left _ _).trans (le_max_right _ _))
  have hπL : (‖π‖₊ : ℝ≥0∞) ≤ L := ENNReal.coe_le_coe.mpr ((le_max_right _ _).trans (le_max_right _ _))
  have hL0 : (L : ℝ≥0∞) ≠ 0 := by
    have h1 : (1 : ℝ≥0) ≤ L := le_max_left _ _
    exact ENNReal.coe_ne_zero.mpr (lt_of_lt_of_le one_pos h1).ne'
  have h : LipschitzWith L (mapPath a π) := by
    intro x y
    change (⨅ σ : Icc (0 : ℝ) T ≃o Icc (0 : ℝ) T, CadlagPath.timeChangeCost (mapPath a π x) (mapPath a π y) σ) ≤
      L * ⨅ σ : Icc (0 : ℝ) T' ≃o Icc (0 : ℝ) T', CadlagPath.timeChangeCost x y σ
    rw [ENNReal.mul_iInf_of_ne hL0 ENNReal.coe_ne_top]
    refine le_iInf fun σ => (iInf_le _ ((a.trans σ).trans a.symm)).trans ?_
    refine max_le (iSup_le fun t => ?_) (iSup_le fun t => ?_)
    · have h1 := ha (σ (a t)) (a t)
      rw [a.symm_apply_apply] at h1
      exact h1.trans (mul_le_mul' hKL ((le_iSup (fun s => edist (σ s) s) (a t)).trans (le_max_left _ _)))
    · have h1 := hπ (x (a t)) (y (σ (a t)))
      have h2 : mapPath a π y (((a.trans σ).trans a.symm) t) = π (y (σ (a t))) := by
        change π (y (a (a.symm (σ (a t))))) = _
        rw [a.apply_symm_apply]
      rw [h2]
      exact h1.trans (mul_le_mul' hπL ((le_iSup (fun s => edist (x s) (y (σ s))) (a t)).trans (le_max_right _ _)))
  exact h.continuous

/-- The change of the time unit `t ↦ l (t / κ)`. -/
noncomputable def timeUnit {κ l : ℝ} (hκ : 0 < κ) (hl : 0 < l) (T : ℝ) :
    Icc (0 : ℝ) T ≃o Icc (0 : ℝ) (l * (T / κ)) where
  toFun t := ⟨l * (t / κ), mul_nonneg hl.le (div_nonneg t.2.1 hκ.le),
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right t.2.2 hκ.le) hl.le⟩
  invFun s := ⟨κ * (s / l), mul_nonneg hκ.le (div_nonneg s.2.1 hl.le), by
    have h := s.2.2
    calc κ * (s / l) ≤ κ * (l * (T / κ) / l) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h hl.le) hκ.le
      _ = T := by field_simp⟩
  left_inv t := Subtype.ext (by change κ * (l * (t / κ) / l) = t; field_simp)
  right_inv s := Subtype.ext (by change l * (κ * (s / l) / κ) = s; field_simp)
  map_rel_iff' := by
    intro s t
    change l * (s / κ) ≤ l * (t / κ) ↔ (s : ℝ) ≤ t
    rw [mul_le_mul_iff_right₀ hl, div_le_div_iff_of_pos_right hκ]

lemma lipschitzWith_timeUnit_symm {κ l : ℝ} (hκ : 0 < κ) (hl : 0 < l) (T : ℝ) :
    LipschitzWith (Real.toNNReal (κ / l)) (timeUnit hκ hl T).symm := by
  refine LipschitzWith.of_dist_le_mul fun s t => ?_
  rw [Real.coe_toNNReal _ (div_pos hκ hl).le]
  change |κ * ((s : ℝ) / l) - κ * ((t : ℝ) / l)| ≤ κ / l * |(s : ℝ) - t|
  rw [show κ * ((s : ℝ) / l) - κ * ((t : ℝ) / l) = κ / l * ((s : ℝ) - t) by ring, abs_mul,
    abs_of_pos (div_pos hκ hl)]

end HardSphereFluctuations.Proofs.Volume
