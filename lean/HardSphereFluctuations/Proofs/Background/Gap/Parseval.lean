-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Background.CollisionBounds
public import Mathlib.Analysis.InnerProductSpace.l2Space
import HardSphereFluctuations.Proofs.Background.KernelBounds.Weights
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Components of `H`-valued functions along a Hilbert basis

The component `⟨e, f⟩` of `f` in `Y`, its behaviour under `𝒦` and `𝒫`, and Parseval's identity under the
velocity integral.
-/

namespace HardSphereFluctuations.Proofs.Background.GapAux

open scoped BigOperators
open MeasureTheory Set Filter
open HardSphereFluctuations.Proofs.Background.KernelBoundsAux (continuous_velFn continuous_freq)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-! ### Integrability of products -/

/-- Products of functions with a finite weighted square integral are integrable. -/
lemma integrable_weight_inner {ρ : Vec3 → ℝ} (hρc : Continuous ρ) (hρ : ∀ v, 0 ≤ ρ v)
    {f g : Vec3 → H} (hf : Continuous f) (hg : Continuous g)
    (hf2 : Integrable (fun v => ρ v * ‖f v‖ ^ 2)) (hg2 : Integrable (fun v => ρ v * ‖g v‖ ^ 2)) :
    Integrable (fun v => ρ v * inner ℝ (f v) (g v)) := by
  refine (hf2.add hg2).mono' (hρc.mul (hf.inner hg)).aestronglyMeasurable (ae_of_all _ fun v => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ v), Pi.add_apply, ← mul_add]
  refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans ?_) (hρ v)
  nlinarith [sq_nonneg (‖f v‖ - ‖g v‖), sq_nonneg ‖f v‖, sq_nonneg ‖g v‖]

lemma integrable_inner_velFn (F G : VelY H) :
    Integrable (fun v => inner ℝ (velFn F v) (velFn G v)) := by
  have h := integrable_weight_inner (ρ := fun _ => 1) continuous_const (fun _ => zero_le_one)
    (continuous_velFn F) (continuous_velFn G)
    (by simpa only [one_mul] using (velFn_sq_integrable F).1)
    (by simpa only [one_mul] using (velFn_sq_integrable G).1)
  simpa only [one_mul] using h

lemma integrable_freq_inner_velFn (F G : VelY H) :
    Integrable (fun v => collisionFreq v * inner ℝ (velFn F v) (velFn G v)) :=
  integrable_weight_inner continuous_freq (fun v => (collisionFreq_pos v).le)
    (continuous_velFn F) (continuous_velFn G) (velFn_sq_integrable F).2 (velFn_sq_integrable G).2

/-! ### Components -/

/-- The component `⟨e, F⟩` of an element of `Y`. -/
noncomputable def compY (e : H) (F : VelY H) : VelY ℝ :=
  VelY.mk (fun v => inner ℝ e (F v)) (continuous_const.inner F.continuous) (by
    have h := (tendsto_const_nhds (x := e)).inner (𝕜 := ℝ) F.zero_at_infty
    rwa [inner_zero_right] at h)

lemma velFn_compY (e : H) (F : VelY H) (v : Vec3) :
    velFn (compY e F) v = inner ℝ e (velFn F v) := by
  simp only [velFn, compY, VelY.mk_apply, inner_smul_right, smul_eq_mul]

lemma kernelOp_compY [CompleteSpace H] (e : H) (F : VelY H) (v : Vec3) :
    kernelOp (velFn (compY e F)) v = inner ℝ e (kernelOp (velFn F) v) := by
  unfold kernelOp
  rw [← integral_inner (kernelOp_integrable F v) e]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [velFn_compY, inner_smul_right, smul_eq_mul]

lemma invProj_compY [CompleteSpace H] (e : H) (F : VelY H) (v : Vec3) :
    invProj (velFn (compY e F)) v = inner ℝ e (invProj (velFn F) v) := by
  unfold invProj
  rw [inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_right, ← integral_inner (invMode_smul_integrable F i).1 e, smul_eq_mul]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [velFn_compY, inner_smul_right, smul_eq_mul]

/-! ### Parseval's identity -/

/-- The index set of a Hilbert basis of a separable space is countable. -/
lemma countable_index [SecondCountableTopology H] {ι : Type} (b : HilbertBasis ι ℝ H) :
    Countable ι := by
  obtain ⟨s, hs_count, hs_dense⟩ := TopologicalSpace.exists_countable_dense H
  have hpick : ∀ i : ι, ∃ x ∈ s, dist (b i) x < 1 / 2 := fun i =>
    hs_dense.exists_dist_lt (b i) (by norm_num)
  choose f hfs hfdist using hpick
  have : Countable s := hs_count.to_subtype
  refine Function.Injective.countable (f := fun i : ι => (⟨f i, hfs i⟩ : s)) fun i j hij => ?_
  have hfeq : f i = f j := congrArg Subtype.val hij
  by_contra hne
  have hsq : ‖b i - b j‖ ^ 2 = 2 := by
    rw [norm_sub_sq_real, b.orthonormal.1 i, b.orthonormal.1 j, b.orthonormal.2 hne]
    norm_num
  have hlt : ‖b i - b j‖ < 1 := by
    rw [← dist_eq_norm]
    have h1 := hfdist i
    have h2 := hfdist j
    rw [hfeq] at h1
    linarith [dist_triangle_right (b i) (b j) (f j)]
  nlinarith [norm_nonneg (b i - b j)]

lemma hasSum_inner_mul {ι : Type} (b : HilbertBasis ι ℝ H) (x y : H) :
    HasSum (fun i => inner ℝ (b i) x * inner ℝ (b i) y) (inner ℝ x y) := by
  simpa only [real_inner_comm x] using b.hasSum_inner_mul_inner x y

/-- Parseval's identity under the velocity integral, with a nonnegative weight. -/
lemma hasSum_integral_inner {ι : Type} [Countable ι] (b : HilbertBasis ι ℝ H) {ρ : Vec3 → ℝ}
    (hρc : Continuous ρ) (hρ : ∀ v, 0 ≤ ρ v) {f g : Vec3 → H} (hf : Continuous f) (hg : Continuous g)
    (hf2 : Integrable (fun v => ρ v * ‖f v‖ ^ 2)) (hg2 : Integrable (fun v => ρ v * ‖g v‖ ^ 2)) :
    HasSum (fun i => ∫ v : Vec3, ρ v * (inner ℝ (b i) (f v) * inner ℝ (b i) (g v)))
      (∫ v : Vec3, ρ v * inner ℝ (f v) (g v)) := by
  have hb : ∀ v, HasSum (fun i => ρ v * (inner ℝ (b i) (f v) * inner ℝ (b i) (f v) +
      inner ℝ (b i) (g v) * inner ℝ (b i) (g v))) (ρ v * ‖f v‖ ^ 2 + ρ v * ‖g v‖ ^ 2) := fun v => by
    rw [← mul_add, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    exact ((hasSum_inner_mul b (f v) (f v)).add (hasSum_inner_mul b (g v) (g v))).mul_left (ρ v)
  refine hasSum_integral_of_dominated_convergence
    (fun i v => ρ v * (inner ℝ (b i) (f v) * inner ℝ (b i) (f v) +
      inner ℝ (b i) (g v) * inner ℝ (b i) (g v)))
    (fun i => (hρc.mul ((continuous_const.inner hf).mul
      (continuous_const.inner hg))).aestronglyMeasurable)
    (fun i => ae_of_all _ fun v => ?_) (ae_of_all _ fun v => (hb v).summable) ?_
    (ae_of_all _ fun v => (hasSum_inner_mul b (f v) (g v)).mul_left (ρ v))
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ v)]
    refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_, ?_⟩) (hρ v)
    · nlinarith [sq_nonneg (inner ℝ (b i) (f v) + inner ℝ (b i) (g v)),
        mul_self_nonneg (inner ℝ (b i) (f v)), mul_self_nonneg (inner ℝ (b i) (g v))]
    · nlinarith [sq_nonneg (inner ℝ (b i) (f v) - inner ℝ (b i) (g v)),
        mul_self_nonneg (inner ℝ (b i) (f v)), mul_self_nonneg (inner ℝ (b i) (g v))]
  · simp only [(hb _).tsum_eq]
    exact hf2.add hg2

/-- Parseval's identity for two elements of `Y`. -/
lemma hasSum_velFn {ι : Type} [Countable ι] (b : HilbertBasis ι ℝ H) (F G : VelY H) :
    HasSum (fun i => ∫ v : Vec3, velFn (compY (b i) F) v * velFn (compY (b i) G) v)
      (∫ v : Vec3, inner ℝ (velFn F v) (velFn G v)) := by
  have h := hasSum_integral_inner b (ρ := fun _ => 1) continuous_const (fun _ => zero_le_one)
    (continuous_velFn F) (continuous_velFn G)
    (by simpa only [one_mul] using (velFn_sq_integrable F).1)
    (by simpa only [one_mul] using (velFn_sq_integrable G).1)
  simpa only [one_mul, velFn_compY] using h

/-- Parseval's identity for two elements of `Y` with the weight `λ`. -/
lemma hasSum_freq_velFn {ι : Type} [Countable ι] (b : HilbertBasis ι ℝ H) (F G : VelY H) :
    HasSum (fun i => ∫ v : Vec3, collisionFreq v * (velFn (compY (b i) F) v * velFn (compY (b i) G) v))
      (∫ v : Vec3, collisionFreq v * inner ℝ (velFn F v) (velFn G v)) := by
  simpa only [velFn_compY] using hasSum_integral_inner b continuous_freq
    (fun v => (collisionFreq_pos v).le) (continuous_velFn F) (continuous_velFn G)
    (velFn_sq_integrable F).2 (velFn_sq_integrable G).2

end HardSphereFluctuations.Proofs.Background.GapAux
