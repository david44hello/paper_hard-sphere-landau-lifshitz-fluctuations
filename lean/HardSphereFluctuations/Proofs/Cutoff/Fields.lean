-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Cutoff.Basic
import HardSphereFluctuations.Proofs.Background.FluidFields
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Sums and products of fields with continuous space derivatives
-/

namespace HardSphereFluctuations.Proofs.Cutoff

open scoped BigOperators
open MeasureTheory Set

namespace IsSpaceC1

variable {T : ℝ} {f g : Field} {df dg : Fin 3 → Field}

lemma add (hf : IsSpaceC1 T f df) (hg : IsSpaceC1 T g dg) :
    IsSpaceC1 T (fun t x v => f t x v + g t x v) (fun i t x v => df i t x v + dg i t x v) := by
  refine ⟨hf.cont.add hg.cont, fun i => (hf.cont_grad i).add (hg.cont_grad i), fun t ht x v => ?_⟩
  refine ((hf.hasGrad t ht x v).fun_add (hg.hasGrad t ht x v)).congr_fderiv ?_
  ext e
  simp only [Fin.sum_univ_three, add_apply, smul_apply, smul_eq_mul]
  ring

lemma const_mul (c : ℝ) (hf : IsSpaceC1 T f df) :
    IsSpaceC1 T (fun t x v => c * f t x v) (fun i t x v => c * df i t x v) := by
  refine ⟨continuousOn_const.mul hf.cont, fun i => continuousOn_const.mul (hf.cont_grad i), fun t ht x v => ?_⟩
  refine ((hf.hasGrad t ht x v).const_mul c).congr_fderiv ?_
  ext e
  simp only [Fin.sum_univ_three, add_apply, smul_apply, smul_eq_mul]
  ring

lemma mul (hf : IsSpaceC1 T f df) (hg : IsSpaceC1 T g dg) :
    IsSpaceC1 T (fun t x v => f t x v * g t x v) (fun i t x v => df i t x v * g t x v + f t x v * dg i t x v) := by
  refine ⟨hf.cont.mul hg.cont, fun i => ((hf.cont_grad i).mul hg.cont).add (hf.cont.mul (hg.cont_grad i)),
    fun t ht x v => ?_⟩
  refine ((hf.hasGrad t ht x v).fun_mul (hg.hasGrad t ht x v)).congr_fderiv ?_
  ext e
  simp only [Fin.sum_univ_three, add_apply, smul_apply, smul_eq_mul]
  ring

/-- The space derivatives are the partial derivatives. -/
lemma grad_eq (hf : IsSpaceC1 T f df) {t : ℝ} (ht : t ∈ Icc 0 T) (x v : Vec3) (i : Fin 3) :
    gradScalar3D (fun y => f t y v) x i = df i t x v :=
  Background.FluidFieldsAux.gradScalar3D_eq (c := fun j => df j t x v) (hf.hasGrad t ht x v) i

/-- Fields that agree on `[0, T]` have the same space derivatives. -/
lemma grad_unique (hf : IsSpaceC1 T f df) (hg : IsSpaceC1 T g dg)
    (h : ∀ t ∈ Icc 0 T, ∀ x v : Vec3, f t x v = g t x v) {t : ℝ} (ht : t ∈ Icc 0 T) (x v : Vec3) (i : Fin 3) :
    df i t x v = dg i t x v := by
  rw [← hf.grad_eq ht, ← hg.grad_eq ht, show (fun y => f t y v) = fun y => g t y v from funext fun y => h t ht y v]

end IsSpaceC1

/-- The derivative in terms of the partial derivatives. -/
lemma hasFDerivAt_gradScalar3D {a : Vec3 → ℝ} {x : Vec3} (h : DifferentiableAt ℝ a x) :
    HasFDerivAt a (∑ i : Fin 3, gradScalar3D a x i • (ContinuousLinearMap.proj i : Vec3 →L[ℝ] ℝ)) x := by
  refine h.hasFDerivAt.congr_fderiv ?_
  ext e
  have he : e = ∑ i : Fin 3, e i • (Pi.single i (1 : ℝ) : Vec3) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [he, map_sum]
  simp only [Fin.sum_univ_three, add_apply, smul_apply, map_smul, smul_eq_mul, gradScalar3D,
    ContinuousLinearMap.proj_apply]
  ring

lemma continuous_gradScalar3D {a : Vec3 → ℝ} (ha : ContDiff ℝ 1 a) (i : Fin 3) :
    Continuous (fun x => gradScalar3D a x i) :=
  (ha.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- A function of `x` alone. -/
lemma isSpaceC1_space (T : ℝ) {a : Vec3 → ℝ} (ha : ContDiff ℝ 1 a) :
    IsSpaceC1 T (fun _ x _ => a x) (fun i _ x _ => gradScalar3D a x i) :=
  ⟨(ha.continuous.comp (continuous_fst.comp continuous_snd)).continuousOn,
    fun i => ((continuous_gradScalar3D ha i).comp (continuous_fst.comp continuous_snd)).continuousOn,
    fun _ _ x _ => hasFDerivAt_gradScalar3D (ha.differentiable one_ne_zero x)⟩

/-- The field `v · a(x)`. -/
lemma isSpaceC1_dot (T : ℝ) {a : Fin 3 → Vec3 → ℝ} (ha : ∀ i, ContDiff ℝ 1 (a i)) :
    IsSpaceC1 T (fun _ x v => dot3 v (fun i => a i x)) (fun j _ x v => dot3 v (fun i => gradScalar3D (a i) x j)) := by
  have hc : ∀ {b : Fin 3 → Vec3 → ℝ}, (∀ i, Continuous (b i)) →
      Continuous (fun q : ℝ × Vec3 × Vec3 => dot3 q.2.2 (fun i => b i q.2.1)) := fun {b} hb => by
    refine continuous_finsetSum _ fun i _ => Continuous.mul ?_ ((hb i).comp (continuous_fst.comp continuous_snd))
    fun_prop
  refine ⟨(hc fun i => (ha i).continuous).continuousOn,
    fun j => (hc (b := fun i x => gradScalar3D (a i) x j) fun i => continuous_gradScalar3D (ha i) j).continuousOn,
    fun _ _ x v => ?_⟩
  refine (HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
    (hasFDerivAt_gradScalar3D ((ha i).differentiable one_ne_zero x)).const_mul (v i)).congr_fderiv ?_
  ext e
  simp only [dot3, Fin.sum_univ_three, add_apply, smul_apply, smul_eq_mul]
  ring

/-- `|v · c| ≤ 3 k m(v)` for `|c_i| ≤ k`. -/
lemma abs_dot3_le {c : Vec3} {k : ℝ} (hk : ∀ i, |c i| ≤ k) (v : Vec3) : |dot3 v c| ≤ 3 * k * weightM v := by
  have hv : ∀ i, |v i| ≤ weightM v := fun i => by
    refine Real.abs_le_sqrt ?_
    have h := Finset.single_le_sum (f := fun j : Fin 3 => v j * v j) (fun j _ => mul_self_nonneg (v j))
      (Finset.mem_univ i)
    have h2 : normSq3 v = ∑ j : Fin 3, v j * v j := rfl
    rw [h2, sq]
    exact h.trans (by linarith)
  have hterm : ∀ i, |v i * c i| ≤ weightM v * k := fun i => by
    rw [abs_mul]
    exact mul_le_mul (hv i) (hk i) (abs_nonneg _) (weightM_pos v).le
  unfold dot3
  rw [Fin.sum_univ_three]
  refine (abs_add_three _ _ _).trans ?_
  linarith [hterm 0, hterm 1, hterm 2]

end HardSphereFluctuations.Proofs.Cutoff
