-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Fluctuation.BackwardFluid.Terms

@[expose] public section

/-!
# The right sides of (6.12)-(6.13) at a point and in `H^n`
-/

namespace HardSphereFluctuations.Proofs.Fluctuation.BackwardFluidAux

open scoped BigOperators Topology
open MeasureTheory Set Filter
open HardSphereFluctuations.Proofs.Background HardSphereFluctuations.Proofs.Background.SobolevAlgebraAux

variable {n : ℕ}

section Values

variable (hn : 2 ≤ n) (x : Vec3)
include hn

lemma eval_sub (f g : Hs n) : (f - g).eval x = f.eval x - g.eval x := by
  rw [← evalL_apply hn, map_sub]; rfl

lemma eval_neg (f : Hs n) : (-f).eval x = -f.eval x := by
  rw [← evalL_apply hn, map_neg]; rfl

lemma eval_sum (f : Fin 3 → Hs n) : (∑ i : Fin 3, f i).eval x = ∑ i : Fin 3, (f i).eval x := by
  rw [← evalL_apply hn, map_sum]; rfl

lemma eval_zero : (0 : Hs n).eval x = 0 := by
  rw [← evalL_apply hn, map_zero]

/-- `∂_j (f g)` at a point, for an included first factor. -/
lemma eval_derivL_prodL (j : Fin 3) (f : Hs (n + 2)) (g : Hs (n + 1)) :
    (derivL n j (prodL (le_succ_two hn) (inclL (n + 1) f) g)).eval x =
      (derivL (n + 1) j f).eval x * g.eval x + f.eval x * (derivL n j g).eval x := by
  rw [derivL_prodL hn, eval_add hn, eval_prodL, eval_prodL, derivL_inclL, eval_inclL, eval_inclL, eval_inclL,
    eval_inclL]

lemma eval_coefB (k : Fin 3) (c : Pair (n + 2)) (y : Pair (n + 1)) :
    (coefB (prodL hn) k (inclP (n + 1) c) (inclP n y)).eval x =
      ∑ j : Fin 3, (derivL (n + 1) k (c.1 j)).eval x * (y.1 j).eval x +
        (derivL (n + 1) k c.2).eval x * y.2.eval x := by
  rw [coefB_apply, eval_add hn, eval_sum hn, eval_prodL, inclP_snd, inclP_snd, derivL_inclL, eval_inclL,
    eval_inclL]
  refine congrArg₂ _ (Finset.sum_congr rfl fun j _ => ?_) rfl
  rw [eval_prodL, inclP_fst, inclP_fst, derivL_inclL, eval_inclL, eval_inclL]

lemma eval_drift_fst (c : Pair (n + 2)) (y : Pair (n + 1)) (i : Fin 3) : ((drift hn c y).1 i).eval x =
    ∑ j : Fin 3, ((derivL (n + 1) j (c.1 j)).eval x * (y.1 i).eval x +
      (c.1 j).eval x * (derivL n j (y.1 i)).eval x) - (derivL n i (acB (le_succ_two hn) c y)).eval x -
      (∑ j : Fin 3, (derivL (n + 1) i (c.1 j)).eval x * (y.1 j).eval x +
        (derivL (n + 1) i c.2).eval x * y.2.eval x) := by
  rw [drift_fst, eval_sub hn, eval_sub hn, eval_sum hn, eval_coefB hn]
  simp only [eval_derivL_prodL hn]

lemma eval_drift_snd (c : Pair (n + 2)) (y : Pair (n + 1)) : (drift hn c y).2.eval x =
    ∑ j : Fin 3, ((derivL (n + 1) j (c.1 j)).eval x * y.2.eval x +
      (c.1 j).eval x * (derivL n j y.2).eval x) := by
  rw [drift_snd, eval_sum hn]
  simp only [eval_derivL_prodL hn]

lemma eval_derivL_presB (c : Pair (n + 2)) (y : Pair (n + 1)) (i : Fin 3) :
    (derivL n i (presB (le_succ_two hn) c y)).eval x =
      -(∑ j : Fin 3, ((derivL (n + 1) i (c.1 j)).eval x * (y.1 j).eval x +
          (c.1 j).eval x * (derivL n i (y.1 j)).eval x) +
        ((derivL (n + 1) i c.2).eval x * y.2.eval x + c.2.eval x * (derivL n i y.2).eval x)) -
        (derivL n i (acB (le_succ_two hn) c y)).eval x := by
  rw [presB_apply, map_sub, map_neg, map_add, map_sum, eval_sub hn, eval_neg hn, eval_add hn, eval_sum hn]
  simp only [eval_derivL_prodL hn]

omit hn in
lemma eval_divP (hn : 2 ≤ n) {c : Pair (n + 1)} (hc : divP n c = 0) :
    ∑ j : Fin 3, (derivL n j (c.1 j)).eval x = 0 := by
  rw [← eval_sum hn, ← divP_apply, hc, eval_zero hn]

/-- The right side of (6.12) at a point. The pressure `Q` is arbitrary. -/
lemma velocity_eval (ν D : ℝ) {c : Pair (n + 2)} (hc : divP (n + 1) c = 0) (y : Pair (n + 2)) (Q : Hs (n + 1))
    (i : Fin 3) :
    ν * laplacian3D (y.1 i).eval x + ∑ j : Fin 3, (c.1 j).eval x * gradScalar3D (y.1 i).eval x j +
        ∑ j : Fin 3, gradScalar3D (y.1 j).eval x i * (c.1 j).eval x +
        c.2.eval x * gradScalar3D y.2.eval x i + gradScalar3D Q.eval x i =
      ((genP ν D n y + drift hn c (inclP (n + 1) y)).1 i +
        derivL n i (Q - presB (le_succ_two hn) c (inclP (n + 1) y))).eval x := by
  have hd := eval_divP x (le_succ_two hn) hc
  have hincl : ∀ (f : Hs (n + 2)) (j : Fin 3), (derivL n j (inclL (n + 1) f)).eval x = (derivL (n + 1) j f).eval x :=
    fun f j => by rw [derivL_inclL, eval_inclL]
  rw [eval_add hn, Prod.fst_add, Pi.add_apply, eval_add hn, genP_fst, eval_smul, eval_drift_fst hn, map_sub,
    eval_sub hn, eval_derivL_presB hn, laplacian3D_eval hn, gradScalar3D_eval hn]
  simp only [gradScalar3D_eval (le_succ_two hn), inclP_fst, inclP_snd, hincl, eval_inclL, Fin.sum_univ_three]
    at hd ⊢
  linear_combination (-(y.1 i).eval x) * hd

/-- The right side of (6.13) at a point. -/
lemma temperature_eval (ν D : ℝ) {c : Pair (n + 2)} (hc : divP (n + 1) c = 0) (y : Pair (n + 2)) :
    D * laplacian3D y.2.eval x + dot3 (fun j => (c.1 j).eval x) (gradScalar3D y.2.eval x) =
      (genP ν D n y + drift hn c (inclP (n + 1) y)).2.eval x := by
  have hd := eval_divP x (le_succ_two hn) hc
  have hincl : ∀ (f : Hs (n + 2)) (j : Fin 3), (derivL n j (inclL (n + 1) f)).eval x = (derivL (n + 1) j f).eval x :=
    fun f j => by rw [derivL_inclL, eval_inclL]
  rw [Prod.snd_add, eval_add hn, genP_snd, eval_smul, eval_drift_snd hn, laplacian3D_eval hn]
  simp only [dot3, gradScalar3D_eval (le_succ_two hn), inclP_snd, hincl, eval_inclL, Fin.sum_univ_three]
    at hd ⊢
  linear_combination (-y.2.eval x) * hd

end Values

end HardSphereFluctuations.Proofs.Fluctuation.BackwardFluidAux
