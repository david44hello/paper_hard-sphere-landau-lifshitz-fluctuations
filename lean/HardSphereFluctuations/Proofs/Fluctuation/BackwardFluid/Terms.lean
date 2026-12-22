-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Fluctuation.BackwardFluid.Pairs

@[expose] public section

/-!
# The first-order terms and the pressure as bounded bilinear maps

The background `(u, θ)` is the first argument `c`, the unknown `(w, φ)` is the second argument `y`. With
`h_k = Σ_j w_j ∂_k u_j + φ ∂_k θ` and `π = Σ_{kj} R_{kj} (u_j w_k) - Σ_k ∂_k Δ⁻¹ h_k` the pressure is
`q = -(u · w + θ φ) - π`, and `(u · ∇) w + (∇w)ᵀ u + θ ∇φ + ∇q = ∇ · (w ⊗ u) - h - ∇π` for solenoidal `u`.
In this form the terms are derivatives of bounded maps on `H^n` for every `n ≥ 2`.
-/

namespace HardSphereFluctuations.Proofs.Fluctuation.BackwardFluidAux

open scoped BigOperators Topology
open MeasureTheory Set Filter
open HardSphereFluctuations.Proofs.Background HardSphereFluctuations.Proofs.Background.SobolevAlgebraAux

variable {n : ℕ}

/-! ### Components -/

/-- The component `w_i`. -/
noncomputable def velC (n : ℕ) (i : Fin 3) : Pair n →L[ℝ] Hs n :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (Fin 3 → Hs n) (Hs n))

/-- The component `φ`. -/
noncomputable def tempC (n : ℕ) : Pair n →L[ℝ] Hs n := ContinuousLinearMap.snd ℝ (Fin 3 → Hs n) (Hs n)

/-- The pair with the velocity component `f` at `i` and zeros. -/
noncomputable def velE (n : ℕ) (i : Fin 3) : Hs n →L[ℝ] Pair n :=
  (ContinuousLinearMap.inl ℝ (Fin 3 → Hs n) (Hs n)).comp (ContinuousLinearMap.single ℝ (fun _ : Fin 3 => Hs n) i)

/-- The pair with the temperature `f` and zeros. -/
noncomputable def tempE (n : ℕ) : Hs n →L[ℝ] Pair n := ContinuousLinearMap.inr ℝ (Fin 3 → Hs n) (Hs n)

lemma velE_fst (i k : Fin 3) (f : Hs n) : (velE n i f).1 k = if k = i then f else 0 := by
  simp [velE, Pi.single_apply]

lemma velE_snd (i : Fin 3) (f : Hs n) : (velE n i f).2 = 0 := by simp [velE]

lemma tempE_fst (k : Fin 3) (f : Hs n) : (tempE n f).1 k = 0 := by simp [tempE]

lemma tempE_snd (f : Hs n) : (tempE n f).2 = f := by simp [tempE]

section Bilinear

variable {E F G G' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup G'] [NormedSpace ℝ G']

/-- A bounded bilinear map followed by a bounded linear map. -/
noncomputable def postB (R : G →L[ℝ] G') (b : E →L[ℝ] F →L[ℝ] G) : E →L[ℝ] F →L[ℝ] G' :=
  (ContinuousLinearMap.compL ℝ F G G' R).comp b

lemma postB_apply (R : G →L[ℝ] G') (b : E →L[ℝ] F →L[ℝ] G) (c : E) (y : F) : postB R b c y = R (b c y) := rfl

lemma exists_bilin_bound (b : E →L[ℝ] F →L[ℝ] G) : ∃ C : ℝ, 0 ≤ C ∧ ∀ c y, ‖b c y‖ ≤ C * ‖c‖ * ‖y‖ :=
  ⟨‖b‖, norm_nonneg b, fun c y => b.le_opNorm₂ c y⟩

lemma continuousOn_bilin {A : Type} [TopologicalSpace A] {s : Set A} (b : E →L[ℝ] F →L[ℝ] G) {f : A → E} {g : A → F}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) : ContinuousOn (fun a => b (f a) (g a)) s :=
  b.continuous₂.comp_continuousOn (hf.prodMk hg)

lemma exists_lin_bound (a : E →L[ℝ] F) : ∃ C : ℝ, 0 ≤ C ∧ ∀ c, ‖a c‖ ≤ C * ‖c‖ :=
  ⟨‖a‖, norm_nonneg a, fun c => a.le_opNorm c⟩

end Bilinear

/-! ### The maps -/

/-- The products `w_j ∂_k u_j` and `φ ∂_k θ` under a bilinear map `M`, summed: for the product this is `h_k`. -/
noncomputable def coefB (M : Hs n →L[ℝ] Hs n →L[ℝ] Hs n) (k : Fin 3) : Pair (n + 1) →L[ℝ] Pair n →L[ℝ] Hs n :=
  ∑ j : Fin 3, M.bilinearComp ((derivL n k).comp (velC (n + 1) j)) (velC n j) +
    M.bilinearComp ((derivL n k).comp (tempC (n + 1))) (tempC n)

lemma coefB_apply (M : Hs n →L[ℝ] Hs n →L[ℝ] Hs n) (k : Fin 3) (c : Pair (n + 1)) (y : Pair n) :
    coefB M k c y = ∑ j : Fin 3, M (derivL n k (c.1 j)) (y.1 j) + M (derivL n k c.2) y.2 := by
  simp only [coefB, _root_.add_apply, _root_.sum_apply, ContinuousLinearMap.bilinearComp_apply]
  rfl

/-- `u_j w_i`. -/
noncomputable def velB (hn : 2 ≤ n) (j i : Fin 3) : Pair (n + 1) →L[ℝ] Pair n →L[ℝ] Hs n :=
  (prodL hn).bilinearComp ((inclL n).comp (velC (n + 1) j)) (velC n i)

lemma velB_apply (hn : 2 ≤ n) (j i : Fin 3) (c : Pair (n + 1)) (y : Pair n) :
    velB hn j i c y = prodL hn (inclL n (c.1 j)) (y.1 i) := rfl

/-- `u_j φ`. -/
noncomputable def convB (hn : 2 ≤ n) (j : Fin 3) : Pair (n + 1) →L[ℝ] Pair n →L[ℝ] Hs n :=
  (prodL hn).bilinearComp ((inclL n).comp (velC (n + 1) j)) (tempC n)

lemma convB_apply (hn : 2 ≤ n) (j : Fin 3) (c : Pair (n + 1)) (y : Pair n) :
    convB hn j c y = prodL hn (inclL n (c.1 j)) y.2 := rfl

/-- `θ φ`. -/
noncomputable def heatB (hn : 2 ≤ n) : Pair (n + 1) →L[ℝ] Pair n →L[ℝ] Hs n :=
  (prodL hn).bilinearComp ((inclL n).comp (tempC (n + 1))) (tempC n)

lemma heatB_apply (hn : 2 ≤ n) (c : Pair (n + 1)) (y : Pair n) :
    heatB hn c y = prodL hn (inclL n c.2) y.2 := rfl

/-- `π = Σ_{kj} R_{kj} (u_j w_k) - Σ_k ∂_k Δ⁻¹ h_k`. -/
noncomputable def acB (hn : 2 ≤ n) : Pair (n + 1) →L[ℝ] Pair n →L[ℝ] Hs n :=
  ∑ k : Fin 3, ∑ j : Fin 3, postB (rieszL n k j) (velB hn j k) + ∑ k : Fin 3, coefB (invGradL hn k) k

lemma acB_apply (hn : 2 ≤ n) (c : Pair (n + 1)) (y : Pair n) : acB hn c y =
    ∑ k : Fin 3, ∑ j : Fin 3, rieszL n k j (prodL hn (inclL n (c.1 j)) (y.1 k)) +
      ∑ k : Fin 3, coefB (invGradL hn k) k c y := by
  simp only [acB, _root_.add_apply, _root_.sum_apply, postB_apply, velB_apply]

/-- The pressure `q = -(u · w + θ φ) - π`. -/
noncomputable def presB (hn : 2 ≤ n) : Pair (n + 1) →L[ℝ] Pair n →L[ℝ] Hs n :=
  -(∑ j : Fin 3, velB hn j j + heatB hn) - acB hn

lemma presB_apply (hn : 2 ≤ n) (c : Pair (n + 1)) (y : Pair n) : presB hn c y =
    -(∑ j : Fin 3, prodL hn (inclL n (c.1 j)) (y.1 j) + prodL hn (inclL n c.2) y.2) - acB hn c y := by
  simp only [presB, _root_.sub_apply, _root_.neg_apply, _root_.add_apply, _root_.sum_apply, velB_apply,
    heatB_apply]

/-- The flux in the direction `j`: `(u_j w - π e_j, u_j φ)`. -/
noncomputable def fluxB (hn : 2 ≤ n) (j : Fin 3) : Pair (n + 1) →L[ℝ] Pair n →L[ℝ] Pair n :=
  ∑ i : Fin 3, postB (velE n i) (velB hn j i) - postB (velE n j) (acB hn) + postB (tempE n) (convB hn j)

lemma fluxB_fst (hn : 2 ≤ n) (j : Fin 3) (c : Pair (n + 1)) (y : Pair n) (k : Fin 3) :
    (fluxB hn j c y).1 k = prodL hn (inclL n (c.1 j)) (y.1 k) - if k = j then acB hn c y else 0 := by
  simp only [fluxB, _root_.add_apply, _root_.sub_apply, _root_.sum_apply, postB_apply, velB_apply, convB_apply,
    Prod.fst_add, Prod.fst_sub, Prod.fst_sum, Pi.add_apply, Pi.sub_apply, Finset.sum_apply, velE_fst, tempE_fst,
    add_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

lemma fluxB_snd (hn : 2 ≤ n) (j : Fin 3) (c : Pair (n + 1)) (y : Pair n) :
    (fluxB hn j c y).2 = prodL hn (inclL n (c.1 j)) y.2 := by
  simp only [fluxB, _root_.add_apply, _root_.sub_apply, _root_.sum_apply, postB_apply, velB_apply, convB_apply,
    Prod.snd_add, Prod.snd_sub, Prod.snd_sum, velE_snd, tempE_snd, Finset.sum_const_zero, sub_zero, zero_add]

/-- The terms of order zero: `(-h, 0)`. -/
noncomputable def srcB (hn : 2 ≤ n) : Pair (n + 1) →L[ℝ] Pair n →L[ℝ] Pair n :=
  -∑ i : Fin 3, postB (velE n i) (coefB (prodL hn) i)

lemma srcB_fst (hn : 2 ≤ n) (c : Pair (n + 1)) (y : Pair n) (k : Fin 3) :
    (srcB hn c y).1 k = -coefB (prodL hn) k c y := by
  simp only [srcB, _root_.neg_apply, _root_.sum_apply, postB_apply, Prod.fst_neg, Prod.fst_sum, Pi.neg_apply,
    Finset.sum_apply, velE_fst, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

lemma srcB_snd (hn : 2 ≤ n) (c : Pair (n + 1)) (y : Pair n) : (srcB hn c y).2 = 0 := by
  simp only [srcB, _root_.neg_apply, _root_.sum_apply, postB_apply, Prod.snd_neg, Prod.snd_sum, velE_snd,
    Finset.sum_const_zero, neg_zero]

/-! ### The maps at different orders agree -/

lemma le_succ_two (hn : 2 ≤ n) : 2 ≤ n + 1 := hn.trans (Nat.le_succ n)

lemma inclL_coefB {M : Hs n →L[ℝ] Hs n →L[ℝ] Hs n} {M' : Hs (n + 1) →L[ℝ] Hs (n + 1) →L[ℝ] Hs (n + 1)}
    (h : ∀ f g, inclL n (M' f g) = M (inclL n f) (inclL n g)) (k : Fin 3) (c : Pair (n + 2)) (y : Pair (n + 1)) :
    inclL n (coefB M' k c y) = coefB M k (inclP (n + 1) c) (inclP n y) := by
  rw [coefB_apply, coefB_apply, map_add, map_sum, h, ← derivL_inclL]
  refine congrArg₂ _ (Finset.sum_congr rfl fun j _ => ?_) rfl
  rw [h, ← derivL_inclL]
  rfl

lemma inclL_acB (hn : 2 ≤ n) (c : Pair (n + 2)) (y : Pair (n + 1)) :
    inclL n (acB (le_succ_two hn) c y) = acB hn (inclP (n + 1) c) (inclP n y) := by
  rw [acB_apply, acB_apply, map_add, map_sum, map_sum]
  refine congrArg₂ _ (Finset.sum_congr rfl fun k _ => ?_) (Finset.sum_congr rfl fun k _ => ?_)
  · rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inclL_rieszL, inclL_prodL hn]
    rfl
  · exact inclL_coefB (inclL_invGradL hn k) k c y

lemma inclL_presB (hn : 2 ≤ n) (c : Pair (n + 2)) (y : Pair (n + 1)) :
    inclL n (presB (le_succ_two hn) c y) = presB hn (inclP (n + 1) c) (inclP n y) := by
  rw [presB_apply, presB_apply, map_sub, map_neg, map_add, map_sum, inclL_acB hn, inclL_prodL hn]
  refine congrArg₂ _ (congrArg _ (congrArg₂ _ (Finset.sum_congr rfl fun j _ => ?_) rfl)) rfl
  rw [inclL_prodL hn]
  rfl

lemma inclP_fluxB (hn : 2 ≤ n) (j : Fin 3) (c : Pair (n + 2)) (y : Pair (n + 1)) :
    inclP n (fluxB (le_succ_two hn) j c y) = fluxB hn j (inclP (n + 1) c) (inclP n y) := by
  refine pair_ext (fun k => ?_) ?_
  · rw [inclP_fst, fluxB_fst, fluxB_fst, map_sub, inclL_prodL hn, ← inclL_acB hn]
    split_ifs
    · rfl
    · rw [map_zero]; rfl
  · rw [inclP_snd, fluxB_snd, fluxB_snd, inclL_prodL hn]
    rfl

lemma inclP_srcB (hn : 2 ≤ n) (c : Pair (n + 2)) (y : Pair (n + 1)) :
    inclP n (srcB (le_succ_two hn) c y) = srcB hn (inclP (n + 1) c) (inclP n y) := by
  refine pair_ext (fun k => ?_) ?_
  · rw [inclP_fst, srcB_fst, srcB_fst, map_neg, inclL_coefB (inclL_prodL hn)]
  · rw [inclP_snd, srcB_snd, srcB_snd, map_zero]

/-! ### The drift -/

/-- The first-order terms of the backward equations with the pressure, `H^{n+1} → H^n`. -/
noncomputable def drift (hn : 2 ≤ n) (c : Pair (n + 2)) (y : Pair (n + 1)) : Pair n :=
  ∑ j : Fin 3, derivP n j (fluxB (le_succ_two hn) j c y) + srcB hn (inclP (n + 1) c) (inclP n y)

lemma drift_fst (hn : 2 ≤ n) (c : Pair (n + 2)) (y : Pair (n + 1)) (i : Fin 3) : (drift hn c y).1 i =
    ∑ j : Fin 3, derivL n j (prodL (le_succ_two hn) (inclL (n + 1) (c.1 j)) (y.1 i)) -
      derivL n i (acB (le_succ_two hn) c y) - coefB (prodL hn) i (inclP (n + 1) c) (inclP n y) := by
  have h : ∀ j : Fin 3, derivL n j (if i = j then acB (le_succ_two hn) c y else 0) =
      if i = j then derivL n i (acB (le_succ_two hn) c y) else 0 := fun j => by
    split_ifs with h
    · rw [h]
    · rw [map_zero]
  rw [drift, Prod.fst_add, Pi.add_apply, Prod.fst_sum, Finset.sum_apply, srcB_fst, ← sub_eq_add_neg]
  simp only [derivP_fst, fluxB_fst, map_sub, h, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]

lemma drift_snd (hn : 2 ≤ n) (c : Pair (n + 2)) (y : Pair (n + 1)) : (drift hn c y).2 =
    ∑ j : Fin 3, derivL n j (prodL (le_succ_two hn) (inclL (n + 1) (c.1 j)) y.2) := by
  rw [drift, Prod.snd_add, Prod.snd_sum, srcB_snd, add_zero]
  simp only [derivP_snd, fluxB_snd]

lemma continuousOn_drift (hn : 2 ≤ n) {s : Set ℝ} {c : ℝ → Pair (n + 2)} {y : ℝ → Pair (n + 1)}
    (hc : ContinuousOn c s) (hy : ContinuousOn y s) : ContinuousOn (fun r => drift hn (c r) (y r)) s := by
  have h1 : ∀ j : Fin 3, ContinuousOn (fun r => fluxB (le_succ_two hn) j (c r) (y r)) s := fun j =>
    continuousOn_bilin (fluxB (le_succ_two hn) j) hc hy
  have h2 : ContinuousOn (fun r => inclP (n + 1) (c r)) s := (inclP (n + 1)).continuous.comp_continuousOn hc
  have h3 : ContinuousOn (fun r => inclP n (y r)) s := (inclP n).continuous.comp_continuousOn hy
  have h4 : ContinuousOn (fun r => srcB hn (inclP (n + 1) (c r)) (inclP n (y r))) s :=
    continuousOn_bilin (srcB hn) h2 h3
  exact (continuousOn_finsetSum _ fun j _ => (derivP n j).continuous.comp_continuousOn (h1 j)).add h4

lemma exists_drift_bound (hn : 2 ≤ n) : ∃ C : ℝ, 0 ≤ C ∧ ∀ c y, ‖drift hn c y‖ ≤ C * ‖c‖ * ‖y‖ := by
  choose Cf hf0 hf using fun j => exists_bilin_bound (postB (derivP n j) (fluxB (le_succ_two hn) j))
  obtain ⟨Cs, hs0, hs⟩ := exists_bilin_bound (srcB hn)
  obtain ⟨C₁, h10, h1⟩ := exists_lin_bound (inclP (n + 1))
  obtain ⟨C₂, h20, h2⟩ := exists_lin_bound (inclP n)
  refine ⟨∑ j : Fin 3, Cf j + Cs * C₁ * C₂,
    add_nonneg (Finset.sum_nonneg fun j _ => hf0 j) (by positivity), fun c y => ?_⟩
  have h3 : ‖srcB hn (inclP (n + 1) c) (inclP n y)‖ ≤ Cs * C₁ * C₂ * ‖c‖ * ‖y‖ := by
    refine (hs _ _).trans ?_
    calc Cs * ‖inclP (n + 1) c‖ * ‖inclP n y‖ ≤ Cs * (C₁ * ‖c‖) * (C₂ * ‖y‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (h1 c) hs0) (h2 y) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  refine (norm_add_le _ _).trans ((add_le_add ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun j _ => hf j c y)) h3).trans (le_of_eq ?_))
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  ring

/-- `Δπ = Σ_{kj} ∂_k ∂_j (u_j w_k) - Σ_k ∂_k h_k`. -/
lemma lapL_acB (hn : 2 ≤ n + 2) (c : Pair (n + 3)) (y : Pair (n + 2)) : lapL n (acB hn c y) =
    ∑ k : Fin 3, ∑ j : Fin 3, derivL n k (derivL (n + 1) j (prodL hn (inclL (n + 2) (c.1 j)) (y.1 k))) -
      ∑ k : Fin 3, inclL n (derivL (n + 1) k (coefB (prodL hn) k c y)) := by
  rw [acB_apply, map_add, map_sum, map_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  refine congrArg₂ _ (Finset.sum_congr rfl fun k _ => ?_) (Finset.sum_congr rfl fun k _ => ?_)
  · rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => lapL_rieszL k j _
  · simp only [coefB_apply, map_add, map_sum, lapL_invGradL, neg_add, Finset.sum_neg_distrib]

/-- The drift is solenoidal. -/
lemma divP_drift (hn : 2 ≤ n) (c : Pair (n + 3)) (y : Pair (n + 2)) :
    divP n (drift (le_succ_two hn) c y) = 0 := by
  have h2 : 2 ≤ n + 2 := le_succ_two (le_succ_two hn)
  have h1 : ∀ i : Fin 3, derivL n i (coefB (prodL (le_succ_two hn)) i (inclP (n + 2) c) (inclP (n + 1) y)) =
      inclL n (derivL (n + 1) i (coefB (prodL h2) i c y)) := fun i => by
    rw [← inclL_coefB (inclL_prodL (le_succ_two hn)), derivL_inclL]
  have h3 := lapL_acB h2 c y
  rw [lapL_apply] at h3
  rw [divP_apply]
  simp only [drift_fst, map_sub, map_sum, h1, Finset.sum_sub_distrib]
  rw [h3]
  abel

end HardSphereFluctuations.Proofs.Fluctuation.BackwardFluidAux
