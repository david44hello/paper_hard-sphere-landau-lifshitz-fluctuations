-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Fluctuation.BackwardFluid.Riesz
public import HardSphereFluctuations.Proofs.Fluctuation.BackwardFluid.Duhamel
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

/-!
# Pairs `(w, φ)` in `H^n(ℝ³)⁴` and their heat flow

The velocity has the diffusivity `ν` and the temperature has the diffusivity `D`.
-/

namespace HardSphereFluctuations.Proofs.Fluctuation.BackwardFluidAux

open scoped BigOperators Topology
open MeasureTheory Set Filter
open HardSphereFluctuations.Proofs.Background HardSphereFluctuations.Proofs.Background.SobolevAlgebraAux

/-- The pairs `(w, φ)` of a vector field and a function in `H^n(ℝ³)`. -/
abbrev Pair (n : ℕ) : Type := (Fin 3 → Hs n) × Hs n

variable {m n : ℕ}

lemma pair_ext {y z : Pair n} (h1 : ∀ i, y.1 i = z.1 i) (h2 : y.2 = z.2) : y = z :=
  Prod.ext (funext h1) h2

/-- The map with `A` on the three velocity components and `B` on the temperature. -/
noncomputable def mapP (A B : Hs m →L[ℝ] Hs n) : Pair m →L[ℝ] Pair n :=
  (ContinuousLinearMap.pi fun i : Fin 3 => A.comp ((ContinuousLinearMap.proj i).comp
    (ContinuousLinearMap.fst ℝ (Fin 3 → Hs m) (Hs m)))).prod
    (B.comp (ContinuousLinearMap.snd ℝ (Fin 3 → Hs m) (Hs m)))

lemma mapP_fst (A B : Hs m →L[ℝ] Hs n) (y : Pair m) (i : Fin 3) : (mapP A B y).1 i = A (y.1 i) := rfl

lemma mapP_snd (A B : Hs m →L[ℝ] Hs n) (y : Pair m) : (mapP A B y).2 = B y.2 := rfl

lemma norm_fst_le_pair (y : Pair n) (i : Fin 3) : ‖y.1 i‖ ≤ ‖y‖ := (norm_le_pi_norm y.1 i).trans (norm_fst_le y)

lemma pair_norm_le {y : Pair n} {C : ℝ} (hC : 0 ≤ C) (h1 : ∀ i, ‖y.1 i‖ ≤ C) (h2 : ‖y.2‖ ≤ C) : ‖y‖ ≤ C :=
  norm_prod_le_iff.mpr ⟨(pi_norm_le_iff_of_nonneg hC).mpr h1, h2⟩

lemma norm_mapP_le {A B : Hs m →L[ℝ] Hs n} {C : ℝ} (hA : ‖A‖ ≤ C) (hB : ‖B‖ ≤ C) : ‖mapP A B‖ ≤ C := by
  have hC : 0 ≤ C := (norm_nonneg _).trans hA
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun y => pair_norm_le (by positivity) (fun i => ?_) ?_
  · rw [mapP_fst]
    exact (A.le_opNorm _).trans (mul_le_mul hA (norm_fst_le_pair y i) (norm_nonneg _) hC)
  · rw [mapP_snd]
    exact (B.le_opNorm _).trans (mul_le_mul hB (norm_snd_le y) (norm_nonneg _) hC)

lemma continuousOn_mapP {A B : ℝ → Hs m →L[ℝ] Hs n} {s : Set ℝ} {y : Pair m}
    (hA : ∀ f, ContinuousOn (fun r => A r f) s) (hB : ∀ f, ContinuousOn (fun r => B r f) s) :
    ContinuousOn (fun r => mapP (A r) (B r) y) s :=
  ContinuousOn.prodMk (continuousOn_pi.mpr fun i => hA (y.1 i)) (hB y.2)

/-! ### The inclusion, the derivatives, the divergence and the generator -/

/-- The inclusion `H^{n+1} → H^n` on pairs. -/
noncomputable def inclP (n : ℕ) : Pair (n + 1) →L[ℝ] Pair n := mapP (inclL n) (inclL n)

/-- The partial derivative `∂_j` on pairs. -/
noncomputable def derivP (n : ℕ) (j : Fin 3) : Pair (n + 1) →L[ℝ] Pair n := mapP (derivL n j) (derivL n j)

/-- The generator `(ν Δ, D Δ)`. -/
noncomputable def genP (ν D : ℝ) (n : ℕ) : Pair (n + 2) →L[ℝ] Pair n := mapP (ν • lapL n) (D • lapL n)

/-- The divergence of the velocity. -/
noncomputable def divP (n : ℕ) : Pair (n + 1) →L[ℝ] Hs n :=
  ∑ i : Fin 3, (derivL n i).comp ((ContinuousLinearMap.proj i).comp
    (ContinuousLinearMap.fst ℝ (Fin 3 → Hs (n + 1)) (Hs (n + 1))))

lemma inclP_fst (y : Pair (n + 1)) (i : Fin 3) : (inclP n y).1 i = inclL n (y.1 i) := rfl

lemma inclP_snd (y : Pair (n + 1)) : (inclP n y).2 = inclL n y.2 := rfl

lemma derivP_fst (j : Fin 3) (y : Pair (n + 1)) (i : Fin 3) : (derivP n j y).1 i = derivL n j (y.1 i) := rfl

lemma derivP_snd (j : Fin 3) (y : Pair (n + 1)) : (derivP n j y).2 = derivL n j y.2 := rfl

lemma genP_fst (ν D : ℝ) (y : Pair (n + 2)) (i : Fin 3) : (genP ν D n y).1 i = ν • lapL n (y.1 i) := rfl

lemma genP_snd (ν D : ℝ) (y : Pair (n + 2)) : (genP ν D n y).2 = D • lapL n y.2 := rfl

lemma divP_apply (y : Pair (n + 1)) : divP n y = ∑ i : Fin 3, derivL n i (y.1 i) := by
  simp [divP, sum_apply]

lemma derivP_inclP (j : Fin 3) (y : Pair (n + 2)) :
    derivP n j (inclP (n + 1) y) = inclP n (derivP (n + 1) j y) :=
  pair_ext (fun i => derivL_inclL j (y.1 i)) (derivL_inclL j y.2)

lemma divP_inclP (y : Pair (n + 2)) : divP n (inclP (n + 1) y) = inclL n (divP (n + 1) y) := by
  rw [divP_apply, divP_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => derivL_inclL i (y.1 i)

lemma divP_genP (ν D : ℝ) (y : Pair (n + 3)) : divP n (genP ν D (n + 1) y) = ν • lapL n (divP (n + 2) y) := by
  rw [divP_apply, divP_apply, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [genP_fst, map_smul, derivL_lapL]

/-! ### The heat flow of pairs -/

lemma norm_clm_le {M : Vec3 → ℂ} {C : ℝ} (hm : IsMultiplier M C) : ‖hm.clm m n‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hm.nonneg fun f => hm.norm_apply_le f

lemma norm_derivL_le (n : ℕ) (j : Fin 3) : ‖derivL n j‖ ≤ 1 := norm_clm_le (derivM_isMultiplier j)

/-- `S` is the heat flow of pairs, `K j r = ∂_j S_r`, and `S'` is the heat flow of the divergence. -/
structure IsPairHeat (ν D : ℝ) (S : ∀ n : ℕ, ℝ → Pair n →L[ℝ] Pair n)
    (K : ∀ n : ℕ, Fin 3 → ℝ → Pair n →L[ℝ] Pair n) (S' : ∀ n : ℕ, ℝ → Hs n →L[ℝ] Hs n) : Prop where
  heat : ∀ n, IsHeatLike ((inclP n).comp (inclP (n + 1))) (genP ν D n) (S n)
  norm_K : ∀ n, ∃ C : ℝ, 0 ≤ C ∧ ∀ j r, 0 < r → ‖K n j r‖ ≤ C * (1 + 1 / Real.sqrt r)
  cont_K : ∀ n j y, ContinuousOn (fun r => K n j r y) (Ioi 0)
  incl_S : ∀ n r, 0 ≤ r → ∀ y, inclP n (S (n + 1) r y) = S n r (inclP n y)
  K_incl : ∀ n j r, 0 < r → ∀ y, K n j r (inclP n y) = S n r (derivP n j y)
  incl_K : ∀ n j r, 0 < r → ∀ y, inclP n (K (n + 1) j r y) = K n j r (inclP n y)
  div_S : ∀ n r, 0 ≤ r → ∀ y, divP n (S (n + 1) r y) = S' n r (divP n y)

lemma exists_pairHeat {ν D : ℝ} (hν : 0 < ν) (hD : 0 < D) : ∃ S K S', IsPairHeat ν D S K S' := by
  obtain ⟨S₁, G₁, h₁⟩ := exists_heatFlow hν
  obtain ⟨S₂, G₂, h₂⟩ := exists_heatFlow hD
  choose z₁ c₁ a₁ s₁ g₁ gc₁ gi₁ si₁ sd₁ _ sh₁ using h₁
  choose z₂ c₂ a₂ s₂ g₂ gc₂ gi₂ si₂ sd₂ _ sh₂ using h₂
  have hgain : ∀ {S : ∀ n : ℕ, ℝ → Hs n →L[ℝ] Hs n} {G : ∀ n : ℕ, ℝ → Hs n →L[ℝ] Hs (n + 1)},
      (∀ n r, 0 < r → ∀ f, inclL n (G n r f) = S n r f) →
      (∀ n r, 0 ≤ r → ∀ f, inclL n (S (n + 1) r f) = S n r (inclL n f)) →
      (∀ n r, 0 ≤ r → ∀ (j : Fin 3) (f), derivL n j (S (n + 1) r f) = S n r (derivL n j f)) →
      ∀ n j r, 0 < r → ∀ f, derivL n j (G n r (inclL n f)) = S n r (derivL n j f) := by
    intro S G hi hs hd n j r hr f
    have h : G n r (inclL n f) = S (n + 1) r f :=
      inclL_injective (by rw [hi n r hr, hs n r hr.le])
    rw [h, hd n r hr.le]
  have hcons : ∀ {S : ∀ n : ℕ, ℝ → Hs n →L[ℝ] Hs n} {G : ∀ n : ℕ, ℝ → Hs n →L[ℝ] Hs (n + 1)},
      (∀ n r, 0 < r → ∀ f, inclL n (G n r f) = S n r f) →
      (∀ n r, 0 ≤ r → ∀ f, inclL n (S (n + 1) r f) = S n r (inclL n f)) →
      (∀ n r, 0 ≤ r → ∀ (j : Fin 3) (f), derivL n j (S (n + 1) r f) = S n r (derivL n j f)) →
      ∀ n j r, 0 < r → ∀ f, inclL n (derivL (n + 1) j (G (n + 1) r f)) = derivL n j (G n r (inclL n f)) := by
    intro S G hi hs hd n j r hr f
    rw [hgain hi hs hd n j r hr, ← derivL_inclL, hi (n + 1) r hr, hd n r hr.le]
  refine ⟨fun n r => mapP (S₁ n r) (S₂ n r),
    fun n j r => mapP ((derivL n j).comp (G₁ n r)) ((derivL n j).comp (G₂ n r)), S₁, ?_⟩
  refine ⟨fun n => ⟨fun y => pair_ext (fun i => z₁ n _) (z₂ n _), fun r hr => norm_mapP_le (c₁ n r hr) (c₂ n r hr),
      fun r s hr hs y => pair_ext (fun i => a₁ n r s hr hs _) (a₂ n r s hr hs _),
      fun y => continuousOn_mapP (s₁ n) (s₂ n), fun y r hr => ?_⟩, fun n => ?_,
    fun n j y => continuousOn_mapP (fun f => (derivL n j).continuous.comp_continuousOn (gc₁ n f))
      (fun f => (derivL n j).continuous.comp_continuousOn (gc₂ n f)),
    fun n r hr y => pair_ext (fun i => si₁ n r hr _) (si₂ n r hr _),
    fun n j r hr y => pair_ext (fun i => hgain gi₁ si₁ sd₁ n j r hr _) (hgain gi₂ si₂ sd₂ n j r hr _),
    fun n j r hr y => pair_ext (fun i => hcons gi₁ si₁ sd₁ n j r hr _) (hcons gi₂ si₂ sd₂ n j r hr _),
    fun n r hr y => ?_⟩
  · refine HasDerivWithinAt.prodMk (hasDerivWithinAt_pi.mpr fun i => ?_) ?_
    · have h := sh₁ n (y.1 i) r hr
      rw [← lapL_apply] at h
      exact h
    · have h := sh₂ n y.2 r hr
      rw [← lapL_apply] at h
      exact h
  · obtain ⟨C₁, hC₁, hg₁⟩ := g₁ n
    obtain ⟨C₂, hC₂, hg₂⟩ := g₂ n
    refine ⟨max C₁ C₂, hC₁.trans (le_max_left _ _), fun j r hr => ?_⟩
    have hpos : 0 ≤ 1 + 1 / Real.sqrt r := by positivity
    have hcomp : ∀ {C : ℝ} {A : Hs n →L[ℝ] Hs (n + 1)}, ‖A‖ ≤ C * (1 + 1 / Real.sqrt r) → C ≤ max C₁ C₂ →
        ‖(derivL n j).comp A‖ ≤ max C₁ C₂ * (1 + 1 / Real.sqrt r) := fun hA hC =>
      (ContinuousLinearMap.opNorm_comp_le _ _).trans (((mul_le_of_le_one_left (norm_nonneg _)
        (norm_derivL_le n j)).trans hA).trans (mul_le_mul_of_nonneg_right hC hpos))
    exact norm_mapP_le (hcomp (hg₁ r hr) (le_max_left _ _)) (hcomp (hg₂ r hr) (le_max_right _ _))
  · rw [divP_apply, divP_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ => sd₁ n r hr i (y.1 i)

end HardSphereFluctuations.Proofs.Fluctuation.BackwardFluidAux
