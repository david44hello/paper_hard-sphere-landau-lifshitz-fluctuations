-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Fluctuation.BackwardFluid.Terms

@[expose] public section

/-!
# The backward evolution in all spaces `H^n`, `n ≥ 2`

A solution is a family of curves, one in every `H^n`, that agree under the inclusions. In the reversed time `r = t - s`
it solves an integral equation with a kernel of size `(r - s)^{-1/2}` in every `H^n`.
-/

namespace HardSphereFluctuations.Proofs.Fluctuation.BackwardFluidAux

open scoped BigOperators Topology
open MeasureTheory Set Filter
open HardSphereFluctuations.Proofs.Background HardSphereFluctuations.Proofs.Background.SobolevAlgebraAux

/-- The background `(u, θ)` as continuous curves in all `H^n` that agree under the inclusions. -/
structure IsCoefCurve (T : ℝ) (c : ∀ n : ℕ, ℝ → Pair n) : Prop where
  cont : ∀ n, ContinuousOn (c n) (Icc 0 T)
  incl : ∀ n, 2 ≤ n → ∀ s ∈ Icc 0 T, inclP n (c (n + 1) s) = c n s

/-- `Z` solves `-∂_s Z = (ν Δ, D Δ) Z + drift(c, Z)` on `[0, t]` in every `H^n`, `n ≥ 2`. -/
structure IsSol (ν D t : ℝ) (c Z : ∀ n : ℕ, ℝ → Pair n) : Prop where
  incl : ∀ n, 2 ≤ n → ∀ s ∈ Icc 0 t, inclP n (Z (n + 1) s) = Z n s
  deriv : ∀ n (hn : 2 ≤ n), ∀ s ∈ Icc 0 t, HasDerivWithinAt (Z n)
    (-(genP ν D n (Z (n + 2) s) + drift hn (c (n + 2) s) (Z (n + 1) s))) (Icc 0 t) s

variable {ν D T : ℝ} {S : ∀ n : ℕ, ℝ → Pair n →L[ℝ] Pair n} {K : ∀ n : ℕ, Fin 3 → ℝ → Pair n →L[ℝ] Pair n}
  {S' : ∀ n : ℕ, ℝ → Hs n →L[ℝ] Hs n} {c : ∀ n : ℕ, ℝ → Pair n} {n : ℕ}

lemma reverse_mem {t s : ℝ} (hs : s ∈ Icc 0 t) : t - s ∈ Icc 0 t :=
  ⟨sub_nonneg.mpr hs.2, sub_le_self t hs.1⟩

lemma reverse_mem' {t T s : ℝ} (htT : t ≤ T) (hs : s ∈ Icc 0 t) : t - s ∈ Icc 0 T :=
  ⟨(reverse_mem hs).1, (reverse_mem hs).2.trans htT⟩

lemma continuousOn_reverse {X : Type} [TopologicalSpace X] {t T : ℝ} (htT : t ≤ T) {f : ℝ → X}
    (hf : ContinuousOn f (Icc 0 T)) : ContinuousOn (fun s => f (t - s)) (Icc 0 t) :=
  hf.comp (continuous_const.sub continuous_id).continuousOn fun _ hs => reverse_mem' htT hs

lemma integral_congr_open {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f g : ℝ → X} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ s ∈ Ioo 0 r, f s = g s) : ∫ s in (0 : ℝ)..r, f s = ∫ s in (0 : ℝ)..r, g s := by
  rw [intervalIntegral.integral_of_le hr, intervalIntegral.integral_of_le hr, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo h

lemma exists_opNorm_bound {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {A : ℝ → E →L[ℝ] F} {t : ℝ} (hA : ContinuousOn A (Icc 0 t)) :
    ∃ b : ℝ, ∀ s ∈ Icc 0 t, ‖A s‖ ≤ b := isCompact_Icc.exists_bound_of_continuousOn hA

/-! ### The kernel at the order `n` -/

/-- The flux operators in the reversed time. -/
noncomputable def fluxOp (hn : 2 ≤ n) (c : ∀ n : ℕ, ℝ → Pair n) (t : ℝ) (j : Fin 3) (s : ℝ) :
    Pair n →L[ℝ] Pair n := fluxB hn j (c (n + 1) (t - s))

/-- The operators of order zero in the reversed time. -/
noncomputable def srcOp (hn : 2 ≤ n) (c : ∀ n : ℕ, ℝ → Pair n) (t s : ℝ) : Pair n →L[ℝ] Pair n :=
  srcB hn (c (n + 1) (t - s))

/-- `y` solves the integral equation at the order `n` with the initial value `y₀`. -/
structure IsMildAt (S : ∀ n : ℕ, ℝ → Pair n →L[ℝ] Pair n) (K : ∀ n : ℕ, Fin 3 → ℝ → Pair n →L[ℝ] Pair n)
    (hn : 2 ≤ n) (c : ∀ n : ℕ, ℝ → Pair n) (t : ℝ) (y₀ : Pair n) (y : ℝ → Pair n) : Prop where
  cont : ContinuousOn y (Icc 0 t)
  eq : ∀ r ∈ Icc 0 t, y r = S n r y₀ + ∫ s in (0 : ℝ)..r,
    volterraKernel (S n) (K n) (fluxOp hn c t) (srcOp hn c t) r s (y s)

lemma exists_kernelData (H : IsPairHeat ν D S K S') (hc : IsCoefCurve T c) (hn : 2 ≤ n) :
    ∃ C b : ℝ, 0 ≤ C ∧ 0 ≤ b ∧ ∀ t ∈ Icc 0 T,
      IsKernelData t C b (S n) (K n) (fluxOp hn c t) (srcOp hn c t) := by
  obtain ⟨C, hC, hK⟩ := H.norm_K n
  have h1 : ∀ j : Fin 3, ContinuousOn (fun s => fluxB hn j (c (n + 1) s)) (Icc 0 T) := fun j =>
    (fluxB hn j).continuous.comp_continuousOn (hc.cont (n + 1))
  have h2 : ContinuousOn (fun s => srcB hn (c (n + 1) s)) (Icc 0 T) :=
    (srcB hn).continuous.comp_continuousOn (hc.cont (n + 1))
  choose b₁ hb₁ using fun j => exists_opNorm_bound (h1 j)
  obtain ⟨b₂, hb₂⟩ := exists_opNorm_bound h2
  have hle : ∀ j, b₁ j ≤ ∑ j : Fin 3, |b₁ j| + |b₂| := fun j =>
    (le_abs_self _).trans ((Finset.single_le_sum (f := fun j => |b₁ j|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ j)).trans (le_add_of_nonneg_right (abs_nonneg _)))
  have hle₂ : b₂ ≤ ∑ j : Fin 3, |b₁ j| + |b₂| :=
    (le_abs_self _).trans (le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => abs_nonneg _))
  refine ⟨C, ∑ j : Fin 3, |b₁ j| + |b₂|, hC, by positivity, fun t ht => ?_⟩
  exact ⟨(H.heat n).norm_le, (H.heat n).cont, hK, H.cont_K n,
    fun j s hs => (hb₁ j _ (reverse_mem' ht.2 hs)).trans (hle j), fun j => continuousOn_reverse ht.2 (h1 j),
    fun s hs => (hb₂ _ (reverse_mem' ht.2 hs)).trans hle₂, continuousOn_reverse ht.2 h2⟩

/-- Solutions, bound and uniqueness at one order, uniformly in the terminal time. -/
theorem exists_levelBound (H : IsPairHeat ν D S K S') (hT : 0 < T) (hc : IsCoefCurve T c) (hn : 2 ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ y₀ : Pair n, (∃ y, IsMildAt S K hn c t y₀ y) ∧
      (∀ y, IsMildAt S K hn c t y₀ y → ∀ r ∈ Icc 0 t, ‖y r‖ ≤ C * ‖y₀‖) ∧
      ∀ y z, IsMildAt S K hn c t y₀ y → IsMildAt S K hn c t y₀ z → ∀ r ∈ Icc 0 t, y r = z r := by
  obtain ⟨C, b, hC, hb, hdata⟩ := exists_kernelData H hc hn
  obtain ⟨C', hC', h⟩ := exists_volterraBound (X := Pair n) hT hC hb
  refine ⟨C', hC', fun t ht y₀ => ?_⟩
  obtain ⟨⟨y, hy1, hy2⟩, h2, h3⟩ := h t ht _ _ _ _ (hdata t ht) (fun r => S n r y₀)
    (((H.heat n).cont y₀).mono fun r hr => hr.1)
  refine ⟨⟨y, hy1, hy2⟩, fun y hy => h2 y hy.cont hy.eq _ fun r hr => ?_,
    fun y z hy hz => h3 y z hy.cont hz.cont hy.eq hz.eq⟩
  exact ((S n r).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) ((H.heat n).norm_le r hr.1))

/-- A mild solution at the order `n + 1` is one at the order `n`. -/
lemma IsMildAt.incl (H : IsPairHeat ν D S K S') (hc : IsCoefCurve T c) (hn : 2 ≤ n) {t : ℝ} (ht : t ∈ Icc 0 T)
    {y₀ : Pair (n + 1)} {y : ℝ → Pair (n + 1)} (hy : IsMildAt S K (le_succ_two hn) c t y₀ y) :
    IsMildAt S K hn c t (inclP n y₀) (fun r => inclP n (y r)) := by
  refine ⟨(inclP n).continuous.comp_continuousOn hy.cont, fun r hr => ?_⟩
  obtain ⟨C, b, hC, hb, hdata⟩ := exists_kernelData H hc (le_succ_two hn)
  rw [hy.eq r hr, map_add, H.incl_S n r hr.1,
    ← ContinuousLinearMap.intervalIntegral_comp_comm _ ((hdata t ht).intervalIntegrable hC hb hy.cont hr)]
  refine congrArg _ (integral_congr_open hr.1 fun s hs => ?_)
  have hs' : s ∈ Icc 0 t := ⟨hs.1.le, hs.2.le.trans hr.2⟩
  have hrs : 0 < r - s := sub_pos.mpr hs.2
  have hci := hc.incl (n + 1) (le_succ_two hn) (t - s) (reverse_mem' ht.2 hs')
  rw [volterraKernel_apply, volterraKernel_apply, map_add, map_sum, H.incl_S n _ hrs.le]
  refine congrArg₂ _ (Finset.sum_congr rfl fun j _ => ?_) ?_
  · rw [H.incl_K n j _ hrs, fluxOp, inclP_fluxB hn, hci]
    rfl
  · rw [srcOp, inclP_srcB hn, hci]
    rfl

/-- The kernel applied to a more regular element. -/
lemma volterraKernel_incl (H : IsPairHeat ν D S K S') (hc : IsCoefCurve T c) (hn : 2 ≤ n) {t r s : ℝ}
    (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 t) (hsr : s < r) (y : Pair (n + 1)) :
    volterraKernel (S n) (K n) (fluxOp hn c t) (srcOp hn c t) r s (inclP n y) =
      S n (r - s) (drift hn (c (n + 2) (t - s)) y) := by
  have hrs : 0 < r - s := sub_pos.mpr hsr
  have hci := hc.incl (n + 1) (le_succ_two hn) (t - s) (reverse_mem' ht.2 hs)
  rw [volterraKernel_apply, drift, map_add, map_sum, hci]
  refine congrArg₂ _ (Finset.sum_congr rfl fun j _ => ?_) rfl
  rw [fluxOp, ← hci, ← inclP_fluxB hn, H.K_incl n j _ hrs]

/-! ### Solutions at all orders -/

/-- A solution in the reversed time satisfies the smooth form of the integral equation. -/
lemma IsSol.mild (H : IsPairHeat ν D S K S') (hc : IsCoefCurve T c) {t : ℝ} (ht : t ∈ Icc 0 T)
    {Z : ∀ n : ℕ, ℝ → Pair n} (hZ : IsSol ν D t c Z) (hn : 2 ≤ n) : ∀ r ∈ Icc 0 t, Z n (t - r) =
      S n r (Z n t) + ∫ s in (0 : ℝ)..r, S n (r - s) (drift hn (c (n + 2) (t - s)) (Z (n + 1) (t - s))) := by
  have hZc : ∀ m, 2 ≤ m → ContinuousOn (Z m) (Icc 0 t) := fun m hm s hs =>
    (hZ.deriv m hm s hs).continuousWithinAt
  have hf : ContinuousOn (fun s => drift hn (c (n + 2) (t - s)) (Z (n + 1) (t - s))) (Icc 0 t) :=
    continuousOn_drift hn (continuousOn_reverse ht.2 (hc.cont _))
      (continuousOn_reverse le_rfl (hZc _ (le_succ_two hn)))
  have key := (H.heat n).mild_of_strong (v := fun r => Z n (t - r)) (Y := fun r => Z (n + 2) (t - r))
    (fun s hs => ?_) (fun s hs => ?_) hf
  · simpa only [sub_zero] using key
  · have h1 := hZ.incl n hn (t - s) (reverse_mem hs)
    have h2 := hZ.incl (n + 1) (le_succ_two hn) (t - s) (reverse_mem hs)
    rw [ContinuousLinearMap.comp_apply, h2, h1]
  · have h1 := hZ.deriv n hn (t - s) (reverse_mem hs)
    have h2 : HasDerivWithinAt (fun r => t - r) (-1 : ℝ) (Icc 0 t) s :=
      ((hasDerivAt_id s).const_sub t).hasDerivWithinAt
    have h3 := HasDerivWithinAt.scomp s h1 h2 fun a ha => reverse_mem ha
    rw [smul_neg, neg_smul, one_smul, neg_neg] at h3
    exact h3

lemma IsSol.isMildAt (H : IsPairHeat ν D S K S') (hc : IsCoefCurve T c) {t : ℝ} (ht : t ∈ Icc 0 T)
    {Z : ∀ n : ℕ, ℝ → Pair n} (hZ : IsSol ν D t c Z) (hn : 2 ≤ n) :
    IsMildAt S K hn c t (Z n t) (fun r => Z n (t - r)) := by
  refine ⟨continuousOn_reverse le_rfl fun s hs => (hZ.deriv n hn s hs).continuousWithinAt, fun r hr => ?_⟩
  rw [hZ.mild H hc ht hn r hr]
  refine congrArg _ (integral_congr_open hr.1 fun s hs => ?_)
  have hs' : s ∈ Icc 0 t := ⟨hs.1.le, hs.2.le.trans hr.2⟩
  rw [← volterraKernel_incl H hc hn ht hs' hs.2, hZ.incl n hn _ (reverse_mem hs')]

/-- The bound in `H^n` in terms of the terminal value. -/
theorem exists_sol_bound (H : IsPairHeat ν D S K S') (hT : 0 < T) (hc : IsCoefCurve T c) (hn : 2 ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ Z, IsSol ν D t c Z → ∀ s ∈ Icc 0 t, ‖Z n s‖ ≤ C * ‖Z n t‖ := by
  obtain ⟨C, hC, h⟩ := exists_levelBound H hT hc hn
  refine ⟨C, hC, fun t ht Z hZ s hs => ?_⟩
  have h1 := (h t ht (Z n t)).2.1 _ (hZ.isMildAt H hc ht hn) (t - s) (reverse_mem hs)
  simpa only [sub_sub_cancel] using h1

/-- Two solutions with the same terminal value agree. -/
theorem IsSol.unique (H : IsPairHeat ν D S K S') (hT : 0 < T) (hc : IsCoefCurve T c) {t : ℝ} (ht : t ∈ Icc 0 T)
    {Z Z' : ∀ n : ℕ, ℝ → Pair n} (hZ : IsSol ν D t c Z) (hZ' : IsSol ν D t c Z') (hn : 2 ≤ n)
    (h : Z n t = Z' n t) : ∀ s ∈ Icc 0 t, Z n s = Z' n s := by
  intro s hs
  obtain ⟨C, _, h1⟩ := exists_levelBound H hT hc hn
  have h2 := hZ'.isMildAt H hc ht hn
  rw [← h] at h2
  have h3 := (h1 t ht (Z n t)).2.2 _ _ (hZ.isMildAt H hc ht hn) h2 (t - s) (reverse_mem hs)
  simpa only [sub_sub_cancel] using h3

/-- The velocity stays solenoidal. -/
theorem IsSol.divergence (H : IsPairHeat ν D S K S') (hc : IsCoefCurve T c) {t : ℝ} (ht : t ∈ Icc 0 T)
    {Z : ∀ n : ℕ, ℝ → Pair n} (hZ : IsSol ν D t c Z) (hn : 2 ≤ n) (h : divP n (Z (n + 1) t) = 0) :
    ∀ s ∈ Icc 0 t, divP n (Z (n + 1) s) = 0 := by
  intro s hs
  have hr := reverse_mem hs
  have h1 := hZ.mild H hc ht (le_succ_two hn) (t - s) hr
  have hf : ContinuousOn (fun s => drift (le_succ_two hn) (c (n + 3) (t - s)) (Z (n + 2) (t - s)))
      (Icc 0 (t - s)) :=
    (continuousOn_drift _ (continuousOn_reverse ht.2 (hc.cont _)) (continuousOn_reverse le_rfl fun s hs =>
      (hZ.deriv (n + 2) (le_succ_two (le_succ_two hn)) s hs).continuousWithinAt)).mono
      (Icc_subset_Icc_right hr.2)
  have h2 : ∀ r ∈ Ioo 0 (t - s), divP n (S (n + 1) (t - s - r)
      (drift (le_succ_two hn) (c (n + 3) (t - r)) (Z (n + 2) (t - r)))) = 0 := fun r hr => by
    rw [H.div_S n _ (sub_nonneg.mpr hr.2.le), divP_drift hn, map_zero]
  rw [sub_sub_cancel] at h1
  rw [h1, map_add, H.div_S n _ hr.1, h, map_zero, zero_add,
    ← ContinuousLinearMap.intervalIntegral_comp_comm _ ((H.heat (n + 1)).intervalIntegrable_conv hr.1 hf),
    integral_congr_open hr.1 h2, intervalIntegral.integral_zero]

/-- Curves in all spaces that agree and satisfy the integral equation. -/
lemma exists_mildFamily (H : IsPairHeat ν D S K S') (hT : 0 < T) (hc : IsCoefCurve T c) {t : ℝ} (ht : t ∈ Icc 0 T)
    {y₀ : ∀ n : ℕ, Pair n} (hy₀ : ∀ n, 2 ≤ n → inclP n (y₀ (n + 1)) = y₀ n) :
    ∃ Y : ∀ n : ℕ, ℝ → Pair n, ∀ n (hn : 2 ≤ n), IsMildAt S K hn c t (y₀ n) (Y n) ∧
      ∀ s ∈ Icc 0 t, inclP n (Y (n + 1) s) = Y n s := by
  classical
  have h1 : ∀ n (hn : 2 ≤ n), ∃ y, IsMildAt S K hn c t (y₀ n) y := fun n hn => by
    obtain ⟨_, _, h⟩ := exists_levelBound H hT hc hn
    exact (h t ht (y₀ n)).1
  choose y hy using h1
  refine ⟨fun n => if hn : 2 ≤ n then y n hn else 0, fun n hn => ?_⟩
  have h2 := hy (n + 1) (le_succ_two hn)
  beta_reduce
  rw [dite_eq_left hn, dite_eq_left (le_succ_two hn)]
  refine ⟨hy n hn, ?_⟩
  obtain ⟨_, _, h⟩ := exists_levelBound H hT hc hn
  have h3 := h2.incl H hc hn ht
  rw [hy₀ n hn] at h3
  exact (h t ht (y₀ n)).2.2 _ _ h3 (hy n hn)

/-- Existence of a solution at all orders. -/
theorem exists_sol (H : IsPairHeat ν D S K S') (hT : 0 < T) (hc : IsCoefCurve T c) {t : ℝ} (ht : t ∈ Icc 0 T)
    {y₀ : ∀ n : ℕ, Pair n} (hy₀ : ∀ n, 2 ≤ n → inclP n (y₀ (n + 1)) = y₀ n) :
    ∃ Z : ∀ n : ℕ, ℝ → Pair n, IsSol ν D t c Z ∧ ∀ n, 2 ≤ n → Z n t = y₀ n := by
  obtain ⟨Y, hY⟩ := exists_mildFamily H hT hc ht hy₀
  have h0 : ∀ n, 2 ≤ n → Y n 0 = y₀ n := fun n hn => by
    rw [(hY n hn).1.eq 0 ⟨le_rfl, ht.1⟩, (H.heat n).zero, intervalIntegral.integral_same, add_zero]
  have hstrong : ∀ n (hn : 2 ≤ n), ∀ r ∈ Icc 0 t, HasDerivWithinAt (Y n)
      (genP ν D n (Y (n + 2) r) + drift hn (c (n + 2) (t - r)) (Y (n + 1) r)) (Icc 0 t) r := by
    intro n hn
    have hn1 := le_succ_two hn
    have hf : ContinuousOn (fun s => drift hn (c (n + 2) (t - s)) (Y (n + 1) s)) (Icc 0 t) :=
      continuousOn_drift hn (continuousOn_reverse ht.2 (hc.cont _)) (hY (n + 1) hn1).1.cont
    refine (H.heat n).strong_of_mild (fun s hs => ?_) (hY (n + 2) (le_succ_two hn1)).1.cont hf fun r hr => ?_
    · rw [ContinuousLinearMap.comp_apply, (hY (n + 1) hn1).2 s hs, (hY n hn).2 s hs]
    · rw [(hY n hn).1.eq r hr, h0 n hn]
      refine congrArg _ (integral_congr_open hr.1 fun s hs => ?_)
      have hs' : s ∈ Icc 0 t := ⟨hs.1.le, hs.2.le.trans hr.2⟩
      rw [← volterraKernel_incl H hc hn ht hs' hs.2, (hY n hn).2 s hs']
  refine ⟨fun n s => Y n (t - s), ⟨fun n hn s hs => (hY n hn).2 _ (reverse_mem hs), fun n hn s hs => ?_⟩,
    fun n hn => by simp only [sub_self]; exact h0 n hn⟩
  have h1 := hstrong n hn (t - s) (reverse_mem hs)
  have h2 : HasDerivWithinAt (fun r => t - r) (-1 : ℝ) (Icc 0 t) s :=
    ((hasDerivAt_id s).const_sub t).hasDerivWithinAt
  have h3 := HasDerivWithinAt.scomp s h1 h2 fun a ha => reverse_mem ha
  rw [neg_smul, one_smul, sub_sub_cancel] at h3
  exact h3

end HardSphereFluctuations.Proofs.Fluctuation.BackwardFluidAux
