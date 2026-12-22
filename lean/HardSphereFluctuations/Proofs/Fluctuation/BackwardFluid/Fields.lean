-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Fluctuation.Setting
public import HardSphereFluctuations.Proofs.Fluctuation.BackwardFluid.Equations
public import HardSphereFluctuations.Proofs.Fluctuation.BackwardFluid.Evolution

@[expose] public section

/-!
# Fields as curves in `H^n`, and the backward equations as an evolution
-/

namespace HardSphereFluctuations.Proofs.Fluctuation.BackwardFluidAux

open scoped BigOperators Topology
open MeasureTheory Set Filter
open HardSphereFluctuations.Proofs.Background HardSphereFluctuations.Proofs.Background.SobolevAlgebraAux

variable {n : ℕ} {t T ν D : ℝ}

/-- The element `y` has the values `(w, φ)`. -/
def Represents (y : Pair n) (w : Vec3 → Vec3) (φ : Vec3 → ℝ) : Prop :=
  ∀ x : Vec3, (∀ i : Fin 3, (y.1 i).eval x = w x i) ∧ y.2.eval x = φ x

/-- `Y` is the field `(w, φ)` as a `C¹` curve in every `H^n`. -/
def IsPairCurve (t : ℝ) (w : ℝ → Vec3 → Vec3) (φ : ℝ → Vec3 → ℝ) (Y : ∀ n : ℕ, ℝ → Pair n) : Prop :=
  ∀ n, ContDiffOn ℝ 1 (Y n) (Icc 0 t) ∧ ∀ s ∈ Icc 0 t, Represents (Y n s) (w s) (φ s)

lemma Represents.ext (hn : 2 ≤ n) {y z : Pair n} {w : Vec3 → Vec3} {φ : Vec3 → ℝ} (hy : Represents y w φ)
    (hz : Represents z w φ) : y = z :=
  pair_ext (fun i => eval_inj hn fun x => ((hy x).1 i).trans ((hz x).1 i).symm)
    (eval_inj hn fun x => (hy x).2.trans (hz x).2.symm)

lemma Represents.incl {y : Pair (n + 1)} {w : Vec3 → Vec3} {φ : Vec3 → ℝ} (hy : Represents y w φ) :
    Represents (inclP n y) w φ := fun x =>
  ⟨fun i => by rw [inclP_fst, eval_inclL, (hy x).1 i], by rw [inclP_snd, eval_inclL, (hy x).2]⟩

lemma Represents.vel {y : Pair n} {w : Vec3 → Vec3} {φ : Vec3 → ℝ} (hy : Represents y w φ) (i : Fin 3) :
    (fun x => w x i) = (y.1 i).eval := funext fun x => ((hy x).1 i).symm

lemma Represents.temp {y : Pair n} {w : Vec3 → Vec3} {φ : Vec3 → ℝ} (hy : Represents y w φ) :
    φ = y.2.eval := funext fun x => (hy x).2.symm

lemma Represents.divP (hn : 2 ≤ n) {y : Pair (n + 1)} {w : Vec3 → Vec3} {φ : Vec3 → ℝ} (hy : Represents y w φ)
    (h : ∀ x : Vec3, ∑ i : Fin 3, gradScalar3D (fun y => w y i) x i = 0) : divP n y = 0 := by
  refine eval_inj hn fun x => ?_
  rw [divP_apply, eval_sum hn, eval_zero hn, ← h x]
  exact Finset.sum_congr rfl fun i _ => by rw [hy.vel i, gradScalar3D_eval hn]

lemma exists_represents {w : Vec3 → Vec3} {φ : Vec3 → ℝ} {N : ℝ} (h : PairSize n w φ N) :
    ∃ y : Pair n, Represents y w φ ∧ ‖y‖ ≤ N := by
  obtain ⟨h1, r, hr, hrN⟩ := h
  choose f hf hfN using h1
  exact ⟨(f, r), fun x => ⟨fun i => hf i x, hr x⟩, pair_norm_le ((norm_nonneg _).trans hrN) hfN hrN⟩

lemma Represents.pairSize {y : Pair n} {w : Vec3 → Vec3} {φ : Vec3 → ℝ} (hy : Represents y w φ) {N : ℝ}
    (hN : ‖y‖ ≤ N) : PairSize n w φ N :=
  ⟨fun i => ⟨y.1 i, fun x => (hy x).1 i, (norm_fst_le_pair y i).trans hN⟩, y.2, fun x => (hy x).2,
    (norm_snd_le y).trans hN⟩

lemma PairSize.nonneg {w : Vec3 → Vec3} {φ : Vec3 → ℝ} {N : ℝ} (h : PairSize n w φ N) : 0 ≤ N := by
  obtain ⟨_, r, _, hr⟩ := h
  exact (norm_nonneg r).trans hr

lemma exists_pairCurve {w : ℝ → Vec3 → Vec3} {φ : ℝ → Vec3 → ℝ}
    (hw : ∀ i : Fin 3, IsSobolevCurve t fun s x => w s x i) (hφ : IsSobolevCurve t φ) :
    ∃ Y, IsPairCurve t w φ Y := by
  choose U hU hUe using fun (n : ℕ) (i : Fin 3) => hw i n
  choose V hV hVe using hφ
  exact ⟨fun n s => (fun i => U n i s, V n s), fun n => ⟨(contDiffOn_pi.mpr fun i => hU n i).prodMk (hV n),
    fun s hs x => ⟨fun i => hUe n i s hs x, hVe n s hs x⟩⟩⟩

lemma IsPairCurve.isCoefCurve {w : ℝ → Vec3 → Vec3} {φ : ℝ → Vec3 → ℝ} {Y : ∀ n : ℕ, ℝ → Pair n}
    (h : IsPairCurve t w φ Y) : IsCoefCurve t Y where
  cont n := (h n).1.continuousOn
  incl n hn s hs := ((h (n + 1)).2 s hs).incl.ext hn ((h n).2 s hs)

/-- It suffices to have the curves in `H^n` for `n ≥ 2`. -/
lemma isSobolevCurve_of_two_le {f : ℝ → Vec3 → ℝ} (h : ∀ n, 2 ≤ n → ∃ U : ℝ → Hs n, ContDiffOn ℝ 1 U (Icc 0 t) ∧
    ∀ s ∈ Icc 0 t, ∀ x : Vec3, (U s).eval x = f s x) : IsSobolevCurve t f := by
  have hdown : ∀ n, (∃ U : ℝ → Hs (n + 1), ContDiffOn ℝ 1 U (Icc 0 t) ∧
      ∀ s ∈ Icc 0 t, ∀ x : Vec3, (U s).eval x = f s x) → ∃ U : ℝ → Hs n, ContDiffOn ℝ 1 U (Icc 0 t) ∧
      ∀ s ∈ Icc 0 t, ∀ x : Vec3, (U s).eval x = f s x := fun n ⟨U, hU, he⟩ =>
    ⟨fun s => inclL n (U s), (inclL n).contDiff.comp_contDiffOn hU, fun s hs x => by
      rw [eval_inclL, he s hs x]⟩
  intro n
  match n with
  | 0 => exact hdown 0 (hdown 1 (h 2 le_rfl))
  | 1 => exact hdown 1 (h 2 le_rfl)
  | n + 2 => exact h (n + 2) (Nat.le_add_left 2 n)

/-! ### From the equations to the evolution -/

section Forward

variable {u w : ℝ → Vec3 → Vec3} {θ φ : ℝ → Vec3 → ℝ} {c Z : ∀ n : ℕ, ℝ → Pair n}

/-- The background curves are solenoidal. -/
def IsDivFree (T : ℝ) (c : ∀ n : ℕ, ℝ → Pair n) : Prop := ∀ n, 2 ≤ n → ∀ s ∈ Icc 0 T, divP n (c (n + 1) s) = 0

variable {w₁ : Vec3 → Vec3} {φ₁ : Vec3 → ℝ} {z : BackwardPair} {Q : ∀ n : ℕ, ℝ → Hs n}

/-- The time derivative of the curve in `H^n`, with a pressure that is not yet identified. -/
lemma exists_curve_deriv (ht : 0 < t) (htT : t ≤ T) (hc : IsPairCurve T u θ c) (hcd : IsDivFree T c)
    (hz : IsBackwardFluid ν D u θ t w₁ φ₁ z) (hZ : IsPairCurve t z.w z.φ Z)
    (hQ : ∀ n, ∀ s ∈ Icc 0 t, ∀ x : Vec3, (Q n s).eval x = z.q s x) (hn : 2 ≤ n) {s : ℝ} (hs : s ∈ Icc 0 t) :
    ∃ Z' : Pair n, HasDerivWithinAt (Z n) Z' (Icc 0 t) s ∧
      (∀ i : Fin 3, Z'.1 i = -((genP ν D n (Z (n + 2) s) + drift hn (c (n + 2) s) (Z (n + 1) s)).1 i +
        derivL n i (Q (n + 1) s - presB (le_succ_two hn) (c (n + 2) s) (Z (n + 1) s)))) ∧
      Z'.2 = -(genP ν D n (Z (n + 2) s) + drift hn (c (n + 2) s) (Z (n + 1) s)).2 := by
  have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans htT⟩
  have hd := ((hZ n).1.differentiableOn one_ne_zero s hs).hasDerivWithinAt
  have hu := uniqueDiffOn_Icc ht s hs
  have hcs := (hc (n + 2)).2 s hsT
  have hZs := (hZ (n + 2)).2 s hs
  have hdiv := hcd (n + 1) (le_succ_two hn) s hsT
  have hi := hZ.isCoefCurve.incl (n + 1) (le_succ_two hn) s hs
  have hq : z.q s = (Q (n + 1) s).eval := funext fun x => (hQ (n + 1) s hs x).symm
  refine ⟨_, hd, fun i => eval_inj hn fun x => ?_, eval_inj hn fun x => ?_⟩
  · have h1 := ((evalL hn x).comp (velC n i)).hasFDerivAt.comp_hasDerivWithinAt s hd
    have h2 : HasDerivWithinAt (fun r => z.w r x i) _ (Icc 0 t) s :=
      h1.congr (fun r hr => (((hZ n).2 r hr x).1 i).symm) (((hZ n).2 s hs x).1 i).symm
    have h3 := hu.eq_deriv _ h2 (hz.velocity s hs x i)
    have h4 := velocity_eval hn x ν D hdiv (Z (n + 2) s) (Q (n + 1) s) i
    rw [hi] at h4
    rw [eval_neg hn, ← h4]
    refine h3.trans ?_
    simp only [hZs.vel, hZs.temp, hq, ← (hcs x).1, ← (hcs x).2]
  · have h1 := ((evalL hn x).comp (tempC n)).hasFDerivAt.comp_hasDerivWithinAt s hd
    have h2 : HasDerivWithinAt (fun r => z.φ r x) _ (Icc 0 t) s :=
      h1.congr (fun r hr => ((hZ n).2 r hr x).2.symm) ((hZ n).2 s hs x).2.symm
    have h3 := hu.eq_deriv _ h2 (hz.temperature s hs x)
    have h4 := temperature_eval hn x ν D hdiv (Z (n + 2) s)
    rw [hi] at h4
    rw [eval_neg hn, ← h4]
    refine h3.trans ?_
    have h5 : u s x = fun j => ((c (n + 2) s).1 j).eval x := funext fun j => ((hcs x).1 j).symm
    rw [h5, hZs.temp]

lemma isDivFree_of_backward (hz : IsBackwardFluid ν D u θ t w₁ φ₁ z) (hZ : IsPairCurve t z.w z.φ Z) :
    IsDivFree t Z := fun n hn s hs => ((hZ (n + 1)).2 s hs).divP hn (hz.divergence_free s hs)

/-- The pressure is determined in high orders. -/
lemma pressure_eq_high (ht : 0 < t) (htT : t ≤ T) (hc : IsPairCurve T u θ c) (hcd : IsDivFree T c)
    (hz : IsBackwardFluid ν D u θ t w₁ φ₁ z) (hZ : IsPairCurve t z.w z.φ Z)
    (hQ : ∀ n, ∀ s ∈ Icc 0 t, ∀ x : Vec3, (Q n s).eval x = z.q s x) (hn : 2 ≤ n) {s : ℝ} (hs : s ∈ Icc 0 t) :
    Q (n + 2) s = presB (le_succ_two (le_succ_two hn)) (c (n + 3) s) (Z (n + 2) s) := by
  have hdZ := isDivFree_of_backward hz hZ
  obtain ⟨Z', h1, h2, _⟩ := exists_curve_deriv ht htT hc hcd hz hZ hQ (le_succ_two hn) hs
  have h3 := (divP n).hasFDerivAt.comp_hasDerivWithinAt s h1
  have h4 : HasDerivWithinAt (fun _ : ℝ => (0 : Hs n)) (divP n Z') (Icc 0 t) s :=
    h3.congr (fun r hr => (hdZ n hn r hr).symm) (hdZ n hn s hs).symm
  have h5 : divP n Z' = 0 := (uniqueDiffOn_Icc ht s hs).eq_deriv _ h4 (hasDerivWithinAt_const s _ _)
  have h6 : divP n (genP ν D (n + 1) (Z (n + 3) s)) = 0 := by
    rw [divP_genP, hdZ (n + 2) (le_succ_two (le_succ_two hn)) s hs, map_zero, smul_zero]
  have h7 : divP n (genP ν D (n + 1) (Z (n + 3) s) +
      drift (le_succ_two hn) (c (n + 3) s) (Z (n + 2) s)) = 0 := by
    rw [map_add, h6, divP_drift hn, add_zero]
  rw [divP_apply] at h5 h7
  simp only [h2, map_neg, map_add, Finset.sum_neg_distrib, Finset.sum_add_distrib] at h5 h7
  rw [neg_eq_zero, Prod.fst_add] at h5
  simp only [Pi.add_apply, map_add, Finset.sum_add_distrib, Prod.fst_add] at h5 h7
  rw [h7, zero_add, ← lapL_apply] at h5
  exact sub_eq_zero.mp (lapL_injective (h5.trans (map_zero _).symm))

/-- The pressure is determined at all orders `n ≥ 2`. -/
lemma pressure_eq (ht : 0 < t) (htT : t ≤ T) (hc : IsPairCurve T u θ c) (hcd : IsDivFree T c)
    (hz : IsBackwardFluid ν D u θ t w₁ φ₁ z) (hZ : IsPairCurve t z.w z.φ Z)
    (hQ : ∀ n, ∀ s ∈ Icc 0 t, ∀ x : Vec3, (Q n s).eval x = z.q s x) (hn : 2 ≤ n) {s : ℝ} (hs : s ∈ Icc 0 t) :
    Q n s = presB hn (c (n + 1) s) (Z n s) := by
  have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans htT⟩
  have hQi : ∀ m, 2 ≤ m → inclL m (Q (m + 1) s) = Q m s := fun m hm =>
    eval_inj hm fun x => by rw [eval_inclL, hQ _ s hs, hQ _ s hs]
  have hZi := hZ.isCoefCurve.incl
  have hci := hc.isCoefCurve.incl
  have hn1 := le_succ_two hn
  rw [← hQi n hn, ← hQi (n + 1) hn1, pressure_eq_high ht htT hc hcd hz hZ hQ hn hs, inclL_presB hn1,
    inclL_presB hn, hZi (n + 1) hn1 s hs, hZi n hn s hs, hci (n + 2) (le_succ_two hn1) s hsT,
    hci (n + 1) hn1 s hsT]

/-- The curves of a solution of the backward equations solve the evolution equation. -/
theorem isSol_of_backward (ht : 0 < t) (htT : t ≤ T) (hc : IsPairCurve T u θ c) (hcd : IsDivFree T c)
    (hz : IsBackwardFluid ν D u θ t w₁ φ₁ z) (hZ : IsPairCurve t z.w z.φ Z)
    (hQ : ∀ n, ∀ s ∈ Icc 0 t, ∀ x : Vec3, (Q n s).eval x = z.q s x) : IsSol ν D t c Z where
  incl := hZ.isCoefCurve.incl
  deriv n hn s hs := by
    obtain ⟨Z', h1, h2, h3⟩ := exists_curve_deriv ht htT hc hcd hz hZ hQ hn hs
    refine h1.congr_deriv (pair_ext (fun i => ?_) h3)
    rw [h2, pressure_eq ht htT hc hcd hz hZ hQ (le_succ_two hn) hs, sub_self, map_zero, add_zero]
    rfl

end Forward

/-! ### From the evolution to the equations -/

lemma contDiffOn_bilin {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] (b : E →L[ℝ] F →L[ℝ] G) {f : ℝ → E} {g : ℝ → F}
    {s : Set ℝ} (hf : ContDiffOn ℝ 1 f s) (hg : ContDiffOn ℝ 1 g s) : ContDiffOn ℝ 1 (fun r => b (f r) (g r)) s :=
  (b.contDiff.comp_contDiffOn hf).clm_apply hg

lemma hasDerivWithinAt_bilin {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] (b : E →L[ℝ] F →L[ℝ] G) {f : ℝ → E} {g : ℝ → F}
    {f' : E} {g' : F} {s : Set ℝ} {r : ℝ} (hf : HasDerivWithinAt f f' s r) (hg : HasDerivWithinAt g g' s r) :
    HasDerivWithinAt (fun r => b (f r) (g r)) (b f' (g r) + b (f r) g') s r :=
  (b.hasFDerivAt.comp_hasDerivWithinAt r hf).clm_apply hg

section Backward

variable {u : ℝ → Vec3 → Vec3} {θ : ℝ → Vec3 → ℝ} {c Z : ∀ n : ℕ, ℝ → Pair n}

lemma IsSol.continuousOn (hZ : IsSol ν D t c Z) (hn : 2 ≤ n) : ContinuousOn (Z n) (Icc 0 t) := fun s hs =>
  (hZ.deriv n hn s hs).continuousWithinAt

lemma IsSol.contDiffOn (hZ : IsSol ν D t c Z) (ht : 0 < t) (htT : t ≤ T) (hc : IsCoefCurve T c) (hn : 2 ≤ n) :
    ContDiffOn ℝ 1 (Z n) (Icc 0 t) := by
  have hu := uniqueDiffOn_Icc ht
  refine (contDiffOn_one_iff_derivWithin hu).mpr
    ⟨fun s hs => (hZ.deriv n hn s hs).differentiableWithinAt, ?_⟩
  have h1 : ContinuousOn (fun s => -(genP ν D n (Z (n + 2) s) + drift hn (c (n + 2) s) (Z (n + 1) s)))
      (Icc 0 t) :=
    (((genP ν D n).continuous.comp_continuousOn (hZ.continuousOn (le_succ_two (le_succ_two hn)))).add
      (continuousOn_drift hn ((hc.cont _).mono (Icc_subset_Icc_right htT)) (hZ.continuousOn (le_succ_two hn)))).neg
  exact h1.congr fun s hs => (hZ.deriv n hn s hs).derivWithin (hu s hs)

/-- The values do not depend on the order. -/
lemma IsSol.represents (hZ : IsSol ν D t c Z) {s : ℝ} (hs : s ∈ Icc 0 t) (hn : 2 ≤ n) :
    Represents (Z n s) (fun x i => ((Z 2 s).1 i).eval x) (Z 2 s).2.eval := by
  induction n, hn using Nat.le_induction with
  | base => exact fun x => ⟨fun i => rfl, rfl⟩
  | succ n hn ih =>
    intro x
    have h1 := hZ.incl n hn s hs
    have h2 := ih x
    rw [← h1] at h2
    exact ⟨fun i => by rw [← h2.1 i, inclP_fst, eval_inclL], by rw [← h2.2, inclP_snd, eval_inclL]⟩

lemma IsSol.pressure_eval (hZ : IsSol ν D t c Z) (htT : t ≤ T) (hc : IsCoefCurve T c) {s : ℝ}
    (hs : s ∈ Icc 0 t) (hn : 2 ≤ n) (x : Vec3) :
    (presB hn (c (n + 1) s) (Z n s)).eval x = (presB le_rfl (c 3 s) (Z 2 s)).eval x := by
  have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans htT⟩
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [← ih, ← hZ.incl n hn s hs, ← hc.incl (n + 1) (le_succ_two hn) s hsT, ← inclL_presB hn, eval_inclL]

/-- The fields of a solution of the evolution equation. -/
noncomputable def solPair (c Z : ∀ n : ℕ, ℝ → Pair n) : BackwardPair where
  w s x i := ((Z 2 s).1 i).eval x
  φ s x := (Z 2 s).2.eval x
  q s x := (presB le_rfl (c 3 s) (Z 2 s)).eval x

/-- A solution of the evolution equation solves the backward equations. -/
theorem IsSol.backward (hZ : IsSol ν D t c Z) (ht : 0 < t) (htT : t ≤ T) (hc : IsPairCurve T u θ c)
    (hcd : IsDivFree T c) (hdZ : ∀ s ∈ Icc 0 t, divP 2 (Z 3 s) = 0) {w₁ : Vec3 → Vec3} {φ₁ : Vec3 → ℝ}
    (h₁ : Represents (Z 2 t) w₁ φ₁) : IsBackwardFluid ν D u θ t w₁ φ₁ (solPair c Z) := by
  have hcc := hc.isCoefCurve
  have hC1 : ∀ m, 2 ≤ m → ContDiffOn ℝ 1 (Z m) (Icc 0 t) := fun m hm => hZ.contDiffOn ht htT hcc hm
  have hpt : ∀ s ∈ Icc 0 t, Represents (c 4 s) (u s) (θ s) := fun s hs =>
    (hc 4).2 s ⟨hs.1, hs.2.trans htT⟩
  refine ⟨fun i => isSobolevCurve_of_two_le fun m hm => ⟨fun s => (Z m s).1 i,
      (velC m i).contDiff.comp_contDiffOn (hC1 m hm), fun s hs x => (hZ.represents hs hm x).1 i⟩,
    isSobolevCurve_of_two_le fun m hm => ⟨fun s => (Z m s).2, (tempC m).contDiff.comp_contDiffOn (hC1 m hm),
      fun s hs x => (hZ.represents hs hm x).2⟩,
    isSobolevCurve_of_two_le fun m hm => ⟨fun s => presB hm (c (m + 1) s) (Z m s),
      contDiffOn_bilin (presB hm) ((hc (m + 1)).1.mono (Icc_subset_Icc_right htT)) (hC1 m hm),
      fun s hs x => hZ.pressure_eval htT hcc hs hm x⟩,
    fun x => funext fun i => (h₁ x).1 i, fun x => (h₁ x).2, fun s hs x => ?_, fun s hs x i => ?_,
    fun s hs x => ?_⟩
  · have h1 := hZ.represents hs (n := 3) (by norm_num)
    have h2 := eval_divP x le_rfl (hdZ s hs)
    rw [← h2]
    refine Finset.sum_congr rfl fun i _ => ?_
    change gradScalar3D (fun y => ((Z 2 s).1 i).eval y) x i = _
    rw [h1.vel i, gradScalar3D_eval le_rfl]
  · have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans htT⟩
    have h1 := ((evalL le_rfl x).comp (velC 2 i)).hasFDerivAt.comp_hasDerivWithinAt s (hZ.deriv 2 le_rfl s hs)
    have h2 := velocity_eval le_rfl x ν D (hcd 3 (by norm_num) s hsT) (Z 4 s)
      (presB (by norm_num) (c 4 s) (Z 3 s)) i
    rw [hZ.incl 3 (by norm_num) s hs, sub_self, map_zero, add_zero] at h2
    have h3 := hZ.represents hs (n := 4) (by norm_num)
    have h4 : (solPair c Z).q s = (presB (n := 3) (by norm_num) (c 4 s) (Z 3 s)).eval :=
      funext fun y => (hZ.pressure_eval htT hcc hs (n := 3) (by norm_num) y).symm
    have h5 : ∀ j : Fin 3, (fun y => (solPair c Z).w s y j) = ((Z 4 s).1 j).eval := fun j => h3.vel j
    have h6 : (solPair c Z).φ s = (Z 4 s).2.eval := h3.temp
    refine h1.congr_deriv ?_
    simp only [h4, h5, h6, ← (hpt s hs x).1, ← (hpt s hs x).2]
    rw [h2]
    exact eval_neg le_rfl x _
  · have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans htT⟩
    have h1 := ((evalL le_rfl x).comp (tempC 2)).hasFDerivAt.comp_hasDerivWithinAt s (hZ.deriv 2 le_rfl s hs)
    have h2 := temperature_eval le_rfl x ν D (hcd 3 (by norm_num) s hsT) (Z 4 s)
    rw [hZ.incl 3 (by norm_num) s hs] at h2
    have h3 := hZ.represents hs (n := 4) (by norm_num)
    have h5 : u s x = fun j => ((c 4 s).1 j).eval x := funext fun j => ((hpt s hs x).1 j).symm
    have h6 : (solPair c Z).φ s = (Z 4 s).2.eval := h3.temp
    refine h1.congr_deriv ?_
    rw [h5, h6, h2]
    exact eval_neg le_rfl x _

end Backward

end HardSphereFluctuations.Proofs.Fluctuation.BackwardFluidAux
