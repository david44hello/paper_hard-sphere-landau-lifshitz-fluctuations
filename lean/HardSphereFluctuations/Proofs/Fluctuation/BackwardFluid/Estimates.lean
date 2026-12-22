-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Fluctuation.BackwardFluid.Fields

@[expose] public section

/-!
# Existence, uniqueness and the bounds of the backward solution, with the background as data
-/

namespace HardSphereFluctuations.Proofs.Fluctuation.BackwardFluidAux

open scoped BigOperators Topology
open MeasureTheory Set Filter
open HardSphereFluctuations.Proofs.Background HardSphereFluctuations.Proofs.Background.SobolevAlgebraAux

variable {n : ℕ} {t T ν D : ℝ} {u : ℝ → Vec3 → Vec3} {θ p : ℝ → Vec3 → ℝ}

/-- The background as solenoidal `C¹` curves `c` with the time derivatives `c'`, bounded in every `H^n`. -/
structure IsFluidData (T : ℝ) (u : ℝ → Vec3 → Vec3) (θ : ℝ → Vec3 → ℝ) (c c' : ∀ n : ℕ, ℝ → Pair n) : Prop where
  curve : IsPairCurve T u θ c
  divFree : IsDivFree T c
  deriv : ∀ n, ∀ s ∈ Icc 0 T, HasDerivWithinAt (c n) (c' n s) (Icc 0 T) s
  bound : ∀ n, ∃ b : ℝ, 0 ≤ b ∧ ∀ s ∈ Icc 0 T, ‖c n s‖ ≤ b ∧ ‖c' n s‖ ≤ b

lemma exists_fluidData (hT : 0 < T) (h : IsStrongFluidSolution ν D T u θ p) : ∃ c c', IsFluidData T u θ c c' := by
  obtain ⟨c, hc⟩ := exists_pairCurve h.sobolev_velocity h.sobolev_temperature
  have hu := uniqueDiffOn_Icc hT
  refine ⟨c, fun n => derivWithin (c n) (Icc 0 T), hc,
    fun n hn s hs => ((hc (n + 1)).2 s hs).divP hn (h.divergence_free s hs),
    fun n s hs => ((hc n).1.differentiableOn one_ne_zero s hs).hasDerivWithinAt, fun n => ?_⟩
  obtain ⟨b₁, hb₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc n).1.continuousOn
  obtain ⟨b₂, hb₂⟩ := isCompact_Icc.exists_bound_of_continuousOn ((hc n).1.continuousOn_derivWithin hu le_rfl)
  exact ⟨max 0 (max b₁ b₂), le_max_left _ _, fun s hs =>
    ⟨(hb₁ s hs).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (hb₂ s hs).trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩

/-- The curves of a solution of the backward equations. -/
lemma exists_curves {c c' : ∀ n : ℕ, ℝ → Pair n} (hc : IsFluidData T u θ c c') (ht : 0 < t) (htT : t ≤ T)
    {w₁ : Vec3 → Vec3} {φ₁ : Vec3 → ℝ} {z : BackwardPair} (hz : IsBackwardFluid ν D u θ t w₁ φ₁ z) :
    ∃ Z, IsPairCurve t z.w z.φ Z ∧ IsSol ν D t c Z ∧ ∀ n (hn : 2 ≤ n), ∀ s ∈ Icc 0 t, ∀ x : Vec3,
      (presB hn (c (n + 1) s) (Z n s)).eval x = z.q s x := by
  obtain ⟨Z, hZ⟩ := exists_pairCurve hz.sobolev_w hz.sobolev_φ
  choose Q _ hQ using hz.sobolev_q
  exact ⟨Z, hZ, isSol_of_backward ht htT hc.curve hc.divFree hz hZ hQ, fun n hn s hs x => by
    rw [← pressure_eq ht htT hc.curve hc.divFree hz hZ hQ hn hs, hQ n s hs x]⟩

lemma terminal_represents {w₁ : Vec3 → Vec3} {φ₁ : Vec3 → ℝ} {z : BackwardPair} (ht : 0 ≤ t)
    (hz : IsBackwardFluid ν D u θ t w₁ φ₁ z) {Z : ∀ n : ℕ, ℝ → Pair n} (hZ : IsPairCurve t z.w z.φ Z) (n : ℕ) :
    Represents (Z n t) w₁ φ₁ := fun x => by
  rw [← hz.terminal_w x, ← hz.terminal_φ x]
  exact (hZ n).2 t ⟨ht, le_rfl⟩ x

lemma norm_terminal_le {w₁ : Vec3 → Vec3} {φ₁ : Vec3 → ℝ} {z : BackwardPair} (ht : 0 ≤ t) (hn : 2 ≤ n)
    (hz : IsBackwardFluid ν D u θ t w₁ φ₁ z) {Z : ∀ n : ℕ, ℝ → Pair n} (hZ : IsPairCurve t z.w z.φ Z) {N : ℝ}
    (h : PairSize n w₁ φ₁ N) : ‖Z n t‖ ≤ N := by
  obtain ⟨y, hy, hyN⟩ := exists_represents h
  rwa [(terminal_represents ht hz hZ n).ext hn hy]

/-! ### Existence -/

lemma exists_backward_pos (hν : 0 < ν) (hD : 0 < D) {c c' : ∀ n : ℕ, ℝ → Pair n} (hc : IsFluidData T u θ c c')
    (ht : 0 < t) (htT : t ≤ T) {w₁ : Vec3 → Vec3} {φ₁ : Vec3 → ℝ} (h₁ : IsSmoothPair w₁ φ₁) :
    ∃ z, IsBackwardFluid ν D u θ t w₁ φ₁ z := by
  obtain ⟨S, K, S', H⟩ := exists_pairHeat hν hD
  choose N hN using h₁.1
  choose y₀ hy₀ _ using fun n => exists_represents (hN n)
  obtain ⟨Z, hZ, hZt⟩ := exists_sol (ν := ν) (D := D) H (ht.trans_le htT) hc.curve.isCoefCurve ⟨ht.le, htT⟩
    (y₀ := y₀) fun n hn => (hy₀ (n + 1)).incl.ext hn (hy₀ n)
  have h3 : divP 2 (Z 3 t) = 0 := by
    rw [hZt 3 (by norm_num)]
    exact (hy₀ 3).divP le_rfl h₁.2
  refine ⟨solPair c Z, hZ.backward ht htT hc.curve hc.divFree
    (hZ.divergence H hc.curve.isCoefCurve ⟨ht.le, htT⟩ le_rfl h3) ?_⟩
  rw [hZt 2 le_rfl]
  exact hy₀ 2

lemma hasDerivWithinAt_Icc_zero {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : ℝ → X} {f' : X} {s : ℝ} :
    HasDerivWithinAt f f' (Icc 0 0) s := by
  rw [Icc_self]
  exact HasFDerivWithinAt.of_subsingleton subsingleton_singleton

lemma isSobolevCurve_const {f : Vec3 → ℝ} (h : ∀ n, ∃ C, SobolevSize n f C) (t : ℝ) :
    IsSobolevCurve t fun _ => f := fun n => by
  obtain ⟨_, r, hr, _⟩ := h n
  exact ⟨fun _ => r, contDiffOn_const, fun _ _ => hr⟩

lemma exists_backward_zero {w₁ : Vec3 → Vec3} {φ₁ : Vec3 → ℝ} (h₁ : IsSmoothPair w₁ φ₁) :
    ∃ z, IsBackwardFluid ν D u θ 0 w₁ φ₁ z := by
  refine ⟨⟨fun _ => w₁, fun _ => φ₁, fun _ _ => 0⟩, fun i => ?_, ?_, ?_, fun x => rfl, fun x => rfl,
    fun s _ x => h₁.2 x, fun s _ x i => hasDerivWithinAt_Icc_zero, fun s _ x => hasDerivWithinAt_Icc_zero⟩
  · exact isSobolevCurve_const (fun n => (h₁.1 n).imp fun C hC => hC.1 i) 0
  · exact isSobolevCurve_const (fun n => (h₁.1 n).imp fun C hC => hC.2) 0
  · exact isSobolevCurve_const (f := fun _ => 0)
      (fun n => ⟨0, 0, fun x => by simpa using eval_smul (0 : ℝ) (0 : Hs n) x, by simp⟩) 0

/-! ### The size -/

lemma exists_size_pos (hν : 0 < ν) (hD : 0 < D) (hT : 0 < T) {c c' : ∀ n : ℕ, ℝ → Pair n}
    (hc : IsFluidData T u θ c c') (hn : 2 ≤ n) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t, 0 < t → t ≤ T →
      ∀ Z, IsSol ν D t c Z → ∀ s ∈ Icc 0 t, ‖Z n s‖ ≤ C * ‖Z n t‖ ∧
        ‖presB hn (c (n + 1) s) (Z n s)‖ ≤ C * ‖Z n t‖ := by
  obtain ⟨S, K, S', H⟩ := exists_pairHeat hν hD
  obtain ⟨C₁, hC₁, h1⟩ := exists_sol_bound H hT hc.curve.isCoefCurve hn
  obtain ⟨C₂, hC₂, h2⟩ := exists_bilin_bound (presB hn)
  obtain ⟨b, hb, h3⟩ := hc.bound (n + 1)
  refine ⟨max C₁ (C₂ * b * C₁), hC₁.trans (le_max_left _ _), fun t ht htT Z hZ s hs => ?_⟩
  have h4 := h1 t ⟨ht.le, htT⟩ Z hZ s hs
  have h5 := (h3 s ⟨hs.1, hs.2.trans htT⟩).1
  refine ⟨h4.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)), (h2 _ _).trans ?_⟩
  calc C₂ * ‖c (n + 1) s‖ * ‖Z n s‖ ≤ C₂ * b * (C₁ * ‖Z n t‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h5 hC₂) h4 (norm_nonneg _) (mul_nonneg hC₂ hb)
    _ = C₂ * b * C₁ * ‖Z n t‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

/-! ### The time derivative -/

/-- The time derivative of the solution in `H^n`. -/
noncomputable def solDeriv (ν D : ℝ) (hn : 2 ≤ n) (c Z : ∀ n : ℕ, ℝ → Pair n) (s : ℝ) : Pair n :=
  -(genP ν D n (Z (n + 2) s) + drift hn (c (n + 2) s) (Z (n + 1) s))

/-- The time derivative of the pressure in `H^n`. -/
noncomputable def presDeriv (ν D : ℝ) (hn : 2 ≤ n) (c c' Z : ∀ n : ℕ, ℝ → Pair n) (s : ℝ) : Hs n :=
  presB hn (c' (n + 1) s) (Z n s) + presB hn (c (n + 1) s) (solDeriv ν D hn c Z s)

lemma exists_solDeriv_bound {c c' : ∀ n : ℕ, ℝ → Pair n} (hc : IsFluidData T u θ c c') (hn : 2 ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, t ≤ T → ∀ Z, IsSol ν D t c Z → ∀ s ∈ Icc 0 t,
      ‖Z n s‖ ≤ C * ‖Z (n + 2) s‖ ∧ ‖solDeriv ν D hn c Z s‖ ≤ C * ‖Z (n + 2) s‖ := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_lin_bound (genP ν D n)
  obtain ⟨C₂, hC₂, h2⟩ := exists_drift_bound hn
  obtain ⟨C₃, hC₃, h3⟩ := exists_lin_bound (inclP (n + 1))
  obtain ⟨C₄, hC₄, h4⟩ := exists_lin_bound (inclP n)
  obtain ⟨b, hb, h5⟩ := hc.bound (n + 2)
  refine ⟨max (C₄ * C₃) (C₁ + C₂ * b * C₃), (mul_nonneg hC₄ hC₃).trans (le_max_left _ _),
    fun t htT Z hZ s hs => ?_⟩
  have h6 := h3 (Z (n + 2) s)
  rw [hZ.incl (n + 1) (le_succ_two hn) s hs] at h6
  have h7 := h4 (Z (n + 1) s)
  rw [hZ.incl n hn s hs] at h7
  have h8 := (h5 s ⟨hs.1, hs.2.trans htT⟩).1
  constructor
  · calc ‖Z n s‖ ≤ C₄ * (C₃ * ‖Z (n + 2) s‖) := h7.trans (mul_le_mul_of_nonneg_left h6 hC₄)
      _ = C₄ * C₃ * ‖Z (n + 2) s‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  · have h9 : ‖drift hn (c (n + 2) s) (Z (n + 1) s)‖ ≤ C₂ * b * (C₃ * ‖Z (n + 2) s‖) :=
      (h2 _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left h8 hC₂) h6 (norm_nonneg _) (mul_nonneg hC₂ hb))
    rw [solDeriv, norm_neg]
    calc _ ≤ C₁ * ‖Z (n + 2) s‖ + C₂ * b * (C₃ * ‖Z (n + 2) s‖) := (norm_add_le _ _).trans (add_le_add (h1 _) h9)
      _ = (C₁ + C₂ * b * C₃) * ‖Z (n + 2) s‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

lemma exists_deriv_pos (hν : 0 < ν) (hD : 0 < D) (hT : 0 < T) {c c' : ∀ n : ℕ, ℝ → Pair n}
    (hc : IsFluidData T u θ c c') (hn : 2 ≤ n) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t, 0 < t → t ≤ T →
      ∀ Z, IsSol ν D t c Z → ∀ s ∈ Icc 0 t, ‖solDeriv ν D hn c Z s‖ ≤ C * ‖Z (n + 2) t‖ ∧
        ‖presDeriv ν D hn c c' Z s‖ ≤ C * ‖Z (n + 2) t‖ := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_size_pos hν hD hT hc (le_succ_two (le_succ_two hn))
  obtain ⟨C₂, hC₂, h2⟩ := exists_solDeriv_bound (ν := ν) (D := D) hc hn
  obtain ⟨C₃, hC₃, h3⟩ := exists_bilin_bound (presB hn)
  obtain ⟨b, hb, h4⟩ := hc.bound (n + 1)
  refine ⟨max (C₂ * C₁) (2 * (C₃ * b * (C₂ * C₁))), (mul_nonneg hC₂ hC₁).trans (le_max_left _ _),
    fun t ht htT Z hZ s hs => ?_⟩
  have h5 := (h1 t ht htT Z hZ s hs).1
  have h6 := h2 t htT Z hZ s hs
  have h7 := h4 s ⟨hs.1, hs.2.trans htT⟩
  have h8 := mul_le_mul_of_nonneg_left h5 hC₂
  have hmul : ∀ (a : Pair (n + 1)) (y : Pair n), ‖a‖ ≤ b → ‖y‖ ≤ C₂ * ‖Z (n + 2) s‖ →
      ‖presB hn a y‖ ≤ C₃ * b * (C₂ * (C₁ * ‖Z (n + 2) t‖)) := fun a y ha hy =>
    (h3 a y).trans (mul_le_mul (mul_le_mul_of_nonneg_left ha hC₃) (hy.trans h8) (norm_nonneg _)
      (mul_nonneg hC₃ hb))
  constructor
  · calc _ ≤ C₂ * (C₁ * ‖Z (n + 2) t‖) := h6.2.trans h8
      _ = C₂ * C₁ * ‖Z (n + 2) t‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  · rw [presDeriv]
    calc _ ≤ C₃ * b * (C₂ * (C₁ * ‖Z (n + 2) t‖)) + C₃ * b * (C₂ * (C₁ * ‖Z (n + 2) t‖)) :=
          (norm_add_le _ _).trans (add_le_add (hmul _ _ h7.2 h6.1) (hmul _ _ h7.1 h6.2))
      _ = 2 * (C₃ * b * (C₂ * C₁)) * ‖Z (n + 2) t‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

lemma hasDeriv_pres {c c' Z : ∀ n : ℕ, ℝ → Pair n} (hc : IsFluidData T u θ c c') (htT : t ≤ T)
    (hZ : IsSol ν D t c Z) (hn : 2 ≤ n) {s : ℝ} (hs : s ∈ Icc 0 t) :
    HasDerivWithinAt (fun r => presB hn (c (n + 1) r) (Z n r)) (presDeriv ν D hn c c' Z s) (Icc 0 t) s := by
  have h1 : HasDerivWithinAt (c (n + 1)) (c' (n + 1) s) (Icc 0 t) s :=
    (hc.deriv (n + 1) s ⟨hs.1, hs.2.trans htT⟩).mono (Icc_subset_Icc_right htT)
  have h2 : HasDerivWithinAt (Z n) (solDeriv ν D hn c Z s) (Icc 0 t) s := hZ.deriv n hn s hs
  have h3 := hasDerivWithinAt_bilin (presB hn) h1 h2
  exact h3

/-- The values of a differentiable curve in `H^n` are differentiable. -/
lemma hasDeriv_eval (hn : 2 ≤ n) {U : ℝ → Hs n} {U' : Hs n} {f : ℝ → Vec3 → ℝ} {s : ℝ} (hs : s ∈ Icc 0 t)
    (hU : HasDerivWithinAt U U' (Icc 0 t) s) (h : ∀ r ∈ Icc 0 t, ∀ x : Vec3, (U r).eval x = f r x) (x : Vec3) :
    HasDerivWithinAt (fun r => f r x) (U'.eval x) (Icc 0 t) s :=
  ((evalL hn x).hasFDerivAt.comp_hasDerivWithinAt s hU).congr (fun r hr => (h r hr x).symm) (h s hs x).symm

/-! ### Differences -/

lemma Represents.sub (hn : 2 ≤ n) {y y' : Pair n} {w w' : Vec3 → Vec3} {φ φ' : Vec3 → ℝ} (h : Represents y w φ)
    (h' : Represents y' w' φ') : Represents (y - y') (fun x i => w x i - w' x i) (fun x => φ x - φ' x) :=
  fun x => ⟨fun i => by rw [Prod.fst_sub, Pi.sub_apply, eval_sub hn, (h x).1 i, (h' x).1 i],
    by rw [Prod.snd_sub, eval_sub hn, (h x).2, (h' x).2]⟩

lemma norm_sol_sub_le {c Z : ∀ n : ℕ, ℝ → Pair n} (hZ : IsSol ν D t c Z) (hn : 2 ≤ n) {A : ℝ}
    (hA : ∀ s ∈ Icc 0 t, ‖solDeriv ν D hn c Z s‖ ≤ A) {s r : ℝ} (hs : s ∈ Icc 0 t) (hr : r ∈ Icc 0 t) :
    ‖Z n s - Z n r‖ ≤ A * |s - r| := by
  have h := (convex_Icc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le (hZ.deriv n hn) hA hr hs
  rwa [Real.norm_eq_abs] at h

/-! ### Linear combinations -/

lemma contDiffOn_comb {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {U V : ℝ → E} {s : Set ℝ}
    (hU : ContDiffOn ℝ 1 U s) (hV : ContDiffOn ℝ 1 V s) (a b : ℝ) :
    ContDiffOn ℝ 1 (fun r => a • U r + b • V r) s :=
  (contDiffOn_const.smul hU).add (contDiffOn_const.smul hV)

lemma isSobolevCurve_comb {f g : ℝ → Vec3 → ℝ} (hf : IsSobolevCurve t f) (hg : IsSobolevCurve t g) (a b : ℝ) :
    IsSobolevCurve t fun s x => a * f s x + b * g s x := by
  refine isSobolevCurve_of_two_le fun n hn => ?_
  obtain ⟨U, hU, hUe⟩ := hf n
  obtain ⟨V, hV, hVe⟩ := hg n
  refine ⟨fun s => a • U s + b • V s, contDiffOn_comb hU hV a b, fun s hs x => ?_⟩
  rw [eval_add hn, eval_smul, eval_smul, hUe s hs x, hVe s hs x]

/-- `f` is the function of an element of `H⁴`. -/
def InH4 (f : Vec3 → ℝ) : Prop := ∃ U : Hs 4, U.eval = f

lemma inH4_of_curve {f : ℝ → Vec3 → ℝ} (hf : IsSobolevCurve t f) {s : ℝ} (hs : s ∈ Icc 0 t) : InH4 (f s) := by
  obtain ⟨U, _, hU⟩ := hf 4
  exact ⟨U s, funext (hU s hs)⟩

lemma eval_comb (hn : 2 ≤ n) (U V : Hs n) (a b : ℝ) :
    (a • U + b • V).eval = fun x => a * U.eval x + b * V.eval x :=
  funext fun x => by rw [eval_add hn, eval_smul, eval_smul]

lemma InH4.grad_comb {f g : Vec3 → ℝ} (hf : InH4 f) (hg : InH4 g) (a b : ℝ) (x : Vec3) (j : Fin 3) :
    gradScalar3D (fun y => a * f y + b * g y) x j = a * gradScalar3D f x j + b * gradScalar3D g x j := by
  obtain ⟨U, rfl⟩ := hf
  obtain ⟨V, rfl⟩ := hg
  have h3 : 2 ≤ 3 := by norm_num
  rw [← eval_comb (by norm_num) U V a b, gradScalar3D_eval h3, gradScalar3D_eval h3, gradScalar3D_eval h3,
    map_add, map_smul, map_smul, eval_add h3, eval_smul, eval_smul]

lemma InH4.lap_comb {f g : Vec3 → ℝ} (hf : InH4 f) (hg : InH4 g) (a b : ℝ) (x : Vec3) :
    laplacian3D (fun y => a * f y + b * g y) x = a * laplacian3D f x + b * laplacian3D g x := by
  obtain ⟨U, rfl⟩ := hf
  obtain ⟨V, rfl⟩ := hg
  rw [← eval_comb (by norm_num) U V a b, laplacian3D_eval le_rfl, laplacian3D_eval le_rfl,
    laplacian3D_eval le_rfl, map_add, map_smul, map_smul, eval_add le_rfl, eval_smul, eval_smul]

end HardSphereFluctuations.Proofs.Fluctuation.BackwardFluidAux
