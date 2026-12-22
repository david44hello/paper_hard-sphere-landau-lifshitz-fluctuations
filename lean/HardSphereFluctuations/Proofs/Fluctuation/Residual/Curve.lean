-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Fluctuation.Residual.Tower

@[expose] public section

/-!
# `C¹` curves in all `H^n(ℝ³)`

`IsCurve t f f'` says that `f` is a `C¹` curve on `[0, t]` in every `H^n` with the time derivative `f'`. Such fields are
closed under sums, products and derivatives in `x`.
-/

namespace HardSphereFluctuations.Proofs.Fluctuation.ResidualAux

open scoped BigOperators ENNReal
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Proofs.Background HardSphereFluctuations.Proofs.Background.SobolevAlgebraAux

/-- `U n` is a curve in `H^n` with the derivative `U' n`, and the curves represent `f` and `f'`. -/
structure IsCurveRep (t : ℝ) (U U' : ∀ n, ℝ → Hs n) (f f' : ℝ → Vec3 → ℝ) : Prop where
  tower : ∀ s ∈ Icc 0 t, IsTower (fun n => U n s) (f s)
  tower' : ∀ s ∈ Icc 0 t, IsTower (fun n => U' n s) (f' s)
  cont' : ∀ n, ContinuousOn (U' n) (Icc 0 t)
  deriv : ∀ n, ∀ s ∈ Icc 0 t, HasDerivWithinAt (U n) (U' n s) (Icc 0 t) s

/-- `f` is a `C¹` curve on `[0, t]` in all `H^n(ℝ³)` with the time derivative `f'`. -/
def IsCurve (t : ℝ) (f f' : ℝ → Vec3 → ℝ) : Prop := ∃ U U' : ∀ n, ℝ → Hs n, IsCurveRep t U U' f f'

section Rules

variable {t : ℝ} {f f' g g' : ℝ → Vec3 → ℝ}

lemma IsCurveRep.cont {U U' : ∀ n, ℝ → Hs n} (h : IsCurveRep t U U' f f') (n : ℕ) :
    ContinuousOn (U n) (Icc 0 t) := fun s hs => (h.deriv n s hs).continuousWithinAt

lemma IsCurve.congr {k k' : ℝ → Vec3 → ℝ} (h : IsCurve t f f') (hk : ∀ s ∈ Icc 0 t, ∀ x, f s x = k s x)
    (hk' : ∀ s ∈ Icc 0 t, ∀ x, f' s x = k' s x) : IsCurve t k k' := by
  obtain ⟨U, U', h⟩ := h
  exact ⟨U, U', fun s hs => (h.tower s hs).congr (hk s hs), fun s hs => (h.tower' s hs).congr (hk' s hs),
    h.cont', h.deriv⟩

lemma IsCurve.restrict {T : ℝ} (h : IsCurve T f f') (ht : t ≤ T) : IsCurve t f f' := by
  obtain ⟨U, U', h⟩ := h
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht
  exact ⟨U, U', fun s hs => h.tower s (hsub hs), fun s hs => h.tower' s (hsub hs),
    fun n => (h.cont' n).mono hsub, fun n s hs => (h.deriv n s (hsub hs)).mono hsub⟩

lemma IsCurve.add (hf : IsCurve t f f') (hg : IsCurve t g g') :
    IsCurve t (fun s x => f s x + g s x) (fun s x => f' s x + g' s x) := by
  obtain ⟨U, U', hU⟩ := hf
  obtain ⟨V, V', hV⟩ := hg
  exact ⟨fun n s => U n s + V n s, fun n s => U' n s + V' n s,
    fun s hs => (hU.tower s hs).add (hV.tower s hs), fun s hs => (hU.tower' s hs).add (hV.tower' s hs),
    fun n => (hU.cont' n).add (hV.cont' n), fun n s hs => (hU.deriv n s hs).add (hV.deriv n s hs)⟩

lemma IsCurve.const_mul (hf : IsCurve t f f') (c : ℝ) :
    IsCurve t (fun s x => c * f s x) (fun s x => c * f' s x) := by
  obtain ⟨U, U', hU⟩ := hf
  exact ⟨fun n s => c • U n s, fun n s => c • U' n s,
    fun s hs => (hU.tower s hs).const_mul c, fun s hs => (hU.tower' s hs).const_mul c,
    fun n => (hU.cont' n).const_smul c, fun n s hs => (hU.deriv n s hs).const_smul c⟩

lemma IsCurve.zero (hf : IsCurve t f f') : IsCurve t (fun _ _ => 0) (fun _ _ => 0) :=
  (hf.const_mul 0).congr (fun _ _ _ => zero_mul _) fun _ _ _ => zero_mul _

lemma IsCurve.grad (hf : IsCurve t f f') (j : Fin 3) :
    IsCurve t (fun s x => gradScalar3D (f s) x j) (fun s x => gradScalar3D (f' s) x j) := by
  obtain ⟨U, U', hU⟩ := hf
  exact ⟨fun n s => derivL n j (U (n + 1) s), fun n s => derivL n j (U' (n + 1) s),
    fun s hs => (hU.tower s hs).grad j, fun s hs => (hU.tower' s hs).grad j,
    fun n => (derivL n j).continuous.comp_continuousOn (hU.cont' (n + 1)),
    fun n s hs => (derivL n j).hasFDerivAt.comp_hasDerivWithinAt s (hU.deriv (n + 1) s hs)⟩

lemma IsCurve.mul (hf : IsCurve t f f') (hg : IsCurve t g g') :
    IsCurve t (fun s x => f s x * g s x) (fun s x => f' s x * g s x + f s x * g' s x) := by
  obtain ⟨U, U', hU⟩ := hf
  obtain ⟨V, V', hV⟩ := hg
  refine ⟨fun n s => mulT (fun m => U m s) (fun m => V m s) n,
    fun n s => mulT (fun m => U' m s) (fun m => V m s) n + mulT (fun m => U m s) (fun m => V' m s) n,
    fun s hs => (hU.tower s hs).mul (hV.tower s hs),
    fun s hs => ((hU.tower' s hs).mul (hV.tower s hs)).add ((hU.tower s hs).mul (hV.tower' s hs)),
    fun n => ?_, fun n s hs => ?_⟩
  · have hm : ∀ P Q : ∀ m, ℝ → Hs m, (∀ m, ContinuousOn (P m) (Icc 0 t)) → (∀ m, ContinuousOn (Q m) (Icc 0 t)) →
        ContinuousOn (fun s => mulT (fun m => P m s) (fun m => Q m s) n) (Icc 0 t) := fun P Q hP hQ =>
      (inclL n).continuous.comp_continuousOn ((inclL (n + 1)).continuous.comp_continuousOn
        (((prodL (by omega : 2 ≤ n + 1 + 1)).continuous.comp_continuousOn (hP (n + 1 + 1))).clm_apply
          (hQ (n + 1 + 1))))
    exact (hm U' V hU.cont' hV.cont).add (hm U V' hU.cont hV.cont')
  · have h1 := ((prodL (by omega : 2 ≤ n + 1 + 1)).hasFDerivAt.comp_hasDerivWithinAt s
      (hU.deriv (n + 1 + 1) s hs)).clm_apply (hV.deriv (n + 1 + 1) s hs)
    have h2 := (inclL n).hasFDerivAt.comp_hasDerivWithinAt s
      ((inclL (n + 1)).hasFDerivAt.comp_hasDerivWithinAt s h1)
    refine h2.congr_deriv ?_
    rw [map_add, map_add]
    rfl

lemma IsCurve.sum {ι : Type*} (S : Finset ι) {F F' : ι → ℝ → Vec3 → ℝ} (h0 : IsCurve t f f')
    (hF : ∀ i ∈ S, IsCurve t (F i) (F' i)) :
    IsCurve t (fun s x => ∑ i ∈ S, F i s x) (fun s x => ∑ i ∈ S, F' i s x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using h0.zero
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self _ _)).add (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

end Rules

/-! ### Consequences -/

section Consequences

variable {t : ℝ} {f f' : ℝ → Vec3 → ℝ}

lemma continuousOn_of_curve {U : ℝ → Hs 2} (hU : ContinuousOn U (Icc 0 t))
    (he : ∀ s ∈ Icc 0 t, ∀ x, (U s).eval x = f s x) :
    ContinuousOn (fun q : ℝ × Vec3 => f q.1 q.2) (Icc 0 t ×ˢ univ) := by
  have h1 : ContinuousOn (fun q : ℝ × Vec3 => (U q.1, q.2)) (Icc 0 t ×ˢ univ) :=
    (hU.comp continuousOn_fst fun q hq => hq.1).prodMk continuousOn_snd
  exact ((continuous_eval_uncurry le_rfl).comp_continuousOn h1).congr fun q hq => (he q.1 hq.1 q.2).symm

lemma IsCurve.continuousOn (h : IsCurve t f f') :
    ContinuousOn (fun q : ℝ × Vec3 => f q.1 q.2) (Icc 0 t ×ˢ univ) := by
  obtain ⟨U, U', h⟩ := h
  exact continuousOn_of_curve (h.cont 2) fun s hs => (h.tower s hs).eval 2

lemma IsCurve.continuousOn' (h : IsCurve t f f') :
    ContinuousOn (fun q : ℝ × Vec3 => f' q.1 q.2) (Icc 0 t ×ˢ univ) := by
  obtain ⟨U, U', h⟩ := h
  exact continuousOn_of_curve (h.cont' 2) fun s hs => (h.tower' s hs).eval 2

lemma IsCurve.hasDeriv (h : IsCurve t f f') {s : ℝ} (hs : s ∈ Icc 0 t) (x : Vec3) :
    HasDerivWithinAt (fun r => f r x) (f' s x) (Icc 0 t) s := by
  obtain ⟨U, U', h⟩ := h
  have h1 := (evalL le_rfl x).hasFDerivAt.comp_hasDerivWithinAt s (h.deriv 2 s hs)
  have e : (evalL le_rfl x) (U' 2 s) = f' s x := (h.tower' s hs).eval 2 x
  rw [e] at h1
  exact h1.congr (fun r hr => ((h.tower r hr).eval 2 x).symm) ((h.tower s hs).eval 2 x).symm

/-- Continuity in time for the norm of `H¹`. -/
lemma IsCurve.isCoef_sub (h : IsCurve t f f') {s₀ : ℝ} (hs₀ : s₀ ∈ Icc 0 t) :
    ∃ ω : ℝ → ℝ, Tendsto ω (𝓝[Icc 0 t] s₀) (𝓝 0) ∧
      ∀ s ∈ Icc 0 t, 0 ≤ ω s ∧ IsCoef (ω s) fun x => f s x - f s₀ x := by
  obtain ⟨U, U', h⟩ := h
  refine ⟨fun s => 3 * ‖U 1 s - U 1 s₀‖, ?_, fun s hs => ⟨by positivity, ?_⟩⟩
  · have h1 : Tendsto (fun s => U 1 s - U 1 s₀) (𝓝[Icc 0 t] s₀) (𝓝 (U 1 s₀ - U 1 s₀)) :=
      (h.cont 1 s₀ hs₀).tendsto.sub_const _
    rw [sub_self] at h1
    simpa using h1.norm.const_mul 3
  · exact ((h.tower s hs).sub (h.tower s₀ hs₀)).isCoef

/-- The function `f` lies in all `H^n`, with a norm of at most `C` in `H^n`. -/
def Size (n : ℕ) (f : Vec3 → ℝ) (C : ℝ) : Prop := ∃ R : ∀ m, Hs m, IsTower R f ∧ ‖R n‖ ≤ C

/-- On a compact time interval all norms are bounded. -/
lemma IsCurve.size_bdd (h : IsCurve t f f') (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s ∈ Icc 0 t, Size n (f s) K ∧ Size n (f' s) K := by
  obtain ⟨U, U', h⟩ := h
  obtain ⟨K₁, h₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (h.cont n)
  obtain ⟨K₂, h₂⟩ := isCompact_Icc.exists_bound_of_continuousOn (h.cont' n)
  refine ⟨|K₁| + |K₂|, by positivity, fun s hs => ⟨⟨_, h.tower s hs, ?_⟩, ⟨_, h.tower' s hs, ?_⟩⟩⟩
  · exact (h₁ s hs).trans ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))
  · exact (h₂ s hs).trans ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))

end Consequences

/-! ### Sizes -/

section Sizes

variable {n m : ℕ} {f g : Vec3 → ℝ} {C C' : ℝ}

lemma Size.nonneg (h : Size n f C) : 0 ≤ C := by
  obtain ⟨R, _, h⟩ := h
  exact (norm_nonneg _).trans h

lemma Size.mono (h : Size n f C) (hm : m ≤ n) (hC : C ≤ C') : Size m f C' := by
  obtain ⟨R, hR, h⟩ := h
  exact ⟨R, hR, (hR.norm_mono hm).trans (h.trans hC)⟩

lemma Size.congr (h : Size n f C) (he : ∀ x, f x = g x) : Size n g C := by
  obtain ⟨R, hR, h⟩ := h
  exact ⟨R, hR.congr he, h⟩

lemma Size.grad (h : Size (n + 1) f C) (j : Fin 3) : Size n (fun x => gradScalar3D f x j) C := by
  obtain ⟨R, hR, h⟩ := h
  exact ⟨_, hR.grad j, (norm_derivL_le j _).trans h⟩

lemma Size.add (hf : Size n f C) (hg : Size n g C') : Size n (fun x => f x + g x) (C + C') := by
  obtain ⟨R, hR, h⟩ := hf
  obtain ⟨S, hS, h'⟩ := hg
  exact ⟨_, hR.add hS, (norm_add_le _ _).trans (add_le_add h h')⟩

lemma Size.const_mul (hf : Size n f C) (c : ℝ) : Size n (fun x => c * f x) (|c| * C) := by
  obtain ⟨R, hR, h⟩ := hf
  refine ⟨_, hR.const_mul c, ?_⟩
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg c)

lemma Size.mul (hn : 2 ≤ n) (hf : Size n f C) (hg : Size n g C') :
    Size n (fun x => f x * g x) (cM n * C * C') := by
  have hC := hf.nonneg
  obtain ⟨R, hR, h⟩ := hf
  obtain ⟨S, hS, h'⟩ := hg
  refine ⟨_, hR.mul hS, (hR.norm_mulT_le hS hn).trans ?_⟩
  exact mul_le_mul (mul_le_mul_of_nonneg_left h (cM_nonneg n)) h' (norm_nonneg _)
    (mul_nonneg (cM_nonneg n) hC)

lemma Size.isCoef (hf : Size n f C) (hn : 1 ≤ n) : IsCoef (3 * C) f := by
  obtain ⟨R, hR, h⟩ := hf
  exact hR.isCoef.mono (by positivity) (mul_le_mul_of_nonneg_left ((hR.norm_mono hn).trans h) (by norm_num))

lemma Size.zero (hf : Size n f C) : Size n (fun _ => 0) 0 := by
  have h := (hf.const_mul 0).congr (g := fun _ => 0) fun x => zero_mul _
  simpa using h

/-- The size from a representative at one order `n ≥ 2`, for a function that lies in all `H^m`. -/
lemma Size.of_sobolevSize {C₀ : ℝ} (hf : Size m f C₀) (hn : 2 ≤ n) (h : SobolevSize n f C) : Size n f C := by
  obtain ⟨R, hR, _⟩ := hf
  exact ⟨R, hR, hR.norm_le_of_sobolevSize hn h⟩

end Sizes

/-! ### Curves from the definition of the fluid fields -/

/-- A Sobolev curve on `[0, t]` with `t > 0` is a `C¹` curve in all `H^n`. -/
theorem exists_isCurve {t : ℝ} (ht : 0 < t) {f : ℝ → Vec3 → ℝ} (h : IsSobolevCurve t f) :
    ∃ f' : ℝ → Vec3 → ℝ, IsCurve t f f' := by
  choose V hV hVf using h
  choose V' hV' hVc using fun n => FluidFieldsAux.exists_deriv_curve ht (hV n)
  have key : ∀ n, ∀ s ∈ Icc 0 t, inclL (n + 1 + 1) (V (n + 1 + 1 + 1) s) = V (n + 1 + 1) s := fun n s hs =>
    eval_inj (by omega) fun x => by rw [eval_inclL, hVf _ s hs, hVf _ s hs]
  have key' : ∀ n, ∀ s ∈ Icc 0 t, inclL (n + 1 + 1) (V' (n + 1 + 1 + 1) s) = V' (n + 1 + 1) s := fun n s hs => by
    have h1 := (inclL (n + 1 + 1)).hasFDerivAt.comp_hasDerivWithinAt s (hV' (n + 1 + 1 + 1) s hs)
    exact (uniqueDiffOn_Icc ht s hs).eq_deriv _ h1
      ((hV' (n + 1 + 1) s hs).congr (fun r hr => key n r hr) (key n s hs))
  refine ⟨fun s x => (inclL 0 (inclL 1 (V' 2 s))).eval x, fun n s => inclL n (inclL (n + 1) (V (n + 1 + 1) s)),
    fun n s => inclL n (inclL (n + 1) (V' (n + 1 + 1) s)), fun s hs => ?_, fun s hs => ?_, fun n => ?_,
    fun n s hs => ?_⟩
  · refine .of_incl (fun n => ?_) 0 fun x => ?_
    · rw [key n s hs]
    · rw [eval_inclL, eval_inclL, hVf _ s hs]
  · refine .of_incl (fun n => ?_) 0 fun x => rfl
    rw [key' n s hs]
  · exact (inclL n).continuous.comp_continuousOn ((inclL (n + 1)).continuous.comp_continuousOn (hVc (n + 1 + 1)))
  · exact (inclL n).hasFDerivAt.comp_hasDerivWithinAt s
      ((inclL (n + 1)).hasFDerivAt.comp_hasDerivWithinAt s (hV' (n + 1 + 1) s hs))

end HardSphereFluctuations.Proofs.Fluctuation.ResidualAux
