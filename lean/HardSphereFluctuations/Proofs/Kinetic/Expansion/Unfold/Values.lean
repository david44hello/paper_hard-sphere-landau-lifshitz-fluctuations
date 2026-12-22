-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.Unfold.Glue

@[expose] public section

/-!
# The values of glued chronicles

The value of a chronicle with new independent roots is the integral over their starting states, and the value of a
chronicle with one more slab is the value of the shorter one for the test function of the majorant.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.UnfoldAux

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

/-! ### Measurability -/

section Measurability

variable {Λ V : Type} {i : ℕ}

theorem measurable_starts (τ : ℝ) (birth : Λ → ℕ) : Measurable (starts τ birth) := by
  refine measurable_pi_iff.2 fun l => ?_
  unfold starts flightThrough
  fun_prop

theorem measurable_flightAt (t : ℝ) : Measurable (flightAt t) := by
  unfold flightAt; fun_prop

theorem measurableSet_markAt (u w : ℝ) (l : Λ) (c : Λ × Λ × Bool) : MeasurableSet {t | MarkAt u w l t c} := by
  unfold MarkAt
  exact (measurableSet_Ioc (a := u) (b := w)).inter (MeasurableSet.const _)

theorem measurableSet_inWindow (τ : ℝ) (c : ℕ × Λ × Λ × Bool) : MeasurableSet {t | InWindow τ t c} :=
  measurableSet_Ioo

theorem measurableSet_realized (ε τ : ℝ) (x : Chron Λ i) : MeasurableSet {z | Realized ε τ x z} := by
  classical
  have h := measurable_starts τ x.birth
  exact (h (measurableSet_runOk ε _)).inter ((h (measurableSet_pairwise ε _)).inter
    (h (measurableSet_forall₂ ε Prod.snd (timeline x.contacts) (measurableSet_inWindow τ))))

theorem measurable_record (ε τ u w : ℝ) (x : Chron Λ i) (l : Λ) : Measurable fun z => record ε τ u w x z l := by
  classical
  have h := measurable_starts τ x.birth
  unfold record
  refine ((measurable_flightAt _).comp ((measurable_pi_apply l).comp ((measurable_runEnd ε _).comp h))).prodMk
    (((measurable_historySpeed ε _ l).comp h).prodMk (Measurable.ite ?_ measurable_const measurable_const))
  exact h (measurableSet_exists_zip ε Prod.snd (timeline x.contacts) (R := fun t c => MarkAt u w l t c.2)
    fun c => measurableSet_markAt u w l c.2)

theorem measurable_dropSpeeds (mk : V → Bool) : Measurable (dropSpeeds mk) := by
  refine measurable_pi_iff.2 fun l => ?_
  unfold dropSpeeds
  split_ifs
  · exact measurable_pi_apply l
  · exact (measurable_pi_apply l).fst.prodMk measurable_const

theorem measurable_blockDensity [Finite Λ] {G : Λ → Phase → ℝ} (hG : ∀ l, Measurable (G l))
    {c : ∀ h : ℕ, (Fin h → Phase) → ℝ} (hc : ∀ h, Measurable (c h)) (P : Setoid Λ) :
    Measurable (blockDensity G c P) := by
  classical
  let _ := Fintype.ofFinite (Quotient P)
  unfold blockDensity
  simp only [finprod_eq_prod_of_fintype]
  refine Finset.measurable_fun_prod _ fun q _ => ?_
  split_ifs
  · let _ := Fintype.ofFinite (ClassOf P q)
    simp only [finprod_eq_prod_of_fintype]
    exact Finset.measurable_fun_prod _ fun l _ => (hG l).comp (measurable_pi_apply _)
  · unfold onLabels
    exact (hc _).comp (measurable_pi_iff.2 fun k => measurable_pi_apply _)

open Classical in
/-- The integrand of the value of a chronicle. -/
noncomputable def integrand [Finite Λ] (ε τ u w : ℝ) (g : ℕ → Phase → ℝ) (c : ∀ h : ℕ, (Fin h → Phase) → ℝ)
    (x : Chron Λ i) (root : V → Λ) (mk : V → Bool) (ψ : (V → Phase × ℝ × ℝ) → ℝ≥0∞) (z : Λ → Phase) : ℝ≥0∞ :=
  ENNReal.ofReal |blockDensity (fun l => g (x.birth l)) c x.block z| *
    (if Realized ε τ x z then ψ (dropSpeeds mk fun v => record ε τ u w x z (root v)) else 0)

theorem measurable_integrand [Finite Λ] (ε τ u w : ℝ) {g : ℕ → Phase → ℝ} {c : ∀ h : ℕ, (Fin h → Phase) → ℝ}
    {x : Chron Λ i} (hg : ∀ l, Measurable (g (x.birth l))) (hc : ∀ h, Measurable (c h)) (root : V → Λ) (mk : V → Bool)
    {ψ : (V → Phase × ℝ × ℝ) → ℝ≥0∞} (hψ : Measurable ψ) : Measurable (integrand ε τ u w g c x root mk ψ) := by
  classical
  refine Measurable.mul ?_ (Measurable.ite (measurableSet_realized ε τ x) ?_ measurable_const)
  · exact (continuous_abs.measurable.comp (measurable_blockDensity hg hc x.block)).ennreal_ofReal
  · exact hψ.comp ((measurable_dropSpeeds mk).comp (measurable_pi_iff.2 fun v => measurable_record ε τ u w x (root v)))

instance (V : Type) [Finite V] : SFinite (phaseVolume V) := by
  let _ := Fintype.ofFinite V
  rw [phaseVolume_eq]
  infer_instance

end Measurability

/-! ### New independent roots -/

section AddRoots

variable {W : Type} [Finite W] {i : ℕ} {I : Set W} {n : Fin i → ℕ} {ε τ u w : ℝ} {g : ℕ → Phase → ℝ}
  {c : ∀ h : ℕ, (Fin h → Phase) → ℝ} {mk : W → Bool}

/-- The starting states of all lines from those of the new roots and of the other lines. -/
noncomputable def joinStates (I : Set W) (n : Fin i → ℕ) (a : I → Phase) (b : Lines {w // w ∉ I} n → Phase) :
    Lines W n → Phase := fun l => Sum.elim a b ((rootsEquiv I n).symm l)

omit [Finite W] in
theorem joinStates_old (a : I → Phase) (b : Lines {w // w ∉ I} n → Phase) (l : Lines {w // w ∉ I} n) :
    joinStates I n a b (oldLine I n l) = b l := by
  change Sum.elim _ _ ((rootsEquiv I n).symm (rootsEquiv I n (.inr l))) = _
  rw [Equiv.symm_apply_apply]
  rfl

omit [Finite W] in
theorem joinStates_new (a : I → Phase) (b : Lines {w // w ∉ I} n → Phase) (w : I) :
    joinStates I n a b (.inl w.1) = a w := by
  change Sum.elim _ _ ((rootsEquiv I n).symm (rootsEquiv I n (.inl w))) = _
  rw [Equiv.symm_apply_apply]
  rfl

omit [Finite W] in
theorem measurable_joinStates :
    Measurable fun p : (I → Phase) × (Lines {w // w ∉ I} n → Phase) => joinStates I n p.1 p.2 := by
  refine measurable_pi_iff.2 fun l => ?_
  unfold joinStates
  rcases (rootsEquiv I n).symm l with a | b
  · exact (measurable_pi_apply a).comp measurable_fst
  · exact (measurable_pi_apply b).comp measurable_snd

open Classical in
/-- The test function with fixed states of the new roots. -/
noncomputable def fixRoots (I : Set W) (ψ : (W → Phase × ℝ × ℝ) → ℝ≥0∞) (a : I → Phase)
    (X : {w // w ∉ I} → Phase × ℝ × ℝ) : ℝ≥0∞ :=
  ψ fun l => if h : l ∈ I then (a ⟨l, h⟩, 0) else X ⟨l, h⟩

omit [Finite W] in
theorem measurable_fixRoots {ψ : (W → Phase × ℝ × ℝ) → ℝ≥0∞} (hψ : Measurable ψ) (a : I → Phase) :
    Measurable (fixRoots I ψ a) := by
  classical
  refine hψ.comp (measurable_pi_iff.2 fun l => ?_)
  by_cases h : l ∈ I
  · simp only [dite_eq_left h]
    exact measurable_const
  · simp only [dite_eq_right h]
    exact measurable_pi_apply _

theorem integrand_addRoots (hc : ∀ h (σ : Equiv.Perm (Fin h)) z, c h (z ∘ σ) = c h z) (hI : ∀ w ∈ I, mk w = false)
    (x : Chron (Lines {w // w ∉ I} n) i) (ψ : (W → Phase × ℝ × ℝ) → ℝ≥0∞) (a : I → Phase)
    (b : Lines {w // w ∉ I} n → Phase) :
    integrand ε τ u w g c (addRoots I n x) Sum.inl mk ψ (joinStates I n a b) =
      ENNReal.ofReal |∏ᶠ l, g i (a l)| *
        integrand ε τ u w g c x Sum.inl (fun w : {w // w ∉ I} => mk w) (fixRoots I ψ a) b := by
  classical
  have he := oldLine_injective I n
  have hdens : blockDensity (fun l => g ((addRoots I n x).birth l)) c (addRoots I n x).block (joinStates I n a b) =
      (∏ᶠ l, g i (a l)) * blockDensity (fun l => g (x.birth l)) c x.block b := by
    have h := blockDensity_extend (rootsEquiv I n) x.block hc (fun l => g ((addRoots I n x).birth l))
      (joinStates I n a b)
    refine Eq.trans ?_ (h.trans ?_)
    · rfl
    · congr 1
      · refine finprod_congr fun w => ?_
        rw [rootsEquiv_inl, addRoots_birth_new x w.2, joinStates_new]
      · simp only [rootsEquiv_inr, addRoots_birth_old, joinStates_old]
  have hreal := realized_relabel (x₁ := x) (x₂ := addRoots I n x) he (addRoots_birth_old x) (fun _ => rfl) ε τ
    (joinStates I n a b)
  have hrec := record_relabel (x₁ := x) (x₂ := addRoots I n x) he (addRoots_birth_old x) (fun _ => rfl) ε τ u w
    (joinStates I n a b)
  simp only [joinStates_old] at hreal hrec
  unfold integrand
  rw [hdens, abs_mul, ENNReal.ofReal_mul (abs_nonneg _), mul_assoc]
  congr 2
  refine if_congr hreal ?_ rfl
  unfold fixRoots
  congr 1
  funext l
  by_cases h : l ∈ I
  · rw [dite_eq_left h]
    unfold dropSpeeds
    rw [ite_eq_right (by rw [hI l h]; exact Bool.false_ne_true),
      record_fst_of_notMem (x₁ := x) (x₂ := addRoots I n x) (fun _ => rfl) ε τ u w _ (new_notMem h)
        (addRoots_birth_new x h), joinStates_new a b ⟨l, h⟩]
  · rw [dite_eq_right h]
    unfold dropSpeeds
    change (if mk l = true then record ε τ u w (addRoots I n x) (joinStates I n a b) (oldLine I n (.inl ⟨l, h⟩)) else
      ((record ε τ u w (addRoots I n x) (joinStates I n a b) (oldLine I n (.inl ⟨l, h⟩))).1, 0)) = _
    rw [hrec]

/-- **The value with new independent roots.** -/
theorem value_addRoots (hc : ∀ h (σ : Equiv.Perm (Fin h)) z, c h (z ∘ σ) = c h z) (hcm : ∀ h, Measurable (c h))
    (hI : ∀ w ∈ I, mk w = false) {x : Chron (Lines {w // w ∉ I} n) i}
    (hg : ∀ l, Measurable (g ((addRoots I n x).birth l))) {ψ : (W → Phase × ℝ × ℝ) → ℝ≥0∞} (hψ : Measurable ψ) :
    Measurable (fun a : I → Phase => ENNReal.ofReal |∏ᶠ l, g i (a l)| *
      value ε τ u w g c x Sum.inl (fun w : {w // w ∉ I} => mk w) (fixRoots I ψ a)) ∧
    ∫⁻ a, ENNReal.ofReal |∏ᶠ l, g i (a l)| *
      value ε τ u w g c x Sum.inl (fun w : {w // w ∉ I} => mk w) (fixRoots I ψ a) ∂(phaseVolume I) =
        value ε τ u w g c (addRoots I n x) Sum.inl mk ψ := by
  have hm := measurable_integrand ε τ u w hg hcm Sum.inl mk hψ
  have heq : ∀ a : I → Phase, ENNReal.ofReal |∏ᶠ l, g i (a l)| *
      value ε τ u w g c x Sum.inl (fun w : {w // w ∉ I} => mk w) (fixRoots I ψ a) =
        ∫⁻ b, integrand ε τ u w g c (addRoots I n x) Sum.inl mk ψ (joinStates I n a b) ∂(phaseVolume _) := by
    intro a
    simp only [integrand_addRoots hc hI]
    exact (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
  simp only [heq]
  constructor
  · exact (hm.comp measurable_joinStates).lintegral_prod_right'
  · exact (lintegral_split (rootsEquiv I n) hm).symm

end AddRoots

/-! ### One more slab -/

section AddSlab

variable {V : Type} {i : ℕ}

open Classical in
/-- The test function of one step of the majorant for the list `ℓ`. -/
noncomputable def slabTest {j : ℕ} (ε τ u w : ℝ) (i : ℕ) (mk : V → Bool) (ψ : (V → Phase × ℝ × ℝ) → ℝ≥0∞)
    (ℓ : List ((V ⊕ Fin j) × (V ⊕ Fin j) × Bool)) (X : V ⊕ Fin j → Phase × ℝ × ℝ) : ℝ≥0∞ :=
  if ∃ ts F, Passes ε τ ℓ (fun l => (X l).1) ts F then
    ψ (dropSpeeds mk fun a => mergeSpeeds (X (.inl a))
      (listOutput ε τ (localTime τ i u) (localTime τ i w) ℓ (fun l => (X l).1) (.inl a)))
  else 0

theorem measurableSet_forall_mem {ι : Type} [DecidableEq ι] (ε : ℝ) (cs : List (ι × ι × Bool)) {S : Set ℝ}
    (hS : MeasurableSet S) : MeasurableSet {F : ι → Phase | ∀ t ∈ runTimes ε cs F, t ∈ S} := by
  induction cs with
  | nil => simp [runTimes]
  | cons c cs ih =>
    simp only [runTimes, List.forall_mem_cons]
    exact (measurable_stepTime ε c hS).inter (measurable_stepFlights ε c ih)

theorem measurable_listOutput (ε τ u w : ℝ) (ℓ : List (V × V × Bool)) (l : V) :
    Measurable fun X => listOutput ε τ u w ℓ X l := by
  classical
  have h : (fun X => listOutput ε τ u w ℓ X l) = fun X => if RunOk ε ℓ X then
      (flightAt τ (runEnd ε ℓ X l), historySpeed ε ℓ X l,
        if ∃ e ∈ (runTimes ε ℓ X).zip ℓ, MarkAt u w l e.1 e.2 then 1 else 0) else (X l, 0, 0) := by
    funext X
    by_cases h : RunOk ε ℓ X
    · rw [ite_eq_left h, listOutput_of_ok τ u w (by convert h)]
    · rw [ite_eq_right h, listOutput_of_not τ u w (by convert h)]
  rw [h]
  refine Measurable.ite (measurableSet_runOk ε ℓ) ?_ ((measurable_pi_apply l).prodMk measurable_const)
  refine ((measurable_flightAt τ).comp ((measurable_pi_apply l).comp (measurable_runEnd ε ℓ))).prodMk
    ((measurable_historySpeed ε ℓ l).prodMk (Measurable.ite ?_ measurable_const measurable_const))
  have := measurableSet_exists_zip ε id ℓ (R := MarkAt u w l) (measurableSet_markAt u w l)
  simpa only [List.map_id] using this

theorem measurable_slabTest {j : ℕ} (ε τ u w : ℝ) (i : ℕ) (mk : V → Bool) {ψ : (V → Phase × ℝ × ℝ) → ℝ≥0∞}
    (hψ : Measurable ψ) (ℓ : List ((V ⊕ Fin j) × (V ⊕ Fin j) × Bool)) : Measurable (slabTest ε τ u w i mk ψ ℓ) := by
  classical
  have hX : Measurable fun X : V ⊕ Fin j → Phase × ℝ × ℝ => fun l => (X l).1 :=
    measurable_pi_iff.2 fun l => (measurable_pi_apply l).fst
  refine Measurable.ite ?_ (hψ.comp ((measurable_dropSpeeds mk).comp (measurable_pi_iff.2 fun a => ?_)))
    measurable_const
  · simp only [exists_passes_iff]
    exact hX ((measurableSet_runOk ε ℓ).inter ((measurableSet_pairwise ε ℓ).inter
      (measurableSet_forall_mem ε ℓ measurableSet_Ioo)))
  · have h1 := (measurable_listOutput ε τ (localTime τ i u) (localTime τ i w) ℓ (.inl a)).comp hX
    have h2 : Measurable fun X : V ⊕ Fin j → Phase × ℝ × ℝ => X (.inl a) := measurable_pi_apply _
    unfold mergeSpeeds
    exact h1.fst.prodMk ((h2.snd.fst.max h1.snd.fst).prodMk (h2.snd.snd.max h1.snd.snd))

variable [Finite V] {n : Fin (i + 1) → ℕ} {ε τ u w : ℝ} {g : ℕ → Phase → ℝ} {c : ∀ h : ℕ, (Fin h → Phase) → ℝ}
  {mk : V → Bool}

omit [Finite V] in
open Classical in
theorem exists_passes_topLine {W Λ : Type} [DecidableEq W] {e : W → Λ} (he : Function.Injective e) {ε τ : ℝ}
    {ℓ : List (W × W × Bool)} {X : Λ → Phase} (h : ∃ ts F, Passes ε τ ℓ (fun l => X (e l)) ts F) :
    ∃ ts F, Passes ε τ (ℓ.map (mapC e)) X ts F := (exists_passes_map he).2 h

theorem integrand_addSlab (hτ : 0 < τ) (hc : ∀ h (σ : Equiv.Perm (Fin h)) z, c h (z ∘ σ) = c h z)
    (x : Chron (Lines (V ⊕ Fin (n (Fin.last i))) fun k : Fin i => n k.castSucc) i)
    (ℓ : List ((V ⊕ Fin (n (Fin.last i))) × (V ⊕ Fin (n (Fin.last i))) × Bool)) (ψ : (V → Phase × ℝ × ℝ) → ℝ≥0∞)
    (z : Lines V n → Phase) :
    integrand ε τ u w g c x Sum.inl (freshMark mk) (slabTest ε τ u w i mk ψ ℓ) (fun l => z (slabLine n l)) ≤
      integrand ε τ u w g c (addSlab n x ℓ) Sum.inl mk ψ z := by
  classical
  have he := (slabLine_bijective (V := V) n).1
  have hdens : blockDensity (fun l => g ((addSlab n x ℓ).birth l)) c (addSlab n x ℓ).block z =
      blockDensity (fun l => g (x.birth l)) c x.block fun l => z (slabLine n l) := by
    have h := blockDensity_extend (A := Empty) ((Equiv.emptySum Empty _).trans (slabEquiv n)) x.block hc
      (fun l => g ((addSlab n x ℓ).birth l)) z
    rw [finprod_of_isEmpty, one_mul] at h
    refine Eq.trans ?_ (h.trans ?_)
    · rfl
    · change blockDensity (fun l => g ((addSlab n x ℓ).birth (slabLine n l))) c x.block (fun l => z (slabLine n l)) = _
      simp only [addSlab_birth]
  have hreal := realized_relabel (x₁ := x) (x₂ := renameSlab n x) he renameSlab_birth (fun _ => rfl) ε τ z
  have hrec := record_relabel (x₁ := x) (x₂ := renameSlab n x) he renameSlab_birth (fun _ => rfl) ε τ u w z
  unfold integrand
  rw [hdens]
  gcongr
  by_cases h1 : Realized ε τ x fun l => z (slabLine n l)
  swap
  · rw [ite_eq_right h1]
    exact zero_le
  rw [ite_eq_left h1]
  have hX : (fun l =>
      (dropSpeeds (freshMark mk) (fun v => record ε τ u w x (fun l => z (slabLine n l)) (.inl v)) l).1) =
      fun l => (record ε τ u w (renameSlab n x) z (topLine n l)).1 := by
    funext l
    unfold topLine
    rw [hrec]
    unfold dropSpeeds
    split_ifs <;> rfl
  unfold slabTest
  rw [hX]
  split_ifs with h2 h3
  · have h4 := record_extend (x := renameSlab n x) (x' := addSlab n x ℓ) hτ u w rfl
      (fun k => addSlab_contacts_castSucc k) (addSlab_contacts_last (x := x)) (hreal.2 h1)
      (exists_passes_topLine (topLine_injective n) h2)
    refine le_of_eq (congrArg ψ (funext fun a => ?_))
    have h5 := h4.2 (.inl a)
    have h6 : listOutput ε τ (localTime τ i u) (localTime τ i w) (ℓ.map (mapC (topLine n)))
        (fun l => (record ε τ u w (renameSlab n x) z l).1) (.inl a) = _ :=
      listOutput_map (topLine_injective n) τ (localTime τ i u) (localTime τ i w)
        (X := fun l => (record ε τ u w (renameSlab n x) z l).1) (by
          have h7 := (exists_passes_iff.1 h2).1
          convert h7) (.inl a)
    have h8 : record ε τ u w (renameSlab n x) z (.inl a) =
        record ε τ u w x (fun l => z (slabLine n l)) (.inl (.inl a)) := hrec (.inl (.inl a))
    rw [h6, h8] at h5
    by_cases hmk : mk a = true
    · have hd1 : ∀ Y : V → Phase × ℝ × ℝ, dropSpeeds mk Y a = Y a := fun Y => ite_eq_left hmk
      have hd2 : ∀ R : V ⊕ Fin (n (Fin.last i)) → Phase × ℝ × ℝ, dropSpeeds (freshMark mk) R (.inl a) = R (.inl a) :=
        fun R => ite_eq_left (show freshMark mk (.inl a) = true from hmk)
      rw [hd1, hd1, hd2, h5]
    · have hd1 : ∀ Y : V → Phase × ℝ × ℝ, dropSpeeds mk Y a = ((Y a).1, 0) := fun Y => ite_eq_right hmk
      rw [hd1, hd1, h5]
      rfl
  · refine absurd ?_ h3
    exact (record_extend (x := renameSlab n x) (x' := addSlab n x ℓ) hτ u w rfl
      (fun k => addSlab_contacts_castSucc k) (addSlab_contacts_last (x := x)) (hreal.2 h1)
      (exists_passes_topLine (topLine_injective n) h2)).1
  · exact zero_le
  · exact zero_le

/-- **The value with one more slab.** -/
theorem value_addSlab (hτ : 0 < τ) (hc : ∀ h (σ : Equiv.Perm (Fin h)) z, c h (z ∘ σ) = c h z)
    (x : Chron (Lines (V ⊕ Fin (n (Fin.last i))) fun k : Fin i => n k.castSucc) i)
    (ℓ : List ((V ⊕ Fin (n (Fin.last i))) × (V ⊕ Fin (n (Fin.last i))) × Bool)) (ψ : (V → Phase × ℝ × ℝ) → ℝ≥0∞) :
    value ε τ u w g c x Sum.inl (freshMark mk) (slabTest ε τ u w i mk ψ ℓ) ≤
      value ε τ u w g c (addSlab n x ℓ) Sum.inl mk ψ := by
  have h := lintegral_relabel (slabEquiv (V := V) n)
    (integrand ε τ u w g c x Sum.inl (freshMark mk) (slabTest ε τ u w i mk ψ ℓ))
  refine (le_of_eq h.symm).trans (lintegral_mono fun z => ?_)
  exact integrand_addSlab hτ hc x ℓ ψ z

end AddSlab

end HardSphereFluctuations.Proofs.Kinetic.UnfoldAux
