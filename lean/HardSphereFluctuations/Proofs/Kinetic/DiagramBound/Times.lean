-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.DiagramBound.Defs

@[expose] public section

/-!
# The time integrals of the mergers

In each slab the times of the mergers are ordered. This gives `ℓ^a / a!`.
-/

namespace HardSphereFluctuations.Proofs.Kinetic

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

namespace TimesAux

/-! ### The time integral of one merger -/

/-- The time that is left between `max t lo` and `hi`. -/
def timeLeft (lo hi t : ℝ) : ℝ := max (hi - max t lo) 0

lemma timeLeft_nonneg (lo hi t : ℝ) : 0 ≤ timeLeft lo hi t := le_max_right _ _

lemma timeLeft_le {lo ℓ : ℝ} (hℓ : 0 ≤ ℓ) (t : ℝ) : timeLeft lo (lo + ℓ) t ≤ ℓ :=
  max_le (by linarith [le_max_right t lo]) hℓ

lemma measurable_timeLeft (lo hi : ℝ) : Measurable (timeLeft lo hi) := by
  unfold timeLeft
  fun_prop

lemma integral_sub_pow (m hi : ℝ) (a : ℕ) : ∫ x in m..hi, (hi - x) ^ a = (hi - m) ^ (a + 1) / (a + 1) := by
  rw [intervalIntegral.integral_comp_sub_left (fun x => x ^ a) hi, integral_pow]
  simp

lemma lintegral_sub_pow {m hi : ℝ} (h : m ≤ hi) (a : ℕ) :
    ∫⁻ x in Ioc m hi, ENNReal.ofReal ((hi - x) ^ a) = ENNReal.ofReal ((hi - m) ^ (a + 1) / (a + 1)) := by
  have hc : Continuous fun x : ℝ => (hi - x) ^ a := by fun_prop
  rw [← integral_sub_pow, intervalIntegral.integral_of_le h, ofReal_integral_eq_lintegral_ofReal]
  · exact (hc.integrableOn_Icc (a := m) (b := hi)).mono_set Ioc_subset_Icc_self
  · refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun x hx => ?_)
    exact pow_nonneg (sub_nonneg.2 hx.2) a

/-- One more ordered time raises the power by one. -/
lemma lintegral_timeLeft_pow_le {W : Set ℝ} {lo hi : ℝ} (hW : W ⊆ Icc lo hi) (t : ℝ) (a : ℕ) :
    ∫⁻ x in Ioi t ∩ W, ENNReal.ofReal (timeLeft lo hi x ^ a) ≤
      ENNReal.ofReal (timeLeft lo hi t ^ (a + 1) / (a + 1)) := by
  have hsub : Ioi t ∩ W ⊆ Icc (max t lo) hi := fun x hx => ⟨max_le hx.1.le (hW hx.2).1, (hW hx.2).2⟩
  rcases le_or_gt (max t lo) hi with h | h
  · have ht : timeLeft lo hi t = hi - max t lo := max_eq_left (sub_nonneg.2 h)
    have hx : ∀ x ∈ Ioc (max t lo) hi, ENNReal.ofReal (timeLeft lo hi x ^ a) = ENNReal.ofReal ((hi - x) ^ a) := by
      intro x hx
      have h1 : max x lo = x := max_eq_left ((le_max_right t lo).trans hx.1.le)
      rw [timeLeft, h1, max_eq_left (sub_nonneg.2 hx.2)]
    refine (lintegral_mono_set hsub).trans ?_
    rw [setLIntegral_congr Ioc_ae_eq_Icc.symm, setLIntegral_congr_fun measurableSet_Ioc hx, lintegral_sub_pow h, ht]
  · rw [Set.subset_eq_empty hsub (Icc_eq_empty (not_le.2 h))]
    simp

/-! ### One slab -/

/-- The weight of `a` mergers among `e` contacts, when the time `g` is left. -/
noncomputable def mergerWeight (ρ c g : ℝ) (e a : ℕ) : ℝ :=
  (e.choose a : ℝ) * ρ ^ (e - a) * (c * g) ^ a / a.factorial

lemma mergerWeight_nonneg {ρ c g : ℝ} (hρ : 0 ≤ ρ) (hc : 0 ≤ c) (hg : 0 ≤ g) (e a : ℕ) :
    0 ≤ mergerWeight ρ c g e a := by
  unfold mergerWeight
  positivity

lemma mergerWeight_mono {ρ c g g' : ℝ} (hρ : 0 ≤ ρ) (hc : 0 ≤ c) (hg : 0 ≤ g) (h : g ≤ g') (e a : ℕ) :
    mergerWeight ρ c g e a ≤ mergerWeight ρ c g' e a := by
  unfold mergerWeight
  gcongr

lemma mergerWeight_eq_zero {ρ c g : ℝ} {e a : ℕ} (h : e < a) : mergerWeight ρ c g e a = 0 := by
  simp [mergerWeight, Nat.choose_eq_zero_of_lt h]

lemma mergerWeight_zero_right (ρ c g : ℝ) (e : ℕ) : mergerWeight ρ c g e 0 = ρ ^ e := by
  simp [mergerWeight]

/-- Pascal's rule: the first contact is redundant or a merger. -/
lemma mergerWeight_succ_succ (ρ c g : ℝ) (e a : ℕ) :
    mergerWeight ρ c g (e + 1) (a + 1) = ρ * mergerWeight ρ c g e (a + 1) +
      c * ((e.choose a : ℝ) * ρ ^ (e - a) * c ^ a / a.factorial * (g ^ (a + 1) / (a + 1))) := by
  have hf : ((a + 1).factorial : ℝ) = (a + 1) * a.factorial := by
    rw [Nat.factorial_succ]; push_cast; ring
  have h1 : (a.factorial : ℝ) ≠ 0 := by positivity
  have h2 : (a + 1 : ℝ) ≠ 0 := by positivity
  have hp : (e.choose (a + 1) : ℝ) * ρ ^ (e - a) = ρ * ((e.choose (a + 1) : ℝ) * ρ ^ (e - (a + 1))) := by
    rcases le_or_gt (a + 1) e with h | h
    · rw [show e - a = e - (a + 1) + 1 by omega, pow_succ]; ring
    · simp [Nat.choose_eq_zero_of_lt h]
  have hl : mergerWeight ρ c g (e + 1) (a + 1) =
      ((e.choose a : ℝ) * ρ ^ (e - a) + (e.choose (a + 1) : ℝ) * ρ ^ (e - a)) * (c * g) ^ (a + 1) /
        (a + 1).factorial := by
    rw [mergerWeight, Nat.choose_succ_succ, Nat.add_sub_add_right]; push_cast; ring
  rw [hl, hp, mergerWeight, hf]
  field_simp
  ring

/-- The bound for `e` contacts in one slab, when `β` bounds the later slabs. -/
noncomputable def slabSum (ρ c : ℝ) (β : ℕ → ℝ) (g : ℝ) (e s : ℕ) : ℝ :=
  ∑ p ∈ Finset.antidiagonal s, mergerWeight ρ c g e p.1 * β p.2

lemma slabSum_nonneg {ρ c g : ℝ} {β : ℕ → ℝ} (hρ : 0 ≤ ρ) (hc : 0 ≤ c) (hβ : ∀ s, 0 ≤ β s) (hg : 0 ≤ g) (e s : ℕ) :
    0 ≤ slabSum ρ c β g e s :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (mergerWeight_nonneg hρ hc hg _ _) (hβ _)

lemma slabSum_mono {ρ c g g' : ℝ} {β : ℕ → ℝ} (hρ : 0 ≤ ρ) (hc : 0 ≤ c) (hβ : ∀ s, 0 ≤ β s) (hg : 0 ≤ g)
    (h : g ≤ g') (e s : ℕ) : slabSum ρ c β g e s ≤ slabSum ρ c β g' e s :=
  Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_right (mergerWeight_mono hρ hc hg h _ _) (hβ _)

lemma slabSum_zero_left (ρ c : ℝ) (β : ℕ → ℝ) (g : ℝ) (s : ℕ) : slabSum ρ c β g 0 s = β s := by
  rw [slabSum, Finset.sum_eq_single (0, s)]
  · simp [mergerWeight]
  · intro p hp hne
    have h0 : p.1 ≠ 0 := by
      intro h
      refine hne (Prod.ext h ?_)
      have := Finset.mem_antidiagonal.1 hp
      simp only at this ⊢
      omega
    rw [mergerWeight_eq_zero (Nat.pos_of_ne_zero h0), zero_mul]
  · intro h
    exact absurd (Finset.mem_antidiagonal.2 (zero_add s)) h

lemma slabSum_succ_zero (ρ c : ℝ) (β : ℕ → ℝ) (g : ℝ) (e : ℕ) :
    slabSum ρ c β g (e + 1) 0 = ρ * slabSum ρ c β g e 0 := by
  simp only [slabSum, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, mergerWeight_zero_right]
  ring

/-- The part of the recursion in which the first contact is a merger. -/
noncomputable def mergerPart (ρ c : ℝ) (β : ℕ → ℝ) (g : ℝ) (e s : ℕ) : ℝ :=
  ∑ p ∈ Finset.antidiagonal s,
    (e.choose p.1 : ℝ) * ρ ^ (e - p.1) * c ^ p.1 / p.1.factorial * β p.2 * (g ^ (p.1 + 1) / (p.1 + 1))

lemma slabSum_succ_succ (ρ c : ℝ) (β : ℕ → ℝ) (g : ℝ) (e s : ℕ) :
    slabSum ρ c β g (e + 1) (s + 1) = ρ * slabSum ρ c β g e (s + 1) + c * mergerPart ρ c β g e s := by
  simp only [slabSum, mergerPart, Finset.Nat.sum_antidiagonal_succ, mergerWeight_zero_right, mergerWeight_succ_succ,
    mul_add, Finset.mul_sum]
  rw [add_assoc, ← Finset.sum_add_distrib]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun p _ => by ring

lemma slabSum_eq (ρ c : ℝ) (β : ℕ → ℝ) (g : ℝ) (e s : ℕ) :
    slabSum ρ c β g e s = ∑ p ∈ Finset.antidiagonal s,
      (e.choose p.1 : ℝ) * ρ ^ (e - p.1) * c ^ p.1 / p.1.factorial * β p.2 * g ^ p.1 := by
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [mergerWeight, mul_pow]
  ring

lemma lintegral_slabSum_le {ρ c : ℝ} {β : ℕ → ℝ} (hρ : 0 ≤ ρ) (hc : 0 ≤ c) (hβ : ∀ s, 0 ≤ β s) {W : Set ℝ}
    {lo hi : ℝ} (hW : W ⊆ Icc lo hi) (e s : ℕ) (t : ℝ) :
    ∫⁻ x in Ioi t ∩ W, ENNReal.ofReal (slabSum ρ c β (timeLeft lo hi x) e s) ≤
      ENNReal.ofReal (mergerPart ρ c β (timeLeft lo hi t) e s) := by
  have hk : ∀ p : ℕ × ℕ, 0 ≤ (e.choose p.1 : ℝ) * ρ ^ (e - p.1) * c ^ p.1 / p.1.factorial * β p.2 :=
    fun p => mul_nonneg (by positivity) (hβ _)
  have hg := timeLeft_nonneg lo hi
  have hm := measurable_timeLeft lo hi
  simp only [slabSum_eq, mergerPart]
  rw [ENNReal.ofReal_sum_of_nonneg fun p _ => mul_nonneg (hk p) (div_nonneg (pow_nonneg (hg t) _) (by positivity))]
  simp_rw [ENNReal.ofReal_sum_of_nonneg fun p _ => mul_nonneg (hk p) (pow_nonneg (hg _) p.1)]
  rw [lintegral_finsetSum _ fun p _ => ((hm.pow_const p.1).const_mul _).ennreal_ofReal]
  refine Finset.sum_le_sum fun p _ => ?_
  simp_rw [ENNReal.ofReal_mul (hk p)]
  rw [lintegral_const_mul _ (hm.pow_const p.1).ennreal_ofReal]
  gcongr
  exact lintegral_timeLeft_pow_le hW t p.1

/-- The bound for the contacts of one slab, followed by the word `w`. -/
lemma slotBound_replicate_append_le {ι : Type*} {κ : ℝ} (hκ : 0 ≤ κ) (σ : Slot ι) {lo hi : ℝ}
    (hσ : σ.window ⊆ Icc lo hi) (w : List (Slot ι)) {β : ℕ → ℝ} (hβ : ∀ s, 0 ≤ β s)
    (hw : ∀ s t, slotBound κ w s t ≤ ENNReal.ofReal (β s)) (e s : ℕ) (t : ℝ) :
    slotBound κ (List.replicate e σ ++ w) s t ≤
      ENNReal.ofReal (slabSum (2 * (σ.lines.card : ℝ) ^ 2) (κ * (σ.lines.card * √σ.lines.card)) β
        (timeLeft lo hi t) e s) := by
  set ρ := 2 * (σ.lines.card : ℝ) ^ 2 with hρ'
  set c := κ * (σ.lines.card * √σ.lines.card) with hc'
  have hρ : 0 ≤ ρ := by positivity
  have hc : 0 ≤ c := by positivity
  have hg := timeLeft_nonneg lo hi
  induction e generalizing s t with
  | zero => simpa only [List.replicate_zero, List.nil_append, slabSum_zero_left] using hw s t
  | succ e ih =>
    rw [List.replicate_succ, List.cons_append]
    cases s with
    | zero =>
      rw [slotBound, slabSum_succ_zero, ENNReal.ofReal_mul hρ]
      gcongr
      exact ih 0 t
    | succ s =>
      have hp : 0 ≤ mergerPart ρ c β (timeLeft lo hi t) e s :=
        Finset.sum_nonneg fun p _ => mul_nonneg (mul_nonneg (by positivity) (hβ _))
          (div_nonneg (pow_nonneg (hg t) _) (by positivity))
      rw [slotBound, slabSum_succ_succ,
        ENNReal.ofReal_add (mul_nonneg hρ (slabSum_nonneg hρ hc hβ (hg t) _ _)) (mul_nonneg hc hp),
        ENNReal.ofReal_mul hρ, ENNReal.ofReal_mul hc]
      gcongr
      · exact ih (s + 1) t
      · exact (lintegral_mono fun x => ih s x).trans (lintegral_slabSum_le hρ hc hβ hσ e s t)

/-! ### All slabs -/

/-- The sum over the numbers of the mergers in the slabs. -/
noncomputable def tupleSum {L : ℕ} (q : Fin L → ℕ → ℝ) (s : ℕ) : ℝ :=
  ∑ a ∈ Finset.Nat.antidiagonalTuple L s, ∏ i, q i (a i)

lemma tupleSum_nonneg {L : ℕ} {q : Fin L → ℕ → ℝ} (hq : ∀ i a, 0 ≤ q i a) (s : ℕ) : 0 ≤ tupleSum q s :=
  Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun i _ => hq i _

/-- The first slab is split off. -/
lemma tupleSum_succ {L : ℕ} (q : Fin (L + 1) → ℕ → ℝ) (s : ℕ) :
    tupleSum q s = ∑ p ∈ Finset.antidiagonal s, q 0 p.1 * tupleSum (fun i => q i.succ) p.2 := by
  simp only [tupleSum, Finset.mul_sum]
  rw [Finset.sum_sigma']
  refine Finset.sum_nbij' (fun a => ⟨(a 0, ∑ i : Fin L, a i.succ), Fin.tail a⟩) (fun x => Fin.cons x.1.1 x.2)
    ?_ ?_ ?_ ?_ ?_
  · intro a ha
    rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_succ] at ha
    simp [Finset.Nat.mem_antidiagonalTuple, ha, Fin.tail]
  · rintro ⟨⟨k, l⟩, a⟩ ha
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.Nat.mem_antidiagonalTuple] at ha
    simp [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_succ, ha.1, ha.2]
  · intro a _
    exact Fin.cons_self_tail a
  · rintro ⟨⟨k, l⟩, a⟩ ha
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.Nat.mem_antidiagonalTuple] at ha
    simp [ha.2]
  · intro a _
    simp [Fin.prod_univ_succ, Fin.tail]

/-- Terms with more mergers than contacts vanish. -/
lemma tupleSum_eq_piFinset {L : ℕ} {q : Fin L → ℕ → ℝ} {e : Fin L → ℕ} (hq : ∀ i a, e i < a → q i a = 0) (s : ℕ) :
    tupleSum q s = ∑ a ∈ (Fintype.piFinset fun i => Finset.range (e i + 1)) with ∑ i, a i = s, ∏ i, q i (a i) := by
  refine (Finset.sum_subset (fun a ha => ?_) fun a ha hna => ?_).symm
  · exact Finset.Nat.mem_antidiagonalTuple.2 (Finset.mem_filter.1 ha).2
  · have hs := Finset.Nat.mem_antidiagonalTuple.1 ha
    have h : ¬ ∀ i, a i ≤ e i := fun h => hna <| Finset.mem_filter.2
      ⟨Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (Nat.lt_succ_of_le (h i)), hs⟩
    push Not at h
    obtain ⟨i, hi⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (hq i _ hi)

lemma blockWord_succ {ι : Type*} {L : ℕ} (σ : Fin (L + 1) → Slot ι) (e : Fin (L + 1) → ℕ) :
    blockWord σ e = List.replicate (e 0) (σ 0) ++ blockWord (fun i => σ i.succ) fun i => e i.succ := by
  simp only [blockWord, List.finRange_succ, List.flatMap_cons, List.flatMap_map]

/-- The weight of `a` mergers among `e` contacts in one slab, without the powers of `κ`. -/
noncomputable def slabWeight {ι : Type*} (ℓ : ℝ) (σ : Slot ι) (e a : ℕ) : ℝ :=
  mergerWeight (2 * (σ.lines.card : ℝ) ^ 2) (σ.lines.card * √σ.lines.card) ℓ e a

lemma slabWeight_nonneg {ι : Type*} {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (σ : Slot ι) (e a : ℕ) : 0 ≤ slabWeight ℓ σ e a :=
  mergerWeight_nonneg (by positivity) (by positivity) hℓ e a

lemma slabWeight_eq_zero {ι : Type*} (ℓ : ℝ) (σ : Slot ι) {e a : ℕ} (h : e < a) : slabWeight ℓ σ e a = 0 :=
  mergerWeight_eq_zero h

lemma mergerWeight_mul (ρ κ c g : ℝ) (e a : ℕ) : mergerWeight ρ (κ * c) g e a = κ ^ a * mergerWeight ρ c g e a := by
  simp only [mergerWeight, mul_pow]
  ring

lemma slabSum_pow (ρ κ c g : ℝ) (β : ℕ → ℝ) (e s : ℕ) :
    slabSum ρ (κ * c) (fun k => κ ^ k * β k) g e s =
      κ ^ s * ∑ p ∈ Finset.antidiagonal s, mergerWeight ρ c g e p.1 * β p.2 := by
  rw [slabSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [mergerWeight_mul, ← Finset.mem_antidiagonal.1 hp, pow_add]
  ring

/-- The bound for one word of slots, with a sum over all tuples of numbers. -/
lemma slotBound_blockWord_le_tupleSum {ι : Type*} {L : ℕ} {κ ℓ : ℝ} (hκ : 0 ≤ κ) (hℓ : 0 ≤ ℓ) (σ : Fin L → Slot ι)
    (lo : Fin L → ℝ) (hσ : ∀ i, (σ i).window ⊆ Icc (lo i) (lo i + ℓ)) (e : Fin L → ℕ) (s : ℕ) (t : ℝ) :
    slotBound κ (blockWord σ e) s t ≤ ENNReal.ofReal (κ ^ s * tupleSum (fun i => slabWeight ℓ (σ i) (e i)) s) := by
  induction L generalizing s t with
  | zero =>
    cases s with
    | zero => simp [blockWord, slotBound, tupleSum]
    | succ s => simp [blockWord, slotBound]
  | succ L ih =>
    have hq : ∀ (i : Fin L) (a : ℕ), 0 ≤ slabWeight ℓ (σ i.succ) (e i.succ) a := fun i a => slabWeight_nonneg hℓ _ _ a
    have hβ : ∀ k, 0 ≤ κ ^ k * tupleSum (fun i : Fin L => slabWeight ℓ (σ i.succ) (e i.succ)) k :=
      fun k => mul_nonneg (pow_nonneg hκ k) (tupleSum_nonneg hq k)
    rw [blockWord_succ, tupleSum_succ]
    refine (slotBound_replicate_append_le hκ (σ 0) (hσ 0) _ hβ
      (fun k x => ih (fun i => σ i.succ) (fun i => lo i.succ) (fun i => hσ i.succ) (fun i => e i.succ) k x)
      (e 0) s t).trans (ENNReal.ofReal_le_ofReal ?_)
    refine (slabSum_mono (by positivity) (by positivity) hβ (timeLeft_nonneg _ _ _) (timeLeft_le hℓ t) _ _).trans ?_
    exact (slabSum_pow _ _ _ _ _ _ _).le

end TimesAux

/-- The bound for one word of slots: a sum over the numbers of the mergers in the slabs. The windows may overlap. -/
theorem slotBound_blockWord_le {ι : Type*} {L : ℕ} {κ ℓ : ℝ} (hκ : 0 ≤ κ) (hℓ : 0 ≤ ℓ) (σ : Fin L → Slot ι)
    (lo : Fin L → ℝ) (hσ : ∀ i, (σ i).window ⊆ Icc (lo i) (lo i + ℓ)) (e : Fin L → ℕ) (s : ℕ) (t : ℝ) :
    slotBound κ (blockWord σ e) s t ≤
      ENNReal.ofReal (κ ^ s * ∑ a ∈ (Fintype.piFinset fun i => Finset.range (e i + 1)) with ∑ i, a i = s,
        ∏ i, ((e i).choose (a i) : ℝ) * (2 * ((σ i).lines.card : ℝ) ^ 2) ^ (e i - a i) *
          (((σ i).lines.card * √((σ i).lines.card)) * ℓ) ^ a i / (a i).factorial) := by
  refine (TimesAux.slotBound_blockWord_le_tupleSum hκ hℓ σ lo hσ e s t).trans_eq ?_
  rw [TimesAux.tupleSum_eq_piFinset (e := e) fun i a h => TimesAux.slabWeight_eq_zero ℓ (σ i) h]
  rfl

/-- The sum over the numbers of the contacts. -/
theorem sum_slotBound_le {ι : Type*} {L : ℕ} {κ ℓ : ℝ} (hκ : 0 ≤ κ) (hℓ : 0 ≤ ℓ) (σ : Fin L → Slot ι)
    (lo : Fin L → ℝ) (hσ : ∀ i, (σ i).window ⊆ Icc (lo i) (lo i + ℓ)) (n : Fin L → ℕ) (hn : ∀ i, (σ i).lines.card = n i)
    (K s : ℕ) (t : ℝ) :
    ∑ e ∈ Fintype.piFinset fun i => Finset.range (n i + K + 1), slotBound κ (blockWord σ e) s t ≤
      ENNReal.ofReal (κ ^ s * mergerSum n K s ℓ) := by
  refine (Finset.sum_le_sum fun e _ => slotBound_blockWord_le hκ hℓ σ lo hσ e s t).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun e _ => ?_, mergerSum, Finset.mul_sum]
  · simp only [hn]; exact le_rfl
  · refine mul_nonneg (pow_nonneg hκ s) (Finset.sum_nonneg fun a _ => Finset.prod_nonneg fun i _ => ?_)
    positivity

end HardSphereFluctuations.Proofs.Kinetic
