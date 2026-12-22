-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.Marked
public import Mathlib.Data.Set.Card.Arithmetic

@[expose] public section

/-!
# The diagrams of high complexity

The published bound (3.10) is for histories with a fixed number `n` of atoms and a fixed complexity `ρ`. Here it is summed
over all `n` and over `ρ > K`. The factor `(C h)^{C h}` of the initial cumulants and the number of lists of the links are a
power of `|log ε|` with an exponent of order `ρ`, since `h ≤ ρ` and `h` is at most the number of lines of the first slab.
-/

namespace HardSphereFluctuations.Proofs.Kinetic

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

namespace TailAux

/-! ### Counting the lines with an initial link -/

/-- A forest with the vertices in `S` has at most `|S|` edges: each edge joins two classes of the earlier edges. -/
theorem length_add_classes_le {α : Type*} {S : Set α} (hS : S.Finite) (l : List (α × α))
    (hmem : ∀ e ∈ l, e.1 ∈ S ∧ e.2 ∈ S)
    (hforest : ∀ (before after : List (α × α)) (e : α × α), l = before ++ e :: after →
      ¬ Relation.EqvGen (fun a b => (a, b) ∈ before) e.1 e.2) :
    l.length + (Quot.mk (fun a b => (a, b) ∈ l) '' S).ncard ≤ S.ncard := by
  induction l using List.reverseRecOn with
  | nil => simpa using ncard_image_le hS
  | append_singleton l e ih =>
    have h1 := ih (fun e' he' => hmem e' (by simp [he'])) fun before after e' h =>
      hforest before (after ++ [e]) e' (by simp [h])
    have he := hforest l [] e rfl
    have hS' := hmem e (by simp)
    let φ : Quot (fun a b => (a, b) ∈ l) → Quot (fun a b => (a, b) ∈ l ++ [e]) :=
      Quot.map id fun a b h => by simp only [id]; exact List.mem_append_left _ h
    have himg : Quot.mk (fun a b => (a, b) ∈ l ++ [e]) '' S = φ '' (Quot.mk (fun a b => (a, b) ∈ l) '' S) := by
      rw [image_image]; rfl
    have hfin : (Quot.mk (fun a b => (a, b) ∈ l) '' S).Finite := hS.image _
    have hlt : (φ '' (Quot.mk (fun a b => (a, b) ∈ l) '' S)).ncard < (Quot.mk (fun a b => (a, b) ∈ l) '' S).ncard := by
      refine lt_of_le_of_ne (ncard_image_le hfin) fun h => he ?_
      refine Quot.eqvGen_exact (injOn_of_ncard_image_eq h hfin (mem_image_of_mem _ hS'.1) (mem_image_of_mem _ hS'.2) ?_)
      exact Quot.sound (by simp)
    rw [himg, List.length_append, List.length_singleton]
    omega

/-- The number of the elements of a set that is covered by sets with at most `n` elements. -/
theorem ncard_le_mul {α ι : Type*} [Finite α] [Finite ι] {S : Set α} {t : Set ι} {s : ι → Set α} {n : ℕ}
    (hS : S ⊆ ⋃ i ∈ t, s i) (hn : ∀ i ∈ t, (s i).ncard ≤ n) : S.ncard ≤ t.ncard * n := by
  classical
  have := Fintype.ofFinite t
  have h1 : S ⊆ ⋃ i : t, s i := fun x hx => by
    obtain ⟨i, hi, hx⟩ := mem_iUnion₂.1 (hS hx)
    exact mem_iUnion.2 ⟨⟨i, hi⟩, hx⟩
  calc S.ncard ≤ (⋃ i : t, s i).ncard := ncard_le_ncard h1 (toFinite _)
    _ ≤ ∑ i : t, (s i).ncard := ncard_iUnion_le_of_fintype _
    _ ≤ ∑ _i : t, n := Finset.sum_le_sum fun i _ => hn i i.2
    _ = t.ncard * n := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

section Lines

variable {L r : ℕ} {G : Diagram L r} {ε : ℝ} {Γ : ℕ}

theorem length_links_le (hG : G.HasForestLinks) : G.links.length ≤ Nat.card {l // G.IsLinked l} := by
  have h := length_add_classes_le (S := {l | G.IsLinked l}) (toFinite _) G.links
    (fun e he => ⟨⟨e, he, .inl rfl⟩, ⟨e, he, .inr rfl⟩⟩) hG.links_forest
  exact (Nat.le_add_right _ _).trans h

theorem componentOf_ncard_le {tied : G.Line → Prop} (hG : G.IsLayered ε Γ tied) (i : Fin L) (l : G.Line) :
    (G.componentOf i l).ncard ≤ sizeCap ε L (i + 1) * sizeCap ε L (i + 1) := by
  have h1 : G.componentOf i l ⊆ ⋃ c ∈ G.clusterOf i '' G.componentOf i l, c := fun k hk =>
    mem_iUnion₂.2 ⟨G.clusterOf i k, mem_image_of_mem _ hk, Relation.EqvGen.refl k⟩
  refine (ncard_le_mul h1 (n := sizeCap ε L (i + 1)) ?_).trans (Nat.mul_le_mul_right _ (hG.component_lt i l).le)
  rintro _ ⟨k, _, rfl⟩
  exact hG.cluster_le i k

/-- A slab has at most `A_i Λ_i²` lines. -/
theorem present_ncard_le {tied : G.Line → Prop} (hG : G.IsLayered ε Γ tied) (i : Fin L) :
    (G.present i).ncard ≤ rootCap ε L (i + 1) * (sizeCap ε L (i + 1) * sizeCap ε L (i + 1)) := by
  have h1 : G.present i ⊆ ⋃ l' ∈ {l' | G.IsTop i l'}, G.componentOf i l' := fun l hl => by
    obtain ⟨l', h, h'⟩ := hG.rooted i l hl
    exact mem_iUnion₂.2 ⟨l', h, Relation.EqvGen.symm _ _ h'⟩
  refine (ncard_le_mul h1 fun l' _ => componentOf_ncard_le hG i l').trans (Nat.mul_le_mul_right _ ?_)
  exact (Nat.le_add_right _ _).trans (hG.top_le i)

theorem isPresent_of_isLinked (hG : G.HasForestLinks) (hL : 0 < L) {l : G.Line} (hl : G.IsLinked l) :
    G.IsPresent ⟨0, hL⟩ l := by
  have hb : (G.birth l : ℕ) = 0 := by
    obtain ⟨e, he, rfl | rfl⟩ := hl
    exacts [(hG.links_birth e he).1, (hG.links_birth e he).2]
  have hb' : G.birth l ≤ ⟨0, hL⟩ := Fin.le_def.2 hb.le
  rcases l with a | p
  · exact hb'
  · exact ⟨hb', Fin.le_def.2 (Nat.zero_le _)⟩

/-- The number of linked lines is at most a power of `⌈|log ε|⌉`. -/
theorem card_isLinked_le (hG : G.IsLayered ε Γ G.IsLinked) (hF : G.HasForestLinks) (hL : 0 < L) :
    Nat.card {l // G.IsLinked l} ≤ ⌈|Real.log ε|⌉₊ ^ (61 * 900 ^ (L - 1)) := by
  have h1 : Nat.card {l // G.IsLinked l} ≤ (G.present ⟨0, hL⟩).ncard :=
    ncard_le_ncard (s := {l | G.IsLinked l}) (fun _ hl => isPresent_of_isLinked hF hL hl) (toFinite _)
  refine h1.trans ((present_ncard_le hG ⟨0, hL⟩).trans (le_of_eq ?_))
  simp only [rootCap, sizeCap, zero_add, ← pow_add]
  congr 1
  ring

theorem card_isLinked_le_complexity : Nat.card {l // G.IsLinked l} ≤ G.complexity G.IsLinked := Nat.le_add_right _ _

end Lines

/-! ### The extra factor of one diagram -/

/-- The exponent in the bound of the extra factor. -/
def extraExponent (C m : ℕ) : ℕ := (m + 1) * C + 1 + m

/-- `(C h)^{C h} 4^k k! ≤ A^{a ρ}` for `k ≤ h ≤ min(ρ, A^m)`. -/
theorem extraFactor_le {A C h k m ρ : ℕ} (hA : C + 4 ≤ A) (hk : k ≤ h) (hm : h ≤ A ^ m) (hρ : h ≤ ρ) :
    (C * h) ^ (C * h) * (4 ^ k * k.factorial) ≤ (A ^ extraExponent C m) ^ ρ := by
  have hA1 : 1 ≤ A := by omega
  have h1 : (C * h) ^ (C * h) ≤ (A ^ ((m + 1) * C)) ^ ρ := by
    calc (C * h) ^ (C * h) ≤ (A ^ (m + 1)) ^ (C * h) := by
          refine Nat.pow_le_pow_left ?_ _
          rw [pow_succ, mul_comm]
          exact Nat.mul_le_mul hm (by omega)
      _ ≤ (A ^ (m + 1)) ^ (C * ρ) := Nat.pow_le_pow_right (Nat.one_le_pow _ _ hA1) (Nat.mul_le_mul_left _ hρ)
      _ = (A ^ ((m + 1) * C)) ^ ρ := by rw [pow_mul, ← pow_mul A]
  have h2 : 4 ^ k ≤ A ^ ρ := (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right hA1 (hk.trans hρ))
  have h3 : k.factorial ≤ (A ^ m) ^ ρ :=
    (Nat.factorial_le_pow k).trans <| (Nat.pow_le_pow_left (hk.trans hm) _).trans
      (Nat.pow_le_pow_right (Nat.one_le_pow _ _ hA1) (hk.trans hρ))
  calc (C * h) ^ (C * h) * (4 ^ k * k.factorial) ≤ (A ^ ((m + 1) * C)) ^ ρ * (A ^ ρ * (A ^ m) ^ ρ) :=
        Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h3)
    _ = (A ^ extraExponent C m) ^ ρ := by
        rw [← mul_pow, ← mul_pow, extraExponent, pow_add, pow_add, pow_one, mul_assoc]

/-! ### Comparison of the integrals -/

theorem linkKernel_le {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) (z z' : Phase) :
    ENNReal.ofReal (linkKernel ε (ε ^ (1 / 81 : ℝ)) z z') ≤ 2 * ENNReal.ofReal (historyLink ε z z') := by
  have h0 : 0 ≤ ε ^ (1 / 81 : ℝ) := Real.rpow_nonneg hε.1.le _
  have h1 : ε ^ (1 / 81 : ℝ) ≤ 1 := Real.rpow_le_one hε.1.le hε.2 (by norm_num)
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  unfold linkKernel historyLink
  split_ifs <;> linarith

theorem coarseIntegral_le {L r : ℕ} (G : Diagram L r) {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) (τ : ℝ)
    (g : Fin L → Phase → ℝ≥0∞) : G.coarseIntegral ε τ g ≤ 2 ^ G.links.length * G.historyIntegral ε τ g := by
  have hprod : ∀ z : G.Line → Phase,
      (G.links.map fun e => ENNReal.ofReal (linkKernel ε (ε ^ (1 / 81 : ℝ)) (z e.1) (z e.2))).prod ≤
        2 ^ G.links.length * (G.links.map fun e => ENNReal.ofReal (historyLink ε (z e.1) (z e.2))).prod := fun z => by
    induction G.links with
    | nil => simp
    | cons e l ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons]
      refine (mul_le_mul' (linkKernel_le hε _ _) ih).trans (le_of_eq ?_)
      ring
  unfold Diagram.coarseIntegral Diagram.historyIntegral
  rw [mul_left_comm, ← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)]
  refine mul_le_mul_right (lintegral_mono fun z => ?_) _
  rw [mul_left_comm]
  exact mul_le_mul_right (hprod z) _

/-- The terms of `coarseSum` and of `historySum`. -/
theorem coarseTerm_le {L r Γ C : ℕ} {G : Diagram L r} {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) (hL : 0 < L)
    (hA : C + 4 ≤ ⌈|Real.log ε|⌉₊) (hG : G.IsLayered ε Γ G.IsLinked) (hF : G.HasForestLinks) (τ : ℝ)
    (g : Fin L → Phase → ℝ≥0∞) :
    ((C * Nat.card {l // G.IsLinked l} : ℕ) : ℝ≥0∞) ^ (C * Nat.card {l // G.IsLinked l}) *
        (∏ i, ((G.fresh i).factorial : ℝ≥0∞))⁻¹ * G.coarseIntegral ε τ g ≤
      (((⌈|Real.log ε|⌉₊ ^ extraExponent C (61 * 900 ^ (L - 1)) : ℕ) : ℝ≥0∞)) ^ G.complexity G.IsLinked *
        ((2 ^ G.links.length * (G.links.length.factorial : ℝ≥0∞) * ∏ i, ((G.fresh i).factorial : ℝ≥0∞))⁻¹ *
          G.historyIntegral ε τ g) := by
  have key := extraFactor_le hA (length_links_le hF) (card_isLinked_le hG hF hL) card_isLinked_le_complexity
  set h := Nat.card {l // G.IsLinked l}
  set k := G.links.length
  set F : ℝ≥0∞ := ∏ i, ((G.fresh i).factorial : ℝ≥0∞)
  set A := ⌈|Real.log ε|⌉₊
  set J := G.historyIntegral ε τ g
  have hc0 : (2 ^ k * (k.factorial : ℝ≥0∞)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ two_ne_zero) (Nat.cast_ne_zero.2 k.factorial_ne_zero)
  have hct : (2 ^ k * (k.factorial : ℝ≥0∞)) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top) (ENNReal.natCast_ne_top _)
  have hF' : F⁻¹ = (2 ^ k * (k.factorial : ℝ≥0∞)) * (2 ^ k * (k.factorial : ℝ≥0∞) * F)⁻¹ := by
    rw [ENNReal.mul_inv (.inl hc0) (.inl hct), ← mul_assoc, ENNReal.mul_inv_cancel hc0 hct, one_mul]
  have key' : ((C * h : ℕ) : ℝ≥0∞) ^ (C * h) * (4 ^ k * (k.factorial : ℝ≥0∞)) ≤
      ((A ^ extraExponent C (61 * 900 ^ (L - 1)) : ℕ) : ℝ≥0∞) ^ G.complexity G.IsLinked := by
    exact_mod_cast key
  calc ((C * h : ℕ) : ℝ≥0∞) ^ (C * h) * F⁻¹ * G.coarseIntegral ε τ g
      ≤ ((C * h : ℕ) : ℝ≥0∞) ^ (C * h) * F⁻¹ * (2 ^ k * J) := mul_le_mul_right (coarseIntegral_le G hε τ g) _
    _ = ((C * h : ℕ) : ℝ≥0∞) ^ (C * h) * (4 ^ k * (k.factorial : ℝ≥0∞)) *
          ((2 ^ k * (k.factorial : ℝ≥0∞) * F)⁻¹ * J) := by
        have h4 : (4 : ℝ≥0∞) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
        rw [hF', h4]; ring
    _ ≤ _ := mul_le_mul_left key' _

/-! ### Powers of the logarithm against powers of `ε` -/

theorem eventually_log_large (n : ℕ) : ∀ᶠ ε : ℝ in 𝓝[>] 0, n ≤ ⌈|Real.log ε|⌉₊ := by
  filter_upwards [Ioc_mem_nhdsGT (Real.exp_pos (-n))] with ε hε
  have h : Real.log ε ≤ -n := (Real.log_le_iff_le_exp hε.1).2 hε.2
  have h2 : (n : ℝ) ≤ |Real.log ε| := by
    rw [abs_of_nonpos (h.trans (by simp))]; linarith
  exact_mod_cast h2.trans (Nat.le_ceil _)

/-- `⌈|log ε|⌉^a ε^c |log ε|^{C₁} ≤ ε^{c/2} / 2` for small `ε`. -/
theorem eventually_gain (a : ℕ) {c : ℝ} (hc : 0 < c) (C₁ : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ((⌈|Real.log ε|⌉₊ ^ a : ℕ) : ℝ) * (ε ^ c * |Real.log ε| ^ C₁) ≤ ε ^ (c / 2) * (1 / 2) := by
  have h1 := (isLittleO_abs_log_rpow_rpow_nhdsGT_zero (2 * a + C₁) (neg_lt_zero.2 (half_pos hc))).bound
    (show (0 : ℝ) < 1 / 2 by norm_num)
  filter_upwards [h1, eventually_log_large 3, self_mem_nhdsWithin] with ε h1 h3 hε
  have hε : 0 < ε := hε
  have hlog : 2 ≤ |Real.log ε| := by
    have h4 : (⌈|Real.log ε|⌉₊ : ℝ) < |Real.log ε| + 1 := Nat.ceil_lt_add_one (abs_nonneg _)
    have h5 : (3 : ℝ) ≤ ⌈|Real.log ε|⌉₊ := by exact_mod_cast h3
    linarith
  set ℓ := |Real.log ε|
  have hℓ : 0 < ℓ := by linarith
  have hceil : (⌈ℓ⌉₊ : ℝ) ≤ ℓ ^ 2 := by
    have h4 : (⌈ℓ⌉₊ : ℝ) < ℓ + 1 := Nat.ceil_lt_add_one hℓ.le
    nlinarith
  have hpow : ((⌈ℓ⌉₊ ^ a : ℕ) : ℝ) ≤ ℓ ^ (2 * a : ℝ) := by
    have h5 : ℓ ^ (2 * a : ℝ) = (ℓ ^ 2) ^ a := by
      rw [← pow_mul, ← Real.rpow_natCast]; push_cast; rfl
    rw [h5, Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hceil _
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at h1
  calc ((⌈ℓ⌉₊ ^ a : ℕ) : ℝ) * (ε ^ c * ℓ ^ C₁) ≤ ℓ ^ (2 * a : ℝ) * (ε ^ c * ℓ ^ C₁) :=
        mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = ε ^ c * ℓ ^ (2 * a + C₁) := by rw [Real.rpow_add hℓ]; ring
    _ ≤ ε ^ c * (1 / 2 * ε ^ (-(c / 2))) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = ε ^ (c / 2) * (1 / 2) := by
        rw [mul_left_comm, ← Real.rpow_add hε, mul_comm]; congr 2; ring

/-- `C (T / L)^{1/10} ≤ 1/2` for large `L`. -/
theorem eventually_base_le (C T : ℝ) : ∀ᶠ L : ℕ in atTop, C * (T / L) ^ (1 / 10 : ℝ) ≤ 1 / 2 := by
  have h1 : Tendsto (fun L : ℕ => T / (L : ℝ)) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat T
  have h2 : Tendsto (fun L : ℕ => C * (T / (L : ℝ)) ^ (1 / 10 : ℝ)) atTop (𝓝 (C * 0 ^ (1 / 10 : ℝ))) :=
    (h1.rpow_const (.inr (by norm_num))).const_mul C
  rw [Real.zero_rpow (by norm_num), mul_zero] at h2
  exact h2.eventually_le_const (by norm_num)

/-- The bound of one pair `(n, ρ)`. -/
theorem pair_bound {C C₁ T P c ε : ℝ} {L r K a n ρ : ℕ} (hC : 0 < C) (hC₁ : 0 ≤ C₁) (hT : 0 < T) (hL : 0 < L)
    (hc : 0 < c) (hε : ε ∈ Ioc (0 : ℝ) 1) (hbase : C * (T / L) ^ (1 / 10 : ℝ) ≤ 1 / 2)
    (hgain : ((⌈|Real.log ε|⌉₊ ^ a : ℕ) : ℝ) * (ε ^ c * |Real.log ε| ^ C₁) ≤ ε ^ (c / 2) * (1 / 2))
    (hsmall : C₁ * ε ≤ 1 / 4) (hK : P + r / 81 + 1 ≤ c / 2 * K) (hρ : K < ρ) :
    ((⌈|Real.log ε|⌉₊ ^ a : ℕ) : ℝ) ^ ρ * (C₁ * (C ^ n * (T / L) ^ (n / 10 : ℝ)) *
      (ε ^ (c * ρ) * |Real.log ε| ^ (C₁ * ρ)) * ε ^ (-(r / 81 : ℝ))) ≤ ε ^ P / 4 * ((1 / 2) ^ n * (1 / 2) ^ ρ) := by
  have hε0 := hε.1
  have hL' : (0 : ℝ) < L := Nat.cast_pos.2 hL
  have hτ : 0 ≤ T / L := by positivity
  have h1 : C ^ n * (T / L) ^ (n / 10 : ℝ) ≤ (1 / 2) ^ n := by
    have h : (T / L) ^ (n / 10 : ℝ) = ((T / L) ^ (1 / 10 : ℝ)) ^ n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hτ]; congr 1; ring
    rw [h, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hbase _
  have h2 : ((⌈|Real.log ε|⌉₊ ^ a : ℕ) : ℝ) ^ ρ * (ε ^ (c * ρ) * |Real.log ε| ^ (C₁ * ρ)) ≤
      ε ^ (P + r / 81 + 1) * (1 / 2) ^ ρ := by
    calc ((⌈|Real.log ε|⌉₊ ^ a : ℕ) : ℝ) ^ ρ * (ε ^ (c * ρ) * |Real.log ε| ^ (C₁ * ρ))
        = (((⌈|Real.log ε|⌉₊ ^ a : ℕ) : ℝ) * (ε ^ c * |Real.log ε| ^ C₁)) ^ ρ := by
          rw [Real.rpow_mul hε0.le, Real.rpow_mul (abs_nonneg _), Real.rpow_natCast, Real.rpow_natCast, mul_pow,
            mul_pow]
      _ ≤ (ε ^ (c / 2) * (1 / 2)) ^ ρ := pow_le_pow_left₀ (by positivity) hgain _
      _ = ε ^ (c / 2 * ρ) * (1 / 2) ^ ρ := by rw [mul_pow, Real.rpow_mul hε0.le, Real.rpow_natCast]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hε0 hε.2 (hK.trans ?_)) (by positivity)
          exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 hρ.le) (by positivity)
  have h3 : ε ^ (P + r / 81 + 1) * ε ^ (-(r / 81 : ℝ)) = ε ^ P * ε := by
    rw [← Real.rpow_add hε0, ← Real.rpow_add_one hε0.ne']; congr 1; ring
  calc _ = C₁ * (C ^ n * (T / L) ^ (n / 10 : ℝ)) * (((⌈|Real.log ε|⌉₊ ^ a : ℕ) : ℝ) ^ ρ *
          (ε ^ (c * ρ) * |Real.log ε| ^ (C₁ * ρ))) * ε ^ (-(r / 81 : ℝ)) := by ring
    _ ≤ C₁ * (1 / 2) ^ n * (ε ^ (P + r / 81 + 1) * (1 / 2) ^ ρ) * ε ^ (-(r / 81 : ℝ)) := by gcongr
    _ = (C₁ * ε) * (ε ^ P * ((1 / 2) ^ n * (1 / 2) ^ ρ)) := by
        linear_combination (C₁ * (1 / 2) ^ n * (1 / 2) ^ ρ) * h3
    _ ≤ 1 / 4 * (ε ^ P * ((1 / 2) ^ n * (1 / 2) ^ ρ)) := mul_le_mul_of_nonneg_right hsmall (by positivity)
    _ = _ := by ring

/-- `∑_{n, ρ} 2^{-n} 2^{-ρ} = 4`. -/
theorem tsum_half_half : ∑' p : ℕ × ℕ, ENNReal.ofReal ((1 / 2) ^ p.1 * (1 / 2) ^ p.2) = 4 := by
  have h : ∀ n : ℕ, ENNReal.ofReal ((1 / 2) ^ n) = 2⁻¹ ^ n := fun n => by
    rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  have h2 : ∀ p : ℕ × ℕ, ENNReal.ofReal ((1 / 2) ^ p.1 * (1 / 2) ^ p.2) = 2⁻¹ ^ p.1 * 2⁻¹ ^ p.2 := fun p => by
    rw [ENNReal.ofReal_mul (by positivity), h, h]
  rw [tsum_congr h2, ENNReal.tsum_prod' (f := fun p : ℕ × ℕ => (2⁻¹ : ℝ≥0∞) ^ p.1 * 2⁻¹ ^ p.2)]
  simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
  norm_num

/-! ### Summation over the number of atoms and the complexity -/

open Classical in
/-- `coarseSum` is at most the sum over `n` and `ρ > K` of `historySum`, each with the extra factor. -/
theorem coarseSum_le {ε T : ℝ} {Γ L r C K : ℕ} (hε : ε ∈ Ioc (0 : ℝ) 1) (hL : 0 < L)
    (hA : C + 4 ≤ ⌈|Real.log ε|⌉₊) (g : Fin L → Phase → ℝ≥0∞) :
    coarseSum ε T Γ L r C K g ≤ ∑' p : ℕ × ℕ, if K < p.2 then
      (((⌈|Real.log ε|⌉₊ ^ extraExponent C (61 * 900 ^ (L - 1)) : ℕ) : ℝ≥0∞)) ^ p.2 * historySum ε T Γ L r p.1 p.2 g
      else 0 := by
  set Y : ℝ≥0∞ := ((⌈|Real.log ε|⌉₊ ^ extraExponent C (61 * 900 ^ (L - 1)) : ℕ) : ℝ≥0∞)
  have h1 : ∀ p : ℕ × ℕ, (if K < p.2 then Y ^ p.2 * historySum ε T Γ L r p.1 p.2 g else 0) =
      ∑' G : Diagram L r, if K < p.2 then Y ^ p.2 * (if G.IsLayered ε Γ G.IsLinked ∧ G.HasForestLinks ∧
        ∑ i, (G.contacts i).length = p.1 ∧ G.complexity G.IsLinked = p.2 then
          (2 ^ G.links.length * (G.links.length.factorial : ℝ≥0∞) * ∏ i, ((G.fresh i).factorial : ℝ≥0∞))⁻¹ *
            G.historyIntegral ε (T / L) g else 0) else 0 := fun p => by
    split_ifs
    · rw [historySum, ENNReal.tsum_mul_left]
    · simp
  rw [tsum_congr h1, ENNReal.tsum_comm, coarseSum]
  refine ENNReal.tsum_le_tsum fun G => ?_
  split_ifs with hG
  · obtain ⟨hG, hF, hK⟩ := hG
    refine le_trans ?_ (ENNReal.le_tsum (∑ i, (G.contacts i).length, G.complexity G.IsLinked))
    rw [ite_eq_left hK, ite_eq_left ⟨hG, hF, rfl, rfl⟩]
    exact coarseTerm_le hε hL hA hG hF _ g
  · exact zero_le

end TailAux

variable {β T : ℝ} {f₀ : Vec3 → Vec3 → ℝ} {f : ℝ → Vec3 → Vec3 → ℝ}

/-- **The tail of the complexity.** `L` depends on `b`, `B`, `T`, `Γ` only; `K` depends on `r`, `C`, `P`. -/
theorem highComplexity_le (hf : IsRegularBoltzmannFlow β T f₀ f) (hCB : CoarseHistoryBound) {b : ℝ} (hb : 0 < b) (B : ℝ) :
    ∀ᶠ Γ : ℕ in atTop, ∀ᶠ L : ℕ in atTop, ∀ (r C : ℕ) (P : ℝ), ∃ K : ℕ, ∃ ε₀ : ℝ,
      0 < ε₀ ∧ ∀ ε ∈ Ioc 0 ε₀, ∀ g : Fin L → Phase → ℝ≥0∞, IsBirthFamily b B g →
        coarseSum ε T Γ L r C K g ≤ ENNReal.ofReal (ε ^ P) := by
  filter_upwards [hCB β T f₀ f hf b B hb] with Γ hΓ
  obtain ⟨C₀, hC₀, hΓ⟩ := hΓ
  filter_upwards [hΓ, TailAux.eventually_base_le C₀ T, eventually_gt_atTop 0] with L hbound hbase hL r C P
  obtain ⟨c, C₁, ε₁, hc, hC₁, hε₁, hbound⟩ := hbound r
  obtain ⟨K, hK⟩ := exists_nat_ge ((P + r / 81 + 1) / (c / 2))
  have hK' : P + r / 81 + 1 ≤ c / 2 * K := by rwa [div_le_iff₀ (half_pos hc), mul_comm] at hK
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, C₁ * ε ≤ 1 / 4 := by
    have h : Tendsto (fun ε : ℝ => C₁ * ε) (𝓝 0) (𝓝 (C₁ * 0)) := tendsto_id.const_mul C₁
    rw [mul_zero] at h
    exact (h.eventually_le_const (by norm_num)).filter_mono nhdsWithin_le_nhds
  have hev := (((TailAux.eventually_gain (TailAux.extraExponent C (61 * 900 ^ (L - 1))) hc C₁).and hsmall).and
    (TailAux.eventually_log_large (C + 4))).and (Ioc_mem_nhdsGT (lt_min hε₁ one_pos))
  obtain ⟨ε₀, hε₀, hev⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hev
  refine ⟨K, ε₀, hε₀, fun ε hε g hg => ?_⟩
  obtain ⟨⟨⟨hgain, hsm⟩, hlog⟩, hε'⟩ := hev hε
  have hε1 : ε ∈ Ioc (0 : ℝ) 1 := ⟨hε'.1, hε'.2.trans (min_le_right _ _)⟩
  have hP : 0 ≤ ε ^ P / 4 := div_nonneg (Real.rpow_nonneg hε1.1.le _) (by norm_num)
  calc coarseSum ε T Γ L r C K g
      ≤ _ := TailAux.coarseSum_le hε1 hL hlog g
    _ ≤ ∑' p : ℕ × ℕ, ENNReal.ofReal (ε ^ P / 4) * ENNReal.ofReal ((1 / 2) ^ p.1 * (1 / 2) ^ p.2) := by
        refine ENNReal.tsum_le_tsum fun p => ?_
        split_ifs with hp
        · refine (mul_le_mul_right (hbound ε ⟨hε'.1, hε'.2.trans (min_le_left _ _)⟩ g hg p.1 p.2) _).trans ?_
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg _),
            ← ENNReal.ofReal_mul (pow_nonneg (Nat.cast_nonneg _) _), ← ENNReal.ofReal_mul hP]
          exact ENNReal.ofReal_le_ofReal
            (TailAux.pair_bound hC₀ hC₁ hf.time_pos hL hc hε1 hbase hgain hsm hK' hp)
        · exact zero_le
    _ = ENNReal.ofReal (ε ^ P) := by
        rw [ENNReal.tsum_mul_left, TailAux.tsum_half_half, ← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul hP,
          div_mul_cancel₀ _ (by norm_num)]

end HardSphereFluctuations.Proofs.Kinetic
