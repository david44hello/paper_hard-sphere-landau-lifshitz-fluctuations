-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.DiagramBound.ShapeMarked
public import HardSphereFluctuations.Proofs.Kinetic.DiagramBound.Series

@[expose] public section

/-!
# The sum over all diagrams

`diagramSum_le_of_shape` adds the bounds of the single shapes. The theorem `diagramSum_le` follows from it.
-/

namespace HardSphereFluctuations.Proofs.Kinetic

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

theorem shapeNumber_mono_base {L : ℕ} {c c' : ℝ} (hc : 0 ≤ c) (h : c ≤ c') (n : Fin L → ℕ) (K s : ℕ) {ℓ : ℝ}
    (hℓ : 0 ≤ ℓ) : shapeNumber c n K s ℓ ≤ shapeNumber c' n K s ℓ := by
  have := mergerSum_nonneg n K s hℓ
  unfold shapeNumber
  gcongr

theorem shapeNumber_nonneg {L : ℕ} {c : ℝ} (hc : 0 ≤ c) (n : Fin L → ℕ) (K s : ℕ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    0 ≤ shapeNumber c n K s ℓ := by
  have := mergerSum_nonneg n K s hℓ
  unfold shapeNumber
  positivity

open Classical in
/-- **The sum over the shapes.** `M` is the factor in front of the bound for one shape. -/
theorem diagramSum_le_of_shape {L r K q D k₁ k₂ k₃ : ℕ} (hL : 1 ≤ L) (hr : 1 ≤ r) {ε τ R u w c C₁ C₂ C₃ M : ℝ}
    {g : Fin L → Phase → ℝ≥0∞} {H : (Fin r → ℝ × ℝ) → ℝ≥0∞} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hM : 0 ≤ M)
    (hshape : ∀ G : Diagram L r, (∃ c, (G.withContacts c).IsRetained K) →
      ∀ s : ℕ, s + G.links.length + 1 = Fintype.card G.Line →
        ∑' c' : G.Contacts, (if (G.withContacts c').IsRetained K then (G.withContacts c').integral ε τ R D g
            (fun z => H ((G.withContacts c').marks ε τ u w z)) else 0) ≤
          ENNReal.ofReal (C₁ * M * (1 + ∑ i, (G.lineCount i : ℝ)) ^ k₁ * shapeNumber c G.lineCount K s (2 * τ)))
    (hseries : ∀ (f n : Fin L → ℕ) (s : ℕ), (∀ i, f i ≤ n i) → (∀ i, n i ≤ f i + K) →
      s ≤ ∑ i, n i + (r + 1 + K + K * L) → ∑ i, n i ≤ s + (r + 1 + K + K * L) →
        (∏ i, ((f i).factorial : ℝ))⁻¹ * ((1 + ∑ i, (n i : ℝ)) ^ (q + k₁) * shapeNumber c n K s (2 * τ)) ≤
          C₂ * (1 + ∑ i, (f i : ℝ)) ^ k₂ * (1 / 2) ^ (∑ i, f i))
    (hcount : ∀ fresh : Fin L → ℕ,
      ∑' (birth : (Fin r ⊕ Σ i : Fin L, Fin (fresh i)) → Fin L)
        (links : List ((Fin r ⊕ Σ i : Fin L, Fin (fresh i)) × (Fin r ⊕ Σ i : Fin L, Fin (fresh i)))),
        (if ∃ c, (⟨fresh, birth, c, links⟩ : Diagram L r).IsRetained K then (1 : ℝ≥0∞) else 0) ≤
          ENNReal.ofReal (C₃ * (1 + ∑ i, (fresh i : ℝ)) ^ k₃)) :
    diagramSum L r K q D ε τ R u w g H ≤ ENNReal.ofReal (C₁ * C₂ * C₃ * M) *
      ∑' f : Fin L → ℕ, ENNReal.ofReal ((1 + ∑ i, (f i : ℝ)) ^ (k₂ + k₃) * (1 / 2) ^ (∑ i, f i)) := by
  -- the bound for one shape with the factorials and the weight in the size
  have hone : ∀ G : Diagram L r, ∑' c' : G.Contacts, (if (G.withContacts c').IsRetained K then
      (1 + (G.withContacts c').size : ℝ≥0∞) ^ q * (∏ i, (((G.withContacts c').fresh i).factorial : ℝ≥0∞))⁻¹ *
        (G.withContacts c').integral ε τ R D g (fun z => H ((G.withContacts c').marks ε τ u w z)) else 0) ≤
      ENNReal.ofReal (C₁ * C₂ * M * ((1 + ∑ i, (G.fresh i : ℝ)) ^ k₂ * (1 / 2) ^ (∑ i, G.fresh i))) *
        if ∃ c, (G.withContacts c).IsRetained K then 1 else 0 := by
    intro G
    by_cases hG : ∃ c, (G.withContacts c).IsRetained K
    swap
    · simp only [not_exists] at hG
      simp [hG]
    obtain ⟨c₀, hc₀⟩ := hG
    obtain ⟨h1, h2, h3, h4, h5⟩ := hc₀.sizes hL hr
    simp only [Diagram.lineCount_withContacts] at h1 h2
    rw [Diagram.size_withContacts] at h4
    obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le h5
    have hs' : s + G.links.length + 1 = Fintype.card G.Line := by
      have : Fintype.card (G.withContacts c₀).Line = Fintype.card G.Line := rfl
      change Fintype.card G.Line = G.links.length + 1 + s at hs
      omega
    have hsum : ∑ i, G.lineCount i ≤ ∑ i, G.fresh i + K * L := by
      calc ∑ i, G.lineCount i ≤ ∑ i, (G.fresh i + K) := Finset.sum_le_sum fun i _ => h2 i
        _ = ∑ i, G.fresh i + K * L := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
    have hlinks : G.links.length ≤ K := hc₀.links_le
    have h3' : Fintype.card G.Line = r + ∑ i, G.fresh i := h3
    have h4' : Fintype.card G.Line ≤ ∑ i, G.lineCount i := h4
    have hser := hseries G.fresh G.lineCount s h1 h2 (by omega) (by omega)
    have hsz : ∀ c' : G.Contacts, (G.withContacts c').size = ∑ i, G.lineCount i := G.size_withContacts
    have hfac : (∏ i, ((G.fresh i).factorial : ℝ≥0∞))⁻¹ =
        ENNReal.ofReal (∏ i, ((G.fresh i).factorial : ℝ))⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos (Finset.prod_pos fun i _ => by positivity),
        ENNReal.ofReal_prod_of_nonneg fun i _ => by positivity]
      simp only [ENNReal.ofReal_natCast]
    have hpow : ((1 + (∑ i, G.lineCount i : ℕ) : ℝ≥0∞)) ^ q =
        ENNReal.ofReal ((1 + ∑ i, (G.lineCount i : ℝ)) ^ q) := by
      rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
        ← Nat.cast_sum, ENNReal.ofReal_natCast]
    rw [ite_eq_left ⟨c₀, hc₀⟩, mul_one]
    simp only [hsz, ← mul_ite_zero]
    rw [ENNReal.tsum_mul_left, hfac, hpow]
    refine (mul_le_mul_right (hshape G ⟨c₀, hc₀⟩ s hs') _).trans ?_
    have hS : 0 ≤ (1 + ∑ i, (G.lineCount i : ℝ)) := by positivity
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ = C₁ * M * ((∏ i, ((G.fresh i).factorial : ℝ))⁻¹ * ((1 + ∑ i, (G.lineCount i : ℝ)) ^ (q + k₁) *
          shapeNumber c G.lineCount K s (2 * τ))) := by rw [pow_add]; ring
      _ ≤ C₁ * M * (C₂ * (1 + ∑ i, (G.fresh i : ℝ)) ^ k₂ * (1 / 2) ^ (∑ i, G.fresh i)) := by gcongr
      _ = _ := by ring
  rw [diagramSum, tsum_diagram_eq K fun G => (1 + G.size : ℝ≥0∞) ^ q * (∏ i, ((G.fresh i).factorial : ℝ≥0∞))⁻¹ *
    G.integral ε τ R D g fun z => H (G.marks ε τ u w z), ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun fresh => ?_
  calc _ ≤ ∑' (birth : (Fin r ⊕ Σ i : Fin L, Fin (fresh i)) → Fin L)
        (links : List ((Fin r ⊕ Σ i : Fin L, Fin (fresh i)) × (Fin r ⊕ Σ i : Fin L, Fin (fresh i)))),
        ENNReal.ofReal (C₁ * C₂ * M * ((1 + ∑ i, (fresh i : ℝ)) ^ k₂ * (1 / 2) ^ (∑ i, fresh i))) *
          if ∃ c, (⟨fresh, birth, c, links⟩ : Diagram L r).IsRetained K then 1 else 0 :=
        ENNReal.tsum_le_tsum fun birth => ENNReal.tsum_le_tsum fun links =>
          hone ⟨fresh, birth, fun _ => [], links⟩
    _ ≤ ENNReal.ofReal (C₁ * C₂ * M * ((1 + ∑ i, (fresh i : ℝ)) ^ k₂ * (1 / 2) ^ (∑ i, fresh i))) *
          ENNReal.ofReal (C₃ * (1 + ∑ i, (fresh i : ℝ)) ^ k₃) := by
        simp only [ENNReal.tsum_mul_left]
        gcongr
        exact hcount fresh
    _ = _ := by
        have h0 : 0 ≤ C₁ * C₂ * M := by positivity
        by_cases hC₃ : 0 ≤ C₃
        · rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [pow_add]; ring
        · have hC₃' : C₃ ≤ 0 := (not_le.1 hC₃).le
          rw [ENNReal.ofReal_of_nonpos (p := C₃ * _) (mul_nonpos_of_nonpos_of_nonneg hC₃' (by positivity)),
            ENNReal.ofReal_of_nonpos (p := C₁ * C₂ * C₃ * M), mul_zero, zero_mul]
          calc C₁ * C₂ * C₃ * M = C₁ * C₂ * M * C₃ := by ring
            _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h0 hC₃'

/-- **Second half of Lemma 2.2: the estimate of the diagrams.** For `L` large in terms of `T, b, B` alone, the sum over the
retained diagrams with the weight `W_d` is at most `C μ^{1-r}`, and with the mark of the first root it is at most
`C μ^{1-r} (w - u + ε^A)`. -/
theorem diagramSum_le {T b B : ℝ} (hT : 0 < T) (hb : 0 < b) :
    ∀ᶠ L : ℕ in atTop, ∀ (r : ℕ) (hr : 1 ≤ r) (K q : ℕ) (d A : ℝ), 0 ≤ d → 0 < A → ∃ D : ℕ, ∀ R : ℝ,
      ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioc 0 ε₀, ∀ g : Fin L → Phase → ℝ≥0∞, IsBirthFamily b B g →
        ∀ u w : ℝ, 0 ≤ u → u ≤ w → w ≤ T →
          diagramSum L r K q D ε (T / L) R u w g (rootWeight d) ≤
            ENNReal.ofReal (C * (activity ε ^ (r - 1))⁻¹) ∧
          diagramSum L r K q D ε (T / L) R u w g
              (fun y => ENNReal.ofReal (y ⟨0, hr⟩).2 * rootWeight d y) ≤
            ENNReal.ofReal (C * (activity ε ^ (r - 1))⁻¹ * (w - u + ε ^ A)) := by
  obtain ⟨c₁, hc₁, hun⟩ := shape_unmarked (B := B) hb
  obtain ⟨c₂, hc₂, hma⟩ := shape_marked (B := B) hb
  have hc : 1 ≤ max c₁ c₂ := hc₁.trans (le_max_left _ _)
  filter_upwards [exists_series_bound hc hT, eventually_ge_atTop 1] with L hser hL r hr K q d A hd hA
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hτ : 0 < T / L := by positivity
  refine ⟨⌈A⌉₊ + 3, fun R => ?_⟩
  obtain ⟨C₁, k₁, hC₁, h1⟩ := hun L r K (⌈A⌉₊ + 3) (T / L) d R hτ hr hd (by omega)
  obtain ⟨C₁', k₁', hC₁', h1'⟩ := hma L r K (⌈A⌉₊ + 3) (T / L) d A R hτ hr hd hA (by
    push_cast; linarith [Nat.le_ceil A])
  obtain ⟨C₂, k₂, hC₂, h2⟩ := hser K (r + 1 + K + K * L) (q + k₁)
  obtain ⟨C₂', k₂', hC₂', h2'⟩ := hser K (r + 1 + K + K * L) (q + k₁')
  obtain ⟨C₃, k₃, hC₃, h3⟩ := exists_shape_count L r K
  set S := ∑' f : Fin L → ℕ, ENNReal.ofReal ((1 + ∑ i, (f i : ℝ)) ^ (k₂ + k₃) * (1 / 2) ^ (∑ i, f i)) with hS
  set S' := ∑' f : Fin L → ℕ, ENNReal.ofReal ((1 + ∑ i, (f i : ℝ)) ^ (k₂' + k₃) * (1 / 2) ^ (∑ i, f i)) with hS'
  have hSt : S ≠ ∞ := tsum_geometric_ne_top L _
  have hSt' : S' ≠ ∞ := tsum_geometric_ne_top L _
  refine ⟨max (C₁ * C₂ * C₃ * S.toReal) (C₁' * C₂' * C₃ * S'.toReal), 1, one_pos,
    fun ε hε g hg u w _ huw _ => ⟨?_, ?_⟩⟩
  · have hM : 0 ≤ (activity ε ^ (r - 1))⁻¹ := by unfold activity; positivity
    have h := diagramSum_le_of_shape (q := q) (H := rootWeight d) (u := u) (w := w) hL hr hC₁ hC₂ hM
      (fun G hG s hs => (h1 ε hε g hg G hG s hs u w).trans (ENNReal.ofReal_le_ofReal (by
        gcongr; exact shapeNumber_mono_base (by linarith) (le_max_left _ _) _ _ _ (by positivity))))
      h2 h3
    rw [← hS, ← ENNReal.ofReal_toReal hSt, ← ENNReal.ofReal_mul (by positivity)] at h
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    calc _ = C₁ * C₂ * C₃ * S.toReal * (activity ε ^ (r - 1))⁻¹ := by ring
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · have hεA : 0 ≤ ε ^ A := Real.rpow_nonneg hε.1.le _
    have hh : 0 ≤ w - u + ε ^ A := by linarith
    have hM' : 0 ≤ (activity ε ^ (r - 1))⁻¹ := by unfold activity; positivity
    have hM : 0 ≤ (activity ε ^ (r - 1))⁻¹ * (w - u + ε ^ A) := mul_nonneg hM' hh
    have h := diagramSum_le_of_shape (q := q) (H := fun y => ENNReal.ofReal (y ⟨0, hr⟩).2 * rootWeight d y)
      (u := u) (w := w) hL hr hC₁' hC₂' hM
      (fun G hG s hs => (h1' ε hε g hg G hG s hs u w huw).trans (ENNReal.ofReal_le_ofReal (by
        gcongr; exact shapeNumber_mono_base (by linarith) (le_max_right _ _) _ _ _ (by positivity))))
      h2' h3
    rw [← hS', ← ENNReal.ofReal_toReal hSt', ← ENNReal.ofReal_mul (by positivity)] at h
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    calc _ = C₁' * C₂' * C₃ * S'.toReal * (activity ε ^ (r - 1))⁻¹ * (w - u + ε ^ A) := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _

end HardSphereFluctuations.Proofs.Kinetic
