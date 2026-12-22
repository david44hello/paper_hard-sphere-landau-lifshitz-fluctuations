-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.Marked
public import HardSphereFluctuations.Proofs.Kinetic.Expansion.InitialLinks.Diagrams

@[expose] public section

/-!
# From initial blocks to initial links

The absolute initial cumulant of a block is bounded by a sum over its spanning trees. Diagrams with complexity at most
`K` use the bound with the kernel `1{|x - x'| ≤ R ε} + ε^D`; their blocks have at most `K` labels in total. The other
diagrams use the kernel of [O, (2.5)] and belong to `coarseSum`, which is small by `highComplexity_le`.
-/

namespace HardSphereFluctuations.Proofs.Kinetic

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

namespace InitialLinksAux

variable {L r : ℕ}

/-! ### The constants -/

/-- One constant for all blocks with at most `K` labels. -/
theorem exists_fine_constant {f₀ : Vec3 → Vec3 → ℝ} (h0 : ∀ x v, 0 ≤ f₀ x v) (K D : ℕ) {ε₀ : ℝ}
    {c : ℝ → ∀ h : ℕ, (Fin h → Phase) → ℝ}
    (hfine : ∀ h D : ℕ, 2 ≤ h → ∃ R : ℝ, 0 ≤ R ∧ ∀ ε ∈ Ioc 0 ε₀, ∀ z,
      |c ε h z| ≤ R * (∏ k, f₀ (z k).1 (z k).2) * treeSum (linkKernel (R * ε) (ε ^ D)) z) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ h, 2 ≤ h → h ≤ K → ∀ ε ∈ Ioc 0 ε₀, ∀ z,
      |c ε h z| ≤ R * (∏ k, f₀ (z k).1 (z k).2) * treeSum (linkKernel (R * ε) (ε ^ D)) z := by
  choose! R hR0 hR using fun h (hh : 2 ≤ h) => hfine h D hh
  have hsum : 0 ≤ ∑ h ∈ Finset.range (K + 1), |R h| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨1 + ∑ h ∈ Finset.range (K + 1), |R h|, by linarith, fun h hh hK ε hε z => (hR h hh ε hε z).trans ?_⟩
  have hle : R h ≤ 1 + ∑ h ∈ Finset.range (K + 1), |R h| := by
    have := Finset.single_le_sum (f := fun h => |R h|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hK))
    linarith [le_abs_self (R h)]
  have hδ : 0 ≤ ε ^ D := pow_nonneg hε.1.le D
  have hp : 0 ≤ ∏ k, f₀ (z k).1 (z k).2 := Finset.prod_nonneg fun _ _ => h0 _ _
  exact mul_le_mul (mul_le_mul_of_nonneg_right hle hp)
    (treeSum_mono (linkKernel_nonneg _ hδ) (linkKernel_mono (mul_le_mul_of_nonneg_right hle hε.1.le) _) z)
    (treeSum_nonneg (linkKernel_nonneg _ hδ) z) (mul_nonneg (by linarith) hp)

/-- The constant `(C h)^{C h}` of a block with `h ≤ n` labels, as a power with the exponent `h`. -/
theorem coarse_constant_le (C : ℕ) {h n : ℕ} (hn : h ≤ n) :
    ENNReal.ofReal (((C * h : ℕ) : ℝ) ^ (C * h)) ≤ (((C * n : ℕ) : ℝ≥0∞) ^ C) ^ h := by
  rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ← pow_mul]
  exact pow_le_pow_left₀ zero_le (Nat.cast_le.2 (Nat.mul_le_mul_left C hn)) _

/-! ### The two sums over diagrams with links -/

open Classical in
/-- The summand of `diagramSum`, zero for a diagram that is not retained. -/
noncomputable def fineTerm (K D : ℕ) (ε τ R u w : ℝ) (b : Fin L → Phase → ℝ≥0∞) (H : (Fin r → ℝ × ℝ) → ℝ≥0∞)
    (G : Diagram L r) : ℝ≥0∞ :=
  if G.IsRetained K then (∏ i, ((G.fresh i).factorial : ℝ≥0∞))⁻¹ *
    G.integral ε τ R D b (fun z => H (G.marks ε τ u w z)) else 0

open Classical in
/-- The summand of `coarseSum`. -/
noncomputable def coarseTerm (ε T : ℝ) (Γ C K : ℕ) (b : Fin L → Phase → ℝ≥0∞) (G : Diagram L r) : ℝ≥0∞ :=
  if G.IsLayered ε Γ G.IsLinked ∧ G.HasForestLinks ∧ K < G.complexity G.IsLinked then
    ((C * Nat.card {l // G.IsLinked l} : ℕ) : ℝ≥0∞) ^ (C * Nat.card {l // G.IsLinked l}) *
      (∏ i, ((G.fresh i).factorial : ℝ≥0∞))⁻¹ * G.coarseIntegral ε (T / L) b else 0

theorem tsum_fineTerm (K D : ℕ) (ε τ R u w : ℝ) (b : Fin L → Phase → ℝ≥0∞) (H : (Fin r → ℝ × ℝ) → ℝ≥0∞) :
    ∑' G, fineTerm K D ε τ R u w b H G = diagramSum L r K 0 D ε τ R u w b H := by
  classical
  have h := tsum_subtype {G : Diagram L r | G.IsRetained K} fun G =>
    (∏ i, ((G.fresh i).factorial : ℝ≥0∞))⁻¹ * G.integral ε τ R D b (fun z => H (G.marks ε τ u w z))
  unfold diagramSum
  simp only [pow_zero, one_mul]
  refine Eq.trans (tsum_congr fun G => ?_) h.symm
  rfl

/-! ### The two cases -/

section Cases

variable {f₀ : Vec3 → Vec3 → ℝ} {g : ℕ → Phase → ℝ} {c : ∀ h : ℕ, (Fin h → Phase) → ℝ} {G : Diagram L r}
  {P : Setoid G.Line} {ε T : ℝ} {Γ K : ℕ}

open Classical in
/-- Diagrams with complexity at most `K`. -/
theorem fine_case (h0 : ∀ x v, 0 ≤ f₀ x v) (hε : 0 < ε) (D : ℕ) {R : ℝ} (hR : 1 ≤ R)
    (hc : ∀ h, 2 ≤ h → h ≤ K → ∀ z, |c h z| ≤
      R * (∏ k, f₀ (z k).1 (z k).2) * treeSum (linkKernel (R * ε) (ε ^ D)) z)
    (hg : ∀ᵐ z : Phase, |g 0 z| ≤ f₀ z.1 z.2) (hB : G.IsBlockDiagram ε Γ P) (hK : G.complexity (IsTied P) ≤ K)
    (τ u w : ℝ) (H : (Fin r → ℝ × ℝ) → ℝ≥0∞) :
    (∏ i, ((G.fresh i).factorial : ℝ≥0∞))⁻¹ * G.blockIntegral ε τ g c P (fun z => H (G.marks ε τ u w z)) ≤
      ∑' F : SimpleGraph G.Line, if F.IsAcyclic ∧ F.reachableSetoid = P then
        ENNReal.ofReal (R ^ K) * fineTerm K D ε τ R u w (births f₀ g) H (withForest G F) else 0 := by
  have hn : Nat.card {l // IsTied P l} ≤ K := (Nat.le_add_right _ _).trans hK
  have h1 : 1 ≤ ENNReal.ofReal R := ENNReal.one_le_ofReal.2 hR
  refine summand_le G ε τ (R * ε) (pow_nonneg hε.le D) h0 hg hB.tied_birth (A := fun _ => R) (a := ENNReal.ofReal R)
    ENNReal.ofReal_ne_top (fun h hh hn' => ⟨le_self_pow h1 (by lia), hc h hh (hn'.trans hn)⟩) _
    (W := fun G => ENNReal.ofReal (R ^ K) * fineTerm K D ε τ R u w (births f₀ g) H G) _ fun F hF hP => ?_
  subst hP
  rw [forestIntegral_eq_integral G F hε.le, fineTerm, ite_eq_left (isRetained_withForest hB hF hK),
    ENNReal.ofReal_pow (by linarith)]
  exact mul_le_mul_left (pow_le_pow_right₀ h1 hn) _

open Classical in
/-- Diagrams with complexity above `K`. -/
theorem coarse_case (h0 : ∀ x v, 0 ≤ f₀ x v) (hε : 0 < ε) (C : ℕ)
    (hc : ∀ h, 2 ≤ h → ∀ z, |c h z| ≤ ((C * h : ℕ) : ℝ) ^ (C * h) *
      (∏ k, f₀ (z k).1 (z k).2) * treeSum (linkKernel ε (ε ^ (1 / 81 : ℝ))) z)
    (hg : ∀ᵐ z : Phase, |g 0 z| ≤ f₀ z.1 z.2) (hB : G.IsBlockDiagram ε Γ P) (hK : K < G.complexity (IsTied P))
    {H : (G.Line → Phase) → ℝ≥0∞} (hH : ∀ z, H z ≤ 1) :
    (∏ i, ((G.fresh i).factorial : ℝ≥0∞))⁻¹ * G.blockIntegral ε (T / L) g c P H ≤
      ∑' F : SimpleGraph G.Line, if F.IsAcyclic ∧ F.reachableSetoid = P then
        coarseTerm ε T Γ C K (births f₀ g) (withForest G F) else 0 := by
  refine summand_le G ε (T / L) ε (Real.rpow_nonneg hε.le _) h0 hg hB.tied_birth
    (A := fun h => ((C * h : ℕ) : ℝ) ^ (C * h)) (a := ((C * Nat.card {l // IsTied P l} : ℕ) : ℝ≥0∞) ^ C)
    (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)) (fun h hh hn => ⟨coarse_constant_le C hn, hc h hh⟩) _
    (W := coarseTerm ε T Γ C K (births f₀ g)) _ fun F hF hP => ?_
  subst hP
  have hcond : (withForest G F).IsLayered ε Γ (withForest G F).IsLinked ∧ (withForest G F).HasForestLinks ∧
      K < (withForest G F).complexity (withForest G F).IsLinked :=
    ⟨isLayered_withForest hB, hasForestLinks_withForest hB hF, by
      rw [withForest_isLinked]; exact hK.trans_eq (complexity_withForest _).symm⟩
  rw [coarseTerm, ite_eq_left hcond, withForest_isLinked, ← pow_mul, mul_assoc]
  exact mul_le_mul_right (mul_le_mul_right (forestIntegral_le_coarse G F ε (T / L) _ hH) _) _

end Cases

end InitialLinksAux

open InitialLinksAux in
/-- **Split by complexity.** `C'` and `R` depend on `K` and `D`, but not on `ε`, `u`, `w`. -/
theorem blockSum_le {f₀ : Vec3 → Vec3 → ℝ} (h0 : ∀ x v, 0 ≤ f₀ x v) (T : ℝ) (Γ L r K D C : ℕ) {ε₀ : ℝ}
    {c : ℝ → ∀ h : ℕ, (Fin h → Phase) → ℝ}
    (hcoarse : ∀ ε ∈ Ioc 0 ε₀, ∀ h, 2 ≤ h → ∀ z, |c ε h z| ≤ ((C * h : ℕ) : ℝ) ^ (C * h) *
      (∏ k, f₀ (z k).1 (z k).2) * treeSum (linkKernel ε (ε ^ (1 / 81 : ℝ))) z)
    (hfine : ∀ h D : ℕ, 2 ≤ h → ∃ R : ℝ, 0 ≤ R ∧ ∀ ε ∈ Ioc 0 ε₀, ∀ z,
      |c ε h z| ≤ R * (∏ k, f₀ (z k).1 (z k).2) * treeSum (linkKernel (R * ε) (ε ^ D)) z) :
    ∃ C' R : ℝ, ∀ ε ∈ Ioc 0 ε₀, ∀ g : ℕ → Phase → ℝ, (∀ i ≤ L, Measurable (g i)) → (∀ h, Measurable (c ε h)) →
      (∀ᵐ z : Phase, |g 0 z| ≤ f₀ z.1 z.2) → ∀ (u w : ℝ) (H : (Fin r → ℝ × ℝ) → ℝ≥0∞), Measurable H → (∀ y, H y ≤ 1) →
        blockSum ε T Γ L r g (c ε) u w H ≤
          ENNReal.ofReal C' * diagramSum L r K 0 D ε (T / L) R u w (births f₀ g) H +
            coarseSum ε T Γ L r C K (births f₀ g) := by
  classical
  obtain ⟨R, hR, hc⟩ := exists_fine_constant h0 K D hfine
  refine ⟨R ^ K, R, fun ε hε g _ _ hg u w H _ hH => ?_⟩
  refine (tsum_blocks_le (fun G => ENNReal.ofReal (R ^ K) * fineTerm K D ε (T / L) R u w (births f₀ g) H G +
    coarseTerm ε T Γ C K (births f₀ g) G) _ fun G P => ?_).trans_eq ?_
  · split_ifs with hB hG hG
    · rcases le_or_gt (G.complexity (IsTied P)) K with hK | hK
      · refine (fine_case h0 hε.1 D hR (fun h hh hhK => hc h hh hhK ε hε) hg hB hK (T / L) u w H).trans ?_
        refine ENNReal.tsum_le_tsum fun F => ?_
        split_ifs
        · exact le_self_add
        · exact le_rfl
      · refine (coarse_case h0 hε.1 C (hcoarse ε hε) hg hB hK fun z => hH _).trans ?_
        refine ENNReal.tsum_le_tsum fun F => ?_
        split_ifs
        · exact le_add_self
        · exact le_rfl
    · exact absurd hB.no_links hG
    · exact zero_le
    · exact le_rfl
  · rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, tsum_fineTerm]
    rfl

end HardSphereFluctuations.Proofs.Kinetic
