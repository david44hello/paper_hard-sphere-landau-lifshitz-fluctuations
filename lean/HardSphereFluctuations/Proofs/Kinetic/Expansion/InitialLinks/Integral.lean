-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.InitialLinks.Blocks

@[expose] public section

/-!
# The integral of one diagram with initial blocks

The integral with the absolute initial cumulants is at most a constant times the sum of the integrals with the links of
a forest, over the forests whose components are the initial blocks.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.InitialLinksAux

open scoped BigOperators ENNReal
open MeasureTheory Set

/-! ### Sums of measurable weights against an arbitrary function -/

/-- A finite sum of measurable weights comes out of the integral, for an integrand `Y` that need not be measurable. -/
theorem lintegral_tsum_mul {α ι : Type*} [MeasurableSpace α] [Finite ι] (μ : Measure α) {w : ι → α → ℝ≥0∞}
    (hw : ∀ i, Measurable (w i)) (hfin : ∀ i x, w i x ≠ ∞) (Y : α → ℝ≥0∞) :
    ∫⁻ x, (∑' i, w i x) * Y x ∂μ = ∑' i, ∫⁻ x, w i x * Y x ∂μ := by
  cases nonempty_fintype ι
  have hs : ∀ x, ∑' i, w i x < ∞ := fun x => by
    rw [tsum_fintype]; exact ENNReal.sum_lt_top.2 fun i _ => (hfin i x).lt_top
  have hm : Measurable fun x => ∑' i, w i x := by
    simp only [tsum_fintype]
    exact Finset.measurable_sum _ fun i _ => hw i
  have h1 := lintegral_withDensity_eq_lintegral_mul_non_measurable μ hm (Filter.Eventually.of_forall hs) Y
  have h2 : (fun x => ∑' i, w i x) = ∑' i, w i := by
    funext x; rw [tsum_fintype, tsum_fintype, Finset.sum_apply]
  have h3 : ∀ i, ∫⁻ x, w i x * Y x ∂μ = ∫⁻ x, Y x ∂μ.withDensity (w i) := fun i =>
    (lintegral_withDensity_eq_lintegral_mul_non_measurable μ (hw i)
      (Filter.Eventually.of_forall fun x => (hfin i x).lt_top) Y).symm
  simp only [h3]
  rw [← lintegral_sum_measure, ← withDensity_tsum hw, ← h2]
  exact h1.symm

/-! ### The link kernel -/

theorem linkKernel_symm (ρ δ : ℝ) (x y : Phase) : linkKernel ρ δ x y = linkKernel ρ δ y x := by
  have h : norm3 (sub3 x.1 y.1) = norm3 (sub3 y.1 x.1) := by
    simp only [norm3, normSq3, dot3, sub3]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)
  rw [linkKernel, linkKernel, h]

theorem linkKernel_nonneg (ρ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (x y : Phase) : 0 ≤ linkKernel ρ δ x y := by
  unfold linkKernel
  split_ifs <;> positivity

theorem linkKernel_mono {ρ ρ' : ℝ} (h : ρ ≤ ρ') (δ : ℝ) (x y : Phase) : linkKernel ρ δ x y ≤ linkKernel ρ' δ x y := by
  unfold linkKernel
  gcongr
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd (h1.trans h) h2
  · exact zero_le_one
  · exact le_rfl

theorem linkKernel_measurable (ρ δ : ℝ) : Measurable fun p : Phase × Phase => linkKernel ρ δ p.1 p.2 := by
  classical
  unfold linkKernel
  refine Measurable.add_const
    (Measurable.ite (measurableSet_le ?_ measurable_const) measurable_const measurable_const) _
  unfold norm3 normSq3 dot3 sub3
  fun_prop

theorem edgeWeight_measurable {V : Type} (ρ δ : ℝ) (e : Sym2 V) :
    Measurable fun z : V → Phase => edgeWeight (linkKernel ρ δ) z e := by
  have h : Measurable fun z : V → Phase => (z (Quot.out e).1, z (Quot.out e).2) :=
    (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  exact ((linkKernel_measurable ρ δ).comp h).ennreal_ofReal

/-- The product of the link weights over the edges of a graph. -/
noncomputable def forestWeight {V : Type} (k : Phase → Phase → ℝ) (F : SimpleGraph V) (z : V → Phase) : ℝ≥0∞ :=
  ∏ᶠ e ∈ F.edgeSet, edgeWeight k z e

theorem forestWeight_measurable {V : Type} [Finite V] (ρ δ : ℝ) (F : SimpleGraph V) :
    Measurable (forestWeight (linkKernel ρ δ) F) := by
  have h : forestWeight (linkKernel ρ δ) F =
      fun z => ∏ e ∈ (Set.toFinite F.edgeSet).toFinset, edgeWeight (linkKernel ρ δ) z e :=
    funext fun z => finprod_mem_eq_finite_toFinset_prod _ _
  rw [h]
  exact Finset.measurable_prod _ fun e _ => edgeWeight_measurable ρ δ e

theorem forestWeight_ne_top {V : Type} [Finite V] (k : Phase → Phase → ℝ) (F : SimpleGraph V) (z : V → Phase) :
    forestWeight k F z ≠ ∞ := by
  rw [forestWeight, finprod_mem_eq_finite_toFinset_prod _ (Set.toFinite F.edgeSet)]
  exact ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top

theorem forestWeight_eq_list {V : Type} [Finite V] {k : Phase → Phase → ℝ} (hk : ∀ x y, k x y = k y x)
    (F : SimpleGraph V) (z : V → Phase) :
    forestWeight k F z = ((edgeList F).map fun e => ENNReal.ofReal (k (z e.1) (z e.2))).prod := by
  rw [forestWeight, ← edgeList_prod]
  simp only [edgeWeight_mk hk]

/-! ### The integral of a diagram -/

variable {L r : ℕ}

/-- The integral of a diagram with the kernel `k` for each edge of the graph `F`. -/
noncomputable def forestIntegral (G : Diagram L r) (ε τ : ℝ) (k : Phase → Phase → ℝ) (F : SimpleGraph G.Line)
    (b : Fin L → Phase → ℝ≥0∞) (H : (G.Line → Phase) → ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (activity ε ^ (∑ i, G.fresh i)) *
    ∫⁻ z in {z | ∃ ts, G.Realizes ε τ z ts}, (∏ l, b (G.birth l) (z l)) * forestWeight k F z * H z

theorem ae_factor {ι : Type} [Fintype ι] {p : Phase → Prop} (h : ∀ᵐ z : Phase, p z) :
    ∀ᵐ z : ι → Phase, ∀ l, p (z l) :=
  ae_all_iff.2 fun l => (Measure.quasiMeasurePreserving_eval (fun _ : ι => (volume : Measure Phase)) l).ae h

open Classical in
/-- **One diagram.** The integral with initial blocks against the integrals with the links of a forest. -/
theorem blockIntegral_le (G : Diagram L r) (ε τ ρ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) {f₀ : Vec3 → Vec3 → ℝ}
    (hf : ∀ x v, 0 ≤ f₀ x v) {g : ℕ → Phase → ℝ} (hg : ∀ᵐ z : Phase, |g 0 z| ≤ f₀ z.1 z.2)
    {c : ∀ h : ℕ, (Fin h → Phase) → ℝ} {P : Setoid G.Line} (hP : ∀ l, IsTied P l → (G.birth l : ℕ) = 0) {A : ℕ → ℝ}
    {a : ℝ≥0∞} (ha : a ≠ ∞) (hc : ∀ h, 2 ≤ h → h ≤ Nat.card {l // IsTied P l} → ENNReal.ofReal (A h) ≤ a ^ h ∧
      ∀ y, |c h y| ≤ A h * (∏ j, f₀ (y j).1 (y j).2) * treeSum (linkKernel ρ δ) y) (H : (G.Line → Phase) → ℝ≥0∞) :
    G.blockIntegral ε τ g c P H ≤ a ^ Nat.card {l // IsTied P l} * ∑' F : SimpleGraph G.Line,
      if F.IsAcyclic ∧ F.reachableSetoid = P then forestIntegral G ε τ (linkKernel ρ δ) F (births f₀ g) H else 0 := by
  set N := a ^ Nat.card {l // IsTied P l} with hN
  have hN' : N ≠ ∞ := ENNReal.pow_ne_top ha
  set w : SimpleGraph G.Line → (G.Line → Phase) → ℝ≥0∞ := fun F z =>
    if F.IsAcyclic ∧ F.reachableSetoid = P then forestWeight (linkKernel ρ δ) F z else 0 with hw
  have hpt : ∀ᵐ z : G.Line → Phase, ENNReal.ofReal |blockDensity (fun l => g (G.birth l)) c P z| * H z ≤
      N * ((∑' F, w F z) * ((∏ l, births f₀ g (G.birth l) (z l)) * H z)) := by
    filter_upwards [ae_factor (ι := G.Line) hg] with z hz
    have h := (blockDensity_le (linkKernel_symm ρ δ) (linkKernel_nonneg ρ hδ) hf (g := fun l => g (G.birth l))
      (b := fun l => births f₀ g (G.birth l)) hc (z := z) (fun l _ => ?_) (fun l hl => ?_)).trans
        (mul_le_mul_right (prod_treeWeight_le P (edgeWeight (linkKernel ρ δ) z)) _)
    · refine (mul_le_mul_left h _).trans (le_of_eq ?_)
      rw [finprod_eq_prod_of_fintype]
      simp only [hw, forestWeight]
      ring
    · unfold births
      split_ifs with h0
      · rw [h0]; exact ENNReal.ofReal_le_ofReal (hz l)
      · exact le_rfl
    · unfold births
      rw [ite_eq_left (hP l hl)]
  have hwm : ∀ F, Measurable (w F) := fun F => by
    simp only [hw]
    split_ifs
    · exact forestWeight_measurable ρ δ F
    · exact measurable_const
  have hwt : ∀ F z, w F z ≠ ∞ := fun F z => by
    simp only [hw]
    split_ifs
    · exact forestWeight_ne_top _ F z
    · exact ENNReal.zero_ne_top
  unfold Diagram.blockIntegral
  refine (mul_le_mul_right (lintegral_mono_ae (ae_restrict_of_ae hpt)) _).trans (le_of_eq ?_)
  rw [lintegral_const_mul' _ _ hN', lintegral_tsum_mul _ hwm hwt, mul_left_comm, ← ENNReal.tsum_mul_left]
  congr 1
  refine tsum_congr fun F => ?_
  simp only [hw]
  split_ifs
  · rw [forestIntegral]
    congr 1
    refine lintegral_congr fun z => ?_
    ring
  · simp

end HardSphereFluctuations.Proofs.Kinetic.InitialLinksAux
