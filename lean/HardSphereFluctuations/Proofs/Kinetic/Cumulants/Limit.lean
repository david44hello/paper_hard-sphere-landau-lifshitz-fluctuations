-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Cumulants.Contract
public import Mathlib.Analysis.InnerProductSpace.l2Space

@[expose] public section

/-!
# The fourth moments for unbounded functions of the records

The bounds for bounded functions and finitely many coordinates pass to the limit by Fatou's lemma.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.CumulantsAux

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace
open MeasureTheory Set Filter

/-! ### Fatou's lemma for a bounded family -/

theorem lintegral_le_of_tendsto {Ω J : Type*} [MeasurableSpace Ω] {P : Measure Ω} {l : Filter J}
    [l.IsCountablyGenerated] [l.NeBot] {Y : J → Ω → ℝ≥0∞} {Z : Ω → ℝ≥0∞} {C : ℝ≥0∞}
    (hY : ∀ j, AEMeasurable (Y j) P) (hlim : ∀ ω, Tendsto (fun j => Y j ω) l (𝓝 (Z ω)))
    (hb : ∀ j, ∫⁻ ω, Y j ω ∂P ≤ C) : ∫⁻ ω, Z ω ∂P ≤ C := by
  calc ∫⁻ ω, Z ω ∂P = ∫⁻ ω, liminf (fun j => Y j ω) l ∂P := lintegral_congr fun ω => (hlim ω).liminf_eq.symm
    _ ≤ liminf (fun j => ∫⁻ ω, Y j ω ∂P) l := lintegral_liminf_le' hY
    _ ≤ limsup (fun j => ∫⁻ ω, Y j ω ∂P) l := liminf_le_limsup
    _ ≤ C := limsup_le_of_le (h := Eventually.of_forall hb)

/-! ### Sums over particles -/

section Sums

variable {ε : ℝ} {f₀ : Vec3 → Vec3 → ℝ} {R : Type*} [MeasurableSpace R] {ρ : RecordRule R}

theorem markSum_eq_embSum {R V : Type*} [AddCommMonoid V] (ρ : RecordRule R) (g : R → V) (ω : Config) :
    markSum ρ g ω = embSum ρ (fun q : Fin 1 → R => g (q 0)) ω := by
  unfold markSum embSum
  refine (Fintype.sum_bijective (fun e : Fin 1 ↪ Fin ω.1 => e 0) ⟨?_, ?_⟩ _ _ fun _ => rfl).symm
  · intro e e' h
    refine DFunLike.ext _ _ fun i => ?_
    rw [Subsingleton.elim i 0]
    exact h
  · intro j
    exact ⟨⟨fun _ => j, fun i i' _ => Subsingleton.elim i i'⟩, rfl⟩

theorem aemeasurable_markSum (hρ : ∀ (N : ℕ) (i : Fin N), AEMeasurable (fun z => ρ N z i) (ensemblePart ε f₀ N))
    {G : R → ℝ≥0∞} (hG : Measurable G) : AEMeasurable (markSum ρ G) (grandCanonicalLaw ε f₀) := by
  have h := aemeasurable_embSum (k := 1) hρ (hG.comp (measurable_pi_apply 0))
  exact h.congr (ae_of_all _ fun ω => (markSum_eq_embSum ρ G ω).symm)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [NormedSpace ℝ V] in
theorem aestronglyMeasurable_markSum
    (hρ : ∀ (N : ℕ) (i : Fin N), AEMeasurable (fun z => ρ N z i) (ensemblePart ε f₀ N)) {g : R → V}
    (hg : StronglyMeasurable g) : AEStronglyMeasurable (markSum ρ g) (grandCanonicalLaw ε f₀) := by
  have h := aestronglyMeasurable_embSum (k := 1) hρ (hg.comp_measurable (measurable_pi_apply 0))
  exact h.congr (ae_of_all _ fun ω => (markSum_eq_embSum ρ g ω).symm)

omit [NormedSpace ℝ V] in
theorem integrable_markSum (hε : 0 < ε)
    (hρ : ∀ (N : ℕ) (i : Fin N), AEMeasurable (fun z => ρ N z i) (ensemblePart ε f₀ N)) {g : R → V}
    (hg : StronglyMeasurable g) (hi : Integrable (fun q : Fin 1 → R => g (q 0)) (factorialMeasure ε f₀ ρ 1)) :
    Integrable (markSum ρ g) (grandCanonicalLaw ε f₀) := by
  have h := integrable_embSum (k := 1) hε hρ (hg.comp_measurable (measurable_pi_apply 0)) hi
  exact h.congr (ae_of_all _ fun ω => (markSum_eq_embSum ρ g ω).symm)

theorem integral_markSum (hε : 0 < ε)
    (hρ : ∀ (N : ℕ) (i : Fin N), AEMeasurable (fun z => ρ N z i) (ensemblePart ε f₀ N)) {g : R → V}
    (hg : StronglyMeasurable g) (hi : Integrable (fun q : Fin 1 → R => g (q 0)) (factorialMeasure ε f₀ ρ 1)) :
    ∫ ω, markSum ρ g ω ∂(grandCanonicalLaw ε f₀) =
      activity ε • ∫ q : Fin 1 → R, g (q 0) ∂(factorialMeasure ε f₀ ρ 1) := by
  have h := integral_embSum (k := 1) hε hρ (hg.comp_measurable (measurable_pi_apply 0)) hi
  rw [pow_one] at h
  rw [integral_congr_ae (ae_of_all _ fun ω => markSum_eq_embSum ρ g ω)]
  exact h

end Sums

/-! ### Finitely many coordinates -/

section Coordinates

variable {ε : ℝ} {f₀ : Vec3 → Vec3 → ℝ} {R : Type*} [MeasurableSpace R] {ρ : RecordRule R}
  [∀ n, IsFiniteMeasure (factorialMeasure ε f₀ ρ n)] [IsProbabilityMeasure (grandCanonicalLaw ε f₀)]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℝ} {g : R → E} {G : R → ℝ}

theorem hasInt_sq_sum (hε : 0 < ε)
    (hρ : ∀ (N : ℕ) (i : Fin N), AEMeasurable (fun z => ρ N z i) (ensemblePart ε f₀ N)) {ι : Type*}
    {u : ι → R → ℝ} (hb : ∀ i, IsBM (u i)) (s : Finset ι) :
    HasInt (grandCanonicalLaw ε f₀)
      (fun ω => (∑ i ∈ s, (markSum ρ (u i) ω - kap1 (factorialMeasure ε f₀ ρ) (activity ε) (u i)) ^ 2) ^ 2)
      (∑ p ∈ s ×ˢ s, (kap4 (factorialMeasure ε f₀ ρ) (activity ε) (u p.1) (u p.1) (u p.2) (u p.2) +
        (kap2 (factorialMeasure ε f₀ ρ) (activity ε) (u p.1) (u p.1) *
            kap2 (factorialMeasure ε f₀ ρ) (activity ε) (u p.2) (u p.2) +
          kap2 (factorialMeasure ε f₀ ρ) (activity ε) (u p.1) (u p.2) *
            kap2 (factorialMeasure ε f₀ ρ) (activity ε) (u p.1) (u p.2) +
          kap2 (factorialMeasure ε f₀ ρ) (activity ε) (u p.1) (u p.2) *
            kap2 (factorialMeasure ε f₀ ρ) (activity ε) (u p.1) (u p.2)))) := by
  refine (HasInt.sum (s ×ˢ s) fun p _ => central_four_eq hε hρ (hb p.1) (hb p.1) (hb p.2) (hb p.2)).congr
    (fun ω => ?_) rfl
  rw [sq (∑ i ∈ s, _), Finset.sum_mul_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem lintegral_sq_sum_le (hε : 0 < ε)
    (hρ : ∀ (N : ℕ) (i : Fin N), AEMeasurable (fun z => ρ N z i) (ensemblePart ε f₀ N)) (hm : 0 ≤ m)
    (hG : ∀ x, 0 ≤ G x) (hE : RealEnvelope (factorialMeasure ε f₀ ρ) (activity ε) G m) {ι : Type*} {s : Finset ι}
    {u : ι → R → ℝ} (hb : ∀ i, IsBM (u i)) (hu : ∀ x, ∑ i ∈ s, u i x ^ 2 ≤ G x ^ 2) :
    ∫⁻ ω, ENNReal.ofReal
        ((∑ i ∈ s, (markSum ρ (u i) ω - kap1 (factorialMeasure ε f₀ ρ) (activity ε) (u i)) ^ 2) ^ 2)
        ∂(grandCanonicalLaw ε f₀) ≤ ENNReal.ofReal (15 * m + 12 * m ^ 2) := by
  have hint := hasInt_sq_sum hε hρ hb s
  rw [← ofReal_integral_eq_lintegral_ofReal hint.1 (ae_of_all _ fun ω => sq_nonneg _), hint.2]
  exact ENNReal.ofReal_le_ofReal (sum_central_le (activity_pos hε) hm hG hE hb hu)

omit [∀ n, IsFiniteMeasure (factorialMeasure ε f₀ ρ n)] [IsProbabilityMeasure (grandCanonicalLaw ε f₀)] in
theorem isBM_inner (hg : StronglyMeasurable g) {C : ℝ} (hgC : ∀ x, ‖g x‖ ≤ C) (e : E) :
    IsBM fun x => ⟪e, g x⟫_ℝ := by
  refine ⟨(stronglyMeasurable_const.inner hg).measurable, ‖e‖ * C, fun x => ?_⟩
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hgC x) (norm_nonneg _))

omit [IsProbabilityMeasure (grandCanonicalLaw ε f₀)] [InnerProductSpace ℝ E] in
theorem integrable_bounded (hg : StronglyMeasurable g) {C : ℝ} (hgC : ∀ x, ‖g x‖ ≤ C) :
    Integrable (fun q : Fin 1 → R => g (q 0)) (factorialMeasure ε f₀ ρ 1) :=
  Integrable.of_bound (hg.comp_measurable (measurable_pi_apply 0)).aestronglyMeasurable C
    (ae_of_all _ fun q => hgC (q 0))

variable [CompleteSpace E]

omit [IsProbabilityMeasure (grandCanonicalLaw ε f₀)] in
theorem kap1_inner (hε : 0 < ε)
    (hρ : ∀ (N : ℕ) (i : Fin N), AEMeasurable (fun z => ρ N z i) (ensemblePart ε f₀ N)) (hg : StronglyMeasurable g)
    {C : ℝ} (hgC : ∀ x, ‖g x‖ ≤ C) (e : E) :
    kap1 (factorialMeasure ε f₀ ρ) (activity ε) (fun x => ⟪e, g x⟫_ℝ) =
      ⟪e, ∫ ω, markSum ρ g ω ∂(grandCanonicalLaw ε f₀)⟫_ℝ := by
  rw [← (moment_one_eq hε hρ (isBM_inner hg hgC e)).2,
    ← integral_inner (integrable_markSum hε hρ hg (integrable_bounded hg hgC)) e]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [markSum, inner_sum]

omit [MeasurableSpace R] [CompleteSpace E] in
theorem markSum_inner (e : E) (ω : Config) :
    markSum ρ (fun x => ⟪e, g x⟫_ℝ) ω = ⟪e, markSum ρ g ω⟫_ℝ := by
  simp only [markSum, inner_sum]

omit [IsProbabilityMeasure (grandCanonicalLaw ε f₀)] in
theorem coordinate_eq (hε : 0 < ε)
    (hρ : ∀ (N : ℕ) (i : Fin N), AEMeasurable (fun z => ρ N z i) (ensemblePart ε f₀ N)) (hg : StronglyMeasurable g)
    {C : ℝ} (hgC : ∀ x, ‖g x‖ ≤ C) (e : E) (ω : Config) :
    markSum ρ (fun x => ⟪e, g x⟫_ℝ) ω - kap1 (factorialMeasure ε f₀ ρ) (activity ε) (fun x => ⟪e, g x⟫_ℝ) =
      ⟪e, markSum ρ g ω - ∫ ω', markSum ρ g ω' ∂(grandCanonicalLaw ε f₀)⟫_ℝ := by
  rw [kap1_inner hε hρ hg hgC, inner_sub_right, markSum_inner]

theorem central_finite_le (hε : 0 < ε)
    (hρ : ∀ (N : ℕ) (i : Fin N), AEMeasurable (fun z => ρ N z i) (ensemblePart ε f₀ N)) (hg : StronglyMeasurable g)
    {C : ℝ} (hgC : ∀ x, ‖g x‖ ≤ C) (hgG : ∀ x, ‖g x‖ ≤ G x) (hm : 0 ≤ m)
    (hE : RealEnvelope (factorialMeasure ε f₀ ρ) (activity ε) G m) {ι : Type*} {v : ι → E} (hv : Orthonormal ℝ v)
    (s : Finset ι) :
    ∫⁻ ω, ENNReal.ofReal
        ((∑ i ∈ s, ⟪v i, markSum ρ g ω - ∫ ω', markSum ρ g ω' ∂(grandCanonicalLaw ε f₀)⟫_ℝ ^ 2) ^ 2)
        ∂(grandCanonicalLaw ε f₀) ≤ ENNReal.ofReal (15 * m + 12 * m ^ 2) := by
  have hG : ∀ x, 0 ≤ G x := fun x => (norm_nonneg _).trans (hgG x)
  have hu : ∀ x, ∑ i ∈ s, (fun i x => ⟪v i, g x⟫_ℝ) i x ^ 2 ≤ G x ^ 2 := by
    intro x
    have h := hv.sum_inner_products_le (s := s) (g x)
    simp only [Real.norm_eq_abs, sq_abs] at h
    exact h.trans (pow_le_pow_left₀ (norm_nonneg _) (hgG x) 2)
  have h := lintegral_sq_sum_le hε hρ hm hG hE (fun i => isBM_inner hg hgC (v i)) hu
  simp only [coordinate_eq hε hρ hg hgC] at h
  exact h

omit [CompleteSpace E] in
/-- An orthonormal family in a separable space is countable. -/
theorem countable_of_orthonormal [SecondCountableTopology E] {ι : Type*} {v : ι → E} (hv : Orthonormal ℝ v) :
    Countable ι := by
  refine Pairwise.countable_of_isOpen_disjoint (s := fun i => Metric.ball (v i) (1 / 2)) ?_
    (fun i => Metric.isOpen_ball) fun i => ⟨v i, Metric.mem_ball_self (by norm_num)⟩
  intro i j hij
  refine Set.disjoint_left.2 fun y hi hj => ?_
  have hd : ‖v i - v j‖ < 1 := by
    rw [← dist_eq_norm]
    calc dist (v i) (v j) ≤ dist y (v i) + dist y (v j) := dist_triangle_left _ _ _
      _ < 1 / 2 + 1 / 2 := add_lt_add (Metric.mem_ball.1 hi) (Metric.mem_ball.1 hj)
      _ = 1 := by norm_num
  have hs : ‖v i - v j‖ ^ 2 = 2 := by
    rw [norm_sub_sq_real, hv.1 i, hv.1 j, hv.2 hij]
    norm_num
  nlinarith [norm_nonneg (v i - v j)]

theorem central_bounded_le [SecondCountableTopology E] (hε : 0 < ε)
    (hρ : ∀ (N : ℕ) (i : Fin N), AEMeasurable (fun z => ρ N z i) (ensemblePart ε f₀ N)) (hg : StronglyMeasurable g)
    {C : ℝ} (hgC : ∀ x, ‖g x‖ ≤ C) (hgG : ∀ x, ‖g x‖ ≤ G x) (hm : 0 ≤ m)
    (hE : RealEnvelope (factorialMeasure ε f₀ ρ) (activity ε) G m) :
    ∫⁻ ω, ‖markSum ρ g ω - ∫ ω', markSum ρ g ω' ∂(grandCanonicalLaw ε f₀)‖ₑ ^ 4 ∂(grandCanonicalLaw ε f₀) ≤
      ENNReal.ofReal (15 * m + 12 * m ^ 2) := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℝ E
  have : Countable w := countable_of_orthonormal b.orthonormal
  refine lintegral_le_of_tendsto (l := (atTop : Filter (Finset w))) (fun s => ?_) (fun ω => ?_)
    fun s => central_finite_le hε hρ hg hgC hgG hm hE b.orthonormal s
  · have hX : AEStronglyMeasurable
        (fun ω => markSum ρ g ω - ∫ ω', markSum ρ g ω' ∂(grandCanonicalLaw ε f₀)) (grandCanonicalLaw ε f₀) :=
      (aestronglyMeasurable_markSum hρ hg).sub aestronglyMeasurable_const
    have hY : ∀ i ∈ s, AEMeasurable
        (fun ω => ⟪b i, markSum ρ g ω - ∫ ω', markSum ρ g ω' ∂(grandCanonicalLaw ε f₀)⟫_ℝ ^ 2)
        (grandCanonicalLaw ε f₀) := fun i _ =>
      ((aestronglyMeasurable_const (b := b i)).inner hX).aemeasurable.pow_const 2
    exact ((Finset.aemeasurable_fun_sum s hY).pow_const 2).ennreal_ofReal
  · set y := markSum ρ g ω - ∫ ω', markSum ρ g ω' ∂(grandCanonicalLaw ε f₀) with hy
    have hsum : HasSum (fun i => ⟪b i, y⟫_ℝ ^ 2) (‖y‖ ^ 2) := by
      have h := b.hasSum_inner_mul_inner y y
      rw [real_inner_self_eq_norm_sq] at h
      refine h.congr_fun fun i => ?_
      rw [real_inner_comm y (b i), sq]
    have h4 : ‖y‖ₑ ^ 4 = ENNReal.ofReal ((‖y‖ ^ 2) ^ 2) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← pow_mul]
    rw [h4]
    exact ENNReal.tendsto_ofReal (Tendsto.pow hsum 2)

end Coordinates

end HardSphereFluctuations.Proofs.Kinetic.CumulantsAux
