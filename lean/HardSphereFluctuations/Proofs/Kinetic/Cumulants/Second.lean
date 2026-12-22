-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Cumulants.Limit

@[expose] public section

/-!
# The second central moment

`c_1 = F_1` and `c_2 = F_2 - F_1 ⊗ F_1`, as formulas for the integral of any function that is integrable against
these measures. The variance of a sum over particles follows by expanding the square.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.CumulantsAux

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace
open MeasureTheory Set Filter

variable {R : Type*} [MeasurableSpace R]

/-- The indicator of a measurable set. -/
noncomputable def boxFun (s : Set R) : R → ℝ := s.indicator fun _ => 1

theorem isBM_boxFun {s : Set R} (hs : MeasurableSet s) : IsBM (boxFun s) := by
  refine ⟨measurable_const.indicator hs, 1, fun x => ?_⟩
  unfold boxFun
  by_cases h : x ∈ s
  · rw [indicator_of_mem h, abs_one]
  · rw [indicator_of_notMem h, abs_zero]
    exact zero_le_one

omit [MeasurableSpace R] in
theorem prod_boxFun {r : ℕ} (s : Fin r → Set R) (q : Fin r → R) :
    ∏ i, boxFun (s i) (q i) = (Set.univ.pi s).indicator (fun _ => 1) q := by
  classical
  by_cases h : q ∈ Set.univ.pi s
  · rw [indicator_of_mem h]
    exact Finset.prod_eq_one fun i _ => indicator_of_mem (h i (Set.mem_univ i)) _
  · rw [indicator_of_notMem h]
    simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at h
    obtain ⟨i, hi⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)

/-- Two finite measures on `R^r` agree if they give the same integrals of products of bounded functions. -/
theorem measure_eq_of_prodInt {r : ℕ} (m m' : Measure (Fin r → R)) [IsFiniteMeasure m] [IsFiniteMeasure m']
    (h : ∀ u : Fin r → R → ℝ, (∀ i, IsBM (u i)) → prodInt m u = prodInt m' u) : m = m' := by
  have hbox : ∀ s : Fin r → Set R, (∀ i, MeasurableSet (s i)) → m (Set.univ.pi s) = m' (Set.univ.pi s) := by
    intro s hs
    have h1 := h (fun i => boxFun (s i)) fun i => isBM_boxFun (hs i)
    have hpi : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
    simp only [prodInt, prod_boxFun] at h1
    rw [integral_indicator_const _ hpi, integral_indicator_const _ hpi, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
      at h1
    exact (measureReal_eq_measureReal_iff).1 h1
  refine ext_of_generate_finite _ generateFrom_pi.symm isPiSystem_pi ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩
    exact hbox s fun i => hs i (Set.mem_univ i)
  · have h1 := hbox (fun _ => Set.univ) fun _ => MeasurableSet.univ
    rwa [Set.pi_univ] at h1

variable (F : ∀ n : ℕ, Measure (Fin n → R)) [∀ n, IsFiniteMeasure (F n)]

theorem partitionProduct_eq_top {r : ℕ} (π : Finpartition (Finset.univ : Finset (Fin r)))
    (hπ : π.parts = {Finset.univ}) : partitionProduct F π = F r := by
  refine measure_eq_of_prodInt _ _ fun u hu => ?_
  rw [prodInt, integral_partitionProduct F π hu, hπ, Finset.prod_singleton]
  exact blockInt_eq F u _ u id (by simp) (fun _ => Finset.mem_univ _) strictMono_id fun _ => rfl

/-- The law of the record under `F_1`. -/
noncomputable def oneLaw : Measure R := (F 1).map fun q => q 0

instance : IsFiniteMeasure (oneLaw F) := by
  unfold oneLaw
  infer_instance

omit [∀ n, IsFiniteMeasure (F n)] in
theorem prodInt_one_eq {a : R → ℝ} (ha : IsBM a) : prodInt (F 1) ![a] = ∫ x, a x ∂(oneLaw F) := by
  rw [oneLaw, integral_map (measurable_pi_apply 0).aemeasurable ha.1.aestronglyMeasurable, prodInt]
  simp only [Fin.prod_univ_one, Matrix.cons_val]

theorem partitionProduct_eq_bot (π : Finpartition (Finset.univ : Finset (Fin 2))) (hπ : π.parts = {{0}, {1}}) :
    partitionProduct F π = Measure.pi fun _ : Fin 2 => oneLaw F := by
  refine measure_eq_of_prodInt _ _ fun u hu => ?_
  have e0 : blockInt F u {0} = prodInt (F 1) ![u 0] :=
    blockInt_eq F _ _ _ ![0] (by decide) (by decide) (by unfold StrictMono; decide) (by intro k; fin_cases k; rfl)
  have e1 : blockInt F u {1} = prodInt (F 1) ![u 1] :=
    blockInt_eq F _ _ _ ![1] (by decide) (by decide) (by unfold StrictMono; decide) (by intro k; fin_cases k; rfl)
  rw [prodInt, integral_partitionProduct F π hu, hπ, Finset.prod_pair (by decide), e0, e1, prodInt_one_eq F (hu 0),
    prodInt_one_eq F (hu 1), prodInt, integral_fintype_prod_eq_prod, Fin.prod_univ_two]

theorem parts_mem_image {r : ℕ} (π : Finpartition (Finset.univ : Finset (Fin r))) :
    π.parts ∈ (leastRep r).image fiberBlocks :=
  Finset.mem_image.2 ⟨leastLabel π, leastLabel_mem π, fiberBlocks_leastLabel π⟩

theorem parts_one (π : Finpartition (Finset.univ : Finset (Fin 1))) : π.parts = {Finset.univ} := by
  have h := parts_mem_image π
  rw [show (leastRep 1).image fiberBlocks = {{Finset.univ}} by decide +kernel, Finset.mem_singleton] at h
  exact h

theorem parts_two (π : Finpartition (Finset.univ : Finset (Fin 2))) :
    π.parts = {Finset.univ} ∨ π.parts = {{0}, {1}} := by
  have h := parts_mem_image π
  rw [show (leastRep 2).image fiberBlocks = {{Finset.univ}, {{0}, {1}}} by decide +kernel, Finset.mem_insert,
    Finset.mem_singleton] at h
  exact h

/-- `c_1 = F_1`. -/
theorem signedIntegral_cumulant_one {h : (Fin 1 → R) → ℝ} (hh : Integrable h (F 1)) :
    signedIntegral (factorialCumulant F 1) h = ∫ q, h q ∂(F 1) := by
  have hp : ∀ π : Finpartition (Finset.univ : Finset (Fin 1)), partitionProduct F π = F 1 := fun π =>
    partitionProduct_eq_top F π (parts_one π)
  rw [signedIntegral_factorialCumulant F fun π => by rwa [hp π]]
  simp only [hp]
  refine (sum_parts_one fun B => cumCoeff B.card * ∫ q, h q ∂(F 1)).trans ?_
  rw [Finset.card_singleton, cumCoeff]
  norm_num

/-- `c_2 = F_2 - F_1 ⊗ F_1`. -/
theorem signedIntegral_cumulant_two {h : (Fin 2 → R) → ℝ} (hh : Integrable h (F 2))
    (hh' : Integrable h (Measure.pi fun _ : Fin 2 => oneLaw F)) :
    signedIntegral (factorialCumulant F 2) h =
      ∫ q, h q ∂(F 2) - ∫ q, h q ∂(Measure.pi fun _ : Fin 2 => oneLaw F) := by
  classical
  have hi : ∀ π : Finpartition (Finset.univ : Finset (Fin 2)), Integrable h (partitionProduct F π) := by
    intro π
    rcases parts_two π with hπ | hπ
    · rwa [partitionProduct_eq_top F π hπ]
    · rwa [partitionProduct_eq_bot F π hπ]
  have hne : ({{0}, {1}} : Finset (Finset (Fin 2))) ≠ {Finset.univ} := by decide
  have hval : ∀ π : Finpartition (Finset.univ : Finset (Fin 2)), ∫ q, h q ∂(partitionProduct F π) =
      if π.parts = {Finset.univ} then ∫ q, h q ∂(F 2) else ∫ q, h q ∂(Measure.pi fun _ : Fin 2 => oneLaw F) := by
    intro π
    rcases parts_two π with hπ | hπ
    · rw [partitionProduct_eq_top F π hπ, hπ, ite_eq_left rfl]
    · rw [partitionProduct_eq_bot F π hπ, hπ, ite_eq_right hne]
  rw [signedIntegral_factorialCumulant F hi]
  simp only [hval]
  refine (sum_parts_two fun B => cumCoeff B.card *
    if B = {Finset.univ} then ∫ q, h q ∂(F 2) else ∫ q, h q ∂(Measure.pi fun _ : Fin 2 => oneLaw F)).trans ?_
  have huniv : ({0, 1} : Finset (Fin 2)) = Finset.univ := by decide
  rw [huniv, ite_eq_left rfl, ite_eq_right hne, Finset.card_singleton, Finset.card_pair (by decide), cumCoeff, cumCoeff]
  norm_num
  ring

/-! ### The inner product under the product measure -/

section Inner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {g : R → E}

theorem integrable_inner_prod {ν : Measure R} [IsFiniteMeasure ν] (hg : Integrable g ν) :
    Integrable (fun p : R × R => ⟪g p.1, g p.2⟫_ℝ) (ν.prod ν) :=
  Integrable.op_fst_snd (op := fun x y : E => ⟪x, y⟫_ℝ) continuous_inner
    ⟨1, fun x y => by rw [one_mul]; exact norm_inner_le_norm x y⟩ hg hg

theorem integrable_inner_pi {ν : Measure R} [IsFiniteMeasure ν] (hg : Integrable g ν) :
    Integrable (fun q : Fin 2 → R => ⟪g (q 0), g (q 1)⟫_ℝ) (Measure.pi fun _ => ν) :=
  ((measurePreserving_finTwoArrow ν).integrable_comp_emb MeasurableEquiv.finTwoArrow.measurableEmbedding).2
    (integrable_inner_prod hg)

theorem integral_inner_pi [CompleteSpace E] {ν : Measure R} [IsFiniteMeasure ν] (hg : Integrable g ν) :
    ∫ q : Fin 2 → R, ⟪g (q 0), g (q 1)⟫_ℝ ∂(Measure.pi fun _ => ν) = ‖∫ x, g x ∂ν‖ ^ 2 := by
  have h := (measurePreserving_finTwoArrow ν).integral_comp' fun p : R × R => ⟪g p.1, g p.2⟫_ℝ
  refine h.trans ?_
  rw [integral_prod _ (integrable_inner_prod hg), ← real_inner_self_eq_norm_sq, ← integral_inner hg]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [integral_inner hg, real_inner_comm]

end Inner

/-! ### The variance -/

theorem sum_embedding_one {N : ℕ} (w : Fin N → ℝ) : ∑ e : Fin 1 ↪ Fin N, w (e 0) = ∑ i, w i := by
  refine Fintype.sum_bijective (fun e : Fin 1 ↪ Fin N => e 0) ⟨?_, ?_⟩ _ _ fun _ => rfl
  · intro e e' h
    refine DFunLike.ext _ _ fun i => ?_
    rw [Subsingleton.elim i 0]
    exact h
  · intro j
    exact ⟨⟨fun _ => j, fun i i' _ => Subsingleton.elim i i'⟩, rfl⟩

theorem sum_sum_eq {N : ℕ} (w : Fin N → Fin N → ℝ) :
    ∑ i, ∑ j, w i j = ∑ i, w i i + ∑ e : Fin 2 ↪ Fin N, w (e 0) (e 1) := by
  have h2 : ∑ e : Fin 2 ↪ Fin N, w (e 0) (e 1) =
      ∑ e : Fin 1 ↪ Fin N, ∑ j : {j // j ∉ Set.range e}, w j (e 0) := by
    rw [← (Equiv.embeddingFinSucc 1 (Fin N)).symm.sum_comp, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Equiv.coe_embeddingFinSucc_symm, Fin.cons_zero]
    rfl
  rw [h2, Finset.sum_comm, ← sum_embedding_one fun j => ∑ i, w i j, ← sum_embedding_one fun i => w i i,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [sum_eq_sum_range_add e fun j => w j (e 0), Fin.sum_univ_one, add_comm]

section Variance

variable {ε : ℝ} {f₀ : Vec3 → Vec3 → ℝ} {ρ : RecordRule R} {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {g : R → E}

omit [MeasurableSpace R] in
theorem norm_markSum_sq (g : R → E) (ω : Config) :
    ‖markSum ρ g ω‖ ^ 2 = embSum ρ (fun q : Fin 1 → R => ‖g (q 0)‖ ^ 2) ω +
      embSum ρ (fun q : Fin 2 → R => ⟪g (q 0), g (q 1)⟫_ℝ) ω := by
  rw [← markSum_eq_embSum ρ fun x => ‖g x‖ ^ 2, ← real_inner_self_eq_norm_sq]
  simp only [markSum, sum_inner, inner_sum]
  rw [Finset.sum_comm]
  refine (sum_sum_eq fun i j => ⟪g (ρ ω.1 ω.2 i), g (ρ ω.1 ω.2 j)⟫_ℝ).trans ?_
  simp only [real_inner_self_eq_norm_sq]
  rfl

omit [InnerProductSpace ℝ E] in
theorem integrable_norm_sq (hg : StronglyMeasurable g) {m : Measure (Fin 1 → R)}
    (h1 : ∫⁻ q, ‖g (q 0)‖ₑ ^ 2 ∂m < ∞) : Integrable (fun q : Fin 1 → R => ‖g (q 0)‖ ^ 2) m := by
  refine ⟨((hg.comp_measurable (measurable_pi_apply 0)).norm.measurable.pow_const 2).aestronglyMeasurable, ?_⟩
  refine lt_of_le_of_lt (lintegral_mono fun q => ?_) h1
  rw [enorm_pow, enorm_norm]

theorem integrable_inner_two (hg : StronglyMeasurable g) {m : Measure (Fin 2 → R)}
    (h2 : ∫⁻ q, ‖g (q 0)‖ₑ * ‖g (q 1)‖ₑ ∂m < ∞) :
    Integrable (fun q : Fin 2 → R => ⟪g (q 0), g (q 1)⟫_ℝ) m := by
  refine ⟨((hg.comp_measurable (measurable_pi_apply 0)).inner
    (hg.comp_measurable (measurable_pi_apply 1))).aestronglyMeasurable, ?_⟩
  refine lt_of_le_of_lt (lintegral_mono fun q => ?_) h2
  exact enorm_inner_le_enorm _ _

omit [InnerProductSpace ℝ E] in
theorem integrable_of_norm_sq (hg : StronglyMeasurable g) {m : Measure (Fin 1 → R)} [IsFiniteMeasure m]
    (h1 : ∫⁻ q, ‖g (q 0)‖ₑ ^ 2 ∂m < ∞) : Integrable (fun q : Fin 1 → R => g (q 0)) m := by
  refine Integrable.mono' ((integrable_const (1 : ℝ)).add (integrable_norm_sq hg h1))
    (hg.comp_measurable (measurable_pi_apply 0)).aestronglyMeasurable (ae_of_all _ fun q => ?_)
  change ‖g (q 0)‖ ≤ 1 + ‖g (q 0)‖ ^ 2
  nlinarith [sq_nonneg (‖g (q 0)‖ - 1), norm_nonneg (g (q 0))]

theorem second_central_aux [CompleteSpace E] [∀ n, IsFiniteMeasure (factorialMeasure ε f₀ ρ n)]
    [IsProbabilityMeasure (grandCanonicalLaw ε f₀)] (hε : 0 < ε)
    (hρ : ∀ (N : ℕ) (i : Fin N), AEMeasurable (fun z => ρ N z i) (ensemblePart ε f₀ N)) (hg : StronglyMeasurable g)
    (h1 : ∫⁻ q, ‖g (q 0)‖ₑ ^ 2 ∂(factorialMeasure ε f₀ ρ 1) < ∞)
    (h2 : ∫⁻ q, ‖g (q 0)‖ₑ * ‖g (q 1)‖ₑ ∂(factorialMeasure ε f₀ ρ 2) < ∞) :
    ∫ ω, ‖markSum ρ g ω - ∫ ω', markSum ρ g ω' ∂(grandCanonicalLaw ε f₀)‖ ^ 2 ∂(grandCanonicalLaw ε f₀) =
      activity ε * signedIntegral (factorialCumulant (factorialMeasure ε f₀ ρ) 1) (fun q => ‖g (q 0)‖ ^ 2) +
        activity ε ^ 2 *
          signedIntegral (factorialCumulant (factorialMeasure ε f₀ ρ) 2) (fun q => ⟪g (q 0), g (q 1)⟫_ℝ) := by
  have i1 := integrable_norm_sq hg h1
  have i2 := integrable_inner_two hg h2
  have ig := integrable_of_norm_sq hg h1
  have hν : Integrable g (oneLaw (factorialMeasure ε f₀ ρ)) :=
    (integrable_map_measure hg.aestronglyMeasurable (measurable_pi_apply 0).aemeasurable).2 ig
  have hint := integrable_markSum hε hρ hg ig
  have hmean : ∫ ω, markSum ρ g ω ∂(grandCanonicalLaw ε f₀) =
      activity ε • ∫ x, g x ∂(oneLaw (factorialMeasure ε f₀ ρ)) := by
    rw [integral_markSum hε hρ hg ig, oneLaw,
      integral_map (measurable_pi_apply 0).aemeasurable hg.aestronglyMeasurable]
  set M := ∫ ω, markSum ρ g ω ∂(grandCanonicalLaw ε f₀) with hM
  have hsq : HasInt (grandCanonicalLaw ε f₀) (fun ω => ‖markSum ρ g ω‖ ^ 2)
      (activity ε ^ 1 * ∫ q, ‖g (q 0)‖ ^ 2 ∂(factorialMeasure ε f₀ ρ 1) +
        activity ε ^ 2 * ∫ q, ⟪g (q 0), g (q 1)⟫_ℝ ∂(factorialMeasure ε f₀ ρ 2)) := by
    have m1 : StronglyMeasurable fun q : Fin 1 → R => ‖g (q 0)‖ ^ 2 :=
      ((hg.comp_measurable (measurable_pi_apply 0)).norm.measurable.pow_const 2).stronglyMeasurable
    have m2 : StronglyMeasurable fun q : Fin 2 → R => ⟪g (q 0), g (q 1)⟫_ℝ :=
      (hg.comp_measurable (measurable_pi_apply 0)).inner (hg.comp_measurable (measurable_pi_apply 1))
    exact (HasInt.add ⟨integrable_embSum hε hρ m1 i1, integral_embSum hε hρ m1 i1⟩
      ⟨integrable_embSum hε hρ m2 i2, integral_embSum hε hρ m2 i2⟩).congr
      (fun ω => (norm_markSum_sq g ω).symm) rfl
  have hin : HasInt (grandCanonicalLaw ε f₀) (fun ω => ⟪M, markSum ρ g ω⟫_ℝ) (‖M‖ ^ 2) :=
    ⟨hint.const_inner M, by rw [integral_inner hint, ← hM, real_inner_self_eq_norm_sq]⟩
  have hfin := ((hsq.sub (hin.smul 2)).add (hasInt_const (‖M‖ ^ 2))).congr
    (Y := fun ω => ‖markSum ρ g ω - M‖ ^ 2) (fun ω => by rw [norm_sub_sq_real, real_inner_comm]) rfl
  rw [hfin.2, signedIntegral_cumulant_one _ i1, signedIntegral_cumulant_two _ i2 (integrable_inner_pi hν),
    integral_inner_pi hν, hmean, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

end Variance

end HardSphereFluctuations.Proofs.Kinetic.CumulantsAux
