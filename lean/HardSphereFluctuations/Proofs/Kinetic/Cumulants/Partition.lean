-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Cumulants.Signed

@[expose] public section

/-!
# Factorial cumulants up to order four on products of functions

The partitions of at most four labels are listed. This gives the integral of `∏ u_i(q_i)` against `c_r` for `r ≤ 4`
as an explicit polynomial in the integrals against the factorial measures.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.CumulantsAux

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

/-! ### The list of the partitions -/

/-- The functions that send every label to the least label of its block. -/
def leastRep (r : ℕ) : Finset (Fin r → Fin r) :=
  Finset.univ.filter fun p => ∀ i, p i ≤ i ∧ p (p i) = p i

/-- The blocks on which `p` is constant. -/
def fiberBlocks {r : ℕ} (p : Fin r → Fin r) : Finset (Finset (Fin r)) :=
  Finset.univ.image fun i => Finset.univ.filter fun j => p j = p i

theorem parts_eq_image {r : ℕ} (π : Finpartition (Finset.univ : Finset (Fin r))) :
    π.parts = Finset.univ.image π.part := by
  ext D
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro hD
    obtain ⟨i, hi⟩ := π.nonempty_of_mem_parts hD
    exact ⟨i, π.part_eq_of_mem hD hi⟩
  · rintro ⟨i, rfl⟩
    exact π.part_mem.2 (Finset.mem_univ i)

/-- The least label of the block of `i`. -/
def leastLabel {r : ℕ} (π : Finpartition (Finset.univ : Finset (Fin r))) (i : Fin r) : Fin r :=
  (π.part i).min' ⟨i, π.mem_part (Finset.mem_univ i)⟩

theorem part_leastLabel {r : ℕ} (π : Finpartition (Finset.univ : Finset (Fin r))) (i : Fin r) :
    π.part (leastLabel π i) = π.part i :=
  π.part_eq_of_mem (π.part_mem.2 (Finset.mem_univ i)) (Finset.min'_mem _ _)

theorem leastLabel_eq_iff {r : ℕ} (π : Finpartition (Finset.univ : Finset (Fin r))) (i j : Fin r) :
    leastLabel π j = leastLabel π i ↔ π.part j = π.part i := by
  constructor
  · intro h
    rw [← part_leastLabel π j, h, part_leastLabel]
  · intro h
    simp only [leastLabel, h]

theorem leastLabel_mem {r : ℕ} (π : Finpartition (Finset.univ : Finset (Fin r))) :
    leastLabel π ∈ leastRep r := by
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i => ⟨Finset.min'_le _ _ (π.mem_part (Finset.mem_univ i)), ?_⟩⟩
  exact (leastLabel_eq_iff π _ _).2 (part_leastLabel π i)

theorem fiberBlocks_leastLabel {r : ℕ} (π : Finpartition (Finset.univ : Finset (Fin r))) :
    fiberBlocks (leastLabel π) = π.parts := by
  rw [parts_eq_image, fiberBlocks]
  refine Finset.image_congr fun i _ => ?_
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, leastLabel_eq_iff]
  constructor
  · intro h
    rw [← h]
    exact π.mem_part (Finset.mem_univ j)
  · exact fun h => π.part_eq_of_mem (π.part_mem.2 (Finset.mem_univ i)) h

theorem exists_parts_eq_fiberBlocks {r : ℕ} (p : Fin r → Fin r) :
    ∃ π : Finpartition (Finset.univ : Finset (Fin r)), π.parts = fiberBlocks p := by
  refine ⟨Finpartition.ofExistsUnique (fiberBlocks p) (fun _ _ => Finset.subset_univ _) ?_ ?_, rfl⟩
  · intro i _
    refine ⟨Finset.univ.filter fun j => p j = p i, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), by simp⟩, ?_⟩
    rintro D ⟨hD, hi⟩
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hD
    rw [(Finset.mem_filter.1 hi).2]
  · intro h
    obtain ⟨k, -, hk⟩ := Finset.mem_image.1 h
    exact Finset.notMem_empty k (hk ▸ Finset.mem_filter.2 ⟨Finset.mem_univ k, rfl⟩)

theorem sum_parts_eq {r : ℕ} (Φ : Finset (Finset (Fin r)) → ℝ) :
    ∑ π : Finpartition (Finset.univ : Finset (Fin r)), Φ π.parts = ∑ B ∈ (leastRep r).image fiberBlocks, Φ B := by
  classical
  have hinj : Set.InjOn (fun π : Finpartition (Finset.univ : Finset (Fin r)) => π.parts)
      ((Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin r)))) : Set _) :=
    fun π _ π' _ h => Finpartition.ext h
  rw [← Finset.sum_image hinj]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext B
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨π, rfl⟩
    exact ⟨leastLabel π, leastLabel_mem π, fiberBlocks_leastLabel π⟩
  · rintro ⟨p, -, rfl⟩
    exact exists_parts_eq_fiberBlocks p

theorem sum_parts_list {r : ℕ} (Φ : Finset (Finset (Fin r)) → ℝ) (L : List (Finset (Finset (Fin r))))
    (hL : L.Nodup) (h : (leastRep r).image fiberBlocks = L.toFinset) :
    ∑ π : Finpartition (Finset.univ : Finset (Fin r)), Φ π.parts = (L.map Φ).sum := by
  rw [sum_parts_eq, h, List.sum_toFinset Φ hL]

theorem sum_parts_one (Φ : Finset (Finset (Fin 1)) → ℝ) :
    ∑ π : Finpartition (Finset.univ : Finset (Fin 1)), Φ π.parts = Φ {{0}} := by
  rw [sum_parts_list Φ [{{0}}] (by decide +kernel) (by decide +kernel)]
  simp

theorem sum_parts_two (Φ : Finset (Finset (Fin 2)) → ℝ) :
    ∑ π : Finpartition (Finset.univ : Finset (Fin 2)), Φ π.parts = Φ {{0, 1}} + Φ {{0}, {1}} := by
  rw [sum_parts_list Φ [{{0, 1}}, {{0}, {1}}] (by decide +kernel) (by decide +kernel)]
  simp

theorem sum_parts_three (Φ : Finset (Finset (Fin 3)) → ℝ) :
    ∑ π : Finpartition (Finset.univ : Finset (Fin 3)), Φ π.parts =
      Φ {{0, 1, 2}} + (Φ {{0, 1}, {2}} + Φ {{0, 2}, {1}} + Φ {{1, 2}, {0}}) + Φ {{0}, {1}, {2}} := by
  rw [sum_parts_list Φ [{{0, 1, 2}}, {{0, 1}, {2}}, {{0, 2}, {1}}, {{1, 2}, {0}}, {{0}, {1}, {2}}]
    (by decide +kernel) (by decide +kernel)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

theorem sum_parts_four (Φ : Finset (Finset (Fin 4)) → ℝ) :
    ∑ π : Finpartition (Finset.univ : Finset (Fin 4)), Φ π.parts =
      Φ {{0, 1, 2, 3}} +
      (Φ {{0, 1, 2}, {3}} + Φ {{0, 1, 3}, {2}} + Φ {{0, 2, 3}, {1}} + Φ {{1, 2, 3}, {0}}) +
      (Φ {{0, 1}, {2, 3}} + Φ {{0, 2}, {1, 3}} + Φ {{0, 3}, {1, 2}}) +
      (Φ {{0, 1}, {2}, {3}} + Φ {{0, 2}, {1}, {3}} + Φ {{0, 3}, {1}, {2}} + Φ {{1, 2}, {0}, {3}} +
        Φ {{1, 3}, {0}, {2}} + Φ {{2, 3}, {0}, {1}}) +
      Φ {{0}, {1}, {2}, {3}} := by
  rw [sum_parts_list Φ [{{0, 1, 2, 3}}, {{0, 1, 2}, {3}}, {{0, 1, 3}, {2}}, {{0, 2, 3}, {1}}, {{1, 2, 3}, {0}},
    {{0, 1}, {2, 3}}, {{0, 2}, {1, 3}}, {{0, 3}, {1, 2}}, {{0, 1}, {2}, {3}}, {{0, 2}, {1}, {3}}, {{0, 3}, {1}, {2}},
    {{1, 2}, {0}, {3}}, {{1, 3}, {0}, {2}}, {{2, 3}, {0}, {1}}, {{0}, {1}, {2}, {3}}]
    (by decide +kernel) (by decide +kernel)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

/-! ### Products of functions -/

section Products

variable {R : Type*} [MeasurableSpace R]

/-- The integral of `∏ u_i(q_i)`. -/
noncomputable def prodInt {k : ℕ} (m : Measure (Fin k → R)) (u : Fin k → R → ℝ) : ℝ :=
  ∫ q, ∏ i, u i (q i) ∂m

/-- The integral of `∏ u_i(q_i)` against the factorial cumulant. -/
noncomputable def cumInt (F : ∀ n : ℕ, Measure (Fin n → R)) {k : ℕ} (u : Fin k → R → ℝ) : ℝ :=
  signedIntegral (factorialCumulant F k) fun q => ∏ i, u i (q i)

/-- A bounded measurable function. -/
def IsBM (u : R → ℝ) : Prop := Measurable u ∧ ∃ C : ℝ, ∀ x, |u x| ≤ C

theorem IsBM.mul {u v : R → ℝ} (hu : IsBM u) (hv : IsBM v) : IsBM (u * v) := by
  obtain ⟨hum, C, hC⟩ := hu
  obtain ⟨hvm, D, hD⟩ := hv
  refine ⟨hum.mul hvm, C * D, fun x => ?_⟩
  rw [Pi.mul_apply, abs_mul]
  exact mul_le_mul (hC x) (hD x) (abs_nonneg _) ((abs_nonneg _).trans (hC x))

theorem measurable_prod {k : ℕ} {u : Fin k → R → ℝ} (hu : ∀ i, IsBM (u i)) :
    Measurable fun q : Fin k → R => ∏ i, u i (q i) :=
  Finset.measurable_prod _ fun i _ => (hu i).1.comp (measurable_pi_apply i)

theorem exists_bound_prod {k : ℕ} {u : Fin k → R → ℝ} (hu : ∀ i, IsBM (u i)) :
    ∃ C : ℝ, ∀ q : Fin k → R, ‖∏ i, u i (q i)‖ ≤ C := by
  choose hm C hC using hu
  refine ⟨∏ i, C i, fun q => ?_⟩
  rw [Real.norm_eq_abs, Finset.abs_prod]
  gcongr with i _
  exact hC i (q i)

theorem integrable_prod {k : ℕ} {u : Fin k → R → ℝ} (hu : ∀ i, IsBM (u i)) (m : Measure (Fin k → R))
    [IsFiniteMeasure m] : Integrable (fun q => ∏ i, u i (q i)) m := by
  obtain ⟨C, hC⟩ := exists_bound_prod hu
  exact Integrable.of_bound (measurable_prod hu).aestronglyMeasurable C (ae_of_all _ hC)

omit [MeasurableSpace R] in
theorem glue_apply {r : ℕ} (π : Finpartition (Finset.univ : Finset (Fin r)))
    (y : ∀ D : {D // D ∈ π.parts}, Fin D.1.card → R) (D : {D // D ∈ π.parts}) (k : Fin D.1.card) :
    glue π y (D.1.orderEmbOfFin rfl k) = y D k := by
  have key : ∀ (E : Finset (Fin r)) (hE : E ∈ π.parts) (i : Fin r) (hi : i ∈ E),
      glue π y i = y ⟨E, hE⟩ ((E.orderIsoOfFin rfl).symm ⟨i, hi⟩) := by
    intro E hE i hi
    obtain rfl : π.part i = E := π.part_eq_of_mem hE hi
    rfl
  rw [key D.1 D.2 _ (D.1.orderEmbOfFin_mem rfl k)]
  congr 1
  rw [OrderIso.symm_apply_eq]
  rfl

theorem bijective_blockLabel {r : ℕ} (π : Finpartition (Finset.univ : Finset (Fin r))) :
    Function.Bijective fun x : Σ D : {D // D ∈ π.parts}, Fin D.1.card => x.1.1.orderEmbOfFin rfl x.2 := by
  constructor
  · rintro ⟨D, k⟩ ⟨E, l⟩ h
    have h' : D.1.orderEmbOfFin rfl k = E.1.orderEmbOfFin rfl l := h
    have hDE : D = E := by
      refine Subtype.ext (π.eq_of_mem_parts D.2 E.2 (D.1.orderEmbOfFin_mem rfl k) ?_)
      rw [h']
      exact E.1.orderEmbOfFin_mem rfl l
    subst hDE
    rw [(D.1.orderEmbOfFin rfl).injective h']
  · intro i
    have hi : i ∈ π.part i := π.mem_part (Finset.mem_univ i)
    refine ⟨⟨⟨π.part i, π.part_mem.2 (Finset.mem_univ i)⟩, ((π.part i).orderIsoOfFin rfl).symm ⟨i, hi⟩⟩, ?_⟩
    change (((π.part i).orderIsoOfFin rfl (((π.part i).orderIsoOfFin rfl).symm ⟨i, hi⟩) : _) : Fin r) = i
    rw [OrderIso.apply_symm_apply]

/-- The factor of the block `D` in the integral of `∏ u_i(q_i)` against a product over a partition. -/
noncomputable def blockInt (F : ∀ n : ℕ, Measure (Fin n → R)) {r : ℕ} (u : Fin r → R → ℝ) (D : Finset (Fin r)) : ℝ :=
  prodInt (F D.card) fun k => u (D.orderEmbOfFin rfl k)

theorem blockInt_eq (F : ∀ n : ℕ, Measure (Fin n → R)) {r m : ℕ} (u : Fin r → R → ℝ) (D : Finset (Fin r))
    (v : Fin m → R → ℝ) (e : Fin m → Fin r) (hcard : D.card = m) (he : ∀ k, e k ∈ D) (hmono : StrictMono e)
    (hv : ∀ k, v k = u (e k)) : blockInt F u D = prodInt (F m) v := by
  subst hcard
  have h : e = D.orderEmbOfFin rfl := Finset.orderEmbOfFin_unique rfl he hmono
  have hv' : v = fun k => u (D.orderEmbOfFin rfl k) := by
    funext k
    rw [hv k, h]
  rw [hv', blockInt]

theorem integral_partitionProduct (F : ∀ n : ℕ, Measure (Fin n → R)) [∀ n, IsFiniteMeasure (F n)] {r : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin r))) {u : Fin r → R → ℝ} (hu : ∀ i, IsBM (u i)) :
    ∫ q, ∏ i, u i (q i) ∂(partitionProduct F π) = ∏ D ∈ π.parts, blockInt F u D := by
  rw [partitionProduct_eq, integral_map (measurable_glue π).aemeasurable (measurable_prod hu).aestronglyMeasurable]
  have hprod : ∀ y : ∀ D : {D // D ∈ π.parts}, Fin D.1.card → R,
      ∏ i, u i (glue π y i) = ∏ D : {D // D ∈ π.parts}, ∏ k, u (D.1.orderEmbOfFin rfl k) (y D k) := by
    intro y
    rw [← (bijective_blockLabel π).prod_comp fun i => u i (glue π y i), Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun D _ => Finset.prod_congr rfl fun k _ => ?_
    rw [glue_apply]
  simp_rw [hprod]
  rw [integral_fintype_prod_eq_prod fun (D : {D // D ∈ π.parts}) (q : Fin D.1.card → R) =>
    ∏ k, u (D.1.orderEmbOfFin rfl k) (q k)]
  exact Finset.prod_coe_sort π.parts fun D => blockInt F u D

/-- The coefficient of a partition with `n` blocks. -/
noncomputable def cumCoeff (n : ℕ) : ℝ := (-1 : ℝ) ^ (n - 1) * ((n - 1).factorial : ℝ)

/-- The term of a partition with the blocks `B` in the integral against a factorial cumulant. -/
noncomputable def cumFun (F : ∀ n : ℕ, Measure (Fin n → R)) {r : ℕ} (u : Fin r → R → ℝ)
    (B : Finset (Finset (Fin r))) : ℝ :=
  cumCoeff B.card * ∏ D ∈ B, blockInt F u D

theorem cumInt_eq (F : ∀ n : ℕ, Measure (Fin n → R)) [∀ n, IsFiniteMeasure (F n)] {r : ℕ} {u : Fin r → R → ℝ}
    (hu : ∀ i, IsBM (u i)) :
    cumInt F u = ∑ π : Finpartition (Finset.univ : Finset (Fin r)), cumFun F u π.parts := by
  rw [cumInt, signedIntegral_factorialCumulant F fun π => integrable_prod hu _]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [integral_partitionProduct F π hu]
  rfl

/-! ### The explicit formulas -/

section Terms

variable {γ : Type*} [DecidableEq γ] (φ : γ → ℝ)

omit [DecidableEq γ] in
theorem cumTerm_one (D : γ) : cumCoeff ({D} : Finset γ).card * ∏ x ∈ {D}, φ x = φ D := by
  rw [Finset.card_singleton, Finset.prod_singleton, cumCoeff]
  norm_num

theorem cumTerm_two (D D' : γ) (h : D ≠ D') :
    cumCoeff ({D, D'} : Finset γ).card * ∏ x ∈ {D, D'}, φ x = -(φ D * φ D') := by
  rw [Finset.card_pair h, Finset.prod_pair h, cumCoeff]
  norm_num

theorem cumTerm_three (D D' D'' : γ) (h : D ∉ ({D', D''} : Finset γ)) (h' : D' ≠ D'') :
    cumCoeff ({D, D', D''} : Finset γ).card * ∏ x ∈ {D, D', D''}, φ x = 2 * (φ D * φ D' * φ D'') := by
  rw [Finset.card_insert_of_notMem h, Finset.card_pair h', Finset.prod_insert h, Finset.prod_pair h', cumCoeff]
  norm_num [Nat.factorial]
  ring

theorem cumTerm_four (D D' D'' D''' : γ) (h : D ∉ ({D', D'', D'''} : Finset γ)) (h' : D' ∉ ({D'', D'''} : Finset γ))
    (h'' : D'' ≠ D''') :
    cumCoeff ({D, D', D'', D'''} : Finset γ).card * ∏ x ∈ {D, D', D'', D'''}, φ x =
      -(6 * (φ D * φ D' * φ D'' * φ D''')) := by
  rw [Finset.card_insert_of_notMem h, Finset.card_insert_of_notMem h', Finset.card_pair h'', Finset.prod_insert h,
    Finset.prod_insert h', Finset.prod_pair h'', cumCoeff]
  norm_num [Nat.factorial]
  ring

end Terms

variable (F : ∀ n : ℕ, Measure (Fin n → R)) [∀ n, IsFiniteMeasure (F n)] {a b c d : R → ℝ}

theorem cumInt_one (ha : IsBM a) : cumInt F ![a] = prodInt (F 1) ![a] := by
  have hu : ∀ i, IsBM (![a] i) := by intro i; fin_cases i; exact ha
  refine ((cumInt_eq F hu).trans (sum_parts_one (cumFun F ![a]))).trans ?_
  simp only [cumFun]
  rw [cumTerm_one]
  exact blockInt_eq F _ _ _ ![0] (by decide) (by decide) (by unfold StrictMono; decide) (by intro k; fin_cases k; rfl)

theorem cumInt_two (ha : IsBM a) (hb : IsBM b) :
    cumInt F ![a, b] = prodInt (F 2) ![a, b] - prodInt (F 1) ![a] * prodInt (F 1) ![b] := by
  have hu : ∀ i, IsBM (![a, b] i) := by intro i; fin_cases i <;> assumption
  have e0 : blockInt F ![a, b] {0} = prodInt (F 1) ![a] :=
    blockInt_eq F _ _ _ ![0] (by decide) (by decide) (by unfold StrictMono; decide) (by intro k; fin_cases k; rfl)
  have e1 : blockInt F ![a, b] {1} = prodInt (F 1) ![b] :=
    blockInt_eq F _ _ _ ![1] (by decide) (by decide) (by unfold StrictMono; decide) (by intro k; fin_cases k; rfl)
  have e01 : blockInt F ![a, b] {0, 1} = prodInt (F 2) ![a, b] :=
    blockInt_eq F _ _ _ ![0, 1] (by decide) (by decide) (by unfold StrictMono; decide) (by intro k; fin_cases k <;> rfl)
  refine ((cumInt_eq F hu).trans (sum_parts_two (cumFun F ![a, b]))).trans ?_
  simp only [cumFun]
  rw [cumTerm_one, cumTerm_two _ _ _ (by decide), e0, e1, e01]
  ring

theorem cumInt_three (ha : IsBM a) (hb : IsBM b) (hc : IsBM c) :
    cumInt F ![a, b, c] = prodInt (F 3) ![a, b, c] -
      (prodInt (F 2) ![a, b] * prodInt (F 1) ![c] + prodInt (F 2) ![a, c] * prodInt (F 1) ![b] +
        prodInt (F 2) ![b, c] * prodInt (F 1) ![a]) +
      2 * (prodInt (F 1) ![a] * prodInt (F 1) ![b] * prodInt (F 1) ![c]) := by
  have hu : ∀ i, IsBM (![a, b, c] i) := by intro i; fin_cases i <;> assumption
  have e0 : blockInt F ![a, b, c] {0} = prodInt (F 1) ![a] :=
    blockInt_eq F _ _ _ ![0] (by decide) (by decide) (by unfold StrictMono; decide) (by intro k; fin_cases k; rfl)
  have e1 : blockInt F ![a, b, c] {1} = prodInt (F 1) ![b] :=
    blockInt_eq F _ _ _ ![1] (by decide) (by decide) (by unfold StrictMono; decide) (by intro k; fin_cases k; rfl)
  have e2 : blockInt F ![a, b, c] {2} = prodInt (F 1) ![c] :=
    blockInt_eq F _ _ _ ![2] (by decide) (by decide) (by unfold StrictMono; decide) (by intro k; fin_cases k; rfl)
  have e01 : blockInt F ![a, b, c] {0, 1} = prodInt (F 2) ![a, b] :=
    blockInt_eq F _ _ _ ![0, 1] (by decide) (by decide) (by unfold StrictMono; decide) (by intro k; fin_cases k <;> rfl)
  have e02 : blockInt F ![a, b, c] {0, 2} = prodInt (F 2) ![a, c] :=
    blockInt_eq F _ _ _ ![0, 2] (by decide) (by decide) (by unfold StrictMono; decide) (by intro k; fin_cases k <;> rfl)
  have e12 : blockInt F ![a, b, c] {1, 2} = prodInt (F 2) ![b, c] :=
    blockInt_eq F _ _ _ ![1, 2] (by decide) (by decide) (by unfold StrictMono; decide) (by intro k; fin_cases k <;> rfl)
  have e012 : blockInt F ![a, b, c] {0, 1, 2} = prodInt (F 3) ![a, b, c] :=
    blockInt_eq F _ _ _ ![0, 1, 2] (by decide) (by decide) (by unfold StrictMono; decide)
      (by intro k; fin_cases k <;> rfl)
  refine ((cumInt_eq F hu).trans (sum_parts_three (cumFun F ![a, b, c]))).trans ?_
  simp only [cumFun]
  rw [cumTerm_one, cumTerm_two _ {0, 1} {2} (by decide), cumTerm_two _ {0, 2} {1} (by decide),
    cumTerm_two _ {1, 2} {0} (by decide), cumTerm_three _ _ _ _ (by decide) (by decide),
    e0, e1, e2, e01, e02, e12, e012]
  ring

theorem cumInt_four (ha : IsBM a) (hb : IsBM b) (hc : IsBM c) (hd : IsBM d) :
    cumInt F ![a, b, c, d] = prodInt (F 4) ![a, b, c, d] -
      (prodInt (F 3) ![a, b, c] * prodInt (F 1) ![d] + prodInt (F 3) ![a, b, d] * prodInt (F 1) ![c] +
        prodInt (F 3) ![a, c, d] * prodInt (F 1) ![b] + prodInt (F 3) ![b, c, d] * prodInt (F 1) ![a]) -
      (prodInt (F 2) ![a, b] * prodInt (F 2) ![c, d] + prodInt (F 2) ![a, c] * prodInt (F 2) ![b, d] +
        prodInt (F 2) ![a, d] * prodInt (F 2) ![b, c]) +
      2 * (prodInt (F 2) ![a, b] * prodInt (F 1) ![c] * prodInt (F 1) ![d] +
        prodInt (F 2) ![a, c] * prodInt (F 1) ![b] * prodInt (F 1) ![d] +
        prodInt (F 2) ![a, d] * prodInt (F 1) ![b] * prodInt (F 1) ![c] +
        prodInt (F 2) ![b, c] * prodInt (F 1) ![a] * prodInt (F 1) ![d] +
        prodInt (F 2) ![b, d] * prodInt (F 1) ![a] * prodInt (F 1) ![c] +
        prodInt (F 2) ![c, d] * prodInt (F 1) ![a] * prodInt (F 1) ![b]) -
      6 * (prodInt (F 1) ![a] * prodInt (F 1) ![b] * prodInt (F 1) ![c] * prodInt (F 1) ![d]) := by
  have hu : ∀ i, IsBM (![a, b, c, d] i) := by intro i; fin_cases i <;> assumption
  have e0 : blockInt F ![a, b, c, d] {0} = prodInt (F 1) ![a] :=
    blockInt_eq F _ _ _ ![0] (by decide) (by decide) (by unfold StrictMono; decide) (by intro k; fin_cases k; rfl)
  have e1 : blockInt F ![a, b, c, d] {1} = prodInt (F 1) ![b] :=
    blockInt_eq F _ _ _ ![1] (by decide) (by decide) (by unfold StrictMono; decide) (by intro k; fin_cases k; rfl)
  have e2 : blockInt F ![a, b, c, d] {2} = prodInt (F 1) ![c] :=
    blockInt_eq F _ _ _ ![2] (by decide) (by decide) (by unfold StrictMono; decide) (by intro k; fin_cases k; rfl)
  have e3 : blockInt F ![a, b, c, d] {3} = prodInt (F 1) ![d] :=
    blockInt_eq F _ _ _ ![3] (by decide) (by decide) (by unfold StrictMono; decide) (by intro k; fin_cases k; rfl)
  have e01 : blockInt F ![a, b, c, d] {0, 1} = prodInt (F 2) ![a, b] :=
    blockInt_eq F _ _ _ ![0, 1] (by decide) (by decide) (by unfold StrictMono; decide) (by intro k; fin_cases k <;> rfl)
  have e02 : blockInt F ![a, b, c, d] {0, 2} = prodInt (F 2) ![a, c] :=
    blockInt_eq F _ _ _ ![0, 2] (by decide) (by decide) (by unfold StrictMono; decide) (by intro k; fin_cases k <;> rfl)
  have e03 : blockInt F ![a, b, c, d] {0, 3} = prodInt (F 2) ![a, d] :=
    blockInt_eq F _ _ _ ![0, 3] (by decide) (by decide) (by unfold StrictMono; decide) (by intro k; fin_cases k <;> rfl)
  have e12 : blockInt F ![a, b, c, d] {1, 2} = prodInt (F 2) ![b, c] :=
    blockInt_eq F _ _ _ ![1, 2] (by decide) (by decide) (by unfold StrictMono; decide) (by intro k; fin_cases k <;> rfl)
  have e13 : blockInt F ![a, b, c, d] {1, 3} = prodInt (F 2) ![b, d] :=
    blockInt_eq F _ _ _ ![1, 3] (by decide) (by decide) (by unfold StrictMono; decide) (by intro k; fin_cases k <;> rfl)
  have e23 : blockInt F ![a, b, c, d] {2, 3} = prodInt (F 2) ![c, d] :=
    blockInt_eq F _ _ _ ![2, 3] (by decide) (by decide) (by unfold StrictMono; decide) (by intro k; fin_cases k <;> rfl)
  have e012 : blockInt F ![a, b, c, d] {0, 1, 2} = prodInt (F 3) ![a, b, c] :=
    blockInt_eq F _ _ _ ![0, 1, 2] (by decide) (by decide) (by unfold StrictMono; decide)
      (by intro k; fin_cases k <;> rfl)
  have e013 : blockInt F ![a, b, c, d] {0, 1, 3} = prodInt (F 3) ![a, b, d] :=
    blockInt_eq F _ _ _ ![0, 1, 3] (by decide) (by decide) (by unfold StrictMono; decide)
      (by intro k; fin_cases k <;> rfl)
  have e023 : blockInt F ![a, b, c, d] {0, 2, 3} = prodInt (F 3) ![a, c, d] :=
    blockInt_eq F _ _ _ ![0, 2, 3] (by decide) (by decide) (by unfold StrictMono; decide)
      (by intro k; fin_cases k <;> rfl)
  have e123 : blockInt F ![a, b, c, d] {1, 2, 3} = prodInt (F 3) ![b, c, d] :=
    blockInt_eq F _ _ _ ![1, 2, 3] (by decide) (by decide) (by unfold StrictMono; decide)
      (by intro k; fin_cases k <;> rfl)
  have e0123 : blockInt F ![a, b, c, d] {0, 1, 2, 3} = prodInt (F 4) ![a, b, c, d] :=
    blockInt_eq F _ _ _ ![0, 1, 2, 3] (by decide) (by decide) (by unfold StrictMono; decide)
      (by intro k; fin_cases k <;> rfl)
  refine ((cumInt_eq F hu).trans (sum_parts_four (cumFun F ![a, b, c, d]))).trans ?_
  simp only [cumFun]
  rw [cumTerm_one, cumTerm_two _ {0, 1, 2} {3} (by decide), cumTerm_two _ {0, 1, 3} {2} (by decide),
    cumTerm_two _ {0, 2, 3} {1} (by decide), cumTerm_two _ {1, 2, 3} {0} (by decide),
    cumTerm_two _ {0, 1} {2, 3} (by decide), cumTerm_two _ {0, 2} {1, 3} (by decide),
    cumTerm_two _ {0, 3} {1, 2} (by decide), cumTerm_three _ {0, 1} {2} {3} (by decide) (by decide),
    cumTerm_three _ {0, 2} {1} {3} (by decide) (by decide), cumTerm_three _ {0, 3} {1} {2} (by decide) (by decide),
    cumTerm_three _ {1, 2} {0} {3} (by decide) (by decide), cumTerm_three _ {1, 3} {0} {2} (by decide) (by decide),
    cumTerm_three _ {2, 3} {0} {1} (by decide) (by decide),
    cumTerm_four _ _ _ _ _ (by decide) (by decide) (by decide),
    e0, e1, e2, e3, e01, e02, e03, e12, e13, e23, e012, e013, e023, e123, e0123]
  ring

end Products

end HardSphereFluctuations.Proofs.Kinetic.CumulantsAux
