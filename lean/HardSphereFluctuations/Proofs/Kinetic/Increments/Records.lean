-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Cumulants

@[expose] public section

/-!
# The envelope of the particle records

The records of Lemma 2.2 have a nonnegative speed and a mark `0` or `1`. If they are measurable, then almost every
point for the variation of their factorial cumulants has these values. So the powers of the envelope
`C (1 + V)³ (h + B)` are bounded by `h W_12 + B W_12`, and Lemma 2.2 applies.
-/

namespace HardSphereFluctuations.Proofs.Kinetic

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace
open MeasureTheory Set Filter

namespace IncrementsAux

/-! ### Values of the records -/

lemma norm3_nonneg (v : Vec3) : 0 ≤ norm3 v := Real.sqrt_nonneg _

lemma maxSpeed_nonneg (T : ℝ) (Φ : Dynamics) (N : ℕ) (z : Fin N → Phase) (i : Fin N) :
    0 ≤ maxSpeed T Φ N z i := Real.iSup_nonneg fun _ => norm3_nonneg _

lemma collisionMark_eq (ε : ℝ) (Φ : Dynamics) (u w : ℝ) (N : ℕ) (z : Fin N → Phase) (i : Fin N) :
    collisionMark ε Φ u w N z i = 0 ∨ collisionMark ε Φ u w N z i = 1 := by
  unfold collisionMark
  split_ifs <;> simp

/-- The records with a nonnegative speed and a mark `0` or `1`. -/
def goodRecords (m : ℕ) : Set ((Fin m → Phase) × ℝ × ℝ) := {q | 0 ≤ q.2.1 ∧ (q.2.2 = 0 ∨ q.2.2 = 1)}

lemma measurableSet_goodRecords (m : ℕ) : MeasurableSet (goodRecords m) := by
  have speed : Measurable fun q : (Fin m → Phase) × ℝ × ℝ => q.2.1 := by fun_prop
  have mark : Measurable fun q : (Fin m → Phase) × ℝ × ℝ => q.2.2 := by fun_prop
  exact (measurableSet_le measurable_const speed).inter
    ((mark (measurableSet_singleton 0)).union (mark (measurableSet_singleton 1)))

lemma markedRecord_mem (ε T : ℝ) (Φ : Dynamics) (u w : ℝ) {m : ℕ} (obs : Fin m → ℝ) (N : ℕ)
    (z : Fin N → Phase) (i : Fin N) : markedRecord ε T Φ u w obs N z i ∈ goodRecords m :=
  ⟨maxSpeed_nonneg T Φ N z i, collisionMark_eq ε Φ u w N z i⟩

/-! ### Null sets of the cumulants -/

section Null

variable {R : Type*} [MeasurableSpace R] {A : Set R}

lemma measurableSet_tuples (hA : MeasurableSet A) (r : ℕ) :
    MeasurableSet {q : Fin r → R | ∀ i, q i ∈ A} := by
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun i => measurable_pi_apply i hA

lemma factorialMeasure_null {ε : ℝ} {f₀ : Vec3 → Vec3 → ℝ} {ρ : RecordRule R} (hA : MeasurableSet A)
    (hmeas : ∀ (N : ℕ) (i : Fin N), AEMeasurable (fun z => ρ N z i) (ensemblePart ε f₀ N))
    (hρ : ∀ N z i, ρ N z i ∈ A) (r : ℕ) : factorialMeasure ε f₀ ρ r {q | ∀ i, q i ∈ A}ᶜ = 0 := by
  have hB := (measurableSet_tuples hA r).compl
  unfold factorialMeasure
  rw [Measure.smul_apply, Measure.sum_apply _ hB]
  have h : ∀ N : ℕ, (∑ e : Fin r ↪ Fin N, (ensemblePart ε f₀ N).map fun z k => ρ N z (e k))
      {q | ∀ i, q i ∈ A}ᶜ = 0 := by
    intro N
    rw [Measure.finsetSum_apply]
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [Measure.map_apply_of_aemeasurable (AEMeasurable.of_eval fun k => hmeas N (e k)) hB]
    have : (fun z k => ρ N z (e k)) ⁻¹' {q : Fin r → R | ∀ i, q i ∈ A}ᶜ = ∅ := by
      ext z; simp [hρ]
    rw [this, measure_empty]
  simp [h]

lemma partitionProduct_null {F : ∀ n : ℕ, Measure (Fin n → R)} [∀ n, IsFiniteMeasure (F n)]
    (hA : MeasurableSet A) (hF : ∀ n, F n {q | ∀ i, q i ∈ A}ᶜ = 0) {r : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin r))) :
    partitionProduct F π {q | ∀ i, q i ∈ A}ᶜ = 0 := by
  have hglue : Measurable fun (y : ∀ D : {D // D ∈ π.parts}, Fin D.1.card → R) (i : Fin r) =>
      y ⟨π.part i, π.part_mem.2 (Finset.mem_univ i)⟩
        (((π.part i).orderIsoOfFin rfl).symm ⟨i, π.mem_part (Finset.mem_univ i)⟩) :=
    Measurable.of_eval fun i => Measurable.eval (Measurable.eval measurable_id)
  unfold partitionProduct
  rw [Measure.map_apply hglue (measurableSet_tuples hA r).compl]
  refine measure_mono_null (t := ⋃ D : {D // D ∈ π.parts},
    Function.eval D ⁻¹' {q : Fin D.1.card → R | ∀ i, q i ∈ A}ᶜ) ?_ ?_
  · intro y hy
    simp only [mem_preimage, mem_compl_iff, mem_ofPred_eq, not_forall] at hy
    obtain ⟨i, hi⟩ := hy
    refine mem_iUnion.2 ⟨⟨π.part i, π.part_mem.2 (Finset.mem_univ i)⟩, ?_⟩
    simp only [mem_preimage, mem_compl_iff, mem_ofPred_eq, not_forall]
    exact ⟨_, hi⟩
  · exact measure_iUnion_null fun D => Measure.pi_eval_preimage_null _ (hF _)

lemma toSigned_apply_null {α : Type*} [MeasurableSpace α] {m : Measure α} {B : Set α} (h : m B = 0) :
    toSigned m B = 0 := by
  unfold toSigned
  split_ifs
  · rw [Measure.toSignedMeasure_apply]
    split_ifs <;> simp [Measure.real, h]
  · rfl

lemma cumulant_absolutelyContinuous (F : ∀ n : ℕ, Measure (Fin n → R)) (r : ℕ) :
    (factorialCumulant F r).totalVariation ≪
      ∑ π : Finpartition (Finset.univ : Finset (Fin r)), partitionProduct F π := by
  have key := (SignedMeasure.absolutelyContinuous_ennreal_iff (factorialCumulant F r)
    (∑ π : Finpartition (Finset.univ : Finset (Fin r)), partitionProduct F π).toENNRealVectorMeasure).1 ?_
  · rwa [VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure] at key
  · intro B hB
    by_cases hmeas : MeasurableSet B
    · rw [Measure.toENNRealVectorMeasure_apply_measurable hmeas, Measure.finsetSum_apply,
        Finset.sum_eq_zero_iff] at hB
      unfold factorialCumulant
      rw [FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun π hπ => ?_
      rw [smul_apply, toSigned_apply_null (hB π hπ), smul_zero]
    · exact VectorMeasure.not_measurable _ hmeas

lemma cumulant_ae {F : ∀ n : ℕ, Measure (Fin n → R)} [∀ n, IsFiniteMeasure (F n)] (hA : MeasurableSet A)
    (hF : ∀ n, F n {q | ∀ i, q i ∈ A}ᶜ = 0) (r : ℕ) :
    ∀ᵐ q ∂(factorialCumulant F r).totalVariation, ∀ i, q i ∈ A := by
  refine (cumulant_absolutelyContinuous F r).ae_le ?_
  rw [mem_ae_iff, Measure.finsetSum_apply]
  exact Finset.sum_eq_zero fun π _ => partitionProduct_null hA hF π

end Null

lemma markedCumulant_ae {β T : ℝ} {f₀ : Vec3 → Vec3 → ℝ} {f : ℝ → Vec3 → Vec3 → ℝ}
    (hf : IsRegularBoltzmannFlow β T f₀ f) {ε : ℝ} (hε : 0 < ε) (Φ : Dynamics) (u w : ℝ) {m : ℕ}
    (obs : Fin m → ℝ)
    (hmeas : ∀ (N : ℕ) (i : Fin N), AEMeasurable (fun z => markedRecord ε T Φ u w obs N z i) (ensemblePart ε f₀ N))
    (r : ℕ) :
    ∀ᵐ q ∂(markedCumulant ε T f₀ Φ u w obs r).totalVariation, ∀ i, q i ∈ goodRecords m := by
  have : ∀ n, IsFiniteMeasure (factorialMeasure ε f₀ (markedRecord ε T Φ u w obs) n) := fun n =>
    ⟨(factorialMeasure_univ_le hf hε _ hmeas n).trans_lt ENNReal.one_lt_top⟩
  exact cumulant_ae (measurableSet_goodRecords m)
    (fun n => factorialMeasure_null (measurableSet_goodRecords m) hmeas
      (fun N z i => markedRecord_mem ε T Φ u w obs N z i) n) r

/-! ### The envelope of the records -/

/-- The envelope `C (1 + V)³ (h + B)` as a function of the record. -/
noncomputable def envelope (C h : ℝ) {m : ℕ} (q : (Fin m → Phase) × ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (C * (1 + q.2.1) ^ 3 * (h + q.2.2))

lemma measurable_envelope (C h : ℝ) {m : ℕ} : Measurable (envelope C h (m := m)) := by
  unfold envelope
  fun_prop

/-- One factor of the product of envelopes. The mark is kept when `keep` holds. -/
lemma envelope_factor_le {C T V B h : ℝ} {k : ℕ} (hC : 0 ≤ C) (hV : 0 ≤ V) (hB : B = 0 ∨ B = 1) (hh : 0 ≤ h)
    (hhT : h ≤ T) (hk1 : 1 ≤ k) (hk4 : k ≤ 4) (keep : Prop) [Decidable keep] :
    (C * (1 + V) ^ 3 * (h + B)) ^ k ≤
      ((C + 1) * (T + 1)) ^ k * (if keep then h + B else 1) * (1 + V) ^ 12 := by
  have hB0 : 0 ≤ B := by rcases hB with rfl | rfl <;> norm_num
  have hB1 : B ≤ 1 := by rcases hB with rfl | rfl <;> norm_num
  have speed : ((1 + V) ^ 3) ^ k ≤ (1 + V) ^ 12 := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by linarith) (by omega)
  have mark : (h + B) ^ k ≤ (T + 1) ^ k * (if keep then h + B else 1) := by
    split_ifs
    · obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
      rw [pow_succ]
      have h1 : (h + B) ^ n ≤ (T + 1) ^ (n + 1) :=
        (pow_le_pow_left₀ (by linarith) (by linarith) n).trans
          (pow_le_pow_right₀ (by linarith) (Nat.le_succ n))
      exact mul_le_mul_of_nonneg_right h1 (by linarith)
    · rw [mul_one]
      exact pow_le_pow_left₀ (by linarith) (by linarith) k
  have factor : C ^ k ≤ (C + 1) ^ k := pow_le_pow_left₀ hC (by linarith) k
  have hkeep : 0 ≤ (if keep then h + B else 1) := by split_ifs <;> linarith
  calc (C * (1 + V) ^ 3 * (h + B)) ^ k = C ^ k * (h + B) ^ k * ((1 + V) ^ 3) ^ k := by
        rw [mul_pow, mul_pow]; ring
    _ ≤ (C + 1) ^ k * ((T + 1) ^ k * (if keep then h + B else 1)) * (1 + V) ^ 12 := by
        have hT1 : 0 ≤ T + 1 := by linarith
        gcongr
    _ = _ := by rw [mul_pow]; ring

lemma speedWeight_twelve {r m : ℕ} (q : Fin r → (Fin m → Phase) × ℝ × ℝ) :
    speedWeight 12 q = ∏ j, (1 + (q j).2.1) ^ 12 := by
  unfold speedWeight
  refine Finset.prod_congr rfl fun j _ => ?_
  exact_mod_cast Real.rpow_natCast (1 + (q j).2.1) 12

/-- The product of envelopes on records with values `V ≥ 0` and `B ∈ {0, 1}`. -/
lemma envelope_prod_le {C T h : ℝ} (hC : 0 ≤ C) (hh : 0 ≤ h) (hhT : h ≤ T) {r m : ℕ} (hr : 1 ≤ r)
    {k : Fin r → ℕ} (hk : ∀ i, 1 ≤ k i) (hk4 : ∑ i, k i ≤ 4) {q : Fin r → (Fin m → Phase) × ℝ × ℝ}
    (hq : ∀ i, 0 ≤ (q i).2.1 ∧ ((q i).2.2 = 0 ∨ (q i).2.2 = 1)) :
    ∏ i, (C * (1 + (q i).2.1) ^ 3 * (h + (q i).2.2)) ^ k i ≤
      ((C + 1) * (T + 1)) ^ 4 * h * speedWeight 12 q +
        ((C + 1) * (T + 1)) ^ 4 * ((q ⟨0, hr⟩).2.2 * speedWeight 12 q) := by
  have hmark : ∀ i, 0 ≤ (q i).2.2 := fun i => by rcases (hq i).2 with h | h <;> simp [h]
  have hbase : 1 ≤ (C + 1) * (T + 1) := by nlinarith
  have hki : ∀ i, k i ≤ 4 := fun i =>
    (Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hk4
  have hweight : 0 ≤ speedWeight 12 q := by
    rw [speedWeight_twelve]
    exact Finset.prod_nonneg fun j _ => by have := (hq j).1; positivity
  calc ∏ i, (C * (1 + (q i).2.1) ^ 3 * (h + (q i).2.2)) ^ k i
      ≤ ∏ i, (((C + 1) * (T + 1)) ^ k i * (if i = ⟨0, hr⟩ then h + (q i).2.2 else 1) * (1 + (q i).2.1) ^ 12) := by
        refine Finset.prod_le_prod₀ (fun i _ => ?_) fun i _ =>
          envelope_factor_le hC (hq i).1 (hq i).2 hh hhT (hk i) (hki i) _
        have h1 := (hq i).1
        have h2 := hmark i
        positivity
    _ = ((C + 1) * (T + 1)) ^ (∑ i, k i) * (h + (q ⟨0, hr⟩).2.2) * speedWeight 12 q := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
          Finset.prod_ite_eq' Finset.univ (⟨0, hr⟩ : Fin r) (fun i => h + (q i).2.2), ite_eq_left (Finset.mem_univ _),
          speedWeight_twelve]
    _ ≤ ((C + 1) * (T + 1)) ^ 4 * (h + (q ⟨0, hr⟩).2.2) * speedWeight 12 q := by
        have := hmark ⟨0, hr⟩
        gcongr
    _ = _ := by ring

lemma measurable_speedWeight {r m : ℕ} :
    Measurable fun q : Fin r → (Fin m → Phase) × ℝ × ℝ => ENNReal.ofReal (speedWeight 12 q) := by
  simp only [speedWeight_twelve]
  fun_prop

/-- The integral of the product of envelopes from the two bounds of Lemma 2.2. -/
lemma lintegral_envelope_prod_le {C T h a b : ℝ} (hC : 0 ≤ C) (hh : 0 ≤ h) (hhT : h ≤ T) (ha : 0 ≤ a) (hb : 0 ≤ b)
    {r m : ℕ} (hr : 1 ≤ r) {k : Fin r → ℕ} (hk : ∀ i, 1 ≤ k i) (hk4 : ∑ i, k i ≤ 4)
    {ν : Measure (Fin r → (Fin m → Phase) × ℝ × ℝ)}
    (hν : ∀ᵐ q ∂ν, ∀ i, 0 ≤ (q i).2.1 ∧ ((q i).2.2 = 0 ∨ (q i).2.2 = 1))
    (h1 : ∫⁻ q, ENNReal.ofReal (speedWeight 12 q) ∂ν ≤ ENNReal.ofReal a)
    (h2 : ∫⁻ q, ENNReal.ofReal ((q ⟨0, hr⟩).2.2 * speedWeight 12 q) ∂ν ≤ ENNReal.ofReal b) :
    ∫⁻ q, ∏ i, envelope C h (q i) ^ k i ∂ν ≤ ENNReal.ofReal (((C + 1) * (T + 1)) ^ 4 * (h * a + b)) := by
  have hT : 0 ≤ T := hh.trans hhT
  set K : ℝ := ((C + 1) * (T + 1)) ^ 4 with hK
  have hK0 : 0 ≤ K := by positivity
  calc ∫⁻ q, ∏ i, envelope C h (q i) ^ k i ∂ν
      ≤ ∫⁻ q, (ENNReal.ofReal (K * h) * ENNReal.ofReal (speedWeight 12 q) +
          ENNReal.ofReal K * ENNReal.ofReal ((q ⟨0, hr⟩).2.2 * speedWeight 12 q)) ∂ν := by
        refine lintegral_mono_ae (hν.mono fun q hq => ?_)
        have hfac : ∀ i, 0 ≤ C * (1 + (q i).2.1) ^ 3 * (h + (q i).2.2) := fun i => by
          have h1 := (hq i).1
          rcases (hq i).2 with h2 | h2 <;> rw [h2] <;> positivity
        have hprod : ∏ i, envelope C h (q i) ^ k i =
            ENNReal.ofReal (∏ i, (C * (1 + (q i).2.1) ^ 3 * (h + (q i).2.2)) ^ k i) := by
          rw [ENNReal.ofReal_prod_of_nonneg fun i _ => pow_nonneg (hfac i) _]
          exact Finset.prod_congr rfl fun i _ => (ENNReal.ofReal_pow (hfac i) _).symm
        rw [hprod, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hK0]
        exact (ENNReal.ofReal_le_ofReal (envelope_prod_le hC hh hhT hr hk hk4 hq)).trans ENNReal.ofReal_add_le
    _ = ENNReal.ofReal (K * h) * ∫⁻ q, ENNReal.ofReal (speedWeight 12 q) ∂ν +
          ENNReal.ofReal K * ∫⁻ q, ENNReal.ofReal ((q ⟨0, hr⟩).2.2 * speedWeight 12 q) ∂ν := by
        rw [lintegral_add_left (measurable_speedWeight.const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (K * h) * ENNReal.ofReal a + ENNReal.ofReal K * ENNReal.ofReal b := by gcongr
    _ = ENNReal.ofReal (K * (h * a + b)) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hK0,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-! ### One constant for all orders -/

lemma exists_uniform {P : ℕ → ℝ → ℝ → Prop}
    (hmono : ∀ r C C' e e', C ≤ C' → e' ≤ e → P r C e → P r C' e')
    (h : ∀ r, ∃ C e : ℝ, 0 < e ∧ P r C e) (n : ℕ) :
    ∃ C e : ℝ, 0 ≤ C ∧ 0 < e ∧ ∀ r ≤ n, P r C e := by
  induction n with
  | zero =>
    obtain ⟨C, e, he, hP⟩ := h 0
    refine ⟨max C 0, e, le_max_right _ _, he, fun r hr => ?_⟩
    obtain rfl : r = 0 := by omega
    exact hmono _ _ _ _ _ (le_max_left _ _) le_rfl hP
  | succ n ih =>
    obtain ⟨C, e, hC, he, hP⟩ := ih
    obtain ⟨C', e', he', hP'⟩ := h (n + 1)
    refine ⟨max C C', min e e', hC.trans (le_max_left _ _), lt_min he he', fun r hr => ?_⟩
    rcases Nat.lt_or_ge n r with hlt | hge
    · obtain rfl : r = n + 1 := by omega
      exact hmono _ _ _ _ _ (le_max_right _ _) (min_le_right _ _) hP'
    · exact hmono _ _ _ _ _ (le_max_left _ _) (min_le_left _ _) (hP r hge)

lemma activity_pos {ε : ℝ} (hε : 0 < ε) : 0 < activity ε := by
  unfold activity; positivity

/-- The two bounds of Lemma 2.2 with `d = 12`, `A = 2`, and one constant for the orders `1, ..., 4`. -/
lemma markBounds_uniform {T : ℝ} {f₀ : Vec3 → Vec3 → ℝ} {Γ L : ℕ} (hMB : MarkBounds T f₀ Γ L) (m : ℕ) :
    ∃ C ε₀ : ℝ, 0 ≤ C ∧ 0 < ε₀ ∧ ∀ r ≤ 4, ∀ hr : 1 ≤ r, ∀ ε ∈ Ioc 0 ε₀, ∀ u w : ℝ, 0 ≤ u → u ≤ w → w ≤ T →
      ∀ obs : Fin m → ℝ, (∀ k, obs k ∈ Icc 0 T) →
        ∫⁻ q, ENNReal.ofReal (speedWeight 12 q)
            ∂(markedCumulant ε T f₀ (pastedDynamics ε T Γ L) u w obs r).totalVariation ≤
          ENNReal.ofReal (C * (activity ε ^ (r - 1))⁻¹) ∧
        ∫⁻ q, ENNReal.ofReal ((q ⟨0, hr⟩).2.2 * speedWeight 12 q)
            ∂(markedCumulant ε T f₀ (pastedDynamics ε T Γ L) u w obs r).totalVariation ≤
          ENNReal.ofReal (C * (activity ε ^ (r - 1))⁻¹ * (w - u + ε ^ 2)) := by
  have key := exists_uniform (P := fun r C e => r ≤ 4 → ∀ hr : 1 ≤ r, ∀ ε ∈ Ioc 0 e, ∀ u w : ℝ, 0 ≤ u → u ≤ w →
      w ≤ T → ∀ obs : Fin m → ℝ, (∀ k, obs k ∈ Icc 0 T) →
        ∫⁻ q, ENNReal.ofReal (speedWeight 12 q)
            ∂(markedCumulant ε T f₀ (pastedDynamics ε T Γ L) u w obs r).totalVariation ≤
          ENNReal.ofReal (C * (activity ε ^ (r - 1))⁻¹) ∧
        ∫⁻ q, ENNReal.ofReal ((q ⟨0, hr⟩).2.2 * speedWeight 12 q)
            ∂(markedCumulant ε T f₀ (pastedDynamics ε T Γ L) u w obs r).totalVariation ≤
          ENNReal.ofReal (C * (activity ε ^ (r - 1))⁻¹ * (w - u + ε ^ 2))) ?_ ?_ 4
  · obtain ⟨C, e, hC, he, hP⟩ := key
    exact ⟨C, e, hC, he, fun r hr4 => hP r hr4 hr4⟩
  · intro r C C' e e' hCC hee hP hr4 hr ε hε u w hu huw hw obs hobs
    have hμ := activity_pos hε.1
    have hlen : 0 ≤ w - u + ε ^ 2 := by have := sq_nonneg ε; linarith
    obtain ⟨h1, h2⟩ := hP hr4 hr ε ⟨hε.1, hε.2.trans hee⟩ u w hu huw hw obs hobs
    refine ⟨h1.trans (ENNReal.ofReal_le_ofReal ?_), h2.trans (ENNReal.ofReal_le_ofReal ?_)⟩ <;> gcongr
  · intro r
    by_cases hr : 1 ≤ r ∧ r ≤ 4
    · obtain ⟨C, e, he, hP⟩ := hMB r hr.1 hr.2 12 2 (by norm_num) (by norm_num) m
      refine ⟨C, e, he, fun _ _ ε hε u w hu huw hw obs hobs => ?_⟩
      have := hP ε hε u w hu huw hw obs hobs
      rwa [Real.rpow_two] at this
    · exact ⟨0, 1, one_pos, fun h4 h1 => absurd ⟨h1, h4⟩ hr⟩

end IncrementsAux

end HardSphereFluctuations.Proofs.Kinetic
