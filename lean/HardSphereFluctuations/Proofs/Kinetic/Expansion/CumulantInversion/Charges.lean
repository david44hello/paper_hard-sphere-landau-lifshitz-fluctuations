-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.Marked
public import HardSphereFluctuations.Proofs.Kinetic.Cumulants.Second

@[expose] public section

/-!
# Products of charges

The product of finitely many charges, its integrals of products of functions, and the comparison of two products factor
by factor (`abs_prodCharge_sub_le`). A finite combination of charges on `R^r` that vanishes on the products of bounded
functions of one variable vanishes on all bounded functions (`sum_pair_eq_of_prod`).
-/

namespace HardSphereFluctuations.Proofs.Kinetic.CumulantInversionAux

open scoped BigOperators ENNReal
open MeasureTheory

/-! ### Signs and bounded functions -/

/-- The sign as a real number. -/
def sgn (s : ℤˣ) : ℝ := ((s : ℤ) : ℝ)

theorem abs_sgn (s : ℤˣ) : |sgn s| = 1 := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp [sgn]

theorem sgn_prod {ι : Type} (t : Finset ι) (s : ι → ℤˣ) : sgn (∏ i ∈ t, s i) = ∏ i ∈ t, sgn (s i) := by
  simp [sgn, Units.coe_prod]

instance measurableSingletonClass_sign : MeasurableSingletonClass ℤˣ := by
  refine ⟨fun s => ?_⟩
  have h : ({s} : Set ℤˣ) = (fun t : ℤˣ => (t : ℤ)) ⁻¹' {(s : ℤ)} := by
    ext t
    simp only [Set.mem_singleton_iff, Set.mem_preimage, Units.val_inj]
  rw [h]
  exact (comap_measurable _) (measurableSet_singleton _)

theorem measurable_sgn : Measurable sgn := measurable_of_countable _

theorem measurable_prod_sign {ι : Type} [Fintype ι] {A : ι → Type} [∀ i, MeasurableSpace (A i)] :
    Measurable fun p : ∀ i, A i × ℤˣ => ∏ i, (p i).2 := by
  have h : Measurable fun p : ∀ i, A i × ℤˣ => fun i => (p i).2 :=
    measurable_pi_iff.2 fun i => (measurable_pi_apply i).snd
  exact (measurable_of_countable fun s : ι → ℤˣ => ∏ i, s i).comp h

/-- A measurable function with values in `[-M, M]`. -/
structure IsB {α : Type} [MeasurableSpace α] (M : ℝ) (φ : α → ℝ) : Prop where
  meas : Measurable φ
  le : ∀ x, |φ x| ≤ M

section Pair

variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β] {M : ℝ} {φ : α → ℝ}

theorem IsB.comp {φ : β → ℝ} (hφ : IsB M φ) {f : α → β} (hf : Measurable f) : IsB M fun x => φ (f x) :=
  ⟨hφ.meas.comp hf, fun x => hφ.le (f x)⟩

theorem IsB.integrable (hφ : IsB M φ) (m : Measure α) [IsFiniteMeasure m] : Integrable φ m :=
  Integrable.of_bound hφ.meas.aestronglyMeasurable M (ae_of_all _ hφ.le)

theorem IsB.signed (hφ : IsB M φ) : IsB M fun p : α × ℤˣ => sgn p.2 * φ p.1 :=
  ⟨(measurable_sgn.comp measurable_snd).mul (hφ.meas.comp measurable_fst), fun p => by
    rw [abs_mul, abs_sgn, one_mul]; exact hφ.le p.1⟩

theorem pair_def (ν : Charge α) (φ : α → ℝ) : ν.pair φ = ∫ p, sgn p.2 * φ p.1 ∂ν := rfl

theorem pair_sub (ν : Charge α) [IsFiniteMeasure ν] {M' : ℝ} {ψ : α → ℝ} (hφ : IsB M φ) (hψ : IsB M' ψ) :
    ν.pair (fun x => φ x - ψ x) = ν.pair φ - ν.pair ψ := by
  rw [pair_def, pair_def, pair_def, ← integral_sub (hφ.signed.integrable ν) (hψ.signed.integrable ν)]
  simp only [mul_sub]

theorem pair_const_mul (ν : Charge α) (c : ℝ) (φ : α → ℝ) : ν.pair (fun x => c * φ x) = c * ν.pair φ := by
  rw [pair_def, pair_def, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only
  ring

theorem pair_sum {J : Type} (t : Finset J) (ν : J → Charge α) [∀ j, IsFiniteMeasure (ν j)] (hφ : IsB M φ) :
    Charge.pair (∑ j ∈ t, ν j) φ = ∑ j ∈ t, (ν j).pair φ :=
  integral_finsetSum_measure fun j _ => hφ.signed.integrable (ν j)

/-- The image of a charge under a function. -/
noncomputable def image (f : α → β) (ν : Charge α) : Charge β := ν.map fun p => (f p.1, p.2)

theorem pair_image {f : α → β} (hf : Measurable f) (ν : Charge α) {φ : β → ℝ} (hφ : Measurable φ) :
    (image f ν).pair φ = ν.pair fun x => φ (f x) := by
  rw [pair_def, image, integral_map]
  · rfl
  · exact ((hf.comp measurable_fst).prodMk measurable_snd).aemeasurable
  · exact ((measurable_sgn.comp measurable_snd).mul (hφ.comp measurable_fst)).aestronglyMeasurable

instance image_isFinite (f : α → β) (ν : Charge α) [IsFiniteMeasure ν] : IsFiniteMeasure (image f ν) := by
  unfold image; infer_instance

/-- A positive measure as a charge. -/
noncomputable def plain (m : Measure α) : Charge α := m.map fun x => (x, 1)

instance plain_isFinite (m : Measure α) [IsFiniteMeasure m] : IsFiniteMeasure (plain m) := by
  unfold plain; infer_instance

theorem pair_plain (m : Measure α) (hφ : Measurable φ) : (plain m).pair φ = ∫ x, φ x ∂m := by
  rw [pair_def, plain, integral_map]
  · simp [sgn]
  · exact (measurable_id.prodMk measurable_const).aemeasurable
  · exact ((measurable_sgn.comp measurable_snd).mul (hφ.comp measurable_fst)).aestronglyMeasurable

/-- A bound for functions with values in `[-1, 1]` scales to all bounded functions. -/
theorem abs_le_of_unit {L : (α → ℝ) → ℝ} (hL : ∀ (c : ℝ) (φ : α → ℝ), L (fun x => c * φ x) = c * L φ) {c : ℝ}
    (h : ∀ φ, IsB 1 φ → |L φ| ≤ c) (hM : 0 ≤ M) (hφ : IsB M φ) : |L φ| ≤ c * M := by
  rcases hM.eq_or_lt with rfl | hM
  · have h0 : φ = fun x => 0 * φ x := by
      funext x
      rw [zero_mul]
      exact abs_nonpos_iff.1 (hφ.le x)
    rw [h0, hL]
    simp
  · have h0 : φ = fun x => M * (M⁻¹ * φ x) := by
      funext x
      rw [mul_inv_cancel_left₀ hM.ne']
    have h1 : IsB 1 fun x => M⁻¹ * φ x := by
      refine ⟨hφ.meas.const_mul _, fun x => ?_⟩
      rw [abs_mul, abs_of_pos (inv_pos.2 hM), inv_mul_le_iff₀ hM, mul_one]
      exact hφ.le x
    rw [h0, hL, abs_mul, abs_of_pos hM, mul_comm]
    exact mul_le_mul_of_nonneg_right (h _ h1) hM.le

end Pair

/-! ### Products -/

section Products

variable {ι : Type} [Fintype ι] {A : ι → Type} [∀ i, MeasurableSpace (A i)]

/-- The product of finitely many charges. -/
noncomputable def prodCharge (ν : ∀ i, Charge (A i)) : Charge (∀ i, A i) :=
  (Measure.pi ν).map fun p => (fun i => (p i).1, ∏ i, (p i).2)

theorem measurable_prodCharge_map :
    Measurable fun p : ∀ i, A i × ℤˣ => ((fun i => (p i).1, ∏ i, (p i).2) : (∀ i, A i) × ℤˣ) :=
  (measurable_pi_iff.2 fun i => (measurable_pi_apply i).fst).prodMk measurable_prod_sign

instance prodCharge_isFinite (ν : ∀ i, Charge (A i)) [∀ i, IsFiniteMeasure (ν i)] : IsFiniteMeasure (prodCharge ν) := by
  unfold prodCharge; infer_instance

theorem pair_prodCharge (ν : ∀ i, Charge (A i)) {φ : (∀ i, A i) → ℝ} (hφ : Measurable φ) :
    (prodCharge ν).pair φ = ∫ p, (∏ i, sgn (p i).2) * φ (fun i => (p i).1) ∂(Measure.pi ν) := by
  rw [pair_def, prodCharge, integral_map measurable_prodCharge_map.aemeasurable]
  · simp only [sgn_prod]
  · exact ((measurable_sgn.comp measurable_snd).mul (hφ.comp measurable_fst)).aestronglyMeasurable

/-- The product of charges against a product of functions. -/
theorem pair_prodCharge_prod (ν : ∀ i, Charge (A i)) [∀ i, IsFiniteMeasure (ν i)] {u : ∀ i, A i → ℝ}
    (hu : ∀ i, Measurable (u i)) : (prodCharge ν).pair (fun x => ∏ i, u i (x i)) = ∏ i, (ν i).pair (u i) := by
  have hm : Measurable fun x : ∀ i, A i => ∏ i, u i (x i) :=
    Finset.measurable_prod _ fun i _ => (hu i).comp (measurable_pi_apply i)
  rw [pair_prodCharge ν hm]
  simp only [← Finset.prod_mul_distrib]
  exact integral_fintype_prod_eq_prod fun i (p : A i × ℤˣ) => sgn p.2 * u i p.1

theorem pair_prodCharge_plain (m : ∀ i, Measure (A i)) [∀ i, IsFiniteMeasure (m i)] {φ : (∀ i, A i) → ℝ}
    (hφ : Measurable φ) : (prodCharge fun i => plain (m i)).pair φ = ∫ x, φ x ∂(Measure.pi m) := by
  have hm : ∀ i, Measurable fun x : A i => ((x, 1) : A i × ℤˣ) := fun i => measurable_id.prodMk measurable_const
  rw [pair_prodCharge _ hφ]
  unfold plain
  rw [← Measure.pi_map_pi fun i => (hm i).aemeasurable, integral_map]
  · simp [sgn]
  · exact (measurable_pi_iff.2 fun i => (hm i).comp (measurable_pi_apply i)).aemeasurable
  · refine Measurable.aestronglyMeasurable (Measurable.mul ?_ ?_)
    · exact Finset.measurable_prod _ fun i _ => measurable_sgn.comp (measurable_pi_apply i).snd
    · exact hφ.comp (measurable_pi_iff.2 fun i => (measurable_pi_apply i).fst)

/-- Renaming of the factors. -/
theorem pair_prodCharge_congr {n : ℕ} (e : Fin n ≃ ι) (ν : ∀ i, Charge (A i)) [∀ i, IsFiniteMeasure (ν i)]
    {φ : (∀ i, A i) → ℝ} (hφ : Measurable φ) :
    (prodCharge ν).pair φ = (prodCharge fun k => ν (e k)).pair fun x => φ (MeasurableEquiv.piCongrLeft A e x) := by
  have hφ' : Measurable fun x => φ (MeasurableEquiv.piCongrLeft A e x) := hφ.comp (MeasurableEquiv.measurable _)
  rw [pair_prodCharge ν hφ, pair_prodCharge _ hφ',
    ← (measurePreserving_piCongrLeft (α := fun i => A i × ℤˣ) ν e).integral_comp']
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  have h1 : ∀ k, MeasurableEquiv.piCongrLeft (fun i => A i × ℤˣ) e p (e k) = p k := fun k =>
    Equiv.piCongrLeft_apply_apply (fun i => A i × ℤˣ) e p k
  have h2 : (fun i => (MeasurableEquiv.piCongrLeft (fun i => A i × ℤˣ) e p i).1) =
      MeasurableEquiv.piCongrLeft A e fun k => (p k).1 := by
    funext i
    obtain ⟨k, rfl⟩ := e.surjective i
    rw [h1]
    exact (Equiv.piCongrLeft_apply_apply A e (fun k => (p k).1) k).symm
  simp only
  rw [h2, ← e.prod_comp]
  simp only [h1]

end Products

/-! ### Comparison of products -/

section Compare

variable {n : ℕ} {A : Fin (n + 1) → Type} [∀ i, MeasurableSpace (A i)]

theorem measurable_cons : Measurable fun z : A 0 × (∀ i : Fin n, A i.succ) => (Fin.cons z.1 z.2 : ∀ i, A i) := by
  refine measurable_pi_iff.2 fun i => ?_
  refine Fin.cases ?_ (fun k => ?_) i
  · simpa only [Fin.cons_zero] using measurable_fst
  · simp only [Fin.cons_succ]
    exact (measurable_pi_apply k).comp measurable_snd

theorem measurable_cons_right (a : A 0) : Measurable fun x : ∀ i : Fin n, A i.succ => (Fin.cons a x : ∀ i, A i) :=
  measurable_cons.comp (measurable_const.prodMk measurable_id)

/-- A product measure from its first factor and the product of the others. -/
theorem measurePreserving_cons (m : ∀ i, Measure (A i)) [∀ i, SigmaFinite (m i)] :
    MeasurePreserving (fun z : A 0 × (∀ i : Fin n, A i.succ) => (Fin.cons z.1 z.2 : ∀ i, A i))
      ((m 0).prod (Measure.pi fun k : Fin n => m k.succ)) (Measure.pi m) := by
  refine ⟨measurable_cons, (Measure.pi_eq fun s hs => ?_).symm⟩
  have h : (fun z : A 0 × (∀ i : Fin n, A i.succ) => (Fin.cons z.1 z.2 : ∀ i, A i)) ⁻¹' (Set.univ.pi s) =
      s 0 ×ˢ (Set.univ.pi fun k : Fin n => s k.succ) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod, Fin.forall_fin_succ, Fin.cons_zero,
      Fin.cons_succ]
  rw [Measure.map_apply measurable_cons (MeasurableSet.univ_pi hs), h, Measure.prod_prod, Measure.pi_pi, Fin.prod_univ_succ]

/-- The integral over all factors but the first. -/
noncomputable def tailPair (ν : ∀ i, Charge (A i)) (φ : (∀ i, A i) → ℝ) (a : A 0) : ℝ :=
  (prodCharge fun k : Fin n => ν k.succ).pair fun x => φ (Fin.cons a x)

theorem measurable_tailPair (ν : ∀ i, Charge (A i)) [∀ i, IsFiniteMeasure (ν i)] {φ : (∀ i, A i) → ℝ}
    (hφ : Measurable φ) : Measurable (tailPair ν φ) := by
  have h : Measurable fun z : A 0 × ((∀ i : Fin n, A i.succ) × ℤˣ) => sgn z.2.2 * φ (Fin.cons z.1 z.2.1) :=
    (measurable_sgn.comp measurable_snd.snd).mul
      (hφ.comp (measurable_cons.comp (measurable_fst.prodMk measurable_snd.fst)))
  exact (h.stronglyMeasurable.integral_prod_right' (ν := prodCharge fun k : Fin n => ν k.succ)).measurable

/-- Fubini for the first factor. -/
theorem pair_prodCharge_succ (ν : ∀ i, Charge (A i)) [∀ i, IsFiniteMeasure (ν i)] {M : ℝ} {φ : (∀ i, A i) → ℝ}
    (hφ : IsB M φ) : (prodCharge ν).pair φ = (ν 0).pair (tailPair ν φ) := by
  have hG : IsB M fun p : ∀ i, A i × ℤˣ => (∏ i, sgn (p i).2) * φ fun i => (p i).1 := by
    refine ⟨Measurable.mul ?_ ?_, fun p => ?_⟩
    · exact Finset.measurable_prod _ fun i _ => measurable_sgn.comp (measurable_pi_apply i).snd
    · exact hφ.meas.comp (measurable_pi_iff.2 fun i => (measurable_pi_apply i).fst)
    · rw [abs_mul, Finset.abs_prod]
      simp only [abs_sgn, Finset.prod_const_one, one_mul]
      exact hφ.le _
  have hmp := measurePreserving_cons (A := fun i => A i × ℤˣ) ν
  rw [pair_prodCharge ν hφ.meas, ← hmp.map_eq,
    integral_map hmp.measurable.aemeasurable (hmp.map_eq ▸ hG.meas.aestronglyMeasurable),
    integral_prod _ ((hG.comp hmp.measurable).integrable _), pair_def]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  have hφ' : Measurable fun x : ∀ i : Fin n, A i.succ => φ (Fin.cons a.1 x) := hφ.meas.comp (measurable_cons_right a.1)
  simp only [tailPair]
  rw [pair_prodCharge _ hφ', ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have h2 : (fun i => ((Fin.cons a x : ∀ i, A i × ℤˣ) i).1) = (Fin.cons a.1 fun k => (x k).1 : ∀ i, A i) := by
    funext i
    refine Fin.cases ?_ (fun k => ?_) i
    · simp only [Fin.cons_zero]
    · simp only [Fin.cons_succ]
  simp only
  rw [h2, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  ring

end Compare

/-- The comparison of two products with factors `1, ..., n`. -/
theorem prodCharge_fin_bounds {c δ : ℝ} (hc : 1 ≤ c) (hδ : 0 ≤ δ) (n : ℕ) :
    ∀ (A : Fin n → Type) [∀ i, MeasurableSpace (A i)]
    (μ ν : ∀ i, Charge (A i)) [∀ i, IsFiniteMeasure (μ i)] [∀ i, IsFiniteMeasure (ν i)],
    (∀ i φ, IsB 1 φ → |(μ i).pair φ| ≤ c) → (∀ i φ, IsB 1 φ → |(ν i).pair φ| ≤ c) →
    (∀ i φ, IsB 1 φ → |(μ i).pair φ - (ν i).pair φ| ≤ δ) → ∀ φ : (∀ i, A i) → ℝ, IsB 1 φ →
      |(prodCharge ν).pair φ| ≤ c ^ n ∧ |(prodCharge μ).pair φ - (prodCharge ν).pair φ| ≤ n * c ^ n * δ := by
  induction n with
  | zero =>
    intro A _ μ ν _ _ _ _ _ φ hφ
    have h : ∀ ν : ∀ i, Charge (A i), (prodCharge ν).pair φ = φ fun i => i.elim0 := fun ν => by
      rw [pair_prodCharge ν hφ.meas, Measure.pi_of_empty ν fun i => i.elim0, integral_dirac]
      simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
      congr 1
      funext i
      exact i.elim0
    rw [h, h]
    simpa using hφ.le _
  | succ n ih =>
    intro A _ μ ν _ _ hμ hν hd φ hφ
    have hc0 : 0 ≤ c := zero_le_one.trans hc
    have hcn : 0 ≤ c ^ n := pow_nonneg hc0 n
    have hcons : ∀ a, IsB 1 fun x : ∀ i : Fin n, A i.succ => φ (Fin.cons a x) := fun a =>
      hφ.comp (measurable_cons_right a)
    have key := ih (fun k => A k.succ) (fun k => μ k.succ) (fun k => ν k.succ) (fun k => hμ k.succ) (fun k => hν k.succ)
      fun k => hd k.succ
    have hTν : IsB (c ^ n) (tailPair ν φ) := ⟨measurable_tailPair ν hφ.meas, fun a => (key _ (hcons a)).1⟩
    have hTμ : IsB (c ^ n) (tailPair μ φ) := ⟨measurable_tailPair μ hφ.meas, fun a =>
      (ih (fun k => A k.succ) (fun k => ν k.succ) (fun k => μ k.succ) (fun k => hν k.succ) (fun k => hμ k.succ)
        (fun k φ hφ => by rw [abs_sub_comm]; exact hd k.succ φ hφ) _ (hcons a)).1⟩
    have hTd : IsB (n * c ^ n * δ) fun a => tailPair μ φ a - tailPair ν φ a :=
      ⟨hTμ.meas.sub hTν.meas, fun a => (key _ (hcons a)).2⟩
    rw [pair_prodCharge_succ μ hφ, pair_prodCharge_succ ν hφ]
    refine ⟨?_, ?_⟩
    · rw [pow_succ']
      exact abs_le_of_unit (L := (ν 0).pair) (pair_const_mul _) (hν 0) hcn hTν
    · have h1 : |(μ 0).pair fun a => tailPair μ φ a - tailPair ν φ a| ≤ c * (n * c ^ n * δ) :=
        abs_le_of_unit (L := (μ 0).pair) (pair_const_mul _) (hμ 0) (by positivity) hTd
      have h2 : |(μ 0).pair (tailPair ν φ) - (ν 0).pair (tailPair ν φ)| ≤ δ * c ^ n :=
        abs_le_of_unit (L := fun ψ => (μ 0).pair ψ - (ν 0).pair ψ)
          (fun c ψ => by rw [pair_const_mul, pair_const_mul]; ring) (hd 0) hcn hTν
      rw [pair_sub (μ 0) hTμ hTν] at h1
      calc |(μ 0).pair (tailPair μ φ) - (ν 0).pair (tailPair ν φ)|
          = |((μ 0).pair (tailPair μ φ) - (μ 0).pair (tailPair ν φ)) +
              ((μ 0).pair (tailPair ν φ) - (ν 0).pair (tailPair ν φ))| := by congr 1; ring
        _ ≤ c * (n * c ^ n * δ) + δ * c ^ n := (abs_add_le _ _).trans (add_le_add h1 h2)
        _ ≤ c * (n * c ^ n * δ) + δ * c ^ (n + 1) := by
            gcongr
            exact Nat.le_succ n
        _ = ((n + 1 : ℕ) : ℝ) * c ^ (n + 1) * δ := by push_cast; ring

/-- **The comparison of two products of charges.** -/
theorem abs_prodCharge_sub_le {ι : Type} [Fintype ι] {A : ι → Type} [∀ i, MeasurableSpace (A i)] {c δ : ℝ} (hc : 1 ≤ c)
    (hδ : 0 ≤ δ) (μ ν : ∀ i, Charge (A i)) [∀ i, IsFiniteMeasure (μ i)] [∀ i, IsFiniteMeasure (ν i)]
    (hμ : ∀ i φ, IsB 1 φ → |(μ i).pair φ| ≤ c) (hν : ∀ i φ, IsB 1 φ → |(ν i).pair φ| ≤ c)
    (hd : ∀ i φ, IsB 1 φ → |(μ i).pair φ - (ν i).pair φ| ≤ δ) {φ : (∀ i, A i) → ℝ} (hφ : IsB 1 φ) :
    |(prodCharge μ).pair φ - (prodCharge ν).pair φ| ≤ Fintype.card ι * c ^ Fintype.card ι * δ := by
  let e := (Fintype.equivFin ι).symm
  rw [pair_prodCharge_congr e μ hφ.meas, pair_prodCharge_congr e ν hφ.meas]
  exact (prodCharge_fin_bounds hc hδ _ (fun k => A (e k)) (fun k => μ (e k)) (fun k => ν (e k)) (fun k => hμ (e k))
    (fun k => hν (e k)) (fun k => hd (e k)) _ (hφ.comp (MeasurableEquiv.measurable _))).2

/-! ### Products of functions of one variable determine a charge -/

section Extension

variable {R : Type} [MeasurableSpace R] {r : ℕ}

theorem sum_integral_eq_zero {K : Type} [Fintype K] (b : K → ℝ) (m : K → Measure (Fin r → R)) [∀ k, IsFiniteMeasure (m k)]
    (h : ∀ u : Fin r → R → ℝ, (∀ i, CumulantsAux.IsBM (u i)) → ∑ k, b k * ∫ q, ∏ i, u i (q i) ∂(m k) = 0) {M : ℝ}
    {φ : (Fin r → R) → ℝ} (hφ : IsB M φ) : ∑ k, b k * ∫ q, φ q ∂(m k) = 0 := by
  let N : (K → ℝ) → Measure (Fin r → R) := fun w => ∑ k, ENNReal.ofReal (w k) • m k
  have hfin : ∀ w, IsFiniteMeasure (N w) := fun w => by
    refine ⟨?_⟩
    simp only [N, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.sum_lt_top.2 fun k _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  have hint : ∀ w (ψ : (Fin r → R) → ℝ), (∀ k, Integrable ψ (m k)) →
      ∫ q, ψ q ∂(N w) = ∑ k, max (w k) 0 * ∫ q, ψ q ∂(m k) :=
    fun w ψ hψ => by
      simp only [N]
      rw [integral_finsetSum_measure fun k _ => (hψ k).smul_measure ENNReal.ofReal_ne_top]
      simp only [integral_smul_measure, ENNReal.toReal_ofReal', smul_eq_mul]
  have hdiff : ∀ ψ : (Fin r → R) → ℝ, (∀ k, Integrable ψ (m k)) →
      ∑ k, b k * ∫ q, ψ q ∂(m k) = ∫ q, ψ q ∂(N b) - ∫ q, ψ q ∂(N fun k => -b k) := fun ψ hψ => by
    rw [hint _ _ hψ, hint _ _ hψ, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← sub_mul]
    congr 1
    rcases le_total 0 (b k) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have := hfin b
  have := hfin fun k => -b k
  have heq : N b = N fun k => -b k := by
    refine CumulantsAux.measure_eq_of_prodInt _ _ fun u hu => ?_
    have h1 := h u hu
    rw [hdiff _ fun k => CumulantsAux.integrable_prod hu (m k)] at h1
    exact sub_eq_zero.1 h1
  rw [hdiff _ fun k => hφ.integrable (m k), ← heq, sub_self]

/-- The part of a charge with the sign `s`. -/
noncomputable def signPart {α : Type} [MeasurableSpace α] (ν : Charge α) (s : ℤˣ) : Measure α :=
  (ν.restrict (Prod.snd ⁻¹' {s})).map Prod.fst

instance signPart_isFinite {α : Type} [MeasurableSpace α] (ν : Charge α) [IsFiniteMeasure ν] (s : ℤˣ) :
    IsFiniteMeasure (signPart ν s) := by
  unfold signPart; infer_instance

theorem pair_eq_signPart {α : Type} [MeasurableSpace α] (ν : Charge α) [IsFiniteMeasure ν] {M : ℝ} {φ : α → ℝ} (hφ : IsB M φ) :
    ν.pair φ = ∫ x, φ x ∂(signPart ν 1) - ∫ x, φ x ∂(signPart ν (-1)) := by
  have hS : ∀ s : ℤˣ, MeasurableSet (Prod.snd ⁻¹' {s} : Set (α × ℤˣ)) := fun s =>
    measurable_snd (measurableSet_singleton s)
  have hc : (Prod.snd ⁻¹' {1} : Set (α × ℤˣ))ᶜ = Prod.snd ⁻¹' {-1} := by
    ext p
    simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_singleton_iff]
    rcases Int.units_eq_one_or p.2 with h | h <;> rw [h] <;> decide
  have hpart : ∀ s : ℤˣ, ∫ p in Prod.snd ⁻¹' {s}, sgn p.2 * φ p.1 ∂ν =
      sgn s * ∫ x, φ x ∂(signPart ν s) := fun s => by
    rw [signPart, integral_map measurable_fst.aemeasurable hφ.meas.aestronglyMeasurable, ← integral_const_mul]
    refine setIntegral_congr_fun (hS s) fun p hp => ?_
    have hp' : p.2 = s := hp
    simp only [hp']
  rw [pair_def, ← integral_add_compl (hS 1) (hφ.signed.integrable ν), hc, hpart, hpart]
  simp [sgn, sub_eq_add_neg]

/-- A finite combination of charges is determined by the products of functions of one variable. -/
theorem sum_pair_eq_of_prod {J : Type} [Fintype J] (b : J → ℝ) (ν : J → Charge (Fin r → R)) [∀ j, IsFiniteMeasure (ν j)]
    (ν₀ : Charge (Fin r → R)) [IsFiniteMeasure ν₀]
    (h : ∀ u : Fin r → R → ℝ, (∀ i, CumulantsAux.IsBM (u i)) →
      ∑ j, b j * (ν j).pair (fun q => ∏ i, u i (q i)) = ν₀.pair fun q => ∏ i, u i (q i)) {M : ℝ}
    {φ : (Fin r → R) → ℝ} (hφ : IsB M φ) : ∑ j, b j * (ν j).pair φ = ν₀.pair φ := by
  let c : Option J → ℝ := fun o => o.elim (-1) b
  let ξ : Option J → Charge (Fin r → R) := fun o => o.elim ν₀ ν
  have hξ : ∀ o, IsFiniteMeasure (ξ o) := by
    rintro (_ | j)
    · exact inferInstanceAs (IsFiniteMeasure ν₀)
    · exact inferInstanceAs (IsFiniteMeasure (ν j))
  let w : Option J ⊕ Option J → ℝ := Sum.elim c fun o => -c o
  let m : Option J ⊕ Option J → Measure (Fin r → R) :=
    Sum.elim (fun o => signPart (ξ o) 1) fun o => signPart (ξ o) (-1)
  have hm : ∀ k, IsFiniteMeasure (m k) := by
    rintro (o | o)
    · exact inferInstanceAs (IsFiniteMeasure (signPart (ξ o) 1))
    · exact inferInstanceAs (IsFiniteMeasure (signPart (ξ o) (-1)))
  have key : ∀ {M : ℝ} {ψ : (Fin r → R) → ℝ}, IsB M ψ →
      ∑ k, w k * ∫ q, ψ q ∂(m k) = ∑ j, b j * (ν j).pair ψ - ν₀.pair ψ := fun {M ψ} hψ => by
    rw [Fintype.sum_sum_type]
    simp only [w, m, Sum.elim_inl, Sum.elim_inr]
    rw [← Finset.sum_add_distrib]
    have h1 : ∀ o, c o * ∫ q, ψ q ∂(signPart (ξ o) 1) + -c o * ∫ q, ψ q ∂(signPart (ξ o) (-1)) =
        c o * (ξ o).pair ψ := fun o => by
      rw [pair_eq_signPart (ξ o) hψ]; ring
    simp only [h1, Fintype.sum_option]
    simp only [c, ξ, Option.elim]
    ring
  have h0 := sum_integral_eq_zero w m (fun u hu => by
    obtain ⟨M, hM⟩ := CumulantsAux.exists_bound_prod hu
    rw [key ⟨CumulantsAux.measurable_prod hu, hM⟩, h u hu, sub_self]) hφ
  rw [key hφ] at h0
  exact sub_eq_zero.1 h0

end Extension

end HardSphereFluctuations.Proofs.Kinetic.CumulantInversionAux
