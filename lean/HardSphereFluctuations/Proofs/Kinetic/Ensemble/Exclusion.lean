-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Setting

@[expose] public section

/-!
# Exclusion integrals

For a density `g ≥ 0` on phase space let `G_n = ∫_{no overlap} ∏_{i < n} g(z_i) dz` and
`𝒵(g) = ∑_n m^n / n! G_n`. Dropping the exclusion for the particles of a set `A` gives
`∫_{no overlap} ∏_{A} h ∏_{Aᶜ} g ≤ (∫ h)^{|A|} G_{n - |A|}`. The expansion of `∏ (h + g)` over the sets `A` then gives
`𝒵(h + g) ≤ e^{m ∫ h} 𝒵(g)`.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.EnsembleAux

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

/-! ### Configurations without overlap -/

/-- The configurations without overlap, for any index set. -/
def freeSet (ε : ℝ) (ι : Type*) : Set (ι → Phase) :=
  {z | ∀ i j : ι, i ≠ j → ε < norm3 (sub3 (z i).1 (z j).1)}

lemma continuous_norm3 : Continuous norm3 := Real.continuous_sqrt.comp continuous_normSq3

lemma norm3_nonneg (v : Vec3) : 0 ≤ norm3 v := Real.sqrt_nonneg _

lemma norm3_sq (v : Vec3) : norm3 v ^ 2 = normSq3 v := Real.sq_sqrt (normSq3_nonneg' v)

lemma measurableSet_freeSet (ε : ℝ) (ι : Type*) [Finite ι] : MeasurableSet (freeSet ε ι) := by
  have hset : freeSet ε ι = ⋂ i : ι, ⋂ j : ι, {z : ι → Phase | i ≠ j → ε < norm3 (sub3 (z i).1 (z j).1)} := by
    ext z; simp [freeSet]
  rw [hset]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
  by_cases hij : i = j
  · simp [hij]
  · have hc : Continuous fun z : ι → Phase => norm3 (sub3 (z i).1 (z j).1) := by
      refine continuous_norm3.comp ?_
      unfold sub3
      fun_prop
    simpa [hij] using (isOpen_lt continuous_const hc).measurableSet

/-- `G_ι = ∫_{no overlap} ∏_i g(z_i) dz`. -/
noncomputable def freeInt (ε : ℝ) (g : Phase → ℝ≥0∞) (ι : Type*) [Fintype ι] : ℝ≥0∞ :=
  ∫⁻ z : ι → Phase in freeSet ε ι, ∏ i, g (z i)

lemma measurable_prod_comp {X ι : Type*} [MeasurableSpace X] {g : X → ℝ≥0∞} (hg : Measurable g)
    (s : Finset ι) : Measurable fun z : ι → X => ∏ i ∈ s, g (z i) :=
  Finset.measurable_fun_prod s fun i _ => hg.comp (measurable_pi_apply i)

/-- `G_ι` depends only on the number of particles. -/
lemma freeInt_congr (ε : ℝ) {g : Phase → ℝ≥0∞} (hg : Measurable g) {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : ι' ≃ ι) : freeInt ε g ι = freeInt ε g ι' := by
  have hmp := volume_measurePreserving_piCongrLeft (fun _ : ι => Phase) e
  unfold freeInt
  rw [← lintegral_indicator (measurableSet_freeSet ε ι), ← lintegral_indicator (measurableSet_freeSet ε ι'),
    ← hmp.lintegral_comp ((measurable_prod_comp hg _).indicator (measurableSet_freeSet ε ι))]
  refine lintegral_congr fun w => ?_
  have happ : ∀ i', MeasurableEquiv.piCongrLeft (fun _ : ι => Phase) e w (e i') = w i' := fun i' => by
    rw [MeasurableEquiv.coe_piCongrLeft]
    exact Equiv.piCongrLeft_apply_apply (fun _ : ι => Phase) e w i'
  have hmem : MeasurableEquiv.piCongrLeft (fun _ : ι => Phase) e w ∈ freeSet ε ι ↔ w ∈ freeSet ε ι' := by
    simp only [freeSet, mem_ofPred_eq]
    rw [← e.forall_congr_right]
    refine forall_congr' fun i => ?_
    rw [← e.forall_congr_right]
    refine forall_congr' fun j => ?_
    rw [happ, happ, e.injective.ne_iff]
  have hprod : ∏ i, g (MeasurableEquiv.piCongrLeft (fun _ : ι => Phase) e w i) = ∏ i', g (w i') := by
    rw [← e.prod_comp]
    exact Finset.prod_congr rfl fun i' _ => by rw [happ]
  by_cases hw : w ∈ freeSet ε ι'
  · rw [indicator_of_mem hw, indicator_of_mem (hmem.2 hw), hprod]
  · rw [indicator_of_notMem hw, indicator_of_notMem fun h => hw (hmem.1 h)]

/-! ### Integrals of products -/

lemma lintegral_fin_prod {X : Type*} [MeasureSpace X] [SigmaFinite (volume : Measure X)] {h : X → ℝ≥0∞}
    (hh : Measurable h) (n : ℕ) : ∫⁻ z : Fin n → X, ∏ i, h (z i) = (∫⁻ x, h x) ^ n := by
  induction n with
  | zero => simp [volume_pi]
  | succ n ih =>
    have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => X) 0
    have hF : Measurable fun p : X × (Fin n → X) => h p.1 * ∏ i, h (p.2 i) :=
      (hh.comp measurable_fst).mul ((measurable_prod_comp hh _).comp measurable_snd)
    have hstep : ∫⁻ z : Fin (n + 1) → X, ∏ i, h (z i) =
        ∫⁻ p : X × (Fin n → X), h p.1 * ∏ i, h (p.2 i) := by
      rw [← hmp.lintegral_comp hF]
      refine lintegral_congr fun z => ?_
      rw [Fin.prod_univ_succ]
      rfl
    rw [hstep, Measure.volume_eq_prod,
      lintegral_prod_mul hh.aemeasurable (measurable_prod_comp hh _).aemeasurable, ih, pow_succ']

lemma lintegral_pi_prod {X ι : Type*} [MeasureSpace X] [SigmaFinite (volume : Measure X)] [Fintype ι]
    {h : X → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ z : ι → X, ∏ i, h (z i) = (∫⁻ x, h x) ^ Fintype.card ι := by
  have e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hmp := volume_measurePreserving_piCongrLeft (fun _ : ι => X) e
  rw [← lintegral_fin_prod hh, ← hmp.lintegral_comp (measurable_prod_comp hh _)]
  refine lintegral_congr fun w => ?_
  rw [← e.prod_comp]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [MeasurableEquiv.coe_piCongrLeft]
  exact congrArg h (Equiv.piCongrLeft_apply_apply (fun _ : ι => X) e w i)

/-- Drop the exclusion for the particles in `A`. -/
lemma lintegral_split_le (ε : ℝ) {g h : Phase → ℝ≥0∞} (hg : Measurable g) (hh : Measurable h) {ι : Type*}
    [Fintype ι] [DecidableEq ι] (A : Finset ι) :
    ∫⁻ z : ι → Phase in freeSet ε ι, (∏ i ∈ A, h (z i)) * ∏ i ∈ Aᶜ, g (z i) ≤
      (∫⁻ x, h x) ^ A.card * freeInt ε g (Fin (Fintype.card ι - A.card)) := by
  have hmp := volume_preserving_piEquivPiSubtypeProd (fun _ : ι => Phase) (· ∈ A)
  set G : ({i // i ∉ A} → Phase) → ℝ≥0∞ :=
    (freeSet ε {i // i ∉ A}).indicator fun b => ∏ i, g (b i) with hG
  have hGm : Measurable G := (measurable_prod_comp hg _).indicator (measurableSet_freeSet ε _)
  have hHm : Measurable fun a : {i // i ∈ A} → Phase => ∏ i, h (a i) := measurable_prod_comp hh _
  have hF : Measurable fun p : ({i // i ∈ A} → Phase) × ({i // i ∉ A} → Phase) => (∏ i, h (p.1 i)) * G p.2 :=
    (hHm.comp measurable_fst).mul (hGm.comp measurable_snd)
  have hcard : Fintype.card {i // i ∉ A} = Fintype.card ι - A.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  calc ∫⁻ z : ι → Phase in freeSet ε ι, (∏ i ∈ A, h (z i)) * ∏ i ∈ Aᶜ, g (z i)
      ≤ ∫⁻ z : ι → Phase, (fun p : ({i // i ∈ A} → Phase) × ({i // i ∉ A} → Phase) =>
          (∏ i, h (p.1 i)) * G p.2) (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => Phase) (· ∈ A) z) := by
        rw [← lintegral_indicator (measurableSet_freeSet ε ι)]
        refine lintegral_mono fun z => ?_
        by_cases hz : z ∈ freeSet ε ι
        · have hz' : (fun i : {i // i ∉ A} => z i) ∈ freeSet ε {i // i ∉ A} := fun i j hij =>
            hz i j fun h => hij (Subtype.ext h)
          rw [indicator_of_mem hz]
          refine le_of_eq ?_
          change _ = (∏ i : {i // i ∈ A}, h (z i)) * G fun i : {i // i ∉ A} => z i
          rw [hG, indicator_of_mem hz', Finset.prod_coe_sort A fun i => h (z i),
            Finset.prod_subtype Aᶜ (p := fun i => i ∉ A) (by simp) fun i => g (z i)]
        · rw [indicator_of_notMem hz]
          exact bot_le
    _ = (∫⁻ a : {i // i ∈ A} → Phase, ∏ i, h (a i)) * ∫⁻ b, G b := by
        rw [hmp.lintegral_comp hF, Measure.volume_eq_prod,
          lintegral_prod_mul hHm.aemeasurable hGm.aemeasurable]
        congr!
    _ = (∫⁻ x, h x) ^ A.card * freeInt ε g (Fin (Fintype.card ι - A.card)) := by
        rw [lintegral_pi_prod hh, Fintype.card_coe, hG, lintegral_indicator (measurableSet_freeSet ε _),
          freeInt_congr ε hg (Fintype.equivFinOfCardEq hcard)]
        rfl

/-- `G_{r+n} ≤ (∫ g)^r G_n`. -/
lemma freeInt_add_le (ε : ℝ) {g : Phase → ℝ≥0∞} (hg : Measurable g) (r n : ℕ) :
    freeInt ε g (Fin (r + n)) ≤ (∫⁻ x, g x) ^ r * freeInt ε g (Fin n) := by
  obtain ⟨A, -, hA⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin (r + n)))) (n := r) (by simp)
  have h := lintegral_split_le ε hg hg A
  rw [hA, Fintype.card_fin, Nat.add_sub_cancel_left] at h
  refine le_trans (le_of_eq ?_) h
  unfold freeInt
  exact lintegral_congr fun z => (Finset.prod_mul_prod_compl A fun i => g (z i)).symm

/-! ### The generating function -/

/-- The coefficient `m^n / n!`. -/
noncomputable def coeff (m : ℝ) (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal (m ^ n / n.factorial)

lemma coeff_ne_top (m : ℝ) (n : ℕ) : coeff m n ≠ ∞ := ENNReal.ofReal_ne_top

lemma coeff_mul_choose {m : ℝ} (hm : 0 ≤ m) (k n : ℕ) :
    coeff m (k + n) * ((k + n).choose k : ℝ≥0∞) = coeff m k * coeff m n := by
  unfold coeff
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have h : (((k + n).choose k : ℕ) : ℝ) * k.factorial * n.factorial = (k + n).factorial := by
    rw [Nat.choose_symm_add]
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial k n
  have h1 : (k.factorial : ℝ) ≠ 0 := by positivity
  have h2 : (n.factorial : ℝ) ≠ 0 := by positivity
  have h3 : ((k + n).factorial : ℝ) ≠ 0 := by positivity
  field_simp
  rw [← h]
  ring

/-- `𝒵(g) = ∑_n m^n / n! G_n`. -/
noncomputable def gibbsSum (ε m : ℝ) (g : Phase → ℝ≥0∞) : ℝ≥0∞ := ∑' n : ℕ, coeff m n * freeInt ε g (Fin n)

lemma tsum_antidiagonal (F : ℕ × ℕ → ℝ≥0∞) :
    ∑' n : ℕ, ∑ p ∈ Finset.antidiagonal n, F p = ∑' k : ℕ, ∑' n : ℕ, F (k, n) := by
  rw [← ENNReal.tsum_prod, ← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq F, ENNReal.tsum_sigma']
  refine tsum_congr fun n => ?_
  rw [tsum_fintype]
  exact (Finset.sum_coe_sort (Finset.antidiagonal n) F).symm

lemma freeInt_add_expand_le (ε : ℝ) {g h : Phase → ℝ≥0∞} (hg : Measurable g) (hh : Measurable h) (n : ℕ) :
    freeInt ε (fun z => h z + g z) (Fin n) ≤ ∑ p ∈ Finset.antidiagonal n,
      (n.choose p.1 : ℝ≥0∞) * ((∫⁻ x, h x) ^ p.1 * freeInt ε g (Fin p.2)) := by
  have hexp : freeInt ε (fun z => h z + g z) (Fin n) = ∑ A : Finset (Fin n),
      ∫⁻ z : Fin n → Phase in freeSet ε (Fin n), (∏ i ∈ A, h (z i)) * ∏ i ∈ Aᶜ, g (z i) := by
    have hmeas : ∀ A ∈ (Finset.univ : Finset (Finset (Fin n))),
        Measurable fun z : Fin n → Phase => (∏ i ∈ A, h (z i)) * ∏ i ∈ Aᶜ, g (z i) :=
      fun A _ => (measurable_prod_comp hh A).mul (measurable_prod_comp hg Aᶜ)
    unfold freeInt
    rw [← lintegral_finsetSum _ hmeas]
    exact lintegral_congr fun z => Fintype.prod_add (fun i => h (z i)) fun i => g (z i)
  rw [hexp]
  refine (Finset.sum_le_sum fun A _ => lintegral_split_le ε hg hh A).trans (le_of_eq ?_)
  rw [Fintype.card_fin, ← Finset.powerset_univ, Finset.sum_powerset_apply_card
    (fun k => (∫⁻ x, h x) ^ k * freeInt ε g (Fin (n - k))), Finset.card_univ, Fintype.card_fin,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun k l => (n.choose k : ℝ≥0∞) * ((∫⁻ x, h x) ^ k * freeInt ε g (Fin l)))]
  exact Finset.sum_congr rfl fun k _ => nsmul_eq_mul _ _

/-- `𝒵(h + g) ≤ (∑_k m^k / k! (∫ h)^k) 𝒵(g)`. -/
lemma gibbsSum_add_le (ε : ℝ) {m : ℝ} (hm : 0 ≤ m) {g h : Phase → ℝ≥0∞} (hg : Measurable g) (hh : Measurable h) :
    gibbsSum ε m (fun z => h z + g z) ≤ (∑' k : ℕ, coeff m k * (∫⁻ x, h x) ^ k) * gibbsSum ε m g := by
  calc gibbsSum ε m (fun z => h z + g z)
      ≤ ∑' n : ℕ, ∑ p ∈ Finset.antidiagonal n,
          (coeff m p.1 * (∫⁻ x, h x) ^ p.1) * (coeff m p.2 * freeInt ε g (Fin p.2)) := by
        refine ENNReal.tsum_le_tsum fun n => ?_
        refine (mul_le_mul_right (freeInt_add_expand_le ε hg hh n) _).trans (le_of_eq ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p hp => ?_
        obtain rfl := Finset.mem_antidiagonal.1 hp
        rw [← mul_assoc, coeff_mul_choose hm]
        ring
    _ = _ := by
        rw [tsum_antidiagonal fun p => (coeff m p.1 * (∫⁻ x, h x) ^ p.1) * (coeff m p.2 * freeInt ε g (Fin p.2)),
          gibbsSum, ← ENNReal.tsum_mul_right]
        exact tsum_congr fun k => ENNReal.tsum_mul_left (a := coeff m k * (∫⁻ x, h x) ^ k)
          (f := fun n => coeff m n * freeInt ε g (Fin n))

lemma tsum_coeff {m H : ℝ} (hm : 0 ≤ m) (hH : 0 ≤ H) :
    ∑' k : ℕ, coeff m k * ENNReal.ofReal H ^ k = ENNReal.ofReal (Real.exp (m * H)) := by
  have hterm : ∀ k : ℕ, coeff m k * ENNReal.ofReal H ^ k = ENNReal.ofReal ((m * H) ^ k / k.factorial) := fun k => by
    unfold coeff
    rw [← ENNReal.ofReal_pow hH, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_pow]; ring
  rw [tsum_congr hterm, ← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
    (Real.summable_pow_div_factorial (m * H)), Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

lemma one_le_gibbsSum (ε m : ℝ) (g : Phase → ℝ≥0∞) : 1 ≤ gibbsSum ε m g := by
  refine le_trans (le_of_eq ?_) (ENNReal.le_tsum 0)
  have huniv : freeSet ε (Fin 0) = univ := eq_univ_of_forall fun z i => i.elim0
  simp [coeff, freeInt, huniv, volume_pi]

/-- `𝒵(g) ≤ e^{m ∫ g}`. -/
lemma gibbsSum_le (ε : ℝ) {m : ℝ} {g : Phase → ℝ≥0∞} (hg : Measurable g) :
    gibbsSum ε m g ≤ ∑' k : ℕ, coeff m k * (∫⁻ x, g x) ^ k := by
  refine ENNReal.tsum_le_tsum fun n => mul_le_mul_right ?_ _
  refine (setLIntegral_le_lintegral _ _).trans (le_of_eq ?_)
  rw [lintegral_pi_prod hg, Fintype.card_fin]

/-- `𝔼 (N)_r ≤ m^r`, before the normalization. -/
lemma tsum_descFactorial_le (ε : ℝ) {m : ℝ} (hm : 0 ≤ m) {g : Phase → ℝ≥0∞} (hg : Measurable g)
    (hmass : ∫⁻ x, g x ≤ 1) (r : ℕ) :
    ∑' N : ℕ, (N.descFactorial r : ℝ≥0∞) * (coeff m N * freeInt ε g (Fin N)) ≤
      ENNReal.ofReal (m ^ r) * gibbsSum ε m g := by
  have hinj : Function.Injective fun n : ℕ => r + n := add_right_injective r
  have hsupp : Function.support (fun N : ℕ => (N.descFactorial r : ℝ≥0∞) * (coeff m N * freeInt ε g (Fin N))) ⊆
      range fun n : ℕ => r + n := by
    intro N hN
    by_contra hNr
    have hlt : N < r := by
      by_contra hge
      exact hNr ⟨N - r, by simp only; omega⟩
    exact hN (by simp [Nat.descFactorial_eq_zero_iff_lt.2 hlt])
  rw [← hinj.tsum_eq hsupp, gibbsSum, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  have hcoeff : ((r + n).descFactorial r : ℝ≥0∞) * coeff m (r + n) = ENNReal.ofReal (m ^ r) * coeff m n := by
    unfold coeff
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have h : ((n.factorial : ℕ) : ℝ) * (r + n).descFactorial r = (r + n).factorial := by
      have := Nat.factorial_mul_descFactorial (Nat.le_add_right r n)
      rw [Nat.add_sub_cancel_left] at this
      exact_mod_cast this
    have h1 : (n.factorial : ℝ) ≠ 0 := by positivity
    have h2 : ((r + n).factorial : ℝ) ≠ 0 := by positivity
    field_simp
    rw [← h]
    ring
  have hfree : freeInt ε g (Fin (r + n)) ≤ freeInt ε g (Fin n) := by
    refine (freeInt_add_le ε hg r n).trans ?_
    calc (∫⁻ x, g x) ^ r * freeInt ε g (Fin n) ≤ 1 * freeInt ε g (Fin n) :=
          mul_le_mul_left (pow_le_one' hmass r) _
      _ = _ := one_mul _
  calc ((r + n).descFactorial r : ℝ≥0∞) * (coeff m (r + n) * freeInt ε g (Fin (r + n)))
      = ENNReal.ofReal (m ^ r) * coeff m n * freeInt ε g (Fin (r + n)) := by rw [← mul_assoc, hcoeff]
    _ ≤ ENNReal.ofReal (m ^ r) * coeff m n * freeInt ε g (Fin n) := mul_le_mul_right hfree _
    _ = _ := mul_assoc _ _ _

end HardSphereFluctuations.Proofs.Kinetic.EnsembleAux
