-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Ensemble.Law
public import HardSphereFluctuations.Proofs.Kinetic.Expansion.Marked

@[expose] public section

/-!
# Elementary facts for the assembly

Test functions against total variations, the size of the caps, and the regularity of the starting densities.
-/

namespace HardSphereFluctuations.Proofs.Kinetic

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

/-- A bound for all test functions below `h` bounds the integral of `h` against the total variation. -/
theorem lintegral_totalVariation_le {α : Type*} [MeasurableSpace α] (ν : SignedMeasure α) {h : α → ℝ≥0∞}
    (hh : Measurable h) (h1 : ∀ y, h y ≤ 1) {C : ℝ≥0∞}
    (hC : ∀ φ : α → ℝ, Measurable φ → (∀ y, ENNReal.ofReal |φ y| ≤ h y) → ENNReal.ofReal (signedIntegral ν φ) ≤ C) :
    ∫⁻ y, h y ∂ν.totalVariation ≤ C := by
  classical
  obtain ⟨S, hS, hpos, hneg⟩ := ν.toJordanDecomposition.mutuallySingular
  have hfin : ∀ y, h y ≠ ∞ := fun y => ((h1 y).trans_lt ENNReal.one_lt_top).ne
  have hh' : Measurable fun y => (h y).toReal := hh.ennreal_toReal
  have hb : ∀ y, ‖(h y).toReal‖ ≤ 1 := fun y => by
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h1 y)
  let φ : α → ℝ := fun y => if y ∈ S then -(h y).toReal else (h y).toReal
  have hφ : Measurable φ := Measurable.ite hS hh'.neg hh'
  have hint : ∀ μ : Measure α, IsFiniteMeasure μ → Integrable (fun y => (h y).toReal) μ := fun μ _ =>
    Integrable.of_bound hh'.aestronglyMeasurable 1 (Eventually.of_forall hb)
  have hp : ∫ y, φ y ∂ν.toJordanDecomposition.posPart = ∫ y, (h y).toReal ∂ν.toJordanDecomposition.posPart := by
    refine integral_congr_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hpos] with y hy
    simp [φ, hy]
  have hn : ∫ y, φ y ∂ν.toJordanDecomposition.negPart = -∫ y, (h y).toReal ∂ν.toJordanDecomposition.negPart := by
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hneg] with y hy
    have hy' : y ∈ S := by simpa using hy
    simp [φ, hy']
  have key := hC φ hφ fun y => by
    have : |φ y| = (h y).toReal := by
      by_cases hy : y ∈ S <;> simp [φ, hy]
    rw [this, ENNReal.ofReal_toReal (hfin y)]
  rw [signedIntegral, hp, hn, sub_neg_eq_add, ENNReal.ofReal_add (integral_nonneg fun _ => ENNReal.toReal_nonneg)
    (integral_nonneg fun _ => ENNReal.toReal_nonneg),
    ofReal_integral_eq_lintegral_ofReal (hint _ inferInstance) (Eventually.of_forall fun _ => ENNReal.toReal_nonneg),
    ofReal_integral_eq_lintegral_ofReal (hint _ inferInstance) (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)]
    at key
  simp only [ENNReal.ofReal_toReal (hfin _)] at key
  rw [SignedMeasure.totalVariation, lintegral_add_measure]
  exact key

theorem ofReal_pair_le {α : Type} [MeasurableSpace α] (ν : Charge α) (φ : α → ℝ) :
    ENNReal.ofReal (ν.pair φ) ≤ ∫⁻ p, ENNReal.ofReal |φ p.1| ∂ν := by
  have hs : ∀ s : ℤˣ, |((s : ℤ) : ℝ)| = 1 := fun s => by
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp
  calc ENNReal.ofReal (ν.pair φ) ≤ ENNReal.ofReal ‖ν.pair φ‖ := ENNReal.ofReal_le_ofReal (le_abs_self _)
    _ = ‖ν.pair φ‖ₑ := ofReal_norm _
    _ ≤ ∫⁻ p, ‖((p.2 : ℤ) : ℝ) * φ p.1‖ₑ ∂ν := enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ p, ENNReal.ofReal |φ p.1| ∂ν := by
      refine lintegral_congr fun p => ?_
      rw [← ofReal_norm, Real.norm_eq_abs, abs_mul, hs, one_mul]

theorem exists_log_large (n : ℕ) : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioc 0 ε₀, n ≤ ⌈|Real.log ε|⌉₊ := by
  refine ⟨Real.exp (-n), Real.exp_pos _, fun ε hε => ?_⟩
  have h : Real.log ε ≤ -n := (Real.log_le_iff_le_exp hε.1).2 hε.2
  have h2 : (n : ℝ) ≤ |Real.log ε| := by
    rw [abs_of_nonpos (h.trans (by simp))]; linarith
  exact_mod_cast h2.trans (Nat.le_ceil _)

/-- `e^{-κ Λ_L} ≤ ε^P` for small `ε`, since `Λ_L ≥ |log ε|^{30}`. -/
theorem exp_sizeCap_le {κ : ℝ} (hκ : 0 < κ) (P : ℝ) (L : ℕ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioc 0 ε₀, Real.exp (-(κ * sizeCap ε L L)) ≤ ε ^ P := by
  obtain ⟨ε₁, hε₁, h1⟩ := exists_log_large (max 1 ⌈P / κ⌉₊)
  refine ⟨min ε₁ 1, by positivity, fun ε hε => ?_⟩
  have hn := h1 ε ⟨hε.1, hε.2.trans (min_le_left _ _)⟩
  set A : ℕ := ⌈|Real.log ε|⌉₊ with hA
  have hA1 : 1 ≤ A := (le_max_left _ _).trans hn
  have hAP : P / κ ≤ A := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)
  have hlog : Real.log ε ≤ 0 := Real.log_nonpos hε.1.le (hε.2.trans (min_le_right _ _))
  have hlA : -Real.log ε ≤ A := by
    exact (neg_le_abs _).trans (Nat.le_ceil |Real.log ε|)
  have hcap : (A : ℝ) * A ≤ sizeCap ε L L := by
    have h2 : A * A ≤ A ^ 30 := by
      rw [← pow_two]; exact Nat.pow_le_pow_right hA1 (by norm_num)
    have : sizeCap ε L L = A ^ 30 := by simp [sizeCap, hA]
    rw [this]; exact_mod_cast h2
  rw [Real.rpow_def_of_pos hε.1]
  refine Real.exp_le_exp.2 ?_
  have hA0 : (0 : ℝ) ≤ A := by positivity
  have h3 : P ≤ κ * A := by rwa [div_le_iff₀ hκ, mul_comm] at hAP
  have h4 : -Real.log ε * P ≤ κ * (A * A) := by
    calc -Real.log ε * P ≤ -Real.log ε * (κ * A) := mul_le_mul_of_nonneg_left h3 (by linarith)
      _ ≤ A * (κ * A) := mul_le_mul_of_nonneg_right hlA (by positivity)
      _ = κ * (A * A) := by ring
  nlinarith [mul_le_mul_of_nonneg_left hcap hκ.le]

namespace ElementaryAux

variable {β T : ℝ} {f₀ : Vec3 → Vec3 → ℝ} {f : ℝ → Vec3 → Vec3 → ℝ}

/-! ### Gaussian bounds -/

lemma normSq3_nonneg (v : Vec3) : 0 ≤ normSq3 v := by
  unfold normSq3 dot3
  exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma gaussianBound_nonneg {b B : ℝ} {g : Phase → ℝ} (h : HasGaussianBound b B g) : 0 ≤ B := by
  obtain ⟨S, hS0, hS, -⟩ := h
  exact hS.nonneg hS0

/-- A Gaussian bound with a smaller exponent. -/
lemma gaussianBound_exponent {b b' B : ℝ} (hb : b ≤ b') {g : Phase → ℝ} (h : HasGaussianBound b' B g) :
    HasGaussianBound b B g := by
  obtain ⟨S, hS0, hS, hg⟩ := h
  refine ⟨S, hS0, hS, fun a x v hx => (hg a x v hx).trans ?_⟩
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (hS0 a)
  exact neg_le_neg (mul_le_mul_of_nonneg_right hb (normSq3_nonneg v))

/-- A Gaussian bound with a larger constant: one coefficient is raised. -/
lemma gaussianBound_const {b B B' : ℝ} (hB : B ≤ B') {g : Phase → ℝ} (h : HasGaussianBound b B g) :
    HasGaussianBound b B' g := by
  classical
  obtain ⟨S, hS0, hS, hg⟩ := h
  have hpad : ∀ a : Fin 3 → ℤ, 0 ≤ if a = 0 then B' - B else 0 := fun a => by
    split_ifs
    · exact sub_nonneg.2 hB
    · exact le_rfl
  refine ⟨fun a => S a + if a = 0 then B' - B else 0, fun a => add_nonneg (hS0 a) (hpad a), ?_, fun a x v hx => ?_⟩
  · have h := hS.add (hasSum_ite_eq (0 : Fin 3 → ℤ) (B' - B))
    rwa [add_sub_cancel] at h
  · exact (hg a x v hx).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (hpad a)) (Real.exp_pos _).le)

lemma gaussianBound_add {b B B' : ℝ} {g g' : Phase → ℝ} (h : HasGaussianBound b B g) (h' : HasGaussianBound b B' g') :
    HasGaussianBound b (B + B') fun z => g z + g' z := by
  obtain ⟨S, hS0, hS, hg⟩ := h
  obtain ⟨S', hS0', hS', hg'⟩ := h'
  refine ⟨fun a => S a + S' a, fun a => add_nonneg (hS0 a) (hS0' a), hS.add hS', fun a x v hx => ?_⟩
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hg a x v hx) (hg' a x v hx))

open EnsembleAux in
/-- Every phase point lies over a unit ball around a lattice point. -/
lemma enorm_le_cells {b : ℝ} {g : Phase → ℝ} {S : (Fin 3 → ℤ) → ℝ} (hS0 : ∀ a, 0 ≤ S a)
    (hg : ∀ (a : Fin 3 → ℤ) (x v : Vec3), norm3 (sub3 x fun k => (a k : ℝ)) ≤ 1 →
      |g (x, v)| ≤ S a * Real.exp (-(b * normSq3 v))) (z : Phase) :
    ‖g z‖ₑ ≤ (∑' a, (Metric.closedBall (latticePoint a) 1).indicator (fun _ => ENNReal.ofReal (S a)) z.1) *
      ENNReal.ofReal (Real.exp (-(b * normSq3 z.2))) := by
  obtain ⟨x, v⟩ := z
  have hcell : ENNReal.ofReal (S (cell x)) ≤
      ∑' a, (Metric.closedBall (latticePoint a) 1).indicator (fun _ => ENNReal.ofReal (S a)) x := by
    refine le_trans (le_of_eq ?_) (ENNReal.le_tsum (cell x))
    exact (indicator_of_mem (mem_closedBall_cell x) fun _ => ENNReal.ofReal (S (cell x))).symm
  calc ‖g (x, v)‖ₑ = ENNReal.ofReal |g (x, v)| := Real.enorm_eq_ofReal_abs _
    _ ≤ ENNReal.ofReal (S (cell x) * Real.exp (-(b * normSq3 v))) :=
        ENNReal.ofReal_le_ofReal (hg (cell x) x v (norm3_sub_cell_le x))
    _ = ENNReal.ofReal (S (cell x)) * ENNReal.ofReal (Real.exp (-(b * normSq3 v))) := ENNReal.ofReal_mul (hS0 _)
    _ ≤ _ := mul_le_mul' hcell le_rfl

open EnsembleAux in
/-- A function with a Gaussian bound is integrable. -/
lemma integrable_of_gaussianBound {b B : ℝ} (hb : 0 < b) {g : Phase → ℝ} (hm : Measurable g)
    (h : HasGaussianBound b B g) : Integrable g := by
  obtain ⟨S, hS0, hS, hg⟩ := h
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  set A : (Fin 3 → ℤ) → Vec3 → ℝ≥0∞ := fun a =>
    (Metric.closedBall (latticePoint a) 1).indicator fun _ => ENNReal.ofReal (S a) with hA
  have hAm : ∀ a, Measurable (A a) := fun a => measurable_const.indicator Metric.isClosed_closedBall.measurableSet
  have hgauss := integrable_gauss hb
  have hball : ∀ a, ∫⁻ x, A a x = ENNReal.ofReal (S a) * volume (Metric.closedBall (0 : Vec3) 1) := fun a => by
    rw [hA]
    simp only
    rw [lintegral_indicator Metric.isClosed_closedBall.measurableSet, setLIntegral_const,
      Measure.addHaar_closedBall_center]
  refine (lintegral_mono (enorm_le_cells hS0 hg)).trans_lt ?_
  rw [Measure.volume_eq_prod, lintegral_prod_mul (f := fun x => ∑' a, A a x) (Measurable.tsum hAm).aemeasurable
      hgauss.aestronglyMeasurable.aemeasurable.ennreal_ofReal,
    lintegral_tsum fun a => (hAm a).aemeasurable, tsum_congr hball, ENNReal.tsum_mul_right]
  refine ENNReal.mul_lt_top (ENNReal.mul_lt_top hS.summable.tsum_ofReal_lt_top measure_closedBall_lt_top) ?_
  exact (lintegral_ofReal_le_lintegral_enorm _).trans_lt hgauss.2

/-! ### The independent factors -/

/-- `9 β / 20` is at most every exponent `β_i`. -/
lemma le_slabExponent (hβ : 0 < β) {L i : ℕ} (hL : 0 < L) (hi : i ≤ L) : 9 * β / 20 ≤ slabExponent β L i := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hi' : (i : ℝ) ≤ L := by exact_mod_cast hi
  have h : (i : ℝ) / (10 * L) ≤ 1 / 10 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  unfold slabExponent
  nlinarith

lemma slabGain_nonneg {L i : ℕ} (hL : 0 < L) (hi : i ≤ L) : 0 ≤ slabGain L i := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hi' : (i : ℝ) ≤ L := by exact_mod_cast hi
  have h : (i : ℝ) / (10 * L) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  unfold slabGain
  exact mul_nonneg (sub_nonneg.2 h) (by positivity)

lemma interface_mem {L i : ℕ} (hT : 0 < T) (hL : 0 < L) (hi : i ≤ L) : (i : ℝ) * (T / L) ∈ Icc 0 T := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hi' : (i : ℝ) ≤ L := by exact_mod_cast hi
  refine ⟨by positivity, ?_⟩
  calc (i : ℝ) * (T / L) ≤ L * (T / L) := mul_le_mul_of_nonneg_right hi' (by positivity)
    _ = T := mul_div_cancel₀ _ hL'.ne'

/-- One Gaussian bound for all factors. -/
lemma factor_gaussianBound (hβ : 0 < β) (hT : 0 < T) {B : ℝ}
    (hB : ∀ t ∈ Icc 0 T, HasGaussianBound β B fun z => f t z.1 z.2) {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) {L i : ℕ}
    (hL : 0 < L) (hi : i ≤ L) {g : Phase → ℝ}
    (hg : HasGaussianBound (slabExponent β L i) (ε ^ slabGain L i) fun z => g z - f (i * (T / L)) z.1 z.2) :
    HasGaussianBound (9 * β / 20) (B + 1) g := by
  have h1 := gaussianBound_const (Real.rpow_le_one hε.1.le hε.2 (slabGain_nonneg hL hi))
    (gaussianBound_exponent (le_slabExponent hβ hL hi) hg)
  have h2 := gaussianBound_exponent (show 9 * β / 20 ≤ β by linarith) (hB _ (interface_mem hT hL hi))
  simpa only [add_sub_cancel] using gaussianBound_add h2 h1

lemma isBirthFamily_births {b B : ℝ} {L : ℕ} {g : ℕ → Phase → ℝ} (hm₀ : Measurable fun z : Phase => f₀ z.1 z.2)
    (h₀ : HasGaussianBound b B fun z => f₀ z.1 z.2) (hm : ∀ i ≤ L, Measurable (g i))
    (h : ∀ i ≤ L, HasGaussianBound b B (g i)) : IsBirthFamily b B (births (L := L) f₀ g) := by
  intro i
  by_cases hi : (i : ℕ) = 0
  · have he : births f₀ g i = fun z => ENNReal.ofReal (f₀ z.1 z.2) := funext fun _ => ite_eq_left hi
    obtain ⟨S, hS0, hS, hb⟩ := h₀
    rw [he]
    exact ⟨hm₀.ennreal_ofReal, S, hS0, hS, fun a x v hx =>
      ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hb a x v hx))⟩
  · have he : births f₀ g i = fun z => ENNReal.ofReal |g i z| := funext fun _ => ite_eq_right hi
    obtain ⟨S, hS0, hS, hb⟩ := h i i.2.le
    rw [he]
    exact ⟨(continuous_abs.measurable.comp (hm i i.2.le)).ennreal_ofReal, S, hS0, hS, fun a x v hx =>
      ENNReal.ofReal_le_ofReal (hb a x v hx)⟩

/-! ### The initial cumulants -/

lemma integrable_datum (hf : IsRegularBoltzmannFlow β T f₀ f) : Integrable fun z : Phase => f₀ z.1 z.2 := by
  by_contra h
  have h1 := hf.datum_mass
  rw [integral_undef h] at h1
  exact zero_ne_one h1

lemma integrable_prod_datum (hf : IsRegularBoltzmannFlow β T f₀ f) (h : ℕ) :
    Integrable fun z : Fin h → Phase => ∏ k, f₀ (z k).1 (z k).2 :=
  Integrable.fintype_prod (f := fun (_ : Fin h) (z : Phase) => f₀ z.1 z.2) fun _ => integrable_datum hf

lemma abs_linkKernel_le {ρ δ : ℝ} (hδ : 0 ≤ δ) (z z' : Phase) : |linkKernel ρ δ z z'| ≤ 1 + δ := by
  unfold linkKernel
  split_ifs
  · rw [abs_of_nonneg (by linarith)]
  · rw [zero_add, abs_of_nonneg hδ]
    linarith

/-- The sum over trees of a bounded kernel is bounded. -/
lemma exists_treeSum_le (V : Type) [Finite V] {k : Phase → Phase → ℝ} {M : ℝ} (hk : ∀ z z', |k z z'| ≤ M) :
    ∃ A : ℝ, ∀ z : V → Phase, |treeSum k z| ≤ A := by
  classical
  cases nonempty_fintype (SimpleGraph V)
  have hM : 0 ≤ M := (abs_nonneg _).trans (hk 0 0)
  refine ⟨∑ t : SimpleGraph V, M ^ Nat.card t.edgeSet, fun z => ?_⟩
  unfold treeSum
  rw [finsum_eq_sum_of_fintype]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
  split_ifs
  · cases nonempty_fintype t.edgeSet
    rw [finprod_eq_prod_of_fintype, Finset.abs_prod, Nat.card_eq_fintype_card, ← Finset.card_univ,
      ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun _ _ => hk _ _
  · rw [abs_zero]
    exact pow_nonneg hM _

/-- Each cumulant is bounded by a multiple of the product of the data. -/
lemma exists_cumulant_le (h0 : ∀ x v, 0 ≤ f₀ x v) {ε : ℝ} (hε : 0 < ε) {C : ℕ}
    {c : ∀ h : ℕ, (Fin h → Phase) → ℝ} (h1 : ∀ z, 0 ≤ c 1 z ∧ c 1 z ≤ f₀ (z 0).1 (z 0).2)
    (h2 : ∀ h, 2 ≤ h → ∀ z, |c h z| ≤ ((C * h : ℕ) : ℝ) ^ (C * h) * (∏ k, f₀ (z k).1 (z k).2) *
      treeSum (linkKernel ε (ε ^ (1 / 81 : ℝ))) z) (h : ℕ) :
    ∃ A : ℝ, ∀ z : Fin h → Phase, |c h z| ≤ A * ∏ k, f₀ (z k).1 (z k).2 := by
  rcases Nat.lt_or_ge h 2 with hh | hh
  · interval_cases h
    · refine ⟨|c 0 default|, fun z => ?_⟩
      rw [Subsingleton.elim z default, Fin.prod_univ_zero, mul_one]
    · refine ⟨1, fun z => ?_⟩
      rw [Fin.prod_univ_one, one_mul, abs_of_nonneg (h1 z).1]
      exact (h1 z).2
  · obtain ⟨A, hA⟩ := exists_treeSum_le (Fin h)
      (abs_linkKernel_le (ρ := ε) (Real.rpow_nonneg hε.le (1 / 81 : ℝ)))
    refine ⟨((C * h : ℕ) : ℝ) ^ (C * h) * A, fun z => (h2 h hh z).trans ?_⟩
    have hp : 0 ≤ ∏ k, f₀ (z k).1 (z k).2 := Finset.prod_nonneg fun _ _ => h0 _ _
    calc _ ≤ ((C * h : ℕ) : ℝ) ^ (C * h) * (∏ k, f₀ (z k).1 (z k).2) * A :=
          mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hA z)) (by positivity)
      _ = _ := by ring

/-! ### The first factor -/

lemma integral_eval_card_one (F : ∀ n : ℕ, Measure (Fin n → Phase)) (φ : Phase → ℝ) {n : ℕ} (hn : n = 1) (k : Fin n) :
    ∫ z, φ (z k) ∂(F n) = ∫ z, φ (z 0) ∂(F 1) := by
  subst hn
  rw [Subsingleton.elim k 0]

lemma card_eq_one {V : Type} [Finite V] [Subsingleton V] (v : V) : Nat.card V = 1 :=
  Nat.card_eq_one_iff_unique.2 ⟨inferInstance, ⟨v⟩⟩

/-- The integral against the first factorial measure does not depend on the name of the label. -/
lemma initialIntegral_label (ε : ℝ) (f₀ : Vec3 → Vec3 → ℝ) (φ : Phase → ℝ) {V W : Type} [Finite V] [Finite W]
    [Subsingleton V] [Subsingleton W] (v : V) (w : W) :
    initialIntegral ε f₀ V (fun y => φ (y v)) = initialIntegral ε f₀ W fun y => φ (y w) :=
  (integral_eval_card_one (factorialMeasure ε f₀ fun _ z k => z k) φ (card_eq_one v) _).trans
    (integral_eval_card_one (factorialMeasure ε f₀ fun _ z k => z k) φ (card_eq_one w) _).symm

lemma apply_card_one (c : ∀ h : ℕ, (Fin h → Phase) → ℝ) {n : ℕ} (hn : n = 1) (y : Fin n → Phase) (p : Phase)
    (hy : ∀ k, y k = p) : c n y = c 1 fun _ => p := by
  subst hn
  rw [funext hy]

lemma onLabels_subsingleton (c : ∀ h : ℕ, (Fin h → Phase) → ℝ) {V : Type} [Finite V] [Subsingleton V] (z : V → Phase)
    (v : V) : onLabels c z = c 1 fun _ => z v :=
  apply_card_one c (card_eq_one v) _ _ fun _ => congrArg z (Subsingleton.elim _ _)

/-- One label has one partition. -/
lemma sum_partition_one (c : ∀ h : ℕ, (Fin h → Phase) → ℝ) (z : Fin 1 → Phase) :
    ∑ᶠ π : Setoid (Fin 1), ∏ᶠ q : Quotient π, onLabels c (fun l : ClassOf π q => z l) = c 1 fun _ => z 0 := by
  have hπ : ∀ π : Setoid (Fin 1), π = ⊤ := fun π => Setoid.ext fun a b =>
    iff_of_true (Subsingleton.elim a b ▸ π.refl' a) trivial
  rw [finsum_eq_single _ ⊤ fun π h => (h (hπ π)).elim,
    finprod_eq_single _ (Quotient.mk ⊤ 0) fun q h => (h (Subsingleton.elim _ _)).elim]
  exact onLabels_subsingleton c (fun l : ClassOf (⊤ : Setoid (Fin 1)) (Quotient.mk ⊤ 0) => z l) ⟨0, rfl⟩

/-- The first cumulant is the density of the first factorial measure. -/
lemma initialIntegral_unit {ε : ℝ} {c : ∀ h : ℕ, (Fin h → Phase) → ℝ} (hc : IsInitialCumulant ε f₀ c) {φ : Phase → ℝ}
    (hφ : Measurable φ) (h1 : ∃ C, ∀ z, |φ z| ≤ C) :
    initialIntegral ε f₀ Unit (fun y => φ (y ())) = ∫ z : Phase, φ z * c 1 fun _ => z := by
  obtain ⟨C, hC⟩ := h1
  rw [initialIntegral_label ε f₀ φ () (0 : Fin 1),
    hc.expansion 1 (fun z => φ (z 0)) (hφ.comp (measurable_pi_apply 0)) ⟨C, fun z => hC _⟩]
  simp only [sum_partition_one]
  exact (volume_preserving_funUnique (Fin 1) Phase).integral_comp (MeasurableEquiv.measurableEmbedding _)
    fun p => φ p * c 1 fun _ => p

lemma integrable_first {c : ∀ h : ℕ, (Fin h → Phase) → ℝ} (hc : Integrable (c 1)) :
    Integrable fun p : Phase => c 1 fun _ => p := by
  refine ((volume_preserving_funUnique (Fin 1) Phase).integrable_comp_emb
    (MeasurableEquiv.measurableEmbedding _)).1 (hc.congr (ae_of_all _ fun z => ?_))
  exact congrArg (c 1) (funext fun k => congrArg z (Subsingleton.elim _ _))

lemma setIntegral_eq_mul (g : Phase → ℝ) {s : Set Phase} (hs : MeasurableSet s) :
    ∫ z in s, g z = ∫ z, g z * s.indicator (fun _ => (1 : ℝ)) z := by
  classical
  rw [← integral_indicator hs]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  by_cases hz : z ∈ s <;> simp [hz]

/-- `g_0 = c_1` almost everywhere. -/
lemma factor_zero_eq {ε : ℝ} {Γ L : ℕ} {g : ℕ → Phase → ℝ} {c : ∀ h : ℕ, (Fin h → Phase) → ℝ}
    (hD : IsExpansionData ε T f₀ Γ L g c) : g 0 =ᵐ[volume] fun p => c 1 fun _ => p := by
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ (hD.integrable_factor 0 (Nat.zero_le _))
    (integrable_first (hD.integrable_cumulant 1)) fun s hs _ => ?_
  have hm : Measurable (s.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hs
  have hb : ∃ C, ∀ z, |s.indicator (fun _ => (1 : ℝ)) z| ≤ C := by
    classical
    refine ⟨1, fun z => ?_⟩
    by_cases hz : z ∈ s <;> simp [hz]
  rw [setIntegral_eq_mul _ hs, setIntegral_eq_mul _ hs, hD.independent.2.1 _ hm hb,
    initialIntegral_unit hD.cumulant hm hb]
  exact integral_congr_ae (ae_of_all _ fun z => mul_comm _ _)

end ElementaryAux

section Densities

variable {β T : ℝ} {f₀ : Vec3 → Vec3 → ℝ} {f : ℝ → Vec3 → Vec3 → ℝ}

/-- The independent factors with one Gaussian bound for `f₀` and all later factors, for example with `b = 9 β / 20` and
`B = sup_t ‖f_t‖_{Bol,β} + 1`. -/
theorem exists_factors (hf : IsRegularBoltzmannFlow β T f₀ f) (hKE : KineticEnvelope)
    (hIF : IndependentFactors) :
    ∃ b B : ℝ, 0 < b ∧ ∀ᶠ Γ : ℕ in atTop, ∀ᶠ L : ℕ in atTop, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioc 0 ε₀,
      ∃ g : ℕ → Phase → ℝ, IsIndependentFamily ε T f₀ Γ L g ∧ (∀ i ≤ L, Integrable (g i)) ∧
        IsBirthFamily b B (births (L := L) f₀ g) := by
  have hβ := hf.beta_pos
  have hT := hf.time_pos
  obtain ⟨B, hB⟩ := hKE β T f₀ f hf
  have h₀ : HasGaussianBound (9 * β / 20) (B + 1) fun z => f₀ z.1 z.2 := by
    have h := hB 0 ⟨le_rfl, hT.le⟩
    rw [hf.initial] at h
    exact ElementaryAux.gaussianBound_const (by linarith)
      (ElementaryAux.gaussianBound_exponent (by linarith) h)
  refine ⟨9 * β / 20, B + 1, by positivity, ?_⟩
  filter_upwards [hIF β T f₀ f hf] with Γ hΓ
  filter_upwards [hΓ, eventually_gt_atTop 0] with L hfac hL
  obtain ⟨ε₁, hε₁, hfac⟩ := hfac
  refine ⟨min ε₁ 1, by positivity, fun ε hε => ?_⟩
  obtain ⟨g, hind, hg⟩ := hfac ε ⟨hε.1, hε.2.trans (min_le_left _ _)⟩
  have hbound : ∀ i ≤ L, HasGaussianBound (9 * β / 20) (B + 1) (g i) := fun i hi =>
    ElementaryAux.factor_gaussianBound hβ hT hB ⟨hε.1, hε.2.trans (min_le_right _ _)⟩ hL hi (hg i hi)
  exact ⟨g, hind, fun i hi => ElementaryAux.integrable_of_gaussianBound (by positivity) (hind.1 i hi) (hbound i hi),
    ElementaryAux.isBirthFamily_births (EnsembleAux.continuous_datum hf).measurable h₀ hind.1 hbound⟩

theorem cumulant_integrable (hf : IsRegularBoltzmannFlow β T f₀ f) {ε : ℝ} (hε : 0 < ε) {C : ℕ}
    {c : ∀ h : ℕ, (Fin h → Phase) → ℝ} (hc : ∀ h, Measurable (c h))
    (h1 : ∀ z, 0 ≤ c 1 z ∧ c 1 z ≤ f₀ (z 0).1 (z 0).2)
    (h2 : ∀ h, 2 ≤ h → ∀ z, |c h z| ≤ ((C * h : ℕ) : ℝ) ^ (C * h) * (∏ k, f₀ (z k).1 (z k).2) *
      treeSum (linkKernel ε (ε ^ (1 / 81 : ℝ))) z) (h : ℕ) : Integrable (c h) := by
  obtain ⟨A, hA⟩ := ElementaryAux.exists_cumulant_le hf.datum_nonneg hε h1 h2 h
  exact ((ElementaryAux.integrable_prod_datum hf h).const_mul A).mono' (hc h).aestronglyMeasurable (ae_of_all _ hA)

/-- `g_0 = c_1 ≤ f₀` almost everywhere. -/
theorem abs_factor_zero_le {ε : ℝ} {Γ L : ℕ} {g : ℕ → Phase → ℝ} {c : ∀ h : ℕ, (Fin h → Phase) → ℝ}
    (hD : IsExpansionData ε T f₀ Γ L g c) (h1 : ∀ z, 0 ≤ c 1 z ∧ c 1 z ≤ f₀ (z 0).1 (z 0).2) :
    ∀ᵐ z : Phase, |g 0 z| ≤ f₀ z.1 z.2 := by
  filter_upwards [ElementaryAux.factor_zero_eq hD] with z hz
  rw [hz, abs_of_nonneg (h1 _).1]
  exact (h1 _).2

end Densities

end HardSphereFluctuations.Proofs.Kinetic
