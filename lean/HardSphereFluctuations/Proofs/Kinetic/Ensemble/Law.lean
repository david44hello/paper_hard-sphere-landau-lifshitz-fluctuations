-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Ensemble.Exclusion
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section

/-!
# Integrals under the grand-canonical law

`Sigma.mk N` is a measurable embedding, so integrals under the law (2.1) are series over `N`. The datum decays like
`e^{-2β|v|²}` with constants that are summable over the unit cells in `x`, so `∫ f₀ e^{a(1 + |v|²)} < ∞` for `a < 2β`.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.EnsembleAux

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

variable {β T : ℝ} {f₀ : Vec3 → Vec3 → ℝ} {f : ℝ → Vec3 → Vec3 → ℝ}

/-! ### The configuration space -/

lemma measurableEmbedding_mk (N : ℕ) :
    MeasurableEmbedding (Sigma.mk (β := fun N : ℕ => Fin N → Phase) N) where
  injective := sigma_mk_injective
  measurable := fun s hs => (MeasurableSpace.measurableSet_iInf.1 hs) N
  measurableSet_image' := by
    intro s hs
    refine MeasurableSpace.measurableSet_iInf.2 fun M => ?_
    set inc := fun K : ℕ => Sigma.mk (β := fun N : ℕ => Fin N → Phase) K
    change MeasurableSet (inc M ⁻¹' (inc N '' s))
    by_cases h : M = N
    · subst h
      rwa [preimage_image_eq _ sigma_mk_injective]
    · have hempty : inc M ⁻¹' (inc N '' s) = ∅ := by
        refine eq_empty_of_forall_notMem fun z hz => ?_
        obtain ⟨w, -, hw⟩ := hz
        exact h (congrArg Sigma.fst hw).symm
      rw [hempty]
      exact MeasurableSet.empty

/-- The part of the law with `N` particles is absolutely continuous. -/
lemma ensemblePart_absolutelyContinuous (ε : ℝ) (f₀ : Vec3 → Vec3 → ℝ) (N : ℕ) :
    ensemblePart ε f₀ N ≪ (volume : Measure (Fin N → Phase)).restrict (nonOverlapping ε N) :=
  Measure.smul_absolutelyContinuous.trans
    (Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _))

lemma lintegral_law (ε : ℝ) (f₀ : Vec3 → Vec3 → ℝ) (Φ : Config → ℝ≥0∞) :
    ∫⁻ ω, Φ ω ∂(grandCanonicalLaw ε f₀) = ∑' N : ℕ, ∫⁻ z, Φ ⟨N, z⟩ ∂(ensemblePart ε f₀ N) := by
  unfold grandCanonicalLaw
  rw [lintegral_sum_measure]
  exact tsum_congr fun N => (measurableEmbedding_mk N).lintegral_map _

/-! ### The density -/

/-- The datum as a function with values in `[0, ∞]`. -/
noncomputable def density (f₀ : Vec3 → Vec3 → ℝ) (z : Phase) : ℝ≥0∞ := ENNReal.ofReal (f₀ z.1 z.2)

lemma continuous_datum (hf : IsRegularBoltzmannFlow β T f₀ f) : Continuous fun z : Phase => f₀ z.1 z.2 :=
  hf.smooth.continuous

lemma measurable_density (hf : IsRegularBoltzmannFlow β T f₀ f) : Measurable (density f₀) :=
  (continuous_datum hf).measurable.ennreal_ofReal

lemma lintegral_density (hf : IsRegularBoltzmannFlow β T f₀ f) : ∫⁻ z, density f₀ z = 1 := by
  have hint : Integrable fun z : Phase => f₀ z.1 z.2 := by
    by_contra h
    have := hf.datum_mass
    rw [integral_undef h] at this
    exact zero_ne_one this
  unfold density
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun z => hf.datum_nonneg _ _), hf.datum_mass,
    ENNReal.ofReal_one]

lemma activity_pos {ε : ℝ} (hε : 0 < ε) : 0 < activity ε := by unfold activity; positivity

lemma one_le_activity {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) : 1 ≤ activity ε := by
  unfold activity
  exact (one_le_inv₀ (by have := hε.1; positivity)).2 (pow_le_one₀ hε.1.le hε.2)

lemma ofReal_prod_datum (hf : IsRegularBoltzmannFlow β T f₀ f) (N : ℕ) :
    (fun z : Fin N → Phase => ENNReal.ofReal (∏ i, f₀ (z i).1 (z i).2)) = fun z => ∏ i, density f₀ (z i) := by
  funext z
  exact ENNReal.ofReal_prod_of_nonneg fun i _ => hf.datum_nonneg _ _

/-- Integrals under the part of the law with `N` particles. -/
lemma lintegral_ensemblePart (hf : IsRegularBoltzmannFlow β T f₀ f) (ε : ℝ) (N : ℕ)
    {Φ : (Fin N → Phase) → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ z, Φ z ∂(ensemblePart ε f₀ N) = (partitionFunction ε f₀)⁻¹ * (coeff (activity ε) N *
      ∫⁻ z in freeSet ε (Fin N), (∏ i, density f₀ (z i)) * Φ z) := by
  unfold ensemblePart ensembleWeight
  rw [lintegral_smul_measure, lintegral_smul_measure, ofReal_prod_datum hf,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_prod_comp (measurable_density hf) _) hΦ]
  rfl

lemma ensembleWeight_univ (hf : IsRegularBoltzmannFlow β T f₀ f) (ε : ℝ) (N : ℕ) :
    ensembleWeight ε f₀ N univ = coeff (activity ε) N * freeInt ε (density f₀) (Fin N) := by
  unfold ensembleWeight
  rw [ofReal_prod_datum hf, Measure.smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rfl

lemma partitionFunction_eq (hf : IsRegularBoltzmannFlow β T f₀ f) (ε : ℝ) :
    partitionFunction ε f₀ = gibbsSum ε (activity ε) (density f₀) :=
  tsum_congr fun N => ensembleWeight_univ hf ε N

lemma partitionFunction_ne_zero (hf : IsRegularBoltzmannFlow β T f₀ f) (ε : ℝ) : partitionFunction ε f₀ ≠ 0 := by
  rw [partitionFunction_eq hf]
  exact (zero_lt_one.trans_le (one_le_gibbsSum _ _ _)).ne'

lemma partitionFunction_ne_top (hf : IsRegularBoltzmannFlow β T f₀ f) {ε : ℝ} (hε : 0 < ε) :
    partitionFunction ε f₀ ≠ ∞ := by
  rw [partitionFunction_eq hf]
  refine ne_top_of_le_ne_top ?_ (gibbsSum_le ε (measurable_density hf))
  rw [lintegral_density hf, ← ENNReal.ofReal_one, tsum_coeff (activity_pos hε).le zero_le_one]
  exact ENNReal.ofReal_ne_top

/-! ### Exponential decay of the datum -/

lemma integrable_gauss {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : Vec3 => Real.exp (-(c * normSq3 x))) volume := by
  have h1D : Integrable (fun u : ℝ => Real.exp (-(c * u ^ 2))) volume := by
    simpa [neg_mul] using integrable_exp_neg_mul_sq hc
  have hprod := Integrable.fintype_prod (f := fun (_ : Fin 3) (u : ℝ) => Real.exp (-(c * u ^ 2)))
    (fun _ => h1D)
  refine hprod.congr (ae_of_all _ fun x => ?_)
  simp only [normSq3, dot3, Fin.prod_univ_three, Fin.sum_univ_three]
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- The nearest lattice point. -/
noncomputable def cell (x : Vec3) : Fin 3 → ℤ := fun i => round (x i)

/-- A lattice point as a point of `ℝ³`. -/
def latticePoint (a : Fin 3 → ℤ) : Vec3 := fun i => (a i : ℝ)

lemma abs_sub_cell_le (x : Vec3) (i : Fin 3) : |x i - cell x i| ≤ 1 / 2 := abs_sub_round (x i)

lemma norm3_sub_cell_le (x : Vec3) : norm3 (sub3 x fun i => (cell x i : ℝ)) ≤ 1 := by
  refine Real.sqrt_le_one.2 ?_
  have h : ∀ i, (x i - cell x i) * (x i - cell x i) ≤ 1 / 4 := fun i => by
    have := abs_le.1 (abs_sub_cell_le x i)
    nlinarith [this.1, this.2]
  simp only [normSq3, dot3, sub3, Fin.sum_univ_three]
  linarith [h 0, h 1, h 2]

lemma mem_closedBall_cell (x : Vec3) : x ∈ Metric.closedBall (latticePoint (cell x)) 1 := by
  rw [Metric.mem_closedBall, dist_pi_le_iff zero_le_one]
  intro i
  rw [Real.dist_eq]
  exact (abs_sub_cell_le x i).trans (by norm_num)

/-- The density with the exponential weight `e^{a(1 + |v|²)}`. -/
noncomputable def tiltedDensity (a : ℝ) (f₀ : Vec3 → Vec3 → ℝ) (z : Phase) : ℝ≥0∞ :=
  density f₀ z * ENNReal.ofReal (Real.exp (a * (1 + normSq3 z.2)))

lemma continuous_tilt (a : ℝ) : Continuous fun z : Phase => Real.exp (a * (1 + normSq3 z.2)) :=
  Real.continuous_exp.comp
    (continuous_const.mul (continuous_const.add (continuous_normSq3.comp continuous_snd)))

lemma measurable_tiltedDensity (hf : IsRegularBoltzmannFlow β T f₀ f) (a : ℝ) :
    Measurable (tiltedDensity a f₀) :=
  (measurable_density hf).mul (continuous_tilt a).measurable.ennreal_ofReal

lemma datum_le_of_cell {S : (Fin 3 → ℤ) → ℝ}
    (hS : ∀ (a : Fin 3 → ℤ) (x v : Vec3), norm3 (sub3 x fun i => (a i : ℝ)) ≤ 1 →
      Real.exp (2 * β * normSq3 v) * (f₀ x v + norm3 (gradScalar3D (fun y => f₀ y v) x)) ≤ S a) (x v : Vec3) :
    f₀ x v ≤ S (cell x) * Real.exp (-(2 * β * normSq3 v)) := by
  have h := hS (cell x) x v (norm3_sub_cell_le x)
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) h
  linarith [norm3_nonneg (gradScalar3D (fun y => f₀ y v) x)]

/-- `∫ f₀ e^{a(1 + |v|²)} < ∞` for `a < 2β`. -/
lemma lintegral_tiltedDensity_ne_top (hf : IsRegularBoltzmannFlow β T f₀ f) {a : ℝ} (ha : a < 2 * β) :
    ∫⁻ z, tiltedDensity a f₀ z ≠ ∞ := by
  obtain ⟨S, hsum, hS⟩ := hf.datum_decay
  set A : (Fin 3 → ℤ) → Vec3 → ℝ≥0∞ := fun k =>
    (Metric.closedBall (latticePoint k) 1).indicator fun _ => ENNReal.ofReal (S k) with hA
  set B : Vec3 → ℝ≥0∞ := fun v => ENNReal.ofReal (Real.exp a * Real.exp (-((2 * β - a) * normSq3 v))) with hB
  have hAm : ∀ k, Measurable (A k) := fun k => measurable_const.indicator Metric.isClosed_closedBall.measurableSet
  have hgauss := (integrable_gauss (sub_pos.2 ha)).const_mul (Real.exp a)
  have hBm : AEMeasurable B := hgauss.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hpoint : ∀ z : Phase, tiltedDensity a f₀ z ≤ (∑' k, A k z.1) * B z.2 := by
    rintro ⟨x, v⟩
    have h1 : ENNReal.ofReal (S (cell x)) ≤ ∑' k, A k x := by
      refine le_trans (le_of_eq ?_) (ENNReal.le_tsum (cell x))
      exact (indicator_of_mem (mem_closedBall_cell x) fun _ => ENNReal.ofReal (S (cell x))).symm
    refine le_trans ?_ (mul_le_mul_left h1 _)
    have hS0 : 0 ≤ S (cell x) := by
      have h := datum_le_of_cell hS x v
      by_contra hneg
      have := mul_neg_of_neg_of_pos (not_le.1 hneg) (Real.exp_pos (-(2 * β * normSq3 v)))
      linarith [hf.datum_nonneg x v]
    change ENNReal.ofReal (f₀ x v) * ENNReal.ofReal (Real.exp (a * (1 + normSq3 v))) ≤ _
    rw [hB, ← ENNReal.ofReal_mul (hf.datum_nonneg x v), ← ENNReal.ofReal_mul hS0]
    refine ENNReal.ofReal_le_ofReal ?_
    refine (mul_le_mul_of_nonneg_right (datum_le_of_cell hS x v) (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 2
    ring
  have hball : ∀ k, ∫⁻ x, A k x = ENNReal.ofReal (S k) * volume (Metric.closedBall (0 : Vec3) 1) := fun k => by
    rw [hA]
    simp only
    rw [lintegral_indicator Metric.isClosed_closedBall.measurableSet, setLIntegral_const,
      Measure.addHaar_closedBall_center]
  refine ne_top_of_le_ne_top ?_ (lintegral_mono hpoint)
  rw [Measure.volume_eq_prod, lintegral_prod_mul (Measurable.tsum hAm).aemeasurable hBm,
    lintegral_tsum fun k => (hAm k).aemeasurable, tsum_congr hball, ENNReal.tsum_mul_right]
  refine ENNReal.mul_ne_top (ENNReal.mul_ne_top hsum.tsum_ofReal_ne_top measure_closedBall_lt_top.ne) ?_
  exact ((lintegral_ofReal_le_lintegral_enorm _).trans_lt hgauss.2).ne

end HardSphereFluctuations.Proofs.Kinetic.EnsembleAux
