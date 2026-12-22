-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.ChordTools
public import HardSphereFluctuations.Proofs.Kinetic.DiagramBound.Components

@[expose] public section

/-!
# The starting densities

The starting densities are bounded by sums over unit cells of the positions times a Gaussian in the velocities. In each term
the base line `l₀` stays in a ball, and all other positions are integrated relative to it.
-/

namespace HardSphereFluctuations.Proofs.Kinetic

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

/-- The Gaussian bound for one starting density: `g(x, v) ≤ S_a e^{-b|v|²}` for `|x - a| ≤ 1`, with `∑ S_a = B`. -/
def HasCellBound (b B : ℝ) (g : Phase → ℝ≥0∞) : Prop :=
  ∃ S : (Fin 3 → ℤ) → ℝ, (∀ a, 0 ≤ S a) ∧ HasSum S B ∧
    ∀ (a : Fin 3 → ℤ) (x v : Vec3), norm3 (sub3 x fun k => (a k : ℝ)) ≤ 1 →
      g (x, v) ≤ ENNReal.ofReal (S a * Real.exp (-(b * normSq3 v)))

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

namespace DensityAux

/-! ### Unit cells -/

/-- The unit ball around the lattice point `a`. -/
def cell (a : Fin 3 → ℤ) : Set Vec3 := {x | norm3 (sub3 x fun k => (a k : ℝ)) ≤ 1}

lemma measurableSet_cell (a : Fin 3 → ℤ) : MeasurableSet (cell a) := by
  have h : Measurable fun x : Vec3 => norm3 (sub3 x fun k => (a k : ℝ)) := by
    unfold norm3 normSq3 dot3 sub3
    fun_prop
  exact measurableSet_le h measurable_const

lemma volume_cell_le (a : Fin 3 → ℤ) : volume (cell a) ≤ 8 := by
  have hsub : cell a ⊆ Metric.closedBall (fun k => (a k : ℝ)) 1 := fun x hx => by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (ChordToolsAux.norm_le_norm3 _).trans hx
  refine (measure_mono hsub).trans ?_
  rw [Real.volume_pi_closedBall _ zero_le_one, Fintype.card_fin]
  norm_num

/-- The lattice point next to `x`. -/
noncomputable def nearest (x : Vec3) : Fin 3 → ℤ := fun k => round (x k)

lemma mem_cell_nearest (x : Vec3) : x ∈ cell (nearest x) := by
  have h : ∀ k, (x k - (round (x k) : ℝ)) * (x k - (round (x k) : ℝ)) ≤ 1 / 4 := fun k => by
    have := abs_le.1 (abs_sub_round (x k))
    nlinarith [this.1, this.2]
  refine Real.sqrt_le_one.2 ?_
  simp only [normSq3, dot3, sub3, nearest, Fin.sum_univ_three]
  linarith [h 0, h 1, h 2]

/-! ### The sum over the cells -/

/-- A sum of products over all functions is at most the product of the sums. -/
lemma tsum_prod_le {ι A : Type*} [Fintype ι] (f : ι → A → ℝ≥0∞) :
    ∑' α : ι → A, ∏ l, f l (α l) ≤ ∏ l, ∑' a, f l a := by
  classical
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  calc ∑ α ∈ s, ∏ l, f l (α l)
      ≤ ∑ α ∈ Fintype.piFinset fun l => s.image fun α => α l, ∏ l, f l (α l) :=
        Finset.sum_le_sum_of_subset fun α hα =>
          Fintype.mem_piFinset.2 fun l => Finset.mem_image_of_mem (fun α => α l) hα
    _ = ∏ l, ∑ a ∈ s.image fun α => α l, f l a := (Finset.prod_univ_sum _ _).symm
    _ ≤ ∏ l, ∑' a, f l a := by
        gcongr with l
        exact ENNReal.sum_le_tsum _

lemma tsum_prod_ofReal_le {ι A : Type*} [Fintype ι] (l₀ : ι) {B : ℝ} {S : ι → A → ℝ} (h0 : ∀ l a, 0 ≤ S l a)
    (hS : ∀ l, HasSum (S l) B) :
    ∑' α : ι → A, ∏ l, ENNReal.ofReal (S l (α l)) ≤ ENNReal.ofReal (B ^ Fintype.card ι) := by
  have hB : 0 ≤ B := (hS l₀).nonneg (h0 l₀)
  have h : ∀ l, ∑' a, ENNReal.ofReal (S l a) = ENNReal.ofReal B := fun l => by
    rw [← ENNReal.ofReal_tsum_of_nonneg (h0 l) (hS l).summable, (hS l).tsum_eq]
  refine (tsum_prod_le fun l a => ENNReal.ofReal (S l a)).trans_eq ?_
  simp only [h, Finset.prod_const, Finset.card_univ, ENNReal.ofReal_pow hB]

/-- The product of the Gaussian bounds of the lines. -/
lemma prod_ofReal_gaussian {ι : Type*} [Fintype ι] (b : ℝ) {s : ι → ℝ} (hs : ∀ l, 0 ≤ s l) (v : ι → Vec3) :
    ∏ l, ENNReal.ofReal (s l * Real.exp (-(b * normSq3 (v l)))) =
      (∏ l, ENNReal.ofReal (s l)) * ENNReal.ofReal (Real.exp (-(b * energy v))) := by
  have he : Real.exp (-(b * energy v)) = ∏ l, Real.exp (-(b * normSq3 (v l))) := by
    rw [← Real.exp_sum, energy, Finset.mul_sum, Finset.sum_neg_distrib]
  rw [he, ENNReal.ofReal_prod_of_nonneg fun l _ => (Real.exp_pos _).le, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun l _ => ENNReal.ofReal_mul (hs l)

/-! ### The integral over the positions -/

omit [DecidableEq ι] [Fintype ι] in
lemma translateBy_id_place (v y X : ι → Vec3) : translateBy id X (place v y 0) = place v y X := by
  funext l
  simp only [translateBy, place, Pi.zero_apply, zero_add, id_eq, add_comm (y l)]

lemma freeComps_id (l₀ : ι) : freeComps l₀ (id : ι → ι) = Finset.univ.erase l₀ := by
  rw [freeComps, Finset.image_id, id_eq]

lemma compIntegral_id_place (l₀ : ι) (Φ : (ι → Phase) → ℝ≥0∞) (v y X₀ : ι → Vec3) :
    compIntegral l₀ id Φ (place v y 0) X₀ =
      (∫⋯∫⁻_Finset.univ.erase l₀, (fun x => Φ (place v y x)) ∂fun _ => (volume : Measure Vec3)) X₀ := by
  simp only [compIntegral, freeComps_id, translateBy_id_place]

omit [DecidableEq ι] [Fintype ι] in
lemma measurable_place (v y : ι → Vec3) : Measurable fun x : ι → Vec3 => place v y x := by
  unfold place
  fun_prop

/-- The base line stays in a set `A`, and the other positions are integrated relative to it. -/
lemma lintegral_positions_le (l₀ : ι) {A : Set Vec3} (hA : MeasurableSet A) {Φ : (ι → Phase) → ℝ≥0∞}
    (hΦ : Measurable Φ) (v y : ι → Vec3) {m : ℝ≥0∞} (hm : ∀ X₀, compIntegral l₀ id Φ (place v y 0) X₀ ≤ m) :
    ∫⁻ x : ι → Vec3, A.indicator 1 (x l₀) * Φ (place v y x) ≤ volume A * m := by
  have h1 : Measurable (A.indicator (1 : Vec3 → ℝ≥0∞)) := measurable_one.indicator hA
  have hf : Measurable fun x : ι → Vec3 => A.indicator (1 : Vec3 → ℝ≥0∞) (x l₀) * Φ (place v y x) :=
    (h1.comp (measurable_pi_apply l₀)).mul (hΦ.comp (measurable_place v y))
  have hin : ∀ x₀ : Vec3, (∫⋯∫⁻_Finset.univ.erase l₀,
      (fun x => A.indicator (1 : Vec3 → ℝ≥0∞) (x l₀) * Φ (place v y x)) ∂fun _ => (volume : Measure Vec3))
        (Function.update 0 l₀ x₀) ≤ A.indicator 1 x₀ * m := fun x₀ => by
    have hx : ∀ q, Function.updateFinset (Function.update (0 : ι → Vec3) l₀ x₀) (Finset.univ.erase l₀) q l₀ = x₀ :=
      fun q => by simp [Function.updateFinset]
    have hu : Measurable fun q => Φ (place v y
        (Function.updateFinset (Function.update (0 : ι → Vec3) l₀ x₀) (Finset.univ.erase l₀) q)) :=
      (hΦ.comp (measurable_place v y)).comp measurable_updateFinset
    simp only [lmarginal, hx]
    rw [lintegral_const_mul _ hu]
    gcongr
    refine le_trans (le_of_eq ?_) (hm (Function.update 0 l₀ x₀))
    rw [compIntegral_id_place, lmarginal]
  rw [volume_pi, lintegral_eq_lmarginal_univ 0, lmarginal_erase _ hf (Finset.mem_univ l₀)]
  refine (lintegral_mono hin).trans_eq ?_
  rw [lintegral_mul_const _ h1, lintegral_indicator_one hA]

/-! ### One choice of the cells -/

/-- The part of the bound that belongs to the cells `α`. Only the cell of the base line is kept. -/
noncomputable def cellTerm (l₀ : ι) (b : ℝ) (S : ι → (Fin 3 → ℤ) → ℝ) (o : (ι → Vec3) → ι → Vec3)
    (Θ : (ι → Fin 3 → ℤ) → (ι → Phase) → ℝ≥0∞) (α : ι → Fin 3 → ℤ) (x v : ι → Vec3) : ℝ≥0∞ :=
  (∏ l, ENNReal.ofReal (S l (α l))) * (ENNReal.ofReal (Real.exp (-(b * energy v))) *
    ((cell (α l₀)).indicator 1 (x l₀) * Θ α (place v (o v) x)))

variable {l₀ : ι} {b : ℝ} {S : ι → (Fin 3 → ℤ) → ℝ} {o : (ι → Vec3) → ι → Vec3}
  {Θ : (ι → Fin 3 → ℤ) → (ι → Phase) → ℝ≥0∞}

omit [DecidableEq ι] in
lemma measurable_energy : Measurable (energy : (ι → Vec3) → ℝ) := by
  unfold energy normSq3 dot3
  fun_prop

omit [DecidableEq ι] in
lemma measurable_cellTerm (ho : Measurable o) (hΘ : ∀ α, Measurable (Θ α)) (α : ι → Fin 3 → ℤ) :
    Measurable fun p : (ι → Vec3) × (ι → Vec3) => cellTerm l₀ b S o Θ α p.1 p.2 := by
  have h1 : Measurable ((cell (α l₀)).indicator (1 : Vec3 → ℝ≥0∞)) := measurable_one.indicator (measurableSet_cell _)
  have h2 : Measurable fun p : (ι → Vec3) × (ι → Vec3) => place p.2 (o p.2) p.1 := by
    unfold place
    fun_prop
  have h3 : Measurable fun p : (ι → Vec3) × (ι → Vec3) => ENNReal.ofReal (Real.exp (-(b * energy p.2))) :=
    ((((measurable_energy.comp measurable_snd).const_mul b).neg).exp).ennreal_ofReal
  exact (h3.mul ((h1.comp ((measurable_pi_apply l₀).comp measurable_fst)).mul ((hΘ α).comp h2))).const_mul _

omit [DecidableEq ι] in
lemma measurable_cellTerm_left (ho : Measurable o) (hΘ : ∀ α, Measurable (Θ α)) (α : ι → Fin 3 → ℤ) (v : ι → Vec3) :
    Measurable fun x => cellTerm l₀ b S o Θ α x v := by
  have hp : Measurable fun x : ι → Vec3 => (x, v) := measurable_id.prodMk measurable_const
  have h := (measurable_cellTerm (l₀ := l₀) (b := b) (S := S) ho hΘ α).comp hp
  exact h

omit [DecidableEq ι] in
/-- Each state is in the cells next to its positions. -/
lemma density_le_tsum {g : ι → Phase → ℝ≥0∞} (h0 : ∀ l a, 0 ≤ S l a)
    (hg : ∀ l (a : Fin 3 → ℤ) (x v : Vec3), norm3 (sub3 x fun k => (a k : ℝ)) ≤ 1 →
      g l (x, v) ≤ ENNReal.ofReal (S l a * Real.exp (-(b * normSq3 v))))
    {Ψ : (ι → Phase) → ℝ≥0∞}
    (hΘ : ∀ α z, (∀ l, norm3 (sub3 (z l).1 fun k => (α l k : ℝ)) ≤ 1) →
      Ψ z ≤ Θ α (place (fun l => (z l).2) (o fun l => (z l).2) fun l => (z l).1)) (z : ι → Phase) :
    (∏ l, g l (z l)) * Ψ z ≤ ∑' α, cellTerm l₀ b S o Θ α (fun l => (z l).1) fun l => (z l).2 := by
  have hc : ∀ l, (z l).1 ∈ cell (nearest (z l).1) := fun l => mem_cell_nearest _
  refine le_trans ?_ (ENNReal.le_tsum fun l => nearest (z l).1)
  rw [cellTerm, indicator_of_mem (hc l₀), Pi.one_apply, one_mul, ← mul_assoc,
    ← prod_ofReal_gaussian b (fun l => h0 l _) fun l => (z l).2]
  gcongr with l
  · exact hg l _ _ _ (hc l)
  · exact hΘ _ z hc

/-- The integral over the positions for given cells and velocities. -/
lemma lintegral_cellTerm_le (hΘm : ∀ α, Measurable (Θ α)) {M : (ι → Vec3) → ℝ≥0∞}
    (hM : ∀ α v X₀, compIntegral l₀ id (Θ α) (place v (o v) 0) X₀ ≤ M v) (α : ι → Fin 3 → ℤ) (v : ι → Vec3) :
    ∫⁻ x, cellTerm l₀ b S o Θ α x v ≤
      (∏ l, ENNReal.ofReal (S l (α l))) * (ENNReal.ofReal (Real.exp (-(b * energy v))) * (8 * M v)) := by
  have hS : ∏ l, ENNReal.ofReal (S l (α l)) ≠ ∞ := ENNReal.prod_ne_top fun l _ => ENNReal.ofReal_ne_top
  simp only [cellTerm]
  rw [lintegral_const_mul' _ _ hS, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  gcongr
  refine (lintegral_positions_le l₀ (measurableSet_cell _) (hΘm α) v (o v) (hM α v)).trans ?_
  gcongr
  exact volume_cell_le _

/-- The integral over the positions, summed over the cells. -/
lemma tsum_lintegral_cellTerm_le (hΘm : ∀ α, Measurable (Θ α)) {M : (ι → Vec3) → ℝ≥0∞}
    (hM : ∀ α v X₀, compIntegral l₀ id (Θ α) (place v (o v) 0) X₀ ≤ M v) {B : ℝ} (h0 : ∀ l a, 0 ≤ S l a)
    (hS : ∀ l, HasSum (S l) B) (v : ι → Vec3) :
    ∑' α, ∫⁻ x, cellTerm l₀ b S o Θ α x v ≤
      ENNReal.ofReal (8 * B ^ Fintype.card ι) * (ENNReal.ofReal (Real.exp (-(b * energy v))) * M v) := by
  have hB : 0 ≤ B := (hS l₀).nonneg (h0 l₀)
  have hc : ENNReal.ofReal (8 * B ^ Fintype.card ι) = 8 * ENNReal.ofReal (B ^ Fintype.card ι) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  have hsum := tsum_prod_ofReal_le l₀ h0 hS
  refine (ENNReal.tsum_le_tsum fun α => lintegral_cellTerm_le hΘm hM α v).trans ?_
  rw [ENNReal.tsum_mul_right, hc]
  generalize ENNReal.ofReal (Real.exp (-(b * energy v))) = E
  refine (mul_le_mul_left hsum _).trans_eq ?_
  ring

omit [DecidableEq ι] in
/-- An integral over the states as an integral over the velocities and the positions. -/
lemma lintegral_phase_eq {f : (ι → Vec3) × (ι → Vec3) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z : ι → Phase, f (fun l => (z l).1, fun l => (z l).2) = ∫⁻ v, ∫⁻ x, f (x, v) := by
  rw [← lintegral_prod_symm' f hf]
  exact ((volume_measurePreserving_arrowProdEquivProdArrow Vec3 Vec3 ι).lintegral_comp hf)

end DensityAux

set_option linter.unusedVariables false in
/-- **From phase space to the translations of the components.** `Θ α` bounds `Ψ` for the states with the positions in
the cells `α`, in terms of the flights with the offsets `o`. `M` bounds the integral of `Θ α` over the relative positions. -/
theorem lintegral_density_le (l₀ : ι) {b B : ℝ} {g : ι → Phase → ℝ≥0∞} (hgm : ∀ l, Measurable (g l))
    (hg : ∀ l, HasCellBound b B (g l)) {o : (ι → Vec3) → ι → Vec3} (ho : Measurable o) {Ψ : (ι → Phase) → ℝ≥0∞}
    (hΨ : Measurable Ψ) {Θ : (ι → Fin 3 → ℤ) → (ι → Phase) → ℝ≥0∞} (hΘm : ∀ α, Measurable (Θ α))
    (hΘ : ∀ α z, (∀ l, norm3 (sub3 (z l).1 fun k => (α l k : ℝ)) ≤ 1) →
      Ψ z ≤ Θ α (place (fun l => (z l).2) (o fun l => (z l).2) fun l => (z l).1))
    {M : (ι → Vec3) → ℝ≥0∞} (hM : ∀ α v X₀, compIntegral l₀ id (Θ α) (place v (o v) 0) X₀ ≤ M v) :
    ∫⁻ z, (∏ l, g l (z l)) * Ψ z ≤
      ENNReal.ofReal (8 * B ^ Fintype.card ι) * ∫⁻ v, ENNReal.ofReal (Real.exp (-(b * energy v))) * M v := by
  choose S h0 hS hgS using hg
  have hterm := DensityAux.measurable_cellTerm (l₀ := l₀) (b := b) (S := S) ho hΘm
  calc ∫⁻ z, (∏ l, g l (z l)) * Ψ z
      ≤ ∫⁻ z : ι → Phase, ∑' α, DensityAux.cellTerm l₀ b S o Θ α (fun l => (z l).1) fun l => (z l).2 :=
        lintegral_mono (DensityAux.density_le_tsum h0 hgS hΘ)
    _ = ∫⁻ v, ∫⁻ x, ∑' α, DensityAux.cellTerm l₀ b S o Θ α x v :=
        DensityAux.lintegral_phase_eq (Measurable.tsum hterm)
    _ ≤ ∫⁻ v, ENNReal.ofReal (8 * B ^ Fintype.card ι) * (ENNReal.ofReal (Real.exp (-(b * energy v))) * M v) := by
        refine lintegral_mono fun v => ?_
        rw [lintegral_tsum fun α => (DensityAux.measurable_cellTerm_left ho hΘm α v).aemeasurable]
        exact DensityAux.tsum_lintegral_cellTerm_le hΘm hM h0 hS v
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

end HardSphereFluctuations.Proofs.Kinetic
