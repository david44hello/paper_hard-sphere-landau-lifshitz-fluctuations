-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Fluctuation.Corrector
public import HardSphereFluctuations.Proofs.Fluctuation.FluidFeatures.Coefficients
import HardSphereFluctuations.Proofs.Background.GammaBounds.Space
import HardSphereFluctuations.Proofs.Background.FluxCorrectors.Collision

@[expose] public section

/-!
# The noise at one point as a function of the velocities

The corrector is linear in the gradients `G = ∇w`, `ψ = ∇φ`. So `√(B M M_* / 2) Δχ` is a linear combination of twelve
fixed functions of `(v, v_*, ω)`. They are square integrable, and their products are given by the bracket (6.18).
-/

namespace HardSphereFluctuations.Proofs.Fluctuation.FluidFeaturesAux

open scoped BigOperators ENNReal
open MeasureTheory Set

/-! ### Classes in `L²` -/

section Classes

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {m : Measure α} {m' : Measure β}

lemma toL2_eq {f : α → ℝ} (hf : MemLp f 2 m) : toL2 m f = hf.toLp f := dite_eq_left hf

lemma toL2_comb {f g : α → ℝ} (hf : MemLp f 2 m) (hg : MemLp g 2 m) (a b : ℝ) :
    toL2 m (fun x => a * f x + b * g x) = a • toL2 m f + b • toL2 m g := by
  rw [toL2_eq hf, toL2_eq hg, toL2_eq (f := fun x => a * f x + b * g x) ((hf.const_mul a).add (hg.const_mul b)),
    ← MemLp.toLp_const_smul, ← MemLp.toLp_const_smul, ← MemLp.toLp_add]
  rfl

lemma inner_toL2 {f g : α → ℝ} (hf : MemLp f 2 m) (hg : MemLp g 2 m) :
    inner ℝ (toL2 m f) (toL2 m g) = ∫ x, f x * g x ∂m := by
  rw [toL2_eq hf, toL2_eq hg, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
  simp only [RCLike.inner_apply, conj_trivial]
  rw [h1, h2, mul_comm]

lemma memLp_mul_prod [SFinite m] [SFinite m'] {f : α → ℝ} {g : β → ℝ} (hf : MemLp f 2 m) (hg : MemLp g 2 m') :
    MemLp (fun z : α × β => f z.1 * g z.2) 2 (m.prod m') := by
  refine (memLp_two_iff_integrable_sq (hf.aestronglyMeasurable.comp_fst.mul hg.aestronglyMeasurable.comp_snd)).mpr ?_
  refine (hf.integrable_sq.mul_prod hg.integrable_sq).congr (Filter.Eventually.of_forall fun z => ?_)
  change f z.1 ^ 2 * g z.2 ^ 2 = (f z.1 * g z.2) ^ 2
  ring

end Classes

/-! ### The velocity functions -/

/-- The measure `dv dv_* dω`. -/
noncomputable abbrev velVol : Measure (Vec3 × (Vec3 × UnitSphere3)) :=
  (volume : Measure Vec3).prod ((volume : Measure Vec3).prod sphereMeasure3)

instance velVol_sFinite : SFinite velVol := by
  have h : SFinite ((volume : Measure Vec3).prod sphereMeasure3) := inferInstance
  exact Measure.prod.instSFinite

/-- `√(B M M_* / 2) Δh`. -/
noncomputable def velDiff (h : Vec3 → ℝ) (p : Vec3 × (Vec3 × UnitSphere3)) : ℝ :=
  Real.sqrt (collisionKernelB p.1 p.2.1 (WithLp.ofLp p.2.2.1) * unitMaxwellian p.1 * unitMaxwellian p.2.1 / 2) *
    pairDiff h p.1 p.2.1 (WithLp.ofLp p.2.2.1)

lemma velDiff_mul (h k : Vec3 → ℝ) (p : Vec3 × (Vec3 × UnitSphere3)) : velDiff h p * velDiff k p =
    1 / 2 * (collisionKernelB p.1 p.2.1 (WithLp.ofLp p.2.2.1) * unitMaxwellian p.1 * unitMaxwellian p.2.1 *
      pairDiff h p.1 p.2.1 (WithLp.ofLp p.2.2.1) * pairDiff k p.1 p.2.1 (WithLp.ofLp p.2.2.1)) := by
  have hM : ∀ v, 0 ≤ unitMaxwellian v := fun v => by unfold unitMaxwellian; positivity
  have hB : 0 ≤ collisionKernelB p.1 p.2.1 (WithLp.ofLp p.2.2.1) := le_max_left _ _
  have h1 := Real.mul_self_sqrt (div_nonneg (mul_nonneg (mul_nonneg hB (hM p.1)) (hM p.2.1)) zero_le_two)
  unfold velDiff
  linear_combination pairDiff h p.1 p.2.1 (WithLp.ofLp p.2.2.1) * pairDiff k p.1 p.2.1 (WithLp.ofLp p.2.2.1) * h1

lemma continuous_velDiff {h : Vec3 → ℝ} (hh : Continuous h) : Continuous (velDiff h) := by
  have hM : Continuous unitMaxwellian := by unfold unitMaxwellian normSq3 dot3; fun_prop
  have h1 := Background.GammaBoundsAux.continuous_kernelV
  have h2 := Background.GammaBoundsAux.continuous_postV
  have h3 := Background.GammaBoundsAux.continuous_postVStar
  have h4 : Continuous fun p : Vec3 × (Vec3 × UnitSphere3) => p.2.1 := continuous_fst.comp continuous_snd
  exact (((h1.mul (hM.comp continuous_fst)).mul (hM.comp h4)).div_const 2).sqrt.mul
    ((((hh.comp h2).add (hh.comp h3)).sub (hh.comp continuous_fst)).sub (hh.comp h4))

section

variable {ν D : ℝ} {χA : Fin 3 → Fin 3 → Vec3 → ℝ} {χJ : Fin 3 → Vec3 → ℝ}

/-- `L⁻¹A`. -/
noncomputable def relA (χA : Fin 3 → Fin 3 → Vec3 → ℝ) (i j : Fin 3) (v : Vec3) : ℝ :=
  (Real.sqrt (unitMaxwellian v))⁻¹ * χA i j v

/-- `L⁻¹J / c`. -/
noncomputable def relJ (χJ : Fin 3 → Vec3 → ℝ) (i : Fin 3) (v : Vec3) : ℝ :=
  (Real.sqrt (unitMaxwellian v))⁻¹ * (χJ i v / thermalHeatCapacity)

lemma correctorVel_eq_sum (G : Fin 3 → Fin 3 → ℝ) (ψ v : Vec3) : correctorVel χA χJ G ψ v =
    ∑ i : Fin 3, ∑ j : Fin 3, G i j * relA χA i j v + ∑ i : Fin 3, ψ i * relJ χJ i v := by
  unfold correctorVel relA relJ
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  · exact Finset.sum_congr rfl fun i _ => by ring

lemma relA_eq (i j : Fin 3) :
    relA χA i j = correctorVel χA χJ (fun a b => if a = i then (if b = j then 1 else 0) else 0) 0 := by
  funext v
  rw [correctorVel_eq_sum]
  simp

lemma relJ_eq (i : Fin 3) : relJ χJ i = correctorVel χA χJ 0 (fun a => if a = i then 1 else 0) := by
  funext v
  rw [correctorVel_eq_sum]
  simp

lemma velDiff_correctorVel (G : Fin 3 → Fin 3 → ℝ) (ψ : Vec3) (p : Vec3 × (Vec3 × UnitSphere3)) :
    velDiff (correctorVel χA χJ G ψ) p =
      ∑ i : Fin 3, ∑ j : Fin 3, G i j * velDiff (relA χA i j) p + ∑ i : Fin 3, ψ i * velDiff (relJ χJ i) p := by
  unfold velDiff pairDiff
  simp only [correctorVel_eq_sum, Fin.sum_univ_three]
  ring

lemma continuous_correctorVel (hχ : IsWeightedCorrector ν D χA χJ) (G : Fin 3 → Fin 3 → ℝ) (ψ : Vec3) :
    Continuous (correctorVel χA χJ G ψ) := by
  have hs := Background.FluxCorrectorsAux.continuous_sqrtM
  unfold correctorVel
  refine (hs.inv₀ fun v => (Background.FluxCorrectorsAux.sqrtM_pos v).ne').mul (Continuous.add ?_ ?_)
  · exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => continuous_const.mul (hχ.continuous_A i j)
  · exact continuous_finsetSum _ fun i _ => continuous_const.mul (hχ.continuous_J i)

lemma velDiff_memLp (hχ : IsWeightedCorrector ν D χA χJ) (G : Fin 3 → Fin 3 → ℝ) (ψ : Vec3) :
    MemLp (velDiff (correctorVel χA χJ G ψ)) 2 velVol := by
  refine (memLp_two_iff_integrable_sq (continuous_velDiff (continuous_correctorVel hχ G ψ)).aestronglyMeasurable).mpr ?_
  refine ((correctorVel_bracket hχ G G ψ ψ).1.const_mul (1 / 2)).congr (Filter.Eventually.of_forall fun p => ?_)
  change _ = velDiff (correctorVel χA χJ G ψ) p ^ 2
  rw [sq, velDiff_mul]

lemma velDiff_relA_memLp (hχ : IsWeightedCorrector ν D χA χJ) (i j : Fin 3) :
    MemLp (velDiff (relA χA i j)) 2 velVol := by
  rw [relA_eq (χJ := χJ)]
  exact velDiff_memLp hχ _ _

lemma velDiff_relJ_memLp (hχ : IsWeightedCorrector ν D χA χJ) (i : Fin 3) : MemLp (velDiff (relJ χJ i)) 2 velVol := by
  rw [relJ_eq (χA := χA)]
  exact velDiff_memLp hχ _ _

/-- The covariance density of the stress and heat-flux noises tested with `(G, ψ)` and `(G', ψ')`. -/
noncomputable def noiseForm (ν D : ℝ) (G : Fin 3 → Fin 3 → ℝ) (ψ : Vec3) (G' : Fin 3 → Fin 3 → ℝ) (ψ' : Vec3) : ℝ :=
  (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, 2 * ν * isotropicRank4 i j k l * G i j * G' k l) +
    ∑ i : Fin 3, ∑ j : Fin 3, 2 * D / thermalHeatCapacity * kroneckerDelta i j * ψ i * ψ' j

lemma noiseForm_eq (ν D : ℝ) (G : Fin 3 → Fin 3 → ℝ) (ψ : Vec3) (G' : Fin 3 → Fin 3 → ℝ) (ψ' : Vec3) :
    noiseForm ν D G ψ G' ψ' = 2 * ν * (∑ i : Fin 3, ∑ j : Fin 3, G i j * G' i j +
      ∑ i : Fin 3, ∑ j : Fin 3, G i j * G' j i - 2 / 3 * ((∑ i : Fin 3, G i i) * ∑ i : Fin 3, G' i i)) +
        2 * D / thermalHeatCapacity * ∑ i : Fin 3, ψ i * ψ' i := by
  simp only [noiseForm, isotropicRank4, kroneckerDelta, Fin.sum_univ_three]
  simp
  ring

/-- The form is at least its part in the temperature, for positive coefficients. -/
lemma noiseForm_self_ge {ν : ℝ} (hν : 0 ≤ ν) (D : ℝ) (G : Fin 3 → Fin 3 → ℝ) (ψ : Vec3) :
    2 * D / thermalHeatCapacity * ∑ i : Fin 3, ψ i ^ 2 ≤ noiseForm ν D G ψ G ψ := by
  rw [noiseForm_eq]
  have h : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, G i j * G i j + ∑ i : Fin 3, ∑ j : Fin 3, G i j * G j i -
      2 / 3 * ((∑ i : Fin 3, G i i) * ∑ i : Fin 3, G i i) := by
    simp only [Fin.sum_univ_three]
    nlinarith [sq_nonneg (G 0 1 + G 1 0), sq_nonneg (G 0 2 + G 2 0), sq_nonneg (G 1 2 + G 2 1),
      sq_nonneg (G 0 0 - G 1 1), sq_nonneg (G 0 0 - G 2 2), sq_nonneg (G 1 1 - G 2 2)]
  have h2 : ∑ i : Fin 3, ψ i * ψ i = ∑ i : Fin 3, ψ i ^ 2 := Finset.sum_congr rfl fun i _ => (sq _).symm
  rw [h2]
  nlinarith [mul_nonneg (mul_nonneg zero_le_two hν) h]

lemma noiseForm_self_le (ν D : ℝ) (G : Fin 3 → Fin 3 → ℝ) (ψ : Vec3) : noiseForm ν D G ψ G ψ ≤
    (4 * |ν| + 2 * |D|) * (∑ i : Fin 3, ∑ j : Fin 3, G i j ^ 2 + ∑ i : Fin 3, ψ i ^ 2) := by
  rw [noiseForm_eq]
  set S := ∑ i : Fin 3, ∑ j : Fin 3, G i j ^ 2 with hS
  set P := ∑ i : Fin 3, ψ i ^ 2 with hP
  set Q := ∑ i : Fin 3, ∑ j : Fin 3, G i j * G i j + ∑ i : Fin 3, ∑ j : Fin 3, G i j * G j i -
      2 / 3 * ((∑ i : Fin 3, G i i) * ∑ i : Fin 3, G i i) with hQ
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h0 : 0 ≤ Q := by
    simp only [hQ, Fin.sum_univ_three]
    nlinarith [sq_nonneg (G 0 1 + G 1 0), sq_nonneg (G 0 2 + G 2 0), sq_nonneg (G 1 2 + G 2 1),
      sq_nonneg (G 0 0 - G 1 1), sq_nonneg (G 0 0 - G 2 2), sq_nonneg (G 1 1 - G 2 2)]
  have h1 : Q ≤ 2 * S := by
    simp only [hQ, hS, Fin.sum_univ_three]
    nlinarith [sq_nonneg (G 0 1 - G 1 0), sq_nonneg (G 0 2 - G 2 0), sq_nonneg (G 1 2 - G 2 1),
      sq_nonneg (G 0 0 + G 1 1 + G 2 2)]
  have h2 : ∑ i : Fin 3, ψ i * ψ i = P := Finset.sum_congr rfl fun i _ => (sq _).symm
  rw [h2]
  have h3 : 2 * ν * Q ≤ 4 * |ν| * S := by
    have := mul_le_mul_of_nonneg_right (le_abs_self ν) h0
    have := mul_le_mul_of_nonneg_left h1 (abs_nonneg ν)
    linarith
  have h4 : 2 * D / thermalHeatCapacity * P ≤ 2 * |D| * P := by
    have h5 := mul_le_mul_of_nonneg_right (le_abs_self D) hP0
    have h6 := mul_nonneg (abs_nonneg D) hP0
    have e : 2 * D / thermalHeatCapacity * P = 4 / 5 * (D * P) := by unfold thermalHeatCapacity; ring
    rw [e]
    linarith
  nlinarith [mul_nonneg (abs_nonneg ν) hP0, mul_nonneg (abs_nonneg D) hS0]

/-- The bracket (6.18) at one point as an integral over the collision space. -/
lemma integral_velDiff_mul (hχ : IsWeightedCorrector ν D χA χJ) (G G' : Fin 3 → Fin 3 → ℝ) (ψ ψ' : Vec3) :
    ∫ p, velDiff (correctorVel χA χJ G ψ) p * velDiff (correctorVel χA χJ G' ψ') p ∂velVol =
      noiseForm ν D G ψ G' ψ' := by
  obtain ⟨hI, h⟩ := correctorVel_bracket hχ G G' ψ ψ'
  simp only [velDiff_mul]
  rw [integral_const_mul, noiseForm, ← h, integral_prod _ hI]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hI.prod_right_ae] with v hv
  exact integral_prod _ hv

end

end HardSphereFluctuations.Proofs.Fluctuation.FluidFeaturesAux
