-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Fluctuation.FluidFeatures.Velocity
public import HardSphereFluctuations.Proofs.Background.FluxCorrectors.Moments
import HardSphereFluctuations.Proofs.Background.Approximate.Moments

@[expose] public section

/-!
# The initial part of a feature

`√M H(w, φ)` is a sum of products of `w_i`, `φ` with fixed functions of `v`. The moments of `M` give
`⟨H(w, φ) H(w', φ')⟩ = w · w' + φ φ' / c`.
-/

namespace HardSphereFluctuations.Proofs.Fluctuation.FluidFeaturesAux

open scoped BigOperators ENNReal
open MeasureTheory Set
open HardSphereFluctuations.Proofs.Background.FluxCorrectorsAux (IsTame gint gint_odd gint_vv isTame_vv
  isTame_energyMode energyMode_neg)

/-! ### Velocity moments -/

lemma isTame_dot (w : Vec3) : IsTame (fun v => dot3 v w) :=
  ((((IsTame.coord 0).const_mul (w 0)).add ((IsTame.coord 1).const_mul (w 1))).add
    ((IsTame.coord 2).const_mul (w 2))).congr fun v => by simp only [dot3, Fin.sum_univ_three]; ring

lemma isTame_hydroTest (w : Vec3) (φ : ℝ) : IsTame (hydroTest w φ) :=
  ((isTame_dot w).add (isTame_energyMode.const_mul (φ / thermalHeatCapacity))).congr fun v => by
    unfold hydroTest; ring

lemma gint_dot_mul (w w' : Vec3) : gint (fun v => dot3 v w * dot3 v w') = dot3 w w' := by
  have e : ∀ v : Vec3, dot3 v w * dot3 v w' * unitMaxwellian v =
      ∑ i : Fin 3, ∑ j : Fin 3, w i * w' j * (v i * v j * unitMaxwellian v) := fun v => by
    simp only [dot3, Fin.sum_univ_three]; ring
  have hI : ∀ i j : Fin 3, Integrable (fun v : Vec3 => w i * w' j * (v i * v j * unitMaxwellian v)) := fun i j =>
    (isTame_vv i j).integrable.const_mul _
  have h : ∀ i j : Fin 3, ∫ v : Vec3, w i * w' j * (v i * v j * unitMaxwellian v) =
      w i * w' j * kroneckerDelta i j := fun i j => by rw [integral_const_mul, ← gint_vv]; rfl
  unfold gint
  simp only [e]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hI i j]
  simp only [integral_finsetSum _ fun j _ => hI _ j, h]
  simp [dot3, kroneckerDelta]

lemma gint_energy_sq : gint (fun v => energyMode v * energyMode v) = thermalHeatCapacity := by
  rw [← Background.ApproximateAux.mom_energy_sq]
  exact integral_congr_ae (Filter.Eventually.of_forall fun v => mul_comm _ _)

lemma dot3_neg_left' (v w : Vec3) : dot3 (-v) w = -dot3 v w := by simp [dot3]

lemma gint_dot_energy (w : Vec3) : gint (fun v => dot3 v w * energyMode v) = 0 :=
  gint_odd fun v => by rw [energyMode_neg, dot3_neg_left', neg_mul]

lemma integral_hydro_mul (w w' : Vec3) (φ φ' : ℝ) :
    ∫ v : Vec3, (Real.sqrt (unitMaxwellian v) * hydroTest w φ v) * (Real.sqrt (unitMaxwellian v) * hydroTest w' φ' v) =
      dot3 w w' + 1 / thermalHeatCapacity * (φ * φ') := by
  have hc : thermalHeatCapacity ≠ 0 := by unfold thermalHeatCapacity; norm_num
  have e : ∀ v : Vec3, (Real.sqrt (unitMaxwellian v) * hydroTest w φ v) *
      (Real.sqrt (unitMaxwellian v) * hydroTest w' φ' v) =
      dot3 v w * dot3 v w' * unitMaxwellian v +
        φ * φ' / thermalHeatCapacity ^ 2 * (energyMode v * energyMode v * unitMaxwellian v) +
        (φ' / thermalHeatCapacity * (dot3 v w * energyMode v * unitMaxwellian v) +
          φ / thermalHeatCapacity * (dot3 v w' * energyMode v * unitMaxwellian v)) := fun v => by
    have h := Real.mul_self_sqrt (show 0 ≤ unitMaxwellian v by unfold unitMaxwellian; positivity)
    unfold hydroTest
    linear_combination (dot3 v w + energyMode v * φ / thermalHeatCapacity) *
      (dot3 v w' + energyMode v * φ' / thermalHeatCapacity) * h
  have i1 : Integrable (fun v : Vec3 => dot3 v w * dot3 v w' * unitMaxwellian v) :=
    ((isTame_dot w).mul (isTame_dot w')).integrable
  have i2 := (isTame_energyMode.mul isTame_energyMode).integrable.const_mul (φ * φ' / thermalHeatCapacity ^ 2)
  have i3 := ((isTame_dot w).mul isTame_energyMode).integrable.const_mul (φ' / thermalHeatCapacity)
  have i4 := ((isTame_dot w').mul isTame_energyMode).integrable.const_mul (φ / thermalHeatCapacity)
  have j1 : Integrable (fun v : Vec3 => dot3 v w * dot3 v w' * unitMaxwellian v +
      φ * φ' / thermalHeatCapacity ^ 2 * (energyMode v * energyMode v * unitMaxwellian v)) := i1.add i2
  have j2 : Integrable (fun v : Vec3 => φ' / thermalHeatCapacity * (dot3 v w * energyMode v * unitMaxwellian v) +
      φ / thermalHeatCapacity * (dot3 v w' * energyMode v * unitMaxwellian v)) := i3.add i4
  simp only [e]
  rw [integral_add j1 j2, integral_add i1 i2, integral_add i3 i4, integral_const_mul,
    integral_const_mul, integral_const_mul]
  have h1 : ∫ v : Vec3, dot3 v w * dot3 v w' * unitMaxwellian v = dot3 w w' := gint_dot_mul w w'
  have h2 : ∫ v : Vec3, energyMode v * energyMode v * unitMaxwellian v = thermalHeatCapacity := gint_energy_sq
  have h3 : ∀ w : Vec3, ∫ v : Vec3, dot3 v w * energyMode v * unitMaxwellian v = 0 := gint_dot_energy
  rw [h1, h2, h3, h3]
  field_simp
  ring

/-! ### The initial integrand -/

section

variable {w w' : Vec3 → Vec3} {φ φ' : Vec3 → ℝ}

/-- `√M H(w, φ)` on phase space. -/
noncomputable def hydroIntegrand (w : Vec3 → Vec3) (φ : Vec3 → ℝ) (z : Vec3 × Vec3) : ℝ :=
  Real.sqrt (unitMaxwellian z.2) * hydroTest (w z.1) (φ z.1) z.2

lemma hydroIntegrand_eq_sum (z : Vec3 × Vec3) : hydroIntegrand w φ z =
    ∑ i : Fin 3, w z.1 i * (Real.sqrt (unitMaxwellian z.2) * z.2 i) +
      φ z.1 * (Real.sqrt (unitMaxwellian z.2) * (1 / thermalHeatCapacity * energyMode z.2)) := by
  simp only [hydroIntegrand, hydroTest, dot3, Fin.sum_univ_three]
  ring

lemma hydroIntegrand_memLp (hw : ∀ i, MemLp (fun x => w x i) 2 (volume : Measure Vec3))
    (hφ : MemLp φ 2 (volume : Measure Vec3)) : MemLp (hydroIntegrand w φ) 2 phaseVol := by
  rw [show hydroIntegrand w φ = _ from funext hydroIntegrand_eq_sum]
  exact (memLp_finsetSum _ fun i _ => memLp_mul_prod (hw i) (IsTame.coord i).memLp).add
    (memLp_mul_prod hφ (isTame_energyMode.const_mul (1 / thermalHeatCapacity)).memLp)

lemma integral_hydroIntegrand_mul (hw : ∀ i, MemLp (fun x => w x i) 2 (volume : Measure Vec3))
    (hφ : MemLp φ 2 (volume : Measure Vec3)) (hw' : ∀ i, MemLp (fun x => w' x i) 2 (volume : Measure Vec3))
    (hφ' : MemLp φ' 2 (volume : Measure Vec3)) :
    ∫ z, hydroIntegrand w φ z * hydroIntegrand w' φ' z ∂phaseVol =
      ∫ x : Vec3, (dot3 (w x) (w' x) + 1 / thermalHeatCapacity * (φ x * φ' x)) := by
  have hI : Integrable (fun z => hydroIntegrand w φ z * hydroIntegrand w' φ' z) phaseVol :=
    (hydroIntegrand_memLp hw hφ).integrable_mul (hydroIntegrand_memLp hw' hφ')
  rw [integral_prod _ hI]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => integral_hydro_mul (w x) (w' x) (φ x) (φ' x))

lemma integrable_initialCov (hw : ∀ i, MemLp (fun x => w x i) 2 (volume : Measure Vec3))
    (hφ : MemLp φ 2 (volume : Measure Vec3)) (hw' : ∀ i, MemLp (fun x => w' x i) 2 (volume : Measure Vec3))
    (hφ' : MemLp φ' 2 (volume : Measure Vec3)) :
    Integrable (fun x : Vec3 => dot3 (w x) (w' x) + 1 / thermalHeatCapacity * (φ x * φ' x)) := by
  refine Integrable.add ?_ ((hφ.integrable_mul hφ').const_mul _)
  unfold dot3
  exact integrable_finsetSum _ fun i _ => (hw i).integrable_mul (hw' i)

lemma integral_initialCov_self_le (hw : ∀ i, MemLp (fun x => w x i) 2 (volume : Measure Vec3))
    (hφ : MemLp φ 2 (volume : Measure Vec3)) {K : ℝ} (hK : ∀ i, ∫ x : Vec3, w x i ^ 2 ≤ K)
    (hKφ : ∫ x : Vec3, φ x ^ 2 ≤ K) :
    ∫ x : Vec3, (dot3 (w x) (w x) + 1 / thermalHeatCapacity * (φ x * φ x)) ≤ 4 * K := by
  have e : ∀ x, dot3 (w x) (w x) + 1 / thermalHeatCapacity * (φ x * φ x) =
      ∑ i : Fin 3, w x i ^ 2 + 1 / thermalHeatCapacity * φ x ^ 2 := fun x => by
    simp only [dot3, Fin.sum_univ_three]; ring
  have h0 : 0 ≤ ∫ x : Vec3, φ x ^ 2 := integral_nonneg fun x => sq_nonneg _
  simp only [e]
  rw [integral_add (integrable_finsetSum _ fun i _ => (hw i).integrable_sq) (hφ.integrable_sq.const_mul _),
    integral_finsetSum _ fun i _ => (hw i).integrable_sq, integral_const_mul, Fin.sum_univ_three]
  have h1 : 1 / thermalHeatCapacity * ∫ x : Vec3, φ x ^ 2 ≤ ∫ x : Vec3, φ x ^ 2 := by
    refine mul_le_of_le_one_left h0 ?_
    unfold thermalHeatCapacity; norm_num
  linarith [hK 0, hK 1, hK 2]

lemma hydroIntegrand_comb (a b : ℝ) :
    hydroIntegrand (fun x i => a * w x i + b * w' x i) (fun x => a * φ x + b * φ' x) =
      fun z => a * hydroIntegrand w φ z + b * hydroIntegrand w' φ' z := by
  funext z
  simp only [hydroIntegrand_eq_sum, Fin.sum_univ_three]
  ring

end

end HardSphereFluctuations.Proofs.Fluctuation.FluidFeaturesAux
