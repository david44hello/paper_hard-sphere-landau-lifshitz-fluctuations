-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Fluctuation.Setting
public import HardSphereFluctuations.Proofs.Fluctuation.StrongError.Difference
import HardSphereFluctuations.Proofs.Background.SobolevAlgebra

@[expose] public section

/-!
# The energy estimate for the error of an approximate solution

Let `a` be an energy solution with a small source, `h` one without source, and `Q a = κ χ`. If `a` is close to `h₀`,
then so is `h`, and `κ⁻¹ Q h` is close to `χ` in `L²([0, t], V_ϖ)`.
-/

namespace HardSphereFluctuations.Proofs.Fluctuation.StrongErrorAux

open scoped BigOperators ENNReal
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Spaces
open HardSphereFluctuations.Lemma62.Assembly
open HardSphereFluctuations.Lemma62.Operators HardSphereFluctuations.Lemma62.EnergySpaces
open HardSphereFluctuations.Lemma62.FunctionSolutions
open HardSphereFluctuations.Lemma62.FunctionSolutions.FieldFeaturesAux
open HardSphereFluctuations.Lemma62.FunctionSolutions.DataRepresentationAux

/-! ### Measurability of the leading term -/

theorem continuous_sobolevCurve {t : ℝ} {c : ℝ → Vec3 → ℝ} (hc : IsSobolevCurve t c) {s : ℝ}
    (hs : s ∈ Icc 0 t) : Continuous (c s) := by
  obtain ⟨U, -, hU⟩ := hc 2
  have e : c s = fun x => (U s).eval x := funext fun x => (hU s hs x).symm
  rw [e]
  exact (Background.continuous_eval le_rfl).comp (continuous_const.prodMk continuous_id)

theorem measurable_leadingTerm {ν D t : ℝ} {u : ℝ → Vec3 → Vec3} {θ : ℝ → Vec3 → ℝ} {w₁ : Vec3 → Vec3}
    {φ₁ : Vec3 → ℝ} {z : BackwardPair} (hz : IsBackwardFluid ν D u θ t w₁ φ₁ z) {s : ℝ} (hs : s ∈ Icc 0 t) :
    Measurable (Function.uncurry (leadingTerm z s)) := by
  have hw : ∀ i, Continuous fun x : Vec3 => z.w s x i := fun i =>
    continuous_sobolevCurve (hz.sobolev_w i) hs
  have hφ : Continuous (z.φ s) := continuous_sobolevCurve hz.sobolev_φ hs
  have e : Function.uncurry (leadingTerm z s) = fun p : Vec3 × Vec3 =>
      (∑ i : Fin 3, p.2 i * z.w s p.1 i) +
        ((∑ i : Fin 3, p.2 i * p.2 i) - 5) / 2 * z.φ s p.1 / thermalHeatCapacity := rfl
  rw [e]
  have h1 : ∀ i : Fin 3, Continuous fun p : Vec3 × Vec3 => p.2 i := fun i => by fun_prop
  refine Continuous.measurable ?_
  exact (continuous_finsetSum _ fun i _ => (h1 i).mul ((hw i).comp continuous_fst)).add
    (((((continuous_finsetSum _ fun i _ => (h1 i).mul (h1 i)).sub continuous_const).div_const 2).mul
      (hφ.comp continuous_fst)).div_const _)

/-! ### The microscopic part -/

/-- `Q Q u = Q u` in `L²(M dx dv)`. -/
theorem QL_idem (u : HW unitMaxwellian) : QL niceW_M (QL niceW_M u) = QL niceW_M u := by
  rw [QL_apply niceW_M (QL niceW_M u), PL_QL, sub_zero]

/-- `Q (κ⁻¹ h - χ) = -κ⁻¹ Q (a - h)` if `Q a = κ χ`. -/
theorem projOrth_rescaled {κ : ℝ} (hκ : κ ≠ 0) {a h χ : Vec3 → Vec3 → ℝ} {u w : HW unitMaxwellian}
    (hu : (u : Vec3 × Vec3 → ℝ) =ᵐ[phM] Function.uncurry a)
    (hw : (w : Vec3 × Vec3 → ℝ) =ᵐ[phM] Function.uncurry h) (hχ : ∀ x v, projOrthXV a x v = κ * χ x v) :
    Function.uncurry (projOrthXV fun x v => κ⁻¹ * h x v - χ x v) =ᵐ[phM]
      Function.uncurry fun x v => -κ⁻¹ * projOrthXV (fun x v => a x v - h x v) x v := by
  have hc := continuous_unitMaxwellian
  have hp := unitMaxwellian_pos
  have e : QL niceW_M (κ⁻¹ • w - κ⁻¹ • QL niceW_M u) = (-κ⁻¹) • QL niceW_M (u - w) := by
    rw [map_sub, map_smul, map_smul, map_sub, QL_idem]
    module
  have h1 : ((κ⁻¹ • w - κ⁻¹ • QL niceW_M u : HW unitMaxwellian) : Vec3 × Vec3 → ℝ) =ᵐ[phM]
      Function.uncurry fun x v => κ⁻¹ * h x v - χ x v := by
    filter_upwards [coe_sub_ae hc hp (κ⁻¹ • w) (κ⁻¹ • QL niceW_M u), coe_smul_ae hc hp κ⁻¹ w,
      coe_smul_ae hc hp κ⁻¹ (QL niceW_M u), hw, QL_coe_of niceW_M hu] with p e1 e2 e3 e4 e5
    rw [e1, e2, e3, e4, e5, hχ, inv_mul_cancel_left₀ hκ]
    rfl
  have h2 := QL_coe_of niceW_M (U := fun x v => κ⁻¹ * h x v - χ x v) h1
  have h3 := QL_coe_of niceW_M (U := fun x v => a x v - h x v) (class_sub hc hp hu hw)
  rw [e] at h2
  filter_upwards [h2, h3, coe_smul_ae hc hp (-κ⁻¹) (QL niceW_M (u - w))] with p e1 e2 e3
  exact e1.symm.trans (e3.trans (congrArg (-κ⁻¹ * ·) e2))

/-- The microscopic error is controlled by the dissipation of `a - h`. -/
theorem micro_sq_le {κ δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ) {a h χ : Vec3 → Vec3 → ℝ}
    (ha : Measurable (Function.uncurry a)) (hh : Measurable (Function.uncurry h))
    (hEa : adjointEnergy δ a < ⊤) (hEh : adjointEnergy δ h < ⊤) (hχ : ∀ x v, projOrthXV a x v = κ * χ x v) :
    weightedSqNorm (fun v => collisionFreq v * halfMaxwellian v)
        (projOrthXV fun x v => κ⁻¹ * h x v - χ x v) ≤
      ENNReal.ofReal δ⁻¹ * (ENNReal.ofReal (κ ^ 2)⁻¹ * adjointDissipation δ fun x v => a x v - h x v) := by
  obtain ⟨u, -, hu, -, -⟩ := exists_energy_classes hδ ha hEa
  obtain ⟨w, -, hw, -, -⟩ := exists_energy_classes hδ hh hEh
  rw [weightedSqNorm_congr (projOrth_rescaled hκ.ne' hu hw hχ), weightedSqNorm_const_mul, neg_sq, inv_pow,
    mul_left_comm]
  refine mul_le_mul_right ?_ _
  have h1 : ENNReal.ofReal δ * weightedSqNorm (fun v => collisionFreq v * halfMaxwellian v)
      (projOrthXV fun x v => a x v - h x v) ≤ adjointDissipation δ fun x v => a x v - h x v := le_add_self
  refine le_trans (le_of_eq ?_) (mul_le_mul_right h1 _)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.mpr hδ).le, inv_mul_cancel₀ hδ.ne', ENNReal.ofReal_one,
    one_mul]

/-! ### The comparison -/

section compare

variable {T B δ κ₀ C₀ κ t K : ℝ} {F g R a h h₀ χ : ℝ → Vec3 → Vec3 → ℝ} {f : Vec3 → Vec3 → ℝ}

/-- The energy estimate for the difference `a - h`. -/
theorem difference_estimate (hκ : 0 < κ) (hκle : κ ≤ κ₀) (hδ : 0 < δ) (hC₀ : 0 < C₀)
    (hE : EnergyEstimate T B δ κ₀ C₀) (hF : IsTheorem41Background T B B κ F g) (ht : 0 < t) (htT : t ≤ T)
    (hK : 0 ≤ K) (ha : IsEnergySolution κ t δ F (a t) R a) (hh : IsEnergySolution κ t δ F f 0 h)
    (hf : Measurable (Function.uncurry f)) (hR : IsMeasurableOn t R)
    (hcost : adjointSourceCost κ t R ≤ ENNReal.ofReal K)
    (hterm : adjointEnergy δ (fun x v => a t x v - f x v) ≤ ENNReal.ofReal K) :
    (⨆ s ∈ Icc (0 : ℝ) t, adjointEnergy δ fun x v => a s x v - h s x v) +
        ENNReal.ofReal (κ ^ 2)⁻¹ * ∫⁻ s in Icc (0 : ℝ) t, adjointDissipation δ (fun x v => a s x v - h s x v) ≤
      ENNReal.ofReal (2 * C₀ * K) := by
  have h0 : adjointSourceCost κ t 0 < ⊤ := by
    rw [adjointSourceCost_zero]
    exact ENNReal.zero_lt_top
  have hm0 : IsMeasurableOn t 0 := measurable_const (a := (0 : ℝ))
  have hs := energySolution_sub hκ hδ htT hF hR hm0
    (hcost.trans_lt ENNReal.ofReal_lt_top) h0 ha hh
  have e : (fun s x v => R s x v - (0 : ℝ → Vec3 → Vec3 → ℝ) s x v) = R := by
    funext s x v
    exact sub_zero _
  rw [e] at hs
  have hm : Measurable (Function.uncurry fun x v => a t x v - f x v) :=
    (measurable_slice ha.measurable ⟨ht.le, le_rfl⟩).sub hf
  refine (hE κ hκ hκle F g hF t ht htT _ R _ hm hR hs).trans
    ((mul_le_mul_right (add_le_add hterm hcost) _).trans (le_of_eq ?_))
  rw [← ENNReal.ofReal_add hK hK, ← ENNReal.ofReal_mul hC₀.le]
  congr 1
  ring

/-- If `a` is close to `h₀`, then so is `h`, and `κ⁻¹ Q h` is close to `χ`. -/
theorem compare_solutions (hκ : 0 < κ) (hκle : κ ≤ κ₀) (hδ : 0 < δ) (hC₀ : 0 < C₀)
    (hE : EnergyEstimate T B δ κ₀ C₀) (hF : IsTheorem41Background T B B κ F g) (ht : 0 < t) (htT : t ≤ T)
    (hK : 0 ≤ K) (ha : IsEnergySolution κ t δ F (a t) R a) (hh : IsEnergySolution κ t δ F f 0 h)
    (hR : IsMeasurableOn t R) (hcost : adjointSourceCost κ t R ≤ ENNReal.ofReal K)
    (h₀m : ∀ s ∈ Icc 0 t, Measurable (Function.uncurry (h₀ s))) (h₀t : h₀ t = f)
    (happ : ∀ s ∈ Icc 0 t, adjointEnergy δ (fun x v => a s x v - h₀ s x v) ≤ ENNReal.ofReal K)
    (hχ : ∀ s ∈ Icc 0 t, ∀ x v, projOrthXV (a s) x v = κ * χ s x v) :
    (∀ s ∈ Icc 0 t, adjointEnergy δ (fun x v => h s x v - h₀ s x v) ≤ ENNReal.ofReal ((2 + 4 * C₀) * K)) ∧
      ∫⁻ s in Icc 0 t, weightedSqNorm (fun v => collisionFreq v * halfMaxwellian v)
          (projOrthXV fun x v => κ⁻¹ * h s x v - χ s x v) ≤ ENNReal.ofReal (2 * C₀ * δ⁻¹ * K) := by
  have htt : t ∈ Icc 0 t := ⟨ht.le, le_rfl⟩
  have key := difference_estimate hκ hκle hδ hC₀ hE hF ht htT hK ha hh (h₀t ▸ h₀m t htt) hR hcost
    (h₀t ▸ happ t htt)
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  refine ⟨fun s hs => ?_, ?_⟩
  · have k1 : adjointEnergy δ (fun x v => a s x v - h s x v) ≤ ENNReal.ofReal (2 * C₀ * K) :=
      ((le_iSup₂ (f := fun s (_ : s ∈ Icc (0 : ℝ) t) => adjointEnergy δ fun x v => a s x v - h s x v) s hs).trans
        le_self_add).trans key
    have ma := measurable_slice ha.measurable hs
    have e : (fun x v => h s x v - h₀ s x v) =
        fun x v => (a s x v - h₀ s x v) - (a s x v - h s x v) := by
      funext x v
      ring
    rw [e]
    refine (energy_sub_le (h := fun x v => a s x v - h₀ s x v) (k := fun x v => a s x v - h s x v) hδ
      (ma.sub (h₀m s hs)) (ma.sub (measurable_slice hh.measurable hs))
      ((happ s hs).trans_lt ENNReal.ofReal_lt_top) (k1.trans_lt ENNReal.ofReal_lt_top)).trans
      ((add_le_add (mul_le_mul_right (happ s hs) _) (mul_le_mul_right k1 _)).trans (le_of_eq ?_))
    rw [h2, ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul zero_le_two,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  · have k1 := (setLIntegral_mono' (μ := volume) measurableSet_Icc fun s hs => micro_sq_le (χ := χ s) hκ hδ
      (measurable_slice ha.measurable hs) (measurable_slice hh.measurable hs) (ha.energy_lt_top s hs)
      (hh.energy_lt_top s hs) (hχ s hs))
    refine k1.trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right (le_add_self.trans key) _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (inv_pos.mpr hδ).le]
    congr 1
    ring

end compare

end HardSphereFluctuations.Proofs.Fluctuation.StrongErrorAux
