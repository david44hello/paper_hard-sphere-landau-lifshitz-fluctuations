-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.FluctuatingFluid
public import HardSphereFluctuations.Proofs.Volume.Setting
public import HardSphereFluctuations.Proofs.Volume.RegularFlow.Dilation
public import HardSphereFluctuations.Proofs.Volume.RegularFlow.Growth
import Mathlib.Tactic

@[expose] public section

/-!
# The rescaled cutoff solution satisfies [O, Assumption 1.1]

The initial density (4.3) is `M(v)` times a polynomial in `v` with smooth coefficients, and the factor
`1 + κ a₀ + κ² a₀² / 2` is at least `1/2`. So `ρ_R F_κ(0)` is smooth in `(x, v)`, nonnegative, not zero, and of bounded support
in `x`.
-/

namespace HardSphereFluctuations.Proofs.Volume

open scoped BigOperators ContDiff
open MeasureTheory Set

/-- The factor in (4.3) is at least `1/2`. -/
lemma half_le_secondOrderFactor (κ a : ℝ) : 1 / 2 ≤ secondOrderFactor κ a := by
  unfold secondOrderFactor
  nlinarith [sq_nonneg (κ * a + 1)]

variable {κ T R : ℝ} {ρ : Vec3 → ℝ} {F₀ : Vec3 → Vec3 → ℝ} {u₀ : Vec3 → Vec3} {θ₀ : Vec3 → ℝ}

theorem contDiff_cutoffDatum (hρ : IsCutoffProfile ρ) (hu : ContDiff ℝ ∞ u₀) (hθ : ContDiff ℝ ∞ θ₀)
    (h0 : ∀ x v, F₀ x v = unitMaxwellian v * secondOrderFactor κ (hydroAmplitude (u₀ x) (θ₀ x) v)) :
    ContDiff ℝ ∞ fun z : Phase => cutoffDatum ρ R F₀ z.1 z.2 := by
  have hv : ∀ i : Fin 3, ContDiff ℝ ∞ fun z : Phase => z.2 i := fun i =>
    contDiff_pi.mp (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : Phase → Vec3)) i
  have hn : ContDiff ℝ ∞ fun z : Phase => normSq3 z.2 := by
    unfold normSq3 dot3
    exact ContDiff.sum fun i _ => (hv i).mul (hv i)
  have hui : ∀ i : Fin 3, ContDiff ℝ ∞ fun z : Phase => u₀ z.1 i := fun i =>
    contDiff_pi.mp (hu.comp (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : Phase → Vec3))) i
  have hM : ContDiff ℝ ∞ fun z : Phase => unitMaxwellian z.2 := by
    unfold unitMaxwellian
    exact contDiff_const.mul (Real.contDiff_exp.comp (hn.neg.div_const 2))
  have ha : ContDiff ℝ ∞ fun z : Phase => hydroAmplitude (u₀ z.1) (θ₀ z.1) z.2 := by
    unfold hydroAmplitude energyMode dot3
    exact (ContDiff.sum fun i _ => (hui i).mul (hv i)).add
      ((hθ.comp contDiff_fst).mul ((hn.sub contDiff_const).div_const 2))
  have hS : ContDiff ℝ ∞ fun z : Phase => secondOrderFactor κ (hydroAmplitude (u₀ z.1) (θ₀ z.1) z.2) := by
    unfold secondOrderFactor
    exact (contDiff_const.add (contDiff_const.mul ha)).add (contDiff_const.mul (ha.pow 2))
  have hcut : ContDiff ℝ ∞ fun z : Phase => cutoffAt ρ R z.1 := by
    unfold cutoffAt
    exact hρ.smooth.comp (by fun_prop : ContDiff ℝ ∞ fun z : Phase => R⁻¹ • z.1)
  have e : (fun z : Phase => cutoffDatum ρ R F₀ z.1 z.2) = fun z => cutoffAt ρ R z.1 *
      (unitMaxwellian z.2 * secondOrderFactor κ (hydroAmplitude (u₀ z.1) (θ₀ z.1) z.2)) :=
    funext fun z => by rw [cutoffDatum, h0]
  rw [e]
  exact hcut.mul (hM.mul hS)

namespace RegularFlowAux

/-- The datum vanishes for `|x| ≥ 2 R`. -/
lemma cutoffDatum_eq_zero (hR : 0 < R) (hρ : IsCutoffProfile ρ) {x : Vec3} (hx : 2 * R ≤ norm3 x) (v : Vec3) :
    cutoffDatum ρ R F₀ x v = 0 := by
  have h1 : 2 ≤ norm3 (R⁻¹ • x) := by
    rw [norm3_dilation (inv_pos.mpr hR), le_inv_mul_iff₀ hR]
    linarith
  rw [cutoffDatum, cutoffAt, hρ.eq_zero _ h1, zero_mul]

/-- The rescaled datum vanishes for `|y| ≥ 2 R l`. -/
lemma scaledDatum_eq_zero {l : ℝ} (hl : 0 < l) (hR : 0 < R) (hρ : IsCutoffProfile ρ) {y : Vec3}
    (hy : l * (2 * R) ≤ norm3 y) (v : Vec3) : scaledDatum κ l (cutoffDatum ρ R F₀) y v = 0 := by
  have h1 : 2 * R ≤ norm3 (l⁻¹ • y) := by
    rw [norm3_dilation (inv_pos.mpr hl), le_inv_mul_iff₀ hl]
    exact hy
  rw [scaledDatum, cutoffDatum_eq_zero hR hρ h1, mul_zero]

/-- The datum has the exponent `-1/4` on compact sets. -/
lemma growthOn_scaledDatum {s : Set Vec3} (hs : IsCompact s) (l : ℝ) (hρ : IsCutoffProfile ρ) (hu : ContDiff ℝ ∞ u₀)
    (hθ : ContDiff ℝ ∞ θ₀)
    (h0 : ∀ x v, F₀ x v = unitMaxwellian v * secondOrderFactor κ (hydroAmplitude (u₀ x) (θ₀ x) v)) :
    GrowthOn s (-(1 / 4)) (scaledDatum κ l (cutoffDatum ρ R F₀)) := by
  have hd : ContDiff ℝ ∞ fun y : Vec3 => l⁻¹ • y := by fun_prop
  have hw : ContDiff ℝ ∞ fun y : Vec3 => (κ * l)⁻¹ * cutoffAt ρ R (l⁻¹ • y) := by
    unfold cutoffAt
    exact contDiff_const.mul (hρ.smooth.comp (by fun_prop : ContDiff ℝ ∞ fun y : Vec3 => R⁻¹ • l⁻¹ • y))
  have e : scaledDatum κ l (cutoffDatum ρ R F₀) = fun y v => (κ * l)⁻¹ * cutoffAt ρ R (l⁻¹ • y) *
      (unitMaxwellian v * secondOrderFactor κ (hydroAmplitude (u₀ (l⁻¹ • y)) (θ₀ (l⁻¹ • y)) v)) := by
    funext y v
    rw [scaledDatum, cutoffDatum, h0, mul_assoc]
  rw [e]
  exact growthOn_fluidDatum hs κ hw (hu.comp hd) (hθ.comp hd)

lemma growthOn_cutoffDatum {s : Set Vec3} (hs : IsCompact s) (hρ : IsCutoffProfile ρ) (hu : ContDiff ℝ ∞ u₀)
    (hθ : ContDiff ℝ ∞ θ₀)
    (h0 : ∀ x v, F₀ x v = unitMaxwellian v * secondOrderFactor κ (hydroAmplitude (u₀ x) (θ₀ x) v)) :
    GrowthOn s (-(1 / 4)) (cutoffDatum ρ R F₀) := by
  have hw : ContDiff ℝ ∞ fun x : Vec3 => cutoffAt ρ R x := by
    unfold cutoffAt
    exact hρ.smooth.comp (by fun_prop : ContDiff ℝ ∞ fun x : Vec3 => R⁻¹ • x)
  have e : cutoffDatum ρ R F₀ = fun x v => cutoffAt ρ R x *
      (unitMaxwellian v * secondOrderFactor κ (hydroAmplitude (u₀ x) (θ₀ x) v)) := by
    funext x v
    rw [cutoffDatum, h0]
  rw [e]
  exact growthOn_fluidDatum hs κ hw hu hθ

lemma unitMaxwellian_pos' (v : Vec3) : 0 < unitMaxwellian v :=
  mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)

lemma fluidDatum_pos
    (h0 : ∀ x v, F₀ x v = unitMaxwellian v * secondOrderFactor κ (hydroAmplitude (u₀ x) (θ₀ x) v)) (x v : Vec3) :
    0 < F₀ x v := by
  rw [h0]
  exact mul_pos (unitMaxwellian_pos' v) (lt_of_lt_of_le (by norm_num) (half_le_secondOrderFactor κ _))

lemma cutoffDatum_nonneg (hρ : IsCutoffProfile ρ)
    (h0 : ∀ x v, F₀ x v = unitMaxwellian v * secondOrderFactor κ (hydroAmplitude (u₀ x) (θ₀ x) v)) (x v : Vec3) :
    0 ≤ cutoffDatum ρ R F₀ x v :=
  mul_nonneg (hρ.nonneg _) (fluidDatum_pos h0 x v).le

/-- The datum is positive at the origin of phase space. -/
lemma cutoffDatum_zero_pos (hρ : IsCutoffProfile ρ)
    (h0 : ∀ x v, F₀ x v = unitMaxwellian v * secondOrderFactor κ (hydroAmplitude (u₀ x) (θ₀ x) v)) :
    0 < cutoffDatum ρ R F₀ 0 0 := by
  have h1 : norm3 0 ≤ 1 := by simp [norm3, normSq3, dot3]
  rw [cutoffDatum, cutoffAt, smul_zero, hρ.eq_one 0 h1, one_mul]
  exact fluidDatum_pos h0 0 0

/-- A bound `A e^{-γ |v|²}` with `2 β ≤ γ` gives the bound in [O, (1.6)]. -/
lemma exp_mul_le_of_gaussian {β γ A c : ℝ} (hβ : 2 * β ≤ γ) (hc : 0 ≤ c) {v : Vec3} {a : ℝ} (ha0 : 0 ≤ a)
    (ha : a ≤ A * Real.exp (-(γ * normSq3 v))) : Real.exp (2 * β * normSq3 v) * (c * a) ≤ c * A := by
  have hA : 0 ≤ A := nonneg_of_mul_nonneg_left (ha0.trans ha) (Real.exp_pos _)
  have hn : 0 ≤ normSq3 v := by
    unfold normSq3 dot3
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  have h1 : Real.exp (2 * β * normSq3 v) * Real.exp (-(γ * normSq3 v)) ≤ 1 := by
    rw [← Real.exp_add]
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  calc Real.exp (2 * β * normSq3 v) * (c * a)
      ≤ Real.exp (2 * β * normSq3 v) * (c * (A * Real.exp (-(γ * normSq3 v)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha hc) (Real.exp_pos _).le
    _ = c * A * (Real.exp (2 * β * normSq3 v) * Real.exp (-(γ * normSq3 v))) := by ring
    _ ≤ c * A * 1 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hc hA)
    _ = c * A := mul_one _

end RegularFlowAux

open RegularFlowAux

/-- The mass of the cloud is finite and positive. -/
theorem cloudMass_pos (hR : 0 < R) (hρ : IsCutoffProfile ρ) (hu : ContDiff ℝ ∞ u₀) (hθ : ContDiff ℝ ∞ θ₀)
    (h0 : ∀ x v, F₀ x v = unitMaxwellian v * secondOrderFactor κ (hydroAmplitude (u₀ x) (θ₀ x) v)) :
    Integrable (fun z : Phase => cutoffDatum ρ R F₀ z.1 z.2) ∧ 0 < cloudMass (cutoffDatum ρ R F₀) := by
  have hc : Continuous fun z : Phase => cutoffDatum ρ R F₀ z.1 z.2 := (contDiff_cutoffDatum hρ hu hθ h0).continuous
  have hi : Integrable fun z : Phase => cutoffDatum ρ R F₀ z.1 z.2 :=
    (growthOn_cutoffDatum (isCompact_norm3_le (2 * R)) hρ hu hθ h0).integrable
      (fun x v hx => cutoffDatum_eq_zero hR hρ hx v) hc
  exact ⟨hi, integral_pos_of_integrable_nonneg_nonzero (x := (0 : Phase)) hc hi
    (fun z => cutoffDatum_nonneg hρ h0 z.1 z.2) (cutoffDatum_zero_pos hρ h0).ne'⟩

/-- [O, Assumption 1.1] on `[0, l T / κ]` for `f₀ = (κ l)⁻¹ F_{κ,R,0}(y / l, v)` and the rescaled solution `F_{κ,R}`. -/
theorem scaledFlow_isRegular (hκ : 0 < κ) (hT : 0 < T) (hR : 0 < R) (hρ : IsCutoffProfile ρ) (hu : ContDiff ℝ ∞ u₀)
    (hθ : ContDiff ℝ ∞ θ₀)
    (h0 : ∀ x v, F₀ x v = unitMaxwellian v * secondOrderFactor κ (hydroAmplitude (u₀ x) (θ₀ x) v))
    {F : ℝ → Vec3 → Vec3 → ℝ} (hF : IsClassicalBoltzmannSolution κ T F) (hinit : F 0 = cutoffDatum ρ R F₀) {γ A : ℝ}
    (hγ : 0 < γ) (hG : IsGaussianDensity T γ A F) :
    ∃ β : ℝ, IsRegularBoltzmannFlow β (cloudScale κ (F 0) * (T / κ)) (scaledDatum κ (cloudScale κ (F 0)) (F 0))
      (scaledFlow κ (cloudScale κ (F 0)) F) := by
  have hm : 0 < cloudMass (cutoffDatum ρ R F₀) := (cloudMass_pos hR hρ hu hθ h0).2
  rw [hinit]
  set l : ℝ := cloudScale κ (cutoffDatum ρ R F₀) with hldef
  have hl : 0 < l := cloudScale_pos hκ hm
  have hc : 0 ≤ (κ * l)⁻¹ := by positivity
  have hβ : 2 * min (γ / 2) (1 / 8) ≤ γ := by linarith [min_le_left (γ / 2) (1 / 8 : ℝ)]
  have hβ' : 2 * min (γ / 2) (1 / 8) ≤ 1 / 4 := by linarith [min_le_right (γ / 2) (1 / 8 : ℝ)]
  have htime : ∀ τ ∈ Icc 0 (l * (T / κ)), κ / l * τ ∈ Icc 0 T := fun τ hτ => scaled_time_mem hκ hl hτ
  refine ⟨min (γ / 2) (1 / 8), lt_min (by positivity) (by norm_num), by positivity, ?_, fun y v => ?_, ?_, ?_,
    classical_scaledFlow hκ hl hF, ?_, fun τ hτ y v => ?_, (κ * l)⁻¹ * A, fun τ hτ y v => ?_⟩
  · exact contDiff_const.mul ((contDiff_cutoffDatum hρ hu hθ h0).comp
      (by fun_prop : ContDiff ℝ ∞ fun z : Phase => ((l⁻¹ • z.1, z.2) : Phase)))
  · exact mul_nonneg hc (cutoffDatum_nonneg hρ h0 _ _)
  · rw [integral_scaledDatum hl]
    have h1 : cloudMass (cutoffDatum ρ R F₀) * l ^ 2 = κ := cloudMass_mul_scale_sq hκ hm
    calc (κ * l)⁻¹ * (l ^ 3 * cloudMass (cutoffDatum ρ R F₀))
        = κ⁻¹ * (cloudMass (cutoffDatum ρ R F₀) * l ^ 2) := by field_simp
      _ = 1 := by rw [h1, inv_mul_cancel₀ hκ.ne']
  · exact (growthOn_scaledDatum (isCompact_norm3_le (l * (2 * R))) l hρ hu hθ h0).lattice_decay
      (fun y v hy => scaledDatum_eq_zero hl hR hρ hy v) hβ'
  · funext y v
    rw [scaledFlow, mul_zero, hinit, scaledDatum]
  · exact mul_nonneg hc (hG.nonneg _ (htime τ hτ) _ _)
  · exact exp_mul_le_of_gaussian hβ hc (hG.nonneg _ (htime τ hτ) _ _) (hG.bound _ (htime τ hτ) _ _)

end HardSphereFluctuations.Proofs.Volume
