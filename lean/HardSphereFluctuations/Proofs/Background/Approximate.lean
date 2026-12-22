-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Background.Approximate.Fields
public import HardSphereFluctuations.Proofs.Background.Approximate.Kernel
public import HardSphereFluctuations.Proofs.Background.CollisionBounds
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

@[expose] public section

/-!
# The approximate solution `g^app = √M (a + κ b)`

The mass flux in `b` is taken as `d = D ∇θ - u θ`. It has the divergence `∂_t θ`, which is all that the
solvability condition asks. So no projection on solenoidal fields is needed.
-/

namespace HardSphereFluctuations.Proofs.Background

open scoped BigOperators ZeroAtInfty
open MeasureTheory Set

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {A : SpaceAlgebra H} {ν D T : ℝ}

/-- `√M a`. -/
noncomputable def FluidCurves.first (Φ : FluidCurves A ν D T) (t : ℝ) (v : Vec3) : H :=
  Real.sqrt (unitMaxwellian v) • Φ.amp t v

/-- `√M ∂_t a`. -/
noncomputable def FluidCurves.firstT (Φ : FluidCurves A ν D T) (t : ℝ) (v : Vec3) : H :=
  Real.sqrt (unitMaxwellian v) • (∑ i : Fin 3, v i • Φ.Ut i t + energyMode v • Φ.Θt t)

/-- `√M ∂_k a`. -/
noncomputable def FluidCurves.firstX (Φ : FluidCurves A ν D T) (t : ℝ) (v : Vec3) (k : Fin 3) : H :=
  Real.sqrt (unitMaxwellian v) • (∑ i : Fin 3, v i • Φ.Ux i t k + energyMode v • Φ.Θx t k)

/-- The mass flux `d = D ∇θ - u θ`. -/
noncomputable def FluidCurves.massFlux (Φ : FluidCurves A ν D T) (i : Fin 3) (t : ℝ) : H :=
  D • Φ.Θx t i - A.mul (Φ.U i t) (Φ.Θ t)

/-- `√M b` with `b = a²/2 - L⁻¹(v · ∇a) + d · v + p - |u|²/2 - (c/2) θ²`, where
`√M L⁻¹(v · ∇a) = χA : ∇u + χJ · ∇θ`. -/
noncomputable def FluidCurves.second (Φ : FluidCurves A ν D T) (χA : Fin 3 → Fin 3 → Vec3 → ℝ)
    (χJ : Fin 3 → Vec3 → ℝ) (t : ℝ) (v : Vec3) : H :=
  Real.sqrt (unitMaxwellian v) •
      ((1 / 2 : ℝ) • A.mul (Φ.amp t v) (Φ.amp t v) + ∑ i : Fin 3, v i • Φ.massFlux i t + Φ.P t -
        (1 / 2 : ℝ) • ∑ i : Fin 3, A.mul (Φ.U i t) (Φ.U i t) -
        (thermalHeatCapacity / 2) • A.mul (Φ.Θ t) (Φ.Θ t)) -
    ∑ i : Fin 3, ∑ j : Fin 3, χA i j v • Φ.Ux j t i - ∑ i : Fin 3, χJ i v • Φ.Θx t i

/-- `f(t, v)` is a continuous path in `Y` on `[0, T]`. -/
def IsPathInY (T : ℝ) (f : ℝ → Vec3 → H) : Prop :=
  ∃ F : ℝ → VelY H, ContinuousOn F (Icc 0 T) ∧ ∀ t ∈ Icc 0 T, ∀ v : Vec3, velFn (F t) v = f t v

/-- A product `φ(v) c(t)` with `φ` continuous and rapidly decreasing and `c` continuous is a path in `Y`. -/
theorem isPathInY_smul {φ : Vec3 → ℝ} (hφ : Continuous φ) (hφb : ∃ C : ℝ, ∀ v, weightM v ^ 5 * |φ v| ≤ C)
    {c : ℝ → H} (hc : ContinuousOn c (Icc 0 T)) : IsPathInY T (fun t v => φ v • c t) := by
  obtain ⟨C, hC⟩ := hφb
  exact ApproximateAux.path_smul_of_bound hφ hC hc

/-- A path in `Y` that is space-time `C¹` at every `v` and solves the transport equation with the damping
`κ⁻² λ` and the source `S` satisfies Duhamel's formula. -/
theorem duhamel_of_c1 [CompleteSpace H] (A : SpaceAlgebra H) {κ T : ℝ} (hκ : 0 < κ) {G : ℝ → VelY H}
    {ft : ℝ → Vec3 → H} {fx : ℝ → Vec3 → Fin 3 → H} {S : ℝ → Vec3 → H}
    (hc1 : ∀ v, IsSpaceTimeC1 A T (fun t => velFn (G t) v) (fun t => ft t v) (fun t => fx t v))
    (heq : ∀ t ∈ Icc 0 T, ∀ v, ft t v + κ⁻¹ • ∑ k : Fin 3, v k • fx t v k +
      ((κ ^ 2)⁻¹ * collisionFreq v) • velFn (G t) v = S t v) :
    IsDuhamel A κ T (G 0) S G := by
  have _ := hκ
  intro t ht v
  have h := ApproximateAux.duhamel_curve (κ := κ) (μ := (κ ^ 2)⁻¹ * collisionFreq v) v ht.1 ht.2 (hc1 v)
    fun r hr => heq r hr v
  have e : ∀ r : ℝ, -((κ ^ 2)⁻¹ * collisionFreq v * r) = -(collisionFreq v * r / κ ^ 2) := fun r => by ring
  simpa only [e] using h

namespace ApproximateAux

/-- `√M b` is the profile `secondProf`. -/
lemma second_eq (Φ : FluidCurves A ν D T) (χA : Fin 3 → Fin 3 → Vec3 → ℝ) (χJ : Fin 3 → Vec3 → ℝ)
    (t : ℝ) (v : Vec3) : Φ.second χA χJ t v = secondProf Φ χA χJ t v := by
  have h : A.mul (Φ.amp t v) (Φ.amp t v) =
      ∑ α, ∑ β, (mode α v * mode β v) • A.mul (coef Φ α t) (coef Φ β t) := by
    rw [amp_eq]; exact mul_ampl _ _ v
  have h1 : ∑ α, ∑ β, (Real.sqrt (unitMaxwellian v) * (mode α v * mode β v)) •
        ((1 / 2 : ℝ) • A.mul (coef Φ α t) (coef Φ β t)) =
      Real.sqrt (unitMaxwellian v) • ((1 / 2 : ℝ) •
        ∑ α, ∑ β, (mode α v * mode β v) • A.mul (coef Φ α t) (coef Φ β t)) := by
    simp only [Finset.smul_sum]
    exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by module
  have h2 : ∑ i : Fin 3, (Real.sqrt (unitMaxwellian v) * v i) • (D • Φ.Θx t i - A.mul (Φ.U i t) (Φ.Θ t)) =
      Real.sqrt (unitMaxwellian v) • ∑ i : Fin 3, v i • Φ.massFlux i t := by
    simp only [Finset.smul_sum, mul_smul, FluidCurves.massFlux]
  unfold FluidCurves.second secondProf prof
  rw [h, h1, h2]
  module

lemma first_eq (Φ : FluidCurves A ν D T) (t : ℝ) :
    Φ.first t = fun v => Real.sqrt (unitMaxwellian v) • ampl (fun α => coef Φ α t) v :=
  funext fun v => by rw [FluidCurves.first, amp_eq, ampl]

lemma firstT_eq (Φ : FluidCurves A ν D T) (t : ℝ) (v : Vec3) :
    Φ.firstT t v = Real.sqrt (unitMaxwellian v) • ∑ α, mode α v • coefT Φ α t := by
  rw [FluidCurves.firstT, ampT_eq]

lemma sqrtM_sum (c : Option (Fin 3) → H) (v : Vec3) : Real.sqrt (unitMaxwellian v) • ∑ α, mode α v • c α =
    ∑ α, (Real.sqrt (unitMaxwellian v) * mode α v) • c α := by
  simp only [Finset.smul_sum, smul_smul]

end ApproximateAux

open ApproximateAux in
theorem first_c1 (Φ : FluidCurves A ν D T) (v : Vec3) :
    IsSpaceTimeC1 A T (fun t => Φ.first t v) (fun t => Φ.firstT t v) (fun t => Φ.firstX t v) :=
  ((c1_sum _ fun i => (Φ.c1_U i).const_smul (v i)).add (Φ.c1_Θ.const_smul (energyMode v))).const_smul _

open ApproximateAux in
theorem first_paths (Φ : FluidCurves A ν D T) :
    IsPathInY T Φ.first ∧ IsPathInY T Φ.firstT ∧
      IsPathInY T (fun t v => Real.sqrt (unitMaxwellian v) • A.mul (Φ.amp t v) (Φ.amp t v)) := by
  refine ⟨?_, ?_, ?_⟩
  · refine PathY.congr (path_sum Finset.univ fun α => path_smul (rapidDecay_sqrtM_mul (polyGrowth_mode α))
      (c1_continuousOn (coef_c1 Φ α))) fun t _ v => ?_
    rw [first_eq, ← sqrtM_sum]; rfl
  · refine PathY.congr (path_sum Finset.univ fun α => path_smul (rapidDecay_sqrtM_mul (polyGrowth_mode α))
      (coef_c1 Φ α).continuousOn_deriv) fun t _ v => ?_
    rw [firstT_eq, sqrtM_sum]
  · refine PathY.congr (path_sum Finset.univ fun α => path_sum Finset.univ fun β =>
      path_smul (rapidDecay_sqrtM_mul (polyGrowth_mode_mul α β))
        (c1_continuousOn (c1_mul (coef_c1 Φ α) (coef_c1 Φ β)))) fun t _ v => ?_
    have h := mul_ampl (A := A) (fun α => coef Φ α t) (fun α => coef Φ α t) v
    rw [amp_eq]
    refine (congrArg _ h).trans ?_
    simp only [Finset.smul_sum, smul_smul]

open ApproximateAux in
/-- `√M b` is space-time `C¹`, and it, its time derivative and `v · ∇(√M b)` are paths in `Y`. The order-one
invariant part of the residual vanishes: `𝒫 (√M ∂_t a + v · ∇(√M b)) = 0`. -/
theorem second_c1_and_solvability [CompleteSpace H] (hT : 0 < T) (Φ : FluidCurves A ν D T)
    {χA : Fin 3 → Fin 3 → Vec3 → ℝ} {χJ : Fin 3 → Vec3 → ℝ} (hχ : IsFluxCorrector ν D χA χJ) :
    ∃ (bt : ℝ → Vec3 → H) (bx : ℝ → Vec3 → Fin 3 → H),
      (∀ v, IsSpaceTimeC1 A T (fun t => Φ.second χA χJ t v) (fun t => bt t v) (fun t => bx t v)) ∧
      IsPathInY T (Φ.second χA χJ) ∧ IsPathInY T bt ∧
      IsPathInY T (fun t v => ∑ k : Fin 3, v k • bx t v k) ∧
      ∀ t ∈ Icc 0 T, ∀ i : Fin 5,
        ∫ v : Vec3, invMode i v • (Φ.firstT t v + ∑ k : Fin 3, v k • bx t v k) = 0 := by
  have _ := hT
  refine ⟨secondProfT Φ χA χJ, fun t v k => secondProfX Φ χA χJ t k v, fun v => ?_, ?_,
    secondProfT_path Φ hχ, secondProfX_path Φ hχ, fun t ht i => ?_⟩
  · exact (secondProf_c1 Φ v).congr fun t _ => second_eq Φ χA χJ t v
  · exact (secondProf_path Φ hχ).congr fun t _ v => second_eq Φ χA χJ t v
  · simp only [firstT_eq]
    exact residual_orth Φ hχ ht i

open ApproximateAux in
/-- `𝓛 (√M a) = 0`. -/
theorem linearized_first [CompleteSpace H] (Φ : FluidCurves A ν D T) (t : ℝ) (v : Vec3) :
    collisionFreq v • Φ.first t v - kernelOp (Φ.first t) v = 0 := by
  have h := hasLin_sum Finset.univ fun α =>
    hasLin_smul (rapidDecay_sqrtM_mul (polyGrowth_mode α)) (lin_mode α v) (coef Φ α t)
  have e : Φ.first t = fun w => ∑ α, (Real.sqrt (unitMaxwellian w) * mode α w) • coef Φ α t := by
    rw [first_eq]; exact funext fun w => sqrtM_sum _ w
  rw [e]
  simpa using h.2

open ApproximateAux in
/-- The order `κ⁻¹` cancels: `v · ∇(√M a) + 𝓛 (√M b) = Γ(√M a, √M a)`. -/
theorem linearized_second [CompleteSpace H] (Φ : FluidCurves A ν D T)
    {χA : Fin 3 → Fin 3 → Vec3 → ℝ} {χJ : Fin 3 → Vec3 → ℝ} (hχ : IsFluxCorrector ν D χA χJ)
    {t : ℝ} (ht : t ∈ Icc 0 T) (v : Vec3) :
    ∑ k : Fin 3, v k • Φ.firstX t v k +
        (collisionFreq v • Φ.second χA χJ t v - kernelOp (Φ.second χA χJ t) v) =
      gammaOp A (Φ.first t) (Φ.first t) v := by
  have h1 := (prof_lin hχ (fun α β => (1 / 2 : ℝ) • A.mul (coef Φ α t) (coef Φ β t))
    (fun i => D • Φ.Θx t i - A.mul (Φ.U i t) (Φ.Θ t))
    (Φ.P t - (1 / 2 : ℝ) • ∑ i : Fin 3, A.mul (Φ.U i t) (Φ.U i t) -
      (thermalHeatCapacity / 2) • A.mul (Φ.Θ t) (Φ.Θ t))
    (fun i j => Φ.Ux j t i) (fun i => Φ.Θx t i) v).2
  have h2 : Φ.second χA χJ t = secondProf Φ χA χJ t := funext fun w => second_eq Φ χA χJ t w
  have h3 := Φ.div_free t ht
  rw [h2, first_eq, gamma_ampl]
  refine (congrArg _ h1).trans ?_
  rw [sub_sub, ← add_sub_assoc, add_comm, add_sub_assoc, add_eq_left, sub_eq_zero]
  simp only [FluidCurves.firstX, tracelessStress, heatFluxMode, kroneckerDelta, Fin.sum_univ_three] at h3 ⊢
  simp only [Fin.isValue, reduceIte, Fin.reduceEq, mul_one, mul_zero, sub_zero]
  linear_combination (norm := module) (Real.sqrt (unitMaxwellian v) * (normSq3 v / 3)) • h3

/-- The approximate solution, its residual and the initial datum
`√M (a₀ + (κ/2) a₀²)`, with one constant `C` for all `κ ≤ 1`. -/
theorem exists_approxSolution [CompleteSpace H] (hT : 0 < T) (Φ : FluidCurves A ν D T)
    {χA : Fin 3 → Fin 3 → Vec3 → ℝ} {χJ : Fin 3 → Vec3 → ℝ} (hχ : IsFluxCorrector ν D χA χJ) :
    ∃ (C : ℝ) (Aa : ℝ → VelY H), 0 ≤ C ∧
      (∀ t ∈ Icc 0 T, ∀ v, velFn (Aa t) v = Real.sqrt (unitMaxwellian v) • Φ.amp t v) ∧
      ∀ κ : ℝ, 0 < κ → κ ≤ 1 → ∃ (G₀ : VelY H) (Ga S₀ S₁ : ℝ → VelY H),
        (∀ v, velFn G₀ v = Real.sqrt (unitMaxwellian v) •
          (Φ.amp 0 v + (κ / 2) • A.mul (Φ.amp 0 v) (Φ.amp 0 v))) ∧
        IsApproxSolution A κ T C G₀ Ga S₀ S₁ ∧ ∀ t ∈ Icc 0 T, ‖Ga t - Aa t‖ ≤ C * κ := by
  obtain ⟨⟨F₁, hF₁c, hF₁⟩, ⟨F₁t, hF₁tc, hF₁t⟩, ⟨Sq, hSqc, hSq⟩⟩ := first_paths Φ
  obtain ⟨bt, bx, hc1, ⟨F₂, hF₂c, hF₂⟩, ⟨Bt, hBtc, hBt⟩, ⟨Bx, hBxc, hBx⟩, hsolv⟩ :=
    second_c1_and_solvability hT Φ hχ
  obtain ⟨K, hK, _⟩ := kernelOp_on_Y (H := H)
  obtain ⟨B, hB⟩ := gammaOp_on_Y A
  obtain ⟨N, hN⟩ := invFreq_on_Y (H := H)
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hFeq₁ : ∀ t ∈ Icc 0 T, velFn (F₁ t) = Φ.first t := fun t ht => funext (hF₁ t ht)
  have hFeq₂ : ∀ t ∈ Icc 0 T, velFn (F₂ t) = Φ.second χA χJ t := fun t ht => funext (hF₂ t ht)
  -- the two parts of the residual, divided by the collision frequency
  set S₀ : ℝ → VelY H := fun t => N (F₁t t + Bx t) - (2 : ℝ) • B (F₁ t) (F₂ t) with hS₀
  set S₁ : ℝ → VelY H := fun t => N (Bt t) - B (F₂ t) (F₂ t) with hS₁
  have hS₀c : ContinuousOn S₀ (Icc 0 T) :=
    (N.continuous.comp_continuousOn (hF₁tc.add hBxc)).sub
      (((B.continuous.comp_continuousOn hF₁c).clm_apply hF₂c).const_smul (2 : ℝ))
  have hS₁c : ContinuousOn S₁ (Icc 0 T) :=
    (N.continuous.comp_continuousOn hBtc).sub ((B.continuous.comp_continuousOn hF₂c).clm_apply hF₂c)
  obtain ⟨c₁, hc₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hF₁c
  obtain ⟨c₂, hc₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hF₂c
  obtain ⟨c₃, hc₃⟩ := isCompact_Icc.exists_bound_of_continuousOn hS₀c
  obtain ⟨c₄, hc₄⟩ := isCompact_Icc.exists_bound_of_continuousOn hS₁c
  have p₁ : 0 ≤ c₁ := (norm_nonneg _).trans (hc₁ 0 h0T)
  have p₂ : 0 ≤ c₂ := (norm_nonneg _).trans (hc₂ 0 h0T)
  have p₃ : 0 ≤ c₃ := (norm_nonneg _).trans (hc₃ 0 h0T)
  have p₄ : 0 ≤ c₄ := (norm_nonneg _).trans (hc₄ 0 h0T)
  have p₅ : 0 ≤ ‖Sq 0‖ := norm_nonneg _
  refine ⟨c₁ + c₂ + c₃ + c₄ + ‖Sq 0‖, F₁, by positivity, fun t ht v => hF₁ t ht v, fun κ hκ hκ1 => ?_⟩
  refine ⟨F₁ 0 + (κ / 2) • Sq 0, fun t => F₁ t + κ • F₂ t, S₀, S₁, fun v => ?_,
    ⟨hF₁c.add (hF₂c.const_smul κ), hS₀c, hS₁c, fun t ht => ⟨?_, ?_, ?_⟩, ?_, fun t ht i => ?_, ?_⟩,
    fun t ht => ?_⟩
  · rw [velFn_add, velFn_smul, hF₁ 0 h0T, hSq 0 h0T, FluidCurves.first, smul_add,
      smul_comm (κ / 2) (Real.sqrt (unitMaxwellian v))]
  · refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hκ.le]
    have h1 := hc₁ t ht
    have h2 : κ * ‖F₂ t‖ ≤ 1 * c₂ := mul_le_mul hκ1 (hc₂ t ht) (norm_nonneg _) zero_le_one
    linarith
  · exact (hc₃ t ht).trans (by linarith)
  · exact (hc₄ t ht).trans (by linarith)
  · have h1 : F₁ 0 + (κ / 2) • Sq 0 - (F₁ 0 + κ • F₂ 0) = κ • ((1 / 2 : ℝ) • Sq 0 - F₂ 0) := by module
    rw [h1, norm_smul, Real.norm_of_nonneg hκ.le, mul_comm]
    refine mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans ?_) hκ.le
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have h2 := hc₂ 0 h0T
    linarith
  · have h1 : ∀ v, (invMode i v * collisionFreq v) • velFn (S₀ t) v =
        invMode i v • (Φ.firstT t v + ∑ k : Fin 3, v k • bx t v k) -
          (2 : ℝ) • (invMode i v • gammaOp A (velFn (F₁ t)) (velFn (F₂ t)) v) := fun v => by
      have e := hN (F₁t t + Bx t) v
      rw [velFn_add, hF₁t t ht, hBx t ht] at e
      rw [hB, hS₀, ← e]
      simp only [velFn_sub, velFn_smul]
      module
    have i1 : Integrable (fun v => invMode i v • (Φ.firstT t v + ∑ k : Fin 3, v k • bx t v k)) := by
      refine (invMode_smul_integrable (F₁t t + Bx t) i).1.congr (Filter.Eventually.of_forall fun v => ?_)
      simp only [velFn_add, hF₁t t ht, hBx t ht]
    have i2 : Integrable (fun v => invMode i v • gammaOp A (velFn (F₁ t)) (velFn (F₂ t)) v) := by
      refine (invMode_smul_integrable (B (F₁ t) (F₂ t)) i).2.congr (Filter.Eventually.of_forall fun v => ?_)
      simp only [hB, mul_smul]
    have i3 : Integrable (fun v => (2 : ℝ) • (invMode i v • gammaOp A (velFn (F₁ t)) (velFn (F₂ t)) v)) :=
      i2.smul (2 : ℝ)
    simp only [h1]
    rw [integral_sub i1 i3, hsolv t ht i, integral_smul, gammaOp_orth, smul_zero, sub_zero]
  · refine duhamel_of_c1 A hκ (ft := fun t v => Φ.firstT t v + κ • bt t v)
      (fx := fun t v k => Φ.firstX t v k + κ • bx t v k) (fun v => ?_) fun t ht v => ?_
    · refine ((first_c1 Φ v).add ((hc1 v).const_smul κ)).congr fun t ht => ?_
      rw [velFn_add, velFn_smul, hF₁ t ht, hF₂ t ht]
    · have e1 := linearized_first Φ t v
      have e2 := linearized_second Φ hχ ht v
      have e3 := hN (F₁t t + Bx t) v
      have e4 := hN (Bt t) v
      rw [← hFeq₁ t ht, ← hK] at e1
      rw [← hFeq₁ t ht, ← hFeq₂ t ht, ← hK, hB] at e2
      rw [velFn_add, hF₁t t ht, hBx t ht] at e3
      rw [hBt t ht] at e4
      have e5 : velFn (B (F₂ t) (F₁ t)) v = velFn (B (F₁ t) (F₂ t)) v := by
        have h := gammaOp_comm A (velFn (F₂ t)) (velFn (F₁ t)) v
        rw [hB, hB] at h
        exact smul_right_injective H (collisionFreq_ne_zero v) h
      have e6 : ∑ k : Fin 3, v k • (Φ.firstX t v k + κ • bx t v k) =
          ∑ k : Fin 3, v k • Φ.firstX t v k + κ • ∑ k : Fin 3, v k • bx t v k := by
        rw [Finset.smul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by rw [smul_add, smul_comm κ]
      simp only [collisionSource]
      rw [← hK, hB, e6]
      simp only [hS₀, hS₁, map_add, map_smul, add_apply, smul_apply,
        velFn_add, velFn_sub, velFn_smul, e5] at e3 ⊢
      have hκ0 : κ ≠ 0 := hκ.ne'
      linear_combination (norm := (match_scalars <;> field_simp <;> ring))
        (κ ^ 2)⁻¹ • e1 + κ⁻¹ • e2 - e3 - κ • e4
  · rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hκ.le, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hc₂ t ht).trans (by linarith)) hκ.le

end HardSphereFluctuations.Proofs.Background
