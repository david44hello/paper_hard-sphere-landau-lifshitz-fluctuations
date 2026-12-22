-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Fluctuation.Corrector.Symmetry
public import HardSphereFluctuations.Proofs.Fluctuation.Setting
import HardSphereFluctuations.Lemma62.H2_Basic
import HardSphereFluctuations.Proofs.Background.FluxCorrectors
import HardSphereFluctuations.Proofs.Fluctuation.Corrector.Decay
import HardSphereFluctuations.Proofs.Fluctuation.Corrector.Pairing
import HardSphereFluctuations.Proofs.OperatorAndBackground
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The microscopic corrector and its velocity moments

`χ = L⁻¹(G : A + J · ψ / c)` for the gradients `G_{ij} = ∂_j w_i` and `ψ = ∇φ`. The bound with the weight `M^{1/4}` is
Lemma 3.1 at `b = 1/2`. It gives `λ χ ∈ L²(√M dv)`.
-/

namespace HardSphereFluctuations.Proofs.Fluctuation

open scoped BigOperators ENNReal
open MeasureTheory Set
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Proofs.Background

/-- Flux correctors with the decay `√M |L⁻¹A| ≤ C M^{1/4} m^{-n}` for every `n`. -/
structure IsWeightedCorrector (ν D : ℝ) (χA : Fin 3 → Fin 3 → Vec3 → ℝ) (χJ : Fin 3 → Vec3 → ℝ) : Prop
    extends IsFluxCorrector ν D χA χJ where
  decay_A : ∀ n : ℕ, ∃ C : ℝ, ∀ i j v, weightM v ^ n * |χA i j v| ≤ C * unitMaxwellian v ^ ((1 : ℝ) / 4)
  decay_J : ∀ n : ℕ, ∃ C : ℝ, ∀ i v, weightM v ^ n * |χJ i v| ≤ C * unitMaxwellian v ^ ((1 : ℝ) / 4)

theorem exists_weightedCorrector :
    ∃ (χA : Fin 3 → Fin 3 → Vec3 → ℝ) (χJ : Fin 3 → Vec3 → ℝ),
      IsWeightedCorrector hardSphereViscosity hardSphereDiffusivity χA χJ := by
  obtain ⟨χA, χJ, h⟩ := exists_fluxCorrector
  refine ⟨χA, χJ, { h with decay_A := fun n => ?_, decay_J := fun n => ?_ }⟩
  · choose C hC using fun i j => CorrectorAux.decay_of_equation
      (FluxCorrectorsAux.isTame_tracelessStress i j) (CorrectorAux.memLp_A h i j) (h.orth_A i j)
      (h.equation_A i j) n
    refine ⟨∑ i, ∑ j, |C i j|, fun i j v => (hC i j v).trans (mul_le_mul_of_nonneg_right ?_
      (CorrectorAux.M_rpow_pos _ v).le)⟩
    exact (le_abs_self _).trans ((Finset.single_le_sum (f := fun j => |C i j|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, |C i j|)
        (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i)))
  · choose C hC using fun i => CorrectorAux.decay_of_equation
      (FluxCorrectorsAux.isTame_heatFluxMode i) (CorrectorAux.memLp_J h i) (h.orth_J i) (h.equation_J i) n
    refine ⟨∑ i, |C i|, fun i v => (hC i v).trans (mul_le_mul_of_nonneg_right ?_
      (CorrectorAux.M_rpow_pos _ v).le)⟩
    exact (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |C i|)
      (fun i _ => abs_nonneg _) (Finset.mem_univ i))

section

variable {ν D : ℝ} {χA : Fin 3 → Fin 3 → Vec3 → ℝ} {χJ : Fin 3 → Vec3 → ℝ}

lemma sqrtM_mul_correctorVel (G : Fin 3 → Fin 3 → ℝ) (ψ v : Vec3) :
    Real.sqrt (unitMaxwellian v) * correctorVel χA χJ G ψ v =
      ∑ i : Fin 3, ∑ j : Fin 3, G i j * χA i j v + ∑ i : Fin 3, ψ i / thermalHeatCapacity * χJ i v := by
  have h : Real.sqrt (unitMaxwellian v) ≠ 0 := by
    have : 0 < unitMaxwellian v := by unfold unitMaxwellian; positivity
    exact (Real.sqrt_pos.mpr this).ne'
  rw [correctorVel, mul_inv_cancel_left₀ h]

/-- The corrector is continuous and grows at most as `e^{|v|²/8}`. -/
lemma CorrectorAux.slow_of_weighted (hχ : IsWeightedCorrector ν D χA χJ) (G : Fin 3 → Fin 3 → ℝ) (ψ : Vec3) :
    CorrectorAux.Slow (correctorVel χA χJ G ψ) := by
  obtain ⟨CA, hA⟩ := hχ.decay_A 0
  obtain ⟨CJ, hJ⟩ := hχ.decay_J 0
  simp only [pow_zero, one_mul] at hA hJ
  exact CorrectorAux.slow_correctorVel hχ.continuous_A hχ.continuous_J ⟨CA, hA⟩ ⟨CJ, hJ⟩ G ψ

/-- `L χ = G : A + J · ψ / c` at every `v`. -/
theorem linearizedCollision_correctorVel (hχ : IsWeightedCorrector ν D χA χJ) (G : Fin 3 → Fin 3 → ℝ) (ψ v : Vec3) :
    Integrable (linearizedIntegrand (correctorVel χA χJ G ψ) v) ((volume : Measure Vec3).prod sphereMeasure3) ∧
      linearizedCollision (correctorVel χA χJ G ψ) v =
        ∑ i : Fin 3, ∑ j : Fin 3, G i j * tracelessStress v i j +
          ∑ i : Fin 3, ψ i / thermalHeatCapacity * heatFluxMode v i :=
  CorrectorAux.linearizedCollision_eq_fluxSum hχ.toIsFluxCorrector G ψ v

/-- The limit bracket (6.18) at one point `x`, without integration in `x`. It is the covariance density of the stress
and heat-flux noises. -/
theorem correctorVel_bracket (hχ : IsWeightedCorrector ν D χA χJ) (G₁ G₂ : Fin 3 → Fin 3 → ℝ) (ψ₁ ψ₂ : Vec3) :
    Integrable (fun p : Vec3 × (Vec3 × UnitSphere3) => collisionKernelB p.1 p.2.1 (WithLp.ofLp p.2.2.1) *
        unitMaxwellian p.1 * unitMaxwellian p.2.1 *
        pairDiff (correctorVel χA χJ G₁ ψ₁) p.1 p.2.1 (WithLp.ofLp p.2.2.1) *
        pairDiff (correctorVel χA χJ G₂ ψ₂) p.1 p.2.1 (WithLp.ofLp p.2.2.1))
      ((volume : Measure Vec3).prod ((volume : Measure Vec3).prod sphereMeasure3)) ∧
    (1 / 2 : ℝ) * ∫ v : Vec3, ∫ vStar : Vec3, ∫ ω : UnitSphere3,
        collisionKernelB v vStar (WithLp.ofLp ω.1) * unitMaxwellian v * unitMaxwellian vStar *
          pairDiff (correctorVel χA χJ G₁ ψ₁) v vStar (WithLp.ofLp ω.1) *
          pairDiff (correctorVel χA χJ G₂ ψ₂) v vStar (WithLp.ofLp ω.1) ∂sphereMeasure3 =
      (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
          2 * ν * isotropicRank4 i j k l * G₁ i j * G₂ k l) +
        ∑ i : Fin 3, ∑ j : Fin 3, 2 * D / thermalHeatCapacity * kroneckerDelta i j * ψ₁ i * ψ₂ j := by
  have h₁ := CorrectorAux.slow_of_weighted hχ G₁ ψ₁
  have h₂ := CorrectorAux.slow_of_weighted hχ G₂ ψ₂
  have e : ∀ p : Vec3 × (Vec3 × UnitSphere3), collisionKernelB p.1 p.2.1 (WithLp.ofLp p.2.2.1) *
        unitMaxwellian p.1 * unitMaxwellian p.2.1 *
        pairDiff (correctorVel χA χJ G₁ ψ₁) p.1 p.2.1 (WithLp.ofLp p.2.2.1) *
        pairDiff (correctorVel χA χJ G₂ ψ₂) p.1 p.2.1 (WithLp.ofLp p.2.2.1) =
      CorrectorAux.wM p * (CorrectorAux.pdV (correctorVel χA χJ G₂ ψ₂) p *
        CorrectorAux.pdV (correctorVel χA χJ G₁ ψ₁) p) := fun p => by
    simp only [CorrectorAux.wM, CorrectorAux.pdV]; ring
  have hI := (CorrectorAux.integrable_wM_mul h₂.pdV h₁.pdV).congr (ae_of_all _ fun p => (e p).symm)
  refine ⟨hI, ?_⟩
  have hL : ∀ v, linearizedCollision (correctorVel χA χJ G₁ ψ₁) v = CorrectorAux.fluxSum G₁ ψ₁ v :=
    fun v => (CorrectorAux.linearizedCollision_eq_fluxSum hχ.toIsFluxCorrector G₁ ψ₁ v).2
  have hF := CorrectorAux.integral_iter hI
  dsimp only at hF
  rw [hF, integral_congr_ae (ae_of_all _ e), CorrectorAux.half_bracket_eq h₂ h₁]
  simp only [hL]
  rw [CorrectorAux.integral_corrector_mul_fluxSum hχ.toIsFluxCorrector, mul_add]
  congr 1
  · simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun l _ => by ring
  · simp only [Fin.sum_univ_three, kroneckerDelta]
    norm_num
    ring

/-- The transport moments: `⟨v_k v_l χ⟩ = ν (G_{kl} + G_{lk} - (2/3) δ_{kl} tr G)`, `⟨v_l χ⟩ = 0`, `⟨e v_l χ⟩ = D ψ_l`. -/
theorem correctorVel_transport_moments (hχ : IsWeightedCorrector ν D χA χJ) (G : Fin 3 → Fin 3 → ℝ) (ψ : Vec3)
    (k l : Fin 3) :
    ∫ v : Vec3, unitMaxwellian v * (v k * v l * correctorVel χA χJ G ψ v) =
        ν * ∑ i : Fin 3, ∑ j : Fin 3, isotropicRank4 k l i j * G i j ∧
      ∫ v : Vec3, unitMaxwellian v * (v l * correctorVel χA χJ G ψ v) = 0 ∧
      ∫ v : Vec3, unitMaxwellian v * (energyMode v * v l * correctorVel χA χJ G ψ v) = D * ψ l :=
  CorrectorAux.integral_transport_moments hχ.toIsFluxCorrector G ψ k l

lemma CorrectorAux.hydroAmplitude_eq (u : Vec3) (θ : ℝ) : hydroAmplitude u θ = collisionInvariant 0 u θ :=
  funext fun v => by simp only [hydroAmplitude, collisionInvariant, zero_add]

/-- `⟨r a L χ⟩` for `r = b · v + d e` and `a = u · v + θ e`. -/
lemma CorrectorAux.integral_convection (hχ : IsWeightedCorrector ν D χA χJ) (G : Fin 3 → Fin 3 → ℝ)
    (hG : ∑ i : Fin 3, G i i = 0) (ψ u b : Vec3) (θ d : ℝ) :
    ∫ v : Vec3, unitMaxwellian v * (collisionInvariant 0 b d v *
        adjointPerturbVel (fun w => halfMaxwellian w * hydroAmplitude u θ w) (correctorVel χA χJ G ψ) v) =
      (∑ i : Fin 3, ∑ j : Fin 3, (b i * u j + u i * b j) * G i j) +
        dot3 (add3 (smul3 θ b) (smul3 d u)) ψ := by
  have tr := FluxCorrectorsAux.isTame_collisionInvariant 0 d b
  have ta := FluxCorrectorsAux.isTame_collisionInvariant 0 θ u
  simp only [CorrectorAux.hydroAmplitude_eq]
  rw [CorrectorAux.integral_flux_eq tr ta (CorrectorAux.slow_of_weighted hχ G ψ)
      (CorrectorAux.pdV_collisionInvariant 0 d b) (CorrectorAux.pdV_collisionInvariant 0 θ u),
    ← invariant_flux_convection_identity_proof b u ψ d θ G hG]
  have e : ∀ v : Vec3, (dot3 v b + energyMode v * d) * (dot3 v u + energyMode v * θ) *
      ((∑ i : Fin 3, ∑ j : Fin 3, tracelessStress v i j * G i j) +
        (∑ k : Fin 3, heatFluxMode v k * ψ k) / thermalHeatCapacity) =
      collisionInvariant 0 b d v * collisionInvariant 0 u θ v * CorrectorAux.fluxSum G ψ v := fun v => by
    simp only [collisionInvariant, CorrectorAux.fluxSum, dot3, Fin.sum_univ_three]; ring
  simp only [e]
  rw [((tr.mul ta).mul (CorrectorAux.isTame_fluxSum G ψ)).gauss]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only [(CorrectorAux.linearizedCollision_eq_fluxSum hχ.toIsFluxCorrector G ψ v).2]
  ring

/-- The flux identities (6.15)-(6.16): the moments of `B_{√M a} χ` for `a = u · v + θ e`. -/
theorem correctorVel_flux_moments (hχ : IsWeightedCorrector ν D χA χJ) (G : Fin 3 → Fin 3 → ℝ)
    (hG : ∑ i : Fin 3, G i i = 0) (ψ u : Vec3) (θ : ℝ) :
    ∫ v : Vec3, unitMaxwellian v *
        adjointPerturbVel (fun w => halfMaxwellian w * hydroAmplitude u θ w) (correctorVel χA χJ G ψ) v = 0 ∧
      (∀ k : Fin 3, ∫ v : Vec3, unitMaxwellian v * (v k *
          adjointPerturbVel (fun w => halfMaxwellian w * hydroAmplitude u θ w) (correctorVel χA χJ G ψ) v) =
        ∑ j : Fin 3, u j * G k j + ∑ j : Fin 3, G j k * u j + θ * ψ k) ∧
      ∫ v : Vec3, unitMaxwellian v * (energyMode v *
          adjointPerturbVel (fun w => halfMaxwellian w * hydroAmplitude u θ w) (correctorVel χA χJ G ψ) v) =
        dot3 u ψ := by
  refine ⟨?_, fun k => ?_, ?_⟩
  · have ta := FluxCorrectorsAux.isTame_collisionInvariant 0 θ u
    have hs := CorrectorAux.slow_of_weighted hχ G ψ
    have h := CorrectorAux.integral_flux_eq (FluxCorrectorsAux.IsTame.const 1) ta hs
      (fun t => by simp [CorrectorAux.pdV, pairDiff]) (CorrectorAux.pdV_collisionInvariant 0 θ u)
    simp only [one_mul] at h
    rw [CorrectorAux.hydroAmplitude_eq, h]
    exact CorrectorAux.integral_invariant_mul_linearizedCollision ta hs
      (CorrectorAux.pdV_collisionInvariant 0 θ u)
  · have h := CorrectorAux.integral_convection hχ G hG ψ u (Pi.single k 1) θ 0
    have e : ∀ v : Vec3, collisionInvariant 0 (Pi.single k 1) 0 v = v k := fun v => by
      simp [collisionInvariant, dot3, Pi.single_apply]
    simp only [e] at h
    rw [h]
    fin_cases k <;> simp [dot3, add3, smul3, Fin.sum_univ_three] <;> ring
  · have h := CorrectorAux.integral_convection hχ G hG ψ u 0 θ 1
    have e : ∀ v : Vec3, collisionInvariant 0 0 1 v = energyMode v := fun v => by
      simp [collisionInvariant, dot3]
    simp only [e] at h
    rw [h]
    simp [dot3, add3, smul3]

end

end HardSphereFluctuations.Proofs.Fluctuation
