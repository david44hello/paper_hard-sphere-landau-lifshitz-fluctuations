-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Fluctuation.Residual.Modes
import HardSphereFluctuations.Lemma62.H2_Basic
import HardSphereFluctuations.Lemma62.AdjointOperators_Proj
import HardSphereFluctuations.Proofs.Background.Approximate.Moments

@[expose] public section

/-!
# The invariant part of the residual

The projection `P` fixes the collision invariants and annihilates the correctors. The part of the residual of order one
has vanishing moments against `1, v, e` by the backward equations.
-/

namespace HardSphereFluctuations.Proofs.Fluctuation.ResidualAux

open scoped BigOperators ENNReal
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Proofs.Background
open HardSphereFluctuations.Proofs.Background.FluxCorrectorsAux (IsTame isTame_energyMode isTame_invBasis)
open HardSphereFluctuations.Lemma62.Operators (cf cf_comb proj_eq_comb)

/-! ### Linearity of `P` -/

lemma VelTame.integrable_cf {f : Vec3 → ℝ} (hf : VelTame f) (i : Fin 5) :
    Integrable fun u : Vec3 => f u * (invBasis i u * unitMaxwellian u) := by
  obtain ⟨C, _, h⟩ := hf.growth
  exact integrable_of_growth hf.cont.aestronglyMeasurable (isTame_invBasis i) h

lemma cf_add_mul {f g : Vec3 → ℝ} (hf : ∀ i, Integrable fun u : Vec3 => f u * (invBasis i u * unitMaxwellian u))
    (hg : ∀ i, Integrable fun u : Vec3 => g u * (invBasis i u * unitMaxwellian u)) (a : ℝ) (i : Fin 5) :
    cf (fun v => f v + a * g v) i = cf f i + a * cf g i := by
  unfold cf
  rw [← integral_const_mul, ← integral_add (hf i) ((hg i).const_mul a)]
  exact integral_congr_ae (ae_of_all _ fun u => by ring)

lemma projInvariants_add_mul {f g : Vec3 → ℝ}
    (hf : ∀ i, Integrable fun u : Vec3 => f u * (invBasis i u * unitMaxwellian u))
    (hg : ∀ i, Integrable fun u : Vec3 => g u * (invBasis i u * unitMaxwellian u)) (a : ℝ) (v : Vec3) :
    projInvariants (fun v => f v + a * g v) v = projInvariants f v + a * projInvariants g v := by
  simp only [proj_eq_comb, cf_add_mul hf hg, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma projInvariants_invariant (α : ℝ) (b : Vec3) (d : ℝ) (v : Vec3) :
    projInvariants (collisionInvariant α b d) v = collisionInvariant α b d v := by
  obtain ⟨c, hc⟩ := FluxCorrectorsAux.collisionInvariant_eq_sum α d b
  rw [proj_eq_comb, funext hc]
  exact Finset.sum_congr rfl fun i _ => by rw [cf_comb]

section Corrector

variable {ν D : ℝ} {χA : Fin 3 → Fin 3 → Vec3 → ℝ} {χJ : Fin 3 → Vec3 → ℝ}

lemma projInvariants_correctorVel (hχ : IsWeightedCorrector ν D χA χJ) (G : Fin 3 → Fin 3 → ℝ) (ψ v : Vec3) :
    projInvariants (correctorVel χA χJ G ψ) v = 0 := by
  rw [proj_eq_comb]
  refine Finset.sum_eq_zero fun n _ => ?_
  have hz : cf (correctorVel χA χJ G ψ) n = 0 := by
    have hA : ∀ i j, Integrable fun v : Vec3 => invMode n v * χA i j v := fun i j => by
      have h := (modeFn_tame hχ (.inr (.inl (i, j)))).integrable_cf n
      refine h.congr (ae_of_all _ fun v => ?_)
      have hs := (Real.sqrt_pos.mpr (H2.M_pos v)).ne'
      simp only [modeFn, invMode]
      field_simp
      rw [Real.sq_sqrt (H2.M_pos v).le]
      ring
    have hJ : ∀ i, Integrable fun v : Vec3 => invMode n v * χJ i v := fun i => by
      have h := (modeFn_tame hχ (.inr (.inr i))).integrable_cf n
      refine h.congr (ae_of_all _ fun v => ?_)
      have hs := (Real.sqrt_pos.mpr (H2.M_pos v)).ne'
      simp only [modeFn, invMode]
      field_simp
      rw [Real.sq_sqrt (H2.M_pos v).le]
      ring
    have e : ∀ v : Vec3, correctorVel χA χJ G ψ v * (invBasis n v * unitMaxwellian v) =
        ∑ i : Fin 3, ∑ j : Fin 3, G i j * (invMode n v * χA i j v) +
          ∑ i : Fin 3, ψ i / thermalHeatCapacity * (invMode n v * χJ i v) := fun v => by
      have h1 := sqrtM_mul_correctorVel (χA := χA) (χJ := χJ) G ψ v
      have h2 : Real.sqrt (unitMaxwellian v) * Real.sqrt (unitMaxwellian v) = unitMaxwellian v :=
        Real.mul_self_sqrt (H2.M_pos v).le
      calc correctorVel χA χJ G ψ v * (invBasis n v * unitMaxwellian v)
          = invMode n v * (Real.sqrt (unitMaxwellian v) * correctorVel χA χJ G ψ v) := by
            rw [invMode]; linear_combination (-(correctorVel χA χJ G ψ v * invBasis n v)) * h2
        _ = _ := by
            rw [h1, mul_add, Finset.mul_sum, Finset.mul_sum]
            simp only [Finset.mul_sum]
            congr 1
            · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
            · exact Finset.sum_congr rfl fun i _ => by ring
    unfold cf
    simp only [e]
    rw [integral_add (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hA i j).const_mul _)
      (integrable_finsetSum _ fun i _ => (hJ i).const_mul _),
      integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hA i j).const_mul _,
      integral_finsetSum _ fun i _ => (hJ i).const_mul _]
    have h3 : ∀ i, ∫ v : Vec3, ∑ j : Fin 3, G i j * (invMode n v * χA i j v) = 0 := fun i => by
      rw [integral_finsetSum _ fun j _ => (hA i j).const_mul _]
      exact Finset.sum_eq_zero fun j _ => by rw [integral_const_mul, hχ.orth_A, mul_zero]
    simp only [h3, integral_const_mul, hχ.orth_J, mul_zero, Finset.sum_const_zero, add_zero]
  rw [hz, zero_mul]

/-- `Q (r + κ (χ + r')) = κ χ` for collision invariants `r, r'`. -/
lemma projOrth_expansion (hχ : IsWeightedCorrector ν D χA χJ) (α α' d d' κ : ℝ) (b b' : Vec3)
    (G : Fin 3 → Fin 3 → ℝ) (ψ v : Vec3) :
    projOrth (fun v => collisionInvariant α b d v +
      κ * (collisionInvariant α' b' d' v + correctorVel χA χJ G ψ v)) v = κ * correctorVel χA χJ G ψ v := by
  have i1 := fun α b d => (velTame_invariant α b d).integrable_cf
  have i2 := (velTame_correctorVel hχ G ψ).integrable_cf
  have h1 : projInvariants (fun v => collisionInvariant α' b' d' v + correctorVel χA χJ G ψ v) v =
      collisionInvariant α' b' d' v := by
    have h2 := projInvariants_add_mul (i1 α' b' d') i2 1 v
    simp only [one_mul] at h2
    rw [h2, projInvariants_invariant, projInvariants_correctorVel hχ, add_zero]
  unfold projOrth
  rw [projInvariants_add_mul (i1 α b d)
    ((velTame_invariant α' b' d').add (velTame_correctorVel hχ G ψ)).integrable_cf, h1, projInvariants_invariant]
  ring

end Corrector

/-! ### Vanishing moments -/

/-- `P f = 0` if the moments of `f` against `1`, `v` and `e` vanish. -/
lemma projInvariants_eq_zero {f : Vec3 → ℝ} (hf : VelTame f) (h0 : ∫ v : Vec3, unitMaxwellian v * f v = 0)
    (h1 : ∀ k : Fin 3, ∫ v : Vec3, unitMaxwellian v * (v k * f v) = 0)
    (h2 : ∫ v : Vec3, unitMaxwellian v * (energyMode v * f v) = 0) (v : Vec3) : projInvariants f v = 0 := by
  have e0 : ∫ u : Vec3, f u * unitMaxwellian u = 0 := by simpa only [mul_comm] using h0
  have e1 : ∀ k : Fin 3, ∫ u : Vec3, f u * u k * unitMaxwellian u = 0 := fun k => by
    rw [← h1 k]; exact integral_congr_ae (ae_of_all _ fun u => by ring)
  have e2 : ∫ u : Vec3, f u * invBasisE u * unitMaxwellian u = 0 := by
    have h3 : ∀ u : Vec3, f u * invBasisE u * unitMaxwellian u =
        2 / Real.sqrt 6 * (unitMaxwellian u * (energyMode u * f u)) + 2 / Real.sqrt 6 * (unitMaxwellian u * f u) :=
      fun u => by unfold invBasisE energyMode; ring
    simp only [h3]
    rw [integral_add ((hf.poly_mul isTame_energyMode).integrable'.const_mul _) (hf.integrable'.const_mul _),
      integral_const_mul, integral_const_mul, h0, h2]
    ring
  unfold projInvariants
  simp only [e0, e1, e2, zero_mul, Finset.sum_const_zero, add_zero]

section Moments

variable {ν D : ℝ} {χA : Fin 3 → Fin 3 → Vec3 → ℝ} {χJ : Fin 3 → Vec3 → ℝ}

/-- `∂_s h₀ + v · ∇ₓ (χ + p) + B_{√M a} χ` at one point, written with the values of the fields: `w'`, `φ'` are the time
derivatives, `G i j = ∂_j w_i`, `ψ = ∇φ`, `H l i j = ∂_l ∂_j w_i`, `K l = ∂_l ∇φ`, `r l = ∂_l q`, `β l = ∂_l b`. -/
noncomputable def orderOne (χA : Fin 3 → Fin 3 → Vec3 → ℝ) (χJ : Fin 3 → Vec3 → ℝ) (w' : Vec3) (φ' : ℝ)
    (G : Fin 3 → Fin 3 → ℝ) (ψ u : Vec3) (θ : ℝ) (H : Fin 3 → Fin 3 → Fin 3 → ℝ) (K : Fin 3 → Vec3) (r : Vec3)
    (β : Fin 3 → Vec3) (v : Vec3) : ℝ :=
  collisionInvariant 0 w' (φ' / thermalHeatCapacity) v +
    (∑ l : Fin 3, v l * (collisionInvariant (r l) (β l) 0 v + correctorVel χA χJ (H l) (K l) v)) +
    adjointPerturbVel (fun w => halfMaxwellian w * hydroAmplitude u θ w) (correctorVel χA χJ G ψ) v

lemma mom_split {p : Vec3 → ℝ} (hp : IsTame p) {f₀ B : Vec3 → ℝ} {I P : Fin 3 → Vec3 → ℝ} (h₀ : VelTame f₀)
    (hI : ∀ l, VelTame (I l)) (hP : ∀ l, VelTame (P l)) (hB : VelTame B) :
    ∫ v : Vec3, unitMaxwellian v * (p v * (f₀ v + (∑ l : Fin 3, v l * (I l v + P l v)) + B v)) =
      (∫ v : Vec3, unitMaxwellian v * (p v * f₀ v)) +
        (∑ l : Fin 3, ((∫ v : Vec3, unitMaxwellian v * (p v * v l * I l v)) +
          ∫ v : Vec3, unitMaxwellian v * (p v * v l * P l v))) + ∫ v : Vec3, unitMaxwellian v * (p v * B v) := by
  have i0 := (h₀.poly_mul hp).integrable'
  have iI := fun l => ((hI l).poly_mul (hp.mul (IsTame.coord l))).integrable'
  have iP := fun l => ((hP l).poly_mul (hp.mul (IsTame.coord l))).integrable'
  have iB := (hB.poly_mul hp).integrable'
  have e : ∀ v : Vec3, unitMaxwellian v * (p v * (f₀ v + (∑ l : Fin 3, v l * (I l v + P l v)) + B v)) =
      unitMaxwellian v * (p v * f₀ v) + (∑ l : Fin 3, (unitMaxwellian v * (p v * v l * I l v) +
        unitMaxwellian v * (p v * v l * P l v))) + unitMaxwellian v * (p v * B v) := fun v => by
    simp only [Fin.sum_univ_three]; ring
  have iA : ∀ l : Fin 3, Integrable fun v : Vec3 => unitMaxwellian v * (p v * v l * I l v) +
      unitMaxwellian v * (p v * v l * P l v) := fun l => (iI l).add (iP l)
  have iS : Integrable fun v : Vec3 => ∑ l : Fin 3, (unitMaxwellian v * (p v * v l * I l v) +
      unitMaxwellian v * (p v * v l * P l v)) := integrable_finsetSum _ fun l _ => iA l
  have i1 : Integrable fun v : Vec3 => unitMaxwellian v * (p v * f₀ v) +
      ∑ l : Fin 3, (unitMaxwellian v * (p v * v l * I l v) + unitMaxwellian v * (p v * v l * P l v)) := i0.add iS
  simp only [e]
  rw [integral_add i1 iB, integral_add i0 iS, integral_finsetSum _ fun l _ => iA l]
  congr 2
  exact Finset.sum_congr rfl fun l _ => integral_add (iI l) (iP l)

/-- Moments of a collision invariant. -/
lemma mom_invariant {p : Vec3 → ℝ} (hp : IsTame p) (α : ℝ) (b : Vec3) (d : ℝ) :
    ∫ v : Vec3, unitMaxwellian v * (p v * collisionInvariant α b d v) =
      α * (∫ v : Vec3, unitMaxwellian v * p v) + (∑ k : Fin 3, b k * ∫ v : Vec3, unitMaxwellian v * (p v * v k)) +
        d * ∫ v : Vec3, unitMaxwellian v * (p v * energyMode v) := by
  have i0 := (VelTame.of_poly hp).integrable'
  have ik := fun k => (VelTame.of_poly (hp.mul (IsTame.coord k))).integrable'
  have ie := (VelTame.of_poly (hp.mul isTame_energyMode)).integrable'
  have e : ∀ v : Vec3, unitMaxwellian v * (p v * collisionInvariant α b d v) = α * (unitMaxwellian v * p v) +
      (∑ k : Fin 3, b k * (unitMaxwellian v * (p v * v k))) + d * (unitMaxwellian v * (p v * energyMode v)) :=
    fun v => by simp only [collisionInvariant, dot3, Fin.sum_univ_three]; ring
  have iS : Integrable fun v : Vec3 => ∑ k : Fin 3, b k * (unitMaxwellian v * (p v * v k)) :=
    integrable_finsetSum _ fun k _ => (ik k).const_mul _
  have i1 : Integrable fun v : Vec3 => α * (unitMaxwellian v * p v) +
      ∑ k : Fin 3, b k * (unitMaxwellian v * (p v * v k)) := (i0.const_mul _).add iS
  simp only [e]
  rw [integral_add i1 (ie.const_mul _), integral_add (i0.const_mul _) iS,
    integral_finsetSum _ fun k _ => (ik k).const_mul _, integral_const_mul, integral_const_mul]
  simp only [integral_const_mul]

lemma mom_one : ∫ v : Vec3, unitMaxwellian v * (1 : ℝ) = 1 := by
  have h : gaussianExpect3D (fun _ => 1) = 1 := gaussian_moments_exact_proof.1
  exact (ApproximateAux.mom_eq (ApproximateAux.polyGrowth_const 1)).trans h

lemma mom_coord (k : Fin 3) : ∫ v : Vec3, unitMaxwellian v * v k = 0 :=
  ApproximateAux.mom_odd (p := fun v => v k) fun _ => rfl

lemma mom_coord_energy (k : Fin 3) : ∫ v : Vec3, unitMaxwellian v * (v k * energyMode v) = 0 :=
  ApproximateAux.mom_odd (p := fun v => v k * energyMode v) fun v => by
    rw [ApproximateAux.energyMode_neg]; simp

lemma mom_coord_three (k l i : Fin 3) : ∫ v : Vec3, unitMaxwellian v * (v k * v l * v i) = 0 :=
  ApproximateAux.mom_odd (p := fun v => v k * v l * v i) fun v => by simp

/-- `√M` times a polynomial is bounded. -/
lemma exists_half_mul_bound {p : Vec3 → ℝ} (hp : IsTame p) : ∃ K : ℝ, 0 ≤ K ∧ ∀ v, |halfMaxwellian v * p v| ≤ K := by
  obtain ⟨A, n, hA, h⟩ := hp.bound
  obtain ⟨C, hC, h'⟩ := H2.one_add_pow_le_exp n (show (0 : ℝ) < 1 / 4 by norm_num)
  refine ⟨A * C, by positivity, fun v => ?_⟩
  rw [abs_mul, abs_of_pos (H2.hM_pos v)]
  calc halfMaxwellian v * |p v|
      ≤ Real.exp (-(1 / 4 * normSq3 v)) * (A * (C * Real.exp (1 / 4 * normSq3 v))) :=
        mul_le_mul (H2.hM_le_exp v) ((h v).trans (mul_le_mul_of_nonneg_left (h' _ (H2.normSq3_nn v)) hA))
          (abs_nonneg _) (Real.exp_pos _).le
    _ = A * C * (Real.exp (-(1 / 4 * normSq3 v)) * Real.exp (1 / 4 * normSq3 v)) := by ring
    _ = A * C := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

lemma adjointPerturbVel_eq (g ψ : Vec3 → ℝ) (x v : Vec3) :
    adjointPerturbVel g ψ v = adjointCollision (fun _ w => halfMaxwellian w * g w) (fun _ => ψ) x v := by
  simp only [adjointPerturbVel, adjointCollision, mul_assoc]

/-- `B_{√M a}` maps tame functions to tame functions. -/
lemma velTame_adjointPerturb {ψ p : Vec3 → ℝ} (hψ : VelTame ψ) (hp : IsTame p) :
    VelTame (adjointPerturbVel (fun w => halfMaxwellian w * p w) ψ) := by
  obtain ⟨K, hK, h⟩ := exists_half_mul_bound hp
  have hc : Continuous fun w => halfMaxwellian w * (halfMaxwellian w * p w) :=
    H2.continuous_hM.mul (H2.continuous_hM.mul hp.cont)
  obtain ⟨h1, h2⟩ := isC1X_vel hc
  have hF : IsDensity K fun _ w => halfMaxwellian w * (halfMaxwellian w * p w) := by
    refine ⟨h1, fun _ v => ?_, fun j x v => ?_⟩
    · rw [abs_mul, abs_of_pos (H2.hM_pos v), mul_comm]
      exact mul_le_mul_of_nonneg_right (h v) (H2.hM_pos v).le
    · rw [h2, abs_zero]
      exact mul_nonneg hK (H2.hM_pos v).le
  have e : adjointPerturbVel (fun w => halfMaxwellian w * p w) ψ =
      adjointCollision (fun _ w => halfMaxwellian w * (halfMaxwellian w * p w)) (fun _ => ψ) 0 :=
    funext fun v => adjointPerturbVel_eq _ _ 0 v
  rw [e]
  refine ⟨?_, fun k => ?_⟩
  · obtain ⟨C, hC, hg⟩ := hψ.growth
    exact (MildEvolution.MildEstimatesAux.continuous_adjointCollision (hF.colHyp hψ.cont hC hg).1).comp
      (continuous_const.prodMk continuous_id : Continuous fun v : Vec3 => ((0 : Vec3), v))
  · obtain ⟨A, hA, ha⟩ := adjointCollision_tame_bound hψ k
    exact ⟨A * K, by positivity, fun v => ha K _ hF.bound 0 v⟩

lemma isTame_hydroAmplitude (u : Vec3) (θ : ℝ) : IsTame (hydroAmplitude u θ) :=
  (FluxCorrectorsAux.isTame_dot3 u).add (isTame_energyMode.const_mul θ)

lemma sum_mul_delta (b : Vec3) (k : Fin 3) : ∑ j : Fin 3, b j * kroneckerDelta k j = b k := by
  simp [kroneckerDelta]

lemma sum_iso (H : Fin 3 → Fin 3 → Fin 3 → ℝ) (h0 : ∀ m, ∑ i : Fin 3, H m i i = 0)
    (hs : ∀ l i j, H l i j = H j i l) (k : Fin 3) :
    ∑ l : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, isotropicRank4 k l i j * H l i j = ∑ l : Fin 3, H l k l := by
  have h1 := h0 0
  have h2 := h0 1
  have h3 := h0 2
  have s := fun i => And.intro (hs 0 i 1) (And.intro (hs 0 i 2) (hs 1 i 2))
  obtain ⟨a0, a1, a2⟩ := s 0
  obtain ⟨b0, b1, b2⟩ := s 1
  obtain ⟨c0, c1, c2⟩ := s 2
  simp only [Fin.sum_univ_three] at h1 h2 h3 ⊢
  fin_cases k <;> simp [isotropicRank4, kroneckerDelta] <;> linarith

variable (hχ : IsWeightedCorrector ν D χA χJ) (w' : Vec3) (φ' : ℝ) {G : Fin 3 → Fin 3 → ℝ} (ψ u : Vec3) (θ : ℝ)
  {H : Fin 3 → Fin 3 → Fin 3 → ℝ} (K : Fin 3 → Vec3) (r : Vec3) (β : Fin 3 → Vec3)

include hχ in
lemma orderOne_tame : VelTame (orderOne χA χJ w' φ' G ψ u θ H K r β) := by
  refine ((velTame_invariant _ _ _).add (.sum _ fun l => ?_)).add
    (velTame_adjointPerturb (velTame_correctorVel hχ G ψ) (isTame_hydroAmplitude u θ))
  exact ((velTame_invariant _ _ _).add (velTame_correctorVel hχ (H l) (K l))).poly_mul (IsTame.coord l)

include hχ in
/-- The part of order one is orthogonal to the collision invariants. The hypotheses are the equations for `φ` (twice), for
`w`, and the rules for the second derivatives of a solenoidal field. -/
theorem projInvariants_orderOne (hG : ∑ i : Fin 3, G i i = 0) (hH : ∀ m, ∑ i : Fin 3, H m i i = 0)
    (hs : ∀ l i j, H l i j = H j i l) (hmass : ∑ l : Fin 3, β l l = φ' / thermalHeatCapacity)
    (hmom : ∀ k : Fin 3, w' k + ν * (∑ l : Fin 3, H l k l) +
      (∑ j : Fin 3, u j * G k j + ∑ j : Fin 3, G j k * u j + θ * ψ k) + r k = 0)
    (hheat : φ' + D * (∑ l : Fin 3, K l l) + dot3 u ψ = 0) (v : Vec3) :
    projInvariants (orderOne χA χJ w' φ' G ψ u θ H K r β) v = 0 := by
  have hc : thermalHeatCapacity ≠ 0 := by unfold thermalHeatCapacity; norm_num
  have hP := fun l => velTame_correctorVel hχ (H l) (K l)
  have hB := velTame_adjointPerturb (velTame_correctorVel hχ G ψ) (isTame_hydroAmplitude u θ)
  have hsp := fun (p : Vec3 → ℝ) (hp : IsTame p) => mom_split hp
    (velTame_invariant 0 w' (φ' / thermalHeatCapacity)) (fun l => velTame_invariant (r l) (β l) 0) hP hB
  obtain ⟨b0, bk, be⟩ := correctorVel_flux_moments hχ G hG ψ u θ
  have tr := fun k l => correctorVel_transport_moments hχ (H l) (K l) k l
  have ev : ∀ k : Fin 3, ∫ v : Vec3, unitMaxwellian v * (energyMode v * v k) = 0 := fun k => by
    rw [← mom_coord_energy k]; exact integral_congr_ae (ae_of_all _ fun v => by ring)
  have evv : ∀ k l : Fin 3, ∫ v : Vec3, unitMaxwellian v * (energyMode v * v k * v l) = 0 := fun k l => by
    rw [← ApproximateAux.mom_vv_energy k l]; exact integral_congr_ae (ae_of_all _ fun v => by ring)
  refine projInvariants_eq_zero (orderOne_tame hχ w' φ' ψ u θ K r β) ?_ (fun k => ?_) ?_ v
  · have h := hsp (fun _ => 1) (IsTame.const 1)
    simp only [mom_invariant (IsTame.const 1), mom_invariant ((IsTame.const 1).mul (IsTame.coord _))] at h
    simp only [one_mul, mom_coord, ApproximateAux.mom_energy, ApproximateAux.mom_vv, mul_zero, zero_mul,
      Finset.sum_const_zero, sum_mul_delta, (tr 0 _).2.1, b0, add_zero, zero_add] at h
    refine h.trans ?_
    rw [hmass]; ring
  · have h := hsp (fun v => v k) (IsTame.coord k)
    simp only [mom_invariant (IsTame.coord k), mom_invariant ((IsTame.coord k).mul (IsTame.coord _))] at h
    simp only [mom_coord_energy, ApproximateAux.mom_vv, mom_coord_three, mul_zero, zero_mul,
      Finset.sum_const_zero, sum_mul_delta, (tr k _).1, bk, add_zero, zero_add, Finset.sum_add_distrib,
      ← Finset.mul_sum, sum_iso H hH hs] at h
    refine h.trans ?_
    linarith [hmom k]
  · have h := hsp energyMode isTame_energyMode
    simp only [mom_invariant isTame_energyMode, mom_invariant (isTame_energyMode.mul (IsTame.coord _))] at h
    simp only [ev, evv, ApproximateAux.mom_energy_sq, mul_zero, zero_mul, Finset.sum_const_zero, (tr 0 _).2.2, be,
      add_zero, zero_add, ← Finset.mul_sum, div_mul_cancel₀ _ hc] at h
    exact h.trans hheat

end Moments

end HardSphereFluctuations.Proofs.Fluctuation.ResidualAux
