-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Fluctuation.Residual.Expansion
import HardSphereFluctuations.Lemma62.H2_Basic

@[expose] public section

/-!
# The equation for the approximate solution at a fixed time

The singular terms cancel by `L χ = v · ∇ₓ h₀`. The residual is `-(R₁ + κ R₂)`, where `R₁` has no invariant part. The
collision term of `R₂` contains `(g - √M a) / κ`, which is bounded.
-/

namespace HardSphereFluctuations.Proofs.Fluctuation.ResidualAux

open scoped BigOperators ENNReal
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Proofs.Background
open HardSphereFluctuations.Lemma62.Assembly
open HardSphereFluctuations.Lemma62.MildEvolution.MildEstimatesAux
open HardSphereFluctuations.Lemma62.MildEvolution.MildEnergySolutionAux
open HardSphereFluctuations.Proofs.Background.FluxCorrectorsAux (IsTame isTame_energyMode)

/-! ### Densities -/

lemma isC1X_vel_mul {ρ : Vec3 → ℝ} (hρ : Continuous ρ) {h : Vec3 → Vec3 → ℝ} (hh : IsC1X h) :
    IsC1X (fun x v => ρ v * h x v) ∧ ∀ j x v, gradX (fun x v => ρ v * h x v) j x v = ρ v * gradX h j x v := by
  refine isC1X_of_grad (D := fun j x v => ρ v * gradX h j x v) ((hρ.comp continuous_snd).mul hh.continuous)
    (fun j => (hρ.comp continuous_snd).mul (hh.continuous_grad j)) fun x v => ?_
  have h1 := (hasFDerivAt_gradX (hh.contDiff v) x).const_mul (ρ v)
  rw [← map_smul] at h1
  exact h1

/-- `√M g` is a density for a function `g` bounded with its gradient. -/
lemma isDensity_half_mul {g : Vec3 → Vec3 → ℝ} {G : ℝ} (hg : IsC1X g) (h : ∀ x v, |g x v| ≤ G)
    (h' : ∀ j x v, |gradX g j x v| ≤ G) : IsDensity G fun x v => halfMaxwellian v * g x v := by
  obtain ⟨h1, h2⟩ := isC1X_vel_mul H2.continuous_hM hg
  refine ⟨h1, fun x v => ?_, fun j x v => ?_⟩
  · rw [abs_mul, abs_of_pos (H2.hM_pos v), mul_comm]
    exact mul_le_mul_of_nonneg_right (h x v) (H2.hM_pos v).le
  · rw [h2, abs_mul, abs_of_pos (H2.hM_pos v), mul_comm]
    exact mul_le_mul_of_nonneg_right (h' j x v) (H2.hM_pos v).le

lemma isDensity_maxwellian : IsDensity 1 fun _ : Vec3 => unitMaxwellian := by
  obtain ⟨h1, h2⟩ := isC1X_vel H2.continuous_M
  refine ⟨h1, fun _ v => ?_, fun j x v => ?_⟩
  · rw [abs_of_pos (H2.M_pos v), one_mul]; exact H2.M_le_hM v
  · rw [h2, abs_zero, one_mul]; exact (H2.hM_pos v).le

/-- `√M a` on phase space. -/
noncomputable def ampFn (U : Vec3 → Vec3) (Θ : Vec3 → ℝ) (x v : Vec3) : ℝ :=
  halfMaxwellian v * hydroAmplitude (U x) (Θ x) v

/-- `√M a` is bounded with its gradient by the bounds of the fields. -/
lemma exists_ampFn_bound : ∃ G : ℝ, 0 ≤ G ∧ ∀ (K : ℝ) (U : Vec3 → Vec3) (Θ : Vec3 → ℝ), 0 ≤ K →
    (∀ k : Fin 3, ContDiff ℝ 1 fun x => U x k) → ContDiff ℝ 1 Θ →
    (∀ (k : Fin 3) x, |U x k| ≤ K ∧ ∀ j, |gradScalar3D (fun x => U x k) x j| ≤ K) →
    (∀ x, |Θ x| ≤ K ∧ ∀ j, |gradScalar3D Θ x j| ≤ K) →
    IsC1X (ampFn U Θ) ∧ (∀ x v, |ampFn U Θ x v| ≤ G * K) ∧ (∀ j x v, |gradX (ampFn U Θ) j x v| ≤ G * K) ∧
      ∀ j x v, gradX (ampFn U Θ) j x v =
        halfMaxwellian v * gradX (fun y w => hydroAmplitude (U y) (Θ y) w) j x v := by
  let P : Fin 3 ⊕ Unit → Vec3 → ℝ := Sum.elim (fun k v => v k) fun _ => energyMode
  have hP : ∀ i, IsTame (P i) := fun i => by
    match i with
    | .inl k => exact IsTame.coord k
    | .inr _ => exact isTame_energyMode
  choose k hk hkb using fun i => exists_half_mul_bound (hP i)
  refine ⟨∑ i, k i, Finset.sum_nonneg fun i _ => hk i, fun K U Θ hK hU hΘ hUb hΘb => ?_⟩
  let c : Fin 3 ⊕ Unit → Vec3 → ℝ := Sum.elim (fun k x => U x k) fun _ => Θ
  have hc : ∀ i, ContDiff ℝ 1 (c i) := fun i => by
    match i with
    | .inl k => exact hU k
    | .inr _ => exact hΘ
  have hcb : ∀ i x, |c i x| ≤ K ∧ ∀ j, |gradScalar3D (c i) x j| ≤ K := fun i x => by
    match i with
    | .inl k => exact hUb k x
    | .inr _ => exact hΘb x
  have e : (fun y w => hydroAmplitude (U y) (Θ y) w) = comb c P := by
    funext y w
    simp [comb, hydroAmplitude, dot3, c, P, Fintype.sum_sum_type]
  obtain ⟨h1, h2⟩ := gradX_comb hc fun i => (hP i).cont
  obtain ⟨h3, h4⟩ := isC1X_vel_mul H2.continuous_hM h1
  have e' : ampFn U Θ = fun x v => halfMaxwellian v * comb c P x v := by
    rw [← e]; rfl
  have hb : ∀ (a : Fin 3 ⊕ Unit → ℝ) (v : Vec3), (∀ i, |a i| ≤ K) →
      |halfMaxwellian v * ∑ i, a i * P i v| ≤ (∑ i, k i) * K := fun a v ha => by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [mul_left_comm, abs_mul, mul_comm]
    exact mul_le_mul (hkb i v) (ha i) (abs_nonneg _) (hk i)
  rw [e, e']
  refine ⟨h3, fun x v => hb _ v fun i => (hcb i x).1, fun j x v => ?_, h4⟩
  rw [h4, h2]
  exact hb _ v fun i => (hcb i x).2 j

/-! ### The collision operator is linear in the density -/

section Density

variable {G₁ G₂ : ℝ} {F F₁ F₂ : Vec3 → Vec3 → ℝ} {ψ : Vec3 → ℝ}

lemma adjointCollision_add_mul (h1 : IsDensity G₁ F₁) (h2 : IsDensity G₂ F₂) (hψ : VelTame ψ) {x : Vec3} {a : ℝ}
    (h : ∀ w, F x w = F₁ x w + a * F₂ x w) (v : Vec3) :
    adjointCollision F (fun _ => ψ) x v =
      adjointCollision F₁ (fun _ => ψ) x v + a * adjointCollision F₂ (fun _ => ψ) x v := by
  obtain ⟨C, hC, hg⟩ := hψ.growth
  have H1 := (h1.colHyp hψ.cont hC hg).1
  have H2 := (h2.colHyp hψ.cont hC hg).1
  simp only [adjointCollision_eq]
  have e : ∀ w, colJ F (fun _ => ψ) x v w = colJ F₁ (fun _ => ψ) x v w + a * colJ F₂ (fun _ => ψ) x v w := fun w => by
    unfold colJ
    rw [← integral_const_mul, ← integral_add (integrable_colI H1 x v w) ((integrable_colI H2 x v w).const_mul a)]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [colI, h]
    ring
  simp only [e]
  rw [integral_add (integrable_colJ H1 x v) ((integrable_colJ H2 x v).const_mul a), integral_const_mul]

/-- For the density `M` the collision operator is `-L`. -/
lemma adjointCollision_maxwellian {v : Vec3}
    (hI : Integrable (linearizedIntegrand ψ v) ((volume : Measure Vec3).prod sphereMeasure3)) (x : Vec3) :
    adjointCollision (fun _ => unitMaxwellian) (fun _ => ψ) x v = -linearizedCollision ψ v := by
  unfold linearizedCollision
  rw [integral_prod _ hI, ← integral_neg]
  unfold adjointCollision linearizedIntegrand
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [integral_neg, neg_neg]

end Density

/-! ### The equation at a fixed time -/

/-- The leading term and its time derivative, `∑ c_i ψ_i` with the coefficients `(w, φ / c)`. -/
noncomputable def leadFn (χA : Fin 3 → Fin 3 → Vec3 → ℝ) (χJ : Fin 3 → Vec3 → ℝ) (w : ℝ → Vec3 → Vec3)
    (φ : ℝ → Vec3 → ℝ) (s : ℝ) : Vec3 → Vec3 → ℝ := comb (leadCoef (w s) (φ s)) (modeFn χA χJ)

/-- The corrector `χ + p_ac` and its time derivative. -/
noncomputable def corrFn (D : ℝ) (χA : Fin 3 → Fin 3 → Vec3 → ℝ) (χJ : Fin 3 → Vec3 → ℝ) (w m : ℝ → Vec3 → Vec3)
    (φ q : ℝ → Vec3 → ℝ) (s : ℝ) : Vec3 → Vec3 → ℝ := comb (corrCoef D (w s) (m s) (φ s) (q s)) (modeFn χA χJ)

/-- The source `R` of the approximate solution. -/
noncomputable def residual (κ D : ℝ) (χA : Fin 3 → Fin 3 → Vec3 → ℝ) (χJ : Fin 3 → Vec3 → ℝ) (u : ℝ → Vec3 → Vec3)
    (g : ℝ → Vec3 → Vec3 → ℝ) (z : BackwardPair) (w' m' : ℝ → Vec3 → Vec3) (φ' q' : ℝ → Vec3 → ℝ)
    (s : ℝ) (x v : Vec3) : ℝ :=
  -(leadFn χA χJ w' φ' s x v + freeTransport (corrFn D χA χJ z.w (prodField u z.φ) z.φ z.q s) x v +
    adjointCollision (fun y w => halfMaxwellian w * g s y w) (corrFn D χA χJ z.w (prodField u z.φ) z.φ z.q s) x v) -
  κ * corrFn D χA χJ w' m' φ' q' s x v

/-- `∂_s (χ + p_ac) + κ⁻¹ B_{g - √M a} χ`. -/
noncomputable def secondPart (κ D : ℝ) (χA : Fin 3 → Fin 3 → Vec3 → ℝ) (χJ : Fin 3 → Vec3 → ℝ)
    (u : ℝ → Vec3 → Vec3) (θ : ℝ → Vec3 → ℝ) (g : ℝ → Vec3 → Vec3 → ℝ) (z : BackwardPair)
    (w' m' : ℝ → Vec3 → Vec3) (φ' q' : ℝ → Vec3 → ℝ) (s : ℝ) (x v : Vec3) : ℝ :=
  corrFn D χA χJ w' m' φ' q' s x v + κ⁻¹ * adjointCollision
    (fun y w => halfMaxwellian w * (g s y w - ampFn (u s) (θ s) y w))
    (corrFn D χA χJ z.w (prodField u z.φ) z.φ z.q s) x v

section Equation

variable {ν D t A : ℝ} {u : ℝ → Vec3 → Vec3} {θ : ℝ → Vec3 → ℝ} {χA : Fin 3 → Fin 3 → Vec3 → ℝ}
  {χJ : Fin 3 → Vec3 → ℝ} {z : BackwardPair} {w' m' : ℝ → Vec3 → Vec3} {φ' q' : ℝ → Vec3 → ℝ}
  {g : ℝ → Vec3 → Vec3 → ℝ}

lemma velTame_comb {ι : Type*} [Fintype ι] {ψ : ι → Vec3 → ℝ} (hψ : ∀ i, VelTame (ψ i)) (c : ι → Vec3 → ℝ)
    (x : Vec3) : VelTame (comb c ψ x) := .sum _ fun i => (hψ i).const_mul (c i x)

lemma contDiff_leadCoef (h : IsExpansion D t A u z w' m' φ' q') {s : ℝ} (hs : s ∈ Icc 0 t) (i : Idx) :
    ContDiff ℝ 1 (leadCoef (z.w s) (z.φ s) i) := ((h.size_lead s hs i).isCoef one_le_two).contDiff

/-- `L χ = v · ∇ₓ h₀`. -/
lemma linearized_eq_transport (hχ : IsWeightedCorrector ν D χA χJ) (h : IsExpansion D t A u z w' m' φ' q') {s : ℝ}
    (hs : s ∈ Icc 0 t) {x : Vec3} (hdiv : ∑ i : Fin 3, gradScalar3D (fun y => z.w s y i) x i = 0) (v : Vec3) :
    linearizedCollision (correctorVel χA χJ (fun k l => gradScalar3D (fun y => z.w s y k) x l)
      (gradScalar3D (z.φ s) x)) v = freeTransport (leadFn χA χJ z.w z.φ s) x v := by
  rw [(linearizedCollision_correctorVel hχ _ _ v).2]
  obtain ⟨_, _, hφ⟩ := h.curve_φ
  have hg : ∀ (l : Fin 3) (i : Idx), gradScalar3D (leadCoef (z.w s) (z.φ s) i) x l =
      coefOf 0 (fun k => gradScalar3D (fun y => z.w s y k) x l) (gradScalar3D (z.φ s) x l / thermalHeatCapacity) 0 0 i :=
    fun l i => by
      match i with
      | .inl (.inl _) => exact gradScalar3D_const 0 x l
      | .inl (.inr (.inl _)) =>
        have e : leadCoef (z.w s) (z.φ s) (.inl (.inr (.inl ()))) = fun y => thermalHeatCapacity⁻¹ * z.φ s y :=
          funext fun y => div_eq_inv_mul _ _
        exact (congrArg (fun f => gradScalar3D f x l) e).trans
          ((gradScalar3D_const_mul ((hφ.tower s hs).differentiableAt x) _ l).trans (div_eq_inv_mul _ _).symm)
      | .inl (.inr (.inr i)) => rfl
      | .inr (.inl p) => exact gradScalar3D_const 0 x l
      | .inr (.inr i) =>
        refine (gradScalar3D_const (0 / thermalHeatCapacity) x l).trans ?_
        simp [coefOf]
  unfold freeTransport leadFn
  simp only [(gradX_comb (contDiff_leadCoef h hs) fun i => (modeFn_tame hχ i).cont).2, hg, sum_coefOf]
  have h0 : correctorVel χA χJ 0 0 v = 0 := by simp [correctorVel]
  simp only [h0, collisionInvariant, dot3, tracelessStress, heatFluxMode, kroneckerDelta, Fin.sum_univ_three] at hdiv ⊢
  simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]
  linear_combination (-(normSq3 v / 3)) * hdiv

lemma approx_eq_invariant (κ : ℝ) (s : ℝ) (x v : Vec3) :
    leadFn χA χJ z.w z.φ s x v + κ * corrFn D χA χJ z.w (prodField u z.φ) z.φ z.q s x v =
      collisionInvariant (κ * z.q s x) (fun k => z.w s x k +
        κ * (-(1 / thermalHeatCapacity) * (D * gradScalar3D (z.φ s) x k + prodField u z.φ s x k)))
        (z.φ s x / thermalHeatCapacity) v +
      κ * correctorVel χA χJ (fun k l => gradScalar3D (fun y => z.w s y k) x l) (gradScalar3D (z.φ s) x) v := by
  rw [leadFn, corrFn, comb_leadCoef, comb_corrCoef]
  simp only [collisionInvariant, dot3, Fin.sum_univ_three]
  ring

/-- The approximate solution solves the backward equation with the source `R`, at every point. -/
theorem approx_equation (hχ : IsWeightedCorrector ν D χA χJ) (h : IsExpansion D t A u z w' m' φ' q') {s κ G : ℝ}
    (hs : s ∈ Icc 0 t) (hκ : κ ≠ 0) (hg : IsDensity G fun y w => halfMaxwellian w * g s y w) {F : Vec3 → Vec3 → ℝ}
    (hF : ∀ y w, F y w = unitMaxwellian w + κ * halfMaxwellian w * g s y w) {x : Vec3}
    (hdiv : ∑ i : Fin 3, gradScalar3D (fun y => z.w s y i) x i = 0) (v : Vec3) :
    leadFn χA χJ w' φ' s x v + κ * corrFn D χA χJ w' m' φ' q' s x v =
      -(κ⁻¹ * freeTransport (fun y w => leadFn χA χJ z.w z.φ s y w +
        κ * corrFn D χA χJ z.w (prodField u z.φ) z.φ z.q s y w) x v) -
      (κ ^ 2)⁻¹ * adjointCollision F (fun y w => leadFn χA χJ z.w z.φ s y w +
        κ * corrFn D χA χJ z.w (prodField u z.φ) z.φ z.q s y w) x v -
      residual κ D χA χJ u g z w' m' φ' q' s x v := by
  set χ := correctorVel χA χJ (fun k l => gradScalar3D (fun y => z.w s y k) x l) (gradScalar3D (z.φ s) x) with hχd
  have hT : VelTame χ := velTame_correctorVel hχ _ _
  have hψ := fun i => (modeFn_tame hχ i).cont
  -- the transport terms
  have hP0 := (gradX_comb (contDiff_leadCoef h hs) hψ).1
  have hP1 := (gradX_comb (contDiff_corrCoef h hs) hψ).1
  obtain ⟨c1, c2⟩ := isC1X_const_mul hP1 κ
  have tr : freeTransport (fun y w => leadFn χA χJ z.w z.φ s y w +
      κ * corrFn D χA χJ z.w (prodField u z.φ) z.φ z.q s y w) x v = freeTransport (leadFn χA χJ z.w z.φ s) x v +
        κ * freeTransport (corrFn D χA χJ z.w (prodField u z.φ) z.φ z.q s) x v := by
    unfold freeTransport leadFn corrFn
    simp only [(isC1X_add hP0 c1).2, c2, Fin.sum_univ_three]
    ring
  -- the collision terms
  have k1 : adjointCollision F (fun y w => leadFn χA χJ z.w z.φ s y w +
      κ * corrFn D χA χJ z.w (prodField u z.φ) z.φ z.q s y w) x v = κ * adjointCollision F (fun _ => χ) x v :=
    adjointCollision_invariant_add (approx_eq_invariant κ s x) v
  have k2 : adjointCollision F (fun _ => χ) x v = adjointCollision (fun _ => unitMaxwellian) (fun _ => χ) x v +
      κ * adjointCollision (fun y w => halfMaxwellian w * g s y w) (fun _ => χ) x v :=
    adjointCollision_add_mul isDensity_maxwellian hg hT (fun w => by rw [hF]; ring) v
  have k3 : adjointCollision (fun _ => unitMaxwellian) (fun _ => χ) x v =
      -freeTransport (leadFn χA χJ z.w z.φ s) x v := by
    rw [adjointCollision_maxwellian (linearizedCollision_correctorVel hχ _ _ v).1,
      linearized_eq_transport hχ h hs hdiv]
  have k4 : adjointCollision (fun y w => halfMaxwellian w * g s y w)
      (corrFn D χA χJ z.w (prodField u z.φ) z.φ z.q s) x v =
        adjointCollision (fun y w => halfMaxwellian w * g s y w) (fun _ => χ) x v := by
    rw [adjointCollision_invariant_add (a := 1) (k := fun _ => χ)
      (h1 := fun v => by rw [one_mul]; exact comb_corrCoef D _ _ _ _ x v), one_mul]
  rw [tr, k1, k2, k3, residual, k4]
  field_simp
  ring

/-- `R = -(R₁ + κ R₂)`. -/
theorem residual_split (hχ : IsWeightedCorrector ν D χA χJ) {s κ G₁ G₂ : ℝ} (hκ : κ ≠ 0)
    (h1 : IsDensity G₁ fun y w => halfMaxwellian w * ampFn (u s) (θ s) y w)
    (h2 : IsDensity G₂ fun y w => halfMaxwellian w * (g s y w - ampFn (u s) (θ s) y w)) (x v : Vec3) :
    residual κ D χA χJ u g z w' m' φ' q' s x v = -1 * firstPart D χA χJ u θ z w' φ' s x v +
      -κ * secondPart κ D χA χJ u θ g z w' m' φ' q' s x v := by
  have k1 : adjointCollision (fun y w => halfMaxwellian w * g s y w)
      (corrFn D χA χJ z.w (prodField u z.φ) z.φ z.q s) x v =
      adjointCollision (fun y w => halfMaxwellian w * ampFn (u s) (θ s) y w)
        (corrFn D χA χJ z.w (prodField u z.φ) z.φ z.q s) x v +
      1 * adjointCollision (fun y w => halfMaxwellian w * (g s y w - ampFn (u s) (θ s) y w))
        (corrFn D χA χJ z.w (prodField u z.φ) z.φ z.q s) x v :=
    adjointCollision_add_mul (F := fun y w => halfMaxwellian w * g s y w) (x := x) (a := 1)
      (ψ := corrFn D χA χJ z.w (prodField u z.φ) z.φ z.q s x) h1 h2
      (velTame_comb (modeFn_tame hχ) _ x) (fun w => by ring) v
  have k2 : firstPart D χA χJ u θ z w' φ' s x v = leadFn χA χJ w' φ' s x v +
      freeTransport (corrFn D χA χJ z.w (prodField u z.φ) z.φ z.q s) x v +
      adjointCollision (fun y w => halfMaxwellian w * ampFn (u s) (θ s) y w)
        (corrFn D χA χJ z.w (prodField u z.φ) z.φ z.q s) x v := rfl
  rw [residual, k1, k2, secondPart]
  field_simp
  ring

/-! ### Sizes of the parts -/

/-- All parts have a size proportional to the size of the coefficients. -/
theorem exists_part_sizes (hχ : IsWeightedCorrector ν D χA χJ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (t A G₁ B κ : ℝ) (u : ℝ → Vec3 → Vec3) (θ : ℝ → Vec3 → ℝ) (g : ℝ → Vec3 → Vec3 → ℝ) (z : BackwardPair)
      (w' m' : ℝ → Vec3 → Vec3) (φ' q' : ℝ → Vec3 → ℝ), IsExpansion D t A u z w' m' φ' q' → 0 ≤ A → 0 < κ →
      ∀ s ∈ Icc 0 t, IsDensity G₁ (fun y w => halfMaxwellian w * ampFn (u s) (θ s) y w) →
        IsDensity (B * κ) (fun y w => halfMaxwellian w * (g s y w - ampFn (u s) (θ s) y w)) →
        PhaseSize (K * A) (leadFn χA χJ z.w z.φ s) ∧
        PhaseSize (K * A) (corrFn D χA χJ z.w (prodField u z.φ) z.φ z.q s) ∧
        PhaseSize (K * (1 + G₁) * A) (firstPart D χA χJ u θ z w' φ' s) ∧
        PhaseSize (K * (1 + B) * A) (secondPart κ D χA χJ u θ g z w' m' φ' q' s) := by
  have hψ := modeFn_tame hχ
  obtain ⟨K₁, hK₁, h₁⟩ := exists_comb_size hψ
  obtain ⟨K₂, hK₂, h₂⟩ := exists_comb_size (transport_tame hψ)
  obtain ⟨K₃, hK₃, h₃⟩ := exists_collision_size hψ
  refine ⟨12 * (K₁ + K₂ + K₃), by positivity, fun t A G₁ B κ u θ g z w' m' φ' q' h hA hκ s hs hd₁ hd₂ => ?_⟩
  have hG₁ := hd₁.nonneg
  have hB : 0 ≤ B := nonneg_of_mul_nonneg_left hd₂.nonneg hκ
  have hψc := fun i => (hψ i).cont
  have cf : ∀ {c : Idx → Vec3 → ℝ}, (∀ i, Size 2 (c i) A) → ∀ i, IsCoef (3 * A) (c i) := fun hc i =>
    (hc i).isCoef one_le_two
  have s1 := h₁ _ _ (cf (h.size_lead s hs))
  have s2 := h₁ _ _ (cf (h.size_corr s hs))
  have s3 := h₁ _ _ (cf (h.size_lead' s hs))
  have s4 := h₁ _ _ (cf (h.size_corr' s hs))
  have s5 : PhaseSize (K₂ * (3 * A)) (freeTransport (corrFn D χA χJ z.w (prodField u z.φ) z.φ z.q s)) := by
    unfold corrFn
    rw [freeTransport_comb (contDiff_corrCoef h hs) hψc]
    exact h₂ _ _ fun p => ((h.size_corr s hs p.1).grad (n := 1) p.2).isCoef le_rfl
  have s6 := h₃ _ _ _ _ hd₁ (cf (h.size_corr s hs))
  have s7 := h₃ _ _ _ _ hd₂ (cf (h.size_corr s hs))
  have hA3 : 0 ≤ 3 * A := by positivity
  have p1 : 0 ≤ K₁ * A := by positivity
  have p2 : 0 ≤ K₂ * A := by positivity
  have p3 : 0 ≤ K₃ * A := by positivity
  have p4 : 0 ≤ K₁ * A * G₁ := by positivity
  have p5 : 0 ≤ K₂ * A * G₁ := by positivity
  have p6 : 0 ≤ K₃ * A * G₁ := by positivity
  have p7 : 0 ≤ K₁ * A * B := by positivity
  have p8 : 0 ≤ K₂ * A * B := by positivity
  have p9 : 0 ≤ K₃ * A * B := by positivity
  refine ⟨s1.mono (by positivity) (by nlinarith), s2.mono (by positivity) (by nlinarith), ?_, ?_⟩
  · refine ((s3.add s5 (by positivity) (by positivity)).add s6 (by positivity) (by positivity)).mono
      (by positivity) ?_
    nlinarith
  · refine (s4.add (s7.const_mul κ⁻¹) (by positivity) (by positivity)).mono (by positivity) ?_
    have e : |κ⁻¹| * (K₃ * (B * κ) * (3 * A)) = 3 * (K₃ * A * B) := by
      rw [abs_of_pos (inv_pos.mpr hκ)]
      field_simp
    rw [e]
    nlinarith

end Equation

end HardSphereFluctuations.Proofs.Fluctuation.ResidualAux
