-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Background.Gap
public import HardSphereFluctuations.Proofs.Background.LocalExistence
public import HardSphereFluctuations.Proofs.Background.Energy

@[expose] public section

/-!
# The a priori bound on the error `r = g - g^app` in `X` and in `Y`

The bound `R` on `g` is fixed before `κ`. So the quadratic terms are small for small `κ`, and no first exit time
is needed: `global_of_apriori` restarts the local solution with the bound `R`.
-/

namespace HardSphereFluctuations.Proofs.Background

open scoped BigOperators ZeroAtInfty
open MeasureTheory Set

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The error `r = g - g^app` solves Duhamel's formula with the source
`κ⁻² 𝒦 r + κ⁻¹ (Γ(r, r) + 2 Γ(g^app, r)) - λ (S₀ + κ S₁)`. -/
theorem error_duhamel (A : SpaceAlgebra H) {κ T t₁ C : ℝ} (ht₁ : t₁ ∈ Icc 0 T)
    {G₀ : VelY H} {Ga S₀ S₁ G : ℝ → VelY H} (ha : IsApproxSolution A κ T C G₀ Ga S₀ S₁)
    (hG : IsMild A κ t₁ G₀ G) :
    IsDuhamel A κ t₁ (G₀ - Ga 0) (fun r v =>
      (κ ^ 2)⁻¹ • kernelOp (velFn (G r - Ga r)) v +
        κ⁻¹ • (gammaOp A (velFn (G r - Ga r)) (velFn (G r - Ga r)) v +
          (2 : ℝ) • gammaOp A (velFn (Ga r)) (velFn (G r - Ga r)) v) -
        collisionFreq v • (velFn (S₀ r) v + κ • velFn (S₁ r) v)) (fun r => G r - Ga r) := by
  obtain ⟨K, hK, _⟩ := kernelOp_on_Y (H := H)
  obtain ⟨B, hB⟩ := gammaOp_on_Y A
  have hsub : Icc 0 t₁ ⊆ Icc 0 T := Icc_subset_Icc_right ht₁.2
  have ha' : IsDuhamel A κ t₁ (Ga 0) (fun r v => collisionSource A κ (Ga r) v +
      collisionFreq v • (velFn (S₀ r) v + κ • velFn (S₁ r) v)) Ga :=
    fun t ht v => ha.duhamel t (hsub ht) v
  have h := hG.duhamel.sub ha' (fun v => continuousOn_collisionSource A κ hG.continuousOn v) fun v =>
    (continuousOn_collisionSource A κ (ha.continuousOn.mono hsub) v).add
      (((continuousOn_velFn (ha.continuousOn_S₀.mono hsub) v).add
        ((continuousOn_velFn (ha.continuousOn_S₁.mono hsub) v).const_smul κ)).const_smul _)
  convert h using 3 with r v
  have hsymm : velFn (B (G r) (Ga r)) v = velFn (B (Ga r) (G r)) v := by
    have e := gammaOp_comm A (velFn (G r)) (velFn (Ga r)) v
    rw [hB, hB] at e
    exact smul_right_injective H (collisionFreq_ne_zero v) e
  simp only [collisionSource, ← hK, hB, map_sub, sub_apply, velFn_sub, hsymm]
  module

/-- At each time the source of the error equation is `λ N` with `N` in `Y`, and `κ² ‖N‖` is bounded. -/
theorem error_source (A : SpaceAlgebra H) : ∃ c : ℝ, 0 ≤ c ∧ ∀ δ : ℝ, 0 < δ → ∃ Cδ : ℝ, 0 ≤ Cδ ∧
    ∀ (κ : ℝ), 0 < κ → ∀ (r a s₀ s₁ : VelY H), ∃ N : VelY H,
      (∀ v, collisionFreq v • velFn N v = (κ ^ 2)⁻¹ • kernelOp (velFn r) v +
        κ⁻¹ • (gammaOp A (velFn r) (velFn r) v + (2 : ℝ) • gammaOp A (velFn a) (velFn r) v) -
        collisionFreq v • (velFn s₀ v + κ • velFn s₁ v)) ∧
      κ ^ 2 * ‖N‖ ≤ Cδ * Real.sqrt (normXSq (velFn r)) + δ * ‖r‖ +
        κ * (c * ‖r‖ * (‖r‖ + 2 * ‖a‖)) + κ ^ 2 * (‖s₀‖ + κ * ‖s₁‖) := by
  obtain ⟨K, hK, hKδ⟩ := kernelOp_on_Y (H := H)
  obtain ⟨B, hB⟩ := gammaOp_on_Y A
  obtain ⟨M, hM⟩ := invFreq_on_Y (H := H)
  refine ⟨‖B‖, B.opNorm_nonneg, fun δ hδ => ?_⟩
  obtain ⟨C, hC, hCb⟩ := hKδ (δ / (‖M‖ + 1)) (by positivity)
  refine ⟨‖M‖ * C, by positivity, fun κ hκ r a s₀ s₁ => ?_⟩
  refine ⟨(κ ^ 2)⁻¹ • M (K r) + κ⁻¹ • (B r r + (2 : ℝ) • B a r) - (s₀ + κ • s₁), fun v => ?_, ?_⟩
  · have e := hM (K r) v
    rw [hK] at e
    rw [← e, hB, hB]
    simp only [velFn_sub, velFn_add, velFn_smul]
    module
  · have hκ2 : 0 < κ ^ 2 := by positivity
    have n1 : ‖M (K r)‖ ≤ ‖M‖ * C * Real.sqrt (normXSq (velFn r)) + δ * ‖r‖ := by
      have h1 := (M.le_opNorm (K r)).trans (mul_le_mul_of_nonneg_left (hCb r) (norm_nonneg M))
      have h2 : ‖M‖ * (δ / (‖M‖ + 1)) ≤ δ := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith [norm_nonneg M]
      have h3 := mul_le_mul_of_nonneg_right h2 (norm_nonneg r)
      linarith
    have n2 : ‖B r r + (2 : ℝ) • B a r‖ ≤ ‖B‖ * ‖r‖ * (‖r‖ + 2 * ‖a‖) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg zero_le_two]
      have h1 := B.le_opNorm₂ r r
      have h2 := B.le_opNorm₂ a r
      nlinarith
    have n3 : ‖s₀ + κ • s₁‖ ≤ ‖s₀‖ + κ * ‖s₁‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg hκ.le]
    have n4 : κ ^ 2 * ‖(κ ^ 2)⁻¹ • M (K r) + κ⁻¹ • (B r r + (2 : ℝ) • B a r) - (s₀ + κ • s₁)‖ ≤
        ‖M (K r)‖ + κ * ‖B r r + (2 : ℝ) • B a r‖ + κ ^ 2 * ‖s₀ + κ • s₁‖ := by
      have e : κ ^ 2 * ‖(κ ^ 2)⁻¹ • M (K r) + κ⁻¹ • (B r r + (2 : ℝ) • B a r) - (s₀ + κ • s₁)‖ =
          ‖M (K r) + κ • (B r r + (2 : ℝ) • B a r) - κ ^ 2 • (s₀ + κ • s₁)‖ := by
        rw [← Real.norm_of_nonneg hκ2.le, ← norm_smul, Real.norm_of_nonneg hκ2.le]
        congr 1
        have hκ0 : κ ≠ 0 := hκ.ne'
        match_scalars <;> field_simp
      rw [e]
      refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (le_of_eq ?_)) (le_of_eq ?_))
      · rw [norm_smul, Real.norm_of_nonneg hκ.le]
      · rw [norm_smul, Real.norm_of_nonneg hκ2.le]
    have n5 := mul_le_mul_of_nonneg_left n2 hκ.le
    have n6 := mul_le_mul_of_nonneg_left n3 hκ2.le
    linarith

namespace AprioriAux

/-! ### The inner product of `X_λ` on `Y` -/

/-- The inner product of `X_λ`, `∫ λ ⟨f, g⟩ dv`, for `f`, `g` in `Y`. -/
noncomputable def pairL (F G : VelY H) : ℝ :=
  ∫ v : Vec3, collisionFreq v * inner ℝ (velFn F v) (velFn G v)

omit [CompleteSpace H] in
lemma pairL_integrable (F G : VelY H) :
    Integrable (fun v => collisionFreq v * inner ℝ (velFn F v) (velFn G v)) := by
  have h := (((velFn_sq_integrable (F + G)).2.sub (velFn_sq_integrable F).2).sub
    (velFn_sq_integrable G).2).const_mul (1 / 2)
  refine h.congr (Filter.Eventually.of_forall fun v => ?_)
  simp only [Pi.sub_apply, velFn_add, norm_add_sq_real]
  ring

omit [CompleteSpace H] in
lemma pairL_add_right (F G W : VelY H) : pairL F (G + W) = pairL F G + pairL F W := by
  unfold pairL
  rw [← integral_add (pairL_integrable F G) (pairL_integrable F W)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  simp only [velFn_add, inner_add_right]
  ring

omit [CompleteSpace H] in
lemma pairL_smul_right (c : ℝ) (F G : VelY H) : pairL F (c • G) = c * pairL F G := by
  unfold pairL
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  simp only [velFn_smul, real_inner_smul_right]
  ring

omit [CompleteSpace H] in
lemma pairL_comm (F G : VelY H) : pairL F G = pairL G F := by
  unfold pairL
  simp only [real_inner_comm]

omit [CompleteSpace H] in
lemma pairL_sub_right (F G W : VelY H) : pairL F (G - W) = pairL F G - pairL F W := by
  have h : G - W = G + (-1 : ℝ) • W := by module
  rw [h, pairL_add_right, pairL_smul_right]
  ring

omit [CompleteSpace H] in
lemma pairL_sub_left (F G W : VelY H) : pairL (F - G) W = pairL F W - pairL G W := by
  rw [pairL_comm, pairL_sub_right, pairL_comm W F, pairL_comm W G]

omit [CompleteSpace H] in
lemma pairL_self (F : VelY H) : pairL F F = normXlSq (velFn F) := by
  simp only [pairL, normXlSq, real_inner_self_eq_norm_sq]

omit [CompleteSpace H] [InnerProductSpace ℝ H] in
lemma normXlSq_nonneg (f : Vec3 → H) : 0 ≤ normXlSq f :=
  integral_nonneg fun v => mul_nonneg (collisionFreq_pos v).le (sq_nonneg _)

omit [CompleteSpace H] [InnerProductSpace ℝ H] in
lemma normXSq_nonneg (f : Vec3 → H) : 0 ≤ normXSq f := integral_nonneg fun _ => sq_nonneg _

omit [CompleteSpace H] in
/-- The Cauchy-Schwarz inequality in `X_λ`. -/
lemma abs_pairL_le (F G : VelY H) :
    |pairL F G| ≤ Real.sqrt (normXlSq (velFn F)) * Real.sqrt (normXlSq (velFn G)) := by
  rw [← Real.sqrt_mul (normXlSq_nonneg _)]
  refine Real.abs_le_sqrt ?_
  have h : ∀ x : ℝ, 0 ≤ normXlSq (velFn F) * (x * x) + 2 * pairL F G * x + normXlSq (velFn G) := by
    intro x
    have h0 := normXlSq_nonneg (velFn (x • F + G))
    rw [← pairL_self, pairL_add_right, pairL_smul_right, pairL_comm _ F, pairL_comm _ G, pairL_add_right,
      pairL_add_right, pairL_smul_right, pairL_smul_right, pairL_comm G F, pairL_self, pairL_self] at h0
    linarith
  have h1 := discrim_le_zero h
  unfold discrim at h1
  linarith

omit [CompleteSpace H] in
/-- `‖f‖² ≤ 2 ‖g‖² + 2 ‖f - g‖²` in `X_λ`. -/
lemma normXlSq_le_split (F G : VelY H) :
    normXlSq (velFn F) ≤ 2 * normXlSq (velFn G) + 2 * normXlSq (velFn (F - G)) := by
  have h0 := normXlSq_nonneg (velFn ((2 : ℝ) • G - F))
  have e1 : normXlSq (velFn ((2 : ℝ) • G - F)) =
      4 * normXlSq (velFn G) - 4 * pairL F G + normXlSq (velFn F) := by
    simp only [← pairL_self, pairL_sub_right, pairL_sub_left, pairL_smul_right, pairL_comm ((2 : ℝ) • G) _]
    ring
  have e2 : normXlSq (velFn (F - G)) = normXlSq (velFn F) - 2 * pairL F G + normXlSq (velFn G) := by
    simp only [← pairL_self, pairL_sub_right, pairL_sub_left, pairL_comm G F]
    ring
  linarith

/-! ### The invariant part -/

/-- A function orthogonal to the invariants does not see the invariant part of `f`. -/
lemma pairL_invProj_eq_zero {P : VelY H →L[ℝ] VelY H}
    (hP : ∀ (F : VelY H) (v : Vec3), velFn (P F) v = invProj (velFn F) v) {N : VelY H}
    (hN : ∀ i : Fin 5, ∫ v : Vec3, (invMode i v * collisionFreq v) • velFn N v = 0) (F : VelY H) :
    pairL (P F) N = 0 := by
  have hi : ∀ i : Fin 5, Integrable (fun v => inner ℝ (∫ w : Vec3, invMode i w • velFn F w)
      ((invMode i v * collisionFreq v) • velFn N v)) :=
    fun i => (invMode_smul_integrable N i).2.const_inner _
  have h : pairL (P F) N = ∑ i : Fin 5, ∫ v : Vec3, inner ℝ (∫ w : Vec3, invMode i w • velFn F w)
      ((invMode i v * collisionFreq v) • velFn N v) := by
    rw [← integral_finsetSum _ fun i _ => hi i]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    simp only [hP, invProj, sum_inner, Finset.mul_sum, real_inner_smul_left, real_inner_smul_right]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_inner (invMode_smul_integrable N i).2, hN i, inner_zero_right]

/-- Such a function sees only `𝒬 f = f - 𝒫 f`. -/
lemma pairL_eq_of_orth {P : VelY H →L[ℝ] VelY H}
    (hP : ∀ (F : VelY H) (v : Vec3), velFn (P F) v = invProj (velFn F) v) {N : VelY H}
    (hN : ∀ i : Fin 5, ∫ v : Vec3, (invMode i v * collisionFreq v) • velFn N v = 0) (F : VelY H) :
    pairL F N = pairL (F - P F) N := by
  rw [pairL_sub_left, pairL_invProj_eq_zero hP hN, sub_zero]

/-! ### The arithmetic of the energy estimate -/

/-- Absorption of the microscopic part `q` by the gap, for small `κ`. -/
lemma absorb {c₀ K κ e q : ℝ} (hc : 0 < c₀) (hK : 0 ≤ K) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hκc : K * κ ≤ c₀)
    (hq : 0 ≤ q) :
    -(2 * c₀ * (κ ^ 2)⁻¹ * q ^ 2) + K * κ⁻¹ * q * (e + q) + K * q + K * κ * (e + q) ≤
      (2 * K ^ 2 / c₀ + K) * (e ^ 2 + κ ^ 2) := by
  obtain ⟨z, hz, rfl⟩ : ∃ z : ℝ, 0 ≤ z ∧ q = κ * z :=
    ⟨q / κ, by positivity, by field_simp⟩
  have e1 : -(2 * c₀ * (κ ^ 2)⁻¹ * (κ * z) ^ 2) + K * κ⁻¹ * (κ * z) * (e + κ * z) + K * (κ * z) +
      K * κ * (e + κ * z) =
      -(2 * c₀ * z ^ 2) + K * z * e + K * κ * z ^ 2 + K * κ * z + K * κ * e + K * κ * z * κ := by
    field_simp
    ring
  have h1 : K * κ * z ^ 2 ≤ c₀ * z ^ 2 := mul_le_mul_of_nonneg_right hκc (sq_nonneg z)
  have h2 : K * κ * z * κ ≤ K * κ * z := mul_le_of_le_one_right (by positivity) hκ1
  have h3 : K * z * e ≤ c₀ / 2 * z ^ 2 + K ^ 2 / c₀ * e ^ 2 / 2 := by
    have h := sq_nonneg (c₀ * z - K * e)
    have e2 : c₀ / 2 * z ^ 2 + K ^ 2 / c₀ * e ^ 2 / 2 - K * z * e = (c₀ * z - K * e) ^ 2 / (2 * c₀) := by
      field_simp
      ring
    have h' : 0 ≤ (c₀ * z - K * e) ^ 2 / (2 * c₀) := by positivity
    linarith
  have h4 : 2 * (K * κ * z) ≤ c₀ / 2 * z ^ 2 + 2 * (K ^ 2 / c₀ * κ ^ 2) := by
    have e2 : c₀ / 2 * z ^ 2 + 2 * (K ^ 2 / c₀ * κ ^ 2) - 2 * (K * κ * z) =
        (c₀ * z - 2 * (K * κ)) ^ 2 / (2 * c₀) := by
      field_simp
      ring
    have h' : 0 ≤ (c₀ * z - 2 * (K * κ)) ^ 2 / (2 * c₀) := by positivity
    linarith
  have h5 : K * κ * e ≤ K * (e ^ 2 + κ ^ 2) := by
    have h := mul_nonneg hK (sq_nonneg (e - κ))
    have h' : 0 ≤ K * (e ^ 2 + κ ^ 2) := by positivity
    nlinarith
  have h6 : 0 ≤ K ^ 2 / c₀ * e ^ 2 := by positivity
  have e3 : (2 * K ^ 2 / c₀ + K) * (e ^ 2 + κ ^ 2) =
      2 * (K ^ 2 / c₀ * e ^ 2) + 2 * (K ^ 2 / c₀ * κ ^ 2) + K * (e ^ 2 + κ ^ 2) := by ring
  rw [e1, e3]
  linarith

/-- Gronwall's inequality for `E' ≤ K (E + κ²)` on a closed interval. -/
lemma gronwall_add {E E' : ℝ → ℝ} {K a t₁ : ℝ}
    (hE : ∀ t ∈ Icc 0 t₁, HasDerivWithinAt E (E' t) (Icc 0 t₁) t)
    (hb : ∀ t ∈ Icc 0 t₁, E' t ≤ K * (E t + a)) :
    ∀ t ∈ Icc 0 t₁, E t + a ≤ Real.exp (K * t) * (E 0 + a) := by
  have hd : ∀ t ∈ Icc 0 t₁, HasDerivWithinAt (fun s => Real.exp (-(K * s)) * (E s + a))
      (Real.exp (-(K * t)) * (-K) * (E t + a) + Real.exp (-(K * t)) * E' t) (Icc 0 t₁) t := by
    intro t ht
    have h1 : HasDerivAt (fun s : ℝ => Real.exp (-(K * s))) (Real.exp (-(K * t)) * (-K)) t := by
      have h := ((hasDerivAt_id t).const_mul K).neg.exp
      simpa using h
    exact h1.hasDerivWithinAt.mul ((hE t ht).add_const a)
  intro t ht
  have h := image_le_of_deriv_right_le_deriv_boundary
    (f := fun s => Real.exp (-(K * s)) * (E s + a)) (B := fun _ => E 0 + a) (B' := fun _ => 0)
    (fun s hs => (hd s hs).continuousWithinAt)
    (fun s hs => (hd s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hs))
    (by simp) continuousOn_const (fun s _ => hasDerivWithinAt_const _ _ _)
    (fun s hs => by
      have h1 := mul_le_mul_of_nonneg_left (hb s (Ico_subset_Icc_self hs)) (Real.exp_pos (-(K * s))).le
      linarith) ht
  have h2 := mul_le_mul_of_nonneg_left h (Real.exp_pos (K * t)).le
  rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h2

/-! ### The energy estimate at one time -/

/-- `√‖f‖_{X_λ}² ≤ D (‖f‖_X + ‖𝒬 f‖_{X_λ})`. -/
lemma sqrt_normXlSq_le {P : VelY H →L[ℝ] VelY H}
    (hP : ∀ (F : VelY H) (v : Vec3), velFn (P F) v = invProj (velFn F) v) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ F : VelY H, Real.sqrt (normXlSq (velFn F)) ≤
      D * (Real.sqrt (normXSq (velFn F)) + Real.sqrt (normXlSq (velFn (F - P F)))) := by
  obtain ⟨c, hc, hb⟩ := invProj_bound (H := H)
  refine ⟨2 * (c + 1), by positivity, fun F => ?_⟩
  set e := Real.sqrt (normXSq (velFn F)) with he
  set q := Real.sqrt (normXlSq (velFn (F - P F))) with hq
  have he0 : 0 ≤ e := Real.sqrt_nonneg _
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have he2 : normXSq (velFn F) = e ^ 2 := (Real.sq_sqrt (normXSq_nonneg _)).symm
  have hq2 : normXlSq (velFn (F - P F)) = q ^ 2 := (Real.sq_sqrt (normXlSq_nonneg _)).symm
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have h1 := normXlSq_le_split F (P F)
  have h2 : normXlSq (velFn (P F)) ≤ c * e ^ 2 := by
    rw [← he2, show velFn (P F) = invProj (velFn F) from funext (hP F)]
    exact hb F
  rw [hq2] at h1
  have h3 : 2 * (c + 1) * (e ^ 2 + q ^ 2) ≤ (2 * (c + 1)) ^ 2 * (e + q) ^ 2 := by
    have h4 : 2 * (c + 1) ≤ (2 * (c + 1)) ^ 2 := by nlinarith
    have h5 : e ^ 2 + q ^ 2 ≤ (e + q) ^ 2 := by nlinarith [mul_nonneg he0 hq0]
    exact mul_le_mul h4 h5 (by positivity) (by positivity)
  have h6 : 0 ≤ e ^ 2 + c * q ^ 2 := by positivity
  rw [mul_pow]
  nlinarith

omit [CompleteSpace H] in
/-- The norms of `X` and `X_λ` on a ball of `Y`. -/
lemma sqrt_norms_le : ∃ c : ℝ, 0 ≤ c ∧ ∀ (F : VelY H) (ρ : ℝ), ‖F‖ ≤ ρ →
    Real.sqrt (normXSq (velFn F)) ≤ c * ρ ∧ Real.sqrt (normXlSq (velFn F)) ≤ c * ρ := by
  obtain ⟨C, hC, hb⟩ := norms_le_normY (H := H)
  refine ⟨Real.sqrt C, Real.sqrt_nonneg _, fun F ρ hF => ?_⟩
  have h : Real.sqrt (C * ‖F‖ ^ 2) ≤ Real.sqrt C * ρ := by
    rw [Real.sqrt_mul hC, Real.sqrt_sq (norm_nonneg F)]
    exact mul_le_mul_of_nonneg_left hF (Real.sqrt_nonneg _)
  exact ⟨(Real.sqrt_le_sqrt (hb F).1).trans h, (Real.sqrt_le_sqrt (hb F).2).trans h⟩

/-- The gap in terms of `pairL`. -/
lemma gap_pairL [SecondCountableTopology H] {K M P : VelY H →L[ℝ] VelY H}
    (hK : ∀ (F : VelY H) (v : Vec3), velFn (K F) v = kernelOp (velFn F) v)
    (hM : ∀ (F : VelY H) (v : Vec3), collisionFreq v • velFn (M F) v = velFn F v)
    (hP : ∀ (F : VelY H) (v : Vec3), velFn (P F) v = invProj (velFn F) v) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ F : VelY H,
      c₀ * normXlSq (velFn (F - P F)) ≤ pairL F F - pairL F (M (K F)) := by
  obtain ⟨c₀, hc₀, hgap⟩ := hilbert_gap (H := H)
  refine ⟨c₀, hc₀, fun F => ?_⟩
  have e1 : velFn (F - P F) = fun v => velFn F v - invProj (velFn F) v :=
    funext fun v => by rw [velFn_sub, hP]
  have e2 : pairL F F - pairL F (M (K F)) =
      ∫ v : Vec3, inner ℝ (velFn F v) (collisionFreq v • velFn F v - kernelOp (velFn F) v) := by
    rw [← pairL_sub_right]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    simp only [velFn_sub, ← hK, ← hM (K F), ← smul_sub, real_inner_smul_right]
  rw [e1, e2]
  exact hgap F

/-- `Γ(f, g)` is orthogonal to the invariants, in terms of `λ⁻¹ Γ`. -/
lemma gamma_orth_pairL {A : SpaceAlgebra H} {B : VelY H →L[ℝ] VelY H →L[ℝ] VelY H}
    (hB : ∀ (F G : VelY H) (v : Vec3),
      gammaOp A (velFn F) (velFn G) v = collisionFreq v • velFn (B F G) v)
    (F G : VelY H) (i : Fin 5) :
    ∫ v : Vec3, (invMode i v * collisionFreq v) • velFn (B F G) v = 0 := by
  have h := gammaOp_orth A F G i
  simpa only [hB, smul_smul] using h

/-- The bound (4.6) of the collision form, in terms of `λ⁻¹ Γ`. -/
lemma gamma_form_pairL {A : SpaceAlgebra H} {B : VelY H →L[ℝ] VelY H →L[ℝ] VelY H}
    (hB : ∀ (F G : VelY H) (v : Vec3),
      gammaOp A (velFn F) (velFn G) v = collisionFreq v • velFn (B F G) v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F G W : VelY H, |pairL W (B F G)| ≤
      C * Real.sqrt (normXlSq (velFn W)) *
        (Real.sqrt (normXSq (velFn F)) * Real.sqrt (normXlSq (velFn G)) +
          Real.sqrt (normXSq (velFn G)) * Real.sqrt (normXlSq (velFn F))) := by
  obtain ⟨C, hC, hb⟩ := gammaOp_form_bound A
  refine ⟨C, hC, fun F G W => ?_⟩
  have h := hb F G W
  simpa only [pairL, hB, real_inner_smul_right] using h

/-- The energy estimate at one time: for small `κ` the rate of `‖r‖_X²` is at most `L (‖r‖_X² + κ²)`. -/
theorem energy_rate [SecondCountableTopology H] (A : SpaceAlgebra H) {K M : VelY H →L[ℝ] VelY H}
    {B : VelY H →L[ℝ] VelY H →L[ℝ] VelY H}
    (hK : ∀ (F : VelY H) (v : Vec3), velFn (K F) v = kernelOp (velFn F) v)
    (hM : ∀ (F : VelY H) (v : Vec3), collisionFreq v • velFn (M F) v = velFn F v)
    (hB : ∀ (F G : VelY H) (v : Vec3),
      gammaOp A (velFn F) (velFn G) v = collisionFreq v • velFn (B F G) v)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∃ κ₁ L : ℝ, 0 < κ₁ ∧ 0 ≤ L ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₁ → ∀ r a s₀ s₁ : VelY H,
      ‖r‖ ≤ ρ → ‖a‖ ≤ ρ → ‖s₀‖ ≤ ρ → ‖s₁‖ ≤ ρ →
      (∀ i : Fin 5, ∫ v : Vec3, (invMode i v * collisionFreq v) • velFn s₀ v = 0) →
      2 * pairL r ((κ ^ 2)⁻¹ • M (K r) + κ⁻¹ • (B r r + (2 : ℝ) • B a r) - (s₀ + κ • s₁) -
        (κ ^ 2)⁻¹ • r) ≤ L * (normXSq (velFn r) + κ ^ 2) := by
  obtain ⟨P, hP⟩ := invProj_on_Y (H := H)
  obtain ⟨c₀, hc₀, hgap⟩ := gap_pairL hK hM hP
  obtain ⟨D, hD, hDb⟩ := sqrt_normXlSq_le hP
  obtain ⟨C, hC, hΓ⟩ := gamma_form_pairL hB
  obtain ⟨n, hn, hnb⟩ := sqrt_norms_le (H := H)
  set β : ℝ := n * ρ with hβ
  have hβ0 : 0 ≤ β := by positivity
  set J : ℝ := 4 * C * β * (2 * D + 1) + 2 * β + 2 * β * D with hJ
  have hJ0 : 0 ≤ J := by positivity
  refine ⟨min 1 (c₀ / (J + 1)), 2 * J ^ 2 / c₀ + J, lt_min one_pos (by positivity), by positivity, ?_⟩
  intro κ hκ hκle r a s₀ s₁ hr ha hs₀ hs₁ horth
  have hκ1 : κ ≤ 1 := hκle.trans (min_le_left _ _)
  have hκJ : J * κ ≤ c₀ := by
    have h := (le_div_iff₀ (by positivity)).mp (hκle.trans (min_le_right _ _))
    nlinarith
  set e := Real.sqrt (normXSq (velFn r)) with he
  set q := Real.sqrt (normXlSq (velFn (r - P r))) with hq
  set l := Real.sqrt (normXlSq (velFn r)) with hl
  have he0 : 0 ≤ e := Real.sqrt_nonneg _
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hl0 : 0 ≤ l := Real.sqrt_nonneg _
  have he2 : normXSq (velFn r) = e ^ 2 := (Real.sq_sqrt (normXSq_nonneg _)).symm
  have hq2 : normXlSq (velFn (r - P r)) = q ^ 2 := (Real.sq_sqrt (normXlSq_nonneg _)).symm
  have heβ : e ≤ β := (hnb r ρ hr).1
  have hlD : l ≤ D * (e + q) := hDb r
  have hg := hgap r
  rw [hq2] at hg
  -- the quadratic terms
  have t1 : |pairL r (B r r)| ≤ C * q * (2 * β * l) := by
    rw [pairL_eq_of_orth hP (gamma_orth_pairL hB r r) r]
    refine (hΓ r r (r - P r)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have h := mul_le_mul_of_nonneg_right heβ hl0
    linarith
  have t2 : |pairL r (B a r)| ≤ C * q * (β * l + e * β) := by
    rw [pairL_eq_of_orth hP (gamma_orth_pairL hB a r) r]
    refine (hΓ a r (r - P r)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact add_le_add (mul_le_mul_of_nonneg_right (hnb a ρ ha).1 hl0)
      (mul_le_mul_of_nonneg_left (hnb a ρ ha).2 he0)
  -- the residual
  have t3 : |pairL r s₀| ≤ q * β := by
    rw [pairL_eq_of_orth hP horth r]
    exact (abs_pairL_le _ _).trans (mul_le_mul_of_nonneg_left (hnb s₀ ρ hs₀).2 hq0)
  have t4 : |pairL r s₁| ≤ D * (e + q) * β :=
    (abs_pairL_le _ _).trans (mul_le_mul hlD (hnb s₁ ρ hs₁).2 (Real.sqrt_nonneg _) (by positivity))
  have t5 : 2 * (pairL r (B r r) + 2 * pairL r (B a r)) ≤ 4 * C * β * (2 * D + 1) * (q * (e + q)) := by
    have h1 := (le_abs_self _).trans t1
    have h2 := (le_abs_self _).trans t2
    have h3 : C * q * β * l ≤ C * q * β * (D * (e + q)) := mul_le_mul_of_nonneg_left hlD (by positivity)
    have h4 : 0 ≤ C * q * β * q := by positivity
    linarith
  have t6 := mul_le_mul_of_nonneg_left t5 (inv_pos.mpr hκ).le
  have t7 := mul_le_mul_of_nonneg_left hg (inv_pos.mpr (pow_pos hκ 2)).le
  have t8 := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans t4) hκ.le
  have t9 := (neg_le_abs _).trans t3
  have hab := absorb (e := e) (q := q) hc₀ hJ0 hκ hκ1 hκJ hq0
  -- each term is bounded by its multiple of `J`
  have j1 : κ⁻¹ * (4 * C * β * (2 * D + 1) * (q * (e + q))) ≤ J * κ⁻¹ * q * (e + q) := by
    have h : 4 * C * β * (2 * D + 1) ≤ J := by
      have h' : 0 ≤ 2 * β + 2 * β * D := by positivity
      linarith
    have h' := mul_le_mul_of_nonneg_right h (show 0 ≤ κ⁻¹ * (q * (e + q)) by positivity)
    linarith
  have j2 : 2 * (q * β) ≤ J * q := by
    have h : 2 * β ≤ J := by
      have h' : 0 ≤ 4 * C * β * (2 * D + 1) + 2 * β * D := by positivity
      linarith
    have h' := mul_le_mul_of_nonneg_right h hq0
    linarith
  have j3 : 2 * (κ * (D * (e + q) * β)) ≤ J * κ * (e + q) := by
    have h : 2 * β * D ≤ J := by
      have h' : 0 ≤ 4 * C * β * (2 * D + 1) + 2 * β := by positivity
      linarith
    have h' := mul_le_mul_of_nonneg_right h (show 0 ≤ κ * (e + q) by positivity)
    linarith
  simp only [pairL_sub_right, pairL_add_right, pairL_smul_right]
  rw [he2]
  refine le_trans ?_ hab
  linarith

/-! ### The path of errors -/

omit [CompleteSpace H] in
/-- A path given by Duhamel's formula starts at its datum. -/
lemma duhamel_zero {A : SpaceAlgebra H} {κ T : ℝ} (hT : 0 ≤ T) {G₀ : VelY H} {S : ℝ → Vec3 → H}
    {G : ℝ → VelY H} (h : IsDuhamel A κ T G₀ S G) : G 0 = G₀ := by
  refine velFn_ext fun v => ?_
  have h0 := h 0 (left_mem_Icc.mpr hT) v
  simpa [A.shift_zero] using h0

/-- The error path has a source `λ N` with `N` continuous in `Y`, and its `X` norm is differentiable. -/
lemma error_energy (A : SpaceAlgebra H) {K M : VelY H →L[ℝ] VelY H}
    {B : VelY H →L[ℝ] VelY H →L[ℝ] VelY H}
    (hK : ∀ (F : VelY H) (v : Vec3), velFn (K F) v = kernelOp (velFn F) v)
    (hM : ∀ (F : VelY H) (v : Vec3), collisionFreq v • velFn (M F) v = velFn F v)
    (hB : ∀ (F G : VelY H) (v : Vec3),
      gammaOp A (velFn F) (velFn G) v = collisionFreq v • velFn (B F G) v)
    {κ T t₁ C : ℝ} (hκ : 0 < κ) (h₁ : 0 < t₁) (h₁T : t₁ ≤ T) {G₀ : VelY H} {Ga S₀ S₁ G : ℝ → VelY H}
    (ha : IsApproxSolution A κ T C G₀ Ga S₀ S₁) (hG : IsMild A κ t₁ G₀ G) :
    ∀ t ∈ Icc 0 t₁, HasDerivWithinAt (fun s => normXSq (velFn (G s - Ga s)))
      (2 * pairL (G t - Ga t) ((κ ^ 2)⁻¹ • M (K (G t - Ga t)) +
        κ⁻¹ • (B (G t - Ga t) (G t - Ga t) + (2 : ℝ) • B (Ga t) (G t - Ga t)) - (S₀ t + κ • S₁ t) -
          (κ ^ 2)⁻¹ • (G t - Ga t))) (Icc 0 t₁) t := by
  have hsub : Icc 0 t₁ ⊆ Icc 0 T := Icc_subset_Icc_right h₁T
  have hac := ha.continuousOn.mono hsub
  have hrc : ContinuousOn (fun t => G t - Ga t) (Icc 0 t₁) := hG.continuousOn.sub hac
  have hNc : ContinuousOn (fun t => (κ ^ 2)⁻¹ • M (K (G t - Ga t)) +
      κ⁻¹ • (B (G t - Ga t) (G t - Ga t) + (2 : ℝ) • B (Ga t) (G t - Ga t)) - (S₀ t + κ • S₁ t))
      (Icc 0 t₁) := by
    have c1 : ContinuousOn (fun t => M (K (G t - Ga t))) (Icc 0 t₁) :=
      M.continuous.comp_continuousOn (K.continuous.comp_continuousOn hrc)
    have c2 : ContinuousOn (fun t => B (G t - Ga t)) (Icc 0 t₁) := B.continuous.comp_continuousOn hrc
    have c3 : ContinuousOn (fun t => B (Ga t)) (Icc 0 t₁) := B.continuous.comp_continuousOn hac
    have c4 := (c2.clm_apply hrc).add ((c3.clm_apply hrc).const_smul (2 : ℝ))
    have c5 := (ha.continuousOn_S₀.mono hsub).add ((ha.continuousOn_S₁.mono hsub).const_smul κ)
    exact ((c1.const_smul (κ ^ 2)⁻¹).add (c4.const_smul κ⁻¹)).sub c5
  have hd := error_duhamel A ⟨h₁.le, h₁T⟩ ha hG
  have hd' : IsDuhamel A κ t₁ (G₀ - Ga 0) (fun t v => collisionFreq v •
      velFn ((κ ^ 2)⁻¹ • M (K (G t - Ga t)) +
        κ⁻¹ • (B (G t - Ga t) (G t - Ga t) + (2 : ℝ) • B (Ga t) (G t - Ga t)) - (S₀ t + κ • S₁ t)) v)
      (fun t => G t - Ga t) := by
    convert hd using 3 with t v
    rw [← hK, ← hM (K _), hB, hB]
    simp only [velFn_sub, velFn_add, velFn_smul]
    module
  intro t ht
  convert duhamel_energy A hκ h₁ hrc hNc hd' t ht using 2
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  simp only [velFn_sub, velFn_smul]

end AprioriAux

/-- The `X` bound: `‖r‖_X² ≤ C₁ κ²` on `[0, t₁]`, from the energy identity, the gap and Gronwall. -/
theorem error_normX [SecondCountableTopology H] (A : SpaceAlgebra H) (T C R : ℝ) (hT : 0 < T) :
    ∃ κ₁ C₁ : ℝ, 0 < κ₁ ∧ 0 ≤ C₁ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₁ → ∀ (G₀ : VelY H) (Ga S₀ S₁ : ℝ → VelY H),
      IsApproxSolution A κ T C G₀ Ga S₀ S₁ → ∀ t₁ ∈ Icc 0 T, ∀ G : ℝ → VelY H, IsMild A κ t₁ G₀ G →
      (∀ t ∈ Icc 0 t₁, ‖G t‖ ≤ R) → ∀ t ∈ Icc 0 t₁, normXSq (velFn (G t - Ga t)) ≤ C₁ * κ ^ 2 := by
  obtain ⟨K, hK, _⟩ := kernelOp_on_Y (H := H)
  obtain ⟨B, hB⟩ := gammaOp_on_Y A
  obtain ⟨M, hM⟩ := invFreq_on_Y (H := H)
  obtain ⟨n, hn, hnb⟩ := norms_le_normY (H := H)
  obtain ⟨κ₁, L, hκ₁, hL, hrate⟩ := AprioriAux.energy_rate A hK hM hB (ρ := |R| + |C|) (by positivity)
  refine ⟨κ₁, Real.exp (L * T) * (n * C ^ 2 + 1), hκ₁, by positivity, ?_⟩
  intro κ hκ hκle G₀ Ga S₀ S₁ ha t₁ ht₁ G hG hGR t ht
  have hsub : Icc 0 t₁ ⊆ Icc 0 T := Icc_subset_Icc_right ht₁.2
  -- the datum
  have h0 : normXSq (velFn (G 0 - Ga 0)) ≤ n * C ^ 2 * κ ^ 2 := by
    rw [AprioriAux.duhamel_zero ht₁.1 hG.duhamel]
    refine (hnb _).1.trans ?_
    have h := pow_le_pow_left₀ (norm_nonneg _) ha.initial 2
    rw [mul_pow] at h
    exact (mul_le_mul_of_nonneg_left h hn).trans (le_of_eq (by ring))
  -- Gronwall
  have hgr : normXSq (velFn (G t - Ga t)) + κ ^ 2 ≤
      Real.exp (L * t) * (normXSq (velFn (G 0 - Ga 0)) + κ ^ 2) := by
    rcases ht₁.1.eq_or_lt with h₁ | h₁
    · obtain rfl : t = 0 := le_antisymm (h₁ ▸ ht.2) ht.1
      simp
    · refine AprioriAux.gronwall_add (E := fun s => normXSq (velFn (G s - Ga s)))
        (AprioriAux.error_energy A hK hM hB hκ h₁ ht₁.2 ha hG) (fun s hs => ?_) t ht
      obtain ⟨b1, b2, b3⟩ := ha.norm_le s (hsub hs)
      have hC : C ≤ |R| + |C| := (le_abs_self C).trans (le_add_of_nonneg_left (abs_nonneg R))
      exact hrate κ hκ hκle _ _ _ _ ((norm_sub_le _ _).trans
        (add_le_add ((hGR s hs).trans (le_abs_self R)) (b1.trans (le_abs_self C))))
        (b1.trans hC) (b2.trans hC) (b3.trans hC) (ha.orth s (hsub hs))
  have hexp : Real.exp (L * t) ≤ Real.exp (L * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hsub ht).2 hL)
  have h1 : Real.exp (L * t) * (normXSq (velFn (G 0 - Ga 0)) + κ ^ 2) ≤
      Real.exp (L * T) * (n * C ^ 2 * κ ^ 2 + κ ^ 2) :=
    mul_le_mul hexp (by linarith) (add_nonneg (AprioriAux.normXSq_nonneg _) (sq_nonneg κ))
      (Real.exp_pos _).le
  have h2 := sq_nonneg κ
  linarith

/-- The `Y` bound: `‖r‖_Y ≤ C₁ κ` on `[0, t₁]`, from the damped formula, (4.7) and the `X` bound. -/
theorem error_normY [SecondCountableTopology H] (A : SpaceAlgebra H) (T C R : ℝ) (hT : 0 < T) :
    ∃ κ₁ C₁ : ℝ, 0 < κ₁ ∧ 0 ≤ C₁ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₁ → ∀ (G₀ : VelY H) (Ga S₀ S₁ : ℝ → VelY H),
      IsApproxSolution A κ T C G₀ Ga S₀ S₁ → ∀ t₁ ∈ Icc 0 T, ∀ G : ℝ → VelY H, IsMild A κ t₁ G₀ G →
      (∀ t ∈ Icc 0 t₁, ‖G t‖ ≤ R) → ∀ t ∈ Icc 0 t₁, ‖G t - Ga t‖ ≤ C₁ * κ := by
  obtain ⟨κx, Cx, hκx, hCx, hX⟩ := error_normX A T C R hT
  obtain ⟨c, hc, hsrc⟩ := error_source A
  obtain ⟨Cδ, hCδ, hN⟩ := hsrc (1 / 4) (by norm_num)
  set Q : ℝ := c * (|R| + 3 * |C|) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  refine ⟨min (min 1 κx) (1 / (4 * (Q + 1))), 2 * (3 * |C| + Cδ * Real.sqrt Cx),
    lt_min (lt_min one_pos hκx) (by positivity), by positivity, ?_⟩
  intro κ hκ hκle G₀ Ga S₀ S₁ ha t₁ ht₁ G hG hGR
  have hκ1 : κ ≤ 1 := hκle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hκκx : κ ≤ κx := hκle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hκQ : κ * Q ≤ 1 / 4 := by
    have h := (le_div_iff₀ (by positivity)).mp (hκle.trans (min_le_right _ _))
    nlinarith
  have hsub : Icc 0 t₁ ⊆ Icc 0 T := Icc_subset_Icc_right ht₁.2
  have hrc : ContinuousOn (fun t => G t - Ga t) (Icc 0 t₁) := hG.continuousOn.sub (ha.continuousOn.mono hsub)
  -- the largest value of the error on `[0, t₁]`
  obtain ⟨t', ht', hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht₁.1) hrc.norm
  set Y : ℝ := ‖G t' - Ga t'‖ with hY
  have hYb : ∀ t ∈ Icc 0 t₁, ‖G t - Ga t‖ ≤ Y := fun t ht => hmax ht
  have hY0 : 0 ≤ Y := norm_nonneg _
  have hYR : Y ≤ |R| + |C| := (norm_sub_le _ _).trans (add_le_add ((hGR t' ht').trans (le_abs_self R))
    ((ha.norm_le t' (hsub ht')).1.trans (le_abs_self C)))
  choose N hNeq hNb using fun t => hN κ hκ (G t - Ga t) (Ga t) (S₀ t) (S₁ t)
  have hd : IsDuhamel A κ t₁ (G₀ - Ga 0) (fun r v => collisionFreq v • velFn (N r) v) (fun r => G r - Ga r) := by
    have h := error_duhamel A ht₁ ha hG
    convert h using 3 with r v
    exact hNeq r v
  -- the bound of the source
  have hNle : ∀ r ∈ Icc 0 t₁, ‖N r‖ ≤ (κ ^ 2)⁻¹ * (Cδ * Real.sqrt Cx * κ + Y / 2 + 2 * |C| * κ) := by
    intro r hr
    have h1 := hNb r
    have hx : Real.sqrt (normXSq (velFn (G r - Ga r))) ≤ Real.sqrt Cx * κ := by
      refine (Real.sqrt_le_sqrt (hX κ hκ hκκx G₀ Ga S₀ S₁ ha t₁ ht₁ G hG hGR r hr)).trans (le_of_eq ?_)
      rw [Real.sqrt_mul hCx, Real.sqrt_sq hκ.le]
    have h2 := mul_le_mul_of_nonneg_left hx hCδ
    have h3 := hYb r hr
    obtain ⟨b1, b2, b3⟩ := ha.norm_le r (hsub hr)
    have b1' := b1.trans (le_abs_self C)
    have b2' := b2.trans (le_abs_self C)
    have b3' := b3.trans (le_abs_self C)
    have h4 : c * ‖G r - Ga r‖ * (‖G r - Ga r‖ + 2 * ‖Ga r‖) ≤ Q * Y := by
      have h5 : ‖G r - Ga r‖ + 2 * ‖Ga r‖ ≤ |R| + 3 * |C| := by linarith
      calc c * ‖G r - Ga r‖ * (‖G r - Ga r‖ + 2 * ‖Ga r‖) ≤ c * Y * (|R| + 3 * |C|) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h3 hc) h5 (by positivity) (by positivity)
        _ = Q * Y := by rw [hQ]; ring
    have h6 := mul_le_mul_of_nonneg_left h4 hκ.le
    have h7 : κ * (Q * Y) ≤ 1 / 4 * Y := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hκQ hY0
    have h8 : κ ^ 2 * (‖S₀ r‖ + κ * ‖S₁ r‖) ≤ 2 * |C| * κ := by
      have h9 : κ * ‖S₁ r‖ ≤ 1 * |C| := mul_le_mul hκ1 b3' (norm_nonneg _) zero_le_one
      have h10 : κ ^ 2 ≤ κ := by nlinarith
      calc κ ^ 2 * (‖S₀ r‖ + κ * ‖S₁ r‖) ≤ κ * (2 * |C|) :=
            mul_le_mul h10 (by linarith) (by positivity) hκ.le
        _ = 2 * |C| * κ := by ring
    rw [← div_eq_inv_mul, le_div_iff₀ (by positivity), mul_comm]
    linarith
  have hinit := ha.initial.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hκ.le)
  have hκ2 : κ ^ 2 ≠ 0 := by positivity
  have hbound : Y ≤ ‖G₀ - Ga 0‖ + κ ^ 2 * ((κ ^ 2)⁻¹ * (Cδ * Real.sqrt Cx * κ + Y / 2 + 2 * |C| * κ)) :=
    duhamel_norm_le A hκ hd ht' fun r hr => hNle r ⟨hr.1, hr.2.trans ht'.2⟩
  rw [mul_inv_cancel_left₀ hκ2] at hbound
  intro t ht
  refine (hYb t ht).trans ?_
  linarith

end HardSphereFluctuations.Proofs.Background
