-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Fluctuation.BackwardFluid
public import HardSphereFluctuations.Proofs.Fluctuation.Corrector
public import HardSphereFluctuations.Proofs.Fluctuation.Residual.Assembly

@[expose] public section

/-!
# The residual of the approximate backward solution

For `h = h₀ + κ (χ + p_ac)` the singular terms cancel, and `(∂_s + 𝒜_s) h` is the sum of
`∂_s h₀ + (T_v + B_{√M a}) χ + T_v p_ac`, whose projection on the collision invariants vanishes, and of terms of order `κ`.
-/

namespace HardSphereFluctuations.Proofs.Fluctuation

open scoped BigOperators ENNReal
open MeasureTheory Set
open HardSphereFluctuations.Lemma62

namespace ResidualAux

section

variable {ν D t A κ δ : ℝ} {u : ℝ → Vec3 → Vec3} {θ : ℝ → Vec3 → ℝ} {χA : Fin 3 → Fin 3 → Vec3 → ℝ}
  {χJ : Fin 3 → Vec3 → ℝ} {z : BackwardPair} {w' m' : ℝ → Vec3 → Vec3} {φ' q' : ℝ → Vec3 → ℝ}
  {F g : ℝ → Vec3 → Vec3 → ℝ}

lemma approxTerm_eq_comb (κ D : ℝ) (u : ℝ → Vec3 → Vec3) (z : BackwardPair) (s : ℝ) :
    approxTerm κ D u χA χJ z s =
      comb (approxCoef κ D z.w (prodField u z.φ) z.φ z.q s) (modeFn χA χJ) := by
  funext x v
  obtain ⟨h1, h2⟩ := approxTerm_parts (χA := χA) (χJ := χJ) D u z s x v
  rw [comb_approxCoef, approxTerm, h1, h2]
  rfl

lemma approxTerm_sub_leading (κ D : ℝ) (u : ℝ → Vec3 → Vec3) (z : BackwardPair) (s : ℝ) :
    (fun x v => approxTerm κ D u χA χJ z s x v - leadingTerm z s x v) =
      fun x v => κ * corrFn D χA χJ z.w (prodField u z.φ) z.φ z.q s x v := by
  funext x v
  obtain ⟨-, h2⟩ := approxTerm_parts (χA := χA) (χJ := χJ) D u z s x v
  rw [approxTerm, h2, add_sub_cancel_left]
  rfl

/-- The weak equation of the approximate solution. -/
lemma approxTerm_weak (hχ : IsWeightedCorrector ν D χA χJ) (hκ : κ ≠ 0) (h : IsExpansion D t A u z w' m' φ' q')
    {G : ℝ} (hgc : Continuous fun q : ℝ × Vec3 × Vec3 => g q.1 q.2.1 q.2.2)
    (hd : ∀ s ∈ Icc 0 t, IsDensity G fun y w => halfMaxwellian w * g s y w)
    (hF : ∀ s ∈ Icc 0 t, ∀ y w, F s y w = unitMaxwellian w + κ * halfMaxwellian w * g s y w)
    (hdiv : ∀ s ∈ Icc 0 t, ∀ x : Vec3, ∑ i : Fin 3, gradScalar3D (fun y => z.w s y i) x i = 0)
    {φ : Vec3 → Vec3 → ℝ} (hφ : IsTestFunction φ) {s₁ s₂ : ℝ} (h1 : 0 ≤ s₁) (h12 : s₁ ≤ s₂) (h2 : s₂ ≤ t) :
    (∫ p : Vec3 × Vec3, approxTerm κ D u χA χJ z s₂ p.1 p.2 * φ p.1 p.2 ∂phaseVol) -
        ∫ p : Vec3 × Vec3, approxTerm κ D u χA χJ z s₁ p.1 p.2 * φ p.1 p.2 ∂phaseVol =
      ∫ s in Icc s₁ s₂,
        (κ⁻¹ * (∫ p : Vec3 × Vec3, approxTerm κ D u χA χJ z s p.1 p.2 * freeTransport φ p.1 p.2 ∂phaseVol) -
          (κ ^ 2)⁻¹ * (∫ p : Vec3 × Vec3,
            adjointCollision (F s) (approxTerm κ D u χA χJ z s) p.1 p.2 * φ p.1 p.2 ∂phaseVol) -
          ∫ p : Vec3 × Vec3, residual κ D χA χJ u g z w' m' φ' q' s p.1 p.2 * φ p.1 p.2 ∂phaseVol) := by
  have hψ := fun i => (modeFn_tame hχ i).cont
  have hcurve := h.approx_curve κ
  have c1 := contOn_comb (ψ := modeFn χA χJ) (c := approxCoef κ D z.w (prodField u z.φ) z.φ z.q)
    (fun i => (hcurve i).continuousOn) hψ
  have c2 := contOn_comb (ψ := modeFn χA χJ) (c := approxCoef κ D w' m' φ' q')
    (fun i => (hcurve i).continuousOn') hψ
  have cR := contOn_residual κ hχ h hgc hd
  simp only [approxTerm_eq_comb]
  rw [integral_increment (fun s hs x v => hasDeriv_comb hcurve hs x v) c1 c2 hφ.1.continuous hφ.2 h1 h12 h2]
  refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
  have hs' : s ∈ Icc 0 t := ⟨h1.trans hs.1, hs.2.trans h2⟩
  have hC1 := (gradX_comb (ψ := modeFn χA χJ) (c := approxCoef κ D z.w (prodField u z.φ) z.φ z.q s)
    (fun i => by
      obtain ⟨_, _, hi⟩ := hcurve i
      exact (hi.tower s hs').contDiff) hψ).1
  refine integral_equation hκ hC1 (c2.slice hs') (cR.slice hs') hφ fun x v => ?_
  have e : comb (approxCoef κ D z.w (prodField u z.φ) z.φ z.q s) (modeFn χA χJ) = fun y w =>
      leadFn χA χJ z.w z.φ s y w + κ * corrFn D χA χJ z.w (prodField u z.φ) z.φ z.q s y w :=
    funext fun y => funext fun w => comb_approxCoef κ _ _ _ _ s y w
  rw [e, comb_approxCoef]
  exact approx_equation hχ h hs' hκ (hd s hs') (hF s hs') (hdiv s hs' x) v

end

end ResidualAux

section

variable {ν D T : ℝ} {u : ℝ → Vec3 → Vec3} {θ p : ℝ → Vec3 → ℝ} {χA : Fin 3 → Fin 3 → Vec3 → ℝ}
  {χJ : Fin 3 → Vec3 → ℝ}

open ResidualAux in
/-- The approximate solution is an energy solution with a source of cost at most `(C κ N)²`, and it differs from
`h₀` by at most `C κ N` in the energy norm. -/
theorem approxTerm_isEnergySolution (hν : 0 < ν) (hD : 0 < D) (hT : 0 < T)
    (hfluid : IsStrongFluidSolution ν D T u θ p) (hχ : IsWeightedCorrector ν D χA χJ) {B δ : ℝ} (hB : 0 ≤ B)
    (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ κ : ℝ, 0 < κ → κ ≤ 1 → ∀ F g : ℝ → Vec3 → Vec3 → ℝ, IsCloseBackground T B κ u θ F g →
      ∀ t : ℝ, 0 < t → t ≤ T → ∀ (w₁ : Vec3 → Vec3) (φ₁ : Vec3 → ℝ) (z : BackwardPair) (N : ℝ),
        IsBackwardFluid ν D u θ t w₁ φ₁ z → PairSize 5 w₁ φ₁ N →
        (∃ R : ℝ → Vec3 → Vec3 → ℝ, IsMeasurableOn t R ∧
          IsEnergySolution κ t δ F (approxTerm κ D u χA χJ z t) R (approxTerm κ D u χA χJ z) ∧
          adjointSourceCost κ t R ≤ ENNReal.ofReal ((C * κ * N) ^ 2)) ∧
        ∀ s ∈ Icc 0 t, adjointEnergy δ (fun x v => approxTerm κ D u χA χJ z s x v - leadingTerm z s x v) ≤
          ENNReal.ofReal ((C * κ * N) ^ 2) := by
  obtain ⟨C₁, hC₁, hexp⟩ := exists_expansion hν hD hT hfluid
  obtain ⟨K, hK, hsizes⟩ := exists_part_sizes hχ
  obtain ⟨G, hG, hamp⟩ := exists_amplitude_density hT hfluid
  obtain ⟨E, hE, hen⟩ := exists_energy_bounds δ
  obtain ⟨L, hL, hcost⟩ := exists_cost_bound hT
  refine ⟨(1 + E + L) * (K * (2 + G + B)) * C₁, by positivity, ?_⟩
  intro κ hκ hκ1 F g hbg t ht htT w₁ φ₁ z N hz hN
  obtain ⟨hN0, w', m', φ', q', h⟩ := hexp t ht htT w₁ φ₁ z N hz hN
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right htT
  have hA : 0 ≤ C₁ * N := mul_nonneg hC₁ hN0
  have hψ := modeFn_tame hχ
  have hdg : ∀ s ∈ Icc 0 t, IsDensity B fun y w => halfMaxwellian w * g s y w := fun s hs =>
    isDensity_background hbg.1 (hsub hs)
  have hdd : ∀ s ∈ Icc 0 t, IsDensity (B * κ) fun y w =>
      halfMaxwellian w * (g s y w - ampFn (u s) (θ s) y w) := fun s hs =>
    isDensity_difference hbg (hsub hs) (hamp s (hsub hs)).2.1 (hamp s (hsub hs)).2.2.1
  have hsz := fun s hs => hsizes t _ G B κ u θ g z w' m' φ' q' h hA hκ s hs (hamp s (hsub hs)).2.2.2 (hdd s hs)
  -- the size of the approximate solution
  have hP : ∀ s ∈ Icc 0 t, PhaseSize (2 * (K * (C₁ * N) + |κ| * (K * (C₁ * N)))) (approxTerm κ D u χA χJ z s) :=
    fun s hs => by
      have h1 := (hsz s hs).1.add ((hsz s hs).2.1.const_mul κ) (by positivity) (by positivity)
      rwa [show (fun x v => leadFn χA χJ z.w z.φ s x v +
        κ * corrFn D χA χJ z.w (prodField u z.φ) z.φ z.q s x v) = approxTerm κ D u χA χJ z s by
          rw [approxTerm_eq_comb]
          exact funext fun x => funext fun v => (comb_approxCoef κ _ _ _ _ s x v).symm] at h1
  have hY : 0 ≤ K * (2 + G + B) * (C₁ * N) := by positivity
  have hle : ∀ y : ℝ, 0 ≤ y → y ≤ 2 + G + B → K * y * (C₁ * N) ≤ K * (2 + G + B) * (C₁ * N) := fun y _ hy =>
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy hK) hA
  refine ⟨⟨residual κ D χA χJ u g z w' m' φ' q', (contOn_residual κ hχ h hbg.1.2.2.2.1 hdg).measurable, ?_, ?_⟩,
    fun s hs => ?_⟩
  · refine ⟨?_, fun s hs => ((hen _ _ (hP s hs)).1).trans_lt ENNReal.ofReal_lt_top, fun s₀ hs₀ => ?_, ?_,
      Filter.EventuallyEq.rfl, fun φ hφ s₁ s₂ h1 h12 h2 => ?_⟩
    · have h1 := contOn_comb (ψ := modeFn χA χJ) (c := approxCoef κ D z.w (prodField u z.φ) z.φ z.q)
        (fun i => (h.approx_curve κ i).continuousOn) fun i => (hψ i).cont
      have e : approxTerm κ D u χA χJ z = fun s =>
          comb (approxCoef κ D z.w (prodField u z.φ) z.φ z.q s) (modeFn χA χJ) :=
        funext fun s => approxTerm_eq_comb κ D u z s
      rw [e]
      exact h1.measurable
    · simp only [approxTerm_eq_comb]
      exact energy_tendsto hψ (h.approx_curve κ) hs₀
    · refine (setLIntegral_mono' measurableSet_Icc fun s hs => (hen _ _ (hP s hs)).2.1).trans_lt ?_
      rw [setLIntegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Icc_lt_top
    · exact approxTerm_weak hχ hκ.ne' h hbg.1.2.2.2.1 hdg (fun s hs => hbg.1.1 s (hsub hs)) hz.divergence_free hφ
        h1 h12 h2
  · refine (hcost κ t (K * (2 + G + B) * (C₁ * N)) _ (firstPart D χA χJ u θ z w' φ')
      (secondPart κ D χA χJ u θ g z w' m' φ' q') hκ hκ1 htT hY fun s hs => ⟨?_, ?_, fun x v => ?_, fun x v => ?_⟩).trans
      (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) ?_ 2))
    · exact (hsz s hs).2.2.1.mono (by positivity) (hle _ (by positivity) (by linarith))
    · exact (hsz s hs).2.2.2.mono (by positivity) (hle _ (by positivity) (by linarith))
    · exact (projInvariants_firstPart hχ ht hz h hs (hamp s (hsub hs)).1
        (hfluid.divergence_free s (hsub hs)) x v).2
    · exact residual_split hχ hκ.ne' (hamp s (hsub hs)).2.2.2 (hdd s hs) x v
    · calc L * κ * (K * (2 + G + B) * (C₁ * N)) = L * (κ * (K * (2 + G + B) * (C₁ * N))) := by ring
        _ ≤ (1 + E + L) * (κ * (K * (2 + G + B) * (C₁ * N))) :=
            mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hκ.le hY)
        _ = _ := by ring
  · rw [approxTerm_sub_leading]
    refine (hen _ _ ((hsz s hs).2.1.const_mul κ)).1.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_of_pos hκ]
    have h1 : K * (C₁ * N) ≤ K * (2 + G + B) * (C₁ * N) := by
      have h2 := hle 1 zero_le_one (by linarith)
      rwa [mul_one] at h2
    have h3 : κ * (K * (C₁ * N)) ≤ κ * (K * (2 + G + B) * (C₁ * N)) := mul_le_mul_of_nonneg_left h1 hκ.le
    have h4 : E ≤ (1 + E + L) ^ 2 := by nlinarith
    calc E * (κ * (K * (C₁ * N))) ^ 2 ≤ (1 + E + L) ^ 2 * (κ * (K * (2 + G + B) * (C₁ * N))) ^ 2 :=
          mul_le_mul h4 (pow_le_pow_left₀ (by positivity) h3 2) (sq_nonneg _) (sq_nonneg _)
      _ = _ := by ring

open ResidualAux in
/-- The microscopic part of the approximate solution is `κ χ`. -/
theorem projOrth_approxTerm {t : ℝ} (hχ : IsWeightedCorrector ν D χA χJ) {w₁ : Vec3 → Vec3} {φ₁ : Vec3 → ℝ}
    {z : BackwardPair} (hz : IsBackwardFluid ν D u θ t w₁ φ₁ z) (κ : ℝ) {s : ℝ} (hs : s ∈ Icc 0 t) (x v : Vec3) :
    projOrthXV (approxTerm κ D u χA χJ z s) x v = κ * microTerm χA χJ z s x v := by
  have h := projOrth_expansion hχ 0 (z.q s x) (z.φ s x / thermalHeatCapacity) 0 κ (z.w s x)
    (fun k => -(1 / thermalHeatCapacity) * (D * gradScalar3D (z.φ s) x k + prodField u z.φ s x k))
    (fun k l => gradScalar3D (fun y => z.w s y k) x l) (gradScalar3D (z.φ s) x) v
  have e : approxTerm κ D u χA χJ z s x = fun v =>
      collisionInvariant 0 (z.w s x) (z.φ s x / thermalHeatCapacity) v +
        κ * (collisionInvariant (z.q s x) (fun k => -(1 / thermalHeatCapacity) *
          (D * gradScalar3D (z.φ s) x k + prodField u z.φ s x k)) 0 v +
          correctorVel χA χJ (fun k l => gradScalar3D (fun y => z.w s y k) x l) (gradScalar3D (z.φ s) x) v) :=
    funext fun v => by
      rw [approxTerm_eq_comb, comb_approxCoef, leadFn, corrFn, comb_leadCoef, comb_corrCoef]
  unfold projOrthXV
  rw [e, h]
  rfl

end

end HardSphereFluctuations.Proofs.Fluctuation
