-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Increments.Records
public import HardSphereFluctuations.Proofs.Kinetic.Increments.Law

@[expose] public section

/-!
# Increments of the pasted field: (2.5) and (2.7)
-/

namespace HardSphereFluctuations.Proofs.Kinetic

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace
open MeasureTheory Set Filter

variable {β T : ℝ} {f₀ : Vec3 → Vec3 → ℝ} {f : ℝ → Vec3 → Vec3 → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]

/-- (2.5): on `[u, w]` the observable of one particle moves by at most `C (1 + V)³ (w - u + B_I)`. -/
theorem observable_oscillation {T : ℝ} (hT : 0 < T) {Ψ : Phase → E} (hΨ : IsKineticObservable Ψ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∀ rule : CollisionRule, IsFairRule rule →
      ∀ (N : ℕ) (z : Fin N → Phase) (i : Fin N) (u w : ℝ), 0 ≤ u → w ≤ T → ∀ t ∈ Icc u w,
        ‖Ψ (sphereDynamics ε T rule N z t i) - Ψ (sphereDynamics ε T rule N z u i)‖ ≤
          C * (1 + maxSpeed T (sphereDynamics ε T rule) N z i) ^ 3 *
            (w - u + collisionMark ε (sphereDynamics ε T rule) u w N z i) := by
  obtain ⟨G, hG⟩ := hΨ.growth
  obtain ⟨F, hF⟩ := hΨ.transport
  refine ⟨2 * |G| + |F|, by positivity, fun ε hε rule hrule N z i u w hu hw t ht => ?_⟩
  obtain ⟨hspeed, hV, -⟩ := speed_le_maxSpeed (T := T) hε hrule N z i
  set V := maxSpeed T (sphereDynamics ε T rule) N z i
  have huw : u ≤ w := ht.1.trans ht.2
  have huT : u ∈ Icc 0 T := ⟨hu, huw.trans hw⟩
  have htT : t ∈ Icc 0 T := ⟨hu.trans ht.1, ht.2.trans hw⟩
  have hnorm : ∀ v : Vec3, 0 ≤ norm3 v := fun v => Real.sqrt_nonneg _
  by_cases hcoll : ∃ s ∈ Ioc u w, ∃ j, IsCollision ε (sphereDynamics ε T rule N z) s i j
  · -- a collision: the growth of `Ψ` at both times
    have hmark : collisionMark ε (sphereDynamics ε T rule) u w N z i = 1 := ite_eq_left hcoll
    have hsize : ∀ s ∈ Icc 0 T, ‖Ψ (sphereDynamics ε T rule N z s i)‖ ≤ |G| * (1 + V) ^ 3 := fun s hs => by
      have h1 := hnorm (sphereDynamics ε T rule N z s i).2
      calc ‖Ψ (sphereDynamics ε T rule N z s i)‖
          ≤ G * (1 + norm3 (sphereDynamics ε T rule N z s i).2) ^ 2 := hG _ _
        _ ≤ |G| * (1 + norm3 (sphereDynamics ε T rule N z s i).2) ^ 2 := by gcongr; exact le_abs_self G
        _ ≤ |G| * (1 + V) ^ 2 := by gcongr; exact hspeed s hs
        _ ≤ |G| * (1 + V) ^ 3 := by gcongr <;> [linarith; norm_num]
    rw [hmark]
    calc _ ≤ |G| * (1 + V) ^ 3 + |G| * (1 + V) ^ 3 := (norm_sub_le _ _).trans (add_le_add (hsize t htT) (hsize u huT))
      _ = 2 * |G| * (1 + V) ^ 3 * 1 := by ring
      _ ≤ (2 * |G| + |F|) * (1 + V) ^ 3 * (w - u + 1) := by
          gcongr
          · linarith [abs_nonneg F]
          · linarith
  · -- free flight: the Lipschitz bound along the flight
    have hmark : collisionMark ε (sphereDynamics ε T rule) u w N z i = 0 := ite_eq_right hcoll
    have hflight := dynamics_free_flight hε rule N z i hu hw
      (fun s hs j hj => hcoll ⟨s, hs, j, hj⟩) t ht
    have h1 := hnorm (sphereDynamics ε T rule N z u i).2
    have htu : |t - u| ≤ w - u := by rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2]
    rw [hmark, hflight, add_zero]
    calc _ ≤ F * |t - u| * (1 + norm3 (sphereDynamics ε T rule N z u i).2) ^ 3 := hF _ _ _
      _ ≤ |F| * |t - u| * (1 + norm3 (sphereDynamics ε T rule N z u i).2) ^ 3 := by gcongr; exact le_abs_self F
      _ ≤ |F| * (w - u) * (1 + V) ^ 3 := by gcongr; exact hspeed u huT
      _ = |F| * (1 + V) ^ 3 * (w - u) := by ring
      _ ≤ (2 * |G| + |F|) * (1 + V) ^ 3 * (w - u) := by
          gcongr
          linarith [abs_nonneg G]

namespace IncrementsAux

/-! ### The cumulant envelope for measurable records -/

/-- The arithmetic of the envelope: `μ^r (h a + b) ≤ (2 + 1/c₀) D μ h` for the two bounds of Lemma 2.2. -/
lemma envelope_scale {μ D K h e c₀ : ℝ} (hμ : 0 < μ) (hD : 0 ≤ D) (hK : 0 ≤ K) (hc₀ : 0 < c₀) (he : c₀ * e ≤ h)
    {r : ℕ} (hr : 1 ≤ r) :
    μ ^ r * (K * (h * (D * (μ ^ (r - 1))⁻¹) + D * (μ ^ (r - 1))⁻¹ * (h + e))) ≤
      K * D * (2 + 1 / c₀) * (μ * h) := by
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  have he' : e ≤ h / c₀ := by rw [le_div_iff₀ hc₀]; linarith
  have hpow : μ ^ n ≠ 0 := (pow_pos hμ n).ne'
  calc μ ^ (n + 1) * (K * (h * (D * (μ ^ (n + 1 - 1))⁻¹) + D * (μ ^ (n + 1 - 1))⁻¹ * (h + e)))
      = K * D * μ * (2 * h + e) := by
        rw [Nat.add_sub_cancel, pow_succ]; field_simp; ring
    _ ≤ K * D * μ * (2 * h + h / c₀) := by gcongr
    _ = _ := by ring

/-- The envelope of measurable records satisfies the cumulant bound of order `μ h`. -/
theorem cumulantEnvelope_of_aemeasurable (hf : IsRegularBoltzmannFlow β T f₀ f) {Γ L : ℕ}
    (hMB : MarkBounds T f₀ Γ L) {C c₀ : ℝ} (hC : 0 ≤ C) (hc₀ : 0 < c₀) :
    ∃ M ε₀ : ℝ, 0 ≤ M ∧ 0 < ε₀ ∧ ∀ ε ∈ Ioc 0 ε₀, ∀ u w : ℝ, 0 ≤ u → w ≤ T → c₀ * ε ^ 2 ≤ w - u →
      (∀ (N : ℕ) (i : Fin N), AEMeasurable
        (fun z => markedRecord ε T (pastedDynamics ε T Γ L) u w ![u, w] N z i) (ensemblePart ε f₀ N)) →
      CumulantEnvelope ε f₀ (markedRecord ε T (pastedDynamics ε T Γ L) u w ![u, w]) (envelope C (w - u))
        (ENNReal.ofReal (M * (activity ε * (w - u)))) := by
  obtain ⟨D, ε₀, hD, hε₀, hbound⟩ := markBounds_uniform hMB 2
  have hT := hf.time_pos
  have hK : 0 ≤ ((C + 1) * (T + 1)) ^ 4 := by positivity
  refine ⟨((C + 1) * (T + 1)) ^ 4 * D * (2 + 1 / c₀), ε₀, by positivity, hε₀, ?_⟩
  intro ε hε u w hu hw hlen hmeas r hr k hk hk4
  have hμ := activity_pos hε.1
  have hh : 0 ≤ w - u := le_trans (by positivity) hlen
  have hr4 : r ≤ 4 := by
    have h : ∑ _i : Fin r, 1 ≤ ∑ i, k i := Finset.sum_le_sum fun i _ => hk i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h
    omega
  have hobs : ∀ j, (![u, w] : Fin 2 → ℝ) j ∈ Icc 0 T := by
    intro j
    fin_cases j
    · exact ⟨hu, by simpa using (by linarith : u ≤ T)⟩
    · exact ⟨by simpa using (by linarith : 0 ≤ w), hw⟩
  obtain ⟨h1, h2⟩ := hbound r hr4 hr ε hε u w hu (by linarith) hw ![u, w] hobs
  have key := lintegral_envelope_prod_le (T := T) hC hh (by linarith) (by positivity) (by positivity) hr hk hk4
    (markedCumulant_ae hf hε.1 (pastedDynamics ε T Γ L) u w ![u, w] hmeas r) h1 h2
  calc _ ≤ ENNReal.ofReal (activity ε ^ r) * ENNReal.ofReal _ := mul_le_mul_right key _
    _ = ENNReal.ofReal (activity ε ^ r * _) := (ENNReal.ofReal_mul (by positivity)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (envelope_scale hμ hD hK hc₀ hlen hr)

/-! ### Measurability of the records -/

/-- The records are measurable when the flow maps of the pasted dynamics are. -/
lemma pastedRecord_aemeasurable {ε T : ℝ} (hε : 0 < ε) (hT : 0 < T) {Γ L N : ℕ}
    (hflow : ∀ t ∈ Icc 0 T, AEMeasurable (fun z : Fin N → Phase => pastedDynamics ε T Γ L N z t)) {u w : ℝ}
    (hu : 0 ≤ u) (huw : u ≤ w) (hw : w ≤ T) (i : Fin N) :
    AEMeasurable (fun z => markedRecord ε T (pastedDynamics ε T Γ L) u w ![u, w] N z i) := by
  refine markedRecord_aemeasurable hε hT (pastedRule_fair ε (T / L) Γ L) N volume hflow hu huw hw ![u, w] ?_ i
  intro j
  fin_cases j
  · exact ⟨hu, huw.trans hw⟩
  · exact ⟨hu.trans huw, hw⟩

/-- The envelope satisfies the cumulant bound of order `μ h` when almost every configuration has a pasted motion. -/
theorem mark_cumulantEnvelope_of_flow (hf : IsRegularBoltzmannFlow β T f₀ f) (hPD : PastedFlowExists) {Γ L : ℕ}
    (hL : 0 < L) (hMB : MarkBounds T f₀ Γ L) {C c₀ : ℝ} (hC : 0 ≤ C) (hc₀ : 0 < c₀) :
    ∃ M ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioc 0 ε₀, ∀ u w : ℝ, 0 ≤ u → w ≤ T → c₀ * ε ^ 2 ≤ w - u →
      CumulantEnvelope ε f₀ (markedRecord ε T (pastedDynamics ε T Γ L) u w ![u, w])
        (fun q => ENNReal.ofReal (C * (1 + q.2.1) ^ 3 * (w - u + q.2.2)))
        (ENNReal.ofReal (M * (activity ε * (w - u)))) := by
  obtain ⟨M, ε₀, -, hε₀, henv⟩ := cumulantEnvelope_of_aemeasurable hf hMB hC hc₀
  refine ⟨M, ε₀, hε₀, fun ε hε u w hu hw hlen => henv ε hε u w hu hw hlen fun N i => ?_⟩
  have huw : u ≤ w := by have := mul_pos hc₀ (pow_pos hε.1 2); linarith
  exact (pastedRecord_aemeasurable hε.1 hf.time_pos (hPD ε T Γ L hε.1 hf.time_pos hL N).2 hu huw hw i).mono_ac
    (ensemblePart_absolutelyContinuous ε f₀ N)

end IncrementsAux

open IncrementsAux

/-- The envelope `C (1 + V)³ (h + B_I)` of the records satisfies the cumulant bound of order `μ h` when
`h = w - u ≥ c₀ / μ`. -/
theorem mark_cumulantEnvelope (hf : IsRegularBoltzmannFlow β T f₀ f) (hPD : PastedFlowExists) {Γ L : ℕ}
    (hL : 0 < L) (hMB : MarkBounds T f₀ Γ L) {C c₀ : ℝ} (hC : 0 ≤ C) (hc₀ : 0 < c₀) :
    ∃ M ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioc 0 ε₀, ∀ u w : ℝ, 0 ≤ u → w ≤ T → c₀ * ε ^ 2 ≤ w - u →
      CumulantEnvelope ε f₀ (markedRecord ε T (pastedDynamics ε T Γ L) u w ![u, w])
        (fun q => ENNReal.ofReal (C * (1 + q.2.1) ^ 3 * (w - u + q.2.2)))
        (ENNReal.ofReal (M * (activity ε * (w - u)))) :=
  mark_cumulantEnvelope_of_flow hf hPD hL hMB hC hc₀

namespace IncrementsAux

/-! ### The increment as a sum over the records -/

/-- The increment `Ψ(z(w)) - Ψ(z(u))` as a function of the record, set to zero where it exceeds the envelope. -/
noncomputable def jump (Ψ : Phase → E) (C h : ℝ) (q : (Fin 2 → Phase) × ℝ × ℝ) : E :=
  {q | ‖Ψ (q.1 1) - Ψ (q.1 0)‖ₑ ≤ envelope C h q}.indicator (fun q => Ψ (q.1 1) - Ψ (q.1 0)) q

omit [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E] in
lemma jump_enorm_le (Ψ : Phase → E) (C h : ℝ) (q : (Fin 2 → Phase) × ℝ × ℝ) :
    ‖jump Ψ C h q‖ₑ ≤ envelope C h q := by
  unfold jump
  by_cases hq : q ∈ {q : (Fin 2 → Phase) × ℝ × ℝ | ‖Ψ (q.1 1) - Ψ (q.1 0)‖ₑ ≤ envelope C h q}
  · rw [indicator_of_mem hq]; exact hq
  · rw [indicator_of_notMem hq]; simp

omit [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E] in
lemma jump_of_le {Ψ : Phase → E} {C h : ℝ} {q : (Fin 2 → Phase) × ℝ × ℝ}
    (hq : ‖Ψ (q.1 1) - Ψ (q.1 0)‖ₑ ≤ envelope C h q) : jump Ψ C h q = Ψ (q.1 1) - Ψ (q.1 0) :=
  indicator_of_mem (s := {q : (Fin 2 → Phase) × ℝ × ℝ | ‖Ψ (q.1 1) - Ψ (q.1 0)‖ₑ ≤ envelope C h q}) hq _

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
lemma jump_stronglyMeasurable {Ψ : Phase → E} (hΨ : Continuous Ψ) (C h : ℝ) :
    StronglyMeasurable (jump Ψ C h) := by
  have hdiff : StronglyMeasurable fun q : (Fin 2 → Phase) × ℝ × ℝ => Ψ (q.1 1) - Ψ (q.1 0) :=
    Continuous.stronglyMeasurable (by fun_prop)
  exact hdiff.indicator (measurableSet_le hdiff.enorm (measurable_envelope C h))

omit [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E] in
/-- The increment of one particle is at most the envelope of its record. -/
lemma increment_enorm_le {Ψ : Phase → E} {C ε T : ℝ} {Γ L : ℕ} {u w : ℝ} {N : ℕ} {z : Fin N → Phase} {i : Fin N}
    {t : ℝ} (hosc : ‖Ψ (pastedDynamics ε T Γ L N z t i) - Ψ (pastedDynamics ε T Γ L N z u i)‖ ≤
      C * (1 + maxSpeed T (pastedDynamics ε T Γ L) N z i) ^ 3 *
        (w - u + collisionMark ε (pastedDynamics ε T Γ L) u w N z i)) :
    ‖Ψ (pastedDynamics ε T Γ L N z t i) - Ψ (pastedDynamics ε T Γ L N z u i)‖ₑ ≤
      envelope C (w - u) (markedRecord ε T (pastedDynamics ε T Γ L) u w ![u, w] N z i) := by
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal hosc

omit [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E] in
/-- The sum of the jumps is the increment of the sum over the particles. -/
lemma markSum_jump {Ψ : Phase → E} {C ε T : ℝ} {Γ L : ℕ} {u w : ℝ} {ω : Config}
    (hosc : ∀ i, ‖Ψ (pastedDynamics ε T Γ L ω.1 ω.2 w i) - Ψ (pastedDynamics ε T Γ L ω.1 ω.2 u i)‖ ≤
      C * (1 + maxSpeed T (pastedDynamics ε T Γ L) ω.1 ω.2 i) ^ 3 *
        (w - u + collisionMark ε (pastedDynamics ε T Γ L) u w ω.1 ω.2 i)) :
    markSum (markedRecord ε T (pastedDynamics ε T Γ L) u w ![u, w]) (jump Ψ C (w - u)) ω =
      particleSum (pastedDynamics ε T Γ L) Ψ w ω - particleSum (pastedDynamics ε T Γ L) Ψ u ω := by
  unfold markSum particleSum
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => jump_of_le (increment_enorm_le (hosc i))

omit [CompleteSpace E] [SecondCountableTopology E] in
/-- The increment of the centered field is the centered increment of the sum. -/
lemma centeredField_sub {ε : ℝ} {Φ : Dynamics} {Ψ : Phase → E} {s t : ℝ}
    (hs : Integrable (particleSum Φ Ψ s) (grandCanonicalLaw ε f₀))
    (ht : Integrable (particleSum Φ Ψ t) (grandCanonicalLaw ε f₀)) (ω : Config) :
    centeredField ε f₀ Φ Ψ t ω - centeredField ε f₀ Φ Ψ s ω =
      ε • ((particleSum Φ Ψ t ω - particleSum Φ Ψ s ω) -
        ∫ ω', (particleSum Φ Ψ t ω' - particleSum Φ Ψ s ω') ∂(grandCanonicalLaw ε f₀)) := by
  unfold centeredField
  rw [integral_sub ht hs, ← smul_sub]
  congr 1; abel

/-- The arithmetic of (2.7). -/
lemma increment_scale {M h c₀ ε : ℝ} (hM : 0 ≤ M) (hh : 0 ≤ h) (hc₀ : 0 < c₀) (hε : 0 < ε) (he : c₀ * ε ^ 2 ≤ h) :
    ε ^ 4 * (100 * (M * (activity ε * h) + (M * (activity ε * h)) ^ 2)) ≤ 100 * (M / c₀ + M ^ 2) * h ^ 2 := by
  have he' : ε ^ 2 ≤ h / c₀ := by rw [le_div_iff₀ hc₀]; linarith
  calc ε ^ 4 * (100 * (M * (activity ε * h) + (M * (activity ε * h)) ^ 2))
      = 100 * (M * h * ε ^ 2 + M ^ 2 * h ^ 2) := by unfold activity; field_simp
    _ ≤ 100 * (M * h * (h / c₀) + M ^ 2 * h ^ 2) := by gcongr
    _ = _ := by ring

lemma enorm_pow_four {ε : ℝ} (hε : 0 ≤ ε) : ‖ε‖ₑ ^ 4 = ENNReal.ofReal (ε ^ 4) := by
  rw [Real.enorm_eq_ofReal hε, ENNReal.ofReal_pow hε]

end IncrementsAux

/-- (2.7): `𝔼‖X_w - X_u‖⁴ ≤ C (w - u)²` for the pasted field when `w - u ≥ c₀ / μ`. -/
theorem increment_fourth_moment (hf : IsRegularBoltzmannFlow β T f₀ f) (hPD : PastedFlowExists) {Γ L : ℕ}
    (hL : 0 < L) (hMB : MarkBounds T f₀ Γ L) {Ψ : Phase → E} (hΨ : IsKineticObservable Ψ) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ C ε₀ : ℝ, 0 ≤ C ∧ 0 < ε₀ ∧ ∀ ε ∈ Ioc 0 ε₀, ∀ u w : ℝ, 0 ≤ u → w ≤ T → c₀ * ε ^ 2 ≤ w - u →
      ∫⁻ ω, ‖centeredField ε f₀ (pastedDynamics ε T Γ L) Ψ w ω -
          centeredField ε f₀ (pastedDynamics ε T Γ L) Ψ u ω‖ₑ ^ 4 ∂(grandCanonicalLaw ε f₀) ≤
        ENNReal.ofReal (C * (w - u) ^ 2) := by
  have hT := hf.time_pos
  obtain ⟨C, hC, hosc⟩ := observable_oscillation hT hΨ
  obtain ⟨M, ε₁, hM, hε₁, henv⟩ := cumulantEnvelope_of_aemeasurable hf hMB hC hc₀
  refine ⟨100 * (M / c₀ + M ^ 2), min ε₁ 1, by positivity, lt_min hε₁ one_pos, ?_⟩
  intro ε hε u w hu hw hlen
  have hε0 : 0 < ε := hε.1
  have hh : 0 < w - u := lt_of_lt_of_le (by positivity) hlen
  have huw : u ≤ w := by linarith
  have hfair := pastedRule_fair ε (T / L) Γ L
  have hflow := fun N => (hPD ε T Γ L hε0 hT hL N).2
  have hrec : ∀ (N : ℕ) (i : Fin N), AEMeasurable
      (fun z => markedRecord ε T (pastedDynamics ε T Γ L) u w ![u, w] N z i) (ensemblePart ε f₀ N) := fun N i =>
    (pastedRecord_aemeasurable hε0 hT (hflow N) hu huw hw i).mono_ac (ensemblePart_absolutelyContinuous ε f₀ N)
  have hint : ∀ t ∈ Icc 0 T, Integrable (particleSum (pastedDynamics ε T Γ L) Ψ t) (grandCanonicalLaw ε f₀) :=
    fun t ht => particleSum_integrable hf ⟨hε0, hε.2.trans (min_le_right _ _)⟩ hfair ht (fun N => hflow N t ht) hΨ
  have hsum := fun ω : Config => markSum_jump (ω := ω) (w := w) fun i =>
    hosc ε hε0 (pastedRule ε (T / L) Γ L) hfair ω.1 ω.2 i u w hu hw w (right_mem_Icc.2 huw)
  have h4 := fourth_central_moment_le hf hε0 _ hrec (jump Ψ C (w - u)) (jump_stronglyMeasurable hΨ.continuous _ _)
    (measurable_envelope C (w - u)) (jump_enorm_le Ψ C (w - u))
    (henv ε ⟨hε0, hε.2.trans (min_le_left _ _)⟩ u w hu hw hlen hrec)
  simp only [hsum] at h4
  simp only [centeredField_sub (hint u ⟨hu, huw.trans hw⟩) (hint w ⟨hu.trans huw, hw⟩), enorm_smul, mul_pow]
  rw [lintegral_const_mul' _ _ (by simp), enorm_pow_four hε0.le]
  refine (mul_le_mul_right h4 _).trans ?_
  have hm : 0 ≤ M * (activity ε * (w - u)) := by have := activity_pos hε0; positivity
  rw [← ENNReal.ofReal_pow hm, ← ENNReal.ofReal_add hm (by positivity), show (100 : ℝ≥0∞) = ENNReal.ofReal 100 by simp,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (increment_scale hM hh.le hc₀ hε0 hlen)

namespace IncrementsAux

/-! ### The oscillation in a short cell -/

omit [CompleteSpace E] [SecondCountableTopology E] in
/-- The increment of the centered field is at most `ε (Y + 𝔼 Y)` for a bound `Y` of the increments of the sum. -/
lemma centeredField_sub_enorm_le {ε : ℝ} {Φ : Dynamics} {Ψ : Phase → E} {s t : ℝ}
    (hs : Integrable (particleSum Φ Ψ s) (grandCanonicalLaw ε f₀))
    (ht : Integrable (particleSum Φ Ψ t) (grandCanonicalLaw ε f₀)) {Y : Config → ℝ≥0∞}
    (hY : ∀ ω, ‖particleSum Φ Ψ t ω - particleSum Φ Ψ s ω‖ₑ ≤ Y ω) (ω : Config) :
    ‖centeredField ε f₀ Φ Ψ t ω - centeredField ε f₀ Φ Ψ s ω‖ₑ ≤
      ‖ε‖ₑ * (Y ω + ∫⁻ ω', Y ω' ∂(grandCanonicalLaw ε f₀)) := by
  rw [centeredField_sub hs ht, enorm_smul]
  gcongr
  refine (enorm_sub_le).trans (add_le_add (hY ω) ?_)
  exact (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono hY)

omit [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E] in
/-- The increment of the sum over the particles is at most the sum of the envelopes. -/
lemma particleSum_sub_enorm_le {Ψ : Phase → E} {C ε T : ℝ} {Γ L : ℕ} {u w t : ℝ} {ω : Config}
    (hosc : ∀ i, ‖Ψ (pastedDynamics ε T Γ L ω.1 ω.2 t i) - Ψ (pastedDynamics ε T Γ L ω.1 ω.2 u i)‖ ≤
      C * (1 + maxSpeed T (pastedDynamics ε T Γ L) ω.1 ω.2 i) ^ 3 *
        (w - u + collisionMark ε (pastedDynamics ε T Γ L) u w ω.1 ω.2 i)) :
    ‖particleSum (pastedDynamics ε T Γ L) Ψ t ω - particleSum (pastedDynamics ε T Γ L) Ψ u ω‖ₑ ≤
      markSum (markedRecord ε T (pastedDynamics ε T Γ L) u w ![u, w]) (envelope C (w - u)) ω := by
  unfold markSum particleSum
  rw [← Finset.sum_sub_distrib]
  exact (enorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => increment_enorm_le (hosc i))

/-- The sum of the envelopes is measurable. -/
lemma markSum_envelope_aemeasurable {ε : ℝ} {ρ : RecordRule ((Fin 2 → Phase) × ℝ × ℝ)} (C h : ℝ)
    (hρ : ∀ (N : ℕ) (i : Fin N), AEMeasurable (fun z => ρ N z i)) :
    AEMeasurable (markSum ρ (envelope C h)) (grandCanonicalLaw ε f₀) := by
  refine aemeasurable_grandCanonicalLaw fun N => ?_
  unfold markSum
  exact Finset.aemeasurable_fun_sum Finset.univ fun i _ =>
    (measurable_envelope C h).comp_aemeasurable ((hρ N i).mono_measure Measure.restrict_le_self)

/-- The arithmetic of the short cell: `μ h ≤ 1`. -/
lemma cell_scale {M h ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) (he : h ≤ ε ^ 2) :
    M * (activity ε * h) ≤ M := by
  have h1 : activity ε * h ≤ 1 := by
    unfold activity
    rw [inv_mul_le_iff₀ (by positivity)]; linarith
  nlinarith

lemma ofReal_powers {M : ℝ} (hM : 0 ≤ M) :
    100 * (ENNReal.ofReal M + ENNReal.ofReal M ^ 2 + ENNReal.ofReal M ^ 3 + ENNReal.ofReal M ^ 4) =
      ENNReal.ofReal (100 * (M + M ^ 2 + M ^ 3 + M ^ 4)) := by
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add hM (by positivity),
    ENNReal.ofReal_pow hM, ENNReal.ofReal_pow hM, ENNReal.ofReal_pow hM, ENNReal.ofReal_ofNat]

end IncrementsAux

/-- The oscillation of the pasted field inside a cell of length between `c₀ / μ` and `1 / μ` has a fourth moment of
order `μ⁻² = ε⁴`. -/
theorem cell_oscillation (hf : IsRegularBoltzmannFlow β T f₀ f) (hPD : PastedFlowExists) {Γ L : ℕ}
    (hL : 0 < L) (hMB : MarkBounds T f₀ Γ L) {Ψ : Phase → E} (hΨ : IsKineticObservable Ψ) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ C ε₀ : ℝ, 0 ≤ C ∧ 0 < ε₀ ∧ ∀ ε ∈ Ioc 0 ε₀, ∀ u w : ℝ, 0 ≤ u → w ≤ T → c₀ * ε ^ 2 ≤ w - u →
      w - u ≤ ε ^ 2 →
      ∫⁻ ω, (⨆ t ∈ Icc u w, ‖centeredField ε f₀ (pastedDynamics ε T Γ L) Ψ t ω -
          centeredField ε f₀ (pastedDynamics ε T Γ L) Ψ u ω‖ₑ) ^ 4 ∂(grandCanonicalLaw ε f₀) ≤
        ENNReal.ofReal (C * ε ^ 4) := by
  have hT := hf.time_pos
  obtain ⟨C, hC, hosc⟩ := observable_oscillation hT hΨ
  obtain ⟨M, ε₁, hM, hε₁, henv⟩ := cumulantEnvelope_of_aemeasurable hf hMB hC hc₀
  refine ⟨1600 * (M + M ^ 2 + M ^ 3 + M ^ 4), min ε₁ 1, by positivity, lt_min hε₁ one_pos, ?_⟩
  intro ε hε u w hu hw hlen hcell
  have hε0 : 0 < ε := hε.1
  have hh : 0 < w - u := lt_of_lt_of_le (by positivity) hlen
  have huw : u ≤ w := by linarith
  have := grandCanonicalLaw_isProbabilityMeasure hf hε0
  have hfair := pastedRule_fair ε (T / L) Γ L
  have hflow := fun N => (hPD ε T Γ L hε0 hT hL N).2
  have hrec := fun (N : ℕ) (i : Fin N) => pastedRecord_aemeasurable hε0 hT (hflow N) hu huw hw i
  have hrec' := fun (N : ℕ) (i : Fin N) => (hrec N i).mono_ac (ensemblePart_absolutelyContinuous ε f₀ N)
  have hint : ∀ t ∈ Icc 0 T, Integrable (particleSum (pastedDynamics ε T Γ L) Ψ t) (grandCanonicalLaw ε f₀) :=
    fun t ht => particleSum_integrable hf ⟨hε0, hε.2.trans (min_le_right _ _)⟩ hfair ht (fun N => hflow N t ht) hΨ
  set Y := markSum (markedRecord ε T (pastedDynamics ε T Γ L) u w ![u, w]) (envelope C (w - u)) with hY
  have hsup : ∀ ω, (⨆ t ∈ Icc u w, ‖centeredField ε f₀ (pastedDynamics ε T Γ L) Ψ t ω -
      centeredField ε f₀ (pastedDynamics ε T Γ L) Ψ u ω‖ₑ) ≤
        ‖ε‖ₑ * (Y ω + ∫⁻ ω', Y ω' ∂(grandCanonicalLaw ε f₀)) := fun ω =>
    iSup₂_le fun t ht => centeredField_sub_enorm_le (hint u ⟨hu, huw.trans hw⟩)
      (hint t ⟨hu.trans ht.1, ht.2.trans hw⟩) (fun ω' => particleSum_sub_enorm_le fun i =>
        hosc ε hε0 (pastedRule ε (T / L) Γ L) hfair ω'.1 ω'.2 i u w hu hw t ht) ω
  have hm : ENNReal.ofReal (M * (activity ε * (w - u))) ≤ ENNReal.ofReal M :=
    ENNReal.ofReal_le_ofReal (cell_scale hM hε0 hcell)
  have h4 : ∫⁻ ω, Y ω ^ 4 ∂(grandCanonicalLaw ε f₀) ≤ ENNReal.ofReal (100 * (M + M ^ 2 + M ^ 3 + M ^ 4)) := by
    refine (fourth_moment_le hf hε0 _ hrec' (measurable_envelope C (w - u))
      (henv ε ⟨hε0, hε.2.trans (min_le_left _ _)⟩ u w hu hw hlen hrec')).trans ?_
    rw [← ofReal_powers hM]
    exact mul_le_mul_right (add_le_add (add_le_add (add_le_add hm (pow_le_pow_left' hm 2))
      (pow_le_pow_left' hm 3)) (pow_le_pow_left' hm 4)) _
  calc _ ≤ ∫⁻ ω, (‖ε‖ₑ * (Y ω + ∫⁻ ω', Y ω' ∂(grandCanonicalLaw ε f₀))) ^ 4 ∂(grandCanonicalLaw ε f₀) :=
        lintegral_mono fun ω => pow_le_pow_left' (hsup ω) 4
    _ = ENNReal.ofReal (ε ^ 4) *
          ∫⁻ ω, (Y ω + ∫⁻ ω', Y ω' ∂(grandCanonicalLaw ε f₀)) ^ 4 ∂(grandCanonicalLaw ε f₀) := by
        simp only [mul_pow]
        rw [lintegral_const_mul' _ _ (by simp), enorm_pow_four hε0.le]
    _ ≤ ENNReal.ofReal (ε ^ 4) * (16 * ENNReal.ofReal (100 * (M + M ^ 2 + M ^ 3 + M ^ 4))) := by
        gcongr
        exact (lintegral_add_mean_pow_four_le (markSum_envelope_aemeasurable C (w - u) hrec)).trans (by gcongr)
    _ = ENNReal.ofReal (1600 * (M + M ^ 2 + M ^ 3 + M ^ 4) * ε ^ 4) := by
        rw [show (16 : ℝ≥0∞) = ENNReal.ofReal 16 by simp, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

end HardSphereFluctuations.Proofs.Kinetic
