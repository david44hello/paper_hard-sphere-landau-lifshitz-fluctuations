-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Cumulants
public import HardSphereFluctuations.Proofs.Kinetic.Expansion.CumulantInversion
public import HardSphereFluctuations.Proofs.Kinetic.Expansion.Elementary
public import HardSphereFluctuations.Proofs.Kinetic.Expansion.ErrorInduction
public import HardSphereFluctuations.Proofs.Kinetic.Expansion.InitialLinks
public import HardSphereFluctuations.Proofs.Kinetic.Expansion.Restart
public import HardSphereFluctuations.Proofs.Kinetic.Expansion.Resummation
public import HardSphereFluctuations.Proofs.Kinetic.Expansion.Tail
public import HardSphereFluctuations.Proofs.Kinetic.Expansion.Unfold

@[expose] public section

/-!
# The marked expansion

First half of Lemma 2.2, from the published inputs of `Defs/ExpansionInputs.lean`.
-/

namespace HardSphereFluctuations.Proofs.Kinetic

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

variable {β T : ℝ} {f₀ : Vec3 → Vec3 → ℝ} {f : ℝ → Vec3 → Vec3 → ℝ}

theorem dropRecords_true {V : Type} {m : ℕ} (X : V → Marked m) : dropRecords (fun _ => true) X = X := by
  funext l; simp [dropRecords]

theorem stateRecord_part_aemeasurable (hTR : TruncatedFlowRegular) {ε : ℝ} (hε : 0 < ε) (hT : 0 < T) (Γ : ℕ) {L : ℕ}
    (hL : 0 < L) {m : ℕ} {O : Observation m} (hO : O.start ≤ O.stop) (i N : ℕ) (k : Fin N) :
    AEMeasurable (fun z => stateRecord ε T Γ L O i N z k) (ensemblePart ε f₀ N) := by
  have h : AEMeasurable (fun z => stateRecord ε T Γ L O i N z k) (volume : Measure (Fin N → Phase)) :=
    (measurable_pi_apply k).comp_aemeasurable (stateRecord_regular hTR hε hT (Γ := Γ) hL hO i N).1
  refine h.mono_ac ?_
  unfold ensemblePart ensembleWeight
  exact (((withDensity_absolutelyContinuous _ _).trans
    Measure.restrict_le_self.absolutelyContinuous).smul_left _).smul_left _

/-- The cumulant of the states and records is close to the connected dependent part. -/
theorem cumulant_close (hf : IsRegularBoltzmannFlow β T f₀ f) (hTR : TruncatedFlowRegular) {ε : ℝ} {Γ L : ℕ}
    {g : ℕ → Phase → ℝ} {c : ∀ h : ℕ, (Fin h → Phase) → ℝ} (hD : IsExpansionData ε T f₀ Γ L g c) {m : ℕ}
    {O : Observation m} (hO : O.IsIn T) {r : ℕ} {C δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hcum : ∀ (F : ∀ n : ℕ, Measure (Fin n → Marked m)) (Y : ∀ (V : Type) [Finite V], Charge (V → Marked m)) (δ : ℝ),
      0 ≤ δ → δ ≤ 1 → (∀ n, F n univ ≤ 1) → (∀ (V : Type) [Finite V], IsFiniteMeasure (Y V)) →
      (∀ (V V' : Type) [Finite V] [Finite V'] (e : V' ≃ V), Y V' = Charge.relabel e.symm (Y V)) →
      (∀ (V : Type) [Finite V], Nat.card V ≤ r → ∀ φ : (V → Marked m) → ℝ, Measurable φ → (∀ y, |φ y| ≤ 1) →
        |∫ y, φ (fun l => y (Finite.equivFin V l)) ∂(F (Nat.card V)) -
          ∑ᶠ π : Setoid V, (Charge.glue π fun q => Y (ClassOf π q)).pair φ| ≤ δ) →
      ∀ φ : (Fin r → Marked m) → ℝ, Measurable φ → (∀ y, |φ y| ≤ 1) →
        |signedIntegral (factorialCumulant F r) φ - (Y (Fin r)).pair φ| ≤ C * δ)
    (herr : ∀ (V : Type) [Finite V], Nat.card V ≤ r → ∀ (mk : V → Bool) (φ : (V → Marked m) → ℝ), IsTest φ →
      (∀ X, |φ X| ≤ 1) → |actual ε T f₀ Γ L O L V mk φ - markedRetained ε T f₀ Γ L O L V mk φ| ≤ δ)
    {φ : (Fin r → Marked m) → ℝ} (hφ : Measurable φ) (h1 : ∀ y, |φ y| ≤ 1) :
    |signedIntegral (factorialCumulant (factorialMeasure ε f₀ (stateRecord ε T Γ L O L)) r) φ -
      (dependent ε T Γ L O g c L (Fin r) (fun _ => true) ⊤).pair φ| ≤ C * δ := by
  refine hcum (factorialMeasure ε f₀ (stateRecord ε T Γ L O L))
    (fun V _ => dependent ε T Γ L O g c L V (fun _ => true) ⊤) δ hδ hδ1
    (fun n => factorialMeasure_univ_le hf hD.eps_pos _
      (stateRecord_part_aemeasurable hTR hD.eps_pos hD.time_pos Γ hD.slabs_pos hO.start_le L) n)
    (fun V _ => dependent_finite hTR hD hO le_rfl V _ _) (fun V V' _ _ e => ?_) (fun V _ hV χ hχ hχ1 => ?_) φ hφ h1
  · have h := dependent_relabel hTR hD hO le_rfl e (fun _ => true) ⊤
    have htop : (⊤ : Setoid V).comap e = ⊤ := by ext a b; simp [Setoid.comap_rel]
    rwa [htop] at h
  · have hT : IsTest χ := isTest_of_measurable hχ ⟨1, hχ1⟩
    have h := herr V hV (fun _ => true) χ hT hχ1
    rw [markedRetained_top hTR hD hO le_rfl V hT] at h
    simpa only [actual, dropRecords_true] using h

/-- **First half of Lemma 2.2.** -/
theorem markedExpansion (hf : IsRegularBoltzmannFlow β T f₀ f) (hPD : PastedFlowExists) (hTR : TruncatedFlowRegular)
    (hAP : AutonomousPartition) (hKE : KineticEnvelope) (hIF : IndependentFactors) (hIC : InitialCumulants)
    (hST : StoppedSumBound) (hCB : CoarseHistoryBound) : MarkedExpansion T f₀ := by
  have hT := hf.time_pos
  obtain ⟨b, B, hb, hfac⟩ := exists_factors hf hKE hIF
  obtain ⟨C₀, ε₁, c, hε₁, hc, hfine⟩ := hIC β T f₀ f hf
  refine ⟨b, B, hb, ?_⟩
  filter_upwards [hfac, retained_error hf hTR hAP hST, highComplexity_le hf hCB hb B] with Γ h1 h2 h3
  filter_upwards [h1, h2, h3, eventually_gt_atTop 0] with L h1 h2 h3 hL r hr _ m P
  obtain ⟨ε₂, hε₂, hg⟩ := h1
  obtain ⟨κ, hκ, h2⟩ := h2
  obtain ⟨K, ε₃, hε₃, hhigh⟩ := h3 r C₀ P
  obtain ⟨ε₄, hε₄, herr⟩ := h2 r
  obtain ⟨A, hA, hcum⟩ := cumulant_compare r hr
  obtain ⟨ε₅, hε₅, hexp⟩ := exp_sizeCap_le hκ P L
  obtain ⟨ε₆, hε₆, hlog⟩ := exists_log_large (max 2 (2 * r))
  refine ⟨K, 0, fun D => ?_⟩
  obtain ⟨C', R, hlinks⟩ := blockSum_le hf.datum_nonneg T Γ L r K D C₀ (fun ε hε => (hc ε hε).2.2) hfine
  refine ⟨|C'| + A + 1, R, min (min (min ε₁ ε₂) (min ε₃ ε₄)) (min ε₅ ε₆), by positivity, fun ε hε => ?_⟩
  have hε0 := hε.1
  have hle := hε.2
  simp only [le_min_iff] at hle
  obtain ⟨⟨⟨e1, e2⟩, e3, e4⟩, e5, e6⟩ := hle
  obtain ⟨g, hind, hgint, hbirth⟩ := hg ε ⟨hε0, e2⟩
  obtain ⟨hcI, hc1, hc2⟩ := hc ε ⟨hε0, e1⟩
  have hlog' := hlog ε ⟨hε0, e6⟩
  have hD : IsExpansionData ε T f₀ Γ L g (c ε) :=
    { eps_pos := hε0
      time_pos := hT
      slabs_pos := hL
      log_large := (le_max_left _ _).trans hlog'
      independent := hind
      cumulant := hcI
      integrable_factor := hgint
      integrable_cumulant := cumulant_integrable hf hε0 hcI.measurable hc1 hc2 }
  refine ⟨births f₀ g, hbirth, fun u w hu huw hw obs hobs H hH hH1 => ?_⟩
  set O : Observation m := ⟨u, w, obs⟩ with hOdef
  have hO : O.IsIn T := ⟨hu, huw, hw, hobs⟩
  set F := factorialMeasure ε f₀ (stateRecord ε T Γ L O L) with hF
  have hmc : markedCumulant ε T f₀ (pastedDynamics ε T Γ L) u w obs r =
      factorialCumulant (factorialMeasure ε f₀ fun N z k => (stateRecord ε T Γ L O L N z k).2) r := by
    unfold markedCumulant
    congr 1
    funext n
    exact factorialMeasure_markedRecord hPD hε0 hT f₀ Γ hL hO n
  have hρ : ∀ (N : ℕ) (k : Fin N), AEMeasurable (fun z => stateRecord ε T Γ L O L N z k) (ensemblePart ε f₀ N) :=
    stateRecord_part_aemeasurable hTR hε0 hT Γ hL huw L
  have hforget : Measurable fun q : Fin r → Marked m => fun a => (q a).2.2 :=
    measurable_pi_iff.2 fun a => (measurable_pi_apply a).snd.snd
  have hδ1 : Real.exp (-(κ * sizeCap ε L L)) ≤ 1 := Real.exp_le_one_iff.2 (by simp; positivity)
  have hδP := hexp ε ⟨hε0, e5⟩
  have hP0 : 0 < ε ^ P := Real.rpow_pos_of_pos hε0 P
  have hpair : ∀ φ : (Fin r → Marked m) → ℝ, Measurable φ →
      (∀ q, ENNReal.ofReal |φ q| ≤ H fun a => (q a).2.2) →
      ENNReal.ofReal (signedIntegral (factorialCumulant F r) φ) ≤
        ENNReal.ofReal (|C'| + A + 1) * diagramSum L r K 0 D ε (T / L) R u w (births f₀ g) H +
          ENNReal.ofReal ((|C'| + A + 1) * ε ^ P) := by
    intro φ hφ hφH
    have hφ1 : ∀ q, |φ q| ≤ 1 := fun q => by
      have := (hφH q).trans (hH1 _)
      rwa [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one] at this
    have hclose := cumulant_close hf hTR hD hO (Real.exp_pos _).le hδ1 (fun F Y δ => hcum F Y δ)
      (fun V _ hV mk χ hχ hχ1 => herr ε ⟨hε0, e4⟩ m O hO V hV mk χ hχ hχ1) hφ hφ1
    have hstep : signedIntegral (factorialCumulant F r) φ ≤
        (dependent ε T Γ L O g (c ε) L (Fin r) (fun _ => true) ⊤).pair φ + A * ε ^ P := by
      have h := (abs_le.1 hclose).2
      have h' := mul_le_mul_of_nonneg_left hδP hA
      linarith
    have hblock : ENNReal.ofReal ((dependent ε T Γ L O g (c ε) L (Fin r) (fun _ => true) ⊤).pair φ) ≤
        blockSum ε T Γ L r g (c ε) u w H :=
      calc _ ≤ ∫⁻ p, ENNReal.ofReal |φ p.1| ∂(dependent ε T Γ L O g (c ε) L (Fin r) (fun _ => true) ⊤) :=
            ofReal_pair_le _ _
        _ ≤ ∫⁻ p, H (fun a => (p.1 a).2.2) ∂(dependent ε T Γ L O g (c ε) L (Fin r) (fun _ => true) ⊤) :=
            lintegral_mono fun p => hφH p.1
        _ ≤ majorant ε T Γ L u w g (c ε) L (Fin r) (fun _ => true) ⊤ (fun X => H fun a => (X a).2) :=
            dependent_le_majorant hTR hD hO le_rfl (Fin r) (fun _ => true) ⊤ (ψ := fun X => H fun a => (X a).2)
              (hH.comp (measurable_pi_iff.2 fun a => (measurable_pi_apply a).snd))
        _ ≤ _ := majorant_le_blockSum hD hr ((le_max_right _ _).trans hlog') huw hH
    have hsplit := hlinks ε ⟨hε0, e1⟩ g hind.1 hcI.measurable (abs_factor_zero_le hD hc1) u w H hH hH1
    have hhi := hhigh ε ⟨hε0, e3⟩ (births f₀ g) hbirth
    calc ENNReal.ofReal (signedIntegral (factorialCumulant F r) φ)
        ≤ ENNReal.ofReal ((dependent ε T Γ L O g (c ε) L (Fin r) (fun _ => true) ⊤).pair φ) +
            ENNReal.ofReal (A * ε ^ P) := (ENNReal.ofReal_le_ofReal hstep).trans ENNReal.ofReal_add_le
      _ ≤ (ENNReal.ofReal C' * diagramSum L r K 0 D ε (T / L) R u w (births f₀ g) H + ENNReal.ofReal (ε ^ P)) +
            ENNReal.ofReal (A * ε ^ P) := by
          gcongr
          exact hblock.trans (hsplit.trans (by gcongr))
      _ = ENNReal.ofReal C' * diagramSum L r K 0 D ε (T / L) R u w (births f₀ g) H +
            ENNReal.ofReal ((A + 1) * ε ^ P) := by
          rw [add_assoc, ← ENNReal.ofReal_add hP0.le (by positivity)]
          congr 2; ring
      _ ≤ _ := by
          gcongr
          · linarith [le_abs_self C']
          · linarith [abs_nonneg C']
  calc ∫⁻ y, H (forgetPoints y)
          ∂(markedCumulant ε T f₀ (pastedDynamics ε T Γ L) u w obs r).totalVariation
      ≤ ∫⁻ y, H (forgetPoints y) ∂((factorialCumulant F r).totalVariation.map fun q k => (q k).2) := by
        rw [hmc]
        exact lintegral_mono' (totalVariation_cumulant_map_le hf hε0 (stateRecord ε T Γ L O L) hρ measurable_snd r) le_rfl
    _ = ∫⁻ q, H (fun a => (q a).2.2) ∂(factorialCumulant F r).totalVariation := by
        rw [lintegral_map]
        · rfl
        · exact hH.comp (measurable_pi_iff.2 fun a => (measurable_pi_apply a).snd)
        · exact measurable_pi_iff.2 fun a => (measurable_pi_apply a).snd
    _ ≤ _ := lintegral_totalVariation_le _ (hH.comp hforget) (fun _ => hH1 _) hpair

end HardSphereFluctuations.Proofs.Kinetic
