-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.AdjointCommon
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
Two tools for weak solutions in a Hilbert triple: integration by parts with a test function that is `C¹` in time,
and the energy identity for every weak solution, by uniqueness.
-/

namespace HardSphereFluctuations.Lemma62.LionsTools

open scoped BigOperators
open MeasureTheory Set Filter Topology HardSphereFluctuations.Lemma62

/-- Telescoping sum over a uniform partition of `[a, b]` (`a ≤ b`):
for any `N ≥ 1`, `∑_{k < N} (F (s (k+1)) - F (s k)) = F b - F a`. -/
lemma sum_partition_telescope {F : ℝ → ℝ} (a b : ℝ) (N : ℕ) (hN : 0 < N) :
    let s : ℕ → ℝ := fun k => a + ((k : ℝ) / (N : ℝ)) * (b - a)
    (∑ k ∈ Finset.range N, (F (s (k + 1)) - F (s k))) = F b - F a := by
  intro s
  rw [Finset.sum_range_sub (fun k => F (s k))]
  have h0 : s 0 = a := by simp [s]
  have h1 : s N = b := by
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    simp [s, hN0]
  rw [h0, h1]

/-- Additivity of `∫ r in Set.Icc a b` across a uniform partition `a = s_0 ≤ s_1 ≤ ... ≤ s_N = b`. -/
lemma sum_setIntegral_Icc_partition {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : IntegrableOn g (Set.Icc a b) volume) (N : ℕ) (hN : 0 < N) :
    let s : ℕ → ℝ := fun k => a + ((k : ℝ) / (N : ℝ)) * (b - a)
    (∑ k ∈ Finset.range N, ∫ r in Set.Icc (s k) (s (k + 1)), g r) = ∫ r in Set.Icc a b, g r := by
  intro s
  have hIcc_eq : ∀ u v : ℝ, u ≤ v →
      (∫ r in Set.Icc u v, g r) = ∫ r in u..v, g r := fun u v huv => by
    rw [intervalIntegral.integral_of_le huv, MeasureTheory.integral_Icc_eq_integral_Ioc]
  have hs_mono : ∀ k, s k ≤ s (k + 1) := fun k => by
    dsimp only [s]
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hstep : ((k : ℝ) / (N : ℝ)) ≤ (((k + 1 : ℕ) : ℝ) / (N : ℝ)) := by
      gcongr; exact_mod_cast Nat.le_succ k
    nlinarith
  have hs_mem : ∀ k ≤ N, s k ∈ Set.Icc a b := fun k hk => by
    dsimp only [s]
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have h0 : (0 : ℝ) ≤ (k : ℝ) / (N : ℝ) := by positivity
    have h1 : (k : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr (by exact_mod_cast hk)
    constructor <;> nlinarith
  have hInt : ∀ k < N, IntervalIntegrable g volume (s k) (s (k + 1)) := fun k hk => by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (hs_mono k)]
    refine hg.mono_set (Set.Icc_subset_Icc (hs_mem k hk.le).1 (hs_mem (k + 1) hk).2)
  have hsum : (∑ k ∈ Finset.range N, ∫ r in Set.Icc (s k) (s (k + 1)), g r) =
      ∑ k ∈ Finset.range N, ∫ r in s k..s (k + 1), g r :=
    Finset.sum_congr rfl fun k _ => hIcc_eq _ _ (hs_mono k)
  rw [hsum, intervalIntegral.sum_integral_adjacent_intervals (fun k hk => hInt k hk)]
  have h0 : s 0 = a := by simp [s]
  have h1 : s N = b := by
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    simp [s, hN0]
  rw [h0, h1, hIcc_eq a b hab]

/-- The energy identity from uniqueness. Let `(uH', uV')` satisfy the weak equation, `MemLp uV' 2`, `ContinuousOn uH'`,
`uH' 0 = u₀`, and `ι (uV' τ) = uH' τ` a.e. on `[0, t]`. Then `(uH', uV')` is the solution given by Lions' theorem
(`uV'` a.e., because `ι` is injective), so it satisfies the energy identity on every `[τ₁, τ₂] ⊆ [0, t]`. -/
theorem citedLions_energy_identity_of_weak_sol
    {V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [TopologicalSpace.SeparableSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    {ι : V →L[ℝ] H} {t : ℝ} {a : ℝ → V →L[ℝ] V →L[ℝ] ℝ} {f : ℝ → StrongDual ℝ V}
    (L : CitedLionsHilbertTriple V H ι t a f)
    (u₀ : H) (uH' : ℝ → H) (uV' : ℝ → V)
    (huV' : MemLp uV' 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    (huH' : ContinuousOn uH' (Set.Icc (0 : ℝ) t))
    (hu0 : uH' 0 = u₀)
    (hCompat : ∀ᵐ τ ∂(volume.restrict (Set.Icc (0 : ℝ) t)), ι (uV' τ) = uH' τ)
    (hWeak : ∀ w : V, ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
      inner ℝ (uH' τ₂) (ι w) - inner ℝ (uH' τ₁) (ι w) +
        ∫ r in Set.Icc τ₁ τ₂, a r (uV' r) w = ∫ r in Set.Icc τ₁ τ₂, f r w) :
    ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
      ‖uH' τ₂‖ ^ 2 - ‖uH' τ₁‖ ^ 2 +
        2 * ∫ r in Set.Icc τ₁ τ₂, a r (uV' r) (uV' r) =
        2 * ∫ r in Set.Icc τ₁ τ₂, f r (uV' r) := by
  obtain ⟨uH, uV, _, _, _, hCompat0, _, hEnergy, hUniq⟩ := L.exists_unique_weak_sol u₀
  have hH_eq : ∀ τ ∈ Set.Icc (0 : ℝ) t, uH' τ = uH τ :=
    hUniq uH' uV' huV' huH' hu0 hCompat hWeak
  have hV_ae : uV' =ᵐ[volume.restrict (Set.Icc (0 : ℝ) t)] uV := by
    have hIcc : ∀ᵐ τ ∂(volume.restrict (Set.Icc (0 : ℝ) t)), τ ∈ Set.Icc (0 : ℝ) t :=
      ae_restrict_mem measurableSet_Icc
    filter_upwards [hCompat, hCompat0, hIcc] with τ h1 h2 hmem
    apply L.hInj
    rw [h1, h2, hH_eq τ hmem]
  intro τ₁ τ₂ h1 h12 h2
  have hsub : Set.Icc τ₁ τ₂ ⊆ Set.Icc (0 : ℝ) t := Set.Icc_subset_Icc h1 h2
  have hV_ae_sub : uV' =ᵐ[volume.restrict (Set.Icc τ₁ τ₂)] uV :=
    ae_restrict_of_ae_restrict_of_subset hsub hV_ae
  have hA_eq : (∫ r in Set.Icc τ₁ τ₂, a r (uV' r) (uV' r)) =
      ∫ r in Set.Icc τ₁ τ₂, a r (uV r) (uV r) := by
    refine integral_congr_ae ?_
    filter_upwards [hV_ae_sub] with r hr
    rw [hr]
  have hF_eq : (∫ r in Set.Icc τ₁ τ₂, f r (uV' r)) =
      ∫ r in Set.Icc τ₁ τ₂, f r (uV r) := by
    refine integral_congr_ae ?_
    filter_upwards [hV_ae_sub] with r hr
    rw [hr]
  rw [hH_eq τ₁ ⟨h1, h12.trans h2⟩, hH_eq τ₂ ⟨h1.trans h12, h2⟩, hA_eq, hF_eq]
  exact hEnergy τ₁ τ₂ h1 h12 h2

/-- Measurability of `r ↦ a r (uV r) w` for `AEStronglyMeasurable uV` on `[0, t]` using
`L.haMeas` and `L.haBound` (via simple-function approximation of `uV`). -/
lemma aestronglyMeasurable_form_eval
    {V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [TopologicalSpace.SeparableSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    {ι : V →L[ℝ] H} {t : ℝ} {a : ℝ → V →L[ℝ] V →L[ℝ] ℝ} {f : ℝ → StrongDual ℝ V}
    (L : CitedLionsHilbertTriple V H ι t a f)
    {uV : ℝ → V} (huV : AEStronglyMeasurable uV (volume.restrict (Set.Icc (0 : ℝ) t))) (w : V) :
    AEStronglyMeasurable (fun r => a r (uV r) w) (volume.restrict (Set.Icc (0 : ℝ) t)) := by
  let g := huV.mk uV
  have hgSM : StronglyMeasurable g := huV.stronglyMeasurable_mk
  have hgAE : uV =ᵐ[volume.restrict (Set.Icc (0 : ℝ) t)] g := huV.ae_eq_mk
  let sn : ℕ → SimpleFunc ℝ V := hgSM.approx
  have hMeas_sn : ∀ n : ℕ, Measurable (fun r => a r (sn n r) w) := by
    intro n
    have hEq : (fun r => a r (sn n r) w) =
        fun r => ∑ y ∈ (sn n).range, Set.indicator (sn n ⁻¹' {y}) (fun r => a r y w) r := by
      funext r
      rw [Finset.sum_eq_single (sn n r)]
      · simp [Set.indicator]
      · intro y _ hy
        simp [Set.indicator, Ne.symm hy]
      · intro hnot
        exact absurd (SimpleFunc.mem_range_self _ _) hnot
    rw [hEq]
    refine Finset.measurable_sum _ fun y _ => ?_
    exact (L.haMeas y w).indicator ((sn n).measurableSet_fiber y)
  have hLim : ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) t)),
      Tendsto (fun n => a r (sn n r) w) atTop (nhds (a r (uV r) w)) := by
    filter_upwards [hgAE, ae_restrict_mem measurableSet_Icc] with r hr hmem
    rw [hr]
    have hconv : Tendsto (fun n => sn n r) atTop (nhds (g r)) := hgSM.tendsto_approx r
    exact ((a r).continuous.clm_apply continuous_const).continuousAt.tendsto.comp hconv
  exact aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hMeas_sn n).aestronglyMeasurable) hLim

/-- Integration by parts in time. Let `(uH, uV)` satisfy the weak equation for all constant `w : V` on `[0, t]`, and let
`ψ : ℝ → V` have a derivative `ψ'` that is continuous on `[0, t]`. Then on every `[τ₁, τ₂] ⊆ [0, t]`:
`⟨uH τ₂, ι (ψ τ₂)⟩ - ⟨uH τ₁, ι (ψ τ₁)⟩ + ∫_{τ₁}^{τ₂} a r (uV r) (ψ r) = ∫_{τ₁}^{τ₂} ⟨uH r, ι (ψ' r)⟩ + ∫_{τ₁}^{τ₂} f r (ψ r)`. -/
theorem citedLions_weak_sol_time_dependent_test
    {V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [TopologicalSpace.SeparableSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    {ι : V →L[ℝ] H} {t : ℝ} {a : ℝ → V →L[ℝ] V →L[ℝ] ℝ} {f : ℝ → StrongDual ℝ V}
    (L : CitedLionsHilbertTriple V H ι t a f)
    (uH : ℝ → H) (uV : ℝ → V)
    (huV : MemLp uV 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    (huH : ContinuousOn uH (Set.Icc (0 : ℝ) t))
    (hWeak : ∀ w : V, ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
      inner ℝ (uH τ₂) (ι w) - inner ℝ (uH τ₁) (ι w) +
        ∫ r in Set.Icc τ₁ τ₂, a r (uV r) w = ∫ r in Set.Icc τ₁ τ₂, f r w)
    (ψ ψ' : ℝ → V)
    (hDeriv : ∀ r ∈ Set.Icc (0 : ℝ) t, HasDerivAt ψ (ψ' r) r)
    (hCont' : ContinuousOn ψ' (Set.Icc (0 : ℝ) t))
    (hIntA : IntegrableOn (fun r => a r (uV r) (ψ r)) (Set.Icc (0 : ℝ) t) volume)
    (hIntF : IntegrableOn (fun r => f r (ψ r)) (Set.Icc (0 : ℝ) t) volume)
    (τ₁ τ₂ : ℝ) (h1 : 0 ≤ τ₁) (h12 : τ₁ ≤ τ₂) (h2 : τ₂ ≤ t) :
    inner ℝ (uH τ₂) (ι (ψ τ₂)) - inner ℝ (uH τ₁) (ι (ψ τ₁)) +
      ∫ r in Set.Icc τ₁ τ₂, a r (uV r) (ψ r) =
      (∫ r in Set.Icc τ₁ τ₂, inner ℝ (uH r) (ι (ψ' r))) +
      ∫ r in Set.Icc τ₁ τ₂, f r (ψ r) := by
  by_cases heq : τ₁ = τ₂
  · subst heq
    simp
  have hlt : τ₁ < τ₂ := lt_of_le_of_ne h12 heq
  have hsub : Set.Icc τ₁ τ₂ ⊆ Set.Icc (0 : ℝ) t := Set.Icc_subset_Icc h1 h2
  have hContψ : ContinuousOn ψ (Set.Icc (0 : ℝ) t) := fun r hr =>
    (hDeriv r hr).continuousAt.continuousWithinAt
  have hContInner : ContinuousOn (fun r => inner ℝ (uH r) (ι (ψ' r))) (Set.Icc τ₁ τ₂) :=
    (huH.mono hsub).inner ((ι.continuous.comp_continuousOn (hCont'.mono hsub)))
  have hIntInner : IntegrableOn (fun r => inner ℝ (uH r) (ι (ψ' r))) (Set.Icc τ₁ τ₂) volume :=
    hContInner.integrableOn_Icc
  -- Bound the error on uniform N-partitions and let N → ∞ via `eq_of_forall_dist_le` / `abs_le`.
  have hErr : ∀ ε : ℝ, 0 < ε →
      |(inner ℝ (uH τ₂) (ι (ψ τ₂)) - inner ℝ (uH τ₁) (ι (ψ τ₁)) +
        ∫ r in Set.Icc τ₁ τ₂, a r (uV r) (ψ r)) -
       ((∫ r in Set.Icc τ₁ τ₂, inner ℝ (uH r) (ι (ψ' r))) +
        ∫ r in Set.Icc τ₁ τ₂, f r (ψ r))| ≤ ε := by
    intro ε hε
    -- Uniform continuity of ψ, ψ', uH on compact [τ₁, τ₂]
    have hUC_ψ : UniformContinuousOn ψ (Set.Icc τ₁ τ₂) :=
      isCompact_Icc.uniformContinuousOn_of_continuous (hContψ.mono hsub)
    have hUC_ψ' : UniformContinuousOn ψ' (Set.Icc τ₁ τ₂) :=
      isCompact_Icc.uniformContinuousOn_of_continuous (hCont'.mono hsub)
    have hUC_uH : UniformContinuousOn uH (Set.Icc τ₁ τ₂) :=
      isCompact_Icc.uniformContinuousOn_of_continuous (huH.mono hsub)
    -- Boundedness of uH and ψ' on [τ₁, τ₂], and L¹ norm of ‖uV‖ and ‖f‖
    obtain ⟨B_uH, hBuH⟩ := isCompact_Icc.exists_bound_of_continuousOn (huH.mono hsub)
    obtain ⟨B_ψ', hBψ'⟩ := isCompact_Icc.exists_bound_of_continuousOn (hCont'.mono hsub)
    set M_H : ℝ := max B_uH 0 + 1
    set M_dψ : ℝ := max B_ψ' 0 + 1
    have hMH_pos : 0 < M_H := by positivity
    have hMdψ_pos : 0 < M_dψ := by positivity
    have huH_le : ∀ r ∈ Set.Icc τ₁ τ₂, ‖uH r‖ ≤ M_H := fun r hr => by
      have := hBuH r hr; linarith [le_max_left B_uH 0]
    have hψ'_le : ∀ r ∈ Set.Icc τ₁ τ₂, ‖ψ' r‖ ≤ M_dψ := fun r hr => by
      have := hBψ' r hr; linarith [le_max_left B_ψ' 0]
    have hInt_uV : IntegrableOn (fun r => ‖uV r‖) (Set.Icc τ₁ τ₂) volume :=
      (IntegrableOn.mono_set (huV.integrable one_le_two) hsub).norm
    have hInt_f : IntegrableOn (fun r => ‖f r‖) (Set.Icc τ₁ τ₂) volume :=
      (IntegrableOn.mono_set (L.hfMemLp.integrable one_le_two) hsub).norm
    set I_AF : ℝ := L.M * (∫ r in Set.Icc τ₁ τ₂, ‖uV r‖) + (∫ r in Set.Icc τ₁ τ₂, ‖f r‖) + 1
    have hIAF_pos : 0 < I_AF := by
      have h1 : 0 ≤ ∫ r in Set.Icc τ₁ τ₂, ‖uV r‖ := integral_nonneg fun _ => norm_nonneg _
      have h2 : 0 ≤ ∫ r in Set.Icc τ₁ τ₂, ‖f r‖ := integral_nonneg fun _ => norm_nonneg _
      have := mul_nonneg L.hM h1
      linarith
    set len : ℝ := τ₂ - τ₁
    have hlen_pos : 0 < len := sub_pos.mpr hlt
    -- Choose δ > 0 so oscillation of ψ, ψ', uH on any subinterval of length ≤ δ makes total error ≤ ε
    set η_ψ : ℝ := ε / (3 * I_AF)
    set η_ψ' : ℝ := ε / (3 * (len * M_H * (‖ι‖ + 1)))
    set η_uH : ℝ := ε / (3 * (len * (‖ι‖ + 1) * M_dψ))
    obtain ⟨δ₁, hδ₁, hU1⟩ := Metric.uniformContinuousOn_iff.mp hUC_ψ η_ψ (by positivity)
    obtain ⟨δ₂, hδ₂, hU2⟩ := Metric.uniformContinuousOn_iff.mp hUC_ψ' η_ψ' (by positivity)
    obtain ⟨δ₃, hδ₃, hU3⟩ := Metric.uniformContinuousOn_iff.mp hUC_uH η_uH (by positivity)
    set δ : ℝ := min δ₁ (min δ₂ δ₃)
    have hδ : 0 < δ := lt_min hδ₁ (lt_min hδ₂ hδ₃)
    obtain ⟨N, hN_gt⟩ := exists_nat_gt (len / δ)
    have hN_pos : 0 < N := by
      by_contra h0
      have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
      rw [hN0, Nat.cast_zero] at hN_gt
      have : 0 < len / δ := div_pos hlen_pos hδ
      linarith
    have hstep_lt : len / (N : ℝ) < δ := by
      rw [div_lt_iff₀ (Nat.cast_pos.mpr hN_pos)]
      have := (div_lt_iff₀ hδ).mp hN_gt
      linarith
    set s : ℕ → ℝ := fun k => τ₁ + ((k : ℝ) / (N : ℝ)) * len
    have hs_mono : ∀ k, s k ≤ s (k + 1) := fun k => by
      dsimp only [s]
      have hN0 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
      have : (k : ℝ) / (N : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (N : ℝ) := by
        gcongr; exact_mod_cast Nat.le_succ k
      nlinarith
    have hs_mem : ∀ k ≤ N, s k ∈ Set.Icc τ₁ τ₂ := fun k hk => by
      dsimp only [s]
      have hN0 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
      have h0 : (0 : ℝ) ≤ (k : ℝ) / (N : ℝ) := by positivity
      have h1' : (k : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN0).mpr (by exact_mod_cast hk)
      constructor <;> nlinarith
    have hs_diff : ∀ k, s (k + 1) - s k = len / (N : ℝ) := fun k => by
      dsimp only [s]
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
      push_cast; field_simp; ring
    -- telescoping sum on the N-partition
    have hTel := sum_partition_telescope (F := fun r => inner ℝ (uH r) (ι (ψ r))) τ₁ τ₂ N hN_pos
    have hPartA := sum_setIntegral_Icc_partition h12 (hIntA.mono_set hsub) N hN_pos
    have hPartF := sum_setIntegral_Icc_partition h12 (hIntF.mono_set hsub) N hN_pos
    have hPartI := sum_setIntegral_Icc_partition h12 hIntInner N hN_pos
    -- the total difference as a sum of 3 error sums over k ∈ range N
    have hSplit :
        (inner ℝ (uH τ₂) (ι (ψ τ₂)) - inner ℝ (uH τ₁) (ι (ψ τ₁)) +
          ∫ r in Set.Icc τ₁ τ₂, a r (uV r) (ψ r)) -
        ((∫ r in Set.Icc τ₁ τ₂, inner ℝ (uH r) (ι (ψ' r))) +
          ∫ r in Set.Icc τ₁ τ₂, f r (ψ r)) =
        (∑ k ∈ Finset.range N,
          ((∫ r in Set.Icc (s k) (s (k + 1)), a r (uV r) (ψ r - ψ (s k))) -
           (∫ r in Set.Icc (s k) (s (k + 1)), f r (ψ r - ψ (s k))))) +
        (∑ k ∈ Finset.range N,
          (inner ℝ (uH (s (k + 1))) (ι (ψ (s (k + 1)) - ψ (s k))) -
           ∫ r in Set.Icc (s k) (s (k + 1)), inner ℝ (uH r) (ι (ψ' r)))) := by
      have hTerm : ∀ k ∈ Finset.range N,
          (inner ℝ (uH (s (k + 1))) (ι (ψ (s (k + 1)))) - inner ℝ (uH (s k)) (ι (ψ (s k)))) +
            (∫ r in Set.Icc (s k) (s (k + 1)), a r (uV r) (ψ r)) -
            (∫ r in Set.Icc (s k) (s (k + 1)), inner ℝ (uH r) (ι (ψ' r))) -
            (∫ r in Set.Icc (s k) (s (k + 1)), f r (ψ r)) =
          ((∫ r in Set.Icc (s k) (s (k + 1)), a r (uV r) (ψ r - ψ (s k))) -
           (∫ r in Set.Icc (s k) (s (k + 1)), f r (ψ r - ψ (s k)))) +
          (inner ℝ (uH (s (k + 1))) (ι (ψ (s (k + 1)) - ψ (s k))) -
           ∫ r in Set.Icc (s k) (s (k + 1)), inner ℝ (uH r) (ι (ψ' r))) := by
        intro k hk
        have hkN : k < N := Finset.mem_range.mp hk
        have hwk := hWeak (ψ (s k)) (s k) (s (k + 1))
          (h1.trans (hs_mem k hkN.le).1) (hs_mono k) ((hs_mem (k + 1) hkN).2.trans h2)
        have hsubk : Set.Icc (s k) (s (k + 1)) ⊆ Set.Icc τ₁ τ₂ :=
          Set.Icc_subset_Icc (hs_mem k hkN.le).1 (hs_mem (k + 1) hkN).2
        have hIntAk : IntegrableOn (fun r => a r (uV r) (ψ r)) (Set.Icc (s k) (s (k + 1))) volume :=
          hIntA.mono_set (hsubk.trans hsub)
        have hIntFk : IntegrableOn (fun r => f r (ψ r)) (Set.Icc (s k) (s (k + 1))) volume :=
          hIntF.mono_set (hsubk.trans hsub)
        have hIntAk0 : IntegrableOn (fun r => a r (uV r) (ψ (s k))) (Set.Icc (s k) (s (k + 1))) volume := by
          have hmeas : AEStronglyMeasurable (fun r => a r (uV r) (ψ (s k)))
              (volume.restrict (Set.Icc (s k) (s (k + 1)))) :=
            (aestronglyMeasurable_form_eval L huV.aestronglyMeasurable (ψ (s k))).mono_measure
              (Measure.restrict_mono (hsubk.trans hsub) le_rfl)
          refine (hInt_uV.mono_set hsubk |>.const_mul (L.M * ‖ψ (s k)‖)).mono' hmeas ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
          rw [Real.norm_eq_abs]
          have hbd := L.haBound r (hsub (hsubk hr)) (uV r) (ψ (s k))
          linarith [hbd]
        have hIntFk0 : IntegrableOn (fun r => f r (ψ (s k))) (Set.Icc (s k) (s (k + 1))) volume := by
          refine (hInt_f.mono_set hsubk |>.const_mul ‖ψ (s k)‖).mono'
            ((ContinuousLinearMap.apply ℝ ℝ (ψ (s k))).continuous.comp_aestronglyMeasurable
              (L.hfMemLp.aestronglyMeasurable.mono_measure (Measure.restrict_mono (hsubk.trans hsub) le_rfl)))
            (ae_of_all _ fun r => by
              rw [Real.norm_eq_abs]
              calc |f r (ψ (s k))| ≤ ‖f r‖ * ‖ψ (s k)‖ := (f r).le_opNorm _
                _ = ‖ψ (s k)‖ * ‖f r‖ := mul_comm _ _)
        have hAdiff : (∫ r in Set.Icc (s k) (s (k + 1)), a r (uV r) (ψ r - ψ (s k))) =
            (∫ r in Set.Icc (s k) (s (k + 1)), a r (uV r) (ψ r)) -
            (∫ r in Set.Icc (s k) (s (k + 1)), a r (uV r) (ψ (s k))) := by
          simp_rw [map_sub]
          exact integral_sub hIntAk hIntAk0
        have hFdiff : (∫ r in Set.Icc (s k) (s (k + 1)), f r (ψ r - ψ (s k))) =
            (∫ r in Set.Icc (s k) (s (k + 1)), f r (ψ r)) -
            (∫ r in Set.Icc (s k) (s (k + 1)), f r (ψ (s k))) := by
          simp_rw [map_sub]
          exact integral_sub hIntFk hIntFk0
        have hInn : inner ℝ (uH (s (k + 1))) (ι (ψ (s (k + 1)) - ψ (s k))) =
            inner ℝ (uH (s (k + 1))) (ι (ψ (s (k + 1)))) -
            inner ℝ (uH (s (k + 1))) (ι (ψ (s k))) := by
          rw [map_sub, inner_sub_right]
        rw [hAdiff, hFdiff, hInn]
        linarith
      rw [← hTel, ← hPartA, ← hPartF, ← hPartI]
      have hLHS : (∑ k ∈ Finset.range N, (inner ℝ (uH (s (k + 1))) (ι (ψ (s (k + 1)))) -
            inner ℝ (uH (s k)) (ι (ψ (s k))))) +
          (∑ k ∈ Finset.range N, ∫ r in Set.Icc (s k) (s (k + 1)), a r (uV r) (ψ r)) -
          ((∑ k ∈ Finset.range N, ∫ r in Set.Icc (s k) (s (k + 1)), inner ℝ (uH r) (ι (ψ' r))) +
           (∑ k ∈ Finset.range N, ∫ r in Set.Icc (s k) (s (k + 1)), f r (ψ r))) =
          ∑ k ∈ Finset.range N,
            ((inner ℝ (uH (s (k + 1))) (ι (ψ (s (k + 1)))) - inner ℝ (uH (s k)) (ι (ψ (s k)))) +
              (∫ r in Set.Icc (s k) (s (k + 1)), a r (uV r) (ψ r)) -
              (∫ r in Set.Icc (s k) (s (k + 1)), inner ℝ (uH r) (ι (ψ' r))) -
              (∫ r in Set.Icc (s k) (s (k + 1)), f r (ψ r))) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        ring
      rw [hLHS, Finset.sum_congr rfl hTerm, Finset.sum_add_distrib]
    rw [hSplit]
    -- bound Sum 1 by ε / 3 and Sum 2 by ε / 3
    have hSum1 :
        |∑ k ∈ Finset.range N,
          ((∫ r in Set.Icc (s k) (s (k + 1)), a r (uV r) (ψ r - ψ (s k))) -
           (∫ r in Set.Icc (s k) (s (k + 1)), f r (ψ r - ψ (s k))))| ≤ ε / 3 := by
      have hTerm1 : ∀ k ∈ Finset.range N,
          |(∫ r in Set.Icc (s k) (s (k + 1)), a r (uV r) (ψ r - ψ (s k))) -
           (∫ r in Set.Icc (s k) (s (k + 1)), f r (ψ r - ψ (s k)))| ≤
          η_ψ * (L.M * (∫ r in Set.Icc (s k) (s (k + 1)), ‖uV r‖) +
            (∫ r in Set.Icc (s k) (s (k + 1)), ‖f r‖)) := by
        intro k hk
        have hkN : k < N := Finset.mem_range.mp hk
        have hsubk : Set.Icc (s k) (s (k + 1)) ⊆ Set.Icc τ₁ τ₂ :=
          Set.Icc_subset_Icc (hs_mem k hkN.le).1 (hs_mem (k + 1) hkN).2
        have hψ_bd : ∀ r ∈ Set.Icc (s k) (s (k + 1)), ‖ψ r - ψ (s k)‖ ≤ η_ψ := by
          intro r hr
          have hdist : dist r (s k) < δ₁ := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr.1)]
            calc r - s k ≤ s (k + 1) - s k := sub_le_sub_right hr.2 _
              _ = len / (N : ℝ) := hs_diff k
              _ < δ := hstep_lt
              _ ≤ δ₁ := min_le_left _ _
          have hlt' := hU1 r (hsubk hr) (s k) (hs_mem k hkN.le) hdist
          rw [dist_eq_norm] at hlt'
          exact hlt'.le
        have hA_le : |∫ r in Set.Icc (s k) (s (k + 1)), a r (uV r) (ψ r - ψ (s k))| ≤
            η_ψ * (L.M * ∫ r in Set.Icc (s k) (s (k + 1)), ‖uV r‖) := by
          calc
            |∫ r in Set.Icc (s k) (s (k + 1)), a r (uV r) (ψ r - ψ (s k))|
              ≤ ∫ r in Set.Icc (s k) (s (k + 1)), |a r (uV r) (ψ r - ψ (s k))| :=
                abs_integral_le_integral_abs
            _ ≤ ∫ r in Set.Icc (s k) (s (k + 1)), (η_ψ * L.M) * ‖uV r‖ := by
                refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
                  ((hInt_uV.mono_set hsubk).const_mul (η_ψ * L.M)) ?_
                filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
                have h1' := L.haBound r (hsub (hsubk hr)) (uV r) (ψ r - ψ (s k))
                have h2' := hψ_bd r hr
                have h3' : 0 ≤ L.M * ‖uV r‖ := mul_nonneg L.hM (norm_nonneg _)
                nlinarith
            _ = η_ψ * (L.M * ∫ r in Set.Icc (s k) (s (k + 1)), ‖uV r‖) := by
                rw [integral_const_mul]; ring
        have hF_le : |∫ r in Set.Icc (s k) (s (k + 1)), f r (ψ r - ψ (s k))| ≤
            η_ψ * ∫ r in Set.Icc (s k) (s (k + 1)), ‖f r‖ := by
          calc
            |∫ r in Set.Icc (s k) (s (k + 1)), f r (ψ r - ψ (s k))|
              ≤ ∫ r in Set.Icc (s k) (s (k + 1)), |f r (ψ r - ψ (s k))| :=
                abs_integral_le_integral_abs
            _ ≤ ∫ r in Set.Icc (s k) (s (k + 1)), η_ψ * ‖f r‖ := by
                refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
                  ((hInt_f.mono_set hsubk).const_mul η_ψ) ?_
                filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
                have h1' : |f r (ψ r - ψ (s k))| ≤ ‖f r‖ * ‖ψ r - ψ (s k)‖ := (f r).le_opNorm _
                have h2' := hψ_bd r hr
                nlinarith [norm_nonneg (f r)]
            _ = η_ψ * ∫ r in Set.Icc (s k) (s (k + 1)), ‖f r‖ := integral_const_mul _ _
        calc
          |(∫ r in Set.Icc (s k) (s (k + 1)), a r (uV r) (ψ r - ψ (s k))) -
           (∫ r in Set.Icc (s k) (s (k + 1)), f r (ψ r - ψ (s k)))|
            ≤ |∫ r in Set.Icc (s k) (s (k + 1)), a r (uV r) (ψ r - ψ (s k))| +
              |∫ r in Set.Icc (s k) (s (k + 1)), f r (ψ r - ψ (s k))| := abs_sub _ _
          _ ≤ η_ψ * (L.M * ∫ r in Set.Icc (s k) (s (k + 1)), ‖uV r‖) +
              η_ψ * ∫ r in Set.Icc (s k) (s (k + 1)), ‖f r‖ := add_le_add hA_le hF_le
          _ = η_ψ * (L.M * (∫ r in Set.Icc (s k) (s (k + 1)), ‖uV r‖) +
              (∫ r in Set.Icc (s k) (s (k + 1)), ‖f r‖)) := by ring
      have hPartU := sum_setIntegral_Icc_partition h12 hInt_uV N hN_pos
      have hPartFn := sum_setIntegral_Icc_partition h12 hInt_f N hN_pos
      calc
        |∑ k ∈ Finset.range N,
          ((∫ r in Set.Icc (s k) (s (k + 1)), a r (uV r) (ψ r - ψ (s k))) -
           (∫ r in Set.Icc (s k) (s (k + 1)), f r (ψ r - ψ (s k))))|
          ≤ ∑ k ∈ Finset.range N,
              |(∫ r in Set.Icc (s k) (s (k + 1)), a r (uV r) (ψ r - ψ (s k))) -
               (∫ r in Set.Icc (s k) (s (k + 1)), f r (ψ r - ψ (s k)))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range N,
              η_ψ * (L.M * (∫ r in Set.Icc (s k) (s (k + 1)), ‖uV r‖) +
                (∫ r in Set.Icc (s k) (s (k + 1)), ‖f r‖)) :=
            Finset.sum_le_sum hTerm1
        _ = η_ψ * (L.M * (∑ k ∈ Finset.range N, ∫ r in Set.Icc (s k) (s (k + 1)), ‖uV r‖) +
              (∑ k ∈ Finset.range N, ∫ r in Set.Icc (s k) (s (k + 1)), ‖f r‖)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = η_ψ * (L.M * (∫ r in Set.Icc τ₁ τ₂, ‖uV r‖) + (∫ r in Set.Icc τ₁ τ₂, ‖f r‖)) := by
            rw [hPartU, hPartFn]
        _ ≤ η_ψ * I_AF := by
            have hη : 0 ≤ η_ψ := by positivity
            have hle : L.M * (∫ r in Set.Icc τ₁ τ₂, ‖uV r‖) + (∫ r in Set.Icc τ₁ τ₂, ‖f r‖) ≤ I_AF := by
              dsimp only [I_AF]; linarith
            exact mul_le_mul_of_nonneg_left hle hη
        _ = ε / 3 := by
            dsimp only [η_ψ]
            have hIAF0 : I_AF ≠ 0 := hIAF_pos.ne'
            field_simp
    have hSum2 :
        |∑ k ∈ Finset.range N,
          (inner ℝ (uH (s (k + 1))) (ι (ψ (s (k + 1)) - ψ (s k))) -
           ∫ r in Set.Icc (s k) (s (k + 1)), inner ℝ (uH r) (ι (ψ' r)))| ≤ ε / 3 := by
      have hTerm2 : ∀ k ∈ Finset.range N,
          |inner ℝ (uH (s (k + 1))) (ι (ψ (s (k + 1)) - ψ (s k))) -
           ∫ r in Set.Icc (s k) (s (k + 1)), inner ℝ (uH r) (ι (ψ' r))| ≤
          (len / (N : ℝ)) * (η_uH * (‖ι‖ + 1) * M_dψ) := by
        intro k hk
        have hkN : k < N := Finset.mem_range.mp hk
        have hsubk : Set.Icc (s k) (s (k + 1)) ⊆ Set.Icc τ₁ τ₂ :=
          Set.Icc_subset_Icc (hs_mem k hkN.le).1 (hs_mem (k + 1) hkN).2
        have hFTC : ∫ r in s k..s (k + 1), ψ' r = ψ (s (k + 1)) - ψ (s k) := by
          refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ ?_
          · intro r hr
            rw [Set.uIcc_of_le (hs_mono k)] at hr
            exact hDeriv r (hsub (hsubk hr))
          · exact (hCont'.mono (hsubk.trans hsub)).intervalIntegrable_of_Icc (hs_mono k)
        let φk : V →L[ℝ] ℝ := (innerSL ℝ (uH (s (k + 1)))).comp ι
        have hIntψ' : IntegrableOn ψ' (Set.Icc (s k) (s (k + 1))) volume :=
          (hCont'.mono (hsubk.trans hsub)).integrableOn_Icc
        have hPush : inner ℝ (uH (s (k + 1))) (ι (ψ (s (k + 1)) - ψ (s k))) =
            ∫ r in Set.Icc (s k) (s (k + 1)), inner ℝ (uH (s (k + 1))) (ι (ψ' r)) := by
          change φk (ψ (s (k + 1)) - ψ (s k)) =
            ∫ r in Set.Icc (s k) (s (k + 1)), φk (ψ' r)
          rw [← hFTC, intervalIntegral.integral_of_le (hs_mono k),
            ← MeasureTheory.integral_Icc_eq_integral_Ioc, φk.integral_comp_comm hIntψ']
        have hInt1 : IntegrableOn (fun r => inner ℝ (uH (s (k + 1))) (ι (ψ' r)))
            (Set.Icc (s k) (s (k + 1))) volume :=
          φk.integrable_comp hIntψ'
        have hInt2 : IntegrableOn (fun r => inner ℝ (uH r) (ι (ψ' r)))
            (Set.Icc (s k) (s (k + 1))) volume :=
          hIntInner.mono_set hsubk
        rw [hPush, ← integral_sub hInt1 hInt2]
        calc
          |∫ r in Set.Icc (s k) (s (k + 1)),
              (inner ℝ (uH (s (k + 1))) (ι (ψ' r)) - inner ℝ (uH r) (ι (ψ' r)))|
            ≤ ∫ r in Set.Icc (s k) (s (k + 1)),
                |inner ℝ (uH (s (k + 1))) (ι (ψ' r)) - inner ℝ (uH r) (ι (ψ' r))| :=
              abs_integral_le_integral_abs
          _ ≤ ∫ _r in Set.Icc (s k) (s (k + 1)), (η_uH * (‖ι‖ + 1) * M_dψ) := by
              refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
                (integrableOn_const (by simp)) ?_
              filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
              rw [← inner_sub_left]
              have hCS : |inner ℝ (uH (s (k + 1)) - uH r) (ι (ψ' r))| ≤
                  ‖uH (s (k + 1)) - uH r‖ * ‖ι (ψ' r)‖ := abs_real_inner_le_norm _ _
              have hdist : dist (s (k + 1)) r < δ₃ := by
                rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr.2)]
                calc s (k + 1) - r ≤ s (k + 1) - s k := sub_le_sub_left hr.1 _
                  _ = len / (N : ℝ) := hs_diff k
                  _ < δ := hstep_lt
                  _ ≤ δ₃ := (min_le_right _ _).trans (min_le_right _ _)
              have hu_bd : ‖uH (s (k + 1)) - uH r‖ ≤ η_uH := by
                have := hU3 (s (k + 1)) (hs_mem (k + 1) hkN) r (hsubk hr) hdist
                rw [dist_eq_norm] at this
                exact this.le
              have hι_bd : ‖ι (ψ' r)‖ ≤ (‖ι‖ + 1) * M_dψ := by
                calc ‖ι (ψ' r)‖ ≤ ‖ι‖ * ‖ψ' r‖ := ι.le_opNorm _
                  _ ≤ (‖ι‖ + 1) * M_dψ := by
                      have h1' : 0 ≤ ‖ι‖ := norm_nonneg ι
                      have h2' : 0 ≤ ‖ψ' r‖ := norm_nonneg _
                      have h3' := hψ'_le r (hsubk hr)
                      nlinarith
              calc |inner ℝ (uH (s (k + 1)) - uH r) (ι (ψ' r))|
                  ≤ ‖uH (s (k + 1)) - uH r‖ * ‖ι (ψ' r)‖ := hCS
                _ ≤ η_uH * ((‖ι‖ + 1) * M_dψ) :=
                    mul_le_mul hu_bd hι_bd (norm_nonneg _) (by positivity)
                _ = η_uH * (‖ι‖ + 1) * M_dψ := by ring
          _ = (len / (N : ℝ)) * (η_uH * (‖ι‖ + 1) * M_dψ) := by
              rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
                ENNReal.toReal_ofReal (sub_nonneg.mpr (hs_mono k)), hs_diff k]
      calc
        |∑ k ∈ Finset.range N,
          (inner ℝ (uH (s (k + 1))) (ι (ψ (s (k + 1)) - ψ (s k))) -
           ∫ r in Set.Icc (s k) (s (k + 1)), inner ℝ (uH r) (ι (ψ' r)))|
          ≤ ∑ k ∈ Finset.range N,
              |inner ℝ (uH (s (k + 1))) (ι (ψ (s (k + 1)) - ψ (s k))) -
               ∫ r in Set.Icc (s k) (s (k + 1)), inner ℝ (uH r) (ι (ψ' r))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ Finset.range N, (len / (N : ℝ)) * (η_uH * (‖ι‖ + 1) * M_dψ) :=
            Finset.sum_le_sum hTerm2
        _ = (N : ℝ) * ((len / (N : ℝ)) * (η_uH * (‖ι‖ + 1) * M_dψ)) := by simp
        _ = ε / 3 := by
            dsimp only [η_uH]
            have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
            have hlen0 : len ≠ 0 := hlen_pos.ne'
            have hι0 : ‖ι‖ + 1 ≠ 0 := by positivity
            have hMd0 : M_dψ ≠ 0 := hMdψ_pos.ne'
            field_simp
    calc
      |(∑ k ∈ Finset.range N,
          ((∫ r in Set.Icc (s k) (s (k + 1)), a r (uV r) (ψ r - ψ (s k))) -
           (∫ r in Set.Icc (s k) (s (k + 1)), f r (ψ r - ψ (s k))))) +
        (∑ k ∈ Finset.range N,
          (inner ℝ (uH (s (k + 1))) (ι (ψ (s (k + 1)) - ψ (s k))) -
           ∫ r in Set.Icc (s k) (s (k + 1)), inner ℝ (uH r) (ι (ψ' r))))|
        ≤ |∑ k ∈ Finset.range N,
            ((∫ r in Set.Icc (s k) (s (k + 1)), a r (uV r) (ψ r - ψ (s k))) -
             (∫ r in Set.Icc (s k) (s (k + 1)), f r (ψ r - ψ (s k))))| +
          |∑ k ∈ Finset.range N,
            (inner ℝ (uH (s (k + 1))) (ι (ψ (s (k + 1)) - ψ (s k))) -
             ∫ r in Set.Icc (s k) (s (k + 1)), inner ℝ (uH r) (ι (ψ' r)))| :=
          abs_add_le _ _
      _ ≤ ε / 3 + ε / 3 := add_le_add hSum1 hSum2
      _ ≤ ε := by linarith
  have hzero : |(inner ℝ (uH τ₂) (ι (ψ τ₂)) - inner ℝ (uH τ₁) (ι (ψ τ₁)) +
      ∫ r in Set.Icc τ₁ τ₂, a r (uV r) (ψ r)) -
     ((∫ r in Set.Icc τ₁ τ₂, inner ℝ (uH r) (ι (ψ' r))) +
      ∫ r in Set.Icc τ₁ τ₂, f r (ψ r))| = 0 :=
    le_antisymm (le_of_forall_pos_le_add fun ε hε => by simpa using hErr ε hε) (abs_nonneg _)
  linarith [abs_eq_zero.mp hzero]

end HardSphereFluctuations.Lemma62.LionsTools
