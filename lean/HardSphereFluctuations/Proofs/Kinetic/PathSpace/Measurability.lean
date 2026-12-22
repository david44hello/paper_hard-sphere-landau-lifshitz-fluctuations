-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.PathSpace.TimeChange
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Topology.Algebra.Order.Floor

@[expose] public section

/-!
# Random paths with finitely many values and convergence in law for close random elements
-/

namespace HardSphereFluctuations.Proofs.Kinetic.PathSpaceAux

open scoped ENNReal Topology
open MeasureTheory Set Filter

variable {T : ℝ} {E : Type*}

/-! ### Measurability -/

/-- A path that takes finitely many random values at fixed times is a random element of `D([0, T], E)`. -/
lemma aemeasurable_ofFun_comp [NormedAddCommGroup E] [SecondCountableTopology E] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {κ : Type*} [Finite κ] {q : Icc (0 : ℝ) T → κ} (hq : ∀ y : κ → E, IsCadlag fun t => y (q t))
    {Y : κ → Ω → E} (hY : ∀ k, AEStronglyMeasurable (Y k) P) :
    AEMeasurable (fun ω => CadlagPath.ofFun fun t => Y (q t) ω) P := by
  borelize E
  have := Fintype.ofFinite κ
  let G : (κ → E) → CadlagPath T E := fun y => CadlagPath.ofFun fun t => y (q t)
  have hG : LipschitzWith 1 G := by
    intro y z
    rw [ENNReal.coe_one, one_mul]
    refine (CadlagPath.edist_le_iSup _ _).trans (iSup_le fun t => ?_)
    simp only [G, CadlagPath.ofFun_apply (hq _)]
    exact edist_le_pi_edist y z (q t)
  have hY' : AEMeasurable (fun ω k => Y k ω) P := AEMeasurable.of_eval fun k => (hY k).aemeasurable
  exact hG.continuous.measurable.comp_aemeasurable hY'

/-- The number of the last grid time before `u`. -/
noncomputable def gridIndex (T : ℝ) (N : ℕ) (u : Icc (0 : ℝ) T) : Fin (N + 1) :=
  ⟨min N ⌊N * (u : ℝ) / T⌋.toNat, by omega⟩

/-- A step function on the grid is a càdlàg path. -/
lemma isCadlag_gridIndex [TopologicalSpace E] (hT : 0 < T) {N : ℕ} (hN : 0 < N) (y : Fin (N + 1) → E) :
    IsCadlag fun u => y (gridIndex T N u) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  let Y : ℤ → E := fun k => y ⟨min N k.toNat, by omega⟩
  let m : Icc (0 : ℝ) T → ℝ := fun u => N * (u : ℝ) / T
  have hm : Continuous m := by fun_prop
  have hmono : StrictMono m := fun u v huv => by
    have : (u : ℝ) < v := huv
    simp only [m]
    gcongr
  have hright : ∀ a, Tendsto m (𝓝[>] a) (𝓝[≥] (m a)) := fun a =>
    tendsto_nhdsWithin_iff.2 ⟨hm.continuousAt.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun u hu => (hmono hu).le⟩
  have hleft : ∀ a, Tendsto m (𝓝[<] a) (𝓝[<] (m a)) := fun a =>
    tendsto_nhdsWithin_iff.2 ⟨hm.continuousAt.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun u hu => hmono hu⟩
  constructor
  · intro a
    exact ((tendsto_pure_pure Y _).comp ((tendsto_floor_right_pure_floor (m a)).comp (hright a))).mono_right
      (pure_le_nhds _)
  · intro a
    exact ⟨_, ((tendsto_pure_pure Y _).comp
      ((tendsto_floor_left_pure_ceil_sub_one (m a)).comp (hleft a))).mono_right (pure_le_nhds _)⟩

/-- The grid time `k T / N`. -/
noncomputable def gridPoint (hT : 0 < T) {N : ℕ} (hN : 0 < N) (k : Fin (N + 1)) : Icc (0 : ℝ) T :=
  ⟨(k : ℕ) * T / N, by positivity, by
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have hk : ((k : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.1 k.2
    rw [div_le_iff₀ hN', mul_comm T]
    gcongr⟩

lemma gridPoint_gridIndex (hT : 0 < T) {N : ℕ} (hN : 0 < N) (u : Icc (0 : ℝ) T) :
    gridPoint hT hN (gridIndex T N u) = gridTime hT hN u := by
  have h : ⌊N * (u : ℝ) / T⌋₊ ≤ N := by
    refine Nat.floor_le_of_le ((div_le_iff₀ hT).2 ?_)
    gcongr
    exact u.2.2
  refine Subtype.ext ?_
  simp only [gridPoint, gridIndex, gridTime, gridFloor, Int.floor_toNat, min_eq_right h]

/-- The step functions of a càdlàg path converge to the path in `D([0, T], E)`. -/
lemma tendsto_ofFun_gridTime [NormedAddCommGroup E] (hT : 0 < T) {x : Icc (0 : ℝ) T → E} (hx : IsCadlag x) :
    Tendsto (fun N : ℕ => CadlagPath.ofFun fun t => x (gridTime hT N.succ_pos t)) atTop
      (𝓝 (CadlagPath.ofFun x)) := by
  have hstep : ∀ N : ℕ, IsCadlag fun t => x (gridTime hT N.succ_pos t) := fun N => by
    simpa only [gridPoint_gridIndex] using
      isCadlag_gridIndex hT N.succ_pos fun k => x (gridPoint hT N.succ_pos k)
  rw [tendsto_iff_edist_tendsto_0, ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨r, hr, hrε⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ ε := by
    obtain ⟨r, -, hr0, hrε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
    exact ⟨r, ENNReal.ofReal_pos.1 hr0, hrε.le⟩
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (eventually_exists_timeChange hT hx hr)] with N hN
  obtain ⟨σ, h1, h2⟩ := hN N.succ_pos
  rw [edist_comm]
  refine le_trans (iInf_le_of_le σ (max_le (iSup_le fun t => ?_) (iSup_le fun t => ?_))) hrε
  · rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (h1 t)
  · rw [CadlagPath.ofFun_apply hx, CadlagPath.ofFun_apply (hstep N), edist_dist]
    exact ENNReal.ofReal_le_ofReal (h2 t)

/-- If `T ≤ 0`, then every path is càdlàg and the interval has at most one point. -/
lemma aemeasurable_of_nonpos [NormedAddCommGroup E] [SecondCountableTopology E] (hT : T ≤ 0) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Icc (0 : ℝ) T → Ω → E} (hX : ∀ t, AEStronglyMeasurable (X t) P) :
    AEMeasurable (fun ω => CadlagPath.ofFun fun t => X t ω) P := by
  have : Subsingleton (Icc (0 : ℝ) T) :=
    ⟨fun s t => Subtype.ext (by linarith [s.2.1, s.2.2, t.2.1, t.2.2])⟩
  exact aemeasurable_ofFun_comp (q := id) (fun y => continuous_of_discreteTopology.isCadlag) hX

/-! ### Convergence in law -/

/-- Two càdlàg functions that differ by less than `δ` at each time have distance at most `δ`. -/
lemma edist_ofFun_le [NormedAddCommGroup E] {x y : Icc (0 : ℝ) T → E} (hx : IsCadlag x) (hy : IsCadlag y)
    {δ : ℝ} (h : ¬ ∃ t, δ ≤ ‖y t - x t‖) :
    edist (CadlagPath.ofFun y) (CadlagPath.ofFun x) ≤ ENNReal.ofReal δ := by
  push Not at h
  refine (CadlagPath.edist_le_iSup _ _).trans (iSup_le fun t => ?_)
  rw [CadlagPath.ofFun_apply hy, CadlagPath.ofFun_apply hx, edist_dist, dist_eq_norm]
  exact ENNReal.ofReal_le_ofReal (h t).le

/-- The integrals of a bounded Lipschitz function of two random elements that are close outside a small event. -/
lemma edist_integral_le {S Ω : Type*} [PseudoEMetricSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → S} (hX : AEMeasurable X P)
    (hY : AEMeasurable Y P) {F : S → ℝ} {M : ℝ} (hM : ∀ x y, dist (F x) (F y) ≤ M) {L : NNReal}
    (hL : LipschitzWith L F) {B : Set Ω} {d : ℝ≥0∞} (hB : ∀ᵐ ω ∂P, ω ∉ B → edist (Y ω) (X ω) ≤ d) :
    edist (∫ ω, F (Y ω) ∂P) (∫ ω, F (X ω) ∂P) ≤ L * d + ENNReal.ofReal M * P B := by
  obtain ⟨ω₀⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  have hint : ∀ {W : Ω → S}, AEMeasurable W P → Integrable (fun ω => F (W ω)) P := by
    intro W hW
    refine Integrable.of_bound (hL.continuous.measurable.comp_aemeasurable hW).aestronglyMeasurable
      (‖F (X ω₀)‖ + M) (ae_of_all _ fun ω => ?_)
    have h := hM (W ω) (X ω₀)
    rw [dist_eq_norm] at h
    linarith [norm_le_norm_add_norm_sub' (F (W ω)) (F (X ω₀))]
  have hpt : ∀ᵐ ω ∂P, ‖F (Y ω) - F (X ω)‖ₑ ≤
      L * d + (toMeasurable P B).indicator (fun _ => ENNReal.ofReal M) ω := by
    filter_upwards [hB] with ω hω
    rw [← edist_eq_enorm_sub]
    by_cases h : ω ∈ B
    · rw [indicator_of_mem (subset_toMeasurable P B h), edist_dist]
      exact (ENNReal.ofReal_le_ofReal (hM _ _)).trans le_add_self
    · exact ((hL _ _).trans (by gcongr; exact hω h)).trans le_self_add
  calc edist (∫ ω, F (Y ω) ∂P) (∫ ω, F (X ω) ∂P)
      = ‖∫ ω, (F (Y ω) - F (X ω)) ∂P‖ₑ := by rw [edist_eq_enorm_sub, integral_sub (hint hY) (hint hX)]
    _ ≤ ∫⁻ ω, ‖F (Y ω) - F (X ω)‖ₑ ∂P := enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ ω, (L * d + (toMeasurable P B).indicator (fun _ => ENNReal.ofReal M) ω) ∂P :=
        lintegral_mono_ae hpt
    _ = L * d + ENNReal.ofReal M * P B := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_indicator_const (measurableSet_toMeasurable P B), measure_toMeasurable]

/-- Random elements that are close in probability to a sequence that converges in law converge in law. -/
lemma tendstoInDistribution_of_edist {S ι : Type*} [PseudoEMetricSpace S] [MeasurableSpace S] [BorelSpace S]
    {l : Filter ι} [l.IsCountablyGenerated] {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)] {X Y : ∀ i, Ω i → S}
    (hY : ∀ i, AEMeasurable (Y i) (P i)) {B : ℝ → ∀ i, Set (Ω i)}
    (hB : ∀ δ : ℝ, 0 < δ → ∀ i, ∀ᵐ ω ∂(P i), ω ∉ B δ i → edist (Y i ω) (X i ω) ≤ ENNReal.ofReal δ)
    (hsmall : ∀ δ : ℝ, 0 < δ → Tendsto (fun i => P i (B δ i)) l (𝓝 0))
    {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q] {Z : Ω' → S}
    (h : TendstoInDistribution X l Z P Q) : TendstoInDistribution Y l Z P Q := by
  refine ⟨hY, h.aemeasurable_limit, (tendsto_iff_forall_lipschitz_integral_tendsto (Ω := S)).2 ?_⟩
  rintro F ⟨M, hM⟩ ⟨L, hL⟩
  have hmap : ∀ {W : ∀ i, Ω i → S}, (∀ i, AEMeasurable (W i) (P i)) → ∀ i,
      ∫ s, F s ∂((P i).map (W i)) = ∫ ω, F (W i ω) ∂(P i) := fun hW i =>
    integral_map (hW i) hL.continuous.measurable.aestronglyMeasurable
  have h1 := (tendsto_iff_forall_lipschitz_integral_tendsto.1 h.tendsto) F ⟨M, hM⟩ ⟨L, hL⟩
  simp only [ProbabilityMeasure.coe_mk, hmap hY, hmap h.forall_aemeasurable] at h1 ⊢
  have h2 : Tendsto (fun i => edist (∫ ω, F (Y i ω) ∂(P i)) (∫ ω, F (X i ω) ∂(P i))) l (𝓝 0) := by
    refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
    have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
    have hδ : Tendsto (fun δ : ℝ => (L : ℝ≥0∞) * ENNReal.ofReal δ) (𝓝[>] 0) (𝓝 0) := by
      have := ENNReal.Tendsto.const_mul (a := (L : ℝ≥0∞))
        ((ENNReal.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
        (Or.inr ENNReal.coe_ne_top)
      simpa using this
    obtain ⟨δ, hδ1, hδ2⟩ := ((hδ.eventually_le_const hε2).and self_mem_nhdsWithin).exists
    have hP : Tendsto (fun i => ENNReal.ofReal M * P i (B δ i)) l (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul (a := ENNReal.ofReal M) (hsmall δ hδ2)
        (Or.inr ENNReal.ofReal_ne_top)
    filter_upwards [hP.eventually_le_const hε2] with i hi
    calc _ ≤ L * ENNReal.ofReal δ + ENNReal.ofReal M * P i (B δ i) :=
          edist_integral_le (h.forall_aemeasurable i) (hY i) hM hL (hB δ hδ2 i)
      _ ≤ ε / 2 + ε / 2 := add_le_add hδ1 hi
      _ = ε := ENNReal.add_halves ε
  refine h1.congr_dist ?_
  rw [tendsto_iff_edist_tendsto_0] at *
  simpa [edist_dist, dist_comm] using h2

end HardSphereFluctuations.Proofs.Kinetic.PathSpaceAux
