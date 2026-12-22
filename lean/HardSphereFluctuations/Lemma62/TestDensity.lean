-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.DataRepresentation
public import HardSphereFluctuations.Lemma62.MildEnergySolution

@[expose] public section

/-!
# The tests of the kinetic field are dense in the energy space
-/

namespace HardSphereFluctuations.Lemma62.FunctionSolutions

open scoped BigOperators ENNReal
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Spaces
open HardSphereFluctuations.Lemma62.Operators HardSphereFluctuations.Lemma62.EnergySpaces

/-! ### Auxiliary facts on test functions and on the span of the smooth cores -/

namespace DataRepresentationAux

/-! #### Test functions have bounded Gaussian growth -/

/-- Bounds for a continuous function of compact support, pointwise and in `L²(dx)` at every `v`. -/
theorem exists_uniform_bound {g : Vec3 × Vec3 → ℝ} (hg : Continuous g) (hs : HasCompactSupport g) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ p, |g p| ≤ B) ∧
      ∀ v : Vec3, Integrable (fun x : Vec3 => g (x, v) ^ 2) ∧ ∫ x : Vec3, g (x, v) ^ 2 ≤ B := by
  obtain ⟨A, hA⟩ := hs.exists_bound_of_continuous hg
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have hK : IsCompact (Prod.fst '' tsupport g) := hs.isCompact.image continuous_fst
  have hfin : volume (Prod.fst '' tsupport g) ≠ ⊤ := hK.measure_lt_top.ne
  have hle : ∀ v x : Vec3, g (x, v) ^ 2 ≤ (Prod.fst '' tsupport g).indicator (fun _ => A ^ 2) x := by
    intro v x
    by_cases hx : x ∈ Prod.fst '' tsupport g
    · rw [Set.indicator_of_mem hx, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hA (x, v)) 2
    · have h0 : g (x, v) = 0 := image_eq_zero_of_notMem_tsupport fun h => hx ⟨(x, v), h, rfl⟩
      rw [Set.indicator_of_notMem hx, h0]
      norm_num
  have hI : Integrable ((Prod.fst '' tsupport g).indicator fun _ : Vec3 => A ^ 2) :=
    (integrable_indicator_iff hK.measurableSet).mpr (integrableOn_const hfin)
  have hi : ∀ v : Vec3, Integrable (fun x : Vec3 => g (x, v) ^ 2) := fun v =>
    hI.mono' ((hg.comp (by fun_prop : Continuous fun x : Vec3 => (x, v))).pow 2).aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle v x)
  refine ⟨max A (∫ x, (Prod.fst '' tsupport g).indicator (fun _ : Vec3 => A ^ 2) x),
    hA0.trans (le_max_left _ _), fun p => (hA p).trans (le_max_left _ _), fun v => ⟨hi v, ?_⟩⟩
  exact (integral_mono (hi v) hI (hle v)).trans (le_max_right _ _)

/-- The smooth core element of a test function. -/
def coreOf {φ : Vec3 → Vec3 → ℝ} (hφ : IsTestFunction φ) : SmoothCore :=
  ⟨Function.uncurry φ, hφ.1, hφ.2⟩

/-- A test function has Gaussian growth with exponent `0`. -/
theorem exists_growth_of_test {φ : Vec3 → Vec3 → ℝ} (hφ : IsTestFunction φ) :
    ∃ C : ℝ, HasGaussianGrowth 0 C φ := by
  have hgc : ∀ j : Fin 3, Continuous (Function.uncurry (gradX φ j)) := fun j =>
    (coreOf hφ).gradX_continuous j
  have hgs : ∀ j : Fin 3, HasCompactSupport (Function.uncurry (gradX φ j)) := fun j =>
    (coreOf hφ).gradX_hasCompactSupport j
  obtain ⟨B, hB0, hB, hBi⟩ := exists_uniform_bound hφ.1.continuous hφ.2
  choose D hD0 hD hDi using fun j => exists_uniform_bound (hgc j) (hgs j)
  have hS : 0 ≤ ∑ j : Fin 3, D j := Finset.sum_nonneg fun j _ => hD0 j
  have hexp : ∀ v : Vec3, (1 + B + ∑ j : Fin 3, D j) * Real.exp (0 * normSq3 v) =
      1 + B + ∑ j : Fin 3, D j := fun v => by rw [zero_mul, Real.exp_zero, mul_one]
  refine ⟨1 + B + ∑ j : Fin 3, D j, hφ.1.continuous,
    fun v => hφ.1.comp (contDiff_id.prodMk contDiff_const), hgc, fun x v => ?_, fun j x v => ?_,
    fun v => (hBi v).1, fun j v => (hDi j v).1, fun v => ?_⟩
  · rw [hexp]
    exact (hB (x, v)).trans (by linarith)
  · rw [hexp]
    have h1 : D j ≤ ∑ j : Fin 3, D j := Finset.single_le_sum (fun j _ => hD0 j) (Finset.mem_univ j)
    exact (hD j (x, v)).trans (by linarith)
  · rw [hexp]
    have h1 : (∫ x : Vec3, φ x v ^ 2) + ∑ j : Fin 3, ∫ x : Vec3, gradX φ j x v ^ 2 ≤
        B + ∑ j : Fin 3, D j :=
      add_le_add (hBi v).2 (Finset.sum_le_sum fun j _ => (hDi j v).2)
    nlinarith

/-! #### The span of the smooth cores consists of classes of test functions -/

theorem isTestFunction_zero : IsTestFunction 0 :=
  ⟨contDiff_const, HasCompactSupport.zero⟩

theorem isTestFunction_add {φ ψ : Vec3 → Vec3 → ℝ} (hφ : IsTestFunction φ) (hψ : IsTestFunction ψ) :
    IsTestFunction fun x v => φ x v + ψ x v :=
  ⟨hφ.1.add hψ.1, hφ.2.add hψ.2⟩

theorem isTestFunction_smul (c : ℝ) {φ : Vec3 → Vec3 → ℝ} (hφ : IsTestFunction φ) :
    IsTestFunction fun x v => c * φ x v :=
  ⟨contDiff_const.mul hφ.1, hφ.2.mul_left⟩

theorem coe_add_ae {W : Vec3 → ℝ} (hW : Continuous W) (hpos : ∀ v, 0 < W v) (u w : HW W) :
    ((u + w : HW W) : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p =>
      (u : Vec3 × Vec3 → ℝ) p + (w : Vec3 × Vec3 → ℝ) p := by
  filter_upwards [ae_of_phW hW hpos (Lp.coeFn_add u w)] with p hp
  rw [hp]; rfl

/-- The function `h` of an element `(h, √δ Q h)` of the energy space, in `L²(M)`. -/
noncomputable def fstX : EnergyAmbient →L[ℝ] HW unitMaxwellian :=
  (c0 continuous_unitMaxwellian).comp ((ContinuousLinearMap.fst ℝ HM1 Hvarpi).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ HM1 Hvarpi).toContinuousLinearMap)

/-- The second component of an element of the energy space, in `L²(M)`. -/
noncomputable def sndX : EnergyAmbient →L[ℝ] HW unitMaxwellian :=
  (lpEmbed continuous_halfMaxwellian continuous_unitMaxwellian halfMaxwellian_pos unitMaxwellian_pos
    zero_le_one fun v => by rw [one_mul]; exact unitMaxwellian_le_halfMaxwellian v).comp
    ((ContinuousLinearMap.snd ℝ HM1 Hvarpi).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ HM1 Hvarpi).toContinuousLinearMap)

theorem fstX_core (δ : ℝ) (f : SmoothCore) :
    (fstX (smoothEmbedX δ f) : Vec3 × Vec3 → ℝ) =ᵐ[phM] f.fn :=
  c0_sE continuous_unitMaxwellian unitMaxwellian_pos f

theorem sndX_coe (y : EnergyAmbient) :
    (sndX y : Vec3 × Vec3 → ℝ) =ᵐ[phM] ((WithLp.ofLp y).2 : Vec3 × Vec3 → ℝ) :=
  lpEmbed_coe continuous_halfMaxwellian continuous_unitMaxwellian halfMaxwellian_pos
    unitMaxwellian_pos zero_le_one
    (fun v => by rw [one_mul]; exact unitMaxwellian_le_halfMaxwellian v) (WithLp.ofLp y).2

/-- On the smooth cores the second component is `√δ Q` of the first one. -/
theorem sndX_core (δ : ℝ) (f : SmoothCore) :
    sndX (smoothEmbedX δ f) = Real.sqrt δ • QL niceW_M (fstX (smoothEmbedX δ f)) := by
  refine HW_ext ((sndX_coe _).trans ?_)
  have h1 := ae_of_phW continuous_halfMaxwellian halfMaxwellian_pos (smoothEmbedX_components δ f).2
  have h2 := QL_coe_of niceW_M (U := fun x v => f.fn (x, v)) (fstX_core δ f)
  filter_upwards [h1, h2, coe_smul_ae continuous_unitMaxwellian unitMaxwellian_pos (Real.sqrt δ)
    (QL niceW_M (fstX (smoothEmbedX δ f)))] with p e1 e2 e3
  rw [e1, e3, e2]

theorem sndX_span {δ : ℝ} {y : EnergyAmbient}
    (hy : y ∈ Submodule.span ℝ (Set.range (smoothEmbedX δ))) :
    sndX y = Real.sqrt δ • QL niceW_M (fstX y) := by
  have h : Set.EqOn sndX (Real.sqrt δ • (QL niceW_M).comp fstX) (Set.range (smoothEmbedX δ)) := by
    rintro _ ⟨f, rfl⟩
    exact sndX_core δ f
  exact LinearMap.eqOn_span (f := sndX.toLinearMap)
    (g := (Real.sqrt δ • (QL niceW_M).comp fstX).toLinearMap) h hy

theorem exists_test_of_span {δ : ℝ} {y : EnergyAmbient}
    (hy : y ∈ Submodule.span ℝ (Set.range (smoothEmbedX δ))) :
    ∃ φ : Vec3 → Vec3 → ℝ, IsTestFunction φ ∧
      (fstX y : Vec3 × Vec3 → ℝ) =ᵐ[phM] Function.uncurry φ := by
  have hW := continuous_unitMaxwellian
  have hp := unitMaxwellian_pos
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨f, rfl⟩ := hy
    exact ⟨fun x v => f.fn (x, v), ⟨f.contDiff, f.compactSupport⟩, fstX_core δ f⟩
  | zero =>
    refine ⟨0, isTestFunction_zero, ?_⟩
    rw [fstX.map_zero]
    exact ae_of_phW hW hp (Lp.coeFn_zero ℝ 2 _)
  | add y z _ _ ihy ihz =>
    obtain ⟨φ, hφ, h1⟩ := ihy
    obtain ⟨ψ, hψ, h2⟩ := ihz
    refine ⟨_, isTestFunction_add hφ hψ, ?_⟩
    rw [fstX.map_add]
    filter_upwards [coe_add_ae hW hp (fstX y) (fstX z), h1, h2] with p e1 e2 e3
    rw [e1, e2, e3]; rfl
  | smul c y _ ih =>
    obtain ⟨φ, hφ, h1⟩ := ih
    refine ⟨_, isTestFunction_smul c hφ, ?_⟩
    rw [fstX.map_smul]
    filter_upwards [coe_smul_ae hW hp c (fstX y), h1] with p e1 e2
    rw [e1, e2]; rfl

/-- The energy of a difference of two functions in terms of their classes. -/
theorem energy_sub_eq {δ : ℝ} (hδ : 0 < δ) {h k : Vec3 → Vec3 → ℝ} {u w : HM1} {q r : Hvarpi}
    (hu : (c0 continuous_unitMaxwellian u : Vec3 × Vec3 → ℝ) =ᵐ[phM] Function.uncurry h)
    (hw : (c0 continuous_unitMaxwellian w : Vec3 × Vec3 → ℝ) =ᵐ[phM] Function.uncurry k)
    (hq : (q : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => Real.sqrt δ * projOrthXV h p.1 p.2)
    (hr : (r : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => Real.sqrt δ * projOrthXV k p.1 p.2) :
    adjointEnergy δ (fun x v => h x v - k x v) = ENNReal.ofReal (‖u - w‖ ^ 2 + ‖q - r‖ ^ 2) := by
  have hM := continuous_unitMaxwellian
  have hsub : (c0 hM (u - w) : Vec3 × Vec3 → ℝ) =ᵐ[phM]
      Function.uncurry fun x v => h x v - k x v := by
    rw [map_sub]
    filter_upwards [coe_sub_ae hM unitMaxwellian_pos (c0 hM u) (c0 hM w), hu, hw] with p h1 h2 h3
    rw [h1, h2, h3]
    rfl
  refine adjointEnergy_eq hδ _ _ hsub ?_
  have e1 := QL_coe_of niceW_M (U := fun x v => h x v - k x v) hsub
  rw [map_sub, map_sub] at e1
  filter_upwards [coe_sub_ae continuous_halfMaxwellian halfMaxwellian_pos q r, hq, hr, e1,
    coe_sub_ae hM unitMaxwellian_pos (QL niceW_M (c0 hM u)) (QL niceW_M (c0 hM w)),
    QL_coe_of niceW_M hu, QL_coe_of niceW_M hw] with p h1 h2 h3 h4 h5 h6 h7
  rw [h1, h2, h3, ← mul_sub, ← h6, ← h7, ← h5, h4]

theorem norm_sq_pair_sub {A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B]
    (y : WithLp 2 (A × B)) (a : A) (b : B) :
    ‖(WithLp.ofLp y).1 - a‖ ^ 2 + ‖(WithLp.ofLp y).2 - b‖ ^ 2 = ‖y - WithLp.toLp 2 (a, b)‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  rfl

/-- The energy distance between a function and a test function in the span of the smooth cores. -/
theorem exists_test_energy_eq {δ : ℝ} (hδ : 0 < δ) {f : Vec3 → Vec3 → ℝ} {u : HM1} {q : Hvarpi}
    (hu : (c0 continuous_unitMaxwellian u : Vec3 × Vec3 → ℝ) =ᵐ[phM] Function.uncurry f)
    (hq : (q : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => Real.sqrt δ * projOrthXV f p.1 p.2)
    {y : EnergyAmbient} (hy : y ∈ Submodule.span ℝ (Set.range (smoothEmbedX δ))) :
    ∃ φ : Vec3 → Vec3 → ℝ, IsTestFunction φ ∧ adjointEnergy δ (fun x v => φ x v - f x v) =
      ENNReal.ofReal (‖y - WithLp.toLp 2 (u, q)‖ ^ 2) := by
  obtain ⟨φ, hφ, h1⟩ := exists_test_of_span hy
  have h2 : ((WithLp.ofLp y).2 : Vec3 × Vec3 → ℝ) =ᵐ[phM]
      fun p => Real.sqrt δ * projOrthXV φ p.1 p.2 := by
    have h3 := sndX_coe y
    rw [sndX_span hy] at h3
    filter_upwards [h3, QL_coe_of niceW_M (U := φ) h1, coe_smul_ae continuous_unitMaxwellian
      unitMaxwellian_pos (Real.sqrt δ) (QL niceW_M (fstX y))] with p e1 e2 e3
    rw [← e1, e3, e2]
  exact ⟨φ, hφ, (energy_sub_eq hδ (u := (WithLp.ofLp y).1) h1 hu h2 hq).trans
    (congrArg ENNReal.ofReal (norm_sq_pair_sub y u q))⟩

end DataRepresentationAux

open DataRepresentationAux

/-- `C¹` functions of compact support are tests of the kinetic field. -/
theorem isKineticTest_of_isTestFunction {φ : Vec3 → Vec3 → ℝ} (hφ : IsTestFunction φ) :
    IsKineticTest φ := by
  obtain ⟨C, hC⟩ := exists_growth_of_test hφ
  exact ⟨0, C, by norm_num, hC⟩

/-- Tests of the kinetic field are measurable and have finite energy. -/
theorem finiteEnergy_of_isKineticTest {δ : ℝ} {f : Vec3 → Vec3 → ℝ} (hf : IsKineticTest f) :
    Measurable (Function.uncurry f) ∧ adjointEnergy δ f < ⊤ := by
  obtain ⟨b, C, hb, hg⟩ := hf
  obtain ⟨K, -, hK⟩ := MildEvolution.energy_le_of_growth (δ := δ) hb
  exact ⟨hg.continuous.measurable, (hK C f hg).1.trans_lt ENNReal.ofReal_lt_top⟩

/-- `C¹` functions of compact support are dense for the energy norm. -/
theorem exists_testFunction_energy_lt {δ : ℝ} (hδ : 0 < δ) {f : Vec3 → Vec3 → ℝ}
    (hm : Measurable (Function.uncurry f)) (hf : adjointEnergy δ f < ⊤) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ φ : Vec3 → Vec3 → ℝ, IsTestFunction φ ∧
      adjointEnergy δ (fun x v => φ x v - f x v) < ε := by
  obtain ⟨r, -, hr0, hrε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  have hr : 0 < r := ENNReal.ofReal_pos.mp hr0
  obtain ⟨u, q, hu, hq, hX⟩ := exists_energy_classes hδ hm hf
  obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.mp hX (Real.sqrt r) (Real.sqrt_pos.mpr hr)
  obtain ⟨φ, hφ, he⟩ := exists_test_energy_eq hδ hu hq hy
  refine ⟨φ, hφ, he.trans_lt (lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) hrε)⟩
  rw [dist_comm, dist_eq_norm] at hd
  exact (pow_le_pow_left₀ (norm_nonneg _) hd.le 2).trans_eq (Real.sq_sqrt hr.le)

end HardSphereFluctuations.Lemma62.FunctionSolutions
