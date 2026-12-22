-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.DiagramBound.Main
public import HardSphereFluctuations.Proofs.Kinetic.Ensemble
public import HardSphereFluctuations.Proofs.Kinetic.MarksAssembly.Tail

@[expose] public section

/-!
# Lemma 2.2 from the marked expansion and the estimate of the diagrams

The records are cut at speeds `V_j ≤ C₀ / ε = C₀ √μ`. Above the cut the factorial measures are exponentially small. Below
the cut the weight `W_d` is at most `(1 + C₀ / ε)^{r d}`, and the marked expansion applies to `W_d` divided by this number.
-/

namespace HardSphereFluctuations.Proofs.Kinetic

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

variable {β T : ℝ} {f₀ : Vec3 → Vec3 → ℝ} {f : ℝ → Vec3 → Vec3 → ℝ}

/-- The records with speeds at most `V₀` and marks in `[0, 1]`. -/
def goodRecords (V₀ : ℝ) (r : ℕ) : Set (Fin r → ℝ × ℝ) := {y | ∀ j, (y j).1 ∈ Icc 0 V₀ ∧ (y j).2 ∈ Icc (0 : ℝ) 1}

theorem measurableSet_goodRecords (V₀ : ℝ) (r : ℕ) : MeasurableSet (goodRecords V₀ r) := by
  have h : goodRecords V₀ r = ⋂ j, {y | (y j).1 ∈ Icc 0 V₀ ∧ (y j).2 ∈ Icc (0 : ℝ) 1} := by
    ext y; simp [goodRecords]
  rw [h]
  exact MeasurableSet.iInter fun j =>
    ((measurable_fst.comp (measurable_pi_apply j)) measurableSet_Icc).inter
      ((measurable_snd.comp (measurable_pi_apply j)) measurableSet_Icc)

/-- A weight that bounds `W_d` and `B_1 W_d` for all values of the records. -/
noncomputable def tailWeight (d : ℝ) {r : ℕ} (y : Fin r → ℝ × ℝ) : ℝ≥0∞ :=
  ∏ j, ENNReal.ofReal ((1 + |(y j).2|) * (1 + |(y j).1|) ^ d)

/-! ### The records above the cut -/

namespace MarksAssemblyAux

/-- A polynomial in the speed is at most a constant times `e^{κ V²}`. -/
theorem exists_speed_le_exp {κ : ℝ} (hκ : 0 < κ) (d : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ V : ℝ, 0 ≤ V → 2 * (1 + V) ^ d ≤ K * Real.exp (κ * V ^ 2) := by
  set n : ℕ := ⌈d⌉₊ with hn
  refine ⟨2 * n.factorial * Real.exp (1 + 1 / (4 * κ)), by positivity, fun V hV => ?_⟩
  have h1 : (1 + V) ^ d ≤ (1 + V) ^ n := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil d)
  have h2 : (1 + V) ^ n ≤ n.factorial * Real.exp (1 + V) := by
    have := Real.pow_div_factorial_le_exp (1 + V) (by positivity) n
    rw [div_le_iff₀ (by positivity)] at this
    exact this.trans (mul_comm _ _).le
  have h3 : V ≤ 1 / (4 * κ) + κ * V ^ 2 := by
    have h4 : 1 / (4 * κ) + κ * V ^ 2 - V = κ * (V - 1 / (2 * κ)) ^ 2 := by field_simp; ring
    have h5 : 0 ≤ κ * (V - 1 / (2 * κ)) ^ 2 := by positivity
    linarith
  calc 2 * (1 + V) ^ d ≤ 2 * (n.factorial * Real.exp (1 + V)) := by linarith
    _ ≤ 2 * (n.factorial * Real.exp (1 + 1 / (4 * κ) + κ * V ^ 2)) := by
        have h4 : Real.exp (1 + V) ≤ Real.exp (1 + 1 / (4 * κ) + κ * V ^ 2) := Real.exp_le_exp.2 (by linarith)
        gcongr
    _ = _ := by rw [Real.exp_add]; ring

/-- `e^{-μ}` is smaller than any power of `ε`. -/
theorem exp_neg_activity_le (A : ℝ) {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) :
    Real.exp (-activity ε) ≤ (⌈A⌉₊.factorial : ℝ) * ε ^ A := by
  set n : ℕ := ⌈A⌉₊ with hn
  have hε0 := hε.1
  have h1 : (activity ε ^ n) / n.factorial ≤ Real.exp (activity ε) :=
    Real.pow_div_factorial_le_exp _ (EnsembleAux.activity_pos hε0).le n
  have hμn : 0 < activity ε ^ n := pow_pos (EnsembleAux.activity_pos hε0) n
  have h2 : (activity ε ^ n)⁻¹ ≤ ε ^ A := by
    have h3 : (activity ε ^ n)⁻¹ = ε ^ ((2 * n : ℕ) : ℝ) := by
      rw [activity, inv_pow, inv_inv, ← pow_mul, Real.rpow_natCast]
    rw [h3]
    refine Real.rpow_le_rpow_of_exponent_ge hε0 hε.2 ((Nat.le_ceil A).trans ?_)
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) n]
  calc Real.exp (-activity ε) = (Real.exp (activity ε))⁻¹ := Real.exp_neg _
    _ ≤ (activity ε ^ n / n.factorial)⁻¹ := inv_anti₀ (by positivity) h1
    _ = n.factorial * (activity ε ^ n)⁻¹ := by rw [inv_div, div_eq_mul_inv]
    _ ≤ _ := by gcongr

theorem prod_energyWeight_eq_top {X : Type*} {κ : ℝ} {r : ℕ} {y : Fin r → X × ℝ × ℝ} {i : Fin r}
    (hi : ¬(0 ≤ (y i).2.1 ∧ (y i).2.2 ∈ Icc (0 : ℝ) 1)) : ∏ j, energyWeight κ (y j) = ∞ := by
  have h1 : energyWeight κ (y i) = ∞ := by
    unfold energyWeight
    rw [ite_eq_right hi]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), h1,
    ENNReal.top_mul (Finset.prod_ne_zero_iff.2 fun j _ => energyWeight_ne_zero κ (y j))]

/-- Above the cut the weight is at most `K^r e^{-κ V₀²} ∏_j e^{2 κ V_j²}`. -/
theorem tailWeight_indicator_le {X : Type*} {κ d K V₀ : ℝ} (hκ : 0 < κ) (hK : 0 < K) (hV₀ : 0 ≤ V₀)
    (hKd : ∀ V : ℝ, 0 ≤ V → 2 * (1 + V) ^ d ≤ K * Real.exp (κ * V ^ 2)) {r : ℕ} (y : Fin r → X × ℝ × ℝ) :
    (goodRecords V₀ r)ᶜ.indicator (tailWeight d) (fun j => (y j).2) ≤
      ENNReal.ofReal (K ^ r * Real.exp (-(κ * V₀ ^ 2))) * ∏ j, energyWeight (2 * κ) (y j) := by
  by_cases hgood : (fun j => (y j).2) ∈ goodRecords V₀ r
  · rw [indicator_of_notMem (notMem_compl_iff.2 hgood)]
    exact zero_le
  rw [indicator_of_mem (mem_compl hgood)]
  have hc : 0 < K ^ r * Real.exp (-(κ * V₀ ^ 2)) := by positivity
  by_cases hA : ∀ j, 0 ≤ (y j).2.1 ∧ (y j).2.2 ∈ Icc (0 : ℝ) 1
  swap
  · obtain ⟨i, hi⟩ := not_forall.1 hA
    rw [prod_energyWeight_eq_top hi, ENNReal.mul_top (ENNReal.ofReal_pos.2 hc).ne']
    exact le_top
  obtain ⟨i, hi⟩ : ∃ i, V₀ < (y i).2.1 := by
    by_contra! hall
    exact hgood fun j => ⟨⟨(hA j).1, hall j⟩, (hA j).2⟩
  have hsum : V₀ ^ 2 ≤ ∑ j, (y j).2.1 ^ 2 :=
    (pow_le_pow_left₀ hV₀ hi.le 2).trans
      (Finset.single_le_sum (f := fun j => (y j).2.1 ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))
  have hterm : ∀ j, (1 + |(y j).2.2|) * (1 + |(y j).2.1|) ^ d ≤ K * Real.exp (κ * (y j).2.1 ^ 2) := fun j => by
    obtain ⟨h0, h1, h2⟩ := hA j
    rw [abs_of_nonneg h0, abs_of_nonneg h1]
    refine le_trans ?_ (hKd _ h0)
    gcongr
    linarith
  have hW : tailWeight d (fun j => (y j).2) ≤ ENNReal.ofReal (K ^ r * Real.exp (κ * ∑ j, (y j).2.1 ^ 2)) := by
    calc tailWeight d (fun j => (y j).2) ≤ ∏ j, ENNReal.ofReal (K * Real.exp (κ * (y j).2.1 ^ 2)) :=
          Finset.prod_le_prod fun j _ => ENNReal.ofReal_le_ofReal (hterm j)
      _ = _ := by
          rw [← ENNReal.ofReal_prod_of_nonneg fun j _ => by positivity, Finset.prod_mul_distrib, Finset.prod_const,
            Finset.card_univ, Fintype.card_fin, ← Real.exp_sum, ← Finset.mul_sum]
  have hE : ∏ j, energyWeight (2 * κ) (y j) = ENNReal.ofReal (Real.exp (2 * κ * ∑ j, (y j).2.1 ^ 2)) := by
    rw [Finset.mul_sum, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun j _ => (Real.exp_pos _).le]
    refine Finset.prod_congr rfl fun j _ => ?_
    unfold energyWeight
    rw [ite_eq_left (hA j)]
  rw [hE, ← ENNReal.ofReal_mul hc.le, mul_assoc, ← Real.exp_add]
  refine hW.trans (ENNReal.ofReal_le_ofReal ?_)
  gcongr
  nlinarith

/-- The cut of the speeds for all measurable records whose speeds are bounded by the energy. -/
theorem tail_le_of_isEnergyRecord (hf : IsRegularBoltzmannFlow β T f₀ f) (r : ℕ) (d A : ℝ) :
    ∃ C₀ C : ℝ, 0 < C₀ ∧ 0 ≤ C ∧ ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ (m : ℕ) (ρ : RecordRule ((Fin m → Phase) × ℝ × ℝ)),
      (∀ (N : ℕ) (i : Fin N), AEMeasurable (fun z => ρ N z i) (ensemblePart ε f₀ N)) → IsEnergyRecord ρ →
      ∫⁻ y, (goodRecords (C₀ / ε) r)ᶜ.indicator (tailWeight d) (forgetPoints y)
          ∂(factorialCumulant (factorialMeasure ε f₀ ρ) r).totalVariation ≤ ENNReal.ofReal (C * ε ^ A) := by
  obtain ⟨κ, Λ, K, hκ, hΛ, hK, hexp⟩ := cumulant_energyWeight_le hf r
  have hκ2 : 0 < κ / 2 := by positivity
  obtain ⟨K₁, hK₁, hKd⟩ := exists_speed_le_exp hκ2 d
  set C₀ : ℝ := √((Λ + 1) / (κ / 2)) with hC₀
  have hC₀sq : κ / 2 * C₀ ^ 2 = Λ + 1 := by
    rw [hC₀, Real.sq_sqrt (by positivity)]
    field_simp
  have hC₀pos : 0 < C₀ := Real.sqrt_pos.2 (by positivity)
  refine ⟨C₀, K₁ ^ r * K * ⌈A⌉₊.factorial, hC₀pos, by positivity, fun ε hε m ρ hρ hρe => ?_⟩
  have hε0 := hε.1
  have hcut : κ / 2 * (C₀ / ε) ^ 2 = (Λ + 1) * activity ε := by
    rw [div_pow, activity, ← hC₀sq]
    ring
  calc ∫⁻ y, (goodRecords (C₀ / ε) r)ᶜ.indicator (tailWeight d) (forgetPoints y)
        ∂(factorialCumulant (factorialMeasure ε f₀ ρ) r).totalVariation
      ≤ ∫⁻ y, ENNReal.ofReal (K₁ ^ r * Real.exp (-(κ / 2 * (C₀ / ε) ^ 2))) *
          ∏ j, energyWeight (2 * (κ / 2)) (y j) ∂(factorialCumulant (factorialMeasure ε f₀ ρ) r).totalVariation :=
        lintegral_mono fun y => tailWeight_indicator_le hκ2 hK₁ (by positivity) hKd y
    _ ≤ ENNReal.ofReal (K₁ ^ r * Real.exp (-(κ / 2 * (C₀ / ε) ^ 2))) *
          ENNReal.ofReal (K * Real.exp (Λ * activity ε)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_div_cancel₀ κ two_ne_zero]
        exact mul_le_mul_right (hexp ε hε _ ρ hρ hρe) _
    _ = ENNReal.ofReal (K₁ ^ r * K * Real.exp (-activity ε)) := by
        rw [← ENNReal.ofReal_mul (by positivity), hcut]
        congr 1
        have h : Real.exp (-activity ε) = Real.exp (-((Λ + 1) * activity ε)) * Real.exp (Λ * activity ε) := by
          rw [← Real.exp_add]
          ring_nf
        rw [h]
        ring
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_assoc (K₁ ^ r * K)]
        exact mul_le_mul_of_nonneg_left (exp_neg_activity_le A hε) (by positivity)

/-- The records of Lemma 2.2 for a fair rule. -/
theorem isEnergyRecord_markedRecord {ε : ℝ} (hε : 0 < ε) {rule : CollisionRule} (hrule : IsFairRule rule) (u w : ℝ)
    {m : ℕ} (obs : Fin m → ℝ) : IsEnergyRecord (markedRecord ε T (sphereDynamics ε T rule) u w obs) := by
  intro N z i
  obtain ⟨-, h0, h1⟩ := speed_le_maxSpeed (T := T) hε hrule N z i
  refine ⟨h0, h1, ?_⟩
  change collisionMark ε (sphereDynamics ε T rule) u w N z i ∈ Icc (0 : ℝ) 1
  unfold collisionMark
  split_ifs <;> simp

theorem pastedRecord_aemeasurable (hPD : PastedFlowExists) (hT : 0 < T) {ε : ℝ} (hε : 0 < ε) {Γ L : ℕ} (hL : 0 < L)
    {u w : ℝ} (hu : 0 ≤ u) (huw : u ≤ w) (hw : w ≤ T) {m : ℕ} {obs : Fin m → ℝ} (hobs : ∀ k, obs k ∈ Icc 0 T)
    (N : ℕ) (i : Fin N) :
    AEMeasurable (fun z => markedRecord ε T (pastedDynamics ε T Γ L) u w obs N z i) (ensemblePart ε f₀ N) :=
  markedRecord_aemeasurable hε hT (pastedRule_fair ε (T / L) Γ L) N _
    (fun t ht => ((hPD ε T Γ L hε hT hL N).2 t ht).mono_ac
      ((EnsembleAux.ensemblePart_absolutelyContinuous ε f₀ N).trans Measure.absolutelyContinuous_restrict))
    hu huw hw obs hobs i

end MarksAssemblyAux

/-- The bound of the records above the cut, for intervals and observation times in `[0, T]`. -/
def SpeedTail (T : ℝ) (f₀ : Vec3 → Vec3 → ℝ) : Prop :=
  ∀ (r : ℕ) (d A : ℝ), 0 ≤ d →
    ∃ C₀ C : ℝ, 0 < C₀ ∧ 0 ≤ C ∧ ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ Γ L : ℕ, 0 < L → ∀ u w : ℝ, 0 ≤ u → u ≤ w → w ≤ T →
      ∀ (m : ℕ) (obs : Fin m → ℝ), (∀ k, obs k ∈ Icc 0 T) →
        ∫⁻ y, (goodRecords (C₀ / ε) r)ᶜ.indicator (tailWeight d) (forgetPoints y)
          ∂(markedCumulant ε T f₀ (pastedDynamics ε T Γ L) u w obs r).totalVariation ≤ ENNReal.ofReal (C * ε ^ A)

/-- **The cut of the speeds when the flow maps are measurable.** This uses `V_j² ≤ Y` and the exponential moment of `Y`.
The measurability is needed: the image of a measure under a map that is not almost everywhere measurable is a Dirac mass at
an unknown point. -/
theorem cumulant_tail_le_of_flow (hf : IsRegularBoltzmannFlow β T f₀ f) (hPD : PastedFlowExists) : SpeedTail T f₀ := by
  intro r d A _
  obtain ⟨C₀, C, hC₀, hC, h⟩ := MarksAssemblyAux.tail_le_of_isEnergyRecord hf r d A
  exact ⟨C₀, C, hC₀, hC, fun ε hε Γ L hL u w hu huw hw m obs hobs => h ε hε m _
    (MarksAssemblyAux.pastedRecord_aemeasurable hPD hf.time_pos hε.1 hL hu huw hw hobs)
    (MarksAssemblyAux.isEnergyRecord_markedRecord hε.1 (pastedRule_fair ε (T / L) Γ L) u w obs)⟩

/-! ### The sum over the diagrams as a function of the weight -/

theorem diagramSum_mono {L r K q D : ℕ} {ε τ R u w : ℝ} {g : Fin L → Phase → ℝ≥0∞} {H H' : (Fin r → ℝ × ℝ) → ℝ≥0∞}
    (h : ∀ y, H y ≤ H' y) : diagramSum L r K q D ε τ R u w g H ≤ diagramSum L r K q D ε τ R u w g H' := by
  unfold diagramSum Diagram.integral
  gcongr
  exact h _

theorem diagramSum_const_mul {L r K q D : ℕ} {ε τ R u w : ℝ} {g : Fin L → Phase → ℝ≥0∞} {H : (Fin r → ℝ × ℝ) → ℝ≥0∞}
    {N : ℝ≥0∞} (hN : N ≠ ∞) :
    diagramSum L r K q D ε τ R u w g (fun y => N * H y) = N * diagramSum L r K q D ε τ R u w g H := by
  unfold diagramSum Diagram.integral
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun G => ?_
  simp only [mul_left_comm _ N]
  rw [lintegral_const_mul' _ _ hN]
  ring

/-- The marked expansion for a weight `Q` that is at most `N` on the good records. -/
theorem expansion_good_le {m L r K q D : ℕ} {ε τ R u w C η V₀ : ℝ} {g : Fin L → Phase → ℝ≥0∞}
    {ν : Measure (Fin r → (Fin m → Phase) × ℝ × ℝ)}
    (hexp : ∀ H : (Fin r → ℝ × ℝ) → ℝ≥0∞, Measurable H → (∀ y, H y ≤ 1) →
      ∫⁻ y, H (forgetPoints y) ∂ν ≤ ENNReal.ofReal C * diagramSum L r K q D ε τ R u w g H + ENNReal.ofReal η)
    {Q : (Fin r → ℝ × ℝ) → ℝ≥0∞} (hQ : Measurable Q) {N : ℝ≥0∞} (hN0 : N ≠ 0) (hN : N ≠ ∞)
    (hQN : ∀ y ∈ goodRecords V₀ r, Q y ≤ N) :
    ∫⁻ y, (goodRecords V₀ r).indicator Q (forgetPoints y) ∂ν ≤
      ENNReal.ofReal C * diagramSum L r K q D ε τ R u w g Q + N * ENNReal.ofReal η := by
  set H : (Fin r → ℝ × ℝ) → ℝ≥0∞ := fun y => N⁻¹ * (goodRecords V₀ r).indicator Q y with hH
  have hHm : Measurable H := (hQ.indicator (measurableSet_goodRecords V₀ r)).const_mul _
  have hH1 : ∀ y, H y ≤ 1 := fun y => by
    by_cases hy : y ∈ goodRecords V₀ r
    · simp only [hH, indicator_of_mem hy]
      calc N⁻¹ * Q y ≤ N⁻¹ * N := by gcongr; exact hQN y hy
        _ = 1 := ENNReal.inv_mul_cancel hN0 hN
    · simp [hH, indicator_of_notMem hy]
  have hNH : ∀ y, N * H y = (goodRecords V₀ r).indicator Q y := fun y => by
    rw [hH, ← mul_assoc, ENNReal.mul_inv_cancel hN0 hN, one_mul]
  calc ∫⁻ y, (goodRecords V₀ r).indicator Q (forgetPoints y) ∂ν = N * ∫⁻ y, H (forgetPoints y) ∂ν := by
        rw [← lintegral_const_mul' _ _ hN]
        exact lintegral_congr fun y => (hNH _).symm
    _ ≤ N * (ENNReal.ofReal C * diagramSum L r K q D ε τ R u w g H + ENNReal.ofReal η) := by
        gcongr; exact hexp H hHm hH1
    _ = ENNReal.ofReal C * diagramSum L r K q D ε τ R u w g (fun y => N * H y) + N * ENNReal.ofReal η := by
        rw [diagramSum_const_mul hN]; ring
    _ ≤ _ := by
        gcongr
        refine diagramSum_mono fun y => ?_
        rw [hNH]
        exact indicator_le_self _ _ y

/-! ### The weights -/

theorem measurable_rootWeight (d : ℝ) (r : ℕ) : Measurable (rootWeight d : (Fin r → ℝ × ℝ) → ℝ≥0∞) := by
  unfold rootWeight
  fun_prop

/-- On the good records `W_d` is at most `(1 + V₀)^{r d}`. -/
theorem rootWeight_le {d V₀ : ℝ} (hd : 0 ≤ d) (hV : 0 ≤ V₀) {r : ℕ} {y : Fin r → ℝ × ℝ} (hy : y ∈ goodRecords V₀ r) :
    rootWeight d y ≤ ENNReal.ofReal ((1 + V₀) ^ (r * d)) := by
  calc rootWeight d y ≤ ∏ _j : Fin r, ENNReal.ofReal ((1 + V₀) ^ d) := by
        refine Finset.prod_le_prod fun j _ => ENNReal.ofReal_le_ofReal ?_
        have h1 := (hy j).1.1
        have h2 := (hy j).1.2
        exact Real.rpow_le_rpow (by linarith) (by linarith) hd
    _ = ENNReal.ofReal ((1 + V₀) ^ (r * d)) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow (by positivity),
          mul_comm (r : ℝ) d, Real.rpow_mul (by linarith), Real.rpow_natCast]

/-- `W_d` as a product of numbers in `[0, ∞]` is at most `rootWeight` on the good records and `tailWeight` elsewhere. -/
theorem speedWeight_le {d V₀ : ℝ} (hd : 0 ≤ d) {r m : ℕ} (hr : 1 ≤ r) (y : Fin r → (Fin m → Phase) × ℝ × ℝ) :
    ENNReal.ofReal (speedWeight d y) ≤ (goodRecords V₀ r).indicator (rootWeight d) (forgetPoints y) +
        (goodRecords V₀ r)ᶜ.indicator (tailWeight d) (forgetPoints y) ∧
      ENNReal.ofReal ((y ⟨0, hr⟩).2.2 * speedWeight d y) ≤
        (goodRecords V₀ r).indicator (fun y => ENNReal.ofReal (y ⟨0, hr⟩).2 * rootWeight d y) (forgetPoints y) +
          (goodRecords V₀ r)ᶜ.indicator (tailWeight d) (forgetPoints y) := by
  by_cases hy : forgetPoints y ∈ goodRecords V₀ r
  · have h0 : ∀ j, 0 ≤ (1 + (y j).2.1) ^ d := fun j =>
      Real.rpow_nonneg (by have := (hy j).1.1; simp only [forgetPoints] at this; linarith) _
    have h1 : ENNReal.ofReal (speedWeight d y) = rootWeight d (forgetPoints y) := by
      rw [speedWeight, ENNReal.ofReal_prod_of_nonneg fun j _ => h0 j]; rfl
    have h2 : 0 ≤ (y ⟨0, hr⟩).2.2 := (hy ⟨0, hr⟩).2.1
    rw [indicator_of_mem hy, indicator_of_mem hy, indicator_of_notMem (notMem_compl_iff.2 hy), add_zero, add_zero,
      ENNReal.ofReal_mul h2, h1]
    exact ⟨le_rfl, le_rfl⟩
  · have hf : ∀ j, |(1 + (y j).2.1) ^ d| ≤ (1 + |(y j).2.1|) ^ d := fun j => by
      refine (Real.abs_rpow_le_abs_rpow _ _).trans (Real.rpow_le_rpow (abs_nonneg _) ?_ hd)
      exact (abs_add_le _ _).trans (by rw [abs_one])
    have hp : ∀ j, (1 : ℝ) * (1 + |(y j).2.1|) ^ d ≤ (1 + |(y j).2.2|) * (1 + |(y j).2.1|) ^ d := fun j => by
      gcongr; linarith [abs_nonneg (y j).2.2]
    have htail : tailWeight d (forgetPoints y) =
        ENNReal.ofReal (∏ j, (1 + |(y j).2.2|) * (1 + |(y j).2.1|) ^ d) := by
      rw [ENNReal.ofReal_prod_of_nonneg fun j _ => by positivity]; rfl
    rw [indicator_of_notMem hy, indicator_of_notMem hy, indicator_of_mem (mem_compl hy), zero_add, htail]
    constructor
    · refine ENNReal.ofReal_le_ofReal ((le_abs_self _).trans ?_)
      rw [speedWeight, Finset.abs_prod]
      exact Finset.prod_le_prod₀ (fun j _ => abs_nonneg _) fun j _ => (hf j).trans (by simpa using hp j)
    · refine ENNReal.ofReal_le_ofReal ((le_abs_self _).trans ?_)
      rw [speedWeight, abs_mul, Finset.abs_prod, Finset.prod_mul_distrib]
      refine mul_le_mul ?_ (Finset.prod_le_prod₀ (fun j _ => abs_nonneg _) fun j _ => hf j)
        (Finset.prod_nonneg fun j _ => abs_nonneg _) (Finset.prod_nonneg fun j _ => by positivity)
      calc |(y ⟨0, hr⟩).2.2| ≤ 1 + |(y ⟨0, hr⟩).2.2| := by linarith
        _ = ∏ j ∈ {(⟨0, hr⟩ : Fin r)}, (1 + |(y j).2.2|) := (Finset.prod_singleton _ _).symm
        _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ _) (fun j _ => by positivity)
          fun j _ _ => by linarith [abs_nonneg (y j).2.2]

/-- Lemma 2.2 from the marked expansion and the bound of the records above the cut. -/
theorem markBounds_of_speedTail (hf : IsRegularBoltzmannFlow β T f₀ f) (hexp : MarkedExpansion T f₀)
    (hspeed : SpeedTail T f₀) : ∀ᶠ Γ : ℕ in atTop, ∀ᶠ L : ℕ in atTop, MarkBounds T f₀ Γ L := by
  obtain ⟨b, B, hb, hexp⟩ := hexp
  filter_upwards [hexp] with Γ hΓ
  filter_upwards [hΓ, diagramSum_le (B := B) hf.time_pos hb, eventually_gt_atTop 0] with L hexp hdiag hL r hr hr4 d A hd hA m
  set P₀ : ℝ := 2 * ((r - 1 : ℕ) : ℝ) + A with hP₀
  obtain ⟨C₀, C₁, hC₀, hC₁, htail⟩ := hspeed r d P₀ hd
  obtain ⟨K, q, hexp⟩ := hexp r hr hr4 m (r * d + P₀)
  obtain ⟨D, hdiag⟩ := hdiag r hr K q d A hd hA
  obtain ⟨C₂, R, ε₂, hε₂, hexp⟩ := hexp D
  obtain ⟨C₃, ε₃, hε₃, hdiag⟩ := hdiag R
  set C₂' := max C₂ 0 with hC₂'
  set C₃' := max C₃ 0 with hC₃'
  have h2 : 0 ≤ C₂' := le_max_right _ _
  have h3 : 0 ≤ C₃' := le_max_right _ _
  refine ⟨C₂' * C₃' + (1 + C₀) ^ (r * d) * C₂' + C₁, min 1 (min ε₂ ε₃), by positivity,
    fun ε hε u w hu huw hw obs hobs => ?_⟩
  have hε0 : 0 < ε := hε.1
  have hε1 : ε ≤ 1 := hε.2.trans (min_le_left _ _)
  have hε2 : ε ∈ Ioc 0 ε₂ := ⟨hε0, hε.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hε3 : ε ∈ Ioc 0 ε₃ := ⟨hε0, hε.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨g, hg, hexp⟩ := hexp ε hε2
  have hexp := hexp u w hu huw hw obs hobs
  obtain ⟨hd1, hd2⟩ := hdiag ε hε3 g hg u w hu huw hw
  have htail := htail ε ⟨hε0, hε1⟩ Γ L hL u w hu huw hw m obs hobs
  set ν := (markedCumulant ε T f₀ (pastedDynamics ε T Γ L) u w obs r).totalVariation with hν
  set μr : ℝ := (activity ε ^ (r - 1))⁻¹ with hμr
  have hμ0 : 0 ≤ μr := by rw [hμr]; unfold activity; positivity
  -- the power of `ε` that the errors carry
  have hpow : ε ^ P₀ = μr * ε ^ A := by
    rw [hP₀, Real.rpow_add hε0, hμr, activity, inv_pow, inv_inv, ← pow_mul]
    congr 1
    rw [← Real.rpow_natCast]
    push_cast; ring_nf
  have hN : ENNReal.ofReal ((1 + C₀ / ε) ^ (r * d)) * ENNReal.ofReal (C₂ * ε ^ (r * d + P₀)) ≤
      ENNReal.ofReal ((1 + C₀) ^ (r * d) * C₂' * ε ^ P₀) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hrd : 0 ≤ r * d := by positivity
    have h1 : (1 + C₀ / ε) ^ (r * d) * ε ^ (r * d) ≤ (1 + C₀) ^ (r * d) := by
      rw [← Real.mul_rpow (by positivity) hε0.le]
      refine Real.rpow_le_rpow (by positivity) ?_ hrd
      rw [add_mul, div_mul_cancel₀ _ hε0.ne']
      linarith
    calc (1 + C₀ / ε) ^ (r * d) * (C₂ * ε ^ (r * d + P₀)) ≤ (1 + C₀ / ε) ^ (r * d) * (C₂' * ε ^ (r * d + P₀)) := by
          gcongr; exact le_max_left _ _
      _ = (1 + C₀ / ε) ^ (r * d) * ε ^ (r * d) * (C₂' * ε ^ P₀) := by rw [Real.rpow_add hε0]; ring
      _ ≤ (1 + C₀) ^ (r * d) * (C₂' * ε ^ P₀) := by gcongr
      _ = _ := by ring
  have hV : 0 ≤ C₀ / ε := by positivity
  have hN0 : ENNReal.ofReal ((1 + C₀ / ε) ^ (r * d)) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  have hεA : 0 ≤ ε ^ A := Real.rpow_nonneg hε0.le _
  have hεA1 : ε ^ A ≤ 1 := Real.rpow_le_one hε0.le hε1 hA.le
  have hbad : Measurable fun y : Fin r → (Fin m → Phase) × ℝ × ℝ =>
      (goodRecords (C₀ / ε) r)ᶜ.indicator (tailWeight d) (forgetPoints y) := by
    refine Measurable.comp (Measurable.indicator ?_ (measurableSet_goodRecords _ _).compl) ?_
    · unfold tailWeight; fun_prop
    · unfold forgetPoints; fun_prop
  -- both bounds have the same form
  have key : ∀ (Q : (Fin r → ℝ × ℝ) → ℝ≥0∞) (Q' : (Fin r → (Fin m → Phase) × ℝ × ℝ) → ℝ≥0∞) (X : ℝ), Measurable Q →
      (∀ y ∈ goodRecords (C₀ / ε) r, Q y ≤ ENNReal.ofReal ((1 + C₀ / ε) ^ (r * d))) →
      (∀ y, Q' y ≤ (goodRecords (C₀ / ε) r).indicator Q (forgetPoints y) +
        (goodRecords (C₀ / ε) r)ᶜ.indicator (tailWeight d) (forgetPoints y)) →
      diagramSum L r K q D ε (T / L) R u w g Q ≤ ENNReal.ofReal (C₃ * μr * X) → 0 ≤ X → ε ^ A ≤ X →
      ∫⁻ y, Q' y ∂ν ≤ ENNReal.ofReal ((C₂' * C₃' + (1 + C₀) ^ (r * d) * C₂' + C₁) * μr * X) := by
    intro Q Q' X hQm hQN hQ' hQd hX hAX
    calc ∫⁻ y, Q' y ∂ν ≤ ∫⁻ y, (goodRecords (C₀ / ε) r).indicator Q (forgetPoints y) +
          (goodRecords (C₀ / ε) r)ᶜ.indicator (tailWeight d) (forgetPoints y) ∂ν := lintegral_mono hQ'
      _ = _ := lintegral_add_right _ hbad
      _ ≤ (ENNReal.ofReal C₂ * diagramSum L r K q D ε (T / L) R u w g Q +
            ENNReal.ofReal ((1 + C₀ / ε) ^ (r * d)) * ENNReal.ofReal (C₂ * ε ^ (r * d + P₀))) +
          ENNReal.ofReal (C₁ * ε ^ P₀) :=
          add_le_add (expansion_good_le hexp hQm hN0 ENNReal.ofReal_ne_top hQN) htail
      _ ≤ (ENNReal.ofReal C₂' * ENNReal.ofReal (C₃' * μr * X) + ENNReal.ofReal ((1 + C₀) ^ (r * d) * C₂' * ε ^ P₀)) +
          ENNReal.ofReal (C₁ * ε ^ P₀) := by
          gcongr
          · exact le_max_left _ _
          · exact hQd.trans (ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_left _ _))
      _ = ENNReal.ofReal (C₂' * (C₃' * μr * X) + (1 + C₀) ^ (r * d) * C₂' * ε ^ P₀ + C₁ * ε ^ P₀) := by
          rw [← ENNReal.ofReal_mul h2, ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hpow]
          have hle : μr * ε ^ A ≤ μr * X := by gcongr
          calc _ = C₂' * C₃' * (μr * X) + ((1 + C₀) ^ (r * d) * C₂' + C₁) * (μr * ε ^ A) := by ring
            _ ≤ C₂' * C₃' * (μr * X) + ((1 + C₀) ^ (r * d) * C₂' + C₁) * (μr * X) := by gcongr
            _ = _ := by ring
  refine ⟨?_, ?_⟩
  · have h := key (rootWeight d) (fun y => ENNReal.ofReal (speedWeight d y)) 1 (measurable_rootWeight d r)
      (fun y hy => rootWeight_le hd hV hy) (fun y => (speedWeight_le hd hr y).1) (by rw [mul_one]; exact hd1)
      zero_le_one hεA1
    rwa [mul_one] at h
  · refine key (fun y => ENNReal.ofReal (y ⟨0, hr⟩).2 * rootWeight d y)
      (fun y => ENNReal.ofReal ((y ⟨0, hr⟩).2.2 * speedWeight d y)) (w - u + ε ^ A) ?_ (fun y hy => ?_)
      (fun y => (speedWeight_le hd hr y).2) hd2 (by linarith) (by linarith)
    · exact (ENNReal.measurable_ofReal.comp (measurable_snd.comp (measurable_pi_apply _))).mul
        (measurable_rootWeight d r)
    · calc _ ≤ 1 * ENNReal.ofReal ((1 + C₀ / ε) ^ (r * d)) := by
            gcongr
            · exact ENNReal.ofReal_le_one.2 (hy _).2.2
            · exact rootWeight_le hd hV hy
        _ = _ := one_mul _

/-- **Lemma 2.2 from the marked expansion**, for measurable flow maps. -/
theorem markBounds_of_markedExpansion_of_flow (hf : IsRegularBoltzmannFlow β T f₀ f) (hPD : PastedFlowExists)
    (hexp : MarkedExpansion T f₀) : ∀ᶠ Γ : ℕ in atTop, ∀ᶠ L : ℕ in atTop, MarkBounds T f₀ Γ L :=
  markBounds_of_speedTail hf hexp (cumulant_tail_le_of_flow hf hPD)

end HardSphereFluctuations.Proofs.Kinetic
