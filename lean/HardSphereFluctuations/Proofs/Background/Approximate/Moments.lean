-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Background.Approximate.Decay
import HardSphereFluctuations.Proofs.OperatorAndBackground
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Moments of the Maxwellian and of the correctors

The moments of `M` against products of the modes `v₁, v₂, v₃, e`, and the moments of `√M χA`, `√M χJ`
against `1, v, v ⊗ v, v e`.
-/

namespace HardSphereFluctuations.Proofs.Background.ApproximateAux

open scoped BigOperators
open MeasureTheory Set Filter

/-! ### The integral over `ℝ³` and the iterated integral -/

noncomputable def splitVec : Vec3 ≃ᵐ ℝ × (ℝ × ℝ) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
    ((MeasurableEquiv.refl ℝ).prodCongr
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).trans
        ((MeasurableEquiv.refl ℝ).prodCongr
          (MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)))))

lemma splitVec_mp : MeasurePreserving splitVec (volume : Measure Vec3)
    ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) := by
  unfold splitVec
  refine MeasurePreserving.trans (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0) ?_
  refine MeasurePreserving.prod (MeasurePreserving.id _) ?_
  refine MeasurePreserving.trans (volume_preserving_piFinSuccAbove (fun _ : Fin 2 => ℝ) 0) ?_
  refine MeasurePreserving.prod (MeasurePreserving.id _) ?_
  exact measurePreserving_piUnique (fun _ : Fin 1 => (volume : Measure ℝ))

lemma splitVec_symm_apply (a b c : ℝ) : splitVec.symm (a, (b, c)) = ![a, b, c] := by
  funext i; fin_cases i <;> rfl

lemma gaussianExpect_eq_integral {F : Vec3 → ℝ}
    (hInt : Integrable (fun v : Vec3 => F v * unitMaxwellian v) volume) :
    gaussianExpect3D F = ∫ v : Vec3, F v * unitMaxwellian v := by
  have hmp := splitVec_mp.symm
  have hIntP : Integrable (fun q : ℝ × (ℝ × ℝ) =>
      F (splitVec.symm q) * unitMaxwellian (splitVec.symm q))
      (volume.prod (volume.prod volume)) :=
    (hmp.integrable_comp_emb splitVec.symm.measurableEmbedding).mpr hInt
  rw [← hmp.integral_comp' (g := fun v : Vec3 => F v * unitMaxwellian v),
    integral_prod _ hIntP]
  unfold gaussianExpect3D
  refine integral_congr_ae ?_
  filter_upwards [hIntP.prod_right_ae] with x hx
  rw [integral_prod _ hx]
  refine integral_congr_ae (ae_of_all _ fun y => integral_congr_ae (ae_of_all _ fun z => ?_))
  simp [splitVec_symm_apply]

/-! ### Moments of `M` -/

lemma sqrtM_mul_self (v : Vec3) :
    Real.sqrt (unitMaxwellian v) * Real.sqrt (unitMaxwellian v) = unitMaxwellian v :=
  Real.mul_self_sqrt (by unfold unitMaxwellian; positivity)

lemma rapidDecay_maxwellian_mul {p : Vec3 → ℝ} (hp : PolyGrowth p) :
    RapidDecay (fun v => unitMaxwellian v * p v) := by
  obtain ⟨C, hC⟩ := rapidDecay_sqrtM.bounded
  have hg : PolyGrowth (fun v => Real.sqrt (unitMaxwellian v)) :=
    ⟨rapidDecay_sqrtM.continuous, C, 0, fun v => by simpa using hC v⟩
  have h := (rapidDecay_sqrtM.mul_poly hg).mul_poly hp
  have e : (fun v => unitMaxwellian v * p v) = fun v =>
      p v * (Real.sqrt (unitMaxwellian v) * Real.sqrt (unitMaxwellian v)) :=
    funext fun v => by rw [sqrtM_mul_self, mul_comm]
  rw [e]; exact h

lemma mom_eq {p : Vec3 → ℝ} (hp : PolyGrowth p) :
    ∫ v : Vec3, unitMaxwellian v * p v = gaussianExpect3D p := by
  have h := (rapidDecay_maxwellian_mul hp).integrable
  simp only [mul_comm (unitMaxwellian _)] at h ⊢
  exact (gaussianExpect_eq_integral h).symm

lemma maxwellian_neg (v : Vec3) : unitMaxwellian (-v) = unitMaxwellian v := by
  simp [unitMaxwellian, normSq3, dot3]

lemma energyMode_neg (v : Vec3) : energyMode (-v) = energyMode v := by
  simp [energyMode, normSq3, dot3]

/-- Odd moments vanish. -/
lemma mom_odd {p : Vec3 → ℝ} (hp : ∀ v, p (-v) = -p v) : ∫ v : Vec3, unitMaxwellian v * p v = 0 := by
  have h := integral_neg_eq_self (fun v : Vec3 => unitMaxwellian v * p v) volume
  simp only [maxwellian_neg, hp, mul_neg, integral_neg] at h
  linarith

lemma polyGrowth_vv (i j : Fin 3) : PolyGrowth (fun v => v i * v j) :=
  (polyGrowth_coord i).mul (polyGrowth_coord j)

lemma mom_energy : ∫ v : Vec3, unitMaxwellian v * energyMode v = -1 := by
  rw [mom_eq polyGrowth_energyMode]; exact gaussian_moments_exact_proof.2.1

lemma mom_energy_sq : ∫ v : Vec3, unitMaxwellian v * (energyMode v * energyMode v) = thermalHeatCapacity := by
  rw [mom_eq (polyGrowth_energyMode.mul polyGrowth_energyMode), ← gaussian_moments_exact_proof.2.2.1]
  simp only [sq]

lemma mom_vv_energy (i j : Fin 3) : ∫ v : Vec3, unitMaxwellian v * (v i * v j * energyMode v) = 0 := by
  rw [mom_eq ((polyGrowth_vv i j).mul polyGrowth_energyMode)]
  exact gaussian_moments_exact_proof.2.2.2.1 i j

lemma mom_vv_energy_sq (i j : Fin 3) :
    ∫ v : Vec3, unitMaxwellian v * (v i * v j * (energyMode v * energyMode v)) =
      thermalHeatCapacity * kroneckerDelta i j := by
  rw [mom_eq ((polyGrowth_vv i j).mul (polyGrowth_energyMode.mul polyGrowth_energyMode)),
    ← gaussian_moments_exact_proof.2.2.2.2.1 i j]
  simp only [sq]

/-- `⟨v_i v_j v_k v_l⟩ = δ_ij δ_kl + δ_ik δ_jl + δ_il δ_jk`. -/
lemma mom_vvvv (i j k l : Fin 3) :
    ∫ v : Vec3, unitMaxwellian v * (v i * v j * (v k * v l)) =
      kroneckerDelta i j * kroneckerDelta k l + kroneckerDelta i k * kroneckerDelta j l +
        kroneckerDelta i l * kroneckerDelta j k := by
  have hI : ∀ a b : Fin 3, Integrable (fun v : Vec3 => unitMaxwellian v * (v i * v j * (v a * v b))) :=
    fun a b => (rapidDecay_maxwellian_mul ((polyGrowth_vv i j).mul (polyGrowth_vv a b))).integrable
  have hsq : ∀ s : ℝ, ∫ v : Vec3, unitMaxwellian v * (v i * v j * ((v k + s * v l) * (v k + s * v l))) =
      normSq3 (Pi.single k 1 + s • Pi.single l 1) * kroneckerDelta i j +
        2 * (Pi.single k 1 + s • Pi.single l 1 : Vec3) i * (Pi.single k 1 + s • Pi.single l 1 : Vec3) j := by
    intro s
    rw [← gaussian_moments_exact_proof.2.2.2.2.2 (Pi.single k 1 + s • Pi.single l 1) i j, ← mom_eq]
    · refine integral_congr_ae (ae_of_all _ fun v => ?_)
      have e : dot3 (Pi.single k 1 + s • Pi.single l 1) v = v k + s * v l := by
        simp [dot3, add_mul, Finset.sum_add_distrib, Pi.single_apply]
      simp only [e, sq]
    · have hd : PolyGrowth (fun v => dot3 (Pi.single k 1 + s • Pi.single l 1) v) := by
        refine ⟨by unfold dot3; fun_prop, 1 + |s|, 1, fun v => ?_⟩
        have e : dot3 (Pi.single k 1 + s • Pi.single l 1) v = v k + s * v l := by
          simp [dot3, add_mul, Finset.sum_add_distrib, Pi.single_apply]
        rw [e, pow_one]
        have h1 := abs_coord_le_weightM v k
        have h2 := mul_le_mul_of_nonneg_left (abs_coord_le_weightM v l) (abs_nonneg s)
        calc |v k + s * v l| ≤ |v k| + |s * v l| := abs_add_le _ _
          _ ≤ (1 + |s|) * weightM v := by rw [abs_mul]; linarith
      simpa only [sq] using (polyGrowth_vv i j).mul (hd.mul hd)
  have hlin : ∀ s : ℝ, ∫ v : Vec3, unitMaxwellian v * (v i * v j * ((v k + s * v l) * (v k + s * v l))) =
      (∫ v : Vec3, unitMaxwellian v * (v i * v j * (v k * v k))) +
        (2 * s) * (∫ v : Vec3, unitMaxwellian v * (v i * v j * (v k * v l))) +
          s ^ 2 * ∫ v : Vec3, unitMaxwellian v * (v i * v j * (v l * v l)) := by
    intro s
    have i1 : Integrable (fun v : Vec3 => unitMaxwellian v * (v i * v j * (v k * v k)) +
        (2 * s) * (unitMaxwellian v * (v i * v j * (v k * v l)))) := (hI k k).add ((hI k l).const_mul _)
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hI k k) ((hI k l).const_mul _),
      ← integral_add i1 ((hI l l).const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    ring
  have h1 := (hlin 1).symm.trans (hsq 1)
  have h2 := (hlin (-1)).symm.trans (hsq (-1))
  have h3 : 4 * (∫ v : Vec3, unitMaxwellian v * (v i * v j * (v k * v l))) =
      4 * (kroneckerDelta i j * kroneckerDelta k l + kroneckerDelta i k * kroneckerDelta j l +
        kroneckerDelta i l * kroneckerDelta j k) := by
    have h4 : normSq3 (Pi.single k 1 + (1 : ℝ) • Pi.single l 1) -
        normSq3 (Pi.single k 1 + (-1 : ℝ) • Pi.single l 1) = 4 * kroneckerDelta k l := by
      fin_cases k <;> fin_cases l <;>
        norm_num [normSq3, dot3, kroneckerDelta, Fin.sum_univ_three, Pi.single_apply]
    have h5 : ∀ a b : Fin 3, (Pi.single a 1 : Vec3) b = kroneckerDelta b a := fun a b => by
      simp [Pi.single_apply, kroneckerDelta]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h5] at h1 h2
    linear_combination h1 - h2 + kroneckerDelta i j * h4
  linarith

lemma normSq3_eq_energy (v : Vec3) : normSq3 v = 2 * energyMode v + 5 := by unfold energyMode; ring

lemma mom_vv (i j : Fin 3) : ∫ v : Vec3, unitMaxwellian v * (v i * v j) = kroneckerDelta i j := by
  have hI : ∀ a : Fin 3, Integrable (fun v : Vec3 => unitMaxwellian v * (v i * v j * (v a * v a))) :=
    fun a => (rapidDecay_maxwellian_mul ((polyGrowth_vv i j).mul (polyGrowth_vv a a))).integrable
  have hE : Integrable (fun v : Vec3 => unitMaxwellian v * (v i * v j * energyMode v)) :=
    (rapidDecay_maxwellian_mul ((polyGrowth_vv i j).mul polyGrowth_energyMode)).integrable
  have h1 : ∀ v : Vec3, unitMaxwellian v * (v i * v j) =
      (1 / 5 : ℝ) * ∑ a : Fin 3, unitMaxwellian v * (v i * v j * (v a * v a)) -
        (2 / 5 : ℝ) * (unitMaxwellian v * (v i * v j * energyMode v)) := fun v => by
    have h := normSq3_eq_energy v
    simp only [normSq3, dot3, Fin.sum_univ_three] at h ⊢
    linear_combination (-(1 / 5 : ℝ) * unitMaxwellian v * (v i * v j)) * h
  simp only [h1]
  rw [integral_sub ((integrable_finsetSum _ fun a _ => hI a).const_mul _) (hE.const_mul _),
    integral_const_mul, integral_const_mul, integral_finsetSum _ fun a _ => hI a, mom_vv_energy]
  simp only [mom_vvvv]
  fin_cases i <;> fin_cases j <;> norm_num [kroneckerDelta, Fin.sum_univ_three]

/-! ### The modes `v₁, v₂, v₃, e` -/

/-- The modes of the amplitude: `v_i` for `some i` and `e` for `none`. -/
noncomputable def mode (α : Option (Fin 3)) (v : Vec3) : ℝ :=
  match α with
  | none => energyMode v
  | some i => v i

lemma polyGrowth_mode (α : Option (Fin 3)) : PolyGrowth (mode α) := by
  cases α with
  | none => exact polyGrowth_energyMode
  | some i => exact polyGrowth_coord i

lemma polyGrowth_mode_mul (α β : Option (Fin 3)) : PolyGrowth (fun v => mode α v * mode β v) :=
  (polyGrowth_mode α).mul (polyGrowth_mode β)

/-- `⟨v_j v_k ψ_α ψ_β⟩`. -/
noncomputable def momTwo (j k : Fin 3) (α β : Option (Fin 3)) : ℝ :=
  match α, β with
  | some a, some b => kroneckerDelta j k * kroneckerDelta a b + kroneckerDelta j a * kroneckerDelta k b +
      kroneckerDelta j b * kroneckerDelta k a
  | some _, none => 0
  | none, some _ => 0
  | none, none => thermalHeatCapacity * kroneckerDelta j k

/-- `⟨e v_k ψ_α ψ_β⟩`. -/
noncomputable def momHeat (k : Fin 3) (α β : Option (Fin 3)) : ℝ :=
  match α, β with
  | some _, some _ => 0
  | some a, none => thermalHeatCapacity * kroneckerDelta k a
  | none, some b => thermalHeatCapacity * kroneckerDelta k b
  | none, none => 0

lemma mom_mode_one (k : Fin 3) (α β : Option (Fin 3)) :
    ∫ v : Vec3, unitMaxwellian v * (v k * (mode α v * mode β v)) = 0 := by
  rcases α with _ | a <;> rcases β with _ | b <;> simp only [mode]
  · exact mom_odd fun v => by rw [energyMode_neg, Pi.neg_apply]; ring
  · refine Eq.trans (integral_congr_ae (ae_of_all _ fun v => ?_)) (mom_vv_energy k b)
    ring
  · refine Eq.trans (integral_congr_ae (ae_of_all _ fun v => ?_)) (mom_vv_energy k a)
    ring
  · exact mom_odd fun v => by simp only [Pi.neg_apply]; ring

lemma mom_mode_two (j k : Fin 3) (α β : Option (Fin 3)) :
    ∫ v : Vec3, unitMaxwellian v * (v j * v k * (mode α v * mode β v)) = momTwo j k α β := by
  rcases α with _ | a <;> rcases β with _ | b <;> simp only [mode, momTwo]
  · exact mom_vv_energy_sq j k
  · exact mom_odd fun v => by rw [energyMode_neg]; simp only [Pi.neg_apply]; ring
  · exact mom_odd fun v => by rw [energyMode_neg]; simp only [Pi.neg_apply]; ring
  · exact mom_vvvv j k a b

lemma mom_mode_heat (k : Fin 3) (α β : Option (Fin 3)) :
    ∫ v : Vec3, unitMaxwellian v * (energyMode v * v k * (mode α v * mode β v)) = momHeat k α β := by
  rcases α with _ | a <;> rcases β with _ | b <;> simp only [mode, momHeat]
  · exact mom_odd fun v => by rw [energyMode_neg]; simp only [Pi.neg_apply]; ring
  · refine Eq.trans (integral_congr_ae (ae_of_all _ fun v => ?_)) (mom_vv_energy_sq k b)
    ring
  · refine Eq.trans (integral_congr_ae (ae_of_all _ fun v => ?_)) (mom_vv_energy_sq k a)
    ring
  · exact mom_odd fun v => by rw [energyMode_neg]; simp only [Pi.neg_apply]; ring

/-! ### Moments of the correctors -/

section Correctors

variable {ν D : ℝ} {χA : Fin 3 → Fin 3 → Vec3 → ℝ} {χJ : Fin 3 → Vec3 → ℝ}

lemma rapidDecay_A (hχ : IsFluxCorrector ν D χA χJ) (i j : Fin 3) : RapidDecay (χA i j) :=
  ⟨hχ.continuous_A i j, fun n => (hχ.weight_A n).imp fun _ h v => h i j v⟩

lemma rapidDecay_J (hχ : IsFluxCorrector ν D χA χJ) (i : Fin 3) : RapidDecay (χJ i) :=
  ⟨hχ.continuous_J i, fun n => (hχ.weight_J n).imp fun _ h v => h i v⟩

lemma rapidDecay_test {g χ : Vec3 → ℝ} (hg : PolyGrowth g) (hχ : RapidDecay χ) :
    RapidDecay (fun v => Real.sqrt (unitMaxwellian v) * g v * χ v) := by
  obtain ⟨C, hC⟩ := rapidDecay_sqrtM.bounded
  exact hχ.mul_poly (PolyGrowth.mul ⟨rapidDecay_sqrtM.continuous, C, 0, fun v => by simpa using hC v⟩ hg)

/-- A function orthogonal to the five invariants has vanishing moments against `1`, `v_k` and `e`. -/
lemma test_invariants {χ : Vec3 → ℝ} (hχ : RapidDecay χ)
    (h : ∀ n : Fin 5, ∫ v : Vec3, invMode n v * χ v = 0) :
    (∫ v : Vec3, Real.sqrt (unitMaxwellian v) * χ v = 0) ∧
      (∀ k : Fin 3, ∫ v : Vec3, Real.sqrt (unitMaxwellian v) * v k * χ v = 0) ∧
      ∫ v : Vec3, Real.sqrt (unitMaxwellian v) * energyMode v * χ v = 0 := by
  have h0 : ∫ v : Vec3, Real.sqrt (unitMaxwellian v) * χ v = 0 := by
    simpa [invMode, invBasis] using h 0
  refine ⟨h0, fun k => ?_, ?_⟩
  · fin_cases k
    · exact h 1
    · exact h 2
    · exact h 3
  · have i0 : Integrable (fun v : Vec3 => Real.sqrt (unitMaxwellian v) * χ v) := by
      simpa using (rapidDecay_test (polyGrowth_const 1) hχ).integrable
    have i1 := (rapidDecay_test polyGrowth_energyMode hχ).integrable
    have h4 := h 4
    have e : ∀ v, invMode 4 v * χ v = Real.sqrt (2 / 3) *
        (Real.sqrt (unitMaxwellian v) * energyMode v * χ v + Real.sqrt (unitMaxwellian v) * χ v) := fun v => by
      change Real.sqrt (unitMaxwellian v) * (Real.sqrt (2 / 3 : ℝ) * (energyMode v + 1)) * χ v = _
      ring
    simp only [e] at h4
    rw [integral_const_mul, integral_add i1 i0, h0, add_zero] at h4
    exact (mul_eq_zero.mp h4).resolve_left (Real.sqrt_pos.mpr (by norm_num)).ne'

/-- The moment against `v_j v_k` is the moment against `A_jk` for a function orthogonal to the invariants. -/
lemma test_vv {χ : Vec3 → ℝ} (hχ : RapidDecay χ) (h : ∀ n : Fin 5, ∫ v : Vec3, invMode n v * χ v = 0)
    (hs : ∀ j k, PolyGrowth (fun v => tracelessStress v j k)) (j k : Fin 3) :
    ∫ v : Vec3, Real.sqrt (unitMaxwellian v) * (v j * v k) * χ v =
      ∫ v : Vec3, Real.sqrt (unitMaxwellian v) * tracelessStress v j k * χ v := by
  obtain ⟨h0, _, he⟩ := test_invariants hχ h
  have i0 : Integrable (fun v : Vec3 => Real.sqrt (unitMaxwellian v) * χ v) := by
    simpa using (rapidDecay_test (polyGrowth_const 1) hχ).integrable
  have i1 := (rapidDecay_test polyGrowth_energyMode hχ).integrable
  have i2 := (rapidDecay_test (hs j k) hχ).integrable
  have e : ∀ v : Vec3, Real.sqrt (unitMaxwellian v) * (v j * v k) * χ v =
      Real.sqrt (unitMaxwellian v) * tracelessStress v j k * χ v +
        (2 / 3 * kroneckerDelta j k * (Real.sqrt (unitMaxwellian v) * energyMode v * χ v) +
          5 / 3 * kroneckerDelta j k * (Real.sqrt (unitMaxwellian v) * χ v)) := fun v => by
    unfold tracelessStress; rw [normSq3_eq_energy]; ring
  have i3 : Integrable (fun v : Vec3 =>
      2 / 3 * kroneckerDelta j k * (Real.sqrt (unitMaxwellian v) * energyMode v * χ v) +
        5 / 3 * kroneckerDelta j k * (Real.sqrt (unitMaxwellian v) * χ v)) :=
    (i1.const_mul _).add (i0.const_mul _)
  simp only [e]
  rw [integral_add i2 i3, integral_add (i1.const_mul _) (i0.const_mul _),
    integral_const_mul, integral_const_mul, h0, he]
  ring

lemma polyGrowth_stress (j k : Fin 3) : PolyGrowth (fun v => tracelessStress v j k) := by
  refine ⟨?_, 2, 2, fun v => ?_⟩
  · unfold tracelessStress
    exact ((continuous_apply j).mul (continuous_apply k)).sub
      ((continuous_normSq3.div_const 3).mul continuous_const)
  · have h0 := normSq3_nonneg v
    have h1 : |v j * v k| ≤ weightM v ^ 2 := by
      rw [abs_mul, sq]
      exact mul_le_mul (abs_coord_le_weightM v j) (abs_coord_le_weightM v k) (abs_nonneg _) (weightM_pos v).le
    have h2 : |normSq3 v / 3 * kroneckerDelta j k| ≤ weightM v ^ 2 := by
      rw [weightM_sq, abs_mul, abs_of_nonneg (by positivity)]
      have h3 : |kroneckerDelta j k| ≤ 1 := by unfold kroneckerDelta; split_ifs <;> simp
      nlinarith [abs_nonneg (kroneckerDelta j k)]
    calc |tracelessStress v j k| ≤ |v j * v k| + |normSq3 v / 3 * kroneckerDelta j k| := abs_sub _ _
      _ ≤ 2 * weightM v ^ 2 := by linarith

lemma corrA_one (hχ : IsFluxCorrector ν D χA χJ) (k i j : Fin 3) :
    ∫ v : Vec3, Real.sqrt (unitMaxwellian v) * v k * χA i j v = 0 :=
  (test_invariants (rapidDecay_A hχ i j) (hχ.orth_A i j)).2.1 k

lemma corrJ_one (hχ : IsFluxCorrector ν D χA χJ) (k i : Fin 3) :
    ∫ v : Vec3, Real.sqrt (unitMaxwellian v) * v k * χJ i v = 0 :=
  (test_invariants (rapidDecay_J hχ i) (hχ.orth_J i)).2.1 k

lemma corrA_two (hχ : IsFluxCorrector ν D χA χJ) (j k a b : Fin 3) :
    ∫ v : Vec3, Real.sqrt (unitMaxwellian v) * (v j * v k) * χA a b v = ν * isotropicRank4 j k a b := by
  rw [test_vv (rapidDecay_A hχ a b) (hχ.orth_A a b) polyGrowth_stress, hχ.flux_AA]

lemma corrJ_two (hχ : IsFluxCorrector ν D χA χJ) (j k i : Fin 3) :
    ∫ v : Vec3, Real.sqrt (unitMaxwellian v) * (v j * v k) * χJ i v = 0 := by
  rw [test_vv (rapidDecay_J hχ i) (hχ.orth_J i) polyGrowth_stress, hχ.flux_AJ]

lemma corrA_heat (hχ : IsFluxCorrector ν D χA χJ) (k i j : Fin 3) :
    ∫ v : Vec3, Real.sqrt (unitMaxwellian v) * (energyMode v * v k) * χA i j v = 0 := by
  rw [← hχ.flux_JA i j k]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only [heatFluxMode, mul_comm (energyMode v)]

lemma corrJ_heat (hχ : IsFluxCorrector ν D χA χJ) (k i : Fin 3) :
    ∫ v : Vec3, Real.sqrt (unitMaxwellian v) * (energyMode v * v k) * χJ i v =
      thermalHeatCapacity * D * kroneckerDelta k i := by
  rw [← hχ.flux_JJ k i]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only [heatFluxMode, mul_comm (energyMode v)]

end Correctors

end HardSphereFluctuations.Proofs.Background.ApproximateAux
