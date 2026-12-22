-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Background.Setting
import HardSphereFluctuations.Lemma62.H2_Basic
import HardSphereFluctuations.Proofs.OperatorAndBackground
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Gaussian integrals of polynomials, and the fluxes `A`, `J` against the invariants
-/

namespace HardSphereFluctuations.Proofs.Background.FluxCorrectorsAux

open scoped BigOperators
open MeasureTheory Set HardSphereFluctuations.Lemma62.H2

/-! ### Iterated integrals -/

lemma exists_vec3_equiv :
    ∃ e : Vec3 ≃ᵐ ℝ × (ℝ × ℝ),
      MeasurePreserving e (volume : Measure Vec3)
        ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) ∧
      ∀ v₀ v₁ v₂ : ℝ, e.symm (v₀, (v₁, v₂)) = ![v₀, v₁, v₂] := by
  let e : Vec3 ≃ᵐ ℝ × (ℝ × ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
      ((MeasurableEquiv.refl ℝ).prodCongr
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).trans
          ((MeasurableEquiv.refl ℝ).prodCongr
            (MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)))))
  refine ⟨e, ?_, fun v₀ v₁ v₂ => by funext i; fin_cases i <;> rfl⟩
  refine MeasurePreserving.trans
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0) ?_
  refine MeasurePreserving.prod (MeasurePreserving.id _) ?_
  refine MeasurePreserving.trans
    (volume_preserving_piFinSuccAbove (fun _ : Fin 2 => ℝ) 0) ?_
  refine MeasurePreserving.prod (MeasurePreserving.id _) ?_
  exact measurePreserving_piUnique (fun _ : Fin 1 => (volume : Measure ℝ))

lemma integral_vec3_iterated {F : Vec3 → ℝ} (hF : Integrable F (volume : Measure Vec3)) :
    (∫ v : Vec3, F v) = ∫ v₀ : ℝ, ∫ v₁ : ℝ, ∫ v₂ : ℝ, F ![v₀, v₁, v₂] := by
  obtain ⟨e, hmp, hsymm⟩ := exists_vec3_equiv
  have hmp' := hmp.symm
  have h1 : (∫ v : Vec3, F v) =
      ∫ p : ℝ × (ℝ × ℝ), F (e.symm p)
        ∂((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) :=
    (hmp'.integral_comp' (g := F)).symm
  have hIntP : Integrable (fun p : ℝ × (ℝ × ℝ) => F (e.symm p))
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) :=
    (hmp'.integrable_comp_emb e.symm.measurableEmbedding).2 hF
  rw [h1, integral_prod _ hIntP]
  refine integral_congr_ae ?_
  filter_upwards [hIntP.prod_right_ae] with v₀ hv₀
  rw [integral_prod _ hv₀]
  refine integral_congr_ae (ae_of_all _ fun v₁ => integral_congr_ae (ae_of_all _ fun v₂ => ?_))
  dsimp only
  rw [hsymm]

lemma gaussianExpect3D_eq_integral {h : Vec3 → ℝ}
    (hh : Integrable (fun v => h v * unitMaxwellian v) (volume : Measure Vec3)) :
    gaussianExpect3D h = ∫ v : Vec3, h v * unitMaxwellian v :=
  (integral_vec3_iterated hh).symm

/-! ### Functions of polynomial growth -/

/-- `f` is continuous and at most a constant times a power of `1 + |v|²`. -/
structure IsTame (f : Vec3 → ℝ) : Prop where
  cont : Continuous f
  bound : ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧ ∀ v, |f v| ≤ C * (1 + normSq3 v) ^ n

lemma one_le_one_add (v : Vec3) : 1 ≤ 1 + normSq3 v := by linarith [normSq3_nn v]

namespace IsTame

variable {f g : Vec3 → ℝ}

lemma const (c : ℝ) : IsTame (fun _ => c) :=
  ⟨continuous_const, |c|, 0, abs_nonneg c, fun v => by simp⟩

lemma coord (i : Fin 3) : IsTame (fun v => v i) := by
  refine ⟨continuous_apply i, 1, 1, zero_le_one, fun v => ?_⟩
  have h := coord_sq_le v i
  rw [pow_one, one_mul]
  nlinarith [sq_abs (v i), sq_nonneg (|v i| - 1), normSq3_nn v]

lemma mul (hf : IsTame f) (hg : IsTame g) : IsTame (fun v => f v * g v) := by
  obtain ⟨C₁, n₁, h₁, hf'⟩ := hf.bound
  obtain ⟨C₂, n₂, h₂, hg'⟩ := hg.bound
  refine ⟨hf.cont.mul hg.cont, C₁ * C₂, n₁ + n₂, mul_nonneg h₁ h₂, fun v => ?_⟩
  rw [abs_mul, pow_add]
  calc |f v| * |g v| ≤ (C₁ * (1 + normSq3 v) ^ n₁) * (C₂ * (1 + normSq3 v) ^ n₂) :=
        mul_le_mul (hf' v) (hg' v) (abs_nonneg _) ((abs_nonneg _).trans (hf' v))
    _ = _ := by ring

lemma add (hf : IsTame f) (hg : IsTame g) : IsTame (fun v => f v + g v) := by
  obtain ⟨C₁, n₁, h₁, hf'⟩ := hf.bound
  obtain ⟨C₂, n₂, h₂, hg'⟩ := hg.bound
  refine ⟨hf.cont.add hg.cont, C₁ + C₂, n₁ + n₂, add_nonneg h₁ h₂, fun v => ?_⟩
  have e₁ : (1 + normSq3 v) ^ n₁ ≤ (1 + normSq3 v) ^ (n₁ + n₂) :=
    pow_le_pow_right₀ (one_le_one_add v) (Nat.le_add_right _ _)
  have e₂ : (1 + normSq3 v) ^ n₂ ≤ (1 + normSq3 v) ^ (n₁ + n₂) :=
    pow_le_pow_right₀ (one_le_one_add v) (Nat.le_add_left _ _)
  have k₁ := mul_le_mul_of_nonneg_left e₁ h₁
  have k₂ := mul_le_mul_of_nonneg_left e₂ h₂
  linarith [abs_add_le (f v) (g v), hf' v, hg' v]

lemma const_mul (c : ℝ) (hf : IsTame f) : IsTame (fun v => c * f v) := (const c).mul hf

lemma congr (hf : IsTame f) (h : ∀ v, g v = f v) : IsTame g := by
  have e : g = f := funext h
  rwa [e]

end IsTame

lemma isTame_normSq3 : IsTame normSq3 :=
  ((((IsTame.coord 0).mul (IsTame.coord 0)).add ((IsTame.coord 1).mul (IsTame.coord 1))).add
    ((IsTame.coord 2).mul (IsTame.coord 2))).congr fun v => by rw [normSq3_eq]; ring

lemma isTame_energyMode : IsTame energyMode :=
  ((isTame_normSq3.add (IsTame.const (-5))).const_mul (1 / 2)).congr fun v => by
    unfold energyMode; ring

lemma isTame_tracelessStress (i j : Fin 3) : IsTame (fun v => tracelessStress v i j) :=
  (((IsTame.coord i).mul (IsTame.coord j)).add
    (isTame_normSq3.const_mul (-(kroneckerDelta i j / 3)))).congr fun v => by
    unfold tracelessStress; ring

lemma isTame_heatFluxMode (i : Fin 3) : IsTame (fun v => heatFluxMode v i) :=
  (IsTame.coord i).mul isTame_energyMode

lemma isTame_dot3 (b : Vec3) : IsTame (dot3 b) :=
  ((((IsTame.coord 0).const_mul (b 0)).add ((IsTame.coord 1).const_mul (b 1))).add
    ((IsTame.coord 2).const_mul (b 2))).congr fun v => by
    simp only [dot3, Fin.sum_univ_three]

lemma isTame_collisionInvariant (α d : ℝ) (b : Vec3) : IsTame (collisionInvariant α b d) :=
  ((IsTame.const α).add (isTame_dot3 b)).add (isTame_energyMode.const_mul d)

lemma isTame_invBasis (n : Fin 5) : IsTame (invBasis n) := by
  fin_cases n
  · exact IsTame.const 1
  · exact IsTame.coord 0
  · exact IsTame.coord 1
  · exact IsTame.coord 2
  · exact (isTame_energyMode.add (IsTame.const 1)).const_mul (Real.sqrt (2 / 3 : ℝ))

/-- A function at most `C (1 + |v|²)ⁿ √M` is in `L²(dv)`. -/
lemma memLp_of_le_sqrtM {F : Vec3 → ℝ} (hF : AEStronglyMeasurable F volume) {C : ℝ} {n : ℕ}
    (h : ∀ v, |F v| ≤ C * (1 + normSq3 v) ^ n * Real.sqrt (unitMaxwellian v)) : MemLp F 2 volume := by
  rw [memLp_two_iff_integrable_sq hF]
  refine ((integrable_poly_exp (n + n) (show (0 : ℝ) < 1 / 2 by norm_num)).const_mul (C ^ 2)).mono'
    (hF.pow 2) (ae_of_all _ fun v => ?_)
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (h v) 2
  have h2 : Real.sqrt (unitMaxwellian v) ^ 2 ≤ Real.exp (-(1 / 2 * normSq3 v)) := by
    refine (pow_le_pow_left₀ (Real.sqrt_nonneg _) (hM_le_exp v) 2).trans (le_of_eq ?_)
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  calc |F v| ^ 2 ≤ C ^ 2 * ((1 + normSq3 v) ^ (n + n) * Real.sqrt (unitMaxwellian v) ^ 2) := by
        refine h1.trans (le_of_eq ?_); rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2
        (pow_nonneg (zero_le_one.trans (one_le_one_add v)) _)) (sq_nonneg _)

lemma IsTame.memLp {f : Vec3 → ℝ} (hf : IsTame f) :
    MemLp (fun v => Real.sqrt (unitMaxwellian v) * f v) 2 volume := by
  obtain ⟨C, n, _, h⟩ := hf.bound
  refine memLp_of_le_sqrtM ((Real.continuous_sqrt.comp continuous_M).mul hf.cont).aestronglyMeasurable
    (C := C) (n := n) fun v => ?_
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_comm]
  exact mul_le_mul_of_nonneg_right (h v) (Real.sqrt_nonneg _)

/-- The same with the factor `√λ`. -/
lemma IsTame.memLp_sqrtFreq {f : Vec3 → ℝ} (hf : IsTame f) :
    MemLp (fun v => Real.sqrt (collisionFreq v) * Real.sqrt (unitMaxwellian v) * f v) 2 volume := by
  obtain ⟨C, n, hC, h⟩ := hf.bound
  obtain ⟨_, c₂, _, hc₂, hfreq⟩ := freq_bounds
  have hm : Measurable (fun v => Real.sqrt (collisionFreq v) * Real.sqrt (unitMaxwellian v) * f v) :=
    ((Real.continuous_sqrt.measurable.comp measurable_freq).mul
      (Real.continuous_sqrt.comp continuous_M).measurable).mul hf.cont.measurable
  refine memLp_of_le_sqrtM hm.aestronglyMeasurable (C := (1 + c₂) * C) (n := n + 1) fun v => ?_
  have h1 : Real.sqrt (collisionFreq v) ≤ (1 + c₂) * (1 + normSq3 v) := by
    have h0 := normSq3_nn v
    have h2 := (hfreq v).2
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have h3 : 1 ≤ (1 + c₂) * (1 + normSq3 v) := by nlinarith
    nlinarith
  rw [abs_mul, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  calc Real.sqrt (collisionFreq v) * Real.sqrt (unitMaxwellian v) * |f v|
      = Real.sqrt (collisionFreq v) * |f v| * Real.sqrt (unitMaxwellian v) := by ring
    _ ≤ ((1 + c₂) * (1 + normSq3 v)) * (C * (1 + normSq3 v) ^ n) * Real.sqrt (unitMaxwellian v) :=
        mul_le_mul_of_nonneg_right (mul_le_mul h1 (h v) (abs_nonneg _)
          ((Real.sqrt_nonneg _).trans h1)) (Real.sqrt_nonneg _)
    _ = _ := by ring

/-! ### Gaussian integrals of products -/

lemma integrable_mul_of_memLp {F G : Vec3 → ℝ} (hF : MemLp F 2 volume) (hG : MemLp G 2 volume) :
    Integrable (fun v => F v * G v) volume :=
  integrable_mul_of_sq hF.aestronglyMeasurable hG.aestronglyMeasurable hF.integrable_sq hG.integrable_sq

lemma sqrtM_mul_self (v : Vec3) :
    Real.sqrt (unitMaxwellian v) * Real.sqrt (unitMaxwellian v) = unitMaxwellian v :=
  Real.mul_self_sqrt (M_pos v).le

lemma gaussianExpect3D_mul {f g : Vec3 → ℝ}
    (hf : MemLp (fun v => Real.sqrt (unitMaxwellian v) * f v) 2 volume)
    (hg : MemLp (fun v => Real.sqrt (unitMaxwellian v) * g v) 2 volume) :
    gaussianExpect3D (fun v => f v * g v) =
      ∫ v : Vec3, (Real.sqrt (unitMaxwellian v) * f v) * (Real.sqrt (unitMaxwellian v) * g v) := by
  have e : ∀ v, (Real.sqrt (unitMaxwellian v) * f v) * (Real.sqrt (unitMaxwellian v) * g v) =
      f v * g v * unitMaxwellian v := fun v => by linear_combination (f v * g v) * sqrtM_mul_self v
  have hi := integrable_mul_of_memLp hf hg
  simp only [e] at hi ⊢
  exact gaussianExpect3D_eq_integral hi

/-! ### Moments -/

/-- `⟨f⟩ = ∫ f M dv`. -/
noncomputable def gint (f : Vec3 → ℝ) : ℝ := ∫ v : Vec3, f v * unitMaxwellian v

variable {f g : Vec3 → ℝ}

lemma IsTame.integrable (hf : IsTame f) : Integrable (fun v => f v * unitMaxwellian v) volume := by
  refine (integrable_mul_of_memLp hf.memLp (IsTame.const 1).memLp).congr (ae_of_all _ fun v => ?_)
  simp only
  linear_combination f v * sqrtM_mul_self v

lemma IsTame.gauss (hf : IsTame f) : gaussianExpect3D f = gint f := gaussianExpect3D_eq_integral hf.integrable

lemma gint_add (hf : IsTame f) (hg : IsTame g) : gint (fun v => f v + g v) = gint f + gint g := by
  unfold gint
  rw [← integral_add hf.integrable hg.integrable]
  exact integral_congr_ae (ae_of_all _ fun v => by ring)

lemma gint_const_mul (c : ℝ) (f : Vec3 → ℝ) : gint (fun v => c * f v) = c * gint f := by
  unfold gint
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun v => by ring)

lemma gint_congr (h : ∀ v, f v = g v) : gint f = gint g := by rw [funext h]

lemma gint_odd (h : ∀ v, f (-v) = -f v) : gint f = 0 := by
  have h1 := integral_neg_eq_self (fun v : Vec3 => f v * unitMaxwellian v) volume
  have hM : ∀ v : Vec3, unitMaxwellian (-v) = unitMaxwellian v := fun v => by
    unfold unitMaxwellian
    rw [normSq3_eq, normSq3_eq]; simp only [Pi.neg_apply, neg_sq]
  simp only [h, hM, neg_mul, integral_neg] at h1
  unfold gint
  linarith

lemma isTame_vv (i j : Fin 3) : IsTame (fun v => v i * v j) := (IsTame.coord i).mul (IsTame.coord j)

lemma gint_vv_energy (i j : Fin 3) : gint (fun v => v i * v j * energyMode v) = 0 := by
  rw [← ((isTame_vv i j).mul isTame_energyMode).gauss]
  exact gaussian_moments_exact_proof.2.2.2.1 i j

lemma gint_vv_sq (i j k : Fin 3) : gint (fun v => v i * v j * v k ^ 2) =
    kroneckerDelta i j + 2 * kroneckerDelta i k * kroneckerDelta j k := by
  have h := gaussian_moments_exact_proof.2.2.2.2.2 (fun l => kroneckerDelta l k) i j
  have hd : ∀ v : Vec3, dot3 (fun l => kroneckerDelta l k) v = v k := fun v => by
    unfold dot3 kroneckerDelta; simp
  have hn : normSq3 (fun l => kroneckerDelta l k) = 1 := by
    unfold normSq3 dot3 kroneckerDelta; simp
  simp only [hd, hn, one_mul] at h
  rw [← h]
  refine (IsTame.gauss ?_).symm
  exact ((isTame_vv i j).mul ((IsTame.coord k).mul (IsTame.coord k))).congr fun v => by rw [sq]

lemma gint_vv (i j : Fin 3) : gint (fun v => v i * v j) = kroneckerDelta i j := by
  have ht : ∀ k : Fin 3, IsTame (fun v => v i * v j * v k ^ 2) := fun k =>
    ((isTame_vv i j).mul ((IsTame.coord k).mul (IsTame.coord k))).congr fun v => by rw [sq]
  have h0 := gint_vv_energy i j
  have h1 : gint (fun v => v i * v j * energyMode v) = (1 / 2) * (gint (fun v => v i * v j * v 0 ^ 2) +
      gint (fun v => v i * v j * v 1 ^ 2) + gint (fun v => v i * v j * v 2 ^ 2)) +
      (-(5 / 2)) * gint (fun v => v i * v j) := by
    rw [← gint_add (ht 0) (ht 1), ← gint_add ((ht 0).add (ht 1)) (ht 2), ← gint_const_mul,
      ← gint_const_mul, ← gint_add ((((ht 0).add (ht 1)).add (ht 2)).const_mul _) ((isTame_vv i j).const_mul _)]
    refine gint_congr fun v => ?_
    unfold energyMode; rw [normSq3_eq]; ring
  rw [h0, gint_vv_sq, gint_vv_sq, gint_vv_sq] at h1
  have h2 : kroneckerDelta i 0 * kroneckerDelta j 0 + kroneckerDelta i 1 * kroneckerDelta j 1 +
      kroneckerDelta i 2 * kroneckerDelta j 2 = kroneckerDelta i j := by
    fin_cases i <;> fin_cases j <;> simp [kroneckerDelta]
  linarith

lemma gint_normSq_mul (hg : IsTame g) : gint (fun v => normSq3 v * g v) =
    gint (fun v => v 0 * v 0 * g v) + gint (fun v => v 1 * v 1 * g v) + gint (fun v => v 2 * v 2 * g v) := by
  have ht : ∀ k : Fin 3, IsTame (fun v => v k * v k * g v) := fun k => (isTame_vv k k).mul hg
  rw [← gint_add (ht 0) (ht 1), ← gint_add ((ht 0).add (ht 1)) (ht 2)]
  exact gint_congr fun v => by rw [normSq3_eq]; ring

lemma gint_stress_mul (i j : Fin 3) (hg : IsTame g) : gint (fun v => tracelessStress v i j * g v) =
    gint (fun v => v i * v j * g v) +
      (-(kroneckerDelta i j / 3)) * gint (fun v => normSq3 v * g v) := by
  rw [← gint_const_mul, ← gint_add ((isTame_vv i j).mul hg) ((isTame_normSq3.mul hg).const_mul _)]
  exact gint_congr fun v => by unfold tracelessStress; ring

lemma gint_stress (i j : Fin 3) : gint (fun v => tracelessStress v i j) = 0 := by
  have h := gint_stress_mul i j (IsTame.const 1)
  rw [gint_normSq_mul (IsTame.const 1)] at h
  simp only [mul_one, gint_vv] at h
  rw [h]
  simp only [kroneckerDelta, ↓reduceIte]
  ring

lemma gint_stress_energy (i j : Fin 3) : gint (fun v => tracelessStress v i j * energyMode v) = 0 := by
  rw [gint_stress_mul i j isTame_energyMode, gint_normSq_mul isTame_energyMode]
  simp only [gint_vv_energy]
  ring

lemma normSq3_neg (v : Vec3) : normSq3 (-v) = normSq3 v := by
  rw [normSq3_eq, normSq3_eq]; simp only [Pi.neg_apply, neg_sq]

lemma dot3_neg_right (b v : Vec3) : dot3 b (-v) = -dot3 b v := by
  simp only [dot3, Fin.sum_univ_three, Pi.neg_apply]; ring

lemma energyMode_neg (v : Vec3) : energyMode (-v) = energyMode v := by
  unfold energyMode; rw [normSq3_neg]

/-- `A` is orthogonal to the collision invariants. -/
lemma isOrth_tracelessStress (i j : Fin 3) : IsOrthToInvariants (fun v => tracelessStress v i j) := by
  intro α d b
  have hA := isTame_tracelessStress i j
  rw [(hA.mul (isTame_collisionInvariant α d b)).gauss]
  have h1 : gint (fun v => tracelessStress v i j * collisionInvariant α b d v) =
      α * gint (fun v => tracelessStress v i j) +
        d * gint (fun v => tracelessStress v i j * energyMode v) +
        gint (fun v => tracelessStress v i j * dot3 b v) := by
    rw [← gint_const_mul, ← gint_const_mul,
      ← gint_add (hA.const_mul _) ((hA.mul isTame_energyMode).const_mul _),
      ← gint_add ((hA.const_mul _).add ((hA.mul isTame_energyMode).const_mul _)) (hA.mul (isTame_dot3 b))]
    exact gint_congr fun v => by unfold collisionInvariant; ring
  have h2 : gint (fun v => tracelessStress v i j * dot3 b v) = 0 := gint_odd fun v => by
    unfold tracelessStress
    rw [normSq3_neg, dot3_neg_right]; simp only [Pi.neg_apply]; ring
  rw [h1, h2, gint_stress, gint_stress_energy]; ring

/-- `J` is orthogonal to the collision invariants. -/
lemma isOrth_heatFluxMode (i : Fin 3) : IsOrthToInvariants (fun v => heatFluxMode v i) := by
  intro α d b
  have hJ := isTame_heatFluxMode i
  have hk : ∀ k : Fin 3, IsTame (fun v => v i * v k * energyMode v) := fun k =>
    (isTame_vv i k).mul isTame_energyMode
  have ho : IsTame (fun v => heatFluxMode v i * (α + d * energyMode v)) :=
    hJ.mul ((IsTame.const α).add (isTame_energyMode.const_mul d))
  rw [(hJ.mul (isTame_collisionInvariant α d b)).gauss]
  have h1 : gint (fun v => heatFluxMode v i * collisionInvariant α b d v) =
      b 0 * gint (fun v => v i * v 0 * energyMode v) + b 1 * gint (fun v => v i * v 1 * energyMode v) +
        b 2 * gint (fun v => v i * v 2 * energyMode v) +
        gint (fun v => heatFluxMode v i * (α + d * energyMode v)) := by
    rw [← gint_const_mul, ← gint_const_mul, ← gint_const_mul,
      ← gint_add ((hk 0).const_mul _) ((hk 1).const_mul _),
      ← gint_add (((hk 0).const_mul _).add ((hk 1).const_mul _)) ((hk 2).const_mul _),
      ← gint_add ((((hk 0).const_mul _).add ((hk 1).const_mul _)).add ((hk 2).const_mul _)) ho]
    refine gint_congr fun v => ?_
    unfold collisionInvariant heatFluxMode
    simp only [dot3, Fin.sum_univ_three]; ring
  have h2 : gint (fun v => heatFluxMode v i * (α + d * energyMode v)) = 0 := gint_odd fun v => by
    unfold heatFluxMode
    rw [energyMode_neg]; simp only [Pi.neg_apply]; ring
  rw [h1, h2, gint_vv_energy, gint_vv_energy, gint_vv_energy]; ring

/-! ### Orthogonality to the invariants in `L²(dv)` -/

lemma collisionInvariant_eq_sum (α d : ℝ) (b : Vec3) :
    ∃ c : Fin 5 → ℝ, ∀ v : Vec3, collisionInvariant α b d v = ∑ i : Fin 5, c i * invBasis i v := by
  refine ⟨![α - d, b 0, b 1, b 2, d / Real.sqrt (2 / 3 : ℝ)], fun v => ?_⟩
  have hsq : Real.sqrt (2 / 3 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  simp only [Fin.sum_univ_five, invBasis, collisionInvariant, dot3, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp [hsq]
  ring

lemma invBasis_eq_collisionInvariant (n : Fin 5) :
    ∃ (α d : ℝ) (b : Vec3), ∀ v, invBasis n v = collisionInvariant α b d v := by
  fin_cases n
  · exact ⟨1, 0, 0, fun v => by simp [invBasis, collisionInvariant, dot3]⟩
  · exact ⟨0, 0, ![1, 0, 0], fun v => by simp [invBasis, collisionInvariant, dot3, Fin.sum_univ_three]⟩
  · exact ⟨0, 0, ![0, 1, 0], fun v => by simp [invBasis, collisionInvariant, dot3, Fin.sum_univ_three]⟩
  · exact ⟨0, 0, ![0, 0, 1], fun v => by simp [invBasis, collisionInvariant, dot3, Fin.sum_univ_three]⟩
  · exact ⟨Real.sqrt (2 / 3 : ℝ), Real.sqrt (2 / 3 : ℝ), 0, fun v => by
      simp [invBasis, collisionInvariant, dot3]; ring⟩

/-- `χ ⊥ N` in `L²(M)` means that `√M χ` is orthogonal to the five modes `invMode` in `L²(dv)`. -/
lemma isOrth_iff {χ : Vec3 → ℝ} (h : MemLp (fun v => Real.sqrt (unitMaxwellian v) * χ v) 2 volume) :
    IsOrthToInvariants χ ↔
      ∀ n : Fin 5, ∫ v : Vec3, invMode n v * (Real.sqrt (unitMaxwellian v) * χ v) = 0 := by
  have hn : ∀ n : Fin 5, MemLp (invMode n) 2 volume := fun n => (isTame_invBasis n).memLp
  constructor
  · intro ho n
    obtain ⟨α, d, b, hb⟩ := invBasis_eq_collisionInvariant n
    have h1 := ho α d b
    simp only [← hb] at h1
    rw [gaussianExpect3D_mul h (isTame_invBasis n).memLp] at h1
    rw [← h1]
    exact integral_congr_ae (ae_of_all _ fun v => mul_comm _ _)
  · intro h0 α d b
    obtain ⟨c, hc⟩ := collisionInvariant_eq_sum α d b
    rw [gaussianExpect3D_mul h (isTame_collisionInvariant α d b).memLp]
    have e : ∀ v : Vec3, (Real.sqrt (unitMaxwellian v) * χ v) *
        (Real.sqrt (unitMaxwellian v) * collisionInvariant α b d v) =
        ∑ n : Fin 5, c n * (invMode n v * (Real.sqrt (unitMaxwellian v) * χ v)) := fun v => by
      rw [hc]
      simp only [invMode, Fin.sum_univ_five]; ring
    simp only [e]
    rw [integral_finsetSum _ fun n _ => (integrable_mul_of_memLp (hn n) h).const_mul _]
    exact Finset.sum_eq_zero fun n _ => by rw [integral_const_mul, h0 n, mul_zero]

end HardSphereFluctuations.Proofs.Background.FluxCorrectorsAux
