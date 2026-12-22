-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Background.FluxCorrectors.Collision
public import HardSphereFluctuations.Proofs.Background.FluxCorrectors.Continuity
public import HardSphereFluctuations.Proofs.Background.FluxCorrectors.Inverse
public import HardSphereFluctuations.Proofs.Background.FluxCorrectors.Moments
import HardSphereFluctuations.Lemma62.H2_Basic
import HardSphereFluctuations.Lemma62.H2_LinBoltz
import HardSphereFluctuations.Proofs.ConcreteCollisionSystem
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Solutions of `L χ = f` in terms of `u = √M χ`
-/

namespace HardSphereFluctuations.Proofs.Background.FluxCorrectorsAux

open scoped BigOperators
open MeasureTheory Set HardSphereFluctuations.Lemma62.H2

/-! ### From `L χ = f` to `λ u - 𝒦 u = √M f` and back -/

lemma memLp_sqrtM_of_domain {χ : Vec3 → ℝ}
    (h : MemLp (fun v => collisionFreq v * Real.sqrt (unitMaxwellian v) * χ v) 2 volume) :
    MemLp (fun v => Real.sqrt (unitMaxwellian v) * χ v) 2 volume := by
  obtain ⟨c, _, hc, _, hb⟩ := freq_bounds
  have e : ∀ v, Real.sqrt (unitMaxwellian v) * χ v =
      (collisionFreq v)⁻¹ * (collisionFreq v * Real.sqrt (unitMaxwellian v) * χ v) := fun v => by
    rw [mul_assoc, inv_mul_cancel_left₀ (freq_pos v).ne']
  have hm : AEStronglyMeasurable (fun v => Real.sqrt (unitMaxwellian v) * χ v) volume := by
    simp only [e]
    exact measurable_freq.inv.aestronglyMeasurable.mul h.aestronglyMeasurable
  refine MemLp.of_le_mul (c := c⁻¹) h hm (ae_of_all _ fun v => ?_)
  rw [e v, norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (freq_pos v).le)]
  exact inv_anti₀ hc (hb v).1

/-- A solution of `L χ = f` gives `u = √M χ` in `L²(dv)`, orthogonal to the modes, with `λ u - 𝒦 u = √M f`. -/
lemma solves_of_isLinearizedInverse {χ f : Vec3 → ℝ} (h : IsLinearizedInverse χ f) :
    MemLp (fun v => Real.sqrt (unitMaxwellian v) * χ v) 2 volume ∧
      OrthModes (fun v => Real.sqrt (unitMaxwellian v) * χ v) ∧
      SolvesL (fun v => Real.sqrt (unitMaxwellian v) * χ v) (fun v => Real.sqrt (unitMaxwellian v) * f v) := by
  have hu := memLp_sqrtM_of_domain h.memDomain
  refine ⟨hu, (isOrth_iff hu).mp h.orth, ?_⟩
  have hae : AEMeasurable χ volume := by
    have e : χ = fun v => (Real.sqrt (unitMaxwellian v))⁻¹ * (Real.sqrt (unitMaxwellian v) * χ v) :=
      funext fun v => by rw [inv_mul_cancel_left₀ (sqrtM_pos v).ne']
    rw [e]
    exact continuous_sqrtM.measurable.inv.aemeasurable.mul hu.aestronglyMeasurable.aemeasurable
  have hE : (fun v => Real.sqrt (unitMaxwellian v) * χ v) =ᵐ[volume]
      fun v => Real.sqrt (unitMaxwellian v) * hae.mk χ v := by
    filter_upwards [hae.ae_eq_mk] with v hv; rw [← hv]
  refine SolvesL.congr (u := fun v => Real.sqrt (unitMaxwellian v) * hae.mk χ v) ?_ hE.symm
    (Filter.EventuallyEq.refl _ _)
  filter_upwards [h.equation, hae.ae_eq_mk] with v hv he
  rw [← (linearizedCollision_kernel_form hae.measurable_mk (hu.ae_eq hE) v).2,
    ← linearizedCollision_congr hae.ae_eq_mk he, hv.2]

/-- The converse. -/
lemma exists_isLinearizedInverse {u f : Vec3 → ℝ} (hu : MemLp u 2 volume) (ho : OrthModes u)
    (hf : MemLp (fun v => Real.sqrt (unitMaxwellian v) * f v) 2 volume)
    (hs : SolvesL u (fun v => Real.sqrt (unitMaxwellian v) * f v)) :
    ∃ χ, IsLinearizedInverse χ f := by
  obtain ⟨w, hwm, hw⟩ : ∃ w : Vec3 → ℝ, Measurable w ∧ u =ᵐ[volume] w :=
    ⟨hu.aestronglyMeasurable.aemeasurable.mk u, hu.aestronglyMeasurable.aemeasurable.measurable_mk,
      hu.aestronglyMeasurable.aemeasurable.ae_eq_mk⟩
  set χ : Vec3 → ℝ := fun v => (Real.sqrt (unitMaxwellian v))⁻¹ * w v with hχ
  have e : (fun v => Real.sqrt (unitMaxwellian v) * χ v) = w := funext fun v => by
    rw [hχ]; exact mul_inv_cancel_left₀ (sqrtM_pos v).ne' _
  have hχm : Measurable χ := continuous_sqrtM.measurable.inv.mul hwm
  have hw2 : MemLp w 2 volume := hu.ae_eq hw
  have hsw := hs.congr hw (Filter.EventuallyEq.refl _ _)
  have hχ2 : MemLp (fun v => Real.sqrt (unitMaxwellian v) * χ v) 2 volume := by rw [e]; exact hw2
  refine ⟨χ, ?_, (isOrth_iff hχ2).mpr ?_, ?_⟩
  · refine (hf.add (memLp_kernel hw2)).ae_eq ?_
    unfold SolvesL at hsw
    filter_upwards [hsw] with v hv
    rw [Pi.add_apply, ← hv, mul_assoc, show Real.sqrt (unitMaxwellian v) * χ v = w v from congrFun e v]
    ring
  · intro n
    have h := ho.congr hw n
    rwa [← e] at h
  · unfold SolvesL at hsw
    filter_upwards [hsw] with v hv
    obtain ⟨hi, hk⟩ := linearizedCollision_kernel_form hχm hχ2 v
    refine ⟨hi, mul_left_cancel₀ (sqrtM_pos v).ne' ?_⟩
    rw [hk, ← hv]
    simp only [fun x => show Real.sqrt (unitMaxwellian x) * χ x = w x from congrFun e x]

/-- Uniqueness for `λ u - 𝒦 u = F` in the complement of the modes. -/
lemma solvesL_unique {u₁ u₂ F : Vec3 → ℝ} (h₁ : MemLp u₁ 2 volume) (h₂ : MemLp u₂ 2 volume)
    (o₁ : OrthModes u₁) (o₂ : OrthModes u₂) (s₁ : SolvesL u₁ F) (s₂ : SolvesL u₂ F) : u₁ =ᵐ[volume] u₂ := by
  obtain ⟨R, hR, _⟩ := exists_inverse_operator
  obtain ⟨_, _, hrow⟩ := kernel_row_L2 zero_lt_one one_lt_two
  have hn : ∀ n : Fin 5, MemLp (invMode n) 2 volume := fun n => (isTame_invBasis n).memLp
  have hd : ((h₁.sub h₂).toLp _ : Vec3 → ℝ) =ᵐ[volume] fun v => u₁ v - u₂ v := (h₁.sub h₂).coeFn_toLp
  have hz : ((0 : L2Vec3) : Vec3 → ℝ) =ᵐ[volume] fun _ => 0 := Lp.coeFn_zero ℝ 2 volume
  have h0 : OrthModes ((0 : L2Vec3) : Vec3 → ℝ) :=
    OrthModes.congr (F := fun _ => 0) (fun n => by simp) hz.symm
  have ho : OrthModes (fun v => u₁ v - u₂ v) := fun n => by
    simp only [mul_sub]
    rw [integral_sub (integrable_mul_of_memLp (hn n) h₁) (integrable_mul_of_memLp (hn n) h₂), o₁ n, o₂ n,
      sub_zero]
  have hs : SolvesL (fun v => u₁ v - u₂ v) (fun _ => 0) := by
    unfold SolvesL at s₁ s₂ ⊢
    filter_upwards [s₁, s₂] with v e₁ e₂
    simp only [mul_sub]
    rw [integral_sub (hrow v u₁ h₁).1 (hrow v u₂ h₂).1]
    linarith
  have h := hR.unique 0 ((h₁.sub h₂).toLp _) h0 (ho.congr hd.symm) (hs.congr hd.symm hz.symm)
  rw [map_zero] at h
  rw [h] at hd
  filter_upwards [hd, hz] with v e₁ e₂
  rw [e₂] at e₁
  linarith

lemma IsTame.orthModes {f F : Vec3 → ℝ} (hf : IsTame f) (ho : IsOrthToInvariants f)
    (hF : F =ᵐ[volume] fun v => Real.sqrt (unitMaxwellian v) * f v) : OrthModes F :=
  OrthModes.congr (F := fun v => Real.sqrt (unitMaxwellian v) * f v) ((isOrth_iff hf.memLp).mp ho) hF.symm

/-- Every tame `f` orthogonal to the invariants has an inverse. -/
lemma exists_inverse_of_tame {f : Vec3 → ℝ} (hf : IsTame f) (ho : IsOrthToInvariants f) :
    ∃ χ, IsLinearizedInverse χ f := by
  obtain ⟨R, hR, _⟩ := exists_inverse_operator
  have hF := hf.memLp.coeFn_toLp
  have hoF := hf.orthModes ho hF
  exact exists_isLinearizedInverse (Lp.memLp (R (hf.memLp.toLp _))) (hR.orth _ hoF) hf.memLp
    ((hR.solves _ hoF).congr (Filter.EventuallyEq.refl _ _) hF)

/-! ### Regularity and decay -/

lemma quarterM_le (v : Vec3) : (unitMaxwellian v) ^ ((1 : ℝ) / 4) ≤ Real.exp (-(1 / 8 * normSq3 v)) := by
  rw [M_rpow]
  have h1 : (2 * Real.pi) ^ (-(3 : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.two_le_pi]) (by norm_num)
  have h2 : ((2 * Real.pi) ^ (-(3 : ℝ) / 2)) ^ ((1 : ℝ) / 4) ≤ 1 :=
    Real.rpow_le_one (by positivity) h1 (by norm_num)
  refine (mul_le_of_le_one_left (Real.exp_pos _).le h2).trans (le_of_eq ?_)
  congr 1; ring

lemma quarterM_pos (v : Vec3) : 0 < (unitMaxwellian v) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos (M_pos v) _

lemma quarterM_le_one (v : Vec3) : (unitMaxwellian v) ^ ((1 : ℝ) / 4) ≤ 1 :=
  Real.rpow_le_one (M_pos v).le (M_le_one v) (by norm_num)

lemma quarterM_mul_self (v : Vec3) : (unitMaxwellian v) ^ ((1 : ℝ) / 4) * (unitMaxwellian v) ^ ((1 : ℝ) / 4) =
    Real.sqrt (unitMaxwellian v) := by
  rw [← Real.rpow_add (M_pos v), Real.sqrt_eq_rpow]; norm_num

lemma continuous_quarterM : Continuous (fun v : Vec3 => (unitMaxwellian v) ^ ((1 : ℝ) / 4)) :=
  continuous_M.rpow_const fun v => Or.inl (M_pos v).ne'

lemma IsTame.memLp_quarter {f : Vec3 → ℝ} (hf : IsTame f) :
    MemLp (fun v => (unitMaxwellian v) ^ ((1 : ℝ) / 4) * f v) 2 volume := by
  obtain ⟨C, n, _, h⟩ := hf.bound
  have hm : AEStronglyMeasurable (fun v => (unitMaxwellian v) ^ ((1 : ℝ) / 4) * f v) volume :=
    (continuous_quarterM.mul hf.cont).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hm]
  refine ((integrable_poly_exp (n + n) (show (0 : ℝ) < 1 / 4 by norm_num)).const_mul (C ^ 2)).mono'
    (hm.pow 2) (ae_of_all _ fun v => ?_)
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (h v) 2
  have h2 : ((unitMaxwellian v) ^ ((1 : ℝ) / 4)) ^ 2 ≤ Real.exp (-(1 / 4 * normSq3 v)) := by
    refine (pow_le_pow_left₀ (quarterM_pos v).le (quarterM_le v) 2).trans (le_of_eq ?_)
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow, ← sq_abs (f v)]
  calc ((unitMaxwellian v) ^ ((1 : ℝ) / 4)) ^ 2 * |f v| ^ 2
      ≤ Real.exp (-(1 / 4 * normSq3 v)) * (C * (1 + normSq3 v) ^ n) ^ 2 :=
        mul_le_mul h2 h1 (sq_nonneg _) (Real.exp_pos _).le
    _ = _ := by rw [pow_add]; ring

lemma weightM_pow_le (n : ℕ) (v : Vec3) : weightM v ^ n ≤ (1 + normSq3 v) ^ n := by
  have h0 := normSq3_nn v
  refine pow_le_pow_left₀ (weightM_pos v).le ?_ n
  unfold weightM
  exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩

/-- `(1 + |v|²)ⁿ M^{1/4}` is bounded. -/
lemma pow_mul_quarterM_le (n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ v : Vec3,
    (1 + normSq3 v) ^ n * (unitMaxwellian v) ^ ((1 : ℝ) / 4) ≤ C := by
  obtain ⟨C, hC, h⟩ := one_add_pow_le_exp n (show (0 : ℝ) < 1 / 8 by norm_num)
  refine ⟨C, hC, fun v => ?_⟩
  calc (1 + normSq3 v) ^ n * (unitMaxwellian v) ^ ((1 : ℝ) / 4)
      ≤ (C * Real.exp (1 / 8 * normSq3 v)) * Real.exp (-(1 / 8 * normSq3 v)) :=
        mul_le_mul (h _ (normSq3_nn v)) (quarterM_le v) (quarterM_pos v).le (by positivity)
    _ = C := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- The continuous version `g = λ⁻¹ (√M f + 𝒦 u)` of `u`, with all polynomial weights. -/
theorem exists_regular_version {f u : Vec3 → ℝ} (hf : IsTame f) (hu : MemLp u 2 volume) (ho : OrthModes u)
    (hs : SolvesL u (fun v => Real.sqrt (unitMaxwellian v) * f v)) :
    ∃ g : Vec3 → ℝ, Continuous g ∧ u =ᵐ[volume] g ∧
      (∀ n : ℕ, ∃ C : ℝ, ∀ v, weightM v ^ n * |g v| ≤ C) ∧
      ∀ v, collisionFreq v * g v - ∫ w : Vec3, carlemanKernel 1 v w * g w =
        Real.sqrt (unitMaxwellian v) * f v := by
  obtain ⟨x, hx, hux⟩ := half_weight_solution hf.memLp_quarter hu ho hs
  obtain ⟨C₂, hC₂, hrow⟩ := kernel_row_L2 (b := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨Cf, k, hCf, hfb⟩ := hf.bound
  obtain ⟨c, _, hc, _, hfreq⟩ := freq_bounds
  set g : Vec3 → ℝ := fun v => (collisionFreq v)⁻¹ *
    (Real.sqrt (unitMaxwellian v) * f v + ∫ w : Vec3, carlemanKernel 1 v w * u w) with hg
  have hug : u =ᵐ[volume] g := by
    unfold SolvesL at hs
    filter_upwards [hs] with v hv
    rw [hg]
    simp only
    rw [← hv, sub_add_cancel, inv_mul_cancel_left₀ (freq_pos v).ne']
  -- `𝒦 u = M^{1/4} 𝒦_{1/2} x`
  have hKx : ∀ v : Vec3, (∫ w : Vec3, carlemanKernel 1 v w * u w) =
      (unitMaxwellian v) ^ ((1 : ℝ) / 4) * ∫ w : Vec3, carlemanKernel (1 / 2) v w * x w := fun v => by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hux] with w hw
    have h := carlemanKernel_intertwining_pointwise (1 / 2) v w
    rw [show ((1 : ℝ) - 1 / 2) / 2 = 1 / 4 by norm_num] at h
    rw [hw, ← mul_assoc, ← h, mul_assoc]
  set B := Real.sqrt (C₂ * ∫ w : Vec3, x w ^ 2) with hB
  have hKb : ∀ v : Vec3, |∫ w : Vec3, carlemanKernel (1 / 2) v w * x w| ≤ B := fun v =>
    Real.abs_le_sqrt (hrow v x hx).2
  have hgb : ∀ v : Vec3, |g v| ≤ c⁻¹ * ((unitMaxwellian v) ^ ((1 : ℝ) / 4) *
      ((Cf + B) * (1 + normSq3 v) ^ k)) := fun v => by
    have hq := quarterM_pos v
    have h1 : 1 ≤ (1 + normSq3 v) ^ k := one_le_pow₀ (one_le_one_add v)
    have hB0 : 0 ≤ B := Real.sqrt_nonneg _
    have h2 : Real.sqrt (unitMaxwellian v) * f v + ∫ w : Vec3, carlemanKernel 1 v w * u w =
        (unitMaxwellian v) ^ ((1 : ℝ) / 4) * ((unitMaxwellian v) ^ ((1 : ℝ) / 4) * f v +
          ∫ w : Vec3, carlemanKernel (1 / 2) v w * x w) := by
      rw [hKx, ← quarterM_mul_self]; ring
    have h3 : |(unitMaxwellian v) ^ ((1 : ℝ) / 4) * f v +
        ∫ w : Vec3, carlemanKernel (1 / 2) v w * x w| ≤ (Cf + B) * (1 + normSq3 v) ^ k := by
      refine (abs_add_le _ _).trans ?_
      have h4 : |(unitMaxwellian v) ^ ((1 : ℝ) / 4) * f v| ≤ Cf * (1 + normSq3 v) ^ k := by
        rw [abs_mul, abs_of_pos hq]
        exact (mul_le_of_le_one_left (abs_nonneg _) (quarterM_le_one v)).trans (hfb v)
      have h5 := (hKb v).trans (le_mul_of_one_le_right hB0 h1)
      linarith
    rw [hg]
    simp only
    rw [h2, abs_mul, abs_of_nonneg (inv_nonneg.mpr (freq_pos v).le), abs_mul, abs_of_pos hq]
    exact mul_le_mul (inv_anti₀ hc (hfreq v).1) (mul_le_mul_of_nonneg_left h3 hq.le)
      (mul_nonneg hq.le (abs_nonneg _)) (inv_nonneg.mpr hc.le)
  refine ⟨g, ?_, hug, fun n => ?_, fun v => ?_⟩
  · exact (continuous_freq.inv₀ fun v => (freq_pos v).ne').mul
      ((continuous_sqrtM.mul hf.cont).add (continuous_kernel_of_memLp hu))
  · obtain ⟨C, _, hC⟩ := pow_mul_quarterM_le (n + k)
    have hB0 : 0 ≤ B := Real.sqrt_nonneg _
    refine ⟨c⁻¹ * (Cf + B) * C, fun v => ?_⟩
    have hq := quarterM_pos v
    have h0 : 0 ≤ 1 + normSq3 v := zero_le_one.trans (one_le_one_add v)
    calc weightM v ^ n * |g v|
        ≤ (1 + normSq3 v) ^ n * (c⁻¹ * ((unitMaxwellian v) ^ ((1 : ℝ) / 4) *
            ((Cf + B) * (1 + normSq3 v) ^ k))) :=
          mul_le_mul (weightM_pow_le n v) (hgb v) (abs_nonneg _) (pow_nonneg h0 n)
      _ = c⁻¹ * (Cf + B) * ((1 + normSq3 v) ^ (n + k) * (unitMaxwellian v) ^ ((1 : ℝ) / 4)) := by
          rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hC v) (mul_nonneg (inv_nonneg.mpr hc.le) (add_nonneg hCf hB0))
  · have h : (∫ w : Vec3, carlemanKernel 1 v w * g w) = ∫ w : Vec3, carlemanKernel 1 v w * u w :=
      integral_congr_ae (by filter_upwards [hug] with w hw; rw [hw])
    rw [h, hg]
    simp only
    rw [mul_inv_cancel_left₀ (freq_pos v).ne', add_sub_cancel_right]

/-- A continuous corrector for one flux. -/
lemma exists_corrector {f : Vec3 → ℝ} (hf : IsTame f) (ho : IsOrthToInvariants f) :
    ∃ g : Vec3 → ℝ, Continuous g ∧ (∀ n : ℕ, ∃ C : ℝ, ∀ v, weightM v ^ n * |g v| ≤ C) ∧
      (∀ v, collisionFreq v * g v - ∫ w : Vec3, carlemanKernel 1 v w * g w =
        Real.sqrt (unitMaxwellian v) * f v) ∧ MemLp g 2 volume ∧ OrthModes g := by
  obtain ⟨χ, hχ⟩ := exists_inverse_of_tame hf ho
  obtain ⟨hu, hou, hs⟩ := solves_of_isLinearizedInverse hχ
  obtain ⟨g, hc, hug, hw, he⟩ := exists_regular_version hf hu hou hs
  exact ⟨g, hc, hw, he, hu.ae_eq hug, hou.congr hug⟩

/-! ### The flux products -/

lemma isLinearizedInverse_choice {f : Vec3 → ℝ} (h : ∃ χ, IsLinearizedInverse χ f) :
    IsLinearizedInverse (linearizedInverse f) f := by
  unfold linearizedInverse
  rw [dite_eq_left h]
  exact h.choose_spec

/-- `L²` classes of the fluxes, with the products (3.2) for the coefficients of (3.1). -/
theorem exists_flux_products :
    ∃ (R : L2Vec3 →L[ℝ] L2Vec3) (FA : Fin 3 → Fin 3 → L2Vec3) (FJ : Fin 3 → L2Vec3),
      IsInverseOperator R ∧
      (∀ i j, (FA i j : Vec3 → ℝ) =ᵐ[volume] fun v => Real.sqrt (unitMaxwellian v) * tracelessStress v i j) ∧
      (∀ i, (FJ i : Vec3 → ℝ) =ᵐ[volume] fun v => Real.sqrt (unitMaxwellian v) * heatFluxMode v i) ∧
      HasIsotropicProducts R hardSphereViscosity hardSphereDiffusivity FA FJ := by
  obtain ⟨R, hR, hprod⟩ := exists_inverse_operator
  have tA := isTame_tracelessStress
  have tJ := isTame_heatFluxMode
  set FA : Fin 3 → Fin 3 → L2Vec3 := fun i j => (tA i j).memLp.toLp _ with hFAdef
  set FJ : Fin 3 → L2Vec3 := fun i => (tJ i).memLp.toLp _ with hFJdef
  have hFA : ∀ i j, (FA i j : Vec3 → ℝ) =ᵐ[volume] fun v =>
      Real.sqrt (unitMaxwellian v) * tracelessStress v i j := fun i j => (tA i j).memLp.coeFn_toLp
  have hFJ : ∀ i, (FJ i : Vec3 → ℝ) =ᵐ[volume] fun v =>
      Real.sqrt (unitMaxwellian v) * heatFluxMode v i := fun i => (tJ i).memLp.coeFn_toLp
  obtain ⟨ν, D, h⟩ := hprod FA FJ (fun i j => (tA i j).memLp_sqrtFreq) (fun i => (tJ i).memLp_sqrtFreq) hFA hFJ
  -- `⟨f L⁻¹ f⟩` is the product in `L²(dv)`
  have key : ∀ (f : Vec3 → ℝ) (F : L2Vec3), IsTame f → IsOrthToInvariants f →
      (F : Vec3 → ℝ) =ᵐ[volume] (fun v => Real.sqrt (unitMaxwellian v) * f v) →
      gaussianExpect3D (fun v => f v * linearizedInverse f v) = inner ℝ F (R F) := by
    intro f F tf hof hF
    obtain ⟨hu, ho, hs⟩ := solves_of_isLinearizedInverse
      (isLinearizedInverse_choice (exists_inverse_of_tame tf hof))
    have hU := hu.coeFn_toLp
    have hoF : OrthModes (F : Vec3 → ℝ) := tf.orthModes hof hF
    have e := hR.unique F (hu.toLp _) hoF (ho.congr hU.symm) (hs.congr hU.symm hF.symm)
    rw [gaussianExpect3D_mul tf.memLp hu, ← e, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hF, hU] with v h1 h2
    simp only [RCLike.inner_apply, conj_trivial]
    rw [h1, h2, mul_comm]
  have eν : hardSphereViscosity = ν := by
    rw [h.viscosity]
    unfold hardSphereViscosity
    congr 1
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      key _ _ (tA i j) (isOrth_tracelessStress i j) (hFA i j)
  have eD : hardSphereDiffusivity = D := by
    rw [h.diffusivity]
    unfold hardSphereDiffusivity
    congr 1
    exact Finset.sum_congr rfl fun i _ => key _ _ (tJ i) (isOrth_heatFluxMode i) (hFJ i)
  exact ⟨R, FA, FJ, hR, hFA, hFJ, by rw [eν, eD]; exact h⟩

end HardSphereFluctuations.Proofs.Background.FluxCorrectorsAux
