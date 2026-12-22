-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.EnergySolution
public import HardSphereFluctuations.Lemma62.H1
public import HardSphereFluctuations.Lemma62.AdjointOperators_Final
import HardSphereFluctuations.Lemma62.H2_Proj

@[expose] public section

/-!
# The instantaneous bracket on functions
-/

namespace HardSphereFluctuations.Lemma62.FunctionSolutions

open scoped BigOperators ENNReal
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Spaces
open HardSphereFluctuations.Lemma62.Operators

namespace BracketFunctionsAux

/-! ### Null sets on the collision space -/

/-- A property that holds almost everywhere on phase space holds at all four velocities of almost
every collision. -/
lemma ae_collision {P : Vec3 × Vec3 → Prop} (hP : ∀ᵐ p ∂phM, P p) :
    ∀ᵐ t ∂H3.collM, P t.1 ∧ P (H3.swapT t).1 ∧ P (H3.exchT t).1 ∧ P (H3.exchT (H3.swapT t)).1 := by
  have := sfinite_sphere
  have h1 : ∀ᵐ t ∂H3.collM, P t.1 := Measure.quasiMeasurePreserving_fst.ae hP
  filter_upwards [h1, H3.mp_swapT.quasiMeasurePreserving.ae h1,
    H3.mp_exchT.quasiMeasurePreserving.ae h1,
    (H3.mp_exchT.comp H3.mp_swapT).quasiMeasurePreserving.ae h1] with t a b c d
  exact ⟨a, b, c, d⟩

/-- `Δh` depends only on the class of `h`. -/
lemma pdT_congr {h h' : Vec3 → Vec3 → ℝ}
    (hh : Function.uncurry h =ᵐ[phM] Function.uncurry h') : pdT h =ᵐ[H3.collM] pdT h' := by
  filter_upwards [ae_collision hh] with t ht
  obtain ⟨h1, h2, h3, h4⟩ := ht
  have e1 : h t.1.1 t.1.2 = h' t.1.1 t.1.2 := h1
  have e2 : h t.1.1 (postCollisionV t.1.2 t.2.1 (om t)) =
      h' t.1.1 (postCollisionV t.1.2 t.2.1 (om t)) := h2
  have e3 : h t.1.1 t.2.1 = h' t.1.1 t.2.1 := h3
  have e4 : h t.1.1 (postCollisionVStar t.1.2 t.2.1 (om t)) =
      h' t.1.1 (postCollisionVStar t.1.2 t.2.1 (om t)) := h4
  unfold pdT pairDiff
  rw [e1, e2, e3, e4]

/-- The bracket density on the collision space. -/
lemma bracketDensity_eq (F₀ h k : Vec3 → Vec3 → ℝ) (t : H3.CollT) :
    bracketDensity F₀ h k t = Bk t * F₀ t.1.1 t.1.2 * F₀ t.1.1 t.2.1 * pdT h t * pdT k t := rfl

lemma bracketDensity_congr {F₀ h h' k k' : Vec3 → Vec3 → ℝ}
    (hh : Function.uncurry h =ᵐ[phM] Function.uncurry h')
    (hk : Function.uncurry k =ᵐ[phM] Function.uncurry k') :
    bracketDensity F₀ h k =ᵐ[H3.collM] bracketDensity F₀ h' k' := by
  filter_upwards [pdT_congr hh, pdT_congr hk] with t h1 h2
  rw [bracketDensity_eq, bracketDensity_eq, h1, h2]

/-- Almost everywhere equality on the collision space, one variable after the other. -/
lemma ae_iterated {f g : H3.CollT → ℝ} (hfg : f =ᵐ[H3.collM] g) :
    ∀ᵐ x ∂(volume : Measure Vec3), ∀ᵐ v ∂(volume : Measure Vec3), ∀ᵐ w ∂(volume : Measure Vec3),
      ∀ᵐ ω ∂sphereMeasure3, f ((x, v), (w, ω)) = g ((x, v), (w, ω)) := by
  have := H3.sphere_finite
  have h1 : ∀ᵐ p ∂phM, ∀ᵐ q ∂vsM, f (p, q) = g (p, q) := Measure.ae_ae_of_ae_prod hfg
  filter_upwards [Measure.ae_ae_of_ae_prod h1] with x hx
  filter_upwards [hx] with v hv
  exact Measure.ae_ae_of_ae_prod hv

/-- The iterated integral of a function on the collision space depends only on its class. -/
lemma iterated_integral_congr {f g : H3.CollT → ℝ} (hfg : f =ᵐ[H3.collM] g) :
    (∫ x : Vec3, ∫ v : Vec3, ∫ w : Vec3, ∫ ω : UnitSphere3, f ((x, v), (w, ω)) ∂sphereMeasure3) =
      ∫ x : Vec3, ∫ v : Vec3, ∫ w : Vec3, ∫ ω : UnitSphere3, g ((x, v), (w, ω)) ∂sphereMeasure3 := by
  refine integral_congr_ae ((ae_iterated hfg).mono fun x hx => ?_)
  refine integral_congr_ae (hx.mono fun v hv => ?_)
  refine integral_congr_ae (hv.mono fun w hw => ?_)
  exact integral_congr_ae hw

/-- The bracket is the iterated integral of its density. -/
lemma instantBracket_eq (κ : ℝ) (F₀ h k : Vec3 → Vec3 → ℝ) :
    instantBracket κ F₀ h k = (1 / (2 * κ ^ 2)) *
      ∫ x : Vec3, ∫ v : Vec3, ∫ w : Vec3, ∫ ω : UnitSphere3,
        bracketDensity F₀ h k ((x, v), (w, ω)) ∂sphereMeasure3 := rfl

/-! ### Finite weighted norms -/

lemma measurable_projOrthXV {h : Vec3 → Vec3 → ℝ} (hh : Measurable (Function.uncurry h)) :
    Measurable (Function.uncurry (projOrthXV h)) :=
  hh.sub (H2.measurable_projInvariantsXV hh)

/-- A finite squared norm is a convergent integral. -/
lemma integrable_of_weightedSqNorm {W : Vec3 → ℝ} (hW : NiceW W) {h : Vec3 → Vec3 → ℝ}
    (hh : Measurable (Function.uncurry h)) (hfin : weightedSqNorm W h < ⊤) :
    Integrable (fun p : Vec3 × Vec3 => W p.2 * h p.1 p.2 ^ 2) phM := by
  have hm : Measurable fun p : Vec3 × Vec3 => W p.2 * h p.1 p.2 ^ 2 :=
    (measurable_weight hW.cont).mul (hh.pow_const 2)
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun p => mul_nonneg (hW.pos _).le (sq_nonneg _))]
  exact hfin

/-- The squared norm in `[0, ∞]` is the integral when that converges. -/
lemma ofReal_integral_eq_weightedSqNorm {W : Vec3 → ℝ} (hW : NiceW W) {h : Vec3 → Vec3 → ℝ}
    (hI : Integrable (fun p : Vec3 × Vec3 => W p.2 * h p.1 p.2 ^ 2) phM) :
    ENNReal.ofReal (∫ p : Vec3 × Vec3, W p.2 * h p.1 p.2 ^ 2 ∂phM) = weightedSqNorm W h :=
  ofReal_integral_eq_lintegral_ofReal hI
    (ae_of_all _ fun _ => mul_nonneg (hW.pos _).le (sq_nonneg _))

/-! ### Absolute convergence of the bracket -/

/-- `Δh = Δ Q h`. -/
lemma pdT_projOrth (h : Vec3 → Vec3 → ℝ) (t : H3.CollT) : pdT h t = pdT (projOrthXV h) t := by
  have h0 := pdT_proj h t
  unfold pdT pairDiff projInvariantsXV at h0
  unfold pdT pairDiff projOrthXV projOrth
  linarith

/-- `W W_* B |Δu|²` is integrable for `u ∈ V_W`. -/
lemma integrable_pdT_sq {W : Vec3 → ℝ} (hW : CollW W) {U : Vec3 → Vec3 → ℝ}
    (hU : Measurable (Function.uncurry U))
    (hI : Integrable (fun p : Vec3 × Vec3 => collisionFreq p.2 * W p.2 * U p.1 p.2 ^ 2) phM) :
    Integrable (fun t : H3.CollT => W t.1.2 * W t.2.1 * Bk t * pdT U t ^ 2) H3.collM := by
  have hL : MemLp (Function.uncurry U) 2 (phaseMeasureW fun v => collisionFreq v * W v) :=
    (memLp_phW hW.nice.cont hW.nice.pos hU).mpr hI
  have hu : ((hL.toLp _ : VW W) : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => U p.1 p.2 :=
    ae_of_phW hW.nice.cont hW.nice.pos hL.coeFn_toLp
  refine (Lp.memLp (DL hW (hL.toLp _))).integrable_sq.congr ?_
  filter_upwards [DL_coe_of hW hu] with t ht
  have h0 : 0 ≤ W t.1.2 * W t.2.1 * Bk t :=
    mul_nonneg (mul_pos (hW.pos _) (hW.pos _)).le (Bk_nn t)
  rw [ht, mul_pow, rD, Real.sq_sqrt h0]

lemma measurable_bracketDensity {F₀ h k : Vec3 → Vec3 → ℝ} (hF : Measurable (Function.uncurry F₀))
    (hh : Measurable (Function.uncurry h)) (hk : Measurable (Function.uncurry k)) :
    Measurable (bracketDensity F₀ h k) := by
  have h1 : Measurable fun t : H3.CollT => F₀ t.1.1 t.1.2 := hF.comp measurable_fst
  have h2 : Measurable fun t : H3.CollT => F₀ t.1.1 t.2.1 :=
    hF.comp ((continuous_fst.comp continuous_fst).prodMk cont_vs).measurable
  exact (((continuous_Bk.measurable.mul h1).mul h2).mul (measurable_pdT hh)).mul (measurable_pdT hk)

lemma abs_bracketDensity_le {C_F : ℝ} (hCF : 0 ≤ C_F) {F₀ : Vec3 → Vec3 → ℝ}
    (hF : ∀ x v, 0 ≤ F₀ x v ∧ F₀ x v ≤ C_F * halfMaxwellian v) (h : Vec3 → Vec3 → ℝ)
    (t : H3.CollT) :
    ‖bracketDensity F₀ h h t‖ ≤ C_F ^ 2 *
      (halfMaxwellian t.1.2 * halfMaxwellian t.2.1 * Bk t * pdT (projOrthXV h) t ^ 2) := by
  obtain ⟨h1, h2⟩ := hF t.1.1 t.1.2
  obtain ⟨h3, h4⟩ := hF t.1.1 t.2.1
  have hB := Bk_nn t
  have hD : 0 ≤ Bk t * pdT (projOrthXV h) t ^ 2 := mul_nonneg hB (sq_nonneg _)
  have e : bracketDensity F₀ h h t =
      F₀ t.1.1 t.1.2 * F₀ t.1.1 t.2.1 * (Bk t * pdT (projOrthXV h) t ^ 2) := by
    rw [bracketDensity_eq, pdT_projOrth h t]; ring
  rw [e, Real.norm_of_nonneg (mul_nonneg (mul_nonneg h1 h3) hD)]
  calc F₀ t.1.1 t.1.2 * F₀ t.1.1 t.2.1 * (Bk t * pdT (projOrthXV h) t ^ 2)
      ≤ (C_F * halfMaxwellian t.1.2) * (C_F * halfMaxwellian t.2.1) *
          (Bk t * pdT (projOrthXV h) t ^ 2) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul h2 h4 h3 (mul_nonneg hCF (halfMaxwellian_pos _).le)) hD
    _ = _ := by ring

lemma integrable_bracketDensity {C_F : ℝ} (hCF : 0 ≤ C_F) {F₀ h : Vec3 → Vec3 → ℝ}
    (hFm : Measurable (Function.uncurry F₀)) (hh : Measurable (Function.uncurry h))
    (hF : ∀ x v, 0 ≤ F₀ x v ∧ F₀ x v ≤ C_F * halfMaxwellian v)
    (hI : Integrable (fun p : Vec3 × Vec3 =>
      collisionFreq p.2 * halfMaxwellian p.2 * projOrthXV h p.1 p.2 ^ 2) phM) :
    Integrable (bracketDensity F₀ h h) H3.collM :=
  ((integrable_pdT_sq collW_h (measurable_projOrthXV hh) hI).const_mul (C_F ^ 2)).mono'
    (measurable_bracketDensity hFm hh hh).aestronglyMeasurable
    (ae_of_all _ (abs_bracketDensity_le hCF hF h))

end BracketFunctionsAux

open BracketFunctionsAux

/-- The bracket depends only on the classes of the two functions. -/
theorem instantBracket_congr {κ : ℝ} {F₀ h h' k k' : Vec3 → Vec3 → ℝ}
    (hh : Function.uncurry h =ᵐ[phM] Function.uncurry h')
    (hk : Function.uncurry k =ᵐ[phM] Function.uncurry k') :
    instantBracket κ F₀ h k = instantBracket κ F₀ h' k' := by
  rw [instantBracket_eq, instantBracket_eq,
    iterated_integral_congr (bracketDensity_congr (F₀ := F₀) hh hk)]

/-- The bracket bound in (6.9) for a function with `Q h ∈ V_ϖ`, with the absolute convergence of the
collision integral. -/
theorem bracket_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (κ C_F : ℝ), 0 < κ → 0 ≤ C_F → ∀ F₀ h : Vec3 → Vec3 → ℝ,
      Measurable (Function.uncurry F₀) → Measurable (Function.uncurry h) →
      (∀ x v, 0 ≤ F₀ x v ∧ F₀ x v ≤ C_F * halfMaxwellian v) →
      weightedSqNorm (fun v => collisionFreq v * halfMaxwellian v) (projOrthXV h) < ⊤ →
      Integrable (bracketDensity F₀ h h) (phaseVol.prod ((volume : Measure Vec3).prod sphereMeasure3)) ∧
        ENNReal.ofReal (instantBracket κ F₀ h h) ≤ ENNReal.ofReal (C * C_F ^ 2 * (κ ^ 2)⁻¹) *
          weightedSqNorm (fun v => collisionFreq v * halfMaxwellian v) (projOrthXV h) := by
  obtain ⟨C, hC, hb⟩ := H1.instantaneous_bracket_Vvarpi_bound
  refine ⟨C, hC, fun κ C_F hκ hCF F₀ h hFm hh hF hfin => ?_⟩
  have hI := integrable_of_weightedSqNorm collW_h.nice (measurable_projOrthXV hh) hfin
  refine ⟨integrable_bracketDensity hCF hFm hh hF hI, ?_⟩
  rw [← ofReal_integral_eq_weightedSqNorm collW_h.nice hI, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (hb κ C_F hκ hCF F₀ h hFm hh hF hI)

/-- The covariance formula depends only on the classes of the evolutions. -/
theorem evolutionCov_congr {κ : ℝ} {F : ℝ → Vec3 → Vec3 → ℝ}
    {U U' : ℝ × (Vec3 → Vec3 → ℝ) → ℝ → Vec3 → Vec3 → ℝ} {p q : ℝ × (Vec3 → Vec3 → ℝ)}
    (hp0 : 0 ≤ p.1) (hq0 : 0 ≤ q.1)
    (hp : ∀ s ∈ Set.Icc (0 : ℝ) p.1, Function.uncurry (U p s) =ᵐ[phM] Function.uncurry (U' p s))
    (hq : ∀ s ∈ Set.Icc (0 : ℝ) q.1, Function.uncurry (U q s) =ᵐ[phM] Function.uncurry (U' q s)) :
    evolutionCov κ F U p q = evolutionCov κ F U' p q := by
  unfold evolutionCov
  congr 1
  · refine integral_congr_ae ?_
    filter_upwards [hp 0 ⟨le_rfl, hp0⟩, hq 0 ⟨le_rfl, hq0⟩] with z h1 h2
    have h1' : U p 0 z.1 z.2 = U' p 0 z.1 z.2 := h1
    have h2' : U q 0 z.1 z.2 = U' q 0 z.1 z.2 := h2
    rw [h1', h2']
  · refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    exact instantBracket_congr (hp r ⟨hr.1.le, hr.2.le.trans (min_le_left _ _)⟩)
      (hq r ⟨hr.1.le, hr.2.le.trans (min_le_right _ _)⟩)

end HardSphereFluctuations.Lemma62.FunctionSolutions
