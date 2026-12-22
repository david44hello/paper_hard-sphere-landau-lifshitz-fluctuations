-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.AdjointOperators_Ops
public import HardSphereFluctuations.Lemma62.AdjointOperators_Diff
import HardSphereFluctuations.Lemma62.H2_Basic
import Mathlib.Tactic

@[expose] public section

/-!
The shear isometries on `HW` / `HW1` and multiplication by `ϖ`, with their
representatives and their action on the smooth core.
-/

namespace HardSphereFluctuations.Lemma62.Operators

open scoped BigOperators ENNReal
open MeasureTheory Set HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Spaces

/-! ### The shear -/

/-- The shear `(x, v) ↦ (x - c v, v)`. -/
noncomputable def shF (c : ℝ) : C(Vec3 × Vec3, Vec3 × Vec3) :=
  ⟨fun p => (p.1 - c • p.2, p.2), by fun_prop⟩

@[simp] lemma shF_apply (c : ℝ) (p : Vec3 × Vec3) : shF c p = (p.1 - c • p.2, p.2) := rfl

lemma mp_shF_phM (c : ℝ) : MeasurePreserving (shF c) phM phM := by
  have hm : Measurable (Function.uncurry fun (v x : Vec3) => x - c • v) := by
    change Measurable (fun p : Vec3 × Vec3 => p.2 - c • p.1); fun_prop
  have h1 : MeasurePreserving (fun p : Vec3 × Vec3 => (p.1, p.2 - c • p.1)) phM phM :=
    MeasurePreserving.skew_product (MeasurePreserving.id _) hm
      (ae_of_all _ fun v => (measurePreserving_sub_right (volume : Measure Vec3) (c • v)).map_eq)
  exact Measure.measurePreserving_swap.comp (h1.comp Measure.measurePreserving_swap)

lemma mp_shF {W : Vec3 → ℝ} (hW : Continuous W) (c : ℝ) :
    MeasurePreserving (shF c) (phaseMeasureW W) (phaseMeasureW W) := by
  refine ⟨(shF c).continuous.measurable, ?_⟩
  ext s hs
  have hm := (shF c).continuous.measurable
  rw [Measure.map_apply hm hs, phaseMeasureW, withDensity_apply _ (hm hs), withDensity_apply _ hs]
  exact (mp_shF_phM c).setLIntegral_comp_preimage hs (measurable_weight hW).ennreal_ofReal

lemma continuous_shF : Continuous shF := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  change Continuous fun q : ℝ × (Vec3 × Vec3) => (q.2.1 - q.1 • q.2.2, q.2.2)
  fun_prop

section shear

variable {W : Vec3 → ℝ} (hW : Continuous W)

/-- Composition with the shear on `HW W`. -/
noncomputable def shL (c : ℝ) : HW W →L[ℝ] HW W :=
  (Lp.compMeasurePreservingₗᵢ ℝ (shF c) (mp_shF hW c)).toContinuousLinearMap

lemma shL_coe (c : ℝ) (u : HW W) :
    (shL hW c u : Vec3 × Vec3 → ℝ) =ᵐ[phaseMeasureW W]
      fun p => (u : Vec3 × Vec3 → ℝ) (p.1 - c • p.2, p.2) :=
  Lp.coeFn_compMeasurePreserving u (mp_shF hW c)

lemma shL_norm (c : ℝ) (u : HW W) : ‖shL hW c u‖ = ‖u‖ :=
  (Lp.compMeasurePreservingₗᵢ ℝ (shF c) (mp_shF hW c)).norm_map u

lemma shL_shL (c d : ℝ) (u : HW W) : shL hW c (shL hW d u) = shL hW (c + d) u := by
  refine Lp.ext ?_
  filter_upwards [shL_coe hW c (shL hW d u), shL_coe hW (c + d) u,
    (mp_shF hW c).quasiMeasurePreserving.ae (shL_coe hW d u)] with p h1 h2 h3
  rw [h1, h2]
  rw [shF_apply] at h3
  rw [h3]
  congr 2
  rw [add_smul]; exact sub_sub _ _ _

lemma shL_zero (u : HW W) : shL hW 0 u = u := by
  refine Lp.ext ?_
  filter_upwards [shL_coe hW 0 u] with p h1
  rw [h1]; simp

lemma shL_neg_cancel (c : ℝ) (u : HW W) : shL hW (-c) (shL hW c u) = u := by
  rw [shL_shL, neg_add_cancel, shL_zero]

lemma shL_cancel_neg (c : ℝ) (u : HW W) : shL hW c (shL hW (-c) u) = u := by
  rw [shL_shL, add_neg_cancel, shL_zero]

lemma shL_continuous (u : HW W) : Continuous fun c => shL hW c u := by
  have : IsFiniteMeasureOnCompacts (phaseMeasureW W) := isFiniteMeasureOnCompacts_phaseMeasureW W hW
  exact Continuous.compMeasurePreservingLp (f := fun _ : ℝ => u) (g := shF) continuous_const
    continuous_shF (mp_shF hW) (by norm_num)

/-- The shear as an isometric equivalence of `HW W`. -/
noncomputable def shE (c : ℝ) : HW W ≃ₗᵢ[ℝ] HW W where
  toLinearEquiv := LinearEquiv.ofLinearMap (shL hW c : HW W →ₗ[ℝ] HW W) (shL hW (-c) : HW W →ₗ[ℝ] HW W)
    (LinearMap.ext fun u => shL_cancel_neg hW c u) (LinearMap.ext fun u => shL_neg_cancel hW c u)
  norm_map' := fun u => shL_norm hW c u

lemma shE_apply (c : ℝ) (u : HW W) : shE hW c u = shL hW c u := rfl

/-- The sheared smooth-core function. -/
noncomputable def coreShift (c : ℝ) (f : SmoothCore) : SmoothCore where
  fn := fun p => f.fn (p.1 - c • p.2, p.2)
  contDiff := f.contDiff.comp (by fun_prop)
  compactSupport := by
    let hEquiv : Homeomorph (Vec3 × Vec3) (Vec3 × Vec3) :=
      { toFun := fun p => (p.1 - c • p.2, p.2)
        invFun := fun p => (p.1 + c • p.2, p.2)
        left_inv := fun p => by simp
        right_inv := fun p => by simp
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    exact f.compactSupport.comp_homeomorph hEquiv

lemma gradX_coreShift (c : ℝ) (f : SmoothCore) (j : Fin 3) (x v : Vec3) :
    gradX (fun y u => (coreShift c f).fn (y, u)) j x v =
      gradX (fun y u => f.fn (y, u)) j (x - c • v) v := by
  change fderiv ℝ (fun y : Vec3 => f.fn (y - c • v, v)) x _ = _
  rw [fderiv_comp_sub (f := fun y : Vec3 => f.fn (y, v))]
  rfl

lemma ambL_shL_smooth (c : ℝ) (f : SmoothCore) :
    ambL (shL hW c) (smoothEmbed W hW f) = smoothEmbed W hW (coreShift c f) := by
  refine amb_ext ?_ fun j => ?_
  · rw [comp0_ambL, comp0_smoothEmbed, comp0_smoothEmbed]
    refine Lp.ext ?_
    filter_upwards [shL_coe hW c ((f.memLp_phaseMeasureW W hW).toLp f.fn),
      (mp_shF hW c).quasiMeasurePreserving.ae (f.memLp_phaseMeasureW W hW).coeFn_toLp,
      ((coreShift c f).memLp_phaseMeasureW W hW).coeFn_toLp] with p h1 h2 h3
    rw [h1, h3]
    exact h2
  · rw [compG_ambL, compG_smoothEmbed, compG_smoothEmbed]
    refine Lp.ext ?_
    filter_upwards [shL_coe hW c ((f.gradX_memLp_phaseMeasureW W hW j).toLp _),
      (mp_shF hW c).quasiMeasurePreserving.ae (f.gradX_memLp_phaseMeasureW W hW j).coeFn_toLp,
      ((coreShift c f).gradX_memLp_phaseMeasureW W hW j).coeFn_toLp] with p h1 h2 h3
    rw [h1, h3, gradX_coreShift]
    exact h2

lemma ambL_shL_mem (c : ℝ) (f : SmoothCore) :
    ambL (shL hW c) (smoothEmbed W hW f) ∈ HW1Submodule W hW := by
  rw [ambL_shL_smooth]; exact (sE W hW _).2

/-- The shear on `HW1 W`. -/
noncomputable def sh1L (c : ℝ) : HW1 W hW →L[ℝ] HW1 W hW :=
  hw1L (ambL (shL hW c)) (ambL_shL_mem hW c)

lemma sh1L_val (c : ℝ) (u : HW1 W hW) : (sh1L hW c u).1 = ambL (shL hW c) u.1 := rfl

lemma sh1L_sE (c : ℝ) (f : SmoothCore) : sh1L hW c (sE W hW f) = sE W hW (coreShift c f) :=
  Subtype.ext (ambL_shL_smooth hW c f)

lemma sh1L_norm (c : ℝ) (u : HW1 W hW) : ‖sh1L hW c u‖ = ‖u‖ := by
  have h : ‖ambL (shL hW c) u.1‖ ^ 2 = ‖u.1‖ ^ 2 := by
    rw [amb_norm_sq, amb_norm_sq u.1]
    simp only [comp0_ambL, compG_ambL, shL_norm]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

lemma sh1L_neg_cancel (c : ℝ) (u : HW1 W hW) : sh1L hW (-c) (sh1L hW c u) = u :=
  Subtype.ext (amb_ext (shL_neg_cancel hW c _) fun _ => shL_neg_cancel hW c _)

lemma sh1L_cancel_neg (c : ℝ) (u : HW1 W hW) : sh1L hW c (sh1L hW (-c) u) = u :=
  Subtype.ext (amb_ext (shL_cancel_neg hW c _) fun _ => shL_cancel_neg hW c _)

lemma amb_continuous {X : Type*} [TopologicalSpace X] {F : X → HW1Ambient W}
    (h0 : Continuous fun x => comp0 W (F x)) (hj : ∀ j, Continuous fun x => compG W j (F x)) :
    Continuous F := by
  have h1 : Continuous fun x => (comp0 W (F x), WithLp.toLp 2 fun j => compG W j (F x)) :=
    h0.prodMk ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => HW W)).comp (continuous_pi hj))
  exact (WithLp.prod_continuous_toLp 2 (HW W) (PiLp 2 (fun _ : Fin 3 => HW W))).comp h1

lemma sh1L_continuous (u : HW1 W hW) : Continuous fun c => sh1L hW c u :=
  Continuous.subtype_mk (amb_continuous (shL_continuous hW _) fun _ => shL_continuous hW _) _

/-- The shear as an isometric equivalence of `HW1 W`. -/
noncomputable def sh1E (c : ℝ) : HW1 W hW ≃ₗᵢ[ℝ] HW1 W hW where
  toLinearEquiv := LinearEquiv.ofLinearMap (sh1L hW c : HW1 W hW →ₗ[ℝ] HW1 W hW)
    (sh1L hW (-c) : HW1 W hW →ₗ[ℝ] HW1 W hW)
    (LinearMap.ext fun u => sh1L_cancel_neg hW c u) (LinearMap.ext fun u => sh1L_neg_cancel hW c u)
  norm_map' := fun u => sh1L_norm hW c u

end shear

/-! ### Representatives of the embeddings -/

section embed

variable {W₁ W₂ : Vec3 → ℝ} {C : ℝ}

lemma lpEmbed_coe (hW₁ : Continuous W₁) (hW₂ : Continuous W₂)
    (h1 : ∀ v, 0 < W₁ v) (h2 : ∀ v, 0 < W₂ v) (hC : 0 ≤ C) (hle : ∀ v, W₂ v ≤ C * W₁ v)
    (u : HW W₁) : (lpEmbed hW₁ hW₂ h1 h2 hC hle u : Vec3 × Vec3 → ℝ) =ᵐ[phM] u :=
  ae_of_phW hW₂ h2 (MemLp.coeFn_toLp (memLp_phaseMeasureW_mono hC hle (Lp.memLp u)).1)

lemma hw1Embed_comp0 (hW₁ : Continuous W₁) (hW₂ : Continuous W₂)
    (h1 : ∀ v, 0 < W₁ v) (h2 : ∀ v, 0 < W₂ v) (hC : 0 ≤ C) (hle : ∀ v, W₂ v ≤ C * W₁ v)
    (u : HW1 W₁ hW₁) : (comp0 W₂ (hw1Embed hW₁ hW₂ h1 h2 hC hle u).1 : Vec3 × Vec3 → ℝ)
      =ᵐ[phM] comp0 W₁ u.1 := lpEmbed_coe hW₁ hW₂ h1 h2 hC hle (comp0 W₁ u.1)

lemma hw1Embed_compG (hW₁ : Continuous W₁) (hW₂ : Continuous W₂)
    (h1 : ∀ v, 0 < W₁ v) (h2 : ∀ v, 0 < W₂ v) (hC : 0 ≤ C) (hle : ∀ v, W₂ v ≤ C * W₁ v)
    (u : HW1 W₁ hW₁) (j : Fin 3) :
    (compG W₂ j (hw1Embed hW₁ hW₂ h1 h2 hC hle u).1 : Vec3 × Vec3 → ℝ)
      =ᵐ[phM] compG W₁ j u.1 := lpEmbed_coe hW₁ hW₂ h1 h2 hC hle (compG W₁ j u.1)

/-- Equality of classes from equality of representatives `dx dv`-a.e. -/
lemma HW_ext {W : Vec3 → ℝ} {u w : HW W} (h : (u : Vec3 × Vec3 → ℝ) =ᵐ[phM] w) : u = w :=
  Lp.ext (ae_to_phW W h)

end embed

lemma ι_varpi_comp0 (u : Vvarpi1) : (comp0 _ (ι_varpi u).1 : Vec3 × Vec3 → ℝ) =ᵐ[phM] comp0 _ u.1 :=
  hw1Embed_comp0 _ _ _ _ _ _ u

lemma ι_varpi_compG (u : Vvarpi1) (j : Fin 3) :
    (compG _ j (ι_varpi u).1 : Vec3 × Vec3 → ℝ) =ᵐ[phM] compG _ j u.1 :=
  hw1Embed_compG _ _ _ _ _ _ u j

lemma ι_M_comp0 (u : VM1) : (comp0 _ (ι_M u).1 : Vec3 × Vec3 → ℝ) =ᵐ[phM] comp0 _ u.1 :=
  hw1Embed_comp0 _ _ _ _ _ _ u

lemma ι_M_compG (u : VM1) (j : Fin 3) :
    (compG _ j (ι_M u).1 : Vec3 × Vec3 → ℝ) =ᵐ[phM] compG _ j u.1 :=
  hw1Embed_compG _ _ _ _ _ _ u j

lemma j_comp0 (u : Hvarpi1) : (comp0 _ (j_varpi_to_M u).1 : Vec3 × Vec3 → ℝ) =ᵐ[phM] comp0 _ u.1 :=
  hw1Embed_comp0 _ _ _ _ _ _ u

lemma j_compG (u : Hvarpi1) (j : Fin 3) :
    (compG _ j (j_varpi_to_M u).1 : Vec3 × Vec3 → ℝ) =ᵐ[phM] compG _ j u.1 :=
  hw1Embed_compG _ _ _ _ _ _ u j

lemma jV_comp0 (u : Vvarpi1) : (comp0 _ (jV_varpi_to_M u).1 : Vec3 × Vec3 → ℝ) =ᵐ[phM] comp0 _ u.1 :=
  hw1Embed_comp0 _ _ _ _ _ _ u

lemma jV_compG (u : Vvarpi1) (j : Fin 3) :
    (compG _ j (jV_varpi_to_M u).1 : Vec3 × Vec3 → ℝ) =ᵐ[phM] compG _ j u.1 :=
  hw1Embed_compG _ _ _ _ _ _ u j

lemma ι0_coe (u : Vvarpi) : (ι0_varpi u : Vec3 × Vec3 → ℝ) =ᵐ[phM] u := by
  unfold ι0_varpi
  exact lpEmbed_coe _ _ _ _ _ _ u

/-! ### Multiplication by `ϖ` -/

lemma contDiff_varpi : ContDiff ℝ 1 halfMaxwellian := by
  have heq : halfMaxwellian = fun v : Vec3 =>
      Real.sqrt ((2 * Real.pi) ^ (-(3 : ℝ) / 2)) * Real.exp (-(normSq3 v) / 4) := by
    funext v
    exact H3.halfMaxwellian_eq v
  rw [heq]
  unfold normSq3 dot3
  fun_prop

/-- `ϖ · f` in the smooth core. -/
noncomputable def coreMul (f : SmoothCore) : SmoothCore where
  fn := fun p => halfMaxwellian p.2 * f.fn p
  contDiff := (contDiff_varpi.comp contDiff_snd).mul f.contDiff
  compactSupport := f.compactSupport.mul_left

lemma gradX_coreMul (f : SmoothCore) (j : Fin 3) (x v : Vec3) :
    gradX (fun y u => (coreMul f).fn (y, u)) j x v =
      halfMaxwellian v * gradX (fun y u => f.fn (y, u)) j x v := by
  rw [gradX_eq_of_hasFDerivAt (h := fun y u => (coreMul f).fn (y, u))
    ((hasFDerivAt_core f x v).const_mul (halfMaxwellian v)) j, gradX_core]
  rfl

lemma wcomp_mul {W₁ W₂ : Vec3 → ℝ} (hW₁ : Continuous W₁) (h1 : ∀ v, 0 < W₁ v) (hW₂ : Continuous W₂)
    (h2 : ∀ v, 0 < W₂ v) (hle : ∀ v, halfMaxwellian v ^ 2 * W₂ v ≤ W₁ v) :
    WComp W₁ (phaseMeasureW W₂) (fun p : Vec3 × Vec3 => halfMaxwellian p.2) id 1 where
  hρ := measurable_weight continuous_halfMaxwellian
  hΘ := ⟨measurable_id, by
    rw [Measure.map_id]; exact (phaseMeasureW_ac W₂).trans (phM_ac hW₁ h1)⟩
  bound := fun f hf => by
    have hm : Measurable fun p : Vec3 × Vec3 => ENNReal.ofReal (halfMaxwellian p.2 ^ 2) * f (id p) :=
      ((measurable_weight continuous_halfMaxwellian).pow_const 2).ennreal_ofReal.mul hf
    rw [lintegral_phW hW₂ _ hm, lintegral_phW hW₁ _ hf, ENNReal.ofReal_one, one_mul]
    refine lintegral_mono fun p => ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (h2 _).le]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    rw [mul_comm]; exact hle p.2

section mul

variable {W₁ W₂ : Vec3 → ℝ} (hW₁ : Continuous W₁) (h1 : ∀ v, 0 < W₁ v) (hW₂ : Continuous W₂)
    (h2 : ∀ v, 0 < W₂ v) (hle : ∀ v, halfMaxwellian v ^ 2 * W₂ v ≤ W₁ v)

/-- Multiplication by `ϖ` from `HW W₁` to `HW W₂`. -/
noncomputable def mulL : HW W₁ →L[ℝ] HW W₂ := wcompL (wcomp_mul hW₁ h1 hW₂ h2 hle)

lemma mulL_coe (u : HW W₁) : (mulL hW₁ h1 hW₂ h2 hle u : Vec3 × Vec3 → ℝ) =ᵐ[phM]
    fun p => halfMaxwellian p.2 * (u : Vec3 × Vec3 → ℝ) p :=
  ae_of_phW hW₂ h2 (wcompL_coe _ u)

lemma ambL_mulL_smooth (f : SmoothCore) :
    ambL (mulL hW₁ h1 hW₂ h2 hle) (smoothEmbed W₁ hW₁ f) = smoothEmbed W₂ hW₂ (coreMul f) := by
  refine amb_ext ?_ fun j => ?_
  · rw [comp0_ambL, comp0_smoothEmbed, comp0_smoothEmbed]
    refine HW_ext ?_
    filter_upwards [mulL_coe hW₁ h1 hW₂ h2 hle ((f.memLp_phaseMeasureW W₁ hW₁).toLp f.fn),
      ae_of_phW hW₁ h1 (f.memLp_phaseMeasureW W₁ hW₁).coeFn_toLp,
      ae_of_phW hW₂ h2 ((coreMul f).memLp_phaseMeasureW W₂ hW₂).coeFn_toLp] with p e1 e2 e3
    rw [e1, e2, e3]; rfl
  · rw [compG_ambL, compG_smoothEmbed, compG_smoothEmbed]
    refine HW_ext ?_
    filter_upwards [mulL_coe hW₁ h1 hW₂ h2 hle ((f.gradX_memLp_phaseMeasureW W₁ hW₁ j).toLp _),
      ae_of_phW hW₁ h1 (f.gradX_memLp_phaseMeasureW W₁ hW₁ j).coeFn_toLp,
      ae_of_phW hW₂ h2 ((coreMul f).gradX_memLp_phaseMeasureW W₂ hW₂ j).coeFn_toLp] with p e1 e2 e3
    rw [e1, e2, e3, gradX_coreMul]

/-- Multiplication by `ϖ` from `HW1 W₁` to `HW1 W₂`. -/
noncomputable def mul1L : HW1 W₁ hW₁ →L[ℝ] HW1 W₂ hW₂ :=
  hw1L (ambL (mulL hW₁ h1 hW₂ h2 hle)) (fun f => by
    rw [ambL_mulL_smooth]; exact (sE W₂ hW₂ _).2)

lemma mul1L_sE (f : SmoothCore) :
    mul1L hW₁ h1 hW₂ h2 hle (sE W₁ hW₁ f) = sE W₂ hW₂ (coreMul f) :=
  Subtype.ext (ambL_mulL_smooth hW₁ h1 hW₂ h2 hle f)

lemma mul1L_comp0 (u : HW1 W₁ hW₁) :
    (comp0 W₂ (mul1L hW₁ h1 hW₂ h2 hle u).1 : Vec3 × Vec3 → ℝ) =ᵐ[phM]
      fun p => halfMaxwellian p.2 * (comp0 W₁ u.1 : Vec3 × Vec3 → ℝ) p :=
  mulL_coe hW₁ h1 hW₂ h2 hle _

lemma mul1L_compG (u : HW1 W₁ hW₁) (j : Fin 3) :
    (compG W₂ j (mul1L hW₁ h1 hW₂ h2 hle u).1 : Vec3 × Vec3 → ℝ) =ᵐ[phM]
      fun p => halfMaxwellian p.2 * (compG W₁ j u.1 : Vec3 × Vec3 → ℝ) p :=
  mulL_coe hW₁ h1 hW₂ h2 hle _

end mul

lemma freqM_pos (v : Vec3) : 0 < collisionFreq v * unitMaxwellian v :=
  mul_pos (collisionFreq_pos v) (unitMaxwellian_pos v)

lemma freqh_pos (v : Vec3) : 0 < collisionFreq v * halfMaxwellian v :=
  mul_pos (collisionFreq_pos v) (halfMaxwellian_pos v)

lemma hM_cube_le (v : Vec3) : halfMaxwellian v ^ 2 * halfMaxwellian v ≤ unitMaxwellian v := by
  rw [halfMaxwellian_sq]
  exact mul_le_of_le_one_right (unitMaxwellian_pos v).le (H2.hM_le_one v)

/-- `ϖ · : V_M^1 → V_ϖ^1`. -/
noncomputable def mulV1 : VM1 →L[ℝ] Vvarpi1 :=
  mul1L continuous_freq_mul_unitMaxwellian freqM_pos continuous_freq_mul_halfMaxwellian freqh_pos
    (fun v => by
      have := mul_le_mul_of_nonneg_left (hM_cube_le v) (collisionFreq_pos v).le
      linarith)

/-- `ϖ · : H_M^1 → H_ϖ^1`. -/
noncomputable def mulH1 : HM1 →L[ℝ] Hvarpi1 :=
  mul1L continuous_unitMaxwellian unitMaxwellian_pos continuous_halfMaxwellian halfMaxwellian_pos
    hM_cube_le

lemma inner_varpi_M {a b : Hvarpi} {a' b' : HW unitMaxwellian}
    (ha : (a' : Vec3 × Vec3 → ℝ) =ᵐ[phM] a)
    (hb : (b : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => halfMaxwellian p.2 * (b' : Vec3 × Vec3 → ℝ) p) :
    inner ℝ a b = inner ℝ a' b' := by
  rw [inner_HW continuous_halfMaxwellian halfMaxwellian_pos,
    inner_HW continuous_unitMaxwellian unitMaxwellian_pos]
  refine integral_congr_ae ?_
  filter_upwards [ha, hb] with p h1 h2
  rw [h1, h2, ← halfMaxwellian_sq]; ring

lemma ι_mulV1 (w : VM1) : ι_varpi (mulV1 w) = mulH1 (ι_M w) := by
  refine Subtype.ext (amb_ext (HW_ext ?_) fun j => HW_ext ?_)
  · filter_upwards [ι_varpi_comp0 (mulV1 w), mul1L_comp0 continuous_freq_mul_unitMaxwellian freqM_pos
      continuous_freq_mul_halfMaxwellian freqh_pos _ w, mul1L_comp0 continuous_unitMaxwellian
      unitMaxwellian_pos continuous_halfMaxwellian halfMaxwellian_pos hM_cube_le (ι_M w),
      ι_M_comp0 w] with p e1 e2 e3 e4
    exact e1.trans (e2.trans ((congrArg _ e4.symm).trans e3.symm))
  · filter_upwards [ι_varpi_compG (mulV1 w) j, mul1L_compG continuous_freq_mul_unitMaxwellian
      freqM_pos continuous_freq_mul_halfMaxwellian freqh_pos _ w j,
      mul1L_compG continuous_unitMaxwellian unitMaxwellian_pos continuous_halfMaxwellian
      halfMaxwellian_pos hM_cube_le (ι_M w) j, ι_M_compG w j] with p e1 e2 e3 e4
    exact e1.trans (e2.trans ((congrArg _ e4.symm).trans e3.symm))

lemma inner_mulV1 (u : Hvarpi1) (w : VM1) :
    inner ℝ u (ι_varpi (mulV1 w)) = inner ℝ (j_varpi_to_M u) (ι_M w) := by
  rw [ι_mulV1]
  change inner ℝ u.1 (mulH1 (ι_M w)).1 = inner ℝ (j_varpi_to_M u).1 (ι_M w).1
  rw [amb_inner, amb_inner]
  refine congrArg₂ (· + ·) (inner_varpi_M (j_comp0 u) (mul1L_comp0 _ _ _ _ _ (ι_M w)))
    (Finset.sum_congr rfl fun j _ => inner_varpi_M (j_compG u j) (mul1L_compG _ _ _ _ _ (ι_M w) j))

end HardSphereFluctuations.Lemma62.Operators
