-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.AdjointOperators_Forms
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.Tactic

@[expose] public section

/-!
Functional analysis for `AdjointSolutionAndVariance`: `WithLp` product instances,
joint continuity of the shears, and the unique continuous extension of a regular solution map to
the closure of its data (initial trace, closed constraints, and a.e. graph identities included).
-/

namespace HardSphereFluctuations.Lemma62.SolutionAndVariance

open scoped BigOperators
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Spaces
open HardSphereFluctuations.Lemma62.Operators

/-! ### Instances (shortcuts on nested `WithLp` products) -/

lemma continuousConstSMul_of_normedSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ContinuousConstSMul ℝ E := inferInstance

lemma continuousAdd_of_normed {E : Type*} [NormedAddCommGroup E] : ContinuousAdd E := inferInstance

/-! ### Density of the smooth core -/

/-- A continuous linear map on `HW1` that sends the smooth core into a closed subspace sends all of
`HW1` into it. -/
lemma hw1_mem_of_core {W : Vec3 → ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {hW : Continuous W} (A : HW1 W hW →L[ℝ] F) (K : Submodule ℝ F) (hK : IsClosed (K : Set F))
    (h : ∀ f, A (sE W hW f) ∈ K) (x : HW1 W hW) : A x ∈ K := by
  have hd : Dense (Submodule.span ℝ (Set.range (sE W hW)) : Set (HW1 W hW)) := by
    rw [dense_iff_closure_eq]
    ext ⟨y, hy⟩
    simp only [Set.mem_univ, iff_true]
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, Set.mem_preimage]
    refine closure_mono ?_ hy
    intro z hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨f, rfl⟩
      exact ⟨sE W hW f, Submodule.subset_span ⟨f, rfl⟩, rfl⟩
    · exact ⟨0, Submodule.zero_mem _, rfl⟩
    · rintro a b _ _ ⟨a', ha', rfl⟩ ⟨b', hb', rfl⟩
      exact ⟨a' + b', Submodule.add_mem _ ha' hb', rfl⟩
    · rintro c a _ ⟨a', ha', rfl⟩
      exact ⟨c • a', Submodule.smul_mem _ c ha', rfl⟩
  have hle : Submodule.span ℝ (Set.range (sE W hW)) ≤ K.comap (A : HW1 W hW →ₗ[ℝ] F) :=
    Submodule.span_le.mpr (by rintro _ ⟨f, rfl⟩; exact h f)
  exact closure_minimal hle (hK.preimage A.continuous) (hd x)

/-! ### `L²` norms and shears -/

/-- `‖u‖² = ∫ ‖u‖²` in `L²(μ; F)`. -/
lemma norm_sq_Lp_two {α F : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup F]
    (u : Lp F 2 μ) : ‖u‖ ^ 2 = ∫ a, ‖(u : α → F) a‖ ^ 2 ∂μ := by
  have h0 : 0 ≤ ∫ a, ‖(u : α → F) a‖ ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  rw [Lp.norm_def, (Lp.memLp u).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg h0 _), ← one_div, ← Real.sqrt_eq_rpow, Real.sq_sqrt h0]

/-- Time reflection `s ↦ t - s` preserves Lebesgue measure on `[0, t]`. -/
lemma measurePreserving_reflect (t : ℝ) : MeasurePreserving (fun s : ℝ => t - s)
    (volume.restrict (Set.Icc (0 : ℝ) t)) (volume.restrict (Set.Icc (0 : ℝ) t)) := by
  have h := (Measure.measurePreserving_sub_left (volume : Measure ℝ) t).restrict_preimage
    (measurableSet_Icc (a := (0 : ℝ)) (b := t))
  rwa [Set.preimage_const_sub_Icc, sub_self, sub_zero] at h

lemma integral_reflect (t : ℝ) (f : ℝ → ℝ) :
    ∫ s in Set.Icc (0 : ℝ) t, f (t - s) = ∫ r in Set.Icc (0 : ℝ) t, f r :=
  (measurePreserving_reflect t).integral_comp (MeasurableEquiv.subLeft t).measurableEmbedding f

lemma integrable_reflect {t : ℝ} {f : ℝ → ℝ}
    (hf : Integrable f (volume.restrict (Set.Icc (0 : ℝ) t))) :
    Integrable (fun s => f (t - s)) (volume.restrict (Set.Icc (0 : ℝ) t)) :=
  ((measurePreserving_reflect t).integrable_comp_emb
    (MeasurableEquiv.subLeft t).measurableEmbedding).mpr hf

section Isometric

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (Φ : ℝ → G →L[ℝ] G)
  (hn : ∀ c u, ‖Φ c u‖ = ‖u‖) (hc : ∀ u, Continuous fun c => Φ c u) (κ : ℝ) {u : ℝ → G}
include hn hc

/-- A strongly continuous family of isometries is jointly continuous. -/
lemma isometric_joint : Continuous fun q : ℝ × G => Φ q.1 q.2 :=
  continuous_prod_of_continuous_lipschitzWith' _ 1
    (fun c => (AddMonoidHomClass.isometry_of_norm (Φ c) (hn c)).lipschitzWith) hc

/-- Continuous curves stay continuous under a strongly continuous family of isometries. -/
lemma continuousOn_isometric {I : Set ℝ} (hu : ContinuousOn u I) :
    ContinuousOn (fun r => Φ (-r / κ) (u r)) I := by
  have h1 : ContinuousOn (fun r : ℝ => (-r / κ, u r)) I :=
    (continuous_id.neg.div_const κ).continuousOn.prodMk hu
  exact (isometric_joint Φ hn hc).comp_continuousOn h1

/-- `L²` curves stay `L²` under a strongly continuous family of isometries. -/
lemma memLp_isometric {μ : Measure ℝ} (hu : MemLp u 2 μ) :
    MemLp (fun r => Φ (-r / κ) (u r)) 2 μ := by
  have h1 : AEStronglyMeasurable (fun r : ℝ => (-r / κ, u r)) μ :=
    (continuous_id.neg.div_const κ).aestronglyMeasurable.prodMk hu.aestronglyMeasurable
  exact hu.of_le ((isometric_joint Φ hn hc).comp_aestronglyMeasurable h1)
    (ae_of_all _ fun r => (hn _ (u r)).le)

end Isometric

/-- A sheared continuous curve is continuous. -/
lemma continuousOn_sh1L {W : Vec3 → ℝ} (hW : Continuous W) (κ : ℝ) {u : ℝ → HW1 W hW} {I : Set ℝ}
    (hu : ContinuousOn u I) : ContinuousOn (fun r => sh1L hW (-r / κ) (u r)) I :=
  continuousOn_isometric (sh1L hW) (sh1L_norm hW) (sh1L_continuous hW) κ hu

/-- A sheared `L²` curve is `L²`. -/
lemma memLp_sh1L {W : Vec3 → ℝ} (hW : Continuous W) {μ : Measure ℝ} (κ : ℝ) {u : ℝ → HW1 W hW}
    (hu : MemLp u 2 μ) : MemLp (fun r => sh1L hW (-r / κ) (u r)) 2 μ :=
  memLp_isometric (sh1L hW) (sh1L_norm hW) (sh1L_continuous hW) κ hu

lemma norm_sq_compLpL {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure ℝ} (T : E →L[ℝ] F) (R : Lp E 2 μ) :
    ‖T.compLpL 2 μ R‖ ^ 2 = ∫ r, ‖T ((R : ℝ → E) r)‖ ^ 2 ∂μ := by
  rw [norm_sq_Lp_two]
  refine integral_congr_ae ?_
  filter_upwards [T.coeFn_compLpL R] with r hr
  rw [hr]

lemma memLp_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure ℝ} (T : E →L[ℝ] F) {u : ℝ → E}
    (hu : MemLp u 2 μ) : MemLp (fun r => T (u r)) 2 μ := T.comp_memLp' hu

lemma integrable_sq_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure ℝ} (T : E →L[ℝ] F) {u : ℝ → E}
    (hu : MemLp u 2 μ) : Integrable (fun r => ‖T (u r)‖ ^ 2) μ :=
  (T.comp_memLp' hu).integrable_norm_pow two_ne_zero

lemma integral_sq_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure ℝ} (T : E →L[ℝ] F) (R : Lp E 2 μ)
    (hR : R = 0) : ∫ r, ‖T ((R : ℝ → E) r)‖ ^ 2 ∂μ = 0 := by
  rw [← norm_sq_compLpL, hR, map_zero, norm_zero, zero_pow two_ne_zero]

lemma integral_sq_add_zero {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {μ : Measure ℝ} (T : E →L[ℝ] F) (T' : E →L[ℝ] G) (R : Lp E 2 μ) (hR : R = 0) :
    ∫ r, (‖T ((R : ℝ → E) r)‖ ^ 2 + ‖T' ((R : ℝ → E) r)‖ ^ 2) ∂μ = 0 := by
  rw [integral_add (integrable_sq_comp T (Lp.memLp R)) (integrable_sq_comp T' (Lp.memLp R)),
    integral_sq_zero T R hR, integral_sq_zero T' R hR, add_zero]

/-- The data embedding `(u, R) ↦ (e u, T_A R, κ T_B R, κ T_C R)`. -/
noncomputable def dataEmbed {E X A B C : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    (μ : Measure ℝ) (κ : ℝ) (e : E →L[ℝ] X) (TA : E →L[ℝ] A) (TB : E →L[ℝ] B) (TC : E →L[ℝ] C) :
    E × Lp E 2 μ →L[ℝ]
      WithLp 2 (X × WithLp 2 (Lp A 2 μ × WithLp 2 (Lp B 2 μ × Lp C 2 μ))) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ X _).symm.toContinuousLinearMap.comp
    ((e.comp (ContinuousLinearMap.fst ℝ E (Lp E 2 μ))).prod
      (((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp
        ((TA.compLpL 2 μ).prod
          ((WithLp.prodContinuousLinearEquiv 2 ℝ (Lp B 2 μ) (Lp C 2 μ)).symm.toContinuousLinearMap.comp
            ((κ • TB.compLpL 2 μ).prod (κ • TC.compLpL 2 μ))))).comp
        (ContinuousLinearMap.snd ℝ E (Lp E 2 μ))))

lemma dataEmbed_norm_sq_Lp {E X A B C : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    (μ : Measure ℝ) (κ : ℝ) (e : E →L[ℝ] X) (TA : E →L[ℝ] A) (TB : E →L[ℝ] B) (TC : E →L[ℝ] C)
    (u : E) (R : Lp E 2 μ) :
    ‖dataEmbed μ κ e TA TB TC (u, R)‖ ^ 2 = ‖e u‖ ^ 2 + (‖TA.compLpL 2 μ R‖ ^ 2 +
      (‖κ • TB.compLpL 2 μ R‖ ^ 2 + ‖κ • TC.compLpL 2 μ R‖ ^ 2)) := by
  refine (WithLp.prod_norm_sq_eq_of_L2 _).trans (congrArg₂ (· + ·) rfl ?_)
  refine (WithLp.prod_norm_sq_eq_of_L2 _).trans (congrArg₂ (· + ·) rfl ?_)
  exact WithLp.prod_norm_sq_eq_of_L2 _

lemma dataEmbed_norm_sq {E X A B C : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    (μ : Measure ℝ) (κ : ℝ) (e : E →L[ℝ] X) (TA : E →L[ℝ] A) (TB : E →L[ℝ] B) (TC : E →L[ℝ] C)
    (u : E) (R : Lp E 2 μ) :
    ‖dataEmbed μ κ e TA TB TC (u, R)‖ ^ 2 = ‖e u‖ ^ 2 + (∫ r, ‖TA ((R : ℝ → E) r)‖ ^ 2 ∂μ) +
      κ ^ 2 * ∫ r, (‖TB ((R : ℝ → E) r)‖ ^ 2 + ‖TC ((R : ℝ → E) r)‖ ^ 2) ∂μ := by
  rw [dataEmbed_norm_sq_Lp, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs,
    norm_sq_compLpL, norm_sq_compLpL, norm_sq_compLpL,
    integral_add (integrable_sq_comp TB (Lp.memLp R)) (integrable_sq_comp TC (Lp.memLp R)),
    mul_add, add_assoc]

/-! ### Extension of a regular solution map -/

section Extension

variable {V X Y D F : Type*} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A linear family of regular solutions `(a p, b p) ∈ C([0, t], X) × L²([0, t], Y)`, `p ∈ V`, with
energy bounds in terms of the data norm `‖L p‖`. -/
structure RegSol (t κ C : ℝ) (L : V →ₗ[ℝ] D) (a : V → ℝ → X) (b : V → ℝ → Y) : Prop where
  a_cont : ∀ p, ContinuousOn (a p) (Set.Icc (0 : ℝ) t)
  a_add : ∀ p q, ∀ τ ∈ Set.Icc (0 : ℝ) t, a (p + q) τ = a p τ + a q τ
  a_smul : ∀ (c : ℝ) p, ∀ τ ∈ Set.Icc (0 : ℝ) t, a (c • p) τ = c • a p τ
  b_mem : ∀ p, MemLp (b p) 2 (volume.restrict (Set.Icc (0 : ℝ) t))
  b_add : ∀ p q, ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) t)), b (p + q) r = b p r + b q r
  b_smul : ∀ (c : ℝ) p, ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) t)), b (c • p) r = c • b p r
  a_le : ∀ p, ∀ τ ∈ Set.Icc (0 : ℝ) t, ‖a p τ‖ ^ 2 ≤ C * ‖L p‖ ^ 2
  b_le : ∀ p, (κ ^ 2)⁻¹ * ∫ r in Set.Icc (0 : ℝ) t, ‖b p r‖ ^ 2 ≤ C * ‖L p‖ ^ 2

variable {t κ C : ℝ} {L : V →ₗ[ℝ] D} {a : V → ℝ → X} {b : V → ℝ → Y}

/-- The regular solution map into `C([0, t], X) × L²([0, t], Y)`. -/
noncomputable def RegSol.map (h : RegSol t κ C L a b) : V →ₗ[ℝ]
    WithLp 2 (BoundedContinuousFunction (Set.Icc (0 : ℝ) t) X ×
      Lp Y 2 (volume.restrict (Set.Icc (0 : ℝ) t))) where
  toFun p := WithLp.toLp 2 (BoundedContinuousFunction.mkOfCompact
    ⟨(Set.Icc (0 : ℝ) t).domRestrict (a p), (h.a_cont p).domRestrict⟩, (h.b_mem p).toLp (b p))
  map_add' p q := by
    refine (WithLp.equiv 2 _).injective (Prod.ext ?_ ?_)
    · exact BoundedContinuousFunction.ext fun τ => h.a_add p q τ.1 τ.2
    · change (h.b_mem (p + q)).toLp _ = (h.b_mem p).toLp _ + (h.b_mem q).toLp _
      rw [← MemLp.toLp_add]
      exact MemLp.toLp_congr _ _ (h.b_add p q)
  map_smul' c p := by
    refine (WithLp.equiv 2 _).injective (Prod.ext ?_ ?_)
    · exact BoundedContinuousFunction.ext fun τ => h.a_smul c p τ.1 τ.2
    · change (h.b_mem (c • p)).toLp _ = c • (h.b_mem p).toLp _
      rw [← MemLp.toLp_const_smul]
      exact MemLp.toLp_congr _ _ (h.b_smul c p)

lemma RegSol.map_fst (h : RegSol t κ C L a b) (p : V) (τ : Set.Icc (0 : ℝ) t) :
    (WithLp.ofLp (h.map p)).1 τ = a p τ.1 := rfl

lemma RegSol.map_snd (h : RegSol t κ C L a b) (p : V) :
    ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) t)), ((WithLp.ofLp (h.map p)).2 : ℝ → Y) r = b p r :=
  (h.b_mem p).coeFn_toLp

lemma RegSol.map_le (h : RegSol t κ C L a b) (hC : 0 ≤ C) (p : V) :
    ‖(WithLp.ofLp (h.map p)).1‖ ^ 2 + (κ ^ 2)⁻¹ * ‖(WithLp.ofLp (h.map p)).2‖ ^ 2 ≤
      2 * C * ‖L p‖ ^ 2 := by
  have h0 : 0 ≤ C * ‖L p‖ ^ 2 := by positivity
  have h1 : ‖(WithLp.ofLp (h.map p)).1‖ ^ 2 ≤ C * ‖L p‖ ^ 2 := by
    have h2 : ‖(WithLp.ofLp (h.map p)).1‖ ≤ Real.sqrt (C * ‖L p‖ ^ 2) :=
      (BoundedContinuousFunction.norm_le (Real.sqrt_nonneg _)).mpr fun τ =>
        Real.le_sqrt_of_sq_le (h.a_le p τ.1 τ.2)
    exact (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans_eq (Real.sq_sqrt h0)
  have h3 : ‖(WithLp.ofLp (h.map p)).2‖ ^ 2 = ∫ r in Set.Icc (0 : ℝ) t, ‖b p r‖ ^ 2 := by
    rw [norm_sq_Lp_two]
    refine integral_congr_ae ?_
    filter_upwards [h.map_snd p] with r hr
    rw [hr]
  have h4 := h.b_le p
  rw [h3]
  linarith

/-- Unique continuous extension of the regular solution map to the closure of the regular data. -/
theorem RegSol.exists_extension [CompleteSpace X] [CompleteSpace Y] (h : RegSol t κ C L a b)
    (ht : 0 < t) (hκ : 0 < κ) (hC : 0 ≤ C)
    (πD : D →L[ℝ] X) (hπ : ∀ p, a p 0 = πD (L p))
    (K : Set X) (hK : IsClosed K) (haK : ∀ p, ∀ τ ∈ Set.Icc (0 : ℝ) t, a p τ ∈ K)
    (T₁ : Y →L[ℝ] F) (T₂ : X →L[ℝ] F)
    (hT : ∀ p, ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) t)), T₁ (b p r) = T₂ (a p r))
    (cl : C(ℝ, Set.Icc (0 : ℝ) t)) (hcl : ∀ r ∈ Set.Icc (0 : ℝ) t, (cl r : ℝ) = r) :
    ∃ U : (LinearMap.range L).topologicalClosure →L[ℝ]
        WithLp 2 (BoundedContinuousFunction (Set.Icc (0 : ℝ) t) X ×
          Lp Y 2 (volume.restrict (Set.Icc (0 : ℝ) t))),
      (∀ p, (∀ τ : Set.Icc (0 : ℝ) t, (WithLp.ofLp
          (U ⟨L p, Submodule.le_topologicalClosure _ ⟨p, rfl⟩⟩)).1 τ = a p τ.1) ∧
        ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) t)), ((WithLp.ofLp
          (U ⟨L p, Submodule.le_topologicalClosure _ ⟨p, rfl⟩⟩)).2 : ℝ → Y) r = b p r) ∧
      (∀ d, (WithLp.ofLp (U d)).1 ⟨0, ⟨le_rfl, ht.le⟩⟩ = πD d.1) ∧
      (∀ d, ∀ τ : Set.Icc (0 : ℝ) t, (WithLp.ofLp (U d)).1 τ ∈ K) ∧
      (∀ d, ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) t)),
        T₁ (((WithLp.ofLp (U d)).2 : ℝ → Y) r) = T₂ ((WithLp.ofLp (U d)).1 (cl r))) ∧
      (∀ d, ∀ τ : Set.Icc (0 : ℝ) t, ‖(WithLp.ofLp (U d)).1 τ‖ ^ 2 +
        (κ ^ 2)⁻¹ * (∫ r in Set.Icc (0 : ℝ) t, ‖((WithLp.ofLp (U d)).2 : ℝ → Y) r‖ ^ 2) ≤
          2 * C * ‖d‖ ^ 2) ∧
      ∀ U' : (LinearMap.range L).topologicalClosure →L[ℝ]
        WithLp 2 (BoundedContinuousFunction (Set.Icc (0 : ℝ) t) X ×
          Lp Y 2 (volume.restrict (Set.Icc (0 : ℝ) t))),
        (∀ p, (∀ τ : Set.Icc (0 : ℝ) t, (WithLp.ofLp
            (U' ⟨L p, Submodule.le_topologicalClosure _ ⟨p, rfl⟩⟩)).1 τ = a p τ.1) ∧
          ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) t)), ((WithLp.ofLp
            (U' ⟨L p, Submodule.le_topologicalClosure _ ⟨p, rfl⟩⟩)).2 : ℝ → Y) r = b p r) →
        U' = U := by
  set ee : V →ₗ[ℝ] (LinearMap.range L).topologicalClosure :=
    L.codRestrict _ fun p => Submodule.le_topologicalClosure _ ⟨p, rfl⟩ with hee
  have hd : DenseRange ee := by
    rw [DenseRange, dense_iff_closure_eq]
    ext ⟨y, hy⟩
    simp only [Set.mem_univ, iff_true]
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, Set.mem_preimage]
    refine closure_mono ?_ hy
    rintro _ ⟨p, rfl⟩
    exact ⟨ee p, ⟨p, rfl⟩, rfl⟩
  have hκ2 : 0 < κ ^ 2 := by positivity
  have hnorm : ∀ p, ‖h.map p‖ ≤ Real.sqrt ((1 + κ ^ 2) * (2 * C)) * ‖ee p‖ := by
    intro p
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [mul_pow, Real.sq_sqrt (by positivity), WithLp.prod_norm_sq_eq_of_L2]
    have h1 := h.map_le hC p
    change ‖(WithLp.ofLp (h.map p)).1‖ ^ 2 + ‖(WithLp.ofLp (h.map p)).2‖ ^ 2 ≤
      (1 + κ ^ 2) * (2 * C) * ‖L p‖ ^ 2
    generalize ‖(WithLp.ofLp (h.map p)).1‖ = x at h1 ⊢
    generalize ‖(WithLp.ofLp (h.map p)).2‖ = y at h1 ⊢
    have h2 : (1 + κ ^ 2) * (x ^ 2 + (κ ^ 2)⁻¹ * y ^ 2) =
        x ^ 2 + y ^ 2 + (κ ^ 2 * x ^ 2 + (κ ^ 2)⁻¹ * y ^ 2) := by field_simp; ring
    have h3 : 0 ≤ κ ^ 2 * x ^ 2 + (κ ^ 2)⁻¹ * y ^ 2 := by positivity
    have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 + κ ^ 2)
    rw [h2, ← mul_assoc] at h4
    linarith
  set U := h.map.extendOfNorm ee with hUdef
  have hU : ∀ p, U (ee p) = h.map p := fun p => LinearMap.extendOfNorm_eq hd ⟨_, hnorm⟩ p
  have hof : Continuous fun d => WithLp.ofLp (U d) := (WithLp.prod_continuous_ofLp 2 _ _).comp U.continuous
  have hof1 : Continuous fun d => (WithLp.ofLp (U d)).1 := continuous_fst.comp hof
  have hof2 : Continuous fun d => (WithLp.ofLp (U d)).2 := continuous_snd.comp hof
  have hev : ∀ τ : Set.Icc (0 : ℝ) t, Continuous fun d => (WithLp.ofLp (U d)).1 τ := fun τ =>
    (continuous_eval_const (F := BoundedContinuousFunction (Set.Icc (0 : ℝ) t) X) τ).comp hof1
  refine ⟨U, fun p => ⟨fun τ => ?_, ?_⟩, fun d => ?_, fun d τ => ?_, fun d => ?_, fun d τ => ?_,
    fun U' hU' => ?_⟩
  · exact (congrArg (fun z => (WithLp.ofLp z).1 τ) (hU p)).trans (h.map_fst p τ)
  · have e : U ⟨L p, Submodule.le_topologicalClosure _ ⟨p, rfl⟩⟩ = h.map p := hU p
    rw [e]
    exact h.map_snd p
  · refine hd.induction_on d (isClosed_eq (hev _) (πD.continuous.comp continuous_subtype_val)) fun p => ?_
    rw [hU]
    exact hπ p
  · refine hd.induction_on d (hK.preimage (hev τ)) fun p => ?_
    rw [hU]
    exact haK p τ.1 τ.2
  · have hG : T₁.compLpL 2 (volume.restrict (Set.Icc (0 : ℝ) t)) (WithLp.ofLp (U d)).2 =
        T₂.compLpL 2 (volume.restrict (Set.Icc (0 : ℝ) t)) (BoundedContinuousFunction.toLp 2
          (volume.restrict (Set.Icc (0 : ℝ) t)) ℝ ((WithLp.ofLp (U d)).1.compContinuous cl)) := by
      refine hd.induction_on d (isClosed_eq ((ContinuousLinearMap.continuous _).comp hof2)
        ((ContinuousLinearMap.continuous _).comp ((ContinuousLinearMap.continuous _).comp
          ((BoundedContinuousFunction.continuous_compContinuous cl).comp hof1)))) fun p => ?_
      rw [hU]
      refine Lp.ext ?_
      filter_upwards [T₁.coeFn_compLpL (WithLp.ofLp (h.map p)).2,
        T₂.coeFn_compLpL (BoundedContinuousFunction.toLp 2 (volume.restrict (Set.Icc (0 : ℝ) t)) ℝ
          ((WithLp.ofLp (h.map p)).1.compContinuous cl)),
        BoundedContinuousFunction.coeFn_toLp 2 (volume.restrict (Set.Icc (0 : ℝ) t)) ℝ
          ((WithLp.ofLp (h.map p)).1.compContinuous cl), hT p, h.map_snd p,
        ae_restrict_mem measurableSet_Icc] with r e1 e2 e3 e4 e5 e6
      rw [e1, e2, e3, e5, e4, BoundedContinuousFunction.compContinuous_apply, h.map_fst, hcl r e6]
    filter_upwards [T₁.coeFn_compLpL (WithLp.ofLp (U d)).2,
      T₂.coeFn_compLpL (BoundedContinuousFunction.toLp 2 (volume.restrict (Set.Icc (0 : ℝ) t)) ℝ
        ((WithLp.ofLp (U d)).1.compContinuous cl)),
      BoundedContinuousFunction.coeFn_toLp 2 (volume.restrict (Set.Icc (0 : ℝ) t)) ℝ
        ((WithLp.ofLp (U d)).1.compContinuous cl), Lp.ext_iff.mp hG] with r e1 e2 e3 e4
    rw [← e1, e4, e2, e3, BoundedContinuousFunction.compContinuous_apply]
  · have hb : ‖(WithLp.ofLp (U d)).1‖ ^ 2 + (κ ^ 2)⁻¹ * ‖(WithLp.ofLp (U d)).2‖ ^ 2 ≤
        2 * C * ‖d‖ ^ 2 := by
      refine hd.induction_on d (isClosed_le ((hof1.norm.pow 2).add
        (continuous_const.mul (hof2.norm.pow 2))) (continuous_const.mul (continuous_norm.pow 2)))
        fun p => ?_
      rw [hU]
      exact h.map_le hC p
    rw [← norm_sq_Lp_two]
    have h1 := pow_le_pow_left₀ (norm_nonneg _)
      (BoundedContinuousFunction.norm_coe_le_norm (WithLp.ofLp (U d)).1 τ) 2
    linarith
  · refine DFunLike.coe_injective (hd.equalizer U'.continuous U.continuous (funext fun p => ?_))
    change U' (ee p) = U (ee p)
    rw [hU]
    refine (WithLp.equiv 2 _).injective (Prod.ext ?_ ?_)
    · exact BoundedContinuousFunction.ext fun τ => (hU' p).1 τ
    · refine Lp.ext ?_
      filter_upwards [(hU' p).2, h.map_snd p] with r e1 e2
      exact e1.trans e2.symm

end Extension

end HardSphereFluctuations.Lemma62.SolutionAndVariance
