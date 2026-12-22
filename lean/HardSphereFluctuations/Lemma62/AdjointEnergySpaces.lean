-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.AdjointCommon
public import HardSphereFluctuations.Lemma62.AdjointSpaces
public import HardSphereFluctuations.Lemma62.H2
public import HardSphereFluctuations.Lemma62.H3
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
import HardSphereFluctuations.Lemma62.H2_Proj
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.MeasureTheory.Function.ContinuousMapDense

@[expose] public section

/-!
The two-weight energy space `X`, the dissipation space `D`, density of smooth data in `L²` in time, and the
unique extension of a solution operator to the completion of its data with values in `C([0,t], X) × L²([0,t], D)`.
-/

namespace HardSphereFluctuations.Lemma62.EnergySpaces

open scoped BigOperators
open MeasureTheory Set HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Spaces

/-! ### 1. The two-weight energy space `X` (`ℰ_δ`) and the dissipation space `D` (`𝒟_δ`) -/

/-- Ambient Hilbert space for the two-weight energy `ℰ_δ(h) = ‖h‖_{H_M^1}² + δ ‖Q h‖_{H_ϖ}²`. The second
component stores `√δ • Q h ∈ H_ϖ`, so the squared norm is `ℰ_δ(h)`. -/
noncomputable abbrev EnergyAmbient := WithLp 2 (HM1 × Hvarpi)

/-- Ambient Hilbert space for the two-weight dissipation `𝒟_δ(h) = ‖Q h‖_{V_M^1}² + δ ‖Q h‖_{V_ϖ}²`,
storing `(Q h, √δ • Q h) ∈ V_M^1 × V_ϖ`. -/
noncomputable abbrev DissAmbient := WithLp 2 (VM1 × Vvarpi)

/-- The weighted dual space `V_ϖ' = L²((ϖ / λ) dx dv)`. -/
noncomputable abbrev VvarpiDual := HW (fun v => halfMaxwellian v / collisionFreq v)

lemma continuous_unitMaxwellian_div_freq :
    Continuous (fun v : Vec3 => unitMaxwellian v / collisionFreq v) :=
  continuous_unitMaxwellian.div continuous_collisionFreq (fun v => (collisionFreq_pos v).ne')

lemma continuous_halfMaxwellian_div_freq :
    Continuous (fun v : Vec3 => halfMaxwellian v / collisionFreq v) :=
  continuous_halfMaxwellian.div continuous_collisionFreq (fun v => (collisionFreq_pos v).ne')

/-- The weighted dual Sobolev space `(V_M')^1 = H^1_{M / λ}`. -/
noncomputable abbrev VMDual1 :=
  HW1 (fun v => unitMaxwellian v / collisionFreq v) continuous_unitMaxwellian_div_freq

/-! #### `L²` norms as integrals, and `Q f ∈ H_ϖ` for `f` in the smooth core -/

/-- `‖u‖² = ∫ ‖u‖²` in `L²(μ; F)` for an arbitrary normed group `F` (no inner product needed). -/
private lemma norm_Lp_two_sq {α F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] (u : Lp F 2 μ) :
    ‖u‖ ^ 2 = ∫ a, ‖(u : α → F) a‖ ^ 2 ∂μ := by
  have h0 : 0 ≤ ∫ a, ‖(u : α → F) a‖ ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  rw [Lp.norm_def, (Lp.memLp u).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg h0 _), ← one_div, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt h0]

/-- Membership in `H_W` is integrability of `W g²` against `dx dv`. -/
private lemma memLp_phaseMeasureW_iff {W : Vec3 → ℝ} (hW : Continuous W) (hW0 : ∀ v, 0 ≤ W v)
    {g : Vec3 × Vec3 → ℝ} (hg : Measurable g) :
    MemLp g 2 (phaseMeasureW W) ↔
      Integrable (fun p : Vec3 × Vec3 => W p.2 * g p ^ 2)
        ((volume : Measure Vec3).prod (volume : Measure Vec3)) := by
  rw [memLp_two_iff_integrable_sq hg.aestronglyMeasurable, phaseMeasureW,
    integrable_withDensity_iff_integrable_smul'
      (continuous_phaseWeight W hW).measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hW0 _), smul_eq_mul]

/-- `‖g‖_{H_W}² = ∫ W g² dx dv`. -/
private lemma norm_toLp_phase_sq {W : Vec3 → ℝ} (hW : Continuous W) (hW0 : ∀ v, 0 ≤ W v)
    {g : Vec3 × Vec3 → ℝ} (hg : MemLp g 2 (phaseMeasureW W)) :
    ‖hg.toLp g‖ ^ 2 =
      ∫ p : Vec3 × Vec3, W p.2 * g p ^ 2
        ∂((volume : Measure Vec3).prod (volume : Measure Vec3)) := by
  have h1 : (∫ a, ‖(hg.toLp g : Vec3 × Vec3 → ℝ) a‖ ^ 2 ∂phaseMeasureW W) =
      ∫ a, g a ^ 2 ∂phaseMeasureW W := by
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp] with a ha
    rw [ha, Real.norm_eq_abs, sq_abs]
  rw [norm_Lp_two_sq, h1, phaseMeasureW, integral_withDensity_eq_integral_toReal_smul
    (continuous_phaseWeight W hW).measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hW0 _), smul_eq_mul]

/-- `Q f ∈ H_ϖ` for `f` in the smooth core (`P` is bounded on `H_ϖ`, fibrewise in `x`). -/
lemma memLp_projOrthXV (f : SmoothCore) :
    MemLp (fun p : Vec3 × Vec3 => projOrthXV (fun x v => f.fn (x, v)) p.1 p.2) 2
      (phaseMeasureW halfMaxwellian) := by
  have h0 : ∀ v, 0 ≤ halfMaxwellian v := fun v => (halfMaxwellian_pos v).le
  have hm : Measurable f.fn := f.contDiff.continuous.measurable
  have hfL := f.memLp_phaseMeasureW halfMaxwellian continuous_halfMaxwellian
  have hfI := (memLp_phaseMeasureW_iff continuous_halfMaxwellian h0 hm).1 hfL
  obtain ⟨C, _, hC⟩ := H2.proj_bound_hM
  have hPI := (H2.proj_phase_bound (g := fun x v => f.fn (x, v))
    continuous_halfMaxwellian.measurable h0 hC hm hfI).1
  have hPL : MemLp (fun p : Vec3 × Vec3 => projInvariantsXV (fun x v => f.fn (x, v)) p.1 p.2) 2
      (phaseMeasureW halfMaxwellian) :=
    (memLp_phaseMeasureW_iff continuous_halfMaxwellian h0
      (H2.measurable_projInvariantsXV (g := fun x v => f.fn (x, v)) hm)).2 hPI
  exact hfL.sub hPL

/-- `‖f‖_{H_W^1}²` of the graph embedding is `phaseH1NormSq`. -/
private lemma norm_smoothEmbed_sq {W : Vec3 → ℝ} (hW : Continuous W) (hW0 : ∀ v, 0 ≤ W v)
    (f : SmoothCore) :
    ‖smoothEmbed W hW f‖ ^ 2 = phaseH1NormSq W (fun x v => f.fn (x, v)) := by
  rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  exact congrArg₂ (· + ·) (norm_toLp_phase_sq hW hW0 (f.memLp_phaseMeasureW W hW))
    (Finset.sum_congr rfl fun j _ => norm_toLp_phase_sq hW hW0 (f.gradX_memLp_phaseMeasureW W hW j))

/-- The embedding of the smooth core into `EnergyAmbient = H_M^1 × H_ϖ` for `δ > 0`:
`f ↦ (embed_{H_M^1} f, √δ • toLp_{H_ϖ} (Q f))`. -/
noncomputable def smoothEmbedX (δ : ℝ) (f : SmoothCore) : EnergyAmbient :=
  WithLp.toLp 2
    (⟨smoothEmbed unitMaxwellian continuous_unitMaxwellian f,
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨f, rfl⟩)⟩,
      Real.sqrt δ • (memLp_projOrthXV f).toLp
        (fun p : Vec3 × Vec3 => projOrthXV (fun x v => f.fn (x, v)) p.1 p.2))

/-- The two-weight energy space `X = EnergySpaceX δ`, the closed span of the range of `smoothEmbedX δ`. -/
noncomputable def EnergySpaceX (δ : ℝ) : Submodule ℝ EnergyAmbient :=
  (Submodule.span ℝ (Set.range (smoothEmbedX δ))).topologicalClosure

lemma smoothEmbedX_components (δ : ℝ) (f : SmoothCore) :
    (WithLp.ofLp (smoothEmbedX δ f)).1.1 = smoothEmbed unitMaxwellian continuous_unitMaxwellian f ∧
    ((WithLp.ofLp (smoothEmbedX δ f)).2 : Vec3 × Vec3 → ℝ) =ᵐ[phaseMeasureW halfMaxwellian]
      fun p => Real.sqrt δ * projOrthXV (fun x v => f.fn (x, v)) p.1 p.2 := by
  refine ⟨rfl, ?_⟩
  change ((Real.sqrt δ • (memLp_projOrthXV f).toLp _ : Hvarpi) : Vec3 × Vec3 → ℝ) =ᵐ[_] _
  filter_upwards [Lp.coeFn_smul (Real.sqrt δ) ((memLp_projOrthXV f).toLp _),
    (memLp_projOrthXV f).coeFn_toLp] with p hp1 hp2
  simp only [hp1, Pi.smul_apply, smul_eq_mul, hp2]

lemma smoothEmbedX_norm_sq (δ : ℝ) (hδ : 0 < δ) (f : SmoothCore) :
    ‖smoothEmbedX δ f‖ ^ 2 = twoWeightEnergy δ (fun x v => f.fn (x, v)) := by
  unfold smoothEmbedX
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖smoothEmbed unitMaxwellian continuous_unitMaxwellian f‖ ^ 2 +
    ‖Real.sqrt δ • (memLp_projOrthXV f).toLp _‖ ^ 2 = _
  rw [norm_smoothEmbed_sq _ (fun v => (unitMaxwellian_pos v).le), norm_smul, mul_pow,
    Real.norm_of_nonneg (Real.sqrt_nonneg δ), Real.sq_sqrt hδ.le,
    norm_toLp_phase_sq continuous_halfMaxwellian (fun v => (halfMaxwellian_pos v).le)]
  rfl

/-- For `δ > 0` the space `EnergySpaceX δ` is closed and complete, and the smooth core spans a dense subspace. The
components of `smoothEmbedX δ f` are `f` in `H_M^1` and `√δ Q f` in `H_ϖ`, and
`‖smoothEmbedX δ f‖² = twoWeightEnergy δ f = phaseH1NormSq M f + δ * phaseNormSq ϖ (Q f)`. -/
theorem smoothCore_energy_embed_and_X_complete (δ : ℝ) (hδ : 0 < δ) :
    IsClosed (EnergySpaceX δ : Set EnergyAmbient) ∧
    CompleteSpace (EnergySpaceX δ) ∧
    Dense ((Submodule.span ℝ (Set.range fun f : SmoothCore =>
      (⟨smoothEmbedX δ f, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨f, rfl⟩)⟩ :
        EnergySpaceX δ)) : Set (EnergySpaceX δ))) ∧
    (∀ f : SmoothCore,
      (WithLp.ofLp (smoothEmbedX δ f)).1.1 = smoothEmbed unitMaxwellian continuous_unitMaxwellian f ∧
      ((WithLp.ofLp (smoothEmbedX δ f)).2 : Vec3 × Vec3 → ℝ) =ᵐ[phaseMeasureW halfMaxwellian]
        (fun p => Real.sqrt δ * projOrthXV (fun x v => f.fn (x, v)) p.1 p.2) ∧
      ‖smoothEmbedX δ f‖ ^ 2 = twoWeightEnergy δ (fun x v => f.fn (x, v))) := by
  have hHM1 : CompleteSpace HM1 := completeSpace_HW1 unitMaxwellian continuous_unitMaxwellian
  have hHv : CompleteSpace Hvarpi := inferInstance
  have hprod : CompleteSpace (HM1 × Hvarpi) := inferInstance
  have hAmb : CompleteSpace EnergyAmbient := inferInstance
  refine ⟨Submodule.isClosed_topologicalClosure _,
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe, ?_, fun f =>
      ⟨(smoothEmbedX_components δ f).1, (smoothEmbedX_components δ f).2,
        smoothEmbedX_norm_sq δ hδ f⟩⟩
  rw [Subtype.dense_iff]
  intro x hx
  refine closure_mono ?_ hx
  rw [← Submodule.coe_subtype, ← Submodule.map_coe, Submodule.map_span, ← Set.range_comp]
  exact subset_rfl

/-! ### 2. Density of smooth data in the space of sources -/

/-- Let `S_B` be a dense subspace of a Banach space `B`. The continuous `S_B`-valued functions on `[0, t]` are dense in
`L²([0, t], B)`. This applies to the source spaces `L²([0, t], H_M^1)`, `L²([0, t], (V_M')^1)` and
`L²([0, t], V_ϖ')`. -/
theorem dense_subspace_time_L2_density
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (S_B : Submodule ℝ B) (hDense : Dense (S_B : Set B))
    (t : ℝ) (ht : 0 < t) :
    let μt : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) t)
    ∀ (f : Lp B 2 μt) (ε : ℝ), 0 < ε →
      ∃ (g : ℝ → B),
        ContinuousOn g (Set.Icc 0 t) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) t, g s ∈ S_B) ∧
        MemLp g 2 μt ∧
        eLpNorm ((f : ℝ → B) - g) 2 μt ≤ ENNReal.ofReal ε := by
  intro μt f ε hε
  -- Step 1: a continuous `L²` approximant `g₀`, not yet valued in `S_B`.
  obtain ⟨g₀, -, hfg₀, hg₀c, hg₀L⟩ := (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le
    ENNReal.ofNat_ne_top (ENNReal.ofReal_pos.mpr (half_pos hε)).ne'
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  obtain ⟨η, hη, hηε⟩ : ∃ η : ℝ, 0 < η ∧ Real.sqrt t * η = ε / 2 :=
    ⟨ε / 2 / Real.sqrt t, by positivity, mul_div_cancel₀ _ hst.ne'⟩
  -- Step 2: a continuous selection `g s ∈ S_B ∩ ball (g₀ s) η` (convex-valued, locally constant
  -- selections exist by density of `S_B` and continuity of `g₀`).
  obtain ⟨g, hg⟩ := exists_continuous_forall_mem_convex_of_local_const
    (t := fun s : ℝ => (S_B : Set B) ∩ Metric.ball (g₀ s) η)
    (fun s => S_B.convex.inter (convex_ball _ _)) (fun s => by
      obtain ⟨y, hyS, hy⟩ := hDense.exists_dist_lt (g₀ s) hη
      refine ⟨y, ?_⟩
      filter_upwards [(isOpen_lt (hg₀c.dist continuous_const) continuous_const).mem_nhds hy]
        with s' hs'
      exact ⟨hyS, by rw [Metric.mem_ball, dist_comm]; exact hs'⟩)
  have hdiff : ∀ s, ‖(g₀ - ⇑g) s‖ ≤ η := fun s => by
    rw [Pi.sub_apply, ← dist_eq_norm, dist_comm]
    exact (Metric.mem_ball.mp (hg s).2).le
  have hdm : AEStronglyMeasurable (g₀ - ⇑g) μt := (hg₀c.sub g.continuous).aestronglyMeasurable
  have hdL : MemLp (g₀ - ⇑g) 2 μt := MemLp.of_bound hdm η (ae_of_all _ hdiff)
  have hgL : MemLp (⇑g) 2 μt := by
    have h := hg₀L.sub hdL
    rwa [sub_sub_cancel] at h
  refine ⟨g, g.continuous.continuousOn, fun s _ => (hg s).1, hgL, ?_⟩
  -- Step 3: `‖g₀ - g‖_{L²(0,t)} ≤ √t η = ε / 2`.
  have hdε : eLpNorm (g₀ - ⇑g) 2 μt ≤ ENNReal.ofReal (ε / 2) := by
    refine (eLpNorm_le_of_ae_bound hdm (ae_of_all _ hdiff)).trans_eq ?_
    rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.toReal_ofNat, ← one_div,
      ENNReal.ofReal_rpow_of_nonneg ht.le (by norm_num), ← Real.sqrt_eq_rpow,
      ← ENNReal.ofReal_mul hst.le, hηε]
  calc eLpNorm ((f : ℝ → B) - ⇑g) 2 μt
      = eLpNorm (((f : ℝ → B) - g₀) + (g₀ - ⇑g)) 2 μt := by rw [sub_add_sub_cancel]
    _ ≤ eLpNorm ((f : ℝ → B) - g₀) 2 μt + eLpNorm (g₀ - ⇑g) 2 μt := eLpNorm_add_le one_le_two
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hfg₀ hdε
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

/-! ### 3. Extension of a solution operator to `C([0, t], X) × L²([0, t], D)` -/

/-- Let `U_smooth` be a linear map from a dense subspace `S_data ⊆ D_data` to `C([0, t], X) × L²([0, t], D)` with
`‖(U_smooth d).1‖² + κ⁻² ‖(U_smooth d).2‖² ≤ C_T * ‖d‖²`, where the first norm is the supremum over `[0, t]`. Then
`U_smooth` extends uniquely to a continuous linear map `U` on `D_data` with the same bound, and
`‖(U d).1 s‖² + κ⁻² ∫_0^t ‖(U d).2 r‖² dr ≤ C_T * ‖d‖²` for every `s ∈ [0, t]`. -/
theorem energy_solution_space_completion_and_uniqueness
    {D_data X D : Type}
    [NormedAddCommGroup D_data] [NormedSpace ℝ D_data]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
    (S_data : Submodule ℝ D_data) (hDense : Dense (S_data : Set D_data))
    (t κ C_T : ℝ) (ht : 0 < t) (hκ : 0 < κ) (hCT : 0 < C_T) :
    let μt : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) t)
    let E_sol := WithLp 2 (BoundedContinuousFunction (Set.Icc (0 : ℝ) t) X × Lp D 2 μt)
    ∀ (U_smooth : S_data →ₗ[ℝ] E_sol),
      (∀ d : S_data,
        ‖(WithLp.ofLp (U_smooth d)).1‖ ^ 2 + (κ ^ 2)⁻¹ * ‖(WithLp.ofLp (U_smooth d)).2‖ ^ 2 ≤
          C_T * ‖(d : D_data)‖ ^ 2) →
      ∃! U : D_data →L[ℝ] E_sol,
        (∀ d : S_data, U d = U_smooth d) ∧
        (∀ d : D_data,
          ‖(WithLp.ofLp (U d)).1‖ ^ 2 + (κ ^ 2)⁻¹ * ‖(WithLp.ofLp (U d)).2‖ ^ 2 ≤
            C_T * ‖d‖ ^ 2) ∧
        (∀ d : D_data, ∀ s : Set.Icc (0 : ℝ) t,
          ‖(WithLp.ofLp (U d)).1 s‖ ^ 2 +
            (κ ^ 2)⁻¹ * (∫ r in Set.Icc (0 : ℝ) t, ‖((WithLp.ofLp (U d)).2 : ℝ → D) r‖ ^ 2) ≤
            C_T * ‖d‖ ^ 2) := by
  intro μt E_sol U_smooth hU
  have _ := ht -- `0 < t` is not needed for the extension
  have hκ2 : 0 < κ ^ 2 := by positivity
  -- The weighted bound controls the unweighted `E_sol` norm with constant `√((1 + κ²) C_T)`.
  have hbound : ∀ d : S_data,
      ‖U_smooth d‖ ≤ Real.sqrt ((1 + κ ^ 2) * C_T) * ‖(d : D_data)‖ := by
    intro d
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [mul_pow, Real.sq_sqrt (by positivity), WithLp.prod_norm_sq_eq_of_L2]
    have h1 := mul_le_mul_of_nonneg_left (hU d) (by positivity : (0 : ℝ) ≤ 1 + κ ^ 2)
    have h2 : (1 + κ ^ 2) * (‖(WithLp.ofLp (U_smooth d)).1‖ ^ 2 +
        (κ ^ 2)⁻¹ * ‖(WithLp.ofLp (U_smooth d)).2‖ ^ 2) =
        ‖(WithLp.ofLp (U_smooth d)).1‖ ^ 2 + ‖(WithLp.ofLp (U_smooth d)).2‖ ^ 2 +
          (κ ^ 2 * ‖(WithLp.ofLp (U_smooth d)).1‖ ^ 2 +
            (κ ^ 2)⁻¹ * ‖(WithLp.ofLp (U_smooth d)).2‖ ^ 2) := by
      field_simp
      ring
    have h3 : 0 ≤ κ ^ 2 * ‖(WithLp.ofLp (U_smooth d)).1‖ ^ 2 +
        (κ ^ 2)⁻¹ * ‖(WithLp.ofLp (U_smooth d)).2‖ ^ 2 := by positivity
    rw [h2, ← mul_assoc] at h1
    exact (le_add_of_nonneg_right h3).trans h1
  obtain ⟨U, ⟨hUeq, -⟩, -⟩ := H3.energy_solution_completion_and_weighted_density.1 S_data hDense
    U_smooth _ (Real.sqrt_nonneg _) hbound
  -- The sharp weighted bound passes to the closure of `S_data`.
  have hUb : ∀ d : D_data,
      ‖(WithLp.ofLp (U d)).1‖ ^ 2 + (κ ^ 2)⁻¹ * ‖(WithLp.ofLp (U d)).2‖ ^ 2 ≤
        C_T * ‖d‖ ^ 2 := by
    have hof : Continuous fun d : D_data => WithLp.ofLp (U d) :=
      (WithLp.prod_continuous_ofLp 2 _ _).comp U.continuous
    have hcl : IsClosed {d : D_data |
        ‖(WithLp.ofLp (U d)).1‖ ^ 2 + (κ ^ 2)⁻¹ * ‖(WithLp.ofLp (U d)).2‖ ^ 2 ≤
          C_T * ‖d‖ ^ 2} :=
      isClosed_le (((continuous_fst.comp hof).norm.pow 2).add
        (continuous_const.mul ((continuous_snd.comp hof).norm.pow 2)))
        (continuous_const.mul (continuous_norm.pow 2))
    refine fun d => closure_minimal (fun x hx => ?_) hcl (hDense d)
    have h := hU ⟨x, hx⟩
    rw [← hUeq ⟨x, hx⟩] at h
    exact h
  refine ⟨U, ⟨hUeq, hUb, fun d s => ?_⟩, fun V hV => ?_⟩
  · refine le_trans ?_ (hUb d)
    rw [norm_Lp_two_sq (WithLp.ofLp (U d)).2]
    have hs := pow_le_pow_left₀ (norm_nonneg _)
      (BoundedContinuousFunction.norm_coe_le_norm (WithLp.ofLp (U d)).1 s) 2
    exact add_le_add_left hs _
  · refine DFunLike.coe_injective (Continuous.ext_on hDense V.continuous U.continuous fun x hx => ?_)
    exact (hV.1 ⟨x, hx⟩).trans (hUeq ⟨x, hx⟩).symm

end HardSphereFluctuations.Lemma62.EnergySpaces
