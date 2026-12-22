-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.FiniteCostData.Cutoff

@[expose] public section

/-!
# Approximation in the energy space `X`

The image of `H_ϖ^1` is dense in `X`. The pair `(u, Q u)` with `u ∈ H_M^1` and `Q u ∈ H_ϖ` is the limit of
the images of `P u + cut n · Q u`.
-/

namespace HardSphereFluctuations.Lemma62.FunctionSolutions.FiniteCostDataAux

open scoped BigOperators ENNReal
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Spaces
open HardSphereFluctuations.Lemma62.Operators HardSphereFluctuations.Lemma62.EnergySpaces
open HardSphereFluctuations.Lemma62.SolutionAndVariance

/-! ### The space `X` and the embedding of `H_ϖ^1` -/

lemma embed_sE (δ : ℝ) (f : SmoothCore) :
    embedHvarpi1ToEnergyAmbient δ (sE halfMaxwellian continuous_halfMaxwellian f) =
      smoothEmbedX δ f := by
  have h1 : j_varpi_to_M (sE halfMaxwellian continuous_halfMaxwellian f) =
      sE unitMaxwellian continuous_unitMaxwellian f := by
    unfold j_varpi_to_M; exact hw1Embed_sE _ _ _ _ _ _ f
  have h2 : QL niceW_h (c0 continuous_halfMaxwellian (sE halfMaxwellian continuous_halfMaxwellian f)) =
      (memLp_projOrthXV f).toLp
        (fun p : Vec3 × Vec3 => projOrthXV (fun x v => f.fn (x, v)) p.1 p.2) := by
    refine HW_ext ?_
    filter_upwards [QL_coe_of niceW_h (U := fun x v => f.fn (x, v))
      (c0_sE continuous_halfMaxwellian halfMaxwellian_pos f),
      ae_of_phW continuous_halfMaxwellian halfMaxwellian_pos (memLp_projOrthXV f).coeFn_toLp]
      with p e1 e2
    rw [e1, e2]
  change WithLp.toLp 2 (j_varpi_to_M (sE halfMaxwellian continuous_halfMaxwellian f),
    Real.sqrt δ • QL niceW_h (c0 continuous_halfMaxwellian
      (sE halfMaxwellian continuous_halfMaxwellian f))) = _
  rw [h1, h2]
  rfl

lemma isClosed_X (δ : ℝ) : IsClosed (EnergySpaceX δ : Set EnergyAmbient) :=
  Submodule.isClosed_topologicalClosure _

/-- The embedding maps all of `H_ϖ^1` into `X`. -/
lemma embed_mem_X (δ : ℝ) (u : Hvarpi1) : embedHvarpi1ToEnergyAmbient δ u ∈ EnergySpaceX δ := by
  refine hw1_mem_of_core (F := EnergyAmbient) (embedHvarpi1ToEnergyAmbient δ) (EnergySpaceX δ)
    (isClosed_X δ) (fun f => ?_) u
  rw [embed_sE]
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨f, rfl⟩)

/-- The range of the embedding is dense in `X`. -/
lemma mem_closure_embed {δ : ℝ} {x : EnergyAmbient} (hx : x ∈ EnergySpaceX δ) :
    x ∈ closure (Set.range (embedHvarpi1ToEnergyAmbient δ)) := by
  have hle : Submodule.span ℝ (Set.range (smoothEmbedX δ)) ≤
      LinearMap.range (embedHvarpi1ToEnergyAmbient δ).toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨f, rfl⟩
    exact ⟨_, embed_sE δ f⟩
  exact closure_mono hle hx

/-- Every element of `X` is the limit of a sequence of embedded elements of `H_ϖ^1`. -/
lemma exists_seq_embed {δ : ℝ} {x : EnergyAmbient} (hx : x ∈ EnergySpaceX δ) :
    ∃ u : ℕ → Hvarpi1, Tendsto (fun n => embedHvarpi1ToEnergyAmbient δ (u n)) atTop (𝓝 x) := by
  obtain ⟨y, hy, hyx⟩ := mem_closure_iff_seq_limit.mp (mem_closure_embed hx)
  choose u hu using hy
  exact ⟨u, hyx.congr fun n => (hu n).symm⟩

/-! ### Approximation of a pair `(u, √δ Q u)` -/

/-- The approximation `P u + cut n · Q u` in `H_ϖ^1`. -/
noncomputable def approxH (u : HM1) (n : ℕ) : Hvarpi1 :=
  projMh u + cutD n (hm1ToVMDual1' (Q1L niceW_M u))

lemma j_approxH (u : HM1) (n : ℕ) : j_varpi_to_M (approxH u n) =
    P1L niceW_M u + j_varpi_to_M (cutD n (hm1ToVMDual1' (Q1L niceW_M u))) := by
  rw [← j_projMh]
  exact j_varpi_to_M.map_add _ _

lemma QL_approxH (u : HM1) (n : ℕ) : QL niceW_h (c0 continuous_halfMaxwellian (approxH u n)) =
    QL niceW_h (c0 continuous_halfMaxwellian (cutD n (hm1ToVMDual1' (Q1L niceW_M u)))) := by
  unfold approxH
  rw [(c0 continuous_halfMaxwellian).map_add, (QL niceW_h).map_add, QL_projMh, zero_add]

lemma cutD_dual_c0 (n : ℕ) (h : HM1) :
    (c0 continuous_halfMaxwellian (cutD n (hm1ToVMDual1' h)) : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p =>
      cut n p.2 * (c0 continuous_unitMaxwellian h : Vec3 × Vec3 → ℝ) p := by
  filter_upwards [cutD_c0 n (hm1ToVMDual1' h), dual_c0 h] with p e1 e2
  rw [e1, e2]

lemma cutD_dual_cG (n : ℕ) (h : HM1) (j : Fin 3) :
    (cG continuous_halfMaxwellian j (cutD n (hm1ToVMDual1' h)) : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p =>
      cut n p.2 * (cG continuous_unitMaxwellian j h : Vec3 × Vec3 → ℝ) p := by
  filter_upwards [cutD_cG n (hm1ToVMDual1' h) j, dual_cG h j] with p e1 e2
  rw [e1, e2]

lemma j_cutD_tendsto (h : HM1) :
    Tendsto (fun n => j_varpi_to_M (cutD n (hm1ToVMDual1' h))) atTop (𝓝 h) :=
  tendsto_cut1 continuous_unitMaxwellian unitMaxwellian_pos
    (fun n => (jM_c0 _).trans (cutD_dual_c0 n h)) fun n j => (jM_cG _ j).trans (cutD_dual_cG n h j)

lemma j_approxH_tendsto (u : HM1) : Tendsto (fun n => j_varpi_to_M (approxH u n)) atTop (𝓝 u) := by
  have h := (j_cutD_tendsto (Q1L niceW_M u)).const_add (P1L niceW_M u)
  rw [P1L_add_Q1L] at h
  exact h.congr fun n => (j_approxH u n).symm

/-- A function `q = Q u` in `H_ϖ` has no invariant part. -/
lemma QL_eq_self {u : HM1} {q : Hvarpi} (hq : (q : Vec3 × Vec3 → ℝ) =ᵐ[phM]
    QL niceW_M (c0 continuous_unitMaxwellian u)) : QL niceW_h q = q := by
  have h0 : PL niceW_h niceW_h q = 0 := by
    refine HW_ext ?_
    filter_upwards [PL_congr niceW_M niceW_h hq,
      ae_of_phW continuous_unitMaxwellian unitMaxwellian_pos (Lp.coeFn_zero ℝ 2 _),
      ae_of_phW continuous_halfMaxwellian halfMaxwellian_pos (Lp.coeFn_zero ℝ 2 _)] with p e1 e2 e3
    rw [e1, PL_QL, e2, e3]
  rw [QL_apply, h0, sub_zero]

lemma QL_approxH_tendsto {u : HM1} {q : Hvarpi} (hq : (q : Vec3 × Vec3 → ℝ) =ᵐ[phM]
    QL niceW_M (c0 continuous_unitMaxwellian u)) :
    Tendsto (fun n => QL niceW_h (c0 continuous_halfMaxwellian (approxH u n))) atTop (𝓝 q) := by
  have h1 : Tendsto (fun n => c0 continuous_halfMaxwellian
      (cutD n (hm1ToVMDual1' (Q1L niceW_M u)))) atTop (𝓝 q) := by
    refine tendsto_cut continuous_halfMaxwellian halfMaxwellian_pos _ _ fun n => ?_
    filter_upwards [cutD_dual_c0 n (Q1L niceW_M u), hq] with p e1 e2
    rw [e1, e2]
    rfl
  have h2 := ((QL niceW_h).continuous.tendsto q).comp h1
  rw [QL_eq_self hq] at h2
  exact h2.congr fun n => (QL_approxH u n).symm

end HardSphereFluctuations.Lemma62.FunctionSolutions.FiniteCostDataAux
