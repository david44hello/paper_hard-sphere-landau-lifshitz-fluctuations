-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.FiniteCostData.Operators

@[expose] public section

/-!
# The velocity cut-off on the dual space `(V_M')^1`

`cutD n` is the multiplication by `cut n` from `(V_M')^1` to `H_ϖ^1`. The projection `P` of a cut-off
function factors through the bounded operator `projD : (V_M')^1 → H_M^1`. So it is bounded uniformly in
`n`, and it tends to `P u`.
-/

namespace HardSphereFluctuations.Lemma62.FunctionSolutions.FiniteCostDataAux

open scoped BigOperators ENNReal
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Spaces
open HardSphereFluctuations.Lemma62.Operators HardSphereFluctuations.Lemma62.EnergySpaces
open HardSphereFluctuations.Lemma62.SolutionAndVariance

/-! ### The operators -/

/-- Multiplication by `cut n` from `(V_M')^1` to `H_ϖ^1`. -/
noncomputable def cutD (n : ℕ) : VMDual1 →L[ℝ] Hvarpi1 :=
  cut1L n continuous_unitMaxwellian_div_freq dualM_pos continuous_halfMaxwellian halfMaxwellian_pos

/-- `P` from `(V_M')^1` to `H_M^1`. -/
noncomputable def projD : VMDual1 →L[ℝ] HM1 :=
  P1R (projW_dual niceW_M) continuous_unitMaxwellian_div_freq continuous_unitMaxwellian

/-- `P` from `L²(M / λ)` to `H_ϖ`. -/
noncomputable def projDh : HW dualM →L[ℝ] Hvarpi := PR (projW_dual niceW_h)

/-- `P` from `H_M^1` to `H_ϖ^1`. -/
noncomputable def projMh : HM1 →L[ℝ] Hvarpi1 :=
  P1R (projW_nice niceW_M niceW_h) continuous_unitMaxwellian continuous_halfMaxwellian

lemma cutD_c0 (n : ℕ) (u : VMDual1) :
    (c0 continuous_halfMaxwellian (cutD n u) : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p =>
      cut n p.2 * (c0 continuous_unitMaxwellian_div_freq u : Vec3 × Vec3 → ℝ) p :=
  cut1L_c0 n continuous_unitMaxwellian_div_freq dualM_pos continuous_halfMaxwellian
    halfMaxwellian_pos u

lemma cutD_cG (n : ℕ) (u : VMDual1) (j : Fin 3) :
    (cG continuous_halfMaxwellian j (cutD n u) : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p =>
      cut n p.2 * (cG continuous_unitMaxwellian_div_freq j u : Vec3 × Vec3 → ℝ) p :=
  cut1L_cG n continuous_unitMaxwellian_div_freq dualM_pos continuous_halfMaxwellian
    halfMaxwellian_pos u j

/-! ### Representatives of the embeddings -/

lemma dual_c0 (h : HM1) :
    (c0 continuous_unitMaxwellian_div_freq (hm1ToVMDual1' h) : Vec3 × Vec3 → ℝ) =ᵐ[phM]
      c0 continuous_unitMaxwellian h := by
  rw [c0_apply, c0_apply]
  unfold hm1ToVMDual1'
  exact hw1Embed_comp0 _ _ _ _ _ _ h

lemma dual_cG (h : HM1) (j : Fin 3) :
    (cG continuous_unitMaxwellian_div_freq j (hm1ToVMDual1' h) : Vec3 × Vec3 → ℝ) =ᵐ[phM]
      cG continuous_unitMaxwellian j h := by
  rw [cG_apply, cG_apply]
  unfold hm1ToVMDual1'
  exact hw1Embed_compG _ _ _ _ _ _ h j

lemma jM_c0 (h : Hvarpi1) :
    (c0 continuous_unitMaxwellian (j_varpi_to_M h) : Vec3 × Vec3 → ℝ) =ᵐ[phM]
      c0 continuous_halfMaxwellian h := j_comp0 h

lemma jM_cG (h : Hvarpi1) (j : Fin 3) :
    (cG continuous_unitMaxwellian j (j_varpi_to_M h) : Vec3 × Vec3 → ℝ) =ᵐ[phM]
      cG continuous_halfMaxwellian j h := j_compG h j

lemma dualh_coe (q : Hvarpi) : (hvarpiToVvarpiDual' q : Vec3 × Vec3 → ℝ) =ᵐ[phM] q := by
  unfold hvarpiToVvarpiDual'
  exact lpEmbed_coe _ _ _ _ _ _ q

/-! ### The projection factors through the dual space -/

/-- `P h` depends on `h ∈ H_M^1` only through its class in `(V_M')^1`. -/
lemma P1L_eq_projD (h : HM1) : P1L niceW_M h = projD (hm1ToVMDual1' h) :=
  Subtype.ext (amb_ext
    (HW_ext (PR_congr (projW_nice niceW_M niceW_M) (projW_dual niceW_M) (dual_c0 h).symm))
    fun j => HW_ext (PR_congr (projW_nice niceW_M niceW_M) (projW_dual niceW_M) (dual_cG h j).symm))

lemma PL_eq_projDh (h : Hvarpi1) : PL niceW_h niceW_h (c0 continuous_halfMaxwellian h) =
    projDh (c0 continuous_unitMaxwellian_div_freq (hm1ToVMDual1' (j_varpi_to_M h))) :=
  HW_ext (PR_congr (projW_nice niceW_h niceW_h) (projW_dual niceW_h)
    ((dual_c0 _).trans (jM_c0 h)).symm)

/-- A function without invariant part is in the kernel of `P` on `(V_M')^1`. -/
lemma projD_eq_zero {u : VMDual1} (hP : (fun p : Vec3 × Vec3 => projInvariantsXV
    (fun x v => (c0 continuous_unitMaxwellian_div_freq u : Vec3 × Vec3 → ℝ) (x, v)) p.1 p.2)
      =ᵐ[phM] 0) : projD u = 0 := by
  refine hw1_ext_c0 continuous_unitMaxwellian unitMaxwellian_pos ?_
  have h1 : c0 continuous_unitMaxwellian (projD u) = 0 := PR_eq_zero (projW_dual niceW_M) hP
  rw [h1, (c0 continuous_unitMaxwellian).map_zero]

lemma projDh_eq_zero {u : VMDual1} (hP : (fun p : Vec3 × Vec3 => projInvariantsXV
    (fun x v => (c0 continuous_unitMaxwellian_div_freq u : Vec3 × Vec3 → ℝ) (x, v)) p.1 p.2)
      =ᵐ[phM] 0) : projDh (c0 continuous_unitMaxwellian_div_freq u) = 0 :=
  PR_eq_zero (projW_dual niceW_h) hP

/-! ### The cut-off in the dual norm -/

/-- The cut-off of `u`, again in `(V_M')^1`. -/
noncomputable def cutDD (n : ℕ) (u : VMDual1) : VMDual1 := hm1ToVMDual1' (j_varpi_to_M (cutD n u))

lemma cutDD_c0 (n : ℕ) (u : VMDual1) :
    (c0 continuous_unitMaxwellian_div_freq (cutDD n u) : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p =>
      cut n p.2 * (c0 continuous_unitMaxwellian_div_freq u : Vec3 × Vec3 → ℝ) p :=
  (dual_c0 _).trans ((jM_c0 _).trans (cutD_c0 n u))

lemma cutDD_cG (n : ℕ) (u : VMDual1) (j : Fin 3) :
    (cG continuous_unitMaxwellian_div_freq j (cutDD n u) : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p =>
      cut n p.2 * (cG continuous_unitMaxwellian_div_freq j u : Vec3 × Vec3 → ℝ) p :=
  (dual_cG _ j).trans ((jM_cG _ j).trans (cutD_cG n u j))

lemma cutDD_norm_le (n : ℕ) (u : VMDual1) : ‖cutDD n u‖ ≤ ‖u‖ :=
  norm_cut1_le continuous_unitMaxwellian_div_freq dualM_pos (cutDD_c0 n u) (cutDD_cG n u)

lemma cutDD_tendsto (u : VMDual1) : Tendsto (fun n => cutDD n u) atTop (𝓝 u) :=
  tendsto_cut1 continuous_unitMaxwellian_div_freq dualM_pos (fun n => cutDD_c0 n u)
    fun n => cutDD_cG n u

/-! ### The three components of a cut-off source -/

lemma P1L_cutD (n : ℕ) (u : VMDual1) :
    P1L niceW_M (j_varpi_to_M (cutD n u)) = projD (cutDD n u) := P1L_eq_projD _

lemma Q1L_cutD (n : ℕ) (u : VMDual1) : hm1ToVMDual1' (Q1L niceW_M (j_varpi_to_M (cutD n u))) =
    cutDD n u - hm1ToVMDual1' (projD (cutDD n u)) := by
  rw [← P1L_cutD]
  exact hm1ToVMDual1'.map_sub _ _

lemma QL_cutD (n : ℕ) (u : VMDual1) :
    hvarpiToVvarpiDual' (QL niceW_h (c0 continuous_halfMaxwellian (cutD n u))) =
      hvarpiToVvarpiDual' (c0 continuous_halfMaxwellian (cutD n u)) -
        hvarpiToVvarpiDual' (projDh (c0 continuous_unitMaxwellian_div_freq (cutDD n u))) := by
  rw [QL_apply, PL_eq_projDh, hvarpiToVvarpiDual'.map_sub]
  rfl

lemma cutD_dualh {u : VMDual1} {w : VvarpiDual}
    (huw : (c0 continuous_unitMaxwellian_div_freq u : Vec3 × Vec3 → ℝ) =ᵐ[phM] w) (n : ℕ) :
    (hvarpiToVvarpiDual' (c0 continuous_halfMaxwellian (cutD n u)) : Vec3 × Vec3 → ℝ) =ᵐ[phM]
      fun p => cut n p.2 * (w : Vec3 × Vec3 → ℝ) p := by
  filter_upwards [dualh_coe (c0 continuous_halfMaxwellian (cutD n u)), cutD_c0 n u, huw]
    with p e1 e2 e3
  rw [e1, e2, e3]

lemma norm_sub_comp_le {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (T : E →L[ℝ] F) (S : G →L[ℝ] E) {x : F} {y : G} {a b : ℝ} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) :
    ‖x - T (S y)‖ ≤ a + ‖T‖ * (‖S‖ * b) := by
  refine (norm_sub_le _ _).trans (add_le_add hx ((T.le_opNorm _).trans ?_))
  refine mul_le_mul_of_nonneg_left ((S.le_opNorm y).trans ?_) (norm_nonneg T)
  exact mul_le_mul_of_nonneg_left hy (norm_nonneg S)

lemma P1L_cutD_norm_le (n : ℕ) (u : VMDual1) :
    ‖P1L niceW_M (j_varpi_to_M (cutD n u))‖ ≤ ‖projD‖ * ‖u‖ := by
  rw [P1L_cutD]
  exact (projD.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (cutDD_norm_le n u) (norm_nonneg projD))

lemma Q1L_cutD_norm_le (n : ℕ) (u : VMDual1) :
    ‖hm1ToVMDual1' (Q1L niceW_M (j_varpi_to_M (cutD n u)))‖ ≤
      ‖u‖ + ‖hm1ToVMDual1'‖ * (‖projD‖ * ‖u‖) := by
  rw [Q1L_cutD]
  exact norm_sub_comp_le hm1ToVMDual1' projD (cutDD_norm_le n u) (cutDD_norm_le n u)

lemma QL_cutD_norm_le (n : ℕ) {u : VMDual1} {w : VvarpiDual}
    (huw : (c0 continuous_unitMaxwellian_div_freq u : Vec3 × Vec3 → ℝ) =ᵐ[phM] w) :
    ‖hvarpiToVvarpiDual' (QL niceW_h (c0 continuous_halfMaxwellian (cutD n u)))‖ ≤
      ‖w‖ + ‖hvarpiToVvarpiDual'‖ * (‖projDh‖ * ‖u‖) := by
  rw [QL_cutD]
  exact norm_sub_comp_le hvarpiToVvarpiDual' projDh
    (norm_cut_le continuous_halfMaxwellian_div_freq dualh_pos (cutD_dualh huw n))
    ((c0_norm_le _ _).trans (cutDD_norm_le n u))

lemma common_bound {a b c d x w : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hx : 0 ≤ x) (hw : 0 ≤ w) :
    a * x ≤ (a + 1 + b * a + c * d) * x + w ∧
      x + b * (a * x) ≤ (a + 1 + b * a + c * d) * x + w ∧
      w + c * (d * x) ≤ (a + 1 + b * a + c * d) * x + w := by
  have p1 : 0 ≤ a * x := by positivity
  have p2 : 0 ≤ b * (a * x) := by positivity
  have p3 : 0 ≤ c * (d * x) := by positivity
  have e : (a + 1 + b * a + c * d) * x + w = a * x + x + b * (a * x) + c * (d * x) + w := by ring
  rw [e]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Bounds of the three components of a cut-off source, uniform in `n`. -/
lemma exists_cutD_bound : ∃ K : ℝ, ∀ (n : ℕ) (u : VMDual1) (w : VvarpiDual),
    (c0 continuous_unitMaxwellian_div_freq u : Vec3 × Vec3 → ℝ) =ᵐ[phM] w →
    ‖P1L niceW_M (j_varpi_to_M (cutD n u))‖ ≤ K * ‖u‖ + ‖w‖ ∧
    ‖hm1ToVMDual1' (Q1L niceW_M (j_varpi_to_M (cutD n u)))‖ ≤ K * ‖u‖ + ‖w‖ ∧
    ‖hvarpiToVvarpiDual' (QL niceW_h (c0 continuous_halfMaxwellian (cutD n u)))‖ ≤
      K * ‖u‖ + ‖w‖ :=
  ⟨_, fun n u w huw =>
    have h := common_bound (norm_nonneg projD) (norm_nonneg hm1ToVMDual1')
      (norm_nonneg hvarpiToVvarpiDual') (norm_nonneg projDh) (norm_nonneg u) (norm_nonneg w)
    ⟨(P1L_cutD_norm_le n u).trans h.1, (Q1L_cutD_norm_le n u).trans h.2.1,
      (QL_cutD_norm_le n huw).trans h.2.2⟩⟩

/-- Convergence of the three components for a function without invariant part. -/
lemma cutD_tendsto (u : VMDual1) (w : VvarpiDual)
    (huw : (c0 continuous_unitMaxwellian_div_freq u : Vec3 × Vec3 → ℝ) =ᵐ[phM] w)
    (hP : (fun p : Vec3 × Vec3 => projInvariantsXV
      (fun x v => (c0 continuous_unitMaxwellian_div_freq u : Vec3 × Vec3 → ℝ) (x, v)) p.1 p.2)
        =ᵐ[phM] 0) :
    Tendsto (fun n => P1L niceW_M (j_varpi_to_M (cutD n u))) atTop (𝓝 0) ∧
      Tendsto (fun n => hm1ToVMDual1' (Q1L niceW_M (j_varpi_to_M (cutD n u)))) atTop (𝓝 u) ∧
      Tendsto (fun n => hvarpiToVvarpiDual'
        (QL niceW_h (c0 continuous_halfMaxwellian (cutD n u)))) atTop (𝓝 w) := by
  have h1 : Tendsto (fun n => projD (cutDD n u)) atTop (𝓝 0) := by
    have h := (projD.continuous.tendsto u).comp (cutDD_tendsto u)
    rwa [projD_eq_zero hP] at h
  have h2 : Tendsto (fun n => projDh (c0 continuous_unitMaxwellian_div_freq (cutDD n u))) atTop
      (𝓝 0) := by
    have h := ((projDh.comp (c0 continuous_unitMaxwellian_div_freq)).continuous.tendsto u).comp
      (cutDD_tendsto u)
    rwa [show (projDh.comp (c0 continuous_unitMaxwellian_div_freq)) u = 0 from
      projDh_eq_zero hP] at h
  have h3 : Tendsto (fun n => hvarpiToVvarpiDual' (c0 continuous_halfMaxwellian (cutD n u))) atTop
      (𝓝 w) := tendsto_cut continuous_halfMaxwellian_div_freq dualh_pos _ _ (cutD_dualh huw)
  have h4 := (hm1ToVMDual1'.continuous.tendsto 0).comp h1
  have h5 := (hvarpiToVvarpiDual'.continuous.tendsto 0).comp h2
  rw [hm1ToVMDual1'.map_zero] at h4
  rw [hvarpiToVvarpiDual'.map_zero] at h5
  refine ⟨h1.congr fun n => (P1L_cutD n u).symm, ?_, ?_⟩
  · have h := (cutDD_tendsto u).sub h4
    rw [sub_zero] at h
    exact h.congr fun n => (Q1L_cutD n u).symm
  · have h := h3.sub h5
    rw [sub_zero] at h
    exact h.congr fun n => (QL_cutD n u).symm

/-! ### The invariant part in `H_ϖ^1` -/

lemma proj_idem (f : Vec3 → ℝ) : projInvariants (projInvariants f) = projInvariants f := by
  rw [proj_eq_comb (projInvariants f)]
  simp only [cf_proj]
  exact (proj_eq_comb f).symm

/-- `Q P = 0`, with `P` between two weights. -/
lemma QL_PR {W₁ W₂ : Vec3 → ℝ} (h : ProjW W₁ W₂) (h2 : NiceW W₂) (u : HW W₁) :
    QL h2 (PR h u) = 0 := by
  refine HW_ext ?_
  filter_upwards [QL_coe_of h2 (PR_coe h u),
    ae_of_phW h2.cont h2.pos (Lp.coeFn_zero ℝ 2 (phaseMeasureW W₂))] with p e1 e2
  rw [e1, e2]
  change projInvariants (fun v => (u : Vec3 × Vec3 → ℝ) (p.1, v)) p.2 -
    projInvariants (projInvariants fun v => (u : Vec3 × Vec3 → ℝ) (p.1, v)) p.2 = 0
  rw [proj_idem, sub_self]

lemma j_projMh (u : HM1) : j_varpi_to_M (projMh u) = P1L niceW_M u :=
  Subtype.ext (amb_ext
    (HW_ext ((jM_c0 _).trans (PR_congr (projW_nice niceW_M niceW_h) (projW_nice niceW_M niceW_M)
      (Filter.EventuallyEq.refl _ _))))
    fun j => HW_ext ((jM_cG _ j).trans (PR_congr (projW_nice niceW_M niceW_h)
      (projW_nice niceW_M niceW_M) (Filter.EventuallyEq.refl _ _))))

lemma QL_projMh (u : HM1) : QL niceW_h (c0 continuous_halfMaxwellian (projMh u)) = 0 :=
  QL_PR (projW_nice niceW_M niceW_h) niceW_h _

end HardSphereFluctuations.Lemma62.FunctionSolutions.FiniteCostDataAux
