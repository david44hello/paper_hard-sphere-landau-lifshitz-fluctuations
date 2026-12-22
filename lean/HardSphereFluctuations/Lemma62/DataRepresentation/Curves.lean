-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.TimeRepresentatives
public import HardSphereFluctuations.Lemma62.FiniteCostData
import HardSphereFluctuations.Lemma62.H2_Basic
import HardSphereFluctuations.Lemma62.H2_Proj

@[expose] public section

/-!
# The source of finite cost as three curves in the reversed time

The invariant part of the source is an `L²` curve in `H_M^1`, and its complement is one `L²` curve in
each of the two dual spaces. The squared norms of the curves add up to the cost.
-/

namespace HardSphereFluctuations.Lemma62.FunctionSolutions

open scoped BigOperators ENNReal
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Spaces
open HardSphereFluctuations.Lemma62.Operators HardSphereFluctuations.Lemma62.EnergySpaces
open HardSphereFluctuations.Lemma62.SolutionAndVariance

namespace DataRepresentationAux

/-! #### Invariant parts -/

/-- `P P f = P f`. -/
theorem proj_proj (f : Vec3 → ℝ) : projInvariants (projInvariants f) = projInvariants f := by
  funext v
  rw [H2.projInvariants_eq (projInvariants f) v, H2.projInvariants_eq f v]
  exact Finset.sum_congr rfl fun i _ => congrArg (· * invBasis i v) (cf_proj f i)

theorem proj_const_mul (c : ℝ) (f : Vec3 → ℝ) (v : Vec3) :
    projInvariants (fun u => c * f u) v = c * projInvariants f v := by
  rw [H2.projInvariants_eq, H2.projInvariants_eq f, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mul_assoc, integral_const_mul]

theorem measurable_projOrthXV {h : Vec3 → Vec3 → ℝ} (hm : Measurable (Function.uncurry h)) :
    Measurable (Function.uncurry (projOrthXV h)) :=
  hm.sub (H2.measurable_projInvariantsXV hm)

/-- The invariant part depends only on the class of the function. -/
theorem projInvariantsXV_congr {h h' : Vec3 → Vec3 → ℝ}
    (hh : Function.uncurry h =ᵐ[phM] Function.uncurry h') :
    (fun p : Vec3 × Vec3 => projInvariantsXV h p.1 p.2) =ᵐ[phM]
      fun p => projInvariantsXV h' p.1 p.2 := by
  filter_upwards [hh, projOrthXV_congr hh] with p h1 h2
  have e : ∀ k : Vec3 → Vec3 → ℝ, projInvariantsXV k p.1 p.2 =
      Function.uncurry k p - Function.uncurry (projOrthXV k) p := fun k => by
    change projInvariants (k p.1) p.2 = k p.1 p.2 - (k p.1 p.2 - projInvariants (k p.1) p.2)
    ring
  rw [e h, e h', h1, h2]

/-- The collision invariants are square integrable against `λ M`. -/
theorem integrable_basis_sq_div (i : Fin 5) :
    Integrable (fun v => (invBasis i v * unitMaxwellian v) ^ 2 /
      (unitMaxwellian v / collisionFreq v)) (volume : Measure Vec3) := by
  obtain ⟨c₁, c₂, hc1, hc2, hF⟩ := H2.freq_bounds
  refine ((H2.M_poly_integrable 3).const_mul (9 * c₂)).mono' ?_ (ae_of_all _ fun v => ?_)
  · exact ((((H2.continuous_invBasis i).mul continuous_unitMaxwellian).pow 2).div
      continuous_unitMaxwellian_div_freq fun v =>
        (div_pos (unitMaxwellian_pos v) (collisionFreq_pos v)).ne').aestronglyMeasurable
  · have h0 := normSq3_nonneg v
    have hM := unitMaxwellian_pos v
    have hl := collisionFreq_pos v
    have e : (invBasis i v * unitMaxwellian v) ^ 2 / (unitMaxwellian v / collisionFreq v) =
        invBasis i v ^ 2 * (unitMaxwellian v * collisionFreq v) := by field_simp
    rw [e, Real.norm_of_nonneg (by positivity)]
    calc invBasis i v ^ 2 * (unitMaxwellian v * collisionFreq v)
        ≤ (9 * (1 + normSq3 v) ^ 2) * (unitMaxwellian v * (c₂ * (1 + normSq3 v))) :=
          mul_le_mul (H2.invBasis_sq_le i v) (mul_le_mul_of_nonneg_left (hF v).2 hM.le)
            (by positivity) (by positivity)
      _ = 9 * c₂ * ((1 + normSq3 v) ^ 3 * unitMaxwellian v) := by ring

/-- If `Q f` lies in `L²(M / λ)`, then `P Q f = 0`. -/
theorem proj_projOrth_ae {f : Vec3 → Vec3 → ℝ}
    (w : HW (fun v => unitMaxwellian v / collisionFreq v))
    (hw : (w : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => projOrthXV f p.1 p.2) :
    ∀ᵐ x ∂(volume : Measure Vec3), ∀ v, projInvariants (projOrth (f x)) v = 0 := by
  have hpos : ∀ v, 0 < unitMaxwellian v / collisionFreq v := fun v =>
    div_pos (unitMaxwellian_pos v) (collisionFreq_pos v)
  have h1 : ∀ᵐ x ∂(volume : Measure Vec3), ∀ i : Fin 5, Integrable
      (fun v => (w : Vec3 × Vec3 → ℝ) (x, v) * (invBasis i v * unitMaxwellian v)) volume :=
    ae_all_iff.mpr fun i => fibre_integrable hpos
      ((H2.continuous_invBasis i).mul continuous_unitMaxwellian).measurable
      (integrable_basis_sq_div i) (measurable_rep w)
      (integrable_sq_rep continuous_unitMaxwellian_div_freq hpos w)
  filter_upwards [h1, Measure.ae_ae_of_ae_prod hw] with x hx hwx v
  refine proj_projOrth (fun i => ?_) v
  have h2 : Integrable (fun u => projOrth (f x) u * (invBasis i u * unitMaxwellian u)) volume :=
    (hx i).congr (hwx.mono fun u hu => congrArg (· * (invBasis i u * unitMaxwellian u)) hu)
  refine (h2.add (integrable_proj_mul (f x) i)).congr (ae_of_all _ fun u => ?_)
  change (f x u - projInvariants (f x) u) * _ + projInvariants (f x) u * _ = _
  ring

/-- `P u = u` for the class `u` of an invariant part. -/
theorem P1L_of_class {u : HM1} {h : Vec3 → Vec3 → ℝ}
    (hu : (c0 continuous_unitMaxwellian u : Vec3 × Vec3 → ℝ) =ᵐ[phM]
      fun p => projInvariantsXV h p.1 p.2) : P1L niceW_M u = u := by
  refine hw1_ext_c0 _ unitMaxwellian_pos ?_
  have h1 : c0 continuous_unitMaxwellian (P1L niceW_M u) =
      PL niceW_M niceW_M (c0 continuous_unitMaxwellian u) := rfl
  rw [h1]
  refine (PL_coe_of niceW_M niceW_M hu).trans (Filter.EventuallyEq.trans ?_ hu.symm)
  exact ae_of_all _ fun p => congrFun (proj_proj (h p.1)) p.2

/-! #### Reversal of time -/

theorem lintegral_time_reverse (t : ℝ) (φ : ℝ → ℝ≥0∞) :
    ∫⁻ s in Set.Icc (0 : ℝ) t, φ (t - s) = ∫⁻ s in Set.Icc (0 : ℝ) t, φ s := by
  have h := (Measure.measurePreserving_sub_left (volume : Measure ℝ) t).restrict_preimage
    (measurableSet_Icc (a := (0 : ℝ)) (b := t))
  rw [Set.preimage_const_sub_Icc, sub_self, sub_zero] at h
  exact h.lintegral_comp_emb (MeasurableEquiv.subLeft t).measurableEmbedding φ

/-! #### `L²` curves with their norms -/

theorem ofReal_norm_sq_lp {E : Type*} [NormedAddCommGroup E] {ν : Measure ℝ} (ρ : Lp E 2 ν) :
    ENNReal.ofReal (‖ρ‖ ^ 2) = ∫⁻ s, ENNReal.ofReal (‖(ρ : ℝ → E) s‖ ^ 2) ∂ν := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (f := (ρ : ℝ → E)) (μ := ν) (p := 2) (by norm_num)
    (Lp.aestronglyMeasurable ρ)
  simp only [NNReal.coe_ofNat, ENNReal.coe_ofNat] at h
  have h1 : ENNReal.ofReal (‖ρ‖ ^ 2) = eLpNorm (ρ : ℝ → E) 2 ν ^ (2 : ℝ) := by
    rw [ENNReal.ofReal_pow (norm_nonneg _), Lp.norm_def,
      ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top ρ)]
    norm_cast
  rw [h1, h]
  refine lintegral_congr fun s => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  norm_cast

theorem ofReal_norm_sq_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ν : Measure ℝ}
    (c : ℝ) (ρ : Lp E 2 ν) :
    ENNReal.ofReal (‖c • ρ‖ ^ 2) =
      ENNReal.ofReal (c ^ 2) * ∫⁻ s, ENNReal.ofReal (‖(ρ : ℝ → E) s‖ ^ 2) ∂ν := by
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ENNReal.ofReal_mul (sq_nonneg c),
    ofReal_norm_sq_lp]

theorem coe_smul_ae {W : Vec3 → ℝ} (hW : Continuous W) (hpos : ∀ v, 0 < W v) (c : ℝ) (u : HW W) :
    ((c • u : HW W) : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => c * (u : Vec3 × Vec3 → ℝ) p := by
  filter_upwards [ae_of_phW hW hpos (Lp.coeFn_smul c u)] with p hp
  rw [hp]; rfl

/-- The `L²` curve of `c r` in `HW1 W`, with its norm. -/
theorem exists_curve_hw1 {W : Vec3 → ℝ} (hW : Continuous W) (hpos : ∀ v, 0 < W v) {t : ℝ} (c : ℝ)
    {r : ℝ → Vec3 → Vec3 → ℝ} (hr : IsMeasurableOn t r)
    (hfin : ∫⁻ s in Set.Icc (0 : ℝ) t, weightedH1SqNorm W (r s) < ⊤) :
    ∃ ρ : Lp (HW1 W hW) 2 (timeVol t),
      (∀ᵐ s ∂(timeVol t), (c0 hW ((ρ : ℝ → HW1 W hW) s) : Vec3 × Vec3 → ℝ) =ᵐ[phM]
        fun p => c * r s p.1 p.2) ∧
      ENNReal.ofReal (‖ρ‖ ^ 2) =
        ENNReal.ofReal (c ^ 2) * ∫⁻ s in Set.Icc (0 : ℝ) t, weightedH1SqNorm W (r s) := by
  obtain ⟨ρ, hρ⟩ := exists_lp_hw1_of_finite hW hpos hr hfin
  refine ⟨c • ρ, ?_, ?_⟩
  · filter_upwards [hρ, Lp.coeFn_smul c ρ] with s h1 h2
    have h3 : c0 hW (((c • ρ : Lp (HW1 W hW) 2 (timeVol t)) : ℝ → HW1 W hW) s) =
        c • c0 hW ((ρ : ℝ → HW1 W hW) s) := by
      rw [h2]; exact (c0 hW).map_smul c _
    rw [h3]
    filter_upwards [coe_smul_ae hW hpos c (c0 hW ((ρ : ℝ → HW1 W hW) s)), h1] with p e1 e2
    rw [e1, e2]; rfl
  · refine (ofReal_norm_sq_smul c ρ).trans (congrArg (ENNReal.ofReal (c ^ 2) * ·) ?_)
    exact lintegral_congr_ae (hρ.mono fun s hs => (weightedH1SqNorm_eq hW hpos _ hs).symm)

/-- The `L²` curve of `c r` in `HW W`, with its norm. -/
theorem exists_curve_hw {W : Vec3 → ℝ} (hW : Continuous W) (hpos : ∀ v, 0 < W v) {t : ℝ} (c : ℝ)
    {r : ℝ → Vec3 → Vec3 → ℝ} (hr : IsMeasurableOn t r)
    (hfin : ∫⁻ s in Set.Icc (0 : ℝ) t, weightedSqNorm W (r s) < ⊤) :
    ∃ ρ : Lp (HW W) 2 (timeVol t),
      (∀ᵐ s ∂(timeVol t), ((ρ : ℝ → HW W) s : Vec3 × Vec3 → ℝ) =ᵐ[phM]
        fun p => c * r s p.1 p.2) ∧
      ENNReal.ofReal (‖ρ‖ ^ 2) =
        ENNReal.ofReal (c ^ 2) * ∫⁻ s in Set.Icc (0 : ℝ) t, weightedSqNorm W (r s) := by
  obtain ⟨ρ, hρ⟩ := exists_lp_hw_of_finite hW hpos hr hfin
  refine ⟨c • ρ, ?_, ?_⟩
  · filter_upwards [hρ, Lp.coeFn_smul c ρ] with s h1 h2
    have h3 : (((c • ρ : Lp (HW W) 2 (timeVol t)) : ℝ → HW W) s) = c • ((ρ : ℝ → HW W) s) := h2
    rw [h3]
    filter_upwards [coe_smul_ae hW hpos c ((ρ : ℝ → HW W) s), h1] with p e1 e2
    rw [e1, e2]; rfl
  · refine (ofReal_norm_sq_smul c ρ).trans (congrArg (ENNReal.ofReal (c ^ 2) * ·) ?_)
    exact lintegral_congr_ae (hρ.mono fun s hs => (weightedSqNorm_eq hW hpos _ hs).symm)

/-- A multiple of `Q f` in `L²(M / λ)` has no invariant part. -/
theorem invariant_part_zero {κ : ℝ} (hκ : κ ≠ 0) {f : Vec3 → Vec3 → ℝ} {w : VMDual1}
    (hw : (c0 continuous_unitMaxwellian_div_freq w : Vec3 × Vec3 → ℝ) =ᵐ[phM]
      fun p => κ * projOrthXV f p.1 p.2) :
    (fun p : Vec3 × Vec3 => projInvariantsXV (fun x v =>
      (c0 continuous_unitMaxwellian_div_freq w : Vec3 × Vec3 → ℝ) (x, v)) p.1 p.2) =ᵐ[phM] 0 := by
  have hW := continuous_unitMaxwellian_div_freq
  have hpos : ∀ v, 0 < unitMaxwellian v / collisionFreq v := fun v =>
    div_pos (unitMaxwellian_pos v) (collisionFreq_pos v)
  have h1 : ((κ⁻¹ • c0 hW w : HW fun v => unitMaxwellian v / collisionFreq v) :
      Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => projOrthXV f p.1 p.2 := by
    filter_upwards [coe_smul_ae hW hpos κ⁻¹ (c0 hW w), hw] with p e1 e2
    rw [e1, e2, inv_mul_cancel_left₀ hκ]
  have h2 := projInvariantsXV_congr
    (h := fun x v => (c0 hW w : Vec3 × Vec3 → ℝ) (x, v))
    (h' := fun x v => κ * projOrthXV f x v) hw
  filter_upwards [h2, Measure.quasiMeasurePreserving_fst.ae (proj_projOrth_ae _ h1)] with p e1 e2
  rw [e1]
  change projInvariants (fun v => κ * projOrth (f p.1) v) p.2 = 0
  rw [proj_const_mul, e2, mul_zero]

/-! #### Assembly of the data -/

theorem norm_sq_nested {A B C D E : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B]
    [NormedAddCommGroup C] [NormedAddCommGroup D] [NormedAddCommGroup E] (a : A) (b : B) (c : C)
    (d : D) (e : E) :
    ‖(WithLp.toLp 2 (WithLp.toLp 2 (a, b), WithLp.toLp 2 (c, WithLp.toLp 2 (d, e))) :
      WithLp 2 (WithLp 2 (A × B) × WithLp 2 (C × WithLp 2 (D × E))))‖ ^ 2 =
      (‖a‖ ^ 2 + ‖b‖ ^ 2) + (‖c‖ ^ 2 + (‖d‖ ^ 2 + ‖e‖ ^ 2)) := by
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2,
    WithLp.prod_norm_sq_eq_of_L2]
  rfl

/-- Classes of the terminal value and of the three source parts form an element of the data space. -/
theorem exists_data_of_curves {κ t δ : ℝ} (hκ : 0 < κ) (ht : 0 < t) {f : Vec3 → Vec3 → ℝ}
    {R : ℝ → Vec3 → Vec3 → ℝ} {u : HM1} {q : Hvarpi}
    (hX : (WithLp.toLp 2 (u, q) : EnergyAmbient) ∈ EnergySpaceX δ)
    (hu : (c0 continuous_unitMaxwellian u : Vec3 × Vec3 → ℝ) =ᵐ[phM] Function.uncurry f)
    (hq : (q : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => Real.sqrt δ * projOrthXV f p.1 p.2)
    (rP : Lp HM1 2 (timeVol t)) (rM : Lp VMDual1 2 (timeVol t)) (rV : Lp VvarpiDual 2 (timeVol t))
    (hP : ∀ᵐ τ ∂(timeVol t), (c0 continuous_unitMaxwellian ((rP : ℝ → HM1) τ) :
      Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => projInvariantsXV (R (t - τ)) p.1 p.2)
    (hM : ∀ᵐ τ ∂(timeVol t), (c0 continuous_unitMaxwellian_div_freq ((rM : ℝ → VMDual1) τ) :
      Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => κ * projOrthXV (R (t - τ)) p.1 p.2)
    (hV : ∀ᵐ τ ∂(timeVol t), ((rV : ℝ → VvarpiDual) τ : Vec3 × Vec3 → ℝ) =ᵐ[phM]
      fun p => κ * projOrthXV (R (t - τ)) p.1 p.2) :
    ∃ d : AdjointDataSpace κ t δ, RepresentsData f R d ∧
      ‖d‖ ^ 2 = (‖u‖ ^ 2 + ‖q‖ ^ 2) + (‖rP‖ ^ 2 + (‖rM‖ ^ 2 + ‖rV‖ ^ 2)) := by
  have hmem := finite_cost_mem_adjointDataSpace (κ := κ) hκ ht hX rP rM rV
    (hP.mono fun τ h => P1L_of_class h)
    (by filter_upwards [hM, hV] with τ h1 h2 using h1.trans h2.symm)
    (hM.mono fun τ h => invariant_part_zero hκ.ne' h)
  exact ⟨⟨_, hmem⟩, ⟨hu, hq, hP, hM, hV⟩, norm_sq_nested u q rP rM rV⟩

/-- The curve of `c r` in the reversed time in `HW1 W`. -/
theorem exists_reversed_curve_hw1 {W : Vec3 → ℝ} (hW : Continuous W) (hpos : ∀ v, 0 < W v) {t : ℝ}
    (c : ℝ) {r : ℝ → Vec3 → Vec3 → ℝ} (hr : IsMeasurableOn t r)
    (hfin : ∫⁻ s in Set.Icc (0 : ℝ) t, weightedH1SqNorm W (r s) < ⊤) :
    ∃ ρ : Lp (HW1 W hW) 2 (timeVol t),
      (∀ᵐ τ ∂(timeVol t), (c0 hW ((ρ : ℝ → HW1 W hW) τ) : Vec3 × Vec3 → ℝ) =ᵐ[phM]
        fun p => c * r (t - τ) p.1 p.2) ∧
      ENNReal.ofReal (‖ρ‖ ^ 2) =
        ENNReal.ofReal (c ^ 2) * ∫⁻ s in Set.Icc (0 : ℝ) t, weightedH1SqNorm W (r s) := by
  have h := lintegral_time_reverse t fun s => weightedH1SqNorm W (r s)
  obtain ⟨ρ, hρ, hn⟩ := exists_curve_hw1 hW hpos c (isMeasurableOn_reverse hr) (h.trans_lt hfin)
  exact ⟨ρ, hρ, hn.trans (congrArg (ENNReal.ofReal (c ^ 2) * ·) h)⟩

/-- The curve of `c r` in the reversed time in `HW W`. -/
theorem exists_reversed_curve_hw {W : Vec3 → ℝ} (hW : Continuous W) (hpos : ∀ v, 0 < W v) {t : ℝ}
    (c : ℝ) {r : ℝ → Vec3 → Vec3 → ℝ} (hr : IsMeasurableOn t r)
    (hfin : ∫⁻ s in Set.Icc (0 : ℝ) t, weightedSqNorm W (r s) < ⊤) :
    ∃ ρ : Lp (HW W) 2 (timeVol t),
      (∀ᵐ τ ∂(timeVol t), ((ρ : ℝ → HW W) τ : Vec3 × Vec3 → ℝ) =ᵐ[phM]
        fun p => c * r (t - τ) p.1 p.2) ∧
      ENNReal.ofReal (‖ρ‖ ^ 2) =
        ENNReal.ofReal (c ^ 2) * ∫⁻ s in Set.Icc (0 : ℝ) t, weightedSqNorm W (r s) := by
  have h := lintegral_time_reverse t fun s => weightedSqNorm W (r s)
  obtain ⟨ρ, hρ, hn⟩ := exists_curve_hw hW hpos c (isMeasurableOn_reverse hr) (h.trans_lt hfin)
  exact ⟨ρ, hρ, hn.trans (congrArg (ENNReal.ofReal (c ^ 2) * ·) h)⟩

theorem div_freq_pos {W : Vec3 → ℝ} (hpos : ∀ v, 0 < W v) (v : Vec3) : 0 < W v / collisionFreq v :=
  div_pos (hpos v) (collisionFreq_pos v)

/-- The three parts of the cost of a measurable source. -/
theorem adjointSourceCost_split {κ t : ℝ} {R : ℝ → Vec3 → Vec3 → ℝ} (hR : IsMeasurableOn t R) :
    adjointSourceCost κ t R =
      (∫⁻ s in Set.Icc (0 : ℝ) t, weightedH1SqNorm unitMaxwellian (projInvariantsXV (R s))) +
      (ENNReal.ofReal (κ ^ 2) * (∫⁻ s in Set.Icc (0 : ℝ) t,
          weightedH1SqNorm (fun v => unitMaxwellian v / collisionFreq v) (projOrthXV (R s))) +
        ENNReal.ofReal (κ ^ 2) * ∫⁻ s in Set.Icc (0 : ℝ) t,
          weightedSqNorm (fun v => halfMaxwellian v / collisionFreq v) (projOrthXV (R s))) := by
  unfold adjointSourceCost
  rw [lintegral_add_right' _ (aemeasurable_restrict_of_measurable_subtype measurableSet_Icc
      (measurable_weightedSqNorm continuous_halfMaxwellian_div_freq
        (isMeasurableOn_projOrthXV hR).1)), mul_add]

theorem ofReal_sum_sq (a b c d e : ℝ) :
    ENNReal.ofReal ((a ^ 2 + b ^ 2) + (c ^ 2 + (d ^ 2 + e ^ 2))) = ENNReal.ofReal (a ^ 2 + b ^ 2) +
      (ENNReal.ofReal (c ^ 2) + (ENNReal.ofReal (d ^ 2) + ENNReal.ofReal (e ^ 2))) := by
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (sq_nonneg c) (by positivity),
    ENNReal.ofReal_add (sq_nonneg d) (sq_nonneg e)]

end DataRepresentationAux

end HardSphereFluctuations.Lemma62.FunctionSolutions
