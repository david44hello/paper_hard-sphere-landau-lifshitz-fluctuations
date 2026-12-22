-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.AdjointQProjection_Core
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic

@[expose] public section

/-!
`{(1 - Δ_x) f : f ∈ C²_c}` is total in `HW W`: a functional `Λ` vanishing on it gives
bounded solutions `h ↦ Λ(f(· + h, ·))` of `ΔF = F` on `ℝ³`, which vanish by the maximum principle.
-/

namespace HardSphereFluctuations.Lemma62.QProjection

open scoped BigOperators ENNReal Topology ContDiff
open MeasureTheory Set Filter
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Spaces
open HardSphereFluctuations.Lemma62.Operators

/-! ### Bounded solutions of `ΔF = F` -/

lemma snd_deriv_nonpos {g g₁ : ℝ → ℝ} {a : ℝ} (h1 : ∀ s, HasDerivAt g (g₁ s) s)
    (h2 : HasDerivAt g₁ a 0) (hm : ∀ s, g s ≤ g 0) : a ≤ 0 := by
  by_contra ha
  rw [not_le] at ha
  have hd : deriv g = g₁ := funext fun s => (h1 s).deriv
  have hmax : IsLocalMax g 0 := Eventually.of_forall hm
  have h0 : deriv g 0 = 0 := by rw [hd]; exact hmax.hasDerivAt_eq_zero (h1 0)
  have hmin : IsLocalMin g 0 :=
    isLocalMin_of_deriv_deriv_pos (by rw [hd, h2.deriv]; exact ha) h0 (h1 0).continuousAt
  have hc : g =ᶠ[𝓝 0] fun _ => g 0 := by
    filter_upwards [hmin] with s hs
    exact le_antisymm (hm s) hs
  have hc' : g₁ =ᶠ[𝓝 0] fun _ => 0 := by
    have h3 := hc.deriv
    rw [hd] at h3
    simpa using h3
  have h4 := hc'.deriv_eq
  rw [h2.deriv, deriv_const] at h4
  exact ha.ne' h4

lemma abs_le_cosh (x : ℝ) : |x| ≤ Real.cosh x := by
  rw [← Real.cosh_abs]
  exact (Real.self_le_sinh_iff.mpr (abs_nonneg x)).trans (Real.sinh_lt_cosh _).le

lemma norm_le_sum_cosh (h : Vec3) : ‖h‖ ≤ ∑ i : Fin 3, Real.cosh (h i) := by
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => (Real.cosh_pos _).le)).mpr fun i => ?_
  rw [Real.norm_eq_abs]
  exact (abs_le_cosh _).trans
    (Finset.single_le_sum (f := fun i => Real.cosh (h i)) (fun i _ => (Real.cosh_pos _).le)
      (Finset.mem_univ i))

lemma lap_eq_nonpos {F : Vec3 → ℝ} {F₁ F₂ : Fin 3 → Vec3 → ℝ} (hc : Continuous F) {B : ℝ}
    (hB : ∀ h, F h ≤ B)
    (h1 : ∀ j h s, HasDerivAt (fun s : ℝ => F (h + s • Pi.single j (1 : ℝ)))
      (F₁ j (h + s • Pi.single j (1 : ℝ))) s)
    (h2 : ∀ j h, HasDerivAt (fun s : ℝ => F₁ j (h + s • Pi.single j (1 : ℝ))) (F₂ j h) 0)
    (hL : ∀ h, ∑ j : Fin 3, F₂ j h = F h) (h : Vec3) : F h ≤ 0 := by
  set b : Vec3 → ℝ := fun h => ∑ i : Fin 3, Real.cosh (h i) with hb
  have hbc : Continuous b := by
    refine continuous_finsetSum _ fun i _ => ?_
    exact Real.continuous_cosh.comp (continuous_apply i)
  have key : ∀ ε : ℝ, 0 < ε → ∀ h, F h ≤ ε * b h := by
    intro ε hε h
    have hcoe : Tendsto (fun h => F h - ε * b h) (cocompact Vec3) atBot := by
      have h3 : Tendsto (fun h : Vec3 => B + -(ε * ‖h‖)) (cocompact Vec3) atBot :=
        tendsto_atBot_add_const_left _ _
          (tendsto_neg_atTop_atBot.comp ((tendsto_norm_cocompact_atTop (E := Vec3)).const_mul_atTop hε))
      refine tendsto_atBot_mono (fun h => ?_) h3
      have := mul_le_mul_of_nonneg_left (norm_le_sum_cosh h) hε.le
      linarith [hB h]
    obtain ⟨h₀, hmax⟩ := (hc.sub (hbc.const_mul ε)).exists_forall_ge hcoe
    have hj : ∀ j, F₂ j h₀ - ε * Real.cosh (h₀ j) ≤ 0 := fun j => by
      set e : Vec3 := Pi.single j (1 : ℝ) with he
      have hci : ∀ (i : Fin 3) (s : ℝ), HasDerivAt (fun s : ℝ => Real.cosh ((h₀ + s • e) i))
          (Real.sinh ((h₀ + s • e) i) * e i) s := fun i s => by
        have h4 : HasDerivAt (fun s : ℝ => (h₀ + s • e) i) (e i) s := by
          have := ((hasDerivAt_id s).mul_const (e i)).const_add (h₀ i)
          simpa using this
        exact h4.cosh
      have hb1 : ∀ s : ℝ, HasDerivAt (fun s : ℝ => b (h₀ + s • e)) (Real.sinh (h₀ j + s)) s := fun s => by
        have h5 := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hci i s
        refine h5.congr_deriv ?_
        rw [Finset.sum_eq_single j]
        · simp [he]
        · intro i _ hij
          simp [he, hij]
        · simp
      have hb2 : HasDerivAt (fun s : ℝ => Real.sinh (h₀ j + s)) (Real.cosh (h₀ j)) 0 := by
        have h6 := (((hasDerivAt_id (0 : ℝ)).const_add (h₀ j)).sinh)
        simpa using h6
      refine snd_deriv_nonpos (g := fun s => F (h₀ + s • e) - ε * b (h₀ + s • e))
        (g₁ := fun s => F₁ j (h₀ + s • e) - ε * Real.sinh (h₀ j + s))
        (fun s => (h1 j h₀ s).sub ((hb1 s).const_mul ε)) ((h2 j h₀).sub (hb2.const_mul ε)) fun s => ?_
      have h7 := hmax (h₀ + s • e)
      simpa using h7
    have hs : F h₀ - ε * b h₀ ≤ 0 := by
      have h8 := Finset.sum_nonpos fun j (_ : j ∈ Finset.univ) => hj j
      rwa [Finset.sum_sub_distrib, hL, ← Finset.mul_sum] at h8
    have h9 : F h - ε * b h ≤ F h₀ - ε * b h₀ := hmax h
    linarith
  have hbp : 0 < b h := Finset.sum_pos (fun i _ => Real.cosh_pos _) Finset.univ_nonempty
  by_contra hn
  rw [not_le] at hn
  have h9 := key (F h / (2 * b h)) (by positivity) h
  have h10 : F h / (2 * b h) * b h = F h / 2 := by field_simp
  linarith

/-! ### Translations of the smooth core -/

/-- `f(x + h, v)`. -/
noncomputable def trC (h : Vec3) (f : SmoothCore) : SmoothCore where
  fn := fun p => f.fn (p.1 + h, p.2)
  contDiff := f.contDiff.comp (by fun_prop)
  compactSupport :=
    f.compactSupport.comp_homeomorph ((Homeomorph.addRight h).prodCongr (Homeomorph.refl Vec3))

lemma trC_c2 (h : Vec3) (f : SmoothCore) (hf : ContDiff ℝ 2 f.fn) : ContDiff ℝ 2 (trC h f).fn :=
  hf.comp (by fun_prop)

lemma gradX_trC (h : Vec3) (f : SmoothCore) (j : Fin 3) (x v : Vec3) :
    gradX (fun y u => (trC h f).fn (y, u)) j x v = gradX (fun y u => f.fn (y, u)) j (x + h) v := by
  change fderiv ℝ (fun y : Vec3 => f.fn (y + h, v)) x _ = _
  rw [fderiv_comp_add_right (f := fun y : Vec3 => f.fn (y, v))]
  rfl

lemma dj_trC (j : Fin 3) (h : Vec3) (f : SmoothCore) (hf : ContDiff ℝ 2 f.fn) :
    dj j (trC h f) (trC_c2 h f hf) = trC h (dj j f hf) :=
  core_ext (funext fun p => gradX_trC h f j p.1 p.2)

lemma trC_zero (f : SmoothCore) : trC 0 f = f :=
  core_ext (funext fun p => by change f.fn (p.1 + 0, p.2) = _; rw [add_zero])

/-- The translation as a continuous family of maps. -/
noncomputable def trF (h : Vec3) : C(Vec3 × Vec3, Vec3 × Vec3) := ⟨fun p => (p.1 + h, p.2), by fun_prop⟩

lemma continuous_trF : Continuous trF := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  change Continuous fun q : Vec3 × (Vec3 × Vec3) => (q.2.1 + q.1, q.2.2)
  fun_prop

section
variable {W : Vec3 → ℝ} (hW : Continuous W) (hpos : ∀ v, 0 < W v)

include hW in
lemma mp_trF (h : Vec3) : MeasurePreserving (trF h) (phaseMeasureW W) (phaseMeasureW W) := by
  have h1 : MeasurePreserving (trF h) phM phM :=
    (measurePreserving_add_right (volume : Measure Vec3) h).prod (MeasurePreserving.id _)
  refine ⟨(trF h).continuous.measurable, ?_⟩
  ext s hs
  have hm := (trF h).continuous.measurable
  rw [Measure.map_apply hm hs, phaseMeasureW, withDensity_apply _ (hm hs), withDensity_apply _ hs]
  exact h1.setLIntegral_comp_preimage hs (measurable_weight hW).ennreal_ofReal

lemma c0_trC (h : Vec3) (f : SmoothCore) : c0 hW (sE W hW (trC h f)) =
    Lp.compMeasurePreserving (trF h) (mp_trF hW h) (c0 hW (sE W hW f)) := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_compMeasurePreserving (c0 hW (sE W hW f)) (mp_trF hW h),
    (mp_trF hW h).quasiMeasurePreserving.ae (f.memLp_phaseMeasureW W hW).coeFn_toLp,
    ((trC h f).memLp_phaseMeasureW W hW).coeFn_toLp] with p e1 e2 e3
  rw [e1]
  exact e3.trans e2.symm

lemma trC_continuous (f : SmoothCore) : Continuous fun h => c0 hW (sE W hW (trC h f)) := by
  have : IsFiniteMeasureOnCompacts (phaseMeasureW W) := isFiniteMeasureOnCompacts_phaseMeasureW W hW
  simp only [c0_trC]
  exact Continuous.compMeasurePreservingLp (f := fun _ : Vec3 => c0 hW (sE W hW f)) (g := trF)
    continuous_const continuous_trF (mp_trF hW) (by norm_num)

lemma trC_norm (h : Vec3) (f : SmoothCore) :
    ‖c0 hW (sE W hW (trC h f))‖ = ‖c0 hW (sE W hW f)‖ := by
  rw [c0_trC, Lp.norm_compMeasurePreserving]

include hW in
lemma int_box (R C : ℝ) : Integrable (fun p : Vec3 × Vec3 => W p.2 *
    (Set.indicator (Metric.closedBall (0 : Vec3 × Vec3) R) (fun _ => C) p) ^ 2) phM := by
  have h1 : (fun p : Vec3 × Vec3 => W p.2 *
      (Set.indicator (Metric.closedBall (0 : Vec3 × Vec3) R) (fun _ => C) p) ^ 2) =
      Set.indicator (Metric.closedBall (0 : Vec3 × Vec3) R) (fun p => W p.2 * C ^ 2) := by
    funext p
    by_cases hp : p ∈ Metric.closedBall (0 : Vec3 × Vec3) R <;> simp [hp]
  rw [h1, integrable_indicator_iff Metric.isClosed_closedBall.measurableSet]
  exact ((hW.comp continuous_snd).mul continuous_const).continuousOn.integrableOn_compact
    (isCompact_closedBall _ _)

include hpos in
lemma trC_deriv (f : SmoothCore) (j : Fin 3) (h : Vec3) (s : ℝ) :
    HasDerivAt (fun s : ℝ => c0 hW (sE W hW (trC (h + s • Pi.single j (1 : ℝ)) f)))
      (cG hW j (sE W hW (trC (h + s • Pi.single j (1 : ℝ)) f))) s := by
  obtain ⟨C, hC, _, hb⟩ := core_bounds f
  obtain ⟨R, hR, hz⟩ := core_radius f
  set e : Vec3 := Pi.single j (1 : ℝ) with he
  have hen : ‖e‖ = 1 := by rw [he, Pi.norm_single, norm_one]
  set R' : ℝ := R + ‖h‖ + (|s| + 1) with hR'
  refine hasDerivAt_HW hW hpos (Φ := fun s p => f.fn (p.1 + (h + s • e), p.2))
    (Φ' := fun s p => dX f (p.1 + (h + s • e)) p.2 e)
    (b := Set.indicator (Metric.closedBall (0 : Vec3 × Vec3) R') (fun _ => C))
    (fun s => c0_sE hW hpos _) ?_ (fun s' _ p => ?_) (fun s' hs' p => ?_) (int_box hW R' C)
  · filter_upwards [cG_sE hW hpos (trC (h + s • e) f) j] with p hp
    rw [hp]
    simp only [gradX_trC, gradX_core, he]
  · have h1 : HasDerivAt (fun s : ℝ => p.1 + (h + s • e)) e s' := by
      have h2 := (((hasDerivAt_id s').smul_const e).const_add h).const_add p.1
      simpa using h2
    have h3 := (hasFDerivAt_core f (p.1 + (h + s' • e)) p.2).comp_hasDerivAt s' h1
    exact h3
  · have hs1 : |s'| ≤ |s| + 1 := by
      have h3 : |s' - s| < 1 := by simpa [Real.dist_eq] using hs'
      have h4 := abs_sub_abs_le_abs_sub s' s
      linarith
    have h5 : |dX f (p.1 + (h + s' • e)) p.2 e| ≤ C := by
      have h6 := (dX f (p.1 + (h + s' • e)) p.2).le_opNorm e
      rw [hen, mul_one, Real.norm_eq_abs] at h6
      exact h6.trans (hb _ _)
    by_cases hp : p ∈ Metric.closedBall (0 : Vec3 × Vec3) R'
    · rw [Set.indicator_of_mem hp]; exact h5
    · rw [Set.indicator_of_notMem hp]
      rw [mem_closedBall_zero_iff, not_le, Prod.norm_def, lt_max_iff] at hp
      have h7 : R < ‖p.1 + (h + s' • e)‖ ∨ R < ‖p.2‖ := by
        rcases hp with hp | hp
        · left
          have h8 : ‖p.1‖ ≤ ‖p.1 + (h + s' • e)‖ + ‖h + s' • e‖ := by
            have := norm_sub_le (p.1 + (h + s' • e)) (h + s' • e)
            rwa [add_sub_cancel_right] at this
          have h9 : ‖h + s' • e‖ ≤ ‖h‖ + |s'| := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_smul, hen, mul_one, Real.norm_eq_abs]
          linarith
        · right
          have := norm_nonneg h
          have := abs_nonneg s
          linarith
      rw [(hz _ _ h7).2]
      simp

/-! ### Density -/

include hpos in
lemma fn_nonpos (Λ : HW W →L[ℝ] ℝ) (hΛ : ∀ f hf, Λ (eL hW f hf) = 0) (f : SmoothCore)
    (hf : ContDiff ℝ 2 f.fn) : Λ (c0 hW (sE W hW f)) ≤ 0 := by
  have h := lap_eq_nonpos (F := fun h => Λ (c0 hW (sE W hW (trC h f))))
    (F₁ := fun j h => Λ (c0 hW (sE W hW (trC h (dj j f hf)))))
    (F₂ := fun j h => Λ (cG hW j (sE W hW (trC h (dj j f hf)))))
    (Λ.continuous.comp (trC_continuous hW f)) (B := ‖Λ‖ * ‖c0 hW (sE W hW f)‖)
    (fun h => by
      have h1 := Λ.le_opNorm (c0 hW (sE W hW (trC h f)))
      rw [trC_norm] at h1
      exact (le_abs_self _).trans h1)
    (fun j h s => by
      have h1 := Λ.hasFDerivAt.comp_hasDerivAt s (trC_deriv hW hpos f j h s)
      rw [cG_eq_c0 hW j _ (trC_c2 _ f hf), dj_trC] at h1
      exact h1)
    (fun j h => by
      have h1 := Λ.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (trC_deriv hW hpos (dj j f hf) j h 0)
      rw [zero_smul, add_zero] at h1
      exact h1)
    (fun h => by
      have h1 := hΛ (trC h f) (trC_c2 h f hf)
      unfold eL at h1
      rw [map_sub, map_sum, sub_eq_zero] at h1
      rw [h1]
      exact Finset.sum_congr rfl fun j _ => by rw [dj_trC]) 0
  simpa only [trC_zero] using h

/-- A functional vanishing on the smooth core vanishes. -/
lemma fn_zero_of_core (Λ : HW W →L[ℝ] ℝ)
    (h : ∀ f : SmoothCore, ContDiff ℝ 2 f.fn → Λ (c0 hW (sE W hW f)) = 0) : Λ = 0 := by
  have : IsFiniteMeasureOnCompacts (phaseMeasureW W) := isFiniteMeasureOnCompacts_phaseMeasureW W hW
  have hd := Lp.dense_hasCompactSupport_contDiff (F := ℝ) (μ := phaseMeasureW W) (p := 2) (by norm_num)
  refine DFunLike.coe_injective (Continuous.ext_on hd Λ.continuous continuous_const ?_)
  rintro u ⟨g, hug, hgs, hgc⟩
  have hg2 : ContDiff ℝ 2 g := by exact_mod_cast contDiff_infty.mp hgc 2
  set f : SmoothCore := ⟨g, hg2.of_le (by norm_num), hgs⟩ with hf
  have h1 : u = c0 hW (sE W hW f) :=
    Lp.ext (hug.trans (f.memLp_phaseMeasureW W hW).coeFn_toLp.symm)
  rw [h1]
  exact h f hg2

include hpos in
/-- A functional vanishing on `(1 - Δ_x) C²_c` vanishes. -/
lemma fn_zero_of_eL (Λ : HW W →L[ℝ] ℝ) (hΛ : ∀ f hf, Λ (eL hW f hf) = 0) : Λ = 0 := by
  refine fn_zero_of_core hW Λ fun f hf => le_antisymm (fn_nonpos hW hpos Λ hΛ f hf) ?_
  have h := fn_nonpos hW hpos (-Λ) (fun f hf => by rw [_root_.neg_apply, hΛ, neg_zero]) f hf
  rw [_root_.neg_apply] at h
  linarith

end

end HardSphereFluctuations.Lemma62.QProjection
