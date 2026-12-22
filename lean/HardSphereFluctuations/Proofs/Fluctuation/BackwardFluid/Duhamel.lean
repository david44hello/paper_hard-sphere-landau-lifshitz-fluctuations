-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Fluctuation.Volterra
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# The mild and the strong form of a linear evolution equation

`S` is a strongly continuous contraction semigroup on `X` with the generator `D` on a space `E` that is mapped to `X` by `J`.
The two forms are `v' = D v + f` and `v(r) = S_r v(0) + ∫_0^r S_{r-s} f(s) ds`.
-/

namespace HardSphereFluctuations.Proofs.Fluctuation.BackwardFluidAux

open scoped BigOperators Topology
open MeasureTheory Set Filter

/-! ### Strongly continuous families of operators -/

section Families

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

lemma tendsto_family {A : Type} {l : Filter A} {P : A → X →L[ℝ] Y} {C : ℝ} (hb : ∀ᶠ a in l, ‖P a‖ ≤ C)
    {w : A → X} {x : X} {y : Y} (hP : Tendsto (fun a => P a x) l (𝓝 y)) (hw : Tendsto w l (𝓝 x)) :
    Tendsto (fun a => P a (w a)) l (𝓝 y) := by
  have h1 : Tendsto (fun a => P a (w a - x)) l (𝓝 0) := by
    have h2 : Tendsto (fun a => C * ‖w a - x‖) l (𝓝 0) := by
      have h3 := (tendsto_iff_norm_sub_tendsto_zero.mp hw).const_mul C
      rwa [mul_zero] at h3
    refine squeeze_zero_norm' (hb.mono fun a ha => ?_) h2
    exact ((P a).le_opNorm _).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
  have h4 := h1.add hP
  rw [zero_add] at h4
  refine h4.congr fun a => ?_
  rw [map_sub, sub_add_cancel]

lemma continuousOn_family {A : Type} [TopologicalSpace A] {s : Set A} {P : A → X →L[ℝ] Y}
    (hP : ∀ x, ContinuousOn (fun a => P a x) s) (hb : ∀ a ∈ s, ∃ C : ℝ, ∀ᶠ b in 𝓝[s] a, ‖P b‖ ≤ C)
    {v : A → X} (hv : ContinuousOn v s) : ContinuousOn (fun a => P a (v a)) s := by
  intro a ha
  obtain ⟨C, hC⟩ := hb a ha
  exact tendsto_family hC (hP (v a) a ha) (hv a ha)

lemma hasDerivWithinAt_family {P : ℝ → X →L[ℝ] Y} {u : Set ℝ} {s C : ℝ} {v : ℝ → X} {v' : X} {d : Y}
    (hb : ∀ᶠ a in 𝓝[u] s, ‖P a‖ ≤ C) (hc : ContinuousWithinAt (fun a => P a v') u s)
    (h1 : HasDerivWithinAt (fun a => P a (v s)) d u s) (h2 : HasDerivWithinAt v v' u s) :
    HasDerivWithinAt (fun a => P a (v a)) (d + P s v') u s := by
  have hsub : 𝓝[u \ {s}] s ≤ 𝓝[u] s := nhdsWithin_mono s sdiff_subset
  have h3 : HasDerivWithinAt (fun a => P a (v a - v s)) (P s v') u s := by
    rw [hasDerivWithinAt_iff_tendsto_slope] at h2 ⊢
    refine (tendsto_family (hb.filter_mono hsub) (hc.mono_left hsub) h2).congr fun a => ?_
    simp [slope_def_module]
  refine (h1.add h3).congr_of_eventuallyEq (Eventually.of_forall fun a => ?_) ?_
  · simp
  · simp

end Families

/-! ### Mild and strong solutions -/

/-- A strongly continuous contraction semigroup on `X` and its generator. -/
structure IsHeatLike {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup X]
    [NormedSpace ℝ X] (J D : E →L[ℝ] X) (S : ℝ → X →L[ℝ] X) : Prop where
  zero : ∀ f, S 0 f = f
  norm_le : ∀ r, 0 ≤ r → ‖S r‖ ≤ 1
  add : ∀ r s, 0 ≤ r → 0 ≤ s → ∀ f, S (r + s) f = S r (S s f)
  cont : ∀ f, ContinuousOn (fun r => S r f) (Ici 0)
  deriv : ∀ (f : E) (r : ℝ), 0 ≤ r → HasDerivWithinAt (fun r => S r (J f)) (S r (D f)) (Ici 0) r

section Duhamel

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X]
  {J D : E →L[ℝ] X} {S : ℝ → X →L[ℝ] X}

lemma IsHeatLike.continuousOn_conv (h : IsHeatLike J D S) {f : ℝ → X} {a r : ℝ}
    (hf : ContinuousOn f (Icc a r)) : ContinuousOn (fun s => S (r - s) (f s)) (Icc a r) := by
  have hmaps : MapsTo (fun s => r - s) (Icc a r) (Ici 0) := fun s hs => sub_nonneg.mpr hs.2
  refine continuousOn_family (fun x => (h.cont x).comp (continuous_const.sub continuous_id).continuousOn hmaps)
    (fun s _ => ⟨1, ?_⟩) hf
  filter_upwards [self_mem_nhdsWithin] with b hb
  exact h.norm_le _ (hmaps hb)

lemma IsHeatLike.intervalIntegrable_conv (h : IsHeatLike J D S) {f : ℝ → X} {a r : ℝ} (har : a ≤ r)
    (hf : ContinuousOn f (Icc a r)) : IntervalIntegrable (fun s => S (r - s) (f s)) volume a r :=
  (h.continuousOn_conv hf).intervalIntegrable_of_Icc har

/-- A strong solution is a mild solution. -/
theorem IsHeatLike.mild_of_strong [CompleteSpace X] (h : IsHeatLike J D S) {t : ℝ} {v f : ℝ → X} {Y : ℝ → E}
    (hv : ∀ s ∈ Icc 0 t, v s = J (Y s))
    (hd : ∀ s ∈ Icc 0 t, HasDerivWithinAt v (D (Y s) + f s) (Icc 0 t) s) (hf : ContinuousOn f (Icc 0 t)) :
    ∀ r ∈ Icc 0 t, v r = S r (v 0) + ∫ s in (0 : ℝ)..r, S (r - s) (f s) := by
  intro r hr
  have hsub : Icc 0 r ⊆ Icc 0 t := Icc_subset_Icc_right hr.2
  have hvc : ContinuousOn v (Icc 0 r) := fun s hs => ((hd s (hsub hs)).continuousWithinAt).mono hsub
  have hderiv : ∀ s ∈ Ioo 0 r, HasDerivAt (fun s => S (r - s) (v s)) (S (r - s) (f s)) s := by
    intro s hs
    have hrs : 0 < r - s := sub_pos.mpr hs.2
    have h1 : HasDerivAt (fun a => S (r - a) (v s)) (-S (r - s) (D (Y s))) s := by
      rw [hv s (hsub ⟨hs.1.le, hs.2.le⟩)]
      exact ((h.deriv (Y s) (r - s) hrs.le).hasDerivAt (Ici_mem_nhds hrs)).comp_const_sub r s
    have h2 : HasDerivAt v (D (Y s) + f s) s :=
      (hd s (hsub ⟨hs.1.le, hs.2.le⟩)).hasDerivAt (Icc_mem_nhds hs.1 (hs.2.trans_le hr.2))
    have hb : ∀ᶠ a in 𝓝[univ] s, ‖S (r - a)‖ ≤ 1 := by
      rw [nhdsWithin_univ]
      filter_upwards [Iio_mem_nhds hs.2] with a ha
      exact h.norm_le _ (sub_nonneg.mpr (le_of_lt ha))
    have hc : ContinuousWithinAt (fun a => S (r - a) (D (Y s) + f s)) univ s := by
      rw [continuousWithinAt_univ]
      exact ContinuousAt.comp (f := fun a => r - a) (g := fun b => S b (D (Y s) + f s))
        ((h.cont _).continuousAt (Ici_mem_nhds hrs)) (continuous_const.sub continuous_id).continuousAt
    have h3 := hasDerivWithinAt_family hb hc h1.hasDerivWithinAt h2.hasDerivWithinAt
    rw [map_add, neg_add_cancel_left, hasDerivWithinAt_univ] at h3
    exact h3
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1 (h.continuousOn_conv hvc) hderiv
    (h.intervalIntegrable_conv hr.1 (hf.mono hsub))
  rw [key, sub_self, h.zero, sub_zero, add_sub_cancel]

/-- The mild form starting at a later time. -/
lemma IsHeatLike.mild_restart [CompleteSpace X] (h : IsHeatLike J D S) {t : ℝ} {v f : ℝ → X}
    (hf : ContinuousOn f (Icc 0 t))
    (hm : ∀ r ∈ Icc 0 t, v r = S r (v 0) + ∫ s in (0 : ℝ)..r, S (r - s) (f s)) {r a : ℝ} (hr : 0 ≤ r)
    (hra : r ≤ a) (hat : a ≤ t) : v a = S (a - r) (v r) + ∫ s in r..a, S (a - s) (f s) := by
  have hfa := hf.mono (Icc_subset_Icc_right hat)
  have hfr := hf.mono (Icc_subset_Icc_right (hra.trans hat))
  have hI := h.intervalIntegrable_conv (hr.trans hra) hfa
  have h1 : IntervalIntegrable (fun s => S (a - s) (f s)) volume 0 r :=
    hI.mono_set (by rw [uIcc_of_le hr, uIcc_of_le (hr.trans hra)]; exact Icc_subset_Icc_right hra)
  have h2 : IntervalIntegrable (fun s => S (a - s) (f s)) volume r a :=
    hI.mono_set (by rw [uIcc_of_le hra, uIcc_of_le (hr.trans hra)]; exact Icc_subset_Icc_left hr)
  have h3 : ∫ s in (0 : ℝ)..r, S (a - s) (f s) = S (a - r) (∫ s in (0 : ℝ)..r, S (r - s) (f s)) := by
    rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ (h.intervalIntegrable_conv hr hfr)]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hr] at hs
    change S (a - s) (f s) = S (a - r) (S (r - s) (f s))
    rw [← h.add _ _ (sub_nonneg.mpr hra) (sub_nonneg.mpr hs.2), sub_add_sub_cancel]
  rw [hm a ⟨hr.trans hra, hat⟩, hm r ⟨hr, hra.trans hat⟩, map_add,
    ← h.add _ _ (sub_nonneg.mpr hra) hr, sub_add_cancel, ← h3, add_assoc,
    intervalIntegral.integral_add_adjacent_intervals h1 h2]

/-- The right derivative of the Duhamel integral at its starting time. -/
lemma IsHeatLike.hasDerivWithinAt_conv [CompleteSpace X] (h : IsHeatLike J D S) {t r : ℝ} {f : ℝ → X}
    (hf : ContinuousOn f (Icc r t)) (hrt : r < t) :
    HasDerivWithinAt (fun a => ∫ s in r..a, S (a - s) (f s)) (f r) (Ici r) r := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have h1 : ∀ᶠ s in 𝓝[Icc r t] r, ‖f s - f r‖ < ε / 2 := by
    have := (hf r ⟨le_rfl, hrt.le⟩).sub_const (f r)
    simpa using this.norm.eventually_lt_const (by simpa using half_pos hε)
  have h2 : ∀ᶠ b in 𝓝[Ici 0] (0 : ℝ), ‖S b (f r) - f r‖ < ε / 2 := by
    have := (h.cont (f r) 0 self_mem_Ici).sub_const (f r)
    exact this.norm.eventually_lt_const (by simpa [h.zero] using half_pos hε)
  obtain ⟨d₁, hd₁, h1'⟩ := Metric.mem_nhdsWithin_iff.mp h1
  obtain ⟨d₂, hd₂, h2'⟩ := Metric.mem_nhdsWithin_iff.mp h2
  have hmem : Ico r (min t (r + min d₁ d₂)) ∈ 𝓝[≥] r :=
    Ico_mem_nhdsGE (lt_min hrt (by linarith [lt_min hd₁ hd₂]))
  filter_upwards [hmem] with a ha
  have hat : a < t := ha.2.trans_le (min_le_left _ _)
  have had : a < r + min d₁ d₂ := ha.2.trans_le (min_le_right _ _)
  have had₁ : a - r < d₁ := by linarith [min_le_left d₁ d₂]
  have had₂ : a - r < d₂ := by linarith [min_le_right d₁ d₂]
  have hfa := hf.mono (Icc_subset_Icc_right hat.le)
  have hI := h.intervalIntegrable_conv ha.1 hfa
  have h3 : (∫ s in r..a, S (a - s) (f s)) - (∫ s in r..r, S (r - s) (f s)) - (a - r) • f r =
      ∫ s in r..a, (S (a - s) (f s) - f r) := by
    rw [intervalIntegral.integral_same, sub_zero, intervalIntegral.integral_sub hI intervalIntegrable_const,
      intervalIntegral.integral_const]
  rw [h3, Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
  rw [uIoc_of_le ha.1] at hs
  have h4 : ‖f s - f r‖ < ε / 2 := h1' ⟨by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]; linarith [hs.2],
    ⟨hs.1.le, hs.2.trans hat.le⟩⟩
  have h5 : ‖S (a - s) (f r) - f r‖ < ε / 2 := h2' ⟨by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr hs.2)]; linarith [hs.1],
    mem_Ici.mpr (sub_nonneg.mpr hs.2)⟩
  have h6 : S (a - s) (f s) - f r = S (a - s) (f s - f r) + (S (a - s) (f r) - f r) := by
    rw [map_sub]; abel
  have h7 : ‖S (a - s) (f s - f r)‖ ≤ ‖f s - f r‖ := by
    refine ((S (a - s)).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
    exact h.norm_le _ (sub_nonneg.mpr hs.2)
  rw [h6]
  exact (norm_add_le _ _).trans (by linarith)

/-- A mild solution with values in the domain of the generator is a strong solution. -/
theorem IsHeatLike.strong_of_mild [CompleteSpace X] (h : IsHeatLike J D S) {t : ℝ} {v f : ℝ → X} {Y : ℝ → E}
    (hv : ∀ s ∈ Icc 0 t, v s = J (Y s)) (hY : ContinuousOn Y (Icc 0 t)) (hf : ContinuousOn f (Icc 0 t))
    (hm : ∀ r ∈ Icc 0 t, v r = S r (v 0) + ∫ s in (0 : ℝ)..r, S (r - s) (f s)) :
    ∀ r ∈ Icc 0 t, HasDerivWithinAt v (D (Y r) + f r) (Icc 0 t) r := by
  intro r₀ hr₀
  have ht : 0 ≤ t := hr₀.1.trans hr₀.2
  have hvc : ContinuousOn v (Icc 0 t) := (J.continuous.comp_continuousOn hY).congr hv
  have hgc : ContinuousOn (fun s => D (Y s) + f s) (Icc 0 t) := (D.continuous.comp_continuousOn hY).add hf
  set g : ℝ → X := IccExtend ht ((Icc 0 t).domRestrict fun s => D (Y s) + f s) with hg
  have hgcont : Continuous g := (continuousOn_iff_continuous_domRestrict.mp hgc).Icc_extend'
  have hgeq : ∀ s ∈ Icc 0 t, g s = D (Y s) + f s := fun s hs => IccExtend_of_mem ht _ hs
  have hG : ∀ r, HasDerivAt (fun r => v 0 + ∫ s in (0 : ℝ)..r, g s) (g r) r := fun r =>
    (hgcont.integral_hasStrictDerivAt 0 r).hasDerivAt.const_add _
  have hright : ∀ r ∈ Ico 0 t, HasDerivWithinAt v (g r) (Ici r) r := by
    intro r hr
    have hrI : r ∈ Icc 0 t := ⟨hr.1, hr.2.le⟩
    have h1 : HasDerivWithinAt (fun a => S (a - r) (v r)) (D (Y r)) (Ici r) r := by
      have h2 := h.deriv (Y r) 0 le_rfl
      rw [h.zero, ← hv r hrI, ← sub_self r] at h2
      have h3 := HasDerivWithinAt.scomp (h := fun a => a - r) (h' := 1) (s := Ici r) r h2
        ((hasDerivAt_id r).sub_const r).hasDerivWithinAt fun a ha => by
          rw [sub_self]; exact mem_Ici.mpr (sub_nonneg.mpr ha)
      rw [one_smul] at h3
      exact h3
    have h4 := h1.add (h.hasDerivWithinAt_conv (hf.mono (Icc_subset_Icc_left hr.1)) hr.2)
    rw [hgeq r hrI]
    refine h4.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [Ico_mem_nhdsGE hr.2] with a ha
      exact h.mild_restart hf hm hr.1 ha.1 ha.2.le
    · exact h.mild_restart hf hm hr.1 le_rfl hr.2.le
  have heq : ∀ r ∈ Icc 0 t, v r = v 0 + ∫ s in (0 : ℝ)..r, g s :=
    eq_of_has_deriv_right_eq hright (fun r _ => (hG r).hasDerivWithinAt) hvc
      (fun r _ => (hG r).continuousAt.continuousWithinAt) (by simp)
  rw [← hgeq r₀ hr₀]
  exact (hG r₀).hasDerivWithinAt.congr heq (heq r₀ hr₀)

end Duhamel

/-! ### The integral equation with first-order terms -/

section Kernel

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The kernel `Σ_j K_j(r - s) B_j(s) + S(r - s) B₀(s)`. -/
noncomputable def volterraKernel (S : ℝ → X →L[ℝ] X) (K B : Fin 3 → ℝ → X →L[ℝ] X) (B₀ : ℝ → X →L[ℝ] X)
    (r s : ℝ) : X →L[ℝ] X :=
  ∑ j : Fin 3, (K j (r - s)).comp (B j s) + (S (r - s)).comp (B₀ s)

/-- The bounds of the parts of the kernel. -/
structure IsKernelData (t C b : ℝ) (S : ℝ → X →L[ℝ] X) (K B : Fin 3 → ℝ → X →L[ℝ] X)
    (B₀ : ℝ → X →L[ℝ] X) : Prop where
  norm_S : ∀ r, 0 ≤ r → ‖S r‖ ≤ 1
  cont_S : ∀ x, ContinuousOn (fun r => S r x) (Ici 0)
  norm_K : ∀ j r, 0 < r → ‖K j r‖ ≤ C * (1 + 1 / Real.sqrt r)
  cont_K : ∀ j x, ContinuousOn (fun r => K j r x) (Ioi 0)
  norm_B : ∀ j, ∀ s ∈ Icc 0 t, ‖B j s‖ ≤ b
  cont_B : ∀ j, ContinuousOn (B j) (Icc 0 t)
  norm_B₀ : ∀ s ∈ Icc 0 t, ‖B₀ s‖ ≤ b
  cont_B₀ : ContinuousOn B₀ (Icc 0 t)

variable {t C b T : ℝ} {S : ℝ → X →L[ℝ] X} {K B : Fin 3 → ℝ → X →L[ℝ] X} {B₀ : ℝ → X →L[ℝ] X}

lemma volterraKernel_apply (r s : ℝ) (x : X) : volterraKernel S K B B₀ r s x =
    ∑ j : Fin 3, K j (r - s) (B j s x) + S (r - s) (B₀ s x) := by
  simp [volterraKernel, sum_apply]

/-- The constant of the kernel. -/
noncomputable def kernelConst (T C b : ℝ) : ℝ := 3 * (C * (Real.sqrt T + 1) * b) + Real.sqrt T * b

lemma kernelConst_nonneg (hC : 0 ≤ C) (hb : 0 ≤ b) : 0 ≤ kernelConst T C b := by
  unfold kernelConst; positivity

lemma IsKernelData.norm_le (h : IsKernelData t C b S K B B₀) (hC : 0 ≤ C) (hb : 0 ≤ b) (htT : t ≤ T) {r s : ℝ}
    (hs : 0 ≤ s) (hsr : s < r) (hr : r ≤ t) :
    ‖volterraKernel S K B B₀ r s‖ ≤ kernelConst T C b / Real.sqrt (r - s) := by
  have hpos : 0 < r - s := sub_pos.mpr hsr
  have hsq : 0 < Real.sqrt (r - s) := Real.sqrt_pos.mpr hpos
  have hsI : s ∈ Icc 0 t := ⟨hs, hsr.le.trans hr⟩
  have h1 : 1 ≤ Real.sqrt T / Real.sqrt (r - s) :=
    (one_le_div hsq).mpr (Real.sqrt_le_sqrt (by linarith))
  have hK : ∀ j, ‖(K j (r - s)).comp (B j s)‖ ≤ C * (Real.sqrt T + 1) * b / Real.sqrt (r - s) := fun j => by
    calc ‖(K j (r - s)).comp (B j s)‖ ≤ ‖K j (r - s)‖ * ‖B j s‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (C * (1 + 1 / Real.sqrt (r - s))) * b :=
        mul_le_mul (h.norm_K j _ hpos) (h.norm_B j s hsI) (norm_nonneg _) (by positivity)
      _ ≤ (C * (Real.sqrt T / Real.sqrt (r - s) + 1 / Real.sqrt (r - s))) * b := by gcongr
      _ = _ := by ring
  have hS : ‖(S (r - s)).comp (B₀ s)‖ ≤ Real.sqrt T * b / Real.sqrt (r - s) := by
    calc ‖(S (r - s)).comp (B₀ s)‖ ≤ ‖S (r - s)‖ * ‖B₀ s‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * b := mul_le_mul (h.norm_S _ hpos.le) (h.norm_B₀ s hsI) (norm_nonneg _) zero_le_one
      _ ≤ (Real.sqrt T / Real.sqrt (r - s)) * b := by gcongr
      _ = _ := by ring
  refine (norm_add_le _ _).trans ((add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hK j))
    hS).trans (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, kernelConst, nsmul_eq_mul]
  push_cast
  ring

lemma IsKernelData.continuousOn (h : IsKernelData t C b S K B B₀) (hC : 0 ≤ C) (x : X) :
    ContinuousOn (fun q : ℝ × ℝ => volterraKernel S K B B₀ q.1 q.2 x) {q | 0 ≤ q.2 ∧ q.2 < q.1 ∧ q.1 ≤ t} := by
  set Ω : Set (ℝ × ℝ) := {q | 0 ≤ q.2 ∧ q.2 < q.1 ∧ q.1 ≤ t} with hΩ
  have hsub : ContinuousOn (fun q : ℝ × ℝ => q.1 - q.2) Ω := (continuous_fst.sub continuous_snd).continuousOn
  have hsnd : MapsTo (fun q : ℝ × ℝ => q.2) Ω (Icc 0 t) := fun q hq => ⟨hq.1, hq.2.1.le.trans hq.2.2⟩
  have hB : ∀ {A : ℝ → X →L[ℝ] X}, ContinuousOn A (Icc 0 t) → ContinuousOn (fun q : ℝ × ℝ => A q.2 x) Ω :=
    fun hA => ((hA.comp continuous_snd.continuousOn hsnd).clm_apply continuousOn_const)
  simp only [volterraKernel_apply]
  refine ContinuousOn.add (continuousOn_finsetSum _ fun j _ => ?_) ?_
  · refine continuousOn_family (P := fun q : ℝ × ℝ => K j (q.1 - q.2))
      (fun y => (h.cont_K j y).comp hsub fun q hq => sub_pos.mpr hq.2.1) (fun q hq => ?_) (hB (h.cont_B j))
    have hq0 : 0 < q.1 - q.2 := sub_pos.mpr hq.2.1
    refine ⟨C * (1 + 1 / Real.sqrt ((q.1 - q.2) / 2)), ?_⟩
    have h1 : ∀ᶠ p in 𝓝[Ω] q, (q.1 - q.2) / 2 < p.1 - p.2 :=
      (hsub q hq).eventually (Ioi_mem_nhds (half_lt_self hq0))
    filter_upwards [h1] with p hp
    refine (h.norm_K j _ ((half_pos hq0).trans hp)).trans ?_
    have h2 : 0 < Real.sqrt ((q.1 - q.2) / 2) := Real.sqrt_pos.mpr (half_pos hq0)
    have h3 := Real.sqrt_le_sqrt hp.le
    gcongr
  · refine continuousOn_family (P := fun q : ℝ × ℝ => S (q.1 - q.2))
      (fun y => (h.cont_S y).comp hsub fun q hq => (sub_pos.mpr hq.2.1).le) (fun q _ => ⟨1, ?_⟩) (hB h.cont_B₀)
    filter_upwards [self_mem_nhdsWithin] with p hp
    exact h.norm_S _ (sub_pos.mpr hp.2.1).le

lemma IsKernelData.continuousOn_right (h : IsKernelData t C b S K B B₀) (hC : 0 ≤ C) {r : ℝ} (hr : r ≤ t) (x : X) :
    ContinuousOn (fun s => volterraKernel S K B B₀ r s x) (Ioo 0 r) := by
  have h1 := h.continuousOn hC x
  have h2 : ContinuousOn (fun s : ℝ => (r, s)) (Ioo 0 r) := (Continuous.prodMk_right r).continuousOn
  exact ContinuousOn.comp (g := fun q : ℝ × ℝ => volterraKernel S K B B₀ q.1 q.2 x) (f := fun s : ℝ => (r, s))
    h1 h2 fun s hs => ⟨hs.1.le, hs.2, hr⟩

lemma IsKernelData.eventually_norm_le (h : IsKernelData t C b S K B B₀) (hC : 0 ≤ C) (hb : 0 ≤ b) {r s : ℝ}
    (hr : r ≤ t) (hs : s ∈ Ioo 0 r) :
    ∀ᶠ a in 𝓝[Ioo 0 r] s, ‖volterraKernel S K B B₀ r a‖ ≤ kernelConst t C b / Real.sqrt ((r - s) / 2) := by
  have hcst := kernelConst_nonneg (T := t) hC hb
  have hs0 : 0 < r - s := sub_pos.mpr hs.2
  have hcont : ContinuousAt (fun a : ℝ => r - a) s := (continuous_const.sub continuous_id).continuousAt
  have h1 : ∀ᶠ a in 𝓝[Ioo 0 r] s, (r - s) / 2 < r - a :=
    hcont.continuousWithinAt.eventually (Ioi_mem_nhds (half_lt_self hs0))
  filter_upwards [h1, self_mem_nhdsWithin] with a ha haI
  refine (h.norm_le hC hb le_rfl haI.1.le haI.2 hr).trans ?_
  have h2 : 0 < Real.sqrt ((r - s) / 2) := Real.sqrt_pos.mpr (half_pos hs0)
  exact div_le_div_of_nonneg_left hcst h2 (Real.sqrt_le_sqrt ha.le)

lemma intervalIntegrable_rpow_sub (c r : ℝ) :
    IntervalIntegrable (fun s : ℝ => c * (r - s) ^ (-(1 / 2) : ℝ)) volume 0 r := by
  have h1 := (intervalIntegral.intervalIntegrable_rpow' (a := r) (b := 0) (r := (-(1 / 2) : ℝ))
    (by norm_num)).comp_sub_left r
  simp only [sub_self, sub_zero] at h1
  exact h1.const_mul _

lemma IsKernelData.intervalIntegrable (h : IsKernelData t C b S K B B₀) (hC : 0 ≤ C) (hb : 0 ≤ b)
    {y : ℝ → X} (hy : ContinuousOn y (Icc 0 t)) {r : ℝ} (hr : r ∈ Icc 0 t) :
    IntervalIntegrable (fun s => volterraKernel S K B B₀ r s (y s)) volume 0 r := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hy
  have hcst := kernelConst_nonneg (T := t) hC hb
  have hsub : ∀ s ∈ Ioo 0 r, s ∈ Icc 0 t := fun s hs => ⟨hs.1.le, hs.2.le.trans hr.2⟩
  have hcont : ContinuousOn (fun s => volterraKernel S K B B₀ r s (y s)) (Ioo 0 r) :=
    continuousOn_family (P := volterraKernel S K B B₀ r) (h.continuousOn_right hC hr.2)
      (fun s hs => ⟨_, h.eventually_norm_le hC hb hr.2 hs⟩) (hy.mono hsub)
  have hdom := intervalIntegrable_rpow_sub (kernelConst t C b * M) r
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hr.1] at hdom ⊢
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have h1 := h.norm_le hC hb le_rfl hs.1.le hs.2 hr.2
  have h2 : (r - s) ^ (-(1 / 2) : ℝ) = 1 / Real.sqrt (r - s) := by
    rw [Real.rpow_neg (sub_pos.mpr hs.2).le, Real.sqrt_eq_rpow, one_div, one_div]
  calc ‖volterraKernel S K B B₀ r s (y s)‖ ≤ ‖volterraKernel S K B B₀ r s‖ * ‖y s‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ kernelConst t C b / Real.sqrt (r - s) * M :=
        mul_le_mul h1 (hM s (hsub s hs)) (norm_nonneg _) (by positivity)
    _ = _ := by rw [h2]; ring

/-- Solution, bound and uniqueness for the equation with first-order terms. The constant depends on `T, C, b` only. -/
theorem exists_volterraBound [CompleteSpace X] (hT : 0 < T) (hC : 0 ≤ C) (hb : 0 ≤ b) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ t ∈ Icc 0 T, ∀ (S : ℝ → X →L[ℝ] X) (K B : Fin 3 → ℝ → X →L[ℝ] X) (B₀ : ℝ → X →L[ℝ] X),
      IsKernelData t C b S K B B₀ → ∀ a : ℝ → X, ContinuousOn a (Icc 0 t) →
        (∃ y : ℝ → X, ContinuousOn y (Icc 0 t) ∧
          ∀ r ∈ Icc 0 t, y r = a r + ∫ s in (0 : ℝ)..r, volterraKernel S K B B₀ r s (y s)) ∧
        (∀ y : ℝ → X, ContinuousOn y (Icc 0 t) →
          (∀ r ∈ Icc 0 t, y r = a r + ∫ s in (0 : ℝ)..r, volterraKernel S K B B₀ r s (y s)) →
          ∀ N : ℝ, (∀ r ∈ Icc 0 t, ‖a r‖ ≤ N) → ∀ r ∈ Icc 0 t, ‖y r‖ ≤ C' * N) ∧
        ∀ y z : ℝ → X, ContinuousOn y (Icc 0 t) → ContinuousOn z (Icc 0 t) →
          (∀ r ∈ Icc 0 t, y r = a r + ∫ s in (0 : ℝ)..r, volterraKernel S K B B₀ r s (y s)) →
          (∀ r ∈ Icc 0 t, z r = a r + ∫ s in (0 : ℝ)..r, volterraKernel S K B B₀ r s (z s)) →
          ∀ r ∈ Icc 0 t, y r = z r := by
  obtain ⟨C', hC', H⟩ := singular_volterra (X := X) hT (kernelConst_nonneg (T := T) hC hb)
  refine ⟨C', hC', fun t ht S K B B₀ h a ha => ?_⟩
  have H' := H t ht (volterraKernel S K B B₀) (h.continuousOn hC)
    fun r s hs hsr hr => h.norm_le hC hb ht.2 hs hsr hr
  refine ⟨(H' a ha).1, (H' a ha).2, fun y z hy hz hy' hz' r hr => ?_⟩
  have h0 := (H' (fun _ => 0) continuousOn_const).2 (fun r => y r - z r) (hy.sub hz) (fun r hr => ?_) 0
    (fun r _ => by simp) r hr
  · rw [mul_zero] at h0
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)
  · simp only [map_sub]
    rw [intervalIntegral.integral_sub (h.intervalIntegrable hC hb hy hr) (h.intervalIntegrable hC hb hz hr),
      hy' r hr, hz' r hr]
    abel

end Kernel

end HardSphereFluctuations.Proofs.Fluctuation.BackwardFluidAux
