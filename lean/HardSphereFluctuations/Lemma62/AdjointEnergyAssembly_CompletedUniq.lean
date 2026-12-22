-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.AdjointEnergyAssembly_CompletedMaps
import Mathlib.Tactic

@[expose] public section

/-!
Uniqueness of the completed energy solution in the full energy class.
-/

namespace HardSphereFluctuations.Lemma62.Assembly

open scoped BigOperators
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Spaces
open HardSphereFluctuations.Lemma62.LionsTools HardSphereFluctuations.Lemma62.Operators
open HardSphereFluctuations.Lemma62.MildSeries HardSphereFluctuations.Lemma62.EnergySpaces
open HardSphereFluctuations.Lemma62.QProjection HardSphereFluctuations.Lemma62.CompletedTools
open HardSphereFluctuations.Lemma62.SolutionAndVariance

/-! ### 1. Subtracting two weak equations, for arbitrary spaces -/

/-- The difference of two weak equations, reduced to real numbers and real integrands. -/
lemma weak_equation_sub {p₁ p₂ q₁ q₂ z₁ z₂ c c' e : ℝ} {A A' Z : ℝ → ℝ} {s : Set ℝ}
    (hz₂ : z₂ = p₂ - q₂) (hz₁ : z₁ = p₁ - q₁) (hZ : ∀ r, Z r = A r - A' r)
    (hI : IntegrableOn A s volume) (hI' : IntegrableOn A' s volume)
    (h : p₂ - p₁ + ∫ r in s, A r = c) (h' : q₂ - q₁ + ∫ r in s, A' r = c') (he : c - c' = e) :
    z₂ - z₁ + ∫ r in s, Z r = e := by
  have hB : (∫ r in s, Z r) = (∫ r in s, A r) - ∫ r in s, A' r :=
    (congrArg (fun F : ℝ → ℝ => ∫ r in s, F r) (funext hZ)).trans (integral_sub hI hI')
  rw [hz₂, hz₁, hB, ← he, ← h, ← h']
  ring

lemma inner_sh1L_sub {W : Vec3 → ℝ} (hW : Continuous W) (c : ℝ) (a b y : HW1 W hW) :
    inner ℝ (sh1L hW c (a - b)) y = inner ℝ (sh1L hW c a) y - inner ℝ (sh1L hW c b) y := by
  rw [(sh1L hW c).map_sub, inner_sub_left]

lemma inner_shL_sub {W : Vec3 → ℝ} (hW : Continuous W) (c : ℝ) (a b y : HW W) :
    inner ℝ (shL hW c (a - b)) y = inner ℝ (shL hW c a) y - inner ℝ (shL hW c b) y := by
  rw [(shL hW c).map_sub, inner_sub_left]

/-- The difference of two right sides which share the source term `z`. -/
lemma commutator_source_sub {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (L : X →L[ℝ] H) (σ k : ℝ)
    (x x' : ℝ → X) (ψ : ℝ → H) (z : ℝ → ℝ) {s : Set ℝ}
    (hI : IntegrableOn (fun r => σ * (k * inner ℝ (L (x r)) (ψ r))) s volume)
    (hI' : IntegrableOn (fun r => σ * (k * inner ℝ (L (x' r)) (ψ r))) s volume)
    (hz : IntegrableOn (fun r => σ * (k * z r)) s volume) :
    (∫ r in s, σ * (k * inner ℝ (L (x r)) (ψ r) + k * z r)) -
        (∫ r in s, σ * (k * inner ℝ (L (x' r)) (ψ r) + k * z r)) =
      ∫ r in s, σ * (k * inner ℝ (L (x r - x' r)) (ψ r)) := by
  have e1 : (∫ r in s, σ * (k * inner ℝ (L (x r)) (ψ r) + k * z r)) =
      (∫ r in s, σ * (k * inner ℝ (L (x r)) (ψ r))) + ∫ r in s, σ * (k * z r) :=
    (congrArg (fun F : ℝ → ℝ => ∫ r in s, F r) (funext fun r => mul_add _ _ _)).trans
      (integral_add hI hz)
  have e2 : (∫ r in s, σ * (k * inner ℝ (L (x' r)) (ψ r) + k * z r)) =
      (∫ r in s, σ * (k * inner ℝ (L (x' r)) (ψ r))) + ∫ r in s, σ * (k * z r) :=
    (congrArg (fun F : ℝ → ℝ => ∫ r in s, F r) (funext fun r => mul_add _ _ _)).trans
      (integral_add hI' hz)
  have e3 : (∫ r in s, σ * (k * inner ℝ (L (x r - x' r)) (ψ r))) =
      (∫ r in s, σ * (k * inner ℝ (L (x r)) (ψ r))) -
        ∫ r in s, σ * (k * inner ℝ (L (x' r)) (ψ r)) :=
    (congrArg (fun F : ℝ → ℝ => ∫ r in s, F r) (funext fun r => by
      rw [L.map_sub, inner_sub_left]; ring)).trans (integral_sub hI hI')
  rw [e1, e2, e3]; ring

lemma integrableOn_commutator {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (L : X →L[ℝ] H) (σ k : ℝ)
    {x : ℝ → X} {ψ : ℝ → H} {τ₁ τ₂ : ℝ} (hx : ContinuousOn x (Set.Icc τ₁ τ₂)) (hψ : Continuous ψ) :
    IntegrableOn (fun r => σ * (k * inner ℝ (L (x r)) (ψ r))) (Set.Icc τ₁ τ₂) volume :=
  (continuousOn_const.mul (continuousOn_const.mul
    ((L.continuous.comp_continuousOn hx).inner hψ.continuousOn))).integrableOn_Icc

lemma ae_map_sub {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {μ : Measure ℝ} (ι : V →L[ℝ] H) (Q : X →L[ℝ] H) {d d' : ℝ → V} {x x' : ℝ → X}
    (h : ∀ᵐ r ∂μ, ι (d r) = Q (x r)) (h' : ∀ᵐ r ∂μ, ι (d' r) = Q (x' r)) :
    ∀ᵐ r ∂μ, ι (d r - d' r) = Q (x r - x' r) := by
  filter_upwards [h, h'] with r e e'
  rw [ι.map_sub, Q.map_sub, e, e']

/-! ### 2. Integrability of the two forms for square-integrable functions -/

lemma integrableOn_form0_M_memLp
    {G κ t : ℝ} (hκ : 0 < κ) {g : ℝ → Vec3 → Vec3 → ℝ}
    (hgc : Continuous (fun p : ℝ × Vec3 × Vec3 => g p.1 p.2.1 p.2.2))
    (hgjc : ∀ j : Fin 3, Continuous (fun p : ℝ × Vec3 × Vec3 => gradX (g p.1) j p.2.1 p.2.2))
    (hG0 : ∀ τ, GB G (g (clampT t (t - τ))))
    (hGj : ∀ τ j, GB G (gradX (g (clampT t (t - τ))) j))
    {v : ℝ → VM1} (hv : MemLp v 2 (volume.restrict (Set.Icc (0 : ℝ) t))) (w : VM1)
    {τ₁ τ₂ : ℝ} (hsub : Set.Icc τ₁ τ₂ ⊆ Set.Icc (0 : ℝ) t) :
    IntegrableOn (fun r => form0 collW_M κ (hG0 r) (hGj r) (v r)
      (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w)) (Set.Icc τ₁ τ₂) volume :=
  Integrable.congr (integrableOn_form0_M_lp hκ hgc hgjc hG0 hGj (hv.toLp v) w hsub)
    ((ae_restrict_of_ae_restrict_of_subset hsub hv.coeFn_toLp).mono fun r hr =>
      congrArg (fun u : VM1 => form0 collW_M κ (hG0 r) (hGj r) u
        (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w)) hr)

lemma integrableOn_form2_q_memLp
    {G κ t : ℝ} (hκ : 0 < κ) {g : ℝ → Vec3 → Vec3 → ℝ}
    (hgc : Continuous (fun p : ℝ × Vec3 × Vec3 => g p.1 p.2.1 p.2.2))
    (hG0 : ∀ τ, GB G (g (clampT t (t - τ))))
    {v : ℝ → Vvarpi} (hv : MemLp v 2 (volume.restrict (Set.Icc (0 : ℝ) t))) (w : Vvarpi)
    {τ₁ τ₂ : ℝ} (hsub : Set.Icc τ₁ τ₂ ⊆ Set.Icc (0 : ℝ) t) :
    IntegrableOn (fun r => form2 κ (hG0 r) (v r)
      (shL continuous_freq_mul_halfMaxwellian (-r / κ) w)) (Set.Icc τ₁ τ₂) volume :=
  Integrable.congr (integrableOn_form2_q_lp hκ hgc hG0 (hv.toLp v) w hsub)
    ((ae_restrict_of_ae_restrict_of_subset hsub hv.coeFn_toLp).mono fun r hr =>
      congrArg (fun u : Vvarpi => form2 κ (hG0 r) u
        (shL continuous_freq_mul_halfMaxwellian (-r / κ) w)) hr)

/-! ### 3. Two energy solutions with the same data agree -/

lemma weak_M_difference
    {G κ t : ℝ} (hκ : 0 < κ) {g : ℝ → Vec3 → Vec3 → ℝ}
    (hgc : Continuous (fun p : ℝ × Vec3 × Vec3 => g p.1 p.2.1 p.2.2))
    (hgjc : ∀ j : Fin 3, Continuous (fun p : ℝ × Vec3 × Vec3 => gradX (g p.1) j p.2.1 p.2.2))
    (hG0 : ∀ τ, GB G (g (clampT t (t - τ))))
    (hGj : ∀ τ j, GB G (gradX (g (clampT t (t - τ))) j))
    {hM hM' : ℝ → HM1} {dM dM' : ℝ → VM1} {c : ℝ}
    (hd : MemLp dM 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    (hd' : MemLp dM' 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    (w : VM1) (τ₁ τ₂ : ℝ) (h1 : 0 ≤ τ₁) (h2 : τ₂ ≤ t)
    (h : inner ℝ (sh1L continuous_unitMaxwellian (τ₂ / κ) (hM τ₂)) (ι_M w) -
        inner ℝ (sh1L continuous_unitMaxwellian (τ₁ / κ) (hM τ₁)) (ι_M w) +
        ∫ r in Set.Icc τ₁ τ₂, form0 collW_M κ (hG0 r) (hGj r) (dM r)
          (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w) = c)
    (h' : inner ℝ (sh1L continuous_unitMaxwellian (τ₂ / κ) (hM' τ₂)) (ι_M w) -
        inner ℝ (sh1L continuous_unitMaxwellian (τ₁ / κ) (hM' τ₁)) (ι_M w) +
        ∫ r in Set.Icc τ₁ τ₂, form0 collW_M κ (hG0 r) (hGj r) (dM' r)
          (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w) = c) :
    inner ℝ (sh1L continuous_unitMaxwellian (τ₂ / κ) (hM τ₂ - hM' τ₂)) (ι_M w) -
        inner ℝ (sh1L continuous_unitMaxwellian (τ₁ / κ) (hM τ₁ - hM' τ₁)) (ι_M w) +
        ∫ r in Set.Icc τ₁ τ₂, form0 collW_M κ (hG0 r) (hGj r) (dM r - dM' r)
          (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w) = 0 := by
  have hsub : Set.Icc τ₁ τ₂ ⊆ Set.Icc (0 : ℝ) t := Set.Icc_subset_Icc h1 h2
  exact weak_equation_sub
    (inner_sh1L_sub continuous_unitMaxwellian (τ₂ / κ) (hM τ₂) (hM' τ₂) (ι_M w))
    (inner_sh1L_sub continuous_unitMaxwellian (τ₁ / κ) (hM τ₁) (hM' τ₁) (ι_M w))
    (fun r => @clm_bilin_sub_apply ↥VM1 ↥VM1 _ _ _ _ (form0 collW_M κ (hG0 r) (hGj r))
      (dM r) (dM' r) (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w))
    (integrableOn_form0_M_memLp hκ hgc hgjc hG0 hGj hd w hsub)
    (integrableOn_form0_M_memLp hκ hgc hgjc hG0 hGj hd' w hsub) h h' (sub_self c)

lemma weak_q_difference
    {G κ t δ : ℝ} (hκ : 0 < κ) {g : ℝ → Vec3 → Vec3 → ℝ}
    (hgc : Continuous (fun p : ℝ × Vec3 × Vec3 => g p.1 p.2.1 p.2.2))
    (hG0 : ∀ τ, GB G (g (clampT t (t - τ))))
    (dQRV : Lp VvarpiDual 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    {hM hM' : ℝ → HM1} {hq hq' : ℝ → Hvarpi} {dq dq' : ℝ → Vvarpi}
    (hc : ContinuousOn hM (Set.Icc (0 : ℝ) t)) (hc' : ContinuousOn hM' (Set.Icc (0 : ℝ) t))
    (hd : MemLp dq 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    (hd' : MemLp dq' 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    (w : Vvarpi) (τ₁ τ₂ : ℝ) (h1 : 0 ≤ τ₁) (h2 : τ₂ ≤ t)
    (h : inner ℝ (shL continuous_halfMaxwellian (τ₂ / κ) (hq τ₂)) (ι0_varpi w) -
          inner ℝ (shL continuous_halfMaxwellian (τ₁ / κ) (hq τ₁)) (ι0_varpi w) +
          ∫ r in Set.Icc τ₁ τ₂, form2 κ (hG0 r) (dq r)
            (shL continuous_freq_mul_halfMaxwellian (-r / κ) w) =
        ∫ r in Set.Icc τ₁ τ₂,
          Real.sqrt δ * (κ⁻¹ * inner ℝ (commL (hM r))
              (shL continuous_halfMaxwellian (-r / κ) (ι0_varpi w)) +
            κ⁻¹ * dualPairVvarpi ((dQRV : ℝ → VvarpiDual) r)
              (shL continuous_freq_mul_halfMaxwellian (-r / κ) w)))
    (h' : inner ℝ (shL continuous_halfMaxwellian (τ₂ / κ) (hq' τ₂)) (ι0_varpi w) -
          inner ℝ (shL continuous_halfMaxwellian (τ₁ / κ) (hq' τ₁)) (ι0_varpi w) +
          ∫ r in Set.Icc τ₁ τ₂, form2 κ (hG0 r) (dq' r)
            (shL continuous_freq_mul_halfMaxwellian (-r / κ) w) =
        ∫ r in Set.Icc τ₁ τ₂,
          Real.sqrt δ * (κ⁻¹ * inner ℝ (commL (hM' r))
              (shL continuous_halfMaxwellian (-r / κ) (ι0_varpi w)) +
            κ⁻¹ * dualPairVvarpi ((dQRV : ℝ → VvarpiDual) r)
              (shL continuous_freq_mul_halfMaxwellian (-r / κ) w))) :
    inner ℝ (shL continuous_halfMaxwellian (τ₂ / κ) (hq τ₂ - hq' τ₂)) (ι0_varpi w) -
        inner ℝ (shL continuous_halfMaxwellian (τ₁ / κ) (hq τ₁ - hq' τ₁)) (ι0_varpi w) +
        ∫ r in Set.Icc τ₁ τ₂, form2 κ (hG0 r) (dq r - dq' r)
          (shL continuous_freq_mul_halfMaxwellian (-r / κ) w) =
      ∫ r in Set.Icc τ₁ τ₂, Real.sqrt δ * (κ⁻¹ * inner ℝ (commL (hM r - hM' r))
        (shL continuous_halfMaxwellian (-r / κ) (ι0_varpi w))) := by
  have hsub : Set.Icc τ₁ τ₂ ⊆ Set.Icc (0 : ℝ) t := Set.Icc_subset_Icc h1 h2
  have hψ : Continuous (fun r : ℝ => shL continuous_halfMaxwellian (-r / κ) (ι0_varpi w)) :=
    (shL_continuous continuous_halfMaxwellian (ι0_varpi w)).comp (continuous_neg.div_const κ)
  have hR := @commutator_source_sub ↥HM1 ↥Hvarpi _ _ _ _ commL (Real.sqrt δ) κ⁻¹ hM hM'
    (fun r => shL continuous_halfMaxwellian (-r / κ) (ι0_varpi w))
    (fun r => dualPairVvarpi ((dQRV : ℝ → VvarpiDual) r)
      (shL continuous_freq_mul_halfMaxwellian (-r / κ) w)) (Set.Icc τ₁ τ₂)
    (@integrableOn_commutator ↥HM1 ↥Hvarpi _ _ _ _ commL (Real.sqrt δ) κ⁻¹ hM _ τ₁ τ₂
      (hc.mono hsub) hψ)
    (@integrableOn_commutator ↥HM1 ↥Hvarpi _ _ _ _ commL (Real.sqrt δ) κ⁻¹ hM' _ τ₁ τ₂
      (hc'.mono hsub) hψ)
    (integrableOn_dualPair_q_lp dQRV w hsub)
  exact weak_equation_sub
    (inner_shL_sub continuous_halfMaxwellian (τ₂ / κ) (hq τ₂) (hq' τ₂) (ι0_varpi w))
    (inner_shL_sub continuous_halfMaxwellian (τ₁ / κ) (hq τ₁) (hq' τ₁) (ι0_varpi w))
    (fun r => clm_bilin_sub_apply (form2 κ (hG0 r)) (dq r) (dq' r)
      (shL continuous_freq_mul_halfMaxwellian (-r / κ) w))
    (integrableOn_form2_q_memLp hκ hgc hG0 hd w hsub)
    (integrableOn_form2_q_memLp hκ hgc hG0 hd' w hsub) h h' hR

/-- Two energy solutions with the same initial value and the same sources agree. -/
lemma energy_solutions_agree
    {G κ t δ : ℝ} (hG : 0 ≤ G) (hκ : 0 < κ) (hκ0 : κ ≤ lemma62_kappa0 G) (ht : 0 < t)
    (hLions : LionsTripleInput) {g : ℝ → Vec3 → Vec3 → ℝ}
    (hgc : Continuous (fun p : ℝ × Vec3 × Vec3 => g p.1 p.2.1 p.2.2))
    (hgjc : ∀ j : Fin 3, Continuous (fun p : ℝ × Vec3 × Vec3 => gradX (g p.1) j p.2.1 p.2.2))
    (hG0 : ∀ τ, GB G (g (clampT t (t - τ))))
    (hGj : ∀ τ j, GB G (gradX (g (clampT t (t - τ))) j))
    (dPR : ℝ → HM1) (dQRM : ℝ → VMDual1)
    (dQRV : Lp VvarpiDual 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    {hM₁ hM₂ : ℝ → HM1} {hq₁ hq₂ : ℝ → Hvarpi} {dM₁ dM₂ : ℝ → VM1} {dq₁ dq₂ : ℝ → Vvarpi}
    (h0M : hM₁ 0 = hM₂ 0) (h0q : hq₁ 0 = hq₂ 0)
    (hchM₁ : ContinuousOn hM₁ (Set.Icc (0 : ℝ) t)) (hchq₁ : ContinuousOn hq₁ (Set.Icc (0 : ℝ) t))
    (hmdM₁ : MemLp dM₁ 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    (hmdq₁ : MemLp dq₁ 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    (hgM₁ : ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) t)), ι_M (dM₁ r) = Q1L niceW_M (hM₁ r))
    (hgq₁ : ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) t)), ι0_varpi (dq₁ r) = hq₁ r)
    (hi₁ : ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) t)), Q1L niceW_freqM (dM₁ r) = dM₁ r)
    (hwM₁ : ∀ w : VM1, ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
        inner ℝ (sh1L continuous_unitMaxwellian (τ₂ / κ) (hM₁ τ₂)) (ι_M w) -
          inner ℝ (sh1L continuous_unitMaxwellian (τ₁ / κ) (hM₁ τ₁)) (ι_M w) +
          ∫ r in Set.Icc τ₁ τ₂, form0 collW_M κ (hG0 r) (hGj r) (dM₁ r)
            (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w) =
        ∫ r in Set.Icc τ₁ τ₂,
          (inner ℝ (dPR r) (sh1L continuous_unitMaxwellian (-r / κ) (ι_M w)) +
            κ⁻¹ * dualPairVM1 (dQRM r) (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w)))
    (hwq₁ : ∀ w : Vvarpi, ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
        inner ℝ (shL continuous_halfMaxwellian (τ₂ / κ) (hq₁ τ₂)) (ι0_varpi w) -
          inner ℝ (shL continuous_halfMaxwellian (τ₁ / κ) (hq₁ τ₁)) (ι0_varpi w) +
          ∫ r in Set.Icc τ₁ τ₂, form2 κ (hG0 r) (dq₁ r)
            (shL continuous_freq_mul_halfMaxwellian (-r / κ) w) =
        ∫ r in Set.Icc τ₁ τ₂,
          Real.sqrt δ * (κ⁻¹ * inner ℝ (commL (hM₁ r))
              (shL continuous_halfMaxwellian (-r / κ) (ι0_varpi w)) +
            κ⁻¹ * dualPairVvarpi ((dQRV : ℝ → VvarpiDual) r)
              (shL continuous_freq_mul_halfMaxwellian (-r / κ) w)))
    (hchM₂ : ContinuousOn hM₂ (Set.Icc (0 : ℝ) t)) (hchq₂ : ContinuousOn hq₂ (Set.Icc (0 : ℝ) t))
    (hmdM₂ : MemLp dM₂ 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    (hmdq₂ : MemLp dq₂ 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    (hgM₂ : ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) t)), ι_M (dM₂ r) = Q1L niceW_M (hM₂ r))
    (hgq₂ : ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) t)), ι0_varpi (dq₂ r) = hq₂ r)
    (hi₂ : ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) t)), Q1L niceW_freqM (dM₂ r) = dM₂ r)
    (hwM₂ : ∀ w : VM1, ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
        inner ℝ (sh1L continuous_unitMaxwellian (τ₂ / κ) (hM₂ τ₂)) (ι_M w) -
          inner ℝ (sh1L continuous_unitMaxwellian (τ₁ / κ) (hM₂ τ₁)) (ι_M w) +
          ∫ r in Set.Icc τ₁ τ₂, form0 collW_M κ (hG0 r) (hGj r) (dM₂ r)
            (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w) =
        ∫ r in Set.Icc τ₁ τ₂,
          (inner ℝ (dPR r) (sh1L continuous_unitMaxwellian (-r / κ) (ι_M w)) +
            κ⁻¹ * dualPairVM1 (dQRM r) (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w)))
    (hwq₂ : ∀ w : Vvarpi, ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
        inner ℝ (shL continuous_halfMaxwellian (τ₂ / κ) (hq₂ τ₂)) (ι0_varpi w) -
          inner ℝ (shL continuous_halfMaxwellian (τ₁ / κ) (hq₂ τ₁)) (ι0_varpi w) +
          ∫ r in Set.Icc τ₁ τ₂, form2 κ (hG0 r) (dq₂ r)
            (shL continuous_freq_mul_halfMaxwellian (-r / κ) w) =
        ∫ r in Set.Icc τ₁ τ₂,
          Real.sqrt δ * (κ⁻¹ * inner ℝ (commL (hM₂ r))
              (shL continuous_halfMaxwellian (-r / κ) (ι0_varpi w)) +
            κ⁻¹ * dualPairVvarpi ((dQRV : ℝ → VvarpiDual) r)
              (shL continuous_freq_mul_halfMaxwellian (-r / κ) w))) :
    (∀ τ ∈ Set.Icc (0 : ℝ) t, hM₁ τ - hM₂ τ = 0 ∧ hq₁ τ - hq₂ τ = 0) ∧
    (∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) t)), dM₁ r - dM₂ r = 0 ∧ dq₁ r - dq₂ r = 0) :=
  full_class_uniqueness_via_hLions hG hκ hκ0 ht hLions hgc hgjc hG0 hGj
    (fun r => hM₁ r - hM₂ r) (fun r => hq₁ r - hq₂ r) (fun r => dM₁ r - dM₂ r)
    (fun r => dq₁ r - dq₂ r)
    (hchM₁.sub hchM₂) (hchq₁.sub hchq₂) (hmdM₁.sub hmdM₂) (hmdq₁.sub hmdq₂)
    (sub_eq_zero.mpr h0M) (sub_eq_zero.mpr h0q)
    (@ae_map_sub ↥VM1 ↥HM1 _ _ _ _ ↥HM1 _ _ _ ι_M (Q1L niceW_M) _ _ _ _ hgM₁ hgM₂)
    (@ae_map_sub ↥Vvarpi ↥Hvarpi _ _ _ _ ↥Hvarpi _ _ _ ι0_varpi (ContinuousLinearMap.id ℝ Hvarpi)
      _ _ _ _ hgq₁ hgq₂)
    (@ae_map_sub ↥VM1 ↥VM1 _ _ _ _ ↥VM1 _ _ _ (Q1L niceW_freqM) (ContinuousLinearMap.id ℝ VM1)
      _ _ _ _ hi₁ hi₂)
    (fun w τ₁ τ₂ h1 h12 h2 => weak_M_difference hκ hgc hgjc hG0 hGj hmdM₁ hmdM₂ w τ₁ τ₂ h1 h2
      (hwM₁ w τ₁ τ₂ h1 h12 h2) (hwM₂ w τ₁ τ₂ h1 h12 h2))
    (fun w τ₁ τ₂ h1 h12 h2 => weak_q_difference hκ hgc hG0 dQRV hchM₁ hchM₂ hmdq₁ hmdq₂ w τ₁ τ₂
      h1 h2 (hwq₁ w τ₁ τ₂ h1 h12 h2) (hwq₂ w τ₁ τ₂ h1 h12 h2))

/-! ### 4. Uniqueness against the completed solution map -/

section ClampedComponents

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {t : ℝ}

lemma continuous_clampedPoint (ht : 0 < t) :
    Continuous (fun r : ℝ => (⟨clampT t r, clampT_mem ht r⟩ : Set.Icc (0 : ℝ) t)) :=
  Continuous.subtype_mk (by unfold clampT; fun_prop) _

lemma clamped_fst_continuousOn (ht : 0 < t)
    (h : BoundedContinuousFunction (Set.Icc (0 : ℝ) t) (WithLp 2 (E × F))) :
    ContinuousOn (fun r : ℝ => (WithLp.ofLp (h ⟨clampT t r, clampT_mem ht r⟩)).1)
      (Set.Icc (0 : ℝ) t) :=
  ((WithLp.fstL 2 ℝ E F).continuous.comp
    (h.continuous.comp (continuous_clampedPoint ht))).continuousOn

lemma clamped_snd_continuousOn (ht : 0 < t)
    (h : BoundedContinuousFunction (Set.Icc (0 : ℝ) t) (WithLp 2 (E × F))) :
    ContinuousOn (fun r : ℝ => (WithLp.ofLp (h ⟨clampT t r, clampT_mem ht r⟩)).2)
      (Set.Icc (0 : ℝ) t) :=
  ((WithLp.sndL 2 ℝ E F).continuous.comp
    (h.continuous.comp (continuous_clampedPoint ht))).continuousOn

lemma memLp_fst_component {μ : Measure ℝ} (v : Lp (WithLp 2 (E × F)) 2 μ) :
    MemLp (fun r => (WithLp.ofLp ((v : ℝ → WithLp 2 (E × F)) r)).1) 2 μ :=
  comp_memLp_apply' (WithLp.fstL 2 ℝ E F) (Lp.memLp v)

lemma memLp_snd_component {μ : Measure ℝ} (v : Lp (WithLp 2 (E × F)) 2 μ) :
    MemLp (fun r => (WithLp.ofLp ((v : ℝ → WithLp 2 (E × F)) r)).2) 2 μ :=
  comp_memLp_apply' (WithLp.sndL 2 ℝ E F) (Lp.memLp v)

end ClampedComponents

lemma clampedPoint_eq {t τ : ℝ} (ht : 0 < t) (hτ : τ ∈ Set.Icc (0 : ℝ) t) :
    (⟨clampT t τ, clampT_mem ht τ⟩ : Set.Icc (0 : ℝ) t) = ⟨τ, hτ⟩ :=
  Subtype.ext (clampT_eq_self hτ)

lemma clamped_boundary_terms {t τ₁ τ₂ : ℝ} (ht : 0 < t) (Φ₁ Φ₂ : Set.Icc (0 : ℝ) t → ℝ)
    (h1 : 0 ≤ τ₁) (h12 : τ₁ ≤ τ₂) (h2 : τ₂ ≤ t) {A B : ℝ}
    (h : Φ₂ ⟨τ₂, ⟨h1.trans h12, h2⟩⟩ - Φ₁ ⟨τ₁, ⟨h1, h12.trans h2⟩⟩ + A = B) :
    Φ₂ ⟨clampT t τ₂, clampT_mem ht τ₂⟩ - Φ₁ ⟨clampT t τ₁, clampT_mem ht τ₁⟩ + A = B :=
  four_term_eq (congrArg Φ₂ (clampedPoint_eq ht ⟨h1.trans h12, h2⟩))
    (congrArg Φ₁ (clampedPoint_eq ht ⟨h1, h12.trans h2⟩)) rfl rfl h

/-- A pair (curve, dissipation) which solves both completed weak equations is the only one. -/
lemma energy_solution_unique_of_pair
    {G κ t δ : ℝ} (hG : 0 ≤ G) (hκ : 0 < κ) (hκ0 : κ ≤ lemma62_kappa0 G) (ht : 0 < t)
    (hLions : LionsTripleInput) {g : ℝ → Vec3 → Vec3 → ℝ}
    (hgc : Continuous (fun p : ℝ × Vec3 × Vec3 => g p.1 p.2.1 p.2.2))
    (hgjc : ∀ j : Fin 3, Continuous (fun p : ℝ × Vec3 × Vec3 => gradX (g p.1) j p.2.1 p.2.2))
    (hG0 : ∀ τ, GB G (g (clampT t (t - τ))))
    (hGj : ∀ τ j, GB G (gradX (g (clampT t (t - τ))) j))
    (h : BoundedContinuousFunction (Set.Icc (0 : ℝ) t) EnergyAmbient)
    (v : Lp DissAmbient 2 (volume.restrict (Set.Icc (0 : ℝ) t))) (x₀ : EnergyAmbient)
    (dPR : ℝ → HM1) (dQRM : ℝ → VMDual1)
    (dQRV : Lp VvarpiDual 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    (h0 : h ⟨0, ⟨le_rfl, ht.le⟩⟩ = x₀)
    (hgraph : ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) t)),
      ι_M (WithLp.ofLp ((v : ℝ → DissAmbient) r)).1 =
        Q1L niceW_M (WithLp.ofLp (h ⟨clampT t r, clampT_mem ht r⟩)).1 ∧
      ι0_varpi (WithLp.ofLp ((v : ℝ → DissAmbient) r)).2 =
        (WithLp.ofLp (h ⟨clampT t r, clampT_mem ht r⟩)).2 ∧
      Q1L niceW_freqM (WithLp.ofLp ((v : ℝ → DissAmbient) r)).1 =
        (WithLp.ofLp ((v : ℝ → DissAmbient) r)).1 ∧
      QL niceW_freqh (WithLp.ofLp ((v : ℝ → DissAmbient) r)).2 =
        (WithLp.ofLp ((v : ℝ → DissAmbient) r)).2)
    (hwM : ∀ (w : VM1) (τ₁ τ₂ : ℝ) (h1 : 0 ≤ τ₁) (h12 : τ₁ ≤ τ₂) (h2 : τ₂ ≤ t),
      inner ℝ (sh1L continuous_unitMaxwellian (τ₂ / κ)
          (WithLp.ofLp (h ⟨τ₂, ⟨h1.trans h12, h2⟩⟩)).1) (ι_M w) -
        inner ℝ (sh1L continuous_unitMaxwellian (τ₁ / κ)
          (WithLp.ofLp (h ⟨τ₁, ⟨h1, h12.trans h2⟩⟩)).1) (ι_M w) +
        ∫ r in Set.Icc τ₁ τ₂, form0 collW_M κ (hG0 r) (hGj r)
          (WithLp.ofLp ((v : ℝ → DissAmbient) r)).1
          (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w) =
        ∫ r in Set.Icc τ₁ τ₂,
          (inner ℝ (dPR r) (sh1L continuous_unitMaxwellian (-r / κ) (ι_M w)) +
            κ⁻¹ * dualPairVM1 (dQRM r) (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w)))
    (hwq : ∀ (w : Vvarpi) (τ₁ τ₂ : ℝ) (h1 : 0 ≤ τ₁) (h12 : τ₁ ≤ τ₂) (h2 : τ₂ ≤ t),
      inner ℝ (shL continuous_halfMaxwellian (τ₂ / κ)
          (WithLp.ofLp (h ⟨τ₂, ⟨h1.trans h12, h2⟩⟩)).2) (ι0_varpi w) -
        inner ℝ (shL continuous_halfMaxwellian (τ₁ / κ)
          (WithLp.ofLp (h ⟨τ₁, ⟨h1, h12.trans h2⟩⟩)).2) (ι0_varpi w) +
        ∫ r in Set.Icc τ₁ τ₂, form2 κ (hG0 r) (WithLp.ofLp ((v : ℝ → DissAmbient) r)).2
          (shL continuous_freq_mul_halfMaxwellian (-r / κ) w) =
        ∫ r in Set.Icc τ₁ τ₂,
          Real.sqrt δ * (κ⁻¹ * inner ℝ
              (commL (WithLp.ofLp (h ⟨clampT t r, clampT_mem ht r⟩)).1)
              (shL continuous_halfMaxwellian (-r / κ) (ι0_varpi w)) +
            κ⁻¹ * dualPairVvarpi ((dQRV : ℝ → VvarpiDual) r)
              (shL continuous_freq_mul_halfMaxwellian (-r / κ) w)))
    {hM₁ : ℝ → HM1} {hq₁ : ℝ → Hvarpi} {dM₁ : ℝ → VM1} {dq₁ : ℝ → Vvarpi}
    (h0M : hM₁ 0 = (WithLp.ofLp x₀).1) (h0q : hq₁ 0 = (WithLp.ofLp x₀).2)
    (hchM₁ : ContinuousOn hM₁ (Set.Icc (0 : ℝ) t)) (hchq₁ : ContinuousOn hq₁ (Set.Icc (0 : ℝ) t))
    (hmdM₁ : MemLp dM₁ 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    (hmdq₁ : MemLp dq₁ 2 (volume.restrict (Set.Icc (0 : ℝ) t)))
    (hgM₁ : ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) t)), ι_M (dM₁ r) = Q1L niceW_M (hM₁ r))
    (hgq₁ : ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) t)), ι0_varpi (dq₁ r) = hq₁ r)
    (hi₁ : ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) t)), Q1L niceW_freqM (dM₁ r) = dM₁ r)
    (hwM₁ : ∀ w : VM1, ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
        inner ℝ (sh1L continuous_unitMaxwellian (τ₂ / κ) (hM₁ τ₂)) (ι_M w) -
          inner ℝ (sh1L continuous_unitMaxwellian (τ₁ / κ) (hM₁ τ₁)) (ι_M w) +
          ∫ r in Set.Icc τ₁ τ₂, form0 collW_M κ (hG0 r) (hGj r) (dM₁ r)
            (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w) =
        ∫ r in Set.Icc τ₁ τ₂,
          (inner ℝ (dPR r) (sh1L continuous_unitMaxwellian (-r / κ) (ι_M w)) +
            κ⁻¹ * dualPairVM1 (dQRM r) (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w)))
    (hwq₁ : ∀ w : Vvarpi, ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
        inner ℝ (shL continuous_halfMaxwellian (τ₂ / κ) (hq₁ τ₂)) (ι0_varpi w) -
          inner ℝ (shL continuous_halfMaxwellian (τ₁ / κ) (hq₁ τ₁)) (ι0_varpi w) +
          ∫ r in Set.Icc τ₁ τ₂, form2 κ (hG0 r) (dq₁ r)
            (shL continuous_freq_mul_halfMaxwellian (-r / κ) w) =
        ∫ r in Set.Icc τ₁ τ₂,
          Real.sqrt δ * (κ⁻¹ * inner ℝ (commL (hM₁ r))
              (shL continuous_halfMaxwellian (-r / κ) (ι0_varpi w)) +
            κ⁻¹ * dualPairVvarpi ((dQRV : ℝ → VvarpiDual) r)
              (shL continuous_freq_mul_halfMaxwellian (-r / κ) w))) :
    (∀ τ : Set.Icc (0 : ℝ) t,
      hM₁ τ.1 = (WithLp.ofLp (h τ)).1 ∧ hq₁ τ.1 = (WithLp.ofLp (h τ)).2) ∧
    (∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) t)),
      dM₁ r = (WithLp.ofLp ((v : ℝ → DissAmbient) r)).1 ∧
      dq₁ r = (WithLp.ofLp ((v : ℝ → DissAmbient) r)).2) := by
  have hz : h ⟨clampT t 0, clampT_mem ht 0⟩ = x₀ :=
    (congrArg h (clampedPoint_eq ht ⟨le_rfl, ht.le⟩)).trans h0
  have hU := energy_solutions_agree hG hκ hκ0 ht hLions hgc hgjc hG0 hGj dPR dQRM dQRV
    (hM₁ := hM₁) (hM₂ := fun r => (WithLp.ofLp (h ⟨clampT t r, clampT_mem ht r⟩)).1)
    (hq₁ := hq₁) (hq₂ := fun r => (WithLp.ofLp (h ⟨clampT t r, clampT_mem ht r⟩)).2)
    (dM₁ := dM₁) (dM₂ := fun r => (WithLp.ofLp ((v : ℝ → DissAmbient) r)).1)
    (dq₁ := dq₁) (dq₂ := fun r => (WithLp.ofLp ((v : ℝ → DissAmbient) r)).2)
    (h0M.trans (congrArg (fun y : EnergyAmbient => (WithLp.ofLp y).1) hz).symm)
    (h0q.trans (congrArg (fun y : EnergyAmbient => (WithLp.ofLp y).2) hz).symm)
    hchM₁ hchq₁ hmdM₁ hmdq₁ hgM₁ hgq₁ hi₁ hwM₁ hwq₁
    (@clamped_fst_continuousOn ↥HM1 ↥Hvarpi _ _ _ _ t ht h)
    (@clamped_snd_continuousOn ↥HM1 ↥Hvarpi _ _ _ _ t ht h)
    (@memLp_fst_component ↥VM1 ↥Vvarpi _ _ _ _ _ v)
    (@memLp_snd_component ↥VM1 ↥Vvarpi _ _ _ _ _ v)
    (hgraph.mono fun r hr => hr.1) (hgraph.mono fun r hr => hr.2.1)
    (hgraph.mono fun r hr => hr.2.2.1)
    (fun w τ₁ τ₂ h1 h12 h2 => clamped_boundary_terms ht
      (fun k => inner ℝ (sh1L continuous_unitMaxwellian (τ₁ / κ) (WithLp.ofLp (h k)).1) (ι_M w))
      (fun k => inner ℝ (sh1L continuous_unitMaxwellian (τ₂ / κ) (WithLp.ofLp (h k)).1) (ι_M w))
      h1 h12 h2 (hwM w τ₁ τ₂ h1 h12 h2))
    (fun w τ₁ τ₂ h1 h12 h2 => clamped_boundary_terms ht
      (fun k => inner ℝ (shL continuous_halfMaxwellian (τ₁ / κ) (WithLp.ofLp (h k)).2) (ι0_varpi w))
      (fun k => inner ℝ (shL continuous_halfMaxwellian (τ₂ / κ) (WithLp.ofLp (h k)).2) (ι0_varpi w))
      h1 h12 h2 (hwq w τ₁ τ₂ h1 h12 h2))
  refine And.intro (fun τ => ?_) (hU.2.mono fun r hr =>
    And.intro (sub_eq_zero.mp hr.1) (sub_eq_zero.mp hr.2))
  have hτ : h ⟨clampT t τ.1, clampT_mem ht τ.1⟩ = h τ := congrArg h (clampedPoint_eq ht τ.2)
  exact And.intro
    ((sub_eq_zero.mp (hU.1 τ.1 τ.2).1).trans
      (congrArg (fun y : EnergyAmbient => (WithLp.ofLp y).1) hτ))
    ((sub_eq_zero.mp (hU.1 τ.1 τ.2).2).trans
      (congrArg (fun y : EnergyAmbient => (WithLp.ofLp y).2) hτ))

lemma completed_full_class_uniqueness_of_U
    {T G κ t δ : ℝ} (hG : 0 ≤ G) (hκ : 0 < κ) (hκ0 : κ ≤ lemma62_kappa0 G)
    (ht : 0 < t) (htT : t ≤ T)
    (hLions : LionsTripleInput)
    (g : ℝ → Vec3 → Vec3 → ℝ)
    (hgc : Continuous (fun p : ℝ × Vec3 × Vec3 => g p.1 p.2.1 p.2.2))
    (hgjc : ∀ j : Fin 3, Continuous (fun p : ℝ × Vec3 × Vec3 => gradX (g p.1) j p.2.1 p.2.2))
    (hgb : ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ x v : Vec3, (1 + norm3 v) ^ 4 * |g s x v| ≤ G)
    (hgjb : ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ j : Fin 3, ∀ x v : Vec3,
      (1 + norm3 v) ^ 4 * |gradX (g s) j x v| ≤ G)
    (U : AdjointDataSpace κ t δ →L[ℝ] EnergySolSpace t)
    (hU0 : ∀ d : AdjointDataSpace κ t δ,
      (WithLp.ofLp (U d)).1 ⟨0, ⟨le_rfl, ht.le⟩⟩ = (WithLp.ofLp (d : DataAmbient t)).1)
    (hUgraph : ∀ d : AdjointDataSpace κ t δ,
      ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) t)),
        let hPair := WithLp.ofLp ((WithLp.ofLp (U d)).1 ⟨clampT t r, clampT_mem ht r⟩)
        let dPair := WithLp.ofLp (((WithLp.ofLp (U d)).2 : ℝ → DissAmbient) r)
        ι_M dPair.1 = Q1L niceW_M hPair.1 ∧
        ι0_varpi dPair.2 = hPair.2 ∧
        Q1L niceW_freqM dPair.1 = dPair.1 ∧
        QL niceW_freqh dPair.2 = dPair.2)
    (hWM_U : ∀ (d : AdjointDataSpace κ t δ) (w : VM1) (τ₁ τ₂ : ℝ) (h1 : 0 ≤ τ₁) (h12 : τ₁ ≤ τ₂) (h2 : τ₂ ≤ t),
      let μt : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) t)
      let hG0 : ∀ τ, GB G (g (clampT t (t - τ))) := fun τ =>
        gb_of_continuous hgc (clampT t (t - τ))
          (hgb (clampT t (t - τ)) ⟨(clampT_mem ht (t - τ)).1, (clampT_mem ht (t - τ)).2.trans htT⟩)
      let hGj : ∀ τ j, GB G (gradX (g (clampT t (t - τ))) j) := fun τ j =>
        gb_of_continuous (g := fun s => gradX (g s) j) (hgjc j) (clampT t (t - τ))
          (hgjb (clampT t (t - τ)) ⟨(clampT_mem ht (t - τ)).1, (clampT_mem ht (t - τ)).2.trans htT⟩ j)
      let hM : Set.Icc (0 : ℝ) t → HM1 := fun τ => (WithLp.ofLp ((WithLp.ofLp (U d)).1 τ)).1
      let dM : ℝ → VM1 := fun r => (WithLp.ofLp (((WithLp.ofLp (U d)).2 : ℝ → DissAmbient) r)).1
      let dPR : ℝ → HM1 := fun r =>
        (((WithLp.ofLp (WithLp.ofLp (d : DataAmbient t)).2).1 : Lp HM1 2 μt) : ℝ → HM1) r
      let dQRM : ℝ → VMDual1 := fun r =>
        (((WithLp.ofLp (WithLp.ofLp (WithLp.ofLp (d : DataAmbient t)).2).2).1 : Lp VMDual1 2 μt) : ℝ → VMDual1) r
      inner ℝ (sh1L continuous_unitMaxwellian (τ₂ / κ) (hM ⟨τ₂, ⟨h1.trans h12, h2⟩⟩)) (ι_M w) -
        inner ℝ (sh1L continuous_unitMaxwellian (τ₁ / κ) (hM ⟨τ₁, ⟨h1, h12.trans h2⟩⟩)) (ι_M w) +
        ∫ r in Set.Icc τ₁ τ₂, form0 collW_M κ (hG0 r) (hGj r) (dM r)
          (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w) =
        ∫ r in Set.Icc τ₁ τ₂,
          (inner ℝ (dPR r) (sh1L continuous_unitMaxwellian (-r / κ) (ι_M w)) +
            κ⁻¹ * dualPairVM1 (dQRM r) (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w)))
    (hWq_U : ∀ (d : AdjointDataSpace κ t δ) (w : Vvarpi) (τ₁ τ₂ : ℝ) (h1 : 0 ≤ τ₁) (h12 : τ₁ ≤ τ₂) (h2 : τ₂ ≤ t),
      let μt : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) t)
      let hG0 : ∀ τ, GB G (g (clampT t (t - τ))) := fun τ =>
        gb_of_continuous hgc (clampT t (t - τ))
          (hgb (clampT t (t - τ)) ⟨(clampT_mem ht (t - τ)).1, (clampT_mem ht (t - τ)).2.trans htT⟩)
      let hM : Set.Icc (0 : ℝ) t → HM1 := fun τ => (WithLp.ofLp ((WithLp.ofLp (U d)).1 τ)).1
      let hq : Set.Icc (0 : ℝ) t → Hvarpi := fun τ => (WithLp.ofLp ((WithLp.ofLp (U d)).1 τ)).2
      let dq : ℝ → Vvarpi := fun r => (WithLp.ofLp (((WithLp.ofLp (U d)).2 : ℝ → DissAmbient) r)).2
      let dQRV : ℝ → VvarpiDual := fun r =>
        (((WithLp.ofLp (WithLp.ofLp (WithLp.ofLp (d : DataAmbient t)).2).2).2 : Lp VvarpiDual 2 μt) : ℝ → VvarpiDual) r
      inner ℝ (shL continuous_halfMaxwellian (τ₂ / κ) (hq ⟨τ₂, ⟨h1.trans h12, h2⟩⟩)) (ι0_varpi w) -
        inner ℝ (shL continuous_halfMaxwellian (τ₁ / κ) (hq ⟨τ₁, ⟨h1, h12.trans h2⟩⟩)) (ι0_varpi w) +
        ∫ r in Set.Icc τ₁ τ₂, form2 κ (hG0 r) (dq r) (shL continuous_freq_mul_halfMaxwellian (-r / κ) w) =
        ∫ r in Set.Icc τ₁ τ₂,
          Real.sqrt δ * (κ⁻¹ * inner ℝ (commL (hM ⟨clampT t r, clampT_mem ht r⟩))
              (shL continuous_halfMaxwellian (-r / κ) (ι0_varpi w)) +
            κ⁻¹ * dualPairVvarpi (dQRV r) (shL continuous_freq_mul_halfMaxwellian (-r / κ) w))) :
    let μt : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) t)
    let hG0 : ∀ τ, GB G (g (clampT t (t - τ))) := fun τ =>
      gb_of_continuous hgc (clampT t (t - τ))
        (hgb (clampT t (t - τ)) ⟨(clampT_mem ht (t - τ)).1, (clampT_mem ht (t - τ)).2.trans htT⟩)
    let hGj : ∀ τ j, GB G (gradX (g (clampT t (t - τ))) j) := fun τ j =>
      gb_of_continuous (g := fun s => gradX (g s) j) (hgjc j) (clampT t (t - τ))
        (hgjb (clampT t (t - τ)) ⟨(clampT_mem ht (t - τ)).1, (clampT_mem ht (t - τ)).2.trans htT⟩ j)
    ∀ (d : AdjointDataSpace κ t δ) (hM' : ℝ → HM1) (hq' : ℝ → Hvarpi) (dM' : ℝ → VM1) (dq' : ℝ → Vvarpi),
      ContinuousOn hM' (Set.Icc (0 : ℝ) t) → ContinuousOn hq' (Set.Icc (0 : ℝ) t) →
      MemLp dM' 2 μt → MemLp dq' 2 μt →
      hM' 0 = (WithLp.ofLp (WithLp.ofLp (d : DataAmbient t)).1).1 →
      hq' 0 = (WithLp.ofLp (WithLp.ofLp (d : DataAmbient t)).1).2 →
      (∀ᵐ r ∂μt, ι_M (dM' r) = Q1L niceW_M (hM' r)) →
      (∀ᵐ r ∂μt, ι0_varpi (dq' r) = hq' r) →
      (∀ᵐ r ∂μt, Q1L niceW_freqM (dM' r) = dM' r) →
      (∀ w : VM1, ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
        let dPR : ℝ → HM1 := fun r =>
          (((WithLp.ofLp (WithLp.ofLp (d : DataAmbient t)).2).1 : Lp HM1 2 μt) : ℝ → HM1) r
        let dQRM : ℝ → VMDual1 := fun r =>
          (((WithLp.ofLp (WithLp.ofLp (WithLp.ofLp (d : DataAmbient t)).2).2).1 : Lp VMDual1 2 μt) : ℝ → VMDual1) r
        inner ℝ (sh1L continuous_unitMaxwellian (τ₂ / κ) (hM' τ₂)) (ι_M w) -
          inner ℝ (sh1L continuous_unitMaxwellian (τ₁ / κ) (hM' τ₁)) (ι_M w) +
          ∫ r in Set.Icc τ₁ τ₂, form0 collW_M κ (hG0 r) (hGj r) (dM' r)
            (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w) =
          ∫ r in Set.Icc τ₁ τ₂,
            (inner ℝ (dPR r) (sh1L continuous_unitMaxwellian (-r / κ) (ι_M w)) +
              κ⁻¹ * dualPairVM1 (dQRM r) (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w))) →
      (∀ w : Vvarpi, ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
        let dQRV : ℝ → VvarpiDual := fun r =>
          (((WithLp.ofLp (WithLp.ofLp (WithLp.ofLp (d : DataAmbient t)).2).2).2 : Lp VvarpiDual 2 μt) : ℝ → VvarpiDual) r
        inner ℝ (shL continuous_halfMaxwellian (τ₂ / κ) (hq' τ₂)) (ι0_varpi w) -
          inner ℝ (shL continuous_halfMaxwellian (τ₁ / κ) (hq' τ₁)) (ι0_varpi w) +
          ∫ r in Set.Icc τ₁ τ₂, form2 κ (hG0 r) (dq' r) (shL continuous_freq_mul_halfMaxwellian (-r / κ) w) =
          ∫ r in Set.Icc τ₁ τ₂,
            Real.sqrt δ * (κ⁻¹ * inner ℝ (commL (hM' r))
                (shL continuous_halfMaxwellian (-r / κ) (ι0_varpi w)) +
              κ⁻¹ * dualPairVvarpi (dQRV r) (shL continuous_freq_mul_halfMaxwellian (-r / κ) w))) →
      (∀ τ : Set.Icc (0 : ℝ) t,
        hM' τ.1 = (WithLp.ofLp ((WithLp.ofLp (U d)).1 τ)).1 ∧
        hq' τ.1 = (WithLp.ofLp ((WithLp.ofLp (U d)).1 τ)).2) ∧
      (∀ᵐ r ∂μt,
        dM' r = (WithLp.ofLp (((WithLp.ofLp (U d)).2 : ℝ → DissAmbient) r)).1 ∧
        dq' r = (WithLp.ofLp (((WithLp.ofLp (U d)).2 : ℝ → DissAmbient) r)).2) := by
  intro μt hG0 hGj d hM' hq' dM' dq' hContM' hContq' hMemM' hMemq' hZ0M' hZ0q' hGM' hGq' hIdemM' hWM'
    hWq'
  exact energy_solution_unique_of_pair hG hκ hκ0 ht hLions hgc hgjc hG0 hGj
    (WithLp.ofLp (U d)).1 (WithLp.ofLp (U d)).2 (WithLp.ofLp (d : DataAmbient t)).1
    (((WithLp.ofLp (WithLp.ofLp (d : DataAmbient t)).2).1 : Lp HM1 2 μt) : ℝ → HM1)
    (((WithLp.ofLp (WithLp.ofLp (WithLp.ofLp (d : DataAmbient t)).2).2).1 : Lp VMDual1 2 μt) :
      ℝ → VMDual1)
    (WithLp.ofLp (WithLp.ofLp (WithLp.ofLp (d : DataAmbient t)).2).2).2
    (hU0 d) (hUgraph d) (hWM_U d) (hWq_U d) hZ0M' hZ0q' hContM' hContq' hMemM' hMemq' hGM' hGq'
    hIdemM' hWM' hWq'

end HardSphereFluctuations.Lemma62.Assembly
