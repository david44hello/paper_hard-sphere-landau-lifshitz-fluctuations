-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Fluctuation.Residual.Equation
public import HardSphereFluctuations.Lemma62.MildEnergySolution.WeakForm

@[expose] public section

/-!
# From the equation at every point to the weak equation

The fundamental theorem of calculus in time at every `(x, v)`, Fubini, and integration by parts in `x`.
-/

namespace HardSphereFluctuations.Proofs.Fluctuation.ResidualAux

open scoped BigOperators ENNReal
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62
open HardSphereFluctuations.Lemma62.MildEvolution.MildEstimatesAux
open HardSphereFluctuations.Lemma62.MildEvolution.MildEnergySolutionAux

/-- `h` is continuous on `[0, t] × ℝ³ × ℝ³`. -/
def ContOn (t : ℝ) (h : ℝ → Vec3 → Vec3 → ℝ) : Prop :=
  Continuous fun q : Icc (0 : ℝ) t × Vec3 × Vec3 => h q.1 q.2.1 q.2.2

section Curves

variable {t : ℝ} {ι : Type*} [Fintype ι] {c c' : ℝ → ι → Vec3 → ℝ} {ψ : ι → Vec3 → ℝ}

lemma contOn_comb (hc : ∀ i, ContinuousOn (fun q : ℝ × Vec3 => c q.1 i q.2) (Icc 0 t ×ˢ univ))
    (hψ : ∀ i, Continuous (ψ i)) : ContOn t fun s => comb (c s) ψ := by
  refine continuous_finsetSum _ fun i _ => ?_
  have h1 : Continuous fun q : Icc (0 : ℝ) t × Vec3 × Vec3 => c q.1 i q.2.1 :=
    (hc i).comp_continuous (f := fun q : Icc (0 : ℝ) t × Vec3 × Vec3 => ((q.1 : ℝ), q.2.1)) (by fun_prop)
      fun q => ⟨q.1.2, mem_univ _⟩
  exact h1.mul ((hψ i).comp (continuous_snd.comp continuous_snd))

lemma hasDeriv_comb (hc : ∀ i, IsCurve t (fun s => c s i) (fun s => c' s i)) {s : ℝ} (hs : s ∈ Icc 0 t)
    (x v : Vec3) : HasDerivWithinAt (fun r => comb (c r) ψ x v) (comb (c' s) ψ x v) (Icc 0 t) s :=
  HasDerivWithinAt.fun_sum fun i _ => ((hc i).hasDeriv hs x).mul_const (ψ i v)

lemma ContOn.slice {h : ℝ → Vec3 → Vec3 → ℝ} (hh : ContOn t h) {s : ℝ} (hs : s ∈ Icc 0 t) :
    Continuous (Function.uncurry (h s)) :=
  hh.comp (f := fun p : Vec3 × Vec3 => ((⟨s, hs⟩ : Icc (0 : ℝ) t), p)) (by fun_prop)

lemma ContOn.measurable {h : ℝ → Vec3 → Vec3 → ℝ} (hh : ContOn t h) : IsMeasurableOn t h := Continuous.measurable hh

end Curves

/-! ### Integration in time -/

section Time

variable {t : ℝ} {h h' : ℝ → Vec3 → Vec3 → ℝ} {φ : Vec3 → Vec3 → ℝ}

lemma integrable_mul_compact {k : Vec3 → Vec3 → ℝ} (hk : Continuous (Function.uncurry k))
    (hφ : Continuous (Function.uncurry φ)) (hφs : HasCompactSupport (Function.uncurry φ)) :
    Integrable (fun p : Vec3 × Vec3 => k p.1 p.2 * φ p.1 p.2) phaseVol := by
  have h1 : Continuous fun p : Vec3 × Vec3 => k p.1 p.2 := hk
  have h2 : Continuous fun p : Vec3 × Vec3 => φ p.1 p.2 := hφ
  have h3 : HasCompactSupport fun p : Vec3 × Vec3 => φ p.1 p.2 := hφs
  exact (h1.mul h2).integrable_of_hasCompactSupport h3.mul_left

/-- The increments in time, tested with a function of compact support. -/
theorem integral_increment (hd : ∀ s ∈ Icc 0 t, ∀ x v, HasDerivWithinAt (fun r => h r x v) (h' s x v) (Icc 0 t) s)
    (hc : ContOn t h) (hc' : ContOn t h') (hφ : Continuous (Function.uncurry φ))
    (hφs : HasCompactSupport (Function.uncurry φ)) {s₁ s₂ : ℝ} (h1 : 0 ≤ s₁) (h12 : s₁ ≤ s₂) (h2 : s₂ ≤ t) :
    (∫ p : Vec3 × Vec3, h s₂ p.1 p.2 * φ p.1 p.2 ∂phaseVol) - ∫ p : Vec3 × Vec3, h s₁ p.1 p.2 * φ p.1 p.2 ∂phaseVol =
      ∫ s in Icc s₁ s₂, ∫ p : Vec3 × Vec3, h' s p.1 p.2 * φ p.1 p.2 ∂phaseVol := by
  have ht : 0 ≤ t := h1.trans (h12.trans h2)
  have hsub : Icc s₁ s₂ ⊆ Icc 0 t := Icc_subset_Icc h1 h2
  -- the derivative, extended by constants to all times
  let H : ℝ → Vec3 × Vec3 → ℝ := fun s p => h' (projIcc 0 t ht s) p.1 p.2
  have hH : Continuous (Function.uncurry H) :=
    hc'.comp (f := fun q : ℝ × Vec3 × Vec3 => (projIcc 0 t ht q.1, q.2))
      ((continuous_projIcc.comp continuous_fst).prodMk continuous_snd)
  have hHe : ∀ s ∈ Icc s₁ s₂, ∀ p, H s p = h' s p.1 p.2 := fun s hs p => by
    simp only [H, projIcc_of_mem ht (hsub hs)]
  have hφ' : Continuous fun p : Vec3 × Vec3 => φ p.1 p.2 := hφ
  have hG : Continuous (Function.uncurry fun (s : ℝ) (p : Vec3 × Vec3) => H s p * φ p.1 p.2) :=
    hH.mul (hφ'.comp continuous_snd)
  have hGI : Integrable (Function.uncurry fun (s : ℝ) (p : Vec3 × Vec3) => H s p * φ p.1 p.2)
      ((volume.restrict (uIoc s₁ s₂)).prod phaseVol) := by
    have e : (volume.restrict (uIoc s₁ s₂)).prod phaseVol =
        ((volume : Measure ℝ).prod phaseVol).restrict (uIoc s₁ s₂ ×ˢ (univ : Set (Vec3 × Vec3))) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [e]
    have hK : IntegrableOn (Function.uncurry fun (s : ℝ) (p : Vec3 × Vec3) => H s p * φ p.1 p.2)
        (Icc s₁ s₂ ×ˢ tsupport (Function.uncurry φ)) ((volume : Measure ℝ).prod phaseVol) :=
      hG.continuousOn.integrableOn_compact (isCompact_Icc.prod hφs.isCompact)
    refine hK.of_forall_sdiff_eq_zero (measurableSet_uIoc.prod MeasurableSet.univ) fun q hq => ?_
    have hq1 : q.1 ∈ Icc s₁ s₂ := by
      have h3 := hq.1.1
      rw [uIoc_of_le h12] at h3
      exact Ioc_subset_Icc_self h3
    have hq2 : q.2 ∉ tsupport (Function.uncurry φ) := fun h3 => hq.2 ⟨hq1, h3⟩
    have h4 : φ q.2.1 q.2.2 = 0 := image_eq_zero_of_notMem_tsupport (f := Function.uncurry φ) hq2
    simp only [Function.uncurry, h4, mul_zero]
  have hftc : ∀ p : Vec3 × Vec3, h s₂ p.1 p.2 * φ p.1 p.2 - h s₁ p.1 p.2 * φ p.1 p.2 =
      ∫ s in s₁..s₂, H s p * φ p.1 p.2 := fun p => by
    have hHp : Continuous fun s => H s p := hH.comp (continuous_id.prodMk continuous_const)
    have h3 : ∫ s in s₁..s₂, H s p = h s₂ p.1 p.2 - h s₁ p.1 p.2 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h12
        (fun s hs => ((hd s (hsub hs) p.1 p.2).continuousWithinAt).mono hsub) (fun s hs => ?_)
        (hHp.intervalIntegrable _ _)
      have hs' := Ioo_subset_Icc_self hs
      rw [hHe s hs']
      exact (hd s (hsub hs') p.1 p.2).hasDerivAt (Icc_mem_nhds (h1.trans_lt hs.1) (hs.2.trans_le h2))
    rw [intervalIntegral.integral_mul_const, h3, sub_mul]
  have hI := fun s (hs : s ∈ Icc 0 t) => integrable_mul_compact (hc.slice hs) hφ hφs
  rw [← integral_sub (hI s₂ ⟨h1.trans h12, h2⟩) (hI s₁ ⟨h1, h12.trans h2⟩),
    integral_congr_ae (ae_of_all _ hftc), ← intervalIntegral_integral_swap hGI, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le h12]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le h12] at hs
  exact integral_congr_ae (ae_of_all _ fun p => by simp only [hHe s hs])

end Time

/-! ### Integration by parts in `x` -/

section Space

variable {h : Vec3 → Vec3 → ℝ} {φ : Vec3 → Vec3 → ℝ}

lemma isTestFunction_coord_mul (hφ : IsTestFunction φ) (j : Fin 3) : IsTestFunction fun x v => v j * φ x v := by
  have h1 : ContDiff ℝ 1 fun p : Vec3 × Vec3 => p.2 j :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).contDiff.comp contDiff_snd
  have h2 : HasCompactSupport fun p : Vec3 × Vec3 => φ p.1 p.2 := hφ.2
  exact ⟨h1.mul hφ.1, h2.mul_left⟩

lemma continuous_freeTransport_of_c1 (hh : IsC1X h) : Continuous (Function.uncurry (freeTransport h)) := by
  have h1 : Continuous fun p : Vec3 × Vec3 => ∑ j : Fin 3, p.2 j * gradX h j p.1 p.2 :=
    continuous_finsetSum _ fun j _ => by
      have h2 : Continuous fun p : Vec3 × Vec3 => gradX h j p.1 p.2 := hh.continuous_grad j
      fun_prop
  exact h1

/-- `∫ (v · ∇ₓ h) φ = -∫ h (v · ∇ₓ φ)`. -/
lemma integral_freeTransport (hh : IsC1X h) (hφ : IsTestFunction φ) :
    ∫ p : Vec3 × Vec3, freeTransport h p.1 p.2 * φ p.1 p.2 ∂phaseVol =
      -∫ p : Vec3 × Vec3, h p.1 p.2 * freeTransport φ p.1 p.2 ∂phaseVol := by
  have hφ1 := isC1X_test hφ
  have hg : ∀ j x v, gradX (fun x v => v j * φ x v) j x v = v j * gradX φ j x v := fun j x v =>
    (isC1X_vel_mul (continuous_apply j) hφ1).2 j x v
  have key := fun j => (isWeakGradX_gradX hh).integral_eq _ (isTestFunction_coord_mul hφ j) j
  simp only [hg] at key
  have i1 : ∀ j, Integrable (fun p : Vec3 × Vec3 => gradX h j p.1 p.2 * (p.2 j * φ p.1 p.2)) phaseVol := fun j =>
    integrable_mul_compact (φ := fun x v => v j * φ x v) (hh.continuous_grad j)
      (isTestFunction_coord_mul hφ j).1.continuous (isTestFunction_coord_mul hφ j).2
  have hs : ∀ j, HasCompactSupport (Function.uncurry fun x v : Vec3 => v j * gradX φ j x v) := fun j => by
    have h1 : HasCompactSupport fun p : Vec3 × Vec3 => gradX φ j p.1 p.2 :=
      (⟨Function.uncurry φ, hφ.1, hφ.2⟩ : Spaces.SmoothCore).gradX_hasCompactSupport j
    exact h1.mul_left
  have i2 : ∀ j, Integrable (fun p : Vec3 × Vec3 => h p.1 p.2 * (p.2 j * gradX φ j p.1 p.2)) phaseVol := fun j =>
    integrable_mul_compact (φ := fun x v => v j * gradX φ j x v) hh.continuous
      (((continuous_apply j).comp continuous_snd).mul (hφ1.continuous_grad j)) (hs j)
  have e1 : ∀ p : Vec3 × Vec3, freeTransport h p.1 p.2 * φ p.1 p.2 =
      ∑ j : Fin 3, gradX h j p.1 p.2 * (p.2 j * φ p.1 p.2) := fun p => by
    simp only [freeTransport, Fin.sum_univ_three]; ring
  have e2 : ∀ p : Vec3 × Vec3, h p.1 p.2 * freeTransport φ p.1 p.2 =
      ∑ j : Fin 3, h p.1 p.2 * (p.2 j * gradX φ j p.1 p.2) := fun p => by
    simp only [freeTransport, Fin.sum_univ_three]; ring
  simp only [e1, e2]
  rw [integral_finsetSum _ fun j _ => i1 j, integral_finsetSum _ fun j _ => i2 j, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [key j, neg_neg]

/-- The equation at a fixed time, tested with `φ`. -/
theorem integral_equation {κ : ℝ} (hκ : κ ≠ 0) {k a R : Vec3 → Vec3 → ℝ} (hh : IsC1X h)
    (hk : Continuous (Function.uncurry k)) (hR : Continuous (Function.uncurry R)) (hφ : IsTestFunction φ)
    (he : ∀ x v, k x v = -(κ⁻¹ * freeTransport h x v) - (κ ^ 2)⁻¹ * a x v - R x v) :
    ∫ p : Vec3 × Vec3, k p.1 p.2 * φ p.1 p.2 ∂phaseVol =
      κ⁻¹ * (∫ p : Vec3 × Vec3, h p.1 p.2 * freeTransport φ p.1 p.2 ∂phaseVol) -
        (κ ^ 2)⁻¹ * (∫ p : Vec3 × Vec3, a p.1 p.2 * φ p.1 p.2 ∂phaseVol) -
        ∫ p : Vec3 × Vec3, R p.1 p.2 * φ p.1 p.2 ∂phaseVol := by
  have hT := continuous_freeTransport_of_c1 hh
  have hφc := hφ.1.continuous
  have ha : Continuous (Function.uncurry a) := by
    have h1 : Function.uncurry a = fun p : Vec3 × Vec3 => -κ ^ 2 * (Function.uncurry k p +
        κ⁻¹ * Function.uncurry (freeTransport h) p + Function.uncurry R p) := funext fun p => by
      simp only [Function.uncurry, he]
      field_simp
      ring
    rw [h1]
    exact continuous_const.mul ((hk.add (continuous_const.mul hT)).add hR)
  have iT := integrable_mul_compact hT hφc hφ.2
  have iR := integrable_mul_compact hR hφc hφ.2
  have ia := integrable_mul_compact ha hφc hφ.2
  have e : ∀ p : Vec3 × Vec3, k p.1 p.2 * φ p.1 p.2 = -κ⁻¹ * (freeTransport h p.1 p.2 * φ p.1 p.2) -
      (κ ^ 2)⁻¹ * (a p.1 p.2 * φ p.1 p.2) - R p.1 p.2 * φ p.1 p.2 := fun p => by rw [he]; ring
  have i1 : Integrable (fun p : Vec3 × Vec3 => -κ⁻¹ * (freeTransport h p.1 p.2 * φ p.1 p.2) -
      (κ ^ 2)⁻¹ * (a p.1 p.2 * φ p.1 p.2)) phaseVol := (iT.const_mul _).sub (ia.const_mul _)
  simp only [e]
  rw [integral_sub i1 iR, integral_sub (iT.const_mul _) (ia.const_mul _), integral_const_mul, integral_const_mul,
    integral_freeTransport hh hφ]
  ring

end Space

end HardSphereFluctuations.Proofs.Fluctuation.ResidualAux
