-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.RestFluid
public import HardSphereFluctuations.Proofs.BulkVelocityHeatIntegral
public import HardSphereFluctuations.Proofs.BulkField.Features.Analysis
import HardSphereFluctuations.Proofs.BulkHeatAndPath
import HardSphereFluctuations.Proofs.BulkSpatialFourier
import HardSphereFluctuations.Proofs.BulkSpectra

@[expose] public section

/-!
# The bulk fields as elements of one Gaussian Hilbert space

`GL2` is `L²` of the product of countably many standard Gaussians. The stationary velocity
`velG`, the independent equilibrium temperature `eqTempG` and the response (7.3) to a temperature gradient
`G` are elements of `GL2`, so covariances are inner products. The response is written with the velocity
shifted back by `t₀`, as in the proof of Theorem 7.1.
-/

namespace HardSphereFluctuations.Proofs.BulkField

open scoped BigOperators NNReal
open MeasureTheory ProbabilityTheory Filter Topology Set
open HardSphereFluctuations.Proofs.BulkVelHeat
open FeatureAux

/-- The real Hilbert space that carries all the fields. -/
noncomputable abbrev GL2 := Lp ℝ 2 gaussSeqLaw

/-- The closed subspace of jointly Gaussian elements. -/
noncomputable def gaussSpace : Submodule ℝ GL2 := LinearMap.range (iso8 : BulkVelL2 →ₗ[ℝ] GL2)

/-- Stationary solenoidal velocity tested with `w` at time `s`. -/
noncomputable def velG (ν : ℝ) (w : Vec3 → Vec3) (s : ℝ) : GL2 :=
  open Classical in
  if h : 0 < ν ∧ AdmissibleVecProbe w then iso8 (velFeature8 ν h.1 w h.2 s) else 0

/-- Stationary equilibrium temperature tested with `φ` at time `s`. -/
noncomputable def eqTempG (D : ℝ) (φ : Vec3 → ℝ) (s : ℝ) : GL2 :=
  open Classical in
  if h : 0 < D ∧ AdmissibleScalarProbe φ then
    iso8 (tempEqFeature8 D h.1 φ h.2.1 h.2.2.1 1 one_pos s) else 0

/-- The vector probe `x ↦ (e^{a Δ} φ)(x) G(x)`. -/
noncomputable def gradProbe (G : Vec3 → Vec3) (a : ℝ) (φ : Vec3 → ℝ) : Vec3 → Vec3 :=
  fun x i => heatEvol a φ x * G x i

/-- The response (7.3) at time `t₀ + t` to the gradient `G`, with the velocity shifted back by `t₀`:
`-∫_0^{t₀+t} U_{t-r}(G(t₀ + t - r) e^{D r Δ} φ) dr`. -/
noncomputable def driftG (D ν : ℝ) (G : ℝ → Vec3 → Vec3) (φ : Vec3 → ℝ) (t₀ t : ℝ) : GL2 :=
  -∫ r in Ioo (0 : ℝ) (t₀ + t), velG ν (gradProbe (G (t₀ + t - r)) (D * r) φ) (t - r)

/-- The stationary response to the constant gradient `g`, integrated over all ages. -/
noncomputable def driftInfG (D ν : ℝ) (g : Vec3) (φ : Vec3 → ℝ) (t : ℝ) : GL2 :=
  -∫ r in Ioi (0 : ℝ), velG ν (gradProbe (fun _ => g) (D * r) φ) (t - r)

/-- The tested field `U_t(w) + Θ_t(φ)` for the gradient `G`, observed from time `t₀` on. -/
noncomputable def fluidG (D ν : ℝ) (G : ℝ → Vec3 → Vec3) (t₀ : ℝ) (p : ℝ × FluidTest) : GL2 :=
  velG ν p.2.w p.1 + eqTempG D p.2.φ p.1 + driftG D ν G p.2.φ t₀ p.1

/-- The tested stationary field for the constant gradient `g`. -/
noncomputable def statG (D ν : ℝ) (g : Vec3) (p : ℝ × FluidTest) : GL2 :=
  velG ν p.2.w p.1 + eqTempG D p.2.φ p.1 + driftInfG D ν g p.2.φ p.1

/-- Continuous gradient fields on `[0, ∞) × ℝ³` bounded by `M` in each component. -/
structure IsGradField (M : ℝ) (G : ℝ → Vec3 → Vec3) : Prop where
  cont : ContinuousOn (fun p : ℝ × Vec3 => G p.1 p.2) (Ici (0 : ℝ) ×ˢ univ)
  bound : ∀ s : ℝ, 0 ≤ s → ∀ (x : Vec3) (i : Fin 3), |G s x i| ≤ M

/-- The gradient `∇θ(s, x) = (e^{D s Δ / R²} ∇b)(x / R)` of the background temperature. -/
noncomputable def restGrad (D : ℝ) (b : Vec3 → ℝ) (R s : ℝ) (x : Vec3) : Vec3 :=
  heatEvolvedGradAt D (s / R ^ 2) (gradScalar3D b) (smul3 R⁻¹ x)

/-! ### Basic facts -/

namespace FeatureAux

lemma velG_of_pos {ν : ℝ} (hν : 0 < ν) {w : Vec3 → Vec3} (hw : AdmissibleVecProbe w) (s : ℝ) :
    velG ν w s = iso8 (velFeature8 ν hν w hw s) := by
  unfold velG
  exact dite_eq_left ⟨hν, hw⟩

lemma velG_eq_zero {ν : ℝ} {w : Vec3 → Vec3} (h : ¬(0 < ν ∧ AdmissibleVecProbe w)) (s : ℝ) :
    velG ν w s = 0 := by
  unfold velG
  exact dite_eq_right h

lemma eqTempG_of_pos {D : ℝ} (hD : 0 < D) {φ : Vec3 → ℝ} (hφ : AdmissibleScalarProbe φ) (s : ℝ) :
    eqTempG D φ s = iso8 (tempEqFeature8 D hD φ hφ.1 hφ.2.1 1 one_pos s) := by
  unfold eqTempG
  exact dite_eq_left ⟨hD, hφ⟩

lemma eqTempG_eq_zero {D : ℝ} {φ : Vec3 → ℝ} (h : ¬(0 < D ∧ AdmissibleScalarProbe φ)) (s : ℝ) :
    eqTempG D φ s = 0 := by
  unfold eqTempG
  exact dite_eq_right h

lemma iso8_mem (v : BulkVelL2) : iso8 v ∈ gaussSpace := ⟨v, rfl⟩

end FeatureAux

lemma velG_mem (ν : ℝ) (w : Vec3 → Vec3) (s : ℝ) : velG ν w s ∈ gaussSpace := by
  by_cases h : 0 < ν ∧ AdmissibleVecProbe w
  · rw [velG_of_pos h.1 h.2]
    exact iso8_mem _
  · rw [velG_eq_zero h]
    exact gaussSpace.zero_mem

lemma eqTempG_mem (D : ℝ) (φ : Vec3 → ℝ) (s : ℝ) : eqTempG D φ s ∈ gaussSpace := by
  by_cases h : 0 < D ∧ AdmissibleScalarProbe φ
  · rw [eqTempG_of_pos h.1 h.2]
    exact iso8_mem _
  · rw [eqTempG_eq_zero h]
    exact gaussSpace.zero_mem

/-- The Gaussian subspace is closed: `iso8` is bounded below. -/
lemma gaussSpace_isClosed : IsClosed (gaussSpace : Set GL2) := by
  have hanti : AntilipschitzWith 1 (iso8 : BulkVelL2 → GL2) := by
    refine AddMonoidHomClass.antilipschitz_of_bound iso8 fun v => ?_
    rw [NNReal.coe_one, one_mul]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun r => ?_
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [iso8_norm_sq v]
    exact Finset.single_le_sum (f := fun i : Fin 8 => ‖v i‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ r)
  have hEq : (gaussSpace : Set GL2) = Set.range (iso8 : BulkVelL2 → GL2) := by
    ext z
    exact Iff.rfl
  rw [hEq]
  exact hanti.isClosed_range iso8.uniformContinuous

lemma driftG_mem (D ν : ℝ) (G : ℝ → Vec3 → Vec3) (φ : Vec3 → ℝ) (t₀ t : ℝ) :
    driftG D ν G φ t₀ t ∈ gaussSpace := by
  unfold driftG
  exact gaussSpace.neg_mem (integral_mem_of_isClosed gaussSpace_isClosed fun r => velG_mem _ _ _)

lemma driftInfG_mem (D ν : ℝ) (g : Vec3) (φ : Vec3 → ℝ) (t : ℝ) :
    driftInfG D ν g φ t ∈ gaussSpace := by
  unfold driftInfG
  exact gaussSpace.neg_mem (integral_mem_of_isClosed gaussSpace_isClosed fun r => velG_mem _ _ _)

lemma fluidG_mem (D ν : ℝ) (G : ℝ → Vec3 → Vec3) (t₀ : ℝ) (p : ℝ × FluidTest) :
    fluidG D ν G t₀ p ∈ gaussSpace := by
  exact gaussSpace.add_mem (gaussSpace.add_mem (velG_mem _ _ _) (eqTempG_mem _ _ _))
    (driftG_mem _ _ _ _ _ _)

lemma statG_mem (D ν : ℝ) (g : Vec3) (p : ℝ × FluidTest) : statG D ν g p ∈ gaussSpace := by
  exact gaussSpace.add_mem (gaussSpace.add_mem (velG_mem _ _ _) (eqTempG_mem _ _ _))
    (driftInfG_mem _ _ _ _ _)

lemma velG_inner {ν : ℝ} (hν : 0 < ν) {w₁ w₂ : Vec3 → Vec3} (hw₁ : AdmissibleVecProbe w₁)
    (hw₂ : AdmissibleVecProbe w₂) (t s : ℝ) :
    inner ℝ (velG ν w₁ t) (velG ν w₂ s) = solenoidalVelCrossCov ν w₁ w₂ t s := by
  rw [velG_of_pos hν hw₁, velG_of_pos hν hw₂, iso8_inner]
  exact velFeature8_inner hν w₁ w₂ hw₁ hw₂ t s

lemma eqTempG_inner {D : ℝ} (hD : 0 < D) {φ ψ : Vec3 → ℝ} (hφ : AdmissibleScalarProbe φ)
    (hψ : AdmissibleScalarProbe ψ) (t s : ℝ) :
    inner ℝ (eqTempG D φ t) (eqTempG D ψ s) = eqCrossCovFourier D (testPairHat φ ψ) t s := by
  rw [eqTempG_of_pos hD hφ, eqTempG_of_pos hD hψ, iso8_inner,
    tempEqFeature8_inner hD φ ψ hφ.1 hψ.1 hφ.2.1 hψ.2.1 one_pos t s, Real.one_rpow, one_mul, one_mul,
    one_mul]
  rfl

lemma eqTempG_inner_velG (D ν : ℝ) (φ : Vec3 → ℝ) (w : Vec3 → Vec3) (t s : ℝ) :
    inner ℝ (eqTempG D φ t) (velG ν w s) = 0 := by
  by_cases h : 0 < D ∧ AdmissibleScalarProbe φ
  · by_cases h' : 0 < ν ∧ AdmissibleVecProbe w
    · rw [eqTempG_of_pos h.1 h.2, velG_of_pos h'.1 h'.2, iso8_inner]
      exact tempEqFeature8_orthog_velPhys h.1 h'.1 φ h.2.1 h.2.2.1 w h'.2 one_pos one_pos t s
    · rw [velG_eq_zero h', inner_zero_right]
  · rw [eqTempG_eq_zero h, inner_zero_left]

lemma eqTempG_inner_driftG (D ν : ℝ) (φ ψ : Vec3 → ℝ) (G : ℝ → Vec3 → Vec3) (t t₀ s : ℝ) :
    inner ℝ (eqTempG D φ t) (driftG D ν G ψ t₀ s) = 0 := by
  unfold driftG
  rw [inner_neg_right, inner_integral_eq_zero fun r => eqTempG_inner_velG _ _ _ _ _ _, neg_zero]

lemma eqTempG_inner_driftInfG (D ν : ℝ) (φ ψ : Vec3 → ℝ) (g : Vec3) (t s : ℝ) :
    inner ℝ (eqTempG D φ t) (driftInfG D ν g ψ s) = 0 := by
  unfold driftInfG
  rw [inner_neg_right, inner_integral_eq_zero fun r => eqTempG_inner_velG _ _ _ _ _ _, neg_zero]

/-- Schwartz tests are admissible. -/
lemma FluidTest_w_admissible (f : FluidTest) : AdmissibleVecProbe f.w := by
  intro i
  have h := schwartz_scalar_admissible (f.vel i)
  exact ⟨h.1, h.2.1⟩

lemma schwartz_admissible (φ : SchwartzMap Vec3 ℝ) : AdmissibleScalarProbe (fun x => φ x) := by
  exact schwartz_scalar_admissible φ

namespace FeatureAux

/-- An `L¹ ∩ L²` vector field is admissible. -/
lemma admissible_of_L1_L2 {w : Vec3 → Vec3} (hw : ∀ i : Fin 3, Integrable (fun x => w x i))
    (hw2 : ∀ i : Fin 3, MemLp (fun x => w x i) 2) : AdmissibleVecProbe w :=
  fun i => ⟨hw i, ft_sq_integrable (hw i) (hw2 i)⟩

lemma gradProbe_integrable {M : ℝ} {G : Vec3 → Vec3} (hG : Continuous G)
    (hM : ∀ (x : Vec3) (i : Fin 3), |G x i| ≤ M) (a : ℝ) (φ : SchwartzMap Vec3 ℝ) (i : Fin 3) :
    Integrable (fun x => gradProbe G a (fun x => φ x) x i) :=
  (heatEvol_integrable a φ.integrable).mul_bdd (c := M)
    ((continuous_apply i).comp hG).aestronglyMeasurable (ae_of_all _ fun x => hM x i)

lemma gradProbe_memLp {M : ℝ} {G : Vec3 → Vec3} (hG : Continuous G)
    (hM : ∀ (x : Vec3) (i : Fin 3), |G x i| ≤ M) (a : ℝ) (φ : SchwartzMap Vec3 ℝ) (i : Fin 3) :
    MemLp (fun x => gradProbe G a (fun x => φ x) x i) 2 := by
  refine (heatEvol_memLp a φ.integrable (φ.memLp 2)).of_le_mul (c := M)
    (gradProbe_integrable hG hM a φ i).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  unfold gradProbe
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hM x i) (norm_nonneg _)

lemma FluidTest_φ_admissible (f : FluidTest) : AdmissibleScalarProbe f.φ :=
  schwartz_admissible f.temp

end FeatureAux

/-- The probes in the response are admissible. -/
lemma gradProbe_admissible {M : ℝ} {G : Vec3 → Vec3} (hG : Continuous G)
    (hM : ∀ (x : Vec3) (i : Fin 3), |G x i| ≤ M) (a : ℝ) (φ : SchwartzMap Vec3 ℝ) :
    AdmissibleVecProbe (gradProbe G a (fun x => φ x)) := by
  exact admissible_of_L1_L2 (gradProbe_integrable hG hM a φ) (gradProbe_memLp hG hM a φ)

namespace FeatureAux

lemma transverseProjC_sub (k : Vec3) (v w : Fin 3 → ℂ) (i : Fin 3) :
    transverseProjC k (fun j => v j - w j) i = transverseProjC k v i - transverseProjC k w i := by
  unfold transverseProjC
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

lemma vecFt_sub {w₁ w₂ : Vec3 → Vec3} (hw₁ : AdmissibleVecProbe w₁) (hw₂ : AdmissibleVecProbe w₂)
    (k : Vec3) : vecFourierTransform3D (fun x i => w₁ x i - w₂ x i) k =
      fun j => vecFourierTransform3D w₁ k j - vecFourierTransform3D w₂ k j :=
  funext fun j => ft_sub (hw₁ j).1 (hw₂ j).1 k

lemma admissible_sub {w₁ w₂ : Vec3 → Vec3} (hw₁ : AdmissibleVecProbe w₁)
    (hw₂ : AdmissibleVecProbe w₂) : AdmissibleVecProbe (fun x i => w₁ x i - w₂ x i) := by
  intro i
  refine ⟨(hw₁ i).1.sub (hw₂ i).1, ?_⟩
  refine (((hw₁ i).2.const_mul 2).add ((hw₂ i).2.const_mul 2)).mono'
    (((ft_continuous ((hw₁ i).1.sub (hw₂ i).1)).norm.pow 2).aestronglyMeasurable)
    (ae_of_all _ fun k => ?_)
  have h1 : fourierTransform3D (fun x => w₁ x i - w₂ x i) k =
      fourierTransform3D (fun x => w₁ x i) k - fourierTransform3D (fun x => w₂ x i) k :=
    ft_sub (hw₁ i).1 (hw₂ i).1 k
  rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply, h1]
  have h2 := norm_sub_le (fourierTransform3D (fun x => w₁ x i) k) (fourierTransform3D (fun x => w₂ x i) k)
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  nlinarith [sq_nonneg (‖fourierTransform3D (fun x => w₁ x i) k‖ - ‖fourierTransform3D (fun x => w₂ x i) k‖)]

lemma velReFn_sub (ν : ℝ) {w₁ w₂ : Vec3 → Vec3} (hw₁ : AdmissibleVecProbe w₁)
    (hw₂ : AdmissibleVecProbe w₂) (A s : ℝ) (i : Fin 3) :
    velReFn ν (fun x i => w₁ x i - w₂ x i) A s i = velReFn ν w₁ A s i - velReFn ν w₂ A s i := by
  funext p
  rw [Pi.sub_apply]
  unfold velReFn
  split_ifs
  · simp
  · rw [vecFt_sub hw₁ hw₂, transverseProjC_sub, Complex.sub_re]
    ring

lemma velImFn_sub (ν : ℝ) {w₁ w₂ : Vec3 → Vec3} (hw₁ : AdmissibleVecProbe w₁)
    (hw₂ : AdmissibleVecProbe w₂) (A s : ℝ) (i : Fin 3) :
    velImFn ν (fun x i => w₁ x i - w₂ x i) A s i = velImFn ν w₁ A s i - velImFn ν w₂ A s i := by
  funext p
  rw [Pi.sub_apply]
  unfold velImFn
  split_ifs
  · simp
  · rw [vecFt_sub hw₁ hw₂, transverseProjC_sub, Complex.sub_im]
    ring

lemma toLp_eq_sub {f g h : Vec3 × ℝ → ℝ} (hf : MemLp f 2 (volume.prod volume))
    (hg : MemLp g 2 (volume.prod volume)) (hh : MemLp h 2 (volume.prod volume)) (e : f = g - h) :
    hf.toLp f = hg.toLp g - hh.toLp h := by
  subst e
  exact MemLp.toLp_sub hg hh

lemma velFeature8_sub {ν : ℝ} (hν : 0 < ν) {w₁ w₂ : Vec3 → Vec3} (hw₁ : AdmissibleVecProbe w₁)
    (hw₂ : AdmissibleVecProbe w₂) (s : ℝ) :
    velFeature8 ν hν (fun x i => w₁ x i - w₂ x i) (admissible_sub hw₁ hw₂) s =
      velFeature8 ν hν w₁ hw₁ s - velFeature8 ν hν w₂ hw₂ s := by
  funext r
  rw [Pi.sub_apply]
  fin_cases r
  · exact toLp_eq_sub (velReFn_memLp hν _ (admissible_sub hw₁ hw₂) one_pos s 0)
      (velReFn_memLp hν _ hw₁ one_pos s 0) (velReFn_memLp hν _ hw₂ one_pos s 0)
      (velReFn_sub ν hw₁ hw₂ 1 s 0)
  · exact toLp_eq_sub (velReFn_memLp hν _ (admissible_sub hw₁ hw₂) one_pos s 1)
      (velReFn_memLp hν _ hw₁ one_pos s 1) (velReFn_memLp hν _ hw₂ one_pos s 1)
      (velReFn_sub ν hw₁ hw₂ 1 s 1)
  · exact toLp_eq_sub (velReFn_memLp hν _ (admissible_sub hw₁ hw₂) one_pos s 2)
      (velReFn_memLp hν _ hw₁ one_pos s 2) (velReFn_memLp hν _ hw₂ one_pos s 2)
      (velReFn_sub ν hw₁ hw₂ 1 s 2)
  · exact toLp_eq_sub (velImFn_memLp hν _ (admissible_sub hw₁ hw₂) one_pos s 0)
      (velImFn_memLp hν _ hw₁ one_pos s 0) (velImFn_memLp hν _ hw₂ one_pos s 0)
      (velImFn_sub ν hw₁ hw₂ 1 s 0)
  · exact toLp_eq_sub (velImFn_memLp hν _ (admissible_sub hw₁ hw₂) one_pos s 1)
      (velImFn_memLp hν _ hw₁ one_pos s 1) (velImFn_memLp hν _ hw₂ one_pos s 1)
      (velImFn_sub ν hw₁ hw₂ 1 s 1)
  · exact toLp_eq_sub (velImFn_memLp hν _ (admissible_sub hw₁ hw₂) one_pos s 2)
      (velImFn_memLp hν _ hw₁ one_pos s 2) (velImFn_memLp hν _ hw₂ one_pos s 2)
      (velImFn_sub ν hw₁ hw₂ 1 s 2)
  · exact (sub_zero (0 : BulkL2)).symm
  · exact (sub_zero (0 : BulkL2)).symm

end FeatureAux

/-- `velG` is linear on admissible probes. -/
lemma velG_sub (ν : ℝ) {w₁ w₂ : Vec3 → Vec3} (hw₁ : AdmissibleVecProbe w₁)
    (hw₂ : AdmissibleVecProbe w₂) (s : ℝ) :
    velG ν (fun x i => w₁ x i - w₂ x i) s = velG ν w₁ s - velG ν w₂ s := by
  by_cases hν : 0 < ν
  · rw [velG_of_pos hν hw₁, velG_of_pos hν hw₂, velG_of_pos hν (admissible_sub hw₁ hw₂), ← map_sub,
      velFeature8_sub hν hw₁ hw₂]
  · rw [velG_eq_zero (fun h => hν h.1), velG_eq_zero (fun h => hν h.1), velG_eq_zero (fun h => hν h.1),
      sub_zero]

namespace FeatureAux

/-- The spatial density of the velocity covariance is bounded by the transforms. -/
lemma velDensity_abs_le (w : Vec3 → Vec3) (k : Vec3) :
    |(∑ i : Fin 3, transverseProjC k (vecFourierTransform3D w k) i *
      starRingEnd ℂ (transverseProjC k (vecFourierTransform3D w k) i)).re| ≤
      ∑ i : Fin 3, ‖fourierTransform3D (fun x => w x i) k‖ ^ 2 := by
  have h1 : (∑ i : Fin 3, transverseProjC k (vecFourierTransform3D w k) i *
      starRingEnd ℂ (transverseProjC k (vecFourierTransform3D w k) i)).re =
      ∑ i : Fin 3, ‖transverseProjC k (vecFourierTransform3D w k) i‖ ^ 2 := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [h1, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact transverseProjC_norm_sq_le k _

lemma velDensity_measurable {w : Vec3 → Vec3} (hw : AdmissibleVecProbe w) :
    Measurable (fun k : Vec3 => (∑ i : Fin 3, transverseProjC k (vecFourierTransform3D w k) i *
      starRingEnd ℂ (transverseProjC k (vecFourierTransform3D w k) i)).re) := by
  have hv : ∀ j : Fin 3, Measurable (fun k : Vec3 => vecFourierTransform3D w k j) := fun j =>
    (ft_continuous (hw j).1).measurable
  have hk : ∀ j : Fin 3, Measurable (fun k : Vec3 => ((k j : ℝ) : ℂ)) := fun j =>
    Complex.measurable_ofReal.comp (measurable_pi_apply j)
  have hn : Measurable (fun k : Vec3 => ((normSq3 k : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp normSq3_continuous_bf.measurable
  have hP : ∀ i : Fin 3, Measurable (fun k : Vec3 => transverseProjC k (vecFourierTransform3D w k) i) := by
    intro i
    unfold transverseProjC
    exact (hv i).sub (((Finset.measurable_sum _ fun j _ => (hk j).mul (hv j)).div hn).mul (hk i))
  exact Complex.measurable_re.comp (Finset.measurable_sum _ fun i _ =>
    (hP i).mul (Complex.continuous_conj.measurable.comp (hP i)))

lemma velDensity_bound_integrable {w : Vec3 → Vec3} (hw : AdmissibleVecProbe w) :
    Integrable (fun k : Vec3 => ∑ i : Fin 3, ‖fourierTransform3D (fun x => w x i) k‖ ^ 2) :=
  integrable_finsetSum _ fun i _ => (hw i).2

lemma heatFactor_le_one {ν : ℝ} (hν : 0 < ν) (k : Vec3) (t s : ℝ) :
    Real.exp (-(ν * normSq3 k * |t - s|)) ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (mul_nonneg (mul_nonneg hν.le (normSq3_nonneg_bf k)) (abs_nonneg _)))

lemma velIntegrand_norm_le {ν : ℝ} (hν : 0 < ν) (w : Vec3 → Vec3) (t s : ℝ) (k : Vec3) :
    ‖(∑ i : Fin 3, transverseProjC k (vecFourierTransform3D w k) i *
      starRingEnd ℂ (transverseProjC k (vecFourierTransform3D w k) i)).re *
        Real.exp (-(ν * normSq3 k * |t - s|))‖ ≤
      ∑ i : Fin 3, ‖fourierTransform3D (fun x => w x i) k‖ ^ 2 := by
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc _ ≤ (∑ i : Fin 3, ‖fourierTransform3D (fun x => w x i) k‖ ^ 2) * 1 :=
        mul_le_mul (velDensity_abs_le w k) (heatFactor_le_one hν k t s) (Real.exp_pos _).le
          (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ = _ := mul_one _

end FeatureAux

/-- `‖U_s(w)‖_{L²(Ω)} ≤ ‖w‖₂`. -/
lemma velG_norm_sq_le (ν : ℝ) {w : Vec3 → Vec3} (hw : ∀ i : Fin 3, Integrable (fun x => w x i))
    (hw2 : ∀ i : Fin 3, MemLp (fun x => w x i) 2) (s : ℝ) :
    ‖velG ν w s‖ ^ 2 ≤ ∫ x : Vec3, ∑ i : Fin 3, (w x i) ^ 2 := by
  by_cases hν : 0 < ν
  · have hadm := admissible_of_L1_L2 hw hw2
    rw [← real_inner_self_eq_norm_sq, velG_inner hν hadm hadm]
    unfold solenoidalVelCrossCov integral3D
    have h1 : (∫ k : Vec3, (∑ i : Fin 3, transverseProjC k (vecFourierTransform3D w k) i *
        starRingEnd ℂ (transverseProjC k (vecFourierTransform3D w k) i)).re *
          Real.exp (-(ν * normSq3 k * |s - s|))) ≤
        ∫ k : Vec3, ∑ i : Fin 3, ‖fourierTransform3D (fun x => w x i) k‖ ^ 2 :=
      (le_abs_self _).trans ((norm_integral_le_of_norm_le (velDensity_bound_integrable hadm)
        (ae_of_all _ fun k => velIntegrand_norm_le hν w s s k)))
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq ?_)
    rw [integral_finsetSum _ fun i _ => (hadm i).2, integral_finsetSum _ fun i _ => (hw2 i).integrable_sq,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => ft_plancherel (hw i) (hw2 i)
  · rw [velG_eq_zero (fun h => hν h.1), norm_zero, zero_pow two_ne_zero]
    exact integral_nonneg fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The integrand of the response is bounded by the heat norm of the test. -/
lemma velG_gradProbe_norm_le (ν : ℝ) {M : ℝ} (hM0 : 0 ≤ M) {G : Vec3 → Vec3} (hG : Continuous G)
    (hM : ∀ (x : Vec3) (i : Fin 3), |G x i| ≤ M) (a : ℝ) (φ : SchwartzMap Vec3 ℝ) (s : ℝ) :
    ‖velG ν (gradProbe G a (fun x => φ x)) s‖ ≤
      2 * M * Real.sqrt (∫ x : Vec3, (heatEvol a (fun x => φ x) x) ^ 2) := by
  have hH := heatEvol_sq a φ.integrable (φ.memLp 2)
  have h1 := velG_norm_sq_le ν (gradProbe_integrable hG hM a φ) (gradProbe_memLp hG hM a φ) s
  have h2 : (∫ x : Vec3, ∑ i : Fin 3, (gradProbe G a (fun x => φ x) x i) ^ 2) ≤
      ∫ x : Vec3, (2 * M) ^ 2 * (heatEvol a (fun x => φ x) x) ^ 2 := by
    refine integral_mono (integrable_finsetSum _ fun i _ => (gradProbe_memLp hG hM a φ i).integrable_sq)
      (hH.1.const_mul _) fun x => ?_
    have h3 : ∀ i : Fin 3, (gradProbe G a (fun x => φ x) x i) ^ 2 ≤
        M ^ 2 * (heatEvol a (fun x => φ x) x) ^ 2 := by
      intro i
      unfold gradProbe
      rw [mul_pow, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hM x i) 2
    dsimp only
    rw [Fin.sum_univ_three]
    nlinarith [h3 0, h3 1, h3 2, mul_nonneg (sq_nonneg M) (sq_nonneg (heatEvol a (fun x => φ x) x))]
  rw [integral_const_mul] at h2
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  exact h1.trans h2

/-- Heat evolution contracts `L²`. -/
lemma heatEvol_norm_le (a : ℝ) (φ : SchwartzMap Vec3 ℝ) :
    Integrable (fun x : Vec3 => (heatEvol a (fun x => φ x) x) ^ 2) ∧
    ∫ x : Vec3, (heatEvol a (fun x => φ x) x) ^ 2 ≤ ∫ x : Vec3, (φ x) ^ 2 := by
  exact heatEvol_sq a φ.integrable (φ.memLp 2)

/-- Decay on tests of integral zero. -/
lemma heatEvol_meanZero_decay {D : ℝ} (hD : 0 < D) (φ : SchwartzMap Vec3 ℝ)
    (hφ : ∫ x : Vec3, φ x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 ≤ r →
      Real.sqrt (∫ x : Vec3, (heatEvol (D * r) (fun x => φ x) x) ^ 2) ≤ C * (1 + r) ^ (-((5 : ℝ) / 4)) := by
  obtain ⟨C, hC, h⟩ := spatial_mean_zero_heat_decay_L2_proof hD (fun x => φ x) φ.integrable hφ
    (schwartz_first_moment φ) (ft_sq_integrable φ.integrable (φ.memLp 2))
  refine ⟨C + Real.sqrt (∫ x : Vec3, (φ x) ^ 2), by positivity, fun r hr => ?_⟩
  rcases hr.eq_or_lt with rfl | hr
  · rw [heatEvol_of_nonpos (by simp), add_zero, Real.one_rpow, mul_one]
    exact le_add_of_nonneg_left hC
  · rw [heatEvol_of_pos (mul_pos hD hr)]
    refine (h r hr).2.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact le_add_of_nonneg_right (Real.sqrt_nonneg _)

namespace FeatureAux

/-- `s ↦ U_s(w)` is continuous in `L²(Ω)`. -/
lemma velG_continuous (ν : ℝ) (w : Vec3 → Vec3) : Continuous (velG ν w) := by
  by_cases h : 0 < ν ∧ AdmissibleVecProbe w
  · obtain ⟨hν, hw⟩ := h
    rw [continuous_iff_continuousAt]
    intro s₀
    have hcov : Tendsto (fun s => solenoidalVelCrossCov ν w w s s₀) (𝓝 s₀)
        (𝓝 (solenoidalVelCrossCov ν w w s₀ s₀)) := by
      unfold solenoidalVelCrossCov integral3D
      refine Tendsto.const_mul _ ?_
      refine tendsto_integral_filter_of_dominated_convergence
        (bound := fun k => ∑ i : Fin 3, ‖fourierTransform3D (fun x => w x i) k‖ ^ 2) ?_ ?_
        (velDensity_bound_integrable hw) ?_
      · exact Eventually.of_forall fun s => ((velDensity_measurable hw).mul
          (Real.continuous_exp.comp ((normSq3_continuous_bf.const_mul ν).mul
            continuous_const).neg).measurable).aestronglyMeasurable
      · exact Eventually.of_forall fun s => ae_of_all _ fun k => velIntegrand_norm_le hν w s s₀ k
      · refine ae_of_all _ fun k => ?_
        have hc : Continuous (fun s : ℝ => (∑ i : Fin 3, transverseProjC k (vecFourierTransform3D w k) i *
            starRingEnd ℂ (transverseProjC k (vecFourierTransform3D w k) i)).re *
              Real.exp (-(ν * normSq3 k * |s - s₀|))) := by fun_prop
        exact hc.tendsto s₀
    have hself : ∀ s, solenoidalVelCrossCov ν w w s s = solenoidalVelCrossCov ν w w s₀ s₀ := fun s => by
      unfold solenoidalVelCrossCov
      simp only [sub_self]
    have hsq : ∀ s, ‖velG ν w s - velG ν w s₀‖ ^ 2 =
        2 * (solenoidalVelCrossCov ν w w s₀ s₀ - solenoidalVelCrossCov ν w w s s₀) := fun s => by
      rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        velG_inner hν hw hw, velG_inner hν hw hw, velG_inner hν hw hw, hself s]
      ring
    have h0 : Tendsto (fun s => ‖velG ν w s - velG ν w s₀‖ ^ 2) (𝓝 s₀) (𝓝 0) := by
      simp_rw [hsq]
      simpa using (hcov.const_sub (solenoidalVelCrossCov ν w w s₀ s₀)).const_mul 2
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    have h1 := (Real.continuous_sqrt.tendsto 0).comp h0
    rw [Real.sqrt_zero] at h1
    exact h1.congr fun s => Real.sqrt_sq (norm_nonneg _)
  · have h0 : velG ν w = fun _ => 0 := funext fun s => velG_eq_zero h s
    rw [h0]
    exact continuous_const

lemma gradField_continuous {M : ℝ} {G : ℝ → Vec3 → Vec3} (hG : IsGradField M G) {s : ℝ}
    (hs : 0 ≤ s) : Continuous (G s) := by
  have h : ContinuousOn (fun x : Vec3 => G s x) univ :=
    hG.cont.comp (f := fun x : Vec3 => (s, x)) (by fun_prop) fun x _ => ⟨hs, mem_univ x⟩
  exact continuousOn_univ.mp h

/-- The probes in the response depend continuously on the age in `L²`. -/
lemma gradProbe_L2_tendsto {D M : ℝ} {G : ℝ → Vec3 → Vec3} (hG : IsGradField M G)
    (φ : SchwartzMap Vec3 ℝ) (τ : ℝ) {r₀ : ℝ} (hr₀ : r₀ ∈ Icc 0 τ) :
    Tendsto (fun r => ∫ x : Vec3, ∑ i : Fin 3, (gradProbe (G (τ - r)) (D * r) (fun x => φ x) x i -
      gradProbe (G (τ - r₀)) (D * r₀) (fun x => φ x) x i) ^ 2) (𝓝[Icc 0 τ] r₀) (𝓝 0) := by
  have h0 : 0 ≤ τ - r₀ := sub_nonneg.mpr hr₀.2
  have hφ1 : Integrable (fun x => φ x) := φ.integrable
  have hφ2 : MemLp (fun x => φ x) 2 := φ.memLp 2
  have hH := heatEvol_sq (D * r₀) hφ1 hφ2
  have hA : Tendsto (fun r => 6 * M ^ 2 * ∫ x : Vec3, (heatEvol (D * r) (fun x => φ x) x -
      heatEvol (D * r₀) (fun x => φ x) x) ^ 2) (𝓝[Icc 0 τ] r₀) (𝓝 0) := by
    have h1 : Tendsto (fun r => D * r) (𝓝[Icc 0 τ] r₀) (𝓝 (D * r₀)) :=
      ((continuous_const.mul continuous_id).tendsto r₀).mono_left nhdsWithin_le_nhds
    simpa using ((heatEvol_L2_tendsto hφ1 hφ2 (D * r₀)).comp h1).const_mul (6 * M ^ 2)
  have hBm : ∀ r ∈ Icc 0 τ, AEStronglyMeasurable (fun x : Vec3 => ∑ i : Fin 3,
      2 * (heatEvol (D * r₀) (fun x => φ x) x) ^ 2 * (G (τ - r) x i - G (τ - r₀) x i) ^ 2) volume := by
    intro r hr
    have hc : Continuous (fun x : Vec3 => fun i : Fin 3 => (G (τ - r) x i - G (τ - r₀) x i) ^ 2) := by
      have h1 := gradField_continuous hG (sub_nonneg.mpr hr.2)
      have h2 := gradField_continuous hG h0
      fun_prop
    exact Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
      (hH.1.aestronglyMeasurable.const_mul 2).mul ((continuous_apply i).comp hc).aestronglyMeasurable
  have hBb : ∀ r ∈ Icc 0 τ, ∀ x : Vec3, ‖∑ i : Fin 3,
      2 * (heatEvol (D * r₀) (fun x => φ x) x) ^ 2 * (G (τ - r) x i - G (τ - r₀) x i) ^ 2‖ ≤
        24 * M ^ 2 * (heatEvol (D * r₀) (fun x => φ x) x) ^ 2 := by
    intro r hr x
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)]
    have h1 : ∀ i : Fin 3, (G (τ - r) x i - G (τ - r₀) x i) ^ 2 ≤ (2 * M) ^ 2 := by
      intro i
      have h2 := abs_le.mp (hG.bound _ (sub_nonneg.mpr hr.2) x i)
      have h3 := abs_le.mp (hG.bound _ h0 x i)
      exact sq_le_sq' (by linarith [h2.1, h3.2]) (by linarith [h2.2, h3.1])
    have h4 : 0 ≤ 2 * (heatEvol (D * r₀) (fun x => φ x) x) ^ 2 := by positivity
    calc _ ≤ ∑ _i : Fin 3, 2 * (heatEvol (D * r₀) (fun x => φ x) x) ^ 2 * (2 * M) ^ 2 :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h1 i) h4
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have hB : Tendsto (fun r => ∫ x : Vec3, ∑ i : Fin 3, 2 * (heatEvol (D * r₀) (fun x => φ x) x) ^ 2 *
      (G (τ - r) x i - G (τ - r₀) x i) ^ 2) (𝓝[Icc 0 τ] r₀) (𝓝 (∫ _x : Vec3, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun x => 24 * M ^ 2 * (heatEvol (D * r₀) (fun x => φ x) x) ^ 2)
      (eventually_nhdsWithin_of_forall hBm)
      (eventually_nhdsWithin_of_forall fun r hr => ae_of_all _ (hBb r hr)) (hH.1.const_mul _)
      (ae_of_all _ fun x => ?_)
    have h1 : ContinuousWithinAt (fun r : ℝ => G (τ - r) x) (Icc 0 τ) r₀ := by
      have h2 : ContinuousOn (fun r : ℝ => G (τ - r) x) (Icc 0 τ) :=
        hG.cont.comp (f := fun r : ℝ => (τ - r, x)) (by fun_prop)
          fun r hr => ⟨sub_nonneg.mpr hr.2, mem_univ x⟩
      exact h2 r₀ hr₀
    have h3 : ∀ i : Fin 3, Tendsto (fun r => 2 * (heatEvol (D * r₀) (fun x => φ x) x) ^ 2 *
        (G (τ - r) x i - G (τ - r₀) x i) ^ 2) (𝓝[Icc 0 τ] r₀) (𝓝 0) := by
      intro i
      have h4 : Tendsto (fun r => G (τ - r) x i) (𝓝[Icc 0 τ] r₀) (𝓝 (G (τ - r₀) x i)) :=
        ((continuous_apply i).tendsto _).comp h1
      simpa using ((h4.sub_const (G (τ - r₀) x i)).pow 2).const_mul
        (2 * (heatEvol (D * r₀) (fun x => φ x) x) ^ 2)
    simpa using tendsto_finsetSum Finset.univ fun i _ => h3 i
  rw [integral_zero] at hB
  have hAB := hA.add hB
  rw [add_zero] at hAB
  refine squeeze_zero' (Eventually.of_forall fun r => integral_nonneg fun x =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _) (eventually_nhdsWithin_of_forall fun r hr => ?_) hAB
  have hr0 : 0 ≤ τ - r := sub_nonneg.mpr hr.2
  have hdiff : Integrable (fun x : Vec3 => (heatEvol (D * r) (fun x => φ x) x -
      heatEvol (D * r₀) (fun x => φ x) x) ^ 2) :=
    ((heatEvol_memLp (D * r) hφ1 hφ2).sub (heatEvol_memLp (D * r₀) hφ1 hφ2)).integrable_sq
  have hBi : Integrable (fun x : Vec3 => ∑ i : Fin 3, 2 * (heatEvol (D * r₀) (fun x => φ x) x) ^ 2 *
      (G (τ - r) x i - G (τ - r₀) x i) ^ 2) :=
    (hH.1.const_mul (24 * M ^ 2)).mono' (hBm r hr) (ae_of_all _ (hBb r hr))
  rw [← integral_const_mul, ← integral_add (hdiff.const_mul _) hBi]
  refine integral_mono (integrable_finsetSum _ fun i _ =>
    ((gradProbe_memLp (gradField_continuous hG hr0) (hG.bound _ hr0) (D * r) φ i).sub
      (gradProbe_memLp (gradField_continuous hG h0) (hG.bound _ h0) (D * r₀) φ i)).integrable_sq)
    ((hdiff.const_mul _).add hBi) fun x => ?_
  have hpt : ∀ i : Fin 3, (gradProbe (G (τ - r)) (D * r) (fun x => φ x) x i -
      gradProbe (G (τ - r₀)) (D * r₀) (fun x => φ x) x i) ^ 2 ≤
        2 * M ^ 2 * (heatEvol (D * r) (fun x => φ x) x - heatEvol (D * r₀) (fun x => φ x) x) ^ 2 +
        2 * (heatEvol (D * r₀) (fun x => φ x) x) ^ 2 * (G (τ - r) x i - G (τ - r₀) x i) ^ 2 := by
    intro i
    unfold gradProbe
    set u := heatEvol (D * r) (fun x => φ x) x
    set v := heatEvol (D * r₀) (fun x => φ x) x
    have h1 : (G (τ - r) x i) ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hG.bound _ hr0 x i) 2
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (u - v))
    nlinarith [sq_nonneg ((u - v) * G (τ - r) x i - v * (G (τ - r) x i - G (τ - r₀) x i))]
  calc _ ≤ ∑ i : Fin 3, (2 * M ^ 2 * (heatEvol (D * r) (fun x => φ x) x -
          heatEvol (D * r₀) (fun x => φ x) x) ^ 2 +
        2 * (heatEvol (D * r₀) (fun x => φ x) x) ^ 2 * (G (τ - r) x i - G (τ - r₀) x i) ^ 2) :=
        Finset.sum_le_sum fun i _ => hpt i
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

end FeatureAux

/-- The integrand of the response is continuous in the age `r`, up to and including `r = 0`. -/
lemma driftG_integrand_continuousOn {D ν M : ℝ} (_hD : 0 < D) (_hν : 0 < ν) {G : ℝ → Vec3 → Vec3}
    (hG : IsGradField M G) (φ : SchwartzMap Vec3 ℝ) (τ t : ℝ) :
    ContinuousOn (fun r : ℝ => velG ν (gradProbe (G (τ - r)) (D * r) (fun x => φ x)) (t - r))
      (Icc 0 τ) := by
  intro r₀ hr₀
  have h0 : 0 ≤ τ - r₀ := sub_nonneg.mpr hr₀.2
  set v : ℝ → Vec3 → Vec3 := fun r => gradProbe (G (τ - r)) (D * r) (fun x => φ x) with hv
  have hadm : ∀ r ∈ Icc 0 τ, AdmissibleVecProbe (v r) := fun r hr =>
    gradProbe_admissible (gradField_continuous hG (sub_nonneg.mpr hr.2)) (hG.bound _ (sub_nonneg.mpr hr.2)) _ φ
  have h1 : ∀ r ∈ Icc 0 τ, ‖velG ν (v r) (t - r) - velG ν (v r₀) (t - r)‖ ≤
      Real.sqrt (∫ x : Vec3, ∑ i : Fin 3, (v r x i - v r₀ x i) ^ 2) := by
    intro r hr
    have hr0 : 0 ≤ τ - r := sub_nonneg.mpr hr.2
    rw [← velG_sub ν (hadm r hr) (hadm r₀ hr₀)]
    refine Real.le_sqrt_of_sq_le (velG_norm_sq_le ν (w := fun x i => v r x i - v r₀ x i) (fun i => ?_)
      (fun i => ?_) _)
    · exact (hadm r hr i).1.sub (hadm r₀ hr₀ i).1
    · exact (gradProbe_memLp (gradField_continuous hG hr0) (hG.bound _ hr0) (D * r) φ i).sub
        (gradProbe_memLp (gradField_continuous hG h0) (hG.bound _ h0) (D * r₀) φ i)
  have h2 : Tendsto (fun r => Real.sqrt (∫ x : Vec3, ∑ i : Fin 3, (v r x i - v r₀ x i) ^ 2))
      (𝓝[Icc 0 τ] r₀) (𝓝 0) := by
    have h3 := (Real.continuous_sqrt.tendsto 0).comp (gradProbe_L2_tendsto (D := D) hG φ τ hr₀)
    rw [Real.sqrt_zero] at h3
    exact h3
  have h4 : Tendsto (fun r => ‖velG ν (v r₀) (t - r) - velG ν (v r₀) (t - r₀)‖) (𝓝[Icc 0 τ] r₀) (𝓝 0) := by
    have hc : Continuous (fun r : ℝ => velG ν (v r₀) (t - r)) :=
      (velG_continuous ν (v r₀)).comp (continuous_const.sub continuous_id)
    exact (tendsto_iff_norm_sub_tendsto_zero.mp (hc.tendsto r₀)).mono_left nhdsWithin_le_nhds
  have h5 := h2.add h4
  rw [add_zero] at h5
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun r => norm_nonneg _)
    (eventually_nhdsWithin_of_forall fun r hr => ?_) h5)
  calc ‖velG ν (v r) (t - r) - velG ν (v r₀) (t - r₀)‖
      = ‖(velG ν (v r) (t - r) - velG ν (v r₀) (t - r)) +
          (velG ν (v r₀) (t - r) - velG ν (v r₀) (t - r₀))‖ := by rw [sub_add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add_left (h1 r hr) _)

lemma isGradField_const (g : Vec3) : IsGradField (∑ i : Fin 3, |g i|) (fun _ _ => g) := by
  refine ⟨continuousOn_const, fun s _ x i => ?_⟩
  exact Finset.single_le_sum (f := fun i : Fin 3 => |g i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)

lemma driftInfG_integrand_integrable {D ν : ℝ} (hD : 0 < D) (hν : 0 < ν) (g : Vec3)
    (φ : SchwartzMap Vec3 ℝ) (hφ : ∫ x : Vec3, φ x = 0) (t : ℝ) :
    IntegrableOn (fun r : ℝ => velG ν (gradProbe (fun _ => g) (D * r) (fun x => φ x)) (t - r))
      (Ioi (0 : ℝ)) := by
  have hG := isGradField_const g
  have hM0 : 0 ≤ ∑ i : Fin 3, |g i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨C, hC, hdec⟩ := heatEvol_meanZero_decay hD φ hφ
  have hcont : ContinuousOn (fun r : ℝ => velG ν (gradProbe (fun _ => g) (D * r) (fun x => φ x)) (t - r))
      (Ici 0) := by
    intro r₀ hr₀
    have h1 := driftG_integrand_continuousOn hD hν hG φ (r₀ + 1) t r₀ ⟨hr₀, by linarith⟩
    refine h1.mono_of_mem_nhdsWithin ?_
    rw [← Ici_inter_Iic]
    exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (by linarith)))
  refine ((one_add_rpow_integrableOn (p := (5 : ℝ) / 4) (by norm_num)).const_mul
    (2 * (∑ i : Fin 3, |g i|) * C)).mono'
    ((hcont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  refine (velG_gradProbe_norm_le ν hM0 continuous_const (fun x i => hG.bound 0 le_rfl x i) (D * r) φ
    (t - r)).trans ?_
  rw [mul_assoc (2 * _) C]
  exact mul_le_mul_of_nonneg_left (hdec r (le_of_lt hr)) (by positivity)

/-! ### Covariances that follow from the library -/

namespace FeatureAux

lemma velG_inner_shift (ν : ℝ) (w₁ w₂ : Vec3 → Vec3) (a t s : ℝ) :
    inner ℝ (velG ν w₁ t) (velG ν w₂ s) = inner ℝ (velG ν w₁ (a + t)) (velG ν w₂ (a + s)) := by
  by_cases h₁ : 0 < ν ∧ AdmissibleVecProbe w₁
  · by_cases h₂ : 0 < ν ∧ AdmissibleVecProbe w₂
    · rw [velG_inner h₁.1 h₁.2 h₂.2, velG_inner h₁.1 h₁.2 h₂.2]
      unfold solenoidalVelCrossCov
      rw [add_sub_add_left_eq_sub]
    · rw [velG_eq_zero h₂, velG_eq_zero h₂, inner_zero_right, inner_zero_right]
  · rw [velG_eq_zero h₁, velG_eq_zero h₁, inner_zero_left, inner_zero_left]

lemma eqTempG_inner_shift (D : ℝ) (φ ψ : Vec3 → ℝ) (a t s : ℝ) :
    inner ℝ (eqTempG D φ t) (eqTempG D ψ s) = inner ℝ (eqTempG D φ (a + t)) (eqTempG D ψ (a + s)) := by
  by_cases h₁ : 0 < D ∧ AdmissibleScalarProbe φ
  · by_cases h₂ : 0 < D ∧ AdmissibleScalarProbe ψ
    · rw [eqTempG_inner h₁.1 h₁.2 h₂.2, eqTempG_inner h₁.1 h₁.2 h₂.2]
      unfold eqCrossCovFourier
      rw [add_sub_add_left_eq_sub]
    · rw [eqTempG_eq_zero h₂, eqTempG_eq_zero h₂, inner_zero_right, inner_zero_right]
  · rw [eqTempG_eq_zero h₁, eqTempG_eq_zero h₁, inner_zero_left, inner_zero_left]

lemma driftG_integrand_integrableOn {D ν M : ℝ} (hD : 0 < D) (hν : 0 < ν) {G : ℝ → Vec3 → Vec3}
    (hG : IsGradField M G) (φ : SchwartzMap Vec3 ℝ) (τ t : ℝ) :
    IntegrableOn (fun r : ℝ => velG ν (gradProbe (G (τ - r)) (D * r) (fun x => φ x)) (t - r))
      (Ioo 0 τ) :=
  (driftG_integrand_continuousOn hD hν hG φ τ t).integrableOn_Icc.mono_set Ioo_subset_Icc_self

lemma velG_inner_driftG_shift {D ν M : ℝ} (hD : 0 < D) (hν : 0 < ν) {G : ℝ → Vec3 → Vec3}
    (hG : IsGradField M G) (t₀ t s : ℝ) (w : Vec3 → Vec3) (φ : SchwartzMap Vec3 ℝ) :
    inner ℝ (velG ν w t) (driftG D ν G (fun x => φ x) t₀ s) =
      inner ℝ (velG ν w (t₀ + t)) (driftG D ν G (fun x => φ x) 0 (t₀ + s)) := by
  unfold driftG
  simp only [zero_add]
  rw [inner_neg_right, inner_neg_right,
    ← integral_inner (driftG_integrand_integrableOn hD hν hG φ (t₀ + s) s),
    ← integral_inner (driftG_integrand_integrableOn hD hν hG φ (t₀ + s) (t₀ + s))]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun r => ?_)
  dsimp only
  rw [velG_inner_shift ν _ _ t₀, ← add_sub_assoc]

lemma driftG_inner_shift {D ν M : ℝ} (hD : 0 < D) (hν : 0 < ν) {G : ℝ → Vec3 → Vec3}
    (hG : IsGradField M G) (t₀ t s : ℝ) (φ ψ : SchwartzMap Vec3 ℝ) :
    inner ℝ (driftG D ν G (fun x => φ x) t₀ t) (driftG D ν G (fun x => ψ x) t₀ s) =
      inner ℝ (driftG D ν G (fun x => φ x) 0 (t₀ + t)) (driftG D ν G (fun x => ψ x) 0 (t₀ + s)) := by
  unfold driftG
  simp only [zero_add]
  rw [inner_neg_neg, inner_neg_neg]
  refine inner_integral_congr (driftG_integrand_integrableOn hD hν hG φ (t₀ + t) t)
    (driftG_integrand_integrableOn hD hν hG ψ (t₀ + s) s)
    (driftG_integrand_integrableOn hD hν hG φ (t₀ + t) (t₀ + t))
    (driftG_integrand_integrableOn hD hν hG ψ (t₀ + s) (t₀ + s)) fun r r' => ?_
  rw [velG_inner_shift ν _ _ t₀, ← add_sub_assoc, ← add_sub_assoc]

/-- The equilibrium temperature is orthogonal to the other two parts, so four cross terms vanish. -/
lemma fluidG_inner_expand (D ν : ℝ) (G : ℝ → Vec3 → Vec3) (t₀ : ℝ) (p q : ℝ × FluidTest) :
    inner ℝ (fluidG D ν G t₀ p) (fluidG D ν G t₀ q) =
      inner ℝ (velG ν p.2.w p.1) (velG ν q.2.w q.1) +
      inner ℝ (eqTempG D p.2.φ p.1) (eqTempG D q.2.φ q.1) +
      inner ℝ (driftG D ν G p.2.φ t₀ p.1) (driftG D ν G q.2.φ t₀ q.1) +
      inner ℝ (velG ν q.2.w q.1) (driftG D ν G p.2.φ t₀ p.1) +
      inner ℝ (velG ν p.2.w p.1) (driftG D ν G q.2.φ t₀ q.1) := by
  unfold fluidG
  simp only [inner_add_left, inner_add_right]
  rw [eqTempG_inner_velG, eqTempG_inner_driftG, real_inner_comm (eqTempG D q.2.φ q.1) (velG ν p.2.w p.1),
    eqTempG_inner_velG, real_inner_comm (eqTempG D q.2.φ q.1) (driftG D ν G p.2.φ t₀ p.1),
    eqTempG_inner_driftG, real_inner_comm (velG ν q.2.w q.1) (driftG D ν G p.2.φ t₀ p.1)]
  ring

end FeatureAux

/-- Shifting the observation time does not change covariances. -/
lemma fluidG_inner_shift {D ν M : ℝ} (hD : 0 < D) (hν : 0 < ν) {G : ℝ → Vec3 → Vec3}
    (hG : IsGradField M G) {t₀ : ℝ} (_ht₀ : 0 ≤ t₀) {t t' : ℝ} (_ht : 0 ≤ t) (_ht' : 0 ≤ t')
    (f f' : FluidTest) :
    inner ℝ (fluidG D ν G t₀ (t, f)) (fluidG D ν G t₀ (t', f')) =
      inner ℝ (fluidG D ν G 0 (t₀ + t, f)) (fluidG D ν G 0 (t₀ + t', f')) := by
  rw [fluidG_inner_expand, fluidG_inner_expand]
  dsimp only
  rw [velG_inner_shift ν f.w f'.w t₀ t t', eqTempG_inner_shift D f.φ f'.φ t₀ t t']
  have h1 := driftG_inner_shift hD hν hG t₀ t t' f.temp f'.temp
  have h2 := velG_inner_driftG_shift hD hν hG t₀ t' t f'.w f.temp
  have h3 := velG_inner_driftG_shift hD hν hG t₀ t t' f.w f'.temp
  unfold FluidTest.φ
  rw [h1, h2, h3]

namespace FeatureAux

lemma phiRescaled3D_one (φ : Vec3 → ℝ) : phiRescaled3D 1 φ = φ := by
  funext y
  unfold phiRescaled3D smul3
  simp

/-- For a constant gradient the response is the excess temperature of the library. -/
lemma driftG_const_eq {D ν : ℝ} (hD : 0 < D) (hν : 0 < ν) {g : Vec3} (hg : normSq3 g ≠ 0)
    (φ : Vec3 → ℝ) (hφ : Integrable φ) {t : ℝ} (ht : 0 ≤ t) :
    driftG D ν (fun _ _ => g) φ 0 t = iso8 (tempExFeature8 D ν g hD hν hg φ hφ 1 t) := by
  unfold driftG
  rw [(iso8_vel_heatConv_integral_eq_neg_tempEx hD hν hg one_pos φ hφ ht).2, zero_add]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  have hpr : gradProbe (fun _ => g) (D * r) φ = heatConvProbe (D * r) 1 φ g := by
    funext x i
    unfold gradProbe heatConvProbe
    rw [heatEvol_of_pos (mul_pos hD hr.1), phiRescaled3D_one]
  dsimp only
  rw [dite_eq_left hr.1, hpr]
  exact velG_of_pos hν _ _

lemma velG_zero_probe (ν : ℝ) (s : ℝ) : velG ν (fun _ _ => 0) s = 0 := by
  have h : AdmissibleVecProbe (fun _ _ => 0) :=
    admissible_of_L1_L2 (fun _ => integrable_zero _ _ _) (fun _ => MemLp.zero)
  have h1 := velG_sub ν h h s
  simp only [sub_self] at h1
  exact h1

lemma driftG_zero_grad (D ν : ℝ) (φ : Vec3 → ℝ) (t₀ t : ℝ) :
    driftG D ν (fun _ _ => 0) φ t₀ t = 0 := by
  unfold driftG gradProbe
  simp only [Pi.zero_apply, mul_zero, velG_zero_probe, integral_zero, neg_zero]

lemma transverseProj_zero_right (k : Vec3) : transverseProj k 0 = 0 := by
  funext i
  simp [transverseProj, dot3]

lemma excessCrossCov_zero_grad (D ν : ℝ) (h : Vec3 → ℝ) (t s : ℝ) :
    excessCrossCovFourier D ν 0 h t s = 0 := by
  have h0 : normSq3 (0 : Vec3) = 0 := by simp [normSq3, dot3]
  simp [excessCrossCovFourier, transientExcessSpectrum, integral3D, transverseProj_zero_right, h0]

lemma velTempMixedCrossCov_zero_grad (D ν : ℝ) (φ : Vec3 → ℝ) (w : Vec3 → Vec3) (t s : ℝ) :
    velTempMixedCrossCov D ν 0 φ w t s = 0 := by
  simp [velTempMixedCrossCov, integral3D, transverseProj_zero_right]

end FeatureAux

/-- For a constant gradient the covariance is the one of Theorem 7.1 with the density (7.1). -/
lemma fluidG_const_inner {D ν : ℝ} (hD : 0 < D) (hν : 0 < ν) (g : Vec3) {p q : ℝ × FluidTest}
    (hp : 0 ≤ p.1) (hq : 0 ≤ q.1) :
    inner ℝ (fluidG D ν (fun _ _ => g) 0 p) (fluidG D ν (fun _ _ => g) 0 q) = transientCov D ν g p q := by
  rw [fluidG_inner_expand, velG_inner hν (FluidTest_w_admissible _) (FluidTest_w_admissible _),
    eqTempG_inner hD (FluidTest_φ_admissible p.2) (FluidTest_φ_admissible q.2)]
  unfold transientCov
  by_cases hg : normSq3 g = 0
  · have hg0 : g = 0 := by
      rw [normSq3_eq_sum_bf] at hg
      funext i
      exact pow_eq_zero_iff two_ne_zero |>.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hg i (Finset.mem_univ i))
    subst hg0
    have h0 : ∀ (φ : Vec3 → ℝ) (t : ℝ), driftG D ν (fun _ _ => (0 : Vec3)) φ 0 t = 0 :=
      fun φ t => driftG_zero_grad D ν φ 0 t
    rw [h0, h0, excessCrossCov_zero_grad, velTempMixedCrossCov_zero_grad, velTempMixedCrossCov_zero_grad]
    simp only [inner_zero_right, add_zero, sub_zero]
  · have hφp : Integrable p.2.φ := p.2.temp.integrable
    have hφq : Integrable q.2.φ := q.2.temp.integrable
    have hmix : ∀ (r r' : ℝ × FluidTest) (_ : 0 ≤ r.1) (hφ : Integrable r.2.φ),
        inner ℝ (velG ν r'.2.w r'.1) (iso8 (tempExFeature8 D ν g hD hν hg r.2.φ hφ 1 r.1)) =
          -velTempMixedCrossCov D ν g r.2.φ r'.2.w r.1 r'.1 := by
      intro r r' hr hφ
      rw [velG_of_pos hν (FluidTest_w_admissible _), real_inner_comm, iso8_inner]
      have h := tempExFeature8_velPhys_inner hD hν hg r.2.φ hφ r'.2.w (FluidTest_w_admissible r'.2)
        one_pos hr r'.1
      rw [Real.one_rpow, one_mul, one_mul, neg_one_mul] at h
      exact h
    rw [driftG_const_eq hD hν hg _ hφp hp, driftG_const_eq hD hν hg _ hφq hq, hmix p q hp hφp,
      hmix q p hq hφq, iso8_inner, tempExFeature8_inner hD hν hg _ _ hφp hφq one_pos hp hq,
      Real.one_rpow, one_mul, one_mul, one_mul]
    unfold testPairHat
    ring

end HardSphereFluctuations.Proofs.BulkField
