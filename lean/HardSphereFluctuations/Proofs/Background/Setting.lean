-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.Background
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
import HardSphereFluctuations.Proofs.OperatorAndBackground

@[expose] public section

/-!
# The setting of the proof of Theorem 4.1

The space variable enters only through a real Hilbert space `H` with a bounded commutative product and a
strongly continuous group of translations (`SpaceAlgebra`). The unknown is a function of `v` with values
in `H`. The space `VelY H` holds the functions `f` with `m⁴ f ∈ C₀(ℝ³_v, H)`: an element `F` stands for
`f = m⁻⁴ F`, written `velFn F`. All statements are pointwise in `v`.
-/

namespace HardSphereFluctuations.Proofs.Background

open scoped BigOperators ZeroAtInfty
open MeasureTheory Set

/-! ### The space variable -/

/-- What the proof uses of the space variable: a bounded commutative product on `H`, and translations
`(shift y f)(x) = f(x - y)`, a strongly continuous group of isometries that respects the product. -/
structure SpaceAlgebra (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  mul : H →L[ℝ] H →L[ℝ] H
  mul_comm : ∀ f g : H, mul f g = mul g f
  shift : Vec3 → H →ₗᵢ[ℝ] H
  shift_zero : ∀ f : H, shift 0 f = f
  shift_add : ∀ (y z : Vec3) (f : H), shift (y + z) f = shift y (shift z f)
  shift_mul : ∀ (y : Vec3) (f g : H), shift y (mul f g) = mul (shift y f) (shift y g)
  continuous_shift : ∀ f : H, Continuous (fun y : Vec3 => shift y f)

/-- `∇f = (gf 0, gf 1, gf 2)` in `H`: the derivative of the translates `f(x - r y)` at `r = 0` is `-y · ∇f`. -/
def HasShiftGradient {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (A : SpaceAlgebra H)
    (f : H) (gf : Fin 3 → H) : Prop :=
  ∀ y : Vec3, HasDerivAt (fun r : ℝ => A.shift (r • y) f) (-∑ i : Fin 3, y i • gf i) 0

/-- `f` is a `C¹` curve in `H` on `[0, T]` with the time derivative `ft` and the space gradient `fx`. -/
structure IsSpaceTimeC1 {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (A : SpaceAlgebra H)
    (T : ℝ) (f ft : ℝ → H) (fx : ℝ → Fin 3 → H) : Prop where
  continuousOn_deriv : ContinuousOn ft (Icc 0 T)
  continuousOn_grad : ContinuousOn fx (Icc 0 T)
  hasDeriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt f (ft t) (Icc 0 T) t
  hasGrad : ∀ t ∈ Icc 0 T, HasShiftGradient A (f t) (fx t)

section SpaceLemmas

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {A : SpaceAlgebra H}

/-- The translations are jointly continuous. -/
lemma continuous_shift_uncurry (A : SpaceAlgebra H) : Continuous (fun q : H × Vec3 => A.shift q.2 q.1) :=
  continuous_prod_of_continuous_lipschitzWith _ 1 (fun f => A.continuous_shift f)
    fun y => (A.shift y).lipschitz

lemma HasShiftGradient.add {f g : H} {gf gg : Fin 3 → H} (hf : HasShiftGradient A f gf)
    (hg : HasShiftGradient A g gg) : HasShiftGradient A (f + g) (fun k => gf k + gg k) := by
  intro y
  have h := (hf y).add (hg y)
  simp only [map_add, smul_add, Finset.sum_add_distrib, neg_add]
  exact h

lemma HasShiftGradient.const_smul (c : ℝ) {f : H} {gf : Fin 3 → H} (hf : HasShiftGradient A f gf) :
    HasShiftGradient A (c • f) (fun k => c • gf k) := by
  intro y
  have h := (hf y).const_smul c
  have hsum : -∑ k : Fin 3, y k • c • gf k = c • -∑ k : Fin 3, y k • gf k := by
    rw [smul_neg, Finset.smul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun k _ => smul_comm _ _ _)
  simp only [map_smul]
  rw [hsum]
  exact h

lemma IsSpaceTimeC1.add {T : ℝ} {f g ft gt : ℝ → H} {fx gx : ℝ → Fin 3 → H}
    (hf : IsSpaceTimeC1 A T f ft fx) (hg : IsSpaceTimeC1 A T g gt gx) :
    IsSpaceTimeC1 A T (fun t => f t + g t) (fun t => ft t + gt t) (fun t k => fx t k + gx t k) where
  continuousOn_deriv := hf.continuousOn_deriv.add hg.continuousOn_deriv
  continuousOn_grad := hf.continuousOn_grad.add hg.continuousOn_grad
  hasDeriv t ht := (hf.hasDeriv t ht).add (hg.hasDeriv t ht)
  hasGrad t ht := (hf.hasGrad t ht).add (hg.hasGrad t ht)

lemma IsSpaceTimeC1.const_smul (c : ℝ) {T : ℝ} {f ft : ℝ → H} {fx : ℝ → Fin 3 → H}
    (hf : IsSpaceTimeC1 A T f ft fx) :
    IsSpaceTimeC1 A T (fun t => c • f t) (fun t => c • ft t) (fun t k => c • fx t k) where
  continuousOn_deriv := hf.continuousOn_deriv.const_smul c
  continuousOn_grad := hf.continuousOn_grad.const_smul c
  hasDeriv t ht := (hf.hasDeriv t ht).const_smul c
  hasGrad t ht := (hf.hasGrad t ht).const_smul c

lemma IsSpaceTimeC1.congr {T : ℝ} {f g ft : ℝ → H} {fx : ℝ → Fin 3 → H}
    (hf : IsSpaceTimeC1 A T f ft fx) (h : ∀ t ∈ Icc 0 T, g t = f t) : IsSpaceTimeC1 A T g ft fx where
  continuousOn_deriv := hf.continuousOn_deriv
  continuousOn_grad := hf.continuousOn_grad
  hasDeriv t ht := (hf.hasDeriv t ht).congr h (h t ht)
  hasGrad t ht := by rw [h t ht]; exact hf.hasGrad t ht

end SpaceLemmas

/-! ### The velocity variable -/

/-- The space `Y`: functions `f` of the velocity with `m⁴ f ∈ C₀(ℝ³_v, H)`, stored as `m⁴ f`. It is a type of
its own, so that its topology and its algebra come from one norm. -/
def VelY (H : Type) [NormedAddCommGroup H] : Type := C₀(Vec3, H)

section Velocity

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

noncomputable instance : NormedAddCommGroup (VelY H) := inferInstanceAs (NormedAddCommGroup C₀(Vec3, H))

noncomputable instance : NormedSpace ℝ (VelY H) := inferInstanceAs (NormedSpace ℝ C₀(Vec3, H))

instance [CompleteSpace H] : CompleteSpace (VelY H) := inferInstanceAs (CompleteSpace C₀(Vec3, H))

instance : FunLike (VelY H) Vec3 H := inferInstanceAs (FunLike C₀(Vec3, H) Vec3 H)

omit [InnerProductSpace ℝ H] in
@[simp] lemma VelY.add_apply (F G : VelY H) (v : Vec3) : (F + G) v = F v + G v := rfl

omit [InnerProductSpace ℝ H] in
@[simp] lemma VelY.sub_apply (F G : VelY H) (v : Vec3) : (F - G) v = F v - G v := rfl

@[simp] lemma VelY.smul_apply (c : ℝ) (F : VelY H) (v : Vec3) : (c • F) v = c • F v := rfl

omit [InnerProductSpace ℝ H] in
lemma VelY.continuous (F : VelY H) : Continuous F := (show C₀(Vec3, H) from F).continuous

omit [InnerProductSpace ℝ H] in
lemma VelY.zero_at_infty (F : VelY H) : Filter.Tendsto F (Filter.cocompact Vec3) (nhds 0) :=
  (show C₀(Vec3, H) from F).zero_at_infty'

/-- An element of `Y` from a continuous function that vanishes at infinity. -/
def VelY.mk (f : Vec3 → H) (hf : Continuous f) (h0 : Filter.Tendsto f (Filter.cocompact Vec3) (nhds 0)) :
    VelY H := (⟨⟨f, hf⟩, h0⟩ : C₀(Vec3, H))

omit [InnerProductSpace ℝ H] in
@[simp] lemma VelY.mk_apply (f : Vec3 → H) (hf : Continuous f)
    (h0 : Filter.Tendsto f (Filter.cocompact Vec3) (nhds 0)) (v : Vec3) : VelY.mk f hf h0 v = f v := rfl

omit [InnerProductSpace ℝ H] in
/-- The norm of `Y` is the supremum norm of `m⁴ f`. -/
lemma VelY.norm_le {F : VelY H} {C : ℝ} (hC : 0 ≤ C) : ‖F‖ ≤ C ↔ ∀ v, ‖F v‖ ≤ C :=
  BoundedContinuousFunction.norm_le (f := (show C₀(Vec3, H) from F).toBCF) hC

/-- The function `f = m⁻⁴ F` for which `F = m⁴ f`. -/
noncomputable def velFn (F : VelY H) (v : Vec3) : H := (weightM v ^ 4)⁻¹ • F v

lemma one_le_weightM (v : Vec3) : 1 ≤ weightM v := by
  have h : 0 ≤ normSq3 v := by
    unfold normSq3 dot3
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  exact Real.one_le_sqrt.mpr (by linarith)

lemma weightM_pos (v : Vec3) : 0 < weightM v := zero_lt_one.trans_le (one_le_weightM v)

lemma collisionFreq_lower : ∃ c : ℝ, 0 < c ∧ ∀ v : Vec3, c * weightM v ≤ collisionFreq v := by
  obtain ⟨c, _, hc, _, h⟩ := HardSphereFluctuations.Proofs.collision_freq_comparable_proof
  exact ⟨c, hc, fun v => (h v).1⟩

lemma collisionFreq_pos (v : Vec3) : 0 < collisionFreq v := by
  obtain ⟨c, hc, h⟩ := collisionFreq_lower
  exact (mul_pos hc (weightM_pos v)).trans_le (h v)

lemma collisionFreq_ne_zero (v : Vec3) : collisionFreq v ≠ 0 := (collisionFreq_pos v).ne'

lemma velFn_sub (F G : VelY H) (v : Vec3) : velFn (F - G) v = velFn F v - velFn G v := by
  simp [velFn, smul_sub]

lemma velFn_add (F G : VelY H) (v : Vec3) : velFn (F + G) v = velFn F v + velFn G v := by
  simp [velFn, smul_add]

lemma velFn_smul (c : ℝ) (F : VelY H) (v : Vec3) : velFn (c • F) v = c • velFn F v := by
  simp [velFn, smul_comm c]

lemma velFn_ext {F G : VelY H} (h : ∀ v, velFn F v = velFn G v) : F = G := by
  refine DFunLike.ext _ _ fun v => ?_
  exact smul_right_injective H (inv_ne_zero (pow_pos (weightM_pos v) 4).ne') (h v)

lemma weight_smul_velFn (F : VelY H) (v : Vec3) : weightM v ^ 4 • velFn F v = F v :=
  smul_inv_smul₀ (pow_pos (weightM_pos v) 4).ne' (F v)

omit [InnerProductSpace ℝ H] in
lemma norm_apply_le (F : VelY H) (v : Vec3) : ‖F v‖ ≤ ‖F‖ :=
  (VelY.norm_le (norm_nonneg F)).mp le_rfl v

lemma weight_mul_norm_velFn_le (F : VelY H) (v : Vec3) : weightM v ^ 4 * ‖velFn F v‖ ≤ ‖F‖ := by
  have h := norm_apply_le F v
  rwa [← weight_smul_velFn F v, norm_smul, Real.norm_of_nonneg (pow_pos (weightM_pos v) 4).le] at h

lemma norm_velFn_le (F : VelY H) (v : Vec3) : ‖velFn F v‖ ≤ ‖F‖ :=
  (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (one_le_weightM v))).trans
    (weight_mul_norm_velFn_le F v)

/-- `F ↦ f(v)` as a bounded linear map on `Y`. -/
noncomputable def velFnL (v : Vec3) : VelY H →L[ℝ] H :=
  LinearMap.mkContinuous
    { toFun := fun F => velFn F v
      map_add' := fun F G => velFn_add F G v
      map_smul' := fun c F => velFn_smul c F v } 1 fun F => by
    rw [one_mul]; exact norm_velFn_le F v

lemma continuousOn_velFn {F : ℝ → VelY H} {s : Set ℝ} (hF : ContinuousOn F s) (v : Vec3) :
    ContinuousOn (fun r => velFn (F r) v) s :=
  (velFnL (H := H) v).continuous.comp_continuousOn hF

/-- `‖f‖_X² = ∫ ‖f(v)‖² dv`. -/
noncomputable def normXSq (f : Vec3 → H) : ℝ := ∫ v : Vec3, ‖f v‖ ^ 2

/-- `‖f‖_{X_λ}² = ∫ λ(v) ‖f(v)‖² dv`. -/
noncomputable def normXlSq (f : Vec3 → H) : ℝ := ∫ v : Vec3, collisionFreq v * ‖f v‖ ^ 2

/-- The operator `𝒦 f(v) = ∫ k(v, w) f(w) dw` with the kernel (3.3) at `b = 1`. -/
noncomputable def kernelOp (f : Vec3 → H) (v : Vec3) : H := ∫ w : Vec3, carlemanKernel 1 v w • f w

/-- The bilinear operator `Γ(f, g) = M^{-1/2} 𝒞(√M f, √M g)`, symmetric in `f` and `g`:
`(1/2) ∫ B √M_* (f' g_*' + g' f_*' - f g_* - g f_*) dv_* dω`. -/
noncomputable def gammaOp (A : SpaceAlgebra H) (f g : Vec3 → H) (v : Vec3) : H :=
  (1 / 2 : ℝ) • ∫ p : Vec3 × UnitSphere3,
    (collisionKernelB v p.1 (WithLp.ofLp p.2.1) * Real.sqrt (unitMaxwellian p.1)) •
      (A.mul (f (postCollisionV v p.1 (WithLp.ofLp p.2.1))) (g (postCollisionVStar v p.1 (WithLp.ofLp p.2.1))) +
        A.mul (g (postCollisionV v p.1 (WithLp.ofLp p.2.1))) (f (postCollisionVStar v p.1 (WithLp.ofLp p.2.1))) -
        A.mul (f v) (g p.1) - A.mul (g v) (f p.1)) ∂((volume : Measure Vec3).prod sphereMeasure3)

/-- The functions `√M (1, v₁, v₂, v₃, √(2/3) (e + 1))`, orthonormal in `L²(dv)`. -/
noncomputable def invMode (i : Fin 5) (v : Vec3) : ℝ := Real.sqrt (unitMaxwellian v) * invBasis i v

/-- The projection `𝒫` on the collision invariants. -/
noncomputable def invProj (f : Vec3 → H) (v : Vec3) : H :=
  ∑ i : Fin 5, invMode i v • ∫ w : Vec3, invMode i w • f w

/-! ### The mild form of (4.5) -/

/-- `G` solves `∂_t g + κ⁻¹ v · ∇_x g + κ⁻² λ g = S` on `[0, T]` with `g(0) = G₀`, in Duhamel form:
`g(t, v) = e^{-λ t / κ²} g₀(· - t v / κ) + ∫_0^t e^{-λ (t - r) / κ²} S(r, · - (t - r) v / κ, v) dr`. -/
def IsDuhamel (A : SpaceAlgebra H) (κ T : ℝ) (G₀ : VelY H) (S : ℝ → Vec3 → H) (G : ℝ → VelY H) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ v : Vec3, velFn (G t) v =
    Real.exp (-(collisionFreq v * t / κ ^ 2)) • A.shift ((t / κ) • v) (velFn G₀ v) +
      ∫ r in (0 : ℝ)..t, Real.exp (-(collisionFreq v * (t - r) / κ ^ 2)) •
        A.shift (((t - r) / κ) • v) (S r v)

/-- The right side `κ⁻² 𝒦 g + κ⁻¹ Γ(g, g)` of the perturbation equation. -/
noncomputable def collisionSource (A : SpaceAlgebra H) (κ : ℝ) (G : VelY H) (v : Vec3) : H :=
  (κ ^ 2)⁻¹ • kernelOp (velFn G) v + κ⁻¹ • gammaOp A (velFn G) (velFn G) v

/-- `G` is a mild solution on `[0, T]`, continuous with values in `Y`, of the perturbation equation
`∂_t g + κ⁻¹ v · ∇_x g + κ⁻² 𝓛 g = κ⁻¹ Γ(g, g)` with `g(0) = G₀`. -/
structure IsMild (A : SpaceAlgebra H) (κ T : ℝ) (G₀ : VelY H) (G : ℝ → VelY H) : Prop where
  continuousOn : ContinuousOn G (Icc 0 T)
  duhamel : IsDuhamel A κ T G₀ (fun r => collisionSource A κ (G r)) G

/-! ### The fluid fields in `H` and the approximate solution -/

/-- The fields of a strong solution of (4.2) as curves in `H`, with the derivatives that the
approximate solution needs, and the equations as identities in `H`. Here `Ux i t j` is `∂_j u_i` and
`Uxx i j t k` is `∂_k ∂_j u_i`. -/
structure FluidCurves (A : SpaceAlgebra H) (ν D T : ℝ) where
  U : Fin 3 → ℝ → H
  Ut : Fin 3 → ℝ → H
  Ux : Fin 3 → ℝ → Fin 3 → H
  Uxt : Fin 3 → Fin 3 → ℝ → H
  Uxx : Fin 3 → Fin 3 → ℝ → Fin 3 → H
  Θ : ℝ → H
  Θt : ℝ → H
  Θx : ℝ → Fin 3 → H
  Θxt : Fin 3 → ℝ → H
  Θxx : Fin 3 → ℝ → Fin 3 → H
  P : ℝ → H
  Pt : ℝ → H
  Px : ℝ → Fin 3 → H
  c1_U : ∀ i, IsSpaceTimeC1 A T (U i) (Ut i) (Ux i)
  c1_Ux : ∀ i j, IsSpaceTimeC1 A T (fun t => Ux i t j) (Uxt i j) (Uxx i j)
  c1_Θ : IsSpaceTimeC1 A T Θ Θt Θx
  c1_Θx : ∀ j, IsSpaceTimeC1 A T (fun t => Θx t j) (Θxt j) (Θxx j)
  c1_P : IsSpaceTimeC1 A T P Pt Px
  hess_symm : ∀ t ∈ Icc 0 T, ∀ i j k : Fin 3, Uxx i j t k = Uxx i k t j
  div_free : ∀ t ∈ Icc 0 T, ∑ i : Fin 3, Ux i t i = 0
  momentum : ∀ t ∈ Icc 0 T, ∀ i : Fin 3,
    Ut i t + ∑ j : Fin 3, A.mul (U j t) (Ux i t j) + Px t i = ν • ∑ j : Fin 3, Uxx i j t j
  heat : ∀ t ∈ Icc 0 T,
    Θt t + ∑ j : Fin 3, A.mul (U j t) (Θx t j) = D • ∑ j : Fin 3, Θxx j t j

/-- The amplitude `a = u · v + θ e(v)` with values in `H`. -/
noncomputable def FluidCurves.amp {A : SpaceAlgebra H} {ν D T : ℝ} (Φ : FluidCurves A ν D T)
    (t : ℝ) (v : Vec3) : H :=
  ∑ i : Fin 3, v i • Φ.U i t + energyMode v • Φ.Θ t

/-- `Ga` is an approximate solution of the perturbation equation on `[0, T]` with the residual
`λ (S₀ + κ S₁)`. The leading part `λ S₀` is orthogonal to the collision invariants, all norms are at most
`C`, and the datum differs from `G₀` by at most `C κ`. -/
structure IsApproxSolution (A : SpaceAlgebra H) (κ T C : ℝ) (G₀ : VelY H) (Ga S₀ S₁ : ℝ → VelY H) : Prop where
  continuousOn : ContinuousOn Ga (Icc 0 T)
  continuousOn_S₀ : ContinuousOn S₀ (Icc 0 T)
  continuousOn_S₁ : ContinuousOn S₁ (Icc 0 T)
  norm_le : ∀ t ∈ Icc 0 T, ‖Ga t‖ ≤ C ∧ ‖S₀ t‖ ≤ C ∧ ‖S₁ t‖ ≤ C
  initial : ‖G₀ - Ga 0‖ ≤ C * κ
  orth : ∀ t ∈ Icc 0 T, ∀ i : Fin 5, ∫ v : Vec3, (invMode i v * collisionFreq v) • velFn (S₀ t) v = 0
  duhamel : IsDuhamel A κ T (Ga 0) (fun r v => collisionSource A κ (Ga r) v +
    collisionFreq v • (velFn (S₀ r) v + κ • velFn (S₁ r) v)) Ga

end Velocity

/-! ### The inverse on the polynomial fluxes -/

/-- `χA i j` and `χJ i` are `𝓛⁻¹(√M A_{ij})` and `𝓛⁻¹(√M J_i)`: continuous solutions of `𝓛 χ = √M A`,
`𝓛 χ = √M J` at every `v`, orthogonal to the invariants, bounded with all polynomial weights, and with
the flux products (3.2). -/
structure IsFluxCorrector (ν D : ℝ) (χA : Fin 3 → Fin 3 → Vec3 → ℝ) (χJ : Fin 3 → Vec3 → ℝ) : Prop where
  continuous_A : ∀ i j, Continuous (χA i j)
  continuous_J : ∀ i, Continuous (χJ i)
  weight_A : ∀ n : ℕ, ∃ C : ℝ, ∀ i j v, weightM v ^ n * |χA i j v| ≤ C
  weight_J : ∀ n : ℕ, ∃ C : ℝ, ∀ i v, weightM v ^ n * |χJ i v| ≤ C
  equation_A : ∀ i j v, collisionFreq v * χA i j v - ∫ w : Vec3, carlemanKernel 1 v w * χA i j w =
    Real.sqrt (unitMaxwellian v) * tracelessStress v i j
  equation_J : ∀ i v, collisionFreq v * χJ i v - ∫ w : Vec3, carlemanKernel 1 v w * χJ i w =
    Real.sqrt (unitMaxwellian v) * heatFluxMode v i
  orth_A : ∀ i j (n : Fin 5), ∫ v : Vec3, invMode n v * χA i j v = 0
  orth_J : ∀ i (n : Fin 5), ∫ v : Vec3, invMode n v * χJ i v = 0
  flux_AA : ∀ i j k l, ∫ v : Vec3, Real.sqrt (unitMaxwellian v) * tracelessStress v i j * χA k l v =
    ν * isotropicRank4 i j k l
  flux_JJ : ∀ i j, ∫ v : Vec3, Real.sqrt (unitMaxwellian v) * heatFluxMode v i * χJ j v =
    thermalHeatCapacity * D * kroneckerDelta i j
  flux_AJ : ∀ i j k, ∫ v : Vec3, Real.sqrt (unitMaxwellian v) * tracelessStress v i j * χJ k v = 0
  flux_JA : ∀ i j k, ∫ v : Vec3, Real.sqrt (unitMaxwellian v) * heatFluxMode v k * χA i j v = 0

/-- `A` is the algebra `H^s(ℝ³)` itself: the product and the translations act on the values. -/
def IsPointwiseAlgebra {s : ℕ} (A : SpaceAlgebra (Hs s)) : Prop :=
  (∀ (f g : Hs s) (x : Vec3), (A.mul f g).eval x = f.eval x * g.eval x) ∧
    ∀ (y : Vec3) (f : Hs s) (x : Vec3), (A.shift y f).eval x = f.eval (x - y)

end HardSphereFluctuations.Proofs.Background
