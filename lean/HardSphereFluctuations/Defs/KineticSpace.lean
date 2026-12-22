-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.CoreSpaces
public import HardSphereFluctuations.Defs.Sobolev
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public section

/-!
# The Hilbert space `𝓗 = H⁻⁵(ℝ⁶) ⊕ H⁻³(ℝ³)⁵ ⊕ ℝᵇ` and the observable `Ψ` (Section 2)

`H⁻ˢ` is the dual of `Hˢ`. By the theorem of Riesz each element `u` of the dual is the inner product with
one element of `Hˢ`, and the two norms agree. So this file uses the space `Hˢ` itself, and `u` acts on a test
`f` by `u(f) = ⟪u, f⟫`. The Dirac mass at `x` is the element with `⟪δ_x, f⟫ = f(x)` for every `f`
(`inner_dirac`, `inner_phaseDirac`). Its symbol is `(2π)^{-d/2} (1 + |k|²)^{-s/2} e^{-i k·x}`.
-/

namespace HardSphereFluctuations

open scoped BigOperators ContDiff InnerProductSpace
open MeasureTheory

/-- The phase space `ℝ³ × ℝ³` of one particle, `z = (x, v)`. -/
abbrev Phase := Vec3 × Vec3

instance : (volume : Measure Phase).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure Vec3) (volume : Measure Vec3)

instance : (volume : Measure Phase).IsNegInvariant :=
  ⟨((Measure.measurePreserving_neg (volume : Measure Vec3)).prod
    (Measure.measurePreserving_neg (volume : Measure Vec3))).map_eq⟩

/-! ### The Sobolev space on `ℝ⁶` -/

/-- The functions `φ ∈ L²(ℝ⁶; ℂ)` with `φ(-κ) = conj φ(κ)`: the Fourier transforms of real functions. -/
noncomputable def hermitianL2Phase : Submodule ℝ (Lp ℂ 2 (volume : Measure Phase)) where
  carrier := {φ | ∀ᵐ κ : Phase, φ (-κ) = starRingEnd ℂ (φ κ)}
  zero_mem' := by
    have h := Lp.coeFn_zero ℂ 2 (volume : Measure Phase)
    have h' := (Measure.measurePreserving_neg (volume : Measure Phase)).quasiMeasurePreserving.ae h
    filter_upwards [h, h'] with κ h1 h2
    rw [h1, h2]; simp
  add_mem' := by
    intro φ ψ hφ hψ
    have h := Lp.coeFn_add φ ψ
    have h' := (Measure.measurePreserving_neg (volume : Measure Phase)).quasiMeasurePreserving.ae h
    change ∀ᵐ κ : Phase, (φ + ψ) (-κ) = starRingEnd ℂ ((φ + ψ) κ)
    filter_upwards [h, h', hφ, hψ] with κ h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, Pi.add_apply, h3, h4, map_add]
  smul_mem' := by
    intro c φ hφ
    have h := Lp.coeFn_smul c φ
    have h' := (Measure.measurePreserving_neg (volume : Measure Phase)).quasiMeasurePreserving.ae h
    change ∀ᵐ κ : Phase, (c • φ) (-κ) = starRingEnd ℂ ((c • φ) κ)
    filter_upwards [h, h', hφ] with κ h1 h2 h3
    rw [h1, h2, Pi.smul_apply, Pi.smul_apply, h3]
    simp

/-- The Sobolev space `H^s(ℝ⁶)` of real functions on phase space, a real Hilbert space. An element `φ` stands
for the function `f` with the unitary Fourier transform `f̂(κ) = (1 + |κ|²)^{-s/2} φ(κ)`. -/
def PhaseHs (_s : ℕ) : Type := hermitianL2Phase

noncomputable instance (s : ℕ) : NormedAddCommGroup (PhaseHs s) :=
  inferInstanceAs (NormedAddCommGroup hermitianL2Phase)

noncomputable instance (s : ℕ) : InnerProductSpace ℝ (PhaseHs s) :=
  inferInstanceAs (InnerProductSpace ℝ hermitianL2Phase)

/-- The function `φ ∈ L²(ℝ⁶; ℂ)` that represents an element of `H^s(ℝ⁶)`. -/
noncomputable def PhaseHs.symbol {s : ℕ} (f : PhaseHs s) : Phase → ℂ :=
  (Subtype.val f : Lp ℂ 2 (volume : Measure Phase))

/-- `κ · z` on `ℝ⁶`. -/
def phaseDot (κ z : Phase) : ℝ := dot3 κ.1 z.1 + dot3 κ.2 z.2

/-- The value at `z = (x, v)` of an element of `H^s(ℝ⁶)`, by Fourier inversion:
`f(z) = (2π)^{-3} ∫ e^{i κ·z} (1 + |κ|²)^{-s/2} φ(κ) dκ`. For `s ≥ 4` the integral converges. -/
noncomputable def PhaseHs.eval {s : ℕ} (f : PhaseHs s) (z : Phase) : ℝ :=
  (2 * Real.pi) ^ (-(3 : ℝ)) *
    (∫ κ : Phase, Complex.exp (Complex.I * (phaseDot κ z : ℂ)) *
      (((1 + phaseDot κ κ) ^ (-((s : ℝ) / 2)) : ℝ) : ℂ) * f.symbol κ).re

/-! ### Dirac masses -/

lemma continuous_dot3 (x : Vec3) : Continuous fun k : Vec3 => dot3 k x := by
  unfold dot3; fun_prop

lemma continuous_normSq3 : Continuous normSq3 := by
  unfold normSq3 dot3; fun_prop

lemma norm_sq_le_normSq3 (k : Vec3) : ‖k‖ ^ 2 ≤ normSq3 k := by
  have h : ‖k‖ ≤ Real.sqrt (normSq3 k) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    refine Real.le_sqrt_of_sq_le ?_
    have : k i ^ 2 ≤ ∑ j : Fin 3, k j * k j := by
      have := Finset.single_le_sum (f := fun j : Fin 3 => k j * k j) (fun j _ => mul_self_nonneg _)
        (Finset.mem_univ i)
      simpa [sq] using this
    simpa [normSq3, dot3] using this
  have h0 : 0 ≤ normSq3 k := by
    unfold normSq3 dot3; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  calc ‖k‖ ^ 2 ≤ Real.sqrt (normSq3 k) ^ 2 := by gcongr
    _ = normSq3 k := Real.sq_sqrt h0

lemma normSq3_nonneg' (k : Vec3) : 0 ≤ normSq3 k := (sq_nonneg _).trans (norm_sq_le_normSq3 k)

lemma norm_sq_le_phaseDot (κ : Phase) : ‖κ‖ ^ 2 ≤ phaseDot κ κ := by
  have h1 := norm_sq_le_normSq3 κ.1
  have h2 := norm_sq_le_normSq3 κ.2
  have h3 := normSq3_nonneg' κ.1
  have h4 := normSq3_nonneg' κ.2
  rw [Prod.norm_def]
  change _ ≤ normSq3 κ.1 + normSq3 κ.2
  rcases max_cases ‖κ.1‖ ‖κ.2‖ with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith

/-- A weight `(1 + q)^{-s/2}` with `q(k) ≥ |k|²` times a phase is square integrable when `2 s > dim`. -/
lemma memLp_bracket_phase {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure] {q p : V → ℝ}
    (hq : Continuous q) (hp : Continuous p) (hle : ∀ k, ‖k‖ ^ 2 ≤ q k) (c : ℝ) {s : ℕ}
    (hs : Module.finrank ℝ V < 2 * s) :
    MemLp (fun k => (c : ℂ) * (((1 + q k) ^ (-((s : ℝ) / 2)) : ℝ) : ℂ) *
      Complex.exp (-(Complex.I * (p k : ℂ)))) 2 μ := by
  have hq0 : ∀ k, 0 < 1 + q k := fun k => by nlinarith [hle k, sq_nonneg ‖k‖]
  have hcont : Continuous fun k => (c : ℂ) * (((1 + q k) ^ (-((s : ℝ) / 2)) : ℝ) : ℂ) *
      Complex.exp (-(Complex.I * (p k : ℂ))) := by
    have h1 : Continuous fun k => (1 + q k) ^ (-((s : ℝ) / 2)) :=
      (continuous_const.add hq).rpow_const fun k => Or.inl (hq0 k).ne'
    fun_prop
  refine (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).2 ?_
  have hint := (integrable_rpow_neg_one_add_norm_sq (E := V) (μ := μ) (r := (2 * s : ℕ))
    (by exact_mod_cast hs)).const_mul (c ^ 2)
  refine hint.mono' (hcont.norm.pow 2).aestronglyMeasurable (Filter.Eventually.of_forall fun k => ?_)
  have hexp : ‖Complex.exp (-(Complex.I * (p k : ℂ)))‖ = 1 := by
    rw [Complex.norm_exp]; simp
  have hb : 0 < 1 + ‖k‖ ^ 2 := by positivity
  rw [Real.norm_of_nonneg (by positivity), norm_mul, norm_mul, hexp, mul_one, mul_pow,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.norm_of_nonneg (Real.rpow_nonneg (hq0 k).le _),
    ← Real.rpow_natCast ((1 + q k) ^ (-((s : ℝ) / 2))) 2, ← Real.rpow_mul (hq0 k).le]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg c)
  have he : (-((s : ℝ) / 2)) * ((2 : ℕ) : ℝ) = -((2 * s : ℕ) : ℝ) / 2 := by push_cast; ring
  rw [he]
  refine Real.rpow_le_rpow_of_nonpos hb (by linarith [hle k]) ?_
  have : (0 : ℝ) ≤ ((2 * s : ℕ) : ℝ) := Nat.cast_nonneg _
  linarith

/-- Symbol of the Dirac mass at `x ∈ ℝ³` in `H⁻ˢ(ℝ³)`. -/
noncomputable def diracSymbol (s : ℕ) (x k : Vec3) : ℂ :=
  (((2 * Real.pi) ^ (-((3 : ℝ) / 2)) : ℝ) : ℂ) * (((1 + normSq3 k) ^ (-((s : ℝ) / 2)) : ℝ) : ℂ) *
    Complex.exp (-(Complex.I * (dot3 k x : ℂ)))

lemma memLp_diracSymbol {s : ℕ} (hs : 2 ≤ s) (x : Vec3) : MemLp (diracSymbol s x) 2 volume :=
  memLp_bracket_phase volume continuous_normSq3 (continuous_dot3 x) norm_sq_le_normSq3 _
    (by simp; omega)

/-- The Dirac mass `δ_x` as an element of `H⁻ˢ(ℝ³)`, `s ≥ 2`. -/
noncomputable def dirac3 {s : ℕ} (hs : 2 ≤ s) (x : Vec3) : Hs s :=
  ⟨(memLp_diracSymbol hs x).toLp _, by
    have h := (memLp_diracSymbol hs x).coeFn_toLp
    have h' := (Measure.measurePreserving_neg (volume : Measure Vec3)).quasiMeasurePreserving.ae h
    change ∀ᵐ k : Vec3, _
    filter_upwards [h, h'] with k h1 h2
    rw [h1, h2]
    simp only [diracSymbol, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_neg, Complex.conj_I]
    have e1 : normSq3 (-k) = normSq3 k := by simp [normSq3, dot3]
    have e2 : dot3 (-k) x = -dot3 k x := by simp [dot3]
    rw [e1, e2]
    push_cast
    ring_nf⟩

/-- Symbol of the Dirac mass at `z ∈ ℝ⁶` in `H⁻ˢ(ℝ⁶)`. -/
noncomputable def phaseDiracSymbol (s : ℕ) (z κ : Phase) : ℂ :=
  (((2 * Real.pi) ^ (-(3 : ℝ)) : ℝ) : ℂ) * (((1 + phaseDot κ κ) ^ (-((s : ℝ) / 2)) : ℝ) : ℂ) *
    Complex.exp (-(Complex.I * (phaseDot κ z : ℂ)))

lemma memLp_phaseDiracSymbol {s : ℕ} (hs : 4 ≤ s) (z : Phase) :
    MemLp (phaseDiracSymbol s z) 2 volume := by
  refine memLp_bracket_phase volume ?_ ?_ norm_sq_le_phaseDot _ (by simp; omega)
  · unfold phaseDot dot3; fun_prop
  · unfold phaseDot dot3; fun_prop

/-- The Dirac mass `δ_z` as an element of `H⁻ˢ(ℝ⁶)`, `s ≥ 4`. -/
noncomputable def phaseDirac {s : ℕ} (hs : 4 ≤ s) (z : Phase) : PhaseHs s :=
  ⟨(memLp_phaseDiracSymbol hs z).toLp _, by
    have h := (memLp_phaseDiracSymbol hs z).coeFn_toLp
    have h' := (Measure.measurePreserving_neg (volume : Measure Phase)).quasiMeasurePreserving.ae h
    change ∀ᵐ κ : Phase, _
    filter_upwards [h, h'] with κ h1 h2
    rw [h1, h2]
    simp only [phaseDiracSymbol, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_neg,
      Complex.conj_I]
    have e1 : phaseDot (-κ) (-κ) = phaseDot κ κ := by simp [phaseDot, dot3]
    have e2 : phaseDot (-κ) z = -phaseDot κ z := by simp [phaseDot, dot3]; ring
    rw [e1, e2]
    push_cast
    ring_nf⟩

/-- `δ_x` acts on `f ∈ H^s(ℝ³)` by evaluation at `x`. -/
theorem inner_dirac {s : ℕ} (hs : 2 ≤ s) (x : Vec3) (f : Hs s) : ⟪dirac3 hs x, f⟫_ℝ = f.eval x := by
  have h1 : ⟪dirac3 hs x, f⟫_ℝ =
      ⟪(memLp_diracSymbol hs x).toLp _, (Subtype.val f : Lp ℂ 2 (volume : Measure Vec3))⟫_ℝ :=
    Submodule.coe_inner hermitianL2 (dirac3 hs x) f
  have hint : Integrable fun k => starRingEnd ℂ (diracSymbol s x k) * f.symbol k :=
    (memLp_diracSymbol hs x).star.integrable_mul (Lp.memLp _)
  rw [h1, L2.inner_def, Hs.eval, ← Complex.re_ofReal_mul, ← integral_const_mul]
  have h2 : ∀ᵐ k : Vec3, ⟪(memLp_diracSymbol hs x).toLp (diracSymbol s x) k, f.symbol k⟫_ℝ =
      (starRingEnd ℂ (diracSymbol s x k) * f.symbol k).re := by
    filter_upwards [(memLp_diracSymbol hs x).coeFn_toLp] with k hk
    rw [hk, Complex.inner, mul_comm]
  refine (integral_congr_ae h2).trans ((integral_re hint).trans ?_)
  refine congrArg Complex.re (integral_congr_ae (Filter.Eventually.of_forall fun k => ?_))
  simp only [diracSymbol, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_neg, Complex.conj_I]
  ring_nf

/-- `δ_z` acts on `f ∈ H^s(ℝ⁶)` by evaluation at `z`. -/
theorem inner_phaseDirac {s : ℕ} (hs : 4 ≤ s) (z : Phase) (f : PhaseHs s) :
    ⟪phaseDirac hs z, f⟫_ℝ = f.eval z := by
  have h1 : ⟪phaseDirac hs z, f⟫_ℝ =
      ⟪(memLp_phaseDiracSymbol hs z).toLp _,
        (Subtype.val f : Lp ℂ 2 (volume : Measure Phase))⟫_ℝ :=
    Submodule.coe_inner hermitianL2Phase (phaseDirac hs z) f
  have hint : Integrable fun κ => starRingEnd ℂ (phaseDiracSymbol s z κ) * f.symbol κ :=
    (memLp_phaseDiracSymbol hs z).star.integrable_mul (Lp.memLp _)
  rw [h1, L2.inner_def, PhaseHs.eval, ← Complex.re_ofReal_mul, ← integral_const_mul]
  have h2 : ∀ᵐ κ : Phase, ⟪(memLp_phaseDiracSymbol hs z).toLp (phaseDiracSymbol s z) κ, f.symbol κ⟫_ℝ =
      (starRingEnd ℂ (phaseDiracSymbol s z κ) * f.symbol κ).re := by
    filter_upwards [(memLp_phaseDiracSymbol hs z).coeFn_toLp] with κ hκ
    rw [hκ, Complex.inner, mul_comm]
  refine (integral_congr_ae h2).trans ((integral_re hint).trans ?_)
  refine congrArg Complex.re (integral_congr_ae (Filter.Eventually.of_forall fun κ => ?_))
  simp only [phaseDiracSymbol, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_neg, Complex.conj_I]
  ring_nf

/-! ### The tests and the observable -/

/-- The tests of (2.2): smooth functions with `|φ| + |∇_x φ| ≤ C (1 + |v|)²` and
`sup_{|x| > R, v} |φ(x, v)| / (1 + |v|)² → 0` as `R → ∞`. -/
structure IsFieldTest (φ : Phase → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  growth : ∃ C : ℝ, ∀ x v : Vec3,
    |φ (x, v)| + ‖fderiv ℝ (fun y : Vec3 => φ (y, v)) x‖ ≤ C * (1 + norm3 v) ^ 2
  decay : ∀ δ : ℝ, 0 < δ → ∃ R : ℝ, ∀ x v : Vec3, R < norm3 x → |φ (x, v)| ≤ δ * (1 + norm3 v) ^ 2

/-- The five velocity moments `χ(v) = (1, v₁, v₂, v₃, |v|²)`. -/
noncomputable def velocityMoment (v : Vec3) : Fin 5 → ℝ := ![1, v 0, v 1, v 2, normSq3 v]

/-- The Hilbert space `𝓗 = H⁻⁵(ℝ⁶) ⊕ H⁻³(ℝ³)⁵ ⊕ ℝᵇ`. -/
abbrev KineticSpace (b : ℕ) : Type :=
  WithLp 2 (PhaseHs 5 × WithLp 2 (PiLp 2 (fun _ : Fin 5 => Hs 3) × EuclideanSpace ℝ (Fin b)))

/-- The element `(g, w, c)` of `𝓗`. -/
noncomputable def KineticSpace.mk {b : ℕ} (g : PhaseHs 5) (w : Fin 5 → Hs 3) (c : Fin b → ℝ) :
    KineticSpace b :=
  WithLp.toLp 2 (g, WithLp.toLp 2 (WithLp.toLp 2 w, WithLp.toLp 2 c))

/-- The observable `Ψ(z) = (δ_z, χ(v) δ_x, (φ_j(z))_j)` with values in `𝓗`. -/
noncomputable def kineticObservable {b : ℕ} (φ : Fin b → Phase → ℝ) (z : Phase) : KineticSpace b :=
  KineticSpace.mk (phaseDirac (by norm_num) z)
    (fun j => velocityMoment z.2 j • dirac3 (by norm_num) z.1) (fun j => φ j z)

/-- The scalar test `g(x, v) + ∑_j χ_j(v) w_j(x) + ∑_j c_j φ_j(x, v)` that belongs to a test
`(g, w, c) ∈ H⁵(ℝ⁶) ⊕ H³(ℝ³)⁵ ⊕ ℝᵇ` of `𝓗`. -/
noncomputable def kineticTestFn {b : ℕ} (φ : Fin b → Phase → ℝ) (g : PhaseHs 5) (w : Fin 5 → Hs 3)
    (c : Fin b → ℝ) (z : Phase) : ℝ :=
  g.eval z + ∑ j, velocityMoment z.2 j * (w j).eval z.1 + ∑ j, c j * φ j z

/-- The observable `Ψ`, tested with `(g, w, c)`. -/
theorem inner_kineticObservable {b : ℕ} (φ : Fin b → Phase → ℝ) (g : PhaseHs 5) (w : Fin 5 → Hs 3)
    (c : Fin b → ℝ) (z : Phase) :
    ⟪kineticObservable φ z, KineticSpace.mk g w c⟫_ℝ = kineticTestFn φ g w c z := by
  simp only [kineticObservable, KineticSpace.mk, WithLp.prod_inner_apply, PiLp.inner_apply,
    inner_phaseDirac, inner_smul_left, inner_dirac, kineticTestFn]
  simp [add_assoc]

end HardSphereFluctuations
