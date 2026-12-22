-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.EnergySolution
public import HardSphereFluctuations.Defs.FluctuatingFluid
public import HardSphereFluctuations.Lemma62.AdjointEnergyAssembly_Part2
public import HardSphereFluctuations.Proofs.Background.Setting
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Algebra.Module.TransferInstance

@[expose] public section

/-!
# The setting of the proof of Theorem 6.1

Both fields are families in one Hilbert space `FieldSpace = L²(dx dv) × L²(dr dx dv dv_* dω)`. The feature of
the kinetic field at `(t, f)` is `(√F₀ h₀, 𝟏_{r < t} √(B F_r F_{r*} / 2) Δh_r / κ)`, that of the fluid is
`(√M h₀, 𝟏_{r < t} √(B M M_* / 2) Δχ_r)`. Covariances are inner products, so one isonormal process gives a
coupling, and the distance of the features is the root mean square error.
-/

namespace HardSphereFluctuations.Proofs.Fluctuation

open scoped BigOperators ENNReal
open MeasureTheory Set
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Assembly

/-! ### Linear structure and size of tests -/

/-- The pair of a test as an element of a product of vector spaces. -/
def testEquiv : FluidTest ≃ (Fin 3 → SchwartzMap Vec3 ℝ) × SchwartzMap Vec3 ℝ where
  toFun f := (f.vel, f.temp)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance : AddCommGroup FluidTest := testEquiv.addCommGroup

noncomputable instance : Module ℝ FluidTest := AddEquiv.module ℝ testEquiv.addEquiv

/-- `N₅(f)`: the norm of the pair `(w, φ)` in `H⁵(ℝ³)`. The projection `ℙ` does not increase it. -/
noncomputable def testNorm5 (f : FluidTest) : ℝ :=
  Real.sqrt (∑ i : Fin 4, (2 * Real.pi) ^ (-(3 : ℝ)) *
    ∫ k : Vec3, (1 + normSq3 k) ^ 5 * ‖fourierTransform3D (fun x => f.component i x) k‖ ^ 2)

/-- `f` lies in `H^n(ℝ³)` with a norm of at most `C`. -/
def SobolevSize (n : ℕ) (f : Vec3 → ℝ) (C : ℝ) : Prop :=
  ∃ r : Hs n, (∀ x : Vec3, r.eval x = f x) ∧ ‖r‖ ≤ C

/-- All four components of `(w, φ)` lie in `H^n(ℝ³)` with norms of at most `C`. -/
def PairSize (n : ℕ) (w : Vec3 → Vec3) (φ : Vec3 → ℝ) (C : ℝ) : Prop :=
  (∀ i : Fin 3, SobolevSize n (fun x => w x i) C) ∧ SobolevSize n φ C

/-- `(w, φ)` lies in the Sobolev spaces of all orders and `w` is solenoidal. -/
def IsSmoothPair (w : Vec3 → Vec3) (φ : Vec3 → ℝ) : Prop :=
  (∀ n : ℕ, ∃ C : ℝ, PairSize n w φ C) ∧ ∀ x : Vec3, ∑ i : Fin 3, gradScalar3D (fun y => w y i) x i = 0

/-! ### The background and the energy estimate -/

/-- The background with all constants equal to `B`: the properties of Lemma 6.2 and (6.1). -/
def IsCloseBackground (T B κ : ℝ) (u : ℝ → Vec3 → Vec3) (θ : ℝ → Vec3 → ℝ)
    (F g : ℝ → Vec3 → Vec3 → ℝ) : Prop :=
  IsTheorem41Background T B B κ F g ∧
    ∀ t ∈ Icc 0 T, ∀ x v : Vec3,
      (1 + norm3 v) ^ 4 * |g t x v - halfMaxwellian v * hydroAmplitude (u t x) (θ t x) v| ≤ B * κ ∧
      ∀ j : Fin 3, (1 + norm3 v) ^ 4 * |gradX (g t) j x v -
        halfMaxwellian v * gradX (fun y w => hydroAmplitude (u t y) (θ t y) w) j x v| ≤ B * κ

/-- The estimate (6.8) of Lemma 6.2 for all backgrounds with the constant `B` and all `κ ≤ κ₀`. -/
def EnergyEstimate (T B δ κ₀ C : ℝ) : Prop :=
  ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∀ F g : ℝ → Vec3 → Vec3 → ℝ, IsTheorem41Background T B B κ F g →
    ∀ t : ℝ, 0 < t → t ≤ T → ∀ (f : Vec3 → Vec3 → ℝ) (R h : ℝ → Vec3 → Vec3 → ℝ),
      Measurable (Function.uncurry f) → IsMeasurableOn t R → IsEnergySolution κ t δ F f R h →
      (⨆ s ∈ Icc (0 : ℝ) t, adjointEnergy δ (h s)) +
          ENNReal.ofReal (κ ^ 2)⁻¹ * ∫⁻ s in Icc (0 : ℝ) t, adjointDissipation δ (h s) ≤
        ENNReal.ofReal C * (adjointEnergy δ f + adjointSourceCost κ t R)

/-! ### The Hilbert space of features -/

/-- The measure `dx dv dv_* dω`. -/
noncomputable abbrev collisionVol : Measure ((Vec3 × Vec3) × (Vec3 × UnitSphere3)) :=
  phaseVol.prod ((volume : Measure Vec3).prod sphereMeasure3)

/-- The measure `dr dx dv dv_* dω`. -/
noncomputable abbrev noiseVol : Measure (ℝ × ((Vec3 × Vec3) × (Vec3 × UnitSphere3))) :=
  (volume : Measure ℝ).prod collisionVol

/-- The common Hilbert space of the initial data and the noise. -/
abbrev FieldSpace := WithLp 2 (Lp ℝ 2 phaseVol × Lp ℝ 2 noiseVol)

instance sphereMeasure3_isFinite : IsFiniteMeasure sphereMeasure3 := by
  unfold sphereMeasure3; infer_instance

instance collisionVol_sFinite : SFinite collisionVol := by
  have h : SFinite ((volume : Measure Vec3).prod sphereMeasure3) := inferInstance
  exact Measure.prod.instSFinite

instance : SecondCountableTopology FieldSpace := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  have : SecondCountableTopology (Lp ℝ 2 phaseVol) := Lp.SecondCountableTopology
  have : SecondCountableTopology (Lp ℝ 2 noiseVol) := Lp.SecondCountableTopology
  infer_instance

open Classical in
/-- The class of `f` in `L²`, and `0` if `f` is not square integrable. -/
noncomputable def toL2 {α : Type*} [MeasurableSpace α] (m : Measure α) (f : α → ℝ) : Lp ℝ 2 m :=
  if h : MemLp f 2 m then h.toLp f else 0

/-- `√F₀ h₀` on phase space. -/
noncomputable def initialIntegrand (F₀ h₀ : Vec3 → Vec3 → ℝ) (z : Vec3 × Vec3) : ℝ :=
  Real.sqrt (F₀ z.1 z.2) * h₀ z.1 z.2

/-- `𝟏_{0 < r < t} √(B F_r F_{r*} / 2) Δh_r` on `(r, (x, v), (v_*, ω))`. -/
noncomputable def noiseIntegrand (F h : ℝ → Vec3 → Vec3 → ℝ) (t : ℝ)
    (q : ℝ × ((Vec3 × Vec3) × (Vec3 × UnitSphere3))) : ℝ :=
  (Ioo (0 : ℝ) t).indicator (fun r =>
    Real.sqrt (collisionKernelB q.2.1.2 q.2.2.1 (WithLp.ofLp q.2.2.2.1) *
      F r q.2.1.1 q.2.1.2 * F r q.2.1.1 q.2.2.1 / 2) *
      pairDiff (h r q.2.1.1) q.2.1.2 q.2.2.1 (WithLp.ofLp q.2.2.2.1)) q.1

/-- The feature with the density `F`, the initial value `h₀` and the noise test `h` up to time `t`. -/
noncomputable def fieldFeature (F : ℝ → Vec3 → Vec3 → ℝ) (h₀ : Vec3 → Vec3 → ℝ)
    (h : ℝ → Vec3 → Vec3 → ℝ) (t : ℝ) : FieldSpace :=
  WithLp.toLp 2 (toL2 phaseVol (initialIntegrand (F 0) h₀), toL2 noiseVol (noiseIntegrand F h t))

/-- The feature of `Z^κ_t(f)`. -/
noncomputable def kineticFeature (κ : ℝ) (F : ℝ → Vec3 → Vec3 → ℝ) (t : ℝ) (f : Vec3 → Vec3 → ℝ) :
    FieldSpace :=
  fieldFeature F (mildEvolution κ F t f 0) (fun r x v => κ⁻¹ * mildEvolution κ F t f r x v) t

/-! ### The terms of the expansion of the backward solution -/

/-- The corrector `L⁻¹(G : A + J · ψ / c)` in the velocity, from `χA = √M L⁻¹A` and `χJ = √M L⁻¹J`. -/
noncomputable def correctorVel (χA : Fin 3 → Fin 3 → Vec3 → ℝ) (χJ : Fin 3 → Vec3 → ℝ)
    (G : Fin 3 → Fin 3 → ℝ) (ψ : Vec3) (v : Vec3) : ℝ :=
  (Real.sqrt (unitMaxwellian v))⁻¹ *
    (∑ i : Fin 3, ∑ j : Fin 3, G i j * χA i j v + ∑ i : Fin 3, ψ i / thermalHeatCapacity * χJ i v)

/-- The leading term `h₀(s) = H(w_s, φ_s)`. -/
noncomputable def leadingTerm (z : BackwardPair) (s : ℝ) (x v : Vec3) : ℝ :=
  hydroTest (z.w s x) (z.φ s x) v

/-- The microscopic corrector `χ = L⁻¹(v · ∇ₓ h₀)`. -/
noncomputable def microTerm (χA : Fin 3 → Fin 3 → Vec3 → ℝ) (χJ : Fin 3 → Vec3 → ℝ) (z : BackwardPair)
    (s : ℝ) (x v : Vec3) : ℝ :=
  correctorVel χA χJ (fun i j => gradScalar3D (fun y => z.w s y i) x j) (gradScalar3D (z.φ s) x) v

/-- An acoustic corrector: `q - v · (D ∇φ + u φ) / c`. It satisfies `P (v · ∇ₓ p) = -R₀` for the invariant residual
`R₀`, and it needs no inverse of the acoustic symbol besides the pressure `q`. -/
noncomputable def acousticTerm (D : ℝ) (u : ℝ → Vec3 → Vec3) (z : BackwardPair) (s : ℝ) (x v : Vec3) : ℝ :=
  z.q s x - 1 / thermalHeatCapacity *
    ∑ i : Fin 3, v i * (D * gradScalar3D (z.φ s) x i + u s x i * z.φ s x)

/-- The approximate backward solution `h₀ + κ (χ + p_ac)`. -/
noncomputable def approxTerm (κ D : ℝ) (u : ℝ → Vec3 → Vec3) (χA : Fin 3 → Fin 3 → Vec3 → ℝ)
    (χJ : Fin 3 → Vec3 → ℝ) (z : BackwardPair) (s : ℝ) (x v : Vec3) : ℝ :=
  leadingTerm z s x v + κ * (microTerm χA χJ z s x v + acousticTerm D u z s x v)

/-- The feature of a backward solution `z` on `[0, t]`. -/
noncomputable def pairFeature (χA : Fin 3 → Fin 3 → Vec3 → ℝ) (χJ : Fin 3 → Vec3 → ℝ) (z : BackwardPair)
    (t : ℝ) : FieldSpace :=
  fieldFeature (fun _ _ v => unitMaxwellian v) (leadingTerm z 0) (microTerm χA χJ z) t

/-- The feature of `U_t(w) + Θ_t(φ)`. -/
noncomputable def fluidFeature (χA : Fin 3 → Fin 3 → Vec3 → ℝ) (χJ : Fin 3 → Vec3 → ℝ) (ν D : ℝ)
    (u : ℝ → Vec3 → Vec3) (θ : ℝ → Vec3 → ℝ) (t : ℝ) (f : FluidTest) : FieldSpace :=
  pairFeature χA χJ (backwardFluid ν D u θ t f) t

/-! ### What the probabilistic part needs -/

/-- `G t f` is linear in the test, bounded by `A N₅(f)` and has increments of at most `A N₅(f) |t - s|^{1/2}`. -/
structure IsHermiteFeature {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℝ K] (T A : ℝ)
    (G : ℝ → FluidTest → K) : Prop where
  add : ∀ t ∈ Icc 0 T, ∀ f g : FluidTest, G t (f + g) = G t f + G t g
  smul : ∀ t ∈ Icc 0 T, ∀ (a : ℝ) (f : FluidTest), G t (a • f) = a • G t f
  bound : ∀ t ∈ Icc 0 T, ∀ f : FluidTest, ‖G t f‖ ≤ A * testNorm5 f
  increment : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ∀ f : FluidTest,
    ‖G t f - G s f‖ ≤ A * testNorm5 f * Real.sqrt |t - s|

/-- The increments of `b` are independent parts of variance `σ² (t - s)` up to an error of `A (t - s)`. -/
def HasBrownianPart {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℝ K] (T σ A : ℝ) (b : ℝ → K) :
    Prop :=
  ∃ β : ℝ → ℝ → K, ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
    ‖b t - b s - β s t‖ ≤ A * (t - s) ∧ ‖β s t‖ ^ 2 = σ ^ 2 * (t - s) ∧
    ∀ s' t' : ℝ, 0 ≤ s' → s' ≤ t' → t' ≤ s → inner ℝ (β s' t') (β s t) = 0

lemma testNorm5_nonneg (f : FluidTest) : 0 ≤ testNorm5 f := Real.sqrt_nonneg _

lemma IsHermiteFeature.mono {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℝ K] {T A A' : ℝ}
    {G : ℝ → FluidTest → K} (h : IsHermiteFeature T A G) (hA : A ≤ A') : IsHermiteFeature T A' G where
  add := h.add
  smul := h.smul
  bound t ht f := (h.bound t ht f).trans (mul_le_mul_of_nonneg_right hA (testNorm5_nonneg f))
  increment s hs t ht f := (h.increment s hs t ht f).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA (testNorm5_nonneg f)) (Real.sqrt_nonneg _))

lemma HasBrownianPart.mono {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℝ K] {T σ A A' : ℝ}
    {b : ℝ → K} (h : HasBrownianPart T σ A b) (hA : A ≤ A') : HasBrownianPart T σ A' b := by
  obtain ⟨β, hβ⟩ := h
  exact ⟨β, fun s t h0 hst hT => ⟨(hβ s t h0 hst hT).1.trans
    (mul_le_mul_of_nonneg_right hA (sub_nonneg.mpr hst)), (hβ s t h0 hst hT).2⟩⟩

end HardSphereFluctuations.Proofs.Fluctuation
