-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Setting
public import HardSphereFluctuations.Proofs.Background.SobolevAlgebra
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

@[expose] public section

/-!
# The concrete observable `Ψ` with values in `𝓗`

`x ↦ δ_x` is bounded and Lipschitz with values in `H⁻³(ℝ³)`, because `∫ |k|² (1 + |k|²)⁻³ dk < ∞` on `ℝ³`.
`z ↦ δ_z` is bounded and Lipschitz with values in `H⁻⁵(ℝ⁶)`, because `∫ |κ|² (1 + |κ|²)⁻⁵ dκ < ∞` on `ℝ⁶`.
The functions in `H³(ℝ³)` and `H⁵(ℝ⁶)` have integrable Fourier transforms, so they vanish at infinity by the
lemma of Riemann and Lebesgue.
-/

namespace HardSphereFluctuations.Proofs.Kinetic

open scoped BigOperators ENNReal Topology InnerProductSpace
open MeasureTheory Set Filter

/-! ### Completeness and separability -/

theorem isClosed_hermitianL2Phase :
    IsClosed (hermitianL2Phase : Set (Lp ℂ 2 (volume : Measure Phase))) := by
  have hneg := Measure.measurePreserving_neg (volume : Measure Phase)
  have hset : (hermitianL2Phase : Set (Lp ℂ 2 (volume : Measure Phase))) =
      {φ | Lp.compMeasurePreserving (fun κ : Phase => -κ) hneg φ =
        Background.conjR.compLpL 2 volume φ} := by
    ext φ
    have h1 := Lp.coeFn_compMeasurePreserving φ hneg
    have h2 := Background.conjR.coeFn_compLpL (p := 2) (μ := (volume : Measure Phase)) φ
    constructor
    · intro hφ
      refine Lp.ext ?_
      filter_upwards [h1, h2, hφ] with κ e1 e2 e3
      rw [e1, e2]
      exact e3
    · intro hφ
      have h3 : (Lp.compMeasurePreserving (fun κ : Phase => -κ) hneg φ : Phase → ℂ) =ᵐ[volume]
          (Background.conjR.compLpL 2 volume φ : Phase → ℂ) := by rw [show _ = _ from hφ]
      change ∀ᵐ κ : Phase, φ (-κ) = starRingEnd ℂ (φ κ)
      filter_upwards [h1, h2, h3] with κ e1 e2 e3
      rw [e1, e2] at e3
      exact e3
  rw [hset]
  exact isClosed_eq (Lp.isometry_compMeasurePreserving hneg).continuous
    (Background.conjR.compLpL 2 volume).continuous

theorem isClosed_hermitianL2_space :
    IsClosed (hermitianL2 : Set (Lp ℂ 2 (volume : Measure Vec3))) :=
  Background.isClosed_hermitianL2

instance completeSpace_phaseHs (s : ℕ) : CompleteSpace (PhaseHs s) :=
  isClosed_hermitianL2Phase.completeSpace_coe

instance secondCountable_phaseHs (s : ℕ) : SecondCountableTopology (PhaseHs s) :=
  haveI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  haveI : SecondCountableTopology (Lp ℂ 2 (volume : Measure Phase)) := Lp.SecondCountableTopology
  inferInstanceAs (SecondCountableTopology hermitianL2Phase)

namespace ObservableAux

/-! ### The symbols of Dirac masses on a general space -/

section Symbol

/-- The symbol `c (1 + q(k))^{-s/2} e^{-i p(k)}`. -/
noncomputable def bracketPhase {V : Type*} (q p : V → ℝ) (c : ℝ) (s : ℕ) (k : V) : ℂ :=
  (c : ℂ) * (((1 + q k) ^ (-((s : ℝ) / 2)) : ℝ) : ℂ) * Complex.exp (-(Complex.I * (p k : ℂ)))

lemma norm_exp_neg_I_mul (a : ℝ) : ‖Complex.exp (-(Complex.I * (a : ℂ)))‖ = 1 := by
  rw [Complex.norm_exp]; simp

lemma norm_exp_neg_I_sub_le (a b : ℝ) :
    ‖Complex.exp (-(Complex.I * (a : ℂ))) - Complex.exp (-(Complex.I * (b : ℂ)))‖ ≤ |a - b| := by
  have h : Complex.exp (-(Complex.I * (a : ℂ))) - Complex.exp (-(Complex.I * (b : ℂ))) =
      Complex.exp (-(Complex.I * (b : ℂ))) * (Complex.exp (Complex.I * ((b - a : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    push_cast
    ring
  rw [h, norm_mul, norm_exp_neg_I_mul, one_mul, abs_sub_comm]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

variable {V : Type*} [NormedAddCommGroup V] {q p p' : V → ℝ} {c : ℝ} {s : ℕ}

lemma one_add_pos (hle : ∀ k, ‖k‖ ^ 2 ≤ q k) (k : V) : 0 < 1 + q k := by
  nlinarith [hle k, sq_nonneg ‖k‖]

lemma norm_bracketPhase (hle : ∀ k, ‖k‖ ^ 2 ≤ q k) (k : V) :
    ‖bracketPhase q p c s k‖ = |c| * (1 + q k) ^ (-((s : ℝ) / 2)) := by
  rw [bracketPhase, norm_mul, norm_mul, norm_exp_neg_I_mul, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg (one_add_pos hle k).le _)]

/-- One power of `|k|` costs one order of the weight. -/
lemma bracket_succ_mul_norm_le (hle : ∀ k, ‖k‖ ^ 2 ≤ q k) (k : V) :
    (1 + q k) ^ (-(((s + 1 : ℕ) : ℝ) / 2)) * ‖k‖ ≤ (1 + q k) ^ (-((s : ℝ) / 2)) := by
  have h0 := one_add_pos hle k
  have h1 : (1 + q k) ^ (-(((s + 1 : ℕ) : ℝ) / 2)) =
      (1 + q k) ^ (-((s : ℝ) / 2)) * (Real.sqrt (1 + q k))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h0.le, ← Real.rpow_add h0]
    congr 1
    push_cast
    ring
  have h2 : ‖k‖ ≤ Real.sqrt (1 + q k) := Real.le_sqrt_of_sq_le (by linarith [hle k])
  have h3 : (Real.sqrt (1 + q k))⁻¹ * ‖k‖ ≤ 1 := by
    rw [inv_mul_eq_div]
    exact div_le_one_of_le₀ h2 (Real.sqrt_nonneg _)
  rw [h1, mul_assoc]
  exact mul_le_of_le_one_right (Real.rpow_nonneg h0.le _) h3

lemma norm_bracketPhase_sub_le (hle : ∀ k, ‖k‖ ^ 2 ≤ q k) {D : ℝ} (hD : ∀ k, |p k - p' k| ≤ D * ‖k‖)
    (hD0 : 0 ≤ D) (p₀ : V → ℝ) (k : V) :
    ‖bracketPhase q p c (s + 1) k - bracketPhase q p' c (s + 1) k‖ ≤ D * ‖bracketPhase q p₀ c s k‖ := by
  have h0 := Real.rpow_nonneg (one_add_pos hle k).le (-(((s + 1 : ℕ) : ℝ) / 2))
  rw [norm_bracketPhase hle, bracketPhase, bracketPhase, ← mul_sub, norm_mul, norm_mul, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg h0]
  calc |c| * (1 + q k) ^ (-(((s + 1 : ℕ) : ℝ) / 2)) *
        ‖Complex.exp (-(Complex.I * (p k : ℂ))) - Complex.exp (-(Complex.I * (p' k : ℂ)))‖
      ≤ |c| * (1 + q k) ^ (-(((s + 1 : ℕ) : ℝ) / 2)) * (D * ‖k‖) := by
        gcongr
        exact (norm_exp_neg_I_sub_le _ _).trans (hD k)
    _ = D * (|c| * ((1 + q k) ^ (-(((s + 1 : ℕ) : ℝ) / 2)) * ‖k‖)) := by ring
    _ ≤ D * (|c| * (1 + q k) ^ (-((s : ℝ) / 2))) := by
        gcongr
        exact bracket_succ_mul_norm_le hle k

lemma norm_toLp_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℂ} (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) {D : ℝ} (h : ∀ k, ‖f k‖ ≤ D * ‖g k‖) : ‖hf.toLp f‖ ≤ D * ‖hg.toLp g‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with k h1 h2
  rw [h1, h2]
  exact h k

variable [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {μ : Measure V}
  [μ.IsAddHaarMeasure]

/-- The symbols `c (1 + q)^{-(s+1)/2} e^{-i p}` are bounded in `L²`, and Lipschitz in the phase `p`. -/
lemma exists_bracketPhase_bound (hq : Continuous q) (hle : ∀ k, ‖k‖ ^ 2 ≤ q k) (c : ℝ)
    (hs : Module.finrank ℝ V < 2 * s) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ p : V → ℝ, ∀ h : MemLp (bracketPhase q p c (s + 1)) 2 μ, ‖h.toLp _‖ ≤ C) ∧
      ∀ (p p' : V → ℝ) (h : MemLp (bracketPhase q p c (s + 1)) 2 μ)
        (h' : MemLp (bracketPhase q p' c (s + 1)) 2 μ) (D : ℝ), 0 ≤ D → (∀ k, |p k - p' k| ≤ D * ‖k‖) →
        ‖h.toLp _ - h'.toLp _‖ ≤ C * D := by
  have h1 : MemLp (bracketPhase q (fun _ => 0) c (s + 1)) 2 μ :=
    memLp_bracket_phase μ hq continuous_const hle c (by omega)
  have h2 : MemLp (bracketPhase q (fun _ => 0) c s) 2 μ :=
    memLp_bracket_phase μ hq continuous_const hle c hs
  refine ⟨‖h1.toLp _‖ + ‖h2.toLp _‖, by positivity, fun p h => ?_, fun p p' h h' D hD0 hD => ?_⟩
  · have := norm_toLp_le h h1 (D := 1) fun k => by
      rw [norm_bracketPhase hle, norm_bracketPhase hle, one_mul]
    linarith [norm_nonneg (h2.toLp _)]
  · rw [← MemLp.toLp_sub h h']
    refine (norm_toLp_le (h.sub h') h2 fun k =>
      norm_bracketPhase_sub_le hle hD hD0 (fun _ => 0) k).trans ?_
    nlinarith [mul_nonneg hD0 (norm_nonneg (h1.toLp _))]

end Symbol

/-! ### The Euclidean pairings -/

lemma abs_dot3_le (k x : Vec3) : |dot3 k x| ≤ 3 * ‖x‖ * ‖k‖ := by
  have h : ∀ i ∈ (Finset.univ : Finset (Fin 3)), |k i * x i| ≤ ‖x‖ * ‖k‖ := fun i _ => by
    rw [abs_mul, mul_comm]
    exact mul_le_mul (norm_le_pi_norm x i) (norm_le_pi_norm k i) (abs_nonneg _) (norm_nonneg _)
  calc |dot3 k x| ≤ ∑ i : Fin 3, |k i * x i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 3, ‖x‖ * ‖k‖ := Finset.sum_le_sum h
    _ = 3 * ‖x‖ * ‖k‖ := by simp; ring

lemma dot3_sub_right (k x y : Vec3) : dot3 k x - dot3 k y = dot3 k (x - y) := by
  simp [dot3, mul_sub, Finset.sum_sub_distrib]

lemma phaseDot_sub_right (κ z z' : Phase) : phaseDot κ z - phaseDot κ z' = phaseDot κ (z - z') := by
  simp only [phaseDot, Prod.fst_sub, Prod.snd_sub, ← dot3_sub_right]
  ring

lemma abs_phaseDot_le (κ z : Phase) : |phaseDot κ z| ≤ 6 * ‖z‖ * ‖κ‖ := by
  have h1 := abs_dot3_le κ.1 z.1
  have h2 := abs_dot3_le κ.2 z.2
  have e1 : ‖z.1‖ * ‖κ.1‖ ≤ ‖z‖ * ‖κ‖ :=
    mul_le_mul (norm_fst_le z) (norm_fst_le κ) (norm_nonneg _) (norm_nonneg _)
  have e2 : ‖z.2‖ * ‖κ.2‖ ≤ ‖z‖ * ‖κ‖ :=
    mul_le_mul (norm_snd_le z) (norm_snd_le κ) (norm_nonneg _) (norm_nonneg _)
  have h3 := abs_add_le (dot3 κ.1 z.1) (dot3 κ.2 z.2)
  rw [phaseDot]
  linarith

lemma continuous_phaseDot_self : Continuous fun κ : Phase => phaseDot κ κ := by
  unfold phaseDot dot3; fun_prop

end ObservableAux

open ObservableAux

/-! ### The Dirac masses -/

/-- `x ↦ δ_x` is bounded and Lipschitz with values in `H⁻³(ℝ³)`. -/
theorem dirac3_lipschitz : ∃ C : ℝ, 0 ≤ C ∧ (∀ x : Vec3, ‖dirac3 (s := 3) (by norm_num) x‖ ≤ C) ∧
    ∀ x y : Vec3, ‖dirac3 (s := 3) (by norm_num) x - dirac3 (s := 3) (by norm_num) y‖ ≤ C * ‖x - y‖ := by
  obtain ⟨C, hC0, hC1, hC2⟩ := exists_bracketPhase_bound (μ := (volume : Measure Vec3)) (s := 2)
    continuous_normSq3 norm_sq_le_normSq3 ((2 * Real.pi) ^ (-((3 : ℝ) / 2))) (by simp)
  have hb : ∀ x : Vec3, ‖dirac3 (s := 3) (by norm_num) x‖ ≤ C := fun x =>
    hC1 (fun k => dot3 k x) (memLp_diracSymbol (s := 3) (by norm_num) x)
  refine ⟨3 * C, by positivity, fun x => (hb x).trans (by linarith), fun x y => ?_⟩
  have h := hC2 (fun k => dot3 k x) (fun k => dot3 k y) (memLp_diracSymbol (s := 3) (by norm_num) x)
    (memLp_diracSymbol (s := 3) (by norm_num) y) (3 * ‖x - y‖) (by positivity) fun k => by
      rw [dot3_sub_right]; exact abs_dot3_le k (x - y)
  exact le_trans h (le_of_eq (by ring))

/-- `z ↦ δ_z` is bounded and Lipschitz with values in `H⁻⁵(ℝ⁶)`. -/
theorem phaseDirac_lipschitz : ∃ C : ℝ, 0 ≤ C ∧ (∀ z : Phase, ‖phaseDirac (s := 5) (by norm_num) z‖ ≤ C) ∧
    ∀ z z' : Phase, ‖phaseDirac (s := 5) (by norm_num) z - phaseDirac (s := 5) (by norm_num) z'‖ ≤
      C * ‖z - z'‖ := by
  obtain ⟨C, hC0, hC1, hC2⟩ := exists_bracketPhase_bound (μ := (volume : Measure Phase)) (s := 4)
    continuous_phaseDot_self norm_sq_le_phaseDot ((2 * Real.pi) ^ (-(3 : ℝ))) (by simp)
  have hb : ∀ z : Phase, ‖phaseDirac (s := 5) (by norm_num) z‖ ≤ C := fun z =>
    hC1 (fun κ => phaseDot κ z) (memLp_phaseDiracSymbol (s := 5) (by norm_num) z)
  refine ⟨6 * C, by positivity, fun z => (hb z).trans (by linarith), fun z z' => ?_⟩
  have h := hC2 (fun κ => phaseDot κ z) (fun κ => phaseDot κ z')
    (memLp_phaseDiracSymbol (s := 5) (by norm_num) z) (memLp_phaseDiracSymbol (s := 5) (by norm_num) z')
    (6 * ‖z - z'‖) (by positivity) fun κ => by
      rw [phaseDot_sub_right]; exact abs_phaseDot_le κ (z - z')
  exact le_trans h (le_of_eq (by ring))

/-! ### Decay at infinity -/

namespace ObservableAux

/-- The lemma of Riemann and Lebesgue for a nondegenerate pairing `B`. -/
lemma tendsto_integral_exp_pairing {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hB : ∀ x, B x x = 0 → x = 0) (h : V → ℂ) :
    Tendsto (fun x => ∫ k, Complex.exp (Complex.I * (B x k : ℂ)) * h k ∂μ) (cocompact V) (𝓝 0) := by
  let A : V →ₗ[ℝ] StrongDual ℝ V :=
    (-(2 * Real.pi)⁻¹ : ℝ) • ((LinearMap.toContinuousLinearMap : (V →ₗ[ℝ] ℝ) ≃ₗ[ℝ] V →L[ℝ] ℝ).toLinearMap ∘ₗ B)
  have hA : ∀ x k, A x k = -(2 * Real.pi)⁻¹ * B x k := fun x k => rfl
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hker : LinearMap.ker A = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun x hx => hB x ?_
    have h1 : A x x = 0 := by rw [hx]; rfl
    rw [hA] at h1
    exact (mul_eq_zero.1 h1).resolve_left (neg_ne_zero.2 (inv_ne_zero hpi))
  have hlim := (tendsto_integral_exp_smul_cocompact h μ).comp
    (LinearMap.isClosedEmbedding_of_injective hker).tendsto_cocompact
  refine hlim.congr fun x => integral_congr_ae (Eventually.of_forall fun k => ?_)
  have h2 : 2 * Real.pi * (-(A x k)) = B x k := by rw [hA]; field_simp
  simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
  rw [h2, mul_comm Complex.I]

/-- `(x, k) ↦ k · x` as a bilinear form. -/
def dotForm : Vec3 →ₗ[ℝ] Vec3 →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x k => dot3 k x)
    (fun x y k => by simp [dot3, Fin.sum_univ_three]; ring)
    (fun a x k => by simp [dot3, Fin.sum_univ_three]; ring)
    (fun x k l => by simp [dot3, Fin.sum_univ_three]; ring)
    (fun a x k => by simp [dot3, Fin.sum_univ_three]; ring)

/-- `(z, κ) ↦ κ · z` as a bilinear form. -/
def phaseDotForm : Phase →ₗ[ℝ] Phase →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun z κ => phaseDot κ z)
    (fun x y k => by simp [phaseDot, dot3, Fin.sum_univ_three]; ring)
    (fun a x k => by simp [phaseDot, dot3, Fin.sum_univ_three]; ring)
    (fun x k l => by simp [phaseDot, dot3, Fin.sum_univ_three]; ring)
    (fun a x k => by simp [phaseDot, dot3, Fin.sum_univ_three]; ring)

lemma eq_zero_of_norm_sq_le {V : Type*} [NormedAddCommGroup V] {x : V} (h : ‖x‖ ^ 2 ≤ 0) : x = 0 :=
  norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h (sq_nonneg _)))

lemma tendsto_const_mul_re {α : Type*} {l : Filter α} {F : α → ℂ} (h : Tendsto F l (𝓝 0)) (c : ℝ) :
    Tendsto (fun a => c * (F a).re) l (𝓝 0) := by
  have h1 := ((Complex.continuous_re.tendsto 0).comp h).const_mul c
  simpa using h1

end ObservableAux

/-- The functions in `H³(ℝ³)` vanish at infinity. -/
theorem hs_eval_vanishes (w : Hs 3) : Tendsto w.eval (cocompact Vec3) (𝓝 0) := by
  have h := tendsto_integral_exp_pairing (volume : Measure Vec3) dotForm
    (fun x hx => eq_zero_of_norm_sq_le ((norm_sq_le_normSq3 x).trans (le_of_eq hx)))
    (fun k => (((1 + normSq3 k) ^ (-(((3 : ℕ) : ℝ) / 2)) : ℝ) : ℂ) * w.symbol k)
  refine (tendsto_const_mul_re h ((2 * Real.pi) ^ (-((3 : ℝ) / 2)))).congr fun x => ?_
  simp only [Hs.eval, mul_assoc]
  rfl

/-- The functions in `H⁵(ℝ⁶)` vanish at infinity. -/
theorem phaseHs_eval_vanishes (g : PhaseHs 5) : Tendsto g.eval (cocompact Phase) (𝓝 0) := by
  have h := tendsto_integral_exp_pairing (volume : Measure Phase) phaseDotForm
    (fun z hz => eq_zero_of_norm_sq_le ((norm_sq_le_phaseDot z).trans (le_of_eq hz)))
    (fun κ => (((1 + phaseDot κ κ) ^ (-(((5 : ℕ) : ℝ) / 2)) : ℝ) : ℂ) * g.symbol κ)
  refine (tendsto_const_mul_re h ((2 * Real.pi) ^ (-(3 : ℝ)))).congr fun z => ?_
  simp only [PhaseHs.eval, mul_assoc]
  rfl

/-! ### The observable -/

/-- Every element of `𝓗` is a triple `(g, w, c)`. -/
theorem kineticSpace_eq_mk {b : ℕ} (e : KineticSpace b) :
    e = KineticSpace.mk (WithLp.ofLp e).1 (WithLp.ofLp (WithLp.ofLp (WithLp.ofLp e).2).1)
      (WithLp.ofLp (WithLp.ofLp (WithLp.ofLp e).2).2) := rfl

namespace ObservableAux

lemma sum_sq_le {ι : Type*} [Fintype ι] (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ i, f i ^ 2 ≤ (∑ i, f i) ^ 2 := by
  rw [sq (∑ i, f i), Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ => hf j) (Finset.mem_univ i)) (hf i)

lemma norm_mk_le {b : ℕ} (g : PhaseHs 5) (w : Fin 5 → Hs 3) (c : Fin b → ℝ) :
    ‖KineticSpace.mk g w c‖ ≤ ‖g‖ + ∑ j, ‖w j‖ + ∑ j, |c j| := by
  have h1 : 0 ≤ ∑ j, ‖w j‖ := Finset.sum_nonneg fun j _ => norm_nonneg _
  have h2 : 0 ≤ ∑ j, |c j| := Finset.sum_nonneg fun j _ => abs_nonneg _
  have h3 := sum_sq_le (fun j => ‖w j‖) fun j => norm_nonneg _
  have h4 := sum_sq_le (fun j => |c j|) fun j => abs_nonneg _
  have h0 : ‖KineticSpace.mk g w c‖ ^ 2 = ‖g‖ ^ 2 + (∑ j, ‖w j‖ ^ 2 + ∑ j, |c j| ^ 2) := by
    rw [KineticSpace.mk, WithLp.prod_norm_sq_eq_of_L2]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd]
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd]
    rw [PiLp.norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [h0]
  nlinarith [norm_nonneg g, mul_nonneg (norm_nonneg g) h1, mul_nonneg (norm_nonneg g) h2, mul_nonneg h1 h2]

lemma norm3_nonneg (v : Vec3) : 0 ≤ norm3 v := Real.sqrt_nonneg _

lemma norm3_sq (v : Vec3) : norm3 v ^ 2 = normSq3 v := Real.sq_sqrt (normSq3_nonneg' v)

lemma norm_le_norm3 (v : Vec3) : ‖v‖ ≤ norm3 v := Real.le_sqrt_of_sq_le (norm_sq_le_normSq3 v)

lemma norm3_le (v : Vec3) : norm3 v ≤ 3 * ‖v‖ := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have := (le_abs_self _).trans (abs_dot3_le v v)
  rw [normSq3]
  nlinarith [mul_nonneg (norm_nonneg v) (norm_nonneg v)]

lemma abs_velocityMoment_le (v : Vec3) (j : Fin 5) : |velocityMoment v j| ≤ (1 + norm3 v) ^ 2 := by
  have h0 := norm3_nonneg v
  have hv : ∀ i, |v i| ≤ norm3 v := fun i => (norm_le_pi_norm v i).trans (norm_le_norm3 v)
  have hsq := norm3_sq v
  fin_cases j
  · change |(1 : ℝ)| ≤ _
    rw [abs_one]; nlinarith
  · simp [velocityMoment]; nlinarith [hv 0]
  · simp [velocityMoment]; nlinarith [hv 1]
  · simp [velocityMoment]; nlinarith [hv 2]
  · simp [velocityMoment, abs_of_nonneg (normSq3_nonneg' v)]; nlinarith

lemma continuous_velocityMoment (j : Fin 5) : Continuous fun v : Vec3 => velocityMoment v j := by
  have h := continuous_normSq3
  fin_cases j
  · exact continuous_const
  · exact continuous_apply 0
  · exact continuous_apply 1
  · exact continuous_apply 2
  · exact h

lemma continuous_of_lipschitz {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y] {F : X → Y} {C : ℝ}
    (h : ∀ x y, ‖F x - F y‖ ≤ C * ‖x - y‖) : Continuous F :=
  (LipschitzWith.of_dist_le' fun x y => by rw [dist_eq_norm, dist_eq_norm]; exact h x y).continuous

/-- The growth constant of a test, made nonnegative. -/
lemma exists_growth {φ : Phase → ℝ} (hφ : IsFieldTest φ) : ∃ C : ℝ, 0 ≤ C ∧
    (∀ x v : Vec3, |φ (x, v)| ≤ C * (1 + norm3 v) ^ 2) ∧
    ∀ x v : Vec3, ‖fderiv ℝ (fun y : Vec3 => φ (y, v)) x‖ ≤ C * (1 + norm3 v) ^ 2 := by
  obtain ⟨C, hC⟩ := hφ.growth
  have hC0 : 0 ≤ C := by
    have h := hC 0 0
    have h1 : norm3 0 = 0 := by simp [norm3, normSq3, dot3]
    rw [h1] at h
    have h2 := add_nonneg (abs_nonneg (φ (0, 0))) (norm_nonneg (fderiv ℝ (fun y : Vec3 => φ (y, 0)) 0))
    linarith
  exact ⟨C, hC0, fun x v => by linarith [hC x v, norm_nonneg (fderiv ℝ (fun y : Vec3 => φ (y, v)) x)],
    fun x v => by linarith [hC x v, abs_nonneg (φ (x, v))]⟩

/-- The mean value theorem along free flight. -/
lemma abs_transport_le {φ : Phase → ℝ} (hφ : IsFieldTest φ) {C : ℝ}
    (hC : ∀ x v : Vec3, ‖fderiv ℝ (fun y : Vec3 => φ (y, v)) x‖ ≤ C * (1 + norm3 v) ^ 2) (hC0 : 0 ≤ C)
    (x v : Vec3) (s : ℝ) : |φ (x + s • v, v) - φ (x, v)| ≤ C * |s| * (1 + norm3 v) ^ 3 := by
  have hd : Differentiable ℝ fun y : Vec3 => φ (y, v) :=
    (hφ.smooth.differentiable (by simp)).comp (differentiable_id.prodMk (differentiable_const v))
  have h := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fun y : Vec3 => φ (y, v))
    (fun y _ => hd y) (fun y _ => hC y v) (mem_univ x) (mem_univ (x + s • v))
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at h
  have h0 := norm3_nonneg v
  refine h.trans ?_
  calc C * (1 + norm3 v) ^ 2 * (|s| * ‖v‖) ≤ C * (1 + norm3 v) ^ 2 * (|s| * (1 + norm3 v)) := by
        gcongr
        linarith [norm_le_norm3 v]
    _ = C * |s| * (1 + norm3 v) ^ 3 := by ring

lemma norm_smul_le_norm3 (v : Vec3) (s : ℝ) : ‖s • v‖ ≤ |s| * (1 + norm3 v) := by
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (by linarith [norm_le_norm3 v]) (abs_nonneg s)

/-- The filter of the phase points with `|x| → ∞`, uniformly in `v`. -/
noncomputable def farFilter : Filter Phase := comap (fun z : Phase => norm3 z.1) atTop

lemma eventually_farFilter {P : Phase → Prop} :
    (∀ᶠ z in farFilter, P z) ↔ ∃ R : ℝ, ∀ x v : Vec3, R < norm3 x → P (x, v) := by
  rw [farFilter, (atTop_basis_Ioi.comap _).eventually_iff]
  constructor
  · rintro ⟨R, -, hR⟩
    exact ⟨R, fun x v h => hR (show (x, v) ∈ _ from h)⟩
  · rintro ⟨R, hR⟩
    exact ⟨R, trivial, fun z hz => hR z.1 z.2 hz⟩

lemma tendsto_fst_farFilter : Tendsto (fun z : Phase => z.1) farFilter (cocompact Vec3) := by
  rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, tendsto_comap_iff]
  have h : Tendsto (fun z : Phase => norm3 z.1 / 3) farFilter atTop :=
    tendsto_comap.atTop_div_const (by norm_num)
  refine tendsto_atTop_mono (fun z => ?_) h
  change norm3 z.1 / 3 ≤ ‖z.1‖
  linarith [norm3_le z.1]

lemma tendsto_id_farFilter : Tendsto (fun z : Phase => z) farFilter (cocompact Phase) := by
  have h := tendsto_fst_farFilter
  rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, tendsto_comap_iff] at h ⊢
  exact tendsto_atTop_mono (fun z => norm_fst_le z) h

/-- The weight `(1 + |v|)²`. -/
noncomputable def speedSq (z : Phase) : ℝ := (1 + norm3 z.2) ^ 2

lemma one_le_speedSq (z : Phase) : 1 ≤ speedSq z := by
  unfold speedSq; nlinarith [norm3_nonneg z.2]

lemma norm_speedSq (z : Phase) : ‖speedSq z‖ = (1 + norm3 z.2) ^ 2 :=
  Real.norm_of_nonneg (sq_nonneg _)

lemma one_isBigO_speedSq : (fun _ : Phase => (1 : ℝ)) =O[farFilter] speedSq :=
  Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun z => by
    rw [norm_one, one_mul]; exact (one_le_speedSq z).trans (le_abs_self _))

lemma eval_isLittleO (g : PhaseHs 5) : g.eval =o[farFilter] speedSq :=
  ((Asymptotics.isLittleO_one_iff ℝ).2 ((phaseHs_eval_vanishes g).comp tendsto_id_farFilter)).trans_isBigO
    one_isBigO_speedSq

lemma moment_mul_eval_isLittleO (w : Hs 3) (j : Fin 5) :
    (fun z : Phase => velocityMoment z.2 j * w.eval z.1) =o[farFilter] speedSq := by
  have h1 : (fun z : Phase => velocityMoment z.2 j) =O[farFilter] speedSq :=
    Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun z => by
      rw [norm_speedSq, one_mul]; exact abs_velocityMoment_le z.2 j)
  have h2 : (fun z : Phase => w.eval z.1) =o[farFilter] fun _ => (1 : ℝ) :=
    (Asymptotics.isLittleO_one_iff ℝ).2 ((hs_eval_vanishes w).comp tendsto_fst_farFilter)
  simpa using h1.mul_isLittleO h2

lemma test_isLittleO {φ : Phase → ℝ} (hφ : IsFieldTest φ) : φ =o[farFilter] speedSq := by
  refine Asymptotics.isLittleO_iff.2 fun δ hδ => eventually_farFilter.2 ?_
  obtain ⟨R, hR⟩ := hφ.decay δ hδ
  exact ⟨R, fun x v h => by rw [norm_speedSq]; exact hR x v h⟩

lemma kineticTestFn_isLittleO {b : ℕ} {φ : Fin b → Phase → ℝ} (hφ : ∀ j, IsFieldTest (φ j)) (g : PhaseHs 5)
    (w : Fin 5 → Hs 3) (c : Fin b → ℝ) : kineticTestFn φ g w c =o[farFilter] speedSq :=
  ((eval_isLittleO g).add (Asymptotics.IsLittleO.fun_sum fun j _ => moment_mul_eval_isLittleO (w j) j)).add
    (Asymptotics.IsLittleO.fun_sum fun j _ => (test_isLittleO (hφ j)).const_mul_left (c j))

lemma continuous_kineticObservable {b : ℕ} {φ : Fin b → Phase → ℝ} (hφ : ∀ j, IsFieldTest (φ j)) :
    Continuous (kineticObservable φ) := by
  obtain ⟨C₁, -, -, h₁⟩ := phaseDirac_lipschitz
  obtain ⟨C₂, -, -, h₂⟩ := dirac3_lipschitz
  have e1 := continuous_of_lipschitz h₁
  have e2 := continuous_of_lipschitz h₂
  refine (WithLp.prod_continuous_toLp 2 _ _).comp (e1.prodMk ((WithLp.prod_continuous_toLp 2 _ _).comp
    (((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)).prodMk
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => (hφ j).smooth.continuous)))))
  exact ((continuous_velocityMoment j).comp continuous_snd).smul (e2.comp continuous_fst)

lemma kineticObservable_growth {b : ℕ} {φ : Fin b → Phase → ℝ} (hφ : ∀ j, IsFieldTest (φ j)) :
    ∃ C : ℝ, ∀ x v : Vec3, ‖kineticObservable φ (x, v)‖ ≤ C * (1 + norm3 v) ^ 2 := by
  obtain ⟨C₁, hC₁, h₁, -⟩ := phaseDirac_lipschitz
  obtain ⟨C₂, hC₂, h₂, -⟩ := dirac3_lipschitz
  choose K hK0 hK hKd using fun j => exists_growth (hφ j)
  refine ⟨C₁ + ∑ _j : Fin 5, C₂ + ∑ j, K j, fun x v => (norm_mk_le _ _ _).trans ?_⟩
  have hP : 1 ≤ (1 + norm3 v) ^ 2 := one_le_speedSq (x, v)
  rw [add_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
  refine add_le_add (add_le_add ?_ (Finset.sum_le_sum fun j _ => ?_)) (Finset.sum_le_sum fun j _ => hK j x v)
  · exact (h₁ (x, v)).trans (le_mul_of_one_le_right hC₁ hP)
  · rw [norm_smul, mul_comm]
    exact mul_le_mul (h₂ x) (abs_velocityMoment_le v j) (abs_nonneg _) hC₂

lemma kineticObservable_transport {b : ℕ} {φ : Fin b → Phase → ℝ} (hφ : ∀ j, IsFieldTest (φ j)) :
    ∃ C : ℝ, ∀ (x v : Vec3) (s : ℝ), ‖kineticObservable φ (x + s • v, v) - kineticObservable φ (x, v)‖ ≤
      C * |s| * (1 + norm3 v) ^ 3 := by
  obtain ⟨C₁, hC₁, -, h₁⟩ := phaseDirac_lipschitz
  obtain ⟨C₂, hC₂, -, h₂⟩ := dirac3_lipschitz
  choose K hK0 hK hKd using fun j => exists_growth (hφ j)
  refine ⟨C₁ + ∑ _j : Fin 5, C₂ + ∑ j, K j, fun x v s => ?_⟩
  have h0 := norm3_nonneg v
  have hsv := norm_smul_le_norm3 v s
  have hP : 1 ≤ (1 + norm3 v) ^ 2 := one_le_speedSq (x, v)
  have hz : ((x + s • v, v) : Phase) - (x, v) = (s • v, 0) := by simp
  have hsub : kineticObservable φ (x + s • v, v) - kineticObservable φ (x, v) =
      KineticSpace.mk (phaseDirac (by norm_num) (x + s • v, v) - phaseDirac (by norm_num) (x, v))
        (fun j => velocityMoment v j • dirac3 (by norm_num) (x + s • v) -
          velocityMoment v j • dirac3 (by norm_num) x)
        (fun j => φ j (x + s • v, v) - φ j (x, v)) := rfl
  rw [hsub]
  refine (norm_mk_le _ _ _).trans ?_
  rw [add_mul, add_mul, add_mul, add_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine add_le_add (add_le_add ?_ (Finset.sum_le_sum fun j _ => ?_))
    (Finset.sum_le_sum fun j _ => abs_transport_le (hφ j) (hKd j) (hK0 j) x v s)
  · have hn : ‖((s • v, 0) : Phase)‖ = ‖s • v‖ := by simp [Prod.norm_def]
    refine (h₁ _ _).trans ?_
    rw [hz, hn]
    calc C₁ * ‖s • v‖ ≤ C₁ * (|s| * (1 + norm3 v)) * 1 := by rw [mul_one]; gcongr
      _ ≤ C₁ * (|s| * (1 + norm3 v)) * (1 + norm3 v) ^ 2 := by gcongr
      _ = C₁ * |s| * (1 + norm3 v) ^ 3 := by ring
  · have h3 := h₂ (x + s • v) x
    rw [add_sub_cancel_left] at h3
    rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    calc |velocityMoment v j| * ‖dirac3 (s := 3) (by norm_num) (x + s • v) - dirac3 (by norm_num) x‖
        ≤ (1 + norm3 v) ^ 2 * (C₂ * (|s| * (1 + norm3 v))) :=
          mul_le_mul (abs_velocityMoment_le v j) (h3.trans (by gcongr)) (norm_nonneg _) (by positivity)
      _ = C₂ * |s| * (1 + norm3 v) ^ 3 := by ring

end ObservableAux

/-- The observable of the paper has the properties that the proof uses. -/
theorem kineticObservable_isKineticObservable {b : ℕ} {φ : Fin b → Phase → ℝ} (hφ : ∀ j, IsFieldTest (φ j)) :
    IsKineticObservable (kineticObservable φ) where
  continuous := continuous_kineticObservable hφ
  growth := kineticObservable_growth hφ
  transport := kineticObservable_transport hφ
  decay e δ hδ := by
    have h := Asymptotics.isLittleO_iff.1 (kineticTestFn_isLittleO hφ (WithLp.ofLp e).1
      (WithLp.ofLp (WithLp.ofLp (WithLp.ofLp e).2).1) (WithLp.ofLp (WithLp.ofLp (WithLp.ofLp e).2).2)) hδ
    obtain ⟨R, hR⟩ := eventually_farFilter.1 h
    refine ⟨R, fun x v hx => ?_⟩
    rw [kineticSpace_eq_mk e, inner_kineticObservable]
    have h1 := hR x v hx
    rwa [norm_speedSq, Real.norm_eq_abs] at h1

end HardSphereFluctuations.Proofs.Kinetic
