-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.Background
public import HardSphereFluctuations.Lemma62.AdjointEnergyAssembly_Part2
import HardSphereFluctuations.Proofs.Background.Main

@[expose] public section

/-!
# The background in the form that Section 6 uses

The solution of Theorem 4.1 for `s = 5`, with `g` continued constantly in time outside `[0, T]`.
-/

namespace HardSphereFluctuations.Proofs.Background

open scoped BigOperators ZeroAtInfty
open MeasureTheory Set
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Assembly

namespace BridgeAux

/-! ### The weights -/

/-- `(1 + |v|)⁴ ≤ 4 m(v)⁴`. -/
lemma one_add_norm3_pow_le (v : Vec3) : (1 + norm3 v) ^ 4 ≤ 4 * weightM v ^ 4 := by
  have h1 : norm3 v ^ 2 = normSq3 v := Real.sq_sqrt (ApproximateAux.normSq3_nonneg v)
  have h2 := ApproximateAux.weightM_sq v
  have h3 : (1 + norm3 v) ^ 2 ≤ 2 * weightM v ^ 2 := by nlinarith [sq_nonneg (norm3 v - 1)]
  calc (1 + norm3 v) ^ 4 = ((1 + norm3 v) ^ 2) ^ 2 := by ring
    _ ≤ (2 * weightM v ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h3 2
    _ = 4 * weightM v ^ 4 := by ring

lemma one_le_weight (v : Vec3) : 1 ≤ (1 + norm3 v) ^ 4 :=
  one_le_pow₀ (by linarith [show 0 ≤ norm3 v from Real.sqrt_nonneg _])

/-- A bound with the weight `m⁴` gives one with the weight `(1 + |v|)⁴`. -/
lemma weight_mul_le {v : Vec3} {a b : ℝ} (h : weightM v ^ 4 * |a| ≤ b) :
    (1 + norm3 v) ^ 4 * |a| ≤ 4 * b := by
  have h1 := mul_le_mul_of_nonneg_right (one_add_norm3_pow_le v) (abs_nonneg a)
  linarith

/-- The triangle inequality with a weight. -/
lemma weight_triangle {w a b c d : ℝ} (hw : 0 ≤ w) (h1 : w * |a - b| ≤ c) (h2 : w * |b| ≤ d) :
    w * |a| ≤ c + d := by
  have h3 : |a| ≤ |a - b| + |b| := by simpa using abs_add_le (a - b) b
  have h4 := mul_le_mul_of_nonneg_left h3 hw
  linarith

/-- The profiles `v_i √M` and `e √M` are bounded with the weight `m⁴`. -/
lemma exists_profile_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ v : Vec3,
    (∀ i : Fin 3, weightM v ^ 4 * |v i * halfMaxwellian v| ≤ K) ∧
    weightM v ^ 4 * |energyMode v * halfMaxwellian v| ≤ K := by
  choose Kc hKc using fun i : Fin 3 =>
    (ApproximateAux.rapidDecay_sqrtM.mul_poly (ApproximateAux.polyGrowth_coord i)).bound 4
  obtain ⟨Ke, hKe⟩ :=
    (ApproximateAux.rapidDecay_sqrtM.mul_poly ApproximateAux.polyGrowth_energyMode).bound 4
  have hsum : 0 ≤ ∑ i : Fin 3, |Kc i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  refine ⟨∑ i : Fin 3, |Kc i| + |Ke|, add_nonneg hsum (abs_nonneg _), fun v => ⟨fun i => ?_, ?_⟩⟩
  · have h1 : |Kc i| ≤ ∑ i : Fin 3, |Kc i| :=
      Finset.single_le_sum (f := fun i => |Kc i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
    exact (hKc i v).trans (by linarith [le_abs_self (Kc i), abs_nonneg Ke])
  · exact (hKe v).trans (by linarith [le_abs_self Ke])

/-! ### The amplitude -/

/-- The amplitude with bounded coefficients is bounded with the weight `m⁴ √M`. -/
lemma weight_mul_amplitude_le {K B : ℝ} {v u : Vec3} {θ : ℝ} (hB : 0 ≤ B)
    (hv : ∀ i : Fin 3, weightM v ^ 4 * |v i * halfMaxwellian v| ≤ K)
    (he : weightM v ^ 4 * |energyMode v * halfMaxwellian v| ≤ K)
    (hu : ∀ i, |u i| ≤ B) (hθ : |θ| ≤ B) :
    weightM v ^ 4 * |halfMaxwellian v * hydroAmplitude u θ v| ≤ 4 * (B * K) := by
  have hm : 0 ≤ weightM v ^ 4 := (pow_pos (weightM_pos v) 4).le
  have hterm : ∀ c p : ℝ, |c| ≤ B → weightM v ^ 4 * |p| ≤ K → weightM v ^ 4 * |c * p| ≤ B * K := by
    intro c p hc hp
    calc weightM v ^ 4 * |c * p| = |c| * (weightM v ^ 4 * |p|) := by rw [abs_mul]; ring
      _ ≤ B * K := mul_le_mul hc hp (mul_nonneg hm (abs_nonneg _)) hB
  have hsplit : halfMaxwellian v * hydroAmplitude u θ v =
      u 0 * (v 0 * halfMaxwellian v) + u 1 * (v 1 * halfMaxwellian v) +
        u 2 * (v 2 * halfMaxwellian v) + θ * (energyMode v * halfMaxwellian v) := by
    rw [hydroAmplitude, dot3, Fin.sum_univ_three]; ring
  have h0 := hterm _ _ (hu 0) (hv 0)
  have h1 := hterm _ _ (hu 1) (hv 1)
  have h2 := hterm _ _ (hu 2) (hv 2)
  have h3 := hterm _ _ hθ he
  have habs := mul_le_mul_of_nonneg_left ((abs_add_le (u 0 * (v 0 * halfMaxwellian v) +
      u 1 * (v 1 * halfMaxwellian v) + u 2 * (v 2 * halfMaxwellian v))
      (θ * (energyMode v * halfMaxwellian v))).trans
    (add_le_add_left (abs_add_three _ _ _) _)) hm
  rw [hsplit]
  linarith

/-- The derivative of the amplitude in `x`. -/
lemma hasFDerivAt_amplitude {u : Vec3 → Vec3} {θ : Vec3 → ℝ} {x : Vec3}
    (hu : ∀ i, DifferentiableAt ℝ (fun y => u y i) x) (hθ : DifferentiableAt ℝ θ x) (v : Vec3) :
    HasFDerivAt (fun y => hydroAmplitude (u y) (θ y) v)
      (∑ i : Fin 3, v i • fderiv ℝ (fun y => u y i) x + energyMode v • fderiv ℝ θ x) x :=
  (HasFDerivAt.fun_sum fun i _ => (hu i).hasFDerivAt.mul_const (v i)).fun_add
    (hθ.hasFDerivAt.mul_const (energyMode v))

/-- The gradient of the amplitude is the amplitude of the gradients. -/
lemma gradX_amplitude {u : Vec3 → Vec3} {θ : Vec3 → ℝ} {x : Vec3}
    (hu : ∀ i, DifferentiableAt ℝ (fun y => u y i) x) (hθ : DifferentiableAt ℝ θ x) (j : Fin 3)
    (v : Vec3) : gradX (fun y w => hydroAmplitude (u y) (θ y) w) j x v =
      hydroAmplitude (fun i => fderiv ℝ (fun y => u y i) x (Pi.single j 1))
        (fderiv ℝ θ x (Pi.single j 1)) v := by
  rw [gradX, (hasFDerivAt_amplitude hu hθ v).fderiv]
  simp [hydroAmplitude, dot3, Fin.sum_univ_three, mul_comm]

/-! ### Values and derivatives of elements of `H^{n+1}` -/

/-- The partial derivatives as bounded maps `H^{n+1} → H^n`. -/
lemma exists_partialCLM {n : ℕ} (hn : 2 ≤ n) : ∃ dx : Fin 3 → Hs (n + 1) →L[ℝ] Hs n,
    ∀ f x, HasFDerivAt f.eval
      (∑ i : Fin 3, (dx i f).eval x • (ContinuousLinearMap.proj i : Vec3 →L[ℝ] ℝ)) x := by
  obtain ⟨_, dx, _, h, _⟩ := exists_derivCLM hn
  exact ⟨dx, h⟩

/-- The values and the first derivatives are bounded by the norm of `H^{n+1}`. -/
lemma exists_eval_bound {n : ℕ} (hn : 2 ≤ n) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : Hs (n + 1)) (x : Vec3),
    |f.eval x| ≤ C * ‖f‖ ∧ DifferentiableAt ℝ f.eval x ∧
      ∀ j : Fin 3, |fderiv ℝ f.eval x (Pi.single j 1)| ≤ C * ‖f‖ := by
  obtain ⟨C₁, E₁, hC₁, hE₁, hb₁⟩ := exists_evalCLM (s := n + 1) (by omega)
  obtain ⟨C₂, E₂, hC₂, hE₂, hb₂⟩ := exists_evalCLM hn
  obtain ⟨dx, hdx⟩ := exists_partialCLM hn
  have hsum : 0 ≤ ∑ i : Fin 3, ‖dx i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hprod : 0 ≤ C₂ * ∑ i : Fin 3, ‖dx i‖ := mul_nonneg hC₂ hsum
  refine ⟨C₁ + C₂ * ∑ i : Fin 3, ‖dx i‖, add_nonneg hC₁ hprod, fun f x =>
    ⟨?_, (hdx f x).differentiableAt, fun j => ?_⟩⟩
  · rw [← hE₁, ← Real.norm_eq_abs]
    refine ((E₁ x).le_of_opNorm_le (hb₁ x) f).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg f)
  · have hval : fderiv ℝ f.eval x (Pi.single j 1) = (dx j f).eval x := by
      rw [(hdx f x).fderiv]
      exact FluidFieldsAux.gradForm_single (fun i => (dx i f).eval x) j
    have hj : ‖dx j‖ ≤ ∑ i : Fin 3, ‖dx i‖ :=
      Finset.single_le_sum (f := fun i => ‖dx i‖) (fun i _ => norm_nonneg _) (Finset.mem_univ j)
    rw [hval, ← hE₂, ← Real.norm_eq_abs]
    calc ‖E₂ x (dx j f)‖ ≤ C₂ * ‖dx j f‖ := (E₂ x).le_of_opNorm_le (hb₂ x) _
      _ ≤ C₂ * ((∑ i : Fin 3, ‖dx i‖) * ‖f‖) :=
          mul_le_mul_of_nonneg_left ((dx j).le_of_opNorm_le hj f) hC₂
      _ = (C₂ * ∑ i : Fin 3, ‖dx i‖) * ‖f‖ := by ring
      _ ≤ (C₁ + C₂ * ∑ i : Fin 3, ‖dx i‖) * ‖f‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg f)

/-! ### Bounds of the fluid fields -/

/-- A field that is a continuous curve in every `H^n` is bounded together with its gradient. -/
lemma exists_curve_bound {T : ℝ} {f : ℝ → Vec3 → ℝ} (hf : IsSobolevCurve T f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc 0 T, ∀ x : Vec3, |f t x| ≤ B ∧ DifferentiableAt ℝ (f t) x ∧
      ∀ j : Fin 3, |fderiv ℝ (f t) x (Pi.single j 1)| ≤ B := by
  obtain ⟨U, hU, hval⟩ := hf (4 + 1)
  obtain ⟨C, hC, hb⟩ := exists_eval_bound (n := 4) (by norm_num)
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hU.continuousOn
  refine ⟨C * |R|, mul_nonneg hC (abs_nonneg R), fun t ht x => ?_⟩
  have hfun : f t = (U t).eval := funext fun y => (hval t ht y).symm
  have h1 : C * ‖U t‖ ≤ C * |R| := mul_le_mul_of_nonneg_left ((hR t ht).trans (le_abs_self R)) hC
  obtain ⟨h2, h3, h4⟩ := hb (U t) x
  rw [hfun]
  exact ⟨h2.trans h1, h3, fun j => (h4 j).trans h1⟩

/-- One bound for all components of the fluid fields and their gradients. -/
lemma exists_fluid_bound {ν D T : ℝ} {u : ℝ → Vec3 → Vec3} {θ p : ℝ → Vec3 → ℝ}
    (hfluid : IsStrongFluidSolution ν D T u θ p) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc 0 T, ∀ x : Vec3,
      (∀ i : Fin 3, |u t x i| ≤ B ∧ DifferentiableAt ℝ (fun y => u t y i) x ∧
        ∀ j : Fin 3, |fderiv ℝ (fun y => u t y i) x (Pi.single j 1)| ≤ B) ∧
      |θ t x| ≤ B ∧ DifferentiableAt ℝ (θ t) x ∧
        ∀ j : Fin 3, |fderiv ℝ (θ t) x (Pi.single j 1)| ≤ B := by
  choose Bu hBu hu using fun i => exists_curve_bound (hfluid.sobolev_velocity i)
  obtain ⟨Bθ, hBθ, hθ⟩ := exists_curve_bound hfluid.sobolev_temperature
  have hsum : 0 ≤ ∑ i : Fin 3, Bu i := Finset.sum_nonneg fun i _ => hBu i
  have hi : ∀ i, Bu i ≤ ∑ i : Fin 3, Bu i + Bθ := fun i => by
    have h := Finset.single_le_sum (f := Bu) (fun i _ => hBu i) (Finset.mem_univ i)
    linarith
  have hθ' : Bθ ≤ ∑ i : Fin 3, Bu i + Bθ := by linarith
  refine ⟨∑ i : Fin 3, Bu i + Bθ, add_nonneg hsum hBθ, fun t ht x => ⟨fun i => ?_, ?_⟩⟩
  · obtain ⟨h1, h2, h3⟩ := hu i t ht x
    exact ⟨h1.trans (hi i), h2, fun j => (h3 j).trans (hi i)⟩
  · obtain ⟨h1, h2, h3⟩ := hθ t ht x
    exact ⟨h1.trans hθ', h2, fun j => (h3 j).trans hθ'⟩

/-- The amplitude `a` is differentiable in `x`, and `m⁴ √M a` and `m⁴ √M ∇a` are bounded. -/
lemma exists_amplitude_bound {ν D T : ℝ} {u : ℝ → Vec3 → Vec3} {θ p : ℝ → Vec3 → ℝ}
    (hfluid : IsStrongFluidSolution ν D T u θ p) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc 0 T, ∀ x v : Vec3,
      DifferentiableAt ℝ (fun y => hydroAmplitude (u t y) (θ t y) v) x ∧
      weightM v ^ 4 * |halfMaxwellian v * hydroAmplitude (u t x) (θ t x) v| ≤ B ∧
      ∀ j : Fin 3, weightM v ^ 4 * |halfMaxwellian v *
        gradX (fun y w => hydroAmplitude (u t y) (θ t y) w) j x v| ≤ B := by
  obtain ⟨B, hB, hb⟩ := exists_fluid_bound hfluid
  obtain ⟨K, hK, hp⟩ := exists_profile_bound
  refine ⟨4 * (B * K), by positivity, fun t ht x v => ?_⟩
  obtain ⟨hu, hθ, hdθ, hgθ⟩ := hb t ht x
  obtain ⟨hv, he⟩ := hp v
  have hdu : ∀ i, DifferentiableAt ℝ (fun y => u t y i) x := fun i => (hu i).2.1
  refine ⟨(hasFDerivAt_amplitude hdu hdθ v).differentiableAt,
    weight_mul_amplitude_le hB hv he (fun i => (hu i).1) hθ, fun j => ?_⟩
  rw [gradX_amplitude hdu hdθ]
  exact weight_mul_amplitude_le hB hv he (fun i => (hu i).2.2 j) (hgθ j)

/-! ### The field of a path -/

section Path

variable {T : ℝ} {n : ℕ}

/-- The field `g` with `m⁴ g = G`, continued constantly in time outside `[0, T]`. -/
noncomputable def pathField (hT : 0 ≤ T) (G : C(Icc (0 : ℝ) T, C₀(Vec3, Hs n))) (t : ℝ) (x v : Vec3) :
    ℝ :=
  (weightM v ^ 4)⁻¹ * (G (projIcc 0 T hT t) v).eval x

lemma pathField_eq (hT : 0 ≤ T) {G : C(Icc (0 : ℝ) T, C₀(Vec3, Hs n))} {g : ℝ → Vec3 → Vec3 → ℝ}
    (hG : ∀ (t : Icc (0 : ℝ) T) (x v : Vec3), (G t v).eval x = weightM v ^ 4 * g t x v)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x v : Vec3) : pathField hT G t x v = g t x v := by
  rw [pathField, projIcc_of_mem hT ht, hG]
  exact inv_mul_cancel_left₀ (pow_pos (weightM_pos v) 4).ne' _

/-- The value of the path is jointly continuous in time and velocity. -/
lemma continuous_path_apply (hT : 0 ≤ T) (G : C(Icc (0 : ℝ) T, C₀(Vec3, Hs n))) :
    Continuous fun q : ℝ × Vec3 × Vec3 => G (projIcc 0 T hT q.1) q.2.2 := by
  have h : Continuous fun q : ℝ × Vec3 × Vec3 => (G (projIcc 0 T hT q.1)).toBCF :=
    ZeroAtInftyContinuousMap.isometry_toBCF.continuous.comp
      (G.continuous.comp (continuous_projIcc.comp continuous_fst))
  exact h.eval (continuous_snd.comp continuous_snd)

lemma continuous_weight_inv : Continuous fun v : Vec3 => (weightM v ^ 4)⁻¹ :=
  (ApproximateAux.continuous_weightM.pow 4).inv₀ fun v => (pow_pos (weightM_pos v) 4).ne'

/-- The values of a continuous image of the path, with the weight `m⁻⁴`, are jointly continuous. -/
lemma continuous_weight_eval {k : ℕ} (hk : 2 ≤ k) (hT : 0 ≤ T) (G : C(Icc (0 : ℝ) T, C₀(Vec3, Hs n)))
    {A : Hs n → Hs k} (hA : Continuous A) :
    Continuous fun q : ℝ × Vec3 × Vec3 =>
      (weightM q.2.2 ^ 4)⁻¹ * (A (G (projIcc 0 T hT q.1) q.2.2)).eval q.2.1 :=
  (continuous_weight_inv.comp (continuous_snd.comp continuous_snd)).mul
    ((continuous_eval hk).comp ((hA.comp (continuous_path_apply hT G)).prodMk
      (continuous_fst.comp continuous_snd)))

lemma continuous_pathField (hn : 2 ≤ n) (hT : 0 ≤ T) (G : C(Icc (0 : ℝ) T, C₀(Vec3, Hs n))) :
    Continuous fun q : ℝ × Vec3 × Vec3 => pathField hT G q.1 q.2.1 q.2.2 :=
  continuous_weight_eval hn hT G continuous_id

end Path

section PathGradient

variable {T : ℝ} {n : ℕ} {dx : Fin 3 → Hs (n + 1) →L[ℝ] Hs n}

lemma hasFDerivAt_pathField
    (hdx : ∀ f x, HasFDerivAt f.eval
      (∑ i : Fin 3, (dx i f).eval x • (ContinuousLinearMap.proj i : Vec3 →L[ℝ] ℝ)) x)
    (hT : 0 ≤ T) (G : C(Icc (0 : ℝ) T, C₀(Vec3, Hs (n + 1)))) (t : ℝ) (x v : Vec3) :
    HasFDerivAt (fun y => pathField hT G t y v)
      ((weightM v ^ 4)⁻¹ • ∑ i : Fin 3, (dx i (G (projIcc 0 T hT t) v)).eval x •
        (ContinuousLinearMap.proj i : Vec3 →L[ℝ] ℝ)) x :=
  (hdx _ x).const_mul _

lemma gradX_pathField
    (hdx : ∀ f x, HasFDerivAt f.eval
      (∑ i : Fin 3, (dx i f).eval x • (ContinuousLinearMap.proj i : Vec3 →L[ℝ] ℝ)) x)
    (hT : 0 ≤ T) (G : C(Icc (0 : ℝ) T, C₀(Vec3, Hs (n + 1)))) (t : ℝ) (j : Fin 3) (x v : Vec3) :
    gradX (pathField hT G t) j x v =
      (weightM v ^ 4)⁻¹ * (dx j (G (projIcc 0 T hT t) v)).eval x := by
  rw [gradX, (hasFDerivAt_pathField hdx hT G t x v).fderiv]
  exact congrArg ((weightM v ^ 4)⁻¹ * ·)
    (FluidFieldsAux.gradForm_single (fun i => (dx i (G (projIcc 0 T hT t) v)).eval x) j)

lemma continuous_gradX_pathField (hn : 2 ≤ n)
    (hdx : ∀ f x, HasFDerivAt f.eval
      (∑ i : Fin 3, (dx i f).eval x • (ContinuousLinearMap.proj i : Vec3 →L[ℝ] ℝ)) x)
    (hT : 0 ≤ T) (G : C(Icc (0 : ℝ) T, C₀(Vec3, Hs (n + 1)))) (j : Fin 3) :
    Continuous fun q : ℝ × Vec3 × Vec3 => gradX (pathField hT G q.1) j q.2.1 q.2.2 := by
  simp only [gradX_pathField hdx]
  exact continuous_weight_eval hn hT G (dx j).continuous

lemma contDiff_pathField (hn : 2 ≤ n)
    (hdx : ∀ f x, HasFDerivAt f.eval
      (∑ i : Fin 3, (dx i f).eval x • (ContinuousLinearMap.proj i : Vec3 →L[ℝ] ℝ)) x)
    (hT : 0 ≤ T) (G : C(Icc (0 : ℝ) T, C₀(Vec3, Hs (n + 1)))) (t : ℝ) (v : Vec3) :
    ContDiff ℝ 1 fun x => pathField hT G t x v := by
  have hd := fun x => hasFDerivAt_pathField hdx hT G t x v
  refine contDiff_one_iff_fderiv.mpr ⟨fun x => (hd x).differentiableAt, ?_⟩
  have hc : Continuous fun x : Vec3 => ∑ i : Fin 3, (dx i (G (projIcc 0 T hT t) v)).eval x •
      (ContinuousLinearMap.proj i : Vec3 →L[ℝ] ℝ) :=
    continuous_finsetSum _ fun i _ =>
      ((continuous_eval hn).comp (continuous_const.prodMk continuous_id)).smul continuous_const
  exact (hc.const_smul (weightM v ^ 4)⁻¹).congr fun x => (hd x).fderiv.symm

end PathGradient

/-! ### The error -/

/-- The derivative of a remainder `f - c a`. -/
lemma fderiv_sub_const_mul {f a : Vec3 → ℝ} {c : ℝ} {x y : Vec3} (hf : DifferentiableAt ℝ f x)
    (ha : DifferentiableAt ℝ a x) :
    fderiv ℝ (fun z => f z - c * a z) x y = fderiv ℝ f x y - c * fderiv ℝ a x y := by
  rw [(hf.hasFDerivAt.fun_sub (ha.hasFDerivAt.const_mul c)).fderiv]
  simp

/-- A remainder `r = h - √M a` in `H^{n+1}` with `m⁴ ‖r‖ ≤ δ` bounds the error and its gradient. -/
lemma error_bounds {n : ℕ} {C δ : ℝ} (hC : 0 ≤ C)
    (hev : ∀ (f : Hs (n + 1)) (x : Vec3), |f.eval x| ≤ C * ‖f‖ ∧ DifferentiableAt ℝ f.eval x ∧
      ∀ j : Fin 3, |fderiv ℝ f.eval x (Pi.single j 1)| ≤ C * ‖f‖)
    {h a : Vec3 → Vec3 → ℝ} {v : Vec3} {r : Hs (n + 1)}
    (hr : ∀ x, r.eval x = h x v - halfMaxwellian v * a x v) (hδ : weightM v ^ 4 * ‖r‖ ≤ δ)
    (hh : ∀ x, DifferentiableAt ℝ (fun y => h y v) x) (ha : ∀ x, DifferentiableAt ℝ (fun y => a y v) x)
    (x : Vec3) :
    (1 + norm3 v) ^ 4 * |h x v - halfMaxwellian v * a x v| ≤ 4 * (C * δ) ∧
      ∀ j : Fin 3, (1 + norm3 v) ^ 4 * |gradX h j x v - halfMaxwellian v * gradX a j x v| ≤
        4 * (C * δ) := by
  have hm : 0 ≤ weightM v ^ 4 := (pow_pos (weightM_pos v) 4).le
  have key : ∀ b : ℝ, |b| ≤ C * ‖r‖ → weightM v ^ 4 * |b| ≤ C * δ := fun b hb =>
    calc weightM v ^ 4 * |b| ≤ weightM v ^ 4 * (C * ‖r‖) := mul_le_mul_of_nonneg_left hb hm
      _ = C * (weightM v ^ 4 * ‖r‖) := by ring
      _ ≤ C * δ := mul_le_mul_of_nonneg_left hδ hC
  obtain ⟨h1, _, h3⟩ := hev r x
  refine ⟨weight_mul_le (key _ (hr x ▸ h1)), fun j => weight_mul_le (key _ ?_)⟩
  have hfun : r.eval = fun y => h y v - halfMaxwellian v * a y v := funext hr
  have hj := h3 j
  rw [hfun, fderiv_sub_const_mul (hh x) (ha x)] at hj
  exact hj

/-- `F = M + κ √M g ≤ (1 + κ₀ G) √M` when `g ≤ G` and `κ ≤ κ₀`. -/
lemma density_le {κ κ₀ G b : ℝ} (hκ : 0 ≤ κ) (hκ₀ : κ ≤ κ₀) (hG : 0 ≤ G) (hb : b ≤ G) (v : Vec3) :
    unitMaxwellian v + κ * halfMaxwellian v * b ≤ (1 + κ₀ * G) * halfMaxwellian v := by
  have hh : 0 ≤ halfMaxwellian v := Real.sqrt_nonneg _
  have hh1 : halfMaxwellian v ≤ 1 := Real.sqrt_le_one.mpr (maxwellian_le_one v)
  have hM : halfMaxwellian v * halfMaxwellian v = unitMaxwellian v :=
    Real.mul_self_sqrt (maxwellian_pos v).le
  have h1 : unitMaxwellian v ≤ halfMaxwellian v := by nlinarith
  have h2 : κ * b ≤ κ₀ * G := (mul_le_mul_of_nonneg_left hb hκ).trans (mul_le_mul_of_nonneg_right hκ₀ hG)
  have h3 := mul_le_mul_of_nonneg_right h2 hh
  linarith

/-- A classical solution is measurable in `(x, v)` at every time. -/
lemma measurable_density {κ T : ℝ} {F : ℝ → Vec3 → Vec3 → ℝ} (hF : IsClassicalBoltzmannSolution κ T F)
    {t : ℝ} (ht : t ∈ Icc 0 T) : Measurable (Function.uncurry (F t)) :=
  (hF.continuousOn.comp_continuous (f := fun q : Vec3 × Vec3 => (t, q))
    (continuous_const.prodMk continuous_id) fun _ => ⟨ht, mem_univ _⟩).measurable

end BridgeAux

open BridgeAux in
theorem fluctuation_background_proof {T : ℝ} (hT : 0 < T) {u : ℝ → Vec3 → Vec3} {θ p : ℝ → Vec3 → ℝ}
    (hfluid : IsStrongFluidSolution hardSphereViscosity hardSphereDiffusivity T u θ p) :
    ∃ κ₀ G C_F C : ℝ, 0 < κ₀ ∧ 0 ≤ G ∧ 0 ≤ C_F ∧ 0 ≤ C ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∃ F g : ℝ → Vec3 → Vec3 → ℝ,
        IsClassicalBoltzmannSolution κ T F ∧
        (∀ x v : Vec3, F 0 x v =
          unitMaxwellian v * secondOrderFactor κ (hydroAmplitude (u 0 x) (θ 0 x) v)) ∧
        IsTheorem41Background T G C_F κ F g ∧
        ∀ t ∈ Icc 0 T, ∀ x v : Vec3,
          (1 + norm3 v) ^ 4 * |g t x v - halfMaxwellian v * hydroAmplitude (u t x) (θ t x) v| ≤ C * κ ∧
          ∀ j : Fin 3, (1 + norm3 v) ^ 4 * |gradX (g t) j x v -
            halfMaxwellian v * gradX (fun y w => hydroAmplitude (u t y) (θ t y) w) j x v| ≤ C * κ := by
  obtain ⟨κ₀, C₀, hκ₀, hmain⟩ := background_theorem_proof hT hfluid (s := 4 + 1) (by norm_num)
  obtain ⟨Cev, hCev, hev⟩ := exists_eval_bound (n := 4) (by norm_num)
  obtain ⟨dx, hdx⟩ := exists_partialCLM (n := 4) (by norm_num)
  obtain ⟨B, hB, hamp⟩ := exists_amplitude_bound hfluid
  obtain ⟨C, hCdef⟩ : ∃ C, C = 4 * (Cev * |C₀|) := ⟨_, rfl⟩
  obtain ⟨Gb, hGdef⟩ : ∃ Gb, Gb = C * κ₀ + 4 * B := ⟨_, rfl⟩
  have hC : 0 ≤ C := by rw [hCdef]; positivity
  have hGb : 0 ≤ Gb := by rw [hGdef]; positivity
  refine ⟨κ₀, Gb, 1 + κ₀ * Gb, C, hκ₀, hGb, by positivity, hC, fun κ hκ hκle => ?_⟩
  obtain ⟨F, g, hF, hpos, hinit, hexp, herr, G, hG⟩ := hmain κ hκ hκle
  have hval : ∀ t ∈ Icc 0 T, ∀ x v : Vec3, pathField hT.le G t x v = g t x v :=
    fun t ht x v => pathField_eq hT.le hG ht x v
  have hE : ∀ t ∈ Icc 0 T, ∀ x v : Vec3,
      (1 + norm3 v) ^ 4 * |pathField hT.le G t x v -
        halfMaxwellian v * hydroAmplitude (u t x) (θ t x) v| ≤ C * κ ∧
      ∀ j : Fin 3, (1 + norm3 v) ^ 4 * |gradX (pathField hT.le G t) j x v -
        halfMaxwellian v * gradX (fun y w => hydroAmplitude (u t y) (θ t y) w) j x v| ≤ C * κ := by
    intro t ht x v
    obtain ⟨r, hr, hrb⟩ := herr t ht v
    have hδ : weightM v ^ 4 * ‖r‖ ≤ |C₀| * κ :=
      hrb.trans (mul_le_mul_of_nonneg_right (le_abs_self C₀) hκ.le)
    have h := error_bounds hCev hev (h := pathField hT.le G t)
      (a := fun y w => hydroAmplitude (u t y) (θ t y) w)
      (fun y => by rw [hval t ht]; exact hr y) hδ
      (fun y => (hasFDerivAt_pathField hdx hT.le G t y v).differentiableAt)
      (fun y => (hamp t ht y v).1) x
    rwa [show 4 * (Cev * (|C₀| * κ)) = C * κ by rw [hCdef]; ring] at h
  have hw : ∀ v : Vec3, 0 ≤ (1 + norm3 v) ^ 4 := fun v => zero_le_one.trans (one_le_weight v)
  have hCκ : C * κ + 4 * B ≤ Gb := by
    rw [hGdef]; linarith [mul_le_mul_of_nonneg_left hκle hC]
  have hb0 : ∀ t ∈ Icc 0 T, ∀ x v : Vec3, (1 + norm3 v) ^ 4 * |pathField hT.le G t x v| ≤ Gb :=
    fun t ht x v => (weight_triangle (hw v) (hE t ht x v).1
      (weight_mul_le (hamp t ht x v).2.1)).trans hCκ
  have hb1 : ∀ t ∈ Icc 0 T, ∀ j : Fin 3, ∀ x v : Vec3,
      (1 + norm3 v) ^ 4 * |gradX (pathField hT.le G t) j x v| ≤ Gb :=
    fun t ht j x v => (weight_triangle (hw v) ((hE t ht x v).2 j)
      (weight_mul_le ((hamp t ht x v).2.2 j))).trans hCκ
  have hexp' : ∀ t ∈ Icc 0 T, ∀ x v : Vec3,
      F t x v = unitMaxwellian v + κ * halfMaxwellian v * pathField hT.le G t x v :=
    fun t ht x v => by rw [hval t ht]; exact hexp t ht x v
  have hle : ∀ t ∈ Icc 0 T, ∀ x v : Vec3, pathField hT.le G t x v ≤ Gb := fun t ht x v =>
    (le_abs_self _).trans ((le_mul_of_one_le_left (abs_nonneg _) (one_le_weight v)).trans (hb0 t ht x v))
  exact ⟨F, pathField hT.le G, hF, hinit,
    ⟨hexp', fun t ht => measurable_density hF ht,
      fun t ht x v => ⟨hpos t ht x v, hexp' t ht x v ▸ density_le hκ.le hκle hGb (hle t ht x v) v⟩,
      continuous_pathField (by norm_num) hT.le G,
      fun t v => contDiff_pathField (by norm_num) hdx hT.le G t v,
      fun j => continuous_gradX_pathField (by norm_num) hdx hT.le G j, hb0, hb1⟩, hE⟩

end HardSphereFluctuations.Proofs.Background
