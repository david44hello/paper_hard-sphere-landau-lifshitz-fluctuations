-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Fluctuation.Residual.Growth
public import HardSphereFluctuations.Proofs.Fluctuation.Residual.Curve
import HardSphereFluctuations.Lemma62.H2_Basic
import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

/-!
# Phase space functions of size `C`

`PhaseSize C h` bounds `h(·, v)` in `H¹(dx)` by `C (1 + |v|²)^{-2} e^{|v|²/8}`. All norms of the energy, of the dissipation
and of the cost of a source are then at most a constant times `C`. Finite sums `∑ c_i(x) b_i(x, v)` with coefficients in
`H¹` and bounded profiles have a size.
-/

namespace HardSphereFluctuations.Proofs.Fluctuation.ResidualAux

open scoped BigOperators ENNReal
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62
open HardSphereFluctuations.Lemma62.MildEvolution.MildEstimatesAux
open HardSphereFluctuations.Lemma62.MildEvolution.MildEnergySolutionAux
open HardSphereFluctuations.Proofs.Background.FluxCorrectorsAux (IsTame)

/-! ### Functions with a gradient in `x` -/

/-- A continuous function with a jointly continuous gradient in `x`. -/
lemma isC1X_of_grad {h : Vec3 → Vec3 → ℝ} {D : Fin 3 → Vec3 → Vec3 → ℝ} (hc : Continuous (Function.uncurry h))
    (hD : ∀ j, Continuous (Function.uncurry (D j)))
    (H : ∀ x v, HasFDerivAt (fun y => h y v) (coordForm fun j => D j x v) x) :
    IsC1X h ∧ ∀ j x v, gradX h j x v = D j x v := by
  have e : ∀ j x v, gradX h j x v = D j x v := fun j x v => gradX_eq_of_hasFDerivAt (H x v) j
  refine ⟨⟨hc, fun v => contDiff_of_hasFDerivAt (G := fun j x => D j x v) (fun x => H x v) fun j => ?_,
    fun j => ?_⟩, e⟩
  · exact (hD j).comp (continuous_id.prodMk continuous_const)
  · rw [show gradX h j = D j from funext fun x => funext fun v => e j x v]
    exact hD j

lemma isC1X_add {h k : Vec3 → Vec3 → ℝ} (hh : IsC1X h) (hk : IsC1X k) :
    IsC1X (fun x v => h x v + k x v) ∧
      ∀ j x v, gradX (fun x v => h x v + k x v) j x v = gradX h j x v + gradX k j x v := by
  refine isC1X_of_grad (D := fun j x v => gradX h j x v + gradX k j x v) (hh.continuous.add hk.continuous)
    (fun j => (hh.continuous_grad j).add (hk.continuous_grad j)) fun x v => ?_
  have h1 := (hasFDerivAt_gradX (hh.contDiff v) x).add (hasFDerivAt_gradX (hk.contDiff v) x)
  rw [← map_add] at h1
  exact h1

lemma isC1X_const_mul {h : Vec3 → Vec3 → ℝ} (hh : IsC1X h) (a : ℝ) :
    IsC1X (fun x v => a * h x v) ∧ ∀ j x v, gradX (fun x v => a * h x v) j x v = a * gradX h j x v := by
  refine isC1X_of_grad (D := fun j x v => a * gradX h j x v) (continuous_const.mul hh.continuous)
    (fun j => continuous_const.mul (hh.continuous_grad j)) fun x v => ?_
  have h1 := (hasFDerivAt_gradX (hh.contDiff v) x).const_mul a
  rw [← map_smul] at h1
  exact h1

/-- A velocity function does not depend on `x`. -/
lemma isC1X_vel {ψ : Vec3 → ℝ} (hψ : Continuous ψ) :
    IsC1X (fun _ : Vec3 => ψ) ∧ ∀ j x v, gradX (fun _ : Vec3 => ψ) j x v = 0 := by
  refine isC1X_of_grad (D := fun _ _ _ => 0) (hψ.comp continuous_snd) (fun j => continuous_const) fun x v => ?_
  have h1 : (coordForm fun _ : Fin 3 => (0 : ℝ)) = 0 := map_zero coordForm
  rw [h1]
  exact hasFDerivAt_const _ _

section SumMul

variable {ι : Type*} [Fintype ι] {c : ι → Vec3 → ℝ} {b : ι → Vec3 → Vec3 → ℝ}

lemma isC1X_sum_mul (hc : ∀ i, ContDiff ℝ 1 (c i)) (hb : ∀ i, IsC1X (b i)) :
    IsC1X (fun x v => ∑ i, c i x * b i x v) ∧ ∀ j x v, gradX (fun x v => ∑ i, c i x * b i x v) j x v =
      ∑ i, (gradScalar3D (c i) x j * b i x v + c i x * gradX (b i) j x v) := by
  have hcg : ∀ i j, Continuous fun x => gradScalar3D (c i) x j := fun i j =>
    ((hc i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  refine isC1X_of_grad (D := fun j x v => ∑ i, (gradScalar3D (c i) x j * b i x v + c i x * gradX (b i) j x v))
    ?_ (fun j => ?_) fun x v => ?_
  · exact continuous_finsetSum _ fun i _ => ((hc i).continuous.comp continuous_fst).mul (hb i).continuous
  · exact continuous_finsetSum _ fun i _ => (((hcg i j).comp continuous_fst).mul (hb i).continuous).add
      (((hc i).continuous.comp continuous_fst).mul ((hb i).continuous_grad j))
  · have h1 : ∀ i, HasFDerivAt (fun y => c i y * b i y v)
        (coordForm fun j => gradScalar3D (c i) x j * b i x v + c i x * gradX (b i) j x v) x := fun i => by
      have h2 : HasFDerivAt (c i) (coordForm fun j => gradScalar3D (c i) x j) x := by
        have h3 := (((hc i).differentiable one_ne_zero) x).hasFDerivAt
        rwa [← coordForm_eq (fderiv ℝ (c i) x)] at h3
      refine (h2.mul (hasFDerivAt_gradX ((hb i).contDiff v) x)).congr_fderiv ?_
      ext y
      simp only [add_apply, smul_apply, coordForm_apply, smul_eq_mul, Fin.sum_univ_three]
      ring
    have h4 := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => h1 i
    rw [← map_sum] at h4
    refine h4.congr_fderiv (congrArg _ (funext fun j => ?_))
    rw [Finset.sum_apply]

end SumMul

/-! ### The size -/

/-- `h` is `C¹` in `x`, bounded by a multiple of `e^{|v|²/8}`, and `h(·, v)` has the norm at most
`C (1 + |v|²)^{-2} e^{|v|²/8}` in `H¹(dx)`. -/
structure PhaseSize (C : ℝ) (h : Vec3 → Vec3 → ℝ) : Prop where
  c1 : IsC1X h
  bdd : ∃ K : ℝ, ∀ x v, |h x v| ≤ K * Real.exp (1 / 8 * normSq3 v) ∧
    ∀ j, |gradX h j x v| ≤ K * Real.exp (1 / 8 * normSq3 v)
  slice : ∀ v, sliceH1 h v ≤ ENNReal.ofReal ((C * ew 2 v) ^ 2)

/-- `b` is `C¹` in `x`, and `b` and its gradient are at most `A (1 + |v|²)^{-2} e^{|v|²/8}`. -/
structure IsProfile (A : ℝ) (b : Vec3 → Vec3 → ℝ) : Prop where
  c1 : IsC1X b
  bound : ∀ x v, |b x v| ≤ A * ew 2 v
  bound_grad : ∀ j x v, |gradX b j x v| ≤ A * ew 2 v

section Slices

variable {C C' : ℝ} {h k : Vec3 → Vec3 → ℝ}

lemma continuous_slice (hh : Continuous (Function.uncurry h)) (v : Vec3) : Continuous fun x => h x v :=
  hh.comp (continuous_id.prodMk continuous_const)

lemma measurable_slice (hh : Continuous (Function.uncurry h)) (v : Vec3) :
    Measurable fun x => ENNReal.ofReal (h x v ^ 2) :=
  ((continuous_slice hh v).pow 2).measurable.ennreal_ofReal

/-- The norm in `H¹(dx)` as one integral. -/
lemma sliceH1_eq (hh : IsC1X h) (v : Vec3) :
    sliceH1 h v = ∫⁻ x : Vec3, ENNReal.ofReal (h x v ^ 2 + ∑ j : Fin 3, gradX h j x v ^ 2) := by
  unfold sliceH1 sliceSq
  rw [← lintegral_finsetSum _ fun j _ => measurable_slice (hh.continuous_grad j) v,
    ← lintegral_add_left (measurable_slice hh.continuous v)]
  refine lintegral_congr fun x => ?_
  rw [ENNReal.ofReal_add (sq_nonneg _) (Finset.sum_nonneg fun j _ => sq_nonneg _),
    ENNReal.ofReal_sum_of_nonneg fun j _ => sq_nonneg _]

lemma sliceH1_le_of_sq_le (hh : IsC1X h) (v : Vec3) {Φ : Vec3 → ℝ} (hΦ : Integrable Φ)
    (hle : ∀ x, h x v ^ 2 + ∑ j : Fin 3, gradX h j x v ^ 2 ≤ Φ x) :
    sliceH1 h v ≤ ENNReal.ofReal (∫ x, Φ x) := by
  have h0 : ∀ x, 0 ≤ Φ x := fun x =>
    (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun j _ => sq_nonneg _)).trans (hle x)
  rw [sliceH1_eq hh, ofReal_integral_eq_lintegral_ofReal hΦ (ae_of_all _ h0)]
  exact lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hle x)

lemma PhaseSize.mono (hh : PhaseSize C h) (h0 : 0 ≤ C) (hC : C ≤ C') : PhaseSize C' h :=
  ⟨hh.c1, hh.bdd, fun v => (hh.slice v).trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀
    (mul_nonneg h0 (ew_pos 2 v).le) (mul_le_mul_of_nonneg_right hC (ew_pos 2 v).le) 2))⟩

lemma PhaseSize.add (hh : PhaseSize C h) (hk : PhaseSize C' k) (h0 : 0 ≤ C) (h0' : 0 ≤ C') :
    PhaseSize (2 * (C + C')) (fun x v => h x v + k x v) := by
  obtain ⟨h1, h2⟩ := isC1X_add hh.c1 hk.c1
  refine ⟨h1, ?_, fun v => ?_⟩
  · obtain ⟨K, hK⟩ := hh.bdd
    obtain ⟨K', hK'⟩ := hk.bdd
    refine ⟨K + K', fun x v => ⟨?_, fun j => ?_⟩⟩
    · rw [add_mul]
      exact (abs_add_le _ _).trans (add_le_add (hK x v).1 (hK' x v).1)
    · rw [h2, add_mul]
      exact (abs_add_le _ _).trans (add_le_add ((hK x v).2 j) ((hK' x v).2 j))
  · have he := (ew_pos 2 v).le
    have hle : sliceH1 (fun x v => h x v + k x v) v ≤ ENNReal.ofReal 2 * (sliceH1 h v + sliceH1 k v) := by
      rw [sliceH1_eq h1, sliceH1_eq hh.c1, sliceH1_eq hk.c1]
      have hm : Measurable fun x => ENNReal.ofReal (h x v ^ 2 + ∑ j : Fin 3, gradX h j x v ^ 2) :=
        (((continuous_slice hh.c1.continuous v).pow 2).add (continuous_finsetSum _ fun j _ =>
          (continuous_slice (hh.c1.continuous_grad j) v).pow 2)).measurable.ennreal_ofReal
      rw [← lintegral_add_left hm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun x => ?_
      have hn : ∀ l : Vec3 → Vec3 → ℝ, 0 ≤ l x v ^ 2 + ∑ j : Fin 3, gradX l j x v ^ 2 := fun l =>
        add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun j _ => sq_nonneg _)
      simp only
      rw [← ENNReal.ofReal_add (hn h) (hn k), ← ENNReal.ofReal_mul zero_le_two]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [h2, Fin.sum_univ_three]
      nlinarith [sq_nonneg (h x v - k x v), sq_nonneg (gradX h 0 x v - gradX k 0 x v),
        sq_nonneg (gradX h 1 x v - gradX k 1 x v), sq_nonneg (gradX h 2 x v - gradX k 2 x v)]
    refine hle.trans ((mul_le_mul_right (add_le_add (hh.slice v) (hk.slice v)) _).trans ?_)
    rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_mul zero_le_two]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 := mul_nonneg h0 he
    have h4 := mul_nonneg h0' he
    nlinarith [mul_nonneg h3 h4]

lemma PhaseSize.const_mul (hh : PhaseSize C h) (a : ℝ) : PhaseSize (|a| * C) (fun x v => a * h x v) := by
  obtain ⟨h1, h2⟩ := isC1X_const_mul hh.c1 a
  refine ⟨h1, ?_, fun v => ?_⟩
  · obtain ⟨K, hK⟩ := hh.bdd
    refine ⟨|a| * K, fun x v => ⟨?_, fun j => ?_⟩⟩
    · rw [abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hK x v).1 (abs_nonneg a)
    · rw [h2, abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((hK x v).2 j) (abs_nonneg a)
  · have e : sliceH1 (fun x v => a * h x v) v = ENNReal.ofReal (a ^ 2) * sliceH1 h v := by
      rw [sliceH1_eq h1, sliceH1_eq hh.c1, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun x => ?_
      rw [← ENNReal.ofReal_mul (sq_nonneg a)]
      simp only [h2, mul_pow, mul_add, Finset.mul_sum]
    rw [e]
    refine (mul_le_mul_right (hh.slice v) _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (sq_nonneg a)]
    congr 1
    rw [mul_assoc, mul_pow |a|, sq_abs]

/-- Coefficients in `H¹` times bounded profiles. -/
theorem phaseSize_sum_mul {ι : Type*} [Fintype ι] {c : ι → Vec3 → ℝ} {b : ι → Vec3 → Vec3 → ℝ} {A : ℝ}
    (hc : ∀ i, IsCoef C (c i)) (hb : ∀ i, IsProfile A (b i)) :
    PhaseSize (3 * Fintype.card ι * A * C) (fun x v => ∑ i, c i x * b i x v) := by
  obtain ⟨h1, h2⟩ := isC1X_sum_mul (fun i => (hc i).contDiff) fun i => (hb i).c1
  choose K hK using fun i => (hc i).bdd
  refine ⟨h1, ⟨∑ i, 2 * (|K i| * |A|), fun x v => ?_⟩, fun v => ?_⟩
  · have he : ew 2 v ≤ Real.exp (1 / 8 * normSq3 v) := ew_le_zero 2 v
    have hA : A * ew 2 v ≤ |A| * Real.exp (1 / 8 * normSq3 v) :=
      (mul_le_mul_of_nonneg_right (le_abs_self A) (ew_pos 2 v).le).trans
        (mul_le_mul_of_nonneg_left he (abs_nonneg A))
    have hexp := (Real.exp_pos (1 / 8 * normSq3 v)).le
    have hp : ∀ i, ∀ y z : ℝ, |y| ≤ K i → |z| ≤ A * ew 2 v →
        |y * z| ≤ |K i| * |A| * Real.exp (1 / 8 * normSq3 v) := fun i y z hy hz => by
      rw [abs_mul, mul_assoc]
      exact mul_le_mul (hy.trans (le_abs_self _)) (hz.trans hA) (abs_nonneg _) (abs_nonneg _)
    constructor
    · rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      have h3 := hp i _ _ (hK i x).1 ((hb i).bound x v)
      have h4 := (abs_nonneg _).trans h3
      linarith
    · intro j
      rw [h2, Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      have h3 := hp i _ _ ((hK i x).2 j) ((hb i).bound x v)
      have h4 := hp i _ _ (hK i x).1 ((hb i).bound_grad j x v)
      have h5 := abs_add_le (gradScalar3D (c i) x j * b i x v) (c i x * gradX (b i) j x v)
      linarith
  · set n : ℝ := (Fintype.card ι : ℝ) with hn
    set E : ℝ := (A * ew 2 v) ^ 2 with hE
    have hE0 : 0 ≤ E := sq_nonneg _
    have hn0 : 0 ≤ n := Nat.cast_nonneg _
    have hq : ∀ i x, 0 ≤ c i x ^ 2 + ∑ j : Fin 3, gradScalar3D (c i) x j ^ 2 := fun i x =>
      add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun j _ => sq_nonneg _)
    have hI : ∀ i, Integrable fun x => c i x ^ 2 + ∑ j : Fin 3, gradScalar3D (c i) x j ^ 2 := fun i =>
      (hc i).sq.add (integrable_finsetSum _ fun j _ => (hc i).sq_grad j)
    have hb2 : ∀ i x, b i x v ^ 2 ≤ E := fun i x => by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ((hb i).bound x v) 2
    have hb3 : ∀ i j x, gradX (b i) j x v ^ 2 ≤ E := fun i j x => by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ((hb i).bound_grad j x v) 2
    have hcs : ∀ a : ι → ℝ, (∑ i, a i) ^ 2 ≤ n * ∑ i, a i ^ 2 := fun a => by
      have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι)) (f := a)
      rwa [Finset.card_univ] at this
    have hle : ∀ x, (∑ i, c i x * b i x v) ^ 2 + ∑ j : Fin 3, gradX (fun x v => ∑ i, c i x * b i x v) j x v ^ 2 ≤
        7 * n * E * ∑ i, (c i x ^ 2 + ∑ j : Fin 3, gradScalar3D (c i) x j ^ 2) := fun x => by
      have h3 : (∑ i, c i x * b i x v) ^ 2 ≤ n * ∑ i, c i x ^ 2 * E := by
        refine (hcs _).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hn0)
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (hb2 i x) (sq_nonneg _)
      have h4 : ∀ j : Fin 3, gradX (fun x v => ∑ i, c i x * b i x v) j x v ^ 2 ≤
          n * ∑ i, (2 * gradScalar3D (c i) x j ^ 2 * E + 2 * c i x ^ 2 * E) := fun j => by
        rw [h2]
        refine (hcs _).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hn0)
        have h5 := mul_le_mul_of_nonneg_left (hb2 i x) (sq_nonneg (gradScalar3D (c i) x j))
        have h6 := mul_le_mul_of_nonneg_left (hb3 i j x) (sq_nonneg (c i x))
        nlinarith [sq_nonneg (gradScalar3D (c i) x j * b i x v - c i x * gradX (b i) j x v)]
      refine (add_le_add h3 (Finset.sum_le_sum fun j _ => h4 j)).trans ?_
      rw [← Finset.mul_sum, ← mul_add, Finset.sum_comm, ← Finset.sum_add_distrib, mul_comm (7 : ℝ) n,
        mul_assoc, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hn0
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      simp only [Fin.sum_univ_three]
      nlinarith [mul_nonneg (sq_nonneg (gradScalar3D (c i) x 0)) hE0,
        mul_nonneg (sq_nonneg (gradScalar3D (c i) x 1)) hE0, mul_nonneg (sq_nonneg (gradScalar3D (c i) x 2)) hE0]
    refine (sliceH1_le_of_sq_le h1 v ((integrable_finsetSum _ fun i _ => hI i).const_mul _) hle).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [integral_const_mul, integral_finsetSum _ fun i _ => hI i]
    have h7 : ∑ i, ∫ x, (c i x ^ 2 + ∑ j : Fin 3, gradScalar3D (c i) x j ^ 2) ≤ n * C ^ 2 := by
      have h8 : ∀ i ∈ (Finset.univ : Finset ι),
          ∫ x, (c i x ^ 2 + ∑ j : Fin 3, gradScalar3D (c i) x j ^ 2) ≤ C ^ 2 := fun i _ => by
        rw [integral_add (hc i).sq (integrable_finsetSum _ fun j _ => (hc i).sq_grad j),
          integral_finsetSum _ fun j _ => (hc i).sq_grad j]
        exact (hc i).bound
      refine (Finset.sum_le_sum h8).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc 7 * n * E * ∑ i, ∫ x, (c i x ^ 2 + ∑ j : Fin 3, gradScalar3D (c i) x j ^ 2)
        ≤ 7 * n * E * (n * C ^ 2) := mul_le_mul_of_nonneg_left h7 (by positivity)
      _ ≤ (3 * n * A * C * ew 2 v) ^ 2 := by
          rw [hE]
          nlinarith [sq_nonneg (n * A * C * ew 2 v)]

end Slices

/-! ### Combinations with velocity functions, and one collision -/

/-- `∑ c_i(x) ψ_i(v)`. -/
noncomputable def comb {ι : Type*} [Fintype ι] (c : ι → Vec3 → ℝ) (ψ : ι → Vec3 → ℝ) (x v : Vec3) : ℝ :=
  ∑ i, c i x * ψ i v

section Comb

variable {ι : Type*} [Fintype ι] {ψ : ι → Vec3 → ℝ}

lemma exists_uniform_bound {P : ι → ℝ → Prop} (h : ∀ i, ∃ K : ℝ, 0 ≤ K ∧ ∀ K' : ℝ, K ≤ K' → P i K') :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ i, P i K := by
  choose K hK hP using h
  exact ⟨∑ i, K i, Finset.sum_nonneg fun i _ => hK i, fun i => hP i _
    (Finset.single_le_sum (fun i _ => hK i) (Finset.mem_univ i))⟩

lemma exists_profile (hψ : ∀ i, VelTame (ψ i)) : ∃ A : ℝ, 0 ≤ A ∧ ∀ i, IsProfile A fun _ => ψ i := by
  refine exists_uniform_bound fun i => ?_
  obtain ⟨C, hC, h⟩ := (hψ i).bound 2
  obtain ⟨h1, h2⟩ := isC1X_vel (hψ i).cont
  refine ⟨C, hC, fun K hK => ⟨h1, fun x v => (h v).trans (mul_le_mul_of_nonneg_right hK (ew_pos 2 v).le),
    fun j x v => ?_⟩⟩
  rw [h2, abs_zero]
  exact mul_nonneg (hC.trans hK) (ew_pos 2 v).le

/-- Combinations of tame velocity functions with coefficients in `H¹`. -/
theorem exists_comb_size (hψ : ∀ i, VelTame (ψ i)) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (C : ℝ) (c : ι → Vec3 → ℝ),
    (∀ i, IsCoef C (c i)) → PhaseSize (K * C) (comb c ψ) := by
  obtain ⟨A, hA, h⟩ := exists_profile hψ
  exact ⟨3 * Fintype.card ι * A, by positivity, fun C c hc => phaseSize_sum_mul hc h⟩

variable {G : ℝ} {F : Vec3 → Vec3 → ℝ}

lemma IsDensity.colHyp (hF : IsDensity G F) {φ : Vec3 → ℝ} {C : ℝ} (hφ : Continuous φ) (hC : 0 ≤ C)
    (h : ∀ v, |φ v| ≤ C * Real.exp (1 / 8 * normSq3 v)) :
    ColHyp G (1 / 8) C F (fun _ => φ) ∧ ∀ j, ColHyp G (1 / 8) C (gradX F j) (fun _ => φ) :=
  ⟨⟨hF.nonneg, by norm_num, le_rfl, hC, hF.c1.continuous, hφ.comp continuous_snd, hF.bound, fun _ => h⟩,
    fun j => ⟨hF.nonneg, by norm_num, le_rfl, hC, hF.c1.continuous_grad j, hφ.comp continuous_snd,
      hF.bound_grad j, fun _ => h⟩⟩

/-- The collision operator on a combination. -/
lemma adjointCollision_comb (hF : IsDensity G F) (hψ : ∀ i, VelTame (ψ i)) (c : ι → Vec3 → ℝ) (x v : Vec3) :
    adjointCollision F (comb c ψ) x v = ∑ i, c i x * adjointCollision F (fun _ => ψ i) x v := by
  choose C hC h using fun i => (hψ i).growth
  have H := fun i => (hF.colHyp (hψ i).cont (hC i) (h i)).1
  simp only [adjointCollision_eq]
  have e1 : ∀ w (ω : UnitSphere3), colI F (comb c ψ) x v w ω = ∑ i, c i x * colI F (fun _ => ψ i) x v w ω :=
    fun w ω => by
      unfold colI pairDiff comb
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∀ w, colJ F (comb c ψ) x v w = ∑ i, c i x * colJ F (fun _ => ψ i) x v w := fun w => by
    unfold colJ
    simp only [e1]
    rw [integral_finsetSum _ fun i _ => (integrable_colI (H i) x v w).const_mul _]
    exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
  simp only [e2]
  rw [integral_finsetSum _ fun i _ => (integrable_colJ (H i) x v).const_mul _]
  exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _

lemma adjointCollision_zero (F : Vec3 → Vec3 → ℝ) (x v : Vec3) : adjointCollision F (fun _ _ => 0) x v = 0 := by
  simp [adjointCollision, pairDiff]

/-- The collision operator applied to a tame velocity function is a bounded profile. -/
theorem exists_collision_profile (hψ : ∀ i, VelTame (ψ i)) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (G : ℝ) (F : Vec3 → Vec3 → ℝ),
    IsDensity G F → ∀ i, IsProfile (K * G) (adjointCollision F fun _ => ψ i) := by
  have h1 : ∃ K : ℝ, 0 ≤ K ∧ ∀ i, ∀ (G : ℝ) (F : Vec3 → Vec3 → ℝ), IsDensity G F →
      IsProfile (K * G) (adjointCollision F fun _ => ψ i) := by
    refine exists_uniform_bound fun i => ?_
    obtain ⟨K, hK, h⟩ := adjointCollision_tame_bound (hψ i) 2
    obtain ⟨C, hC, hg⟩ := (hψ i).growth
    refine ⟨K, hK, fun K' hK' G F hF => ?_⟩
    obtain ⟨H, H1⟩ := hF.colHyp (hψ i).cont hC hg
    obtain ⟨k1, k2⟩ := isC1X_vel (hψ i).cont
    have hz : ∀ j, gradX (fun _ : Vec3 => ψ i) j = fun _ _ => 0 := fun j =>
      funext fun x => funext fun v => k2 j x v
    have H2 : ∀ j, ColHyp G (1 / 8) C F (gradX (fun _ : Vec3 => ψ i) j) := fun j => by
      rw [hz]
      exact ⟨H.hA, H.ha, H.ha8, H.hM, H.contF, continuous_const, H.boundF, fun x v => by
        rw [abs_zero]; exact mul_nonneg hC (Real.exp_pos _).le⟩
    have hle : ∀ v, K * G * ew 2 v ≤ K' * G * ew 2 v := fun v =>
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK' hF.nonneg) (ew_pos 2 v).le
    obtain ⟨p1, p2⟩ := isC1X_of_grad (h := adjointCollision F fun _ => ψ i)
      (D := fun j => adjointCollision (gradX F j) fun _ => ψ i) (continuous_adjointCollision H)
      (fun j => continuous_adjointCollision (H1 j)) fun x v => by
        have h3 := hasFDerivAt_adjointCollision H hF.c1.contDiff k1.contDiff H1 H2 v x
        simpa only [hz, adjointCollision_zero, add_zero] using h3
    exact ⟨p1, fun x v => (h G F hF.bound x v).trans (hle v), fun j x v => by
      rw [p2]; exact (h G (gradX F j) (hF.bound_grad j) x v).trans (hle v)⟩
  obtain ⟨K, hK, h⟩ := h1
  exact ⟨K, hK, fun G F hF i => h i G F hF⟩

/-- One collision of a combination has a size, proportional to the size of the density. -/
theorem exists_collision_size (hψ : ∀ i, VelTame (ψ i)) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (G C : ℝ) (F : Vec3 → Vec3 → ℝ) (c : ι → Vec3 → ℝ), IsDensity G F → (∀ i, IsCoef C (c i)) →
      PhaseSize (K * G * C) (adjointCollision F (comb c ψ)) := by
  obtain ⟨K, hK, h⟩ := exists_collision_profile hψ
  refine ⟨3 * Fintype.card ι * K, by positivity, fun G C F c hF hc => ?_⟩
  have h1 := phaseSize_sum_mul hc (h G F hF)
  have e : adjointCollision F (comb c ψ) = fun x v => ∑ i, c i x * adjointCollision F (fun _ => ψ i) x v :=
    funext fun x => funext fun v => adjointCollision_comb hF hψ c x v
  rw [e]
  have e2 : 3 * (Fintype.card ι : ℝ) * K * G * C = 3 * Fintype.card ι * (K * G) * C := by ring
  rwa [e2]

end Comb

end HardSphereFluctuations.Proofs.Fluctuation.ResidualAux
