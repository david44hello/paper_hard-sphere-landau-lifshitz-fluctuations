-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Tactic

@[expose] public section

/-!
# Resolvents of the embedding of a Hilbert triple

For a bounded injective map `ι : V → H` with dense range put `B = ι† ι`. The resolvents
`S = (B + ε)⁻¹` are symmetric on `V`. As `ε → 0`, `S B` tends to the identity of `V` and `ι S ι†` tends
to the identity of `H`, both strongly.
-/

namespace HardSphereFluctuations.Proofs.LionsTheorem

open Set Filter Topology ContinuousLinearMap

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Equibounded operators that tend to zero on a dense set tend to zero everywhere. -/
lemma tendsto_zero_of_dense {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℕ → E →L[ℝ] F} {C : ℝ}
    (hC : ∀ n x, ‖T n x‖ ≤ C * ‖x‖) {s : Set E} (hs : Dense s)
    (h : ∀ x ∈ s, Tendsto (fun n => T n x) atTop (𝓝 0)) (x : E) :
    Tendsto (fun n => T n x) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hC1 : 0 < |C| + 1 := by positivity
  obtain ⟨y, hy, hxy⟩ := hs.exists_dist_lt x (ε := ε / (2 * (|C| + 1))) (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (h y hy) (ε / 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  rw [dist_zero_right] at h1 ⊢
  rw [dist_eq_norm, lt_div_iff₀ (by positivity)] at hxy
  have h2 : ‖T n (x - y)‖ ≤ (|C| + 1) * ‖x - y‖ :=
    (hC n _).trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (norm_nonneg _))
  have h3 : T n x = T n (x - y) + T n y := by rw [← map_add, sub_add_cancel]
  rw [h3]
  refine (norm_add_le _ _).trans_lt ?_
  linarith

variable (ι : V →L[ℝ] H)

/-- The scalar product of `H` seen in `V`. -/
lemma inner_adjoint_self (x y : V) : inner ℝ (adjoint ι (ι x)) y = inner ℝ (ι x) (ι y) :=
  adjoint_inner_left ι y (ι x)

/-- The resolvent `(ι† ι + ε)⁻¹`. -/
lemma exists_resolvent {ε : ℝ} (hε : 0 < ε) :
    ∃ S : V →L[ℝ] V, (∀ x, adjoint ι (ι (S x)) + ε • S x = x) ∧
      ∀ x, S (adjoint ι (ι x)) + ε • S x = x := by
  set T : V →L[ℝ] V := adjoint ι ∘L ι + ε • ContinuousLinearMap.id ℝ V with hT
  have hTx : ∀ x, T x = adjoint ι (ι x) + ε • x := fun x => by simp [hT]
  have hu : IsUnit T := by
    refine isUnit_of_forall_le_norm_inner_map T (c := ⟨ε, hε.le⟩) hε fun x => ?_
    have h1 : inner ℝ (T x) x = ‖ι x‖ ^ 2 + ε * ‖x‖ ^ 2 := by
      rw [hTx, inner_add_left, inner_adjoint_self, real_inner_smul_left, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq]
    rw [h1, Real.norm_of_nonneg (by positivity)]
    change ‖x‖ ^ 2 * ε ≤ _
    nlinarith [sq_nonneg ‖ι x‖]
  obtain ⟨U, hU⟩ := hu
  refine ⟨(↑U⁻¹ : V →L[ℝ] V), fun x => ?_, fun x => ?_⟩
  · rw [← hTx, ← hU]
    change ((U : V →L[ℝ] V) * (↑U⁻¹ : V →L[ℝ] V)) x = x
    rw [Units.mul_inv]; rfl
  · rw [← map_smul, ← map_add, ← hTx, ← hU]
    change ((↑U⁻¹ : V →L[ℝ] V) * (U : V →L[ℝ] V)) x = x
    rw [Units.inv_mul]; rfl

section resolvent

variable {ι} {ε : ℝ} {S : V →L[ℝ] V}

/-- A resolvent is symmetric. -/
lemma resolvent_symm (h : ∀ x, adjoint ι (ι (S x)) + ε • S x = x) (x y : V) :
    inner ℝ (S x) y = inner ℝ x (S y) := by
  have h1 : inner ℝ (S x) y = inner ℝ (S x) (adjoint ι (ι (S y)) + ε • S y) := by rw [h y]
  have h2 : inner ℝ x (S y) = inner ℝ (adjoint ι (ι (S x)) + ε • S x) (S y) := by rw [h x]
  rw [h1, h2, inner_add_right, inner_add_left, inner_adjoint_self, adjoint_inner_right,
    real_inner_smul_left, real_inner_smul_right]

/-- The energy of a resolvent. -/
lemma resolvent_energy (h : ∀ x, adjoint ι (ι (S x)) + ε • S x = x) (x : V) :
    ‖ι (S x)‖ ^ 2 + ε * ‖S x‖ ^ 2 = inner ℝ x (S x) := by
  have h2 : inner ℝ x (S x) = inner ℝ (adjoint ι (ι (S x)) + ε • S x) (S x) := by rw [h x]
  rw [h2, inner_add_left, inner_adjoint_self, real_inner_smul_left, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]

/-- `ε S` is a contraction. -/
lemma resolvent_smul_le (hε : 0 < ε) (h : ∀ x, adjoint ι (ι (S x)) + ε • S x = x) (x : V) :
    ‖ε • S x‖ ≤ ‖x‖ := by
  have h1 := resolvent_energy h x
  have h2 := real_inner_le_norm x (S x)
  rw [norm_smul, Real.norm_of_nonneg hε.le]
  rcases (norm_nonneg (S x)).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]; exact norm_nonneg _
  · refine le_of_mul_le_mul_right ?_ h0
    nlinarith [sq_nonneg ‖ι (S x)‖]

/-- `ι S ι†` is a contraction. -/
lemma resolvent_conj_le (hε : 0 < ε) (h : ∀ x, adjoint ι (ι (S x)) + ε • S x = x) (y : H) :
    ‖ι (S (adjoint ι y))‖ ≤ ‖y‖ := by
  have h1 := resolvent_energy h (adjoint ι y)
  rw [adjoint_inner_left] at h1
  have h2 := real_inner_le_norm y (ι (S (adjoint ι y)))
  rcases (norm_nonneg (ι (S (adjoint ι y)))).eq_or_lt with h0 | h0
  · rw [← h0]; exact norm_nonneg _
  · refine le_of_mul_le_mul_right ?_ h0
    nlinarith [mul_nonneg hε.le (sq_nonneg ‖S (adjoint ι y)‖)]

end resolvent

/-- The range of `ι† ι` is dense when `ι` is injective. -/
lemma dense_range_adjoint_comp (hι : Function.Injective ι) :
    Dense (range fun x => adjoint ι (ι x)) := by
  have h : (adjoint ι ∘L ι).range.topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro y hy
    have h1 := (Submodule.mem_orthogonal _ _).mp hy (adjoint ι (ι y)) ⟨y, rfl⟩
    rw [inner_adjoint_self, real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at h1
    exact hι (by rw [h1, map_zero])
  have h2 := Submodule.dense_iff_topologicalClosure_eq_top.mpr h
  exact h2

/-- The adjoint of a map with dense range is injective. -/
lemma adjoint_injective_of_denseRange (hι : DenseRange ι) : Function.Injective (adjoint ι) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  have h : Set.EqOn (fun x : H => inner ℝ x y) (fun _ => 0) (range ι) := by
    rintro _ ⟨v, rfl⟩
    change inner ℝ (ι v) y = 0
    rw [← adjoint_inner_right, hy, inner_zero_right]
  have h1 := congrFun ((by fun_prop : Continuous fun x : H => inner ℝ x y).ext_on hι
    continuous_const h) y
  exact inner_self_eq_zero.mp h1

/-- Symmetric operators `S n` on `V` such that `S n ι† ι` and `ι S n ι†` tend strongly to the
identities of `V` and `H`. -/
theorem exists_approximate_inverse (hd : DenseRange ι) (hι : Function.Injective ι) :
    ∃ S : ℕ → V →L[ℝ] V, (∀ n x y, inner ℝ (S n x) y = inner ℝ x (S n y)) ∧
      (∀ n x, ‖S n (adjoint ι (ι x))‖ ≤ 2 * ‖x‖) ∧
      (∀ x, Tendsto (fun n => S n (adjoint ι (ι x))) atTop (𝓝 x)) ∧
      ∀ y, Tendsto (fun n => ι (S n (adjoint ι y))) atTop (𝓝 y) := by
  have hε : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  choose S h1 h2 using fun n => exists_resolvent ι (hε n)
  have hS : ∀ n x, S n (adjoint ι (ι x)) = x - (1 / ((n : ℝ) + 1)) • S n x := fun n x =>
    eq_sub_of_add_eq (h2 n x)
  have hzero : ∀ x : V, Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) • S n x) atTop (𝓝 0) := by
    refine tendsto_zero_of_dense (T := fun n : ℕ => (1 / ((n : ℝ) + 1)) • S n) (C := 1)
      (fun n x => by rw [one_mul]; exact resolvent_smul_le (hε n) (h1 n) x)
      (dense_range_adjoint_comp ι hι) ?_
    rintro _ ⟨x, rfl⟩
    refine squeeze_zero_norm (a := fun n : ℕ => 1 / ((n : ℝ) + 1) * (2 * ‖x‖)) (fun n => ?_) ?_
    · change ‖(1 / ((n : ℝ) + 1)) • S n (adjoint ι (ι x))‖ ≤ _
      rw [norm_smul, Real.norm_of_nonneg (hε n).le, hS]
      refine mul_le_mul_of_nonneg_left ?_ (hε n).le
      have := resolvent_smul_le (hε n) (h1 n) x
      exact (norm_sub_le _ _).trans (by linarith)
    · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (2 * ‖x‖)
  have hone : ∀ x, Tendsto (fun n => S n (adjoint ι (ι x))) atTop (𝓝 x) := fun x => by
    simpa only [hS, sub_zero] using (tendsto_const_nhds (x := x)).sub (hzero x)
  refine ⟨S, fun n => resolvent_symm (h1 n), fun n x => ?_, hone, fun y => ?_⟩
  · rw [hS]
    have := resolvent_smul_le (hε n) (h1 n) x
    exact (norm_sub_le _ _).trans (by linarith)
  · have h3 := tendsto_zero_of_dense
      (T := fun n => ContinuousLinearMap.id ℝ H - ι ∘L S n ∘L adjoint ι) (C := 2)
      (fun n x => ?_) hd ?_ y
    · have h4 := (tendsto_const_nhds (x := y)).sub h3
      simpa using h4
    · have := resolvent_conj_le (hε n) (h1 n) x
      change ‖x - ι (S n (adjoint ι x))‖ ≤ _
      exact (norm_sub_le _ _).trans (by linarith)
    · rintro _ ⟨x, rfl⟩
      have h4 := (ι.continuous.tendsto _).comp (hone x)
      have h5 := (tendsto_const_nhds (x := ι x)).sub h4
      rw [sub_self] at h5
      exact h5

end HardSphereFluctuations.Proofs.LionsTheorem
