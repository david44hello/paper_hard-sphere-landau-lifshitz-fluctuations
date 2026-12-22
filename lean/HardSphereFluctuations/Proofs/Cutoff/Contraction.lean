-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Cutoff.Basic
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A contraction in the fields with a continuous space derivative

The norm of a pair `(h, ∇h)` is the least `δ` with `|h| ≤ δ W` and `η |∂_i h| ≤ δ W`. A map that keeps a ball and
contracts it by the factor `1/2` has a fixed point in the ball.
-/

namespace HardSphereFluctuations.Proofs.Cutoff

open scoped BigOperators
open MeasureTheory Set Filter

/-- The pair `(h, dh)` lies in the ball of radius `r`: `|h| ≤ r W` and `η |dh i| ≤ r W` on `[0, T]`. -/
def InBall (T η r : ℝ) (W : ℝ → Vec3 → ℝ) (h : Field) (dh : Fin 3 → Field) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ x v : Vec3, |h t x v| ≤ r * W t v ∧ ∀ i, η * |dh i t x v| ≤ r * W t v

/-- The iterates `(h, dh) ↦ (N h, dN h dh)` from zero. -/
def iter (N : Field → Field) (dN : Field → (Fin 3 → Field) → Fin 3 → Field) : ℕ → Field × (Fin 3 → Field)
  | 0 => (fun _ _ _ => 0, fun _ _ _ _ => 0)
  | n + 1 => (N (iter N dN n).1, dN (iter N dN n).1 (iter N dN n).2)

lemma isSpaceC1_zero (T : ℝ) : IsSpaceC1 T (fun _ _ _ => 0) (fun _ _ _ _ => 0) :=
  ⟨continuousOn_const, fun _ => continuousOn_const, fun _ _ x _ => by
    simpa using hasFDerivAt_const (0 : ℝ) x⟩

/-- A bound `C 2^{-n}` that is uniform on a set gives uniform convergence there. -/
lemma tendstoUniformlyOn_of_geometric {α : Type*} {s : Set α} {a : ℕ → α → ℝ} {b : α → ℝ} {C : ℝ}
    (h : ∀ n, ∀ q ∈ s, |a n q - b q| ≤ C * (1 / 2) ^ n) : TendstoUniformlyOn a b atTop s := by
  have hlim : Tendsto (fun n : ℕ => C * (1 / 2 : ℝ) ^ n) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul C
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn q hq
  rw [dist_comm, Real.dist_eq]
  exact (h n q hq).trans_lt hn

lemma norm_sum_smul_proj_le (a : Fin 3 → ℝ) {δ : ℝ} (ha : ∀ i, |a i| ≤ δ) :
    ‖∑ i : Fin 3, a i • (ContinuousLinearMap.proj i : Vec3 →L[ℝ] ℝ)‖ ≤ 3 * δ := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => δ) fun i _ => ?_).trans (by simp))
  have h1 : ‖(ContinuousLinearMap.proj i : Vec3 →L[ℝ] ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by rw [one_mul]; exact norm_le_pi_norm x i
  rw [norm_smul, Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _) h1).trans (ha i)

/-- The fixed point of a contraction `(h, dh) ↦ (N h, dN h dh)`. -/
theorem exists_c1_fixedPoint {T η r W₀ : ℝ} (hη : 0 < η) (hr : 0 ≤ r) {W : ℝ → Vec3 → ℝ}
    (hW : ∀ t ∈ Icc 0 T, ∀ v : Vec3, 0 ≤ W t v ∧ W t v ≤ W₀)
    {N : Field → Field} {dN : Field → (Fin 3 → Field) → Fin 3 → Field}
    (hmaps : ∀ h dh, IsSpaceC1 T h dh → InBall T η r W h dh →
      IsSpaceC1 T (N h) (dN h dh) ∧ InBall T η r W (N h) (dN h dh))
    (hcontr : ∀ h dh g dg, IsSpaceC1 T h dh → InBall T η r W h dh → IsSpaceC1 T g dg → InBall T η r W g dg →
      ∀ δ : ℝ, 0 ≤ δ →
      InBall T η δ W (fun t x v => h t x v - g t x v) (fun i t x v => dh i t x v - dg i t x v) →
      InBall T η (δ / 2) W (fun t x v => N h t x v - N g t x v) (fun i t x v => dN h dh i t x v - dN g dg i t x v)) :
    ∃ h dh, IsSpaceC1 T h dh ∧ InBall T η r W h dh ∧ ∀ t ∈ Icc 0 T, ∀ x v : Vec3, N h t x v = h t x v := by
  set z := iter N dN with hz
  have hball : ∀ n, IsSpaceC1 T (z n).1 (z n).2 ∧ InBall T η r W (z n).1 (z n).2 := fun n => by
    induction n with
    | zero =>
      refine ⟨isSpaceC1_zero T, fun t ht x v => ?_⟩
      have h0 := mul_nonneg hr (hW t ht v).1
      simpa [hz, iter] using h0
    | succ n ih => exact hmaps _ _ ih.1 ih.2
  have hdiff : ∀ n, InBall T η (r * (1 / 2) ^ n) W (fun t x v => (z (n + 1)).1 t x v - (z n).1 t x v)
      (fun i t x v => (z (n + 1)).2 i t x v - (z n).2 i t x v) := fun n => by
    induction n with
    | zero =>
      have h1 := (hball 1).2
      intro t ht x v
      simpa [hz, iter] using h1 t ht x v
    | succ n ih =>
      have h1 := hcontr _ _ _ _ (hball (n + 1)).1 (hball (n + 1)).2 (hball n).1 (hball n).2 _ (by positivity) ih
      have e : r * (1 / 2 : ℝ) ^ (n + 1) = r * (1 / 2) ^ n / 2 := by rw [pow_succ]; ring
      rw [e]
      exact h1
  -- the limits
  have hgeo : ∀ {a : ℕ → ℝ} {C : ℝ}, (∀ n, |a (n + 1) - a n| ≤ C * (1 / 2) ^ n) →
      ∃ b, ∀ n, |a n - b| ≤ 2 * C * (1 / 2) ^ n := fun {a C} h => by
    have hd : ∀ n, dist (a n) (a (n + 1)) ≤ C * (1 / 2) ^ n := fun n => by
      rw [dist_comm, Real.dist_eq]; exact h n
    obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (1 / 2) C (by norm_num) hd)
    refine ⟨b, fun n => ?_⟩
    have h1 := dist_le_of_le_geometric_of_tendsto (1 / 2) C (by norm_num) hd hb n
    rw [Real.dist_eq] at h1
    refine h1.trans (le_of_eq ?_)
    ring
  have hlim : ∀ t x v, ∃ b : ℝ, t ∈ Icc 0 T → ∀ n, |(z n).1 t x v - b| ≤ 2 * (r * W t v) * (1 / 2) ^ n :=
    fun t x v => by
      by_cases ht : t ∈ Icc 0 T
      · obtain ⟨b, hb⟩ := hgeo (a := fun n => (z n).1 t x v) (C := r * W t v) fun n =>
          ((hdiff n t ht x v).1).trans (le_of_eq (by ring))
        exact ⟨b, fun _ => hb⟩
      · exact ⟨0, fun h => absurd h ht⟩
  have hdlim : ∀ i t x v, ∃ b : ℝ, t ∈ Icc 0 T →
      ∀ n, |(z n).2 i t x v - b| ≤ 2 * (η⁻¹ * (r * W t v)) * (1 / 2) ^ n := fun i t x v => by
    by_cases ht : t ∈ Icc 0 T
    · obtain ⟨b, hb⟩ := hgeo (a := fun n => (z n).2 i t x v) (C := η⁻¹ * (r * W t v)) fun n => by
        have h1 := (hdiff n t ht x v).2 i
        have h2 := (le_inv_mul_iff₀ hη).mpr h1
        exact h2.trans (le_of_eq (by ring))
      exact ⟨b, fun _ => hb⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose h hh using hlim
  choose dh hdh using hdlim
  have hu : ∀ n, ∀ q ∈ Icc 0 T ×ˢ (univ : Set (Vec3 × Vec3)),
      |(z n).1 q.1 q.2.1 q.2.2 - h q.1 q.2.1 q.2.2| ≤ 2 * (r * W₀) * (1 / 2) ^ n := fun n q hq => by
    refine (hh _ _ _ hq.1 n).trans ?_
    have h1 := mul_le_mul_of_nonneg_left (hW q.1 hq.1 q.2.2).2 hr
    have h2 : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
    nlinarith
  have hdu : ∀ i n, ∀ q ∈ Icc 0 T ×ˢ (univ : Set (Vec3 × Vec3)),
      |(z n).2 i q.1 q.2.1 q.2.2 - dh i q.1 q.2.1 q.2.2| ≤ 2 * (η⁻¹ * (r * W₀)) * (1 / 2) ^ n := fun i n q hq => by
    refine (hdh _ _ _ _ hq.1 n).trans ?_
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hW q.1 hq.1 q.2.2).2 hr) (inv_pos.mpr hη).le
    have h2 : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
    nlinarith
  have hC1 : IsSpaceC1 T h dh := by
    refine ⟨(tendstoUniformlyOn_of_geometric hu).continuousOn (Frequently.of_forall fun n => (hball n).1.cont),
      fun i => (tendstoUniformlyOn_of_geometric (hdu i)).continuousOn
        (Frequently.of_forall fun n => (hball n).1.cont_grad i), fun t ht x v => ?_⟩
    refine hasFDerivAt_of_tendstoUniformly (l := atTop) (f := fun n y => (z n).1 t y v)
      (f' := fun n y => ∑ i : Fin 3, (z n).2 i t y v • (ContinuousLinearMap.proj i : Vec3 →L[ℝ] ℝ))
      (g' := fun y => ∑ i : Fin 3, dh i t y v • (ContinuousLinearMap.proj i : Vec3 →L[ℝ] ℝ)) ?_
      (fun n y => (hball n).1.hasGrad t ht y v)
      (fun y => ((tendstoUniformlyOn_of_geometric hu).tendsto_at (x := (t, y, v)) ⟨ht, mem_univ _⟩)) x
    have hlim0 : Tendsto (fun n : ℕ => 3 * (2 * (η⁻¹ * (r * W₀)) * (1 / 2 : ℝ) ^ n)) atTop (nhds 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).const_mul (2 * (η⁻¹ * (r * W₀)))).const_mul 3
    refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
    filter_upwards [hlim0.eventually (gt_mem_nhds hε)] with n hn y
    rw [dist_comm, dist_eq_norm, ← Finset.sum_sub_distrib]
    simp only [← sub_smul]
    exact (norm_sum_smul_proj_le _ fun i => hdu i n (t, y, v) ⟨ht, mem_univ _⟩).trans_lt hn
  have hclosed : ∀ {a : ℕ → ℝ} {b C K : ℝ}, (∀ n, |a n - b| ≤ C * (1 / 2) ^ n) → (∀ n, |a n| ≤ K) → |b| ≤ K :=
    fun {a b C K} h1 h2 => by
      have h3 := (tendstoUniformlyOn_of_geometric (s := (univ : Set Unit)) (a := fun n _ => a n) (b := fun _ => b)
        fun n _ _ => h1 n).tendsto_at (x := ()) (mem_univ _)
      exact le_of_tendsto' h3.abs h2
  have hB : InBall T η r W h dh := fun t ht x v => by
    refine ⟨hclosed (hh t x v ht) fun n => ((hball n).2 t ht x v).1, fun i => ?_⟩
    have h1 := hclosed (hdh i t x v ht) (K := η⁻¹ * (r * W t v)) fun n =>
      (le_inv_mul_iff₀ hη).mpr (((hball n).2 t ht x v).2 i)
    exact (le_inv_mul_iff₀ hη).mp h1
  refine ⟨h, dh, hC1, hB, fun t ht x v => ?_⟩
  -- the fixed point equation
  have hfix : ∀ n, |N h t x v - h t x v| ≤ 2 * (2 * (r * W t v)) * (1 / 2) ^ n := fun n => by
    have h0 : InBall T η (2 * r * (1 / 2) ^ n) W (fun t x v => (z n).1 t x v - h t x v)
        (fun i t x v => (z n).2 i t x v - dh i t x v) := fun s hs y w =>
      ⟨(hh s y w hs n).trans (le_of_eq (by ring)), fun i =>
        (le_inv_mul_iff₀ hη).mp ((hdh i s y w hs n).trans (le_of_eq
          (show _ = η⁻¹ * (2 * r * (1 / 2) ^ n * W s w) by ring)))⟩
    have h1' := hcontr _ _ _ _ (hball n).1 (hball n).2 hC1 hB (2 * r * (1 / 2) ^ n) (by positivity) h0
    have h1 := (h1' t ht x v).1
    have h3 := hh t x v ht (n + 1)
    have h4 : (z (n + 1)).1 = N (z n).1 := rfl
    rw [h4] at h3
    have h5 : |N h t x v - h t x v| ≤ |N (z n).1 t x v - N h t x v| + |N (z n).1 t x v - h t x v| := by
      rw [abs_sub_comm (N (z n).1 t x v) (N h t x v)]
      exact abs_sub_le _ _ _
    have h6 : (1 / 2 : ℝ) ^ (n + 1) = (1 / 2) ^ n / 2 := by rw [pow_succ]; ring
    rw [h6] at h3
    have h7 := mul_nonneg (mul_nonneg hr (hW t ht v).1) (show (0 : ℝ) ≤ (1 / 2) ^ n by positivity)
    simp only at h1
    linarith
  have h8 := hclosed (a := fun _ => (0 : ℝ)) (b := N h t x v - h t x v) (K := 0)
    (fun n => by rw [zero_sub, abs_neg]; exact hfix n) fun n => by simp
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h8)

end HardSphereFluctuations.Proofs.Cutoff
