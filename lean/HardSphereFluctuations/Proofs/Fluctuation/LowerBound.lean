-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Fluctuation.Hermite
import HardSphereFluctuations.Proofs.FluidAndCoupling
import HardSphereFluctuations.Proofs.GaussianPathRealization
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Probability.HasLaw

@[expose] public section

/-!
# The lower bound in (6.5)

On intervals of length `ℓ = α κ²` the ground mode of the fluid temperature has independent increments of size `√ℓ`, that
of the kinetic field has increments of size `ℓ / κ`. The expected maxima over the `T / ℓ` intervals depend only on
the marginal laws, and under every coupling their difference is at most twice the expected uniform distance.
-/

namespace HardSphereFluctuations.Proofs.Fluctuation

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

namespace LowerBoundAux

/-! ### An isonormal process on a finite-dimensional subspace -/

section Isonormal

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℝ K]

/-- The coordinates of `x` in an orthonormal basis of `V`, continued by zero. -/
private noncomputable def basisCoeff (V : Submodule ℝ K) [FiniteDimensional ℝ V] (x : K) (n : ℕ) : ℝ :=
  if h : n < Module.finrank ℝ V then inner ℝ ((stdOrthonormalBasis ℝ V ⟨n, h⟩ : V) : K) x else 0

/-- The isonormal process `x ↦ ∑ ⟨eₙ, x⟩ ωₙ` on `V`. -/
private noncomputable def noise (V : Submodule ℝ K) [FiniteDimensional ℝ V] (x : K) (ω : ℕ → ℝ) : ℝ :=
  ∑ n ∈ Finset.range (Module.finrank ℝ V), basisCoeff V x n * ω n

variable (V : Submodule ℝ K) [FiniteDimensional ℝ V]

private lemma basisCoeff_eq_zero (x : K) {n : ℕ} (hn : n ∉ Finset.range (Module.finrank ℝ V)) :
    basisCoeff V x n = 0 := by
  unfold basisCoeff
  exact dite_eq_right fun h => hn (Finset.mem_range.mpr h)

private lemma basisCoeff_sub (x y : K) (n : ℕ) : basisCoeff V (x - y) n = basisCoeff V x n - basisCoeff V y n := by
  unfold basisCoeff
  split_ifs
  · exact inner_sub_right _ _ _
  · exact (sub_zero 0).symm

private lemma basisCoeff_sum {m : ℕ} (c : Fin m → ℝ) (x : Fin m → K) (n : ℕ) :
    basisCoeff V (∑ i, c i • x i) n = ∑ i, c i * basisCoeff V (x i) n := by
  unfold basisCoeff
  split_ifs
  · rw [inner_sum]
    exact Finset.sum_congr rfl fun i _ => inner_smul_right _ _ _
  · simp

private lemma noise_sub (x y : K) (ω : ℕ → ℝ) : noise V (x - y) ω = noise V x ω - noise V y ω := by
  unfold noise
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun n _ => by rw [basisCoeff_sub, sub_mul]

private lemma noise_sum {m : ℕ} (c : Fin m → ℝ) (x : Fin m → K) (ω : ℕ → ℝ) :
    noise V (∑ i, c i • x i) ω = ∑ i, c i * noise V (x i) ω := by
  unfold noise
  simp_rw [basisCoeff_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun n _ => mul_assoc _ _ _

private lemma tsum_basisCoeff_mul {x y : K} (hx : x ∈ V) (hy : y ∈ V) :
    ∑' n, basisCoeff V x n * basisCoeff V y n = inner ℝ x y := by
  rw [tsum_eq_sum (s := Finset.range (Module.finrank ℝ V))
    fun n hn => by rw [basisCoeff_eq_zero V x hn, zero_mul], Finset.sum_range]
  have h := (stdOrthonormalBasis ℝ V).sum_inner_mul_inner ⟨x, hx⟩ ⟨y, hy⟩
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
  unfold basisCoeff
  rw [dite_eq_left i.2, dite_eq_left i.2, real_inner_comm]
  rfl

private lemma summable_basisCoeff_sq (x : K) : Summable fun n => basisCoeff V x n ^ 2 :=
  summable_of_ne_finset_zero (s := Finset.range (Module.finrank ℝ V))
    fun n hn => by rw [basisCoeff_eq_zero V x hn, sq, zero_mul]

private lemma measurable_noise (x : K) : Measurable (noise V x) :=
  Finset.measurable_sum _ fun n _ => (measurable_pi_apply n).const_mul _

private lemma tendsto_noise (x : K) (ω : ℕ → ℝ) :
    Filter.Tendsto (fun N => ∑ n ∈ Finset.range N, basisCoeff V x n * ω n) Filter.atTop (nhds (noise V x ω)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (Module.finrank ℝ V)] with N hN
  refine Finset.sum_subset (Finset.range_mono hN) fun n _ hn => ?_
  rw [basisCoeff_eq_zero V x hn, zero_mul]

private lemma noise_hasLaw {x : K} (hx : x ∈ V) :
    ∃ v : ℝ≥0, (v : ℝ) = ‖x‖ ^ 2 ∧ HasLaw (noise V x) (gaussianReal 0 v) stdGaussianSeqMeasure := by
  refine ⟨_, ?_, gaussianSeries_hasLaw (summable_basisCoeff_sq V x) (measurable_noise V x).aemeasurable
    (ae_of_all _ (tendsto_noise V x))⟩
  change ∑' n, basisCoeff V x n ^ 2 = _
  simp_rw [sq (basisCoeff V x _)]
  rw [tsum_basisCoeff_mul V hx hx, real_inner_self_eq_norm_sq]

private lemma noise_iIndepFun {m : ℕ} {x : Fin m → K} (hx : ∀ i, x i ∈ V)
    (horth : ∀ i j, i ≠ j → inner ℝ (x i) (x j) = 0) :
    iIndepFun (fun i => noise V (x i)) stdGaussianSeqMeasure :=
  gaussianSeries_iIndepFun_of_orthogonal (a := fun i => basisCoeff V (x i))
    (fun i => summable_basisCoeff_sq V (x i))
    (fun i j hij => (tsum_basisCoeff_mul V (hx i) (hx j)).trans (horth i j hij))
    (fun i => (measurable_noise V (x i)).aemeasurable) fun i => ae_of_all _ (tendsto_noise V (x i))

private lemma norm_sum_sq {m : ℕ} (c : Fin m → ℝ) (x : Fin m → K) :
    ‖∑ i, c i • x i‖ ^ 2 = ∑ i, ∑ j, c i * c j * inner ℝ (x i) (x j) := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right, mul_assoc]

private lemma noise_family {ι : Type} {x : ι → K} (hx : ∀ i, x i ∈ V) :
    IsCenteredGaussianFamily stdGaussianSeqMeasure univ (fun i j => inner ℝ (x i) (x j))
      (fun i ω => noise V (x i) ω) := by
  intro n y c _
  obtain ⟨v, hv, hlaw⟩ := noise_hasLaw V (x := ∑ i, c i • x (y i))
    (V.sum_mem fun i _ => V.smul_mem _ (hx (y i)))
  refine ⟨v, hv.trans (norm_sum_sq _ _), ?_⟩
  have e : noise V (∑ i, c i • x (y i)) = fun ω => ∑ i, c i * noise V (x (y i)) ω :=
    funext fun ω => noise_sum V c (fun i => x (y i)) ω
  exact e ▸ hlaw

end Isonormal

/-! ### Laws of finite centered Gaussian families -/

section Laws

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {μ' : Measure Ω'}

private lemma family_aemeasurable {ι : Type} {C : ι → ι → ℝ} {Y : ι → Ω → ℝ}
    (h : IsCenteredGaussianFamily μ univ C Y) (i : ι) : AEMeasurable (Y i) μ := by
  obtain ⟨v, -, hv⟩ := h 1 (fun _ => i) (fun _ => 1) fun _ => mem_univ _
  simpa using hv.aemeasurable

/-- The law of an increment of a family with the covariance `⟨a s, a t⟩`. -/
private lemma family_increment_hasLaw {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℝ K] {ι : Type}
    {a : ι → K} {Y : ι → Ω → ℝ} (h : IsCenteredGaussianFamily μ univ (fun s t => inner ℝ (a s) (a t)) Y)
    (s t : ι) : ∃ v : ℝ≥0, (v : ℝ) = ‖a t - a s‖ ^ 2 ∧
      HasLaw (fun ω => Y t ω - Y s ω) (gaussianReal 0 v) μ := by
  obtain ⟨v, hv, hlaw⟩ := h 2 ![t, s] ![1, -1] fun _ => mem_univ _
  refine ⟨v, ?_, ?_⟩
  · rw [hv, ← norm_sum_sq ![1, -1] fun i => a (![t, s] i)]
    simp [Fin.sum_univ_two, sub_eq_add_neg]
  · have e : (fun ω => ∑ i : Fin 2, (![1, -1] : Fin 2 → ℝ) i * Y (![t, s] i) ω) = fun ω => Y t ω - Y s ω := by
      funext ω
      simp [Fin.sum_univ_two, sub_eq_add_neg]
    exact e ▸ hlaw

/-- Two finite centered Gaussian families with the same covariance have the same joint law. -/
private lemma map_eq_of_family {n : ℕ} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] {C : Fin n → Fin n → ℝ}
    {Y : Fin n → Ω → ℝ} {Y' : Fin n → Ω' → ℝ} (h : IsCenteredGaussianFamily μ univ C Y)
    (h' : IsCenteredGaussianFamily μ' univ C Y') :
    μ.map (fun ω k => Y k ω) = μ'.map (fun ω k => Y' k ω) := by
  have hR : AEMeasurable (fun ω k => Y k ω) μ := aemeasurable_pi_iff.mpr (family_aemeasurable h)
  have hR' : AEMeasurable (fun ω k => Y' k ω) μ' := aemeasurable_pi_iff.mpr (family_aemeasurable h')
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one,
    AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable hR,
    AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable hR']
  set c : Fin n → ℝ := fun i => L fun j => if i = j then 1 else 0
  have hsum : ∀ y : Fin n → ℝ, L y = ∑ i, c i * y i := fun y =>
    (LinearMap.pi_apply_eq_sum_univ (L : (Fin n → ℝ) →ₗ[ℝ] ℝ) y).trans
      (Finset.sum_congr rfl fun i _ => mul_comm _ _)
  obtain ⟨v, hv, hL⟩ := h n id c fun _ => mem_univ _
  obtain ⟨v', hv', hL'⟩ := h' n id c fun _ => mem_univ _
  have hvv : v = v' := NNReal.coe_injective (hv.trans hv'.symm)
  have e : (⇑L ∘ fun ω k => Y k ω) = fun ω => ∑ i, c i * Y (id i) ω := funext fun ω => hsum _
  have e' : (⇑L ∘ fun ω k => Y' k ω) = fun ω => ∑ i, c i * Y' (id i) ω := funext fun ω => hsum _
  rw [e, e', hL.map_eq, hL'.map_eq, hvv]

end Laws

/-! ### The maximal increment on a grid -/

/-- The largest absolute increment of a finite sequence. -/
private noncomputable def gridInc {m : ℕ} (y : Fin (m + 1) → ℝ) : ℝ := ‖fun k : Fin m => y k.succ - y k.castSucc‖

private lemma continuous_gridInc {m : ℕ} : Continuous (gridInc (m := m)) :=
  (continuous_pi fun k => (continuous_apply k.succ).sub (continuous_apply k.castSucc)).norm

private lemma gridInc_sub_le {m : ℕ} (y z : Fin (m + 1) → ℝ) : |gridInc y - gridInc z| ≤ 2 * ‖y - z‖ := by
  refine (abs_norm_sub_norm_le _ _).trans ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k => ?_)
  have h1 := norm_le_pi_norm (y - z) k.succ
  have h2 := norm_le_pi_norm (y - z) k.castSucc
  calc ‖(y k.succ - y k.castSucc) - (z k.succ - z k.castSucc)‖
      = ‖(y - z) k.succ - (y - z) k.castSucc‖ := by congr 1; simp only [Pi.sub_apply]; ring
    _ ≤ ‖(y - z) k.succ‖ + ‖(y - z) k.castSucc‖ := norm_sub_le _ _
    _ ≤ 2 * ‖y - z‖ := by linarith

private lemma maxAbsInc_eq_gridInc {T ℓ : ℝ} (f : ℝ → ℝ) :
    maxAbsInc T ℓ f = gridInc (m := ⌊T / ℓ⌋₊) fun k => f ((k : ℕ) * ℓ) := by
  unfold maxAbsInc gridInc
  split_ifs with h
  · apply le_antisymm
    · refine Finset.sup'_le _ _ fun k hk => ?_
      have h1 := norm_le_pi_norm (fun k : Fin ⌊T / ℓ⌋₊ => f ((k.succ : ℕ) * ℓ) - f ((k.castSucc : ℕ) * ℓ))
        ⟨k, Finset.mem_range.mp hk⟩
      simpa [Real.norm_eq_abs] using h1
    · have h0 := Finset.le_sup' (fun k : ℕ => |f (((k : ℝ) + 1) * ℓ) - f ((k : ℝ) * ℓ)|)
        (Finset.mem_range.mpr h)
      refine (pi_norm_le_iff_of_nonneg ((abs_nonneg _).trans h0)).mpr fun k => ?_
      have h1 := Finset.le_sup' (fun k : ℕ => |f (((k : ℝ) + 1) * ℓ) - f ((k : ℝ) * ℓ)|)
        (Finset.mem_range.mpr k.2)
      simpa [Real.norm_eq_abs] using h1
  · have : IsEmpty (Fin ⌊T / ℓ⌋₊) := by
      rw [Nat.eq_zero_of_not_pos h]; infer_instance
    exact (norm_of_subsingleton _).symm

private lemma integrable_gridInc {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K : Type} [NormedAddCommGroup K]
    [InnerProductSpace ℝ K] {m : ℕ} {a : Fin (m + 1) → K} {Y : Fin (m + 1) → Ω → ℝ}
    (h : IsCenteredGaussianFamily μ univ (fun s t => inner ℝ (a s) (a t)) Y) :
    Integrable (fun ω => gridInc fun k => Y k ω) μ := by
  refine Integrable.norm (integrable_pi_iff.mpr fun k => ?_)
  obtain ⟨v, -, hv⟩ := family_increment_hasLaw h k.castSucc k.succ
  exact hv.integrable (memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1))

/-! ### Expected maxima of the increments -/

private lemma grid_le {T ℓ : ℝ} (hT : 0 < T) (hℓ : 0 < ℓ) {k : ℕ} (hk : k ≤ ⌊T / ℓ⌋₊) : (k : ℝ) * ℓ ≤ T :=
  (le_div_iff₀ hℓ).mp ((Nat.cast_le.mpr hk).trans (Nat.floor_le (div_pos hT hℓ).le))

/-- The grid points `k ℓ`, `k ≤ T / ℓ`. -/
private noncomputable def gridPt {T ℓ : ℝ} (hT : 0 < T) (hℓ : 0 < ℓ) (k : Fin (⌊T / ℓ⌋₊ + 1)) : Icc (0 : ℝ) T :=
  ⟨(k : ℕ) * ℓ, by positivity, grid_le hT hℓ (Nat.lt_succ_iff.mp k.2)⟩

/-- The expected maximal increments: independent increments of size `σ √ℓ` give a large maximum. -/
private lemma expected_increments {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℝ K] {T σ A κ ℓ : ℝ}
    (hT : 0 < T) (hσ : 0 < σ) (hA : 0 < A) (hκ : 0 < κ) (hℓ : 0 < ℓ) (h4 : 4 * ℓ ≤ T) {a b : ℝ → K}
    (ha : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖a t - a s‖ ≤ A * (|t - s| / κ)) (hb : HasBrownianPart T σ A b)
    {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {μ' : Measure Ω'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] {Y : Icc (0 : ℝ) T → Ω → ℝ} {Y' : Icc (0 : ℝ) T → Ω' → ℝ}
    (hY : IsCenteredGaussianFamily μ univ (fun s t : Icc (0 : ℝ) T => inner ℝ (a s) (a t)) Y)
    (hY' : IsCenteredGaussianFamily μ' univ (fun s t : Icc (0 : ℝ) T => inner ℝ (b s) (b t)) Y') :
    σ * √ℓ * stdNormalMaxExpect ⌊T / ℓ⌋₊ - 2 * A * ℓ * √(Real.log (⌊T / ℓ⌋₊ : ℝ)) -
        2 * A * (ℓ / κ) * √(Real.log (⌊T / ℓ⌋₊ : ℝ)) ≤
      ∫ ω, gridInc (fun k => Y' (gridPt hT hℓ k) ω) ∂μ' - ∫ ω, gridInc (fun k => Y (gridPt hT hℓ k) ω) ∂μ := by
  classical
  obtain ⟨β, hβ⟩ := hb
  set m := ⌊T / ℓ⌋₊
  -- the interval with the number `k`
  have hβk : ∀ k : Fin m, _ := fun k => hβ ((k : ℕ) * ℓ) ((k : ℕ) * ℓ + ℓ) (by positivity) (by linarith)
    (by have := grid_le hT hℓ (Nat.succ_le_of_lt k.2); push_cast at this; linarith)
  -- a finite-dimensional space with all vectors that occur
  set S : Set K := range (fun k : Fin (m + 1) => b ((k : ℕ) * ℓ)) ∪
    range (fun k : Fin m => β ((k : ℕ) * ℓ) ((k : ℕ) * ℓ + ℓ))
  set V : Submodule ℝ K := Submodule.span ℝ S
  have hfin : FiniteDimensional ℝ V :=
    FiniteDimensional.span_of_finite ℝ ((finite_range _).union (finite_range _))
  have hbV : ∀ k : Fin (m + 1), b ((k : ℕ) * ℓ) ∈ V := fun k => Submodule.subset_span (Or.inl ⟨k, rfl⟩)
  have hβV : ∀ k : Fin m, β ((k : ℕ) * ℓ) ((k : ℕ) * ℓ + ℓ) ∈ V := fun k => Submodule.subset_span (Or.inr ⟨k, rfl⟩)
  have hbV' : ∀ k : Fin m, b ((k : ℕ) * ℓ + ℓ) ∈ V := fun k => by
    have h := hbV k.succ
    rwa [Fin.val_succ, Nat.cast_add_one, add_one_mul] at h
  set Xf : (ℕ → ℝ) → ℝ → ℝ := fun ω t => noise V (b t) ω
  set Xk : Ω → ℝ → ℝ := fun ω t => if h : t ∈ Icc 0 T then Y ⟨t, h⟩ ω else 0
  have key := short_time_inc_decomp_from_gaussian_increments_proof stdGaussianSeqMeasure μ (σ_bm := σ) (C_r := A)
    (C_k := A) hT hκ hℓ h4 hσ hA hA Xf Xk
    (fun k ω => noise V (β ((k : ℕ) * ℓ) ((k : ℕ) * ℓ + ℓ)) ω)
    (fun k ω => noise V (b ((k : ℕ) * ℓ + ℓ) - b ((k : ℕ) * ℓ) - β ((k : ℕ) * ℓ) ((k : ℕ) * ℓ + ℓ)) ω)
    (fun ω k => by simp only [Xf, noise_sub]; ring)
    (noise_iIndepFun V hβV fun i j hij => by
      rcases lt_or_gt_of_ne hij with h | h
      · refine (hβk j).2.2 _ _ (by positivity) (by linarith) ?_
        have : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast h
        nlinarith
      · rw [real_inner_comm]
        refine (hβk i).2.2 _ _ (by positivity) (by linarith) ?_
        have : ((j : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast h
        nlinarith)
    (fun k => by
      obtain ⟨v, hv, hlaw⟩ := noise_hasLaw V (hβV k)
      have e : v = ⟨σ ^ 2 * ℓ, by positivity⟩ := NNReal.coe_injective (by
        rw [hv, (hβk k).2.1, add_sub_cancel_left]; rfl)
      exact e ▸ hlaw)
    (fun k => by
      obtain ⟨v, hv, hlaw⟩ := noise_hasLaw V (V.sub_mem (V.sub_mem (hbV' k) (hbV k.castSucc)) (hβV k))
      refine ⟨v, ?_, hlaw⟩
      have h1 := (hβk k).1
      rw [add_sub_cancel_left] at h1
      rw [hv]
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2)
    (fun k => by
      have hs : ((k : ℕ) : ℝ) * ℓ ∈ Icc 0 T := (gridPt hT hℓ k.castSucc).2
      have ht : (((k : ℕ) : ℝ) + 1) * ℓ ∈ Icc 0 T := by
        have h := grid_le hT hℓ (Nat.succ_le_of_lt k.2)
        rw [Nat.cast_succ] at h
        exact ⟨by positivity, h⟩
      obtain ⟨v, hv, hlaw⟩ := family_increment_hasLaw (a := fun t : Icc (0 : ℝ) T => a t) hY ⟨_, hs⟩ ⟨_, ht⟩
      refine ⟨v, ?_, ?_⟩
      · have h1 := ha _ hs _ ht
        rw [show (((k : ℕ) : ℝ) + 1) * ℓ - ((k : ℕ) : ℝ) * ℓ = ℓ by ring, abs_of_pos hℓ] at h1
        rw [hv]
        exact pow_le_pow_left₀ (norm_nonneg _) h1 2
      · simp only [Xk, dite_eq_left hs, dite_eq_left ht]
        exact hlaw)
  obtain ⟨k1, k2, k3⟩ := key
  -- the maxima are those of the given processes
  have ek : ∫ ω, maxAbsInc T ℓ (Xk ω) ∂μ = ∫ ω, gridInc (fun k => Y (gridPt hT hℓ k) ω) ∂μ := by
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [maxAbsInc_eq_gridInc]
    congr 1
    funext k
    exact dite_eq_left (gridPt hT hℓ k).2
  have hlaw : stdGaussianSeqMeasure.map (fun ω (k : Fin (m + 1)) => noise V (b ((k : ℕ) * ℓ)) ω) =
      μ'.map (fun ω k => Y' (gridPt hT hℓ k) ω) :=
    map_eq_of_family (noise_family V hbV) fun n x c _ => hY' n (fun i => gridPt hT hℓ (x i)) c fun _ => mem_univ _
  have ef : ∫ ω, maxAbsInc T ℓ (Xf ω) ∂stdGaussianSeqMeasure =
      ∫ ω, gridInc (fun k => Y' (gridPt hT hℓ k) ω) ∂μ' := by
    simp only [maxAbsInc_eq_gridInc]
    have h1 := integral_map (μ := stdGaussianSeqMeasure)
      (φ := fun ω (k : Fin (m + 1)) => noise V (b ((k : ℕ) * ℓ)) ω)
      (aemeasurable_pi_iff.mpr fun k => (measurable_noise V _).aemeasurable)
      (f := gridInc) continuous_gridInc.aestronglyMeasurable
    have h2 := integral_map (μ := μ') (φ := fun ω k => Y' (gridPt hT hℓ k) ω)
      (aemeasurable_pi_iff.mpr fun k => family_aemeasurable hY' _)
      (f := gridInc) continuous_gridInc.aestronglyMeasurable
    rw [← h2, ← hlaw, h1]
  rw [ek] at k3
  rw [ef] at k1
  linarith

/-! ### Lipschitz functions under a coupling -/

/-- The expectations of a Lipschitz function under two laws differ by at most the coupling error. -/
private lemma ofReal_integral_sub_le {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {P Q : Measure E} [IsProbabilityMeasure P] {f : E → ℝ} {L : ℝ≥0} (hL : L ≠ 0)
    (hf : LipschitzWith L f) (hP : Integrable f P) (hQ : Integrable f Q) :
    ENNReal.ofReal (∫ x, f x ∂Q - ∫ x, f x ∂P) ≤ L * couplingError P Q := by
  have hL0 : (L : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hL
  rw [mul_comm, ← ENNReal.div_le_iff hL0 ENNReal.coe_ne_top]
  refine le_iInf fun π => le_iInf fun h1 => le_iInf fun h2 => ?_
  rw [ENNReal.div_le_iff hL0 ENNReal.coe_ne_top, mul_comm]
  have hπ : IsProbabilityMeasure π := ⟨by
    rw [← Set.preimage_univ (f := (Prod.fst : E × E → E)), ← Measure.map_apply measurable_fst MeasurableSet.univ, h1]
    exact measure_univ⟩
  have hfm : Measurable f := hf.continuous.measurable
  have i1 : Integrable (fun p : E × E => f p.1) π := by
    rw [← h1] at hP
    exact hP.comp_measurable measurable_fst
  have i2 : Integrable (fun p : E × E => f p.2) π := by
    rw [← h2] at hQ
    exact hQ.comp_measurable measurable_snd
  have e1 : ∫ x, f x ∂P = ∫ p, f p.1 ∂π := by
    rw [← h1, integral_map measurable_fst.aemeasurable hfm.aestronglyMeasurable]
  have e2 : ∫ x, f x ∂Q = ∫ p, f p.2 ∂π := by
    rw [← h2, integral_map measurable_snd.aemeasurable hfm.aestronglyMeasurable]
  have hmeas : AEStronglyMeasurable (fun p : E × E => f p.2 - f p.1) π :=
    ((hfm.comp measurable_snd).sub (hfm.comp measurable_fst)).aestronglyMeasurable
  have h12 := eLpNorm_le_eLpNorm_of_exponent_le (μ := π) (f := fun p : E × E => f p.2 - f p.1)
    (p := 1) (q := 2) (by norm_num)
  rw [eLpNorm_one_eq_lintegral_enorm hmeas,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hmeas] at h12
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat] at h12
  rw [e1, e2, ← integral_sub i2 i1]
  calc ENNReal.ofReal (∫ p, (f p.2 - f p.1) ∂π) ≤ ‖∫ p, (f p.2 - f p.1) ∂π‖ₑ := Real.ofReal_le_enorm _
    _ ≤ ∫⁻ p, ‖f p.2 - f p.1‖ₑ ∂π := enorm_integral_le_lintegral_enorm _
    _ ≤ (∫⁻ p, ‖f p.2 - f p.1‖ₑ ^ 2 ∂π) ^ (1 / 2 : ℝ) := h12
    _ ≤ (∫⁻ p, (L : ℝ≥0∞) ^ 2 * ‖p.1 - p.2‖ₑ ^ 2 ∂π) ^ (1 / 2 : ℝ) := by
        refine ENNReal.rpow_le_rpow (lintegral_mono fun p => ?_) (by norm_num)
        have h := hf p.2 p.1
        rw [edist_comm p.2 p.1, edist_eq_enorm_sub, edist_eq_enorm_sub] at h
        rw [← mul_pow]
        exact pow_le_pow_left₀ zero_le h 2
    _ = L * (∫⁻ p, ‖p.1 - p.2‖ₑ ^ 2 ∂π) ^ (1 / 2 : ℝ) := by
        rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.coe_ne_top),
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num

/-! ### The ground mode of a path -/

/-- The ground mode of a path at finitely many times. -/
private noncomputable def groundAt {T : ℝ} {n : ℕ} (τ : Fin n → Icc (0 : ℝ) T)
    (x : C(Icc (0 : ℝ) T, HermiteNeg10)) : Fin n → ℝ := fun k => hermiteCoord (x (τ k)) groundMode

private lemma hermiteCoord_groundMode (y : HermiteNeg10) : hermiteCoord y groundMode = y groundMode := by
  simp [hermiteCoord, groundMode]

private lemma groundAt_sub_le {T : ℝ} {n : ℕ} (τ : Fin n → Icc (0 : ℝ) T) (x y : C(Icc (0 : ℝ) T, HermiteNeg10)) :
    ‖groundAt τ x - groundAt τ y‖ ≤ ‖x - y‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun k => ?_
  have e : (groundAt τ x - groundAt τ y) k = ((x - y) (τ k)) groundMode := by
    simp only [groundAt, Pi.sub_apply, hermiteCoord_groundMode]
    rfl
  rw [e]
  exact (lp.norm_apply_le_norm (by norm_num) _ _).trans ((x - y).norm_coe_le_norm (τ k))

private lemma lipschitz_groundInc {T : ℝ} {m : ℕ} (τ : Fin (m + 1) → Icc (0 : ℝ) T) :
    LipschitzWith 2 fun x : C(Icc (0 : ℝ) T, HermiteNeg10) => gridInc (groundAt τ x) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq, dist_eq_norm]
    exact (gridInc_sub_le _ _).trans (mul_le_mul_of_nonneg_left (groundAt_sub_le τ x y) (by norm_num))

/-- Under every coupling the expected maximal increments differ by at most twice the root mean square distance. -/
private lemma groundInc_le_couplingError {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℝ K] {T : ℝ} {m : ℕ}
    (τ : Fin (m + 1) → Icc (0 : ℝ) T) {a b : ℝ → K} {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {μ' : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    {X : Ω → C(Icc (0 : ℝ) T, HermiteNeg10)} {X' : Ω' → C(Icc (0 : ℝ) T, HermiteNeg10)}
    (hX : AEMeasurable X μ) (hX' : AEMeasurable X' μ')
    (hY : IsCenteredGaussianFamily μ univ (fun s t : Icc (0 : ℝ) T => inner ℝ (a s) (a t))
      (fun t ω => hermiteCoord (X ω t) groundMode))
    (hY' : IsCenteredGaussianFamily μ' univ (fun s t : Icc (0 : ℝ) T => inner ℝ (b s) (b t))
      (fun t ω => hermiteCoord (X' ω t) groundMode)) :
    ENNReal.ofReal (∫ ω, gridInc (groundAt τ (X' ω)) ∂μ' - ∫ ω, gridInc (groundAt τ (X ω)) ∂μ) ≤
      2 * couplingError (μ.map X) (μ'.map X') := by
  have hf := lipschitz_groundInc τ
  have hfm : ∀ ρ : Measure C(Icc (0 : ℝ) T, HermiteNeg10),
      AEStronglyMeasurable (fun x => gridInc (groundAt τ x)) ρ :=
    fun ρ => hf.continuous.measurable.aestronglyMeasurable
  have i1 : Integrable (fun ω => gridInc (groundAt τ (X ω))) μ :=
    integrable_gridInc (a := fun k => a (τ k)) fun n x c _ => hY n (fun i => τ (x i)) c fun _ => mem_univ _
  have i2 : Integrable (fun ω => gridInc (groundAt τ (X' ω))) μ' :=
    integrable_gridInc (a := fun k => b (τ k)) fun n x c _ => hY' n (fun i => τ (x i)) c fun _ => mem_univ _
  have : IsProbabilityMeasure (μ.map X) := inferInstance
  have hc := ofReal_integral_sub_le two_ne_zero hf ((integrable_map_measure (hfm _) hX).mpr i1)
    ((integrable_map_measure (hfm _) hX').mpr i2)
  rw [integral_map hX (hfm _), integral_map hX' (hfm _)] at hc
  exact hc

/-! ### The choice of the constants -/

/-- The number of intervals exceeds `1 / κ` and any fixed number. -/
private lemma many_intervals {T r κ : ℝ} {n : ℕ} (hr : 0 < r) (hr1 : r ≤ 1) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hκT : κ ≤ T / (n + 4)) :
    4 * (r * κ) ^ 2 ≤ T ∧ n ≤ ⌊T / (r * κ) ^ 2⌋₊ ∧ 1 / κ ≤ (⌊T / (r * κ) ^ 2⌋₊ : ℝ) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : κ * (n + 4) ≤ T := (le_div_iff₀ (by positivity)).mp hκT
  have hrκ : r * κ ≤ κ := mul_le_of_le_one_left hκ.le hr1
  have h2 : (r * κ) ^ 2 ≤ κ ^ 2 := pow_le_pow_left₀ (by positivity) hrκ 2
  have h3 : κ ^ 2 ≤ κ := by nlinarith
  have hinv : 1 ≤ 1 / κ := (one_le_div hκ).mpr hκ1
  have h4 : n + 1 + 1 / κ ≤ T / (r * κ) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have h5 : (n + 1 + 1 / κ) * κ ^ 2 = (n + 1) * κ ^ 2 + κ := by field_simp
    calc (n + 1 + 1 / κ) * (r * κ) ^ 2 ≤ (n + 1 + 1 / κ) * κ ^ 2 :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ T := by rw [h5]; nlinarith
  have h6 := Nat.lt_floor_add_one (T / (r * κ) ^ 2)
  refine ⟨by nlinarith, ?_, by linarith⟩
  have h7 : (n : ℝ) ≤ (⌊T / (r * κ) ^ 2⌋₊ : ℝ) := by linarith
  exact_mod_cast h7

private lemma rate_arithmetic {σ A r κ S s N : ℝ} (hσ : 0 < σ) (hA : 0 < A) (hr : 0 < r) (hrA : r ≤ σ / (16 * A))
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hs : 0 ≤ s) (hsS : s ≤ S) (hN : 1 / 2 * S ≤ N) :
    2 * (r * σ / 8 * κ * s) ≤
      σ * (r * κ) * N - 2 * A * (r * κ) ^ 2 * S - 2 * A * ((r * κ) ^ 2 / κ) * S := by
  have h1 : r * (16 * A) ≤ σ := (le_div_iff₀ (by positivity)).mp hrA
  have hS : 0 ≤ S := hs.trans hsS
  have e : (r * κ) ^ 2 / κ = r ^ 2 * κ := by field_simp
  have h2 : σ * (r * κ) * (1 / 2 * S) ≤ σ * (r * κ) * N := mul_le_mul_of_nonneg_left hN (by positivity)
  have h3 : r * σ * κ * s ≤ r * σ * κ * S := mul_le_mul_of_nonneg_left hsS (by positivity)
  have h4 : 2 * A * (r * κ) ^ 2 * S ≤ 2 * A * (r ^ 2 * κ) * S := by
    have h5 : (r * κ) ^ 2 ≤ r ^ 2 * κ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    gcongr
  have h6 : r * κ * S * (r * (16 * A)) ≤ r * κ * S * σ := mul_le_mul_of_nonneg_left h1 (by positivity)
  rw [e]
  nlinarith

end LowerBoundAux

open LowerBoundAux in
theorem couplingError_lower_bound {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℝ K] {T σ A : ℝ} (hT : 0 < T)
    (hσ : 0 < σ) (hA : 0 ≤ A) :
    ∃ c κ₀ : ℝ, 0 < c ∧ 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∀ a b : ℝ → K,
      (∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖a t - a s‖ ≤ A * (|t - s| / κ)) → HasBrownianPart T σ A b →
      ∀ {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] (μ : Measure Ω) (μ' : Measure Ω')
        [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] (X : Ω → C(Icc (0 : ℝ) T, HermiteNeg10))
        (X' : Ω' → C(Icc (0 : ℝ) T, HermiteNeg10)), AEMeasurable X μ → AEMeasurable X' μ' →
        IsCenteredGaussianFamily μ univ (fun s t : Icc (0 : ℝ) T => inner ℝ (a s) (a t))
          (fun t ω => hermiteCoord (X ω t) groundMode) →
        IsCenteredGaussianFamily μ' univ (fun s t : Icc (0 : ℝ) T => inner ℝ (b s) (b t))
          (fun t ω => hermiteCoord (X' ω t) groundMode) →
        ENNReal.ofReal (c * κ * Real.sqrt (Real.log (1 / κ))) ≤ couplingError (μ.map X) (μ'.map X') := by
  obtain ⟨n, -, hn⟩ := stdNormalMaxExpect_sqrt_log_lower_bound
  have hA' : 0 < A + 1 := by linarith
  set r : ℝ := min 1 (σ / (16 * (A + 1)))
  have hr : 0 < r := lt_min one_pos (by positivity)
  refine ⟨r * σ / 8, min 1 (T / (n + 4)), by positivity, lt_min one_pos (by positivity), ?_⟩
  intro κ hκ hκ0 a b ha hb Ω Ω' _ _ μ μ' _ _ X X' hX hX' hY hY'
  have hκ1 : κ ≤ 1 := hκ0.trans (min_le_left _ _)
  obtain ⟨h4, hm, hκm⟩ := many_intervals hr (min_le_left _ _) hκ hκ1 (hκ0.trans (min_le_right _ _))
  have hℓ : 0 < (r * κ) ^ 2 := by positivity
  have hmain := expected_increments hT hσ hA' hκ hℓ h4
    (fun s hs t ht => (ha s hs t ht).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
    (hb.mono (by linarith)) hY hY'
  rw [Real.sqrt_sq (by positivity)] at hmain
  have hs : √(Real.log (1 / κ)) ≤ √(Real.log (⌊T / (r * κ) ^ 2⌋₊ : ℝ)) :=
    Real.sqrt_le_sqrt (Real.log_le_log (by positivity) hκm)
  have hrate := (rate_arithmetic hσ hA' hr (min_le_right _ _) hκ hκ1 (Real.sqrt_nonneg _) hs (hn _ hm)).trans hmain
  have hc := groundInc_le_couplingError (gridPt hT hℓ) hX hX' hY hY'
  have h2 : (2 : ℝ≥0∞) * ENNReal.ofReal (r * σ / 8 * κ * √(Real.log (1 / κ))) ≤
      2 * couplingError (μ.map X) (μ'.map X') := by
    refine le_trans ?_ hc
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal hrate
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp h2

end HardSphereFluctuations.Proofs.Fluctuation
