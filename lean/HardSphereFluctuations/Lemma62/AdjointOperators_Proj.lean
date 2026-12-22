-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.AdjointOperators_Maps
import HardSphereFluctuations.Lemma62.H2_Basic
import HardSphereFluctuations.Lemma62.H2_Proj
import HardSphereFluctuations.Proofs.CollisionInvariantsAndOperators
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic

@[expose] public section

/-!
The fibrewise projections `P`, `Q = I - P` as bounded operators on `HW` / `HW1`
(velocity truncation shows that they preserve `HW1`), and the transport commutator.
-/

namespace HardSphereFluctuations.Lemma62.Operators

open scoped BigOperators ENNReal Topology
open MeasureTheory Set Filter HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Spaces

/-! ### Admissible weights -/

/-- Weights between `c M` and `C (1 + |v|²) ϖ`. -/
structure NiceW (W : Vec3 → ℝ) : Prop where
  cont : Continuous W
  pos : ∀ v, 0 < W v
  lower : ∃ c : ℝ, 0 < c ∧ ∀ v, c * unitMaxwellian v ≤ W v
  upper : ∃ C : ℝ, 0 ≤ C ∧ ∀ v, W v ≤ C * ((1 + normSq3 v) * halfMaxwellian v)

lemma one_le_nsq (v : Vec3) : (1 : ℝ) ≤ 1 + normSq3 v := by linarith [normSq3_nonneg v]

lemma niceW_M : NiceW unitMaxwellian where
  cont := continuous_unitMaxwellian
  pos := unitMaxwellian_pos
  lower := ⟨1, one_pos, fun v => (one_mul _).le⟩
  upper := ⟨1, zero_le_one, fun v => by
    rw [one_mul]
    exact (unitMaxwellian_le_halfMaxwellian v).trans
      (le_mul_of_one_le_left (halfMaxwellian_pos v).le (one_le_nsq v))⟩

lemma niceW_h : NiceW halfMaxwellian where
  cont := continuous_halfMaxwellian
  pos := halfMaxwellian_pos
  lower := ⟨1, one_pos, fun v => by rw [one_mul]; exact unitMaxwellian_le_halfMaxwellian v⟩
  upper := ⟨1, zero_le_one, fun v => by
    rw [one_mul]
    exact le_mul_of_one_le_left (halfMaxwellian_pos v).le (one_le_nsq v)⟩

lemma niceW_freq {W : Vec3 → ℝ} (hW : Continuous W) (hpos : ∀ v, 0 < W v)
    (hlo : ∀ v, unitMaxwellian v ≤ W v) (hhi : ∀ v, W v ≤ halfMaxwellian v) :
    NiceW (fun v => collisionFreq v * W v) := by
  obtain ⟨c₁, c₂, h1, h2, hF⟩ := H2.freq_bounds
  refine ⟨continuous_collisionFreq.mul hW, fun v => mul_pos (collisionFreq_pos v) (hpos v),
    ⟨c₁, h1, fun v => ?_⟩, ⟨c₂, h2.le, fun v => ?_⟩⟩
  · exact mul_le_mul (hF v).1 (hlo v) (unitMaxwellian_pos v).le (collisionFreq_pos v).le
  · have h0 := one_le_nsq v
    calc collisionFreq v * W v ≤ (c₂ * (1 + normSq3 v)) * halfMaxwellian v :=
          mul_le_mul (hF v).2 (hhi v) (hpos v).le (by positivity)
      _ = _ := by ring

lemma niceW_freqM : NiceW (fun v => collisionFreq v * unitMaxwellian v) :=
  niceW_freq continuous_unitMaxwellian unitMaxwellian_pos (fun _ => le_rfl)
    unitMaxwellian_le_halfMaxwellian

lemma niceW_freqh : NiceW (fun v => collisionFreq v * halfMaxwellian v) :=
  niceW_freq continuous_halfMaxwellian halfMaxwellian_pos unitMaxwellian_le_halfMaxwellian
    (fun _ => le_rfl)

/-- Rank-one data from polynomial bounds. -/
lemma rankOne_poly {W₁ W₂ a b : Vec3 → ℝ} (hW₁ : NiceW W₁) (hW₂ : NiceW W₂) (ha : Continuous a)
    (hb : Continuous b) {A B : ℝ} {k l : ℕ}
    (hA : ∀ v, a v ^ 2 ≤ A * (1 + normSq3 v) ^ k) (hB : ∀ v, b v ^ 2 ≤ B * (1 + normSq3 v) ^ l) :
    RankOne W₁ W₂ (fun v => a v * unitMaxwellian v) b := by
  obtain ⟨c, hc, hlo⟩ := hW₁.lower
  obtain ⟨C, hC, hhi⟩ := hW₂.upper
  have hM := continuous_unitMaxwellian
  refine ⟨hW₁.cont, hW₁.pos, hW₂.cont, hW₂.pos, (ha.mul hM).measurable, hb.measurable, ?_, ?_⟩
  · refine ((H2.M_poly_integrable k).const_mul (A * c⁻¹)).mono'
      ((((ha.mul hM).measurable.pow_const 2).div hW₁.cont.measurable).aestronglyMeasurable)
      (ae_of_all _ fun v => ?_)
    have hMp := unitMaxwellian_pos v
    have hWp := hW₁.pos v
    rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ hWp]
    have h1 : unitMaxwellian v ≤ c⁻¹ * W₁ v := by
      rw [inv_mul_eq_div, le_div_iff₀ hc]; linarith [hlo v]
    have h2 : 0 ≤ A * (1 + normSq3 v) ^ k := (sq_nonneg _).trans (hA v)
    calc (a v * unitMaxwellian v) ^ 2 = a v ^ 2 * (unitMaxwellian v * unitMaxwellian v) := by ring
      _ ≤ (A * (1 + normSq3 v) ^ k) * (unitMaxwellian v * (c⁻¹ * W₁ v)) :=
          mul_le_mul (hA v) (mul_le_mul_of_nonneg_left h1 hMp.le) (by positivity) h2
      _ = _ := by ring
  · refine ((H2.integrable_poly_hM (l + 1)).const_mul (B * C)).mono'
      ((hW₂.cont.mul (hb.pow 2)).aestronglyMeasurable) (ae_of_all _ fun v => ?_)
    have hWp := hW₂.pos v
    have h2 : 0 ≤ B * (1 + normSq3 v) ^ l := (sq_nonneg _).trans (hB v)
    rw [Real.norm_of_nonneg (by positivity)]
    calc W₂ v * b v ^ 2 ≤ (C * ((1 + normSq3 v) * halfMaxwellian v)) * (B * (1 + normSq3 v) ^ l) :=
          mul_le_mul (hhi v) (hB v) (sq_nonneg _) (hWp.le.trans (hhi v))
      _ = _ := by ring

lemma rankOne_P {W₁ W₂ : Vec3 → ℝ} (hW₁ : NiceW W₁) (hW₂ : NiceW W₂) (i : Fin 5) :
    RankOne W₁ W₂ (fun v => invBasis i v * unitMaxwellian v) (invBasis i) :=
  rankOne_poly hW₁ hW₂ (H2.continuous_invBasis i) (H2.continuous_invBasis i)
    (H2.invBasis_sq_le i) (H2.invBasis_sq_le i)

lemma coord_basis_sq_le (i : Fin 5) (j : Fin 3) (v : Vec3) :
    (v j * invBasis i v) ^ 2 ≤ 9 * (1 + normSq3 v) ^ 3 := by
  have h0 := normSq3_nonneg v
  rw [mul_pow]
  calc v j ^ 2 * invBasis i v ^ 2 ≤ (1 + normSq3 v) * (9 * (1 + normSq3 v) ^ 2) :=
        mul_le_mul ((H2.coord_sq_le v j).trans (by linarith)) (H2.invBasis_sq_le i v)
          (sq_nonneg _) (by positivity)
    _ = _ := by ring

lemma rankOne_vP {W₁ W₂ : Vec3 → ℝ} (hW₁ : NiceW W₁) (hW₂ : NiceW W₂) (j : Fin 3) (i : Fin 5) :
    RankOne W₁ W₂ (fun v => invBasis i v * unitMaxwellian v) (fun v => v j * invBasis i v) :=
  rankOne_poly hW₁ hW₂ (H2.continuous_invBasis i)
    ((continuous_apply j).mul (H2.continuous_invBasis i)) (H2.invBasis_sq_le i)
    (coord_basis_sq_le i j)

lemma rankOne_Pv {W₁ W₂ : Vec3 → ℝ} (hW₁ : NiceW W₁) (hW₂ : NiceW W₂) (j : Fin 3) (i : Fin 5) :
    RankOne W₁ W₂ (fun v => (v j * invBasis i v) * unitMaxwellian v) (invBasis i) :=
  rankOne_poly hW₁ hW₂ ((continuous_apply j).mul (H2.continuous_invBasis i))
    (H2.continuous_invBasis i) (coord_basis_sq_le i j) (H2.invBasis_sq_le i)

/-! ### Representatives of finite sums and differences -/

lemma coe_sub_ae {W : Vec3 → ℝ} (hW : Continuous W) (hpos : ∀ v, 0 < W v) (u w : HW W) :
    ((u - w : HW W) : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p =>
      (u : Vec3 × Vec3 → ℝ) p - (w : Vec3 × Vec3 → ℝ) p := by
  filter_upwards [ae_of_phW hW hpos (Lp.coeFn_sub u w)] with p hp
  rw [hp]; rfl

lemma coe_sum_ae {W : Vec3 → ℝ} (hW : Continuous W) (hpos : ∀ v, 0 < W v) {ι : Type*}
    (s : Finset ι) (u : ι → HW W) :
    ((∑ i ∈ s, u i : HW W) : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p =>
      ∑ i ∈ s, (u i : Vec3 × Vec3 → ℝ) p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [ae_of_phW hW hpos (Lp.coeFn_zero ℝ 2 (phaseMeasureW W))] with p hp
    simpa using hp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [ae_of_phW hW hpos (Lp.coeFn_add (u a) (∑ i ∈ s, u i)), ih] with p h1 h2
    rw [h1, Pi.add_apply, h2, Finset.sum_insert ha]

/-! ### The projections on `HW` -/

section P

variable {W₁ W₂ : Vec3 → ℝ} (hW₁ : NiceW W₁) (hW₂ : NiceW W₂)

/-- `P` as a bounded operator `HW W₁ → HW W₂`. -/
noncomputable def PL : HW W₁ →L[ℝ] HW W₂ := ∑ i : Fin 5, rankL (rankOne_P hW₁ hW₂ i)

lemma PL_coe_of {u : HW W₁} {U : Vec3 → Vec3 → ℝ}
    (hU : (u : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => U p.1 p.2) :
    (PL hW₁ hW₂ u : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => projInvariantsXV U p.1 p.2 := by
  have h1 : PL hW₁ hW₂ u = ∑ i : Fin 5, rankL (rankOne_P hW₁ hW₂ i) u := by
    unfold PL; rw [_root_.sum_apply]
  rw [h1]
  have h2 : ∀ᵐ p ∂phM, ∀ i : Fin 5, (rankL (rankOne_P hW₁ hW₂ i) u : Vec3 × Vec3 → ℝ) p =
      fcoef (fun v => invBasis i v * unitMaxwellian v) (fun p => U p.1 p.2) p.1 * invBasis i p.2 :=
    ae_all_iff.mpr fun i => rankL_coe_of (rankOne_P hW₁ hW₂ i) hU
  filter_upwards [coe_sum_ae hW₂.cont hW₂.pos Finset.univ
    (fun i => rankL (rankOne_P hW₁ hW₂ i) u), h2] with p e1 e2
  rw [e1]
  change _ = projInvariants (U p.1) p.2
  rw [H2.projInvariants_eq]
  exact Finset.sum_congr rfl fun i _ => e2 i

/-- `v_j P` as a bounded operator. -/
noncomputable def vPL (j : Fin 3) : HW W₁ →L[ℝ] HW W₂ := ∑ i : Fin 5, rankL (rankOne_vP hW₁ hW₂ j i)

lemma vPL_coe_of (j : Fin 3) {u : HW W₁} {U : Vec3 → Vec3 → ℝ}
    (hU : (u : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => U p.1 p.2) :
    (vPL hW₁ hW₂ j u : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => p.2 j * projInvariantsXV U p.1 p.2 := by
  have h1 : vPL hW₁ hW₂ j u = ∑ i : Fin 5, rankL (rankOne_vP hW₁ hW₂ j i) u := by
    unfold vPL; rw [_root_.sum_apply]
  rw [h1]
  have h2 : ∀ᵐ p ∂phM, ∀ i : Fin 5, (rankL (rankOne_vP hW₁ hW₂ j i) u : Vec3 × Vec3 → ℝ) p =
      fcoef (fun v => invBasis i v * unitMaxwellian v) (fun p => U p.1 p.2) p.1 *
        (p.2 j * invBasis i p.2) :=
    ae_all_iff.mpr fun i => rankL_coe_of (rankOne_vP hW₁ hW₂ j i) hU
  filter_upwards [coe_sum_ae hW₂.cont hW₂.pos Finset.univ
    (fun i => rankL (rankOne_vP hW₁ hW₂ j i) u), h2] with p e1 e2
  rw [e1]
  change _ = p.2 j * projInvariants (U p.1) p.2
  rw [H2.projInvariants_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => (e2 i).trans ?_
  unfold fcoef; ring

/-- `P v_j` as a bounded operator. -/
noncomputable def PvL (j : Fin 3) : HW W₁ →L[ℝ] HW W₂ := ∑ i : Fin 5, rankL (rankOne_Pv hW₁ hW₂ j i)

lemma PvL_coe_of (j : Fin 3) {u : HW W₁} {U : Vec3 → Vec3 → ℝ}
    (hU : (u : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => U p.1 p.2) :
    (PvL hW₁ hW₂ j u : Vec3 × Vec3 → ℝ) =ᵐ[phM]
      fun p => projInvariantsXV (fun x v => v j * U x v) p.1 p.2 := by
  have h1 : PvL hW₁ hW₂ j u = ∑ i : Fin 5, rankL (rankOne_Pv hW₁ hW₂ j i) u := by
    unfold PvL; rw [_root_.sum_apply]
  rw [h1]
  have h2 : ∀ᵐ p ∂phM, ∀ i : Fin 5, (rankL (rankOne_Pv hW₁ hW₂ j i) u : Vec3 × Vec3 → ℝ) p =
      fcoef (fun v => (v j * invBasis i v) * unitMaxwellian v) (fun p => U p.1 p.2) p.1 *
        invBasis i p.2 :=
    ae_all_iff.mpr fun i => rankL_coe_of (rankOne_Pv hW₁ hW₂ j i) hU
  filter_upwards [coe_sum_ae hW₂.cont hW₂.pos Finset.univ
    (fun i => rankL (rankOne_Pv hW₁ hW₂ j i) u), h2] with p e1 e2
  rw [e1]
  change _ = projInvariants (fun v => v j * U p.1 v) p.2
  rw [H2.projInvariants_eq]
  refine Finset.sum_congr rfl fun i _ => (e2 i).trans ?_
  congr 1
  unfold fcoef
  exact integral_congr_ae (ae_of_all _ fun v => by ring)

end P

section Q

variable {W : Vec3 → ℝ} (hW : NiceW W)

/-- `Q = I - P` on `HW W`. -/
noncomputable def QL : HW W →L[ℝ] HW W := ContinuousLinearMap.id ℝ (HW W) - PL hW hW

lemma QL_apply (u : HW W) : QL hW u = u - PL hW hW u := rfl

lemma QL_coe_of {u : HW W} {U : Vec3 → Vec3 → ℝ}
    (hU : (u : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => U p.1 p.2) :
    (QL hW u : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => projOrthXV U p.1 p.2 := by
  rw [QL_apply]
  filter_upwards [coe_sub_ae hW.cont hW.pos u (PL hW hW u), PL_coe_of hW hW hU, hU] with p h1 h2 h3
  rw [h1, h2, h3]; rfl

end Q

/-! ### Orthonormality and idempotence -/

lemma invBasis_ortho (i j : Fin 5) :
    ∫ u, invBasis i u * (invBasis j u * unitMaxwellian u) = if i = j then 1 else 0 := by
  obtain ⟨_, _, _, φ, ψ, _, _, _, hφ, hψ, hin, _⟩ :=
    Proofs.concrete_hard_sphere_L2_operators_proof 1 one_pos one_lt_two
  rw [← hin i j, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hφ i, hψ j] with v h1 h2
  have hMpow : (unitMaxwellian v) ^ (1 - (1 : ℝ) / 2) * (unitMaxwellian v) ^ ((1 : ℝ) / 2) =
      unitMaxwellian v := by
    rw [← Real.rpow_add (unitMaxwellian_pos v)]; norm_num
  rw [h1, h2]
  simp only [RCLike.inner_apply, conj_trivial]
  linear_combination (-(invBasis i v * invBasis j v)) * hMpow

lemma integrable_basis_mul (i j : Fin 5) :
    Integrable (fun u => invBasis i u * (invBasis j u * unitMaxwellian u)) volume := by
  refine ((H2.M_poly_integrable 2).const_mul 9).mono'
    ((H2.continuous_invBasis i).mul ((H2.continuous_invBasis j).mul
      H2.continuous_M)).aestronglyMeasurable (ae_of_all _ fun u => ?_)
  have h1 := H2.invBasis_sq_le i u
  have h2 := H2.invBasis_sq_le j u
  have hM := unitMaxwellian_pos u
  have h3 : |invBasis i u * invBasis j u| ≤ 9 * (1 + normSq3 u) ^ 2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (invBasis i u + invBasis j u),
      sq_nonneg (invBasis i u - invBasis j u)]
  rw [Real.norm_eq_abs, ← mul_assoc, abs_mul, abs_of_pos hM]
  have := mul_le_mul_of_nonneg_right h3 hM.le
  linarith

/-- The `i`-th coefficient `⟨f, e_i⟩_M`. -/
noncomputable def cf (f : Vec3 → ℝ) (i : Fin 5) : ℝ := ∫ u, f u * (invBasis i u * unitMaxwellian u)

lemma cf_comb (c : Fin 5 → ℝ) (i : Fin 5) : cf (fun v => ∑ k : Fin 5, c k * invBasis k v) i = c i := by
  unfold cf
  have e : ∀ u, (∑ k : Fin 5, c k * invBasis k u) * (invBasis i u * unitMaxwellian u) =
      ∑ k : Fin 5, c k * (invBasis k u * (invBasis i u * unitMaxwellian u)) := fun u => by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
  simp only [e]
  rw [integral_finsetSum _ fun k _ => (integrable_basis_mul k i).const_mul (c k)]
  simp only [integral_const_mul, invBasis_ortho]
  simp

lemma proj_eq_comb (f : Vec3 → ℝ) :
    projInvariants f = fun v => ∑ k : Fin 5, cf f k * invBasis k v :=
  funext fun v => H2.projInvariants_eq f v

lemma cf_proj (f : Vec3 → ℝ) (i : Fin 5) : cf (projInvariants f) i = cf f i := by
  rw [proj_eq_comb]; exact cf_comb _ i

lemma integrable_proj_mul (f : Vec3 → ℝ) (i : Fin 5) :
    Integrable (fun u => projInvariants f u * (invBasis i u * unitMaxwellian u)) volume := by
  rw [proj_eq_comb]
  have e : ∀ u, (∑ k : Fin 5, cf f k * invBasis k u) * (invBasis i u * unitMaxwellian u) =
      ∑ k : Fin 5, cf f k * (invBasis k u * (invBasis i u * unitMaxwellian u)) := fun u => by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
  simp only [e]
  exact integrable_finsetSum _ fun k _ => (integrable_basis_mul k i).const_mul _

lemma cf_orth {f : Vec3 → ℝ} {i : Fin 5}
    (hf : Integrable (fun u => f u * (invBasis i u * unitMaxwellian u)) volume) :
    cf (projOrth f) i = 0 := by
  have e : cf (projOrth f) i = cf f i - cf (projInvariants f) i := by
    unfold cf projOrth
    rw [← integral_sub hf (integrable_proj_mul f i)]
    exact integral_congr_ae (ae_of_all _ fun u => by ring)
  rw [e, cf_proj, sub_self]

lemma proj_projOrth {f : Vec3 → ℝ}
    (hf : ∀ i, Integrable (fun u => f u * (invBasis i u * unitMaxwellian u)) volume) (v : Vec3) :
    projInvariants (projOrth f) v = 0 := by
  rw [proj_eq_comb]
  exact Finset.sum_eq_zero fun i _ => by rw [cf_orth (hf i), zero_mul]

lemma ae_fibre_basis {W : Vec3 → ℝ} (hW : NiceW W) (u : HW W) :
    ∀ᵐ x ∂(volume : Measure Vec3), ∀ i, Integrable
      (fun w => (u : Vec3 × Vec3 → ℝ) (x, w) * (invBasis i w * unitMaxwellian w)) volume :=
  ae_all_iff.mpr fun i => fibre_integrable hW.pos (rankOne_P hW hW i).ha (rankOne_P hW hW i).hIa
    (measurable_rep u) (integrable_sq_rep hW.cont hW.pos u)

/-- `P Q = 0`. -/
lemma PL_QL {W : Vec3 → ℝ} (hW : NiceW W) (u : HW W) : PL hW hW (QL hW u) = 0 := by
  refine HW_ext ?_
  have h1 := PL_coe_of hW hW (QL_coe_of hW (u := u) (U := fun x v => (u : Vec3 × Vec3 → ℝ) (x, v))
    (ae_of_all _ fun p => rfl))
  filter_upwards [h1, ae_of_phW hW.cont hW.pos (Lp.coeFn_zero ℝ 2 (phaseMeasureW W)),
    Measure.quasiMeasurePreserving_fst.ae (ae_fibre_basis hW u)] with p e1 e2 e3
  rw [e1, e2]
  exact proj_projOrth e3 p.2

lemma inner_PL_QL (u : HW unitMaxwellian) :
    inner ℝ (PL niceW_M niceW_M u) (QL niceW_M u) = 0 := by
  have hW := niceW_M
  have hc := hW.cont
  have hp := hW.pos
  set q := QL niceW_M u with hq
  have hqm := measurable_rep q
  have hP := PL_coe_of hW hW (u := u) (U := fun x v => (u : Vec3 × Vec3 → ℝ) (x, v))
    (ae_of_all _ fun p => rfl)
  have hI : Integrable (fun p : Vec3 × Vec3 => unitMaxwellian p.2 *
      ((PL hW hW u : Vec3 × Vec3 → ℝ) p * (q : Vec3 × Vec3 → ℝ) p)) phM := by
    have h := L2.integrable_inner (𝕜 := ℝ) (PL hW hW u) q
    rw [integrable_phW hc hp] at h
    refine h.congr (ae_of_all _ fun p => ?_)
    simp [mul_comm]
  have hcq : ∀ᵐ x ∂(volume : Measure Vec3), ∀ i,
      cf (fun v => (q : Vec3 × Vec3 → ℝ) (x, v)) i = 0 := by
    have hQ := QL_coe_of hW (u := u) (U := fun x v => (u : Vec3 × Vec3 → ℝ) (x, v))
      (ae_of_all _ fun p => rfl)
    filter_upwards [Measure.ae_ae_of_ae_prod hQ, ae_fibre_basis hW u] with x h1 h2 i
    rw [← cf_orth (h2 i)]
    refine integral_congr_ae ?_
    filter_upwards [h1] with v hv
    rw [hv]; rfl
  rw [inner_HW hc hp, integral_prod _ hI]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [Measure.ae_ae_of_ae_prod hP, hcq, ae_fibre_basis hW q] with x h1 h2 h3
  have e : ∀ᵐ v ∂(volume : Measure Vec3), unitMaxwellian v *
      ((PL hW hW u : Vec3 × Vec3 → ℝ) (x, v) * (q : Vec3 × Vec3 → ℝ) (x, v)) =
      ∑ i : Fin 5, cf (fun v => (u : Vec3 × Vec3 → ℝ) (x, v)) i *
        ((q : Vec3 × Vec3 → ℝ) (x, v) * (invBasis i v * unitMaxwellian v)) := by
    filter_upwards [h1] with v hv
    rw [hv]
    change _ * (projInvariants (fun v => (u : Vec3 × Vec3 → ℝ) (x, v)) v * _) = _
    rw [proj_eq_comb, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [integral_congr_ae e, integral_finsetSum _ fun i _ => (h3 i).const_mul _]
  simp only [integral_const_mul]
  exact Finset.sum_eq_zero fun i _ => by
    have := h2 i
    unfold cf at this ⊢
    rw [this, mul_zero]

end HardSphereFluctuations.Lemma62.Operators
