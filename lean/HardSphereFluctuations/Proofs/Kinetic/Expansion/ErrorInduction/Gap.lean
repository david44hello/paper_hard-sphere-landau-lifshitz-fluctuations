-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Cumulants.Signed
public import HardSphereFluctuations.Proofs.Kinetic.Ensemble.Exclusion
public import HardSphereFluctuations.Proofs.Kinetic.Expansion.Marked

@[expose] public section

/-!
# The difference of the actual and the retained hierarchy

`Δ_i` is the actual minus the retained hierarchy, both with records. It is homogeneous in the test
function, and `Δ_0 = 0`.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.ErrorInductionAux

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

variable {m : ℕ}

/-! ### Test functions -/

theorem isTest_const_mul {V : Type} [Finite V] (a : ℝ) {φ : (V → Marked m) → ℝ} (hφ : IsTest φ) :
    IsTest fun X => a * φ X := by
  obtain ⟨⟨C, hC⟩, φ', hm, hae⟩ := hφ
  refine ⟨⟨|a| * C, fun X => ?_⟩, fun X => a * φ' X, hm.const_mul a, ?_⟩
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hC X) (abs_nonneg a)
  · filter_upwards [hae] with x hx ρ
    rw [hx ρ]

/-! ### Homogeneity -/

theorem markedKernel_const_mul (Q : Slab) (O : Observation m) (i : ℕ) {S J : Type} [Finite S] [Finite J]
    (mk : S → Bool) (a : ℝ) (φ : (S → Marked m) → ℝ) :
    markedKernel Q O i S J mk (fun X => a * φ X) = fun X => a * markedKernel Q O i S J mk φ X := by
  funext X
  unfold markedKernel
  rw [mul_finsum]
  refine finsum_congr fun y => ?_
  split_ifs
  · ring
  · rw [mul_zero]

variable (ε T : ℝ) (f₀ : Vec3 → Vec3 → ℝ) (Γ L : ℕ) (O : Observation m)

theorem actual_const_mul (i : ℕ) (V : Type) [Finite V] (mk : V → Bool) (a : ℝ) (φ : (V → Marked m) → ℝ) :
    actual ε T f₀ Γ L O i V mk (fun X => a * φ X) = a * actual ε T f₀ Γ L O i V mk φ :=
  integral_const_mul a _

theorem markedRetained_const_mul (i : ℕ) (V : Type) [Finite V] (mk : V → Bool) (a : ℝ) (φ : (V → Marked m) → ℝ) :
    markedRetained ε T f₀ Γ L O i V mk (fun X => a * φ X) = a * markedRetained ε T f₀ Γ L O i V mk φ := by
  induction i generalizing V with
  | zero => exact integral_const_mul a _
  | succ i ih =>
    simp only [markedRetained]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [markedKernel_const_mul, ih]
    ring

/-! ### The difference -/

/-- `Δ_i`: the actual minus the retained hierarchy, with records. -/
noncomputable def gap (i : ℕ) (V : Type) [Finite V] (mk : V → Bool) (φ : (V → Marked m) → ℝ) : ℝ :=
  actual ε T f₀ Γ L O i V mk φ - markedRetained ε T f₀ Γ L O i V mk φ

theorem gap_const_mul (i : ℕ) (V : Type) [Finite V] (mk : V → Bool) (a : ℝ) (φ : (V → Marked m) → ℝ) :
    gap ε T f₀ Γ L O i V mk (fun X => a * φ X) = a * gap ε T f₀ Γ L O i V mk φ := by
  rw [gap, gap, actual_const_mul, markedRetained_const_mul, mul_sub]

variable {ε T f₀ Γ L O}

/-- A bound for `|φ| ≤ 1` gives a bound for `|φ| ≤ A`. -/
theorem abs_gap_le {i : ℕ} {V : Type} [Finite V] {mk : V → Bool} {δ : ℝ}
    (hδ : ∀ φ : (V → Marked m) → ℝ, IsTest φ → (∀ X, |φ X| ≤ 1) → |gap ε T f₀ Γ L O i V mk φ| ≤ δ)
    {φ : (V → Marked m) → ℝ} (hφ : IsTest φ) {A : ℝ} (hA : 0 < A) (h : ∀ X, |φ X| ≤ A) :
    |gap ε T f₀ Γ L O i V mk φ| ≤ A * δ := by
  have h1 := hδ (fun X => A⁻¹ * φ X) (isTest_const_mul A⁻¹ hφ) fun X => by
    rw [abs_mul, abs_of_pos (inv_pos.2 hA), inv_mul_le_iff₀ hA, mul_one]
    exact h X
  rwa [gap_const_mul, abs_mul, abs_of_pos (inv_pos.2 hA), inv_mul_le_iff₀ hA] at h1

/-! ### Time zero -/

theorem measurable_firstRecord : Measurable fun z : Phase => ((z, firstRecord z) : Marked m) := by
  have h : Measurable fun z : Phase => norm3 z.2 := (EnsembleAux.continuous_norm3.comp continuous_snd).measurable
  exact measurable_id.prodMk ((Measurable.of_eval fun _ => measurable_id).prodMk (h.prodMk measurable_const))

theorem standardBorel_marked (m : ℕ) : StandardBorelSpace (Marked m) := by
  have h1 : StandardBorelSpace Phase := by unfold Phase; infer_instance
  have h2 : StandardBorelSpace (Fin m → Phase) := StandardBorelSpace.pi_countable
  have h3 : StandardBorelSpace (ℝ × ℝ) := inferInstance
  have h4 : StandardBorelSpace (Rec m) := StandardBorelSpace.prod
  exact StandardBorelSpace.prod

theorem countablySeparated_marked (m n : ℕ) : MeasurableSpace.CountablySeparated (Fin n → Marked m) := by
  have h1 := standardBorel_marked m
  have h2 : StandardBorelSpace (Fin n → Marked m) := StandardBorelSpace.pi_countable
  exact @MeasurableSpace.countablySeparated_of_separatesPoints _ _ inferInstance inferInstance

theorem standardBorel_phases (n : ℕ) : StandardBorelSpace (Fin n → Phase) := by
  have h1 : StandardBorelSpace Phase := by unfold Phase; infer_instance
  exact StandardBorelSpace.pi_countable

theorem measurableEmbedding_firstRecord (n : ℕ) :
    MeasurableEmbedding fun (q : Fin n → Phase) k => ((q k, firstRecord (q k)) : Marked m) :=
  have := standardBorel_phases n
  have := countablySeparated_marked m n
  Measurable.measurableEmbedding
    (Measurable.of_eval fun k => measurable_firstRecord.comp (measurable_pi_apply k))
    fun _ _ h => funext fun k => congrArg Prod.fst (congrFun h k)

theorem gap_zero (V : Type) [Finite V] (mk : V → Bool) (φ : (V → Marked m) → ℝ) :
    gap ε T f₀ Γ L O 0 V mk φ = 0 := by
  have hm : factorialMeasure ε f₀ (stateRecord ε T Γ L O 0) (Nat.card V) =
      (factorialMeasure ε f₀ (fun _ z k => z k) (Nat.card V)).map
        fun (q : Fin (Nat.card V) → Phase) k => ((q k, firstRecord (q k)) : Marked m) :=
    CumulantsAux.factorialMeasure_map (ρ := fun _ z k => z k) (fun _ k => (measurable_pi_apply k).aemeasurable)
      measurable_firstRecord _
  rw [gap, actual, hm, (measurableEmbedding_firstRecord _).integral_map]
  exact sub_self _

end HardSphereFluctuations.Proofs.Kinetic.ErrorInductionAux
