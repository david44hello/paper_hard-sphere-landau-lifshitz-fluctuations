-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Trajectory
public import HardSphereFluctuations.Defs.ExpansionInputs
public import Mathlib.MeasureTheory.Measure.Haar.Disintegration
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

/-!
# Exceptional starts of the slab evolution

The rule of a slab is fair. For almost every start the truncated evolution is a sphere motion without two contacts at
the same time and without a contact at the end of the slab.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.SlabHistoryAux

open scoped BigOperators ENNReal Topology
open MeasureTheory Set Filter TrajectoryAux

/-! ### The rule of a slab -/

theorem slabRule_isFair (ε τ : ℝ) (Λ Γ : ℕ) : IsFairRule (slabRule ε τ Λ Γ) := by
  refine ⟨fun N Z t i j h => ?_, fun N Z Z' t _ hpast i j h => ?_⟩
  · unfold slabRule at h ⊢
    rwa [mergedCluster_comm ε τ Z t j i]
  · have hs := slabCollisions_congr ε τ hpast
    have hm : mergedCluster ε τ Z t i j = mergedCluster ε τ Z' t i j := by
      simp only [mergedCluster, hs]
    unfold slabRule at h ⊢
    rwa [← hs, ← hm]

/-! ### Two particles at distance `ε` -/

theorem norm3_eq_norm (v : Vec3) : norm3 v = ‖WithLp.toLp 2 v‖ := by
  rw [EuclideanSpace.norm_eq, norm3, normSq3, dot3]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by rw [Real.norm_eq_abs, sq_abs, sq]

theorem ae_norm3_ne (ε : ℝ) : ∀ᵐ v : Vec3, norm3 v ≠ ε := by
  have hsphere : ∀ᵐ y : EuclideanSpace ℝ (Fin 3), ‖y‖ ≠ ε := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1
      (Measure.addHaar_sphere (volume : Measure (EuclideanSpace ℝ (Fin 3))) 0 ε)] with y hy h
    exact hy (mem_sphere_zero_iff_norm.2 h)
  filter_upwards [(PiLp.volume_preserving_toLp (Fin 3)).quasiMeasurePreserving.ae hsphere] with v hv
  rwa [norm3_eq_norm]

/-- The difference of the positions of two particles. -/
def positionDiff {N : ℕ} (i j : Fin N) : (Fin N → Phase) →ₗ[ℝ] Vec3 :=
  LinearMap.fst ℝ Vec3 Vec3 ∘ₗ LinearMap.proj i - LinearMap.fst ℝ Vec3 Vec3 ∘ₗ LinearMap.proj j

theorem positionDiff_apply {N : ℕ} (i j : Fin N) (y : Fin N → Phase) :
    positionDiff i j y = sub3 (y i).1 (y j).1 := rfl

theorem positionDiff_surjective {N : ℕ} {i j : Fin N} (hij : i ≠ j) : Function.Surjective (positionDiff i j) := by
  intro v
  refine ⟨Pi.single i (v, 0), ?_⟩
  rw [positionDiff_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij.symm]
  funext k
  simp [sub3]

theorem ae_distance_ne {N : ℕ} (ε : ℝ) {i j : Fin N} (hij : i ≠ j) :
    ∀ᵐ y : Fin N → Phase, norm3 (sub3 (y i).1 (y j).1) ≠ ε := by
  have hmeas : MeasurableSet {v : Vec3 | norm3 v ≠ ε} := (measurableSet_eq_fun measurable_norm3 measurable_const).compl
  have hhaar : (volume : Measure (Fin N → Phase)).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure fun _ : Fin N => (volume : Measure Phase)
  exact (ae_comp_linearMap_mem_iff (positionDiff i j) (volume : Measure (Fin N → Phase)) (volume : Measure Vec3)
    (positionDiff_surjective hij) hmeas).2
    (ae_norm3_ne ε)

theorem ae_no_distance {N : ℕ} (ε : ℝ) :
    ∀ᵐ y : Fin N → Phase, ∀ i j : Fin N, i ≠ j → norm3 (sub3 (y i).1 (y j).1) ≠ ε :=
  ae_all_iff.2 fun _ => ae_all_iff.2 fun _ => ae_all_iff.2 fun hij => ae_distance_ne ε hij

/-! ### Good starts -/

/-- No two pairs of particles have a contact at the same time in `[0, τ]`. -/
def NoTies (ε τ : ℝ) {N : ℕ} (Y : ℝ → Fin N → Phase) : Prop :=
  ∀ t ∈ Icc 0 τ, ∀ i j k l, IsIncomingContact ε Y t i j → IsIncomingContact ε Y t k l →
    (k = i ∧ l = j) ∨ (k = j ∧ l = i)

theorem dynamics_isMotion {ε τ : ℝ} {rule : CollisionRule} {N : ℕ} {z : Fin N → Phase}
    (h : ∃ Z, IsSphereMotion ε τ rule z Z) : IsSphereMotion ε τ rule z (sphereDynamics ε τ rule N z) := by
  unfold sphereDynamics
  rw [dite_eq_left h]
  exact h.choose_spec

theorem contact_iff_of_eqOn {ε τ : ℝ} {N : ℕ} {Y Y' : ℝ → Fin N → Phase} (h : EqOn Y Y' (Icc 0 τ)) {t : ℝ}
    (ht : t ∈ Icc 0 τ) {i j : Fin N} : IsIncomingContact ε Y t i j ↔ IsIncomingContact ε Y' t i j := by
  by_cases h0 : 0 < t
  · exact contact_congr (preVelocity_congr h0 fun s hs => h ⟨hs.1, hs.2.le.trans ht.2⟩) (h ht)
  · exact ⟨fun hc => absurd hc.1 h0, fun hc => absurd hc.1 h0⟩

theorem noTies_of_eqOn {ε τ : ℝ} {N : ℕ} {Y Y' : ℝ → Fin N → Phase} (h : EqOn Y Y' (Icc 0 τ))
    (hY : NoTies ε τ Y') : NoTies ε τ Y := fun t ht i j k l hij hkl =>
  hY t ht i j k l ((contact_iff_of_eqOn h ht).1 hij) ((contact_iff_of_eqOn h ht).1 hkl)

/-- A start whose truncated evolution is a motion without ties and without a contact at the time `τ`. -/
structure IsGoodStart (ε τ : ℝ) (rule : CollisionRule) {N : ℕ} (z : Fin N → Phase) : Prop where
  motion : IsSphereMotion ε τ rule z (sphereDynamics ε τ rule N z)
  noTies : NoTies ε τ (sphereDynamics ε τ rule N z)
  no_end : ∀ i j, ¬ IsIncomingContact ε (sphereDynamics ε τ rule N z) τ i j

theorem ae_isGoodStart (hTR : TruncatedFlowRegular) {ε τ : ℝ} (hε : 0 < ε) (hτ : 0 < τ) (Λ Γ N : ℕ) :
    ∀ᵐ z : Fin N → Phase, IsGoodStart ε τ (slabRule ε τ Λ Γ) z := by
  obtain ⟨hex, hreg⟩ := hTR ε τ Λ Γ N hε hτ
  obtain ⟨hmeas, hac⟩ := hreg τ ⟨hτ.le, le_rfl⟩
  filter_upwards [hex, ae_of_ae_map hmeas (hac.ae_le (ae_no_distance ε))] with z hz hend
  obtain ⟨Z, hZ, hties⟩ := hz
  have hmotion := dynamics_isMotion ⟨Z, hZ⟩
  exact ⟨hmotion, noTies_of_eqOn (motion_unique hε (slabRule_isFair ε τ Λ Γ) hmotion hZ) hties,
    fun i j hc => hend i j hc.2.1 hc.2.2.1⟩

/-- A property of almost every start of `|V|` particles holds for almost every start of the labels `V`. -/
theorem ae_phaseVolume {V : Type} [Finite V] {p : (Fin (Nat.card V) → Phase) → Prop} (h : ∀ᵐ z, p z) :
    ∀ᵐ X ∂(phaseVolume V), p fun k => X ((Finite.equivFin V).symm k) := by
  let := Fintype.ofFinite V
  have hmp := volume_measurePreserving_piCongrLeft (fun _ : Fin (Nat.card V) => Phase) (Finite.equivFin V)
  have hae : ∀ᵐ X ∂(phaseVolume V), p (MeasurableEquiv.piCongrLeft (fun _ => Phase) (Finite.equivFin V) X) :=
    hmp.quasiMeasurePreserving.ae h
  filter_upwards [hae] with X hX
  convert hX using 1
  funext k
  obtain ⟨l, rfl⟩ := (Finite.equivFin V).surjective k
  rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply, Equiv.symm_apply_apply]

end HardSphereFluctuations.Proofs.Kinetic.SlabHistoryAux
