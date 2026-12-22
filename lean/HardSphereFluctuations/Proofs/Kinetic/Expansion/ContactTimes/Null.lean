-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.SlabMeasurable
public import Mathlib.MeasureTheory.Measure.Haar.Disintegration
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

/-!
# Null sets of configurations

The configurations in which two given particles have the distance `ε`, or in which a given particle has the distance `ε`
from a given point, form null sets. The restriction to a set of labels and the renaming of the labels pull null sets back
to null sets. The autonomous flow of one cluster does the same at each fixed time.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.ContactTimesAux

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

/-! ### Level sets of the Euclidean distance -/

theorem measurable_dist3 : Measurable norm3 := by
  unfold norm3 normSq3 dot3
  fun_prop

theorem norm3_eq_norm (x : Vec3) : norm3 x = ‖WithLp.toLp 2 x‖ := by
  rw [EuclideanSpace.norm_eq]
  simp [norm3, normSq3, dot3, sq]

/-- Almost every point has a distance different from `ε` from the point `c`. -/
theorem ae_point_ne {ε : ℝ} (hε : 0 < ε) (c : Vec3) : ∀ᵐ x : Vec3, norm3 (sub3 x c) ≠ ε := by
  have h : ∀ᵐ y : EuclideanSpace ℝ (Fin 3), y ∉ Metric.sphere (WithLp.toLp 2 c) ε :=
    measure_eq_zero_iff_ae_notMem.1 (Measure.addHaar_sphere_of_ne_zero _ _ hε.ne')
  filter_upwards [(PiLp.volume_preserving_toLp (Fin 3)).quasiMeasurePreserving.ae h] with x hx hn
  refine hx ?_
  rw [Metric.mem_sphere, dist_eq_norm, ← hn, norm3_eq_norm]
  rfl

/-! ### Lebesgue measure on the configurations -/

theorem phaseVolume_eq (W : Type) [Fintype W] : phaseVolume W = volume := by
  unfold phaseVolume
  congr
  exact Subsingleton.elim _ _

instance phaseVolume_haar (W : Type) [Finite W] : (phaseVolume W).IsAddHaarMeasure := by
  let := Fintype.ofFinite W
  rw [phaseVolume_eq W]
  exact Measure.instIsAddHaarMeasureForallVolumeOfMeasurableAddOfSigmaFinite

/-- The position of the particle `a`. -/
def positionMap {W : Type} (a : W) : (W → Phase) →ₗ[ℝ] Vec3 := (LinearMap.fst ℝ Vec3 Vec3).comp (LinearMap.proj a)

theorem ae_position_ne {ε : ℝ} (hε : 0 < ε) {W : Type} [Finite W] (a : W) (c : Vec3) :
    ∀ᵐ Y ∂(phaseVolume W), norm3 (sub3 (Y a).1 c) ≠ ε := by
  classical
  let := Fintype.ofFinite W
  have hm : Measurable fun x : Vec3 => norm3 (sub3 x c) := measurable_dist3.comp (by unfold sub3; fun_prop)
  have hsurj : Function.Surjective (positionMap a) := fun x => ⟨fun _ => (x, 0), rfl⟩
  exact (ae_comp_linearMap_mem_iff (positionMap a) (phaseVolume W) (volume : Measure Vec3) hsurj
    (s := {x | norm3 (sub3 x c) ≠ ε}) (measurableSet_eq_fun hm measurable_const).compl).2 (ae_point_ne hε c)

theorem ae_distance_ne {ε : ℝ} (hε : 0 < ε) {W : Type} [Finite W] {a b : W} (hab : a ≠ b) :
    ∀ᵐ Y ∂(phaseVolume W), norm3 (sub3 (Y a).1 (Y b).1) ≠ ε := by
  classical
  let := Fintype.ofFinite W
  have hsurj : Function.Surjective (positionMap a - positionMap b) := fun x =>
    ⟨Pi.single a (x, 0), by simp [positionMap, Pi.single_eq_of_ne hab.symm]⟩
  have h0 : ∀ᵐ x : Vec3, norm3 x ≠ ε := by
    filter_upwards [ae_point_ne hε 0] with x hx
    have h0 : sub3 x 0 = x := funext fun k => sub_zero (x k)
    rwa [h0] at hx
  exact (ae_comp_linearMap_mem_iff (positionMap a - positionMap b) (phaseVolume W) (volume : Measure Vec3) hsurj
    (s := {x | norm3 x ≠ ε}) (measurableSet_eq_fun measurable_dist3 measurable_const).compl).2 h0

/-! ### Renaming and restriction of the labels -/

/-- The labels of `W` replaced by numbers. -/
theorem quasiMeasurePreserving_rename (W : Type) [Finite W] :
    QuasiMeasurePreserving (fun (X : W → Phase) (k : Fin (Nat.card W)) => X ((Finite.equivFin W).symm k))
      (phaseVolume W) volume := by
  let := Fintype.ofFinite W
  rw [phaseVolume_eq W]
  have h := (volume_measurePreserving_piCongrLeft (fun _ : W => Phase) (Finite.equivFin W).symm).symm
  exact h.quasiMeasurePreserving

theorem quasiMeasurePreserving_number (W : Type) [Finite W] :
    QuasiMeasurePreserving (fun (Y : Fin (Nat.card W) → Phase) (l : W) => Y (Finite.equivFin W l))
      volume (phaseVolume W) := by
  let := Fintype.ofFinite W
  rw [phaseVolume_eq W]
  have h := (volume_measurePreserving_piCongrLeft (fun _ : Fin (Nat.card W) => Phase) (Finite.equivFin W)).symm
  exact h.quasiMeasurePreserving

variable {V : Type} [Finite V]

theorem quasiMeasurePreserving_class (𝒞 : Setoid V) (q : Quotient 𝒞) :
    QuasiMeasurePreserving (fun (X : V → Phase) (k : ClassOf 𝒞 q) => X k) (phaseVolume V)
      (phaseVolume (ClassOf 𝒞 q)) := by
  classical
  let := Fintype.ofFinite V
  rw [phaseVolume_eq V, phaseVolume_eq (ClassOf 𝒞 q)]
  exact MeasureTheory.Measure.quasiMeasurePreserving_fst.comp (volume_preserving_piEquivPiSubtypeProd (fun _ : V => Phase)
    fun l => Quotient.mk 𝒞 l = q).quasiMeasurePreserving

/-! ### The autonomous flow of one cluster at a fixed time -/

variable {W : Type} [Finite W] {Q : Slab}

theorem flow_regular (hTR : TruncatedFlowRegular) (hε : 0 < Q.ε) (hτ : 0 < Q.τ) {t : ℝ} (ht : t ∈ Icc 0 Q.τ) :
    AEMeasurable (fun X : W → Phase => Q.flow X t) (phaseVolume W) ∧
      (phaseVolume W).map (fun X : W → Phase => Q.flow X t) ≪ phaseVolume W := by
  obtain ⟨hm, hac⟩ := (hTR Q.ε Q.τ Q.Λ Q.Γ (Nat.card W) hε hτ).2 t ht
  have hr := quasiMeasurePreserving_rename W
  have hn := quasiMeasurePreserving_number W
  have h1 : AEMeasurable (fun X : W → Phase => sphereDynamics Q.ε Q.τ (slabRule Q.ε Q.τ Q.Λ Q.Γ) (Nat.card W)
      (fun k => X ((Finite.equivFin W).symm k)) t) (phaseVolume W) := hm.comp_quasiMeasurePreserving hr
  have h2 : AEMeasurable (fun X : W → Phase => Q.flow X t) (phaseVolume W) := hn.measurable.comp_aemeasurable h1
  refine ⟨h2, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
  have h3 := hac (hn.preimage_null h0)
  rw [Measure.map_apply_of_aemeasurable hm (hn.measurable hs)] at h3
  rw [Measure.map_apply_of_aemeasurable h2 hs]
  exact hr.preimage_null h3

theorem ae_flow_point_ne (hTR : TruncatedFlowRegular) (hε : 0 < Q.ε) (hτ : 0 < Q.τ) {t : ℝ} (ht : t ∈ Icc 0 Q.τ)
    (a : W) (c : Vec3) : ∀ᵐ X ∂(phaseVolume W), norm3 (sub3 (Q.flow X t a).1 c) ≠ Q.ε :=
  ae_of_ae_map (flow_regular hTR hε hτ ht).1 ((flow_regular hTR hε hτ ht).2.ae_le (ae_position_ne hε a c))

theorem ae_flow_distance_ne (hTR : TruncatedFlowRegular) (hε : 0 < Q.ε) (hτ : 0 < Q.τ) {t : ℝ} (ht : t ∈ Icc 0 Q.τ)
    {a b : W} (hab : a ≠ b) : ∀ᵐ X ∂(phaseVolume W), norm3 (sub3 (Q.flow X t a).1 (Q.flow X t b).1) ≠ Q.ε :=
  ae_of_ae_map (flow_regular hTR hε hτ ht).1 ((flow_regular hTR hε hτ ht).2.ae_le (ae_distance_ne hε hab))

end HardSphereFluctuations.Proofs.Kinetic.ContactTimesAux
