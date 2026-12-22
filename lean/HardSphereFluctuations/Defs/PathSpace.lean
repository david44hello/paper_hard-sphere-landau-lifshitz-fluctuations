-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Order.Cadlag

@[expose] public section

/-!
# The path space `D([0, T], E)` with the Skorokhod `J₁` topology

`CadlagPath T E` is the set of right-continuous functions on `[0, T]` with left limits. The distance is
`d(x, y) = inf_σ max (sup_t |σ(t) - t|, sup_t ‖x(t) - y(σ(t))‖)`, where `σ` runs over the increasing
bijections of `[0, T]`. It generates the `J₁` topology (Billingsley, Convergence of Probability Measures,
Section 12). Convergence in law in `D([0, T], E)` is weak convergence of measures on the Borel sets of this
topology.
-/

namespace HardSphereFluctuations

open Set Topology
open scoped ENNReal

/-- The space `D([0, T], E)` of càdlàg paths. -/
def CadlagPath (T : ℝ) (E : Type*) [TopologicalSpace E] : Type _ :=
  {x : Icc (0 : ℝ) T → E // IsCadlag x}

namespace CadlagPath

variable {T : ℝ} {E : Type*}

section Basic

variable [TopologicalSpace E]

instance : CoeFun (CadlagPath T E) fun _ => Icc (0 : ℝ) T → E := ⟨Subtype.val⟩

/-- A continuous path as an element of `D([0, T], E)`. -/
def ofContinuous (x : C(Icc (0 : ℝ) T, E)) : CadlagPath T E := ⟨x, x.continuous.isCadlag⟩

open Classical in
/-- A function on `[0, T]` as an element of `D([0, T], E)`. If the function is not càdlàg, the value is the
zero path. -/
noncomputable def ofFun [Zero E] (x : Icc (0 : ℝ) T → E) : CadlagPath T E :=
  if h : IsCadlag x then ⟨x, h⟩ else ⟨fun _ => 0, IsCadlag.const⟩

lemma ofFun_apply [Zero E] {x : Icc (0 : ℝ) T → E} (h : IsCadlag x) (t : Icc (0 : ℝ) T) :
    ofFun x t = x t := by
  simp [ofFun, h]

end Basic

variable [PseudoEMetricSpace E]

/-- The size of a time change `σ` between two paths. -/
noncomputable def timeChangeCost (x y : CadlagPath T E) (σ : Icc (0 : ℝ) T ≃o Icc (0 : ℝ) T) : ℝ≥0∞ :=
  max (⨆ t, edist (σ t) t) (⨆ t, edist (x t) (y (σ t)))

lemma timeChangeCost_symm (x y : CadlagPath T E) (σ : Icc (0 : ℝ) T ≃o Icc (0 : ℝ) T) :
    timeChangeCost y x σ.symm = timeChangeCost x y σ := by
  unfold timeChangeCost
  congr 1
  · refine (Equiv.iSup_congr σ.toEquiv fun t => ?_).symm
    simp [edist_comm]
  · refine (Equiv.iSup_congr σ.toEquiv fun t => ?_).symm
    simp [edist_comm]

lemma timeChangeCost_trans (x y z : CadlagPath T E) (σ ρ : Icc (0 : ℝ) T ≃o Icc (0 : ℝ) T) :
    timeChangeCost x z (σ.trans ρ) ≤ timeChangeCost x y σ + timeChangeCost y z ρ := by
  unfold timeChangeCost
  refine max_le (iSup_le fun t => ?_) (iSup_le fun t => ?_)
  · rw [add_comm]
    refine (edist_triangle _ (σ t) _).trans (add_le_add ?_ ?_)
    · exact le_trans (le_iSup (fun t => edist (ρ t) t) (σ t)) (le_max_left _ _)
    · exact le_trans (le_iSup (fun t => edist (σ t) t) t) (le_max_left _ _)
  · refine (edist_triangle _ (y (σ t)) _).trans (add_le_add ?_ ?_)
    · exact le_trans (le_iSup (fun t => edist (x t) (y (σ t))) t) (le_max_right _ _)
    · exact le_trans (le_iSup (fun t => edist (y t) (z (ρ t))) (σ t)) (le_max_right _ _)

/-- The Skorokhod distance `d(x, y) = inf_σ max (sup_t |σ(t) - t|, sup_t ‖x(t) - y(σ(t))‖)`. -/
noncomputable instance : PseudoEMetricSpace (CadlagPath T E) where
  edist x y := ⨅ σ : Icc (0 : ℝ) T ≃o Icc (0 : ℝ) T, timeChangeCost x y σ
  edist_self x := le_antisymm (iInf_le_of_le (OrderIso.refl _) (by simp [timeChangeCost])) bot_le
  edist_comm x y := by
    refine le_antisymm (le_iInf fun σ => ?_) (le_iInf fun σ => ?_)
    · exact iInf_le_of_le σ.symm (timeChangeCost_symm y x σ).le
    · exact iInf_le_of_le σ.symm (timeChangeCost_symm x y σ).le
  edist_triangle x y z := by
    refine ENNReal.le_iInf_add_iInf fun σ ρ => ?_
    exact iInf_le_of_le (σ.trans ρ) (timeChangeCost_trans x y z σ ρ)

/-- The Borel sets of the `J₁` topology. -/
noncomputable instance : MeasurableSpace (CadlagPath T E) := borel _

instance : BorelSpace (CadlagPath T E) := ⟨rfl⟩

/-- The Skorokhod distance is at most the uniform distance. -/
lemma edist_le_iSup (x y : CadlagPath T E) : edist x y ≤ ⨆ t, edist (x t) (y t) :=
  iInf_le_of_le (OrderIso.refl _) (by simp [timeChangeCost])

end CadlagPath

end HardSphereFluctuations
