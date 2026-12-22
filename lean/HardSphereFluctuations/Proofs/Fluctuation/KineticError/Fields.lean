-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Fluctuation.Setting
import HardSphereFluctuations.Proofs.Background.FluidFields

@[expose] public section

/-!
# Measurability of the terms of the expansion

A curve in `H^n(ℝ³)` gives a function that is continuous in time and space together with its gradient. So the
leading term and the microscopic corrector are measurable on `[0, t] × ℝ³ × ℝ³`.
-/

namespace HardSphereFluctuations.Proofs.Fluctuation.KineticErrorAux

open scoped BigOperators ENNReal
open MeasureTheory Set
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Spaces
open HardSphereFluctuations.Proofs.Background

lemma continuous_field {t : ℝ} {f : ℝ → Vec3 → ℝ} (hf : IsSobolevCurve t f) :
    Continuous fun q : Icc (0 : ℝ) t × Vec3 => f q.1 q.2 := by
  obtain ⟨U, hU, he⟩ := hf 2
  have h1 : Continuous fun s : Icc (0 : ℝ) t => U s :=
    continuousOn_iff_continuous_domRestrict.mp hU.continuousOn
  have h2 : Continuous fun q : Icc (0 : ℝ) t × Vec3 => (U q.1).eval q.2 :=
    (continuous_eval (s := 2) le_rfl).comp
      (f := fun q : Icc (0 : ℝ) t × Vec3 => (U q.1, q.2)) ((h1.comp continuous_fst).prodMk continuous_snd)
  exact h2.congr fun q => he q.1 q.1.2 q.2

lemma continuous_field_grad {t : ℝ} {f : ℝ → Vec3 → ℝ} (hf : IsSobolevCurve t f) (j : Fin 3) :
    Continuous fun q : Icc (0 : ℝ) t × Vec3 => gradScalar3D (f q.1) q.2 j := by
  obtain ⟨_, dx, _, hdx, _⟩ := exists_derivCLM (n := 2) le_rfl
  obtain ⟨U, hU, he⟩ := hf 3
  have h1 : Continuous fun s : Icc (0 : ℝ) t => U s :=
    continuousOn_iff_continuous_domRestrict.mp hU.continuousOn
  have h2 : Continuous fun q : Icc (0 : ℝ) t × Vec3 => (dx j (U q.1)).eval q.2 :=
    (continuous_eval (s := 2) le_rfl).comp
      (f := fun q : Icc (0 : ℝ) t × Vec3 => (dx j (U q.1), q.2))
      (((dx j).continuous.comp (h1.comp continuous_fst)).prodMk continuous_snd)
  refine h2.congr fun q => ?_
  have hfun : f q.1 = (U q.1).eval := funext fun y => (he q.1 q.1.2 y).symm
  rw [hfun]
  exact (FluidFieldsAux.gradScalar3D_eq (c := fun i => (dx i (U q.1)).eval q.2) (hdx (U q.1) q.2) j).symm

/-- The fields of a curve are bounded on `[0, T] × ℝ³`. -/
lemma exists_field_bound {T : ℝ} {f : ℝ → Vec3 → ℝ} (hf : IsSobolevCurve T f) :
    ∃ K : ℝ, ∀ t ∈ Icc 0 T, ∀ x : Vec3, |f t x| ≤ K := by
  obtain ⟨C, E, hC, hE, hb⟩ := exists_evalCLM (s := 2) le_rfl
  obtain ⟨U, hU, he⟩ := hf 2
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hU.continuousOn
  refine ⟨C * K, fun t ht x => ?_⟩
  rw [← he t ht x, ← hE, ← Real.norm_eq_abs]
  exact ((E x).le_opNorm (U t)).trans (mul_le_mul (hb x) (hK t ht) (norm_nonneg _) hC)

/-- One bound for the velocity and the temperature of a strong solution. -/
lemma exists_fluid_bound {ν D T : ℝ} {u : ℝ → Vec3 → Vec3} {θ p : ℝ → Vec3 → ℝ}
    (hfluid : IsStrongFluidSolution ν D T u θ p) :
    ∃ U : ℝ, ∀ t ∈ Icc 0 T, ∀ x : Vec3, (∀ i : Fin 3, |u t x i| ≤ U) ∧ |θ t x| ≤ U := by
  choose K hK using fun i => exists_field_bound (hfluid.sobolev_velocity i)
  obtain ⟨L, hL⟩ := exists_field_bound hfluid.sobolev_temperature
  refine ⟨∑ i : Fin 3, |K i| + |L|, fun t ht x => ⟨fun i => ?_, ?_⟩⟩
  · have h1 : |K i| ≤ ∑ j : Fin 3, |K j| :=
      Finset.single_le_sum (f := fun j => |K j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    linarith [hK i t ht x, le_abs_self (K i), abs_nonneg L]
  · have h1 : 0 ≤ ∑ j : Fin 3, |K j| := Finset.sum_nonneg fun j _ => abs_nonneg _
    linarith [hL t ht x, le_abs_self L]

section

variable {t : ℝ} {z : BackwardPair}

lemma continuous_energyMode : Continuous energyMode := by
  have h : energyMode = fun v : Vec3 => ((∑ i : Fin 3, v i * v i) - 5) / 2 := rfl
  rw [h]
  fun_prop

lemma isMeasurableOn_leadingTerm (hw : ∀ i : Fin 3, IsSobolevCurve t fun s x => z.w s x i)
    (hφ : IsSobolevCurve t z.φ) : IsMeasurableOn t (leadingTerm z) := by
  have hc : Continuous fun q : Icc (0 : ℝ) t × Vec3 × Vec3 => ((q.1, q.2.1) : Icc (0 : ℝ) t × Vec3) := by
    fun_prop
  have hv : ∀ i : Fin 3, Continuous fun q : Icc (0 : ℝ) t × Vec3 × Vec3 => q.2.2 i := fun i => by fun_prop
  have h1 : Continuous fun q : Icc (0 : ℝ) t × Vec3 × Vec3 =>
      ∑ i : Fin 3, q.2.2 i * z.w q.1 q.2.1 i :=
    continuous_finsetSum _ fun i _ => (hv i).mul ((continuous_field (hw i)).comp hc)
  have h2 : Continuous fun q : Icc (0 : ℝ) t × Vec3 × Vec3 =>
      energyMode q.2.2 * z.φ q.1 q.2.1 / thermalHeatCapacity :=
    ((continuous_energyMode.comp (continuous_snd.comp continuous_snd)).mul
      ((continuous_field hφ).comp hc)).div_const _
  exact (h1.add h2).measurable

lemma isMeasurableOn_microTerm {χA : Fin 3 → Fin 3 → Vec3 → ℝ} {χJ : Fin 3 → Vec3 → ℝ}
    (hA : ∀ i j, Continuous (χA i j)) (hJ : ∀ i, Continuous (χJ i))
    (hw : ∀ i : Fin 3, IsSobolevCurve t fun s x => z.w s x i) (hφ : IsSobolevCurve t z.φ) :
    IsMeasurableOn t (microTerm χA χJ z) := by
  have hc : Continuous fun q : Icc (0 : ℝ) t × Vec3 × Vec3 => ((q.1, q.2.1) : Icc (0 : ℝ) t × Vec3) := by
    fun_prop
  have hv : Continuous fun q : Icc (0 : ℝ) t × Vec3 × Vec3 => q.2.2 := by fun_prop
  have h0 : Measurable fun q : Icc (0 : ℝ) t × Vec3 × Vec3 => (Real.sqrt (unitMaxwellian q.2.2))⁻¹ :=
    ((continuous_halfMaxwellian.comp hv).measurable).inv
  have h1 : Continuous fun q : Icc (0 : ℝ) t × Vec3 × Vec3 =>
      ∑ i : Fin 3, ∑ j : Fin 3, gradScalar3D (fun y => z.w q.1 y i) q.2.1 j * χA i j q.2.2 :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((continuous_field_grad (hw i) j).comp hc).mul ((hA i j).comp hv)
  have h2 : Continuous fun q : Icc (0 : ℝ) t × Vec3 × Vec3 =>
      ∑ i : Fin 3, gradScalar3D (z.φ q.1) q.2.1 i / thermalHeatCapacity * χJ i q.2.2 :=
    continuous_finsetSum _ fun i _ =>
      (((continuous_field_grad hφ i).comp hc).div_const _).mul ((hJ i).comp hv)
  exact h0.mul (h1.add h2).measurable

end

end HardSphereFluctuations.Proofs.Fluctuation.KineticErrorAux
