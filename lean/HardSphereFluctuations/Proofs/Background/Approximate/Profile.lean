-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Background.Approximate.Calculus
public import HardSphereFluctuations.Proofs.Background.Approximate.Moments
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The velocity profile of the second order term

`√M b`, its time derivative and its space derivatives have one common shape: a quadratic form in the modes
`v₁, v₂, v₃, e`, a linear part, a constant part, all times `√M`, minus the correctors. This file has the
regularity and the moments of that shape.
-/

namespace HardSphereFluctuations.Proofs.Background.ApproximateAux

open scoped BigOperators
open MeasureTheory Set Filter

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {A : SpaceAlgebra H} {ν D T : ℝ}
  {χA : Fin 3 → Fin 3 → Vec3 → ℝ} {χJ : Fin 3 → Vec3 → ℝ}

/-- `√M (∑ ψ_α ψ_β Q_αβ + v · d + r) - χA : X - χJ · Y`. -/
noncomputable def prof (χA : Fin 3 → Fin 3 → Vec3 → ℝ) (χJ : Fin 3 → Vec3 → ℝ)
    (Q : Option (Fin 3) → Option (Fin 3) → H) (d : Fin 3 → H) (r : H) (X : Fin 3 → Fin 3 → H)
    (Y : Fin 3 → H) (v : Vec3) : H :=
  ∑ α, ∑ β, (Real.sqrt (unitMaxwellian v) * (mode α v * mode β v)) • Q α β +
      ∑ i, (Real.sqrt (unitMaxwellian v) * v i) • d i + Real.sqrt (unitMaxwellian v) • r -
    ∑ i, ∑ j, χA i j v • X i j - ∑ i, χJ i v • Y i

/-! ### Regularity -/

lemma prof_c1 {Q Qt : Option (Fin 3) → Option (Fin 3) → ℝ → H}
    {Qx : Option (Fin 3) → Option (Fin 3) → ℝ → Fin 3 → H} {d dt : Fin 3 → ℝ → H}
    {dx : Fin 3 → ℝ → Fin 3 → H} {r rt : ℝ → H} {rx : ℝ → Fin 3 → H} {X Xt : Fin 3 → Fin 3 → ℝ → H}
    {Xx : Fin 3 → Fin 3 → ℝ → Fin 3 → H} {Y Yt : Fin 3 → ℝ → H} {Yx : Fin 3 → ℝ → Fin 3 → H}
    (hQ : ∀ α β, IsSpaceTimeC1 A T (Q α β) (Qt α β) (Qx α β))
    (hd : ∀ i, IsSpaceTimeC1 A T (d i) (dt i) (dx i)) (hr : IsSpaceTimeC1 A T r rt rx)
    (hX : ∀ i j, IsSpaceTimeC1 A T (X i j) (Xt i j) (Xx i j))
    (hY : ∀ i, IsSpaceTimeC1 A T (Y i) (Yt i) (Yx i)) (v : Vec3) :
    IsSpaceTimeC1 A T
      (fun t => prof χA χJ (fun α β => Q α β t) (fun i => d i t) (r t) (fun i j => X i j t) (fun i => Y i t) v)
      (fun t => prof χA χJ (fun α β => Qt α β t) (fun i => dt i t) (rt t) (fun i j => Xt i j t)
        (fun i => Yt i t) v)
      (fun t k => prof χA χJ (fun α β => Qx α β t k) (fun i => dx i t k) (rx t k) (fun i j => Xx i j t k)
        (fun i => Yx i t k) v) :=
  c1_sub (c1_sub (((c1_sum _ fun α => c1_sum _ fun β => (hQ α β).const_smul _).add
    (c1_sum _ fun i => (hd i).const_smul _)).add (hr.const_smul _))
    (c1_sum _ fun i => c1_sum _ fun j => (hX i j).const_smul _)) (c1_sum _ fun i => (hY i).const_smul _)

lemma prof_path (hχ : IsFluxCorrector ν D χA χJ) {p : Vec3 → ℝ} (hp : PolyGrowth p)
    {Q : Option (Fin 3) → Option (Fin 3) → ℝ → H} {d : Fin 3 → ℝ → H} {r : ℝ → H}
    {X : Fin 3 → Fin 3 → ℝ → H} {Y : Fin 3 → ℝ → H}
    (hQ : ∀ α β, ContinuousOn (Q α β) (Icc 0 T)) (hd : ∀ i, ContinuousOn (d i) (Icc 0 T))
    (hr : ContinuousOn r (Icc 0 T)) (hX : ∀ i j, ContinuousOn (X i j) (Icc 0 T))
    (hY : ∀ i, ContinuousOn (Y i) (Icc 0 T)) :
    PathY T (fun t v => p v • prof χA χJ (fun α β => Q α β t) (fun i => d i t) (r t) (fun i j => X i j t)
      (fun i => Y i t) v) := by
  have hs : ∀ {q : Vec3 → ℝ}, PolyGrowth q → RapidDecay (fun v => p v * (Real.sqrt (unitMaxwellian v) * q v)) :=
    fun {q} hq => by
      have h := (rapidDecay_sqrtM.mul_poly hq).mul_poly hp
      simpa only [mul_comm (q _)] using h
  have h1 : RapidDecay (fun v => p v * Real.sqrt (unitMaxwellian v)) := rapidDecay_sqrtM.mul_poly hp
  have hP := ((((path_sum Finset.univ fun α => path_sum Finset.univ fun β =>
    path_smul (hs (polyGrowth_mode_mul α β)) (hQ α β)).add
    (path_sum Finset.univ fun i => path_smul (hs (polyGrowth_coord i)) (hd i))).add (path_smul h1 hr)).sub
    (path_sum Finset.univ fun i => path_sum Finset.univ fun j =>
      path_smul ((rapidDecay_A hχ i j).mul_poly hp) (hX i j))).sub
    (path_sum Finset.univ fun i => path_smul ((rapidDecay_J hχ i).mul_poly hp) (hY i))
  refine hP.congr fun t _ v => ?_
  simp only [prof, smul_add, smul_sub, Finset.smul_sum, smul_smul]

/-! ### Integrals of finite sums -/

/-- `f` is integrable with the integral `m`. -/
def HasInt (f : Vec3 → H) (m : H) : Prop := Integrable f ∧ ∫ v : Vec3, f v = m

lemma HasInt.add {f g : Vec3 → H} {m n : H} (hf : HasInt f m) (hg : HasInt g n) :
    HasInt (fun v => f v + g v) (m + n) :=
  ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1, hf.2, hg.2]⟩

lemma HasInt.sub {f g : Vec3 → H} {m n : H} (hf : HasInt f m) (hg : HasInt g n) :
    HasInt (fun v => f v - g v) (m - n) :=
  ⟨hf.1.sub hg.1, by rw [integral_sub hf.1 hg.1, hf.2, hg.2]⟩

lemma HasInt.const_smul (c : ℝ) {f : Vec3 → H} {m : H} (hf : HasInt f m) :
    HasInt (fun v => c • f v) (c • m) :=
  ⟨hf.1.smul c, by rw [integral_smul, hf.2]⟩

lemma hasInt_sum {ι : Type} (s : Finset ι) {f : ι → Vec3 → H} {m : ι → H} (h : ∀ i, HasInt (f i) (m i)) :
    HasInt (fun v => ∑ i ∈ s, f i v) (∑ i ∈ s, m i) :=
  ⟨integrable_finsetSum _ fun i _ => (h i).1, by
    rw [integral_finsetSum _ fun i _ => (h i).1]; exact Finset.sum_congr rfl fun i _ => (h i).2⟩

lemma hasInt_smul [CompleteSpace H] {φ : Vec3 → ℝ} (hφ : RapidDecay φ) {m : ℝ} (h : ∫ v : Vec3, φ v = m)
    (x : H) : HasInt (fun v => φ v • x) (m • x) :=
  ⟨hφ.integrable.smul_const x, by rw [integral_smul_const, h]⟩

lemma HasInt.congr {f g : Vec3 → H} {m n : H} (hf : HasInt f m) (h : ∀ v, g v = f v) (hm : n = m) :
    HasInt g n := by
  obtain rfl : g = f := funext h
  exact hm ▸ hf

/-! ### Moments of the profile -/

lemma sqrtM_test (v : Vec3) (x y : ℝ) : Real.sqrt (unitMaxwellian v) * x * (Real.sqrt (unitMaxwellian v) * y) =
    unitMaxwellian v * (x * y) := by
  linear_combination (x * y) * sqrtM_mul_self v

/-- The moment of a profile against `√M g` from the scalar moments. -/
lemma prof_test [CompleteSpace H] (hχ : IsFluxCorrector ν D χA χJ) {g : Vec3 → ℝ} (hg : PolyGrowth g)
    {q : Option (Fin 3) → Option (Fin 3) → ℝ} {l : Fin 3 → ℝ} {z : ℝ} {a : Fin 3 → Fin 3 → ℝ} {h : Fin 3 → ℝ}
    (hq : ∀ α β, ∫ v : Vec3, unitMaxwellian v * (g v * (mode α v * mode β v)) = q α β)
    (hl : ∀ i, ∫ v : Vec3, unitMaxwellian v * (g v * v i) = l i)
    (hz : ∫ v : Vec3, unitMaxwellian v * g v = z)
    (ha : ∀ i j, ∫ v : Vec3, Real.sqrt (unitMaxwellian v) * g v * χA i j v = a i j)
    (hh : ∀ i, ∫ v : Vec3, Real.sqrt (unitMaxwellian v) * g v * χJ i v = h i)
    (Q : Option (Fin 3) → Option (Fin 3) → H) (d : Fin 3 → H) (r : H) (X : Fin 3 → Fin 3 → H)
    (Y : Fin 3 → H) :
    HasInt (fun v => (Real.sqrt (unitMaxwellian v) * g v) • prof χA χJ Q d r X Y v)
      (∑ α, ∑ β, q α β • Q α β + ∑ i, l i • d i + z • r - ∑ i, ∑ j, a i j • X i j - ∑ i, h i • Y i) := by
  have hP := ((((hasInt_sum Finset.univ fun α => hasInt_sum Finset.univ fun β =>
      hasInt_smul (rapidDecay_maxwellian_mul (hg.mul (polyGrowth_mode_mul α β))) (hq α β) (Q α β)).add
    (hasInt_sum Finset.univ fun i =>
      hasInt_smul (rapidDecay_maxwellian_mul (hg.mul (polyGrowth_coord i))) (hl i) (d i))).add
    (hasInt_smul (rapidDecay_maxwellian_mul hg) hz r)).sub
    (hasInt_sum Finset.univ fun i => hasInt_sum Finset.univ fun j =>
      hasInt_smul (rapidDecay_test hg (rapidDecay_A hχ i j)) (ha i j) (X i j))).sub
    (hasInt_sum Finset.univ fun i => hasInt_smul (rapidDecay_test hg (rapidDecay_J hχ i)) (hh i) (Y i))
  refine hP.congr (fun v => ?_) rfl
  have e1 : Real.sqrt (unitMaxwellian v) * g v * Real.sqrt (unitMaxwellian v) = unitMaxwellian v * g v := by
    linear_combination g v * sqrtM_mul_self v
  simp only [prof, smul_add, smul_sub, Finset.smul_sum, smul_smul, sqrtM_test, e1]

section

variable [CompleteSpace H] (hχ : IsFluxCorrector ν D χA χJ) (Q : Option (Fin 3) → Option (Fin 3) → H)
  (d : Fin 3 → H) (r : H) (X : Fin 3 → Fin 3 → H) (Y : Fin 3 → H)

include hχ

/-- `⟨v_k b⟩ = d_k`. -/
lemma prof_mass (k : Fin 3) :
    HasInt (fun v => (Real.sqrt (unitMaxwellian v) * v k) • prof χA χJ Q d r X Y v) (d k) := by
  refine (prof_test hχ (polyGrowth_coord k) (mom_mode_one k) (fun i => mom_vv k i)
    (mom_odd fun v => rfl) (corrA_one hχ k) (corrJ_one hχ k) Q d r X Y).congr (fun _ => rfl) ?_
  simp [kroneckerDelta, ite_smul]

/-- `⟨v_j v_k b⟩`. -/
lemma prof_stress (j k : Fin 3) :
    HasInt (fun v => (Real.sqrt (unitMaxwellian v) * (v j * v k)) • prof χA χJ Q d r X Y v)
      (∑ α, ∑ β, momTwo j k α β • Q α β + kroneckerDelta j k • r -
        ∑ a, ∑ b, (ν * isotropicRank4 j k a b) • X a b) := by
  refine (prof_test hχ (polyGrowth_vv j k) (mom_mode_two j k)
    (fun i => mom_odd fun v => by simp only [Pi.neg_apply]; ring) (mom_vv j k) (corrA_two hχ j k)
    (corrJ_two hχ j k) Q d r X Y).congr (fun _ => rfl) ?_
  simp

/-- `⟨e v_k b⟩`. -/
lemma prof_heat (k : Fin 3) :
    HasInt (fun v => (Real.sqrt (unitMaxwellian v) * (energyMode v * v k)) • prof χA χJ Q d r X Y v)
      (∑ α, ∑ β, momHeat k α β • Q α β - (thermalHeatCapacity * D) • Y k) := by
  refine (prof_test hχ (polyGrowth_energyMode.mul (polyGrowth_coord k)) (mom_mode_heat k)
    (fun i => (integral_congr_ae (ae_of_all _ fun v => by ring)).trans (mom_vv_energy k i))
    (mom_odd fun v => by rw [energyMode_neg, Pi.neg_apply]; ring) (corrA_heat hχ k)
    (corrJ_heat hχ k) Q d r X Y).congr (fun _ => rfl) ?_
  simp [kroneckerDelta, ite_smul]

end

end HardSphereFluctuations.Proofs.Background.ApproximateAux
