-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Background.Approximate.Profile
public import HardSphereFluctuations.Proofs.Background.FluxCorrectors
import HardSphereFluctuations.Lemma62.H2_LinBoltz
import HardSphereFluctuations.Lemma62.H3_Collision
import HardSphereFluctuations.Proofs.CarlemanAndSpeed
import HardSphereFluctuations.Proofs.OperatorAndBackground
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The linear and the bilinear collision operator on the profiles

`𝓛 = λ - 𝒦` acts on `√M p` for a polynomial `p` through the collision differences of `p`. It vanishes on the
invariants, and `𝓛(√M a²/2) = Γ(√M a, √M a)` for an amplitude `a` with values in `H`.
-/

namespace HardSphereFluctuations.Proofs.Background.ApproximateAux

open scoped BigOperators
open MeasureTheory Set Filter

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {A : SpaceAlgebra H} {ν D : ℝ}
  {χA : Fin 3 → Fin 3 → Vec3 → ℝ} {χJ : Fin 3 → Vec3 → ℝ}

/-! ### `𝓛` on finite sums -/

/-- The integral `𝒦 f(v)` converges and `𝓛 f(v) = g`. -/
def HasLin (f : Vec3 → H) (g : H) (v : Vec3) : Prop :=
  Integrable (fun w : Vec3 => carlemanKernel 1 v w • f w) ∧ collisionFreq v • f v - kernelOp f v = g

lemma HasLin.add {f₁ f₂ : Vec3 → H} {g₁ g₂ : H} {v : Vec3} (h₁ : HasLin f₁ g₁ v) (h₂ : HasLin f₂ g₂ v) :
    HasLin (fun w => f₁ w + f₂ w) (g₁ + g₂) v := by
  have e : (fun w : Vec3 => carlemanKernel 1 v w • (f₁ w + f₂ w)) =
      fun w => carlemanKernel 1 v w • f₁ w + carlemanKernel 1 v w • f₂ w := funext fun w => smul_add _ _ _
  refine ⟨e ▸ h₁.1.add h₂.1, ?_⟩
  rw [← h₁.2, ← h₂.2]
  unfold kernelOp
  rw [e, integral_add h₁.1 h₂.1]
  module

lemma HasLin.sub {f₁ f₂ : Vec3 → H} {g₁ g₂ : H} {v : Vec3} (h₁ : HasLin f₁ g₁ v) (h₂ : HasLin f₂ g₂ v) :
    HasLin (fun w => f₁ w - f₂ w) (g₁ - g₂) v := by
  have e : (fun w : Vec3 => carlemanKernel 1 v w • (f₁ w - f₂ w)) =
      fun w => carlemanKernel 1 v w • f₁ w - carlemanKernel 1 v w • f₂ w := funext fun w => smul_sub _ _ _
  refine ⟨e ▸ h₁.1.sub h₂.1, ?_⟩
  rw [← h₁.2, ← h₂.2]
  unfold kernelOp
  rw [e, integral_sub h₁.1 h₂.1]
  module

lemma hasLin_zero (v : Vec3) : HasLin (fun _ => (0 : H)) 0 v :=
  ⟨by simp, by simp [kernelOp]⟩

lemma hasLin_sum {ι : Type} (s : Finset ι) {f : ι → Vec3 → H} {g : ι → H} {v : Vec3}
    (h : ∀ i, HasLin (f i) (g i) v) : HasLin (fun w => ∑ i ∈ s, f i w) (∑ i ∈ s, g i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasLin_zero v
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a).add ih

lemma integrable_kernel (v : Vec3) : Integrable (fun w : Vec3 => carlemanKernel 1 v w) := by
  obtain ⟨⟨_, _, h, _⟩, _⟩ :=
    HardSphereFluctuations.Proofs.carleman_kernel_schur_and_local_hs_proof 1 one_pos one_lt_two
  have hm : Measurable (fun w : Vec3 => carlemanKernel 1 v w) :=
    (HardSphereFluctuations.Lemma62.H2.measurable_carlemanKernel 1).comp
      (measurable_const.prodMk measurable_id)
  exact (integrable_norm_iff hm.aestronglyMeasurable).mp (h v).1

lemma integrable_kernel_mul {φ : Vec3 → ℝ} (hφ : RapidDecay φ) (v : Vec3) :
    Integrable (fun w : Vec3 => carlemanKernel 1 v w * φ w) := by
  obtain ⟨C, hC⟩ := hφ.bounded
  refine ((integrable_kernel v).norm.mul_const C).mono'
    ((integrable_kernel v).aestronglyMeasurable.mul hφ.continuous.aestronglyMeasurable)
    (Eventually.of_forall fun w => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hC w) (norm_nonneg _)

lemma hasLin_smul [CompleteSpace H] {φ : Vec3 → ℝ} (hφ : RapidDecay φ) {v : Vec3} {m : ℝ}
    (h : collisionFreq v * φ v - ∫ w : Vec3, carlemanKernel 1 v w * φ w = m) (x : H) :
    HasLin (fun w => φ w • x) (m • x) v := by
  have e : (fun w : Vec3 => carlemanKernel 1 v w • φ w • x) = fun w => (carlemanKernel 1 v w * φ w) • x :=
    funext fun w => smul_smul _ _ _
  refine ⟨e ▸ (integrable_kernel_mul hφ v).smul_const x, ?_⟩
  unfold kernelOp
  rw [e, integral_smul_const, ← h]
  module

/-! ### `𝓛` on `√M p` -/

lemma lin_poly {p : Vec3 → ℝ} (hp : PolyGrowth p) (v : Vec3) :
    Integrable (linearizedIntegrand p v) ((volume : Measure Vec3).prod sphereMeasure3) ∧
      collisionFreq v * (Real.sqrt (unitMaxwellian v) * p v) -
          ∫ w : Vec3, carlemanKernel 1 v w * (Real.sqrt (unitMaxwellian w) * p w) =
        Real.sqrt (unitMaxwellian v) * linearizedCollision p v := by
  have h1 : RapidDecay (fun v => p v * Real.sqrt (unitMaxwellian v)) := rapidDecay_sqrtM.mul_poly hp
  have h2 : RapidDecay (fun v => Real.sqrt (unitMaxwellian v) * p v) := by
    simpa only [mul_comm] using h1
  have h3 : PolyGrowth (fun v => Real.sqrt (unitMaxwellian v) * p v) := by
    obtain ⟨C, hC⟩ := h2.bounded
    exact ⟨h2.continuous, C, 0, fun v => by simpa using hC v⟩
  have hL : MemLp (fun v => Real.sqrt (unitMaxwellian v) * p v) 2 volume := by
    rw [memLp_two_iff_integrable_sq h2.continuous.aestronglyMeasurable]
    simpa only [sq] using (h2.mul_poly h3).integrable
  obtain ⟨h4, h5⟩ := linearizedCollision_eq_kernel hp.continuous.measurable hL v
  exact ⟨h4, h5.symm⟩

lemma mode_conserved (α : Option (Fin 3)) (v vStar : Vec3) (ω : UnitSphere3) :
    mode α (postCollisionV v vStar (WithLp.ofLp ω.1)) + mode α (postCollisionVStar v vStar (WithLp.ofLp ω.1)) =
      mode α v + mode α vStar := by
  cases α with
  | none =>
    have h := (HardSphereFluctuations.Proofs.elastic_collision_invariants_proof v vStar _
      (HardSphereFluctuations.Lemma62.H3.sphere_normSq ω)).2.1
    simp only [mode, energyMode]
    linear_combination h / 2
  | some i => simp only [mode, postCollisionV, postCollisionVStar]; ring

lemma linearizedCollision_eq_zero {p : Vec3 → ℝ}
    (h : ∀ (v vStar : Vec3) (ω : UnitSphere3), pairDiff p v vStar (WithLp.ofLp ω.1) = 0) (v : Vec3) :
    linearizedCollision p v = 0 := by
  unfold linearizedCollision linearizedIntegrand
  simp [h]

lemma lin_mode (α : Option (Fin 3)) (v : Vec3) :
    collisionFreq v * (Real.sqrt (unitMaxwellian v) * mode α v) -
      ∫ w : Vec3, carlemanKernel 1 v w * (Real.sqrt (unitMaxwellian w) * mode α w) = 0 := by
  rw [(lin_poly (polyGrowth_mode α) v).2, linearizedCollision_eq_zero, mul_zero]
  intro v vStar ω
  unfold pairDiff
  linear_combination mode_conserved α v vStar ω

lemma lin_one (v : Vec3) : collisionFreq v * Real.sqrt (unitMaxwellian v) -
    ∫ w : Vec3, carlemanKernel 1 v w * Real.sqrt (unitMaxwellian w) = 0 := by
  have h := (lin_poly (polyGrowth_const 1) v).2
  rw [linearizedCollision_eq_zero (fun _ _ _ => by simp [pairDiff]), mul_zero] at h
  simpa only [mul_one] using h

lemma rapidDecay_sqrtM_mul {p : Vec3 → ℝ} (hp : PolyGrowth p) :
    RapidDecay (fun v => Real.sqrt (unitMaxwellian v) * p v) := by
  simpa only [mul_comm] using rapidDecay_sqrtM.mul_poly hp

/-- `𝓛` of a profile. -/
lemma prof_lin [CompleteSpace H] (hχ : IsFluxCorrector ν D χA χJ)
    (Q : Option (Fin 3) → Option (Fin 3) → H) (d : Fin 3 → H) (r : H) (X : Fin 3 → Fin 3 → H)
    (Y : Fin 3 → H) (v : Vec3) :
    HasLin (prof χA χJ Q d r X Y)
      (∑ α, ∑ β, (Real.sqrt (unitMaxwellian v) *
          linearizedCollision (fun w => mode α w * mode β w) v) • Q α β -
        ∑ i, ∑ j, (Real.sqrt (unitMaxwellian v) * tracelessStress v i j) • X i j -
          ∑ i, (Real.sqrt (unitMaxwellian v) * heatFluxMode v i) • Y i) v := by
  have hP := ((((hasLin_sum Finset.univ fun α => hasLin_sum Finset.univ fun β =>
      hasLin_smul (rapidDecay_sqrtM_mul (polyGrowth_mode_mul α β))
        (lin_poly (polyGrowth_mode_mul α β) v).2 (Q α β)).add
    (hasLin_sum Finset.univ fun i =>
      hasLin_smul (rapidDecay_sqrtM_mul (polyGrowth_coord i)) (lin_mode (some i) v) (d i))).add
    (hasLin_smul rapidDecay_sqrtM (lin_one v) r)).sub
    (hasLin_sum Finset.univ fun i => hasLin_sum Finset.univ fun j =>
      hasLin_smul (rapidDecay_A hχ i j) (hχ.equation_A i j v) (X i j))).sub
    (hasLin_sum Finset.univ fun i => hasLin_smul (rapidDecay_J hχ i) (hχ.equation_J i v) (Y i))
  simp only [zero_smul, Finset.sum_const_zero, add_zero] at hP
  exact hP

/-! ### `Γ` on an amplitude -/

/-- The amplitude `∑ ψ_α c_α`. -/
noncomputable def ampl (c : Option (Fin 3) → H) (v : Vec3) : H := ∑ α, mode α v • c α

lemma mul_ampl (c c' : Option (Fin 3) → H) (v : Vec3) :
    A.mul (ampl c v) (ampl c' v) = ∑ α, ∑ β, (mode α v * mode β v) • A.mul (c α) (c' β) := by
  simp only [ampl, map_sum, map_smul, sum_apply, smul_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by rw [mul_comm]

lemma ampl_conserved (c : Option (Fin 3) → H) (v vStar : Vec3) (ω : UnitSphere3) :
    ampl c (postCollisionV v vStar (WithLp.ofLp ω.1)) + ampl c (postCollisionVStar v vStar (WithLp.ofLp ω.1)) =
      ampl c v + ampl c vStar := by
  simp only [ampl, ← Finset.sum_add_distrib, ← add_smul, mode_conserved]

/-- `a' a_*' - a a_* = -Δ(a²)/2` when `a' + a_*' = a + a_*`. -/
lemma mul_collision {x y x' y' : H} (h : x' + y' = x + y) :
    A.mul x' y' - A.mul x y =
      -(1 / 2 : ℝ) • (A.mul x' x' + A.mul y' y' - A.mul x x - A.mul y y) := by
  have h1 : A.mul (x' + y') (x' + y') = A.mul (x + y) (x + y) := by rw [h]
  simp only [map_add, add_apply, A.mul_comm y' x', A.mul_comm y x] at h1
  linear_combination (norm := module) (1 / 2 : ℝ) • h1

lemma sqrtM_collision (v vStar : Vec3) (ω : UnitSphere3) :
    Real.sqrt (unitMaxwellian (postCollisionV v vStar (WithLp.ofLp ω.1))) *
        Real.sqrt (unitMaxwellian (postCollisionVStar v vStar (WithLp.ofLp ω.1))) =
      Real.sqrt (unitMaxwellian v) * Real.sqrt (unitMaxwellian vStar) := by
  have hM : ∀ u : Vec3, 0 ≤ unitMaxwellian u := fun u => by unfold unitMaxwellian; positivity
  rw [← Real.sqrt_mul (hM _), ← Real.sqrt_mul (hM _)]
  congr 1
  have h := (HardSphereFluctuations.Proofs.elastic_collision_invariants_proof v vStar _
    (HardSphereFluctuations.Lemma62.H3.sphere_normSq ω)).2.1
  unfold unitMaxwellian
  rw [mul_mul_mul_comm, ← Real.exp_add, mul_mul_mul_comm, ← Real.exp_add]
  congr 2
  linear_combination -h / 2

/-- The integrand of `Γ(√M a, √M a)` in terms of the collision differences of `ψ_α ψ_β`. -/
lemma gamma_integrand (c : Option (Fin 3) → H) (v : Vec3) (p : Vec3 × UnitSphere3) :
    (collisionKernelB v p.1 (WithLp.ofLp p.2.1) * Real.sqrt (unitMaxwellian p.1)) •
      (A.mul (Real.sqrt (unitMaxwellian (postCollisionV v p.1 (WithLp.ofLp p.2.1))) •
            ampl c (postCollisionV v p.1 (WithLp.ofLp p.2.1)))
          (Real.sqrt (unitMaxwellian (postCollisionVStar v p.1 (WithLp.ofLp p.2.1))) •
            ampl c (postCollisionVStar v p.1 (WithLp.ofLp p.2.1))) +
        A.mul (Real.sqrt (unitMaxwellian (postCollisionV v p.1 (WithLp.ofLp p.2.1))) •
            ampl c (postCollisionV v p.1 (WithLp.ofLp p.2.1)))
          (Real.sqrt (unitMaxwellian (postCollisionVStar v p.1 (WithLp.ofLp p.2.1))) •
            ampl c (postCollisionVStar v p.1 (WithLp.ofLp p.2.1))) -
        A.mul (Real.sqrt (unitMaxwellian v) • ampl c v) (Real.sqrt (unitMaxwellian p.1) • ampl c p.1) -
        A.mul (Real.sqrt (unitMaxwellian v) • ampl c v) (Real.sqrt (unitMaxwellian p.1) • ampl c p.1)) =
      ∑ α, ∑ β, linearizedIntegrand (fun w => mode α w * mode β w) v p •
        (Real.sqrt (unitMaxwellian v) • A.mul (c α) (c β)) := by
  have hs : ∀ (a b : ℝ) (x y : H), A.mul (a • x) (b • y) = (a * b) • A.mul x y := fun a b x y => by
    simp only [map_smul, smul_apply, smul_smul, mul_comm]
  have h1 := mul_collision (A := A) (ampl_conserved c v p.1 p.2)
  have h2 : ∑ α, ∑ β, linearizedIntegrand (fun w => mode α w * mode β w) v p •
        (Real.sqrt (unitMaxwellian v) • A.mul (c α) (c β)) =
      (-(collisionKernelB v p.1 (WithLp.ofLp p.2.1) * unitMaxwellian p.1 * Real.sqrt (unitMaxwellian v))) •
        (A.mul (ampl c (postCollisionV v p.1 (WithLp.ofLp p.2.1)))
            (ampl c (postCollisionV v p.1 (WithLp.ofLp p.2.1))) +
          A.mul (ampl c (postCollisionVStar v p.1 (WithLp.ofLp p.2.1)))
            (ampl c (postCollisionVStar v p.1 (WithLp.ofLp p.2.1))) -
          A.mul (ampl c v) (ampl c v) - A.mul (ampl c p.1) (ampl c p.1)) := by
    simp only [mul_ampl, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    unfold linearizedIntegrand pairDiff
    module
  have h3 : collisionKernelB v p.1 (WithLp.ofLp p.2.1) * unitMaxwellian p.1 * Real.sqrt (unitMaxwellian v) =
      collisionKernelB v p.1 (WithLp.ofLp p.2.1) * (Real.sqrt (unitMaxwellian p.1) *
        Real.sqrt (unitMaxwellian p.1)) * Real.sqrt (unitMaxwellian v) := by rw [sqrtM_mul_self]
  rw [h2, hs, hs, sqrtM_collision, h3]
  linear_combination (norm := module) (2 * (collisionKernelB v p.1 (WithLp.ofLp p.2.1) *
    Real.sqrt (unitMaxwellian p.1) * (Real.sqrt (unitMaxwellian v) * Real.sqrt (unitMaxwellian p.1)))) • h1

/-- `Γ(√M a, √M a) = 𝓛(√M a²/2)`. -/
lemma gamma_ampl [CompleteSpace H] (c : Option (Fin 3) → H) (v : Vec3) :
    gammaOp A (fun w => Real.sqrt (unitMaxwellian w) • ampl c w)
        (fun w => Real.sqrt (unitMaxwellian w) • ampl c w) v =
      ∑ α, ∑ β, (Real.sqrt (unitMaxwellian v) * linearizedCollision (fun w => mode α w * mode β w) v) •
        ((1 / 2 : ℝ) • A.mul (c α) (c β)) := by
  have hi : ∀ α β, Integrable (fun p => linearizedIntegrand (fun w => mode α w * mode β w) v p •
      (Real.sqrt (unitMaxwellian v) • A.mul (c α) (c β))) ((volume : Measure Vec3).prod sphereMeasure3) :=
    fun α β => (lin_poly (polyGrowth_mode_mul α β) v).1.smul_const _
  unfold gammaOp
  simp only [gamma_integrand]
  rw [integral_finsetSum _ fun α _ => integrable_finsetSum _ fun β _ => hi α β, Finset.smul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [integral_finsetSum _ fun β _ => hi α β, Finset.smul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [integral_smul_const]
  unfold linearizedCollision
  module

end HardSphereFluctuations.Proofs.Background.ApproximateAux
