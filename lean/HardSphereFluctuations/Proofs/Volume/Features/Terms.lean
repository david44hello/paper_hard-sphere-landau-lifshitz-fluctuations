-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Volume.Majorant
import Mathlib.Tactic

@[expose] public section

/-!
# Pointwise limits of the collision integral and of the mild terms

The collision integrand is at most `B A e^{-γ |v_*|²}` times four absolute values. For values that grow slower than
`e^{b |v|²}` with `b < γ`, energy conservation turns this into a function that is integrable in `v_*` and does not depend
on the density. Dominated convergence in `ω`, in `v_*` and in the time then gives the limit of every mild term.
-/

namespace HardSphereFluctuations.Proofs.Volume.FeaturesAux

open scoped BigOperators
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62.MildEvolution.MildEstimatesAux
open HardSphereFluctuations.Lemma62.FunctionSolutions.FieldFeaturesAux
open HardSphereFluctuations.Lemma62 (H3.sphere_finite H3.sphere_normSq)

attribute [local instance] H3.sphere_finite

/-! ### Four absolute values -/

/-- `|g(v')| + |g(v_*')| + |g(v)| + |g(v_*)|`. -/
noncomputable def fourSum (g : Vec3 → ℝ) (v w ω : Vec3) : ℝ :=
  |g (postCollisionV v w ω)| + |g (postCollisionVStar v w ω)| + |g v| + |g w|

lemma fourSum_nonneg (g : Vec3 → ℝ) (v w ω : Vec3) : 0 ≤ fourSum g v w ω := by
  unfold fourSum
  positivity

lemma abs_pairDiff_le_fourSum (g : Vec3 → ℝ) (v w ω : Vec3) : |pairDiff g v w ω| ≤ fourSum g v w ω := by
  unfold pairDiff fourSum
  refine (abs_sub _ _).trans (add_le_add_left ((abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)) _)

lemma fourSum_mono {g k : Vec3 → ℝ} (h : ∀ u, |g u| ≤ |k u|) (v w ω : Vec3) :
    fourSum g v w ω ≤ fourSum k v w ω := by
  unfold fourSum
  exact add_le_add (add_le_add (add_le_add (h _) (h _)) (h _)) (h _)

/-- The four velocities of a collision have at most the common energy `|v|² + |v_*|²`. -/
lemma four_le {α : Type*} [LE α] {φ : Vec3 → α} {v w ω : Vec3} (hω : normSq3 ω = 1) {E : α}
    (h : ∀ u, normSq3 u ≤ normSq3 v + normSq3 w → φ u ≤ E) :
    φ (postCollisionV v w ω) ≤ E ∧ φ (postCollisionVStar v w ω) ≤ E ∧ φ v ≤ E ∧ φ w ≤ E := by
  have hE := energy_conserved v w ω hω
  have h1 := nsq_nonneg (postCollisionV v w ω)
  have h2 := nsq_nonneg (postCollisionVStar v w ω)
  have h3 := nsq_nonneg v
  have h4 := nsq_nonneg w
  exact ⟨h _ (by linarith), h _ (by linarith), h _ (by linarith), h _ (by linarith)⟩

lemma growth_le_pair {b M : ℝ} (hb : 0 ≤ b) (hM : 0 ≤ M) {u v w : Vec3}
    (h : normSq3 u ≤ normSq3 v + normSq3 w) :
    M * Real.exp (b * normSq3 u) ≤ M * (Real.exp (b * normSq3 v) * Real.exp (b * normSq3 w)) := by
  rw [← Real.exp_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hb)) hM

lemma fourSum_le {g : Vec3 → ℝ} {b M : ℝ} (hb : 0 ≤ b) (hM : 0 ≤ M)
    (hg : ∀ u, |g u| ≤ M * Real.exp (b * normSq3 u)) (v w : Vec3) {ω : Vec3} (hω : normSq3 ω = 1) :
    fourSum g v w ω ≤ 4 * (M * (Real.exp (b * normSq3 v) * Real.exp (b * normSq3 w))) := by
  obtain ⟨h1, h2, h3, h4⟩ := four_le (φ := fun u => |g u|) hω fun u hu =>
    (hg u).trans (growth_le_pair (v := v) (w := w) hb hM hu)
  unfold fourSum
  linarith

/-! ### The dominating function of one collision -/

lemma kernelB_nonneg (v w ω : Vec3) : 0 ≤ collisionKernelB v w ω := le_max_left _ _

lemma kernelB_le (v w : Vec3) (ω : UnitSphere3) :
    collisionKernelB v w (WithLp.ofLp ω.1) ≤ (1 + norm3 v) * (1 + norm3 w) :=
  (HardSphereFluctuations.Lemma62.Operators.Bk_le ((0, v), (w, ω))).trans
    (HardSphereFluctuations.Lemma62.Operators.adot_le ((0, v), (w, ω)))

/-- `(1 + |w|) e^{-c |w|²}`. -/
noncomputable def speedDecay (c : ℝ) (w : Vec3) : ℝ := (1 + norm3 w) * Real.exp (-(c * normSq3 w))

lemma speedDecay_nonneg (c : ℝ) (w : Vec3) : 0 ≤ speedDecay c w :=
  mul_nonneg (by linarith [nrm_nonneg w]) (Real.exp_pos _).le

lemma continuous_speedDecay (c : ℝ) : Continuous (speedDecay c) :=
  (continuous_const.add continuous_nrm).mul
    (Real.continuous_exp.comp (continuous_const.mul continuous_nsq).neg)

lemma integrable_speedDecay {c : ℝ} (hc : 0 < c) : Integrable (speedDecay c) volume := by
  refine ((integrable_gauss (c := c / 2) (by positivity)).const_mul
    (1 + (Real.sqrt (c / 2))⁻¹)).mono' (continuous_speedDecay c).aestronglyMeasurable (ae_of_all _ fun w => ?_)
  rw [Real.norm_of_nonneg (speedDecay_nonneg c w)]
  refine (mul_le_mul_of_nonneg_right (one_add_nrm_le (Δ := c / 2) (by positivity) w)
    (Real.exp_pos (-(c * normSq3 w))).le).trans (le_of_eq ?_)
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- The factor in front of `speedDecay (γ - b) v_*` in the bound of the collision integrand. -/
noncomputable def collFactor (A b M : ℝ) (v : Vec3) : ℝ :=
  4 * A * M * ((1 + norm3 v) * Real.exp (b * normSq3 v))

lemma collFactor_nonneg {A b M : ℝ} (hA : 0 ≤ A) (hM : 0 ≤ M) (v : Vec3) : 0 ≤ collFactor A b M v := by
  have := nrm_nonneg v
  unfold collFactor
  positivity

variable {γ A b M : ℝ}

/-- The bound of the collision integrand by a function that is integrable in `v_*`. -/
lemma abs_colI_le_speedDecay (hA : 0 ≤ A) (hb : 0 ≤ b) (hM : 0 ≤ M) {F h : Vec3 → Vec3 → ℝ}
    (hF : ∀ x v, |F x v| ≤ A * Real.exp (-(γ * normSq3 v)))
    (hh : ∀ x v, |h x v| ≤ M * Real.exp (b * normSq3 v)) (x v w : Vec3) (ω : UnitSphere3) :
    |colI F h x v w ω| ≤ collFactor A b M v * speedDecay (γ - b) w := by
  have hv := nrm_nonneg v
  have hw := nrm_nonneg w
  have h1 := kernelB_le v w ω
  have h2 := (abs_pairDiff_le_fourSum (h x) v w (WithLp.ofLp ω.1)).trans
    (fourSum_le hb hM (hh x) v w (H3.sphere_normSq ω))
  have hE : Real.exp (-(γ * normSq3 w)) * Real.exp (b * normSq3 w) = Real.exp (-((γ - b) * normSq3 w)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold colI
  rw [abs_mul, abs_mul, abs_of_nonneg (kernelB_nonneg _ _ _)]
  refine (mul_le_mul (mul_le_mul h1 (hF x w) (abs_nonneg _) (by positivity)) h2 (abs_nonneg _)
    (by positivity)).trans (le_of_eq ?_)
  unfold collFactor speedDecay
  rw [← hE]
  ring

/-- The bound of the direction integral. -/
lemma abs_colJ_le_speedDecay (hA : 0 ≤ A) (hb : 0 ≤ b) (hM : 0 ≤ M) {F h : Vec3 → Vec3 → ℝ}
    (hF : ∀ x v, |F x v| ≤ A * Real.exp (-(γ * normSq3 v)))
    (hh : ∀ x v, |h x v| ≤ M * Real.exp (b * normSq3 v)) (x v w : Vec3) :
    |colJ F h x v w| ≤ collFactor A b M v * speedDecay (γ - b) w * sphereMeasure3.real univ := by
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le_const (ae_of_all _ fun ω => abs_colI_le_speedDecay hA hb hM hF hh x v w ω)

/-- The bound of the collision integral at one velocity. -/
noncomputable def collBound (γ A b M : ℝ) (v : Vec3) : ℝ :=
  ∫ w : Vec3, collFactor A b M v * speedDecay (γ - b) w * sphereMeasure3.real univ

lemma integrable_collBound (hbγ : b < γ) (v : Vec3) :
    Integrable (fun w : Vec3 => collFactor A b M v * speedDecay (γ - b) w * sphereMeasure3.real univ) :=
  ((integrable_speedDecay (sub_pos.mpr hbγ)).const_mul _).mul_const _

lemma abs_adjointCollision_le_collBound (hA : 0 ≤ A) (hb : 0 ≤ b) (hbγ : b < γ) (hM : 0 ≤ M)
    {F h : Vec3 → Vec3 → ℝ} (hF : ∀ x v, |F x v| ≤ A * Real.exp (-(γ * normSq3 v)))
    (hh : ∀ x v, |h x v| ≤ M * Real.exp (b * normSq3 v)) (x v : Vec3) :
    |adjointCollision F h x v| ≤ collBound γ A b M v := by
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le (integrable_collBound hbγ v)
    (ae_of_all _ fun w => abs_colJ_le_speedDecay hA hb hM hF hh x v w)

/-! ### Limits of the collision integral -/

section Limits

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {Fs hs : ι → Vec3 → Vec3 → ℝ}
  {F h : Vec3 → Vec3 → ℝ} {x : Vec3}

omit [l.IsCountablyGenerated] in
lemma tendsto_colI (hF : ∀ w, Tendsto (fun i => Fs i x w) l (𝓝 (F x w)))
    (hh : ∀ u, Tendsto (fun i => hs i x u) l (𝓝 (h x u))) (v w : Vec3) (ω : UnitSphere3) :
    Tendsto (fun i => colI (Fs i) (hs i) x v w ω) l (𝓝 (colI F h x v w ω)) :=
  ((hF w).const_mul _).mul ((((hh _).add (hh _)).sub (hh v)).sub (hh w))

lemma continuous_colI_direction {F h : Vec3 → Vec3 → ℝ} (hh : Continuous (Function.uncurry h)) (x v w : Vec3) :
    Continuous (colI F h x v w) := by
  unfold colI
  refine ((continuous_kernelB continuous_const continuous_const continuous_sphere_coe).mul
    continuous_const).mul (continuous_pairDiff ?_ continuous_const continuous_const continuous_sphere_coe)
  exact hh.comp (continuous_const.prodMk continuous_snd)

lemma continuous_colJ_velocity {F h : Vec3 → Vec3 → ℝ} (hF : Continuous (Function.uncurry F))
    (hh : Continuous (Function.uncurry h)) (x v : Vec3) : Continuous (colJ F h x v) :=
  (continuous_colJ_param (P := Unit) (F := fun _ => F) (h := fun _ => h) (hF.comp continuous_snd)
    (hh.comp continuous_snd)).comp (f := fun w : Vec3 => ((), x, v, w)) (by fun_prop)

variable (hA : 0 ≤ A) (hb : 0 ≤ b) (hbγ : b < γ) (hM : 0 ≤ M)
  (hFc : ∀ i, Continuous (Function.uncurry (Fs i))) (hhc : ∀ i, Continuous (Function.uncurry (hs i)))
  (hFb : ∀ i x v, |Fs i x v| ≤ A * Real.exp (-(γ * normSq3 v)))
  (hhb : ∀ i x v, |hs i x v| ≤ M * Real.exp (b * normSq3 v))
  (hF : ∀ w, Tendsto (fun i => Fs i x w) l (𝓝 (F x w)))
  (hh : ∀ u, Tendsto (fun i => hs i x u) l (𝓝 (h x u)))

include hA hb hM hhc hFb hhb hF hh in
lemma tendsto_colJ (v w : Vec3) :
    Tendsto (fun i => colJ (Fs i) (hs i) x v w) l (𝓝 (colJ F h x v w)) :=
  tendsto_integral_filter_of_dominated_convergence (fun _ => collFactor A b M v * speedDecay (γ - b) w)
    (Eventually.of_forall fun i => (continuous_colI_direction (hhc i) x v w).aestronglyMeasurable)
    (Eventually.of_forall fun i => ae_of_all _ fun ω =>
      abs_colI_le_speedDecay hA hb hM (hFb i) (hhb i) x v w ω)
    (integrable_const _) (ae_of_all _ fun ω => tendsto_colI hF hh v w ω)

include hA hb hbγ hM hFc hhc hFb hhb hF hh in
/-- The collision integral converges at one point if its two arguments converge at that position. -/
lemma tendsto_adjointCollision (v : Vec3) :
    Tendsto (fun i => adjointCollision (Fs i) (hs i) x v) l (𝓝 (adjointCollision F h x v)) :=
  tendsto_integral_filter_of_dominated_convergence
    (fun w => collFactor A b M v * speedDecay (γ - b) w * sphereMeasure3.real univ)
    (Eventually.of_forall fun i => (continuous_colJ_velocity (hFc i) (hhc i) x v).aestronglyMeasurable)
    (Eventually.of_forall fun i => ae_of_all _ fun w =>
      abs_colJ_le_speedDecay hA hb hM (hFb i) (hhb i) x v w)
    (integrable_collBound hbγ v)
    (ae_of_all _ fun w => tendsto_colJ hA hb hM hhc hFb hhb hF hh v w)

end Limits

/-! ### Measurability in time -/

/-- A function that is continuous on `[0, t] × ℝ³ × ℝ³` is measurable there. -/
lemma isMeasurableOn_of_continuousOn {t : ℝ} {k : ℝ → Vec3 → Vec3 → ℝ}
    (hk : ContinuousOn (fun q : ℝ × Vec3 × Vec3 => k q.1 q.2.1 q.2.2) (Icc 0 t ×ˢ univ)) :
    IsMeasurableOn t k :=
  (hk.comp_continuous (f := fun q : Icc (0 : ℝ) t × Vec3 × Vec3 => ((q.1 : ℝ), q.2)) (by fun_prop)
    fun q => ⟨q.1.2, mem_univ _⟩).measurable

/-- The collision integral along a free flight is measurable in the time. -/
lemma aestronglyMeasurable_collision_flight {t : ℝ} {F h : ℝ → Vec3 → Vec3 → ℝ} (hF : IsMeasurableOn t F)
    (hh : IsMeasurableOn t h) {r : ℝ} (hr : 0 ≤ r) {y : ℝ → Vec3} (hy : Measurable y) (v : Vec3) :
    AEStronglyMeasurable (fun s => adjointCollision (F s) (h s) (y s) v) (volume.restrict (Icc r t)) := by
  have h1 := measurable_adjointCollision_param (F := fun s : Icc (0 : ℝ) t => F s)
    (h := fun s : Icc (0 : ℝ) t => h s) hF hh
  have h2 : Measurable fun s : Icc (0 : ℝ) t => adjointCollision (F s) (h s) (y s) v :=
    h1.comp (f := fun s : Icc (0 : ℝ) t => (s, (y s, v)))
      (measurable_id.prodMk ((hy.comp measurable_subtype_coe).prodMk measurable_const))
  exact ((aemeasurable_restrict_of_measurable_subtype measurableSet_Icc h2).mono_measure
    (Measure.restrict_mono (Icc_subset_Icc_left hr) le_rfl)).aestronglyMeasurable

/-! ### Densities and mild terms -/

variable {κ T b₀ C t : ℝ} {G : ℝ → Vec3 → Vec3 → ℝ} {f : Vec3 → Vec3 → ℝ}

lemma density_continuousOn (hG : IsGaussianDensity T γ A G) (ht : t ∈ Icc 0 T) :
    ContinuousOn (fun q : ℝ × Vec3 × Vec3 => G q.1 q.2.1 q.2.2) (Icc 0 t ×ˢ univ) :=
  hG.continuousOn.mono (prod_mono (Icc_subset_Icc_right ht.2) Subset.rfl)

lemma abs_density_le (hG : IsGaussianDensity T γ A G) {s : ℝ} (hs : s ∈ Icc 0 T) (x v : Vec3) :
    |G s x v| ≤ A * Real.exp (-(γ * normSq3 v)) := by
  rw [abs_of_nonneg (hG.nonneg s hs x v)]
  exact hG.bound s hs x v

/-- One bound of the `n`-th mild term for all densities. -/
lemma exists_mildTerm_bound (hκ : 0 < κ) (hA : 0 ≤ A) (hb₀ : 0 ≤ b₀) (hbγ : b₀ < γ)
    (hf : HasSlowGrowth b₀ C f) (ht : t ∈ Icc 0 T) (n : ℕ) :
    ∃ b M : ℝ, 0 ≤ b ∧ b < γ ∧ 0 ≤ M ∧ ∀ G : ℝ → Vec3 → Vec3 → ℝ, IsGaussianDensity T γ A G →
      ∀ r ∈ Icc 0 t, ∀ x v, |mildTerm κ G t f n r x v| ≤ M * Real.exp (b * normSq3 v) := by
  obtain ⟨b, hb, hb'⟩ := exists_between hbγ
  obtain ⟨a, ha0, -, hgr⟩ := exists_majorantTerm_growth (T := T) hκ hA hb₀ hb hb'
  exact ⟨b, C * a n, hb₀.trans hb.le, hb', mul_nonneg hf.nonneg (ha0 n), fun G hG r hr x v =>
    (abs_mildTerm_le hκ hG hb₀ hbγ hf ht n hr x v).trans
      ((le_abs_self _).trans (((hgr C f hf t ht n).2 r hr).bound x v))⟩

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {Gs : ι → ℝ → Vec3 → Vec3 → ℝ}

/-- The step of the induction: convergence of the `n`-th term gives convergence of the next one. -/
lemma tendsto_mildTerm_succ (hκ : 0 < κ) (hA : 0 ≤ A) (hGs : ∀ i, IsGaussianDensity T γ A (Gs i))
    (hlim : ∀ s ∈ Icc 0 T, ∀ x v : Vec3, Tendsto (fun i => Gs i s x v) l (𝓝 (G s x v))) (hb₀ : 0 ≤ b₀)
    (hbγ : b₀ < γ) (hf : HasSlowGrowth b₀ C f) (ht : t ∈ Icc 0 T) (n : ℕ)
    (ih : ∀ s ∈ Icc 0 t, ∀ x v : Vec3,
      Tendsto (fun i => mildTerm κ (Gs i) t f n s x v) l (𝓝 (mildTerm κ G t f n s x v)))
    {r : ℝ} (hr : r ∈ Icc 0 t) (x v : Vec3) :
    Tendsto (fun i => mildTerm κ (Gs i) t f (n + 1) r x v) l (𝓝 (mildTerm κ G t f (n + 1) r x v)) := by
  obtain ⟨b, M, hb, hb', hM, hbd⟩ := exists_mildTerm_bound (T := T) hκ hA hb₀ hbγ hf ht n
  have hsub : ∀ s ∈ Icc r t, s ∈ Icc 0 t := fun s hs => ⟨hr.1.trans hs.1, hs.2⟩
  have hsubT : ∀ s ∈ Icc r t, s ∈ Icc 0 T := fun s hs => ⟨hr.1.trans hs.1, hs.2.trans ht.2⟩
  have hGc := fun i => density_continuousOn (hGs i) ht
  have hmc := fun i => mildTerm_continuousOn hκ (hGs i) hb₀ hbγ hf ht n
  have hy : Measurable fun s : ℝ => x + ((s - r) / κ) • v := by fun_prop
  refine (tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Icc r t))
    (fun _ => collBound γ A b M v) (Eventually.of_forall fun i => ?_) (Eventually.of_forall fun i => ?_)
    (integrable_const _) ?_).const_mul _
  · exact aestronglyMeasurable_collision_flight (isMeasurableOn_of_continuousOn (hGc i))
      (isMeasurableOn_of_continuousOn (hmc i)) hr.1 hy v
  · refine (ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ fun s hs => ?_)
    exact abs_adjointCollision_le_collBound hA hb hb' hM (abs_density_le (hGs i) (hsubT s hs))
      (hbd (Gs i) (hGs i) s (hsub s hs)) _ v
  · refine (ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ fun s hs => ?_)
    exact tendsto_adjointCollision hA hb hb' hM (fun i => continuous_slice (hGc i) (hsub s hs))
      (fun i => continuous_slice (hmc i) (hsub s hs)) (fun i => abs_density_le (hGs i) (hsubT s hs))
      (fun i => hbd (Gs i) (hGs i) s (hsub s hs)) (fun w => hlim s (hsubT s hs) _ w)
      (fun u => ih s (hsub s hs) _ u) v

end HardSphereFluctuations.Proofs.Volume.FeaturesAux
