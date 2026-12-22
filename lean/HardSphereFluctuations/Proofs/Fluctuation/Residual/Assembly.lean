-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Fluctuation.Residual.Energy
public import HardSphereFluctuations.Proofs.Fluctuation.Residual.Weak

@[expose] public section

/-!
# The background, the regularity in time, and the cost of the source
-/

namespace HardSphereFluctuations.Proofs.Fluctuation.ResidualAux

open scoped BigOperators ENNReal
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Proofs.Background
open HardSphereFluctuations.Proofs.Background.SobolevAlgebraAux
open HardSphereFluctuations.Lemma62.Assembly
open HardSphereFluctuations.Lemma62.MildEvolution.MildEstimatesAux
open HardSphereFluctuations.Lemma62.MildEvolution.MildEnergySolutionAux

/-! ### The background -/

section Background

variable {T B κ : ℝ} {u : ℝ → Vec3 → Vec3} {θ : ℝ → Vec3 → ℝ} {F g : ℝ → Vec3 → Vec3 → ℝ}

lemma le_of_weight_le {y b : ℝ} {v : Vec3} (h : (1 + norm3 v) ^ 4 * |y| ≤ b) : |y| ≤ b :=
  (le_mul_of_one_le_left (abs_nonneg y) (one_le_pow₀ (by linarith [nrm_nonneg v]))).trans h

lemma isC1X_background (h : IsTheorem41Background T B B κ F g) (s : ℝ) : IsC1X (g s) := by
  obtain ⟨-, -, -, hc, hd, hg, -, -⟩ := h
  exact ⟨hc.comp (f := fun p : Vec3 × Vec3 => (s, p)) (by fun_prop), hd s,
    fun j => (hg j).comp (f := fun p : Vec3 × Vec3 => (s, p)) (by fun_prop)⟩

/-- The density `√M g`. -/
lemma isDensity_background (h : IsTheorem41Background T B B κ F g) {s : ℝ} (hs : s ∈ Icc 0 T) :
    IsDensity B fun y w => halfMaxwellian w * g s y w :=
  isDensity_half_mul (isC1X_background h s) (fun x v => le_of_weight_le (h.2.2.2.2.2.2.1 s hs x v))
    fun j x v => le_of_weight_le (h.2.2.2.2.2.2.2 s hs j x v)

/-- The density `√M (g - √M a)` is of order `κ`. -/
lemma isDensity_difference (h : IsCloseBackground T B κ u θ F g) {s : ℝ} (hs : s ∈ Icc 0 T)
    (ha : IsC1X (ampFn (u s) (θ s))) (hag : ∀ j x v, gradX (ampFn (u s) (θ s)) j x v =
      halfMaxwellian v * gradX (fun y w => hydroAmplitude (u s y) (θ s y) w) j x v) :
    IsDensity (B * κ) fun y w => halfMaxwellian w * (g s y w - ampFn (u s) (θ s) y w) := by
  obtain ⟨c1, c2⟩ := isC1X_const_mul ha (-1)
  obtain ⟨d1, d2⟩ := isC1X_add (isC1X_background h.1 s) c1
  have e : (fun x v => g s x v + -1 * ampFn (u s) (θ s) x v) = fun x v => g s x v - ampFn (u s) (θ s) x v :=
    funext fun x => funext fun v => by ring
  rw [e] at d1 d2
  refine isDensity_half_mul d1 (fun x v => le_of_weight_le (h.2 s hs x v).1) fun j x v => ?_
  rw [d2, c2, hag]
  have h1 := le_of_weight_le ((h.2 s hs x v).2 j)
  rwa [show gradX (g s) j x v + -1 * (halfMaxwellian v *
      gradX (fun y w => hydroAmplitude (u s y) (θ s y) w) j x v) = gradX (g s) j x v - halfMaxwellian v *
      gradX (fun y w => hydroAmplitude (u s y) (θ s y) w) j x v by ring]

lemma Size.abs_le {f : Vec3 → ℝ} {C : ℝ} (h : Size 3 f C) (x : Vec3) :
    |f x| ≤ cF * wtNorm 2 * C ∧ ∀ j, |gradScalar3D f x j| ≤ cF * wtNorm 2 * C := by
  have h1 : ∀ {f : Vec3 → ℝ}, Size 2 f C → |f x| ≤ cF * wtNorm 2 * C := fun hf => by
    obtain ⟨R, hR, h⟩ := hf
    exact (hR.abs_le x).trans (mul_le_mul_of_nonneg_left h (cF_mul_wtNorm_nonneg 2))
  exact ⟨h1 (h.mono (by norm_num) le_rfl), fun j => h1 (h.grad j)⟩

lemma Size.contDiff {n : ℕ} {f : Vec3 → ℝ} {C : ℝ} (h : Size n f C) : ContDiff ℝ 1 f := by
  obtain ⟨R, hR, _⟩ := h
  exact hR.contDiff

/-- `√M a` on `[0, T]`, uniformly in time. -/
theorem exists_amplitude_density {ν D : ℝ} {p : ℝ → Vec3 → ℝ} (hT : 0 < T) (hfluid : IsStrongFluidSolution ν D T u θ p) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ s ∈ Icc 0 T, (∀ (k : Fin 3) x, DifferentiableAt ℝ (fun y => u s y k) x) ∧
      IsC1X (ampFn (u s) (θ s)) ∧ (∀ j x v, gradX (ampFn (u s) (θ s)) j x v =
        halfMaxwellian v * gradX (fun y w => hydroAmplitude (u s y) (θ s y) w) j x v) ∧
      IsDensity G fun y w => halfMaxwellian w * ampFn (u s) (θ s) y w := by
  obtain ⟨G, hG, h⟩ := exists_ampFn_bound
  choose u' hu using fun k => exists_isCurve hT (hfluid.sobolev_velocity k)
  obtain ⟨θ', hθ⟩ := exists_isCurve hT hfluid.sobolev_temperature
  choose K hK hKu using fun k => (hu k).size_bdd 3
  obtain ⟨L, hL, hKθ⟩ := hθ.size_bdd 3
  have hc := cF_mul_wtNorm_nonneg 2
  set m : ℝ := cF * wtNorm 2 * (L + ∑ k : Fin 3, K k) with hm
  have hsum : 0 ≤ ∑ k : Fin 3, K k := Finset.sum_nonneg fun k _ => hK k
  have hm0 : 0 ≤ m := mul_nonneg hc (add_nonneg hL hsum)
  have b1 : ∀ k, K k ≤ L + ∑ k : Fin 3, K k := fun k =>
    (Finset.single_le_sum (fun k _ => hK k) (Finset.mem_univ k)).trans (le_add_of_nonneg_left hL)
  refine ⟨G * m, mul_nonneg hG hm0, fun s hs => ?_⟩
  have su := fun k => (hKu k s hs).1.mono le_rfl (b1 k)
  have sθ := (hKθ s hs).1.mono le_rfl (le_add_of_nonneg_right hsum)
  obtain ⟨h1, h2, h3, h4⟩ := h m (u s) (θ s) hm0 (fun k => (su k).contDiff) sθ.contDiff
    (fun k x => (su k).abs_le x) fun x => sθ.abs_le x
  exact ⟨fun k x => ((su k).contDiff.differentiable one_ne_zero) x, h1, h4, isDensity_half_mul h1 h2 h3⟩

end Background

/-! ### Regularity of the source -/

section Regularity

variable {ν D t A : ℝ} {u : ℝ → Vec3 → Vec3} {χA : Fin 3 → Fin 3 → Vec3 → ℝ} {χJ : Fin 3 → Vec3 → ℝ}
  {z : BackwardPair} {w' m' : ℝ → Vec3 → Vec3} {φ' q' : ℝ → Vec3 → ℝ} {g : ℝ → Vec3 → Vec3 → ℝ}

lemma IsExpansion.lead_curve (h : IsExpansion D t A u z w' m' φ' q') (i : Idx) :
    IsCurve t (fun s => leadCoef (z.w s) (z.φ s) i) (fun s => leadCoef (w' s) (φ' s) i) :=
  leadCoef_curve h.curve_w h.curve_φ i

lemma IsExpansion.corr_curve (h : IsExpansion D t A u z w' m' φ' q') (i : Idx) :
    IsCurve t (fun s => corrCoef D (z.w s) (prodField u z.φ s) (z.φ s) (z.q s) i)
      (fun s => corrCoef D (w' s) (m' s) (φ' s) (q' s) i) :=
  corrCoef_curve D h.curve_w h.curve_m h.curve_φ h.curve_q i

lemma contOn_leadFn (hχ : IsWeightedCorrector ν D χA χJ) (h : IsExpansion D t A u z w' m' φ' q') :
    ContOn t (leadFn χA χJ z.w z.φ) ∧ ContOn t (leadFn χA χJ w' φ') :=
  ⟨contOn_comb (c := fun s => leadCoef (z.w s) (z.φ s)) (fun i => (h.lead_curve i).continuousOn)
      fun i => (modeFn_tame hχ i).cont,
    contOn_comb (c := fun s => leadCoef (w' s) (φ' s)) (fun i => (h.lead_curve i).continuousOn')
      fun i => (modeFn_tame hχ i).cont⟩

lemma contOn_corrFn (hχ : IsWeightedCorrector ν D χA χJ) (h : IsExpansion D t A u z w' m' φ' q') :
    ContOn t (corrFn D χA χJ z.w (prodField u z.φ) z.φ z.q) ∧ ContOn t (corrFn D χA χJ w' m' φ' q') :=
  ⟨contOn_comb (c := fun s => corrCoef D (z.w s) (prodField u z.φ s) (z.φ s) (z.q s))
      (fun i => (h.corr_curve i).continuousOn) fun i => (modeFn_tame hχ i).cont,
    contOn_comb (c := fun s => corrCoef D (w' s) (m' s) (φ' s) (q' s))
      (fun i => (h.corr_curve i).continuousOn') fun i => (modeFn_tame hχ i).cont⟩

lemma contOn_transport (hχ : IsWeightedCorrector ν D χA χJ) (h : IsExpansion D t A u z w' m' φ' q') :
    ContOn t fun s => freeTransport (corrFn D χA χJ z.w (prodField u z.φ) z.φ z.q s) := by
  have h1 := contOn_comb (t := t) (c := fun s (p : Idx × Fin 3) x =>
      gradScalar3D (corrCoef D (z.w s) (prodField u z.φ s) (z.φ s) (z.q s) p.1) x p.2)
    (ψ := fun p v => v p.2 * modeFn χA χJ p.1 v) (fun p => ((h.corr_curve p.1).grad p.2).continuousOn)
    fun p => (transport_tame (modeFn_tame hχ) p).cont
  have e : (fun q : Icc (0 : ℝ) t × Vec3 × Vec3 =>
      freeTransport (corrFn D χA χJ z.w (prodField u z.φ) z.φ z.q q.1) q.2.1 q.2.2) =
      fun q : Icc (0 : ℝ) t × Vec3 × Vec3 => comb (fun (p : Idx × Fin 3) x =>
        gradScalar3D (corrCoef D (z.w q.1) (prodField u z.φ q.1) (z.φ q.1) (z.q q.1) p.1) x p.2)
        (fun p v => v p.2 * modeFn χA χJ p.1 v) q.2.1 q.2.2 := funext fun q =>
    congrFun (congrFun (freeTransport_comb (contDiff_corrCoef h q.1.2) fun i => (modeFn_tame hχ i).cont) q.2.1) q.2.2
  unfold ContOn
  rw [e]
  exact h1

/-- The corrector is bounded by a multiple of `e^{|v|²/8}`, uniformly in time. -/
lemma exists_corrFn_bound (hχ : IsWeightedCorrector ν D χA χJ) (h : IsExpansion D t A u z w' m' φ' q') :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s ∈ Icc 0 t, ∀ x v,
      |corrFn D χA χJ z.w (prodField u z.φ) z.φ z.q s x v| ≤ K * Real.exp (1 / 8 * normSq3 v) := by
  choose C hC hψ using fun i => (modeFn_tame hχ i).growth
  have hc := cF_mul_wtNorm_nonneg 2
  refine ⟨∑ i, cF * wtNorm 2 * |A| * C i, Finset.sum_nonneg fun i _ => by have := hC i; positivity,
    fun s hs x v => ?_⟩
  unfold corrFn comb
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  obtain ⟨R, hR, hA⟩ := h.size_corr s hs i
  rw [abs_mul, mul_assoc]
  exact mul_le_mul ((hR.abs_le x).trans (mul_le_mul_of_nonneg_left (hA.trans (le_abs_self A)) hc)) (hψ i v)
    (abs_nonneg _) (by positivity)

lemma contOn_collision (hχ : IsWeightedCorrector ν D χA χJ) (h : IsExpansion D t A u z w' m' φ' q') {G : ℝ}
    (hg : Continuous fun q : ℝ × Vec3 × Vec3 => g q.1 q.2.1 q.2.2)
    (hd : ∀ s ∈ Icc 0 t, IsDensity G fun y w => halfMaxwellian w * g s y w) :
    ContOn t fun s => adjointCollision (fun y w => halfMaxwellian w * g s y w)
      (corrFn D χA χJ z.w (prodField u z.φ) z.φ z.q s) := by
  obtain ⟨K, hK, hb⟩ := exists_corrFn_bound hχ h
  have hF : Continuous fun q : Icc (0 : ℝ) t × Vec3 × Vec3 => halfMaxwellian q.2.2 * g q.1 q.2.1 q.2.2 :=
    (Spaces.continuous_halfMaxwellian.comp (continuous_snd.comp continuous_snd)).mul
      (hg.comp (f := fun q : Icc (0 : ℝ) t × Vec3 × Vec3 => ((q.1 : ℝ), q.2)) (by fun_prop))
  exact continuous_adjointCollision_param (P := Icc (0 : ℝ) t) (A := G) (a := 1 / 8) (M := fun _ => K)
    (F := fun s y w => halfMaxwellian w * g s y w)
    (h := fun s => corrFn D χA χJ z.w (prodField u z.φ) z.φ z.q s) continuous_const hF (contOn_corrFn hχ h).1
    fun s => ⟨(hd s s.2).nonneg, by norm_num, le_rfl, hK, (hd s s.2).c1.continuous,
      (contOn_corrFn hχ h).1.slice s.2, (hd s s.2).bound, hb s s.2⟩

lemma contOn_residual (κ : ℝ) (hχ : IsWeightedCorrector ν D χA χJ) (h : IsExpansion D t A u z w' m' φ' q') {G : ℝ}
    (hg : Continuous fun q : ℝ × Vec3 × Vec3 => g q.1 q.2.1 q.2.2)
    (hd : ∀ s ∈ Icc 0 t, IsDensity G fun y w => halfMaxwellian w * g s y w) :
    ContOn t (residual κ D χA χJ u g z w' m' φ' q') :=
  (((contOn_leadFn hχ h).2.add (contOn_transport hχ h)).add (contOn_collision hχ h hg hd)).neg.sub
    (continuous_const.mul (contOn_corrFn hχ h).2)

/-- Coefficients of `h₀ + κ (χ + p_ac)`. -/
noncomputable def approxCoef (κ D : ℝ) (w m : ℝ → Vec3 → Vec3) (φ q : ℝ → Vec3 → ℝ) (s : ℝ) (i : Idx) (x : Vec3) : ℝ :=
  leadCoef (w s) (φ s) i x + κ * corrCoef D (w s) (m s) (φ s) (q s) i x

lemma comb_approxCoef (κ : ℝ) (w m : ℝ → Vec3 → Vec3) (φ q : ℝ → Vec3 → ℝ) (s : ℝ) (x v : Vec3) :
    comb (approxCoef κ D w m φ q s) (modeFn χA χJ) x v =
      leadFn χA χJ w φ s x v + κ * corrFn D χA χJ w m φ q s x v := by
  unfold leadFn corrFn comb approxCoef
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma IsExpansion.approx_curve (h : IsExpansion D t A u z w' m' φ' q') (κ : ℝ) (i : Idx) :
    IsCurve t (fun s => approxCoef κ D z.w (prodField u z.φ) z.φ z.q s i)
      (fun s => approxCoef κ D w' m' φ' q' s i) := (h.lead_curve i).add ((h.corr_curve i).const_mul κ)

/-- Continuity in time of a combination, for the energy norm. -/
theorem energy_tendsto {δ : ℝ} {ι : Type*} [Fintype ι] {ψ : ι → Vec3 → ℝ} (hψ : ∀ i, VelTame (ψ i))
    {c c' : ℝ → ι → Vec3 → ℝ} (hc : ∀ i, IsCurve t (fun s => c s i) (fun s => c' s i)) {s₀ : ℝ} (hs₀ : s₀ ∈ Icc 0 t) :
    Tendsto (fun s => adjointEnergy δ fun x v => comb (c s) ψ x v - comb (c s₀) ψ x v) (𝓝[Icc 0 t] s₀) (𝓝 0) := by
  obtain ⟨K, _, hE⟩ := exists_energy_bounds δ
  obtain ⟨K₁, _, h₁⟩ := exists_comb_size hψ
  choose ω hω hωc using fun i => (hc i).isCoef_sub hs₀
  have hlim : Tendsto (fun s => ENNReal.ofReal (K * (K₁ * ∑ i, ω i s) ^ 2)) (𝓝[Icc 0 t] s₀) (𝓝 0) := by
    have h1 : Tendsto (fun s => ∑ i, ω i s) (𝓝[Icc 0 t] s₀) (𝓝 (∑ _i : ι, (0 : ℝ))) :=
      tendsto_finsetSum _ fun i _ => hω i
    have h2 := ENNReal.tendsto_ofReal (((h1.const_mul K₁).pow 2).const_mul K)
    simpa using h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have e : (fun x v => comb (c s) ψ x v - comb (c s₀) ψ x v) = comb (fun i x => c s i x - c s₀ i x) ψ := by
    funext x v
    simp only [comb, sub_mul, Finset.sum_sub_distrib]
  rw [e]
  exact (hE _ _ (h₁ (∑ i, ω i s) _ fun i => (hωc i s hs).2.mono (hωc i s hs).1
    (Finset.single_le_sum (f := fun i => ω i s) (fun i _ => (hωc i s hs).1) (Finset.mem_univ i)))).1

end Regularity

/-! ### The cost of the source -/

lemma PhaseSize.integrable_cf {C : ℝ} {h : Vec3 → Vec3 → ℝ} (hh : PhaseSize C h) (x : Vec3) (i : Fin 5) :
    Integrable fun u : Vec3 => h x u * (invBasis i u * unitMaxwellian u) := by
  obtain ⟨K, hK⟩ := hh.bdd
  exact integrable_of_growth (hh.c1.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (FluxCorrectorsAux.isTame_invBasis i) fun v => (hK x v).1

lemma projInvariants_const_mul (a : ℝ) (f : Vec3 → ℝ) (v : Vec3) :
    projInvariants (fun v => a * f v) v = a * projInvariants f v := by
  simp only [projInvariants, mul_assoc, integral_const_mul, Finset.mul_sum, mul_add]

/-- A source `-(R₁ + κ R₂)` with `P R₁ = 0`, where `R₁` and `R₂` have the size `Y`, has a cost of order `κ²`. -/
theorem exists_cost_bound {T : ℝ} (hT : 0 < T) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (κ t Y : ℝ) (R R₁ R₂ : ℝ → Vec3 → Vec3 → ℝ),
    0 < κ → κ ≤ 1 → t ≤ T → 0 ≤ Y →
    (∀ s ∈ Icc 0 t, PhaseSize Y (R₁ s) ∧ PhaseSize Y (R₂ s) ∧ (∀ x v, projInvariantsXV (R₁ s) x v = 0) ∧
      ∀ x v, R s x v = -1 * R₁ s x v + -κ * R₂ s x v) →
    adjointSourceCost κ t R ≤ ENNReal.ofReal ((K * κ * Y) ^ 2) := by
  obtain ⟨E, hE, h⟩ := exists_energy_bounds 0
  refine ⟨5 * (1 + E) * (1 + T), by positivity, fun κ t Y R R₁ R₂ hκ hκ1 htT hY hR => ?_⟩
  have hP : ∀ s ∈ Icc 0 t, weightedH1SqNorm unitMaxwellian (projInvariantsXV (R s)) ≤
      ENNReal.ofReal (E * (κ * Y) ^ 2) := fun s hs => by
    obtain ⟨h1, h2, h3, h4⟩ := hR s hs
    have e : projInvariantsXV (R s) = projInvariantsXV fun x v => -κ * R₂ s x v := by
      funext x v
      have e1 : R s x = fun v => (-1 * R₁ s x v) + -κ * R₂ s x v := funext fun v => h4 x v
      have i1 := (h1.const_mul (-1)).integrable_cf x
      change projInvariants (R s x) v = projInvariants (fun v => -κ * R₂ s x v) v
      rw [e1, projInvariants_add_mul i1 (h2.integrable_cf x), projInvariants_const_mul, projInvariants_const_mul]
      have h5 : projInvariants (R₁ s x) v = 0 := h3 x v
      rw [h5, mul_zero, zero_add]
    rw [e]
    have h6 := (h _ _ (h2.const_mul (-κ))).2.2.1
    rwa [abs_neg, abs_of_pos hκ] at h6
  have hQ : ∀ s ∈ Icc 0 t, weightedH1SqNorm (fun v => unitMaxwellian v / collisionFreq v) (projOrthXV (R s)) +
      weightedSqNorm (fun v => halfMaxwellian v / collisionFreq v) (projOrthXV (R s)) ≤
        ENNReal.ofReal (E * (4 * Y) ^ 2) := fun s hs => by
    obtain ⟨h1, h2, -, h4⟩ := hR s hs
    have e : R s = fun x v => -1 * R₁ s x v + -κ * R₂ s x v := funext fun x => funext fun v => h4 x v
    have h5 := (h1.const_mul (-1)).add (h2.const_mul (-κ)) (by positivity) (by positivity)
    rw [← e] at h5
    refine (h _ _ (h5.mono (by positivity) ?_)).2.2.2
    rw [abs_neg, abs_one, abs_neg, abs_of_pos hκ]
    nlinarith [mul_le_mul_of_nonneg_right hκ1 hY]
  have hvol : (volume : Measure ℝ) (Icc 0 t) ≤ ENNReal.ofReal T := by
    rw [Real.volume_Icc, sub_zero]; exact ENNReal.ofReal_le_ofReal htT
  have hint : ∀ (f : ℝ → ℝ≥0∞) (b : ℝ), 0 ≤ b → (∀ s ∈ Icc 0 t, f s ≤ ENNReal.ofReal b) →
      ∫⁻ s in Icc 0 t, f s ≤ ENNReal.ofReal (b * T) := fun f b hb hf => by
    refine (setLIntegral_mono' measurableSet_Icc hf).trans ?_
    rw [setLIntegral_const, ENNReal.ofReal_mul hb]
    exact mul_le_mul_right hvol _
  unfold adjointSourceCost
  refine (add_le_add (hint _ _ (by positivity) hP) (mul_le_mul_right (hint _ _ (by positivity) hQ) _)).trans ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg κ), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have b1 : E ≤ (1 + E) ^ 2 := by nlinarith
  have b2 : T ≤ (1 + T) ^ 2 := by nlinarith
  have b3 : E * T ≤ (1 + E) ^ 2 * (1 + T) ^ 2 := mul_le_mul b1 b2 hT.le (sq_nonneg _)
  have b4 : 0 ≤ (κ * Y) ^ 2 := sq_nonneg _
  calc E * (κ * Y) ^ 2 * T + κ ^ 2 * (E * (4 * Y) ^ 2 * T) = 17 * ((E * T) * (κ * Y) ^ 2) := by ring
    _ ≤ 25 * (((1 + E) ^ 2 * (1 + T) ^ 2) * (κ * Y) ^ 2) := by
        have b5 := mul_le_mul_of_nonneg_right b3 b4
        have b6 : 0 ≤ E * T * (κ * Y) ^ 2 := by positivity
        linarith
    _ = _ := by ring

end HardSphereFluctuations.Proofs.Fluctuation.ResidualAux
