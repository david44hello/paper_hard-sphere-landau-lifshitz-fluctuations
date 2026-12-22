-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Fluctuation.Residual.Moments

@[expose] public section

/-!
# The coefficients of the expansion and the backward equations

The four families of coefficients are `C¹` curves in all `H^n(ℝ³)`, and their norms in `H²` are at most `C N` with `N` the
norm of the terminal value in `H⁵`. By the backward equations the part of the residual of order one has no invariant part.
-/

namespace HardSphereFluctuations.Proofs.Fluctuation.ResidualAux

open scoped BigOperators ENNReal
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Proofs.Background
open HardSphereFluctuations.Proofs.Background.SobolevAlgebraAux

/-! ### Gradients of scalar fields -/

section Gradients

variable {R S : ∀ n, Hs n} {f g : Vec3 → ℝ}

lemma IsTower.differentiableAt (hR : IsTower R f) (x : Vec3) : DifferentiableAt ℝ f x := (hR.hasFDerivAt x).differentiableAt

lemma IsTower.grad_symm (hR : IsTower R f) (x : Vec3) (i j : Fin 3) :
    gradScalar3D (fun y => gradScalar3D f y i) x j = gradScalar3D (fun y => gradScalar3D f y j) x i := by
  have h1 := fun j => (hR.grad j).hasFDerivAt x
  have h2 : ∀ y, HasFDerivAt f (FluidFieldsAux.gradForm fun i => gradScalar3D f y i) y := fun y => by
    have h3 := hR.hasFDerivAt y
    rwa [show (fun i => (derivL 2 i (R 3)).eval y) = fun i => gradScalar3D f y i from
      funext fun i => (hR.grad i).eval 2 y] at h3
  rw [FluidFieldsAux.gradScalar3D_eq (h1 i) j, FluidFieldsAux.gradScalar3D_eq (h1 j) i]
  exact FluidFieldsAux.partial_symm (g := fun i y => gradScalar3D f y i) h2 h1 i j

lemma gradScalar3D_const (a : ℝ) (x : Vec3) (j : Fin 3) : gradScalar3D (fun _ => a) x j = 0 := by
  simp [gradScalar3D]

lemma gradScalar3D_add {x : Vec3} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (j : Fin 3) :
    gradScalar3D (fun y => f y + g y) x j = gradScalar3D f x j + gradScalar3D g x j := by
  simp only [gradScalar3D, fderiv_fun_add hf hg]
  rfl

lemma gradScalar3D_const_mul {x : Vec3} (hf : DifferentiableAt ℝ f x) (a : ℝ) (j : Fin 3) :
    gradScalar3D (fun y => a * f y) x j = a * gradScalar3D f x j := by
  simp only [gradScalar3D, fderiv_const_mul hf]
  rfl

lemma gradScalar3D_mul {x : Vec3} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (j : Fin 3) :
    gradScalar3D (fun y => f y * g y) x j = f x * gradScalar3D g x j + g x * gradScalar3D f x j := by
  simp only [gradScalar3D, fderiv_fun_mul hf hg]
  rfl

end Gradients

/-! ### Free transport of a combination -/

section Transport

variable {ι : Type*} [Fintype ι] {c : ι → Vec3 → ℝ} {ψ : ι → Vec3 → ℝ}

lemma gradX_comb (hc : ∀ i, ContDiff ℝ 1 (c i)) (hψ : ∀ i, Continuous (ψ i)) :
    MildEvolution.MildEnergySolutionAux.IsC1X (comb c ψ) ∧
      ∀ j x v, gradX (comb c ψ) j x v = ∑ i, gradScalar3D (c i) x j * ψ i v := by
  obtain ⟨h1, h2⟩ := isC1X_sum_mul hc fun i => (isC1X_vel (hψ i)).1
  refine ⟨h1, fun j x v => (h2 j x v).trans (Finset.sum_congr rfl fun i _ => ?_)⟩
  rw [(isC1X_vel (hψ i)).2, mul_zero, add_zero]

/-- `v · ∇ₓ` of a combination is a combination over the pairs `(i, l)`. -/
lemma freeTransport_comb (hc : ∀ i, ContDiff ℝ 1 (c i)) (hψ : ∀ i, Continuous (ψ i)) :
    freeTransport (comb c ψ) = comb (fun p : ι × Fin 3 => fun x => gradScalar3D (c p.1) x p.2)
      (fun p v => v p.2 * ψ p.1 v) := by
  funext x v
  unfold freeTransport comb
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (fun x v => ∑ i, c i x * ψ i v) = comb c ψ from rfl, (gradX_comb hc hψ).2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

omit [Fintype ι] in
lemma transport_tame (hψ : ∀ i, VelTame (ψ i)) (p : ι × Fin 3) : VelTame fun v => v p.2 * ψ p.1 v :=
  (hψ p.1).poly_mul (FluxCorrectorsAux.IsTame.coord p.2)

end Transport

/-! ### The coefficients along a backward solution -/

/-- The product `u φ`. -/
noncomputable def prodField (u : ℝ → Vec3 → Vec3) (φ : ℝ → Vec3 → ℝ) (s : ℝ) (y : Vec3) : Vec3 :=
  fun k => u s y k * φ s y

/-- The time derivatives `w', φ', q', m'` of `w, φ, q` and `u φ`, with the bounds of all coefficients in `H²`. -/
structure IsExpansion (D t A : ℝ) (u : ℝ → Vec3 → Vec3) (z : BackwardPair) (w' m' : ℝ → Vec3 → Vec3)
    (φ' q' : ℝ → Vec3 → ℝ) : Prop where
  curve_w : ∀ k : Fin 3, IsCurve t (fun s x => z.w s x k) (fun s x => w' s x k)
  curve_φ : IsCurve t z.φ φ'
  curve_q : IsCurve t z.q q'
  curve_m : ∀ k : Fin 3, IsCurve t (fun s x => prodField u z.φ s x k) (fun s x => m' s x k)
  size_lead : ∀ s ∈ Icc 0 t, ∀ i, Size 2 (leadCoef (z.w s) (z.φ s) i) A
  size_lead' : ∀ s ∈ Icc 0 t, ∀ i, Size 2 (leadCoef (w' s) (φ' s) i) A
  size_corr : ∀ s ∈ Icc 0 t, ∀ i, Size 2 (corrCoef D (z.w s) (prodField u z.φ s) (z.φ s) (z.q s) i) A
  size_corr' : ∀ s ∈ Icc 0 t, ∀ i, Size 2 (corrCoef D (w' s) (m' s) (φ' s) (q' s) i) A

section Existence

variable {ν D T : ℝ} {u : ℝ → Vec3 → Vec3} {θ p : ℝ → Vec3 → ℝ}

theorem exists_expansion (hν : 0 < ν) (hD : 0 < D) (hT : 0 < T) (hfluid : IsStrongFluidSolution ν D T u θ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ T → ∀ (w₁ : Vec3 → Vec3) (φ₁ : Vec3 → ℝ) (z : BackwardPair) (N : ℝ),
      IsBackwardFluid ν D u θ t w₁ φ₁ z → PairSize 5 w₁ φ₁ N → 0 ≤ N ∧
        ∃ (w' m' : ℝ → Vec3 → Vec3) (φ' q' : ℝ → Vec3 → ℝ), IsExpansion D t (C * N) u z w' m' φ' q' := by
  obtain ⟨C₁, hC₁, h₁⟩ := backward_size hν hD hfluid (n := 5) (by norm_num)
  obtain ⟨C₂, hC₂, h₂⟩ := backward_deriv hν hD hfluid (n := 3) (by norm_num)
  choose u' hu using fun k => exists_isCurve hT (hfluid.sobolev_velocity k)
  choose K hK hKu using fun k => (hu k).size_bdd 2
  set L : ℝ := ∑ k : Fin 3, K k with hL
  have hKL : ∀ k, K k ≤ L := fun k => Finset.single_le_sum (fun k _ => hK k) (Finset.mem_univ k)
  have hL0 : 0 ≤ L := Finset.sum_nonneg fun k _ => hK k
  have hM := cM_nonneg 2
  set Cm : ℝ := cM 2 * L * (C₁ + C₂) with hCm
  have hCm0 : 0 ≤ Cm := by positivity
  refine ⟨(1 + |D|) * (C₁ + C₂) + Cm, by positivity, fun t ht htT w₁ φ₁ z N hz hN => ?_⟩
  have hN0 : 0 ≤ N := by
    obtain ⟨r, _, hr⟩ := hN.2
    exact (norm_nonneg _).trans hr
  refine ⟨hN0, ?_⟩
  have htI : t ∈ Icc 0 T := ⟨ht.le, htT⟩
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right htT
  choose w' hw using fun k => exists_isCurve ht (hz.sobolev_w k)
  obtain ⟨φ', hφ⟩ := exists_isCurve ht hz.sobolev_φ
  obtain ⟨q', hq⟩ := exists_isCurve ht hz.sobolev_q
  obtain ⟨z', hz'⟩ := h₂ t htI w₁ φ₁ z N hz hN
  have hut := fun k => (hu k).restrict htT
  have hm := fun k => (hut k).mul hφ
  -- the sizes of the fields
  have hsz : ∀ {f f' : ℝ → Vec3 → ℝ}, IsCurve t f f' → ∀ {n : ℕ} {B : ℝ}, 2 ≤ n → ∀ s ∈ Icc 0 t,
      (SobolevSize n (f s) B → Size n (f s) B) ∧ (SobolevSize n (f' s) B → Size n (f' s) B) :=
    fun hf n B hn s hs => by
      obtain ⟨_, _, hb⟩ := hf.size_bdd 2
      exact ⟨(hb s hs).1.of_sobolevSize hn, (hb s hs).2.of_sobolevSize hn⟩
  have huniq : ∀ {f f' g' : ℝ → Vec3 → ℝ}, IsCurve t f f' → ∀ s ∈ Icc 0 t,
      (∀ x, HasDerivWithinAt (fun r => f r x) (g' s x) (Icc 0 t) s) → g' s = f' s := fun hf s hs h =>
    funext fun x => (uniqueDiffOn_Icc ht s hs).eq_deriv _ (h x) (hf.hasDeriv hs x)
  have b1 : C₁ * N ≤ (C₁ + C₂) * N := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₂) hN0
  have b2 : C₂ * N ≤ (C₁ + C₂) * N := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₁) hN0
  have sw : ∀ s ∈ Icc 0 t, ∀ k, Size 3 (fun x => z.w s x k) ((C₁ + C₂) * N) := fun s hs k =>
    ((hsz (hw k) (by norm_num) s hs).1 ((h₁ t htI w₁ φ₁ z N hz hN s hs).1.1 k)).mono (by norm_num) b1
  have sφ : ∀ s ∈ Icc 0 t, Size 3 (z.φ s) (C₁ * N) := fun s hs =>
    ((hsz hφ (by norm_num) s hs).1 (h₁ t htI w₁ φ₁ z N hz hN s hs).1.2).mono (by norm_num) le_rfl
  have sq : ∀ s ∈ Icc 0 t, Size 2 (z.q s) ((C₁ + C₂) * N) := fun s hs =>
    ((hsz hq (by norm_num) s hs).1 ((h₁ t htI w₁ φ₁ z N hz hN s hs).2 ht)).mono (by norm_num) b1
  have sw' : ∀ s ∈ Icc 0 t, ∀ k, Size 3 (w' k s) ((C₁ + C₂) * N) := fun s hs k => by
    have h3 := huniq (g' := fun s x => z'.w s x k) (hw k) s hs fun x => ((hz' s hs).2.2 x).1 k
    refine ((hsz (hw k) (by norm_num) s hs).2 ?_).mono le_rfl b2
    rw [← h3]
    exact (hz' s hs).1.1 k
  have sφ' : ∀ s ∈ Icc 0 t, Size 3 (φ' s) (C₂ * N) := fun s hs => by
    have h3 := huniq (g' := z'.φ) hφ s hs fun x => ((hz' s hs).2.2 x).2.1
    refine (hsz hφ (by norm_num) s hs).2 ?_
    rw [← h3]
    exact (hz' s hs).1.2
  have sq' : ∀ s ∈ Icc 0 t, Size 2 (q' s) ((C₁ + C₂) * N) := fun s hs => by
    have h3 := huniq (g' := z'.q) hq s hs fun x => ((hz' s hs).2.2 x).2.2
    refine ((hsz hq (n := 3) (by norm_num) s hs).2 ?_).mono (by norm_num) b2
    rw [← h3]
    exact (hz' s hs).2.1
  have su : ∀ s ∈ Icc 0 t, ∀ k, Size 2 (fun x => u s x k) L ∧ Size 2 (u' k s) L := fun s hs k =>
    ⟨(hKu k s (hsub hs)).1.mono le_rfl (hKL k), (hKu k s (hsub hs)).2.mono le_rfl (hKL k)⟩
  have e1 : Cm * N = cM 2 * L * ((C₁ + C₂) * N) := by rw [hCm]; ring
  have e2 : cM 2 * L * (C₂ * N) + cM 2 * L * (C₁ * N) = Cm * N := by rw [hCm]; ring
  have sm : ∀ s ∈ Icc 0 t, ∀ k, Size 2 (fun x => prodField u z.φ s x k) (Cm * N) := fun s hs k => by
    refine ((su s hs k).1.mul le_rfl ((sφ s hs).mono (by norm_num) b1)).mono le_rfl e1.ge
  have sm' : ∀ s ∈ Icc 0 t, ∀ k, Size 2 (fun x => u' k s x * z.φ s x + u s x k * φ' s x) (Cm * N) := fun s hs k => by
    refine (((su s hs k).2.mul le_rfl ((sφ s hs).mono (by norm_num) le_rfl)).add
      ((su s hs k).1.mul le_rfl ((sφ' s hs).mono (by norm_num) le_rfl))).mono le_rfl ?_
    linarith
  have hAll : (1 + |D|) * ((C₁ + C₂) * N) + Cm * N ≤ ((1 + |D|) * (C₁ + C₂) + Cm) * N := le_of_eq (by ring)
  have hLead : (C₁ + C₂) * N ≤ ((1 + |D|) * (C₁ + C₂) + Cm) * N := by
    refine mul_le_mul_of_nonneg_right ?_ hN0
    nlinarith [mul_nonneg (abs_nonneg D) (add_nonneg hC₁ hC₂)]
  refine ⟨fun s x k => w' k s x, fun s x k => u' k s x * z.φ s x + u s x k * φ' s x, φ', q', hw, hφ, hq, hm,
    fun s hs i => ?_, fun s hs i => ?_, fun s hs i => ?_, fun s hs i => ?_⟩
  · exact leadCoef_size (fun k => (sw s hs k).mono (by norm_num) hLead)
      ((sφ s hs).mono (by norm_num) (b1.trans hLead)) i
  · exact leadCoef_size (fun k => (sw' s hs k).mono (by norm_num) hLead)
      ((sφ' s hs).mono (by norm_num) (b2.trans hLead)) i
  · exact (corrCoef_size D (n := 2) (sw s hs) (sm s hs) ((sφ s hs).mono le_rfl b1) (sq s hs) i).mono le_rfl hAll
  · exact (corrCoef_size D (n := 2) (w := fun x k => w' k s x) (sw' s hs) (sm' s hs)
      ((sφ' s hs).mono le_rfl b2) (sq' s hs) i).mono le_rfl hAll

end Existence

/-! ### The part of order one -/

/-- `∂_s h₀ + v · ∇ₓ (χ + p) + B_{√M a} (χ + p)`. -/
noncomputable def firstPart (D : ℝ) (χA : Fin 3 → Fin 3 → Vec3 → ℝ) (χJ : Fin 3 → Vec3 → ℝ) (u : ℝ → Vec3 → Vec3)
    (θ : ℝ → Vec3 → ℝ) (z : BackwardPair) (w' : ℝ → Vec3 → Vec3) (φ' : ℝ → Vec3 → ℝ) (s : ℝ) (x v : Vec3) : ℝ :=
  comb (leadCoef (w' s) (φ' s)) (modeFn χA χJ) x v +
    freeTransport (comb (corrCoef D (z.w s) (prodField u z.φ s) (z.φ s) (z.q s)) (modeFn χA χJ)) x v +
    adjointCollision (fun y w => halfMaxwellian w * (halfMaxwellian w * hydroAmplitude (u s y) (θ s y) w))
      (comb (corrCoef D (z.w s) (prodField u z.φ s) (z.φ s) (z.q s)) (modeFn χA χJ)) x v

section OrderOne

variable {ν D t A : ℝ} {u : ℝ → Vec3 → Vec3} {θ : ℝ → Vec3 → ℝ} {χA : Fin 3 → Fin 3 → Vec3 → ℝ}
  {χJ : Fin 3 → Vec3 → ℝ} {z : BackwardPair} {w' m' : ℝ → Vec3 → Vec3} {φ' q' : ℝ → Vec3 → ℝ}

/-- The collision operator sees only the part of a function that is not a collision invariant. -/
lemma adjointCollision_invariant_add {F h k : Vec3 → Vec3 → ℝ} {x : Vec3} {α d a : ℝ} {b : Vec3}
    (h1 : ∀ v, h x v = collisionInvariant α b d v + a * k x v) (v : Vec3) :
    adjointCollision F h x v = a * adjointCollision F k x v := by
  have e : ∀ (w : Vec3) (ω : UnitSphere3), pairDiff (h x) v w (WithLp.ofLp ω.1) =
      a * pairDiff (k x) v w (WithLp.ofLp ω.1) := fun w ω => by
    have h2 := (Proofs.elastic_collision_invariants_proof v w _ (H3.sphere_normSq ω)).2.2.2.2 α d b
    unfold pairDiff at h2 ⊢
    simp only [h1]
    linear_combination h2
  unfold adjointCollision
  simp only [e, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun w => integral_congr_ae (ae_of_all _ fun ω => ?_))
  simp only
  ring

lemma grad_corrCoef (h : IsExpansion D t A u z w' m' φ' q') {s : ℝ} (hs : s ∈ Icc 0 t) (x : Vec3) (l : Fin 3)
    (i : Idx) : gradScalar3D (corrCoef D (z.w s) (prodField u z.φ s) (z.φ s) (z.q s) i) x l =
      coefOf (gradScalar3D (z.q s) x l) (fun k => -(1 / thermalHeatCapacity) *
          (D * gradScalar3D (fun y => gradScalar3D (z.φ s) y k) x l + gradScalar3D (fun y => prodField u z.φ s y k) x l)) 0
        (fun k j => gradScalar3D (fun y => gradScalar3D (fun y => z.w s y k) y j) x l)
        (fun k => gradScalar3D (fun y => gradScalar3D (z.φ s) y k) x l) i := by
  obtain ⟨_, _, hφ⟩ := h.curve_φ
  have dφ := fun k => ((hφ.tower s hs).grad k).differentiableAt x
  match i with
  | .inl (.inl _) => rfl
  | .inl (.inr (.inl _)) => exact gradScalar3D_const 0 x l
  | .inl (.inr (.inr i)) =>
    obtain ⟨_, _, hm⟩ := h.curve_m i
    have dm := (hm.tower s hs).differentiableAt x
    have d1 : DifferentiableAt ℝ (fun y => D * gradScalar3D (z.φ s) y i) x := (dφ i).const_mul D
    have d2 : DifferentiableAt ℝ (fun y => D * gradScalar3D (z.φ s) y i + prodField u z.φ s y i) x := d1.add dm
    refine (gradScalar3D_const_mul d2 _ l).trans ?_
    rw [gradScalar3D_add d1 dm, gradScalar3D_const_mul (dφ i)]
    rfl
  | .inr (.inl p) => rfl
  | .inr (.inr i) =>
    have e : corrCoef D (z.w s) (prodField u z.φ s) (z.φ s) (z.q s) (.inr (.inr i)) =
        fun y => thermalHeatCapacity⁻¹ * gradScalar3D (z.φ s) y i := funext fun y => div_eq_inv_mul _ _
    rw [e, gradScalar3D_const_mul (dφ i)]
    exact (div_eq_inv_mul _ _).symm

lemma contDiff_corrCoef (h : IsExpansion D t A u z w' m' φ' q') {s : ℝ} (hs : s ∈ Icc 0 t) (i : Idx) :
    ContDiff ℝ 1 (corrCoef D (z.w s) (prodField u z.φ s) (z.φ s) (z.q s) i) :=
  ((h.size_corr s hs i).isCoef one_le_two).contDiff

/-- The part of order one at a point, written with the values of the fields. -/
lemma firstPart_eq (hχ : IsWeightedCorrector ν D χA χJ) (h : IsExpansion D t A u z w' m' φ' q') {s : ℝ}
    (hs : s ∈ Icc 0 t) (x v : Vec3) :
    firstPart D χA χJ u θ z w' φ' s x v = orderOne χA χJ (w' s x) (φ' s x)
      (fun k l => gradScalar3D (fun y => z.w s y k) x l) (gradScalar3D (z.φ s) x) (u s x) (θ s x)
      (fun l k j => gradScalar3D (fun y => gradScalar3D (fun y => z.w s y k) y j) x l)
      (fun l k => gradScalar3D (fun y => gradScalar3D (z.φ s) y k) x l) (gradScalar3D (z.q s) x)
      (fun l k => -(1 / thermalHeatCapacity) *
          (D * gradScalar3D (fun y => gradScalar3D (z.φ s) y k) x l + gradScalar3D (fun y => prodField u z.φ s y k) x l))
      v := by
  unfold firstPart orderOne
  congr 1
  · congr 1
    · exact comb_leadCoef _ _ x v
    · unfold freeTransport
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [(gradX_comb (contDiff_corrCoef h hs) fun i => (modeFn_tame hχ i).cont).2]
      simp only [grad_corrCoef h hs]
      rw [sum_coefOf]
  · rw [adjointPerturbVel_eq _ _ x, adjointCollision_invariant_add (a := 1)
      (k := fun _ => correctorVel χA χJ (fun k l => gradScalar3D (fun y => z.w s y k) x l) (gradScalar3D (z.φ s) x))
      (h1 := fun v => by rw [one_mul]; exact comb_corrCoef D _ _ _ _ x v), one_mul]
    rfl

/-- The part of order one has no invariant part. -/
theorem projInvariants_firstPart (hχ : IsWeightedCorrector ν D χA χJ) (ht : 0 < t) {w₁ : Vec3 → Vec3} {φ₁ : Vec3 → ℝ}
    (hz : IsBackwardFluid ν D u θ t w₁ φ₁ z) (h : IsExpansion D t A u z w' m' φ' q') {s : ℝ} (hs : s ∈ Icc 0 t)
    (hu : ∀ k : Fin 3, ∀ x, DifferentiableAt ℝ (fun y => u s y k) x)
    (hdiv : ∀ x : Vec3, ∑ i : Fin 3, gradScalar3D (fun y => u s y i) x i = 0) (x v : Vec3) :
    VelTame (firstPart D χA χJ u θ z w' φ' s x) ∧ projInvariantsXV (firstPart D χA χJ u θ z w' φ' s) x v = 0 := by
  have hc : thermalHeatCapacity ≠ 0 := by unfold thermalHeatCapacity; norm_num
  have ew := fun k => (uniqueDiffOn_Icc ht s hs).eq_deriv _ ((h.curve_w k).hasDeriv hs x) (hz.velocity s hs x k)
  have eφ := (uniqueDiffOn_Icc ht s hs).eq_deriv _ (h.curve_φ.hasDeriv hs x) (hz.temperature s hs x)
  have tw := fun k => (h.curve_w k)
  choose Uw Uw' hUw using tw
  obtain ⟨_, _, hφ⟩ := h.curve_φ
  have dφ := (hφ.tower s hs).differentiableAt x
  have hfun : firstPart D χA χJ u θ z w' φ' s x = _ := funext fun v => firstPart_eq (θ := θ) hχ h hs x v
  unfold projInvariantsXV
  rw [hfun]
  refine ⟨orderOne_tame hχ _ _ _ _ _ _ _ _, projInvariants_orderOne hχ _ _ _ _ _ _ _ _ (hz.divergence_free s hs x)
    (fun m => ?_) (fun l i j => ((hUw i).tower s hs).grad_symm x j l) ?_ (fun k => ?_) ?_ v⟩
  · have h1 : (fun y => ∑ i : Fin 3, gradScalar3D (fun y => z.w s y i) y i) = fun _ => 0 :=
      funext fun y => hz.divergence_free s hs y
    have h2 : gradScalar3D (fun y => ∑ i : Fin 3, gradScalar3D (fun y => z.w s y i) y i) x m =
        ∑ i : Fin 3, gradScalar3D (fun y => gradScalar3D (fun y => z.w s y i) y i) x m := by
      have d := fun i => (((hUw i).tower s hs).grad i).differentiableAt x
      have d3 : DifferentiableAt ℝ (fun y => gradScalar3D (fun y => z.w s y 0) y 0 +
          gradScalar3D (fun y => z.w s y 1) y 1) x := (d 0).add (d 1)
      simp only [Fin.sum_univ_three]
      rw [gradScalar3D_add d3 (d 2), gradScalar3D_add (d 0) (d 1)]
    rw [← h2, h1, gradScalar3D_const]
  · have h1 : ∀ l : Fin 3, gradScalar3D (fun y => prodField u z.φ s y l) x l =
        u s x l * gradScalar3D (z.φ s) x l + z.φ s x * gradScalar3D (fun y => u s y l) x l :=
      fun l => gradScalar3D_mul (hu l x) dφ l
    have h2 := hdiv x
    simp only [h1]
    rw [eφ]
    simp only [laplacian3D, dot3, Fin.sum_univ_three] at h2 ⊢
    simp only [gradScalar3D] at h2 ⊢
    field_simp
    linear_combination (-(z.φ s x)) * h2
  · rw [ew k]
    simp only [laplacian3D, Fin.sum_univ_three]
    simp only [gradScalar3D]
    ring
  · rw [eφ]
    simp only [laplacian3D, Fin.sum_univ_three]
    simp only [gradScalar3D]
    ring

end OrderOne

end HardSphereFluctuations.Proofs.Fluctuation.ResidualAux
