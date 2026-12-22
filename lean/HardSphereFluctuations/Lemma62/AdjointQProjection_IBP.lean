-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.AdjointQProjection_Core
public import HardSphereFluctuations.Lemma62.AdjointQProjection_Rank
import Mathlib.Tactic

@[expose] public section

/-!
Integration by parts in `x` for the `HW W` inner product and the collision forms:
the first-order Sobolev pairing or form tested with `f` equals the zero-order one tested
with `(1 - Δ_x) f`.
-/

namespace HardSphereFluctuations.Lemma62.QProjection

open scoped BigOperators ENNReal Topology
open MeasureTheory Set Filter
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Spaces
open HardSphereFluctuations.Lemma62.Operators
open HardSphereFluctuations.Lemma62.H3 (CollT collM)

/-! ### Fubini with the space variable innermost -/

lemma phM_zero {F : Vec3 × Vec3 → ℝ} (hI : Integrable F phM) (h : ∀ v, ∫ x, F (x, v) = 0) :
    ∫ p, F p ∂phM = 0 := by
  rw [integral_prod_symm _ hI]
  simp [h]

lemma collM_zero {F : CollT → ℝ} (hI : Integrable F collM) (h : ∀ v q, ∫ x, F ((x, v), q) = 0) :
    ∫ t, F t ∂collM = 0 := by
  have := sfinite_sphere
  have hI' : Integrable F (phM.prod vsM) := hI
  change ∫ t, F t ∂(phM.prod vsM) = 0
  rw [integral_prod_symm _ hI']
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hI'.prod_left_ae] with q hq
  exact phM_zero hq fun v => h v q

lemma slice_contDiff (f : SmoothCore) (v : Vec3) : ContDiff ℝ 1 (fun x => f.fn (x, v)) :=
  f.contDiff.comp (by fun_prop)

lemma slice_compact (f : SmoothCore) (v : Vec3) : HasCompactSupport (fun x => f.fn (x, v)) := by
  refine HasCompactSupport.intro (f.compactSupport.isCompact.image continuous_fst) fun x hx => ?_
  exact image_eq_zero_of_notMem_tsupport fun hu => hx ⟨(x, v), hu, rfl⟩

lemma ibp_x0 {A k : Vec3 → ℝ} (hA : ContDiff ℝ 1 A) (hk : ContDiff ℝ 1 k)
    (hks : HasCompactSupport k) (e : Vec3) :
    ∫ x, (fderiv ℝ A x e * k x + A x * fderiv ℝ k x e) = 0 := by
  have hA' : Continuous fun x => fderiv ℝ A x e :=
    (hA.continuous_fderiv (by simp)).clm_apply continuous_const
  have hk' : Continuous fun x => fderiv ℝ k x e :=
    (hk.continuous_fderiv (by simp)).clm_apply continuous_const
  have hks' : HasCompactSupport fun x => fderiv ℝ k x e := hks.fderiv_apply (𝕜 := ℝ) e
  have i1 : Integrable (fun x => fderiv ℝ A x e * k x) volume :=
    (hA'.mul hk.continuous).integrable_of_hasCompactSupport hks.mul_left
  have i2 : Integrable (fun x => A x * fderiv ℝ k x e) volume :=
    (hA.continuous.mul hk').integrable_of_hasCompactSupport hks'.mul_left
  rw [integral_add i1 i2, ibp_x hA hk hks e, add_neg_cancel]

/-! ### The inner product -/

section
variable {W : Vec3 → ℝ} (hW : Continuous W) (hpos : ∀ v, 0 < W v)

include hpos in
lemma inner_ibp (j : Fin 3) (u : HW1 W hW) (k : SmoothCore) :
    inner ℝ (c0 hW (sE W hW k)) (cG hW j u) = -inner ℝ (cG hW j (sE W hW k)) (c0 hW u) := by
  have key : (innerSL ℝ (c0 hW (sE W hW k))).comp (cG hW j) =
      -(innerSL ℝ (cG hW j (sE W hW k))).comp (c0 hW) := by
    refine hw1_clm_ext _ _ fun f => ?_
    change inner ℝ (c0 hW (sE W hW k)) (cG hW j (sE W hW f)) =
      -inner ℝ (cG hW j (sE W hW k)) (c0 hW (sE W hW f))
    set Gf : Vec3 × Vec3 → ℝ := fun p => gradX (fun x v => f.fn (x, v)) j p.1 p.2 with hGf
    set Gk : Vec3 × Vec3 → ℝ := fun p => gradX (fun x v => k.fn (x, v)) j p.1 p.2 with hGk
    have hWc : Continuous fun p : Vec3 × Vec3 => W p.2 := hW.comp continuous_snd
    have i1 : Integrable (fun p : Vec3 × Vec3 => W p.2 * (k.fn p * Gf p)) phM :=
      (hWc.mul (k.contDiff.continuous.mul (f.gradX_continuous j))).integrable_of_hasCompactSupport
        (k.compactSupport.mul_right.mul_left)
    have i2 : Integrable (fun p : Vec3 × Vec3 => W p.2 * (Gk p * f.fn p)) phM :=
      (hWc.mul ((k.gradX_continuous j).mul f.contDiff.continuous)).integrable_of_hasCompactSupport
        ((k.gradX_hasCompactSupport j).mul_right.mul_left)
    have e1 : inner ℝ (c0 hW (sE W hW k)) (cG hW j (sE W hW f)) =
        ∫ p : Vec3 × Vec3, W p.2 * (k.fn p * Gf p) ∂phM := by
      rw [inner_HW hW hpos]
      refine integral_congr_ae ?_
      filter_upwards [c0_sE hW hpos k, cG_sE hW hpos f j] with p h1 h2
      rw [h1, h2]
    have e2 : inner ℝ (cG hW j (sE W hW k)) (c0 hW (sE W hW f)) =
        ∫ p : Vec3 × Vec3, W p.2 * (Gk p * f.fn p) ∂phM := by
      rw [inner_HW hW hpos]
      refine integral_congr_ae ?_
      filter_upwards [cG_sE hW hpos k j, c0_sE hW hpos f] with p h1 h2
      rw [h1, h2]
    rw [e1, e2, ← sub_eq_zero, sub_neg_eq_add, ← integral_add i1 i2]
    refine phM_zero (i1.add i2) fun v => ?_
    have h := ibp_x0 (slice_contDiff f v) (slice_contDiff k v) (slice_compact k v) (Pi.single j 1)
    have h2 : ∀ x, W v * (k.fn (x, v) * Gf (x, v)) + W v * (Gk (x, v) * f.fn (x, v)) =
        W v * (fderiv ℝ (fun x => f.fn (x, v)) x (Pi.single j 1) * k.fn (x, v) +
          f.fn (x, v) * fderiv ℝ (fun x => k.fn (x, v)) x (Pi.single j 1)) := fun x => by
      simp only [hGf, hGk, gradX]; ring
    simp only [h2]
    rw [integral_const_mul, h, mul_zero]
  exact congrArg (fun T => T u) key

include hpos in
/-- The `H_W^1` pairing with `f` is the `H_W` pairing with `(1 - Δ_x) f`. -/
lemma inner_sE_eq (u : HW1 W hW) (f : SmoothCore) (hf : ContDiff ℝ 2 f.fn) :
    inner ℝ u (sE W hW f) = inner ℝ (c0 hW u) (eL hW f hf) := by
  change inner ℝ u.1 (sE W hW f).1 = _
  rw [amb_inner]
  change inner ℝ (c0 hW u) (c0 hW (sE W hW f)) +
    ∑ j : Fin 3, inner ℝ (cG hW j u) (cG hW j (sE W hW f)) = _
  unfold eL
  rw [inner_sub_right, inner_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j _ => ?_)
  rw [cG_eq_c0 hW j f hf, real_inner_comm, inner_ibp hW hpos j u (dj j f hf), real_inner_comm]

end

/-! ### The collision forms -/

section
variable {W : Vec3 → ℝ} (hW : CollW W)

lemma pF_ibp {G : ℝ} {g g' : Vec3 → Vec3 → ℝ} (hg : GB G g) (hg' : GB G g') (j : Fin 3)
    (hgC : ∀ v, ContDiff ℝ 1 (fun x : Vec3 => g x v)) (hgg : ∀ x v, g' x v = gradX g j x v)
    (u : HW1 (fun v => collisionFreq v * W v) hW.nice.cont) (k : SmoothCore) :
    pF hW hg' (c0 _ u) (c0 _ (sE _ hW.nice.cont k)) + pF hW hg (cG _ j u) (c0 _ (sE _ hW.nice.cont k)) =
      -pF hW hg (c0 _ u) (cG _ j (sE _ hW.nice.cont k)) := by
  have hc := hW.nice.cont
  have hp := hW.nice.pos
  set z₀ := c0 hc (sE _ hc k) with hz₀
  set z₁ := cG hc j (sE _ hc k) with hz₁
  have key : ((pF hW hg').flip z₀).comp (c0 hc) + ((pF hW hg).flip z₀).comp (cG hc j) =
      -((pF hW hg).flip z₁).comp (c0 hc) := by
    refine hw1_clm_ext _ _ fun f => ?_
    change pF hW hg' (c0 hc (sE _ hc f)) z₀ + pF hW hg (cG hc j (sE _ hc f)) z₀ =
      -pF hW hg (c0 hc (sE _ hc f)) z₁
    obtain ⟨i1, e1⟩ := pF_eq hW hg' (U := fun x v => f.fn (x, v)) (V := fun x v => k.fn (x, v))
      (c0_sE hc hp f) (c0_sE hc hp k)
    obtain ⟨i2, e2⟩ := pF_eq hW hg (U := gradX (fun x v => f.fn (x, v)) j)
      (V := fun x v => k.fn (x, v)) (cG_sE hc hp f j) (c0_sE hc hp k)
    obtain ⟨i3, e3⟩ := pF_eq hW hg (U := fun x v => f.fn (x, v))
      (V := gradX (fun x v => k.fn (x, v)) j) (c0_sE hc hp f) (cG_sE hc hp k j)
    have i12 : Integrable (fun t => fW W g' (fun x v => f.fn (x, v)) (fun x v => k.fn (x, v)) t +
        fW W g (gradX (fun x v => f.fn (x, v)) j) (fun x v => k.fn (x, v)) t) collM := i1.add i2
    rw [e1, e2, e3, ← sub_eq_zero, sub_neg_eq_add, ← integral_add i1 i2, ← integral_add i12 i3]
    refine collM_zero (i12.add i3) fun v q => ?_
    set v' := postCollisionV v q.1 (WithLp.ofLp q.2.1) with hv'
    set w' := postCollisionVStar v q.1 (WithLp.ofLp q.2.1) with hw'
    set P : Vec3 → ℝ := fun x => f.fn (x, v') + f.fn (x, w') - f.fn (x, v) - f.fn (x, q.1) with hP
    have hPC : ContDiff ℝ 1 P := (((slice_contDiff f v').add (slice_contDiff f w')).sub
      (slice_contDiff f v)).sub (slice_contDiff f q.1)
    have hPD : ∀ x, HasFDerivAt P (dX f x v' + dX f x w' - dX f x v - dX f x q.1) x := fun x =>
      (((hasFDerivAt_core f x v').add (hasFDerivAt_core f x w')).sub (hasFDerivAt_core f x v)).sub
        (hasFDerivAt_core f x q.1)
    have hgD : ∀ x, HasFDerivAt (fun x => g x q.1) (fderiv ℝ (fun x => g x q.1) x) x := fun x =>
      ((hgC q.1).differentiable (by simp) x).hasFDerivAt
    have h := ibp_x0 ((hgC q.1).mul hPC) (slice_contDiff k v) (slice_compact k v) (Pi.single j 1)
    set C : ℝ := W v * (Bk ((0, v), q) * halfMaxwellian q.1) with hC
    have h2 : ∀ x, fW W g' (fun x v => f.fn (x, v)) (fun x v => k.fn (x, v)) ((x, v), q) +
        fW W g (gradX (fun x v => f.fn (x, v)) j) (fun x v => k.fn (x, v)) ((x, v), q) +
        fW W g (fun x v => f.fn (x, v)) (gradX (fun x v => k.fn (x, v)) j) ((x, v), q) =
        C * (fderiv ℝ (fun x => g x q.1 * P x) x (Pi.single j 1) * k.fn (x, v) +
          (g x q.1 * P x) * fderiv ℝ (fun x => k.fn (x, v)) x (Pi.single j 1)) := fun x => by
      have a1 : fderiv ℝ (fun x => g x q.1 * P x) x (Pi.single j 1) =
          g x q.1 * (dX f x v' (Pi.single j 1) + dX f x w' (Pi.single j 1) -
            dX f x v (Pi.single j 1) - dX f x q.1 (Pi.single j 1)) + P x * gradX g j x q.1 := by
        have a0 := ((hgD x).mul (hPD x)).fderiv
        change fderiv ℝ (fun x => g x q.1 * P x) x = _ at a0
        rw [a0]
        rfl
      have a2 : pdT (fun x v => f.fn (x, v)) ((x, v), q) = P x := rfl
      have a3 : pdT (gradX (fun x v => f.fn (x, v)) j) ((x, v), q) =
          dX f x v' (Pi.single j 1) + dX f x w' (Pi.single j 1) - dX f x v (Pi.single j 1) -
            dX f x q.1 (Pi.single j 1) := by
        simp only [pdT, pairDiff, gradX_core]
        rfl
      have a4 : Bk ((x, v), q) = Bk ((0, v), q) := rfl
      have a5 : fderiv ℝ (fun x => k.fn (x, v)) x (Pi.single j 1) =
        gradX (fun x v => k.fn (x, v)) j x v := rfl
      unfold fW
      rw [a1, a2, a3, a4, a5]
      simp only [hgg, hC]
      ring
    simp only [h2]
    rw [integral_const_mul]
    exact (congrArg (C * ·) h).trans (mul_zero C)
  exact congrArg (fun T => T u) key

lemma lF_ibp (j : Fin 3) (u : HW1 (fun v => collisionFreq v * W v) hW.nice.cont) (k : SmoothCore) :
    lF hW (cG _ j u) (c0 _ (sE _ hW.nice.cont k)) = -lF hW (c0 _ u) (cG _ j (sE _ hW.nice.cont k)) := by
  have hG : GB (Classical.choose gb_half) (fun _ : Vec3 => halfMaxwellian) :=
    Classical.choose_spec gb_half
  have h0 : GB (Classical.choose gb_half) (fun _ _ : Vec3 => (0 : ℝ)) :=
    ⟨measurable_const, fun x v => by simpa using hG.nn⟩
  have hgg : ∀ x v : Vec3, (fun _ _ : Vec3 => (0 : ℝ)) x v =
      gradX (fun _ : Vec3 => halfMaxwellian) j x v := fun x v =>
    (gradX_eq_of_hasFDerivAt (h := fun _ : Vec3 => halfMaxwellian)
      (hasFDerivAt_const (halfMaxwellian v) x) j).symm
  have h := pF_ibp hW hG h0 j (fun v => contDiff_const) hgg u k
  have hz : ∀ a b, pF hW h0 a b = 0 := fun a b => by
    rw [(pF_eq hW h0 (rep_self a) (rep_self b)).2]
    simp [fW]
  rw [hz, zero_add] at h
  rw [lF_apply, lF_apply, h]

lemma map_eL {W : Vec3 → ℝ} (hW : Continuous W) (T : HW W →L[ℝ] ℝ) (f : SmoothCore)
    (hf : ContDiff ℝ 2 f.fn) : T (eL hW f hf) =
      T (c0 hW (sE W hW f)) + ∑ j : Fin 3, -T (cG hW j (sE W hW (dj j f hf))) := by
  unfold eL
  rw [map_sub, map_sum, Finset.sum_neg_distrib, sub_eq_add_neg]

/-- The Sobolev form tested with `f` is the zero-order form tested with `(1 - Δ_x) f`. -/
lemma form0_sE_eq {G : ℝ} {g : Vec3 → Vec3 → ℝ} (κ : ℝ) (hg : GB G g) (hgj : ∀ j, GB G (gradX g j))
    (hgC : ∀ v, ContDiff ℝ 1 (fun x : Vec3 => g x v))
    (u : HW1 (fun v => collisionFreq v * W v) hW.nice.cont) (f : SmoothCore)
    (hf : ContDiff ℝ 2 f.fn) :
    form0 hW κ hg hgj u (sE _ hW.nice.cont f) =
      (κ ^ 2)⁻¹ * lF hW (c0 _ u) (eL hW.nice.cont f hf) -
        κ⁻¹ * pF hW hg (c0 _ u) (eL hW.nice.cont f hf) := by
  have hc := hW.nice.cont
  rw [form0_apply, map_eL hc (lF hW (c0 _ u)) f hf, map_eL hc (pF hW hg (c0 _ u)) f hf]
  refine congrArg₂ (· - ·) (congrArg _ (congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j _ => ?_)))
    (congrArg _ (congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j _ => ?_)))
  · exact lF_ibp hW j u (dj j f hf)
  · exact pF_ibp hW hg (hgj j) j hgC (fun _ _ => rfl) u (dj j f hf)

end

end HardSphereFluctuations.Lemma62.QProjection
