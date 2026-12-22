-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Cutoff.PairFields
public import HardSphereFluctuations.Proofs.Cutoff.Transport
public import HardSphereFluctuations.Proofs.Cutoff.Contraction
import HardSphereFluctuations.Proofs.Cutoff.Fields
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The equation of the difference on the whole interval

`h = F_R - H` solves `∂_t h + κ⁻¹ v · ∇h = κ⁻² (𝒬(H, h) + 𝒬(h, H) + 𝒬(h, h)) + S`, `h(0) = 0`. For a source of size `ε`
the solution exists on `[0, T]` and has size `C ε`. The space derivatives of `H` and `S` need only be bounded.
-/

namespace HardSphereFluctuations.Proofs.Cutoff

open scoped BigOperators
open MeasureTheory Set

/-- The right side of the equation is a field with continuous space derivatives. -/
lemma isSpaceC1_src {T B : ℝ} (κ : ℝ) {H S h : Field} {dH dS dh : Fin 3 → Field} (hH : IsSpaceC1 T H dH)
    (hS : IsSpaceC1 T S dS) (hh : IsSpaceC1 T h dh)
    (hbH : ∀ t ∈ Icc 0 T, ∀ x v : Vec3, |H t x v| ≤ B * gauss (1 / 10) v)
    (hbdH : ∀ i, ∀ t ∈ Icc 0 T, ∀ x v : Vec3, |dH i t x v| ≤ B * gauss (1 / 10) v)
    (hbh : ∀ t ∈ Icc 0 T, ∀ x v : Vec3, |h t x v| ≤ B * gauss (1 / 10) v)
    (hbdh : ∀ i, ∀ t ∈ Icc 0 T, ∀ x v : Vec3, |dh i t x v| ≤ B * gauss (1 / 10) v) :
    IsSpaceC1 T (src κ H S h) (dsrc κ H dH dS h dh) :=
  ((((isSpaceC1_pair hH hh hbH hbh hbdH hbdh).add (isSpaceC1_pair hh hH hbh hbH hbdh hbdH)).add
    (isSpaceC1_pair hh hh hbh hbh hbdh hbdh)).const_mul (κ ^ 2)⁻¹).add hS

section Estimates

variable {T lam Cc : ℝ} (hT : 0 < T) (hlam : 0 ≤ lam)
  (hCc : ∀ α : ℝ, 1 / 10 ≤ α → ∀ f g : Vec3 → ℝ, ∀ B₁ B₂ : ℝ,
    (∀ w, |f w| ≤ B₁ * gauss α w) → (∀ w, |g w| ≤ B₂ * gauss α w) → ∀ v : Vec3,
      |pairIntegral f g v| ≤ Cc * (B₁ * B₂) * (weightM v * gauss α v)) (hCc0 : 0 ≤ Cc)

include hT hCc in
/-- A fixed Gaussian factor and a factor with the weight. -/
lemma pair_le_background {t : ℝ} (ht : t ∈ Icc 0 T) {f g : Vec3 → ℝ} {a b : ℝ}
    (hf : ∀ w, |f w| ≤ a * gauss (1 / 4) w) (hg : ∀ w, |g w| ≤ b * wt T lam t w) (v : Vec3) :
    |pairIntegral f g v| ≤ Cc * (a * b) * (weightM v * wt T lam t v) ∧
      |pairIntegral g f v| ≤ Cc * (a * b) * (weightM v * wt T lam t v) := by
  obtain ⟨hα, hα'⟩ := expo_mem hT ht
  have ha := const_nonneg_of_bound hf
  have hf' : ∀ w, |f w| ≤ a * gauss (expo T t) w := fun w =>
    (hf w).trans (mul_le_mul_of_nonneg_left (gauss_anti (by linarith) w) ha)
  have hg' : ∀ w, |g w| ≤ b * Real.exp (lam * t) * gauss (expo T t) w := fun w =>
    (hg w).trans (le_of_eq (by unfold wt; ring))
  refine ⟨(hCc _ hα _ _ _ _ hf' hg' v).trans (le_of_eq ?_), (hCc _ hα _ _ _ _ hg' hf' v).trans (le_of_eq ?_)⟩ <;>
  · unfold wt; ring

include hT hlam hCc hCc0 in
/-- Two factors with the weight. The surplus `e^{λ t}` is at most `e^{λ T}`. -/
lemma pair_le_weight {t : ℝ} (ht : t ∈ Icc 0 T) {f g : Vec3 → ℝ} {a b : ℝ}
    (hf : ∀ w, |f w| ≤ a * wt T lam t w) (hg : ∀ w, |g w| ≤ b * wt T lam t w) (v : Vec3) :
    |pairIntegral f g v| ≤ Cc * (a * b * Real.exp (lam * T)) * (weightM v * wt T lam t v) := by
  obtain ⟨hα, hα'⟩ := expo_mem hT ht
  have h1 : ∀ {u : Vec3 → ℝ} {c : ℝ}, (∀ w, |u w| ≤ c * wt T lam t w) →
      0 ≤ c ∧ ∀ w, |u w| ≤ c * Real.exp (lam * t) * gauss (expo T t) w := fun {u c} hu =>
    ⟨(mul_nonneg_iff_of_pos_right (wt_pos T lam t 0)).mp ((abs_nonneg _).trans (hu 0)),
      fun w => (hu w).trans (le_of_eq (by unfold wt; ring))⟩
  obtain ⟨ha, hf'⟩ := h1 hf
  obtain ⟨hb, hg'⟩ := h1 hg
  refine (hCc _ hα _ _ _ _ hf' hg' v).trans ?_
  have hE : Real.exp (lam * t) ≤ Real.exp (lam * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hlam)
  have hw : 0 ≤ Cc * (a * b) * (weightM v * wt T lam t v) :=
    mul_nonneg (mul_nonneg hCc0 (mul_nonneg ha hb)) (mul_pos (weightM_pos v) (wt_pos _ _ _ _)).le
  calc Cc * (a * Real.exp (lam * t) * (b * Real.exp (lam * t))) * (weightM v * gauss (expo T t) v)
      = Cc * (a * b) * (weightM v * wt T lam t v) * Real.exp (lam * t) := by unfold wt; ring
    _ ≤ Cc * (a * b) * (weightM v * wt T lam t v) * Real.exp (lam * T) := mul_le_mul_of_nonneg_left hE hw
    _ = _ := by ring

end Estimates

/-- The solution of the equation of the difference. The constants `r₀` and `C` depend on `κ`, `T` and the bound `A` of
`H` and `∇H`, not on the bound `D` of `∇S`. -/
theorem exists_perturbation {κ T A : ℝ} (hκ : 0 < κ) (hT : 0 < T) (hA : 0 ≤ A) :
    ∃ r₀ C : ℝ, 0 < r₀ ∧ 0 ≤ C ∧ ∀ ε D : ℝ, 0 < ε → ε ≤ r₀ → 0 ≤ D →
      ∀ (H S : Field) (dH dS : Fin 3 → Field), IsSpaceC1 T H dH → IsSpaceC1 T S dS →
      (∀ t ∈ Icc 0 T, ∀ x v : Vec3, |H t x v| ≤ A * gauss (1 / 4) v ∧ ∀ i, |dH i t x v| ≤ A * gauss (1 / 4) v) →
      (∀ t ∈ Icc 0 T, ∀ x v : Vec3, |S t x v| ≤ ε * (weightM v * gauss (1 / 5) v) ∧
        ∀ i, |dS i t x v| ≤ D * (weightM v * gauss (1 / 5) v)) →
      ∃ (h : Field) (dh : Fin 3 → Field), IsSpaceC1 T h dh ∧ JointCont T (src κ H S h) ∧
        (∀ x v : Vec3, h 0 x v = 0) ∧
        (∀ t ∈ Icc 0 T, ∀ x v : Vec3, |h t x v| ≤ C * ε * gauss (1 / 10) v) ∧
        ∀ t ∈ Icc 0 T, ∀ x v : Vec3, HasDerivWithinAt (fun r => h r x v)
          (src κ H S h t x v - κ⁻¹ * dot3 v (fun i => dh i t x v)) (Icc 0 T) t := by
  obtain ⟨Cc, hCc0, hCc⟩ := pair_bound
  set K₀ : ℝ := (κ ^ 2)⁻¹ * Cc with hK₀
  have hκ2 : 0 < (κ ^ 2)⁻¹ := by positivity
  have hK₀0 : 0 ≤ K₀ := mul_nonneg hκ2.le hCc0
  set θ : ℝ := 1 / (16 * (K₀ * A) + 1) with hθdef
  have hden : 0 < 16 * (K₀ * A) + 1 := by positivity
  have hθ : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 := (div_le_one hden).mpr (by linarith [mul_nonneg hK₀0 hA])
  have hθA : θ * (16 * (K₀ * A)) ≤ 1 := by
    rw [hθdef, one_div, inv_mul_le_iff₀ hden]; linarith
  obtain ⟨lam, hlam, hgain⟩ := duhamel_weight_bound hT hθ
  set L : ℝ := Real.exp (lam * T) with hL
  have hL0 : 0 < L := Real.exp_pos _
  refine ⟨1 / (32 * (K₀ * L) + 1), 2 * L, by positivity, by positivity,
    fun ε D hε hεr hD H S dH dS hH hS hbH hbS => ?_⟩
  have hεL : 32 * (K₀ * L) * ε ≤ 1 := by
    have h1 := (le_div_iff₀ (by positivity)).mp hεr
    linarith
  set r : ℝ := 2 * ε with hr
  have hr0 : 0 < r := by positivity
  set η : ℝ := min 1 (ε / (D + 1)) with hηdef
  have hη : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηD : η * D ≤ ε := by
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < D + 1)).mp (min_le_right 1 (ε / (D + 1)))
    linarith
  have hηinv : 1 ≤ η⁻¹ := (one_le_inv₀ hη).mpr hη1
  have hηi0 : 0 < η⁻¹ := inv_pos.mpr hη
  set W : ℝ → Vec3 → ℝ := fun t v => wt T lam t v with hW
  -- small constants
  have hs1 : θ * (4 * (K₀ * A)) ≤ 1 / 4 := by linarith
  have hs2 : θ * (4 * (K₀ * (r * L))) ≤ 1 / 4 := by
    have h1 : 4 * (K₀ * (r * L)) ≤ 1 / 4 := by rw [hr]; linarith
    have h2 : 0 ≤ 4 * (K₀ * (r * L)) := by positivity
    calc θ * (4 * (K₀ * (r * L))) ≤ 1 * (4 * (K₀ * (r * L))) := mul_le_mul_of_nonneg_right hθ1 h2
      _ ≤ 1 / 4 := by linarith
  -- bounds of elements of the ball
  have hball : ∀ {δ : ℝ} {h : Field} {dh : Fin 3 → Field}, InBall T η δ W h dh → ∀ t ∈ Icc 0 T, ∀ x : Vec3,
      (∀ w, |h t x w| ≤ δ * wt T lam t w) ∧ ∀ i w, |dh i t x w| ≤ η⁻¹ * δ * wt T lam t w :=
    fun {δ h dh} hb t ht x => ⟨fun w => (hb t ht x w).1, fun i w => by
      rw [mul_assoc]; exact (le_inv_mul_iff₀ hη).mpr ((hb t ht x w).2 i)⟩
  have hball10 : ∀ {h : Field} {dh : Fin 3 → Field}, InBall T η r W h dh → ∀ t ∈ Icc 0 T, ∀ x w : Vec3,
      |h t x w| ≤ (A + η⁻¹ * r * L) * gauss (1 / 10) w ∧ ∀ i, |dh i t x w| ≤ (A + η⁻¹ * r * L) * gauss (1 / 10) w :=
    fun {h dh} hb t ht x w => by
      obtain ⟨h1, h2⟩ := hball hb t ht x
      have h3 := wt_le_gauss hT hlam ht w
      have h4 : η⁻¹ * r * wt T lam t w ≤ (A + η⁻¹ * r * L) * gauss (1 / 10) w := by
        have h5 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ η⁻¹ * r by positivity)
        have h6 := mul_nonneg hA (gauss_pos (1 / 10) w).le
        linarith
      have h7 : r * wt T lam t w ≤ η⁻¹ * r * wt T lam t w := by
        have h8 := mul_le_mul_of_nonneg_right hηinv (mul_pos hr0 (wt_pos T lam t w)).le
        linarith
      exact ⟨(h1 w).trans (h7.trans h4), fun i => (h2 i w).trans h4⟩
  have hH10 : ∀ t ∈ Icc 0 T, ∀ x w : Vec3, |H t x w| ≤ (A + η⁻¹ * r * L) * gauss (1 / 10) w ∧
      ∀ i, |dH i t x w| ≤ (A + η⁻¹ * r * L) * gauss (1 / 10) w := fun t ht x w => by
    have h1 : A * gauss (1 / 4) w ≤ (A + η⁻¹ * r * L) * gauss (1 / 10) w :=
      mul_le_mul (by linarith [show 0 ≤ η⁻¹ * r * L by positivity]) (gauss_anti (by norm_num) w)
        (gauss_pos _ _).le (by positivity)
    exact ⟨((hbH t ht x w).1).trans h1, fun i => ((hbH t ht x w).2 i).trans h1⟩
  have hsrcC1 : ∀ {h : Field} {dh : Fin 3 → Field}, IsSpaceC1 T h dh → InBall T η r W h dh →
      IsSpaceC1 T (src κ H S h) (dsrc κ H dH dS h dh) := fun {h dh} hh hb =>
    isSpaceC1_src κ hH hS hh (fun t ht x v => (hH10 t ht x v).1) (fun i t ht x v => (hH10 t ht x v).2 i)
      (fun t ht x v => (hball10 hb t ht x v).1) (fun i t ht x v => (hball10 hb t ht x v).2 i)
  -- the sources have the weight
  have hSwt : ∀ t ∈ Icc 0 T, ∀ x v : Vec3, |S t x v| ≤ ε * (weightM v * wt T lam t v) ∧
      ∀ i, |dS i t x v| ≤ η⁻¹ * ε * (weightM v * wt T lam t v) := fun t ht x v => by
    have h1 := mul_le_mul_of_nonneg_left (gauss_le_wt hT hlam ht v) (weightM_pos v).le
    have h2 : D ≤ η⁻¹ * ε := (le_inv_mul_iff₀ hη).mpr hηD
    have h3 := (mul_pos (weightM_pos v) (gauss_pos (1 / 5) v)).le
    exact ⟨((hbS t ht x v).1).trans (mul_le_mul_of_nonneg_left h1 hε.le),
      fun i => ((hbS t ht x v).2 i).trans (mul_le_mul h2 h1 h3 (by positivity))⟩
  -- the difference of two sources
  have hG : ∀ {h : Field} {dh : Fin 3 → Field}, IsSpaceC1 T h dh → InBall T η r W h dh → ∀ t ∈ Icc 0 T, ∀ x : Vec3,
      IsGauss (h t x) ∧ ∀ i, IsGauss (dh i t x) := fun {h dh} hh hb t ht x =>
    ⟨⟨hh.cont.continuous_velocity ht x, _, fun w => (hball10 hb t ht x w).1⟩,
      fun i => ⟨(hh.cont_grad i).continuous_velocity ht x, _, fun w => (hball10 hb t ht x w).2 i⟩⟩
  have hGH : ∀ t ∈ Icc 0 T, ∀ x : Vec3, IsGauss (H t x) ∧ ∀ i, IsGauss (dH i t x) := fun t ht x =>
    ⟨⟨hH.cont.continuous_velocity ht x, _, fun w => (hH10 t ht x w).1⟩,
      fun i => ⟨(hH.cont_grad i).continuous_velocity ht x, _, fun w => (hH10 t ht x w).2 i⟩⟩
  have hLip : ∀ {h g : Field} {dh dg : Fin 3 → Field}, IsSpaceC1 T h dh → InBall T η r W h dh →
      IsSpaceC1 T g dg → InBall T η r W g dg → ∀ {δ : ℝ}, 0 ≤ δ →
      InBall T η δ W (fun t x v => h t x v - g t x v) (fun i t x v => dh i t x v - dg i t x v) →
      ∀ t ∈ Icc 0 T, ∀ x v : Vec3,
        |src κ H S h t x v - src κ H S g t x v| ≤
          (4 * (K₀ * A) + 4 * (K₀ * (r * L))) * δ * (weightM v * wt T lam t v) ∧
        ∀ i, |dsrc κ H dH dS h dh i t x v - dsrc κ H dH dS g dg i t x v| ≤
          η⁻¹ * ((4 * (K₀ * A) + 4 * (K₀ * (r * L))) * δ) * (weightM v * wt T lam t v) := by
    intro h g dh dg hh hbh hg hbg δ hδ hd t ht x v
    obtain ⟨h1, h2⟩ := hball hbh t ht x
    obtain ⟨g1, g2⟩ := hball hbg t ht x
    obtain ⟨d1, d2⟩ := hball hd t ht x
    obtain ⟨Gh, Gdh⟩ := hG hh hbh t ht x
    obtain ⟨Gg, Gdg⟩ := hG hg hbg t ht x
    obtain ⟨GH, GdH⟩ := hGH t ht x
    have b1 := fun w => (hbH t ht x w).1
    have b2 := fun i w => (hbH t ht x w).2 i
    set ω : ℝ := weightM v * wt T lam t v with hω
    have hω0 : 0 ≤ ω := (mul_pos (weightM_pos v) (wt_pos _ _ _ _)).le
    constructor
    · have e : src κ H S h t x v - src κ H S g t x v = (κ ^ 2)⁻¹ *
          (pairIntegral (H t x) (fun w => h t x w - g t x w) v + pairIntegral (fun w => h t x w - g t x w) (H t x) v +
            (pairIntegral (fun w => h t x w - g t x w) (h t x) v +
              pairIntegral (g t x) (fun w => h t x w - g t x w) v)) := by
        rw [Gh.pair_sub_right Gg GH, Gh.pair_sub_left Gg GH, Gh.pair_sub_left Gg Gh, Gh.pair_sub_right Gg Gg]
        unfold src
        ring
      obtain ⟨p1, p2⟩ := pair_le_background hT hCc ht b1 d1 v
      have p3 := pair_le_weight hT hlam hCc hCc0 ht d1 h1 v
      have p4 := pair_le_weight hT hlam hCc hCc0 ht g1 d1 v
      rw [e, abs_mul, abs_of_pos hκ2]
      have p5 := (abs_add_three _ _ _).trans (add_le_add (add_le_add p1 p2) ((abs_add_le _ _).trans (add_le_add p3 p4)))
      refine (mul_le_mul_of_nonneg_left p5 hκ2.le).trans ?_
      have e2 : (κ ^ 2)⁻¹ * (Cc * (A * δ) * ω + Cc * (A * δ) * ω + (Cc * (δ * r * L) * ω + Cc * (r * δ * L) * ω)) =
          (2 * (K₀ * A) + 2 * (K₀ * (r * L))) * δ * ω := by rw [hK₀]; ring
      have h3 : 0 ≤ (2 * (K₀ * A) + 2 * (K₀ * (r * L))) * δ * ω := by positivity
      refine (le_of_eq e2).trans ?_
      linarith
    · intro i
      have e : dsrc κ H dH dS h dh i t x v - dsrc κ H dH dS g dg i t x v = (κ ^ 2)⁻¹ *
          (((pairIntegral (dH i t x) (fun w => h t x w - g t x w) v +
              pairIntegral (H t x) (fun w => dh i t x w - dg i t x w) v) +
            (pairIntegral (fun w => dh i t x w - dg i t x w) (H t x) v +
              pairIntegral (fun w => h t x w - g t x w) (dH i t x) v)) +
            ((pairIntegral (fun w => dh i t x w - dg i t x w) (h t x) v +
              pairIntegral (dg i t x) (fun w => h t x w - g t x w) v) +
            (pairIntegral (fun w => h t x w - g t x w) (dh i t x) v +
              pairIntegral (g t x) (fun w => dh i t x w - dg i t x w) v))) := by
        rw [Gh.pair_sub_right Gg (GdH i), (Gdh i).pair_sub_right (Gdg i) GH, (Gdh i).pair_sub_left (Gdg i) GH,
          Gh.pair_sub_left Gg (GdH i), (Gdh i).pair_sub_left (Gdg i) Gh, Gh.pair_sub_right Gg (Gdg i),
          Gh.pair_sub_left Gg (Gdh i), (Gdh i).pair_sub_right (Gdg i) Gg]
        unfold dsrc
        ring
      obtain ⟨p1, p2⟩ := pair_le_background hT hCc ht (b2 i) d1 v
      obtain ⟨p3, p4⟩ := pair_le_background hT hCc ht b1 (d2 i) v
      have p5 := pair_le_weight hT hlam hCc hCc0 ht (d2 i) h1 v
      have p6 := pair_le_weight hT hlam hCc hCc0 ht (g2 i) d1 v
      have p7 := pair_le_weight hT hlam hCc hCc0 ht d1 (h2 i) v
      have p8 := pair_le_weight hT hlam hCc hCc0 ht g1 (d2 i) v
      rw [e, abs_mul, abs_of_pos hκ2]
      have p9 := (abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add p1 p3))
          ((abs_add_le _ _).trans (add_le_add p4 p2))))
        ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add p5 p6))
          ((abs_add_le _ _).trans (add_le_add p7 p8)))))
      refine (mul_le_mul_of_nonneg_left p9 hκ2.le).trans ?_
      have h3 : 0 ≤ K₀ * A * δ * ω := by positivity
      have h4 : K₀ * A * δ * ω ≤ η⁻¹ * (K₀ * A * δ * ω) := le_mul_of_one_le_left h3 hηinv
      rw [← hω]
      have e2 : (κ ^ 2)⁻¹ * (Cc * (A * δ) * ω + Cc * (A * (η⁻¹ * δ)) * ω +
          (Cc * (A * (η⁻¹ * δ)) * ω + Cc * (A * δ) * ω) +
          (Cc * (η⁻¹ * δ * r * L) * ω + Cc * (η⁻¹ * r * δ * L) * ω +
            (Cc * (δ * (η⁻¹ * r) * L) * ω + Cc * (r * (η⁻¹ * δ) * L) * ω))) =
          2 * (K₀ * A * δ * ω) + 2 * (η⁻¹ * (K₀ * A * δ * ω)) + 4 * (η⁻¹ * (K₀ * (r * L) * δ * ω)) := by
        rw [hK₀]; ring
      refine (le_of_eq e2).trans ?_
      linarith
  -- the source at zero
  have hzero : InBall T η r W (fun _ _ _ => 0) (fun _ _ _ _ => 0) := fun t ht x v => by
    have h1 : 0 ≤ r * W t v := (mul_pos hr0 (wt_pos _ _ _ _)).le
    simpa using h1
  have hsrc0 : ∀ t x v, src κ H S (fun _ _ _ => 0) t x v = S t x v := fun t x v => by
    simp [src, pairIntegral, pairIntegrand]
  have hdsrc0 : ∀ i t x v, dsrc κ H dH dS (fun _ _ _ => 0) (fun _ _ _ _ => 0) i t x v = dS i t x v :=
    fun i t x v => by simp [dsrc, pairIntegral, pairIntegrand]
  -- the fixed point
  obtain ⟨h, dh, hh, hb, hfix⟩ := exists_c1_fixedPoint (T := T) (η := η) (r := r) (W₀ := L) (W := W) hη hr0.le
    (fun t ht v => ⟨(wt_pos _ _ _ _).le, (wt_le_gauss hT hlam ht v).trans
      (mul_le_of_le_one_right hL0.le (gauss_le_one (by norm_num) v))⟩)
    (N := fun h => duhamel κ (src κ H S h)) (dN := fun h dh i => duhamel κ (dsrc κ H dH dS h dh i))
    (fun h dh hh hb => by
      refine ⟨isSpaceC1_duhamel hT (hsrcC1 hh hb), fun t ht x v => ?_⟩
      have hdiff : InBall T η r W (fun t x v => h t x v - (fun _ _ _ => 0 : Field) t x v)
          (fun i t x v => dh i t x v - (fun _ _ _ _ => 0 : Fin 3 → Field) i t x v) := by
        simpa only [sub_zero] using hb
      have hlip := hLip hh hb (isSpaceC1_zero T) hzero hr0.le hdiff
      set c := 4 * (K₀ * A) + 4 * (K₀ * (r * L)) with hc
      have hc0 : 0 ≤ c := by positivity
      have hθc : θ * c ≤ 1 / 2 := by rw [hc, mul_add]; linarith
      have hθN : θ * (c * r + ε) ≤ r := by
        have h1 := mul_le_mul_of_nonneg_right hθc hr0.le
        have h2 := mul_le_mul_of_nonneg_right hθ1 hε.le
        rw [hr] at h1 ⊢
        linarith
      have hw := (wt_pos T lam t v).le
      constructor
      · have h1 := hgain κ (src κ H S h) (c * r + ε) (by positivity) (fun s hs y w => by
          have h2 := (hlip s hs y w).1
          rw [hsrc0] at h2
          have h3 := (hSwt s hs y w).1
          have h4 : |src κ H S h s y w| ≤ |src κ H S h s y w - S s y w| + |S s y w| := by
            simpa using abs_add_le (src κ H S h s y w - S s y w) (S s y w)
          linarith) t ht x v
        exact h1.trans (mul_le_mul_of_nonneg_right hθN hw)
      · intro i
        have h1 := hgain κ (dsrc κ H dH dS h dh i) (η⁻¹ * (c * r + ε)) (by positivity) (fun s hs y w => by
          have h2 := (hlip s hs y w).2 i
          rw [hdsrc0] at h2
          have h3 := (hSwt s hs y w).2 i
          have h4 : |dsrc κ H dH dS h dh i s y w| ≤ |dsrc κ H dH dS h dh i s y w - dS i s y w| + |dS i s y w| := by
            simpa using abs_add_le (dsrc κ H dH dS h dh i s y w - dS i s y w) (dS i s y w)
          linarith) t ht x v
        refine (le_inv_mul_iff₀ hη).mp (h1.trans ?_)
        have h5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hθN hw) hηi0.le
        refine le_trans (le_of_eq ?_) h5
        ring)
    (fun h dh g dg hh hbh hg hbg δ hδ hd t ht x v => by
      have hlip := hLip hh hbh hg hbg hδ hd
      have C1 := hsrcC1 hh hbh
      have C2 := hsrcC1 hg hbg
      set c := 4 * (K₀ * A) + 4 * (K₀ * (r * L)) with hc
      have hc0 : 0 ≤ c := by positivity
      have hθc : θ * c ≤ 1 / 2 := by rw [hc, mul_add]; linarith
      have hθN : θ * (c * δ) ≤ δ / 2 := by
        have h1 := mul_le_mul_of_nonneg_right hθc hδ
        linarith
      have hw := (wt_pos T lam t v).le
      constructor
      · have h1 := hgain κ (fun s y w => src κ H S h s y w - src κ H S g s y w) (c * δ) (by positivity)
          (fun s hs y w => (hlip s hs y w).1) t ht x v
        rw [duhamel_sub C1.cont C2.cont t ht x v] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right hθN hw)
      · intro i
        have h1 := hgain κ (fun s y w => dsrc κ H dH dS h dh i s y w - dsrc κ H dH dS g dg i s y w)
          (η⁻¹ * (c * δ)) (by positivity) (fun s hs y w => (hlip s hs y w).2 i) t ht x v
        rw [duhamel_sub (C1.cont_grad i) (C2.cont_grad i) t ht x v] at h1
        refine (le_inv_mul_iff₀ hη).mp (h1.trans ?_)
        have h5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hθN hw) hηi0.le
        refine le_trans (le_of_eq ?_) h5
        ring)
  have hsC1 := hsrcC1 hh hb
  have hJ := isSpaceC1_duhamel (κ := κ) hT hsC1
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  refine ⟨h, dh, hh, hsC1.cont, fun x v => ?_, fun t ht x v => ?_, fun t ht x v => ?_⟩
  · rw [← hfix 0 h0T x v]
    exact intervalIntegral.integral_same
  · refine ((hb t ht x v).1).trans ((mul_le_mul_of_nonneg_left (wt_le_gauss hT hlam ht v) hr0.le).trans (le_of_eq ?_))
    rw [hr]; ring
  · have hgr : (fun i => dh i t x v) = fun i => duhamel κ (dsrc κ H dH dS h dh i) t x v := funext fun i =>
      hh.grad_unique hJ (fun s hs y w => (hfix s hs y w).symm) ht x v i
    rw [hgr]
    exact (duhamel_equation hT hsC1 t ht x v).congr (fun s hs => (hfix s hs x v).symm) (hfix t ht x v).symm

end HardSphereFluctuations.Proofs.Cutoff
