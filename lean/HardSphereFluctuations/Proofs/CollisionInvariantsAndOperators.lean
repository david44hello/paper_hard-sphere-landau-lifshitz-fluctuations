-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.CoreSpaces
public import HardSphereFluctuations.Defs.AnalysisCore
public import HardSphereFluctuations.Defs.PaperInterfaces
import HardSphereFluctuations.Proofs.CarlemanAndSpeed
import HardSphereFluctuations.Proofs.CarlemanCompact
import HardSphereFluctuations.Proofs.OperatorAndBackground
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace HardSphereFluctuations.Proofs

open scoped BigOperators
open Filter Topology MeasureTheory

/-! ### Collision invariants on `ℝ³` -/

/-- A continuous additive function `ψ : ℝ → ℝ` is linear: `ψ t = t * ψ 1`. -/
private lemma continuous_additive_eq_mul (ψ : ℝ → ℝ) (hCont : Continuous ψ)
    (hAdd : ∀ x y : ℝ, ψ (x + y) = ψ x + ψ y) :
    ∀ t : ℝ, ψ t = t * ψ 1 := by
  have hZero : ψ 0 = 0 := by
    have := hAdd 0 0; rw [add_zero] at this; linarith
  have hNeg : ∀ x : ℝ, ψ (-x) = -ψ x := fun x => by
    have := hAdd x (-x); rw [add_neg_cancel, hZero] at this; linarith
  have hNat : ∀ n : ℕ, ∀ x : ℝ, ψ ((n : ℝ) * x) = (n : ℝ) * ψ x := by
    intro n x
    induction n with
    | zero => simp [hZero]
    | succ k ih =>
      push_cast
      rw [add_mul, one_mul, hAdd, ih]
      ring
  have hInt : ∀ z : ℤ, ∀ x : ℝ, ψ ((z : ℝ) * x) = (z : ℝ) * ψ x := by
    intro z x
    cases z with
    | ofNat n => simpa using hNat n x
    | negSucc n =>
      have h1 : (Int.negSucc n : ℝ) * x = -(((n + 1 : ℕ) : ℝ) * x) := by push_cast; ring
      have h2 : (Int.negSucc n : ℝ) * ψ x = -(((n + 1 : ℕ) : ℝ) * ψ x) := by push_cast; ring
      rw [h1, hNeg, hNat, h2]
  have hRat : ∀ q : ℚ, ψ (q : ℝ) = (q : ℝ) * ψ 1 := by
    intro q
    have hdenPos : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast q.pos
    have hmul : (q.den : ℝ) * ψ (q : ℝ) = (q.num : ℝ) * ψ 1 := by
      rw [← hNat q.den (q : ℝ)]
      have hq : (q.den : ℝ) * (q : ℝ) = (q.num : ℝ) * 1 := by
        rw [Rat.cast_def, mul_one]; field_simp [hdenPos.ne']
      rw [hq, hInt q.num 1]
    have : ψ (q : ℝ) = ((q.num : ℝ) / (q.den : ℝ)) * ψ 1 := by
      field_simp [hdenPos.ne']
      linarith
    simpa [Rat.cast_def] using this
  have hEq : ψ = fun t : ℝ => t * ψ 1 := by
    refine Rat.denseRange_cast.equalizer hCont (continuous_id.mul continuous_const) ?_
    funext q
    exact hRat q
  intro t
  exact congrFun hEq t

/-- A continuous function on `[0, ∞)` that is additive and has `φ 0 = 0` is linear: `φ t = t * φ 1` for `t ≥ 0`. -/
private lemma continuous_additive_nonneg_eq_mul (φ : ℝ → ℝ)
    (hCont : ContinuousOn φ (Set.Ici 0))
    (hZero : φ 0 = 0)
    (hAdd : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → φ (a + b) = φ a + φ b) :
    ∀ t : ℝ, 0 ≤ t → φ t = t * φ 1 := by
  let ψ : ℝ → ℝ := fun t => if 0 ≤ t then φ t else -φ (-t)
  have hψNeg : ∀ t : ℝ, ψ (-t) = -ψ t := by
    intro t
    by_cases ht : 0 ≤ t
    · by_cases ht0 : t = 0
      · subst ht0; simp [ψ, hZero]
      · have hpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
        simp [ψ, ht, not_le.mpr (neg_lt_zero.mpr hpos)]
    · have hneg : t < 0 := lt_of_not_ge ht
      simp [ψ, ht, (neg_pos.mpr hneg).le]
  have hψAdd : ∀ x y : ℝ, ψ (x + y) = ψ x + ψ y := by
    have hAux : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ψ (a - b) = φ a - φ b := by
      intro a b ha hb
      by_cases hab : b ≤ a
      · have h1 : 0 ≤ a - b := sub_nonneg.mpr hab
        simp only [ψ, h1, ↓reduceIte]
        have := hAdd (a - b) b h1 hb
        rw [sub_add_cancel] at this
        linarith
      · have h1 : ¬ 0 ≤ a - b := by linarith
        have h2 : 0 ≤ b - a := by linarith
        simp only [ψ, h1, ↓reduceIte, neg_sub]
        have := hAdd (b - a) a h2 ha
        rw [sub_add_cancel] at this
        linarith
    intro x y
    by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
    · have hxy : 0 ≤ x + y := add_nonneg hx hy
      simp only [ψ, hx, hy, hxy, ↓reduceIte]
      exact hAdd x y hx hy
    · have hy' : 0 ≤ -y := by linarith
      have h1 : x + y = x - (-y) := by ring
      rw [h1, hAux x (-y) hx hy']
      simp [ψ, hx, hy]; ring
    · have hx' : 0 ≤ -x := by linarith
      have h1 : x + y = y - (-x) := by ring
      rw [h1, hAux y (-x) hy hx']
      simp [ψ, hx, hy]; ring
    · have hx' : 0 ≤ -x := by linarith
      have hy' : 0 ≤ -y := by linarith
      have hxy : ¬ 0 ≤ x + y := by linarith
      simp only [ψ, hx, hy, hxy, ↓reduceIte]
      have h1 : -(x + y) = (-x) + (-y) := by ring
      rw [h1, hAdd (-x) (-y) hx' hy']
      ring
  have hψCont : Continuous ψ := by
    rw [continuous_iff_continuousAt]
    intro x
    have hSub : (Set.Ici (0 : ℝ)) ∪ (Set.Iic (0 : ℝ)) = Set.univ := by
      ext t; simp
    have hC1 : ContinuousOn ψ (Set.Ici 0) :=
      hCont.congr fun t ht => by simp [ψ, Set.mem_Ici.mp ht]
    have hC2 : ContinuousOn ψ (Set.Iic 0) := by
      have hNegMap : ContinuousOn (fun t : ℝ => -φ (-t)) (Set.Iic 0) :=
        (hCont.comp continuous_neg.continuousOn fun t ht =>
          Set.mem_Ici.mpr (neg_nonneg.mpr (Set.mem_Iic.mp ht))).neg
      refine hNegMap.congr fun t ht => ?_
      by_cases ht0 : t = 0
      · subst ht0; simp [ψ, hZero]
      · have hlt : t < 0 := lt_of_le_of_ne (Set.mem_Iic.mp ht) ht0
        simp [ψ, not_le.mpr hlt]
    have hClosed : ContinuousOn ψ ((Set.Ici 0) ∪ (Set.Iic 0)) :=
      hC1.union_of_isClosed hC2 isClosed_Ici isClosed_Iic
    rw [hSub, continuousOn_univ] at hClosed
    exact hClosed.continuousAt
  intro t ht
  have hlin := continuous_additive_eq_mul ψ hψCont hψAdd t
  have h1 : ψ 1 = φ 1 := by simp [ψ]
  have ht' : ψ t = φ t := by simp [ψ, ht]
  rw [← ht', hlin, h1]

private lemma dot3_add_left (u v w : Vec3) : dot3 (add3 u v) w = dot3 u w + dot3 v w := by
  simp [dot3, add3, Fin.sum_univ_three]; ring

private lemma dot3_add_right (u v w : Vec3) : dot3 u (add3 v w) = dot3 u v + dot3 u w := by
  simp [dot3, add3, Fin.sum_univ_three]; ring

private lemma dot3_smul_right (c : ℝ) (u v : Vec3) : dot3 u (smul3 c v) = c * dot3 u v := by
  simp [dot3, smul3, Fin.sum_univ_three]; ring

private lemma normSq3_nonneg_c (v : Vec3) : 0 ≤ normSq3 v := by
  unfold normSq3 dot3
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

private lemma normSq3_eq_zero_iff (v : Vec3) : normSq3 v = 0 ↔ v = 0 := by
  constructor
  · intro h
    simp only [normSq3, dot3, Fin.sum_univ_three] at h
    funext i
    fin_cases i
    · change v 0 = 0; nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1), mul_self_nonneg (v 2)]
    · change v 1 = 0; nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1), mul_self_nonneg (v 2)]
    · change v 2 = 0; nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1), mul_self_nonneg (v 2)]
  · rintro rfl
    simp [normSq3, dot3]

/-- Collision invariants (used for `ker L = N` in Lemma 3.1). A continuous function `h` on `ℝ³` with
`h(v') + h(v_*') = h(v) + h(v_*)` for all `v`, `v_*` and all unit vectors `ω` lies in `N`. -/
theorem collision_invariant_characterization_proof
    (h : Vec3 → ℝ) (hCont : Continuous h)
    (hInv : ∀ v vStar ω : Vec3, normSq3 ω = 1 →
      h (postCollisionV v vStar ω) + h (postCollisionVStar v vStar ω) = h v + h vStar) :
    ∃ (α d : ℝ) (b : Vec3), ∀ v : Vec3, h v = collisionInvariant α b d v := by
  let g : Vec3 → ℝ := fun v => h v - h 0
  have hgCont : Continuous g := hCont.sub continuous_const
  have hg0 : g 0 = 0 := sub_self (h 0)
  have hgOrth : ∀ u w : Vec3, dot3 u w = 0 → g (add3 u w) = g u + g w := by
    intro u w huw
    by_cases hw : w = 0
    · subst hw
      have hadd : add3 u 0 = u := by funext i; simp [add3]
      rw [hadd, hg0, add_zero]
    · have hnwSq : 0 < normSq3 w :=
        lt_of_le_of_ne (normSq3_nonneg_c w) (Ne.symm (mt (normSq3_eq_zero_iff w).mp hw))
      have hnwPos : 0 < norm3 w := Real.sqrt_pos.mpr hnwSq
      let ω : Vec3 := smul3 (norm3 w)⁻¹ w
      have hωUnit : normSq3 ω = 1 := by
        unfold normSq3 ω
        simp only [dot3, smul3, Fin.sum_univ_three]
        have hsq : norm3 w ^ 2 = normSq3 w := Real.sq_sqrt hnwSq.le
        simp only [normSq3, dot3, Fin.sum_univ_three] at hsq hnwSq
        have hnwNe : norm3 w ≠ 0 := hnwPos.ne'
        field_simp [hnwNe]
        nlinarith [hsq]
      have hdot : dot3 (sub3 (add3 u w) 0) ω = norm3 w := by
        have hsub : sub3 (add3 u w) 0 = add3 u w := by funext i; simp [sub3]
        rw [hsub, dot3_add_left, dot3_smul_right, dot3_smul_right, huw, mul_zero, zero_add]
        have hsq : dot3 w w = norm3 w * norm3 w := (Real.mul_self_sqrt hnwSq.le).symm
        rw [hsq]
        field_simp [hnwPos.ne']
      have hv' : postCollisionV (add3 u w) 0 ω = u := by
        funext i
        simp only [postCollisionV, hdot, ω, smul3, add3]
        field_simp [hnwPos.ne']
        ring
      have hvStar' : postCollisionVStar (add3 u w) 0 ω = w := by
        funext i
        simp only [postCollisionVStar, hdot, ω, smul3, Pi.zero_apply, zero_add]
        field_simp [hnwPos.ne']
      have hEq := hInv (add3 u w) 0 ω hωUnit
      rw [hv', hvStar'] at hEq
      dsimp only [g]
      linarith
  -- Split g = gEven + gOdd
  let gEven : Vec3 → ℝ := fun v => (g v + g (smul3 (-1) v)) / 2
  let gOdd : Vec3 → ℝ := fun v => (g v - g (smul3 (-1) v)) / 2
  have hNegCont : Continuous (smul3 (-1) : Vec3 → Vec3) :=
    continuous_pi fun i => continuous_const.mul (continuous_apply i)
  have hEvenCont : Continuous gEven := (hgCont.add (hgCont.comp hNegCont)).div_const 2
  have hOddCont : Continuous gOdd := (hgCont.sub (hgCont.comp hNegCont)).div_const 2
  have hEvenSym : ∀ v : Vec3, gEven (smul3 (-1) v) = gEven v := fun v => by
    have hnn : smul3 (-1) (smul3 (-1) v) = v := by funext i; simp [smul3]
    dsimp only [gEven]; rw [hnn]; ring
  have hOddSym : ∀ v : Vec3, gOdd (smul3 (-1) v) = -gOdd v := fun v => by
    have hnn : smul3 (-1) (smul3 (-1) v) = v := by funext i; simp [smul3]
    dsimp only [gOdd]; rw [hnn]; ring
  have hEvenOrth : ∀ u w : Vec3, dot3 u w = 0 → gEven (add3 u w) = gEven u + gEven w := by
    intro u w huw
    have hnegAdd : smul3 (-1) (add3 u w) = add3 (smul3 (-1) u) (smul3 (-1) w) := by
      funext i; simp [smul3, add3]; ring
    have hnegOrth : dot3 (smul3 (-1) u) (smul3 (-1) w) = 0 := by
      simp only [dot3, smul3, Fin.sum_univ_three] at huw ⊢; linarith
    dsimp only [gEven]
    rw [hnegAdd, hgOrth u w huw, hgOrth _ _ hnegOrth]
    ring
  have hOddOrth : ∀ u w : Vec3, dot3 u w = 0 → gOdd (add3 u w) = gOdd u + gOdd w := by
    intro u w huw
    have hnegAdd : smul3 (-1) (add3 u w) = add3 (smul3 (-1) u) (smul3 (-1) w) := by
      funext i; simp [smul3, add3]; ring
    have hnegOrth : dot3 (smul3 (-1) u) (smul3 (-1) w) = 0 := by
      simp only [dot3, smul3, Fin.sum_univ_three] at huw ⊢; linarith
    dsimp only [gOdd]
    rw [hnegAdd, hgOrth u w huw, hgOrth _ _ hnegOrth]
    ring
  -- Step 3: gEven is radial and quadratic: gEven v = c * |v|²
  have hEvenRadial : ∀ x y : Vec3, normSq3 x = normSq3 y → gEven x = gEven y := by
    intro x y hxy
    let u : Vec3 := smul3 (1 / 2 : ℝ) (add3 x y)
    let w : Vec3 := smul3 (1 / 2 : ℝ) (sub3 x y)
    have huw : dot3 u w = 0 := by
      simp only [normSq3, dot3, Fin.sum_univ_three] at hxy
      simp only [u, w, dot3, smul3, add3, sub3, Fin.sum_univ_three]
      linarith
    have hux : add3 u w = x := by funext i; simp [u, w, add3, sub3, smul3]; ring
    have huy : add3 u (smul3 (-1) w) = y := by funext i; simp [u, w, add3, sub3, smul3]; ring
    have huw' : dot3 u (smul3 (-1) w) = 0 := by rw [dot3_smul_right, huw, mul_zero]
    calc gEven x = gEven (add3 u w) := by rw [hux]
      _ = gEven u + gEven w := hEvenOrth u w huw
      _ = gEven u + gEven (smul3 (-1) w) := by rw [hEvenSym]
      _ = gEven (add3 u (smul3 (-1) w)) := (hEvenOrth u (smul3 (-1) w) huw').symm
      _ = gEven y := by rw [huy]
  let φ : ℝ → ℝ := fun r => gEven ![Real.sqrt r, 0, 0]
  have hφCont : ContinuousOn φ (Set.Ici 0) := by
    have hMap : Continuous (fun r : ℝ => (![Real.sqrt r, 0, 0] : Vec3)) :=
      continuous_pi fun i => by fin_cases i <;> fun_prop
    exact (hEvenCont.comp hMap).continuousOn
  have hφ0 : φ 0 = 0 := by
    have hvec : (![Real.sqrt 0, 0, 0] : Vec3) = 0 := by
      funext i; fin_cases i <;> simp
    have hneg0 : smul3 (-1) (0 : Vec3) = 0 := by funext i; simp [smul3]
    dsimp only [φ, gEven]; rw [hvec, hneg0, hg0]; ring
  have hφAdd : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → φ (a + b) = φ a + φ b := by
    intro a b ha hb
    let u : Vec3 := ![Real.sqrt a, 0, 0]
    let w : Vec3 := ![0, Real.sqrt b, 0]
    have huw : dot3 u w = 0 := by simp [u, w, dot3, Fin.sum_univ_three]
    have hnorm : normSq3 (![Real.sqrt (a + b), 0, 0] : Vec3) = normSq3 (add3 u w) := by
      simp [u, w, normSq3, dot3, add3, Fin.sum_univ_three,
        Real.mul_self_sqrt (add_nonneg ha hb), Real.mul_self_sqrt ha, Real.mul_self_sqrt hb]
    have hwb : normSq3 w = normSq3 (![Real.sqrt b, 0, 0] : Vec3) := by
      simp [w, normSq3, dot3, Fin.sum_univ_three]
    calc φ (a + b) = gEven (add3 u w) := hEvenRadial _ _ hnorm
      _ = gEven u + gEven w := hEvenOrth u w huw
      _ = φ a + φ b := by rw [hEvenRadial w _ hwb]
  have hφLin := continuous_additive_nonneg_eq_mul φ hφCont hφ0 hφAdd
  have hEvenEq : ∀ v : Vec3, gEven v = φ 1 * normSq3 v := by
    intro v
    have hnorm : normSq3 v = normSq3 (![Real.sqrt (normSq3 v), 0, 0] : Vec3) := by
      have hsq := Real.mul_self_sqrt (normSq3_nonneg_c v)
      simp only [normSq3, dot3, Fin.sum_univ_three] at hsq ⊢
      simp [hsq]
    calc gEven v = φ (normSq3 v) := hEvenRadial v _ hnorm
      _ = normSq3 v * φ 1 := hφLin (normSq3 v) (normSq3_nonneg_c v)
      _ = φ 1 * normSq3 v := mul_comm _ _
  -- Step 4: gOdd is linear: gOdd v = dot3 b v
  have hOddAxis : ∀ (i j : Fin 3), i ≠ j →
      ∀ t : ℝ, gOdd (Pi.single i t) = t * gOdd (Pi.single i 1) := by
    intro i j hij
    let f : ℝ → ℝ := fun t => gOdd (Pi.single i t)
    have hfCont : Continuous f := by
      have hmap : Continuous (fun t : ℝ => (Pi.single i t : Vec3)) :=
        continuous_pi fun k => by
          by_cases hk : k = i
          · subst hk; simp only [Pi.single_eq_same]; fun_prop
          · simpa [Pi.single_apply, hk] using continuous_const
      exact hOddCont.comp hmap
    have hf0 : f 0 = 0 := by
      have h0 : (Pi.single i (0 : ℝ) : Vec3) = 0 := Pi.single_zero i
      have hneg0 : smul3 (-1) (0 : Vec3) = 0 := by funext k; simp [smul3]
      dsimp only [f, gOdd]; rw [h0, hneg0, hg0]; ring
    have hfNeg : ∀ t : ℝ, f (-t) = -f t := fun t => by
      have hEq : (Pi.single i (-t) : Vec3) = smul3 (-1) (Pi.single i t) := by
        funext k; by_cases hk : k = i <;> simp [smul3, hk]
      dsimp only [f]; rw [hEq, hOddSym]
    have hfAddNonneg : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → f (s + t) = f s + f t := by
      intro s t hs ht
      let r : ℝ := Real.sqrt (s * t)
      let u : Vec3 := add3 (Pi.single i s) (Pi.single j r)
      let w : Vec3 := add3 (Pi.single i t) (Pi.single j (-r))
      have hdot_ij : ∀ a b : ℝ, dot3 (Pi.single i a) (Pi.single j b) = 0 := by
        intro a b
        unfold dot3
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hki : k = i
        · subst hki; simp [hij]
        · simp [Pi.single_apply, hki]
      have hdot_ii : ∀ a b : ℝ, dot3 (Pi.single i a) (Pi.single i b) = a * b := by
        intro a b
        unfold dot3
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hk; simp [hk]
        · intro h; exact (h (Finset.mem_univ i)).elim
      have hdot_jj : ∀ a b : ℝ, dot3 (Pi.single j a) (Pi.single j b) = a * b := by
        intro a b
        unfold dot3
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hk; simp [hk]
        · intro h; exact (h (Finset.mem_univ j)).elim
      have hdot_ji : ∀ a b : ℝ, dot3 (Pi.single j a) (Pi.single i b) = 0 := by
        intro a b
        unfold dot3
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hkj : k = j
        · subst hkj; simp [hij.symm]
        · simp [Pi.single_apply, hkj]
      have huw : dot3 u w = 0 := by
        dsimp only [u, w]
        rw [dot3_add_left, dot3_add_right, dot3_add_right,
          hdot_ii, hdot_ij, hdot_ji, hdot_jj]
        have hr2 : r * r = s * t := Real.mul_self_sqrt (mul_nonneg hs ht)
        linarith
      have huwSum : add3 u w = Pi.single i (s + t) := by
        funext k
        by_cases hki : k = i
        · subst hki; simp [u, w, add3, hij]
        · by_cases hkj : k = j
          · subst hkj; simp [u, w, add3, hij.symm]
          · simp [u, w, add3, hki, hkj]
      have hjNeg : (Pi.single j (-r) : Vec3) = smul3 (-1) (Pi.single j r) := by
        funext k; by_cases hk : k = j <;> simp [smul3, hk]
      calc f (s + t) = gOdd (add3 u w) := by rw [huwSum]
        _ = gOdd u + gOdd w := hOddOrth u w huw
        _ = (gOdd (Pi.single i s) + gOdd (Pi.single j r)) +
            (gOdd (Pi.single i t) + gOdd (Pi.single j (-r))) := by
              rw [hOddOrth _ _ (hdot_ij s r), hOddOrth _ _ (hdot_ij t (-r))]
        _ = (f s + gOdd (Pi.single j r)) + (f t - gOdd (Pi.single j r)) := by
              rw [hjNeg, hOddSym]; rfl
        _ = f s + f t := by ring
    have hfLinNonneg := continuous_additive_nonneg_eq_mul f hfCont.continuousOn hf0 hfAddNonneg
    intro t
    by_cases ht : 0 ≤ t
    · exact hfLinNonneg t ht
    · have ht' : 0 ≤ -t := by linarith
      have h1 := hfLinNonneg (-t) ht'
      rw [hfNeg] at h1
      linarith
  let b : Vec3 := fun i => gOdd (Pi.single i 1)
  have hOddEq : ∀ v : Vec3, gOdd v = dot3 b v := by
    intro v
    have h01 : dot3 (Pi.single (0 : Fin 3) (v 0)) (Pi.single (1 : Fin 3) (v 1)) = 0 := by
      simp [dot3, Pi.single_apply]
    have h01_2 : dot3 (add3 (Pi.single (0 : Fin 3) (v 0)) (Pi.single (1 : Fin 3) (v 1)))
        (Pi.single (2 : Fin 3) (v 2)) = 0 := by
      simp [dot3, add3, Pi.single_apply]
    have hvEq : add3 (add3 (Pi.single (0 : Fin 3) (v 0)) (Pi.single (1 : Fin 3) (v 1)))
        (Pi.single (2 : Fin 3) (v 2)) = v := by
      funext k; fin_cases k <;> simp [add3]
    calc gOdd v
        = gOdd (add3 (add3 (Pi.single 0 (v 0)) (Pi.single 1 (v 1))) (Pi.single 2 (v 2))) := by
            rw [hvEq]
      _ = gOdd (Pi.single 0 (v 0)) + gOdd (Pi.single 1 (v 1)) + gOdd (Pi.single 2 (v 2)) := by
            rw [hOddOrth _ _ h01_2, hOddOrth _ _ h01]
      _ = v 0 * b 0 + v 1 * b 1 + v 2 * b 2 := by
            rw [hOddAxis 0 1 (by decide) (v 0), hOddAxis 1 0 (by decide) (v 1),
              hOddAxis 2 0 (by decide) (v 2)]
      _ = dot3 b v := by simp [dot3, Fin.sum_univ_three]; ring
  -- Step 5: Assemble h v = h 0 + gEven v + gOdd v = collisionInvariant (h 0 + 5 * φ 1) b (2 * φ 1) v
  refine ⟨h 0 + 5 * φ 1, 2 * φ 1, b, fun v => ?_⟩
  have hdecomp : h v = h 0 + gEven v + gOdd v := by
    dsimp only [gEven, gOdd, g]; ring
  rw [hdecomp, hEvenEq v, hOddEq v]
  unfold collisionInvariant energyMode
  ring

/-! ### The operators of Section 3 on `L²(ℝ³)` -/

private lemma vec3Equiv_c :
    ∃ e : Vec3 ≃ᵐ ℝ × (ℝ × ℝ),
      MeasurePreserving e (volume : Measure Vec3)
        ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) ∧
      ∀ v₀ v₁ v₂ : ℝ, e.symm (v₀, (v₁, v₂)) = ![v₀, v₁, v₂] := by
  let e : Vec3 ≃ᵐ ℝ × (ℝ × ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
      ((MeasurableEquiv.refl ℝ).prodCongr
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).trans
          ((MeasurableEquiv.refl ℝ).prodCongr
            (MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)))))
  refine ⟨e, ?_, fun v₀ v₁ v₂ => by funext i; fin_cases i <;> rfl⟩
  refine MeasurePreserving.trans
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0) ?_
  refine MeasurePreserving.prod (MeasurePreserving.id _) ?_
  refine MeasurePreserving.trans
    (volume_preserving_piFinSuccAbove (fun _ : Fin 2 => ℝ) 0) ?_
  refine MeasurePreserving.prod (MeasurePreserving.id _) ?_
  exact measurePreserving_piUnique (fun _ : Fin 1 => (volume : Measure ℝ))

private lemma integral_vec3_eq_iterated_c {F : Vec3 → ℝ}
    (hF : Integrable F (volume : Measure Vec3)) :
    (∫ v : Vec3, F v) = ∫ v₀ : ℝ, ∫ v₁ : ℝ, ∫ v₂ : ℝ, F ![v₀, v₁, v₂] := by
  obtain ⟨e, hmp, hsymm⟩ := vec3Equiv_c
  have hmp' := hmp.symm
  have h1 : (∫ v : Vec3, F v) =
      ∫ p : ℝ × (ℝ × ℝ), F (e.symm p)
        ∂((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) :=
    (hmp'.integral_comp' (g := F)).symm
  have hIntP : Integrable (fun p : ℝ × (ℝ × ℝ) => F (e.symm p))
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) :=
    (hmp'.integrable_comp_emb e.symm.measurableEmbedding).2 hF
  rw [h1, MeasureTheory.integral_prod _ hIntP]
  refine integral_congr_ae ?_
  filter_upwards [hIntP.prod_right_ae] with v₀ hv₀
  rw [MeasureTheory.integral_prod _ hv₀]
  refine integral_congr_ae (ae_of_all _ fun v₁ => ?_)
  refine integral_congr_ae (ae_of_all _ fun v₂ => ?_)
  dsimp only
  rw [hsymm]

private lemma integrable_exp_neg_mul_normSq3_c {a : ℝ} (ha : 0 < a) :
    Integrable (fun v : Vec3 => Real.exp (-a * normSq3 v)) (volume : Measure Vec3) := by
  obtain ⟨e, hmp, hsymm⟩ := vec3Equiv_c
  have h1 : Integrable (fun x : ℝ => Real.exp (-a * x ^ 2)) (volume : Measure ℝ) :=
    integrable_exp_neg_mul_sq ha
  have h3 : Integrable
      (fun p : ℝ × (ℝ × ℝ) =>
        Real.exp (-a * p.1 ^ 2) * (Real.exp (-a * p.2.1 ^ 2) * Real.exp (-a * p.2.2 ^ 2)))
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) :=
    h1.mul_prod (h1.mul_prod h1)
  have hcomp := (hmp.integrable_comp_emb e.measurableEmbedding).2 h3
  refine hcomp.congr (ae_of_all _ fun v => ?_)
  dsimp only
  have hv : e.symm (e v) = v := e.symm_apply_apply v
  have h0 := hsymm (e v).1 (e v).2.1 (e v).2.2
  rw [hv] at h0
  have hnorm : normSq3 v = (e v).1 ^ 2 + (e v).2.1 ^ 2 + (e v).2.2 ^ 2 := by
    calc normSq3 v = normSq3 ![(e v).1, (e v).2.1, (e v).2.2] := congrArg normSq3 h0
      _ = (e v).1 ^ 2 + (e v).2.1 ^ 2 + (e v).2.2 ^ 2 := by
            simp [normSq3, dot3, Fin.sum_univ_three, sq]
  dsimp only [Function.comp_def]
  rw [hnorm, ← Real.exp_add, ← Real.exp_add]
  congr 1; ring

private lemma unitMaxwellian_pos_c (v : Vec3) : 0 < unitMaxwellian v := by
  unfold unitMaxwellian; positivity

private lemma integrable_poly_mul_exp_c {F : Vec3 → ℝ} (hCont : Continuous F)
    {a C : ℝ} (ha : 0 < a) (hBound : ∀ v : Vec3, |F v| ≤ C * (1 + normSq3 v) ^ 4) :
    Integrable (fun v : Vec3 => F v * Real.exp (-a * normSq3 v)) (volume : Measure Vec3) := by
  have hpoly : ∀ x : ℝ, 0 ≤ x → (1 + x) ^ 4 ≤ (1 + 8 / a) ^ 4 * Real.exp ((a / 2) * x) := by
    intro x hx
    have hca : 0 < 1 + 8 / a := by positivity
    have h1 : 1 + (a / 8) * x ≤ Real.exp ((a / 8) * x) := by
      linarith [Real.add_one_le_exp ((a / 8) * x)]
    have h2 : 1 + x ≤ (1 + 8 / a) * (1 + (a / 8) * x) := by
      have hax : (8 / a) * ((a / 8) * x) = x := by field_simp [ha.ne']
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 8 / a) (by norm_num : (0 : ℝ) ≤ 1)]
    have h3 : 1 + x ≤ (1 + 8 / a) * Real.exp ((a / 8) * x) :=
      le_trans h2 (mul_le_mul_of_nonneg_left h1 hca.le)
    have h4 := pow_le_pow_left₀ (by linarith) h3 4
    have hexp : (Real.exp ((a / 8) * x)) ^ 4 = Real.exp ((a / 2) * x) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    calc (1 + x) ^ 4 ≤ ((1 + 8 / a) * Real.exp ((a / 8) * x)) ^ 4 := h4
      _ = (1 + 8 / a) ^ 4 * (Real.exp ((a / 8) * x)) ^ 4 := mul_pow _ _ 4
      _ = (1 + 8 / a) ^ 4 * Real.exp ((a / 2) * x) := by rw [hexp]
  have hdom : Integrable
      (fun v : Vec3 => (|C| * (1 + 8 / a) ^ 4) * Real.exp (-(a / 2) * normSq3 v))
      (volume : Measure Vec3) :=
    (integrable_exp_neg_mul_normSq3_c (a := a / 2) (by positivity)).const_mul _
  have hMeas : AEStronglyMeasurable (fun v : Vec3 => F v * Real.exp (-a * normSq3 v)) volume :=
    (hCont.mul (Real.continuous_exp.comp (continuous_const.mul (by unfold normSq3 dot3; fun_prop)))).aestronglyMeasurable
  refine Integrable.mono' hdom hMeas (ae_of_all _ fun v => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have h1 : |F v| ≤ |C| * (1 + normSq3 v) ^ 4 :=
    le_trans (hBound v) (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  have h2 := hpoly (normSq3 v) (normSq3_nonneg_c v)
  have h3 : Real.exp ((a / 2) * normSq3 v) * Real.exp (-a * normSq3 v) =
      Real.exp (-(a / 2) * normSq3 v) := by
    rw [← Real.exp_add]; congr 1; ring
  have h12 : |F v| ≤ |C| * ((1 + 8 / a) ^ 4 * Real.exp ((a / 2) * normSq3 v)) :=
    le_trans h1 (mul_le_mul_of_nonneg_left h2 (abs_nonneg C))
  calc |F v| * Real.exp (-a * normSq3 v)
      ≤ (|C| * ((1 + 8 / a) ^ 4 * Real.exp ((a / 2) * normSq3 v))) * Real.exp (-a * normSq3 v) :=
          mul_le_mul_of_nonneg_right h12 (Real.exp_pos _).le
    _ = (|C| * (1 + 8 / a) ^ 4) * (Real.exp ((a / 2) * normSq3 v) * Real.exp (-a * normSq3 v)) := by ring
    _ = (|C| * (1 + 8 / a) ^ 4) * Real.exp (-(a / 2) * normSq3 v) := by rw [h3]

private lemma norm3_sub_triangle (u v w : Vec3) :
    |norm3 (sub3 u w) - norm3 (sub3 v w)| ≤ norm3 (sub3 u v) := by
  have htri : ∀ a b : Vec3, norm3 (add3 a b) ≤ norm3 a + norm3 b := by
    intro a b
    have hcs : dot3 a b ≤ norm3 a * norm3 b := by
      have hsq : (dot3 a b) ^ 2 ≤ normSq3 a * normSq3 b := by
        simp only [normSq3, dot3, Fin.sum_univ_three]
        nlinarith [sq_nonneg (a 0 * b 1 - a 1 * b 0), sq_nonneg (a 0 * b 2 - a 2 * b 0),
          sq_nonneg (a 1 * b 2 - a 2 * b 1)]
      calc dot3 a b ≤ |dot3 a b| := le_abs_self _
        _ = Real.sqrt ((dot3 a b) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt (normSq3 a * normSq3 b) := Real.sqrt_le_sqrt hsq
        _ = norm3 a * norm3 b := Real.sqrt_mul (normSq3_nonneg_c a) _
    have hsq : normSq3 (add3 a b) ≤ (norm3 a + norm3 b) ^ 2 := by
      have hexp : normSq3 (add3 a b) = normSq3 a + 2 * dot3 a b + normSq3 b := by
        simp only [normSq3, dot3, add3, Fin.sum_univ_three]; ring
      have ha : norm3 a ^ 2 = normSq3 a := Real.sq_sqrt (normSq3_nonneg_c a)
      have hb : norm3 b ^ 2 = normSq3 b := Real.sq_sqrt (normSq3_nonneg_c b)
      nlinarith
    calc norm3 (add3 a b) ≤ Real.sqrt ((norm3 a + norm3 b) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = norm3 a + norm3 b := Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have h1 : add3 (sub3 u v) (sub3 v w) = sub3 u w := by funext i; simp [add3, sub3]
  have h2 : add3 (sub3 v u) (sub3 u w) = sub3 v w := by funext i; simp [add3, sub3]
  have hsym : norm3 (sub3 v u) = norm3 (sub3 u v) := by
    unfold norm3 normSq3 dot3 sub3
    congr 1; refine Finset.sum_congr rfl fun i _ => by ring
  rw [abs_le]
  constructor
  · have := htri (sub3 v u) (sub3 u w); rw [h2, hsym] at this; linarith
  · have := htri (sub3 u v) (sub3 v w); rw [h1] at this; linarith

private lemma continuous_collisionFreq : Continuous collisionFreq := by
  have hIntM : Integrable unitMaxwellian (volume : Measure Vec3) := by
    have h := (integrable_exp_neg_mul_normSq3_c (a := 1 / 2) (by norm_num)).const_mul
      ((2 * Real.pi) ^ (-(3 : ℝ) / 2))
    refine h.congr (ae_of_all _ fun v => ?_)
    unfold unitMaxwellian; ring_nf
  have hIntVal : (∫ v : Vec3, unitMaxwellian v) = 1 := by
    have h1 := gaussian_moments_exact_proof.1
    unfold gaussianExpect3D at h1
    simp only [one_mul] at h1
    rw [← integral_vec3_eq_iterated_c hIntM] at h1
    exact h1
  have hIntNorm : ∀ u : Vec3,
      Integrable (fun vStar : Vec3 => norm3 (sub3 u vStar) * unitMaxwellian vStar) volume := by
    intro u
    have hCont : Continuous (fun vStar : Vec3 => norm3 (sub3 u vStar)) := by
      unfold norm3 normSq3 dot3 sub3; fun_prop
    have h := integrable_poly_mul_exp_c (F := fun vStar => (2 * Real.pi) ^ (-(3 : ℝ) / 2) * norm3 (sub3 u vStar))
      (continuous_const.mul hCont) (a := 1 / 2) (by norm_num)
      (C := (2 * Real.pi) ^ (-(3 : ℝ) / 2) * (norm3 u + 1)) (fun vStar => by
        rw [abs_mul, abs_of_pos (by positivity : 0 < (2 * Real.pi) ^ (-(3 : ℝ) / 2)),
          abs_of_nonneg (by unfold norm3; exact Real.sqrt_nonneg _)]
        have htri : norm3 (sub3 u vStar) ≤ norm3 u + norm3 vStar := by
          have h := norm3_sub_triangle u 0 vStar
          have h0n : norm3 (sub3 0 vStar) = norm3 vStar := by
            unfold norm3 normSq3 dot3 sub3; congr 1; refine Finset.sum_congr rfl fun i _ => by simp
          have hu0 : sub3 u 0 = u := by funext i; simp [sub3]
          rw [h0n, hu0, abs_le] at h; linarith
        have hvLe : norm3 vStar ≤ 1 + normSq3 vStar := by
          have : norm3 vStar ^ 2 = normSq3 vStar := Real.sq_sqrt (normSq3_nonneg_c vStar)
          nlinarith [Real.sqrt_nonneg (normSq3 vStar)]
        have hp1 : 1 ≤ (1 + normSq3 vStar) ^ 4 := one_le_pow₀ (by linarith [normSq3_nonneg_c vStar])
        have hp2 : 1 + normSq3 vStar ≤ (1 + normSq3 vStar) ^ 4 :=
          le_self_pow₀ (by linarith [normSq3_nonneg_c vStar]) (by norm_num)
        have hnu : 0 ≤ norm3 u := by unfold norm3; exact Real.sqrt_nonneg _
        have hsum : norm3 u + norm3 vStar ≤ (norm3 u + 1) * (1 + normSq3 vStar) ^ 4 := by
          nlinarith
        have hpi : 0 ≤ (2 * Real.pi) ^ (-(3 : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
        have hmul := mul_le_mul_of_nonneg_left (le_trans htri hsum) hpi
        linarith)
    refine h.congr (ae_of_all _ fun vStar => ?_)
    unfold unitMaxwellian; ring_nf
  have hLip : ∀ u v : Vec3, |collisionFreq u - collisionFreq v| ≤ Real.pi * norm3 (sub3 u v) := by
    intro u v
    unfold collisionFreq gaussianExpect3D
    rw [← integral_vec3_eq_iterated_c (hIntNorm u), ← integral_vec3_eq_iterated_c (hIntNorm v),
      ← mul_sub, abs_mul, abs_of_pos Real.pi_pos, ← integral_sub (hIntNorm u) (hIntNorm v)]
    refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
    calc |∫ vStar : Vec3, (norm3 (sub3 u vStar) * unitMaxwellian vStar -
            norm3 (sub3 v vStar) * unitMaxwellian vStar)|
        ≤ ∫ vStar : Vec3, |norm3 (sub3 u vStar) * unitMaxwellian vStar -
            norm3 (sub3 v vStar) * unitMaxwellian vStar| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ vStar : Vec3, norm3 (sub3 u v) * unitMaxwellian vStar := by
          refine integral_mono ((hIntNorm u).sub (hIntNorm v)).abs (hIntM.const_mul _) fun vStar => ?_
          rw [← sub_mul, abs_mul, abs_of_pos (unitMaxwellian_pos_c vStar)]
          exact mul_le_mul_of_nonneg_right (norm3_sub_triangle u v vStar) (unitMaxwellian_pos_c vStar).le
      _ = norm3 (sub3 u v) * ∫ vStar : Vec3, unitMaxwellian vStar := integral_const_mul _ _
      _ = norm3 (sub3 u v) := by rw [hIntVal, mul_one]
  rw [Metric.continuous_iff]
  intro u ε hε
  refine ⟨ε / (3 * Real.pi), by positivity, fun v hv => ?_⟩
  rw [Real.dist_eq]
  have hnormLe : norm3 (sub3 v u) ≤ 2 * dist v u := by
    have hcoord : ∀ i : Fin 3, |v i - u i| ≤ dist v u := fun i => by
      simpa [Real.dist_eq] using dist_le_pi_dist v u i
    have hsq : normSq3 (sub3 v u) ≤ 3 * (dist v u) ^ 2 := by
      simp only [normSq3, dot3, sub3, Fin.sum_univ_three]
      have h0 : (v 0 - u 0) ^ 2 ≤ (dist v u) ^ 2 := by
        rw [← sq_abs (v 0 - u 0)]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord 0) 2
      have h1 : (v 1 - u 1) ^ 2 ≤ (dist v u) ^ 2 := by
        rw [← sq_abs (v 1 - u 1)]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord 1) 2
      have h2 : (v 2 - u 2) ^ 2 ≤ (dist v u) ^ 2 := by
        rw [← sq_abs (v 2 - u 2)]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord 2) 2
      nlinarith
    have h4 : normSq3 (sub3 v u) ≤ (2 * dist v u) ^ 2 := by nlinarith [sq_nonneg (dist v u)]
    calc norm3 (sub3 v u) ≤ Real.sqrt ((2 * dist v u) ^ 2) := Real.sqrt_le_sqrt h4
      _ = 2 * dist v u := Real.sqrt_sq (by positivity)
  have h1 := hLip v u
  have h2 : Real.pi * norm3 (sub3 v u) ≤ 2 * Real.pi * dist v u := by nlinarith [Real.pi_pos]
  have h3 : 2 * Real.pi * dist v u < 2 * Real.pi * (ε / (3 * Real.pi)) :=
    mul_lt_mul_of_pos_left hv (by positivity)
  have h4 : 2 * Real.pi * (ε / (3 * Real.pi)) = (2 / 3 : ℝ) * ε := by
    field_simp [Real.pi_pos.ne']
  linarith

private lemma mulOpL2_memLp (m : Vec3 → ℝ) (hmMeas : Measurable m)
    {C : ℝ} (_hC : 0 ≤ C) (hmBound : ∀ v : Vec3, |m v| ≤ C) (f : L2Vec3) :
    MemLp (fun v : Vec3 => m v * f v) 2 (volume : Measure Vec3) := by
  have hf := Lp.memLp f
  refine MemLp.mono' (hf.norm.const_mul C) (hmMeas.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  filter_upwards with v
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hmBound v) (abs_nonneg _)

/-- The multiplication by a bounded measurable function `m : Vec3 → ℝ` (`|m v| ≤ C`) as a bounded operator on `L2Vec3`. -/
private noncomputable def mulOpL2 (m : Vec3 → ℝ) (hmMeas : Measurable m)
    {C : ℝ} (hC : 0 ≤ C) (hmBound : ∀ v : Vec3, |m v| ≤ C) : L2Vec3 →L[ℝ] L2Vec3 := by
  let L : L2Vec3 →ₗ[ℝ] L2Vec3 :=
    { toFun := fun f => (mulOpL2_memLp m hmMeas hC hmBound f).toLp (fun v => m v * f v)
      map_add' := fun f g => by
        apply Lp.ext_iff.mpr
        filter_upwards [(mulOpL2_memLp m hmMeas hC hmBound (f + g)).coeFn_toLp,
          (mulOpL2_memLp m hmMeas hC hmBound f).coeFn_toLp,
          (mulOpL2_memLp m hmMeas hC hmBound g).coeFn_toLp,
          Lp.coeFn_add f g,
          Lp.coeFn_add ((mulOpL2_memLp m hmMeas hC hmBound f).toLp _)
            ((mulOpL2_memLp m hmMeas hC hmBound g).toLp _)]
          with v hfg hf hg hadd1 hadd2
        change ((mulOpL2_memLp m hmMeas hC hmBound (f + g)).toLp _ : Vec3 → ℝ) v =
          (((mulOpL2_memLp m hmMeas hC hmBound f).toLp _ +
            (mulOpL2_memLp m hmMeas hC hmBound g).toLp _ : L2Vec3) : Vec3 → ℝ) v
        rw [hfg, hadd2, Pi.add_apply, hf, hg, hadd1, Pi.add_apply]; ring
      map_smul' := fun c f => by
        apply Lp.ext_iff.mpr
        filter_upwards [(mulOpL2_memLp m hmMeas hC hmBound (c • f)).coeFn_toLp,
          (mulOpL2_memLp m hmMeas hC hmBound f).coeFn_toLp,
          Lp.coeFn_smul c f,
          Lp.coeFn_smul c ((mulOpL2_memLp m hmMeas hC hmBound f).toLp _)]
          with v hcf hf hsm1 hsm2
        change ((mulOpL2_memLp m hmMeas hC hmBound (c • f)).toLp _ : Vec3 → ℝ) v =
          ((c • (mulOpL2_memLp m hmMeas hC hmBound f).toLp _ : L2Vec3) : Vec3 → ℝ) v
        rw [hcf, hsm2, Pi.smul_apply, hf, hsm1, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring }
  refine L.mkContinuous C fun f => ?_
  have hle : eLpNorm (fun v : Vec3 => m v * f v) 2 volume ≤ eLpNorm (fun v : Vec3 => C * f v) 2 volume := by
    refine eLpNorm_mono_ae (mulOpL2_memLp m hmMeas hC hmBound f).aestronglyMeasurable (ae_of_all _ fun v => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hC]
    exact mul_le_mul_of_nonneg_right (hmBound v) (abs_nonneg _)
  have h1 : ‖L f‖ = (eLpNorm (fun v : Vec3 => m v * f v) 2 volume).toReal := by
    change ‖(mulOpL2_memLp m hmMeas hC hmBound f).toLp (fun v => m v * f v)‖ = _
    rw [Lp.norm_def, eLpNorm_congr_ae (mulOpL2_memLp m hmMeas hC hmBound f).coeFn_toLp]
  have h2 : (eLpNorm (fun v : Vec3 => C * f v) 2 volume).toReal = C * ‖f‖ := by
    have hsm : (fun v : Vec3 => C * f v) = C • (f : Vec3 → ℝ) := rfl
    rw [hsm, eLpNorm_const_smul, ENNReal.toReal_mul, Real.enorm_eq_ofReal hC,
      ENNReal.toReal_ofReal hC, ← Lp.norm_def]
  rw [h1, ← h2]
  exact ENNReal.toReal_mono (by
    have := (Lp.memLp f).const_mul C
    exact this.eLpNorm_ne_top) hle

private lemma mulOpL2_coeFn (m : Vec3 → ℝ) (hmMeas : Measurable m)
    {C : ℝ} (hC : 0 ≤ C) (hmBound : ∀ v : Vec3, |m v| ≤ C) (f : L2Vec3) :
    (mulOpL2 m hmMeas hC hmBound f : Vec3 → ℝ) =ᵐ[volume] fun v => m v * f v := by
  exact (mulOpL2_memLp m hmMeas hC hmBound f).coeFn_toLp

private lemma mulOpL2_symm (m : Vec3 → ℝ) (hmMeas : Measurable m)
    {C : ℝ} (hC : 0 ≤ C) (hmBound : ∀ v : Vec3, |m v| ≤ C) (f g : L2Vec3) :
    inner ℝ (mulOpL2 m hmMeas hC hmBound f) g = inner ℝ f (mulOpL2 m hmMeas hC hmBound g) := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [mulOpL2_coeFn m hmMeas hC hmBound f, mulOpL2_coeFn m hmMeas hC hmBound g] with v hfv hgv
  simp only [RCLike.inner_apply, conj_trivial]
  rw [hfv, hgv]; ring

private lemma mulOpL2_injective_of_pos (m : Vec3 → ℝ) (hmMeas : Measurable m)
    {C : ℝ} (hC : 0 ≤ C) (hmBound : ∀ v : Vec3, |m v| ≤ C) (hmPos : ∀ v : Vec3, 0 < m v) :
    Function.Injective (mulOpL2 m hmMeas hC hmBound) := by
  intro f g hfg
  apply Lp.ext_iff.mpr
  have hEq : (mulOpL2 m hmMeas hC hmBound f : Vec3 → ℝ) =ᵐ[volume]
      (mulOpL2 m hmMeas hC hmBound g : Vec3 → ℝ) := by rw [hfg]
  filter_upwards [mulOpL2_coeFn m hmMeas hC hmBound f, mulOpL2_coeFn m hmMeas hC hmBound g, hEq]
    with v hfv hgv heq
  have hmul : m v * f v = m v * g v := by linarith
  exact mul_left_cancel₀ (hmPos v).ne' hmul

-- `invBasis` is defined in `Defs/AnalysisCore.lean`.

private lemma invBasis_continuous (i : Fin 5) : Continuous (invBasis i) := by
  fin_cases i <;> unfold invBasis energyMode normSq3 dot3 <;> fun_prop

private lemma invBasis_poly_bound (i : Fin 5) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : Vec3, |invBasis i v| ≤ C * (1 + normSq3 v) ^ 2 := by
  have hcoord : ∀ k : Fin 3, ∀ v : Vec3, |v k| ≤ 1 + normSq3 v := fun k v => by
    have hsq : v k ^ 2 ≤ normSq3 v := by
      simp only [normSq3, dot3, Fin.sum_univ_three]
      fin_cases k
      · change v 0 ^ 2 ≤ _; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
      · change v 1 ^ 2 ≤ _; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
      · change v 2 ^ 2 ≤ _; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    have : |v k| ^ 2 = v k ^ 2 := sq_abs (v k)
    nlinarith [abs_nonneg (v k)]
  fin_cases i
  · refine ⟨1, by norm_num, fun v => ?_⟩
    simp only [invBasis, abs_one, one_mul]
    exact one_le_pow₀ (by linarith [normSq3_nonneg_c v])
  · refine ⟨1, by norm_num, fun v => ?_⟩
    have h1 := hcoord 0 v
    have h2 : 1 + normSq3 v ≤ (1 + normSq3 v) ^ 2 :=
      le_self_pow₀ (by linarith [normSq3_nonneg_c v]) (by norm_num)
    simp only [invBasis, one_mul]; linarith
  · refine ⟨1, by norm_num, fun v => ?_⟩
    have h1 := hcoord 1 v
    have h2 : 1 + normSq3 v ≤ (1 + normSq3 v) ^ 2 :=
      le_self_pow₀ (by linarith [normSq3_nonneg_c v]) (by norm_num)
    simp only [invBasis, one_mul]; linarith
  · refine ⟨1, by norm_num, fun v => ?_⟩
    have h1 := hcoord 2 v
    have h2 : 1 + normSq3 v ≤ (1 + normSq3 v) ^ 2 :=
      le_self_pow₀ (by linarith [normSq3_nonneg_c v]) (by norm_num)
    simp only [invBasis, one_mul]; linarith
  · refine ⟨2 * Real.sqrt (2 / 3 : ℝ), by positivity, fun v => ?_⟩
    simp only [invBasis, energyMode, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hnn := normSq3_nonneg_c v
    have h1 : |(normSq3 v - 5) / 2 + 1| ≤ 2 * (1 + normSq3 v) ^ 2 := by
      have hrew : (normSq3 v - 5) / 2 + 1 = (normSq3 v - 3) / 2 := by ring
      rw [hrew, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h2 : |normSq3 v - 3| ≤ normSq3 v + 3 := by
        rw [abs_le]; constructor <;> linarith
      nlinarith
    have := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg (2 / 3 : ℝ))
    linarith

private lemma memLp_weighted_invBasis {α : ℝ} (hα : 0 < α) (i : Fin 5) :
    MemLp (fun v : Vec3 => (unitMaxwellian v) ^ α * invBasis i v) 2 (volume : Measure Vec3) := by
  obtain ⟨C, hC, hB⟩ := invBasis_poly_bound i
  have hCont : Continuous (fun v : Vec3 => (unitMaxwellian v) ^ α * invBasis i v) := by
    have hM : Continuous (fun v : Vec3 => (unitMaxwellian v) ^ α) :=
      Continuous.rpow_const (by unfold unitMaxwellian normSq3 dot3; fun_prop)
        (fun v => Or.inl (unitMaxwellian_pos_c v).ne')
    exact hM.mul (invBasis_continuous i)
  rw [memLp_two_iff_integrable_sq hCont.aestronglyMeasurable]
  have hInt := integrable_poly_mul_exp_c
    (F := fun v => ((2 * Real.pi) ^ (-(3 : ℝ) / 2)) ^ (2 * α) * (invBasis i v) ^ 2)
    (continuous_const.mul ((invBasis_continuous i).pow 2))
    (a := α) hα
    (C := ((2 * Real.pi) ^ (-(3 : ℝ) / 2)) ^ (2 * α) * C ^ 2)
    (fun v => by
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity) _), abs_of_nonneg (sq_nonneg _)]
      have hsq : (invBasis i v) ^ 2 ≤ C ^ 2 * (1 + normSq3 v) ^ 4 := by
        have h1 := pow_le_pow_left₀ (abs_nonneg _) (hB v) 2
        rw [sq_abs, mul_pow, ← pow_mul] at h1
        exact h1
      have := mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (2 * Real.pi) ^ (-(3 : ℝ) / 2)) (2 * α))
      linarith)
  refine hInt.congr (ae_of_all _ fun v => ?_)
  have hM : unitMaxwellian v = (2 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (-(normSq3 v) / 2) := rfl
  have hPow : ((unitMaxwellian v) ^ α) ^ 2 =
      ((2 * Real.pi) ^ (-(3 : ℝ) / 2)) ^ (2 * α) * Real.exp (-α * normSq3 v) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (unitMaxwellian_pos_c v).le]
    have h2a : α * ((2 : ℕ) : ℝ) = 2 * α := by push_cast; ring
    rw [h2a, hM, Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
    congr 2; ring
  calc ((2 * Real.pi) ^ (-(3 : ℝ) / 2)) ^ (2 * α) * (invBasis i v) ^ 2 * Real.exp (-α * normSq3 v)
      = (((2 * Real.pi) ^ (-(3 : ℝ) / 2)) ^ (2 * α) * Real.exp (-α * normSq3 v)) * (invBasis i v) ^ 2 := by ring
    _ = ((unitMaxwellian v) ^ α) ^ 2 * (invBasis i v) ^ 2 := by rw [hPow]
    _ = ((unitMaxwellian v) ^ α * invBasis i v) ^ 2 := by ring

private lemma gaussianExpect3D_odd_zero {F : Vec3 → ℝ}
    (hInt : Integrable (fun v : Vec3 => F v * unitMaxwellian v) volume)
    (hOdd : ∀ v : Vec3, F (smul3 (-1) v) = -F v) :
    gaussianExpect3D F = 0 := by
  unfold gaussianExpect3D
  rw [← integral_vec3_eq_iterated_c hInt]
  have hNeg : MeasurePreserving (MeasurableEquiv.neg Vec3) (volume : Measure Vec3) (volume : Measure Vec3) :=
    Measure.measurePreserving_neg (volume : Measure Vec3)
  have hEq : (∫ v : Vec3, F v * unitMaxwellian v) = ∫ v : Vec3, F (-v) * unitMaxwellian (-v) := by
    simpa using (hNeg.integral_comp (MeasurableEquiv.neg Vec3).measurableEmbedding
      (fun v : Vec3 => F v * unitMaxwellian v)).symm
  have hMneg : ∀ v : Vec3, unitMaxwellian (-v) = unitMaxwellian v := fun v => by
    unfold unitMaxwellian normSq3 dot3
    congr 4
    refine Finset.sum_congr rfl fun i _ => by simp
  have hFneg : ∀ v : Vec3, F (-v) = -F v := fun v => by
    have : -v = smul3 (-1) v := by funext i; simp [smul3]
    rw [this, hOdd]
  have hNegInt : (∫ v : Vec3, F (-v) * unitMaxwellian (-v)) = -(∫ v : Vec3, F v * unitMaxwellian v) := by
    simp_rw [hFneg, hMneg, neg_mul, integral_neg]
  linarith

private lemma invBasis_mul_integrable (i j : Fin 5) :
    Integrable (fun v : Vec3 => invBasis i v * invBasis j v * unitMaxwellian v) volume := by
  obtain ⟨Ci, hCi, hBi⟩ := invBasis_poly_bound i
  obtain ⟨Cj, hCj, hBj⟩ := invBasis_poly_bound j
  have hInt := integrable_poly_mul_exp_c
    (F := fun v => (2 * Real.pi) ^ (-(3 : ℝ) / 2) * (invBasis i v * invBasis j v))
    (continuous_const.mul ((invBasis_continuous i).mul (invBasis_continuous j)))
    (a := 1 / 2) (by norm_num)
    (C := (2 * Real.pi) ^ (-(3 : ℝ) / 2) * (Ci * Cj))
    (fun v => by
      rw [abs_mul, abs_of_pos (by positivity : 0 < (2 * Real.pi) ^ (-(3 : ℝ) / 2)), abs_mul]
      have hprod : |invBasis i v| * |invBasis j v| ≤ (Ci * Cj) * (1 + normSq3 v) ^ 4 := by
        calc |invBasis i v| * |invBasis j v|
            ≤ (Ci * (1 + normSq3 v) ^ 2) * (Cj * (1 + normSq3 v) ^ 2) :=
              mul_le_mul (hBi v) (hBj v) (abs_nonneg _) (by positivity)
          _ = (Ci * Cj) * (1 + normSq3 v) ^ 4 := by ring
      have := mul_le_mul_of_nonneg_left hprod (by positivity : (0 : ℝ) ≤ (2 * Real.pi) ^ (-(3 : ℝ) / 2))
      linarith)
  refine hInt.congr (ae_of_all _ fun v => ?_)
  unfold unitMaxwellian; ring_nf

private lemma invBasis_orthonormal (i j : Fin 5) :
    gaussianExpect3D (fun v => invBasis i v * invBasis j v) = if i = j then 1 else 0 := by
  have hGM := gaussian_moments_exact_proof
  have h1 : gaussianExpect3D (fun _ => 1) = 1 := hGM.1
  have he : gaussianExpect3D energyMode = -1 := hGM.2.1
  have he2 : gaussianExpect3D (fun v => (energyMode v) ^ 2) = 5 / 2 := hGM.2.2.1
  have hvv : ∀ a b : Fin 3, gaussianExpect3D (fun v => v a * v b) = kroneckerDelta a b := by
    intro a b
    have h0 := hGM.2.2.2.2.2 (0 : Vec3) a b
    -- The second moments of the coordinates come from bracket_eq_two_dirichlet_and_equilibrium_intensities_proof
    have hD := bracket_eq_two_dirichlet_and_equilibrium_intensities_proof 1
      (Pi.single a 1) (Pi.single b 1) 0 0
    have hEq : (fun v : Vec3 => (dot3 v (Pi.single a 1) + energyMode v * 0) *
        hydroTest (Pi.single b 1) 0 v) = fun v : Vec3 => v a * v b := by
      funext v
      unfold hydroTest dot3
      simp only [mul_zero, add_zero, zero_div]
      rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact (h (Finset.mem_univ b)).elim
      · intro k _ hk; simp [hk]
      · intro h; exact (h (Finset.mem_univ a)).elim
    have hDot : dot3 (Pi.single a (1 : ℝ)) (Pi.single b 1) + 0 * 0 = kroneckerDelta a b := by
      unfold dot3 kroneckerDelta
      rw [Finset.sum_eq_single a]
      · by_cases hab : a = b
        · simp [hab]
        · simp [hab]
      · intro k _ hk; simp [hk]
      · intro h; exact (h (Finset.mem_univ a)).elim
    rw [hEq, hDot] at hD
    exact hD.2.2.2
  have hadd : ∀ f g : Vec3 → ℝ,
      Integrable (fun v => f v * unitMaxwellian v) volume →
      Integrable (fun v => g v * unitMaxwellian v) volume →
      gaussianExpect3D (fun v => f v + g v) = gaussianExpect3D f + gaussianExpect3D g := by
    intro f g hf hg
    have hsum : Integrable (fun v => (f v + g v) * unitMaxwellian v) volume :=
      (hf.add hg).congr (ae_of_all _ fun v => by simp [add_mul])
    unfold gaussianExpect3D
    rw [← integral_vec3_eq_iterated_c hf, ← integral_vec3_eq_iterated_c hg,
      ← integral_vec3_eq_iterated_c hsum, ← integral_add hf hg]
    congr 1; funext v; ring
  have hsmul : ∀ c : ℝ, ∀ f : Vec3 → ℝ,
      gaussianExpect3D (fun v => c * f v) = c * gaussianExpect3D f := fun c f => by
    unfold gaussianExpect3D
    simp_rw [show ∀ x y z : ℝ, c * f ![x, y, z] * unitMaxwellian ![x, y, z] =
      c * (f ![x, y, z] * unitMaxwellian ![x, y, z]) by intros; ring, integral_const_mul]
  have hInt1 : Integrable (fun v : Vec3 => (1 : ℝ) * unitMaxwellian v) volume := by
    simpa [invBasis] using invBasis_mul_integrable 0 0
  have hIntE : Integrable (fun v : Vec3 => energyMode v * unitMaxwellian v) volume := by
    have h40 := invBasis_mul_integrable 4 0
    have hsub : Integrable (fun v : Vec3 =>
        (Real.sqrt (2 / 3 : ℝ))⁻¹ * (invBasis 4 v * invBasis 0 v * unitMaxwellian v) -
        (1 : ℝ) * unitMaxwellian v) volume := (h40.const_mul _).sub hInt1
    refine hsub.congr (ae_of_all _ fun v => ?_)
    have hpos : Real.sqrt (2 / 3 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    simp only [invBasis, mul_one]
    field_simp [hpos]; ring
  have hIntE2 : Integrable (fun v : Vec3 => (energyMode v) ^ 2 * unitMaxwellian v) volume := by
    have h44 := invBasis_mul_integrable 4 4
    have hcomb : Integrable (fun v : Vec3 =>
        (3 / 2 : ℝ) * (invBasis 4 v * invBasis 4 v * unitMaxwellian v) -
        2 * (energyMode v * unitMaxwellian v) - (1 : ℝ) * unitMaxwellian v) volume :=
      ((h44.const_mul _).sub (hIntE.const_mul 2)).sub hInt1
    refine hcomb.congr (ae_of_all _ fun v => ?_)
    simp only [invBasis]
    have hsq : Real.sqrt (2 / 3 : ℝ) * Real.sqrt (2 / 3 : ℝ) = 2 / 3 := Real.mul_self_sqrt (by norm_num)
    have hprod : (Real.sqrt (2 / 3 : ℝ) * (energyMode v + 1)) * (Real.sqrt (2 / 3 : ℝ) * (energyMode v + 1)) =
        (2 / 3 : ℝ) * (energyMode v + 1) ^ 2 := by
      calc _ = (Real.sqrt (2 / 3 : ℝ) * Real.sqrt (2 / 3 : ℝ)) * (energyMode v + 1) ^ 2 := by ring
        _ = (2 / 3 : ℝ) * (energyMode v + 1) ^ 2 := by rw [hsq]
    rw [hprod]; ring
  have hOddCase : ∀ a b : Fin 5,
      (∀ v : Vec3, invBasis a (smul3 (-1) v) * invBasis b (smul3 (-1) v) =
        -(invBasis a v * invBasis b v)) →
      gaussianExpect3D (fun v => invBasis a v * invBasis b v) = 0 := fun a b hOdd =>
    gaussianExpect3D_odd_zero (invBasis_mul_integrable a b) hOdd
  fin_cases i <;> fin_cases j
  · simpa [invBasis] using h1
  · exact hOddCase 0 1 fun v => by simp [invBasis, smul3]
  · exact hOddCase 0 2 fun v => by simp [invBasis, smul3]
  · exact hOddCase 0 3 fun v => by simp [invBasis, smul3]
  · change gaussianExpect3D (fun v => invBasis 0 v * invBasis 4 v) = 0
    have hEq : (fun v : Vec3 => invBasis 0 v * invBasis 4 v) =
        fun v => Real.sqrt (2 / 3 : ℝ) * (energyMode v + 1) := by funext v; simp [invBasis]
    rw [hEq, hsmul, hadd _ _ hIntE hInt1, he, h1]; ring
  · exact hOddCase 1 0 fun v => by simp [invBasis, smul3]
  · simpa [invBasis, kroneckerDelta] using hvv 0 0
  · simpa [invBasis, kroneckerDelta] using hvv 0 1
  · simpa [invBasis, kroneckerDelta] using hvv 0 2
  · exact hOddCase 1 4 fun v => by
      have heS : energyMode (smul3 (-1) v) = energyMode v := by
        unfold energyMode normSq3 dot3 smul3; congr 2; refine Finset.sum_congr rfl fun k _ => by ring
      simp [invBasis, smul3, heS]
  · exact hOddCase 2 0 fun v => by simp [invBasis, smul3]
  · simpa [invBasis, kroneckerDelta] using hvv 1 0
  · simpa [invBasis, kroneckerDelta] using hvv 1 1
  · simpa [invBasis, kroneckerDelta] using hvv 1 2
  · exact hOddCase 2 4 fun v => by
      have heS : energyMode (smul3 (-1) v) = energyMode v := by
        unfold energyMode normSq3 dot3 smul3; congr 2; refine Finset.sum_congr rfl fun k _ => by ring
      simp [invBasis, smul3, heS]
  · exact hOddCase 3 0 fun v => by simp [invBasis, smul3]
  · simpa [invBasis, kroneckerDelta] using hvv 2 0
  · simpa [invBasis, kroneckerDelta] using hvv 2 1
  · simpa [invBasis, kroneckerDelta] using hvv 2 2
  · exact hOddCase 3 4 fun v => by
      have heS : energyMode (smul3 (-1) v) = energyMode v := by
        unfold energyMode normSq3 dot3 smul3; congr 2; refine Finset.sum_congr rfl fun k _ => by ring
      simp [invBasis, smul3, heS]
  · change gaussianExpect3D (fun v => invBasis 4 v * invBasis 0 v) = 0
    have hEq : (fun v : Vec3 => invBasis 4 v * invBasis 0 v) =
        fun v => Real.sqrt (2 / 3 : ℝ) * (energyMode v + 1) := by funext v; simp [invBasis]
    rw [hEq, hsmul, hadd _ _ hIntE hInt1, he, h1]; ring
  · exact hOddCase 4 1 fun v => by
      have heS : energyMode (smul3 (-1) v) = energyMode v := by
        unfold energyMode normSq3 dot3 smul3; congr 2; refine Finset.sum_congr rfl fun k _ => by ring
      simp [invBasis, smul3, heS]
  · exact hOddCase 4 2 fun v => by
      have heS : energyMode (smul3 (-1) v) = energyMode v := by
        unfold energyMode normSq3 dot3 smul3; congr 2; refine Finset.sum_congr rfl fun k _ => by ring
      simp [invBasis, smul3, heS]
  · exact hOddCase 4 3 fun v => by
      have heS : energyMode (smul3 (-1) v) = energyMode v := by
        unfold energyMode normSq3 dot3 smul3; congr 2; refine Finset.sum_congr rfl fun k _ => by ring
      simp [invBasis, smul3, heS]
  · change gaussianExpect3D (fun v => invBasis 4 v * invBasis 4 v) = 1
    have hsq : Real.sqrt (2 / 3 : ℝ) * Real.sqrt (2 / 3 : ℝ) = 2 / 3 := Real.mul_self_sqrt (by norm_num)
    have hEq : (fun v : Vec3 => invBasis 4 v * invBasis 4 v) =
        fun v => (2 / 3 : ℝ) * ((energyMode v) ^ 2 + (2 * energyMode v + 1)) := by
      funext v; simp only [invBasis]
      calc (Real.sqrt (2 / 3 : ℝ) * (energyMode v + 1)) * (Real.sqrt (2 / 3 : ℝ) * (energyMode v + 1))
          = (Real.sqrt (2 / 3 : ℝ) * Real.sqrt (2 / 3 : ℝ)) * (energyMode v + 1) ^ 2 := by ring
        _ = (2 / 3 : ℝ) * (energyMode v + 1) ^ 2 := by rw [hsq]
        _ = (2 / 3 : ℝ) * ((energyMode v) ^ 2 + (2 * energyMode v + 1)) := by ring
    have hInt2E1 : Integrable (fun v : Vec3 => (2 * energyMode v + 1) * unitMaxwellian v) volume :=
      ((hIntE.const_mul 2).add hInt1).congr (ae_of_all _ fun v => by simp; ring)
    rw [hEq, hsmul, hadd _ _ hIntE2 hInt2E1, hadd _ _ (hIntE.const_mul 2 |>.congr (ae_of_all _ fun v => by ring)) hInt1,
      hsmul 2 energyMode, he2, he, h1]
    norm_num

/-- Symmetry of the conjugated Carleman kernel at `b = 1`: `K_1(v, w) = K_1(w, v)`. -/
private lemma carlemanKernel_one_symm (v w : Vec3) :
    carlemanKernel 1 v w = carlemanKernel 1 w v := by
  unfold carlemanKernel
  by_cases hvw : v = w
  · subst hvw; simp
  · have hwv : w ≠ v := Ne.symm hvw
    rw [ite_eq_right hvw, ite_eq_right hwv]
    dsimp only
    have hr : norm3 (sub3 v w) = norm3 (sub3 w v) := by
      unfold norm3 normSq3 dot3 sub3
      congr 1; refine Finset.sum_congr rfl fun i _ => by ring
    have hn : smul3 (norm3 (sub3 v w))⁻¹ (sub3 v w) =
        smul3 (-1) (smul3 (norm3 (sub3 w v))⁻¹ (sub3 w v)) := by
      rw [hr]; funext i; simp [smul3, sub3]; ring
    have hsq1 : (dot3 v (smul3 (norm3 (sub3 v w))⁻¹ (sub3 v w))) ^ 2 =
        (dot3 v (smul3 (norm3 (sub3 w v))⁻¹ (sub3 w v))) ^ 2 := by
      rw [hn, dot3_smul_right]; ring
    have hsq2 : (dot3 w (smul3 (norm3 (sub3 v w))⁻¹ (sub3 v w))) ^ 2 =
        (dot3 w (smul3 (norm3 (sub3 w v))⁻¹ (sub3 w v))) ^ 2 := by
      rw [hn, dot3_smul_right]; ring
    rw [hsq1, hsq2, hr]
    ring_nf

/-- The operators of Lemma 3.1 on `L²(ℝ³)`, for `0 < b < 2`. There are bounded operators with these properties.
1. `K_op` is the integral operator with the kernel `K_b` of (3.3). It is compact, and symmetric if `b = 1`.
2. `P_op = ∑ᵢ ⟨φ i, ·⟩ ψ i` with `φ i = M^{1-b/2} invBasis i`, `ψ i = M^{b/2} invBasis i` and `⟨φ i, ψ j⟩ = δ_{ij}`. It is
   compact and a projection, and symmetric if `b = 1`.
3. `invFreqOp` is the multiplication by `λ⁻¹`. It is injective and symmetric.
4. `(K_op - P_op) λ⁻¹` is compact.
5. If `b ≤ 1`, the multiplication `J_b` by `M^{(1-b)/2}` is bounded and injective. It stands for `L²(M^b) ⊂ L²(M)`. -/
theorem concrete_hard_sphere_L2_operators_proof
    (b : ℝ) (hb0 : 0 < b) (hb2 : b < 2) :
    ∃ (K_op P_op invFreqOp : L2Vec3 →L[ℝ] L2Vec3) (φ ψ : Fin 5 → L2Vec3),
      IsCompactOperator K_op ∧
      (∀ f : L2Vec3, (K_op f : Vec3 → ℝ) =ᵐ[volume] fun v => ∫ w : Vec3, carlemanKernel b v w * f w) ∧
      (b = 1 → ∀ f g : L2Vec3, inner ℝ (K_op f) g = inner ℝ f (K_op g)) ∧
      (∀ i : Fin 5, (φ i : Vec3 → ℝ) =ᵐ[volume] fun v => (unitMaxwellian v) ^ (1 - b / 2) * invBasis i v) ∧
      (∀ i : Fin 5, (ψ i : Vec3 → ℝ) =ᵐ[volume] fun v => (unitMaxwellian v) ^ (b / 2) * invBasis i v) ∧
      (∀ i j : Fin 5, inner ℝ (φ i) (ψ j) = if i = j then 1 else 0) ∧
      P_op = ∑ i : Fin 5, (innerSL ℝ (φ i)).smulRight (ψ i) ∧
      IsCompactOperator P_op ∧
      P_op.comp P_op = P_op ∧
      (b = 1 → ∀ f g : L2Vec3, inner ℝ (P_op f) g = inner ℝ f (P_op g)) ∧
      Function.Injective invFreqOp ∧
      (∀ f g : L2Vec3, inner ℝ (invFreqOp f) g = inner ℝ f (invFreqOp g)) ∧
      (∀ f : L2Vec3, (invFreqOp f : Vec3 → ℝ) =ᵐ[volume] fun v => (collisionFreq v)⁻¹ * f v) ∧
      IsCompactOperator ((K_op - P_op).comp invFreqOp) ∧
      (b ≤ 1 → ∃ J_b : L2Vec3 →L[ℝ] L2Vec3,
        Function.Injective J_b ∧
        ∀ f : L2Vec3, (J_b f : Vec3 → ℝ) =ᵐ[volume]
          fun v => (unitMaxwellian v) ^ ((1 - b) / 2) * f v) := by
  -- 1. The operator K_op with the Carleman kernel
  obtain ⟨K_op, hKComp, hKRep⟩ := carleman_operator_compact_on_L2_proof b hb0 hb2
  -- 2. The multiplication invFreqOp by λ⁻¹
  obtain ⟨c₁, _c₂, hc₁, _hc₂, hFreq⟩ := collision_freq_comparable_proof
  have hFreqPos : ∀ v : Vec3, 0 < collisionFreq v := fun v => by
    have hw : 1 ≤ weightM v := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [normSq3_nonneg_c v])
    nlinarith [(hFreq v).1]
  have hInvBound : ∀ v : Vec3, |(collisionFreq v)⁻¹| ≤ c₁⁻¹ := fun v => by
    rw [abs_of_pos (inv_pos.mpr (hFreqPos v))]
    have hw : 1 ≤ weightM v := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [normSq3_nonneg_c v])
    exact inv_anti₀ hc₁ (by nlinarith [(hFreq v).1])
  have hInvMeas : Measurable (fun v : Vec3 => (collisionFreq v)⁻¹) :=
    continuous_collisionFreq.measurable.inv
  let invFreqOp : L2Vec3 →L[ℝ] L2Vec3 :=
    mulOpL2 (fun v => (collisionFreq v)⁻¹) hInvMeas (inv_nonneg.mpr hc₁.le) hInvBound
  -- 3. The projection P_op onto M^{b/2} N
  let φ : Fin 5 → L2Vec3 := fun i =>
    (memLp_weighted_invBasis (α := 1 - b / 2) (by linarith) i).toLp _
  let ψ : Fin 5 → L2Vec3 := fun i =>
    (memLp_weighted_invBasis (α := b / 2) (by linarith) i).toLp _
  let P_op : L2Vec3 →L[ℝ] L2Vec3 :=
    ∑ i : Fin 5, (innerSL ℝ (φ i)).smulRight (ψ i)
  have hInner_ψ_φ : ∀ i j : Fin 5, inner ℝ (φ i) (ψ j) = if i = j then 1 else 0 := by
    intro i j
    rw [L2.inner_def]
    have hEq : (fun v : Vec3 => inner ℝ ((φ i : Vec3 → ℝ) v) ((ψ j : Vec3 → ℝ) v)) =ᵐ[volume]
        fun v : Vec3 => invBasis i v * invBasis j v * unitMaxwellian v := by
      filter_upwards [MemLp.coeFn_toLp (memLp_weighted_invBasis (α := 1 - b / 2) (by linarith) i),
        MemLp.coeFn_toLp (memLp_weighted_invBasis (α := b / 2) (by linarith) j)] with v hφv hψv
      simp only [RCLike.inner_apply, conj_trivial]
      change (ψ j : Vec3 → ℝ) v * (φ i : Vec3 → ℝ) v = _
      rw [hφv, hψv]
      have hMpow : (unitMaxwellian v) ^ (b / 2) * (unitMaxwellian v) ^ (1 - b / 2) =
          unitMaxwellian v := by
        rw [← Real.rpow_add (unitMaxwellian_pos_c v)]
        have : b / 2 + (1 - b / 2) = 1 := by ring
        rw [this, Real.rpow_one]
      calc ((unitMaxwellian v) ^ (b / 2) * invBasis j v) *
              ((unitMaxwellian v) ^ (1 - b / 2) * invBasis i v)
          = ((unitMaxwellian v) ^ (b / 2) * (unitMaxwellian v) ^ (1 - b / 2)) *
              (invBasis i v * invBasis j v) := by ring
        _ = invBasis i v * invBasis j v * unitMaxwellian v := by rw [hMpow]; ring
    rw [integral_congr_ae hEq, integral_vec3_eq_iterated_c (invBasis_mul_integrable i j)]
    exact invBasis_orthonormal i j
  have hPComp : IsCompactOperator P_op := by
    have hRank1 : ∀ i : Fin 5, IsCompactOperator ((innerSL ℝ (φ i)).smulRight (ψ i)) := fun i => by
      have h1 : IsCompactOperator (innerSL ℝ (φ i) : L2Vec3 → ℝ) :=
        (isCompactOperator_id (E := ℝ)).comp_clm (innerSL ℝ (φ i))
      have hsm : ((ContinuousLinearMap.id ℝ ℝ).smulRight (ψ i)).comp (innerSL ℝ (φ i)) =
          (innerSL ℝ (φ i)).smulRight (ψ i) := by ext x; simp
      rw [← hsm]
      exact h1.clm_comp ((ContinuousLinearMap.id ℝ ℝ).smulRight (ψ i))
    have hSum : ∀ s : Finset (Fin 5),
        IsCompactOperator ((∑ i ∈ s, (innerSL ℝ (φ i)).smulRight (ψ i) : L2Vec3 →L[ℝ] L2Vec3) :
          L2Vec3 → L2Vec3) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simpa using (isCompactOperator_zero : IsCompactOperator (0 : L2Vec3 → L2Vec3))
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact (hRank1 a).add ih
    exact hSum Finset.univ
  have hPIdem : P_op.comp P_op = P_op := by
    ext1 f
    simp only [ContinuousLinearMap.comp_apply, P_op, sum_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, map_sum, map_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp_rw [hInner_ψ_φ, ite_smul, one_smul, zero_smul]
    rw [Finset.sum_ite_eq' Finset.univ j]
    simp
  have hPSymm : b = 1 → ∀ f g : L2Vec3, inner ℝ (P_op f) g = inner ℝ f (P_op g) := by
    rintro rfl f g
    have hφψ : ∀ i : Fin 5, φ i = ψ i := fun i => by
      apply Lp.ext_iff.mpr
      filter_upwards [MemLp.coeFn_toLp (memLp_weighted_invBasis (α := 1 - 1 / 2) (by norm_num) i),
        MemLp.coeFn_toLp (memLp_weighted_invBasis (α := 1 / 2) (by norm_num) i)] with v h1 h2
      rw [h1, h2]
      norm_num
    simp only [P_op, sum_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, sum_inner, inner_sum, inner_smul_left, inner_smul_right, conj_trivial]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hφψ i, real_inner_comm (ψ i) f]
    ring
  -- 4. Symmetry of K_op at b = 1 via Fubini + Schur integrability + K_1(v, w) = K_1(w, v)
  have hKSymm : b = 1 → ∀ f g : L2Vec3, inner ℝ (K_op f) g = inner ℝ f (K_op g) := by
    rintro rfl f g
    obtain ⟨⟨C_b, hCb_pos, hRow, hCol⟩, _, _⟩ := carleman_kernel_schur_and_local_hs_proof 1 zero_lt_one one_lt_two
    have hRowBdd : ∀ v : Vec3, (∫ w : Vec3, |carlemanKernel 1 v w|) ≤ C_b := fun v =>
      le_trans (hRow v).2 ((div_le_iff₀ (by
        have : 1 ≤ weightM v := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [normSq3_nonneg_c v])
        linarith)).mpr (by
          have : 1 ≤ weightM v := by
            rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [normSq3_nonneg_c v])
          nlinarith))
    have hColBdd : ∀ w : Vec3, (∫ v : Vec3, |carlemanKernel 1 v w|) ≤ C_b := fun w =>
      le_trans (hCol w).2 ((div_le_iff₀ (by
        have : 1 ≤ weightM w := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [normSq3_nonneg_c w])
        linarith)).mpr (by
          have : 1 ≤ weightM w := by
            rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [normSq3_nonneg_c w])
          nlinarith))
    have hKmeas : Measurable (fun p : Vec3 × Vec3 => carlemanKernel 1 p.1 p.2) := by
      unfold carlemanKernel
      have hdiag : MeasurableSet {p : Vec3 × Vec3 | p.1 = p.2} := isClosed_eq continuous_fst continuous_snd |>.measurableSet
      refine Measurable.ite hdiag measurable_const ?_
      have hsub : Continuous (fun p : Vec3 × Vec3 => sub3 p.1 p.2) :=
        continuous_pi fun i => (continuous_apply i).comp continuous_fst |>.sub ((continuous_apply i).comp continuous_snd)
      have hnorm : Continuous (fun p : Vec3 × Vec3 => norm3 (sub3 p.1 p.2)) :=
        Real.continuous_sqrt.comp (by unfold normSq3 dot3; exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hsub).mul ((continuous_apply i).comp hsub))
      have hM1 : Continuous (fun p : Vec3 × Vec3 => unitMaxwellian p.1) := by
        unfold unitMaxwellian normSq3 dot3; fun_prop
      have hM2 : Continuous (fun p : Vec3 × Vec3 => unitMaxwellian p.2) := by
        unfold unitMaxwellian normSq3 dot3; fun_prop
      have hn : Measurable (fun p : Vec3 × Vec3 => smul3 (norm3 (sub3 p.1 p.2))⁻¹ (sub3 p.1 p.2)) :=
        measurable_pi_iff.mpr fun i => (hnorm.measurable.inv).mul ((measurable_pi_apply i).comp hsub.measurable)
      have hdot1 : Measurable (fun p : Vec3 × Vec3 => dot3 p.1 (smul3 (norm3 (sub3 p.1 p.2))⁻¹ (sub3 p.1 p.2))) :=
        Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).comp measurable_fst).mul ((measurable_pi_apply i).comp hn)
      have hdot2 : Measurable (fun p : Vec3 × Vec3 => dot3 p.2 (smul3 (norm3 (sub3 p.1 p.2))⁻¹ (sub3 p.1 p.2))) :=
        Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).comp measurable_snd).mul ((measurable_pi_apply i).comp hn)
      exact ((measurable_const.div (measurable_const.mul hnorm.measurable)).mul
        (Real.measurable_exp.comp ((((measurable_const.mul (hdot1.pow_const 2)).add
          (measurable_const.mul (hdot2.pow_const 2))).div_const 4).neg))).sub
        (((measurable_const.mul hnorm.measurable).mul (hM1.measurable.pow_const _)).mul (hM2.measurable.pow_const _))
    have hProdInt : Integrable (fun p : Vec3 × Vec3 => carlemanKernel 1 p.1 p.2 * f p.2 * g p.1)
        ((volume : Measure Vec3).prod (volume : Measure Vec3)) := by
      have hMeas : AEStronglyMeasurable
          (fun p : Vec3 × Vec3 => carlemanKernel 1 p.1 p.2 * f p.2 * g p.1) (volume.prod volume) :=
        ((hKmeas.aestronglyMeasurable.mul
          ((Lp.aestronglyMeasurable f).comp_snd)).mul
          ((Lp.aestronglyMeasurable g).comp_fst))
      have hSqF : Integrable (fun w : Vec3 => (f w) ^ 2) volume :=
        (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
      have hSqG : Integrable (fun v : Vec3 => (g v) ^ 2) volume :=
        (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)
      have hKabsMeas : Measurable (fun p : Vec3 × Vec3 => |carlemanKernel 1 p.1 p.2|) :=
        continuous_abs.measurable.comp hKmeas
      have hFpartMeas : AEStronglyMeasurable
          (fun p : Vec3 × Vec3 => |carlemanKernel 1 p.1 p.2| * (f p.2) ^ 2) (volume.prod volume) :=
        hKabsMeas.aestronglyMeasurable.mul (hSqF.aestronglyMeasurable.comp_snd)
      have hGpartMeas : AEStronglyMeasurable
          (fun p : Vec3 × Vec3 => |carlemanKernel 1 p.1 p.2| * (g p.1) ^ 2) (volume.prod volume) :=
        hKabsMeas.aestronglyMeasurable.mul (hSqG.aestronglyMeasurable.comp_fst)
      have hFpart : Integrable (fun p : Vec3 × Vec3 => |carlemanKernel 1 p.1 p.2| * (f p.2) ^ 2)
          (volume.prod volume) := by
        rw [integrable_prod_iff' hFpartMeas]
        refine ⟨ae_of_all _ fun w => (hCol w).1.mul_const ((f w) ^ 2), ?_⟩
        refine Integrable.mono' (hSqF.const_mul C_b) ?_ (ae_of_all _ fun w => ?_)
        · exact (hFpartMeas.norm.comp_quasiMeasurePreserving
            Measure.measurePreserving_swap.quasiMeasurePreserving).integral_prod_right'
        · rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
          have hEq : (fun v : Vec3 => ‖|carlemanKernel 1 v w| * (f w) ^ 2‖) =
              fun v => |carlemanKernel 1 v w| * (f w) ^ 2 := funext fun v => by
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))]
          rw [hEq, integral_mul_const]
          exact mul_le_mul_of_nonneg_right (hColBdd w) (sq_nonneg _)
      have hGpart : Integrable (fun p : Vec3 × Vec3 => |carlemanKernel 1 p.1 p.2| * (g p.1) ^ 2)
          (volume.prod volume) := by
        rw [integrable_prod_iff hGpartMeas]
        refine ⟨ae_of_all _ fun v => (hRow v).1.mul_const ((g v) ^ 2), ?_⟩
        refine Integrable.mono' (hSqG.const_mul C_b) ?_ (ae_of_all _ fun v => ?_)
        · exact AEStronglyMeasurable.integral_prod_right' hGpartMeas.norm
        · rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
          have hEq : (fun w : Vec3 => ‖|carlemanKernel 1 v w| * (g v) ^ 2‖) =
              fun w => |carlemanKernel 1 v w| * (g v) ^ 2 := funext fun w => by
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))]
          rw [hEq, integral_mul_const]
          exact mul_le_mul_of_nonneg_right (hRowBdd v) (sq_nonneg _)
      refine Integrable.mono' ((hFpart.add hGpart).const_mul (1 / 2 : ℝ)) hMeas (ae_of_all _ fun p => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have hab : |f p.2| * |g p.1| ≤ (1 / 2 : ℝ) * ((f p.2) ^ 2 + (g p.1) ^ 2) := by
        nlinarith [sq_nonneg (|f p.2| - |g p.1|), sq_abs (f p.2), sq_abs (g p.1)]
      have h1 := mul_le_mul_of_nonneg_left hab (abs_nonneg (carlemanKernel 1 p.1 p.2))
      simp only [Pi.add_apply]
      linarith
    rw [L2.inner_def, L2.inner_def]
    have hL : (∫ v : Vec3, inner ℝ ((K_op f : Vec3 → ℝ) v) ((g : Vec3 → ℝ) v)) =
        ∫ v : Vec3, ∫ w : Vec3, carlemanKernel 1 v w * f w * g v := by
      refine integral_congr_ae ?_
      filter_upwards [(hKRep f).2] with v hv
      simp only [RCLike.inner_apply, conj_trivial]
      change g v * (K_op f : Vec3 → ℝ) v = _
      rw [hv, ← integral_const_mul]
      congr 1; funext w; ring
    have hR : (∫ w : Vec3, inner ℝ ((f : Vec3 → ℝ) w) ((K_op g : Vec3 → ℝ) w)) =
        ∫ w : Vec3, ∫ v : Vec3, carlemanKernel 1 v w * f w * g v := by
      refine integral_congr_ae ?_
      filter_upwards [(hKRep g).2] with w hw
      simp only [RCLike.inner_apply, conj_trivial]
      change (K_op g : Vec3 → ℝ) w * f w = _
      rw [hw, ← integral_mul_const]
      congr 1; funext v
      rw [carlemanKernel_one_symm w v]; ring
    rw [hL, hR]
    exact MeasureTheory.integral_integral_swap hProdInt
  -- 5. Collect the properties, with the embedding J_b for b ≤ 1
  refine ⟨K_op, P_op, invFreqOp, φ, ψ,
    hKComp, fun f => (hKRep f).2, hKSymm,
    fun i => MemLp.coeFn_toLp (memLp_weighted_invBasis (α := 1 - b / 2) (by linarith) i),
    fun i => MemLp.coeFn_toLp (memLp_weighted_invBasis (α := b / 2) (by linarith) i),
    hInner_ψ_φ, rfl,
    hPComp, hPIdem, hPSymm,
    mulOpL2_injective_of_pos _ hInvMeas _ hInvBound (fun v => inv_pos.mpr (hFreqPos v)),
    mulOpL2_symm _ hInvMeas _ hInvBound,
    mulOpL2_coeFn _ hInvMeas _ hInvBound,
    (hKComp.sub hPComp).comp_clm invFreqOp, ?_⟩
  intro hb1
  have hMle1 : ∀ v : Vec3, unitMaxwellian v ≤ 1 := fun v => by
    unfold unitMaxwellian
    have h1 : (2 * Real.pi) ^ (-(3 : ℝ) / 2) ≤ 1 := by
      have hge1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
      exact Real.rpow_le_one_of_one_le_of_nonpos hge1 (by norm_num)
    have h2 : Real.exp (-(normSq3 v) / 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [normSq3_nonneg_c v])
    nlinarith [Real.exp_pos (-(normSq3 v) / 2)]
  have hJMeas : Measurable (fun v : Vec3 => (unitMaxwellian v) ^ ((1 - b) / 2)) :=
    (Continuous.rpow_const (by unfold unitMaxwellian normSq3 dot3; fun_prop)
      (fun v => Or.inl (unitMaxwellian_pos_c v).ne')).measurable
  have hJBound : ∀ v : Vec3, |(unitMaxwellian v) ^ ((1 - b) / 2)| ≤ 1 := fun v => by
    rw [abs_of_pos (Real.rpow_pos_of_pos (unitMaxwellian_pos_c v) _)]
    exact Real.rpow_le_one (unitMaxwellian_pos_c v).le (hMle1 v) (by linarith)
  refine ⟨mulOpL2 (fun v => (unitMaxwellian v) ^ ((1 - b) / 2)) hJMeas zero_le_one hJBound,
    mulOpL2_injective_of_pos _ hJMeas zero_le_one hJBound
      (fun v => Real.rpow_pos_of_pos (unitMaxwellian_pos_c v) _),
    mulOpL2_coeFn _ hJMeas zero_le_one hJBound⟩

/-! ### Continuity of the rows of the kernel in `L²`, and null vectors of `λ - K_1` -/

private noncomputable def k1Gain (v w : Vec3) : ℝ :=
  if v = w then 0
  else
    let r := norm3 (sub3 v w)
    let n := smul3 r⁻¹ (sub3 v w)
    (2 / (Real.sqrt (2 * Real.pi) * r)) *
      Real.exp (-(((dot3 v n) ^ 2 + (dot3 w n) ^ 2) / 4))

private noncomputable def k1Loss (v w : Vec3) : ℝ :=
  Real.pi * norm3 (sub3 v w) * (unitMaxwellian v) ^ ((1 : ℝ) / 2) * (unitMaxwellian w) ^ ((1 : ℝ) / 2)

private noncomputable def k1GainDom (u : Vec3) : ℝ :=
  if u = 0 then 0
  else (2 / (Real.sqrt (2 * Real.pi) * norm3 u)) * Real.exp (-(normSq3 u) / 8)

private lemma carlemanKernel_one_eq_sub (v w : Vec3) :
    carlemanKernel 1 v w = k1Gain v w - k1Loss v w := by
  unfold carlemanKernel k1Gain k1Loss
  by_cases hvw : v = w
  · subst hvw
    have h0 : norm3 (sub3 v v) = 0 := by
      have : sub3 v v = 0 := by funext i; simp [sub3]
      rw [this]; simp [norm3, normSq3, dot3]
    simp [h0]
  · rw [ite_eq_right hvw, ite_eq_right hvw]
    have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    have h2 : (2 : ℝ) - 1 = 1 := by norm_num
    simp only [one_mul, h1, h2]

private lemma k1Gain_nonneg (v w : Vec3) : 0 ≤ k1Gain v w := by
  unfold k1Gain
  split_ifs
  · exact le_rfl
  · unfold norm3; positivity

private lemma k1Gain_shift_le_dom (v u : Vec3) :
    k1Gain v (add3 v u) ≤ k1GainDom u := by
  unfold k1Gain k1GainDom
  by_cases hu : u = 0
  · subst hu
    have hEq : v = add3 v 0 := by funext i; simp [add3]
    rw [ite_eq_left hEq, ite_eq_left rfl]
  · have hne : v ≠ add3 v u := by
      intro heq
      apply hu
      funext i
      have hi := congrFun heq i
      simp only [add3] at hi
      simp only [Pi.zero_apply]
      linarith
    rw [ite_eq_right hne, ite_eq_right hu]
    dsimp only
    have hsub : sub3 v (add3 v u) = smul3 (-1) u := by funext i; simp [sub3, add3, smul3]
    have hr : norm3 (sub3 v (add3 v u)) = norm3 u := by
      rw [hsub]; unfold norm3 normSq3 dot3 smul3
      congr 1; refine Finset.sum_congr rfl fun i _ => by ring
    have huSqPos : 0 < normSq3 u :=
      lt_of_le_of_ne (normSq3_nonneg_c u) (Ne.symm (mt (normSq3_eq_zero_iff u).mp hu))
    have huPos : 0 < norm3 u := Real.sqrt_pos.mpr huSqPos
    let n : Vec3 := smul3 (norm3 u)⁻¹ (sub3 v (add3 v u))
    have hdotU : dot3 u n = -norm3 u := by
      dsimp only [n]
      rw [hsub, dot3_smul_right, dot3_smul_right]
      have hsq : dot3 u u = norm3 u * norm3 u := (Real.mul_self_sqrt huSqPos.le).symm
      rw [hsq]; field_simp [huPos.ne']
    have hdotAdd : dot3 (add3 v u) n = dot3 v n - norm3 u := by
      rw [dot3_add_left, hdotU]; ring
    have hquad : normSq3 u / 8 ≤ ((dot3 v n) ^ 2 + (dot3 (add3 v u) n) ^ 2) / 4 := by
      rw [hdotAdd]
      have hsq : (norm3 u) ^ 2 = normSq3 u := Real.sq_sqrt huSqPos.le
      nlinarith [sq_nonneg (2 * dot3 v n - norm3 u)]
    rw [hr]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)

private lemma k1GainDom_sq_integrable :
    Integrable (fun u : Vec3 => (k1GainDom u) ^ 2) (volume : Measure Vec3) := by
  obtain ⟨_, _, ⟨_, _, ⟨hK0, _⟩⟩⟩ := carleman_kernel_schur_and_local_hs_proof 1 zero_lt_one one_lt_two
  have hK0Int : Integrable (fun u : Vec3 => (carlemanKernel 1 0 u) ^ 2) volume := (hK0 0).1
  have hLoss0Int : Integrable (fun u : Vec3 => (k1Loss 0 u) ^ 2) volume := by
    have hCont : Continuous (fun u : Vec3 =>
        Real.pi ^ 2 * (unitMaxwellian 0) * ((2 * Real.pi) ^ (-(3 : ℝ) / 2)) * normSq3 u) := by
      unfold normSq3 dot3; fun_prop
    have hI := integrable_poly_mul_exp_c hCont (a := 1 / 2) (by norm_num)
      (C := Real.pi ^ 2 * unitMaxwellian 0 * (2 * Real.pi) ^ (-(3 : ℝ) / 2)) (fun u => by
        have hnn : 0 ≤ normSq3 u := normSq3_nonneg_c u
        have hpos : 0 ≤ Real.pi ^ 2 * unitMaxwellian 0 * (2 * Real.pi) ^ (-(3 : ℝ) / 2) := by
          have := unitMaxwellian_pos_c 0; positivity
        rw [abs_of_nonneg (mul_nonneg hpos hnn)]
        have hp : normSq3 u ≤ (1 + normSq3 u) ^ 4 := by
          calc normSq3 u ≤ 1 + normSq3 u := by linarith
            _ ≤ (1 + normSq3 u) ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
        exact mul_le_mul_of_nonneg_left hp hpos)
    refine hI.congr (ae_of_all _ fun u => ?_)
    dsimp only
    unfold k1Loss
    have hsub : norm3 (sub3 0 u) = norm3 u := by
      unfold norm3 normSq3 dot3 sub3; congr 1; refine Finset.sum_congr rfl fun i _ => by simp
    have hnsq : (norm3 u) ^ 2 = normSq3 u := Real.sq_sqrt (normSq3_nonneg_c u)
    have hM0 : ((unitMaxwellian 0) ^ ((1 : ℝ) / 2)) ^ 2 = unitMaxwellian 0 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (unitMaxwellian_pos_c 0).le]; norm_num
    have hMu : ((unitMaxwellian u) ^ ((1 : ℝ) / 2)) ^ 2 = unitMaxwellian u := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (unitMaxwellian_pos_c u).le]; norm_num
    have hMuDef : unitMaxwellian u = (2 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (-(1 / 2 : ℝ) * normSq3 u) := by
      unfold unitMaxwellian; congr 2; ring
    rw [hsub]
    calc Real.pi ^ 2 * unitMaxwellian 0 * (2 * Real.pi) ^ (-(3 : ℝ) / 2) * normSq3 u *
            Real.exp (-(1 / 2 : ℝ) * normSq3 u)
        = Real.pi ^ 2 * normSq3 u * unitMaxwellian 0 *
            ((2 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (-(1 / 2 : ℝ) * normSq3 u)) := by ring
      _ = Real.pi ^ 2 * (norm3 u) ^ 2 * ((unitMaxwellian 0) ^ ((1 : ℝ) / 2)) ^ 2 *
            ((unitMaxwellian u) ^ ((1 : ℝ) / 2)) ^ 2 := by rw [← hMuDef, ← hnsq, hM0, hMu]
      _ = (Real.pi * norm3 u * (unitMaxwellian 0) ^ ((1 : ℝ) / 2) *
            (unitMaxwellian u) ^ ((1 : ℝ) / 2)) ^ 2 := by ring
  have hGain0Int : Integrable (fun u : Vec3 => (k1Gain 0 u) ^ 2) volume := by
    have hMeas : Measurable (fun u : Vec3 => (k1Gain 0 u) ^ 2) := by
      unfold k1Gain
      have h0 : MeasurableSet {u : Vec3 | (0 : Vec3) = u} :=
        (isClosed_eq continuous_const continuous_id).measurableSet
      refine (Measurable.ite h0 measurable_const ?_).pow_const 2
      have hsub : Continuous (fun u : Vec3 => sub3 0 u) :=
        continuous_pi fun i => continuous_const.sub (continuous_apply i)
      have hnorm : Continuous (fun u : Vec3 => norm3 (sub3 0 u)) :=
        Real.continuous_sqrt.comp (by unfold normSq3 dot3; exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hsub).mul ((continuous_apply i).comp hsub))
      have hn : Measurable (fun u : Vec3 => smul3 (norm3 (sub3 0 u))⁻¹ (sub3 0 u)) :=
        measurable_pi_iff.mpr fun i => (hnorm.measurable.inv).mul ((measurable_pi_apply i).comp hsub.measurable)
      have hdot1 : Measurable (fun u : Vec3 => dot3 0 (smul3 (norm3 (sub3 0 u))⁻¹ (sub3 0 u))) :=
        Finset.measurable_sum _ fun i _ => measurable_const.mul ((measurable_pi_apply i).comp hn)
      have hdot2 : Measurable (fun u : Vec3 => dot3 u (smul3 (norm3 (sub3 0 u))⁻¹ (sub3 0 u))) :=
        Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).mul ((measurable_pi_apply i).comp hn)
      exact (measurable_const.div (measurable_const.mul hnorm.measurable)).mul
        (Real.measurable_exp.comp ((((hdot1.pow_const 2).add (hdot2.pow_const 2)).div_const 4).neg))
    refine Integrable.mono' ((hK0Int.add hLoss0Int).const_mul 2) hMeas.aestronglyMeasurable
      (ae_of_all _ fun u => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hEq := carlemanKernel_one_eq_sub 0 u
    have hSum : k1Gain 0 u = carlemanKernel 1 0 u + k1Loss 0 u := by linarith
    simp only [Pi.add_apply]
    rw [hSum]
    nlinarith [sq_nonneg (carlemanKernel 1 0 u - k1Loss 0 u)]
  have hExpTailInt : Integrable (fun u : Vec3 =>
      (2 / Real.sqrt (2 * Real.pi)) ^ 2 * Real.exp (-(1 / 4 : ℝ) * normSq3 u)) volume :=
    (integrable_exp_neg_mul_normSq3_c (a := 1 / 4) (by norm_num)).const_mul _
  have hDomMeas : Measurable (fun u : Vec3 => (k1GainDom u) ^ 2) := by
    unfold k1GainDom
    have h0 : MeasurableSet {u : Vec3 | u = (0 : Vec3)} :=
      (isClosed_eq continuous_id continuous_const).measurableSet
    refine (Measurable.ite h0 measurable_const ?_).pow_const 2
    have hnorm : Continuous norm3 := by unfold norm3 normSq3 dot3; fun_prop
    have hnsq : Continuous normSq3 := by unfold normSq3 dot3; fun_prop
    exact (measurable_const.div (measurable_const.mul hnorm.measurable)).mul
      (Real.measurable_exp.comp ((hnsq.measurable.neg).div_const 8))
  refine Integrable.mono' ((hGain0Int.const_mul (Real.exp (1 / 2 : ℝ))).add hExpTailInt)
    hDomMeas.aestronglyMeasurable (ae_of_all _ fun u => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  simp only [Pi.add_apply]
  by_cases hu : u = 0
  · subst hu
    have h0 : k1GainDom 0 = 0 := by unfold k1GainDom; simp
    rw [h0]; norm_num; positivity
  · have hne0 : (0 : Vec3) ≠ u := Ne.symm hu
    have hnormPos : 0 < norm3 u :=
      Real.sqrt_pos.mpr (lt_of_le_of_ne (normSq3_nonneg_c u) (Ne.symm (mt (normSq3_eq_zero_iff u).mp hu)))
    by_cases hle1 : norm3 u ≤ 1
    · have hnsqLe1 : normSq3 u ≤ 1 := by
        have hsq : norm3 u ^ 2 = normSq3 u := Real.sq_sqrt (normSq3_nonneg_c u)
        nlinarith [hsq, hnormPos]
      have hG0 : k1Gain 0 u = (2 / (Real.sqrt (2 * Real.pi) * norm3 u)) * Real.exp (-(normSq3 u) / 4) := by
        unfold k1Gain
        rw [ite_eq_right hne0]
        dsimp only
        have hsub : sub3 0 u = smul3 (-1) u := by funext i; simp [sub3, smul3]
        have hr : norm3 (sub3 0 u) = norm3 u := by
          rw [hsub]; unfold norm3 normSq3 dot3 smul3; congr 1; refine Finset.sum_congr rfl fun i _ => by ring
        have hdot0 : dot3 0 (smul3 (norm3 (sub3 0 u))⁻¹ (sub3 0 u)) = 0 := by simp [dot3]
        have hdotU : (dot3 u (smul3 (norm3 (sub3 0 u))⁻¹ (sub3 0 u))) ^ 2 = normSq3 u := by
          rw [hr, hsub, dot3_smul_right, dot3_smul_right]
          have hsq : dot3 u u = norm3 u * norm3 u := (Real.mul_self_sqrt (normSq3_nonneg_c u)).symm
          have hns : norm3 u ^ 2 = normSq3 u := Real.sq_sqrt (normSq3_nonneg_c u)
          rw [hsq]; field_simp [hnormPos.ne']; nlinarith
        rw [hdot0, hdotU, hr]; ring_nf
      have hDomEq : k1GainDom u = (2 / (Real.sqrt (2 * Real.pi) * norm3 u)) * Real.exp (-(normSq3 u) / 8) := by
        unfold k1GainDom; rw [ite_eq_right hu]
      have hSqLe : (k1GainDom u) ^ 2 ≤ Real.exp (1 / 2 : ℝ) * (k1Gain 0 u) ^ 2 := by
        rw [hDomEq, hG0, mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
        have hexp : Real.exp ((2 : ℕ) * (-(normSq3 u) / 8)) ≤
            Real.exp (1 / 2 : ℝ) * Real.exp ((2 : ℕ) * (-(normSq3 u) / 4)) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by push_cast; linarith)
        have hmul := mul_le_mul_of_nonneg_left hexp (sq_nonneg (2 / (Real.sqrt (2 * Real.pi) * norm3 u)))
        linarith
      linarith [mul_nonneg (sq_nonneg (2 / Real.sqrt (2 * Real.pi))) (Real.exp_pos (-(1 / 4 : ℝ) * normSq3 u)).le]
    · push Not at hle1
      have hDomEq : k1GainDom u = (2 / (Real.sqrt (2 * Real.pi) * norm3 u)) * Real.exp (-(normSq3 u) / 8) := by
        unfold k1GainDom; rw [ite_eq_right hu]
      have hDivLe : 2 / (Real.sqrt (2 * Real.pi) * norm3 u) ≤ 2 / Real.sqrt (2 * Real.pi) := by
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (le_mul_of_one_le_right (by positivity) hle1.le)
      have hSqLe : (k1GainDom u) ^ 2 ≤ (2 / Real.sqrt (2 * Real.pi)) ^ 2 * Real.exp (-(1 / 4 : ℝ) * normSq3 u) := by
        rw [hDomEq, mul_pow, ← Real.exp_nat_mul]
        have heq : (2 : ℕ) * (-(normSq3 u) / 8) = -(1 / 4 : ℝ) * normSq3 u := by push_cast; ring
        rw [heq]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hDivLe 2) (Real.exp_pos _).le
      linarith [mul_nonneg (Real.exp_pos (1 / 2 : ℝ)).le (sq_nonneg (k1Gain 0 u))]

private lemma k1Gain_L2_continuous (v₀ : Vec3) :
    Tendsto (fun v : Vec3 => ∫ w : Vec3, (k1Gain v w - k1Gain v₀ w) ^ 2) (nhds v₀) (nhds 0) := by
  rw [Metric.tendsto_nhds_nhds]
  -- It is enough to consider sequences
  rw [← Metric.tendsto_nhds_nhds]
  refine tendsto_of_seq_tendsto fun seq hseq => ?_
  have hPtGain : ∀ w : Vec3, w ≠ v₀ → Tendsto (fun n => k1Gain (seq n) w) atTop (nhds (k1Gain v₀ w)) := by
    intro w hw
    have hwne : v₀ ≠ w := Ne.symm hw
    have hEv : ∀ᶠ n in atTop, seq n ≠ w :=
      hseq.eventually (isOpen_ne.mem_nhds hwne)
    have hsubCont : Continuous (fun v : Vec3 => sub3 v w) :=
      continuous_pi fun i => (continuous_apply i).sub continuous_const
    have hnormCont : Continuous (fun v : Vec3 => norm3 (sub3 v w)) :=
      Real.continuous_sqrt.comp (by unfold normSq3 dot3; exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hsubCont).mul ((continuous_apply i).comp hsubCont))
    have hnormPos : norm3 (sub3 v₀ w) ≠ 0 :=
      (Real.sqrt_pos.mpr (lt_of_le_of_ne (normSq3_nonneg_c _) (Ne.symm (mt (normSq3_eq_zero_iff _).mp (fun h0 => hwne (funext fun i => by have := congrFun h0 i; simp [sub3] at this; linarith)))))).ne'
    let expr : Vec3 → ℝ := fun v =>
      (2 / (Real.sqrt (2 * Real.pi) * norm3 (sub3 v w))) *
        Real.exp (-(((dot3 v (smul3 (norm3 (sub3 v w))⁻¹ (sub3 v w))) ^ 2 +
          (dot3 w (smul3 (norm3 (sub3 v w))⁻¹ (sub3 v w))) ^ 2) / 4))
    have hExprCont : ContinuousAt expr v₀ := by
      have hnCont : ContinuousAt (fun v : Vec3 => smul3 (norm3 (sub3 v w))⁻¹ (sub3 v w)) v₀ :=
        continuousAt_pi.mpr fun i =>
          ((hnormCont.continuousAt.inv₀ hnormPos).mul ((continuous_apply i).comp hsubCont).continuousAt)
      have hd1 : ContinuousAt (fun v : Vec3 => dot3 v (smul3 (norm3 (sub3 v w))⁻¹ (sub3 v w))) v₀ := by
        have hEq : (fun v : Vec3 => dot3 v (smul3 (norm3 (sub3 v w))⁻¹ (sub3 v w))) =
            fun v => v 0 * (smul3 (norm3 (sub3 v w))⁻¹ (sub3 v w) 0) +
              v 1 * (smul3 (norm3 (sub3 v w))⁻¹ (sub3 v w) 1) +
              v 2 * (smul3 (norm3 (sub3 v w))⁻¹ (sub3 v w) 2) := by
          funext v; simp [dot3, Fin.sum_univ_three]
        rw [hEq]
        exact (((continuous_apply 0).continuousAt.mul ((continuous_apply 0).continuousAt.comp hnCont)).add
          ((continuous_apply 1).continuousAt.mul ((continuous_apply 1).continuousAt.comp hnCont))).add
          ((continuous_apply 2).continuousAt.mul ((continuous_apply 2).continuousAt.comp hnCont))
      have hd2 : ContinuousAt (fun v : Vec3 => dot3 w (smul3 (norm3 (sub3 v w))⁻¹ (sub3 v w))) v₀ := by
        have hEq : (fun v : Vec3 => dot3 w (smul3 (norm3 (sub3 v w))⁻¹ (sub3 v w))) =
            fun v => w 0 * (smul3 (norm3 (sub3 v w))⁻¹ (sub3 v w) 0) +
              w 1 * (smul3 (norm3 (sub3 v w))⁻¹ (sub3 v w) 1) +
              w 2 * (smul3 (norm3 (sub3 v w))⁻¹ (sub3 v w) 2) := by
          funext v; simp [dot3, Fin.sum_univ_three]
        rw [hEq]
        exact ((continuousAt_const.mul ((continuous_apply 0).continuousAt.comp hnCont)).add
          (continuousAt_const.mul ((continuous_apply 1).continuousAt.comp hnCont))).add
          (continuousAt_const.mul ((continuous_apply 2).continuousAt.comp hnCont))
      refine ContinuousAt.mul ?_ ?_
      · exact continuousAt_const.div (continuousAt_const.mul hnormCont.continuousAt)
          (mul_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne' hnormPos)
      · exact Real.continuous_exp.continuousAt.comp
          ((((hd1.pow 2).add (hd2.pow 2)).div_const 4).neg)
    have hExprV0 : expr v₀ = k1Gain v₀ w := by
      unfold k1Gain; rw [ite_eq_right hwne]
    have hTendExpr : Tendsto (fun n => expr (seq n)) atTop (nhds (k1Gain v₀ w)) := by
      rw [← hExprV0]; exact hExprCont.tendsto.comp hseq
    refine hTendExpr.congr' ?_
    filter_upwards [hEv] with n hn
    unfold k1Gain; rw [ite_eq_right hn]
  have hPtShift : ∀ u : Vec3, u ≠ 0 →
      Tendsto (fun n => (k1Gain (seq n) (add3 (seq n) u)) ^ 2) atTop
        (nhds ((k1Gain v₀ (add3 v₀ u)) ^ 2)) := by
    intro u hu
    have huPos : norm3 u ≠ 0 :=
      (Real.sqrt_pos.mpr (lt_of_le_of_ne (normSq3_nonneg_c u) (Ne.symm (mt (normSq3_eq_zero_iff u).mp hu)))).ne'
    have hEqAll : ∀ v : Vec3, k1Gain v (add3 v u) =
        (2 / (Real.sqrt (2 * Real.pi) * norm3 u)) *
          Real.exp (-(((dot3 v (smul3 (norm3 u)⁻¹ (smul3 (-1) u))) ^ 2 +
            (dot3 (add3 v u) (smul3 (norm3 u)⁻¹ (smul3 (-1) u))) ^ 2) / 4)) := fun v => by
      have hne : v ≠ add3 v u := fun h => hu (funext fun i => by have := congrFun h i; simp only [add3] at this; simp only [Pi.zero_apply]; linarith)
      have hsub : sub3 v (add3 v u) = smul3 (-1) u := by funext i; simp [sub3, add3, smul3]
      have hr : norm3 (sub3 v (add3 v u)) = norm3 u := by
        rw [hsub]; unfold norm3 normSq3 dot3 smul3; congr 1; refine Finset.sum_congr rfl fun i _ => by ring
      unfold k1Gain; rw [ite_eq_right hne]; dsimp only; rw [hr, hsub]
    simp_rw [hEqAll]
    have hCont : Continuous (fun v : Vec3 =>
        ((2 / (Real.sqrt (2 * Real.pi) * norm3 u)) *
          Real.exp (-(((dot3 v (smul3 (norm3 u)⁻¹ (smul3 (-1) u))) ^ 2 +
            (dot3 (add3 v u) (smul3 (norm3 u)⁻¹ (smul3 (-1) u))) ^ 2) / 4))) ^ 2) := by
      unfold dot3 add3; fun_prop
    exact (hCont.tendsto v₀).comp hseq
  have hMeasGain : ∀ v : Vec3, Measurable (fun w : Vec3 => k1Gain v w) := fun v => by
    unfold k1Gain
    have hdiag : MeasurableSet {w : Vec3 | v = w} := (isClosed_eq continuous_const continuous_id).measurableSet
    refine Measurable.ite hdiag measurable_const ?_
    have hsub : Continuous (fun w : Vec3 => sub3 v w) :=
      continuous_pi fun i => continuous_const.sub (continuous_apply i)
    have hnorm : Continuous (fun w : Vec3 => norm3 (sub3 v w)) :=
      Real.continuous_sqrt.comp (by unfold normSq3 dot3; exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hsub).mul ((continuous_apply i).comp hsub))
    have hn : Measurable (fun w : Vec3 => smul3 (norm3 (sub3 v w))⁻¹ (sub3 v w)) :=
      measurable_pi_iff.mpr fun i => (hnorm.measurable.inv).mul ((measurable_pi_apply i).comp hsub.measurable)
    have hd1 : Measurable (fun w : Vec3 => dot3 v (smul3 (norm3 (sub3 v w))⁻¹ (sub3 v w))) :=
      Finset.measurable_sum _ fun i _ => measurable_const.mul ((measurable_pi_apply i).comp hn)
    have hd2 : Measurable (fun w : Vec3 => dot3 w (smul3 (norm3 (sub3 v w))⁻¹ (sub3 v w))) :=
      Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).mul ((measurable_pi_apply i).comp hn)
    exact (measurable_const.div (measurable_const.mul hnorm.measurable)).mul
      (Real.measurable_exp.comp ((((hd1.pow_const 2).add (hd2.pow_const 2)).div_const 4).neg))
  have hIntGainSq : ∀ v : Vec3, Integrable (fun w : Vec3 => (k1Gain v w) ^ 2) volume := fun v => by
    have hmp := measurePreserving_add_left (volume : Measure Vec3) v
    have hShiftInt : Integrable (fun u : Vec3 => (k1Gain v (add3 v u)) ^ 2) volume := by
      have hMeasShift : Measurable (fun u : Vec3 => (k1Gain v (add3 v u)) ^ 2) :=
        ((hMeasGain v).comp (continuous_pi fun i => continuous_const.add (continuous_apply i)).measurable).pow_const 2
      refine Integrable.mono' k1GainDom_sq_integrable hMeasShift.aestronglyMeasurable
        (ae_of_all _ fun u => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (k1Gain_nonneg v _) (k1Gain_shift_le_dom v u) 2
    have hEq : (fun u : Vec3 => (k1Gain v (v + u)) ^ 2) = fun u => (k1Gain v (add3 v u)) ^ 2 := by
      funext u; congr 2
    rw [← hEq] at hShiftInt
    exact (hmp.integrable_comp_emb (MeasurableEquiv.addLeft v).measurableEmbedding).mp hShiftInt
  have hNormTend : Tendsto (fun n => ∫ w : Vec3, (k1Gain (seq n) w) ^ 2) atTop
      (nhds (∫ w : Vec3, (k1Gain v₀ w) ^ 2)) := by
    have hShiftEq : ∀ v : Vec3, (∫ w : Vec3, (k1Gain v w) ^ 2) = ∫ u : Vec3, (k1Gain v (add3 v u)) ^ 2 := fun v => by
      have hmp := measurePreserving_add_left (volume : Measure Vec3) v
      have h1 := (hmp.integral_comp (MeasurableEquiv.addLeft v).measurableEmbedding (fun w => (k1Gain v w) ^ 2)).symm
      have hadd : ∀ u : Vec3, v + u = add3 v u := fun _ => funext fun _ => rfl
      simpa [hadd] using h1
    simp_rw [hShiftEq]
    refine tendsto_integral_of_dominated_convergence (fun u => (k1GainDom u) ^ 2) ?_
      k1GainDom_sq_integrable ?_ ?_
    · intro n
      exact (((hMeasGain (seq n)).comp
        (continuous_pi fun i => continuous_const.add (continuous_apply i)).measurable).pow_const 2).aestronglyMeasurable
    · intro n
      refine ae_of_all _ fun u => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (k1Gain_nonneg (seq n) _) (k1Gain_shift_le_dom (seq n) u) 2
    · have hzero : (volume : Measure Vec3) {(0 : Vec3)} = 0 := measure_singleton 0
      filter_upwards [compl_mem_ae_iff.mpr hzero] with u hu
      exact hPtShift u (Set.mem_compl_singleton_iff.mp hu)
  -- Fatou on the nonnegative cross product k1Gain (seq n) w * k1Gain v₀ w
  have hCrossInt : ∀ n : ℕ, Integrable (fun w : Vec3 => k1Gain (seq n) w * k1Gain v₀ w) volume := fun n => by
    refine Integrable.mono' (((hIntGainSq (seq n)).add (hIntGainSq v₀)).const_mul (1 / 2 : ℝ))
      (((hMeasGain (seq n)).mul (hMeasGain v₀)).aestronglyMeasurable) (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (k1Gain_nonneg _ _) (k1Gain_nonneg _ _))]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (k1Gain (seq n) w - k1Gain v₀ w)]
  have hFatou : ENNReal.ofReal (∫ w : Vec3, (k1Gain v₀ w) ^ 2) ≤
      Filter.liminf (fun n => ENNReal.ofReal (∫ w : Vec3, k1Gain (seq n) w * k1Gain v₀ w)) atTop := by
    have hLHS : ENNReal.ofReal (∫ w : Vec3, (k1Gain v₀ w) ^ 2) =
        ∫⁻ w : Vec3, ENNReal.ofReal ((k1Gain v₀ w) ^ 2) :=
      ofReal_integral_eq_lintegral_ofReal (hIntGainSq v₀) (ae_of_all _ fun _ => sq_nonneg _)
    have hRHS : ∀ n : ℕ, ENNReal.ofReal (∫ w : Vec3, k1Gain (seq n) w * k1Gain v₀ w) =
        ∫⁻ w : Vec3, ENNReal.ofReal (k1Gain (seq n) w * k1Gain v₀ w) := fun n =>
      ofReal_integral_eq_lintegral_ofReal (hCrossInt n)
        (ae_of_all _ fun _ => mul_nonneg (k1Gain_nonneg _ _) (k1Gain_nonneg _ _))
    rw [hLHS]
    simp_rw [hRHS]
    have hAE : ∀ᵐ w : Vec3 ∂volume,
        ENNReal.ofReal ((k1Gain v₀ w) ^ 2) =
          Filter.liminf (fun n => ENNReal.ofReal (k1Gain (seq n) w * k1Gain v₀ w)) atTop := by
      have hv0 : (volume : Measure Vec3) {v₀} = 0 := measure_singleton v₀
      filter_upwards [compl_mem_ae_iff.mpr hv0] with w hw
      have ht : Tendsto (fun n => ENNReal.ofReal (k1Gain (seq n) w * k1Gain v₀ w)) atTop
          (nhds (ENNReal.ofReal ((k1Gain v₀ w) ^ 2))) := by
        have h1 := (hPtGain w (Set.mem_compl_singleton_iff.mp hw)).mul_const (k1Gain v₀ w)
        rw [← sq] at h1
        exact (ENNReal.continuous_ofReal.tendsto _).comp h1
      exact ht.liminf_eq.symm
    calc ∫⁻ w : Vec3, ENNReal.ofReal ((k1Gain v₀ w) ^ 2)
        = ∫⁻ w : Vec3, Filter.liminf (fun n => ENNReal.ofReal (k1Gain (seq n) w * k1Gain v₀ w)) atTop :=
          lintegral_congr_ae hAE
      _ ≤ Filter.liminf (fun n => ∫⁻ w : Vec3, ENNReal.ofReal (k1Gain (seq n) w * k1Gain v₀ w)) atTop :=
          lintegral_liminf_le fun n => ENNReal.measurable_ofReal.comp ((hMeasGain (seq n)).mul (hMeasGain v₀))
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hEv1 : ∀ᶠ n in atTop,
      (∫ w : Vec3, (k1Gain (seq n) w) ^ 2) < (∫ w : Vec3, (k1Gain v₀ w) ^ 2) + ε / 2 := by
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hNormTend (ε / 2) (by linarith)
    exact Filter.eventually_atTop.mpr ⟨N₁, fun n hn => by
      have h := hN₁ n hn; rw [Real.dist_eq, abs_lt] at h; linarith⟩
  have hEv2 : ∀ᶠ n in atTop,
      (∫ w : Vec3, (k1Gain v₀ w) ^ 2) - ε / 4 < ∫ w : Vec3, k1Gain (seq n) w * k1Gain v₀ w := by
    by_cases hI0 : (∫ w : Vec3, (k1Gain v₀ w) ^ 2) < ε / 4
    · exact Eventually.of_forall fun n => by
        have hnn : 0 ≤ ∫ w : Vec3, k1Gain (seq n) w * k1Gain v₀ w :=
          integral_nonneg fun _ => mul_nonneg (k1Gain_nonneg _ _) (k1Gain_nonneg _ _)
        linarith
    · push Not at hI0
      have hI0Pos : 0 < ∫ w : Vec3, (k1Gain v₀ w) ^ 2 := by linarith
      have hlt : ENNReal.ofReal ((∫ w : Vec3, (k1Gain v₀ w) ^ 2) - ε / 4) <
          ENNReal.ofReal (∫ w : Vec3, (k1Gain v₀ w) ^ 2) :=
        (ENNReal.ofReal_lt_ofReal_iff hI0Pos).mpr (by linarith)
      have hEvENN := Filter.eventually_lt_of_lt_liminf (lt_of_lt_of_le hlt hFatou)
      refine hEvENN.mono fun n hn => ?_
      exact (ENNReal.ofReal_lt_ofReal_iff (by
        by_contra hle; push Not at hle
        rw [ENNReal.ofReal_of_nonpos hle] at hn
        exact not_lt_zero hn)).mp hn
  obtain ⟨N, hN⟩ := (hEv1.and hEv2).exists_forall_of_atTop
  refine ⟨N, fun n hn => ?_⟩
  rcases hN n hn with ⟨h1, h2⟩
  have hExpand : (∫ w : Vec3, (k1Gain (seq n) w - k1Gain v₀ w) ^ 2) =
      (∫ w : Vec3, (k1Gain (seq n) w) ^ 2) + (∫ w : Vec3, (k1Gain v₀ w) ^ 2) -
        2 * ∫ w : Vec3, k1Gain (seq n) w * k1Gain v₀ w := by
    have hEq : (fun w : Vec3 => (k1Gain (seq n) w - k1Gain v₀ w) ^ 2) =
        fun w => ((k1Gain (seq n) w) ^ 2 + (k1Gain v₀ w) ^ 2) - 2 * (k1Gain (seq n) w * k1Gain v₀ w) := by
      funext w; ring
    have hAddInt : Integrable (fun w : Vec3 => (k1Gain (seq n) w) ^ 2 + (k1Gain v₀ w) ^ 2) volume :=
      (hIntGainSq (seq n)).add (hIntGainSq v₀)
    have hSubInt : Integrable (fun w : Vec3 => 2 * (k1Gain (seq n) w * k1Gain v₀ w)) volume :=
      (hCrossInt n).const_mul 2
    rw [hEq, integral_sub hAddInt hSubInt, integral_add (hIntGainSq (seq n)) (hIntGainSq v₀),
      integral_const_mul]
  dsimp only [Function.comp_def]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _), hExpand]
  linarith

private lemma carleman_K1_apply_continuous (f : L2Vec3) :
    Continuous (fun v : Vec3 => ∫ w : Vec3, carlemanKernel 1 v w * f w) := by
  have hSqF : Integrable (fun w : Vec3 => (f w) ^ 2) volume :=
    (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  have hMhalfSq : Integrable (fun w : Vec3 => ((unitMaxwellian w) ^ ((1 : ℝ) / 2)) ^ 2) volume := by
    have h := (integrable_exp_neg_mul_normSq3_c (a := 1 / 2) (by norm_num)).const_mul
      ((2 * Real.pi) ^ (-(3 : ℝ) / 2))
    refine h.congr (ae_of_all _ fun w => ?_)
    dsimp only
    have hpow : ((unitMaxwellian w) ^ ((1 : ℝ) / 2)) ^ 2 = unitMaxwellian w := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (unitMaxwellian_pos_c w).le]; norm_num
    rw [hpow]; unfold unitMaxwellian; ring_nf
  have hMhalfF : Integrable (fun w : Vec3 => (unitMaxwellian w) ^ ((1 : ℝ) / 2) * |f w|) volume := by
    have hMcont : Continuous (fun w : Vec3 => (unitMaxwellian w) ^ ((1 : ℝ) / 2)) :=
      Continuous.rpow_const (by unfold unitMaxwellian normSq3 dot3; fun_prop)
        (fun w => Or.inl (unitMaxwellian_pos_c w).ne')
    refine Integrable.mono' ((hMhalfSq.add hSqF).const_mul (1 / 2 : ℝ))
      (hMcont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f).norm) (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (unitMaxwellian_pos_c w).le _) (abs_nonneg _))]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg ((unitMaxwellian w) ^ ((1 : ℝ) / 2) - |f w|), sq_abs (f w)]
  have hLossInt : ∀ v : Vec3, Integrable (fun w : Vec3 => norm3 (sub3 v w) * (unitMaxwellian w) ^ ((1 : ℝ) / 2) * f w) volume := by
    intro v
    have hSqL : Integrable (fun w : Vec3 => (norm3 (sub3 v w) * (unitMaxwellian w) ^ ((1 : ℝ) / 2)) ^ 2) volume := by
      have hCont : Continuous (fun w : Vec3 => (2 * Real.pi) ^ (-(3 : ℝ) / 2) * normSq3 (sub3 v w)) := by
        unfold normSq3 dot3 sub3; fun_prop
      have hI := integrable_poly_mul_exp_c hCont (a := 1 / 2) (by norm_num)
        (C := (2 * Real.pi) ^ (-(3 : ℝ) / 2) * (2 * normSq3 v + 2)) (fun w => by
          have hnn : 0 ≤ normSq3 (sub3 v w) := normSq3_nonneg_c _
          have hpi : 0 ≤ (2 * Real.pi) ^ (-(3 : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
          rw [abs_of_nonneg (mul_nonneg hpi hnn)]
          have hsub : normSq3 (sub3 v w) ≤ 2 * normSq3 v + 2 * normSq3 w := by
            simp only [normSq3, dot3, sub3, Fin.sum_univ_three]
            nlinarith [sq_nonneg (v 0 + w 0), sq_nonneg (v 1 + w 1), sq_nonneg (v 2 + w 2)]
          have hp1 : 1 ≤ (1 + normSq3 w) ^ 4 := one_le_pow₀ (by linarith [normSq3_nonneg_c w])
          have hp2 : normSq3 w ≤ (1 + normSq3 w) ^ 4 :=
            le_trans (by linarith) (le_self_pow₀ (by linarith [normSq3_nonneg_c w]) (by norm_num))
          have hbd : normSq3 (sub3 v w) ≤ (2 * normSq3 v + 2) * (1 + normSq3 w) ^ 4 := by
            nlinarith [normSq3_nonneg_c v]
          have := mul_le_mul_of_nonneg_left hbd hpi
          linarith)
      refine hI.congr (ae_of_all _ fun w => ?_)
      dsimp only
      have hns : (norm3 (sub3 v w)) ^ 2 = normSq3 (sub3 v w) := Real.sq_sqrt (normSq3_nonneg_c _)
      have hpow : ((unitMaxwellian w) ^ ((1 : ℝ) / 2)) ^ 2 = unitMaxwellian w := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (unitMaxwellian_pos_c w).le]; norm_num
      have hM : unitMaxwellian w = (2 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (-(1 / 2 : ℝ) * normSq3 w) := by
        unfold unitMaxwellian; congr 2; ring
      rw [mul_pow, hns, hpow, hM]; ring
    have hContL : Continuous (fun w : Vec3 => norm3 (sub3 v w) * (unitMaxwellian w) ^ ((1 : ℝ) / 2)) :=
      (by unfold norm3 normSq3 dot3 sub3; fun_prop : Continuous (fun w => norm3 (sub3 v w))).mul
        (Continuous.rpow_const (by unfold unitMaxwellian normSq3 dot3; fun_prop)
          (fun w => Or.inl (unitMaxwellian_pos_c w).ne'))
    refine Integrable.mono' ((hSqL.add hSqF).const_mul (1 / 2 : ℝ))
      (hContL.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)) (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (|norm3 (sub3 v w) * (unitMaxwellian w) ^ ((1 : ℝ) / 2)| - |f w|),
      sq_abs (norm3 (sub3 v w) * (unitMaxwellian w) ^ ((1 : ℝ) / 2)), sq_abs (f w)]
  have hLossFactorCont : Continuous (fun v : Vec3 => ∫ w : Vec3, norm3 (sub3 v w) * (unitMaxwellian w) ^ ((1 : ℝ) / 2) * f w) := by
    let C_L : ℝ := ∫ w : Vec3, (unitMaxwellian w) ^ ((1 : ℝ) / 2) * |f w|
    have hCL_nn : 0 ≤ C_L := integral_nonneg fun w =>
      mul_nonneg (Real.rpow_nonneg (unitMaxwellian_pos_c w).le _) (abs_nonneg _)
    rw [Metric.continuous_iff]
    intro v₀ ε hε
    refine ⟨ε / (2 * (C_L + 1)), by positivity, fun v hv => ?_⟩
    rw [Real.dist_eq, ← integral_sub (hLossInt v) (hLossInt v₀)]
    have h1 : |∫ w : Vec3, (norm3 (sub3 v w) * (unitMaxwellian w) ^ ((1 : ℝ) / 2) * f w -
        norm3 (sub3 v₀ w) * (unitMaxwellian w) ^ ((1 : ℝ) / 2) * f w)| ≤ norm3 (sub3 v v₀) * C_L := by
      calc _ ≤ ∫ w : Vec3, |norm3 (sub3 v w) * (unitMaxwellian w) ^ ((1 : ℝ) / 2) * f w -
            norm3 (sub3 v₀ w) * (unitMaxwellian w) ^ ((1 : ℝ) / 2) * f w| := abs_integral_le_integral_abs
        _ ≤ ∫ w : Vec3, norm3 (sub3 v v₀) * ((unitMaxwellian w) ^ ((1 : ℝ) / 2) * |f w|) := by
            refine integral_mono ((hLossInt v).sub (hLossInt v₀)).abs (hMhalfF.const_mul _) fun w => ?_
            have hfac : norm3 (sub3 v w) * (unitMaxwellian w) ^ ((1 : ℝ) / 2) * f w -
                norm3 (sub3 v₀ w) * (unitMaxwellian w) ^ ((1 : ℝ) / 2) * f w =
                (norm3 (sub3 v w) - norm3 (sub3 v₀ w)) * ((unitMaxwellian w) ^ ((1 : ℝ) / 2) * f w) := by ring
            rw [hfac, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (unitMaxwellian_pos_c w).le _)]
            exact mul_le_mul_of_nonneg_right (norm3_sub_triangle v v₀ w)
              (mul_nonneg (Real.rpow_nonneg (unitMaxwellian_pos_c w).le _) (abs_nonneg _))
        _ = norm3 (sub3 v v₀) * C_L := integral_const_mul _ _
    have hnormLe : norm3 (sub3 v v₀) ≤ 2 * dist v v₀ := by
      have hcoord : ∀ i : Fin 3, |v i - v₀ i| ≤ dist v v₀ := fun i => by
        simpa [Real.dist_eq] using dist_le_pi_dist v v₀ i
      have hsq : normSq3 (sub3 v v₀) ≤ (2 * dist v v₀) ^ 2 := by
        simp only [normSq3, dot3, sub3, Fin.sum_univ_three]
        have h0 : (v 0 - v₀ 0) ^ 2 ≤ (dist v v₀) ^ 2 := by
          rw [← sq_abs (v 0 - v₀ 0)]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord 0) 2
        have h1' : (v 1 - v₀ 1) ^ 2 ≤ (dist v v₀) ^ 2 := by
          rw [← sq_abs (v 1 - v₀ 1)]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord 1) 2
        have h2 : (v 2 - v₀ 2) ^ 2 ≤ (dist v v₀) ^ 2 := by
          rw [← sq_abs (v 2 - v₀ 2)]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord 2) 2
        nlinarith [sq_nonneg (dist v v₀)]
      calc norm3 (sub3 v v₀) ≤ Real.sqrt ((2 * dist v v₀) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = 2 * dist v v₀ := Real.sqrt_sq (by positivity)
    have h2 : norm3 (sub3 v v₀) * C_L ≤ 2 * dist v v₀ * (C_L + 1) := by nlinarith [dist_nonneg (x := v) (y := v₀)]
    have h3 : 2 * dist v v₀ * (C_L + 1) < 2 * (ε / (2 * (C_L + 1))) * (C_L + 1) := by nlinarith
    have h4 : 2 * (ε / (2 * (C_L + 1))) * (C_L + 1) = ε := by field_simp [show C_L + 1 ≠ 0 by linarith]
    linarith
  have hLossCont : Continuous (fun v : Vec3 => ∫ w : Vec3, k1Loss v w * f w) := by
    have hEq : (fun v : Vec3 => ∫ w : Vec3, k1Loss v w * f w) =
        fun v => (Real.pi * (unitMaxwellian v) ^ ((1 : ℝ) / 2)) *
          ∫ w : Vec3, norm3 (sub3 v w) * (unitMaxwellian w) ^ ((1 : ℝ) / 2) * f w := by
      funext v
      rw [← integral_const_mul]
      congr 1; funext w; unfold k1Loss; ring
    rw [hEq]
    have hMcont : Continuous (fun v : Vec3 => Real.pi * (unitMaxwellian v) ^ ((1 : ℝ) / 2)) :=
      continuous_const.mul (Continuous.rpow_const (by unfold unitMaxwellian normSq3 dot3; fun_prop)
        (fun v => Or.inl (unitMaxwellian_pos_c v).ne'))
    exact hMcont.mul hLossFactorCont
  have hGainInt : ∀ v : Vec3, Integrable (fun w : Vec3 => k1Gain v w * f w) volume := by
    intro v
    obtain ⟨_, _, ⟨_, _, ⟨hKv, _⟩⟩⟩ := carleman_kernel_schur_and_local_hs_proof 1 zero_lt_one one_lt_two
    have hSqK := (hKv v).1
    have hSqLoss : Integrable (fun w : Vec3 => (k1Loss v w) ^ 2) volume := by
      have hCont : Continuous (fun w : Vec3 =>
          Real.pi ^ 2 * unitMaxwellian v * (2 * Real.pi) ^ (-(3 : ℝ) / 2) * normSq3 (sub3 v w)) := by
        unfold normSq3 dot3 sub3; fun_prop
      have hI := integrable_poly_mul_exp_c hCont (a := 1 / 2) (by norm_num)
        (C := Real.pi ^ 2 * unitMaxwellian v * (2 * Real.pi) ^ (-(3 : ℝ) / 2) * (2 * normSq3 v + 2)) (fun w => by
          have hnn : 0 ≤ normSq3 (sub3 v w) := normSq3_nonneg_c _
          have hpos : 0 ≤ Real.pi ^ 2 * unitMaxwellian v * (2 * Real.pi) ^ (-(3 : ℝ) / 2) := by
            have := unitMaxwellian_pos_c v; positivity
          rw [abs_of_nonneg (mul_nonneg hpos hnn)]
          have hsub : normSq3 (sub3 v w) ≤ 2 * normSq3 v + 2 * normSq3 w := by
            simp only [normSq3, dot3, sub3, Fin.sum_univ_three]
            nlinarith [sq_nonneg (v 0 + w 0), sq_nonneg (v 1 + w 1), sq_nonneg (v 2 + w 2)]
          have hp1 : 1 ≤ (1 + normSq3 w) ^ 4 := one_le_pow₀ (by linarith [normSq3_nonneg_c w])
          have hp2 : normSq3 w ≤ (1 + normSq3 w) ^ 4 :=
            le_trans (by linarith) (le_self_pow₀ (by linarith [normSq3_nonneg_c w]) (by norm_num))
          have hbd : normSq3 (sub3 v w) ≤ (2 * normSq3 v + 2) * (1 + normSq3 w) ^ 4 := by
            nlinarith [normSq3_nonneg_c v]
          have := mul_le_mul_of_nonneg_left hbd hpos
          linarith)
      refine hI.congr (ae_of_all _ fun w => ?_)
      dsimp only
      unfold k1Loss
      have hns : (norm3 (sub3 v w)) ^ 2 = normSq3 (sub3 v w) := Real.sq_sqrt (normSq3_nonneg_c _)
      have hMv : ((unitMaxwellian v) ^ ((1 : ℝ) / 2)) ^ 2 = unitMaxwellian v := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (unitMaxwellian_pos_c v).le]; norm_num
      have hMw : ((unitMaxwellian w) ^ ((1 : ℝ) / 2)) ^ 2 = unitMaxwellian w := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (unitMaxwellian_pos_c w).le]; norm_num
      have hMwDef : unitMaxwellian w = (2 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (-(1 / 2 : ℝ) * normSq3 w) := by
        unfold unitMaxwellian; congr 2; ring
      rw [mul_pow, mul_pow, mul_pow, hns, hMv, hMw, hMwDef]; ring
    have hKgainMeas : Measurable (fun w : Vec3 => k1Gain v w) := by
      unfold k1Gain
      have hdiag : MeasurableSet {w : Vec3 | v = w} := (isClosed_eq continuous_const continuous_id).measurableSet
      refine Measurable.ite hdiag measurable_const ?_
      have hsub : Continuous (fun w : Vec3 => sub3 v w) :=
        continuous_pi fun i => continuous_const.sub (continuous_apply i)
      have hnorm : Continuous (fun w : Vec3 => norm3 (sub3 v w)) :=
        Real.continuous_sqrt.comp (by unfold normSq3 dot3; exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hsub).mul ((continuous_apply i).comp hsub))
      have hn : Measurable (fun w : Vec3 => smul3 (norm3 (sub3 v w))⁻¹ (sub3 v w)) :=
        measurable_pi_iff.mpr fun i => (hnorm.measurable.inv).mul ((measurable_pi_apply i).comp hsub.measurable)
      have hd1 : Measurable (fun w : Vec3 => dot3 v (smul3 (norm3 (sub3 v w))⁻¹ (sub3 v w))) :=
        Finset.measurable_sum _ fun i _ => measurable_const.mul ((measurable_pi_apply i).comp hn)
      have hd2 : Measurable (fun w : Vec3 => dot3 w (smul3 (norm3 (sub3 v w))⁻¹ (sub3 v w))) :=
        Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).mul ((measurable_pi_apply i).comp hn)
      exact (measurable_const.div (measurable_const.mul hnorm.measurable)).mul
        (Real.measurable_exp.comp ((((hd1.pow_const 2).add (hd2.pow_const 2)).div_const 4).neg))
    have hSqG : Integrable (fun w : Vec3 => (k1Gain v w) ^ 2) volume := by
      refine Integrable.mono' ((hSqK.add hSqLoss).const_mul 2) (hKgainMeas.pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun w => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hEq := carlemanKernel_one_eq_sub v w
      have hSum : k1Gain v w = carlemanKernel 1 v w + k1Loss v w := by linarith
      simp only [Pi.add_apply]
      rw [hSum]
      nlinarith [sq_nonneg (carlemanKernel 1 v w - k1Loss v w)]
    refine Integrable.mono' ((hSqG.add hSqF).const_mul (1 / 2 : ℝ))
      (hKgainMeas.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)) (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (|k1Gain v w| - |f w|), sq_abs (k1Gain v w), sq_abs (f w)]
  have hGainCont : Continuous (fun v : Vec3 => ∫ w : Vec3, k1Gain v w * f w) := by
    rw [continuous_iff_continuousAt]
    intro v₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    let nf : ℝ := Real.sqrt (∫ w : Vec3, (f w) ^ 2)
    have hnf_nn : 0 ≤ nf := Real.sqrt_nonneg _
    have hTend := k1Gain_L2_continuous v₀
    obtain ⟨δ, hδ, hB⟩ := Metric.tendsto_nhds_nhds.mp hTend ((ε / (nf + 1)) ^ 2) (by positivity)
    refine ⟨δ, hδ, fun v hv => ?_⟩
    rw [Real.dist_eq, ← integral_sub (hGainInt v) (hGainInt v₀)]
    have hDiffSqInt : Integrable (fun w : Vec3 => (k1Gain v w - k1Gain v₀ w) ^ 2) volume := by
      -- k1Gain v and k1Gain v₀ are square integrable, and so is their difference
      have h1 := hB hv
      by_cases hInt : Integrable (fun w : Vec3 => (k1Gain v w - k1Gain v₀ w) ^ 2) volume
      · exact hInt
      · exfalso
        have hSub : Integrable (fun w : Vec3 => (k1Gain v w - k1Gain v₀ w) ^ 2) volume := by
          obtain ⟨_, _, ⟨_, _, ⟨hKv, _⟩⟩⟩ := carleman_kernel_schur_and_local_hs_proof 1 zero_lt_one one_lt_two
          -- Square integrability of k1Gain u₀, through k1GainDom after a shift
          have hGInt : ∀ u₀ : Vec3, Integrable (fun w : Vec3 => (k1Gain u₀ w) ^ 2) volume := fun u₀ => by
            have hmp := measurePreserving_add_left (volume : Measure Vec3) u₀
            have hMeas : Measurable (fun u : Vec3 => (k1Gain u₀ (add3 u₀ u)) ^ 2) := by
              unfold k1Gain
              have hdiag : MeasurableSet {u : Vec3 | u₀ = add3 u₀ u} :=
                (isClosed_eq continuous_const (continuous_pi fun i => continuous_const.add (continuous_apply i))).measurableSet
              refine (Measurable.ite hdiag measurable_const ?_).pow_const 2
              have hadd : Continuous (fun u : Vec3 => add3 u₀ u) :=
                continuous_pi fun i => continuous_const.add (continuous_apply i)
              have hsub : Continuous (fun u : Vec3 => sub3 u₀ (add3 u₀ u)) :=
                continuous_pi fun i => continuous_const.sub ((continuous_apply i).comp hadd)
              have hnorm : Continuous (fun u : Vec3 => norm3 (sub3 u₀ (add3 u₀ u))) :=
                Real.continuous_sqrt.comp (by unfold normSq3 dot3; exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hsub).mul ((continuous_apply i).comp hsub))
              have hn : Measurable (fun u : Vec3 => smul3 (norm3 (sub3 u₀ (add3 u₀ u)))⁻¹ (sub3 u₀ (add3 u₀ u))) :=
                measurable_pi_iff.mpr fun i => (hnorm.measurable.inv).mul ((measurable_pi_apply i).comp hsub.measurable)
              have hd1 : Measurable (fun u : Vec3 => dot3 u₀ (smul3 (norm3 (sub3 u₀ (add3 u₀ u)))⁻¹ (sub3 u₀ (add3 u₀ u)))) :=
                Finset.measurable_sum _ fun i _ => measurable_const.mul ((measurable_pi_apply i).comp hn)
              have hd2 : Measurable (fun u : Vec3 => dot3 (add3 u₀ u) (smul3 (norm3 (sub3 u₀ (add3 u₀ u)))⁻¹ (sub3 u₀ (add3 u₀ u)))) :=
                Finset.measurable_sum _ fun i _ => ((continuous_apply i).comp hadd).measurable.mul ((measurable_pi_apply i).comp hn)
              exact (measurable_const.div (measurable_const.mul hnorm.measurable)).mul
                (Real.measurable_exp.comp ((((hd1.pow_const 2).add (hd2.pow_const 2)).div_const 4).neg))
            have hShiftInt : Integrable (fun u : Vec3 => (k1Gain u₀ (add3 u₀ u)) ^ 2) volume :=
              Integrable.mono' k1GainDom_sq_integrable hMeas.aestronglyMeasurable
                (ae_of_all _ fun u => by
                  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
                  exact pow_le_pow_left₀ (k1Gain_nonneg u₀ _) (k1Gain_shift_le_dom u₀ u) 2)
            have hEq : (fun u : Vec3 => (k1Gain u₀ (u₀ + u)) ^ 2) = fun u => (k1Gain u₀ (add3 u₀ u)) ^ 2 := by
              funext u; congr 2
            rw [← hEq] at hShiftInt
            exact (hmp.integrable_comp_emb (MeasurableEquiv.addLeft u₀).measurableEmbedding).mp hShiftInt
          refine Integrable.mono' (((hGInt v).add (hGInt v₀)).const_mul 2)
            ((((hGainInt v).aestronglyMeasurable).sub ((hGainInt v₀).aestronglyMeasurable)) |> fun _ => ?_)
            (ae_of_all _ fun w => ?_)
          · -- Measurability
            have hM : ∀ u₀ : Vec3, Measurable (fun w : Vec3 => k1Gain u₀ w) := fun u₀ => by
              unfold k1Gain
              have hdiag : MeasurableSet {w : Vec3 | u₀ = w} := (isClosed_eq continuous_const continuous_id).measurableSet
              refine Measurable.ite hdiag measurable_const ?_
              have hsub : Continuous (fun w : Vec3 => sub3 u₀ w) :=
                continuous_pi fun i => continuous_const.sub (continuous_apply i)
              have hnorm : Continuous (fun w : Vec3 => norm3 (sub3 u₀ w)) :=
                Real.continuous_sqrt.comp (by unfold normSq3 dot3; exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hsub).mul ((continuous_apply i).comp hsub))
              have hn : Measurable (fun w : Vec3 => smul3 (norm3 (sub3 u₀ w))⁻¹ (sub3 u₀ w)) :=
                measurable_pi_iff.mpr fun i => (hnorm.measurable.inv).mul ((measurable_pi_apply i).comp hsub.measurable)
              have hd1 : Measurable (fun w : Vec3 => dot3 u₀ (smul3 (norm3 (sub3 u₀ w))⁻¹ (sub3 u₀ w))) :=
                Finset.measurable_sum _ fun i _ => measurable_const.mul ((measurable_pi_apply i).comp hn)
              have hd2 : Measurable (fun w : Vec3 => dot3 w (smul3 (norm3 (sub3 u₀ w))⁻¹ (sub3 u₀ w))) :=
                Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).mul ((measurable_pi_apply i).comp hn)
              exact (measurable_const.div (measurable_const.mul hnorm.measurable)).mul
                (Real.measurable_exp.comp ((((hd1.pow_const 2).add (hd2.pow_const 2)).div_const 4).neg))
            exact (((hM v).sub (hM v₀)).pow_const 2).aestronglyMeasurable
          · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            simp only [Pi.add_apply]
            nlinarith [sq_nonneg (k1Gain v w + k1Gain v₀ w)]
        exact hInt hSub
    -- Cauchy-Schwarz: |∫ (k1Gain v - k1Gain v₀) f| ≤ √(∫ (k1Gain v - k1Gain v₀)²) * √(∫ f²)
    have hCS : |∫ w : Vec3, (k1Gain v w * f w - k1Gain v₀ w * f w)| ≤
        Real.sqrt (∫ w : Vec3, (k1Gain v w - k1Gain v₀ w) ^ 2) * nf := by
      set A := ∫ w : Vec3, (k1Gain v w - k1Gain v₀ w) ^ 2
      set B := ∫ w : Vec3, (f w) ^ 2
      have hA : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
      have hB' : 0 ≤ B := integral_nonneg fun _ => sq_nonneg _
      by_cases hA0 : A = 0
      · have hzero : (fun w : Vec3 => (k1Gain v w - k1Gain v₀ w) ^ 2) =ᵐ[volume] 0 :=
          (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hDiffSqInt).mp hA0
        have hEq0 : (∫ w : Vec3, (k1Gain v w * f w - k1Gain v₀ w * f w)) = 0 := by
          refine integral_eq_zero_of_ae ?_
          filter_upwards [hzero] with w hw
          simp only [Pi.zero_apply] at hw ⊢
          have h1 : k1Gain v w - k1Gain v₀ w = 0 := sq_eq_zero_iff.mp hw
          have h2 : k1Gain v w = k1Gain v₀ w := sub_eq_zero.mp h1
          rw [h2]; ring
        rw [hEq0, abs_zero, hA0, Real.sqrt_zero, zero_mul]
      · by_cases hB0 : B = 0
        · have hzero : (fun w : Vec3 => (f w) ^ 2) =ᵐ[volume] 0 :=
            (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hSqF).mp hB0
          have hEq0 : (∫ w : Vec3, (k1Gain v w * f w - k1Gain v₀ w * f w)) = 0 := by
            refine integral_eq_zero_of_ae ?_
            filter_upwards [hzero] with w hw
            simp only [Pi.zero_apply] at hw ⊢
            have h1 : f w = 0 := sq_eq_zero_iff.mp hw
            rw [h1]; ring
          rw [hEq0, abs_zero]; positivity
        · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
          have hBpos : 0 < B := lt_of_le_of_ne hB' (Ne.symm hB0)
          let t : ℝ := Real.sqrt (B / A)
          have htPos : 0 < t := Real.sqrt_pos.mpr (div_pos hBpos hApos)
          have hIneq : |∫ w : Vec3, (k1Gain v w * f w - k1Gain v₀ w * f w)| ≤
              (t / 2) * A + (1 / (2 * t)) * B := by
            calc |∫ w : Vec3, (k1Gain v w * f w - k1Gain v₀ w * f w)|
                ≤ ∫ w : Vec3, |k1Gain v w * f w - k1Gain v₀ w * f w| := abs_integral_le_integral_abs
              _ ≤ ∫ w : Vec3, ((t / 2) * (k1Gain v w - k1Gain v₀ w) ^ 2 + (1 / (2 * t)) * (f w) ^ 2) := by
                  refine integral_mono ((hGainInt v).sub (hGainInt v₀)).abs
                    ((hDiffSqInt.const_mul (t / 2)).add (hSqF.const_mul (1 / (2 * t)))) fun w => ?_
                  have hfac : k1Gain v w * f w - k1Gain v₀ w * f w = (k1Gain v w - k1Gain v₀ w) * f w := by ring
                  rw [hfac, abs_mul]
                  have hsq := sq_nonneg (Real.sqrt t * |k1Gain v w - k1Gain v₀ w| - (Real.sqrt t)⁻¹ * |f w|)
                  have ht1 : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt htPos.le
                  have ht2 : (Real.sqrt t)⁻¹ * (Real.sqrt t)⁻¹ = t⁻¹ := by
                    rw [← mul_inv, ht1]
                  have ht3 : Real.sqrt t * (Real.sqrt t)⁻¹ = 1 :=
                    mul_inv_cancel₀ (Real.sqrt_pos.mpr htPos).ne'
                  have hcomb : (Real.sqrt t * |k1Gain v w - k1Gain v₀ w| - (Real.sqrt t)⁻¹ * |f w|) ^ 2 =
                      t * (k1Gain v w - k1Gain v₀ w) ^ 2 + t⁻¹ * (f w) ^ 2 -
                        2 * |k1Gain v w - k1Gain v₀ w| * |f w| := by
                    calc _ = (Real.sqrt t * Real.sqrt t) * |k1Gain v w - k1Gain v₀ w| ^ 2 +
                              ((Real.sqrt t)⁻¹ * (Real.sqrt t)⁻¹) * |f w| ^ 2 -
                              2 * (Real.sqrt t * (Real.sqrt t)⁻¹) * |k1Gain v w - k1Gain v₀ w| * |f w| := by ring
                      _ = t * (k1Gain v w - k1Gain v₀ w) ^ 2 + t⁻¹ * (f w) ^ 2 -
                            2 * |k1Gain v w - k1Gain v₀ w| * |f w| := by
                              rw [ht1, ht2, ht3, sq_abs, sq_abs]; ring
                  have hdiv : 1 / (2 * t) = t⁻¹ / 2 := by field_simp [htPos.ne']
                  rw [hdiv]; linarith
              _ = (t / 2) * A + (1 / (2 * t)) * B := by
                  rw [integral_add (hDiffSqInt.const_mul _) (hSqF.const_mul _),
                    integral_const_mul, integral_const_mul]
          have hVal : (t / 2) * A + (1 / (2 * t)) * B = Real.sqrt A * Real.sqrt B := by
            have htEq : t = Real.sqrt B / Real.sqrt A := Real.sqrt_div hB' A
            have hsA : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hApos).ne'
            have hsB : Real.sqrt B ≠ 0 := (Real.sqrt_pos.mpr hBpos).ne'
            have hsqA : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt hA
            have hsqB : Real.sqrt B * Real.sqrt B = B := Real.mul_self_sqrt hB'
            rw [htEq]
            field_simp [hsA, hsB]
            nlinarith [hsqA, hsqB]
          linarith
    have hDistLt := hB hv
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at hDistLt
    have hSqrtLt : Real.sqrt (∫ w : Vec3, (k1Gain v w - k1Gain v₀ w) ^ 2) < ε / (nf + 1) := by
      calc Real.sqrt (∫ w : Vec3, (k1Gain v w - k1Gain v₀ w) ^ 2)
          < Real.sqrt ((ε / (nf + 1)) ^ 2) := Real.sqrt_lt_sqrt (integral_nonneg fun _ => sq_nonneg _) hDistLt
        _ = ε / (nf + 1) := Real.sqrt_sq (by positivity)
    have hMulLt : Real.sqrt (∫ w : Vec3, (k1Gain v w - k1Gain v₀ w) ^ 2) * nf < ε := by
      have h1 : Real.sqrt (∫ w : Vec3, (k1Gain v w - k1Gain v₀ w) ^ 2) * nf ≤
          Real.sqrt (∫ w : Vec3, (k1Gain v w - k1Gain v₀ w) ^ 2) * (nf + 1) := by
        nlinarith [Real.sqrt_nonneg (∫ w : Vec3, (k1Gain v w - k1Gain v₀ w) ^ 2)]
      have h2 : Real.sqrt (∫ w : Vec3, (k1Gain v w - k1Gain v₀ w) ^ 2) * (nf + 1) <
          (ε / (nf + 1)) * (nf + 1) := mul_lt_mul_of_pos_right hSqrtLt (by linarith)
      have h3 : (ε / (nf + 1)) * (nf + 1) = ε := div_mul_cancel₀ ε (by linarith)
      linarith
    linarith
  have hSplit : (fun v : Vec3 => ∫ w : Vec3, carlemanKernel 1 v w * f w) =
      fun v => (∫ w : Vec3, k1Gain v w * f w) - ∫ w : Vec3, k1Loss v w * f w := by
    funext v
    have hEq : (fun w : Vec3 => carlemanKernel 1 v w * f w) =
        fun w => k1Gain v w * f w - k1Loss v w * f w := funext fun w => by
      rw [carlemanKernel_one_eq_sub]; ring
    have hLossV : Integrable (fun w : Vec3 => k1Loss v w * f w) volume := by
      refine ((hLossInt v).const_mul (Real.pi * (unitMaxwellian v) ^ ((1 : ℝ) / 2))).congr
        (ae_of_all _ fun w => ?_)
      unfold k1Loss; ring
    rw [hEq, integral_sub (hGainInt v) hLossV]
  rw [hSplit]
  exact hGainCont.sub hLossCont

/-- Null vectors of `λ - K_1`, used for `ker L = N` in Lemma 3.1. Let `f ∈ L²(ℝ³)` with `K_1 f = λ f` almost everywhere. Then
`M^{-1/2} f` is almost everywhere equal to a continuous function `h`. If `Δh = 0` for all `v`, `v_*` and unit `ω` with
`(v - v_*) · ω > 0`, then `h ∈ N` and `f = √M h` almost everywhere. -/
theorem carleman_L2_nullvector_continuous_and_in_N_proof
    (f : L2Vec3)
    (hNull : (fun v : Vec3 => ∫ w : Vec3, carlemanKernel 1 v w * f w) =ᵐ[volume]
      fun v : Vec3 => collisionFreq v * f v) :
    ∃ h : Vec3 → ℝ,
      Continuous h ∧
      (fun v : Vec3 => (unitMaxwellian v) ^ (-(1 : ℝ) / 2) * f v) =ᵐ[volume] h ∧
      ((∀ v vStar ω : Vec3, normSq3 ω = 1 → 0 < dot3 (sub3 v vStar) ω →
          pairDiff h v vStar ω = 0) →
        ∃ (α d : ℝ) (b : Vec3),
          (∀ v : Vec3, h v = collisionInvariant α b d v) ∧
          (f : Vec3 → ℝ) =ᵐ[volume] fun v => Real.sqrt (unitMaxwellian v) * collisionInvariant α b d v) := by
  obtain ⟨c₁, _c₂, hc₁, _hc₂, hFreq⟩ := collision_freq_comparable_proof
  have hFreqPos : ∀ v : Vec3, 0 < collisionFreq v := fun v => by
    have hw : 1 ≤ weightM v := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [normSq3_nonneg_c v])
    nlinarith [(hFreq v).1]
  let h : Vec3 → ℝ := fun v =>
    (unitMaxwellian v) ^ (-(1 : ℝ) / 2) * ((collisionFreq v)⁻¹ * ∫ w : Vec3, carlemanKernel 1 v w * f w)
  have hCont : Continuous h := by
    have hM : Continuous (fun v : Vec3 => (unitMaxwellian v) ^ (-(1 : ℝ) / 2)) :=
      Continuous.rpow_const (by unfold unitMaxwellian normSq3 dot3; fun_prop)
        (fun v => Or.inl (unitMaxwellian_pos_c v).ne')
    have hInv : Continuous (fun v : Vec3 => (collisionFreq v)⁻¹) :=
      continuous_collisionFreq.inv₀ fun v => (hFreqPos v).ne'
    exact hM.mul (hInv.mul (carleman_K1_apply_continuous f))
  have hAE : (fun v : Vec3 => (unitMaxwellian v) ^ (-(1 : ℝ) / 2) * f v) =ᵐ[volume] h := by
    filter_upwards [hNull] with v hv
    dsimp only [h]
    rw [hv, inv_mul_cancel_left₀ (hFreqPos v).ne']
  refine ⟨h, hCont, hAE, fun hInc => ?_⟩
  have hAll : ∀ v vStar ω : Vec3, normSq3 ω = 1 →
      h (postCollisionV v vStar ω) + h (postCollisionVStar v vStar ω) = h v + h vStar := by
    intro v vStar ω hω
    rcases lt_trichotomy (dot3 (sub3 v vStar) ω) 0 with hneg | hzero | hpos
    · -- Outgoing: replace ω by -ω, which does not change postCollisionV and postCollisionVStar
      let ω' : Vec3 := smul3 (-1) ω
      have hω' : normSq3 ω' = 1 := by
        unfold ω' normSq3 dot3 smul3
        unfold normSq3 dot3 at hω
        simpa [Fin.sum_univ_three] using hω
      have hdot' : 0 < dot3 (sub3 v vStar) ω' := by
        dsimp only [ω']; rw [dot3_smul_right]; linarith
      have hv' : postCollisionV v vStar ω' = postCollisionV v vStar ω := by
        funext i; unfold postCollisionV ω'; rw [dot3_smul_right]; simp [smul3]
      have hvs' : postCollisionVStar v vStar ω' = postCollisionVStar v vStar ω := by
        funext i; unfold postCollisionVStar ω'; rw [dot3_smul_right]; simp [smul3]
      have h0 := hInc v vStar ω' hω' hdot'
      unfold pairDiff at h0
      rw [hv', hvs'] at h0
      linarith
    · -- Grazing: postCollisionV = v, postCollisionVStar = vStar
      have hv' : postCollisionV v vStar ω = v := by
        funext i; unfold postCollisionV; rw [hzero]; simp
      have hvs' : postCollisionVStar v vStar ω = vStar := by
        funext i; unfold postCollisionVStar; rw [hzero]; simp
      rw [hv', hvs']
    · have h0 := hInc v vStar ω hω hpos
      unfold pairDiff at h0; linarith
  obtain ⟨α, d, b, hEq⟩ := collision_invariant_characterization_proof h hCont hAll
  refine ⟨α, d, b, hEq, ?_⟩
  filter_upwards [hAE] with v hv
  have hMpos := unitMaxwellian_pos_c v
  have hSqrt : Real.sqrt (unitMaxwellian v) * (unitMaxwellian v) ^ (-(1 : ℝ) / 2) = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hMpos]
    norm_num
  calc (f : Vec3 → ℝ) v = 1 * f v := (one_mul _).symm
    _ = (Real.sqrt (unitMaxwellian v) * (unitMaxwellian v) ^ (-(1 : ℝ) / 2)) * f v := by rw [hSqrt]
    _ = Real.sqrt (unitMaxwellian v) * ((unitMaxwellian v) ^ (-(1 : ℝ) / 2) * f v) := by ring
    _ = Real.sqrt (unitMaxwellian v) * h v := by rw [hv]
    _ = Real.sqrt (unitMaxwellian v) * collisionInvariant α b d v := by rw [hEq v]

end HardSphereFluctuations.Proofs

