-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Background.GammaBounds.Pointwise
import HardSphereFluctuations.Lemma62.AdjointSpaces
import HardSphereFluctuations.Proofs.OperatorAndBackground

@[expose] public section

/-!
# The dual form of the bound of `Γ` in `X`

Cauchy-Schwarz on the collision space with the kernel `|(v - v_*) · ω|`. The collision map takes the gain
terms to the loss terms.
-/

namespace HardSphereFluctuations.Proofs.Background.GammaBoundsAux

open scoped BigOperators ZeroAtInfty
open MeasureTheory Set
open HardSphereFluctuations.Lemma62 (halfMaxwellian)
open HardSphereFluctuations.Lemma62.H3 (continuous_weightM continuous_halfMaxwellian halfMaxwellian_nn
  halfMaxwellian_le_one integrable_weightM_mul_halfMaxwellian le_two_sqrt_of_forall)

attribute [local instance] HardSphereFluctuations.Lemma62.H3.sphere_finite

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-! ### Scalar functions with the decay of `Y` -/

/-- A continuous nonnegative function bounded by a multiple of `m⁻⁴`. -/
structure Decay (a : Vec3 → ℝ) : Prop where
  cont : Continuous a
  nonneg : ∀ v, 0 ≤ a v
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ v, a v ≤ C * (weightM v ^ 4)⁻¹

lemma decay_norm (F : VelY H) : Decay (fun v => ‖velFn F v‖) :=
  ⟨(continuous_velFn F).norm, fun _ => norm_nonneg _, ‖F‖, norm_nonneg F, norm_velFn_le_inv F⟩

/-- `∫ m a²`. -/
noncomputable def mSq (a : Vec3 → ℝ) : ℝ := ∫ v : Vec3, weightM v * a v ^ 2

/-- `∫ a²`. -/
noncomputable def nSq (a : Vec3 → ℝ) : ℝ := ∫ v : Vec3, a v ^ 2

lemma mSq_nonneg (a : Vec3 → ℝ) : 0 ≤ mSq a :=
  integral_nonneg fun v => mul_nonneg (weightM_pos v).le (sq_nonneg _)

lemma nSq_nonneg (a : Vec3 → ℝ) : 0 ≤ nSq a := integral_nonneg fun _ => sq_nonneg _

lemma Decay.integrable_mSq {a : Vec3 → ℝ} (ha : Decay a) :
    Integrable (fun v => weightM v * a v ^ 2) := by
  obtain ⟨C, hC, hb⟩ := ha.bound
  refine (integrable_inv_weight.const_mul (C ^ 2)).mono'
    (continuous_weightM.mul (ha.cont.pow 2)).aestronglyMeasurable (ae_of_all _ fun v => ?_)
  have hm := weightM_pos v
  rw [Real.norm_of_nonneg (mul_nonneg hm.le (sq_nonneg _))]
  have h1 : weightM v * (weightM v ^ 4)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (pow_pos hm 4)]
    exact le_self_pow₀ (one_le_weightM v) (by norm_num)
  calc weightM v * a v ^ 2 ≤ weightM v * (C * (weightM v ^ 4)⁻¹) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ha.nonneg v) (hb v) 2) hm.le
    _ = C ^ 2 * (weightM v ^ 4)⁻¹ * (weightM v * (weightM v ^ 4)⁻¹) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) h1

lemma Decay.integrable_nSq {a : Vec3 → ℝ} (ha : Decay a) : Integrable (fun v => a v ^ 2) := by
  refine ha.integrable_mSq.mono' (ha.cont.pow 2).aestronglyMeasurable (ae_of_all _ fun v => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact le_mul_of_one_le_left (sq_nonneg _) (one_le_weightM v)

lemma Decay.integrable_freq {a : Vec3 → ℝ} (ha : Decay a) :
    Integrable (fun v => collisionFreq v * a v ^ 2) := by
  obtain ⟨_, c₂, _, hc₂, h⟩ := HardSphereFluctuations.Proofs.collision_freq_comparable_proof
  refine (ha.integrable_mSq.const_mul c₂).mono'
    (HardSphereFluctuations.Lemma62.Spaces.continuous_collisionFreq.mul (ha.cont.pow 2)).aestronglyMeasurable
    (ae_of_all _ fun v => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (collisionFreq_pos v).le (sq_nonneg _)), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h v).2 (sq_nonneg _)

lemma Decay.mSq_le {a : Vec3 → ℝ} (ha : Decay a) {c : ℝ} (hc : 0 < c)
    (hfr : ∀ v : Vec3, c * weightM v ≤ collisionFreq v) :
    mSq a ≤ c⁻¹ * ∫ v : Vec3, collisionFreq v * a v ^ 2 := by
  unfold mSq
  rw [← integral_const_mul]
  refine integral_mono ha.integrable_mSq (ha.integrable_freq.const_mul _) fun v => ?_
  have h1 : weightM v ≤ c⁻¹ * collisionFreq v := by
    rw [inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
    exact hfr v
  calc weightM v * a v ^ 2 ≤ c⁻¹ * collisionFreq v * a v ^ 2 :=
        mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    _ = _ := by ring

/-! ### The squares on the collision space -/

/-- The square of a loss product with the kernel `|(v - v_*) · ω|`. -/
noncomputable def lossSq (a b : Vec3 → ℝ) (t : CollV) : ℝ := absDot t * (a t.1 * b t.2.1) ^ 2

lemma lossSq_nonneg (a b : Vec3 → ℝ) (t : CollV) : 0 ≤ lossSq a b t :=
  mul_nonneg (absDot_nonneg t) (sq_nonneg _)

lemma integrable_prod_cont {a b : Vec3 → ℝ} (ha : Integrable a) (hb : Integrable b) (hac : Continuous a)
    (hbc : Continuous b) (ha0 : ∀ v, 0 ≤ a v) (hb0 : ∀ v, 0 ≤ b v) :
    Integrable (fun t : CollV => a t.1 * b t.2.1) collV :=
  integrable_collV ((hac.comp continuous_fst).mul (hbc.comp (continuous_fst.comp continuous_snd))) ha hb
    fun _ => (Real.norm_of_nonneg (mul_nonneg (ha0 _) (hb0 _))).le

lemma lossSq_bound {a b : Vec3 → ℝ} (ha : Decay a) (hb : Decay b) :
    Integrable (lossSq a b) collV ∧
      ∫ t, lossSq a b t ∂collV ≤ 2 * sphereArea * (mSq a * nSq b + nSq a * mSq b) := by
  have cM : ∀ {a : Vec3 → ℝ}, Decay a → Continuous (fun v => weightM v * a v ^ 2) := fun h =>
    continuous_weightM.mul (h.cont.pow 2)
  have pM : ∀ (a : Vec3 → ℝ) (v : Vec3), 0 ≤ weightM v * a v ^ 2 := fun a v =>
    mul_nonneg (weightM_pos v).le (sq_nonneg _)
  have h1 := integrable_prod_cont ha.integrable_mSq hb.integrable_nSq (cM ha) (hb.cont.pow 2) (pM a)
    fun _ => sq_nonneg _
  have h2 := integrable_prod_cont ha.integrable_nSq hb.integrable_mSq (ha.cont.pow 2) (cM hb)
    (fun _ => sq_nonneg _) (pM b)
  have hD := (h1.add h2).const_mul 2
  have hpt : ∀ t : CollV, lossSq a b t ≤ 2 * (weightM t.1 * a t.1 ^ 2 * b t.2.1 ^ 2 +
      a t.1 ^ 2 * (weightM t.2.1 * b t.2.1 ^ 2)) := fun t => by
    calc lossSq a b t ≤ 2 * (weightM t.1 + weightM t.2.1) * (a t.1 * b t.2.1) ^ 2 :=
          mul_le_mul_of_nonneg_right (absDot_le_add t) (sq_nonneg _)
      _ = _ := by ring
  have hc : Continuous (lossSq a b) := continuous_absDot.mul
    (((ha.cont.comp continuous_fst).mul (hb.cont.comp (continuous_fst.comp continuous_snd))).pow 2)
  have hI : Integrable (lossSq a b) collV := hD.mono' hc.aestronglyMeasurable
    (ae_of_all _ fun t => by rw [Real.norm_of_nonneg (lossSq_nonneg a b t)]; exact hpt t)
  refine ⟨hI, (integral_mono hI hD hpt).trans (le_of_eq ?_)⟩
  rw [integral_const_mul]
  have e := integral_add h1 h2
  rw [integral_collV_mul (fun v => weightM v * a v ^ 2) (fun v => b v ^ 2),
    integral_collV_mul (fun v => a v ^ 2) (fun v => weightM v * b v ^ 2)] at e
  refine (congrArg (2 * ·) e).trans ?_
  unfold mSq nSq
  ring

lemma gainSq_bound {a b : Vec3 → ℝ} (ha : Decay a) (hb : Decay b) :
    Integrable (fun t => lossSq a b (swapV t)) collV ∧
      ∫ t, lossSq a b (swapV t) ∂collV ≤ 2 * sphereArea * (mSq a * nSq b + nSq a * mSq b) := by
  obtain ⟨h1, h2⟩ := lossSq_bound ha hb
  obtain ⟨h3, h4⟩ := integral_transfer mp_swapV h1
  exact ⟨h3, h4.trans_le h2⟩

/-- The square of the test function with the weight `√M_*`. -/
noncomputable def testSq (w : Vec3 → ℝ) (t : CollV) : ℝ := absDot t * (halfMaxwellian t.2.1 * w t.1) ^ 2

/-- `∫ m √M`. -/
noncomputable def massM : ℝ := ∫ v : Vec3, weightM v * halfMaxwellian v

lemma massM_nonneg : 0 ≤ massM :=
  integral_nonneg fun v => mul_nonneg (weightM_pos v).le (halfMaxwellian_nn v)

lemma testSq_nonneg (w : Vec3 → ℝ) (t : CollV) : 0 ≤ testSq w t :=
  mul_nonneg (absDot_nonneg t) (sq_nonneg _)

lemma testSq_bound {w : Vec3 → ℝ} (hw : Decay w) :
    Integrable (testSq w) collV ∧ ∫ t, testSq w t ∂collV ≤ 4 * sphereArea * (mSq w * massM) := by
  have h1 := (integrable_prod_cont hw.integrable_mSq integrable_weightM_mul_halfMaxwellian
    (continuous_weightM.mul (hw.cont.pow 2)) (continuous_weightM.mul continuous_halfMaxwellian)
    (fun v => mul_nonneg (weightM_pos v).le (sq_nonneg _))
    fun v => mul_nonneg (weightM_pos v).le (halfMaxwellian_nn v)).const_mul 4
  have hpt : ∀ t : CollV, testSq w t ≤
      4 * (weightM t.1 * w t.1 ^ 2 * (weightM t.2.1 * halfMaxwellian t.2.1)) := fun t => by
    have hs : halfMaxwellian t.2.1 ^ 2 ≤ halfMaxwellian t.2.1 := by
      rw [sq]; exact mul_le_of_le_one_left (halfMaxwellian_nn _) (halfMaxwellian_le_one _)
    have hm := weightM_pos t.1
    have hm' := weightM_pos t.2.1
    calc testSq w t ≤ 4 * (weightM t.1 * weightM t.2.1) * (halfMaxwellian t.2.1 * w t.1) ^ 2 :=
          mul_le_mul_of_nonneg_right (absDot_le_mul t) (sq_nonneg _)
      _ = 4 * (weightM t.1 * weightM t.2.1) * w t.1 ^ 2 * halfMaxwellian t.2.1 ^ 2 := by ring
      _ ≤ 4 * (weightM t.1 * weightM t.2.1) * w t.1 ^ 2 * halfMaxwellian t.2.1 :=
          mul_le_mul_of_nonneg_left hs (by positivity)
      _ = _ := by ring
  have hc : Continuous (testSq w) := continuous_absDot.mul
    (((continuous_halfMaxwellian.comp (continuous_fst.comp continuous_snd)).mul
      (hw.cont.comp continuous_fst)).pow 2)
  have hI : Integrable (testSq w) collV := h1.mono' hc.aestronglyMeasurable
    (ae_of_all _ fun t => by rw [Real.norm_of_nonneg (testSq_nonneg w t)]; exact hpt t)
  refine ⟨hI, (integral_mono hI h1 hpt).trans (le_of_eq ?_)⟩
  rw [integral_const_mul, integral_collV_mul (fun v => weightM v * w v ^ 2)
    (fun v => weightM v * halfMaxwellian v)]
  unfold mSq massM
  ring

/-! ### Cauchy-Schwarz -/

/-- The sum of the four products of norms. -/
noncomputable def fourSum (a b : Vec3 → ℝ) (t : CollV) : ℝ :=
  a (swapV t).1 * b (swapV t).2.1 + b (swapV t).1 * a (swapV t).2.1 + a t.1 * b t.2.1 + b t.1 * a t.2.1

/-- The scalar majorant of the form. -/
noncomputable def formZ (w a b : Vec3 → ℝ) (t : CollV) : ℝ := qK t.1 t.2 * (w t.1 * fourSum a b t)

lemma fourSum_nonneg {a b : Vec3 → ℝ} (ha : Decay a) (hb : Decay b) (t : CollV) : 0 ≤ fourSum a b t := by
  have h1 := fun v => ha.nonneg v
  have h2 := fun v => hb.nonneg v
  unfold fourSum
  exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg (h1 _) (h2 _)) (mul_nonneg (h2 _) (h1 _)))
    (mul_nonneg (h1 _) (h2 _))) (mul_nonneg (h2 _) (h1 _))

lemma formZ_nonneg {w a b : Vec3 → ℝ} (hw : Decay w) (ha : Decay a) (hb : Decay b) (t : CollV) :
    0 ≤ formZ w a b t :=
  mul_nonneg (qK_nonneg _ _) (mul_nonneg (hw.nonneg _) (fourSum_nonneg ha hb t))

lemma continuous_formZ {w a b : Vec3 → ℝ} (hw : Decay w) (ha : Decay a) (hb : Decay b) :
    Continuous (formZ w a b) := by
  have p1 : Continuous (fun t : CollV => (swapV t).1) := continuous_fst.comp continuous_swapV
  have p2 : Continuous (fun t : CollV => (swapV t).2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_swapV)
  have p3 : Continuous (fun t : CollV => t.2.1) := continuous_fst.comp continuous_snd
  exact continuous_qK.mul ((hw.cont.comp continuous_fst).mul
    (((((ha.cont.comp p1).mul (hb.cont.comp p2)).add ((hb.cont.comp p1).mul (ha.cont.comp p2))).add
      ((ha.cont.comp continuous_fst).mul (hb.cont.comp p3))).add
      ((hb.cont.comp continuous_fst).mul (ha.cont.comp p3))))

lemma young_four {x y₁ y₂ y₃ y₄ s : ℝ} (hs : 0 < s) :
    x * (y₁ + y₂ + y₃ + y₄) ≤ s / 2 * x ^ 2 + 2 * s⁻¹ * (y₁ ^ 2 + y₂ ^ 2 + y₃ ^ 2 + y₄ ^ 2) := by
  have h1 : (y₁ + y₂ + y₃ + y₄) ^ 2 ≤ 4 * (y₁ ^ 2 + y₂ ^ 2 + y₃ ^ 2 + y₄ ^ 2) := by
    nlinarith [sq_nonneg (y₁ - y₂), sq_nonneg (y₁ - y₃), sq_nonneg (y₁ - y₄), sq_nonneg (y₂ - y₃),
      sq_nonneg (y₂ - y₄), sq_nonneg (y₃ - y₄)]
  have h2 : 0 ≤ s⁻¹ / 2 * (s * x - (y₁ + y₂ + y₃ + y₄)) ^ 2 := by positivity
  have h3 : s⁻¹ / 2 * (s * x - (y₁ + y₂ + y₃ + y₄)) ^ 2 =
      s / 2 * x ^ 2 + s⁻¹ / 2 * (y₁ + y₂ + y₃ + y₄) ^ 2 - x * (y₁ + y₂ + y₃ + y₄) := by
    field_simp; ring
  have h4 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ s⁻¹ / 2 by positivity)
  linarith

/-- The four squares. -/
noncomputable def fourSq (a b : Vec3 → ℝ) (t : CollV) : ℝ :=
  lossSq a b (swapV t) + lossSq b a (swapV t) + lossSq a b t + lossSq b a t

lemma formZ_le {w a b : Vec3 → ℝ} (hw : Decay w) (ha : Decay a) (hb : Decay b) {s : ℝ} (hs : 0 < s)
    (t : CollV) : formZ w a b t ≤ s / 2 * testSq w t + 2 * s⁻¹ * fourSq a b t := by
  have h1 : formZ w a b t ≤ absDot t * ((halfMaxwellian t.2.1 * w t.1) * fourSum a b t) := by
    have h0 : 0 ≤ halfMaxwellian t.2.1 * (w t.1 * fourSum a b t) :=
      mul_nonneg (halfMaxwellian_nn _) (mul_nonneg (hw.nonneg _) (fourSum_nonneg ha hb t))
    calc formZ w a b t = collisionKernelB t.1 t.2.1 (om t.2.2) *
          (halfMaxwellian t.2.1 * (w t.1 * fourSum a b t)) := by unfold formZ qK; ring
      _ ≤ absDot t * (halfMaxwellian t.2.1 * (w t.1 * fourSum a b t)) :=
          mul_le_mul_of_nonneg_right (kernelB_le_absDot t) h0
      _ = _ := by ring
  refine h1.trans ((mul_le_mul_of_nonneg_left (young_four hs) (absDot_nonneg t)).trans (le_of_eq ?_))
  unfold fourSq testSq lossSq
  rw [absDot_swapV]
  ring

/-- The bound of the majorant by the norms. -/
lemma formZ_bound {w a b : Vec3 → ℝ} (hw : Decay w) (ha : Decay a) (hb : Decay b) :
    Integrable (formZ w a b) collV ∧
      ∫ t, formZ w a b t ∂collV ≤ 2 * (Real.sqrt (2 * sphereArea * (mSq w * massM)) *
        Real.sqrt (16 * sphereArea * (mSq a * nSq b + nSq a * mSq b))) := by
  obtain ⟨iw, bw⟩ := testSq_bound hw
  obtain ⟨i1, b1⟩ := gainSq_bound ha hb
  obtain ⟨i2, b2⟩ := gainSq_bound hb ha
  obtain ⟨i3, b3⟩ := lossSq_bound ha hb
  obtain ⟨i4, b4⟩ := lossSq_bound hb ha
  have iF : Integrable (fourSq a b) collV := ((i1.add i2).add i3).add i4
  have bF : ∫ t, fourSq a b t ∂collV ≤ 8 * sphereArea * (mSq a * nSq b + nSq a * mSq b) := by
    have e : ∫ t, fourSq a b t ∂collV = ∫ t, lossSq a b (swapV t) ∂collV +
        ∫ t, lossSq b a (swapV t) ∂collV + ∫ t, lossSq a b t ∂collV + ∫ t, lossSq b a t ∂collV := by
      have e1 := integral_add ((i1.add i2).add i3) i4
      have e2 := integral_add (i1.add i2) i3
      have e3 := integral_add i1 i2
      exact e1.trans (congrArg (· + ∫ t, lossSq b a t ∂collV)
        (e2.trans (congrArg (· + ∫ t, lossSq a b t ∂collV) e3)))
    have e' : 2 * sphereArea * (mSq b * nSq a + nSq b * mSq a) =
        2 * sphereArea * (mSq a * nSq b + nSq a * mSq b) := by ring
    linarith
  have hD : ∀ s : ℝ, Integrable (fun t => s / 2 * testSq w t + 2 * s⁻¹ * fourSq a b t) collV := fun s =>
    (iw.const_mul _).add (iF.const_mul _)
  have hI : Integrable (formZ w a b) collV := (hD 1).mono' (continuous_formZ hw ha hb).aestronglyMeasurable
    (ae_of_all _ fun t => by
      rw [Real.norm_of_nonneg (formZ_nonneg hw ha hb t)]; exact formZ_le hw ha hb one_pos t)
  refine ⟨hI, le_two_sqrt_of_forall (integral_nonneg (formZ_nonneg hw ha hb)) ?_ ?_ fun s hs => ?_⟩
  · have := sphereArea_nonneg
    have := mSq_nonneg w
    have := massM_nonneg
    positivity
  · have := sphereArea_nonneg
    have := mSq_nonneg a
    have := mSq_nonneg b
    have := nSq_nonneg a
    have := nSq_nonneg b
    positivity
  · refine (integral_mono hI (hD s) (formZ_le hw ha hb hs)).trans ?_
    rw [integral_add (iw.const_mul _) (iF.const_mul _), integral_const_mul, integral_const_mul]
    have e1 := mul_le_mul_of_nonneg_left bw (show 0 ≤ s / 2 by positivity)
    have e2 := mul_le_mul_of_nonneg_left bF (show 0 ≤ 2 * s⁻¹ by positivity)
    refine (add_le_add e1 e2).trans (le_of_eq ?_)
    ring

/-! ### The form -/

lemma norm_gamI_le_fourSum (A : SpaceAlgebra H) (f g : Vec3 → H) (t : CollV) :
    ‖gamI A f g t.1 t.2‖ ≤
      qK t.1 t.2 * (‖A.mul‖ * fourSum (fun v => ‖f v‖) (fun v => ‖g v‖) t) := by
  have hsum : ‖gamI A f g t.1 t.2‖ ≤ ‖gainI A f g t.1 t.2‖ + ‖gainI A g f t.1 t.2‖ +
      ‖lossI A f g t.1 t.2‖ + ‖lossI A g f t.1 t.2‖ :=
    (norm_sub_le _ _).trans (add_le_add_left ((norm_sub_le _ _).trans
      (add_le_add_left (norm_add_le _ _) _)) _)
  refine hsum.trans ((add_le_add (add_le_add (add_le_add (norm_qK_smul A t.1 t.2 _ _)
    (norm_qK_smul A t.1 t.2 _ _)) (norm_qK_smul A t.1 t.2 _ _)) (norm_qK_smul A t.1 t.2 _ _)).trans
    (le_of_eq ?_))
  simp only [fourSum, swapV]
  ring

/-- The form is at most the integral of the scalar majorant. -/
lemma abs_form_le (A : SpaceAlgebra H) (F G W : VelY H) :
    |∫ v : Vec3, inner ℝ (velFn W v) (gammaOp A (velFn F) (velFn G) v)| ≤
      1 / 2 * ‖A.mul‖ * ∫ t, formZ (fun v => ‖velFn W v‖) (fun v => ‖velFn F v‖)
        (fun v => ‖velFn G v‖) t ∂collV := by
  obtain ⟨hZ, _⟩ := formZ_bound (decay_norm W) (decay_norm F) (decay_norm G)
  set Y : CollV → ℝ := fun t => ‖velFn W t.1‖ * ‖gamI A (velFn F) (velFn G) t.1 t.2‖ with hY
  have hYle : ∀ t, Y t ≤ ‖A.mul‖ * formZ (fun v => ‖velFn W v‖) (fun v => ‖velFn F v‖)
      (fun v => ‖velFn G v‖) t := fun t => by
    refine (mul_le_mul_of_nonneg_left (norm_gamI_le_fourSum A _ _ t) (norm_nonneg _)).trans
      (le_of_eq ?_)
    unfold formZ
    ring
  have hYc : Continuous Y :=
    ((continuous_velFn W).comp continuous_fst).norm.mul (continuous_gamI A F G).norm
  have hYi : Integrable Y collV := (hZ.const_mul ‖A.mul‖).mono' hYc.aestronglyMeasurable
    (ae_of_all _ fun t => by
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]; exact hYle t)
  have hpt : ∀ v : Vec3, ‖inner ℝ (velFn W v) (gammaOp A (velFn F) (velFn G) v)‖ ≤
      1 / 2 * ∫ p, Y (v, p) ∂collP := fun v => by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [gammaOp_eq, norm_smul, Real.norm_of_nonneg (by norm_num), hY]
    dsimp only
    rw [integral_const_mul]
    have h := mul_le_mul_of_nonneg_left
      (norm_integral_le_integral_norm (μ := collP) (gamI A (velFn F) (velFn G) v))
      (norm_nonneg (velFn W v))
    linarith
  have hfub : Integrable (fun v : Vec3 => ∫ p, Y (v, p) ∂collP) := hYi.integral_prod_left
  have h1 := norm_integral_le_of_norm_le (hfub.const_mul (1 / 2)) (ae_of_all _ hpt)
  rw [integral_const_mul, ← integral_prod _ hYi, Real.norm_eq_abs] at h1
  have h2 := integral_mono hYi (hZ.const_mul ‖A.mul‖) hYle
  rw [integral_const_mul] at h2
  linarith

lemma sqrt_add_le_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
  have h := mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [add_sq, Real.sq_sqrt hx, Real.sq_sqrt hy]
  linarith

lemma sqrt_two_terms_le {k p q r s : ℝ} (hk : 0 ≤ k) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    Real.sqrt (k * (p * q + r * s)) ≤
      Real.sqrt k * (Real.sqrt p * Real.sqrt q + Real.sqrt r * Real.sqrt s) := by
  rw [Real.sqrt_mul hk, ← Real.sqrt_mul hp, ← Real.sqrt_mul hr]
  exact mul_le_mul_of_nonneg_left (sqrt_add_le_add (by positivity) (by positivity)) (Real.sqrt_nonneg _)

/-- The dual form of the first line of (4.6). -/
lemma exists_form_bound (A : SpaceAlgebra H) : ∃ C : ℝ, 0 ≤ C ∧ ∀ F G W : VelY H,
    |∫ v : Vec3, inner ℝ (velFn W v) (gammaOp A (velFn F) (velFn G) v)| ≤
      C * Real.sqrt (normXlSq (velFn W)) *
        (Real.sqrt (normXSq (velFn F)) * Real.sqrt (normXlSq (velFn G)) +
          Real.sqrt (normXSq (velFn G)) * Real.sqrt (normXlSq (velFn F))) := by
  obtain ⟨c, hc, hfr⟩ := collisionFreq_lower
  have hS := sphereArea_nonneg
  have hM := massM_nonneg
  set k₁ : ℝ := 2 * sphereArea * massM * c⁻¹
  set k₂ : ℝ := 16 * sphereArea * c⁻¹
  have hk₁ : 0 ≤ k₁ := by positivity
  have hk₂ : 0 ≤ k₂ := by positivity
  refine ⟨‖A.mul‖ * (Real.sqrt k₁ * Real.sqrt k₂), by positivity, fun F G W => ?_⟩
  have hnn : ∀ F : VelY H, 0 ≤ normXSq (velFn F) := fun F => integral_nonneg fun _ => sq_nonneg _
  have hln : ∀ F : VelY H, 0 ≤ normXlSq (velFn F) := fun F => integral_nonneg fun v =>
    mul_nonneg (collisionFreq_pos v).le (sq_nonneg _)
  have hm : ∀ F : VelY H, mSq (fun v => ‖velFn F v‖) ≤ c⁻¹ * normXlSq (velFn F) := fun F =>
    (decay_norm F).mSq_le hc hfr
  have hn : ∀ F : VelY H, nSq (fun v => ‖velFn F v‖) = normXSq (velFn F) := fun _ => rfl
  have h1 : Real.sqrt (2 * sphereArea * (mSq (fun v => ‖velFn W v‖) * massM)) ≤
      Real.sqrt k₁ * Real.sqrt (normXlSq (velFn W)) := by
    rw [← Real.sqrt_mul hk₁]
    refine Real.sqrt_le_sqrt ?_
    calc _ = 2 * sphereArea * massM * mSq (fun v => ‖velFn W v‖) := by ring
      _ ≤ 2 * sphereArea * massM * (c⁻¹ * normXlSq (velFn W)) :=
          mul_le_mul_of_nonneg_left (hm W) (by positivity)
      _ = _ := by ring
  have h2 : Real.sqrt (16 * sphereArea * (mSq (fun v => ‖velFn F v‖) * nSq (fun v => ‖velFn G v‖) +
      nSq (fun v => ‖velFn F v‖) * mSq (fun v => ‖velFn G v‖))) ≤
      Real.sqrt k₂ * (Real.sqrt (normXSq (velFn F)) * Real.sqrt (normXlSq (velFn G)) +
          Real.sqrt (normXSq (velFn G)) * Real.sqrt (normXlSq (velFn F))) := by
    refine le_trans (Real.sqrt_le_sqrt ?_) (sqrt_two_terms_le hk₂ (hnn F) (hln G) (hnn G) (hln F))
    rw [hn, hn]
    have e1 := mul_le_mul_of_nonneg_right (hm F) (hnn G)
    have e2 := mul_le_mul_of_nonneg_left (hm G) (hnn F)
    calc _ ≤ 16 * sphereArea * (c⁻¹ * normXlSq (velFn F) * normXSq (velFn G) +
          normXSq (velFn F) * (c⁻¹ * normXlSq (velFn G))) :=
          mul_le_mul_of_nonneg_left (add_le_add e1 e2) (by positivity)
      _ = _ := by ring
  have h3 := (formZ_bound (decay_norm W) (decay_norm F) (decay_norm G)).2
  have h4 := mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)
  refine (abs_form_le A F G W).trans ?_
  have h5 := mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left h4 (by norm_num)))
    (show 0 ≤ 1 / 2 * ‖A.mul‖ by positivity)
  refine h5.trans (le_of_eq ?_)
  ring

end HardSphereFluctuations.Proofs.Background.GammaBoundsAux
