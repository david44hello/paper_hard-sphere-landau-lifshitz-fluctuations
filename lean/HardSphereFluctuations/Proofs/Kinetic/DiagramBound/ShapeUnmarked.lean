-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.DiagramBound.Shape
public import HardSphereFluctuations.Proofs.Kinetic.DiagramBound.Density
public import HardSphereFluctuations.Proofs.Kinetic.DiagramBound.Velocities
public import HardSphereFluctuations.Proofs.Kinetic.DiagramBound.Counting
public import HardSphereFluctuations.Proofs.Kinetic.ChordTools

@[expose] public section

/-!
# One shape without the mark

A link has the weight `1{|x_a - x_b| ≤ R ε} + ε^D`. The starting densities put `x_a` and `x_b` into unit cells `α_a`, `α_b`. So
`ε^D` may be replaced by `ε^D 1{|x_a - x_b - (α_a - α_b)| ≤ 2}`, and an erased link is a link with a ball of radius 2. The
diagram stays connected. For `D ≥ 3` each link costs a constant times `ε³`.
-/

namespace HardSphereFluctuations.Proofs.Kinetic

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

variable {L r : ℕ}

/-- The links with the weight `1{|y| ≤ ρ} + δ 1{|y - (α_a - α_b)| ≤ 2}`. -/
noncomputable def cellLinks {ι : Type*} (ρ δ : ℝ) (α : ι → Fin 3 → ℤ) (ls : List (ι × ι)) : List (WLink ι) :=
  ls.map fun e => (e.1, e.2, fun y => {y | norm3 y ≤ ρ}.indicator 1 y + ENNReal.ofReal δ *
    (Metric.closedBall (fun k => (α e.1 k : ℝ) - α e.2 k) 2).indicator 1 y)

/-- The integral of the weight of one link. -/
theorem lintegral_cellLinks_le {ι : Type*} {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ : 0 ≤ δ) (α : ι → Fin 3 → ℤ) (ls : List (ι × ι)) :
    ∀ e ∈ cellLinks ρ δ α ls, Measurable e.2.2 ∧ ∫⁻ y, e.2.2 y ≤ ENNReal.ofReal (8 * ρ ^ 3 + 64 * δ) := by
  intro e he
  obtain ⟨e', _, rfl⟩ := List.mem_map.1 he
  have h1 : MeasurableSet {y : Vec3 | norm3 y ≤ ρ} := by
    refine measurableSet_le (Measurable.sqrt ?_) measurable_const
    unfold normSq3 dot3; fun_prop
  have h2 : MeasurableSet (Metric.closedBall (fun k => (α e'.1 k : ℝ) - α e'.2 k) 2 : Set Vec3) :=
    measurableSet_closedBall
  have hm1 : Measurable ({y : Vec3 | norm3 y ≤ ρ}.indicator (1 : Vec3 → ℝ≥0∞)) := measurable_one.indicator h1
  have hm2 : Measurable ((Metric.closedBall (fun k => (α e'.1 k : ℝ) - α e'.2 k) 2 : Set Vec3).indicator
      (1 : Vec3 → ℝ≥0∞)) := measurable_one.indicator h2
  refine ⟨hm1.add (hm2.const_mul _), ?_⟩
  have hv1 : volume {y : Vec3 | norm3 y ≤ ρ} ≤ ENNReal.ofReal (8 * ρ ^ 3) := by
    have hsub : {y : Vec3 | norm3 y ≤ ρ} ⊆ Metric.closedBall 0 ρ := fun y hy => by
      rw [mem_closedBall_zero_iff]
      exact (ChordToolsAux.norm_le_norm3 y).trans hy
    refine (measure_mono hsub).trans_eq ?_
    rw [Real.volume_pi_closedBall _ hρ, Fintype.card_fin]
    congr 1; ring
  have hv2 : volume (Metric.closedBall (fun k => (α e'.1 k : ℝ) - α e'.2 k) 2 : Set Vec3) = ENNReal.ofReal 64 := by
    rw [Real.volume_pi_closedBall _ zero_le_two, Fintype.card_fin]
    congr 1; norm_num
  simp only
  rw [lintegral_add_left hm1, lintegral_const_mul _ hm2, lintegral_indicator_one h1, lintegral_indicator_one h2, hv2,
    ← ENNReal.ofReal_mul hδ, ENNReal.ofReal_add (by positivity) (by positivity), mul_comm δ]
  gcongr

/-- The weight of the links for positions in the cells `α`. The links start at time zero. -/
theorem linkWeight_le_cellLinks {ε R τ : ℝ} (hε : 0 < ε) (D : ℕ) (G : Diagram L r)
    (hG : ∀ e ∈ G.links, (G.birth e.1 : ℕ) = 0 ∧ (G.birth e.2 : ℕ) = 0) (α : G.Line → Fin 3 → ℤ) (z : G.Line → Phase)
    (hz : ∀ l, norm3 (sub3 (z l).1 fun k => (α l k : ℝ)) ≤ 1) :
    G.linkWeight ε R D z ≤ linkProd (cellLinks (max R 1 * ε) (ε ^ D) α G.links) (G.startFlights τ z) := by
  classical
  have h0 : ∀ l, (G.birth l : ℕ) = 0 → (G.startFlights τ z l).1 = (z l).1 := fun l hl => by
    simp [Diagram.startFlights, flightThrough, hl]
  unfold Diagram.linkWeight linkProd cellLinks
  rw [List.map_map]
  generalize G.links = ls at hG
  induction ls with
  | nil => simp
  | cons e ls ih =>
    simp only [List.map_cons, List.prod_cons]
    refine mul_le_mul' ?_ (ih fun e' he' => hG e' (List.mem_cons_of_mem _ he'))
    obtain ⟨h1, h2⟩ := hG e List.mem_cons_self
    simp only [Function.comp_apply, h0 _ h1, h0 _ h2]
    refine add_le_add ?_ ?_
    · by_cases h : norm3 (sub3 (z e.1).1 (z e.2).1) ≤ R * ε
      · have h' : (z e.1).1 - (z e.2).1 ∈ {y : Vec3 | norm3 y ≤ max R 1 * ε} := by
          refine h.trans ?_
          gcongr
          exact le_max_left _ _
        rw [ite_eq_left h, indicator_of_mem h']
        exact le_rfl
      · rw [ite_eq_right h]
        exact zero_le
    · have h' : (z e.1).1 - (z e.2).1 ∈ (Metric.closedBall (fun k => (α e.1 k : ℝ) - α e.2 k) 2 : Set Vec3) := by
        rw [mem_closedBall_iff_norm]
        have h3 := (ChordToolsAux.norm_le_norm3 _).trans (hz e.1)
        have h4 := (ChordToolsAux.norm_le_norm3 _).trans (hz e.2)
        have h5 : (z e.1).1 - (z e.2).1 - (fun k => (α e.1 k : ℝ) - α e.2 k) =
            (sub3 (z e.1).1 fun k => (α e.1 k : ℝ)) - sub3 (z e.2).1 fun k => (α e.2 k : ℝ) := by
          funext i; simp [sub3]; ring
        rw [h5]
        exact (norm_sub_le _ _).trans (by linarith)
      rw [indicator_of_mem h', Pi.one_apply, mul_one]

namespace ShapeUnmarkedAux

/-! ### The weight of the records -/

/-- The weight of the records is at most a power of `1 + √E`. -/
theorem rootWeight_marks_le {ε τ u w d : ℝ} (hε : 0 < ε) (hd : 0 ≤ d) (G : Diagram L r) (z : G.Line → Phase) :
    rootWeight d (G.marks ε τ u w z) ≤
      ENNReal.ofReal ((1 + √(energy fun l => (z l).2)) ^ ⌈(r : ℝ) * d⌉₊) := by
  unfold rootWeight
  have hE : 0 ≤ √(energy fun l => (z l).2) := Real.sqrt_nonneg _
  have h1 : ∀ a ∈ (Finset.univ : Finset (Fin r)), ENNReal.ofReal ((1 + (G.marks ε τ u w z a).1) ^ d) ≤
      ENNReal.ofReal ((1 + √(energy fun l => (z l).2)) ^ d) := fun a _ => by
    obtain ⟨h0, h⟩ := G.marks_fst_le (τ := τ) (u := u) (w := w) hε z a
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by linarith) (by linarith) hd)
  refine (Finset.prod_le_prod h1).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Real.rpow_mul_natCast (by positivity), ← Real.rpow_natCast _ ⌈(r : ℝ) * d⌉₊]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith) ((mul_comm _ _).trans_le (Nat.le_ceil _))

/-! ### Measurability -/

lemma measurable_energy_pow {ι : Type*} [Fintype ι] (j : ℕ) :
    Measurable fun F : ι → Phase => ENNReal.ofReal ((1 + √(energy fun l => (F l).2)) ^ j) := by
  refine ENNReal.measurable_ofReal.comp ((measurable_const.add (Measurable.sqrt ?_)).pow_const j)
  unfold energy normSq3 dot3
  fun_prop

lemma measurable_linkWeight (ε R : ℝ) (D : ℕ) (G : Diagram L r) : Measurable (G.linkWeight ε R D) := by
  unfold Diagram.linkWeight
  induction G.links with
  | nil => simp only [List.map_nil, List.prod_nil]; exact measurable_const
  | cons e ls ih =>
    simp only [List.map_cons, List.prod_cons]
    refine Measurable.mul (Measurable.add (Measurable.ite ?_ measurable_const measurable_const) measurable_const) ih
    refine measurableSet_le (Measurable.sqrt ?_) measurable_const
    unfold normSq3 dot3 sub3
    fun_prop

lemma measurable_startFlights (τ : ℝ) (G : Diagram L r) : Measurable (G.startFlights τ) := by
  refine measurable_pi_iff.2 fun l => ?_
  unfold Diagram.startFlights flightThrough
  fun_prop

lemma measurable_offsets (τ : ℝ) (G : Diagram L r) : Measurable (G.offsets τ) := by
  refine measurable_pi_iff.2 fun l => ?_
  unfold Diagram.offsets
  fun_prop

/-! ### The histories of one shape -/

open Classical in
/-- The number of the contacts of retained diagrams that the flights realize. -/
noncomputable def contactSum (ε τ : ℝ) (K : ℕ) (G : Diagram L r) (F : G.Line → Phase) : ℝ≥0∞ :=
  ∑' c : G.Contacts, if (G.withContacts c).IsRetained K then
    historyWeight ε ((G.withContacts c).slotted (slabWindow τ)) 0 F else 0

lemma measurable_history (ε τ : ℝ) (G : Diagram L r) :
    Measurable (historyWeight ε (G.slotted (slabWindow τ)) 0) :=
  (measurable_historyWeight ε (G.measurable_slotted_window fun _ => measurableSet_Ioo)).comp
    (measurable_const.prodMk measurable_id)

lemma measurable_contactSum (ε τ : ℝ) (K : ℕ) (G : Diagram L r) : Measurable (contactSum ε τ K G) := by
  classical
  refine Measurable.tsum fun c => ?_
  split_ifs
  · exact measurable_history ε τ (G.withContacts c)
  · exact measurable_const

/-- The bound of the integrand for the positions in the cells `α`. -/
noncomputable def cellWeight (ε τ ρ : ℝ) (K D j : ℕ) (G : Diagram L r) (α : G.Line → Fin 3 → ℤ)
    (F : G.Line → Phase) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 + √(energy fun l => (F l).2)) ^ j) *
    (linkProd (cellLinks ρ (ε ^ D) α G.links) F * contactSum ε τ K G F)

lemma measurable_links_contacts {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 ≤ ρ) (τ : ℝ) (K D : ℕ) (G : Diagram L r)
    (α : G.Line → Fin 3 → ℤ) :
    Measurable fun F => linkProd (cellLinks ρ (ε ^ D) α G.links) F * contactSum ε τ K G F :=
  (measurable_linkProd fun e he => (lintegral_cellLinks_le hρ (pow_nonneg hε.le D) α G.links e he).1).mul
    (measurable_contactSum ε τ K G)

/-- The integral over the relative positions. -/
theorem compIntegral_cellWeight_le {ε τ ρ : ℝ} (hε : 0 < ε) (hτ : 0 ≤ τ) (hρ : 0 ≤ ρ) (K D j : ℕ) (G : Diagram L r)
    (l₀ : G.Line) (hforest : IsLinkForest l₀ G.links id) {s : ℕ} (hs : s + G.links.length + 1 = Fintype.card G.Line)
    (α : G.Line → Fin 3 → ℤ) (v y X₀ : G.Line → Vec3) :
    compIntegral l₀ id (cellWeight ε τ ρ K D j G α) (place v y 0) X₀ ≤
      ENNReal.ofReal ((1 + √(energy v)) ^ j) * (ENNReal.ofReal (8 * ρ ^ 3 + 64 * ε ^ D) ^ G.links.length *
        ENNReal.ofReal ((256 * ε ^ 2 * √(energy v)) ^ s * mergerSum G.lineCount K s τ)) := by
  refine (compIntegral_mono l₀ id _ (Φ' := fun F => ENNReal.ofReal ((1 + √(energy v)) ^ j) *
    (linkProd (cellLinks ρ (ε ^ D) α G.links) F * contactSum ε τ K G F)) (fun X => le_rfl) X₀).trans ?_
  rw [compIntegral_const_mul l₀ id _ (measurable_links_contacts hε hρ τ K D G α)]
  refine mul_le_mul_right ?_ _
  have hcell := lintegral_cellLinks_le hρ (pow_nonneg hε.le D) α G.links
  refine compIntegral_shape_le hε K G l₀ hforest (W := slabWindow τ) (fun _ => measurableSet_Ioo)
    (lo := fun i => ((i : ℕ) : ℝ) * τ) hτ (fun i t ht => ?_) ?_ (fun e he => (hcell e he).1)
    (fun e he => (hcell e he).2) 0 v y X₀ hs
  · have h := mem_Ioo.1 ht
    exact ⟨h.1.le, by linarith [h.2]⟩
  · rw [cellLinks, List.map_map]
    exact List.map_id _

/-- The integrand is at most the weight of the cells. -/
theorem integrand_le_cellWeight {ε R τ : ℝ} (hε : 0 < ε) (K D j : ℕ) (G : Diagram L r)
    (hG : ∀ e ∈ G.links, (G.birth e.1 : ℕ) = 0 ∧ (G.birth e.2 : ℕ) = 0) (α : G.Line → Fin 3 → ℤ) (z : G.Line → Phase)
    (hz : ∀ l, norm3 (sub3 (z l).1 fun k => (α l k : ℝ)) ≤ 1) :
    G.linkWeight ε R D z * (ENNReal.ofReal ((1 + √(energy fun l => (z l).2)) ^ j) *
        contactSum ε τ K G (G.startFlights τ z)) ≤
      cellWeight ε τ (max R 1 * ε) K D j G α
        (place (fun l => (z l).2) (G.offsets τ fun l => (z l).2) fun l => (z l).1) := by
  rw [← G.startFlights_eq τ z, mul_left_comm]
  exact mul_le_mul_right (mul_le_mul_left (linkWeight_le_cellLinks hε D G hG α z hz) _) _

/-! ### The integral over the velocities -/

/-- The powers of the energy against the Gaussian. -/
theorem lintegral_velocities_le {b c₁ C₀ : ℝ} {ι : Type} [Fintype ι] {s j : ℕ}
    (h : ∫⁻ v : ι → Vec3, ENNReal.ofReal (Real.exp (-(b * energy v)) * (√(energy v) ^ s * (1 + √(energy v)) ^ j)) ≤
      ENNReal.ofReal (C₀ * c₁ ^ (Fintype.card ι + s) * ((1 + s : ℝ) ^ j * (1 + s : ℝ) ^ ((s : ℝ) / 2))))
    {q J X : ℝ} (hq : 0 ≤ q) (hJ : 0 ≤ J) (hX : 0 ≤ X) (p : ℕ) :
    ∫⁻ v : ι → Vec3, ENNReal.ofReal (Real.exp (-(b * energy v))) * (ENNReal.ofReal ((1 + √(energy v)) ^ j) *
        (ENNReal.ofReal J ^ p * ENNReal.ofReal ((q * √(energy v)) ^ s * X))) ≤
      ENNReal.ofReal (J ^ p * (q ^ s * X)) *
        ENNReal.ofReal (C₀ * c₁ ^ (Fintype.card ι + s) * ((1 + s : ℝ) ^ j * (1 + s : ℝ) ^ ((s : ℝ) / 2))) := by
  refine le_trans (le_of_eq ?_) (mul_le_mul_right h _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun v => ?_
  have hE : 0 ≤ √(energy v) := Real.sqrt_nonneg _
  have hexp : 0 ≤ Real.exp (-(b * energy v)) := (Real.exp_pos _).le
  rw [← ENNReal.ofReal_pow hJ, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [mul_pow]
  ring

/-! ### The powers of `ε` and of the constants -/

/-- The volume of the ball of a link and the erased part are both of the order `ε³`. -/
lemma link_volume_le {ε R : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) {D : ℕ} (hD : 3 ≤ D) :
    8 * (max R 1 * ε) ^ 3 + 64 * ε ^ D ≤ (8 * max R 1 ^ 3 + 64) * ε ^ 3 := by
  have h := pow_le_pow_of_le_one hε.1.le hε.2 hD
  rw [mul_pow]
  linarith

/-- `μ^{m-r} ε^{3p} ε^{2s} ≤ μ^{1-r}` for `s = m - 1 - p`. -/
lemma activity_powers_le {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) {f p s r : ℕ} (hr : 1 ≤ r) (h : s + p + 1 = r + f) :
    activity ε ^ f * (ε ^ 3) ^ p * (ε ^ 2) ^ s ≤ (activity ε ^ (r - 1))⁻¹ := by
  have hε0 : 0 < ε := hε.1
  have hA : 0 < activity ε := by unfold activity; positivity
  have h1 : ε ^ 2 * activity ε = 1 := by unfold activity; field_simp
  rw [← one_div, le_div_iff₀ (by positivity)]
  have h2 : activity ε ^ f * activity ε ^ (r - 1) = activity ε ^ s * activity ε ^ p := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  calc activity ε ^ f * (ε ^ 3) ^ p * (ε ^ 2) ^ s * activity ε ^ (r - 1)
      = (activity ε ^ f * activity ε ^ (r - 1)) * ((ε ^ 3) ^ p * (ε ^ 2) ^ s) := by ring
    _ = (ε ^ 2 * activity ε) ^ s * (ε ^ 2 * activity ε) ^ p * ε ^ p := by rw [h2]; ring
    _ = ε ^ p := by rw [h1, one_pow, one_pow, one_mul, one_mul]
    _ ≤ 1 := pow_le_one₀ hε0.le hε.2

/-- All bases together. -/
lemma bases_le {B c₁ : ℝ} (hB : 0 ≤ B) (hc₁ : 1 ≤ c₁) {m s n : ℕ} (hs : s ≤ n) (hm : m ≤ n) :
    B ^ m * 256 ^ s * c₁ ^ (m + s) ≤ (max 1 B * 256 * c₁ ^ 2) ^ n := by
  have h0 : (1 : ℝ) ≤ max 1 B := le_max_left _ _
  calc B ^ m * 256 ^ s * c₁ ^ (m + s) ≤ max 1 B ^ m * 256 ^ s * c₁ ^ (m + s) := by
        gcongr
        exact le_max_right _ _
    _ ≤ max 1 B ^ n * 256 ^ n * c₁ ^ (2 * n) := by
        gcongr
        · norm_num
        · omega
    _ = _ := by rw [mul_pow, mul_pow, pow_mul]

/-- The bounds of all factors give the bound of the shape. -/
theorem final_bound {ε B c₁ C₀ Q J X Y V N : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) (hB : 0 ≤ B) (hc₁ : 1 ≤ c₁) (hC₀ : 0 ≤ C₀)
    (hQ : 1 ≤ Q) (hJ : 0 ≤ J) (hJQ : J ≤ Q * ε ^ 3) (hX : 0 ≤ X) (hXY : X ≤ Y) (hV : 0 ≤ V) {f p s r m n j K : ℕ}
    (hr : 1 ≤ r) (hm : m = r + f) (hs : s + p + 1 = m) (hmn : m ≤ n) (hp : p ≤ K) (hN : (n : ℝ) = N) :
    activity ε ^ f * (8 * B ^ m * (J ^ p * ((256 * ε ^ 2) ^ s * X) *
        (C₀ * c₁ ^ (m + s) * ((1 + s : ℝ) ^ j * V)))) ≤
      8 * C₀ * Q ^ K * (activity ε ^ (r - 1))⁻¹ * (1 + N) ^ j * ((max 1 B * 256 * c₁ ^ 2) ^ n * V * Y) := by
  have hε0 : 0 < ε := hε.1
  have hA : 0 < activity ε := by unfold activity; positivity
  have h1 := activity_powers_le hε hr (hs.trans hm)
  have h2 := bases_le hB hc₁ (s := s) (by omega : s ≤ n) hmn
  have h3 : Q ^ p ≤ Q ^ K := pow_le_pow_right₀ hQ hp
  have h4 : (s : ℝ) ≤ N := by
    rw [← hN]
    exact_mod_cast (by omega : s ≤ n)
  have hN0 : 0 ≤ N := (Nat.cast_nonneg s).trans h4
  have hQ0 : 0 ≤ Q := by linarith
  have hc0 : 0 ≤ c₁ := by linarith
  calc activity ε ^ f * (8 * B ^ m * (J ^ p * ((256 * ε ^ 2) ^ s * X) *
        (C₀ * c₁ ^ (m + s) * ((1 + s : ℝ) ^ j * V))))
      ≤ activity ε ^ f * (8 * B ^ m * ((Q * ε ^ 3) ^ p * ((256 * ε ^ 2) ^ s * X) *
        (C₀ * c₁ ^ (m + s) * ((1 + s : ℝ) ^ j * V)))) := by gcongr
    _ = 8 * C₀ * Q ^ p * (activity ε ^ f * (ε ^ 3) ^ p * (ε ^ 2) ^ s) * (1 + s : ℝ) ^ j *
        ((B ^ m * 256 ^ s * c₁ ^ (m + s)) * V * X) := by rw [mul_pow, mul_pow]; ring
    _ ≤ _ := by gcongr

/-! ### One shape -/

/-- The integral for one shape in terms of the constant and the base of the Gaussian integral. -/
theorem lintegral_shape_le {b B c₁ C₀ : ℝ} (hc₁ : 1 ≤ c₁) (hC₀ : 0 ≤ C₀) {K D j : ℕ} {τ R ε : ℝ} (hτ : 0 < τ)
    (hr : 1 ≤ r) (hD : 3 ≤ D) (hε : ε ∈ Ioc (0 : ℝ) 1) {g : Fin L → Phase → ℝ≥0∞} (hg : IsBirthFamily b B g)
    (G : Diagram L r) (hG : ∃ c, (G.withContacts c).IsRetained K) {s : ℕ}
    (hs : s + G.links.length + 1 = Fintype.card G.Line)
    (hv : ∫⁻ v : G.Line → Vec3, ENNReal.ofReal (Real.exp (-(b * energy v)) *
        (√(energy v) ^ s * (1 + √(energy v)) ^ j)) ≤
      ENNReal.ofReal (C₀ * c₁ ^ (Fintype.card G.Line + s) * ((1 + s : ℝ) ^ j * (1 + s : ℝ) ^ ((s : ℝ) / 2)))) :
    ENNReal.ofReal (activity ε ^ (∑ i, G.fresh i)) * ∫⁻ z, (∏ l, g (G.birth l) (z l)) * (G.linkWeight ε R D z *
        (ENNReal.ofReal ((1 + √(energy fun l => (z l).2)) ^ j) * contactSum ε τ K G (G.startFlights τ z))) ≤
      ENNReal.ofReal (8 * C₀ * (8 * max R 1 ^ 3 + 64) ^ K * (activity ε ^ (r - 1))⁻¹ *
        (1 + ∑ i, (G.lineCount i : ℝ)) ^ j * shapeNumber (max 1 B * 256 * c₁ ^ 2) G.lineCount K s (2 * τ)) := by
  obtain ⟨c₀, hc₀⟩ := hG
  have hε0 : 0 < ε := hε.1
  have hA : 0 < activity ε := by unfold activity; positivity
  have hR : (1 : ℝ) ≤ max R 1 := le_max_right _ _
  have hρ : 0 ≤ max R 1 * ε := by positivity
  set l₀ : G.Line := .inl ⟨0, hr⟩ with hl₀
  have hL : 1 ≤ L := (G.birth l₀).pos
  obtain ⟨-, -, h3, h4, -⟩ := hc₀.sizes hL hr
  rw [Diagram.size_withContacts] at h4
  have hB : 0 ≤ B := by
    obtain ⟨S, hS, hSB, -⟩ := (hg (G.birth l₀)).2
    exact hSB.nonneg hS
  have hforest : IsLinkForest l₀ G.links id := hc₀.isLinkForest l₀
  have hX := mergerSum_nonneg G.lineCount K s hτ.le
  have hdens := lintegral_density_le l₀ (b := b) (B := B) (g := fun l => g (G.birth l)) (fun l => (hg _).1)
    (fun l => (hg _).2) (measurable_offsets τ G)
    (Ψ := fun z => G.linkWeight ε R D z * (ENNReal.ofReal ((1 + √(energy fun l => (z l).2)) ^ j) *
      contactSum ε τ K G (G.startFlights τ z)))
    ((measurable_linkWeight ε R D G).mul ((measurable_energy_pow j).mul
      ((measurable_contactSum ε τ K G).comp (measurable_startFlights τ G))))
    (Θ := cellWeight ε τ (max R 1 * ε) K D j G)
    (fun α => (measurable_energy_pow j).mul (measurable_links_contacts hε0 hρ τ K D G α))
    (fun α z hz => integrand_le_cellWeight hε0 K D j G hc₀.links_birth α z hz)
    (fun α v X₀ => compIntegral_cellWeight_le hε0 hτ.le hρ K D j G l₀ hforest hs α v (G.offsets τ v) X₀)
  have hvel := lintegral_velocities_le hv (q := 256 * ε ^ 2) (J := 8 * (max R 1 * ε) ^ 3 + 64 * ε ^ D)
    (by positivity) (by positivity) hX G.links.length
  refine (mul_le_mul_right (hdens.trans (mul_le_mul_right hvel _)) _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  exact final_bound hε hB hc₁ hC₀ (by linarith [show 0 ≤ 8 * max R 1 ^ 3 by positivity]) (by positivity)
    (link_volume_le hε hD) hX (mergerSum_mono G.lineCount K s hτ.le (by linarith)) (by positivity) hr h3 hs h4
    hc₀.links_le (by push_cast; rfl)

end ShapeUnmarkedAux

open Classical in
/-- **One shape without the mark.** The base `c` depends on `b` and `B` only. -/
theorem shape_unmarked {b B : ℝ} (hb : 0 < b) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ (L r K D : ℕ) (τ d R : ℝ), 0 < τ → 1 ≤ r → 0 ≤ d → 3 ≤ D →
      ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ g : Fin L → Phase → ℝ≥0∞, IsBirthFamily b B g →
        ∀ G : Diagram L r, (∃ c, (G.withContacts c).IsRetained K) →
          ∀ s : ℕ, s + G.links.length + 1 = Fintype.card G.Line → ∀ u w : ℝ,
            ∑' c' : G.Contacts, (if (G.withContacts c').IsRetained K then (G.withContacts c').integral ε τ R D g
                (fun z => rootWeight d ((G.withContacts c').marks ε τ u w z)) else 0) ≤
              ENNReal.ofReal (C * (activity ε ^ (r - 1))⁻¹ * (1 + ∑ i, (G.lineCount i : ℝ)) ^ k *
                shapeNumber c G.lineCount K s (2 * τ)) := by
  obtain ⟨c₁, hc₁, hvel⟩ := lintegral_energy_le hb
  refine ⟨max 1 B * 256 * c₁ ^ 2, ?_, fun L r K D τ d R hτ hr hd hD => ?_⟩
  · have h1 : (1 : ℝ) ≤ max 1 B := le_max_left _ _
    have h2 : (1 : ℝ) ≤ c₁ ^ 2 := one_le_pow₀ hc₁
    nlinarith [mul_le_mul h1 h2 zero_le_one (by linarith)]
  obtain ⟨C₀, hC₀, hvel⟩ := hvel ⌈(r : ℝ) * d⌉₊
  refine ⟨8 * C₀ * (8 * max R 1 ^ 3 + 64) ^ K, ⌈(r : ℝ) * d⌉₊, ?_, fun ε hε g hg G hG s hs u w => ?_⟩
  · have : (0 : ℝ) ≤ max R 1 := zero_le_one.trans (le_max_right _ _)
    positivity
  refine (tsum_integral_le hτ G (fun i => (hg i).1) (rootWeight d)
    (Hist := fun c => historyWeight ε ((G.withContacts c).slotted (slabWindow τ)) 0)
    (fun c => ShapeUnmarkedAux.measurable_history ε τ (G.withContacts c)) fun c z hz => ?_).trans
    (ShapeUnmarkedAux.lintegral_shape_le hc₁ hC₀ hτ hr hD hε hg G hG hs (hvel G.Line s))
  have h1 : historyWeight ε ((G.withContacts c).slotted (slabWindow τ)) 0 (G.startFlights τ z) = 1 :=
    ((G.withContacts c).realizes_iff hτ z).1 hz
  rw [h1, mul_one]
  exact ShapeUnmarkedAux.rootWeight_marks_le hε.1 hd (G.withContacts c) z

end HardSphereFluctuations.Proofs.Kinetic
