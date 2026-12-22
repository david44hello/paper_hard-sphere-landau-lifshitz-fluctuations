-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.DiagramBound.ShapeUnmarked
public import HardSphereFluctuations.Proofs.Kinetic.DiagramBound.Chord
public import HardSphereFluctuations.Proofs.Kinetic.DiagramBound.ShapeMarked.Positions
public import HardSphereFluctuations.Proofs.Kinetic.DiagramBound.ShapeMarked.Constants

@[expose] public section

/-!
# One shape with a marked contact

If all links are physical, the chord integral gives the factor `(w - u) / τ`. The swept balls of the links cost
`1 + τ p √E / ε`, and `ε^p` pays for it. If a link is erased, it gives the factor `ε^A`, and the mark is dropped.
-/

namespace HardSphereFluctuations.Proofs.Kinetic

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

/-- Either all links are physical, or one factor `η` appears. -/
theorem linkProd_cellLinks_le {ι : Type*} {ρ δ δ' η : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1) (hδ : δ ≤ η * δ')
    (α : ι → Fin 3 → ℤ) (ls : List (ι × ι)) (F : ι → Phase) :
    linkProd (cellLinks ρ δ α ls) F ≤
      linkProd (physLinks ρ ls) F + ENNReal.ofReal η * linkProd (cellLinks ρ δ' α ls) F := by
  have hδη : ENNReal.ofReal δ ≤ ENNReal.ofReal η * ENNReal.ofReal δ' := by
    rw [← ENNReal.ofReal_mul hη]; exact ENNReal.ofReal_le_ofReal hδ
  have hη1' : ENNReal.ofReal η ≤ 1 := ENNReal.ofReal_le_one.2 hη1
  have hδδ' : ENNReal.ofReal δ ≤ ENNReal.ofReal δ' := hδη.trans (mul_le_of_le_one_left' hη1')
  have hle : ∀ ls : List (ι × ι), linkProd (cellLinks ρ δ α ls) F ≤ linkProd (cellLinks ρ δ' α ls) F := by
    intro ls
    induction ls with
    | nil => exact le_rfl
    | cons e ls ih =>
      simp only [linkProd, cellLinks, List.map_cons, List.prod_cons] at ih ⊢
      gcongr
  induction ls with
  | nil => simp [linkProd, cellLinks, physLinks]
  | cons e ls ih =>
    set p := {y : Vec3 | norm3 y ≤ ρ}.indicator (1 : Vec3 → ℝ≥0∞) ((F e.1).1 - (F e.2).1) with hp
    set q := (Metric.closedBall (fun k => (α e.1 k : ℝ) - α e.2 k) 2 : Set Vec3).indicator (1 : Vec3 → ℝ≥0∞)
      ((F e.1).1 - (F e.2).1) with hq
    have h1 : ∀ δ, linkProd (cellLinks ρ δ α (e :: ls)) F =
        (p + ENNReal.ofReal δ * q) * linkProd (cellLinks ρ δ α ls) F := fun δ => by
      simp only [linkProd, cellLinks, List.map_cons, List.prod_cons, hp, hq]
    have h2 : linkProd (physLinks ρ (e :: ls)) F = p * linkProd (physLinks ρ ls) F := by
      simp only [linkProd, physLinks, List.map_cons, List.prod_cons, hp]
    rw [h1, h1, h2]
    calc (p + ENNReal.ofReal δ * q) * linkProd (cellLinks ρ δ α ls) F
        = p * linkProd (cellLinks ρ δ α ls) F + ENNReal.ofReal δ * q * linkProd (cellLinks ρ δ α ls) F := add_mul _ _ _
      _ ≤ p * (linkProd (physLinks ρ ls) F + ENNReal.ofReal η * linkProd (cellLinks ρ δ' α ls) F) +
          ENNReal.ofReal η * ENNReal.ofReal δ' * q * linkProd (cellLinks ρ δ' α ls) F := by
        gcongr
        exact hle ls
      _ = _ := by ring

/-- The balls of the grid times have the volume `64 ρ³`. -/
theorem lintegral_gridLinks_le {ι : Type*} {ρ : ℝ} (hρ : 0 < ρ) (ls : List (ι × ι)) (v : ι → Vec3) (j : ℕ) :
    ∀ e ∈ gridLinks ρ ls v j, Measurable e.2.2 ∧ ∫⁻ y, e.2.2 y ≤ ENNReal.ofReal (64 * ρ ^ 3) := by
  intro e he
  obtain ⟨e', _, rfl⟩ := List.mem_map.1 he
  refine ⟨measurable_one.indicator measurableSet_closedBall, ?_⟩
  simp only
  rw [lintegral_indicator_one measurableSet_closedBall, Real.volume_pi_closedBall _ (by positivity), Fintype.card_fin]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

/-- The relative speeds of the links in terms of the energy. -/
theorem linkSpeed_le {ι : Type*} [Fintype ι] (ls : List (ι × ι)) (v : ι → Vec3) :
    0 ≤ linkSpeed ls v ∧ linkSpeed ls v ≤ 2 * ls.length * √(energy v) := by
  have h0 : ∀ l, norm3 (v l) ≤ √(energy v) := fun l =>
    Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun l => normSq3 (v l)) (fun j _ => normSq3_nonneg_vec _)
      (Finset.mem_univ l))
  induction ls with
  | nil => simp [linkSpeed]
  | cons e ls ih =>
    simp only [linkSpeed, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    have h1 : 0 ≤ norm3 (sub3 (v e.1) (v e.2)) := Real.sqrt_nonneg _
    have h2 := norm3_sub3_le (v e.1) (v e.2)
    have h3 := h0 e.1
    have h4 := h0 e.2
    refine ⟨add_nonneg h1 ih.1, ?_⟩
    push_cast
    linarith [ih.2]

namespace ShapeMarkedAux

variable {L r : ℕ}

/-! ### The integrand of a shape -/

/-- The weight of the speeds of the roots is at most a power of `1 + √E`. -/
lemma rootWeight_le {d e : ℝ} (hd : 0 ≤ d) (y : Fin r → ℝ × ℝ) (hy : ∀ a, 0 ≤ (y a).1 ∧ (y a).1 ≤ e) (he : 0 ≤ e) :
    rootWeight d y ≤ ENNReal.ofReal ((1 + e) ^ ⌈(r : ℝ) * d⌉₊) := by
  have h1 : rootWeight d y ≤ ∏ _j : Fin r, ENNReal.ofReal ((1 + e) ^ d) := by
    unfold rootWeight
    refine Finset.prod_le_prod fun a _ => ENNReal.ofReal_le_ofReal ?_
    exact Real.rpow_le_rpow (by linarith [(hy a).1]) (by linarith [(hy a).2]) hd
  refine h1.trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), ← Real.rpow_natCast (1 + e) ⌈(r : ℝ) * d⌉₊]
  refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
  rw [mul_comm]
  exact Nat.le_ceil _

lemma measurable_energy {ι : Type*} [Fintype ι] : Measurable (energy : (ι → Vec3) → ℝ) := by
  unfold energy normSq3 dot3
  fun_prop

/-- The factor `(1 + √E)^j` of the records. -/
noncomputable def energyFactor {ι : Type*} [Fintype ι] (j : ℕ) (F : ι → Phase) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 + √(energy fun l => (F l).2)) ^ j)

lemma measurable_energyFactor {ι : Type*} [Fintype ι] (j : ℕ) :
    Measurable (energyFactor j : (ι → Phase) → ℝ≥0∞) := by
  have h : Measurable fun F : ι → Phase => energy fun l => (F l).2 :=
    measurable_energy.comp (measurable_pi_iff.2 fun l => by fun_prop)
  exact ENNReal.measurable_ofReal.comp ((measurable_const.add h.sqrt).pow_const j)

variable (G : Diagram L r)

open Classical in
/-- The sum of the marked histories over the retained contacts. -/
noncomputable def markedSum (K : ℕ) (ε τ u w : ℝ) (F : G.Line → Phase) : ℝ≥0∞ :=
  ∑' c : G.Contacts, if (G.withContacts c).IsRetained K then markedHist G ε τ u w c F else 0

lemma measurable_markedSum (K : ℕ) (ε τ u w : ℝ) : Measurable (markedSum G K ε τ u w) := by
  classical
  unfold markedSum
  refine Measurable.tsum fun c => ?_
  split_ifs
  · exact measurable_markedHist G ε τ u w c
  · exact measurable_const

lemma measurable_linkWeight (ε R : ℝ) (D : ℕ) : Measurable (G.linkWeight ε R D) := by
  unfold Diagram.linkWeight
  induction G.links with
  | nil => simp only [List.map_nil, List.prod_nil]; exact measurable_const
  | cons e ls ih =>
    simp only [List.map_cons, List.prod_cons]
    refine Measurable.mul (Measurable.add (Measurable.ite ?_ measurable_const measurable_const) measurable_const) ih
    refine measurableSet_le (Measurable.sqrt ?_) measurable_const
    unfold normSq3 dot3 sub3
    fun_prop

lemma measurable_startFlights (τ : ℝ) : Measurable (G.startFlights τ) := by
  refine measurable_pi_iff.2 fun l => ?_
  unfold Diagram.startFlights flightThrough
  fun_prop

lemma measurable_offsets (τ : ℝ) : Measurable (G.offsets τ) := by
  refine measurable_pi_iff.2 fun l => ?_
  unfold Diagram.offsets
  fun_prop

/-! ### The integral over the positions -/

/-- The bound for fixed velocities, without the powers of the energy. -/
noncomputable def positionConst (K s : ℕ) (ε τ R' h : ℝ) : ℝ :=
  (((∑ i, G.lineCount i : ℕ) : ℝ) + K * L) * ((72 * R' ^ 3) ^ K * (1 + 2 * τ * K) * (1 / τ + 1)) * h *
    ε ^ (2 * G.links.length) * ((256 * ε ^ 2) ^ s * mergerSum G.lineCount K s (2 * τ))

lemma positionConst_nonneg (K s : ℕ) {ε τ R' h : ℝ} (hτ : 0 < τ) (hR : 1 ≤ R') (hε : 0 < ε) (hh : 0 ≤ h) :
    0 ≤ positionConst G K s ε τ R' h := by
  have h1 := mergerSum_nonneg G.lineCount K s (ℓ := 2 * τ) (by positivity)
  have h2 : 0 < R' := by linarith
  unfold positionConst
  positivity

/-- **The integral over the positions.** Both parts of the links together, for fixed velocities. -/
theorem positions_le {ε τ R' δ η u w : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hτ : 0 < τ) (hR : 1 ≤ R') (huw : u ≤ w)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hδ : δ ≤ η * ε ^ 3) {K : ℕ} (hK : G.links.length ≤ K) (j : ℕ) (l₀ : G.Line)
    (hforest : IsLinkForest l₀ G.links id) (α : G.Line → Fin 3 → ℤ) (v y X₀ : G.Line → Vec3) {s : ℕ}
    (hs : s + G.links.length + 1 = Fintype.card G.Line) :
    compIntegral l₀ id (fun F => linkProd (cellLinks (R' * ε) δ α G.links) F *
        (energyFactor j F * markedSum G K ε τ u w F)) (place v y 0) X₀ ≤
      ENNReal.ofReal (positionConst G K s ε τ R' (w - u + η)) *
        ENNReal.ofReal (√(energy v) ^ s * (1 + √(energy v)) ^ (j + 1)) := by
  have hρ : 0 < R' * ε := by positivity
  set e := √(energy v) with he
  have he0 : 0 ≤ e := Real.sqrt_nonneg _
  set Φ₁ : (G.Line → Phase) → ℝ≥0∞ := fun F => linkProd (physLinks (R' * ε) G.links) F * markedSum G K ε τ u w F with hΦ₁
  set Φ₂ : (G.Line → Phase) → ℝ≥0∞ := fun F =>
    linkProd (cellLinks (R' * ε) (ε ^ 3) α G.links) F * markedSum G K ε τ u w F with hΦ₂
  have hm := measurable_markedSum G K ε τ u w
  have hΦ₁m : Measurable Φ₁ := (measurable_physLinks (R' * ε) G.links).mul hm
  have hΦ₂m : Measurable Φ₂ := (measurable_linkProd fun e he =>
    (lintegral_cellLinks_le hρ.le (by positivity) α G.links e he).1).mul hm
  have hΦm : Measurable fun F => Φ₁ F + ENNReal.ofReal η * Φ₂ F := hΦ₁m.add (hΦ₂m.const_mul _)
  -- the energy is constant, and the links are split
  have hpt : ∀ X : G.Line → Vec3, linkProd (cellLinks (R' * ε) δ α G.links) (translateBy id X (place v y 0)) *
      (energyFactor j (translateBy id X (place v y 0)) * markedSum G K ε τ u w (translateBy id X (place v y 0))) ≤
        ENNReal.ofReal ((1 + e) ^ j) * (Φ₁ (translateBy id X (place v y 0)) +
          ENNReal.ofReal η * Φ₂ (translateBy id X (place v y 0))) := by
    intro X
    have h1 : energyFactor j (translateBy id X (place v y 0)) = ENNReal.ofReal ((1 + e) ^ j) := rfl
    rw [h1, mul_left_comm]
    refine mul_le_mul_right ?_ _
    refine (mul_le_mul_left (linkProd_cellLinks_le hη hη1 hδ α G.links _) _).trans_eq ?_
    simp only [hΦ₁, hΦ₂]
    ring
  refine (compIntegral_mono l₀ id _ (Φ' := fun F => ENNReal.ofReal ((1 + e) ^ j) * (Φ₁ F + ENNReal.ofReal η * Φ₂ F))
    hpt X₀).trans ?_
  rw [compIntegral_const_mul l₀ id _ hΦm, compIntegral_add l₀ id hΦ₁m, compIntegral_const_mul l₀ id _ hΦ₂m]
  have h1 := physical_le G (u := u) (w := w) hε hτ hρ huw K l₀ hforest v y X₀ hs
    (lintegral_gridLinks_le hρ G.links v)
  have h2 := erased_le G (u := u) (w := w) hε hτ hρ.le (by positivity : (0 : ℝ) ≤ ε ^ 3) K l₀ hforest α v y X₀ hs
  refine (mul_le_mul_right (add_le_add h1 (mul_le_mul_right h2 _)) _).trans ?_
  -- the real inequality
  obtain ⟨hS0, hS1⟩ := linkSpeed_le G.links v
  have hMS := mergerSum_nonneg G.lineCount K s (ℓ := 2 * τ) (by positivity)
  have hh : 0 ≤ w - u := by linarith
  have hX : 0 ≤ (256 * ε ^ 2 * e) ^ s * mergerSum G.lineCount K s (2 * τ) := by positivity
  have hparts := parts_le (N := ((∑ i, G.lineCount i + K * L : ℕ) : ℝ)) hε hε1 hR hτ hS0 he0 hS1 hK
    (Nat.cast_nonneg _) hh hη hX
  rw [← ENNReal.ofReal_natCast (∑ i, G.lineCount i + K * L), ← ENNReal.ofReal_natCast (⌊_⌋₊ + 1),
    ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (positionConst_nonneg G K s hτ hR hε (by linarith))]
  refine ENNReal.ofReal_le_ofReal ?_
  push_cast at hparts ⊢
  refine (mul_le_mul_of_nonneg_left hparts (by positivity)).trans_eq ?_
  rw [positionConst, mul_pow (256 * ε ^ 2) e s]
  push_cast
  ring

/-! ### The integral over the velocities -/

/-- The integral over the velocities for one shape. -/
lemma velocities_le {ι : Type} [Fintype ι] {b c₁ C₁ Q : ℝ} (hQ : 0 ≤ Q) {j s : ℕ}
    (h : ∫⁻ v : ι → Vec3, ENNReal.ofReal (Real.exp (-(b * energy v)) * (√(energy v) ^ s * (1 + √(energy v)) ^ j)) ≤
      ENNReal.ofReal (C₁ * c₁ ^ (Fintype.card ι + s) * ((1 + s : ℝ) ^ j * (1 + s : ℝ) ^ ((s : ℝ) / 2)))) :
    ∫⁻ v : ι → Vec3, ENNReal.ofReal (Real.exp (-(b * energy v))) *
        (ENNReal.ofReal Q * ENNReal.ofReal (√(energy v) ^ s * (1 + √(energy v)) ^ j)) ≤
      ENNReal.ofReal (Q * (C₁ * c₁ ^ (Fintype.card ι + s) * ((1 + s : ℝ) ^ j * (1 + s : ℝ) ^ ((s : ℝ) / 2)))) := by
  have h1 : ∀ v : ι → Vec3, ENNReal.ofReal (Real.exp (-(b * energy v))) *
      (ENNReal.ofReal Q * ENNReal.ofReal (√(energy v) ^ s * (1 + √(energy v)) ^ j)) = ENNReal.ofReal Q *
        ENNReal.ofReal (Real.exp (-(b * energy v)) * (√(energy v) ^ s * (1 + √(energy v)) ^ j)) := fun v => by
    rw [ENNReal.ofReal_mul (Real.exp_nonneg _)]; ring
  simp only [h1]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hQ]
  gcongr

/-! ### One shape -/

/-- The records on a realized state are bounded by the marked histories. -/
lemma records_le {ε τ u w d : ℝ} (hε : 0 < ε) (hτ : 0 < τ) (hd : 0 ≤ d) (a : Fin r) (c : G.Contacts)
    (z : G.Line → Phase) (hz : ∃ ts, (G.withContacts c).Realizes ε τ z ts) :
    ENNReal.ofReal ((G.withContacts c).marks ε τ u w z a).2 * rootWeight d ((G.withContacts c).marks ε τ u w z) ≤
      ENNReal.ofReal ((1 + √(energy fun l => (z l).2)) ^ ⌈(r : ℝ) * d⌉₊) *
        markedHist G ε τ u w c (G.startFlights τ z) := by
  rw [mul_comm]
  exact mul_le_mul' (rootWeight_le hd _ (fun a => (G.withContacts c).marks_fst_le hε z a) (Real.sqrt_nonneg _))
    ((G.withContacts c).marks_snd_le hτ z a hz)

/-- The integral over the starting states of one shape. -/
theorem states_le {b B ε τ R η u w : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hτ : 0 < τ) (huw : u ≤ w) (hη : 0 ≤ η)
    (hη1 : η ≤ 1) {D K : ℕ} (hδ : ε ^ D ≤ η * ε ^ 3) (hK : G.links.length ≤ K) (j : ℕ) (l₀ : G.Line)
    (hforest : IsLinkForest l₀ G.links id) (hbirth : ∀ e ∈ G.links, (G.birth e.1 : ℕ) = 0 ∧ (G.birth e.2 : ℕ) = 0)
    {g : Fin L → Phase → ℝ≥0∞} (hg : IsBirthFamily b B g) {s : ℕ}
    (hs : s + G.links.length + 1 = Fintype.card G.Line) :
    ∫⁻ z, (∏ l, g (G.birth l) (z l)) * (G.linkWeight ε R D z *
        (energyFactor j z * markedSum G K ε τ u w (G.startFlights τ z))) ≤
      ENNReal.ofReal (8 * B ^ Fintype.card G.Line) * ∫⁻ v : G.Line → Vec3, ENNReal.ofReal (Real.exp (-(b * energy v))) *
        (ENNReal.ofReal (positionConst G K s ε τ (max R 1) (w - u + η)) *
          ENNReal.ofReal (√(energy v) ^ s * (1 + √(energy v)) ^ (j + 1))) := by
  have hR : 1 ≤ max R 1 := le_max_right _ _
  have hρ : 0 < max R 1 * ε := by positivity
  refine lintegral_density_le l₀ (g := fun l => g (G.birth l)) (o := G.offsets τ)
    (Ψ := fun z => G.linkWeight ε R D z * (energyFactor j z * markedSum G K ε τ u w (G.startFlights τ z)))
    (Θ := fun α F => linkProd (cellLinks (max R 1 * ε) (ε ^ D) α G.links) F *
      (energyFactor j F * markedSum G K ε τ u w F))
    (fun l => (hg _).1) (fun l => (hg _).2) (measurable_offsets G τ) ?_ ?_ ?_ ?_
  · exact (measurable_linkWeight G ε R D).mul ((measurable_energyFactor j).mul
      ((measurable_markedSum G K ε τ u w).comp (measurable_startFlights G τ)))
  · intro α
    exact (measurable_linkProd fun e he => (lintegral_cellLinks_le hρ.le (by positivity) α G.links e he).1).mul
      ((measurable_energyFactor j).mul (measurable_markedSum G K ε τ u w))
  · intro α z hz
    rw [← G.startFlights_eq τ z]
    have h1 : energyFactor j (G.startFlights τ z) = energyFactor j z := rfl
    rw [h1]
    exact mul_le_mul_left (linkWeight_le_cellLinks hε D G hbirth α z hz) _
  · intro α v X₀
    exact positions_le G hε hε1 hτ hR huw hη hη1 hδ hK j l₀ hforest α v (G.offsets τ v) X₀ hs

end ShapeMarkedAux

open ShapeMarkedAux

open Classical in
/-- **One shape with a marked contact.** The base `c` depends on `b` and `B` only. -/
theorem shape_marked {b B : ℝ} (hb : 0 < b) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ (L r K D : ℕ) (τ d A R : ℝ), 0 < τ → ∀ hr : 1 ≤ r, 0 ≤ d → 0 < A → A + 3 ≤ D →
      ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ g : Fin L → Phase → ℝ≥0∞, IsBirthFamily b B g →
        ∀ G : Diagram L r, (∃ c, (G.withContacts c).IsRetained K) →
          ∀ s : ℕ, s + G.links.length + 1 = Fintype.card G.Line → ∀ u w : ℝ, u ≤ w →
            ∑' c' : G.Contacts, (if (G.withContacts c').IsRetained K then (G.withContacts c').integral ε τ R D g
                (fun z => ENNReal.ofReal ((G.withContacts c').marks ε τ u w z ⟨0, hr⟩).2 *
                  rootWeight d ((G.withContacts c').marks ε τ u w z)) else 0) ≤
              ENNReal.ofReal (C * ((activity ε ^ (r - 1))⁻¹ * (w - u + ε ^ A)) *
                (1 + ∑ i, (G.lineCount i : ℝ)) ^ k * shapeNumber c G.lineCount K s (2 * τ)) := by
  obtain ⟨c₁, hc₁, hvel⟩ := lintegral_energy_le hb
  have hB1 : 1 ≤ max B 1 := le_max_right _ _
  have hc₁2 : 1 ≤ c₁ ^ 2 := one_le_pow₀ hc₁
  refine ⟨max B 1 * 256 * c₁ ^ 2, by nlinarith [mul_nonneg (sub_nonneg.2 hB1) (sub_nonneg.2 hc₁2)], ?_⟩
  intro L r K D τ d A R hτ hr hd hA hD
  set j := ⌈(r : ℝ) * d⌉₊ with hj
  obtain ⟨C₁, hC₁, hvel⟩ := hvel (j + 1)
  set C₀ := (72 * max R 1 ^ 3) ^ K * (1 + 2 * τ * K) * (1 / τ + 1) with hC₀
  have hC₀0 : 0 ≤ C₀ := by positivity
  refine ⟨8 * (1 + K * L) * C₀ * C₁, j + 2, by positivity, ?_⟩
  rintro ε ⟨hε, hε1⟩ g hg G ⟨c₀, hc₀⟩ s hs u w huw
  -- the numbers of the shape
  have hL : 1 ≤ L := Nat.one_le_iff_ne_zero.2 fun h0 => by
    have h := (G.birth (.inl ⟨0, hr⟩)).2
    omega
  obtain ⟨_, _, hm, hmn, _⟩ := hc₀.sizes hL hr
  rw [Diagram.size_withContacts] at hmn
  have hm' : Fintype.card G.Line = r + ∑ i, G.fresh i := hm
  have hmn' : Fintype.card G.Line ≤ ∑ i, G.lineCount i := hmn
  have hB : 0 ≤ B := by
    obtain ⟨S, hS0, hS, _⟩ := (hg ⟨0, hL⟩).2
    exact hS.nonneg hS0
  -- the power of `ε` of an erased link
  have hη : 0 ≤ ε ^ A := Real.rpow_nonneg hε.le _
  have hη1 : ε ^ A ≤ 1 := Real.rpow_le_one hε.le hε1 hA.le
  have hδ : ε ^ D ≤ ε ^ A * ε ^ 3 := by
    rw [← Real.rpow_natCast ε D, ← Real.rpow_natCast ε 3, ← Real.rpow_add hε]
    exact Real.rpow_le_rpow_of_exponent_ge hε hε1 (by push_cast; exact hD)
  have hh : 0 ≤ w - u + ε ^ A := by linarith
  -- the sum over the contacts under the integral, then the positions, then the velocities
  refine (tsum_integral_le hτ G (fun i => (hg i).1)
    (fun y => ENNReal.ofReal (y ⟨0, hr⟩).2 * rootWeight d y) (fun c => measurable_markedHist G ε τ u w c)
    fun c z hz => records_le G hε hτ hd ⟨0, hr⟩ c z hz).trans ?_
  have hst := states_le G (R := R) hε hε1 hτ huw hη hη1 hδ hc₀.links_le j (.inl ⟨0, hr⟩)
    (hc₀.isLinkForest (.inl ⟨0, hr⟩)) hc₀.links_birth hg hs
  have hQ := positionConst_nonneg G K s hτ (le_max_right R 1) hε hh
  refine (mul_le_mul_right (hst.trans (mul_le_mul_right (velocities_le hQ (hvel G.Line s)) _)) _).trans ?_
  have hact : 0 ≤ activity ε := by unfold activity; positivity
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := constants_le (E₀ := (1 + s : ℝ) ^ ((s : ℝ) / 2)) (j := j) hε hr hm' hs hmn' hB (le_max_left B 1) hB1 hc₁ hC₁
    hC₀0 hh (by positivity : (0 : ℝ) ≤ K * L) (mergerSum_nonneg G.lineCount K s (ℓ := 2 * τ) (by positivity))
    (by positivity)
  rw [positionConst, shapeNumber]
  push_cast at h ⊢
  exact h

end HardSphereFluctuations.Proofs.Kinetic
