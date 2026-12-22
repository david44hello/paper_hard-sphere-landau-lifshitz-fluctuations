-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Cumulants.Partition
public import HardSphereFluctuations.Proofs.Kinetic.Cumulants.Moments

@[expose] public section

/-!
# Moments of four sums over particles in terms of the factorial cumulants

`a`, `b`, `c`, `d` are bounded functions of the records. The mixed moments of their sums over the particles are
polynomials in the integrals against `c_1, ..., c_4`. In the central moment all terms with an isolated `c_1` cancel.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.CumulantsAux

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

/-! ### Integrable functions with a known integral -/

section HasInt

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ} {m n : ℝ}

/-- `X` is integrable with integral `m`. -/
def HasInt (P : Measure Ω) (X : Ω → ℝ) (m : ℝ) : Prop := Integrable X P ∧ ∫ ω, X ω ∂P = m

theorem HasInt.add (hX : HasInt P X m) (hY : HasInt P Y n) : HasInt P (fun ω => X ω + Y ω) (m + n) :=
  ⟨hX.1.add hY.1, by rw [integral_add hX.1 hY.1, hX.2, hY.2]⟩

theorem HasInt.sub (hX : HasInt P X m) (hY : HasInt P Y n) : HasInt P (fun ω => X ω - Y ω) (m - n) :=
  ⟨hX.1.sub hY.1, by rw [integral_sub hX.1 hY.1, hX.2, hY.2]⟩

theorem HasInt.smul (hX : HasInt P X m) (t : ℝ) : HasInt P (fun ω => t * X ω) (t * m) :=
  ⟨hX.1.const_mul t, by rw [integral_const_mul, hX.2]⟩

theorem hasInt_const [IsProbabilityMeasure P] (t : ℝ) : HasInt P (fun _ => t) t :=
  ⟨integrable_const t, by simp⟩

theorem HasInt.congr (hX : HasInt P X m) (h : ∀ ω, X ω = Y ω) (hm : m = n) : HasInt P Y n := by
  obtain rfl : X = Y := funext h
  rwa [← hm]

theorem HasInt.sum {ι : Type*} (s : Finset ι) {Z : ι → Ω → ℝ} {w : ι → ℝ} (h : ∀ i ∈ s, HasInt P (Z i) (w i)) :
    HasInt P (fun ω => ∑ i ∈ s, Z i ω) (∑ i ∈ s, w i) :=
  ⟨integrable_finsetSum s fun i hi => (h i hi).1, by
    rw [integral_finsetSum s fun i hi => (h i hi).1]
    exact Finset.sum_congr rfl fun i hi => (h i hi).2⟩

end HasInt

/-! ### Moments -/

variable {ε : ℝ} {f₀ : Vec3 → Vec3 → ℝ} {R : Type*} [MeasurableSpace R] {ρ : RecordRule R}
  [∀ n, IsFiniteMeasure (factorialMeasure ε f₀ ρ n)] {a b c d : R → ℝ}

theorem hasInt_tupleSum (hε : 0 < ε)
    (hρ : ∀ (N : ℕ) (i : Fin N), AEMeasurable (fun z => ρ N z i) (ensemblePart ε f₀ N)) {k : ℕ}
    {u : Fin k → R → ℝ} (hu : ∀ i, IsBM (u i)) :
    HasInt (grandCanonicalLaw ε f₀) (fun ω => tupleSum (ρ ω.1 ω.2) u)
      (activity ε ^ k * prodInt (factorialMeasure ε f₀ ρ k) u) :=
  ⟨integrable_embSum hε hρ (measurable_prod hu).stronglyMeasurable (integrable_prod hu _),
    integral_embSum hε hρ (measurable_prod hu).stronglyMeasurable (integrable_prod hu _)⟩

theorem isBM_one (ha : IsBM a) : ∀ i, IsBM ((![a] : Fin 1 → R → ℝ) i) := by
  intro i; fin_cases i; exact ha

theorem isBM_two (ha : IsBM a) (hb : IsBM b) : ∀ i, IsBM ((![a, b] : Fin 2 → R → ℝ) i) := by
  intro i; fin_cases i <;> assumption

theorem isBM_three (ha : IsBM a) (hb : IsBM b) (hc : IsBM c) :
    ∀ i, IsBM ((![a, b, c] : Fin 3 → R → ℝ) i) := by
  intro i; fin_cases i <;> assumption

theorem isBM_four (ha : IsBM a) (hb : IsBM b) (hc : IsBM c) (hd : IsBM d) :
    ∀ i, IsBM ((![a, b, c, d] : Fin 4 → R → ℝ) i) := by
  intro i; fin_cases i <;> assumption

/-- The first cumulant of a sum over particles. -/
noncomputable def kap1 (F : ∀ n : ℕ, Measure (Fin n → R)) (μ : ℝ) (a : R → ℝ) : ℝ := μ * cumInt F ![a]

/-- The second cumulant of two sums over particles. -/
noncomputable def kap2 (F : ∀ n : ℕ, Measure (Fin n → R)) (μ : ℝ) (a b : R → ℝ) : ℝ :=
  μ ^ 2 * cumInt F ![a, b] + μ * cumInt F ![a * b]

/-- The third cumulant of three sums over particles. -/
noncomputable def kap3 (F : ∀ n : ℕ, Measure (Fin n → R)) (μ : ℝ) (a b c : R → ℝ) : ℝ :=
  μ ^ 3 * cumInt F ![a, b, c] +
    μ ^ 2 * (cumInt F ![a * b, c] + cumInt F ![b, a * c] + cumInt F ![a, b * c]) +
    μ * cumInt F ![a * (b * c)]

/-- The fourth cumulant of four sums over particles. -/
noncomputable def kap4 (F : ∀ n : ℕ, Measure (Fin n → R)) (μ : ℝ) (a b c d : R → ℝ) : ℝ :=
  μ ^ 4 * cumInt F ![a, b, c, d] +
    μ ^ 3 * (cumInt F ![a * b, c, d] + cumInt F ![b, a * c, d] + cumInt F ![b, c, a * d] +
      cumInt F ![a, b * c, d] + cumInt F ![a, c, b * d] + cumInt F ![a, b, c * d]) +
    μ ^ 2 * (cumInt F ![a * (b * c), d] + cumInt F ![b * c, a * d] + cumInt F ![a * c, b * d] +
      cumInt F ![c, a * (b * d)] + cumInt F ![a * b, c * d] + cumInt F ![b, a * (c * d)] +
      cumInt F ![a, b * (c * d)]) +
    μ * cumInt F ![a * (b * (c * d))]

section Moments

theorem moment_one (hε : 0 < ε)
    (hρ : ∀ (N : ℕ) (i : Fin N), AEMeasurable (fun z => ρ N z i) (ensemblePart ε f₀ N)) (ha : IsBM a) :
    HasInt (grandCanonicalLaw ε f₀) (markSum ρ a) (activity ε * prodInt (factorialMeasure ε f₀ ρ 1) ![a]) :=
  (hasInt_tupleSum hε hρ (isBM_one ha)).congr (fun ω => (sum_eq_tupleSum (ρ ω.1 ω.2) a).symm) (by rw [pow_one])

theorem moment_two (hε : 0 < ε)
    (hρ : ∀ (N : ℕ) (i : Fin N), AEMeasurable (fun z => ρ N z i) (ensemblePart ε f₀ N)) (ha : IsBM a)
    (hb : IsBM b) :
    HasInt (grandCanonicalLaw ε f₀) (fun ω => markSum ρ a ω * markSum ρ b ω)
      (activity ε ^ 2 * prodInt (factorialMeasure ε f₀ ρ 2) ![a, b] +
        activity ε ^ 1 * prodInt (factorialMeasure ε f₀ ρ 1) ![a * b]) :=
  ((hasInt_tupleSum hε hρ (isBM_two ha hb)).add (hasInt_tupleSum hε hρ (isBM_one (ha.mul hb)))).congr
    (fun ω => (sums_mul_two (ρ ω.1 ω.2) a b).symm) rfl

theorem moment_three (hε : 0 < ε)
    (hρ : ∀ (N : ℕ) (i : Fin N), AEMeasurable (fun z => ρ N z i) (ensemblePart ε f₀ N)) (ha : IsBM a)
    (hb : IsBM b) (hc : IsBM c) :
    HasInt (grandCanonicalLaw ε f₀) (fun ω => markSum ρ a ω * (markSum ρ b ω * markSum ρ c ω))
      (activity ε ^ 3 * prodInt (factorialMeasure ε f₀ ρ 3) ![a, b, c] +
        (activity ε ^ 2 * prodInt (factorialMeasure ε f₀ ρ 2) ![a * b, c] +
          activity ε ^ 2 * prodInt (factorialMeasure ε f₀ ρ 2) ![b, a * c] +
          activity ε ^ 2 * prodInt (factorialMeasure ε f₀ ρ 2) ![a, b * c]) +
        activity ε ^ 1 * prodInt (factorialMeasure ε f₀ ρ 1) ![a * (b * c)]) :=
  (((hasInt_tupleSum hε hρ (isBM_three ha hb hc)).add
    (((hasInt_tupleSum hε hρ (isBM_two (ha.mul hb) hc)).add (hasInt_tupleSum hε hρ (isBM_two hb (ha.mul hc)))).add
      (hasInt_tupleSum hε hρ (isBM_two ha (hb.mul hc))))).add
    (hasInt_tupleSum hε hρ (isBM_one (ha.mul (hb.mul hc))))).congr
    (fun ω => (sums_mul_three (ρ ω.1 ω.2) a b c).symm) rfl

theorem moment_four (hε : 0 < ε)
    (hρ : ∀ (N : ℕ) (i : Fin N), AEMeasurable (fun z => ρ N z i) (ensemblePart ε f₀ N)) (ha : IsBM a)
    (hb : IsBM b) (hc : IsBM c) (hd : IsBM d) :
    HasInt (grandCanonicalLaw ε f₀)
      (fun ω => markSum ρ a ω * (markSum ρ b ω * (markSum ρ c ω * markSum ρ d ω)))
      (activity ε ^ 4 * prodInt (factorialMeasure ε f₀ ρ 4) ![a, b, c, d] +
        (activity ε ^ 3 * prodInt (factorialMeasure ε f₀ ρ 3) ![a * b, c, d] +
          activity ε ^ 3 * prodInt (factorialMeasure ε f₀ ρ 3) ![b, a * c, d] +
          activity ε ^ 3 * prodInt (factorialMeasure ε f₀ ρ 3) ![b, c, a * d] +
          activity ε ^ 3 * prodInt (factorialMeasure ε f₀ ρ 3) ![a, b * c, d] +
          activity ε ^ 3 * prodInt (factorialMeasure ε f₀ ρ 3) ![a, c, b * d] +
          activity ε ^ 3 * prodInt (factorialMeasure ε f₀ ρ 3) ![a, b, c * d]) +
        (activity ε ^ 2 * prodInt (factorialMeasure ε f₀ ρ 2) ![a * (b * c), d] +
          activity ε ^ 2 * prodInt (factorialMeasure ε f₀ ρ 2) ![b * c, a * d] +
          activity ε ^ 2 * prodInt (factorialMeasure ε f₀ ρ 2) ![a * c, b * d] +
          activity ε ^ 2 * prodInt (factorialMeasure ε f₀ ρ 2) ![c, a * (b * d)] +
          activity ε ^ 2 * prodInt (factorialMeasure ε f₀ ρ 2) ![a * b, c * d] +
          activity ε ^ 2 * prodInt (factorialMeasure ε f₀ ρ 2) ![b, a * (c * d)] +
          activity ε ^ 2 * prodInt (factorialMeasure ε f₀ ρ 2) ![a, b * (c * d)]) +
        activity ε ^ 1 * prodInt (factorialMeasure ε f₀ ρ 1) ![a * (b * (c * d))]) := by
  have h3 := (((((hasInt_tupleSum hε hρ (isBM_three (ha.mul hb) hc hd)).add
    (hasInt_tupleSum hε hρ (isBM_three hb (ha.mul hc) hd))).add
    (hasInt_tupleSum hε hρ (isBM_three hb hc (ha.mul hd)))).add
    (hasInt_tupleSum hε hρ (isBM_three ha (hb.mul hc) hd))).add
    (hasInt_tupleSum hε hρ (isBM_three ha hc (hb.mul hd)))).add
    (hasInt_tupleSum hε hρ (isBM_three ha hb (hc.mul hd)))
  have h2 := ((((((hasInt_tupleSum hε hρ (isBM_two (ha.mul (hb.mul hc)) hd)).add
    (hasInt_tupleSum hε hρ (isBM_two (hb.mul hc) (ha.mul hd)))).add
    (hasInt_tupleSum hε hρ (isBM_two (ha.mul hc) (hb.mul hd)))).add
    (hasInt_tupleSum hε hρ (isBM_two hc (ha.mul (hb.mul hd))))).add
    (hasInt_tupleSum hε hρ (isBM_two (ha.mul hb) (hc.mul hd)))).add
    (hasInt_tupleSum hε hρ (isBM_two hb (ha.mul (hc.mul hd))))).add
    (hasInt_tupleSum hε hρ (isBM_two ha (hb.mul (hc.mul hd))))
  exact ((((hasInt_tupleSum hε hρ (isBM_four ha hb hc hd)).add h3).add h2).add
    (hasInt_tupleSum hε hρ (isBM_one (ha.mul (hb.mul (hc.mul hd)))))).congr
    (fun ω => (sums_mul_four (ρ ω.1 ω.2) a b c d).symm) rfl

/-- The moment of four sums in terms of the cumulants. -/
theorem moment_four_eq (hε : 0 < ε)
    (hρ : ∀ (N : ℕ) (i : Fin N), AEMeasurable (fun z => ρ N z i) (ensemblePart ε f₀ N)) (ha : IsBM a)
    (hb : IsBM b) (hc : IsBM c) (hd : IsBM d) :
    HasInt (grandCanonicalLaw ε f₀)
      (fun ω => markSum ρ a ω * (markSum ρ b ω * (markSum ρ c ω * markSum ρ d ω)))
      (kap4 (factorialMeasure ε f₀ ρ) (activity ε) a b c d +
        (kap1 (factorialMeasure ε f₀ ρ) (activity ε) a * kap3 (factorialMeasure ε f₀ ρ) (activity ε) b c d +
          kap1 (factorialMeasure ε f₀ ρ) (activity ε) b * kap3 (factorialMeasure ε f₀ ρ) (activity ε) a c d +
          kap1 (factorialMeasure ε f₀ ρ) (activity ε) c * kap3 (factorialMeasure ε f₀ ρ) (activity ε) a b d +
          kap1 (factorialMeasure ε f₀ ρ) (activity ε) d * kap3 (factorialMeasure ε f₀ ρ) (activity ε) a b c) +
        (kap2 (factorialMeasure ε f₀ ρ) (activity ε) a b * kap2 (factorialMeasure ε f₀ ρ) (activity ε) c d +
          kap2 (factorialMeasure ε f₀ ρ) (activity ε) a c * kap2 (factorialMeasure ε f₀ ρ) (activity ε) b d +
          kap2 (factorialMeasure ε f₀ ρ) (activity ε) a d * kap2 (factorialMeasure ε f₀ ρ) (activity ε) b c) +
        (kap1 (factorialMeasure ε f₀ ρ) (activity ε) a * kap1 (factorialMeasure ε f₀ ρ) (activity ε) b *
            kap2 (factorialMeasure ε f₀ ρ) (activity ε) c d +
          kap1 (factorialMeasure ε f₀ ρ) (activity ε) a * kap1 (factorialMeasure ε f₀ ρ) (activity ε) c *
            kap2 (factorialMeasure ε f₀ ρ) (activity ε) b d +
          kap1 (factorialMeasure ε f₀ ρ) (activity ε) a * kap1 (factorialMeasure ε f₀ ρ) (activity ε) d *
            kap2 (factorialMeasure ε f₀ ρ) (activity ε) b c +
          kap1 (factorialMeasure ε f₀ ρ) (activity ε) b * kap1 (factorialMeasure ε f₀ ρ) (activity ε) c *
            kap2 (factorialMeasure ε f₀ ρ) (activity ε) a d +
          kap1 (factorialMeasure ε f₀ ρ) (activity ε) b * kap1 (factorialMeasure ε f₀ ρ) (activity ε) d *
            kap2 (factorialMeasure ε f₀ ρ) (activity ε) a c +
          kap1 (factorialMeasure ε f₀ ρ) (activity ε) c * kap1 (factorialMeasure ε f₀ ρ) (activity ε) d *
            kap2 (factorialMeasure ε f₀ ρ) (activity ε) a b) +
        kap1 (factorialMeasure ε f₀ ρ) (activity ε) a * kap1 (factorialMeasure ε f₀ ρ) (activity ε) b *
          kap1 (factorialMeasure ε f₀ ρ) (activity ε) c * kap1 (factorialMeasure ε f₀ ρ) (activity ε) d) := by
  refine (moment_four hε hρ ha hb hc hd).congr (fun _ => rfl) ?_
  have hab := ha.mul hb
  have hac := ha.mul hc
  have had := ha.mul hd
  have hbc := hb.mul hc
  have hbd := hb.mul hd
  have hcd := hc.mul hd
  simp only [kap1, kap2, kap3, kap4]
  rw [cumInt_four _ ha hb hc hd, cumInt_three _ hab hc hd, cumInt_three _ hb hac hd, cumInt_three _ hb hc had,
    cumInt_three _ ha hbc hd, cumInt_three _ ha hc hbd, cumInt_three _ ha hb hcd,
    cumInt_three _ hb hc hd, cumInt_three _ ha hc hd, cumInt_three _ ha hb hd, cumInt_three _ ha hb hc,
    cumInt_two _ (ha.mul hbc) hd, cumInt_two _ hbc had, cumInt_two _ hac hbd, cumInt_two _ hc (ha.mul hbd),
    cumInt_two _ hab hcd, cumInt_two _ hb (ha.mul hcd), cumInt_two _ ha (hb.mul hcd),
    cumInt_two _ hbc hd, cumInt_two _ hc hbd, cumInt_two _ hb hcd,
    cumInt_two _ hac hd, cumInt_two _ hc had, cumInt_two _ ha hcd,
    cumInt_two _ hab hd, cumInt_two _ hb had, cumInt_two _ ha hbd,
    cumInt_two _ hab hc, cumInt_two _ hb hac, cumInt_two _ ha hbc,
    cumInt_two _ ha hb, cumInt_two _ ha hc, cumInt_two _ ha hd, cumInt_two _ hb hc, cumInt_two _ hb hd,
    cumInt_two _ hc hd, cumInt_one _ (ha.mul (hb.mul hcd)), cumInt_one _ (hb.mul hcd), cumInt_one _ (ha.mul hcd),
    cumInt_one _ (ha.mul hbd), cumInt_one _ (ha.mul hbc), cumInt_one _ hab, cumInt_one _ hac, cumInt_one _ had,
    cumInt_one _ hbc, cumInt_one _ hbd, cumInt_one _ hcd, cumInt_one _ ha, cumInt_one _ hb, cumInt_one _ hc,
    cumInt_one _ hd]
  ring

theorem moment_one_eq (hε : 0 < ε)
    (hρ : ∀ (N : ℕ) (i : Fin N), AEMeasurable (fun z => ρ N z i) (ensemblePart ε f₀ N)) (ha : IsBM a) :
    HasInt (grandCanonicalLaw ε f₀) (markSum ρ a) (kap1 (factorialMeasure ε f₀ ρ) (activity ε) a) :=
  (moment_one hε hρ ha).congr (fun _ => rfl) (by rw [kap1, cumInt_one _ ha])

theorem moment_two_eq (hε : 0 < ε)
    (hρ : ∀ (N : ℕ) (i : Fin N), AEMeasurable (fun z => ρ N z i) (ensemblePart ε f₀ N)) (ha : IsBM a)
    (hb : IsBM b) :
    HasInt (grandCanonicalLaw ε f₀) (fun ω => markSum ρ a ω * markSum ρ b ω)
      (kap2 (factorialMeasure ε f₀ ρ) (activity ε) a b +
        kap1 (factorialMeasure ε f₀ ρ) (activity ε) a * kap1 (factorialMeasure ε f₀ ρ) (activity ε) b) := by
  refine (moment_two hε hρ ha hb).congr (fun _ => rfl) ?_
  simp only [kap1, kap2]
  rw [cumInt_two _ ha hb, cumInt_one _ (ha.mul hb), cumInt_one _ ha, cumInt_one _ hb]
  ring

theorem moment_three_eq (hε : 0 < ε)
    (hρ : ∀ (N : ℕ) (i : Fin N), AEMeasurable (fun z => ρ N z i) (ensemblePart ε f₀ N)) (ha : IsBM a)
    (hb : IsBM b) (hc : IsBM c) :
    HasInt (grandCanonicalLaw ε f₀) (fun ω => markSum ρ a ω * (markSum ρ b ω * markSum ρ c ω))
      (kap3 (factorialMeasure ε f₀ ρ) (activity ε) a b c +
        (kap1 (factorialMeasure ε f₀ ρ) (activity ε) a * kap2 (factorialMeasure ε f₀ ρ) (activity ε) b c +
          kap1 (factorialMeasure ε f₀ ρ) (activity ε) b * kap2 (factorialMeasure ε f₀ ρ) (activity ε) a c +
          kap1 (factorialMeasure ε f₀ ρ) (activity ε) c * kap2 (factorialMeasure ε f₀ ρ) (activity ε) a b) +
        kap1 (factorialMeasure ε f₀ ρ) (activity ε) a * kap1 (factorialMeasure ε f₀ ρ) (activity ε) b *
          kap1 (factorialMeasure ε f₀ ρ) (activity ε) c) := by
  refine (moment_three hε hρ ha hb hc).congr (fun _ => rfl) ?_
  have hab := ha.mul hb
  have hac := ha.mul hc
  have hbc := hb.mul hc
  simp only [kap1, kap2, kap3]
  rw [cumInt_three _ ha hb hc, cumInt_two _ hab hc, cumInt_two _ hb hac, cumInt_two _ ha hbc, cumInt_two _ ha hb,
    cumInt_two _ ha hc, cumInt_two _ hb hc, cumInt_one _ (ha.mul hbc), cumInt_one _ hab, cumInt_one _ hac,
    cumInt_one _ hbc, cumInt_one _ ha, cumInt_one _ hb, cumInt_one _ hc]
  ring

/-- The central moment of four sums. No term has an isolated first cumulant. -/
theorem central_four_eq [IsProbabilityMeasure (grandCanonicalLaw ε f₀)] (hε : 0 < ε)
    (hρ : ∀ (N : ℕ) (i : Fin N), AEMeasurable (fun z => ρ N z i) (ensemblePart ε f₀ N)) (ha : IsBM a)
    (hb : IsBM b) (hc : IsBM c) (hd : IsBM d) :
    HasInt (grandCanonicalLaw ε f₀)
      (fun ω => (markSum ρ a ω - kap1 (factorialMeasure ε f₀ ρ) (activity ε) a) *
        ((markSum ρ b ω - kap1 (factorialMeasure ε f₀ ρ) (activity ε) b) *
          ((markSum ρ c ω - kap1 (factorialMeasure ε f₀ ρ) (activity ε) c) *
            (markSum ρ d ω - kap1 (factorialMeasure ε f₀ ρ) (activity ε) d))))
      (kap4 (factorialMeasure ε f₀ ρ) (activity ε) a b c d +
        (kap2 (factorialMeasure ε f₀ ρ) (activity ε) a b * kap2 (factorialMeasure ε f₀ ρ) (activity ε) c d +
          kap2 (factorialMeasure ε f₀ ρ) (activity ε) a c * kap2 (factorialMeasure ε f₀ ρ) (activity ε) b d +
          kap2 (factorialMeasure ε f₀ ρ) (activity ε) a d * kap2 (factorialMeasure ε f₀ ρ) (activity ε) b c)) := by
  have m4 := moment_four_eq hε hρ ha hb hc hd
  have m3a := moment_three_eq hε hρ hb hc hd
  have m3b := moment_three_eq hε hρ ha hc hd
  have m3c := moment_three_eq hε hρ ha hb hd
  have m3d := moment_three_eq hε hρ ha hb hc
  have m2ab := moment_two_eq hε hρ ha hb
  have m2ac := moment_two_eq hε hρ ha hc
  have m2ad := moment_two_eq hε hρ ha hd
  have m2bc := moment_two_eq hε hρ hb hc
  have m2bd := moment_two_eq hε hρ hb hd
  have m2cd := moment_two_eq hε hρ hc hd
  have m1a := moment_one_eq hε hρ ha
  have m1b := moment_one_eq hε hρ hb
  have m1c := moment_one_eq hε hρ hc
  have m1d := moment_one_eq hε hρ hd
  generalize kap1 (factorialMeasure ε f₀ ρ) (activity ε) a = xa at *
  generalize kap1 (factorialMeasure ε f₀ ρ) (activity ε) b = xb at *
  generalize kap1 (factorialMeasure ε f₀ ρ) (activity ε) c = xc at *
  generalize kap1 (factorialMeasure ε f₀ ρ) (activity ε) d = xd at *
  refine ((((m4.sub (((m3a.smul xa).add (m3b.smul xb)).add ((m3c.smul xc).add (m3d.smul xd)))).add
    ((((m2cd.smul (xa * xb)).add (m2bd.smul (xa * xc))).add ((m2bc.smul (xa * xd)).add (m2ad.smul (xb * xc)))).add
      ((m2ac.smul (xb * xd)).add (m2ab.smul (xc * xd))))).sub
    (((m1d.smul (xa * xb * xc)).add (m1c.smul (xa * xb * xd))).add
      ((m1b.smul (xa * xc * xd)).add (m1a.smul (xb * xc * xd))))).add (hasInt_const (xa * xb * xc * xd))).congr ?_ ?_
  · intro ω
    ring
  · ring

end Moments

end HardSphereFluctuations.Proofs.Kinetic.CumulantsAux
