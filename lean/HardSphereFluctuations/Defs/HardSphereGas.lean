-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.CoreSpaces
public import HardSphereFluctuations.Defs.AnalysisCore
public import HardSphereFluctuations.Defs.Background
public import HardSphereFluctuations.Defs.KineticSpace
public import HardSphereFluctuations.Defs.PathSpace
public import Mathlib.Data.Fintype.Perm
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

/-!
# The hard-sphere gas (Section 2)

`N` spheres of diameter `ε` in `ℝ³ × ℝ³`, with `N` random. The file defines the grand-canonical law (2.1), the
motion of the spheres with outgoing velocities at a collision, the pasted dynamics with restarted collision
cutoffs of [O, Section 3.1], the centered field `ζ^ε`, the records of single particles, their factorial
cumulants, and the covariance [O, (2.23)] of the limit field. [O] is the reference "Hard-sphere fluctuations on the
regular Boltzmann lifespan".
-/

namespace HardSphereFluctuations

open scoped BigOperators ENNReal Topology
open MeasureTheory Set Filter

/-! ### The initial law -/

/-- A configuration: a number `N ≥ 0` of particles and their phase points. -/
abbrev Config := Σ N : ℕ, (Fin N → Phase)

/-- The activity `μ = ε⁻²`. -/
noncomputable def activity (ε : ℝ) : ℝ := (ε ^ 2)⁻¹

/-- The configurations of `N` spheres with `|x_i - x_j| > ε` for `i ≠ j`. No condition for `N < 2`. -/
def nonOverlapping (ε : ℝ) (N : ℕ) : Set (Fin N → Phase) :=
  {z | ∀ i j : Fin N, i ≠ j → ε < norm3 (sub3 (z i).1 (z j).1)}

/-- The part `(μ^N / N!) 1_{no overlap} ∏ f₀(z_i) dz_i` of (2.1), without the factor `1 / 𝒵_ε`. -/
noncomputable def ensembleWeight (ε : ℝ) (f₀ : Vec3 → Vec3 → ℝ) (N : ℕ) : Measure (Fin N → Phase) :=
  ENNReal.ofReal (activity ε ^ N / N.factorial) •
    ((volume : Measure (Fin N → Phase)).restrict (nonOverlapping ε N)).withDensity
      fun z => ENNReal.ofReal (∏ i, f₀ (z i).1 (z i).2)

/-- The normalizing constant `𝒵_ε` of (2.1). -/
noncomputable def partitionFunction (ε : ℝ) (f₀ : Vec3 → Vec3 → ℝ) : ℝ≥0∞ :=
  ∑' N : ℕ, ensembleWeight ε f₀ N univ

/-- The grand-canonical law (2.1), restricted to `N` particles. -/
noncomputable def ensemblePart (ε : ℝ) (f₀ : Vec3 → Vec3 → ℝ) (N : ℕ) : Measure (Fin N → Phase) :=
  (partitionFunction ε f₀)⁻¹ • ensembleWeight ε f₀ N

/-- The grand-canonical law (2.1). -/
noncomputable def grandCanonicalLaw (ε : ℝ) (f₀ : Vec3 → Vec3 → ℝ) : Measure Config :=
  Measure.sum fun N : ℕ => (ensemblePart ε f₀ N).map (Sigma.mk N)

/-! ### The motion of the spheres

A motion is a function `Z` of time with values in `(ℝ³ × ℝ³)^N`. An incoming contact of two spheres is a time
at which their centers have distance `ε` and approach each other. A collision rule says which incoming contacts
are elastic collisions; at the other contacts both spheres go straight on. The rule of the hard-sphere gas
accepts all contacts. -/

/-- The velocity of particle `i` just before time `t`. -/
noncomputable def preVelocity {N : ℕ} (Z : ℝ → Fin N → Phase) (t : ℝ) (i : Fin N) : Vec3 :=
  limUnder (𝓝[<] t) fun s => (Z s i).2

/-- At time `t > 0` the centers of `i ≠ j` have distance `ε`, and the velocities before `t` point towards each
other: `(v_i - v_j) · (x_i - x_j) < 0`. -/
def IsIncomingContact (ε : ℝ) {N : ℕ} (Z : ℝ → Fin N → Phase) (t : ℝ) (i j : Fin N) : Prop :=
  0 < t ∧ i ≠ j ∧ norm3 (sub3 (Z t i).1 (Z t j).1) = ε ∧
    dot3 (sub3 (preVelocity Z t i) (preVelocity Z t j)) (sub3 (Z t i).1 (Z t j).1) < 0

/-- A collision rule: which incoming contacts `(t, i, j)` of a motion are elastic collisions. -/
abbrev CollisionRule := ∀ N : ℕ, (ℝ → Fin N → Phase) → ℝ → Fin N → Fin N → Prop

/-- The motion on `[0, T]` from the configuration `z` under a collision rule, with outgoing velocities at the
collision times. Let `ε > 0`, and let the rule treat the two particles of a contact alike and decide about a
contact at time `t` only from the motion on `[0, t)`. Then the conditions fix the motion on `[0, T]`
(`motion_unique` in `Proofs/Kinetic/Trajectory.lean`). Both rules below, `hardSphereRule` and `pastedRule`, are of
this kind. -/
structure IsSphereMotion (ε T : ℝ) (rule : CollisionRule) {N : ℕ} (z : Fin N → Phase)
    (Z : ℝ → Fin N → Phase) : Prop where
  /-- The motion starts at `z`. -/
  initial : Z 0 = z
  /-- The positions are continuous. -/
  continuous_position : ∀ i, ContinuousOn (fun t => (Z t i).1) (Icc 0 T)
  /-- There are finitely many incoming contacts. -/
  finite_contacts :
    {p : ℝ × Fin N × Fin N | p.1 ∈ Icc 0 T ∧ IsIncomingContact ε Z p.1 p.2.1 p.2.2}.Finite
  /-- A particle has at most one incoming contact at a time. -/
  binary : ∀ t ∈ Icc 0 T, ∀ i j k, IsIncomingContact ε Z t i j → IsIncomingContact ε Z t i k → j = k
  /-- Free flight of a particle over a time interval `(s, t]` without a collision of this particle. -/
  flight : ∀ (i : Fin N) (s t : ℝ), 0 ≤ s → s ≤ t → t ≤ T →
    (∀ r ∈ Ioc s t, ∀ j, IsIncomingContact ε Z r i j → ¬ rule N Z r i j) →
    Z t i = ((Z s i).1 + (t - s) • (Z s i).2, (Z s i).2)
  /-- Elastic collision: `v_i' = v_i - ((v_i - v_j) · n) n` with `n = (x_i - x_j) / ε`. -/
  collision : ∀ t ∈ Icc 0 T, ∀ i j, IsIncomingContact ε Z t i j → rule N Z t i j →
    (Z t i).2 = postCollisionV (preVelocity Z t i) (preVelocity Z t j)
      (smul3 ε⁻¹ (sub3 (Z t i).1 (Z t j).1))

/-- A dynamics: the motion of every configuration. -/
abbrev Dynamics := ∀ N : ℕ, (Fin N → Phase) → ℝ → Fin N → Phase

open Classical in
/-- The dynamics of a collision rule on `[0, T]`. A configuration without a motion in the sense of `IsSphereMotion` moves by
free flight. By `HardSphereFlowExists` and `PastedFlowExists` such configurations form a null set for the rules below; for the
hard-sphere rule this is among the configurations without overlaps. -/
noncomputable def sphereDynamics (ε T : ℝ) (rule : CollisionRule) : Dynamics := fun _ z =>
  if h : ∃ Z, IsSphereMotion ε T rule z Z then h.choose else fun t i => ((z i).1 + t • (z i).2, (z i).2)

/-- The hard-sphere rule: each incoming contact is an elastic collision. -/
def hardSphereRule : CollisionRule := fun _ _ _ _ _ => True

/-- The motion of `N` hard spheres of diameter `ε` on `[0, T]`. -/
noncomputable def hardSphereDynamics (ε T : ℝ) : Dynamics := sphereDynamics ε T hardSphereRule

/-! ### The pasted dynamics of [O, Section 3.1]

`[0, T]` is cut into `L` slabs of length `τ = T / L`. In each slab the collision graph starts empty. An incoming
contact is an elastic collision exactly when, after adding it to the graph, its component has at most `Λ_i`
particles and excess at most `Γ`. -/

/-- The particle cap `Λ_i` of slab `i ≤ L`: `A_L = ⌈|log ε|⌉`, `Λ_i = A_i³⁰`, `A_{i-1} = Λ_i³⁰`, so
`Λ_i = A_L ^ (30 · 900^(L - i))`. -/
noncomputable def sizeCap (ε : ℝ) (L i : ℕ) : ℕ := ⌈|Real.log ε|⌉₊ ^ (30 * 900 ^ (L - i))

/-- The number `i ≥ 1` of the slab `((i - 1) τ, i τ]` that contains `t > 0`. -/
noncomputable def slabIndex (τ t : ℝ) : ℕ := ⌈t / τ⌉₊

/-- The incoming contact `(t, i, j)` is an elastic collision: the velocity jumps. -/
def IsCollision (ε : ℝ) {N : ℕ} (Z : ℝ → Fin N → Phase) (t : ℝ) (i j : Fin N) : Prop :=
  IsIncomingContact ε Z t i j ∧ (Z t i).2 ≠ preVelocity Z t i

/-- The elastic collisions `(s, a, b)`, `a < b`, before time `t` in the slab of `t`. -/
def slabCollisions (ε τ : ℝ) {N : ℕ} (Z : ℝ → Fin N → Phase) (t : ℝ) : Set (ℝ × Fin N × Fin N) :=
  {e | ((slabIndex τ t : ℝ) - 1) * τ < e.1 ∧ e.1 < t ∧ e.2.1 < e.2.2 ∧ IsCollision ε Z e.1 e.2.1 e.2.2}

/-- The particles that are connected with `i` by the collisions before `t` in the slab of `t` and the new
contact `(t, i, j)`. -/
def mergedCluster (ε τ : ℝ) {N : ℕ} (Z : ℝ → Fin N → Phase) (t : ℝ) (i j : Fin N) : Set (Fin N) :=
  {k | Relation.EqvGen (fun a b => (a = i ∧ b = j) ∨ ∃ s, (s, a, b) ∈ slabCollisions ε τ Z t) i k}

/-- The pasted rule of [O, Section 3.1] with `L` slabs of length `τ`, particle caps `Λ_i` and excess cap `Γ`. With
`b` edges on `n` particles the excess of a component is `b - n + 1`; here `b` is the number of old collisions
plus one. -/
def pastedRule (ε τ : ℝ) (Γ L : ℕ) : CollisionRule := fun _ Z t i j =>
  (mergedCluster ε τ Z t i j).ncard ≤ sizeCap ε L (slabIndex τ t) ∧
    {e ∈ slabCollisions ε τ Z t | e.2.1 ∈ mergedCluster ε τ Z t i j}.ncard + 2 ≤
      Γ + (mergedCluster ε τ Z t i j).ncard

/-- The pasted dynamics of [O, Section 3.1] on `[0, T]` with `L` slabs and excess cap `Γ`. Overlaps are allowed. -/
noncomputable def pastedDynamics (ε T : ℝ) (Γ L : ℕ) : Dynamics :=
  sphereDynamics ε T (pastedRule ε (T / L) Γ L)

/-! ### The centered field -/

/-- `∑_j Ψ(z_j(t))` for an observable `Ψ` with values in a vector space. -/
def particleSum {E : Type*} [AddCommMonoid E] (Φ : Dynamics) (Ψ : Phase → E) (t : ℝ) (ω : Config) : E :=
  ∑ i : Fin ω.1, Ψ (Φ ω.1 ω.2 t i)

/-- The centered field `ζ^ε_t(Ψ) = μ^{-1/2} (∑_j Ψ(z_j(t)) - 𝔼 ∑_j Ψ(z_j(t)))`, with `μ^{-1/2} = ε`. The
expectation is taken under the initial law (2.1). -/
noncomputable def centeredField {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (ε : ℝ)
    (f₀ : Vec3 → Vec3 → ℝ) (Φ : Dynamics) (Ψ : Phase → E) (t : ℝ) (ω : Config) : E :=
  ε • (particleSum Φ Ψ t ω - ∫ ω', particleSum Φ Ψ t ω' ∂(grandCanonicalLaw ε f₀))

/-- The path `t ↦ ζ^ε_t(Ψ)` on `[0, T]`. -/
noncomputable def fieldPath {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (ε T : ℝ)
    (f₀ : Vec3 → Vec3 → ℝ) (Φ : Dynamics) (Ψ : Phase → E) (ω : Config) : Icc (0 : ℝ) T → E :=
  fun t => centeredField ε f₀ Φ Ψ t ω

/-! ### The Boltzmann equation on the regular lifespan -/

open scoped ContDiff in
/-- [O, Assumption 1.1] on `[0, T]`. The datum `f₀` is a smooth probability density with
`∑_{a ∈ ℤ³} sup_{|x - a| ≤ 1, v} e^{2β|v|²} (f₀ + |∇_x f₀|) < ∞`. The function `f` is a nonnegative classical
solution of `∂_t f + v · ∇_x f = 𝒞(f, f)` on `[0, T]` with this datum and
`sup_{t, x, v} e^{2β|v|²} f_t(x, v) < ∞`. -/
structure IsRegularBoltzmannFlow (β T : ℝ) (f₀ : Vec3 → Vec3 → ℝ) (f : ℝ → Vec3 → Vec3 → ℝ) : Prop where
  beta_pos : 0 < β
  time_pos : 0 < T
  smooth : ContDiff ℝ ∞ fun z : Phase => f₀ z.1 z.2
  datum_nonneg : ∀ x v, 0 ≤ f₀ x v
  datum_mass : ∫ z : Phase, f₀ z.1 z.2 = 1
  datum_decay : ∃ S : (Fin 3 → ℤ) → ℝ, Summable S ∧
    ∀ (a : Fin 3 → ℤ) (x v : Vec3), norm3 (sub3 x fun i => (a i : ℝ)) ≤ 1 →
      Real.exp (2 * β * normSq3 v) * (f₀ x v + norm3 (gradScalar3D (fun y => f₀ y v) x)) ≤ S a
  classical : IsClassicalBoltzmannSolution 1 T f
  initial : f 0 = f₀
  nonneg : ∀ t ∈ Icc 0 T, ∀ x v, 0 ≤ f t x v
  decay : ∃ M : ℝ, ∀ t ∈ Icc 0 T, ∀ x v, Real.exp (2 * β * normSq3 v) * f t x v ≤ M

/-! ### The covariance [O, (2.23)] of the fluctuating Boltzmann field -/

/-- `Δh = h(x, v') + h(x, v_*') - h(x, v) - h(x, v_*)` for a test `h` on phase space. -/
def testDiff (h : Phase → ℝ) (z : Phase) (p : Vec3 × UnitSphere3) : ℝ :=
  pairDiff (fun w => h (z.1, w)) z.2 p.1 (WithLp.ofLp p.2.1)

/-- The collision part of the backward generator [O, (1.9)]:
`(K h)(x, v) = ∫ B(v - v_*, ω) F(x, v_*) Δh dv_* dω`. -/
noncomputable def backwardCollision (F : Vec3 → Vec3 → ℝ) (h : Phase → ℝ) (z : Phase) : ℝ :=
  ∫ p : Vec3 × UnitSphere3, collisionKernelB z.2 p.1 (WithLp.ofLp p.2.1) * F z.1 p.1 * testDiff h z p
    ∂((volume : Measure Vec3).prod sphereMeasure3)

/-- The collision covariance [O, (1.10)]:
`C(h, k) = (1/2) ∫ B(v - v_*, ω) F(x, v) F(x, v_*) Δh Δk dx dv dv_* dω`. -/
noncomputable def noiseCovariance (F : Vec3 → Vec3 → ℝ) (h k : Phase → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ q : Phase × Vec3 × UnitSphere3,
    collisionKernelB q.1.2 q.2.1 (WithLp.ofLp q.2.2.1) * F q.1.1 q.1.2 * F q.1.1 q.2.1 *
      testDiff h q.1 q.2 * testDiff k q.1 q.2
    ∂((volume : Measure Phase).prod ((volume : Measure Vec3).prod sphereMeasure3))

/-- The `n`-th term of the backward series for `U(r, t) h`: free transport over `[r, t]` with `n` collision
operators, `u₀(r) = S_{t-r} h`, `u_{n+1}(r) = ∫_r^t S_{s-r} K_s u_n(s) ds`, `S_a h(x, v) = h(x + a v, v)`. -/
noncomputable def backwardTerm (f : ℝ → Vec3 → Vec3 → ℝ) (t : ℝ) (h : Phase → ℝ) : ℕ → ℝ → Phase → ℝ
  | 0, r, z => h (z.1 + (t - r) • z.2, z.2)
  | n + 1, r, z => ∫ s in Ioo r t, backwardCollision (f s) (backwardTerm f t h n s) (z.1 + (s - r) • z.2, z.2)

/-- The backward propagator `U(r, t) h` of [O, Lemma 2.4], the sum of the series that iterates
`U(r, t) h = S_{t-r} h + ∫_r^t S_{s-r} K_s U(s, t) h ds`. -/
noncomputable def backwardPropagator (f : ℝ → Vec3 → Vec3 → ℝ) (r t : ℝ) (h : Phase → ℝ) (z : Phase) : ℝ :=
  ∑' n : ℕ, backwardTerm f t h n r z

/-- The covariance [O, (2.23)] of the fluctuating Boltzmann field, for the pairs `(t, φ)` and `(s, ψ)`:
`∫ f₀ U(0, t)φ U(0, s)ψ dz + ∫_0^{min(s, t)} C_r(U(r, t)φ, U(r, s)ψ) dr`. -/
noncomputable def fluctuationCov (f : ℝ → Vec3 → Vec3 → ℝ) (p q : ℝ × (Phase → ℝ)) : ℝ :=
  (∫ z : Phase, f 0 z.1 z.2 * backwardPropagator f 0 p.1 p.2 z * backwardPropagator f 0 q.1 q.2 z) +
    ∫ r in Ioo (0 : ℝ) (min p.1 q.1),
      noiseCovariance (f r) (backwardPropagator f r p.1 p.2) (backwardPropagator f r q.1 q.2)

/-! ### Records, factorial measures and factorial cumulants -/

/-- A record rule gives every particle of a configuration an element of `R`. -/
abbrev RecordRule (R : Type*) := ∀ N : ℕ, (Fin N → Phase) → Fin N → R

/-- The ordered factorial measure of order `r` of the particle records, divided by `μ^r`: the expectation of
the sum of the point masses on the ordered `r`-tuples of records of distinct particles. -/
noncomputable def factorialMeasure (ε : ℝ) (f₀ : Vec3 → Vec3 → ℝ) {R : Type*} [MeasurableSpace R]
    (ρ : RecordRule R) (r : ℕ) : Measure (Fin r → R) :=
  (ENNReal.ofReal (activity ε ^ r))⁻¹ •
    Measure.sum fun N : ℕ => ∑ e : Fin r ↪ Fin N, (ensemblePart ε f₀ N).map fun z k => ρ N z (e k)

/-- The product `⊗_{D ∈ π} F_{|D|}`, with each factor on the coordinates of its block `D`. -/
noncomputable def partitionProduct {R : Type*} [MeasurableSpace R] (F : ∀ n : ℕ, Measure (Fin n → R))
    {r : ℕ} (π : Finpartition (Finset.univ : Finset (Fin r))) : Measure (Fin r → R) :=
  (Measure.pi fun D : {D // D ∈ π.parts} => F D.1.card).map fun y i =>
    y ⟨π.part i, π.part_mem.2 (Finset.mem_univ i)⟩
      (((π.part i).orderIsoOfFin rfl).symm ⟨i, π.mem_part (Finset.mem_univ i)⟩)

open Classical in
/-- A finite measure as a signed measure (zero for an infinite measure; all measures below are finite). -/
noncomputable def toSigned {α : Type*} [MeasurableSpace α] (m : Measure α) : SignedMeasure α :=
  if _h : IsFiniteMeasure m then m.toSignedMeasure else 0

/-- The factorial cumulants of a family `F` of factorial measures. The relation `F_r = ∑_π ⊗_{D ∈ π} c_{|D|}`
over the partitions of the `r` labels determines them, and its inverse is
`c_r = ∑_π (-1)^{|π| - 1} (|π| - 1)! ⊗_{D ∈ π} F_{|D|}`. -/
noncomputable def factorialCumulant {R : Type*} [MeasurableSpace R] (F : ∀ n : ℕ, Measure (Fin n → R))
    (r : ℕ) : SignedMeasure (Fin r → R) :=
  ∑ π : Finpartition (Finset.univ : Finset (Fin r)),
    ((-1 : ℝ) ^ (π.parts.card - 1) * ((π.parts.card - 1).factorial : ℝ)) •
      toSigned (partitionProduct F π)

/-- The integral of a function against a signed measure. -/
noncomputable def signedIntegral {α : Type*} [MeasurableSpace α] (c : SignedMeasure α) (g : α → ℝ) : ℝ :=
  ∫ a, g a ∂c.toJordanDecomposition.posPart - ∫ a, g a ∂c.toJordanDecomposition.negPart

/-- The record of the phase points of a particle at the times `obs`. -/
def phaseRecord (Φ : Dynamics) {m : ℕ} (obs : Fin m → ℝ) : RecordRule (Fin m → Phase) :=
  fun N z i k => Φ N z (obs k) i

/-- The largest speed `V` of particle `i` on `[0, T]`. -/
noncomputable def maxSpeed (T : ℝ) (Φ : Dynamics) (N : ℕ) (z : Fin N → Phase) (i : Fin N) : ℝ :=
  ⨆ t : Icc (0 : ℝ) T, norm3 (Φ N z t i).2

open Classical in
/-- The indicator `B_I` of at least one collision of particle `i` in `I = (u, w]`. -/
noncomputable def collisionMark (ε : ℝ) (Φ : Dynamics) (u w : ℝ) (N : ℕ) (z : Fin N → Phase)
    (i : Fin N) : ℝ :=
  if ∃ s ∈ Ioc u w, ∃ j, IsCollision ε (Φ N z) s i j then 1 else 0

/-- The record of Lemma 2.2: phase points at the times `obs`, the largest speed `V`, and the mark `B_I`. -/
noncomputable def markedRecord (ε T : ℝ) (Φ : Dynamics) (u w : ℝ) {m : ℕ} (obs : Fin m → ℝ) :
    RecordRule ((Fin m → Phase) × ℝ × ℝ) :=
  fun N z i => (fun k => Φ N z (obs k) i, maxSpeed T Φ N z i, collisionMark ε Φ u w N z i)

/-- The factorial cumulant `c_r^ε` of the records of Lemma 2.2 for a dynamics. -/
noncomputable def markedCumulant (ε T : ℝ) (f₀ : Vec3 → Vec3 → ℝ) (Φ : Dynamics) (u w : ℝ) {m : ℕ}
    (obs : Fin m → ℝ) (r : ℕ) : SignedMeasure (Fin r → (Fin m → Phase) × ℝ × ℝ) :=
  factorialCumulant (factorialMeasure ε f₀ (markedRecord ε T Φ u w obs)) r

/-- The weight `W_d = ∏_j (1 + V_j)^d`. -/
noncomputable def speedWeight (d : ℝ) {r m : ℕ} (q : Fin r → (Fin m → Phase) × ℝ × ℝ) : ℝ :=
  ∏ j, (1 + (q j).2.1) ^ d

end HardSphereFluctuations
