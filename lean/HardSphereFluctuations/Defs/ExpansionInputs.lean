-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.CollisionDiagram
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Algebra.BigOperators.Finprod

@[expose] public section

/-!
# The collision expansion of the pasted dynamics: objects and published inputs

[O] is "Hard-sphere fluctuations on the regular Boltzmann lifespan". This file defines the objects of [O, Section 4] for
**unmarked** particles: the autonomous evolution of a finite set of particles on one slab, the cluster indicator `κ_C`,
the incompatibility `a(C, D)`, the kernels (4.9), (4.10) and the stopped kernel, the retained hierarchy (4.17), the
independent factors (4.15), and the complexity (3.5). Then it states the published results about them that the proof of
Lemma 2.2 uses, each as a named proposition. None of them mentions a record of a particle.

Slabs are counted from `0`: slab `i` here is slab `i + 1` in [O]. A finite set of labels is a type `V`. A partition is a
`Setoid`.
-/

namespace HardSphereFluctuations

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter Finset
open Classical in
section

/-! ### Parameters -/

/-- The cap `A_i` of [O, (3.1)] for the number of lines at the interface `i`: `A_L = ⌈|log ε|⌉`, `A_{i-1} = A_i⁹⁰⁰`. -/
noncomputable def rootCap (ε : ℝ) (L i : ℕ) : ℕ := ⌈|Real.log ε|⌉₊ ^ (900 ^ (L - i))

/-- The parameters of one slab: diameter, length, particle cap `Λ`, excess cap `Γ`, and the cap `M` for the number of
clusters in a block. `M` belongs to the expansion only. -/
structure Slab where
  /-- The diameter. -/
  ε : ℝ
  /-- The length of the slab. -/
  τ : ℝ
  /-- The particle cap. -/
  Λ : ℕ
  /-- The excess cap. -/
  Γ : ℕ
  /-- The cluster cap `M = ⌊Λ / 2⌋` of [O, (4.1)]. -/
  M : ℕ

/-- Slab `i` of the pasted dynamics. -/
noncomputable def slabOf (ε T : ℝ) (Γ L i : ℕ) : Slab :=
  ⟨ε, T / L, sizeCap ε L (i + 1), Γ, sizeCap ε L (i + 1) / 2⟩

/-! ### The autonomous evolution on one slab -/

/-- The rule of [O, Section 3.1] on one slab `[0, τ]` with a constant particle cap. -/
def slabRule (ε τ : ℝ) (Λ Γ : ℕ) : CollisionRule := fun _ Z t i j =>
  (mergedCluster ε τ Z t i j).ncard ≤ Λ ∧
    {e ∈ slabCollisions ε τ Z t | e.2.1 ∈ mergedCluster ε τ Z t i j}.ncard + 2 ≤
      Γ + (mergedCluster ε τ Z t i j).ncard

variable {V : Type} [Finite V]

/-- Lebesgue measure on the phase points of the labels `V`. -/
noncomputable def phaseVolume (V : Type) [Finite V] : Measure (V → Phase) :=
  letI := Fintype.ofFinite V
  volume

/-- A motion of the labels `V` as a motion of `Fin |V|`. -/
noncomputable def onFin (Z : ℝ → V → Phase) : ℝ → Fin (Nat.card V) → Phase :=
  fun t k => Z t ((Finite.equivFin V).symm k)

/-- The labels `a`, `b` have an incoming contact at time `t`. -/
def Meets (ε : ℝ) (Z : ℝ → V → Phase) (t : ℝ) (a b : V) : Prop :=
  IsIncomingContact ε (onFin Z) t (Finite.equivFin V a) (Finite.equivFin V b)

/-- The labels `a`, `b` have an elastic collision at time `t`. -/
def Scatters (ε : ℝ) (Z : ℝ → V → Phase) (t : ℝ) (a b : V) : Prop :=
  IsCollision ε (onFin Z) t (Finite.equivFin V a) (Finite.equivFin V b)

namespace Slab

variable (Q : Slab)

/-- The rule of the slab accepts a contact `(t, a, b)`, given the collisions before `t`. -/
def Accepts (Z : ℝ → V → Phase) (t : ℝ) (a b : V) : Prop :=
  slabRule Q.ε Q.τ Q.Λ Q.Γ _ (onFin Z) t (Finite.equivFin V a) (Finite.equivFin V b)

/-- The autonomous truncated evolution of the labels `V` on the slab, at the time `t ∈ [0, τ]` after its start. -/
noncomputable def flow (X : V → Phase) (t : ℝ) (l : V) : Phase :=
  sphereDynamics Q.ε Q.τ (slabRule Q.ε Q.τ Q.Λ Q.Γ) (Nat.card V) (fun k => X ((Finite.equivFin V).symm k)) t
    (Finite.equivFin V l)

/-- `κ_V = 1`: the accepted collisions of the autonomous evolution connect all labels of `V`. -/
def IsCluster (X : V → Phase) : Prop :=
  ∀ a b : V, Relation.EqvGen (fun a b => ∃ t ∈ Ioc 0 Q.τ, Scatters Q.ε (Q.flow X) t a b) a b

end Slab

/-- The class `q` of a partition, as a type of labels. -/
abbrev ClassOf {V : Type} (π : Setoid V) (q : Quotient π) : Type := {l : V // Quotient.mk π l = q}

namespace Slab

variable (Q : Slab)

/-- The juxtaposition `Ψ_𝒞` of the autonomous evolutions of the classes of `𝒞`. -/
noncomputable def clusterFlow (𝒞 : Setoid V) (X : V → Phase) (t : ℝ) (l : V) : Phase :=
  Q.flow (V := ClassOf 𝒞 (Quotient.mk 𝒞 l)) (fun k => X k) t ⟨l, rfl⟩

/-- `a(C, D) = 1` for two different classes: the autonomous histories have an incoming contact between `C` and `D` that
the rule would accept. -/
def Clash (𝒞 : Setoid V) (X : V → Phase) (q q' : Quotient 𝒞) : Prop :=
  q ≠ q' ∧ ∃ t ∈ Ioc 0 Q.τ, ∃ a b : V, Quotient.mk 𝒞 a = q ∧ Quotient.mk 𝒞 b = q' ∧
    Meets Q.ε (Q.clusterFlow 𝒞 X) t a b ∧ Q.Accepts (Q.clusterFlow 𝒞 X) t a b

/-- The summand of [O, (4.2)] for the partition `𝒞` is one. -/
def IsAutonomous (𝒞 : Setoid V) (X : V → Phase) : Prop :=
  (∀ q, Q.IsCluster fun k : ClassOf 𝒞 q => X k) ∧ ∀ q q', ¬ Q.Clash 𝒞 X q q'

end Slab

/-! ### The kernels (4.9), (4.10) and the stopped kernel -/

open Classical in
/-- The connected graph sum [O, (4.4)] `u(W) = ∑_G ∏_{e ∈ E(G)} (-a_e)` over the connected graphs on `W`. -/
noncomputable def ursell {W : Type} [Finite W] (a : W → W → Prop) : ℤ :=
  ∑ᶠ G : SimpleGraph W, if G.Connected ∧ ∀ x y, G.Adj x y → a x y then (-1) ^ Nat.card G.edgeSet else 0

/-- A partition of `V` into blocks and of each block into clusters. -/
abbrev Layer (V : Type) : Type := Σ 𝓑 : Setoid V, ∀ b : Quotient 𝓑, Setoid (ClassOf 𝓑 b)

/-- Every block contains a root. -/
def Layer.IsRooted {S J : Type} (y : Layer (S ⊕ J)) : Prop := ∀ b : Quotient y.1, ∃ a : S, Quotient.mk y.1 (.inl a) = b

namespace Slab

variable (Q : Slab)

open Classical in
/-- The weight `∏_C κ_C u(B)` of one block with the clusters `𝒞`, zero if there are `M` or more clusters. -/
noncomputable def blockWeight (𝒞 : Setoid V) (X : V → Phase) : ℤ :=
  if (∀ q, Q.IsCluster fun k : ClassOf 𝒞 q => X k) ∧ Nat.card (Quotient 𝒞) < Q.M then ursell (Q.Clash 𝒞 X) else 0

/-- The weight of a layer in (4.9). -/
noncomputable def layerWeight (y : Layer V) (X : V → Phase) : ℤ :=
  ∏ᶠ b, Q.blockWeight (y.2 b) fun k => X k

/-- The evolution of a layer. -/
noncomputable def layerFlow (y : Layer V) (X : V → Phase) (t : ℝ) (l : V) : Phase :=
  Q.clusterFlow (y.2 (Quotient.mk y.1 l)) (fun k => X k) t ⟨l, rfl⟩

open Classical in
/-- The kernel [O, (4.9)] with the roots `S` and the fresh labels `J`, applied to a test function of the roots. -/
noncomputable def kernel (S J : Type) [Finite S] [Finite J] (φ : (S → Phase) → ℝ) (X : S ⊕ J → Phase) : ℝ :=
  ∑ᶠ y : Layer (S ⊕ J), if y.IsRooted then (Q.layerWeight y X : ℝ) * φ (fun a => Q.layerFlow y X Q.τ (.inl a)) else 0

end Slab

/-- The stopped forests of [O, Lemma 4.2]: every component contains a root, one component has between `M` and `2M - 2`
vertices, and the other components have fewer than `M`. -/
structure IsStoppedForest {W : Type} (M : ℕ) (root : W → Prop) (F : SimpleGraph W) : Prop where
  acyclic : F.IsAcyclic
  rooted : ∀ c : F.ConnectedComponent, ∃ w, root w ∧ F.connectedComponentMk w = c
  one_large : ∃ c₀ : F.ConnectedComponent, M ≤ c₀.supp.ncard ∧ c₀.supp.ncard ≤ 2 * M - 2 ∧
    ∀ c : F.ConnectedComponent, c ≠ c₀ → c.supp.ncard < M

namespace Slab

variable (Q : Slab)

open Classical in
/-- The stopped kernel of [O, Section 4.2], applied to a test function of the roots. -/
noncomputable def stoppedKernel (S J : Type) [Finite S] [Finite J] (φ : (S → Phase) → ℝ) (X : S ⊕ J → Phase) : ℝ :=
  ∑ᶠ p : Σ 𝒞 : Setoid (S ⊕ J), SimpleGraph (Quotient 𝒞),
    if (∀ q, Q.IsCluster fun k : ClassOf p.1 q => X k) ∧
        IsStoppedForest Q.M (fun q => ∃ a : S, Quotient.mk p.1 (.inl a) = q) p.2 ∧
        ∀ q q', p.2.Adj q q' → Q.Clash p.1 X q q'
    then φ fun a => Q.clusterFlow p.1 X Q.τ (.inl a) else 0

/-- A bound for the number of fresh labels, for `s` roots, see (4.10) and (4.11). Summands with more labels vanish. -/
def freshBound (s : ℕ) : ℕ := (s + 1) * (Q.M - 1) * Q.Λ

end Slab

/-! ### The retained hierarchy -/

/-- The integral of `φ` against the initial factorial measure `F_{V,0}` of [O, (2.1)]. -/
noncomputable def initialIntegral (ε : ℝ) (f₀ : Vec3 → Vec3 → ℝ) (V : Type) [Finite V] (φ : (V → Phase) → ℝ) : ℝ :=
  ∫ z, φ (fun l => z (Finite.equivFin V l)) ∂(factorialMeasure ε f₀ (fun _ z k => z k) (Nat.card V))

/-- The unmarked retained hierarchy `F̂_i = ℒ_i ⋯ ℒ_1 F_0` of [O, (4.17)], as a functional of test functions. -/
noncomputable def retained (ε T : ℝ) (f₀ : Vec3 → Vec3 → ℝ) (Γ L : ℕ) :
    ℕ → ∀ (V : Type) [Finite V], ((V → Phase) → ℝ) → ℝ
  | 0, V, _, φ => initialIntegral ε f₀ V φ
  | i + 1, V, _, φ => ∑ j ∈ range ((slabOf ε T Γ L i).freshBound (Nat.card V) + 1),
      activity ε ^ j / j.factorial * retained ε T f₀ Γ L i (V ⊕ Fin j) ((slabOf ε T Γ L i).kernel V (Fin j) φ)

/-- The positive stopped operator `ℰ_{i+1}` of [O, (4.11), (4.12)] applied to the unmarked retained hierarchy `F̂_i`. -/
noncomputable def stoppedRetained (ε T : ℝ) (f₀ : Vec3 → Vec3 → ℝ) (Γ L i : ℕ) (V : Type) [Finite V]
    (φ : (V → Phase) → ℝ) : ℝ :=
  ∑ j ∈ range ((slabOf ε T Γ L i).freshBound (Nat.card V) + 1),
    activity ε ^ j / j.factorial *
      retained ε T f₀ Γ L i (V ⊕ Fin j) ((slabOf ε T Γ L i).stoppedKernel V (Fin j) φ)

/-- The densities `g_0, ..., g_L` of [O, (4.15)]: `g_0` is the density of the first factorial measure, and
`g_{i+1} = ℒ_{i+1,1}((g_i^{⊗q})_q)`. -/
def IsIndependentFamily (ε T : ℝ) (f₀ : Vec3 → Vec3 → ℝ) (Γ L : ℕ) (g : ℕ → Phase → ℝ) : Prop :=
  (∀ i ≤ L, Measurable (g i)) ∧
  (∀ φ : Phase → ℝ, Measurable φ → (∃ C, ∀ z, |φ z| ≤ C) →
    ∫ z, g 0 z * φ z = initialIntegral ε f₀ Unit fun y => φ (y ())) ∧
  ∀ i < L, ∀ φ : Phase → ℝ, Measurable φ → (∃ C, ∀ z, |φ z| ≤ C) →
    ∫ z, g (i + 1) z * φ z = ∑ j ∈ range ((slabOf ε T Γ L i).freshBound 1 + 1), activity ε ^ j / j.factorial *
      ∫ z : Unit ⊕ Fin j → Phase, (∏ l, g i (z l)) * (slabOf ε T Γ L i).kernel Unit (Fin j) (fun y => φ (y ())) z

/-! ### Initial cumulants -/

/-- The link kernel `1{|x - x'| ≤ ρ} + δ`. -/
noncomputable def linkKernel (ρ δ : ℝ) (z z' : Phase) : ℝ :=
  (open Classical in if norm3 (sub3 z.1 z'.1) ≤ ρ then 1 else 0) + δ

open Classical in
/-- The weight of an initial link [O, (3.4)]: `1` if `|x - x'| ≤ ε`, and `ε^υ` with `υ = 1/81` otherwise. -/
noncomputable def historyLink (ε : ℝ) (z z' : Phase) : ℝ := if norm3 (sub3 z.1 z'.1) ≤ ε then 1 else ε ^ (1 / 81 : ℝ)

open Classical in
/-- `∑_t ∏_{(p, q) ∈ t} k(z_p, z_q)` over the trees `t` on `V`, for a symmetric `k`. -/
noncomputable def treeSum (k : Phase → Phase → ℝ) (z : V → Phase) : ℝ :=
  ∑ᶠ t : SimpleGraph V, if t.IsTree then ∏ᶠ e : t.edgeSet, k (z (Quot.out e.1).1) (z (Quot.out e.1).2) else 0

/-- The value of a family of symmetric functions of `h` phase points on a set of labels. -/
noncomputable def onLabels (c : ∀ h : ℕ, (Fin h → Phase) → ℝ) (z : V → Phase) : ℝ :=
  c (Nat.card V) fun k => z ((Finite.equivFin V).symm k)

/-- `c_h` are the densities of the initial factorial cumulants, [O, (2.2)]. -/
structure IsInitialCumulant (ε : ℝ) (f₀ : Vec3 → Vec3 → ℝ) (c : ∀ h : ℕ, (Fin h → Phase) → ℝ) : Prop where
  measurable : ∀ h, Measurable (c h)
  symmetric : ∀ h (σ : Equiv.Perm (Fin h)) z, c h (z ∘ σ) = c h z
  expansion : ∀ h, ∀ φ : (Fin h → Phase) → ℝ, Measurable φ → (∃ C, ∀ z, |φ z| ≤ C) →
    initialIntegral ε f₀ (Fin h) φ =
      ∫ z : Fin h → Phase, φ z * ∑ᶠ π : Setoid (Fin h), ∏ᶠ q : Quotient π, onLabels c fun l : ClassOf π q => z l

/-! ### Layered diagrams and their complexity -/

namespace Proofs.Kinetic.Diagram

variable {L r : ℕ} (G : Diagram L r)

/-- The lines that are connected with `l` by the elastic collisions of slab `i`: a C-cluster. -/
def clusterOf (i : Fin L) (l : G.Line) : Set G.Line := {k | Relation.EqvGen (fun a b => (a, b, true) ∈ G.contacts i) l k}

/-- The lines that are connected with `l` by the contacts of slab `i`: a layer component. -/
def componentOf (i : Fin L) (l : G.Line) : Set G.Line := {k | Relation.EqvGen (G.Touches i) l k}

/-- The lines that are present in slab `i`. -/
def present (i : Fin L) : Set G.Line := {l | G.IsPresent i l}

/-- The cycle excess of the contact graph of slab `i`: contacts minus lines plus components. -/
noncomputable def excess (i : Fin L) : ℕ :=
  (G.contacts i).length + (G.componentOf i '' G.present i).ncard - G.lineCount i

/-- The complexity [O, (3.5)], where `tied` are the lines that depend on another line at time zero. -/
noncomputable def complexity (tied : G.Line → Prop) : ℕ :=
  Nat.card {l // tied l} + ∑ i, (Nat.card {l // G.IsTop i l} + G.excess i)

/-- A line with an initial link. -/
def IsLinked (l : G.Line) : Prop := ∃ e ∈ G.links, e.1 = l ∨ e.2 = l

open Classical in
/-- The conditions (i), (ii), (iv) of [O, Definition 3.2] for a diagram whose designated roots all continue to time zero.
These roots are exempt from the continuation condition, see [O, Lemma 3.4 (iii)]. -/
structure IsLayered (ε : ℝ) (Γ : ℕ) (tied : G.Line → Prop) : Prop where
  root_birth : ∀ a : Fin r, (G.birth (.inl a) : ℕ) = 0
  birth_le : ∀ p : (Σ i : Fin L, Fin (G.fresh i)), G.birth (.inr p) ≤ p.1
  contacts_present : ∀ i, ∀ c ∈ G.contacts i, G.IsPresent i c.1 ∧ G.IsPresent i c.2.1 ∧ c.1 ≠ c.2.1
  /-- (ii): every layer component contains a line that continues above the slab. -/
  rooted : ∀ i l, G.IsPresent i l → ∃ l', G.IsTop i l' ∧ Relation.EqvGen (G.Touches i) l l'
  /-- (i): at most `A_i` lines continue above the slab, with the slack of [O, Lemma 3.4 (iii)] for `r` more lines. -/
  top_le : ∀ i : Fin L, Nat.card {l // G.IsTop i l} + r ≤ rootCap ε L (i + 1)
  /-- (i): a cluster has at most `Λ_i` lines. -/
  cluster_le : ∀ (i : Fin L) l, (G.clusterOf i l).ncard ≤ sizeCap ε L (i + 1)
  /-- (i): a cluster has excess at most `Γ`. -/
  cluster_excess_le : ∀ (i : Fin L) l,
    ((G.contacts i).filter fun c => c.2.2 = true ∧ c.1 ∈ G.clusterOf i l).length + 1 ≤ Γ + (G.clusterOf i l).ncard
  /-- (i): a layer component has fewer than `Λ_i` clusters. -/
  component_lt : ∀ (i : Fin L) l, (G.clusterOf i '' G.componentOf i l).ncard < sizeCap ε L (i + 1)
  /-- (ii): the encounters form a forest on the clusters. -/
  forest : ∀ i, ((G.contacts i).filter fun c => c.2.2 = false).length + (G.componentOf i '' G.present i).ncard =
    (G.clusterOf i '' G.present i).ncard
  /-- (iv): a line that continues above slab `i` is connected in the slab with another such line, or with a line that
  comes from below, or, in the first slab, with a tied line or a designated root. -/
  continued : ∀ (i : Fin L) (p : Σ i : Fin L, Fin (G.fresh i)), G.IsTop i (.inr p) →
    (∃ l', l' ≠ .inr p ∧ G.IsTop i l' ∧ l' ∈ G.componentOf i (.inr p)) ∨
      ∃ l' ∈ G.componentOf i (.inr p), G.IsPresent i l' ∧
        (G.birth l' < i ∨ ((i : ℕ) = 0 ∧ (tied l' ∨ ∃ a, l' = .inl a)))

/-- (iii) of [O, Definition 3.2]: the initial links form a forest on lines that start at time zero. -/
structure HasForestLinks : Prop where
  links_birth : ∀ e ∈ G.links, (G.birth e.1 : ℕ) = 0 ∧ (G.birth e.2 : ℕ) = 0
  links_forest : ∀ (before after : List (G.Line × G.Line)) (e : G.Line × G.Line), G.links = before ++ e :: after →
    ¬ Relation.EqvGen (fun a b => (a, b) ∈ before) e.1 e.2

/-- The normalized positive integral [O, (3.9)] of a history with the birth inputs `g` and the link weight (3.4). In (3.8)
the flux at a contact is the Jacobian of its time, so the coarea measure is Lebesgue measure on the starting states that
realize the contacts. -/
noncomputable def historyIntegral (ε τ : ℝ) (g : Fin L → Phase → ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (activity ε ^ (∑ i, G.fresh i)) *
    ∫⁻ z in {z | ∃ ts, G.Realizes ε τ z ts}, (∏ l, g (G.birth l) (z l)) *
      (G.links.map fun e => ENNReal.ofReal (historyLink ε (z e.1) (z e.2))).prod

end Proofs.Kinetic.Diagram

open Proofs.Kinetic in
open Classical in
/-- The sum in [O, Theorem 3.3 (a)]: the normalized positive integrals of the histories with `r` designated roots that
continue to time zero, `n` atoms and complexity `ρ`. A history without labels corresponds to `∏ fresh!` labellings, and a
forest with `k` links to `2^k k!` lists of ordered pairs. -/
noncomputable def historySum (ε T : ℝ) (Γ L r n ρ : ℕ) (g : Fin L → Phase → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' G : Diagram L r, if G.IsLayered ε Γ G.IsLinked ∧ G.HasForestLinks ∧ ∑ i, (G.contacts i).length = n ∧
      G.complexity G.IsLinked = ρ then
    (2 ^ G.links.length * (G.links.length.factorial : ℝ≥0∞) * ∏ i, ((G.fresh i).factorial : ℝ≥0∞))⁻¹ *
      G.historyIntegral ε (T / L) g else 0

/-! ### The published results -/

/-- **The truncated evolution on one slab**, [O, Section 3.1] from Deng, Hani, Ma, arXiv:2408.07818v3, Definition 4.3
and Proposition 4.5. For almost every configuration the motion exists and no two incoming contacts happen at the same time. The
flow maps are measurable, and preimages of null sets are null sets.

Simultaneous contacts are excluded in [O, Section 3.1]. The last part is a consequence of the source, not its wording. It
follows from (4.4) of Deng, Hani, Ma, and also from the proof of (5) in their Appendix A, where the space is a countable
union of open sets on which the flow map is injective and preserves the volume. From (4.4): the transport operator
`S(t) h (z) = ∑_{H(t) z' = z} h(z')` preserves the integral. For the indicator `h` of the preimage of a null set `N`, the
function `S(t) h` vanishes outside `N`. The flow map itself does not preserve Lebesgue measure: two particles that overlap
at the start and separate at a time `t` have the same final state as two particles that collide at time `t`. -/
def TruncatedFlowRegular : Prop :=
  ∀ (ε τ : ℝ) (Λ Γ N : ℕ), 0 < ε → 0 < τ →
    (∀ᵐ z : Fin N → Phase, ∃ Z, IsSphereMotion ε τ (slabRule ε τ Λ Γ) z Z ∧
      ∀ t ∈ Icc 0 τ, ∀ i j k l, IsIncomingContact ε Z t i j → IsIncomingContact ε Z t k l →
        (k = i ∧ l = j) ∨ (k = j ∧ l = i)) ∧
    ∀ t ∈ Icc 0 τ, AEMeasurable (fun z : Fin N → Phase => sphereDynamics ε τ (slabRule ε τ Λ Γ) N z t) ∧
      (volume : Measure (Fin N → Phase)).map (fun z => sphereDynamics ε τ (slabRule ε τ Λ Γ) N z t) ≪ volume

/-- **[O, Lemma 4.1], (4.2) and (4.3).** For almost every configuration exactly one partition has the summand one in
(4.2), and the evolution is the juxtaposition of the autonomous evolutions of its classes. -/
def AutonomousPartition : Prop :=
  ∀ Q : Slab, 0 < Q.ε → 0 < Q.τ → ∀ (V : Type) [Finite V], ∀ᵐ X ∂(phaseVolume V),
    ∃ 𝒞 : Setoid V, Q.IsAutonomous 𝒞 X ∧ (∀ 𝒞', Q.IsAutonomous 𝒞' X → 𝒞' = 𝒞) ∧
      ∀ t ∈ Icc 0 Q.τ, ∀ l, Q.clusterFlow 𝒞 X t l = Q.flow X t l

/-- The Gaussian norm `∑_a sup_{|x - a| ≤ 1, v} e^{b|v|²} |g(x, v)|` of [O, (1.1)] is at most `B`. -/
def HasGaussianBound (b B : ℝ) (g : Phase → ℝ) : Prop :=
  ∃ S : (Fin 3 → ℤ) → ℝ, (∀ a, 0 ≤ S a) ∧ HasSum S B ∧
    ∀ (a : Fin 3 → ℤ) (x v : Vec3), norm3 (sub3 x fun k => (a k : ℝ)) ≤ 1 →
      |g (x, v)| ≤ S a * Real.exp (-(b * normSq3 v))

/-- The exponent `β_i = (1 - i / (10 L)) β / 2` of [O, (3.2)]. -/
noncomputable def slabExponent (β : ℝ) (L i : ℕ) : ℝ := (1 - i / (10 * L)) * (β / 2)

/-- The exponent `θ_i = (1 - i / (10 L)) 3^{-11}` of [O, (3.2)]. -/
noncomputable def slabGain (L i : ℕ) : ℝ := (1 - i / (10 * L)) * (1 / 3 ^ 11)

/-- **[O, Lemma 3.1], (3.3)**: `sup_t ‖f_t‖_{Bol,β} < ∞`, without the bound of the gradient. -/
def KineticEnvelope : Prop :=
  ∀ (β T : ℝ) (f₀ : Vec3 → Vec3 → ℝ) (f : ℝ → Vec3 → Vec3 → ℝ), IsRegularBoltzmannFlow β T f₀ f →
    ∃ B : ℝ, ∀ t ∈ Icc 0 T, HasGaussianBound β B fun z => f t z.1 z.2

/-- **[O, Proposition 4.5]**, first half of (4.16): the independent factors have density representatives with
`‖g_i - f_{iτ}‖_{Bol,β_i} ≤ ε^{θ_i}`. -/
def IndependentFactors : Prop :=
  ∀ (β T : ℝ) (f₀ : Vec3 → Vec3 → ℝ) (f : ℝ → Vec3 → Vec3 → ℝ), IsRegularBoltzmannFlow β T f₀ f →
    ∀ᶠ Γ : ℕ in atTop, ∀ᶠ L : ℕ in atTop, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioc 0 ε₀,
      ∃ g : ℕ → Phase → ℝ, IsIndependentFamily ε T f₀ Γ L g ∧ ∀ i ≤ L,
        HasGaussianBound (slabExponent β L i) (ε ^ slabGain L i) fun z => g i z - f (i * (T / L)) z.1 z.2

/-- **[O, Proposition 2.1 (i), (ii)]**: the bounds (2.3), (2.5), (2.6) of the initial cumulants. The last one is the form
(5.3). -/
def InitialCumulants : Prop :=
  ∀ (β T : ℝ) (f₀ : Vec3 → Vec3 → ℝ) (f : ℝ → Vec3 → Vec3 → ℝ), IsRegularBoltzmannFlow β T f₀ f →
    ∃ (C : ℕ) (ε₀ : ℝ) (c : ℝ → ∀ h : ℕ, (Fin h → Phase) → ℝ), 0 < ε₀ ∧
      (∀ ε ∈ Ioc 0 ε₀, IsInitialCumulant ε f₀ (c ε) ∧
        (∀ z, 0 ≤ c ε 1 z ∧ c ε 1 z ≤ f₀ (z 0).1 (z 0).2) ∧
        ∀ h, 2 ≤ h → ∀ z, |c ε h z| ≤ ((C * h : ℕ) : ℝ) ^ (C * h) * (∏ k, f₀ (z k).1 (z k).2) *
          treeSum (linkKernel ε (ε ^ (1 / 81 : ℝ))) z) ∧
      ∀ h D : ℕ, 2 ≤ h → ∃ R : ℝ, 0 ≤ R ∧ ∀ ε ∈ Ioc 0 ε₀, ∀ z,
        |c ε h z| ≤ R * (∏ k, f₀ (z k).1 (z k).2) * treeSum (linkKernel (R * ε) (ε ^ D)) z

/-- **[O, (4.24)]**, the bound `‖ℰ_{i+1} F̂_i‖ ≤ e^{-c Λ_{i+1}}` of the stopped sum in the proof of [O, Lemma 4.8], for the
unmarked hierarchy and at most `A_{i+1} / 2` roots. -/
def StoppedSumBound : Prop :=
  ∀ (β T : ℝ) (f₀ : Vec3 → Vec3 → ℝ) (f : ℝ → Vec3 → Vec3 → ℝ), IsRegularBoltzmannFlow β T f₀ f →
    ∀ᶠ Γ : ℕ in atTop, ∀ᶠ L : ℕ in atTop, ∀ i < L, ∃ c ε₀ : ℝ, 0 < c ∧ 0 < ε₀ ∧ ∀ ε ∈ Ioc 0 ε₀,
      ∀ (V : Type) [Finite V], 2 * Nat.card V ≤ rootCap ε L (i + 1) →
        ∀ φ : (V → Phase) → ℝ, Measurable φ → (∀ y, |φ y| ≤ 1) →
          |stoppedRetained ε T f₀ Γ L i V φ| ≤ Real.exp (-(c * sizeCap ε L (i + 1)))

/-- **[O, Theorem 3.3 (a)], (3.10), with the modification [O, Lemma 3.4 (iii)]** for the `r` designated roots, which all
continue to time zero. This joins two printed statements; no single formula of the source states it. The source adds `r` dummy
lines. Here the designated roots are left out of condition (iv), and the factor `ε^{-rυ}` is paid instead.

For birth inputs with a common Gaussian bound, the sum of the positive integrals of the histories
with `n` atoms and complexity `ρ` is at most `C^n τ^{n/10} ε^{c ρ} |log ε|^{C₁ ρ}`, times `ε^{-rυ}` for the `r` dummy lines.
The base `C` does not depend on `L`; it also covers the two orders of the lines at an atom. The dummy lines change the
complexity by a bounded number, which is covered by the constants. -/
def CoarseHistoryBound : Prop :=
  ∀ (β T : ℝ) (f₀ : Vec3 → Vec3 → ℝ) (f : ℝ → Vec3 → Vec3 → ℝ), IsRegularBoltzmannFlow β T f₀ f →
    ∀ b B : ℝ, 0 < b → ∀ᶠ Γ : ℕ in atTop, ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℕ in atTop, ∀ r : ℕ, ∃ c C₁ ε₀ : ℝ,
      0 < c ∧ 0 ≤ C₁ ∧ 0 < ε₀ ∧ ∀ ε ∈ Ioc 0 ε₀, ∀ g : Fin L → Phase → ℝ≥0∞, Proofs.Kinetic.IsBirthFamily b B g →
        ∀ n ρ : ℕ, historySum ε T Γ L r n ρ g ≤
          ENNReal.ofReal (C₁ * (C ^ n * (T / L) ^ (n / 10 : ℝ)) * (ε ^ (c * ρ) * |Real.log ε| ^ (C₁ * ρ)) *
            ε ^ (-(r / 81 : ℝ)))

end

end HardSphereFluctuations
