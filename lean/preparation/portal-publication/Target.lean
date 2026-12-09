import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open SimpleGraph
open Classical
open scoped BigOperators

/-- A finite simple undirected tree, with its actual finite vertex type. -/
structure GurvichKrncVyalyi.Host where
  Vertex : Type
  fintype : Fintype Vertex
  graph : SimpleGraph Vertex
  tree : graph.IsTree

/-- New vertices are indexed by root, root occurrence, and distance minus one. -/
abbrev GurvichKrncVyalyi.ExtensionVertex {V : Type} (m : V → ℕ) (l : ℕ) :=
  V ⊕ (Σ v : V, Fin (m v) × Fin l)

/-- The ordinary extension has exactly `m v` arms of `l` edges at each `v`. -/
def GurvichKrncVyalyi.extensionGraph {V : Type} (H : SimpleGraph V) (m : V → ℕ) (l : ℕ) :
    SimpleGraph (GurvichKrncVyalyi.ExtensionVertex m l) where
  Adj x y := match x, y with
    | .inl v, .inl w => H.Adj v w
    | .inl v, .inr a => v = a.1 ∧ a.2.2.val = 0
    | .inr a, .inl v => v = a.1 ∧ a.2.2.val = 0
    | .inr a, .inr b =>
        a.1 = b.1 ∧ a.2.1.val = b.2.1.val ∧
          (a.2.2.val + 1 = b.2.2.val ∨ b.2.2.val + 1 = a.2.2.val)
  symm.symm := by
    intro x y h
    cases x <;> cases y
    · exact h.symm
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
  loopless.irrefl := by
    intro x
    cases x with
    | inl v => exact H.irrefl
    | inr a => simp only [and_self, not_and, not_or]; omega

/-- An extension of this particular copy, with all arms present simultaneously. -/
def GurvichKrncVyalyi.HasExtension {V W : Type} {H : SimpleGraph V} {G : SimpleGraph W}
    (m : V → ℕ) (l : ℕ) (c : Copy H G) : Prop :=
  ∃ e : Copy (GurvichKrncVyalyi.extensionGraph H m l) G, ∀ v, e (.inl v) = c v

/-- Containment coincides with the original host, including adjacency. -/
def GurvichKrncVyalyi.Coincides {G S : GurvichKrncVyalyi.Host} (i : Copy G.graph S.graph) : Prop :=
  Function.Surjective i ∧ ∀ x y, S.graph.Adj (i x) (i y) → G.graph.Adj x y

/-- A growth minimizes the total edge count among all finite containing trees
realizing the extension of the specified copy. -/
def GurvichKrncVyalyi.MinimumGrowth {V : Type} {H : SimpleGraph V} (m : V → ℕ) (l : ℕ)
    {G : GurvichKrncVyalyi.Host} (c : Copy H G.graph) {S : GurvichKrncVyalyi.Host} (i : Copy G.graph S.graph) : Prop :=
  GurvichKrncVyalyi.HasExtension m l (i.comp c) ∧
    ∀ (R : GurvichKrncVyalyi.Host) (j : Copy G.graph R.graph), GurvichKrncVyalyi.HasExtension m l (j.comp c) →
      Nat.card S.graph.edgeSet ≤ Nat.card R.graph.edgeSet

/-- Deadness quantifies over every minimum growth, with its containing map. -/
def GurvichKrncVyalyi.Dead {V : Type} {H : SimpleGraph V} (m : V → ℕ) (l : ℕ)
    {G : GurvichKrncVyalyi.Host} (c : Copy H G.graph) : Prop :=
  ∀ (S : GurvichKrncVyalyi.Host) (i : Copy G.graph S.graph), GurvichKrncVyalyi.MinimumGrowth m l c i → GurvichKrncVyalyi.Coincides i

/-- A confining host admits a copy and kills all copies and multiplicity placements. -/
def GurvichKrncVyalyi.Confining {V : Type} (H : SimpleGraph V) (m : V → ℕ) (l : ℕ) (S : GurvichKrncVyalyi.Host) : Prop :=
  Nonempty (Copy H S.graph) ∧ ∀ c : Copy H S.graph, GurvichKrncVyalyi.Dead m l c

/-- Total confinement preserves each arbitrary initial finite tree by a copy. -/
def GurvichKrncVyalyi.TotallyConfined {V : Type} (H : SimpleGraph V) (m : V → ℕ) (l : ℕ) : Prop :=
  ∀ (T : GurvichKrncVyalyi.Host), Nonempty (Copy H T.graph) →
    ∃ S : GurvichKrncVyalyi.Host, Nonempty (Copy T.graph S.graph) ∧ GurvichKrncVyalyi.Confining H m l S

/-- The full ordinary-amoeba Conjecture 1, including zero length and multiplicities. -/
def wishpool_target_prop : Prop :=
  ∀ (V : Type) [Fintype V] (H : SimpleGraph V) (_hH : H.IsTree) (m : V → ℕ) (l : ℕ),
    (∑ v, m v) + 2 < H.maxDegree → GurvichKrncVyalyi.TotallyConfined H m l
