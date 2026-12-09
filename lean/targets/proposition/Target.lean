import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Subgraph

universe u v w

/-- Only the values of `edgeColor` on graph edges enter the definitions below. -/
structure DovzhenokColoredGraph (V : Type u) (C : Type v) where
  graph : SimpleGraph V
  vertexColor : V → C
  edgeColor : Sym2 V → C

def dovzhenokColorIsomorphic {V : Type u} {W : Type w} {C : Type v}
    (F : DovzhenokColoredGraph V C) (G : DovzhenokColoredGraph W C) : Prop :=
  ∃ e : F.graph ≃g G.graph,
    (∀ x, G.vertexColor (e x) = F.vertexColor x) ∧
    (∀ x y, F.graph.Adj x y → G.edgeColor s(e x, e y) = F.edgeColor s(x, y))

def dovzhenokColoredSubgraph {V : Type u} {C : Type v}
    (G : DovzhenokColoredGraph V C) (S : G.graph.Subgraph) :
    DovzhenokColoredGraph S.verts C where
  graph := S.coe
  vertexColor x := G.vertexColor x.val
  edgeColor := G.edgeColor ∘ Sym2.map Subtype.val

/-- The degree counts subgraphs containing `x`, with colors inherited from `G`. -/
noncomputable def dovzhenokPatternDegree {C : Type v} {m n : ℕ}
    (F : DovzhenokColoredGraph (Fin m) C) (G : DovzhenokColoredGraph (Fin n) C)
    (x : Fin n) : ℕ :=
  Nat.card {S : G.graph.Subgraph //
    x ∈ S.verts ∧ dovzhenokColorIsomorphic F (dovzhenokColoredSubgraph G S)}

/-- Dovzhenok, Problem 1(2), the proposed sufficient condition for disconnected patterns. -/
def wishpool_target_prop : Prop :=
  ∀ (C : Type v), Nonempty C → ∀ (m : ℕ) (F : DovzhenokColoredGraph (Fin m) C),
    3 ≤ m → ¬ F.graph.Connected → 2 ≤ Nat.card F.graph.edgeSet →
      ∃ (order : ℕ → ℕ) (G : (i : ℕ) → DovzhenokColoredGraph (Fin (order i)) C),
        (∀ i, Function.Injective (dovzhenokPatternDegree F (G i))) ∧
        (∀ i j, i ≠ j → ¬ dovzhenokColorIsomorphic (G i) (G j))
