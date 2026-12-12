-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.Combinatorics.Graph.Coloring.DovzhenokDisconnectedRefutation

open D5.S3.Combinatorics.Graph.Coloring.DovzhenokDisconnectedRefutation

private def upstreamHost {C V : Type} (G : DovzhenokColoredGraph V C) : TotalGraph C V :=
  ⟨G.graph, G.vertexColor, G.edgeColor⟩

private def relabelPattern {C V W : Type} (F : TotalGraph C W) (r : V ≃ W) :
    DovzhenokColoredGraph V C where
  graph := F.graph.comap r
  vertexColor := F.vertexColor ∘ r
  edgeColor := F.edgeColor ∘ Sym2.map r

private theorem relabelPatternDegree {C W : Type} {m n : ℕ} (F : TotalGraph C W)
    (r : Fin m ≃ W) (G : DovzhenokColoredGraph (Fin n) C) (x : Fin n) :
    dovzhenokPatternDegree (relabelPattern F r) G x = copyDegree F (upstreamHost G) x := by
  let relabelIso : (relabelPattern F r).graph ≃g F.graph := SimpleGraph.Iso.comap r F.graph
  have sameCopy (S : G.graph.Subgraph) :
      dovzhenokColorIsomorphic (relabelPattern F r) (dovzhenokColoredSubgraph G S) ↔
        IsCopy F (upstreamHost G) S := by
    constructor
    · rintro ⟨copy, vertex, edge⟩
      refine ⟨relabelIso.symm.trans copy, ?_, ?_⟩
      · intro v
        have h := vertex (relabelIso.symm v)
        change G.vertexColor (copy (relabelIso.symm v)).val =
          F.vertexColor (relabelIso (relabelIso.symm v)) at h
        simpa only [RelIso.apply_symm_apply] using h
      · intro v w adj
        have adj' := relabelIso.symm.map_adj_iff.mpr adj
        have h := edge (relabelIso.symm v) (relabelIso.symm w) adj'
        change G.edgeColor s((copy (relabelIso.symm v)).val, (copy (relabelIso.symm w)).val) =
          F.edgeColor s(relabelIso (relabelIso.symm v), relabelIso (relabelIso.symm w)) at h
        simpa only [RelIso.apply_symm_apply] using h
    · rintro ⟨copy, vertex, edge⟩
      exact ⟨relabelIso.trans copy, fun v => vertex (relabelIso v),
        fun v w adj => edge (relabelIso v) (relabelIso w) (relabelIso.map_adj_iff.mpr adj)⟩
  unfold dovzhenokPatternDegree copyDegree
  refine Nat.card_congr
    { toFun := fun S => ⟨S.val, (sameCopy S.val).mp S.property.2, S.property.1⟩
      invFun := fun S => ⟨S.val, S.property.2, (sameCopy S.val).mpr S.property.1⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  classical
  intro hTarget
  apply D5.S3.Combinatorics.Graph.Coloring.DovzhenokDisconnectedRefutation.result
  intro C nonempty W _ F hOrder hDisconnected hEdges
  let r := (Fintype.equivFin W).symm
  let pattern := relabelPattern F r
  let relabelIso : pattern.graph ≃g F.graph := SimpleGraph.Iso.comap r F.graph
  have patternDisconnected : ¬pattern.graph.Connected :=
    fun h => hDisconnected (relabelIso.connected_iff.mp h)
  have patternEdges : 2 ≤ Nat.card pattern.graph.edgeSet :=
    (Nat.card_congr relabelIso.mapEdgeSet).symm ▸ hEdges
  obtain ⟨order, G, irregular, distinct⟩ :=
    hTarget C nonempty (Fintype.card W) pattern hOrder patternDisconnected patternEdges
  refine ⟨fun i => ⟨order i, upstreamHost (G i)⟩, ?_, ?_⟩
  · intro i x y equalDegrees
    apply irregular i
    exact (relabelPatternDegree F r (G i) x).trans
      (equalDegrees.trans (relabelPatternDegree F r (G i) y).symm)
  · intro i j different sameColor
    apply distinct i j different
    rcases sameColor with ⟨iso, vertex, edge⟩
    exact ⟨iso, vertex, edge⟩
