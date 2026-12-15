-- trureturing-ref: 8eba2237dfd06021ec9ab3377b935d6d476b14f3
import Target
import D5.S3.Combinatorics.Graph.Coloring.DovzhenokDisconnectedRefutation

universe v

open D5.S3.Combinatorics.Graph.Coloring.DovzhenokDisconnectedRefutation

def evolve {C W : Type} {m : ℕ} (F : TotalGraph C W) (e : Fin m ≃ W) :
    DovzhenokColoredGraph (Fin m) (ULift.{v} C) where
  graph := F.graph.comap e
  vertexColor x := ⟨F.vertexColor (e x)⟩
  edgeColor x := ⟨F.edgeColor (Sym2.map e x)⟩

def lowerHost {C : Type} {m : ℕ} (G : DovzhenokColoredGraph (Fin m) (ULift.{v} C)) :
    TotalGraph C (Fin m) where
  graph := G.graph
  vertexColor x := (G.vertexColor x).down
  edgeColor x := (G.edgeColor x).down

lemma copyTest {C W : Type} {m n : ℕ} (F : TotalGraph C W) (e : Fin m ≃ W)
    (G : DovzhenokColoredGraph (Fin n) (ULift.{v} C)) (S : G.graph.Subgraph) :
    IsCopy F (lowerHost G) S ↔
      dovzhenokColorIsomorphic (evolve F e) (dovzhenokColoredSubgraph G S) := by
  let q := SimpleGraph.Iso.comap e F.graph
  constructor
  · rintro ⟨f,a,b⟩
    exact ⟨q.trans f,fun x => congrArg ULift.up (a (e x)),
      fun x y h => congrArg ULift.up (b (e x) (e y) h)⟩
  · rintro ⟨f,a,b⟩
    refine ⟨q.symm.trans f,?_,?_⟩
    · intro x
      have eq : (G.vertexColor (f (e.symm x)).val).down = F.vertexColor (e (e.symm x)) :=
        congrArg ULift.down (a _)
      rwa [e.apply_symm_apply] at eq
    · intro x y h
      have t : (evolve.{v} F e).graph.Adj (e.symm x) (e.symm y) :=
        by
          change F.graph.Adj (e (e.symm x)) (e (e.symm y))
          simpa using h
      have eq : (G.edgeColor s((f (e.symm x)).val,(f (e.symm y)).val)).down =
          F.edgeColor s(e (e.symm x),e (e.symm y)) := congrArg ULift.down (b _ _ t)
      rwa [e.apply_symm_apply,e.apply_symm_apply] at eq

lemma countTest {C W : Type} {m n : ℕ} (F : TotalGraph C W) (e : Fin m ≃ W)
    (G : DovzhenokColoredGraph (Fin n) (ULift.{v} C)) (x : Fin n) :
    copyDegree F (lowerHost G) x = dovzhenokPatternDegree (evolve F e) G x := by
  apply Nat.card_congr
  exact ⟨fun s => ⟨s.val,s.property.2,(copyTest F e G s.val).mp s.property.1⟩,
    fun s => ⟨s.val,(copyTest F e G s.val).mpr s.property.2,s.property.1⟩,
    fun _ => rfl,fun _ => rfl⟩

lemma transferDov (h : wishpool_target_prop.{v}) : claim := by
  intro C hc W inst F size disc edges
  let e := (Fintype.equivFin W).symm
  let q := SimpleGraph.Iso.comap e F.graph
  have cnt := Nat.card_congr q.mapEdgeSet
  obtain ⟨o,G,inj,sep⟩ := h (ULift.{v} C) inferInstance _ (evolve F e) size
    (fun t => disc (q.connected_iff.mp t)) (cnt.symm ▸ edges)
  refine ⟨fun i => ⟨o i,lowerHost (G i)⟩,?_,?_⟩
  · intro i
    change Function.Injective (copyDegree F (lowerHost (G i)))
    rw [funext (countTest F e (G i))]
    exact inj i
  · intro i j ne iso
    obtain ⟨f,a,b⟩ := iso
    exact sep i j ne ⟨f,fun x => congrArg ULift.up (a x),
      fun x y hxy => congrArg ULift.up (b x y hxy)⟩

theorem wishpool_disproof : ¬ wishpool_target_prop.{v} :=
  fun h => D5.S3.Combinatorics.Graph.Coloring.DovzhenokDisconnectedRefutation.result (transferDov h)
