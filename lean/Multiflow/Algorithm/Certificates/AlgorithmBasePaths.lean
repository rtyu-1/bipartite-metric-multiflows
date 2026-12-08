import Multiflow.Algorithm.Certificates.AlgorithmBase

/-! Realization of the terminal-spoke path coordinates as simple paths in
the actual five-terminal multigraph. The projection retains every old
edge identity, including parallel copies. -/
namespace Multiflow.AlgorithmBase
open Gamma
variable {G : Instance}

abbrev Spoke := Bool × Fin 3
abbrev Vertex (G : Instance) := Fin G.nV ⊕ Fin 5
abbrev Edge (G : Instance) := Fin G.nE ⊕ Spoke

def coreSteps : FreeRoute G → List (Fin G.nE × Fin G.nV)
  | .same r => r.steps
  | .cross r => r.steps

def site (G : Instance) (a : Spoke) := G.terminal a.1 a.2
def outer (Q : Query G) (a : Spoke) : Vertex G := .inr (boundary Q.missing a.1 a.2)
def oldStep (p : Fin G.nE × Fin G.nV) : Edge G × Vertex G := (.inl p.1,.inl p.2)

def physicalSteps (Q : Query G) (r : FreeRoute G) : List (Edge G × Vertex G) :=
  (.inr (leftSpoke r),.inl (site G (leftSpoke r)))::
    (coreSteps r).map oldStep++[(.inr (rightSpoke r),outer Q (rightSpoke r))]

def Walks (Q : Query G) (u : Vertex G) : List (Edge G × Vertex G) → Vertex G → Prop
  | [],v => u=v
  | (e,x)::rest,v => (Q.edge e=(u,x) ∨ Q.edge e=(x,u)) ∧ Walks Q x rest v

private theorem walk_spoke (Q : Query G) (a : Spoke) (u : Fin G.nV) (ss : List (Fin G.nE × Fin G.nV))
    (walk : G.WalksTo u ss (site G a)) :
    Walks Q (.inl u) (ss.map oldStep++[(.inr a,outer Q a)]) (outer Q a) := by
  induction ss generalizing u with
  | nil =>
    change u=site G a at walk
    subst u
    exact ⟨Or.inl (by cases a;rfl),rfl⟩
  | cons x rest ih =>
    obtain ⟨e,v⟩ := x
    obtain ⟨h,hw⟩ := walk
    refine ⟨?_,ih _ hw⟩
    rcases h with h|h
    · left; simp [Query.edge,oldStep,h]
    · right; simp [Query.edge,oldStep,h]

theorem physical_walk (Q : Query G) (r : FreeRoute G) :
    Walks Q (outer Q (leftSpoke r)) (physicalSteps Q r) (outer Q (rightSpoke r)) := by
  refine ⟨Or.inr ?_,walk_spoke Q _ _ _ ?_⟩
  · cases e : leftSpoke r with | mk b i => rfl
  · cases r with
    | same p => exact p.walksTo
    | cross p => exact p.walksTo

theorem physical_simple (Q : Query G) (r : FreeRoute G) (valid : 0<reward Q.missing r) :
    (outer Q (leftSpoke r)::(physicalSteps Q r).map Prod.snd).Nodup := by
  let core := site G (leftSpoke r)::(coreSteps r).map Prod.snd
  have simple : core.Nodup := by cases r with | same p => exact p.simple | cross p => exact p.simple
  have termNe : outer Q (leftSpoke r)≠outer Q (rightSpoke r) := by
    intro h
    have eq := Sum.inr.inj h
    simp only [reward,distance,eq,if_true,lt_self_iff_false] at valid
  have disjoint (a : Spoke) : outer Q a∉core.map (Sum.inl : Fin G.nV → Vertex G) := by
    simp [outer]
  have middle := simple.map (Sum.inl_injective (β:=Fin 5))
  have rev : (core.map (Sum.inl : Fin G.nV → Vertex G)++[outer Q (rightSpoke r)]).Nodup :=
    List.nodup_append.mpr ⟨middle,by simp,by simpa [List.disjoint_left] using disjoint (rightSpoke r)⟩
  have nodes : (physicalSteps Q r).map Prod.snd=core.map (Sum.inl : Fin G.nV → Vertex G)++[outer Q (rightSpoke r)] := by
    simp [physicalSteps,core,oldStep,List.map_map,Function.comp_def]
  rw [nodes,List.nodup_cons]
  exact ⟨by simp [disjoint,termNe],rev⟩

theorem physical_uses_core (Q : Query G) (r : FreeRoute G) (e : Fin G.nE) :
    Sum.inl e ∈ (physicalSteps Q r).map Prod.fst ↔ r.uses e := by
  cases r <;> simp [physicalSteps,coreSteps,FreeRoute.uses,Route.uses,oldStep,List.map_map,
    Function.comp_def,List.contains_iff_mem]

theorem physical_uses_spoke (Q : Query G) (r : FreeRoute G) (b : Bool) (i : Fin 3) :
    Sum.inr (b,i) ∈ (physicalSteps Q r).map Prod.fst ↔ hits r b i := by
  simp [physicalSteps,oldStep,List.map_map,Function.comp_def,hits]
  tauto

end Multiflow.AlgorithmBase
