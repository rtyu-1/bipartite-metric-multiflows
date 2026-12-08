import Multiflow.Existence.InternalEdges.DoubleCliqueCutSearch
import Multiflow.Algorithm.UnitReduction.DoubleCliquePhysicalForks
import Multiflow.Existence.Reductions.DoubleCliqueCoreConnectivity

/-! Decide the next cleanup action on a graph whose live edges have been
retained physically. Select a loop, flood from one ordinary vertex and
return an actual separating side, or certify that the component is clean. -/
namespace Multiflow.DoubleClique.Island.CleanupScan
open CutParity CutSearch NoSleeves
open Multiflow.DegreeFour (Reach)
variable {n m : ℕ} (G : Network n m)

def vertices : List (Fin G.nV) :=
  (List.finRange G.nV).filter fun v => decide (∀ t, v ≠ G.terminal t)

theorem mem_vertices (v : Fin G.nV) : v ∈ vertices G ↔ Ordinary G v := by
  simp [vertices,Ordinary]

def side (base x : Fin G.nV) : Bool := decide (x ∈ component G [] base)

private theorem stable (base : Fin G.nV) (e : Fin G.nE) (ord : IsOrdinaryEdge G e) :
    side G base (G.edge e).1 = side G base (G.edge e).2 := by
  unfold side
  exact decide_eq_decide.mpr (crosses_no_uncut G [] base e ord (by simp))

private theorem reachable (base v : Fin G.nV) (c : Fin G.nE → ℕ) (live : ∀ e, 0 < c e)
    (mem : v ∈ component G [] base) :
    Reach G.edge (fun e => 0 < c e ∧ IsOrdinaryEdge G e) base v := by
  classical
  let P (e : Fin G.nE) := 0 < c e ∧ IsOrdinaryEdge G e
  let col (x : Fin G.nV) := decide (Reach G.edge P base x)
  have eq := stays_on_side G [] base col (fun e _ ord => by
    have edge := Reach.edge (edge:=G.edge) (allowed:=P) e ⟨live e,ord⟩
    exact decide_eq_decide.mpr ⟨fun h => h.trans edge,fun h => h.trans edge.symm⟩) v mem
  have yes : col base = true := by simp [col,Reach.refl]
  exact of_decide_eq_true (eq.trans yes)

inductive Stage (c : Fin G.nE → ℕ)
  | loop (e : Fin G.nE) (same : (G.edge e).1 = (G.edge e).2)
  | separate (base outside : Fin G.nV) (baseOrd : Ordinary G base) (outOrd : Ordinary G outside)
      (away : outside ∉ component G [] base)
  | ready (loops : PhysicalForks.Loopless G c) (connected : Connected c)

def scan (c : Fin G.nE → ℕ) (live : ∀ e, 0 < c e) : Stage G c := by
  let loopTest (e : Fin G.nE) := (G.edge e).1 == (G.edge e).2
  match hit : (List.finRange G.nE).find? loopTest with
  | some e =>
    have yes : loopTest e = true := List.find?_some hit
    exact .loop e (beq_iff_eq.mp yes)
  | none =>
    have loops : PhysicalForks.Loopless G c := by
      intro v e _ eq
      exact List.find?_eq_none.mp hit e (List.mem_finRange e) (by simp [loopTest,eq])
    match list : vertices G with
    | [] =>
      exact .ready loops (fun u _ ou _ => False.elim (by
        have := (mem_vertices G u).mpr ou
        simp [list] at this))
    | base :: xs =>
      have ob := (mem_vertices G base).mp (by simp [list])
      let nodes := component G [] base
      let outside (v : Fin G.nV) := decide (v ∉ nodes)
      match other : (base :: xs).find? outside with
      | some x =>
        have ox := (mem_vertices G x).mp (list ▸ List.mem_of_find?_eq_some other)
        have yes : outside x = true := List.find?_some other
        exact .separate base x ob ox (of_decide_eq_true yes)
      | none =>
        apply Stage.ready loops
        intro u v ou ov
        have member (a : Fin G.nV) (oa : Ordinary G a) : a ∈ nodes := by
          have mem := (mem_vertices G a).mpr oa
          rw [list] at mem
          have never := List.find?_eq_none.mp other a mem
          exact not_not.mp (fun no => never (decide_eq_true no))
        exact FourValent.to_walk ((reachable G base u c live (member u ou)).symm.trans
          (reachable G base v c live (member v ov)))

theorem separates (base x : Fin G.nV) (ob : Ordinary G base) (ox : Ordinary G x)
    (away : x ∉ component G [] base) :
    (∀ e, IsOrdinaryEdge G e → side G base (G.edge e).1 = side G base (G.edge e).2) ∧
    ∀ b, ∃ v, Ordinary G v ∧ side G base v ≠ b := by
  refine ⟨stable G base,?_⟩
  intro b
  cases b
  · exact ⟨base,ob,by simp [side,base_mem G [] base ob]⟩
  · exact ⟨x,ox,by simp [side,away]⟩

end Multiflow.DoubleClique.Island.CleanupScan
