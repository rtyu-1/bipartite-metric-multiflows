import Multiflow.Algorithm.TerminalCuts.DoubleCliqueActiveTerminalRoutes
import Multiflow.Model.Duality.DoubleCliquePrice

/-! Restore the vertices of compact routes with the saved index table.
One scan emits the physical steps together with their operation charge. -/
namespace Multiflow.DoubleClique.Island.ActiveTerminals.View

open GeneratorAssembly
open AlgorithmArithmeticSparse (Work)
variable {n m : ℕ} {G : Network n m} (T : View G)

private def physicalSteps : List (Fin G.nE × Fin T.size) → Work (List (Fin G.nE × Fin G.nV))
  | [] => ⟨[],0⟩
  | (e,v)::xs =>
    let tail := physicalSteps xs
    ⟨(e,T.vertex v)::tail.value,tail.ops+3⟩

private theorem physicalSteps_spec (xs : List (Fin G.nE × Fin T.size)) :
    (T.physicalSteps xs).value = xs.map (fun s => (s.1,T.vertex s.2)) ∧
    (T.physicalSteps xs).ops = 3*xs.length := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons s xs ih =>
    obtain ⟨e,v⟩ := s
    exact ⟨congrArg (List.cons (e,T.vertex v)) ih.1,by
      simp only [physicalSteps,ih.2,List.length_cons,Nat.mul_succ]⟩

private def physicalRoute (p : Route T.graph) : Work (Route G) := by
  let steps := T.physicalSteps p.steps
  have eq : steps.value=(T.route p).steps := (T.physicalSteps_spec p.steps).1
  let route : Route G := {
    src := T.tag p.src
    dst := T.tag p.dst
    distinct := (T.route p).distinct
    steps := steps.value
    walksTo := by rw [eq]; exact (T.route p).walksTo
    simple := by rw [eq]; exact (T.route p).simple
    interior := by rw [eq]; exact (T.route p).interior }
  exact ⟨route,steps.ops+8⟩

private theorem route_value (p : Route T.graph) : (T.physicalRoute p).value=T.route p := by
  have steps : (T.physicalSteps p.steps).value=(T.route p).steps := (T.physicalSteps_spec _).1
  cases r : T.route p with
  | mk a b ne xs walk nd inner =>
    have src := (T.ends p).1
    have dst := (T.ends p).2
    rw [r] at steps src dst
    change a = T.tag p.src at src
    change b = T.tag p.dst at dst
    change (T.physicalSteps p.steps).value=xs at steps
    subst a
    subst b
    subst xs
    rfl

/-- Restoring a row reads two terminal tags and maps only the listed steps.
All edges already have their original numbers. -/
def restoreWithWork : Counts T.graph → Work (Counts G)
  | [] => ⟨[],0⟩
  | (p,w)::xs =>
    let r := T.physicalRoute p
    let tail := restoreWithWork xs
    ⟨(r.value,w)::tail.value,r.ops+tail.ops⟩

theorem restoreWithWork_spec (xs : Counts T.graph) :
    (T.restoreWithWork xs).value=T.counts xs ∧
    (T.restoreWithWork xs).ops≤(3*G.nE+8)*xs.length := by
  induction xs with
  | nil => exact ⟨rfl,by simp [restoreWithWork]⟩
  | cons s xs ih =>
    obtain ⟨p,w⟩ := s
    have len : p.steps.length≤G.nE := by
      simpa using (edges_nodup _ p.walksTo p.simple).length_le_card
    refine ⟨congrArg₂ List.cons (congrArg (fun r => (r,w)) (T.route_value p)) ih.1,?_⟩
    change (T.physicalSteps p.steps).ops+8+(T.restoreWithWork xs).ops≤(3*G.nE+8)*(xs.length+1)
    rw [(T.physicalSteps_spec p.steps).2,Nat.mul_succ]
    omega

end Multiflow.DoubleClique.Island.ActiveTerminals.View
