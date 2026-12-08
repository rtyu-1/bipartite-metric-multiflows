import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenPortPrices

/-! Read a center port's nearest same-colour root directly from its maximizing
pin. The four possible sites determine that root, including a missing root. -/
namespace Multiflow.DoubleClique.Island.Frozen.PortPrices
open PortGeometry CutParity CutParity.Recovery
open private color nearest from Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenPortPrices
open private labels from Multiflow.Algorithm.TerminalCuts.DoubleCliquePooledRoutes
variable {n m : Nat} {G : Network n m}

private def candidate (p : Site n m) (b : Bool) : Option (Terminal n m) :=
  match p with
  | .center => none
  | .left i => if b then none else some (.inl i)
  | .right j => if b then some (.inr j) else none
  | .midpoint i j => if b then some (.inr j) else some (.inl i)

private theorem uniqueCandidate (p : Site n m) (b : Bool) (t : Terminal n m) :
    (terminalBlue t=b ∧ siteDist (natural t) p<2) ↔ candidate p b=some t := by
  cases b <;> cases p <;> cases t <;>
    simp [candidate,terminalBlue,natural,siteDist,leftPrice,rightPrice,eq_comm] <;>
    split_ifs <;> simp_all [eq_comm]

private theorem nearest_direct (f : Pinned G) (v : Fin G.nV) (b : Bool) (fallback : Terminal n m) :
    nearest f v b fallback=(candidate (f.val v) b).getD fallback := by
  let ts := labels (n:=n) (m:=m)
  let pick (t : Terminal n m) := decide (terminalBlue t=b ∧ siteDist (natural t) (f.val v)<2)
  have mem (t : Terminal n m) : t∈ts := by cases t <;> simp [ts,labels]
  have same : ts.find? pick=candidate (f.val v) b := by
    cases found : ts.find? pick with
    | some t =>
      have test : terminalBlue t=b ∧ siteDist (natural t) (f.val v)<2 :=
        of_decide_eq_true (show pick t=true from List.find?_some found)
      exact ((uniqueCandidate _ _ _).mp test).symm
    | none =>
      cases sel : candidate (f.val v) b with
      | none => rfl
      | some t =>
        have test := (uniqueCandidate _ _ _).mpr sel
        have no := List.find?_eq_none.mp found t (mem t)
        simp [pick,test] at no
  exact congrArg (fun k => k.getD fallback) same

def directCenter (f : Pinned G) (S : Finset (Fin G.nV)) (fallback : Terminal n m)
    (e : Fin G.nE) (copy : Bool) : Terminal n m :=
  let v := (gates S e).2
  (candidate (f.val v) (color G v copy)).getD fallback

theorem directCenter_eq (f : Pinned G) (S : Finset (Fin G.nV)) (fallback : Terminal n m)
    (e : Fin G.nE) (copy : Bool) : directCenter f S fallback e copy=centerBank f S fallback e copy :=
  (nearest_direct ..).symm

end Multiflow.DoubleClique.Island.Frozen.PortPrices
