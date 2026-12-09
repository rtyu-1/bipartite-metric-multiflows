import Multiflow.Model.Networks.DoubleCliqueModel

/-! Adjoin unit-capacity edges with specified terminal endpoints, retaining
all old edge identities, vertices and terminal names. -/
namespace Multiflow.DoubleClique.Vanetik

variable {n m k : ℕ}

def withTerminalEdges (G : Network n m) (ends : Fin k → Terminal n m × Terminal n m) :
    Network n m where
  nV := G.nV
  nE := G.nE+k
  edge := Fin.addCases G.edge (fun i => (G.terminal (ends i).1,G.terminal (ends i).2))
  terminal := G.terminal
  terminal_injective := G.terminal_injective

def withUnitCapacity (G : Network n m) (c : Fin G.nE → ℕ) (k : ℕ) : Fin (G.nE+k) → ℕ :=
  Fin.addCases c (fun _ => 1)

@[simp] theorem withTerminalEdges_old (G : Network n m) (ends : Fin k → Terminal n m × Terminal n m)
    (e : Fin G.nE) : (withTerminalEdges G ends).edge (e.castAdd k) = G.edge e := by simp [withTerminalEdges]

@[simp] theorem withTerminalEdges_new (G : Network n m) (ends : Fin k → Terminal n m × Terminal n m)
    (i : Fin k) : (withTerminalEdges G ends).edge (i.natAdd G.nE) =
      (G.terminal (ends i).1,G.terminal (ends i).2) := by simp [withTerminalEdges]

@[simp] theorem withUnitCapacity_old (G : Network n m) (c : Fin G.nE → ℕ) (e : Fin G.nE) :
    withUnitCapacity G c k (e.castAdd k) = c e := Fin.addCases_left ..

@[simp] theorem withUnitCapacity_new (G : Network n m) (c : Fin G.nE → ℕ) (i : Fin k) :
    withUnitCapacity G c k (i.natAdd G.nE) = 1 := Fin.addCases_right ..

end Multiflow.DoubleClique.Vanetik
