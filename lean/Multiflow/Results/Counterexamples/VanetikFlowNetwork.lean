import Multiflow.Model.Networks.DoubleCliqueModel
import Mathlib.Data.Matrix.Notation

/-! The seven unit supply edges in the example following Vanetik's Claim 3.2.
The two edges from the central vertex to the first red terminal have distinct IDs. -/
namespace Multiflow.DoubleClique.Vanetik

abbrev a1 : Terminal 3 3 := .inl 0
abbrev a2 : Terminal 3 3 := .inl 1
abbrev a3 : Terminal 3 3 := .inl 2
abbrev b1 : Terminal 3 3 := .inr 0
abbrev b2 : Terminal 3 3 := .inr 1
abbrev b3 : Terminal 3 3 := .inr 2

def site : Terminal 3 3 → Fin 7
  | .inl i => ⟨i.val, by omega⟩
  | .inr j => ⟨3+j.val, by omega⟩

def ends : Fin 7 → Fin 7 × Fin 7 :=
  ![(6,0), (6,0), (6,3), (6,4), (4,1), (1,5), (5,2)]

def graph : Network 3 3 where
  nV := 7
  nE := 7
  edge := ends
  terminal := site
  terminal_injective := by
    change ∀ x y : Terminal 3 3, site x = site y → x = y
    decide

def capacity (_ : Fin graph.nE) : ℕ := 1

end Multiflow.DoubleClique.Vanetik
