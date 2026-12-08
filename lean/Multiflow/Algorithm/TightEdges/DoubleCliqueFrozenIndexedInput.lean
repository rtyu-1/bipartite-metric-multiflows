import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenReaderWork
import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenPinIndex

/-! Expand the submitted physical reports against the already materialized
component index and paid mask. The resulting input has the same individual
row numbering, gates and copy IDs as the canonical transcript. -/
namespace Multiflow.DoubleClique.Island.Frozen
open CutParity WalkTrace FrozenComponentIndex
open private blockRows entry WalkTrace.decode from Multiflow.Algorithm.TightEdgePaths.DoubleCliqueFrozenWalkOptimal
variable {n m : Nat}

abbrev Packed (G : Network n m) := (a : Nat) × Input G a

def indexedInput (B : Instance n m) (I : Index B.G B.c) (flags : Vector Bool B.G.nE)
    (rows : Component B.G B.c → List RawPaths.Record) : Packed B.G :=
  let table := Vector.ofFn (fun i : Fin I.ids.length => (expandRows (rows (I.equiv i))).toArray)
  let data := blockRows B I table
  let count (U : Component B.G B.c) := (data U).size
  let rs := I.rows count
  let entries := rs.toArray
  let idx (i : Fin rs.length) := entries[i.val]'(by simp [entries])
  ⟨rs.length,fromRows (fun i => (idx i).1.val) (fun i => (idx i).1.minVertex)
    (fun i => entry B data (idx i)) (WalkTrace.decode B.G) flags⟩

theorem indexedInput_eq (B : Instance n m) (I : Index B.G B.c) (flags : Vector Bool B.G.nE)
    (rows : Component B.G B.c → List RawPaths.Record) (iEq : I=B.componentIndex)
    (mEq : flags=WalkTrace.mask B) : indexedInput B I flags rows=⟨_,rowsInput B rows⟩ := by
  subst I;subst flags;rfl

def readPacked {G : Network n m} (current : Packed G) (ok : current.2.valid=true) :=
  readMetered current.2 ok

theorem readPacked_eq {G : Network n m} (current canonical : Packed G) (same : current=canonical)
    (valid : canonical.2.valid=true) :
    readPacked current (by rw [same];exact valid)=readMetered canonical.2 valid := by subst current;rfl

/-- Reserve row expansion, two endpoint lookups, materialization and component
rank lookup for each packed row and each component table. -/
def inputFee (G : Network n m) (components rows : Nat) :=
  16*(1+components+rows)*(1+G.nV+G.nE)

theorem inputFee_bound (G : Network n m) (components rows : Nat) (blocks : components≤G.nV)
    (short : rows≤2*G.nE) : inputFee G components rows≤32*(1+G.nV+G.nE)^2 := by
  unfold inputFee
  have a := Nat.mul_le_mul_right (1+G.nV+G.nE) (by omega : 16*(1+components+rows)≤32*(1+G.nV+G.nE))
  exact a.trans_eq (by ring)

end Multiflow.DoubleClique.Island.Frozen
