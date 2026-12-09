import Multiflow.Algorithm.TerminalCuts.DoubleCliqueOrdinaryBins

/-! Read the terminal-owner vector once, relabel along ordinary edges, and
stop comparing component labels at the first distinct pair. -/
namespace Multiflow.DoubleClique.Island.FrozenConnectivity
open AlgorithmArithmeticSparse OptimizedPricing.SparseNewton.Prepared CutParity
open private pass label pass_cells ordinaryVertices from Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenComponentIndex
open private ordinaryList ordinaryList_spec from Multiflow.Algorithm.UnitReduction.DoubleCliquePositiveSweepWork
open private uniform keys from Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenConnectivity
variable {n m : ℕ}

private def compareAll {v : ℕ} (first : Fin v) : List (Fin v) → Work Bool
  | [] => ⟨true,0⟩
  | x::xs => if x==first then
      let tail := compareAll first xs
      ⟨tail.value,tail.ops+1⟩
    else ⟨false,1⟩

private theorem compareAll_spec {v : ℕ} (first : Fin v) (xs : List (Fin v)) :
    (compareAll first xs).value=xs.all (·==first) ∧ (compareAll first xs).ops≤xs.length := by
  induction xs with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons x xs ih =>
    simp only [compareAll,List.all_cons,List.length_cons]
    split <;> rename_i h
    · simp [h,ih.1,ih.2]
    · simp [h]

private def inspect {v : ℕ} : List (Fin v) → Work Bool
  | [] => ⟨true,0⟩
  | first::xs => compareAll first xs

private theorem inspect_spec {v : ℕ} (xs : List (Fin v)) :
    (inspect xs).value=uniform xs ∧ (inspect xs).ops≤xs.length := by
  cases xs with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons x xs =>
    have h := compareAll_spec x xs
    exact ⟨h.1,h.2.trans (by simp)⟩

def measured (G : Network n m) : Work Bool :=
  let owners := ownerTable G
  let es := ordinaryList G owners.value
  let table := pass G es
  let vertices := (List.finRange G.nV).filter fun v => owners.value[v.val].isNone
  let answer := inspect (vertices.map (label table.1))
  ⟨answer.value,owners.ops+3*G.nE+6*table.2+3*G.nV+answer.ops⟩

theorem measured_eq (G : Network n m) : (measured G).value=check G := by
  have ed : ordinaryList G (owners G)=PositiveSweep.ordinaryEdges G := by
    apply List.filter_congr
    intro e h
    apply Bool.eq_iff_iff.mpr
    simpa only [ordinaryList,PositiveSweep.ordinaryEdges,List.mem_filter,h,true_and] using
      (ordinaryList_spec (G:=G) e).trans (PositiveSweep.mem_ordinaryEdges e).symm
  have vs : (List.finRange G.nV).filter (fun v => (owners G)[v.val].isNone)=ordinaryVertices G := by
    apply List.filter_congr
    intro v _
    apply Bool.eq_iff_iff.mpr
    simp only [Option.isNone_iff_eq_none,owner_none,not_exists,decide_eq_true_eq]
    constructor <;> intro h t eq <;> exact h t eq.symm
  unfold measured check keys
  change (inspect (((List.finRange G.nV).filter (fun v => (owners G)[v.val].isNone)).map
    (label (pass G (ordinaryList G (owners G))).1))).value=_
  rw [ed,vs,(inspect_spec _).1]

theorem measured_bound (G : Network n m) :
    (measured G).ops≤G.nV*(n+m)+3*G.nE+6*((G.nE+1)*G.nV)+4*G.nV := by
  let es := ordinaryList G (owners G)
  let vs := (List.finRange G.nV).filter fun v => (owners G)[v.val].isNone
  let tab := pass G es
  have edges : es.length≤G.nE := (List.length_filter_le _ _).trans_eq List.length_finRange
  have vertices : vs.length≤G.nV := (List.length_filter_le _ _).trans_eq List.length_finRange
  have scan := (inspect_spec (vs.map (label tab.1))).2
  simp only [List.length_map] at scan
  have built : tab.2≤(G.nE+1)*G.nV := (pass_cells G es).le.trans
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right edges 1))
  have init := owner_table_ops G
  change (ownerTable G).ops+3*G.nE+6*tab.2+3*G.nV+(inspect (vs.map (label tab.1))).ops≤_
  omega

end Multiflow.DoubleClique.Island.FrozenConnectivity
