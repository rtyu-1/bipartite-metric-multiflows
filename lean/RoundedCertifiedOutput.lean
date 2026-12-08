import RoundedBitSolver
import Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedReturnedRows
import Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedObjective

/-! Return the dual lengths from the same label used for rounded sign repair.
The lengths are stored doubled, so packing the certificate only writes integers. -/
namespace Multiflow.DoubleClique.RoundedCertifiedOutput

open Island Island.EdgePriceQuery GeneratorAssembly OptimizedPricing
variable {n m : ℕ} {G : Network n m}

structure Solution (G : Network n m) (c : Fin G.nE → ℕ) (k : ℕ) where
  rows : Counts G
  twiceLength : Vector ℕ G.nE
  optimal : Optimal G c (interpret k rows)
  grid : OnGrid k (interpret k rows)
  short : rows.length ≤ 5*G.nE^2
  smallLength : ∀ e : Fin G.nE, twiceLength[e] ≤ 4
  admissible : Admissible G (fun e => (twiceLength[e] : ℝ)/2)
  tight : value (interpret k rows) = dualCost G c (fun e => (twiceLength[e] : ℝ)/2)

private def pack {c : Fin G.nE → ℕ} {k : ℕ} (hn : 0<n) (hm : 0<m)
    (f : Pinned G) (best : f ∈ minimizers G c) (out : GridReweight.Output G c k)
    (short : out.val.length ≤ 5*G.nE^2) : Solution G c k := by
  let lengths := Vector.ofFn (edgeLength f)
  have read (e : Fin G.nE) : lengths[e] = edgeLength f e := Vector.getElem_ofFn e.isLt
  have agree : (fun e : Fin G.nE => (lengths[e] : ℝ)/2) = lengthOf (G:=G) f.val := by
    funext e
    rw [read]
    rfl
  refine ⟨out.val,lengths,out.property.1,out.property.2,short,?_,?_,?_⟩
  · intro e
    rw [read]
    exact edgeLength_le_four f e
  · rw [agree]
    exact pinned_admissible f.val f.property
  · rw [agree]
    exact tight_at_minimizer c (pinned_minmax G hn hm) out.property.1 best

def euler (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (even : InnerEuler G c) :
    Solution G c 2 :=
  let winner := (RoundedGridReply.original hn hm c).1
  let cert := RoundedOriginalSolver.atLabel hn hm c winner
  let solve := RoundedBitSolver.unit hn hm
  let out := RoundedOriginalSolver.finish solve G c even cert
  pack hn hm winner.val winner.property out
    (RoundedOriginalSolver.finish_length solve c even cert (RoundedOriginalSolver.atLabel_length hn hm c winner))

def general (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) : Solution G c 4 := by
  let d := StrongSparseSpectrum.doubledTable (G:=G) c
  have eq : d = doubleCapacity (G:=G) c := StrongSparseSpectrum.doubledTable_eq c
  have even : InnerEuler G d := by rw [eq]; exact innerEuler_doubleCapacity c
  let winner := (RoundedGridReply.original hn hm d).1
  let cert := RoundedOriginalSolver.atLabel hn hm d winner
  let solve := RoundedBitSolver.unit hn hm
  let out := RoundedOriginalSolver.finish solve G d even cert
  have best : winner.val ∈ minimizers G c := RoundedObjective.minimum_of_doubled (eq ▸ winner.property)
  let scaled : GridReweight.Output G c 4 :=
    ⟨out.val,from_doubled 2 (by decide) c out.val (eq ▸ out.property.1)⟩
  exact pack hn hm winner.val best scaled
    (RoundedOriginalSolver.finish_length solve d even cert (RoundedOriginalSolver.atLabel_length hn hm d winner))

theorem euler_rows (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (even : InnerEuler G c) :
    (euler hn hm c even).rows = (RoundedBitSolver.euler hn hm G c even).val := rfl

theorem general_rows (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) :
    (general hn hm c).rows = (RoundedBitSolver.general hn hm G c).val := rfl

end Multiflow.DoubleClique.RoundedCertifiedOutput
