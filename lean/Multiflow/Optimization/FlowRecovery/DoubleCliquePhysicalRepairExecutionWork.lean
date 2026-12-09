import Multiflow.Complexity.Rounding.DoubleCliqueRepairExecutionWork
import Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedOriginalSolver

/-! Read the phase calls made while recovering the certificate on the
minimizing label returned by the rounded original-input price solver. -/
namespace Multiflow.DoubleClique.PhysicalRepairExecutionWork

open Island Island.EdgePriceQuery CompactTightSystem OptimizedPricing
open private cast_rhs from Multiflow.Algorithm.Recursion.DoubleCliqueStrongOriginalBackend
variable {n m : ℕ} {G : Network n m}

/-- The recovered certificate and the query record of the sign solve that
supplies its compact basis. -/
structure Receipt (G : Network n m) (c : Fin G.nE → ℕ) where
  result : {a : Answer G // a.check c=true}
  queries : List (Fin (colCount G) → ℚ)
  rounds : ℕ
  queries_le : queries.length≤rounds
  rounds_le : rounds≤colCount G
  origin : RepairExecutionWork.FromQuery
    (RepairExecutionWork.query (StrongFeasibility.scale (rowCount G) (colCount G) 1)) queries

def atLabel (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ)
    (label : {f : Pinned G // f ∈ minimizers G c}) :
    {out : Receipt G c // out.result = RoundedOriginalSolver.atLabel hn hm c label} := by
  let t := SparseCoefficients.compact hn label.val
  let C := t.coeff
  have same : C=matrix hn label.val := SparseCoefficients.compact_coeff hn label.val
  have sparse : KernelSnap.rational C=AlgorithmArithmetic.InitialCentral.SparseNewton.matrix t.cells := by
    rw [same]; exact (SparseCoefficients.compact_matrix hn label.val).symm
  have small (i j) : |C i j| ≤ 1 := same ▸ entry_bound hn label.val _ _
  let b := Vector.ofFn (CompactTightRead.rhs G c)
  have read (i : Fin (rowCount G)) : b[i]=CompactTightRead.rhs G c i := Vector.getElem_ofFn i.isLt
  have possible : ∃ z, (KernelSnap.rational C).mulVec z=(fun i : Fin (rowCount G) => (b[i]:ℚ)) ∧ ∀ i, 0≤z i := by
    obtain ⟨z,nn,eqn⟩ := feasible hn hm c label.val label.property
    refine ⟨z,?_,nn⟩; rw [same]; simpa only [read,cast_rhs] using eqn
  let trace := RepairExecutionWork.solveRhsWithQueries C t.cells sparse 1 small (fun i : Fin (rowCount G) => (b[i]:ℚ)) possible
  let z := trace.val.answer
  let basis := CompactBasisWeights.encode C (fun i : Fin (rowCount G) => b[i]) z.point z.affine z.nonnegative
  have fixed : (fun i : Fin (rowCount G) => b[i])=CompactTightRead.rhs G c := funext read
  let answer := (CompactBasisRead.certified C same (fixed ▸ basis.val.value)).value
  refine ⟨⟨answer,trace.val.queries,z.rounds,trace.val.queries_le,z.rounds_le,trace.property.2⟩,?_⟩
  dsimp only [answer,basis,z]
  rw [trace.property.1]; rfl

/-- No auxiliary oracle, label, phase list or round bound is an input. The
queries follow the solve that supplies the final certificate. -/
def run (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) :
    {out : Receipt G c // out.result=RoundedOriginalSolver.certificate hn hm c} :=
  atLabel hn hm c (RoundedGridReply.original hn hm c).1

theorem actual_phase_work (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) :
    let out := (run hn hm c).val
    let label := (RoundedGridReply.original hn hm c).1.val
    let Q := RepairSchedule.precision (rowCount G) (colCount G) 2
    let calls := RepairExecutionWork.phases (rowCount G) Q out.queries
    let s := 1+G.nV+G.nE
    let l := 1+Nat.clog 2 s
    out.result=RoundedOriginalSolver.certificate hn hm c ∧ calls.length≤out.queries.length ∧
      out.queries.length≤out.rounds ∧ out.rounds≤colCount G ∧
      (calls.map (fun q => (CachedRepairBudget.signPhase (SparseCoefficients.compact hn label).cells q 2).ops)).sum ≤
        3000000000000000000000*s^4*(s.sqrt+1)*l^7 := by
  let out := run hn hm c
  have len := RepairExecutionWork.phases_length (rowCount G) (RepairSchedule.precision (rowCount G) (colCount G) 2) out.val.queries
  exact ⟨out.property,len,out.val.queries_le,out.val.rounds_le,CachedRepairBudget.physical_phase_sum hn _ _
    ((len.trans out.val.queries_le).trans out.val.rounds_le)⟩

end Multiflow.DoubleClique.PhysicalRepairExecutionWork
