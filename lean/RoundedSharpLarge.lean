import RoundedSharpWork

/-! Exact source-to-source handoff on the large-arity branch. The public
algorithm runs the measured mixed solver and adds the original dual search. -/
namespace Multiflow.DoubleClique.RoundedSharpLarge
open SharpArityWork GeneratorChannels GeneratorAssembly Island
open private RoundedSharpWork.finish RoundedSharpWork.fit RoundedSharpWork.broad from RoundedSharpWork
variable {n m : ℕ} {G : Network n m}

private theorem cast_value {c : Fin G.nE→ℕ} {k j C N : ℕ} (eq : k=j)
    (h : Paid G c k C N=Paid G c j C N) (r : Paid G c j C N) :
    ((h.mpr r).val.value.val,(h.mpr r).val.ops)=(r.val.value.val,r.val.ops) := by subst k; rfl

theorem general_path (hn : 0<n) (hm : 0<m) (large : ¬min n m≤2) (c : Fin G.nE→ℕ) :
    let r := RoundedSolveWork.general hn hm (RoundedBitSolver.unit hn hm) c
    ((RoundedSharpWork.generalRows hn hm G c).val.value.val,(RoundedSharpWork.generalRows hn hm G c).val.ops)
       = (r.answer.val,r.recorded) := by
  have den : (denominators n m).2=4 := by simp [denominators,large,show ¬n+m≤3 by omega]
  simp only [RoundedSharpWork.generalRows,dif_neg large]
  apply (cast_value den _ _).trans
  rfl

theorem euler_path (hn : 0<n) (hm : 0<m) (large : ¬min n m≤2) (c : Fin G.nE→ℕ) (even : InnerEuler G c) :
    let r := RoundedSolveWork.euler hn hm (RoundedBitSolver.unit hn hm) c even
    ((RoundedSharpWork.eulerRows hn hm G c even).val.value.val,(RoundedSharpWork.eulerRows hn hm G c even).val.ops)
       = (r.answer.val,r.recorded) := by
  have den : (denominators n m).1=2 := by simp [denominators,large,show ¬n+m≤3 by omega]
  simp only [RoundedSharpWork.eulerRows,dif_neg large]
  apply (cast_value den _ _).trans
  rfl

/-- Exact equalities identify the two constituent runs and the returned dual
vector, including the original-capacity query after a doubled primal solve. -/
def SameRun {k j : ℕ} (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ)
    (out : AlgorithmArithmeticSparse.Work (RoundedCertifiedOutput.Solution G c k))
    (mixed : RoundedSolveWork.Receipt G c j) : Prop :=
  out.value.rows=mixed.answer.val ∧ out.ops=mixed.recorded+(RoundedDualOutput.solve hn hm c).ops ∧
    out.value.twiceLength=(RoundedDualOutput.solve hn hm c).value.1

theorem both (hn : 0<n) (hm : 0<m) (large : ¬min n m≤2) (c : Fin G.nE→ℕ) :
    SameRun hn hm c (RoundedSharpWork.general hn hm G c)
       (RoundedSolveWork.general hn hm (RoundedBitSolver.unit hn hm) c) ∧
    ∀ even : InnerEuler G c, SameRun hn hm c (RoundedSharpWork.euler hn hm G c even)
       (RoundedSolveWork.euler hn hm (RoundedBitSolver.unit hn hm) c even) := by
  constructor
  · have h := general_path hn hm large c
    exact ⟨congrArg Prod.fst h,congrArg (fun a : Counts G × ℕ => a.2+(RoundedDualOutput.solve hn hm c).ops) h,rfl⟩
  · intro even
    have h := euler_path hn hm large c even
    exact ⟨congrArg Prod.fst h,congrArg (fun a : Counts G × ℕ => a.2+(RoundedDualOutput.solve hn hm c).ops) h,rfl⟩

end Multiflow.DoubleClique.RoundedSharpLarge
