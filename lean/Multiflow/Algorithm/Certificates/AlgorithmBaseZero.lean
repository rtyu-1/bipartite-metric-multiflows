import Multiflow.Algorithm.Certificates.AlgorithmBaseSolver

/-! The structural recursion asks the five-terminal solver for prescribed
integer paths only when a demand vanishes. An optimizer of the original
five-terminal weighted free-flow problem supplies this narrower interface. -/
namespace Multiflow.AlgorithmBase

inductive ZeroAnswer (G : Instance) where
  | feasible (paths : NatStock G) (real : G.FractionallyFeasible)
      (quota : ∀ k, paths.amount k=G.demand k) (load : ∀ e, paths.load e≤G.capacity e)
  | infeasible (empty : ¬G.FractionallyFeasible)

structure ZeroSolver where
  solve (G : Instance) (missing : Commodity) : NatStock G
  solve_spec (G : Instance) (missing : Commodity) (zero : G.demand missing=0)
    (euler : G.JointEuler) (feasible : G.FractionallyFeasible) :
    (∀ k,(solve G missing).amount k=G.demand k) ∧
    (∀ e,(solve G missing).load e≤G.capacity e)

  /-- A specialized missing-pair algorithm may decide and return a packing
  together, avoiding a separate physical arc LP on this graph. -/
  checked (G : Instance) (missing : Commodity) (_ : G.demand missing=0) (_ : G.JointEuler) :
    Option (ZeroAnswer G) := none

def Oracle.toZeroSolver (O : Oracle) : ZeroSolver where
  solve := AlgorithmBase.solve O
  solve_spec := AlgorithmBase.solve_spec O

instance : Coe Oracle ZeroSolver := ⟨Oracle.toZeroSolver⟩

end Multiflow.AlgorithmBase
