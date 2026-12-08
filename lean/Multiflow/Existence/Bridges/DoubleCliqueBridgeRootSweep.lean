import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeStep
import Multiflow.Optimization.Pricing.DoubleCliqueBoundedQuery

/-! Compute each tight-root list once, including its shared price baseline,
and add the reports from the scalar probes on the contracted networks. -/
namespace Multiflow.DoubleClique.Island.BridgeRootSweep

open AlgorithmArithmeticSparse OptimizedPricing GateQuery
open private roots from Multiflow.Algorithm.Bridges.DoubleCliqueGateQuery
variable {n m : ℕ} {G : Network n m}

private def scan (price : Terminal n m → Work Nat) (base : Nat) :
    List (Terminal n m) → Work (List (Terminal n m))
  | [] => ⟨[],0⟩
  | t :: ts =>
    let hit := price t
    let rest := scan price base ts
    ⟨if hit.value == base then t::rest.value else rest.value,hit.ops+rest.ops+1⟩

private theorem scan_value (price : Terminal n m → Work Nat) (base : Nat) (ts : List (Terminal n m)) :
    (scan price base ts).value = ts.filter (fun t => (price t).value == base) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [scan,List.filter_cons,ih]

private theorem scan_ops (price : Terminal n m → Work Nat) (base : Nat) (ts : List (Terminal n m))
    (B : Nat) (bound : ∀ t, (price t).ops ≤ B) : (scan price base ts).ops ≤ ts.length*(B+1) := by
  induction ts with
  | nil => simp [scan]
  | cons t ts ih =>
    simp only [scan,List.length_cons,Nat.add_mul,one_mul]
    have h := bound t
    omega

def run (hn : 0<n) (hm : 0<m) (gate : Fin G.nV) (c : Fin G.nE → ℕ) : Work (List (Terminal n m)) :=
  let price (Q : Network n m) := BoundedQuery.scalarReport (G:=Q) hn hm
  (price G c).bind fun base => scan (fun t => price (contract G gate t) c) base (roots n m)

theorem run_value (hn : 0<n) (hm : 0<m) (gate : Fin G.nV) (c : Fin G.nE → ℕ) :
    (run hn hm gate c).value = tightRoots G gate c (BoundedQuery.value hn hm c)
      (fun Q => BoundedQuery.value (G:=Q) hn hm) := scan_value _ _ _

/-- One base call and one physical scalar call for every terminal. -/
theorem run_ops (hn : 0<n) (hm : 0<m) (gate : Fin G.nV) (c : Fin G.nE → ℕ)
    (cap : ∀ e, c e ≤ 4*G.nE+1) :
    let s := 1+G.nV+G.nE
    (run hn hm gate c).ops ≤ (n+m+1)*
      (1280000000*s^2*(s.sqrt+1)*(1+Nat.clog 2 s)^4 + 1) := by
  let s := 1+G.nV+G.nE
  let B := 1280000000*s^2*(s.sqrt+1)*(1+Nat.clog 2 s)^4
  have base : (BoundedQuery.scalarReport (G:=G) hn hm c).ops ≤ B :=
    BoundedQuery.scalarReport_physical hn hm c cap
  have pins (t : Terminal n m) : (BoundedQuery.scalarReport (G:=contract G gate t) hn hm c).ops ≤ B :=
    BoundedQuery.scalarReport_physical (G:=contract G gate t) hn hm c cap
  have paid := scan_ops (fun t => BoundedQuery.scalarReport (G:=contract G gate t) hn hm c)
    (BoundedQuery.scalarReport (G:=G) hn hm c).value (roots n m) B pins
  have len : (roots n m).length=n+m := by simp [roots]
  rw [len] at paid
  dsimp only [run,Work.bind]
  change (BoundedQuery.scalarReport (G:=G) hn hm c).ops + (scan (fun t => BoundedQuery.scalarReport (G:=contract G gate t) hn hm c) (BoundedQuery.scalarReport (G:=G) hn hm c).value (roots n m)).ops ≤ (n+m+1)*(B+1)
  rw [Nat.add_mul,one_mul]
  omega

end Multiflow.DoubleClique.Island.BridgeRootSweep
