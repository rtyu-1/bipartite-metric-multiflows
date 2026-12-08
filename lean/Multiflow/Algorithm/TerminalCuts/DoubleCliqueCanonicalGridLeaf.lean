import Multiflow.Algorithm.TerminalCuts.DoubleCliqueCanonicalBankSolve
import Multiflow.Algorithm.TerminalCuts.DoubleCliqueCanonicalGateWork

/-! Read the two integer color problems from the physical graph. Parity
and the cached objective decide whether to emit their combined half-grid
paths. Every canonical layout passes both tests. -/
namespace Karzanov.DoubleClique.Island.CanonicalGridLeaf
open CanonicalCuts.ColorTable GeneratorAssembly
open AlgorithmArithmeticSparse (Work)
variable {n m : ℕ} {G : Network n m}

private theorem fit (c : Fin G.nE→ℕ) (unit : ∀e,c e=1) (e : Fin G.nE) :
    budgets G false e+budgets G true e≤2*c e := by rw [shared,unit,Nat.mul_one]

private theorem upper (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (base : ℕ)
    (cost : ∀ F,Optimal G c F → (base:ℝ)=2*value F) : ∀ J,Feasible G c J → 2*value J≤base := by
  obtain ⟨F,opt,_⟩ := (OptimizedPricing.BoundedQuery.physical_optimum (G:=G) hn hm c).1
  intro J ok
  rw [cost F opt]
  exact mul_le_mul_of_nonneg_left (opt.2 J ok) (by norm_num)

def evaluate (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (unit : ∀e,c e=1)
    (base : ℕ) (cost : ∀F,Optimal G c F → (base:ℝ)=2*value F)
    (input : CanonicalCuts.ColorTable.Prepared G) (setup : ℕ) : Work (Option (ForkGridPhase.Answer G c 2)) :=
  if ok : input.parity then
    let shared (e) : input.capacity false e+input.capacity true e≤2*c e := by rw [input.same];exact fit c unit e
    let even := (evenTest_iff input.capacity).mp (input.tested ▸ ok)
    let run := CanonicalBankSolve.candidate hn hm c input.capacity shared even
    ⟨run.value.accept base (upper hn hm c base cost),setup+run.ops+2⟩
  else ⟨none,setup+1⟩

def attempt (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (unit : ∀e,c e=1)
    (base : ℕ) (cost : ∀F,Optimal G c F → (base:ℝ)=2*value F) : Work (Option (ForkGridPhase.Answer G c 2)) :=
  let tables := CanonicalCuts.ColorTable.prepare G
  evaluate hn hm c unit base cost tables.value tables.ops

private theorem evaluate_accepts (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (unit : ∀e,c e=1)
    (base : ℕ) (cost : ∀ F,Optimal G c F → (base:ℝ)=2*value F) (layout : HasCanonicalLayout G)
    (input : CanonicalCuts.ColorTable.Prepared G) (setup : ℕ) :
    (evaluate hn hm c unit base cost input setup).value.isSome := by
  have parity : input.parity=true := input.tested.trans (input.same.symm ▸ evenTest_layout layout)
  have cuts : CanonicalBankSolve.Cuts c input.capacity := by rw [input.same];exact isolating_of_layout layout c unit
  rw [evaluate,dif_pos parity]
  apply CanonicalBankSolve.Candidate.accepts_of_cut _ cuts base cost
  exact upper hn hm c base cost

theorem accepts_layout (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (unit : ∀e,c e=1)
    (base : ℕ) (cost : ∀ F,Optimal G c F → (base:ℝ)=2*value F) (layout : HasCanonicalLayout G) :
    (attempt hn hm c unit base cost).value.isSome := evaluate_accepts hn hm c unit base cost layout _ _

def orElse (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (unit : ∀e,c e=1)
    (base : ℕ) (cost : ∀ F,Optimal G c F → (base:ℝ)=2*value F)
    (otherwise : Unit → ForkGridPhase.Answer G c 2) : ForkGridPhase.Answer G c 2 :=
  match (attempt hn hm c unit base cost).value with
  | some best => best
  | none => otherwise ()

end Karzanov.DoubleClique.Island.CanonicalGridLeaf
