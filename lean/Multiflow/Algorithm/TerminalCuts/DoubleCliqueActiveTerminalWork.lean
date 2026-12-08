import Multiflow.Algorithm.TerminalCuts.DoubleCliqueActiveTerminalCheck
import Multiflow.Algorithm.UnitReduction.DoubleCliqueDirectPeelWork

/-! Charge the actual terminal-reindexing run and the accepted output rows.
Inactive terminals never enter the inner solver; price vectors and all
physical walk edge lists are shared during restoration. -/
namespace Multiflow.DoubleClique.Island.ActiveTerminals
open Frozen Frozen.LocalReports AlgorithmArithmeticSparse
open private parsed_positive from Multiflow.Algorithm.Recursion.DoubleCliqueOriginalBackend
variable {n m : ℕ} {G : Network n m}

structure Report (G : Network n m) (c : Fin G.nE→ℕ) where
  result : Checked G c
  setupOps : ℕ
  childOps : ℕ
  restoreOps : ℕ

/-- Two bounds tests and two array reads per raw record, plus list and
record allocation. The compact solver is called exactly once. -/
def run (G : Network n m) (c : Fin G.nE→ℕ) (a b : ℕ)
    (solve : (T : View G)→Work (Checked T.graph c)) : Report G c :=
  let input := prepare G a b
  let T := input.value
  let out := solve T
  ⟨T.checked c out.value,input.ops,out.ops,8*out.value.val.rows.length+2⟩

theorem setup_bound (G : Network n m) (c : Fin G.nE→ℕ) (a b : ℕ)
    (solve : (T : View G)→Work (Checked T.graph c)) : (run G c a b solve).setupOps≤
    24*(2*G.nE+a+b+1)^2+8*(n+m)*(2*G.nE+a+b+1) := prepare_ops G a b

theorem View.restoreCharge_bound (T : View G) (c : Fin G.nE→ℕ) (unit : ∀e,c e≤1)
    (out : Checked T.graph c) : 8*out.val.rows.length+2≤22*G.nE+6 := by
  let r := out.val
  have parsed := (Frozen.Report.accepted (G:=T.graph) c r out.property).1
  have rows := congrArg List.length (RawPaths.parse_render _ parsed)
  simp only [List.length_map] at rows
  have bound := LiveCore.DirectWork.restoreCharge_le (by decide : 0<1) r.counts
    (parsed_positive parsed) (G:=T.graph) unit (Frozen.Report.accepted (G:=T.graph) c r out.property).2.1
  unfold LiveCore.DirectWork.restoreCharge at bound
  change _≤11*(1*G.nE)+2 at bound
  change 8*r.rows.length+2≤_
  omega

theorem restore_bound (G : Network n m) (c : Fin G.nE→ℕ) (unit : ∀e,c e≤1) (a b : ℕ)
    (solve : (T : View G)→Work (Checked T.graph c)) : (run G c a b solve).restoreOps≤22*G.nE+6 :=
  (prepare G a b).value.restoreCharge_bound c unit (solve _).value

end Multiflow.DoubleClique.Island.ActiveTerminals
