import Multiflow.Results.FixedDemands.DoubleTriangleLowerGraph
import Multiflow.Algorithm.Certificates.AlgorithmReferencePaths

/-! A bounded search on the 36 physical edges certifies the signed edge
counts of all shortest routes for the six prescribed commodities. -/
namespace Multiflow.FixedLower
open private walkSteps walkSteps_complete from Multiflow.Algorithm.Certificates.AlgorithmReferencePaths

private abbrev Steps := List (Fin supply.nE × Fin supply.nV)

private def candidates (j : Commodity) : List Steps :=
  walkSteps supply (supply.target j) (fun _ => 1) 4 (supply.source j) [supply.source j]

private theorem covered (p : Route supply) (short : p.steps.length≤4) : p.steps∈candidates p.commodity := by
  obtain ⟨fresh,nodup⟩ := List.nodup_cons.mp p.simple
  apply walkSteps_complete _ _ _ _ (by simp) _ p.walksTo _ nodup short (by simp)
  intro x hx mem
  rcases List.mem_singleton.mp mem with rfl
  exact fresh hx

private def uses (xs : Steps) (e : Fin 36) := (xs.map Prod.fst).contains e

private def count (xs : Steps) (pick : Fin 36 → Bool) : ℕ :=
  ∑ e, if pick e && uses xs e then 1 else 0

private def verified (xs : Steps) : Bool := decide
  (xs.length=4 ∧ count xs positive=count xs negative+(if uses xs 0 && uses xs 3 then 4 else 0))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem checked (j : Commodity) : (candidates j).all verified=true := by
  rcases j with ⟨b,p⟩
  cases b <;> cases p <;> decide +kernel

theorem shortest (p : Route supply) : 4≤p.steps.length := by
  by_contra! lt
  have h := List.all_eq_true.mp (checked p.commodity) _ (covered p (by omega))
  exact (Nat.ne_of_lt lt) (of_decide_eq_true h).1

theorem signed_shortest (p : Route supply) (short : p.steps.length=4) :
    edgeCount p positive=edgeCount p negative+(if marked p then 4 else 0) := by
  have h := List.all_eq_true.mp (checked p.commodity) _ (covered p short.le)
  exact (of_decide_eq_true h).2

end Multiflow.FixedLower
