import Multiflow.Optimization.SupportReduction.DoubleCliqueReverseSupport

/-! Decompose a signed physical flow by one reverse support search per
extracted route and one final search. The legacy public line-flow solver
continues to use its ordered terminal-pair selection. -/
namespace Multiflow.DoubleClique.ReverseSupport
open LineFlow
variable {n m : ℕ}

private def remove (c : E G → ℕ) (es : List (E G)) (z : ℕ) : E G → ℕ :=
  let values := Vector.ofFn (fun e => if e ∈ es then c e-z else c e)
  fun e => values[e.val]

def finder (G : Network n m) : SupportFinder G (16*(1+G.nE+G.nV)^2) where
  subtract := remove
  subtract_eq c es z e := by simp [remove]
  run tail head c ord := by
    let result := findPath G tail head c ord
    cases pick : result.val.value with
    | flat all => exact ⟨(none,result.val.ops),⟨fun _ => all,result.property⟩⟩
    | found s t ne path => exact ⟨(some ⟨s,t,ne,path⟩,result.val.ops),⟨by simp,result.property⟩⟩

/-- The report's rows and its cumulative reverse-search count come from
one execution. Other operations of peeling are outside this counter. -/
def decompose (G : Network n m) (j : E G → ℤ) (h : Conserved G (fun e => (j e:ℝ))) :
    SignedPeeling G j (16*(1+G.nE+G.nV)^2) := by
  let initial := Vector.ofFn j
  let lookup (e : E G) := initial[e.val]
  have eq : lookup = j := by funext e; simp [lookup,initial]
  let run := peelWith G (finder G) lookup (eq.symm ▸ h)
  exact ⟨run.val,eq ▸ run.property,run.searchOps,run.search_cost⟩

theorem decompose_search_cost (G : Network n m) (j : E G → ℤ) (h : Conserved G (fun e => (j e:ℝ))) :
    (decompose G j h).searchOps ≤ (G.nE+1) * (16*(1+G.nE+G.nV)^2) := by
  let d := decompose G j h
  exact d.search_cost.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right d.property.2.2.1 1))

end Multiflow.DoubleClique.ReverseSupport
