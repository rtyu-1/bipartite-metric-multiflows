import Multiflow.Optimization.Rounding.DoubleCliqueGridReweight
import Multiflow.Optimization.Pricing.DoubleCliqueBoundedGridSearch

/-! Recover an exact grid optimum from a checked answer. A conversion succeeds
when the returned path table has suitable multiplicities; the residual search
may select other physical paths and is complete for every attainable grid. -/
namespace Multiflow.DoubleClique.SharpGridCertificate
open GeneratorAssembly Island.EdgePriceQuery
variable {n m k : ℕ} {G : Network n m}

def recover (hk : 0<k) (c : Fin G.nE → ℕ) (a : Answer G) (ok : a.check c=true)
    (grid : GridOpt G c k) : GridReweight.Output G c k :=
  match (GridReweight.attempt hk c a ok).value with
  | some ready => ready
  | none =>
    let out := BoundedGridSearch.solve hk c a ok grid
    ⟨out.val,out.property,grid_interpret k hk _⟩

theorem recover_of_hit (hk : 0<k) (c : Fin G.nE → ℕ) (a : Answer G) (ok : a.check c=true)
    (grid : GridOpt G c k) {out : GridReweight.Output G c k}
    (found : (GridReweight.attempt hk c a ok).value=some out) :
    recover hk c a ok grid=out := by simp [recover,found]

end Multiflow.DoubleClique.SharpGridCertificate
