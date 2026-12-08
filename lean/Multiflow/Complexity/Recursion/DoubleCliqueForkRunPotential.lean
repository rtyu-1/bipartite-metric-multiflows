import Multiflow.Complexity.Recursion.DoubleCliqueForkTagPotential

/-! The physical edits witnessed by the persistent fork worklist. -/
namespace Multiflow.DoubleClique.Island.ForkTagPotential
open PersistentForkLoop ForkValueScan

variable {n m : ℕ} (W : (H : Network n m) → (Fin H.nE → ℕ) → ℕ)

/-- Every entry of the returned edit list accounts for one actual paired
split. The trace ends at the graph and capacities returned by the worklist. -/
theorem run_trace (base fuel : ℕ) (G : Network n m) (c : Fin G.nE → ℕ)
    (vs : List (Fin G.nV)) :
    let out := run W base fuel G c vs
    Nonempty (Trace G c out.graph out.capacity out.edits.length 0) := by
  induction fuel generalizing G with
  | zero => exact ⟨.stop⟩
  | succ fuel ih =>
    simp only [run]
    split
    · exact ⟨.stop⟩
    · next hit _ =>
      obtain ⟨tail⟩ := ih (queryGraph hit.split) (queryCapacity hit.split)
        (nextPending (G := G) hit (scan W base G c vs).pending)
      exact ⟨.fork hit.split tail⟩

theorem run_drop (base fuel : ℕ) (G : Network n m) (c : Fin G.nE → ℕ)
    (vs : List (Fin G.nV)) :
    let out := run W base fuel G c vs
    size out.graph out.capacity + 2*out.edits.length ≤ size G c := by
  obtain ⟨path⟩ := run_trace W base fuel G c vs
  simpa only [Nat.add_zero] using path.edit_bound

theorem run_drop_sub (base fuel : ℕ) (G : Network n m) (c : Fin G.nE → ℕ)
    (vs : List (Fin G.nV)) :
    let out := run W base fuel G c vs
    size out.graph out.capacity ≤ size G c - 2*out.edits.length := by
  have drop := run_drop W base fuel G c vs
  dsimp only at drop ⊢
  omega

end Multiflow.DoubleClique.Island.ForkTagPotential
