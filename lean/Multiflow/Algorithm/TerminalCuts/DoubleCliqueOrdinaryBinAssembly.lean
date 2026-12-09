import Multiflow.Algorithm.TerminalCuts.DoubleCliqueOrdinaryBinPins

/-! Join the independently solved physical bins on their original slots.
The component scalar is the contribution of its physical edges to the
one common minimizing pin. Joining walk counts never expands copies. -/
namespace Multiflow.DoubleClique.Island.OrdinaryBins.Bins
open GeneratorAssembly ForkGridPhase
variable {n m k : ℕ} {G : Network n m} {c : Fin G.nE→ℕ} (B : Bins G c)

theorem sum_prices (f : Pinned G) : (B.ids.map (fun q => pinnedCost (B.mask q) f)).sum=pinnedCost c f := by
  classical
  rw [←List.sum_toFinset _ B.distinct]
  unfold pinnedCost dualCost
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  have cap := B.sum_masks e
  rw [←List.sum_toFinset _ B.distinct] at cap
  rw [←Finset.mul_sum,←Nat.cast_sum,cap]

private def collect (hn : 0<n) (hm : 0<m) (f : Pinned G) (pin : f∈minimizers G c)
    (part : ∀ q, Answer G (B.mask q) k) (qs : List (Fin G.nV)) :
    {ps : Counts G // (∀ e,load (interpret k ps) e≤((qs.map (fun q => B.mask q e)).sum:ℕ)) ∧
      value (interpret k ps)=(qs.map (fun q => pinnedCost (B.mask q) f)).sum} := by
  induction qs with
  | nil => exact ⟨[],fun e => by simp [interpret,load],by simp [interpret,value]⟩
  | cons q qs rest =>
    let a := part q
    let rows := a.val++rest.val
    have fit (e : Fin G.nE) := add_le_add (a.property.1.2 e) (rest.property.1 e)
    have score := tight_at_minimizer (B.mask q) (pinned_minmax G hn hm) a.property (B.mask_min q f pin)
    refine ⟨rows,fun e => ?_,?_⟩
    · change load (interpret k (a.val++rest.val)) e≤_
      simpa only [interpret,List.map_append,load,List.sum_append,List.map_cons,List.sum_cons,Nat.cast_add] using fit e
    · change value (interpret k (a.val++rest.val))=_
      simp only [interpret,List.map_append,value,List.sum_append,List.map_cons,List.sum_cons]
      exact congrArg₂ (·+·) score rest.property.2

/-- Exactly one child is executed for each nonempty ordinary bin. -/
def assemble (hn : 0<n) (hm : 0<m) (f : Pinned G) (pin : f∈minimizers G c)
    (part : ∀ q,Answer G (B.mask q) k) : Answer G c k := by
  let run := B.collect hn hm f pin part B.ids
  have score := run.property.2.trans (B.sum_prices f)
  exact ⟨run.val,⟨⟨nonneg_interpret k _,fun e => (run.property.1 e).trans_eq (congrArg Nat.cast (B.sum_masks e))⟩,
    fun H fit => (weakDuality (pinned_admissible _ f.property) fit).trans_eq score.symm⟩⟩

end Multiflow.DoubleClique.Island.OrdinaryBins.Bins
