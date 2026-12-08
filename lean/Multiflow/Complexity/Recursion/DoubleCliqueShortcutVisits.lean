import Multiflow.Complexity.Recursion.DoubleCliqueShortcutCapacity

/-! Count successor evaluations during shortcut construction, including
open chains that will be removed because both endpoints are the same. -/
namespace Multiflow.DoubleClique.FullLaneChains
variable {α : Type*} (step : α → Option α)

/-- Execute a trace and obtain its last copy with one successor call per
visited token. The counter is incremented at the point of that call. -/
def collect : ℕ → α → List α × α × ℕ
  | 0,a => ([],a,0)
  | n+1,a =>
    match step a with
    | none => ([a],a,1)
    | some b =>
      let out := collect n b
      (a::out.1,out.2.1,1+out.2.2)

theorem collect_spec (n : ℕ) (a : α) :
    (collect step n a).1=trace step n a ∧ (collect step n a).2.1=last step n a ∧
      (collect step n a).2.2=(trace step n a).length := by
  induction n generalizing a with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    cases head : step a with
    | none => simp [collect,trace,last,head]
    | some b => simp [collect,trace,last,head,(ih b).1,(ih b).2.1,(ih b).2.2,Nat.add_comm]

end Multiflow.DoubleClique.FullLaneChains
namespace Multiflow.DoubleClique.GeneratorChannels

open GeneratorAssembly
open private first forward fuel seeds fromVertex toVertex chain_walk ends
  from Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueGeneratorShortcuts
variable {n m : ℕ} (G : Network n m) (D : ℕ) (ps : Counts G)

private def measured (s : Seed G D ps) : Shortcut G D ps × ℕ := by
  let a := first G D ps s
  let n := fuel G D ps
  let out := FullLaneChains.collect (forward G D ps) n a
  have spec := FullLaneChains.collect_spec (forward G D ps) n a
  refine (⟨s,fromVertex G D ps a,toVertex G D ps out.2.1,out.1,?_⟩,out.2.2)
  rw [spec.1,spec.2.1]
  exact chain_walk G D ps n a (ends G D ps s)

private theorem measured_spec (s : Seed G D ps) :
    (measured G D ps s).1=shortcut G D ps s ∧
    (measured G D ps s).2=(shortcut G D ps s).copies.length := by
  obtain ⟨rows,last,len⟩ := FullLaneChains.collect_spec (forward G D ps) (fuel G D ps) (first G D ps s)
  simp only [measured,shortcut,rows,last,len,and_self]

/-- The list returned is the graph's retained shortcuts. The second field
counts all successor calls, including the work on subsequently filtered
self-loops, without repeating a chain traversal to get its last endpoint. -/
def measuredShortcuts : List (Shortcut G D ps) × ℕ :=
  let runs := (seeds G D ps).map (measured G D ps)
  ((runs.map Prod.fst).filter (fun r => decide (r.src≠r.dst)),(runs.map Prod.snd).sum)

theorem measuredShortcuts_eq : (measuredShortcuts G D ps).1=shortcuts G D ps := by
  simp only [measuredShortcuts,shortcuts,List.map_map,Function.comp_def,(measured_spec G D ps _).1]

theorem measuredShortcuts_calls :
    (measuredShortcuts G D ps).2 ≤ ∑ i, fullWidth G D ps i := by
  let copies := (seeds G D ps).flatMap (fun s => (shortcut G D ps s).copies)
  have counted : (measuredShortcuts G D ps).2 = copies.length := by
    simp only [measuredShortcuts,copies,List.map_map,Function.comp_def,List.length_flatMap,
      (measured_spec G D ps _).2]
  have size : copies.length ≤ Fintype.card (Copy G D ps) := by
    rw [←List.toFinset_card_of_nodup (seed_copies_nodup G D ps)]
    exact Finset.card_le_univ _
  exact counted.trans_le (size.trans_eq (by simp [Copy,FullLanePairing.Token,Fintype.card_sigma]))

theorem piece_shortcut_calls {l : Fin G.nE → ℝ} (g : GeneratorCore.Piece G l) (adm : Admissible G l) :
    (measuredShortcuts G g.den g.paths).2 ≤ G.nE*(G.nE+1) :=
  (measuredShortcuts_calls G g.den g.paths).trans (piece_full_tokens G g adm)

end Multiflow.DoubleClique.GeneratorChannels
