import Multiflow.Complexity.Recursion.DoubleCliqueMixedFrameDebit

/-! A positive boundary consumes the score of only those final bins
containing its edges. Every remaining bin retains its full bridge credit. -/
namespace Multiflow.DoubleClique.Island.MixedTreeCredit
open BridgeMassOrder BridgeTreeCredit OrdinaryBins
open private boundary_mem from Multiflow.Algorithm.TightEdges.DoubleCliqueLiveCoreFrozen
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE→ℕ}

def terminalBins (B : Bins G c) (cut : List (Fin G.nE)) : Finset (Fin G.nV) :=
  cut.toFinset.image B.owner

noncomputable def binScore (B : Bins G c) (bins : Finset (Fin G.nV)) := ∑q∈bins,score G (B.mask q)

theorem terminalBins_subset (B : Bins G c) (cut : List (Fin G.nE)) (live : ∀e∈cut,0<c e) :
    terminalBins B cut⊆B.ids.toFinset := by
  intro q h
  obtain ⟨e,mem,rfl⟩ := Finset.mem_image.mp h
  exact List.mem_toFinset.mpr ((B.membership _).mpr ⟨e,live e (List.mem_toFinset.mp mem),rfl⟩)

theorem boundary_share (B : Bins G c) (cut : List (Fin G.nE)) (unique : cut.Nodup) (live : ∀e∈cut,0<c e) :
    cut.length≤binScore B (terminalBins B cut) := by
  let sel := terminalBins B cut
  have each (e : Fin G.nE) : (if e∈cut.toFinset then 1 else 0)≤∑q∈sel,B.mask q e := by
    split
    · next membership =>
      have own : B.owner e∈sel := Finset.mem_image.mpr ⟨e,membership,rfl⟩
      have arm := Finset.single_le_sum (f:=fun q => B.mask q e) (fun q _ => Nat.zero_le _) own
      exact (live e (List.mem_toFinset.mp membership)).trans_le (by simpa only [Bins.mask,if_pos rfl] using arm)
    · exact Nat.zero_le _
  calc
    cut.length = cut.toFinset.card := (List.toFinset_card_of_nodup unique).symm
    _ = ∑e : Fin G.nE,if e∈cut.toFinset then 1 else 0 := by
      simp; congr 1;ext e;simp
    _ ≤ ∑e : Fin G.nE,∑q∈sel,B.mask q e := Finset.sum_le_sum (fun j _ => each j)
    _ = ∑q∈sel,∑e,B.mask q e := Finset.sum_comm
    _ ≤ binScore B sel := Finset.sum_le_sum (fun q _ => Nat.le_add_left _ _)

theorem boundary_partition (B : Bins G c) (cut : List (Fin G.nE)) (live : ∀e∈cut,0<c e) :
    binScore B (B.ids.toFinset\terminalBins B cut)+binScore B (terminalBins B cut)=score G c := by
  unfold binScore
  rw [Finset.sum_sdiff (terminalBins_subset B cut live)]
  simpa only [List.sum_toFinset _ B.distinct] using bin_scores B

/-- Apply the share to the physical price scan. In particular, a frame
which splits into several bins charges only bins that actually terminate. -/
theorem compact_boundary_share (T : LiveCore.View G c) (hn : 0<n) (hm : 0<m) (B : Bins T.graph T.capacity) :
    let xs := (T.boundary hn hm).1
    xs.length≤binScore B (terminalBins B xs) ∧
      binScore B (B.ids.toFinset\terminalBins B xs)+binScore B (terminalBins B xs)=score G c := by
  let xs := (T.boundary hn hm).1
  have nd : xs.Nodup := by
    dsimp [xs]
    rw [T.boundary_eq]
    exact List.Nodup.filter _ (List.nodup_finRange _)
  have live (e) (h : e∈xs) : 0<T.capacity e := ((boundary_mem T hn hm e).mp h).2.1
  exact ⟨boundary_share B xs nd live,(boundary_partition B xs live).trans (compact_score c T)⟩

end Multiflow.DoubleClique.Island.MixedTreeCredit
