import Multiflow.Complexity.Recursion.DoubleCliqueMixedTreeCredit
import Multiflow.Complexity.Recursion.DoubleCliqueLiveCoreArchiveCredit
import Multiflow.Complexity.Recursion.DoubleCliqueWarmBatchGrid
import Multiflow.Algorithm.TerminalCuts.DoubleCliqueOrdinaryBinSolve

/-! Operation-level receipts for an inherited queue and for independent
ordinary components. They use exact counts from the warm driver and the
physical sum of the component scores. -/
namespace Multiflow.DoubleClique.Island.MixedTreeCredit
open BridgeTreeCredit BridgeMassOrder ForkValueScan FrozenEdgeArchive WarmBatchGrid GeneratorAssembly
variable {n m k : ℕ} {G : Network n m} {c : Fin G.nE→ℕ}

/-- The physical call accepts any previously certified queue. In particular
no cardinality bound below replaces it with a full-vertex queue. -/
def Frontier.resume {α : ℕ→ℕ→Type} (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (S : ℕ)
    (F : Frontier (by omega : 0<n) (by omega : 0<m) G c) (a : Archive G c)
    (leaf : LeafWithinMass hn hm k (ForkTagPotential.size G c) (ForkTagPotential.mass G c) (FourBound G c) α)
    (unit : ∀e,c e≤1) (eu : InnerEuler G c) (base : ℕ)
    (cost : ∀J,Optimal G c J → (base:ℝ)=2*value J) (room : ForkTagPotential.size G c≤S) :
    Run G c k S F.queue.length a.ids.card α :=
  solveWithinMass hn hm hk S G c F.queue a leaf unit eu base cost F.preserved room

theorem Frontier.resume_probes {α : ℕ→ℕ→Type} (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (S : ℕ)
    (F : Frontier (by omega : 0<n) (by omega : 0<m) G c) (a : Archive G c)
    (leaf : LeafWithinMass hn hm k (ForkTagPotential.size G c) (ForkTagPotential.mass G c) (FourBound G c) α)
    (unit : ∀e,c e≤1) (eu : InnerEuler G c) (base : ℕ)
    (cost : ∀J,Optimal G c J → (base:ℝ)=2*value J) (room : ForkTagPotential.size G c≤S)
    (exitFee : ∀{i j},α i j→ℕ)
    (paidLeaf : ∀ o b ceiling mass shape u parity val eq off stop,
      b.live.card≤exitFee (leaf o b ceiling mass shape u parity val eq off stop).2) :
    let r := F.resume hn hm hk S a leaf unit eu base cost room
    r.out.forkCalls+r.batches+a.live.card≤
      3*F.queue.length+16*r.out.forks+7*r.out.tags+1+exitFee r.leafData := by
  let r := F.resume hn hm hk S a leaf unit eu base cost room
  have credit := solveWithinMass_live hn hm hk S G c F.queue a leaf unit eu base cost F.preserved room
    (fun _ => 0) exitFee (fun o b ceiling mass shape u parity val eq off stop => by
      simpa only [Nat.zero_add] using paidLeaf o b ceiling mass shape u parity val eq off stop)
  change r.batches+a.live.card+0≤4*r.out.forks+r.out.tags+1+exitFee r.leafData at credit
  have calls := r.calls
  dsimp only
  change r.out.forkCalls+r.batches+a.live.card≤3*F.queue.length+16*r.out.forks+7*r.out.tags+1+exitFee r.leafData
  omega

private theorem sum_masks_fin (B : OrdinaryBins.Bins G c) (e : Fin G.nE) :
    ∑q∈B.ids.toFinset,B.mask q e=c e := by simpa only [List.sum_toFinset _ B.distinct] using B.sum_masks e

/-- The cubic bridge credit may split across disjoint bins: their
ordinary mass and their total capacity both add exactly. -/
theorem bin_scores (B : OrdinaryBins.Bins G c) :
    (B.ids.map (fun q => score G (B.mask q))).sum=score G c := by
  classical
  have ord : ∑q∈B.ids.toFinset,ordinaryMass G (B.mask q)=ordinaryMass G c := by
    unfold ordinaryMass
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    by_cases h : IsOrdinaryEdge G e
    · simpa only [if_pos h] using sum_masks_fin B e
    · simp [h]
  have cap : ∑q∈B.ids.toFinset,∑e,B.mask q e=∑e,c e := by
    rw [Finset.sum_comm]
    simp only [sum_masks_fin]
  rw [←List.sum_toFinset _ B.distinct]
  unfold score
  rw [Finset.sum_add_distrib,←Finset.mul_sum,ord,cap]

theorem bin_positive (B : OrdinaryBins.Bins G c) (q : Fin G.nV) (mem : q∈B.ids) : 0<score G (B.mask q) := by
  obtain ⟨e,live,own⟩ := (B.membership q).mp mem
  have pos : 0<B.mask q e := by simpa [OrdinaryBins.Bins.mask,own] using live
  have total := Finset.single_le_sum (f:=B.mask q) (fun i _ => Nat.zero_le _) (Finset.mem_univ e)
  unfold score;omega

theorem compact_bin_scores (B : OrdinaryBins.Bins G c) :
    (B.ids.map (fun q => let T := (LiveCore.prepare G (B.mask q)).value;score T.graph T.capacity)).sum=score G c := by
  simpa only [compact_score] using bin_scores B

end Multiflow.DoubleClique.Island.MixedTreeCredit
