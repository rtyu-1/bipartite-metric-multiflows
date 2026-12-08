import Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueGeneratorPairing
import Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueGeneratorStarts
import Multiflow.Algorithm.TightEdgePaths.DoubleCliqueFullLaneChains

/-! The actual compressed unit graph of a generator: shared edge slots and
open full-lane shortcuts, retaining a physical expansion walk for each
shortcut. Unstarted full-lane cycles allocate no edge. -/
namespace Multiflow.DoubleClique.GeneratorChannels

open GeneratorAssembly
open private slot from Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueGeneratorChannels
open private first_step from Multiflow.Algorithm.TightEdgePaths.DoubleCliqueFullLaneChains
variable {n m : ℕ} (G : Network n m) (D : ℕ) (ps : Counts G)

abbrev Copy := FullLanePairing.Token (fullWidth G D ps)
private def pinned (s : Site G) := OptimizedPricing.SparseNewton.fixed G s.1
private def forward := FullLanePairing.next (fullWidth G D ps) (incoming G) (outgoing G) (pinned G)
private def backward := FullLanePairing.next (fullWidth G D ps) (outgoing G) (incoming G) (pinned G)
private def startsAt := FullLanePairing.starts (fullWidth G D ps) (incoming G) (outgoing G) (pinned G)
private def fuel := ∑ i, fullWidth G D ps i

private def siteIndex : Site G ≃ Fin (G.nV * LaneClass.count n m) := finProdFinEquiv
abbrev Seed := (v : Fin (G.nV * LaneClass.count n m)) × Fin (startsAt G D ps ((siteIndex G).symm v))

private def first (s : Seed G D ps) : Copy G D ps :=
  FullLanePairing.startAt (fullWidth G D ps) (incoming G) (outgoing G) (pinned G) ((siteIndex G).symm s.1) s.2

private theorem started (s : Seed G D ps) : FullLaneChains.Start (forward G D ps) (first G D ps s) := by
  intro u joined
  have back : backward G D ps (first G D ps s) = some u := (FullLanePairing.inverse ..).mp joined
  have absent : backward G D ps (first G D ps s) = none := FullLanePairing.startAt_no_predecessor .. 
  simp [absent] at back

private theorem fuel_card : Fintype.card (Copy G D ps) = fuel G D ps := by
  simp [fuel,Copy,FullLanePairing.Token,Fintype.card_sigma]

private theorem ends (s : Seed G D ps) : FullLaneChains.advance (forward G D ps) (fuel G D ps) (first G D ps s) = none := by
  rw [←fuel_card]
  exact FullLaneChains.exhausted (forward G D ps) (fun h k => FullLanePairing.injective_next _ _ _ _ h k) _ (started G D ps s)

private def edge (t : Copy G D ps) := ((slot G).symm t.1).1
private def fromVertex (t : Copy G D ps) := (outgoing G t.1).1
private def toVertex (t : Copy G D ps) := (incoming G t.1).1

private theorem joins (t : Copy G D ps) :
    G.Joins (edge G D ps t) (fromVertex G D ps t) (toVertex G D ps t) := by
  unfold edge fromVertex toVertex incoming outgoing LaneCount.source LaneCount.target
  cases h : ((slot G).symm t.1).2.2 <;> simp [Network.Joins,h]

private theorem chain_walk (n : ℕ) (a : Copy G D ps)
    (stop : FullLaneChains.advance (forward G D ps) n a = none) :
    G.WalksTo (fromVertex G D ps a)
      ((FullLaneChains.trace (forward G D ps) n a).map fun t => (edge G D ps t,toVertex G D ps t))
      (toVertex G D ps (FullLaneChains.last (forward G D ps) n a)) := by
  induction n generalizing a with
  | zero => contradiction
  | succ n ih =>
    cases h : forward G D ps a with
    | none =>
      simpa only [FullLaneChains.trace,FullLaneChains.last,h,Option.elim_none,List.map_cons,List.map_nil,
        Network.WalksTo,and_true] using joins G D ps a
    | some b =>
      have continuation : FullLaneChains.advance (forward G D ps) n b = none := by
        rw [first_step,h] at stop
        exact stop
      have meet := ((FullLanePairing.next_iff ..).mp h).1
      simp only [FullLaneChains.trace,FullLaneChains.last,h,Option.elim_some,List.map_cons,Network.WalksTo]
      have conn : toVertex G D ps a = fromVertex G D ps b := congrArg Prod.fst meet
      exact ⟨joins G D ps a,by rw [conn]; exact ih b continuation⟩

/-- One compressed edge, with the copies and old physical walk it replaces. -/
structure Shortcut where
  start : Seed G D ps
  src : Fin G.nV
  dst : Fin G.nV
  copies : List (Copy G D ps)
  path : G.WalksTo src (copies.map fun t => (edge G D ps t,toVertex G D ps t)) dst

def shortcut (s : Seed G D ps) : Shortcut G D ps :=
  let a := first G D ps s
  let n := fuel G D ps
  ⟨s,fromVertex G D ps a,toVertex G D ps (FullLaneChains.last (forward G D ps) n a),
    FullLaneChains.trace (forward G D ps) n a,chain_walk G D ps n a (ends G D ps s)⟩

private def seeds : List (Seed G D ps) :=
  List.ofFn fun i => (@finSigmaFinEquiv (G.nV * LaneClass.count n m)
    (fun v => startsAt G D ps ((siteIndex G).symm v))).symm i

def shortcuts := ((seeds G D ps).map (shortcut G D ps)).filter fun r => decide (r.src ≠ r.dst)

theorem shortcuts_bound (pos : 0<D) :
    (shortcuts G D ps).length ≤ 2 * LaneClass.count n m * G.nE + ps.length := by
  apply (List.length_filter_le ..).trans
  rw [List.length_map,seeds,List.length_ofFn,(siteIndex G).symm.sum_comp (startsAt G D ps)]
  change (∑ a, FullLanePairing.starts (fullWidth G D ps) (incoming G) (outgoing G)
    (fun x => OptimizedPricing.SparseNewton.fixed G x.1) a) ≤ _
  simp only [full_starts]
  exact tail_starts G D pos ps _ (by intro v; simp [OptimizedPricing.SparseNewton.fixed])

/-- Keep a separate ID for every shared slot and for every retained chain. -/
def sharedParents (parity : Fin G.nE → Fin 2) : List (Fin G.nE) :=
  List.ofFn fun i => ((@finSigmaFinEquiv G.nE (shared G D ps parity)).symm i).1

def compressed (parity : Fin G.nE → Fin 2) : Network n m :=
  let edges := ((sharedParents G D ps parity).map G.edge) ++
    (shortcuts G D ps).map fun r => (r.src,r.dst)
  ⟨G.nV,edges.length,edges.get,G.terminal,G.terminal_injective⟩

theorem compressed_size (pos : 0<D) (parity : Fin G.nE → Fin 2) :
    (compressed G D ps parity).nV = G.nV ∧
      (compressed G D ps parity).nE ≤ (4*LaneClass.count n m + 1)*G.nE + ps.length := by
  refine ⟨rfl,?_⟩
  have shared_bound : (sharedParents G D ps parity).length ≤ (2*LaneClass.count n m+1)*G.nE := by
    simp only [sharedParents,List.length_ofFn]
    exact (Finset.sum_le_sum (s:=Finset.univ) (fun e _ => shared_le G D pos ps parity e)).trans_eq
      (by simp [Nat.mul_comm])
  change ((List.map G.edge (sharedParents G D ps parity)) ++
    ((shortcuts G D ps).map fun r => (r.src,r.dst))).length ≤ _
  rw [List.length_append,List.length_map,List.length_map]
  exact (Nat.add_le_add shared_bound (shortcuts_bound G D ps pos)).trans_eq (by ring)

theorem piece_compressed_size {l : Fin G.nE → ℝ} (g : GeneratorCore.Piece G l) :
    (compressed G g.den g.paths g.parity).nV = G.nV ∧
      (compressed G g.den g.paths g.parity).nE ≤ (4*LaneClass.count n m+2)*G.nE := by
  obtain ⟨v,e⟩ := compressed_size G g.den g.paths (GeneratorCore.commonDen_pos _) g.parity
  have small : g.paths.length ≤ G.nE := by
    simpa [GeneratorCore.Piece.paths,GeneratorCore.counts] using
      (CapacityRays.stock_count g.rays).trans g.sparse
  exact ⟨v,e.trans ((Nat.add_le_add_left small _).trans_eq (by ring))⟩

end Multiflow.DoubleClique.GeneratorChannels
