import Multiflow.Center.Configuration.DoubleCliqueExtendedCentersAssembly
import Multiflow.Center.Configuration.DoubleCliqueCenterEntrancesTotal
import Multiflow.Algorithm.FlowAssembly.DoubleCliqueRoutedStocks

/-! Instantiate the physical assembly on the priced obstruction itself.
Its branch data, middle walks and entrance balance are determined by the
actual classified stock records and the single physical matching. -/
namespace Multiflow.DoubleClique.CutParity.Recovery
open Island Island.PortGeometry RealSewing LocalStocks
variable {n m : ℕ} (B : PricedFailure n m)

theorem marked_eq_priced : marked B = pricedSleeve B.c := by
  classical
  funext e
  simp [marked,live,pricedSleeve,IsOrdinaryEdge,Ordinary,B.one,and_comm,and_left_comm,and_assoc]

theorem marked_of_price (e : Fin B.G.nE) (ord : IsOrdinaryEdge B.G e) (priced : 0 < cutLength B.c e) :
    marked B e = true := by
  classical
  change decide (live B e) = true
  exact decide_eq_true ⟨ord,priced,by rw [B.one]; decide⟩

theorem original_arms (hn : 2 ≤ n) (hm : 2 ≤ m) (dual : ∀ H : Network n m, PinnedDuality H)
    {v} (a : Arm B.G (zeroComponent B.G B.c v)) : a.OriginalWitness :=
  obstruction_arm_witness B.toNormalizedObstruction (by decide) hn hm dual
    (fun e => by rw [B.one]; decide) (fun u ord f hf => B.core f hf u ord) a

variable (hn : 2 ≤ n) (hm : 2 ≤ m) (dual : ∀ H : Network n m, PinnedDuality H)
  (D : LocalStocks B.G B.c)
  (classify : ∀ r : D.Record, 0 < D.recordMass r → SegmentClass B.c (D.islandSegment r))

noncomputable def terminalLinks : D.TerminalLinks (sleeve := marked B) classify := by
  intro i missing
  have unmarked := missing
  rw [marked_eq_priced] at unmarked
  exact obstruction_unmarked_step B.toNormalizedObstruction (by decide) hn hm dual
    (fun e => by rw [B.one]; decide) (fun u ord f hf => B.core f hf u ord) D classify i unmarked

theorem marked_complete : D.MaskComplete (marked B) := by
  rw [marked_eq_priced]
  exact D.priced_complete

end Multiflow.DoubleClique.CutParity.Recovery
