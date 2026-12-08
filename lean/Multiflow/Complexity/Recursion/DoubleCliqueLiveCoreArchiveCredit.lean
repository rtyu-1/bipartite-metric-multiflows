import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenArchiveLoss
import Multiflow.Algorithm.PathRecovery.DoubleCliqueDirectPeelFinish

/-! Every live physical archive slot survives in the measured compact
boundary. Its original number appears once in the compact edge table. -/
namespace Multiflow.DoubleClique.Island.LiveCore.View
open FrozenEdgeArchive
open private boundary_mem from Multiflow.Algorithm.TightEdges.DoubleCliqueLiveCoreFrozen
open private ordinaryEdge_iff from Multiflow.Algorithm.PathRecovery.DoubleCliqueDirectPeelFinish
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE→ℕ}

theorem archive_live_boundary (T : View G c) (hn : 0<n) (hm : 0<m) (a : Archive G c)
    (unit : ∀e,c e≤1) : a.live.card≤(T.boundary hn hm).1.length := by
  let edges := (T.boundary hn hm).1
  have h := a.live_le_cut hn hm unit (edges.map T.edge) (fun e ord pos priced => by
    obtain ⟨j,rfl⟩ := T.cover e pos
    have ordinary := (ordinaryEdge_iff T j).mpr ord
    have live : 0<T.capacity j := pos
    have marked : 0<cutLength T.capacity j := Nat.pos_of_ne_zero
      (fun zero => priced.ne' ((T.cut_zero_iff j).mpr zero))
    exact List.mem_map.mpr ⟨j,(boundary_mem T hn hm j).mpr ⟨ordinary,live,marked⟩,rfl⟩)
  simpa only [List.length_map] using h

end Multiflow.DoubleClique.Island.LiveCore.View
