import Multiflow.Existence.InternalEdges.DoubleCliqueRedSharePaths
import Multiflow.Algorithm.UnitReduction.DoubleCliqueUnitEdgeCut

/-! The grid-preserving cut lift with unrestricted simple paths as both
input and output, in the doubled reward units of the paper. -/
namespace Multiflow.DoubleClique.Island.MixedTagLift

open HiraiPaths
open private cutStock_weights include_value from Multiflow.Results.Unweighted.DoubleCliqueHiraiPaths
open private total from Multiflow.Algorithm.FlowAssembly.DoubleCliqueTagStock

variable {n m : ℕ} {G : Network n m}

/-- Every feasible simple-path flow attaining the offset in the cut graph
lifts on its own grid, including when it visits intermediate terminals. -/
theorem lift_simple_paths (c : Fin G.nE → ℕ) (e : Fin G.nE) (unit : c e=1)
    (ord : IsOrdinaryEdge G e) (f : Pinned G) (red : Bool → Fin n) (blue : Bool → Fin m)
    (bank : TagRewards.BankShape red blue (f.val (G.edge e).1) (f.val (G.edge e).2))
    (priced : 0<lengthOf (G:=G) f.val e) (x : ℝ)
    (allowed : ∀ b : Bool, 0<(if b then 1-x else x) →
      TagColorAllowed b (f.val (G.edge e).1) (f.val (G.edge e).2))
    (S : Paths (tagNetwork e red blue)) (nn : ∀ z∈S, 0≤z.2)
    (cap : ∀ j, edgeLoad S j≤tagCapacity c e x j)
    (target : 2*pathValue dist S=2*pinnedCost c f+4) (k : ℕ) (grid : Grid k S) :
    ∃ F : Paths G, SmoothOptimal c F ∧ Grid k F ∧ 2*pathValue dist F=2*pinnedCost c f ∧
      ∀ b : Bool, RedShareInterval.pathColor F e b = if b then 1-x else x := by
  have reward := cutStock_value S nn
  obtain ⟨A,opt,onGrid,price,share⟩ := lift c e unit ord f red blue bank priced x allowed
    (HiraiPaths.cutStock S) (cutStock_weights S (0≤·) nn)
    (fun j => (HiraiPaths.cutStock_load S j).le.trans (cap j)) (by linarith) k (cutStock_grid grid)
  have pn := Nat.zero_lt_of_lt (red false).isLt
  have pm := Nat.zero_lt_of_lt (blue false).isLt
  refine ⟨includeStock A,smoothOptimal_of_optimal pn pm opt,?_,by rw [include_value,price],?_⟩
  · intro z hz
    obtain ⟨q,mem,rfl⟩ := List.mem_map.mp hz
    exact onGrid q mem
  · intro b
    rw [←share b]
    unfold RedShareInterval.pathColor includeStock tagColorLoad total
    simp only [List.map_map]
    congr 1
    apply List.map_congr_left
    rintro ⟨p,w⟩ _
    change (if p.uses e = true ∧ terminalBlue p.src=b then w else 0)=
      (if p.uses e = true ∧ terminalBlue p.src=b then 1 else 0)*w
    split <;> simp

end Multiflow.DoubleClique.Island.MixedTagLift
