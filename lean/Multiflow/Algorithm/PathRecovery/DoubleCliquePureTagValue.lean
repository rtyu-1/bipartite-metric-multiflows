import Multiflow.Algorithm.PathRecovery.DoubleCliquePureTagForkCache
import Multiflow.Algorithm.Recursion.DoubleCliqueStrongBackendDispatch

/-! A passed tagged corner proves the value of the parent even when its
candidate label was obtained before changing a remote fork. The rational
physical optimum supplies an auxiliary grid only inside the proof. -/
namespace Multiflow.DoubleClique.Island.PureTagForkCache
open EdgePriceQuery OptimizedPricing GeneratorAssembly
variable {n m : ℕ} {G : Network n m}

private theorem grid_max (G : Network n m) (hn : 0<n) (hm : 0<m) (d : Fin G.nE → ℕ) :
    ∃ k : ℕ, 0<k ∧ ∃ F : Stock G, Feasible G d F ∧ OnGrid k F ∧
      (BoundedQuery.value hn hm d : ℝ) = 2*DoubleClique.value F := by
  let a := StrongBackendDispatch.solve G d
  have pass : OutputCheck.check G d a.pathDen a.paths a.dualDen a.lengths = true :=
    (Bool.and_eq_true_iff.mp (StrongBackendDispatch.checked G d)).1
  obtain ⟨_,_,pos,_⟩ := OutputCheck.check_primal_dual G d _ _ _ _ pass
  obtain ⟨ps,_,opt,grid⟩ := OutputCheck.check_sound G d _ _ _ _ pass
  obtain ⟨other,best,eq⟩ := (BoundedQuery.physical_optimum hn hm d).1
  exact ⟨a.pathDen,pos,_,opt.1,grid,eq.trans (congrArg (2*·)
    ((opt.2 other best.1).antisymm (best.2 _ opt.1)))⟩

theorem value_of_corner (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (e : Fin G.nE)
    (one : c e=1) (red : Bool→Fin n) (blue : Bool→Fin m) (f : Pinned G)
    (priced : 0<lengthOf (G:=G) f.val e)
    (banks : TagRewards.BankShape red blue (f.val (G.edge e).1) (f.val (G.edge e).2)) (r : Bool)
    (allow : TagColorAllowed (!r) (f.val (G.edge e).1) (f.val (G.edge e).2))
    (ge : bill c f+4 ≤ BoundedQuery.value (G:=tagNetwork e red blue) hn hm (cornerCapacity c e r)) :
    BoundedQuery.value hn hm c=bill c f ∧
      BoundedQuery.value (G:=tagNetwork e red blue) hn hm (cornerCapacity c e r)=bill c f+4 := by
  let H := tagNetwork e red blue
  let d := cornerCapacity c e r
  let tagged := tagPin e red blue f
  obtain ⟨k,hk,S,fit,grid,eq⟩ := grid_max H hn hm d
  have offset := TagRewards.bankShape_offset c e one red blue f banks (if r then 1 else 0)
  have expensive := active_tags_expensive c e one red blue r f priced offset
  rw [taggedPrice_corner] at offset
  have upper : DoubleClique.value S ≤ pinnedCost d tagged :=
    weakDuality (pinned_admissible tagged.val tagged.property) fit
  have ge' : (bill c f : ℝ)+4 ≤ (BoundedQuery.value (G:=H) hn hm d : ℝ) := by exact_mod_cast ge
  rw [bill_cast c f,eq] at ge'
  have gain : DoubleClique.value S=pinnedCost c f+2 :=
    (upper.trans_eq offset).antisymm (by linarith only [ge'])
  obtain ⟨F,good,ach⟩ := CornerPackets.value_of_allowed_corner_stock hk c e one f red blue r
    banks allow expensive S fit grid gain (gain.trans offset.symm)
  have le := (minimum_iff _ _).mp (BoundedQuery.labels_minimize (G:=G) hn hm c) f
  have rev := (BoundedQuery.physical_optimum hn hm c).2 F good
  rw [ach,←bill_cast] at rev
  have same : (BoundedQuery.value (G:=H) hn hm d : ℝ) = (bill c f : ℝ)+4 := by
    rw [eq,gain,bill_cast];ring
  exact ⟨le.antisymm (by exact_mod_cast rev),by exact_mod_cast same⟩

end Multiflow.DoubleClique.Island.PureTagForkCache
