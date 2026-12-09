import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeTagForkWitness

/-! A fork strictly inside the larger shore preserves the small shore's
budget and assigns both new chords to the large shore. The bridge stays
ordinary and all terminal degrees are still accounted for. -/
namespace Multiflow.DoubleClique.Island.BridgeForkAllocation
open ForkValueScan
variable {n m : ℕ} {G : Network n m} {a b c : Fin G.nE→ℕ} {v : Fin G.nV}

theorem ceilings {e : Fin G.nE} (ord : IsOrdinaryEdge G e)
    (parts : ∀ j,a j+b j+(if j=e then 1 else 0)=c j) :
    terminalCeiling G a+terminalCeiling G b=terminalCeiling G c := by
  have deg (z : Terminal n m) : degree G a (G.terminal z)+degree G b (G.terminal z)=degree G c (G.terminal z) := by
    unfold degree
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : j=e
    · subst j; simp [(ord.1 z),(ord.2 z)]
    · have p := parts j
      simp only [if_neg h,Nat.add_zero] at p
      by_cases l : (G.edge j).1=G.terminal z <;> by_cases r : (G.edge j).2=G.terminal z <;>
        simp [l,r] <;> omega
  unfold terminalCeiling
  rw [←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun z _ => by exact_mod_cast deg z)

/-- The unchanged side occupies its old physical slots. All other capacity
is supplied by the tagged child and the original bridge. -/
theorem split (P : FourFork G c v) (e : Fin G.nE)
    (parts : ∀ j,a j+b j+(if j=e then 1 else 0)=c j)
    (localCap : ∀ j,(G.edge j).1=v ∨ (G.edge j).2=v → b j=c j) :
    ∀ j,BridgeForkPackets.capacity P a j+BridgeTagForkPrice.splitSupply P b j+
      (if j=e.castAdd 2 then 1 else 0)=queryCapacity P j := by
  intro j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · have same : i.castAdd 2=e.castAdd 2 ↔ i=e := (Fin.castAdd_injective _ 2).eq_iff
    simp only [BridgeForkPackets.capacity,BridgeTagForkPrice.splitSupply,queryCapacity,Fin.addCases_left,same]
    by_cases keep : ForkRows.kept (v:=v) i
    · simpa only [if_pos keep] using parts i
    · have touch : (G.edge i).1=v ∨ (G.edge i).2=v := by
        by_contra! h
        exact keep h
      have old := parts i
      rw [localCap i touch] at old
      by_cases eq : i=e <;> simp [eq,keep] at * <;> omega
  · have off : i.natAdd G.nE≠e.castAdd 2 := by
      intro eq
      have h := congrArg Fin.val eq
      change G.nE+i.val=e.val at h
      omega
    simp [BridgeForkPackets.capacity,BridgeTagForkPrice.splitSupply,queryCapacity,off]

theorem splitOrdinary (P : FourFork G c v) (e : Fin G.nE) (ord : IsOrdinaryEdge G e) :
    IsOrdinaryEdge (queryGraph P) (e.castAdd 2) := by
  simpa only [IsOrdinaryEdge,queryGraph,Fin.addCases_left] using ord

end Multiflow.DoubleClique.Island.BridgeForkAllocation
