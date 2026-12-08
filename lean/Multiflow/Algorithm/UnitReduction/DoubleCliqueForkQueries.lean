import Multiflow.Algorithm.UnitReduction.DoubleCliqueForkValueScan

/-! Executable physical input for a split query. Original vertex and edge IDs
stay in place: the four old arms receive capacity zero and two indexed unit
chords are appended. Removing the resulting isolated vertex gives exactly
the compact graph that the recursive proof uses. -/
namespace Multiflow.DoubleClique.Island.ForkValueScan
open EdgePriceQuery

variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {v : Fin G.nV}

def queryGraph (P : FourFork G c v) : Network n m where
  nV := G.nV
  nE := G.nE + 2
  terminal := G.terminal
  terminal_injective := G.terminal_injective
  edge := Fin.addCases G.edge (fun j => (P.neighbor (j,false),P.neighbor (j,true)))

def queryCapacity (P : FourFork G c v) : Fin (queryGraph P).nE → ℕ :=
  Fin.addCases (fun e => if ForkRows.kept (v := v) e then c e else 0) (fun _ => 1)

def queryScan (W : (H : Network n m) → (Fin H.nE → ℕ) → ℕ)
    (base : ℕ) (D : FourFork G c v) : Option (Fin 3) :=
  choose base fun i =>
    let P := D.permuted (permutation i)
    W (queryGraph P) (queryCapacity P)

variable (P : FourFork G c v)

private theorem bill_same {f : Pinned (queryGraph P)} {g : Pinned P.network}
    (agree : ∀ x (hx : x ≠ v), g.val (Fintype.equivFin (ForkRows.Survivor v) ⟨x,hx⟩) = f.val x) :
    bill (queryCapacity P) f = bill P.capacity g := by
  unfold bill
  apply Finset.sum_congr rfl
  intro j _
  refine Fin.addCases (fun e => ?_) (fun i => ?_) j
  · by_cases h : ForkRows.kept (v := v) e
    · simp [queryCapacity, FourFork.capacity, ForkRows.capacity, edgeLength,
        queryGraph, FourFork.network, ForkRows.network, ForkRows.leg, ForkRows.oldLeg, h, agree]
    · simp [queryCapacity, FourFork.capacity, ForkRows.capacity, h]
  · simp [queryCapacity, FourFork.capacity, ForkRows.capacity, edgeLength,
      queryGraph, FourFork.network, ForkRows.network, ForkRows.leg, ForkRows.chord, agree, FourFork.asRows]

/-- The actual LP query on the original IDs has the same minimum as the
strictly smaller recursive child. This equality uses only the scalar oracle
specification and an explicit transport of labels in both directions. -/
theorem queryGraph_value (W : (H : Network n m) → (Fin H.nE → ℕ) → ℕ)
    (exactW : ∀ H, ExactValue H (W H)) :
    W (queryGraph P) (queryCapacity P) = W P.network P.capacity := by
  obtain ⟨f,mf,ef⟩ := exactW (queryGraph P) (queryCapacity P)
  obtain ⟨g,mg,eg⟩ := exactW P.network P.capacity
  rw [ef,eg]
  apply le_antisymm
  · let h : Pinned (queryGraph P) := P.asRows.replacement g .center
    have eq := bill_same P (f:=h) (g:=g) (fun x hx => (P.asRows.replacement_off g .center x hx).symm)
    exact ((minimum_iff _ f).mp mf h).trans_eq eq
  · let h : Pinned P.network :=
      ⟨fun u => f.val (P.expansion.vertex u), fun t =>
        (congrArg f.val (P.expansion.terminal t)).trans (f.property t)⟩
    have eq := bill_same P (f:=f) (g:=h) (by
      intro x hx
      simp [h,FourFork.expansion,ForkRows.expansion])
    exact ((minimum_iff _ g).mp mg h).trans_eq eq.symm

theorem queryScan_eq (W : (H : Network n m) → (Fin H.nE → ℕ) → ℕ)
    (exactW : ∀ H, ExactValue H (W H)) (D : FourFork G c v) :
    queryScan W (W G c) D = scan W D := by
  unfold queryScan scan child
  apply congrArg (choose (W G c))
  funext i
  exact queryGraph_value _ W exactW

end Multiflow.DoubleClique.Island.ForkValueScan
