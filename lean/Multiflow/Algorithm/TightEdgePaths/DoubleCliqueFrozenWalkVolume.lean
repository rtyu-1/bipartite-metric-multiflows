import Multiflow.Algorithm.TightEdgePaths.DoubleCliqueFrozenWalkOptimal

/-! Bound the original physical steps in a traced walk before loop erasure.
Positive unit costs include every retained local step and each joined seam. -/
namespace Multiflow.DoubleClique.Island.Frozen.WalkTrace
open Multiflow.DoubleClique.Sewing CutParity CutParity.Recovery PortGeometry
variable {n m a : ℕ} {G : Network n m}

private theorem walk_price {u v : Fin G.nV} (w : Walk G u v) :
    w.price (fun _ => 1)=w.steps.length := by
  induction w with
  | nil => rfl
  | cons e adj tail ih => simp [Walk.price,Walk.steps,ih,Nat.add_comm]

private theorem walk_sum {u v : Fin G.nV} (w : Walk G u v) :
    w.price (fun _ => 1) = ∑ e : Fin G.nE,w.price (fun f => if f=e then 1 else 0) := by
  induction w with
  | nil => simp [Walk.price]
  | cons e adj tail ih => simp [Walk.price,Finset.sum_add_distrib,ih]

private theorem seam_sum (D : Diagram G a) (p : End a) :
    D.seamCost (fun _ => 1) p = ∑ e : Fin G.nE,D.seamCost (fun f => if f=e then 1 else 0) p := by
  cases h : D.seam p <;> simp [Diagram.seamCost,h]

private theorem fragment_sum (D : Diagram G a) (i : Fin a) :
    D.fragmentCost (fun _ => 1) i = ∑ e : Fin G.nE,D.fragmentCost (fun f => if f=e then 1 else 0) i := by
  simp only [Diagram.fragmentCost,Finset.sum_add_distrib,←Finset.mul_sum,
    ←walk_sum,←seam_sum]

def WalkMass (D : Diagram G a) := ∑ i,D.fragmentCost (fun _ => 1) i

theorem physical_mass (B : Instance n m) (D : LocalStocks B.G B.c) (index : Fin a ≃ D.Record)
    (atom : D.Atomic) (sat : D.Saturated (pricedSleeve B.c) (fun _ => 1/2))
    (ok : (physicalInput B D index).valid=true) (nd : NoSleeves.NoDirect B.c) :
    WalkMass ((physicalInput B D index).diagram ok) ≤ 4*B.G.nE := by
  let H := (physicalInput B D index).diagram ok
  have decomp : WalkMass H=∑ i,∑ e : Fin B.G.nE,H.fragmentCost (fun f => if f=e then 1 else 0) i :=
    Finset.sum_congr rfl (fun i _ => fragment_sum H i)
  rw [decomp,Finset.sum_comm]
  have cap (e) := physical_charge_le B D index ok atom sat nd e
  simpa [B.one,Nat.mul_comm] using Finset.sum_le_sum (s:=Finset.univ) (fun e _ => cap e)

theorem trace_physical_steps (D : Diagram G a) (p : End a) (free : D.seam p=none) :
    let chain := (trace D p free).2.val
    2*chain.walk.steps.length≤WalkMass D := by
  let r := trace D p free
  let chain := r.2.val
  have fin : D.seam r.1=none := chain.free_end
  have eq := chain.cost_balance (fun _ => 1)
  simp only [walk_price,Diagram.seamCost,free,fin,Nat.add_zero] at eq
  have all := Finset.sum_le_sum_of_subset (Finset.subset_univ chain.atoms.toFinset)
    (f:=D.fragmentCost (fun _ => 1))
  rw [List.sum_toFinset _ r.2.property.1] at all
  exact eq.le.trans all

end Multiflow.DoubleClique.Island.Frozen.WalkTrace

namespace Multiflow.DoubleClique.Island.Frozen
open WalkTrace CutParity
open private packetReport from Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenTranscript
open private acceptedIndex rawInput_eq WalkTrace.cutInput_eq from Multiflow.Algorithm.TightEdgePaths.DoubleCliqueFrozenWalkOptimal
variable {n m : ℕ}

theorem rowsInput_mass (B : Instance n m) (dual : PinnedDuality B.G) {fallback : Terminal n m}
    (T : (U : Component B.G B.c) → Block B U fallback) (report : (U : Component B.G B.c) → Report (T U).graph)
    (accepted : ∀ U,(report U).check (T U).caps=true) (nd : NoSleeves.NoDirect B.c) :
    let A := rowsInput B fun U => (report U).rows
    WalkMass (A.diagram (reportInput_valid B dual T report accepted)) ≤ 4*B.G.nE := by
  let p := packetReport B dual T report accepted
  have same := (rawInput_eq B T report accepted).trans (WalkTrace.cutInput_eq ..)
  have transfer {G : Network n m} {a : Nat} (A H : Input G a) (eq : A=H) (ok : A.valid=true) (good : H.valid=true) :
      WalkMass (A.diagram ok)=WalkMass (H.diagram good) := by subst H;rfl
  exact (transfer _ _ same _ (physical_valid B p.D _ p.atoms p.sat)).le.trans
    (physical_mass B p.D _ p.atoms p.sat _ nd)

end Multiflow.DoubleClique.Island.Frozen
