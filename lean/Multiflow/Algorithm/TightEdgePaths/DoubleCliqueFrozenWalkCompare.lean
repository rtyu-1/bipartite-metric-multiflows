import Multiflow.Algorithm.TightEdgePaths.DoubleCliqueFrozenWalkReady
import Multiflow.Algorithm.PathRecovery.DoubleCliqueLocalRecoveryProper

/-! The checked row reader preserves the complete edge-price bill of
each trimmed local segment. On a genuine frozen input only the two ends
of a traced chain can be terminals. -/
namespace Multiflow.DoubleClique.Island.Frozen.WalkTrace

open CutParity CutParity.Recovery LocalStocks PortGeometry Sewing
open private good from Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenSewing
open private physical_dictionary from Multiflow.Algorithm.TightEdgePaths.DoubleCliqueFrozenWalkPorts
open private gateOf span segment kept trim_correct decode span_ids from Multiflow.Algorithm.TightEdgePaths.DoubleCliqueFrozenWalkGeometry
variable {n m a : ℕ} {G : Network n m}

private theorem price_ids {u v : Fin G.nV} (w : Walk G u v) (fee : Fin G.nE → ℕ) :
    w.price fee = ((w.steps.map (fun z => z.1.val)).map
      (fun j => if h : j < G.nE then fee ⟨j,h⟩ else 0)).sum := by
  induction w with
  | nil => rfl
  | cons e h tail ih => simp [Walk.price,Walk.steps,ih]

variable (B : Instance n m) (D : LocalStocks B.G B.c) (index : Fin a ≃ D.Record)
variable (valid : (physicalInput B D index).valid = true)

/-- Every edge price in the submitted row is read on its original edge.
Boundary stubs removed by the reader contribute only when a seam is crossed. -/
theorem physical_body_price (i : Fin a) (fee : Fin B.G.nE → ℕ) :
    let P := D.nativeSegment (index i)
    (((physicalInput B D index).diagram valid).inside i).price fee =
      P.core.original.price fee +
      (if pricedSleeve B.c P.first.edge then 0 else fee P.first.edge) +
      (if pricedSleeve B.c P.last.edge then 0 else fee P.last.edge) := by
  let P := segment B D index i
  let f := pricedSleeve B.c P.first.edge
  let l := pricedSleeve B.c P.last.edge
  let w := span P f l
  obtain ⟨es,read,ids⟩ := (physicalInput B D index).body_ids (i:=i) (w:=((physicalInput B D index).diagram valid).inside i) (Option.some_get _).symm
  have raw : (physicalInput B D index).originalIds i = some (w.steps.map (fun z => z.1.val)) := by
    rw [Input.originalIds,trim_correct,decode]
    exact congrArg some (span_ids P f l).symm
  have same := ids.trans (Option.some.inj (read.symm.trans raw))
  have eq := congrArg (fun xs : List ℕ => (xs.map (fun j => if h : j < B.G.nE then fee ⟨j,h⟩ else 0)).sum) same
  have cost := ((price_ids (((physicalInput B D index).diagram valid).inside i) fee).trans eq).trans (price_ids w fee).symm
  refine cost.trans ?_
  change (span P f l).price fee = P.core.original.price fee +
    (if f then 0 else fee P.first.edge) + (if l then 0 else fee P.last.edge)
  cases f <;> cases l <;>
    simp [span,Segment.toOutside,Walk.price,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

/-- A decoded occupied seam names the paid boundary edge at that endpoint. -/
theorem physical_paired {p q : End a} {e : Fin B.G.nE} (h : (physicalInput B D index).mate p = some (e,q)) :
    let arm := D.port (recordEnds B D index p)
    e = arm.edge ∧ pricedSleeve B.c arm.edge = true := by
  let arm := D.port (recordEnds B D index p)
  have number := physical_id B D index p
  obtain ⟨orig,paid⟩ := physical_dictionary B D index arm.key
  change (physicalInput B D index).id p = some (copyId B.G arm.key).val at number
  change (physicalInput B D index).paid (copyId B.G arm.key).val = pricedSleeve B.c arm.edge at paid
  cases mark : pricedSleeve B.c arm.edge with
  | false => simp [Input.mate,number,paid,mark] at h
  | true =>
    have identify {α β : Type} (u : Option β) (f j : α) (v : β)
        (found : (u.bind fun z => some (f,z)) = some (j,v)) : j = f := by
      cases u with
      | none => contradiction
      | some b => exact (congrArg Prod.fst (Option.some.inj found)).symm
    refine ⟨?_,mark⟩
    apply identify _ arm.edge e q
    simpa only [Input.mate,number,bind,Option.some_bind,paid,mark,Bool.not_true,
      Bool.false_eq_true,if_false,orig] using h

private theorem core_fee {V : Component B.G B.c} (P : Segment B.G V.val) :
    P.core.original.price (terminalFee B.G) = 0 := by
  obtain ⟨v,ov,h⟩ := V.property
  revert P
  rw [h]
  exact fun P => P.core.fee_zero

private theorem gate_ordinary {V : Component B.G B.c} (u : ↥V.val) : Ordinary B.G u.val :=
  zeroComponent_ordinary B.G B.c ((baseVertex_eq V).le u.property)

private theorem physical_body_terminal (i : Fin a) :
    (((physicalInput B D index).diagram valid).inside i).price (terminalFee B.G) =
      terminalMark B.G ((physicalInput B D index).gate (i,false)) + terminalMark B.G ((physicalInput B D index).gate (i,true)) := by
  let P := D.nativeSegment (index i)
  rw [physical_body_price,core_fee B]
  change 0 + (if pricedSleeve B.c P.first.edge then 0 else terminalFee B.G P.first.edge) +
    (if pricedSleeve B.c P.last.edge then 0 else terminalFee B.G P.last.edge) =
    terminalMark B.G (if pricedSleeve B.c P.first.edge then P.first.gate.val else P.first.outside) +
    terminalMark B.G (if pricedSleeve B.c P.last.edge then P.last.gate.val else P.last.outside)
  have f := mark_ordinary (gate_ordinary B P.first.gate)
  have l := mark_ordinary (gate_ordinary B P.last.gate)
  cases hf : pricedSleeve B.c P.first.edge <;> cases hl : pricedSleeve B.c P.last.edge <;>
    simp [fee_join P.first.joins,fee_join P.last.joins,f,l]

private theorem physical_oriented_terminal (p : End a) :
    (((physicalInput B D index).diagram valid).oriented p).price (terminalFee B.G) =
      terminalMark B.G ((physicalInput B D index).gate p) + terminalMark B.G ((physicalInput B D index).gate (flip p)) := by
  rcases p with ⟨i,b⟩
  cases b <;> simp [Diagram.oriented,flip,physical_body_terminal B D index valid,Nat.add_comm]

/-- All terminal incidences telescope to the two chain endpoints. -/
theorem physical_chain_terminal {p t : End a} (c : Chain ((physicalInput B D index).diagram valid) p t) :
    c.walk.price (terminalFee B.G) = terminalMark B.G ((physicalInput B D index).gate p) + terminalMark B.G ((physicalInput B D index).gate t) := by
  induction c with
  | last p _ => exact physical_oriented_terminal B D index valid p
  | @next p q t e pair tail ih =>
    obtain ⟨edge,mark⟩ := physical_paired B D index pair
    have ordinary := (good B _ mark).1
    have zero : terminalFee B.G e = 0 := by
      rw [edge]
      exact (Nat.add_eq_zero_iff.mpr ⟨mark_ordinary ordinary.1,mark_ordinary ordinary.2⟩)
    have incident := fee_join (((physicalInput B D index).diagram valid).crosses _ _ _ pair)
    change terminalFee B.G e = terminalMark B.G ((physicalInput B D index).gate (flip p)) + terminalMark B.G ((physicalInput B D index).gate q) at incident
    simp only [Chain.walk,Walk.price_append,Walk.price,physical_oriented_terminal,ih]
    omega

/-- Loop erasure for every genuine submitted chain has ordinary interiors,
including when its two free ends happen to have the same terminal label. -/
theorem physical_chain_proper {p t : End a} (c : Chain ((physicalInput B D index).diagram valid) p t) :
    ∀ v ∈ (c.walk.steps.map Prod.snd).dropLast, ∀ s, v ≠ B.G.terminal s := by
  by_cases empty : c.walk.steps = []
  · simp [empty]
  have price := physical_chain_terminal B D index valid c
  have expansion := walk_terminal_fee c.walk empty
  change _ = terminalMark B.G ((physicalInput B D index).gate p) + terminalMark B.G ((physicalInput B D index).gate t) + _ at expansion
  have zero : (((c.walk.steps.map Prod.snd).dropLast.map (terminalMark B.G)).sum) = 0 := by omega
  intro v hv s h
  have vanish := List.sum_eq_zero_iff.mp zero _ (List.mem_map.mpr ⟨v,hv,rfl⟩)
  simpa [h] using vanish

end Multiflow.DoubleClique.Island.Frozen.WalkTrace
