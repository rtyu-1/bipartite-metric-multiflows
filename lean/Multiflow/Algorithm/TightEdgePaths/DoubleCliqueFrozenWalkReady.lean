import Multiflow.Algorithm.TightEdgePaths.DoubleCliqueFrozenWalkGeometry

/-! The real frozen records supply an accepted diagram, including the
orientation, private terminal roots and exact opposite mate on each paid
copy. No reader success condition is assumed. -/
namespace Multiflow.DoubleClique.Island.Frozen.WalkTrace

open CutParity CutParity.Recovery LocalStocks PortGeometry Sewing
open private good from Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenSewing
open private physical_dictionary from Multiflow.Algorithm.TightEdgePaths.DoubleCliqueFrozenWalkPorts
variable {n m a : ℕ} (B : Instance n m) (D : LocalStocks B.G B.c) (index : Fin a ≃ D.Record)

private theorem paidGate (k : Key (G := B.G) (pricedSleeve B.c)) {s : Bool}
    (x : D.Fiber (pricedSleeve B.c) (good B) k s) :
    let E := recordEnds B D index
    let p := E.symm (D.forget (pricedSleeve B.c) (good B) ⟨k,x⟩)
    (physicalInput B D index).gate p = endpoint k.val.1 s := by
  let E := recordEnds B D index
  let w := D.forget (pricedSleeve B.c) (good B) ⟨k,x⟩
  change (if pricedSleeve B.c (D.port (E (E.symm w))).edge then _ else _) = _
  rw [E.apply_symm_apply]
  have key : (D.port w).edge = k.val.1 := congrArg Prod.fst (D.forget_key (pricedSleeve B.c) (good B) ⟨k,x⟩)
  rw [key,k.property,if_pos rfl]
  exact D.forget_gate _ _ _

private theorem armRoot (V : Component B.G B.c) (arm : Arm B.G V.val)
    (free : pricedSleeve B.c arm.edge = false) : ∃ s, arm.outside = B.G.terminal s := by
  obtain ⟨v,ord,h⟩ := V.property
  revert arm
  rw [h]
  exact fun arm => arm.terminal_of_unmarked

variable (atom : D.Atomic) (sat : D.Saturated (pricedSleeve B.c) (fun _ => 1/2))
include atom sat

private theorem exits (p : End a) (mark : pricedSleeve B.c (D.port (recordEnds B D index p)).edge = true) :
    let A := physicalInput B D index
    ∃ e q, A.mate p = some (e,q) ∧ B.G.Joins e (A.gate p) (A.gate q) ∧
      A.mate q = some (e,p) ∧ p ≠ q := by
  let E := recordEnds B D index
  let A := physicalInput B D index
  let s := D.sideOf (E p)
  obtain ⟨⟨k,x⟩,hx,_⟩ := D.recover_side (pricedSleeve B.c) (good B) (E p) mark s (D.sideOf_gate (E p))
  let w {b} (z : D.Fiber (pricedSleeve B.c) (good B) k b) := D.forget (pricedSleeve B.c) (good B) ⟨k,z⟩
  have pEq : p = E.symm (w x) := E.eq_symm_apply.mpr hx.symm
  obtain ⟨y,_⟩ := Fintype.card_eq_one_iff.mp (fiber_card_one B D atom sat k (!s))
  let q := E.symm (w y)
  have forward : A.mate (E.symm (w x)) = some (k.val.1,q) := physical_mate B D index atom sat k s x y
  have backward : A.mate q = some (k.val.1,E.symm (w x)) := by
    generalize hs : s = b at x y w q ⊢
    cases b <;> exact physical_mate B D index atom sat k _ y x
  refine ⟨k.val.1,q,pEq ▸ forward,?_,pEq ▸ backward,?_⟩
  · rw [pEq,paidGate B D index k x,paidGate B D index k y]
    cases s <;> first | exact Or.inl rfl | exact Or.inr rfl
  · rw [pEq]
    intro equal
    have h := congrArg D.sideOf (E.symm.injective equal)
    change D.sideOf (D.forget _ _ ⟨k,x⟩) = D.sideOf (D.forget _ _ ⟨k,y⟩) at h
    rw [D.sideOf_forget,D.sideOf_forget] at h
    exact (Bool.eq_not_self s).mp h

/-- This theorem connects the finite reader to the actual frozen cut,
regardless of the order of the submitted unit records. -/
theorem physical_valid : (physicalInput B D index).valid = true := by
  let A := physicalInput B D index
  let E := recordEnds B D index
  apply Input.valid_of _ (fun _ => rfl) (physical_body B D index)
  · intro p
    let arm := D.port (E p)
    refine ⟨(copyId B.G arm.key).val,physical_id B D index p,?_,?_⟩
    · intro h
      have mark : pricedSleeve B.c arm.edge = true := (physical_dictionary B D index arm.key).2.symm.trans h
      obtain ⟨e,q,hq,_⟩ := exits B D index atom sat p mark
      simp [hq]
    · intro h
      have unmarked : pricedSleeve B.c arm.edge = false := (physical_dictionary B D index arm.key).2.symm.trans h
      obtain ⟨s,root⟩ := armRoot B _ arm unmarked
      refine ⟨s,?_⟩
      change (if pricedSleeve B.c arm.edge then _ else _) = _
      simpa [unmarked] using root
  · intro p e q read
    let arm := D.port (E p)
    cases mark : pricedSleeve B.c arm.edge with
    | false =>
      have id := physical_id B D index p
      have clear : A.paid (copyId B.G arm.key).val = false := (physical_dictionary B D index arm.key).2.trans mark
      change A.mate p = some (e,q) at read
      simp [Input.mate,id,A] at read
      exact Bool.noConfusion (clear.symm.trans read.1)
    | true =>
      obtain ⟨j,u,found,rest⟩ := exits B D index atom sat p mark
      rw [read] at found
      cases Option.some.inj found
      exact rest

end Multiflow.DoubleClique.Island.Frozen.WalkTrace
