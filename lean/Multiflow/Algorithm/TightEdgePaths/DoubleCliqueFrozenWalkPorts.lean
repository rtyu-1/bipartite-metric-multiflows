import Multiflow.Algorithm.TightEdgePaths.DoubleCliqueFrozenWalkFamily

/-! Number the actually submitted unit occurrences in any order. On this
table the executable mate search returns the unique physical occurrence
on the opposite side, including for parallel edges. -/
namespace Multiflow.DoubleClique.Island.Frozen.WalkTrace

open CutParity CutParity.Recovery LocalStocks PortGeometry
open private good from Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenSewing
open private endId_correct from Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenPortLookup
variable {n m a : ℕ} (B : Instance n m) (D : LocalStocks B.G B.c)

def recordEnds (index : Fin a ≃ D.Record) : End a ≃ D.End where
  toFun p := D.endAt (index p.1) p.2
  invFun z := (index.symm (D.recordOf z),z.2.2)
  left_inv := by rintro ⟨i,b⟩; simp [endAt,recordOf]
  right_inv := by
    intro z
    change D.endAt (index (index.symm (D.recordOf z))) z.2.2 = z
    rw [index.apply_symm_apply]
    rfl

/-- The displayed rows, physical gate and copy dictionary of the genuine
frozen instance. Enumeration only names local unit records. -/
noncomputable def physicalInput (index : Fin a ≃ D.Record) : Input B.G a where
  rows i := RawPaths.render (((D.stock (index i).1).get (index i).2).1,1)
  gate p := let arm := D.port (recordEnds B D index p)
            if pricedSleeve B.c arm.edge then arm.gate.val else arm.outside
  original j := if h : j < Fintype.card (Copies B.G) then some (((copyId B.G).symm ⟨j,h⟩).1) else none
  paid j := if h : j < Fintype.card (Copies B.G) then pricedSleeve B.c (((copyId B.G).symm ⟨j,h⟩).1) else false

variable (index : Fin a ≃ D.Record)

theorem physical_id (p : End a) :
    (physicalInput B D index).id p = some (copyId B.G (D.port (recordEnds B D index p)).key).val :=
  endId_correct _ p.2

private theorem physical_dictionary (k : Copies B.G) :
    (physicalInput B D index).original (copyId B.G k).val = some k.1 ∧
    (physicalInput B D index).paid (copyId B.G k).val = pricedSleeve B.c k.1 := by
  simp only [physicalInput,dif_pos (copyId B.G k).isLt]
  change some (((copyId B.G).symm (copyId B.G k)).1) = _ ∧ pricedSleeve B.c (((copyId B.G).symm (copyId B.G k)).1) = _
  rw [Equiv.symm_apply_apply]
  exact ⟨rfl,rfl⟩

variable (atom : D.Atomic) (sat : D.Saturated (pricedSleeve B.c) (fun _ => 1/2))

include atom sat

private theorem same_side {k : Key (G := B.G) (pricedSleeve B.c)} {s : Bool}
    (x : D.Fiber (pricedSleeve B.c) (good B) k s) (v : D.End)
    (key : (D.port v).key = k.val) (side : D.sideOf v = s) :
    v = D.forget (pricedSleeve B.c) (good B) ⟨k,x⟩ := by
  have mark : pricedSleeve B.c (D.port v).edge = true := by
    rw [show (D.port v).edge = k.val.1 from congrArg Prod.fst key]; exact k.property
  obtain ⟨y,hy,_⟩ := D.recover_side (pricedSleeve B.c) (good B) v mark s (side ▸ D.sideOf_gate v)
  obtain ⟨j,z⟩ := y
  have eq : j = k := Subtype.ext ((D.forget_key (pricedSleeve B.c) (good B) ⟨j,z⟩).symm.trans
    ((congrArg (fun u => (D.port u).key) hy).trans key))
  subst j
  have equal := (Fintype.card_le_one_iff.mp (fiber_card_one B D atom sat k s).le) z x
  exact hy.symm.trans (by rw [equal])

/-- The global scanner returns the partner used by physical sewing. This
holds both ways and for every numbering of the original submitted atoms. -/
theorem physical_mate (k : Key (G := B.G) (pricedSleeve B.c)) (s : Bool)
    (x : D.Fiber (pricedSleeve B.c) (good B) k s)
    (y : D.Fiber (pricedSleeve B.c) (good B) k (!s)) :
    let E := recordEnds B D index
    let p := E.symm (D.forget (pricedSleeve B.c) (good B) ⟨k,x⟩)
    let q := E.symm (D.forget (pricedSleeve B.c) (good B) ⟨k,y⟩)
    (physicalInput B D index).mate p = some (k.val.1,q) := by
  let E := recordEnds B D index
  let w {t : Bool} (z : D.Fiber (pricedSleeve B.c) (good B) k t) : D.End :=
    D.forget (pricedSleeve B.c) (good B) ⟨k,z⟩
  have side {t} (z : D.Fiber (pricedSleeve B.c) (good B) k t) : D.sideOf (w z) = t :=
    D.sideOf_forget _ _ _
  have ids {t} (z : D.Fiber (pricedSleeve B.c) (good B) k t) :
      (physicalInput B D index).id (E.symm (w z)) = some (copyId B.G k.val).val := by
    rw [physical_id]
    change some (copyId B.G (D.port (E (E.symm (w z)))).key).val = _
    rw [E.apply_symm_apply,D.forget_key]
  refine Input.mate_of_unique _ (ids x) ((physical_dictionary B D index k.val).2.trans k.property)
    (physical_dictionary B D index k.val).1 ?_ (ids y) ?_
  · intro same
    have eq := congrArg D.sideOf (E.symm.injective same)
    rw [side,side] at eq
    cases s <;> contradiction
  · intro v diff h
    rw [physical_id] at h
    have key := (copyId B.G).injective (Fin.ext (Option.some.inj h))
    by_cases old : D.sideOf (E v) = s
    · have same := same_side B D atom sat x (E v) key old
      exact (diff ((Equiv.eq_symm_apply E).mpr same)).elim
    · have newSide : D.sideOf (E v) = !s := by cases hs : D.sideOf (E v) <;> cases s <;> simp_all
      exact (Equiv.eq_symm_apply E).mpr (same_side B D atom sat y (E v) key newSide)

end Multiflow.DoubleClique.Island.Frozen.WalkTrace
