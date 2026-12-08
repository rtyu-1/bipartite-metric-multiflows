import Multiflow.Algorithm.TightEdgePaths.DoubleCliqueFrozenWalkCompare
import Multiflow.Algorithm.TightEdgePaths.DoubleCliqueFrozenWalkLoad

/-! The finite reader's total charge uses the same local record accounts
as the physical capacity budget. In quarter-units its total on an edge
equals four times the ordinary physical bill. -/
namespace Multiflow.DoubleClique.Island.Frozen.WalkTrace

open CutParity CutParity.Recovery LocalStocks PortGeometry Sewing
open private good complete from Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenSewing
open private exits from Multiflow.Algorithm.TightEdgePaths.DoubleCliqueFrozenWalkReady
variable {n m a : ℕ} {G : Network n m}
variable (B : Instance n m) (D : LocalStocks B.G B.c) (index : Fin a ≃ D.Record)
variable (valid : (physicalInput B D index).valid = true)
variable (atom : D.Atomic) (sat : D.Saturated (pricedSleeve B.c) (fun _ => 1/2))

include atom sat in
private theorem seam_cost (fee : Fin B.G.nE → ℕ) (p : End a) :
    let arm := D.port (recordEnds B D index p)
    ((physicalInput B D index).diagram valid).seamCost fee p = if pricedSleeve B.c arm.edge then fee arm.edge else 0 := by
  let arm := D.port (recordEnds B D index p)
  dsimp only
  unfold Diagram.seamCost
  have seam : ((physicalInput B D index).diagram valid).seam p = (physicalInput B D index).mate p := rfl
  rw [seam]
  change _ = if pricedSleeve B.c arm.edge then fee arm.edge else 0
  cases flag : pricedSleeve B.c arm.edge with
  | true =>
    obtain ⟨e,q,seen,_⟩ := exits B D index atom sat p flag
    obtain ⟨he,_⟩ := physical_paired B D index seen
    rw [seen,he]
    rfl
  | false =>
    cases found : (physicalInput B D index).mate p with
    | none => rfl
    | some pair =>
      obtain ⟨e,q⟩ := pair
      obtain ⟨_,h⟩ := physical_paired B D index found
      exact (Bool.noConfusion (flag.symm.trans h))

private noncomputable def nativeFee {U : Finset (Fin G.nV)} (P : Segment G U)
    (sleeve : Fin G.nE → Bool) (fee : Fin G.nE → ℕ) : ℝ :=
  (P.core.original.price fee : ℝ) + armFee sleeve (fun e => (fee e : ℝ)) P.first +
    armFee sleeve (fun e => (fee e : ℝ)) P.last

private theorem cast_fee {U V : Finset (Fin G.nV)} (eq : U = V) (P : Segment G U)
    (sleeve : Fin G.nE → Bool) (fee : Fin G.nE → ℕ) :
    nativeFee (eq ▸ P : Segment G V) sleeve fee = nativeFee P sleeve fee := by
  subst V
  rfl

include atom sat in
/-- A native row pays its interior in full, a private terminal stub in
full and one half of each paid seam. The integer accounting doubles this
row charge before distributing the seam to its two incident rows. -/
theorem physical_fragment_cost (i : Fin a) (fee : Fin B.G.nE → ℕ) :
    ((((physicalInput B D index).diagram valid).fragmentCost fee i : ℕ) : ℝ) =
      2 * D.recordFee (pricedSleeve B.c) fee (index i) := by
  let P := D.nativeSegment (index i)
  have convert : D.recordFee (pricedSleeve B.c) fee (index i) = nativeFee P (pricedSleeve B.c) fee :=
    cast_fee (baseVertex_eq (index i).1) P _ _
  rw [convert,Diagram.fragmentCost,physical_body_price,seam_cost B D index valid atom sat,
    seam_cost B D index valid atom sat]
  change ((2*(P.core.original.price fee + (if pricedSleeve B.c P.first.edge then 0 else fee P.first.edge) +
    (if pricedSleeve B.c P.last.edge then 0 else fee P.last.edge)) +
    (if pricedSleeve B.c P.first.edge then fee P.first.edge else 0) +
    (if pricedSleeve B.c P.last.edge then fee P.last.edge else 0) : ℕ) : ℝ) =
    2*nativeFee P (pricedSleeve B.c) fee
  cases hf : pricedSleeve B.c P.first.edge <;> cases hl : pricedSleeve B.c P.last.edge <;>
    simp [hf,hl,nativeFee,armFee] <;> ring

include atom sat in
/-- On a physical edge the total integer charge is exactly the established
physical bill times four: two for the doubled traversal charge and two
for the half-unit weight of each submitted row. -/
theorem physical_charge (e : Fin B.G.nE) :
    ((∑ i, ((physicalInput B D index).diagram valid).fragmentCost (fun f => if f = e then 1 else 0) i : ℕ) : ℝ) =
      4 * D.physicalBill (pricedSleeve B.c) e := by
  let fee := fun f : Fin B.G.nE => if f = e then 1 else 0
  rw [Nat.cast_sum]
  change (∑ i, ((((physicalInput B D index).diagram valid).fragmentCost fee i : ℕ) : ℝ)) = _
  simp_rw [physical_fragment_cost B D index valid atom sat]
  rw [index.sum_comp (fun r => 2*D.recordFee (pricedSleeve B.c) fee r),D.physicalBill_records (good B),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [atom r]
  change 2 * _ = 4 * ((1/2:ℝ) * D.recordFee (pricedSleeve B.c) fee r)
  ring

include atom sat in
theorem physical_charge_le (nd : NoSleeves.NoDirect B.c) (e : Fin B.G.nE) :
    (∑ i, ((physicalInput B D index).diagram valid).fragmentCost (fun f => if f = e then 1 else 0) i) ≤ 4*B.c e := by
  have eq := physical_charge B D index valid atom sat e
  have cap := (D.physical_budget sat (good B) (complete B) nd e).1
  have bound := eq.le.trans (mul_le_mul_of_nonneg_left cap (by norm_num : 0 ≤ (4:ℝ)))
  exact_mod_cast bound

end Multiflow.DoubleClique.Island.Frozen.WalkTrace
