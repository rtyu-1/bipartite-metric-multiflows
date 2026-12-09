import Multiflow.Algorithm.TightEdgePaths.DoubleCliqueFrozenWalkPrice

/-! Sum signed port credits on the actual submitted table. Contributions
from matched ends cancel after splitting their common physical edge fee
in half. -/
namespace Multiflow.DoubleClique.Island.Frozen.WalkTrace
open CutParity CutParity.Recovery PortGeometry LocalStocks
variable {n m a : ℕ} {G : Network n m}

private def partnerOrSelf (D : Diagram G a) (p : End a) : End a :=
  match D.seam p with | none => p | some (_,q) => q

private theorem partnerOrSelf_twice (D : Diagram G a) : Function.Involutive (partnerOrSelf D) := by
  intro p
  cases h : D.seam p with
  | none => simp [partnerOrSelf,h]
  | some z => obtain ⟨e,q⟩ := z; simp [partnerOrSelf,h,D.symmetric _ _ _ h]

private theorem sum_paired (D : Diagram G a) {fee c : End a → ℝ} {N : ℝ}
    (free : ∀ p, D.seam p = none → fee p = c p + N)
    (seam : ∀ p e q, D.seam p = some (e,q) → fee p + fee q = c p + c q) :
    ∑ p, fee p = (∑ p, c p) + N * ∑ p, if D.seam p = none then (1:ℝ) else 0 := by
  classical
  let d := fun p => fee p - c p - N * (if D.seam p = none then 1 else 0)
  let perm := (partnerOrSelf_twice D).toPerm
  have anti (p : End a) : d (perm p) = -d p := by
    change d (partnerOrSelf D p) = _
    cases h : D.seam p with
    | none => simp [partnerOrSelf,h,d,free p h]
    | some z =>
      obtain ⟨e,q⟩ := z
      have back := D.symmetric _ _ _ h
      simp [partnerOrSelf,h,back,d]
      linarith [seam p e q h]
  have sum := Equiv.sum_comp perm d
  simp_rw [anti] at sum
  rw [Finset.sum_neg_distrib] at sum
  dsimp only [d] at sum
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,← Finset.mul_sum] at sum
  linarith

variable (B : Instance n m) (D : LocalStocks B.G B.c) (index : Fin a ≃ D.Record)

private noncomputable def armAmount {U} (u : Arm B.G U) :=
  credit (cutScale B.G B.c) (fun s => rootHeight B.c s u.gate.val) (u.role B.c u.blue)

private theorem amount_at {v} (u : Arm B.G (zeroComponent B.G B.c v)) :
    armAmount B u = credit (cutScale B.G B.c) (fun s => rootHeight B.c s v) (u.role B.c u.blue) := by
  unfold armAmount
  rw [show (fun s => rootHeight B.c s u.gate.val) = (fun s => rootHeight B.c s v) from
    funext (fun s => height_on_island B.c u.gate.property s)]

private theorem crossAmount (dual : PinnedDuality B.G) {v} (u : Arm B.G (zeroComponent B.G B.c v))
    {a : Fin n} {d : Fin m} (pure : ∀ f ∈ minimizers B.G B.c, f.val v = .midpoint a d)
    (outside : u.outside = B.G.terminal (owner u.blue a d)) :
    armAmount B u = -((minimizers B.G B.c).card : ℝ) := by
  have fixed : ∀ f ∈ minimizers B.G B.c, f.val u.gate.val = .midpoint a d :=
    fun f hf => (zeroComponent_constant B.G B.c u.gate.property f hf).symm.trans (pure f hf)
  have ro : u.role B.c u.blue = some (.toward (owner u.blue a d)) := by
    change role B.c u.blue u.gate.val u.outside = _
    rw [outside]; exact pure_owner_role B.c dual _ _ _ fixed
  simp only [armAmount,ro,credit,owner_height_at_pure B.c _ a d fixed,cutScale,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem segment_credit (dual : PinnedDuality B.G) {v}
    (P : Segment B.G (zeroComponent B.G B.c v)) (cls : SegmentClass B.c P) :
    armAmount B P.first + armAmount B P.last =
      -(cutScale B.G B.c : ℝ) * (if P.first.blue ≠ P.last.blue then 1 else 0) := by
  cases cls with
  | bank f b s u w _ er el =>
    cases f <;>
      simp only [Segment.orient,if_false,if_true,Bool.false_eq_true,Segment.reverse] at u w er el <;>
      simp [amount_at, u,w,er,el,credit]
  | neutral b s t u w _ _ _ er el =>
    simp [amount_at,u,w,er,el,credit]
  | cross a d pure diff u w =>
    rw [crossAmount B dual P.first pure u,crossAmount B dual P.last pure w]
    simp [diff,cutScale]; ring

noncomputable def portFee (p : End a) : ℝ :=
  armFee (pricedSleeve B.c) (fun e => (cutLength B.c e : ℝ)) (nativeArm B D index p)

/-- Sum of the two (unweighted) physical port prices on all rows, before
the final factor one half for each integral local atom. -/
theorem physical_port_sum (dual : PinnedDuality B.G)
    (atom : D.Atomic) (sat : D.Saturated (pricedSleeve B.c) (fun _ => 1/2)) :
    (∑ p, portFee B D index p) = (∑ p, portCredit B D index p) +
      (cutScale B.G B.c : ℝ) *
        ∑ p, if (physicalInput B D index).mate p = none then (1 : ℝ) else 0 := by
  let A := physicalInput B D index
  let valid := physical_valid B D index atom sat
  apply sum_paired (A.diagram valid)
  · intro p free
    change A.mate p = none at free
    have mark := (mate_free_iff B D index atom sat p).1 free
    let j := A.journey valid p free
    have h := terminal_credit (free_roles B D index atom sat dual free j.first_at).2
    simpa [portFee,armFee,mark] using h.symm
  · intro p e q link
    change A.mate p = some (e,q) at link
    obtain ⟨ee,key,_,_⟩ := matched_arms B D index atom sat link
    have edge : (nativeArm B D index p).edge = (nativeArm B D index q).edge := congrArg Prod.fst key
    have mark : pricedSleeve B.c (nativeArm B D index p).edge = true := by
      cases eq : pricedSleeve B.c (nativeArm B D index p).edge with
      | true => rfl
      | false => have z := (mate_free_iff B D index atom sat p).2 eq; rw [link] at z; contradiction
    have price := sleeve_credit (matched_roles B D index atom sat dual link).2
    rw [show portCredit B D index p + portCredit B D index q = (cutLength B.c e : ℝ) from price]
    rw [← ee]; simp only [portFee,armFee,← edge,mark,if_true]; ring

private theorem end_sum (f : End a → ℝ) : (∑ p, f p) = ∑ i : Fin a, (f (i,false) + f (i,true)) := by
  rw [Fintype.sum_prod_type]
  simp [Fintype.sum_bool,add_comm]

theorem record_price_sum (dual : PinnedDuality B.G)
    (classify : ∀ r : D.Record, SegmentClass B.c (D.islandSegment r))
    (atom : D.Atomic) (sat : D.Saturated (pricedSleeve B.c) (fun _ => 1/2)) :
    (∑ i : Fin a, D.recordFee (pricedSleeve B.c) (cutLength B.c) (index i)) =
    (cutScale B.G B.c : ℝ) *
      ((∑ p : End a, if (physicalInput B D index).mate p = none then (1:ℝ) else 0) -
        ∑ i : Fin a, if (D.islandSegment (index i)).first.blue ≠
          (D.islandSegment (index i)).last.blue then (1:ℝ) else 0) := by
  let arm (i : Fin a) (s : Bool) := D.liftedPort (recordEnds B D index (i,s))
  have fee (i : Fin a) (s : Bool) : portFee B D index (i,s) =
      armFee (pricedSleeve B.c) (fun e => (cutLength B.c e : ℝ)) (arm i s) :=
    (D.port_map _ (fun _ u => armFee (pricedSleeve B.c) (fun e => (cutLength B.c e : ℝ)) u)).symm
  have cre (i : Fin a) (s : Bool) : portCredit B D index (i,s) = armAmount B (arm i s) :=
    (D.port_map _ (fun _ u => armAmount B u)).symm
  have fees : (∑ i : Fin a, D.recordFee (pricedSleeve B.c) (cutLength B.c) (index i)) =
      ∑ p, portFee B D index p := by
    rw [end_sum]; apply Fintype.sum_congr; intro i
    rw [fee,fee,recordFee,CoreWalk.zero_price,Nat.cast_zero,zero_add]
    rfl
  have credits (i : Fin a) : portCredit B D index (i,false) + portCredit B D index (i,true) =
      -(cutScale B.G B.c : ℝ) * (if (D.islandSegment (index i)).first.blue ≠
        (D.islandSegment (index i)).last.blue then 1 else 0) := by
    rw [cre,cre]
    exact segment_credit B dual _ (classify _)
  rw [fees,physical_port_sum B D index dual atom sat,end_sum (portCredit B D index)]
  simp_rw [credits]
  rw [← Finset.mul_sum]; ring

end Multiflow.DoubleClique.Island.Frozen.WalkTrace
