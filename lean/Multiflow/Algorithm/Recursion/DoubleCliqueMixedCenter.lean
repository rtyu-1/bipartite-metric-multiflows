import Multiflow.Algorithm.PathRecovery.DoubleCliqueLocalRecoveryAssembly
import Multiflow.Existence.Reassembly.DoubleCliquePhysicalTerminalCenters

/-! Assemble a local center with an independent physical contact at either
end. A bank meeting its own gate pays no crossing. A matched exterior
sleeve pays exactly one traversal of the original edge. -/
namespace Multiflow.DoubleClique.CutParity.Recovery

open Sewing Island
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {I : Type}
  {base : I → Fin G.nV} (seg : (i : I) → Segment G (zeroComponent G c (base i)))

inductive CenterContact (i : I) {v : Fin G.nV} (arm : Arm G (zeroComponent G c v)) where
  | atGate (same : arm.gate.val = (seg i).first.gate.val)
  | across (disjoint : Disjoint (zeroComponent G c (base i)) (zeroComponent G c v))
      (same : (seg i).first.key = arm.key)

def CenterContact.charge {i : I} {v : Fin G.nV} {arm : Arm G (zeroComponent G c v)}
    (h : CenterContact seg i arm) (fee : Fin G.nE → ℕ) : ℕ :=
  match h with
  | .atGate _ => 0
  | .across .. => fee (seg i).first.edge

variable (d : I → ℕ) {i j : I} {v : Fin G.nV} (P : Segment G (zeroComponent G c v))
  (left : CenterContact seg i P.first) (right : CenterContact seg j P.last)
  {L : ℕ} (tight : d i + (left.charge seg (cutLength c) + right.charge seg (cutLength c)) + d j = L)

/-- Realize two actual contacts with the same central core walk, including
the asymmetric terminal-to-sleeve and sleeve-to-terminal orientations. -/
def centerOfContacts : CenterRecord base seg d i j L := by
  cases left with
  | atGate l =>
    cases right with
    | atGate r => exact .internal v P l r (by simpa [CenterContact.charge] using tight)
    | across disj same => exact .neutralRight v P l disj same (by simpa [CenterContact.charge] using tight)
  | across di mi =>
    cases right with
    | atGate r => exact .neutralLeft v P di mi r (by simpa [CenterContact.charge] using tight)
    | across dj mj => exact .neutral v P di dj mi mj tight

/-- The identity holds for any physical fee, including a unit edge counter
on zero-price core edges. Thus the core is charged once in every case. -/
theorem centerOfContacts_cost (fee : Fin G.nE → ℕ) :
    ((centerOfContacts seg d P left right tight).walk base seg d).price fee =
      left.charge seg fee + P.core.original.price fee + right.charge seg fee := by
  cases left <;> cases right <;> simp [centerOfContacts,CenterRecord.walk,CenterContact.charge]

theorem centerOfContacts_hits (e : Fin G.nE) :
    (centerOfContacts seg d P left right tight).sleeveHits base seg d e =
      left.charge seg (fun f => if f = e then 1 else 0) +
        right.charge seg (fun f => if f = e then 1 else 0) := by
  cases left <;> cases right <;> simp [centerOfContacts,CenterRecord.sleeveHits,CenterContact.charge]

section Neutral
open Island.PortGeometry
variable (root : I → Terminal n m)

/-- A bank meeting a neutral arm at its true terminal already has
one half of the same-color distance. There is no payable sleeve here. -/
def neutralTerminalContact {i : I} {v} (arm : Arm G (zeroComponent G c v))
    (same : arm.gate.val = (seg i).first.gate.val)
    (dual : PinnedDuality G) (original : arm.OriginalWitness)
    (endpt : arm.outside = G.terminal (root i)) {s} (role : arm.role c arm.blue = some (.neutral s)) :
    {h : CenterContact seg i arm //
      rootDistance (c := c) base root i + h.charge seg (cutLength c) = cutScale G c} := by
  refine ⟨.atGate same,?_⟩
  have out := arm.terminal_cases dual original endpt
  rw [role] at out
  have join := arm.joins
  rw [endpt] at join
  have length := arm_price c (root i) join
  rw [same,height_on_island c (seg i).first.gate.property] at length
  exact length.symm.trans out.neutral_eq.2

/-- A matched sleeve into the neutral segment supplies the remaining
distance from the corresponding bank. -/
def neutralSleeveContact {i : I} {v} (arm : Arm G (zeroComponent G c v))
    (disjoint : Disjoint (zeroComponent G c (base i)) (zeroComponent G c v))
    (same : (seg i).first.key = arm.key) {b x y t}
    (cross : Crossing c b (seg i).first.edge (seg i).first.gate.val (seg i).first.outside x y)
    (away : (seg i).first.role c b = some (.away (root i))) (role : arm.role c b = some (.neutral t)) :
    {h : CenterContact seg i arm //
      rootDistance (c := c) base root i + h.charge seg (cutLength c) = cutScale G c} := by
  refine ⟨.across disjoint same,?_⟩
  simpa [CenterContact.charge] using price_to_neutral base seg root arm disjoint same cross away role

/-- The two independently justified half distances give a center of total
same-color length, with no additional length certificate to provide. -/
noncomputable def neutralOfContacts
    (l : {h : CenterContact seg i P.first //
      rootDistance (c := c) base root i + h.charge seg (cutLength c) = cutScale G c})
    (r : {h : CenterContact seg j P.last //
      rootDistance (c := c) base root j + h.charge seg (cutLength c) = cutScale G c}) :
    CenterRecord base seg (rootDistance (c := c) base root) i j (2 * cutScale G c) := by
  apply centerOfContacts seg _ P l.val r.val
  have := l.property
  have := r.property
  omega

end Neutral

end Multiflow.DoubleClique.CutParity.Recovery
