import Multiflow.Algorithm.PathRecovery.DoubleCliqueLocalRecoveryFlow
import Multiflow.Complexity.Arithmetic.DoubleCliqueZeroComponents

/-! Convert matches of actual arms into native directed bank steps. The
opposite endpoint, positivity and internal zero cost follow from the physical
copies and ordinary zero components. -/
namespace Multiflow.DoubleClique.CutParity.Recovery
open Sewing
variable {n m : ℕ} {G : Network n m} {U V : Finset (Fin G.nV)}

/-- A physical sleeve matched on disjoint islands takes each gate to the
outside endpoint recorded by the other side, also for parallel edges. -/
theorem Arm.opposite (a : Arm G U) (b : Arm G V) (separate : Disjoint U V)
    (same : a.key = b.key) : a.outside = b.gate.val ∧ b.outside = a.gate.val := by
  have edges : a.edge = b.edge := congrArg Prod.fst same
  have different : a.gate.val ≠ b.gate.val := by
    intro eq
    exact Finset.disjoint_left.mp separate a.gate.property (eq ▸ b.gate.property)
  have adj := a.joins
  rw [edges] at adj
  rcases adj with ha|ha <;> rcases b.joins with hb|hb <;>
    have eq := Prod.mk.inj (ha.symm.trans hb) <;> aesop

def Segment.toOutside (P : Segment G U) : Walk G P.first.gate.val P.last.outside :=
  P.core.original.append (.cons P.last.edge P.last.joins (.nil _))

variable {c : Fin G.nE → ℕ}

theorem CoreWalk.zero_price {base : Fin G.nV} {u v : ↥(zeroComponent G c base)}
    (w : CoreWalk G _ u v) : w.original.price (Island.cutLength c) = 0 := by
  rw [w.price_original,List.sum_eq_zero_iff]
  intro x hx
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
  exact zero_of_internal_edge G c base _ (w.internal_key z hz).1 (w.internal_key z hz).2

@[simp] theorem Segment.toOutside_price {base : Fin G.nV}
    (P : Segment G (zeroComponent G c base)) :
    P.toOutside.price (Island.cutLength c) = Island.cutLength c P.last.edge := by
  simp [toOutside,P.core.zero_price,Walk.price]

variable {I : Type} (base : I → Fin G.nV)
  (seg : (i : I) → Segment G (zeroComponent G c (base i)))
  (root : I → Terminal n m) (d : I → ℕ)

/-- The input is a match of individual physical copies and endpoint height
data. Both the link walk and its positivity are constructed below. -/
inductive PortMatch (i : I) where
  | terminal (atRoot : (seg i).last.outside = G.terminal (root i))
      (height : Island.cutLength c (seg i).last.edge = d i)
  | sleeve (j : I)
      (separate : Disjoint (zeroComponent G c (base i)) (zeroComponent G c (base j)))
      (same : (seg i).last.key = (seg j).first.key) (sameRoot : root j = root i)
      (height : Island.cutLength c (seg i).last.edge + d j = d i)

noncomputable def PortMatch.toStep {i : I} (link : PortMatch base seg root d i) :
    BankStep G (Island.cutLength c) (fun j => (seg j).first.gate.val) root d i := by
    cases link with
    | terminal atRoot height =>
      exact .terminal ((seg i).toOutside.castEnd atRoot) (by simpa)
    | sleeve j separate same sameRoot height =>
      have ends := ((seg i).last.opposite (seg j).first separate same).1
      have ord := zeroComponent_ordinary G c (seg j).first.gate.property
      have pos := positive_of_ordinary_crossing G c (seg i).last.edge (seg i).last.joins
        (seg i).last.gate.property (seg i).last.exterior (ends ▸ ord)
      exact .sleeve j ((seg i).toOutside.castEnd ends) sameRoot (by simpa)
        (by simpa)

/-- Following the matched copy out of each recovered segment supplies every
field of the native sewing system. No walk through an island is input. -/
noncomputable def banksOfMatches (link : ∀ i, PortMatch base seg root d i) : MatchedBanks G I where
  length := Island.cutLength c
  gate := fun i => (seg i).first.gate.val
  root := root
  distance := d
  step i := (link i).toStep base seg root d

end Multiflow.DoubleClique.CutParity.Recovery
