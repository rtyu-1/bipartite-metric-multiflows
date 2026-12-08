import Multiflow.Algorithm.PathRecovery.DoubleCliqueLocalRecoveryReal
import Multiflow.Existence.Reassembly.DoubleCliquePortGeometrySewing
import Multiflow.Existence.Reassembly.DoubleCliquePortGeometryRecovery

/-! Realize a matched inward sleeve directly from the root roles of its
two indexed arms. Its height drop follows from the aggregate cut geometry. -/
namespace Multiflow.DoubleClique.CutParity.Recovery
open Island Island.PortGeometry Sewing
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {I : Type}
  (base : I → Fin G.nV) (seg : (i : I) → Segment G (zeroComponent G c (base i)))
  (root : I → Terminal n m)

private theorem inward_slope {T : Type} {s t : T} {L N : ℕ} {du dv : T → ℕ}
    (h : SleeveEnds L N du dv (some (.toward s)) (some (.away t))) :
    t = s ∧ du s = dv s + L := by
  cases h with
  | inward _ h => exact ⟨rfl,h⟩

noncomputable def Arm.role {U : Finset (Fin G.nV)} (a : Arm G U) (c : Fin G.nE → ℕ) (blue : Bool) :=
  PortGeometry.role c blue a.gate.val a.outside

theorem Arm.reverse_role {blue : Bool} {U V : Finset (Fin G.nV)} (a : Arm G U) (b : Arm G V)
    (disjoint : Disjoint U V) (same : a.key = b.key) :
    PortGeometry.role c blue a.outside a.gate.val = b.role c blue := by
  have ends := a.opposite b disjoint same
  rw [ends.1,← ends.2]
  rfl

def Arm.across {U V : Finset (Fin G.nV)} (a : Arm G U) (b : Arm G V)
    (disjoint : Disjoint U V) (same : a.key = b.key) : Walk G a.gate.val b.gate.val :=
  (.cons a.edge a.joins (.nil a.outside) : Walk G a.gate.val a.outside).castEnd
    (a.opposite b disjoint same).1

@[simp] theorem Arm.across_price {U V : Finset (Fin G.nV)} (a : Arm G U) (b : Arm G V)
    (disjoint : Disjoint U V) (same : a.key = b.key) (l : Fin G.nE → ℕ) :
    (a.across b disjoint same).price l = l a.edge := by simp [across, Walk.price]

noncomputable def rootDistance (i : I) := rootHeight c (root i) (base i)

/-- A physical arm directly incident to its designated original terminal
has exactly the remaining bank height, including for cross-only traffic. -/
noncomputable def terminalArmMatch {i : I} (atRoot : (seg i).last.outside = G.terminal (root i)) :
    PortMatch base seg root (rootDistance (c := c) base root) i := by
  have adj := (seg i).last.joins
  rw [atRoot] at adj
  exact .terminal atRoot ((arm_price c (root i) adj).trans
    (height_on_island c (seg i).last.gate.property (root i)))

/-- When the exit end faces the root and its matched entry faces away, the
root and height equations for the sewing step are forced by the geometry. -/
noncomputable def sleeveMatch {blue : Bool} {i j : I} {x y : Terminal n m}
    (disjoint : Disjoint (zeroComponent G c (base i)) (zeroComponent G c (base j)))
    (same : (seg i).last.key = (seg j).first.key)
    (cross : Crossing c blue (seg i).last.edge
      (seg i).last.gate.val (seg i).last.outside x y)
    (exitRole : (seg i).last.role c blue = some (.toward (root i)))
    (entryRole : (seg j).first.role c blue = some (.away (root j))) :
    PortMatch base seg root (rootDistance (c := c) base root) i := by
  have ends := (seg i).last.opposite (seg j).first disjoint same
  have geo := cross.sleeveEnds
  have here := exitRole
  unfold Arm.role at here entryRole
  have other : PortGeometry.role c blue (seg i).last.outside (seg i).last.gate.val =
      some (.away (root j)) := by rw [ends.1,← ends.2]; exact entryRole
  rw [here,other] at geo
  obtain ⟨sameRoot,len⟩ := inward_slope geo
  refine .sleeve j disjoint same sameRoot ?_
  dsimp only [rootDistance]
  rw [ends.1,height_on_island c (seg i).last.gate.property,
    height_on_island c (seg j).first.gate.property] at len
  rw [sameRoot]
  omega

private theorem seam_length {T : Type} {s t : T} {L N : ℕ} {du dv : T → ℕ}
    (h : SleeveEnds L N du dv (some (.away s)) (some (.away t))) :
    s ≠ t ∧ du s + L + dv t = 2*N := by cases h with | seam _ _ diff len => exact ⟨diff,len⟩

private theorem gate_length {T : Type} {s t : T} {L N : ℕ} {du dv : T → ℕ}
    (h : SleeveEnds L N du dv (some (.away s)) (some (.neutral t))) :
    du s + L = N := by cases h with | toGate _ len => exact len

variable (link : ∀ i, PortMatch base seg root (rootDistance (c := c) base root) i)

/-- A matched pair of outward arms on different balls determines a central
seam of exactly the required total length. -/
noncomputable def seamMiddle {blue : Bool} {i j : I} {x y : Terminal n m}
    (disjoint : Disjoint (zeroComponent G c (base i)) (zeroComponent G c (base j)))
    (same : (seg i).first.key = (seg j).first.key)
    (cross : Crossing c blue (seg i).first.edge
      (seg i).first.gate.val (seg i).first.outside x y)
    (ri : (seg i).first.role c blue = some (.away (root i)))
    (rj : (seg j).first.role c blue = some (.away (root j))) :
    Middle (banksOfMatches base seg root _ link) (2 * cutScale G c) i j := by
  have geo := cross.sleeveEnds
  rw [(seg i).first.reverse_role (seg j).first disjoint same,rj] at geo
  unfold Arm.role at ri
  rw [ri] at geo
  have len := (seam_length geo).2
  rw [((seg i).first.opposite (seg j).first disjoint same).1,
    height_on_island c (seg i).first.gate.property,height_on_island c (seg j).first.gate.property] at len
  exact .seam ((seg i).first.across (seg j).first disjoint same)
    (by simpa [banksOfMatches,rootDistance] using len)

/-- The link from a bank to the neutral component uses precisely the
physical edge matched at its entry arm. -/
theorem price_to_neutral {blue : Bool} {U : Finset (Fin G.nV)} {i : I} (a : Arm G U) {x y t : Terminal n m}
    (disjoint : Disjoint (zeroComponent G c (base i)) U) (same : (seg i).first.key = a.key)
    (cross : Crossing c blue (seg i).first.edge (seg i).first.gate.val
      (seg i).first.outside x y) (ri : (seg i).first.role c blue = some (.away (root i)))
    (neutral : a.role c blue = some (.neutral t)) :
    rootDistance (c := c) base root i +
      ((seg i).first.across a disjoint same).price (cutLength c) = cutScale G c := by
  have geo := cross.sleeveEnds
  unfold Arm.role at ri
  rw [ri,(seg i).first.reverse_role a disjoint same,neutral] at geo
  have len := gate_length geo
  rw [height_on_island c (seg i).first.gate.property] at len
  simpa [rootDistance] using len

/-- A neutral local record joins the two banks through its own recovered
internal walk. Its zero cost preserves both half-length identities. -/
noncomputable def neutralMiddle {i j : I} {v : Fin G.nV}
    (P : Segment G (zeroComponent G c v))
    (disjointI : Disjoint (zeroComponent G c (base i)) (zeroComponent G c v))
    (disjointJ : Disjoint (zeroComponent G c (base j)) (zeroComponent G c v))
    (matchI : (seg i).first.key = P.first.key) (matchJ : (seg j).first.key = P.last.key)
    (halfI : rootDistance (c := c) base root i + cutLength c (seg i).first.edge = cutScale G c)
    (halfJ : rootDistance (c := c) base root j + cutLength c (seg j).first.edge = cutScale G c) :
    Middle (banksOfMatches base seg root _ link) (2 * cutScale G c) i j := by
  refine .neutral P.first.gate.val ((seg i).first.across P.first disjointI matchI)
    (((seg j).first.across P.last disjointJ matchJ).append P.core.original.reverse)
    (cutScale G c) ?_ ?_ (by omega)
  · simpa [banksOfMatches] using halfI
  · simpa [banksOfMatches,P.core.zero_price] using halfJ

/-- Directly expose the center walk for a branching real assembly. Both
deterministic and branching banks use the same physical gates and heights. -/
def centerWalk {S : MatchedBanks G I} {i j : I} {L : ℕ} (M : Middle S L i j) :
    {w : Walk G (S.gate i) (S.gate j) // S.distance i + w.price S.length + S.distance j = L} := by
  cases M with
  | seam w h => exact ⟨w,h⟩
  | neutral v p q half hl hr whole =>
    exact ⟨p.append q.reverse,by rw [Walk.price_append,Walk.price_reverse]; omega⟩

end Multiflow.DoubleClique.CutParity.Recovery
