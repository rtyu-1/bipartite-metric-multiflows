import Multiflow.Algorithm.PathRecovery.DoubleCliqueLocalRecoveryBanks
import Mathlib.Algebra.BigOperators.Fin

/-! Index sleeve ends by the position of the physical packet and the end of
that packet. Matching these occurrences preserves parallel edges, copy bits
and the multiplicity of identical local paths. -/
namespace Multiflow.DoubleClique.CutParity.Recovery
variable {n m p q p' q' : ℕ} {G : Network n m} {U V : Finset (Fin G.nV)}

def Segment.arm (P : Segment G U) : Bool → Arm G U
  | false => P.first
  | true => P.last

abbrev Occurrence (P : List (Segment G U)) (z : Copies G) :=
  (i : Fin P.length) × {b : Bool // ((P.get i).arm b).key = z}

def Occurrence.port {P : List (Segment G U)} {z : Copies G} (i : Occurrence P z) : Arm G U :=
  (P.get i.1).arm i.2.val

theorem Occurrence.key {P : List (Segment G U)} {z : Copies G} (i : Occurrence P z) :
    i.port.key = z := i.2.property

theorem occurrence_card (P : List (Segment G U)) (z : Copies G) :
    Fintype.card (Occurrence P z) = (P.map fun s => s.armCount z).sum := by
  classical
  have one (s : Segment G U) : Fintype.card {b : Bool // (s.arm b).key = z} = s.armCount z := by
    rw [Fintype.card_subtype,Finset.card_filter,Fintype.sum_bool]
    simp [Segment.arm,Segment.armCount,List.count_cons,beq_iff_eq,Nat.add_comm]
  rw [Fintype.card_sigma]
  simp_rw [one]
  exact Fin.sum_univ_fun_getElem P (fun s => s.armCount z)

/-- Choose all packet lists before selecting a physical sleeve. Equal loads
of a common grid then yield actual bijections of indexed route ends on every
shared boundary copy simultaneously. -/
theorem match_grid_stocks {k : ℕ} (hk : 0 < k)
    {label : Fin G.nE → Bool → Terminal p q} {label' : Fin G.nE → Bool → Terminal p' q'}
    (F : Stock (localNetwork G U label)) (gridF : OnGrid k F)
    (H : Stock (localNetwork G V label')) (gridH : OnGrid k H)
    (separate : Disjoint U V) :
    ∃ (P : List (Segment G U)) (Q : List (Segment G V)),
      (∀ s ∈ P, ∃ r w, (r,w) ∈ F ∧ 0 < w ∧ segmentOf r = s) ∧
      (∀ s ∈ Q, ∃ r w, (r,w) ∈ H ∧ 0 < w ∧ segmentOf r = s) ∧
      (∀ z : Copies G,
        ¬ ((G.edge z.1).1 ∈ U ∧ (G.edge z.1).2 ∈ U) →
        ¬ ((G.edge z.1).1 ∈ V ∧ (G.edge z.1).2 ∈ V) →
        load F (copyId G z) = load H (copyId G z) →
        ∃ matchEnds : Occurrence P z ≃ Occurrence Q z, ∀ i,
          i.port.outside = (matchEnds i).port.gate.val ∧
          (matchEnds i).port.outside = i.port.gate.val) := by
  classical
  obtain ⟨P,suppP,_,countP⟩ := grid_segments hk F gridF
  obtain ⟨Q,suppQ,_,countQ⟩ := grid_segments hk H gridH
  refine ⟨P,Q,suppP,suppQ,fun z hu hv same => ?_⟩
  have eq := (countP z hu).trans ((congrArg (fun x : ℝ => (k : ℝ) * x) same).trans
    (countQ z hv).symm)
  have card : Fintype.card (Occurrence P z) = Fintype.card (Occurrence Q z) := by
    rw [occurrence_card,occurrence_card]
    exact_mod_cast eq
  let f := Fintype.equivOfCardEq card
  exact ⟨f,fun i => i.port.opposite (f i).port separate (i.key.trans (f i).key.symm)⟩

end Multiflow.DoubleClique.CutParity.Recovery
