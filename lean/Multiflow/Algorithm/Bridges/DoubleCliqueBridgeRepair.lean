import Multiflow.Algorithm.Bridges.DoubleCliquePhysicalShoreQuery
import Multiflow.Existence.Splitting.DoubleCliqueSleeveRigidity

/-! One tagged recursive child of the single-bridge algorithm. Its gate
receives one physical arm in place of the deleted bridge. All old vertices
and edge IDs persist; edges on the other shore have capacity zero. -/
namespace Multiflow.DoubleClique.Island.BridgeRepair
variable {n m : ℕ} {G : Network n m}

def child (G : Network n m) (w : Fin G.nV) (t : Terminal n m) : Network n m where
  nV := G.nV
  nE := G.nE + 1
  edge := Fin.addCases G.edge (fun _ => (w,G.terminal t))
  terminal := G.terminal
  terminal_injective := G.terminal_injective

/-- Executable test for membership of an edge in the chosen shore.
Physical trials need only the two endpoints of that edge. -/
def keep (G : Network n m) (e : Fin G.nE) (side : Fin G.nV → Bool) (b : Bool) (j : Fin G.nE) : Bool :=
  let ordinary (v : Fin G.nV) := decide (∀ t, v ≠ G.terminal t)
  let inside (v : Fin G.nV) := ordinary v && (side v == b)
  (j != e) && (inside (G.edge j).1 || inside (G.edge j).2)

def capacity (c : Fin G.nE → ℕ) (e : Fin G.nE) (side : Fin G.nV → Bool)
    (w : Fin G.nV) (t : Terminal n m) : Fin (child G w t).nE → ℕ :=
  Fin.addCases (fun j => if keep G e side (side w) j then c j else 0) (fun _ => 1)

theorem keep_iff (e : Fin G.nE) (side : Fin G.nV → Bool) (b : Bool) (j : Fin G.nE) :
    keep G e side b j = true ↔ j ≠ e ∧ ∃ x, CutParity.Ordinary G x ∧ side x = b ∧
        ((G.edge j).1 = x ∨ (G.edge j).2 = x) := by
  simp only [keep, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne]
  constructor
  · rintro ⟨h,⟨ho,hb⟩|⟨ho,hb⟩⟩
    · exact ⟨h,_,ho,hb,.inl rfl⟩
    · exact ⟨h,_,ho,hb,.inr rfl⟩
  · rintro ⟨h,x,ox,hb,l|r⟩
    · exact ⟨h,.inl (l ▸ ⟨ox,hb⟩)⟩
    · exact ⟨h,.inr (r ▸ ⟨ox,hb⟩)⟩

theorem old_capacity (c : Fin G.nE → ℕ) (e : Fin G.nE) (side : Fin G.nV → Bool)
    (w : Fin G.nV) (t : Terminal n m) (j : Fin G.nE) :
    capacity c e side w t (j.castAdd 1) = shoreCapacity G c e side (side w) j := by
  classical
  have iff := keep_iff e side (side w) j
  by_cases h : keep G e side (side w) j = true
  · simp [capacity,shoreCapacity,h,iff.mp h]
  · simp only [capacity, Fin.addCases_left, if_neg h, shoreCapacity]
    exact (if_neg (iff.not.mp h)).symm

private theorem incident_keep (e j : Fin G.nE) (h : j ≠ e) (side : Fin G.nV → Bool)
    (closed : ∀ i, i ≠ e → IsOrdinaryEdge G i → side (G.edge i).1 = side (G.edge i).2)
    (b : Bool) (x : Fin G.nV) (ox : CutParity.Ordinary G x)
    (inc : (G.edge j).1 = x ∨ (G.edge j).2 = x) :
    keep G e side b j = true ↔ side x = b := by
  rw [keep_iff]
  constructor
  · rintro ⟨_,y,oy,hb,l|r⟩ <;> rcases inc with f|s
    · exact f ▸ l ▸ hb
    · subst x; subst y; exact (closed j h ⟨oy,ox⟩).symm.trans hb
    · subst x; subst y; exact (closed j h ⟨ox,oy⟩).trans hb
    · exact s ▸ r ▸ hb
  · exact fun hb => ⟨h,x,ox,hb,inc⟩

/-- Every ordinary vertex on the retained side has exactly its old
degree. Every ordinary vertex across the cut has degree zero. -/
theorem child_degree (c : Fin G.nE → ℕ) (e : Fin G.nE) (v w : Fin G.nV) (t : Terminal n m)
    (join : G.Joins e v w) (unit : c e = 1) (side : Fin G.nV → Bool) (sep : side v ≠ side w)
    (closed : ∀ j, j ≠ e → IsOrdinaryEdge G j → side (G.edge j).1 = side (G.edge j).2)
    (x : Fin G.nV) (ox : CutParity.Ordinary G x) :
    degree (child G w t) (capacity c e side w t) x = if side x = side w then degree G c x else 0 := by
  classical
  let old (j : Fin G.nE) := (if (G.edge j).1=x then c j else 0) + (if (G.edge j).2=x then c j else 0)
  let part (j : Fin G.nE) := if keep G e side (side w) j then old j else 0
  have split : degree (child G w t) (capacity c e side w t) x =
      (∑ j, part j) + (if w=x then 1 else 0) := by
    unfold degree
    change (∑ i : Fin (G.nE+1), _) = _
    rw [Fin.sum_univ_add]
    have loc (j : Fin G.nE) :
        (if ((child G w t).edge (j.castAdd 1)).1=x then capacity c e side w t (j.castAdd 1) else 0) +
        (if ((child G w t).edge (j.castAdd 1)).2=x then capacity c e side w t (j.castAdd 1) else 0) = part j := by
      by_cases h : keep G e side (side w) j <;> simp [child,capacity,part,old,h]
    simp_rw [loc]
    simp [child,capacity,(ox t).symm]
  have off (j : Fin G.nE) (h : j ≠ e) : part j = if side x = side w then old j else 0 := by
    by_cases inc : (G.edge j).1=x ∨ (G.edge j).2=x
    · simp [part,incident_keep e j h side closed _ x ox inc]
    · push_neg at inc
      simp [old,part,inc]
  have dead : part e = 0 := by simp [part,keep]
  rw [split]
  by_cases same : side x = side w
  · rw [if_pos same]
    change _ = ∑ j, old j
    have del (j : Fin G.nE) : part j + (if j=e then old e else 0) = old j := by
      by_cases h : j=e
      · subst j; simp [dead]
      · simp [h,off j h,same]
    have agg := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => del j)
    rw [Finset.sum_add_distrib] at agg
    simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true] at agg
    have other : v ≠ x := fun h => sep (h ▸ same)
    have charge : old e = if w=x then 1 else 0 := by
      rcases join with j|j <;> simp [old,j,unit,other]
    simpa [charge] using agg
  · have zero (j : Fin G.nE) : part j = 0 := by
      by_cases h : j=e
      · simpa [h] using dead
      · simp [off j h,same]
    have neq : w ≠ x := fun h => same (h ▸ rfl)
    simp [zero,neq,same]

theorem child_euler (c : Fin G.nE → ℕ) (even : InnerEuler G c) (e : Fin G.nE) (v w : Fin G.nV)
    (t : Terminal n m) (join : G.Joins e v w) (unit : c e = 1) (side : Fin G.nV → Bool)
    (sep : side v ≠ side w)
    (closed : ∀ j, j ≠ e → IsOrdinaryEdge G j → side (G.edge j).1 = side (G.edge j).2) :
    InnerEuler (child G w t) (capacity c e side w t) := by
  intro x ox
  rw [child_degree c e v w t join unit side sep closed x ox]
  split
  · exact even x ox
  · exact Even.zero

/-- One tagged recursive call strictly decreases ordinary capacity; the
new edge touches a true terminal and contributes nothing to this measure. -/
theorem child_smaller (c : Fin G.nE → ℕ) (e : Fin G.nE) (w : Fin G.nV) (t : Terminal n m)
    (unit : c e = 1) (ord : IsOrdinaryEdge G e) (side : Fin G.nV → Bool) :
    ordinaryMass (child G w t) (capacity c e side w t) < ordinaryMass G c := by
  classical
  unfold ordinaryMass
  change (∑ i : Fin (G.nE+1), _) < _
  rw [Fin.sum_univ_add]
  have eq (j : Fin G.nE) : IsOrdinaryEdge (child G w t) (j.castAdd 1) ↔ IsOrdinaryEdge G j := by
    simp [IsOrdinaryEdge,child,CutParity.Ordinary]
  have no : ¬IsOrdinaryEdge (child G w t) ((0:Fin 1).natAdd G.nE) := by
    intro h
    exact h.2 t (by simp [child])
  rw [Fin.sum_univ_one, if_neg no, Nat.add_zero]
  apply Finset.sum_lt_sum
  · intro j _
    by_cases h : IsOrdinaryEdge G j <;> simp [eq,h,capacity] <;> split <;> simp
  · refine ⟨e,Finset.mem_univ _,?_⟩
    simp [eq,ord,capacity,keep,unit]

end Multiflow.DoubleClique.Island.BridgeRepair
