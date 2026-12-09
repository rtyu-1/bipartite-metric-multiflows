import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeMassOrder
import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeChildTerminals
import Mathlib.Data.Nat.Sqrt

/-! The three-small/one-large retry tree pays a local quadratic-times-square-
root price at every bridge. Its total polynomial exponent is seven halves.
The credit uses the actual additive ordinary mass of the physical shores. -/
namespace Multiflow.DoubleClique.Island.BridgeTreeCredit

open BridgeMassOrder
variable {n m : ℕ} {G : Network n m}

/-- On unit-capacity inputs the physical score is linear in the original
edge count, including ordinary-free terminal banks. -/
theorem score_le_edges (c : Fin G.nE→ℕ) (unit : ∀j,c j≤1) : BridgeMassOrder.score G c≤3*G.nE := by
  classical
  have mass : (∑j,c j)≤G.nE := (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => unit j)).trans_eq (by simp)
  have ordinary : ordinaryMass G c≤∑j,c j := by
    unfold ordinaryMass
    apply Finset.sum_le_sum
    intro j _
    split <;> omega
  unfold BridgeMassOrder.score
  omega

/-- The compressed tagged input's vertex and edge slots fit in this
shore's own recursive score, regardless of the initial terminal arities. -/
theorem compact_slots (c : Fin G.nE→ℕ) (one : ∀j,c j=1) :
    let T := (ActiveTerminals.prepare G 2 2).value
    T.graph.nV+T.graph.nE≤3*BridgeMassOrder.score G c+4 := by
  dsimp only
  have width := BridgeChildTerminals.size G
  have mass : (∑j,c j)=G.nE := by simp [one]
  change (ActiveTerminals.prepare G 2 2).value.graph.nV+G.nE≤_
  unfold BridgeMassOrder.score
  omega

def localPrice (b : Nat) := (b+1)^2*((b+1).sqrt+1)
def budget (b : Nat) := (b+1)^3*((b+1).sqrt+1)

private theorem cubic {s t b : Nat} (small : s≤t) (lost : s+t<b) :
    3*(s+1)^3+(t+1)^3+(b+1)^2 ≤ (b+1)^3 := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le small
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (show s+(s+u)+1≤b by omega)
  ring_nf
  omega

/-- Uniform for both sparse retry outcomes. The lost bridge unit suffices
for the physical graph price even when one shore has zero ordinary mass. -/
theorem step {s t b : Nat} (small : s≤t) (lost : s+t<b) :
    3*budget s+budget t+localPrice b ≤ budget b := by
  let F := (b+1).sqrt+1
  have fs : (s+1).sqrt+1≤F := Nat.add_le_add_right (Nat.sqrt_le_sqrt (by omega)) 1
  have ft : (t+1).sqrt+1≤F := Nat.add_le_add_right (Nat.sqrt_le_sqrt (by omega)) 1
  calc
    _ ≤ 3*((s+1)^3*F)+(t+1)^3*F+(b+1)^2*F := by
      unfold budget localPrice
      exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left _ fs))
        (Nat.mul_le_mul_left _ ft)) _
    _ = (3*(s+1)^3+(t+1)^3+(b+1)^2)*F := by ring
    _ ≤ _ := Nat.mul_le_mul_right F (cubic small lost)

/-- Extra probes associated to freshly exposed small-shore edges can be
charged on the large physical graph. Equal shores attain the cubic part
of this inequality exactly. -/
theorem step_weighted {s t b : Nat} (small : s≤t) (lost : s+t<b) :
    3*budget s+budget t+(s+1)*localPrice b ≤ budget b := by
  have cubic : 3*(s+1)^3+(t+1)^3+(s+1)*(b+1)^2≤(b+1)^3 := by
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le small
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (show s+(s+u)+1≤b by omega)
    ring_nf
    omega
  let F := (b+1).sqrt+1
  have fs : (s+1).sqrt+1≤F := Nat.add_le_add_right (Nat.sqrt_le_sqrt (by omega)) 1
  have ft : (t+1).sqrt+1≤F := Nat.add_le_add_right (Nat.sqrt_le_sqrt (by omega)) 1
  calc
    _ ≤ 3*((s+1)^3*F)+(t+1)^3*F+(s+1)*((b+1)^2*F) :=
      Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left _ fs))
        (Nat.mul_le_mul_left _ ft)) _
    _ = (3*(s+1)^3+(t+1)^3+(s+1)*(b+1)^2)*F := by ring
    _ ≤ _ := Nat.mul_le_mul_right F cubic

/-- Sum the measured stage recurrence over all levels, permitting finite
leaf solvers on either shore in place of recursive calls. -/
theorem total (K : Nat) (cost : Nat → Nat) (stage : ∀ b,cost b≤K*budget b ∨
    ∃ s t,s≤t ∧ s+t<b ∧ cost b≤K*localPrice b+3*cost s+cost t) :
    ∀ b,cost b≤K*budget b := by
  intro b
  induction b using Nat.strong_induction_on with
  | h b ih =>
    rcases stage b with leaf|⟨s,t,small,lost,paid⟩
    · exact leaf
    have hs := ih s (by omega)
    have ht := ih t (by omega)
    calc
      _ ≤ K*localPrice b+3*(K*budget s)+K*budget t :=
        paid.trans (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 3 hs) _) ht)
      _ = K*(3*budget s+budget t+localPrice b) := by ring
      _ ≤ _ := Nat.mul_le_mul_left K (step small lost)

/-- Sum a recurrence which probes up to small shore size plus one affected
locations of the parent at each bridge. -/
theorem total_weighted (K : Nat) (cost : Nat → Nat) (stage : ∀ b,cost b≤K*budget b ∨
    ∃ s t,s≤t ∧ s+t<b ∧ cost b≤K*((s+1)*localPrice b)+3*cost s+cost t) :
    ∀ b,cost b≤K*budget b := by
  intro b
  induction b using Nat.strong_induction_on with
  | h b ih =>
    rcases stage b with leaf|⟨s,t,small,lost,paid⟩
    · exact leaf
    have hs := ih s (by omega)
    have ht := ih t (by omega)
    calc
      _ ≤ K*((s+1)*localPrice b)+3*(K*budget s)+K*budget t :=
        paid.trans (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 3 hs) _) ht)
      _ = K*(3*budget s+budget t+(s+1)*localPrice b) := by ring
      _ ≤ _ := Nat.mul_le_mul_left K (step_weighted small lost)

/-- Charge the two actual tagged networks. The order and masses come
from the same physical sector scan used by the public bridge reader. -/
theorem physical (c : Fin G.nE → ℕ) (nd : NoSleeves.NoDirect c) (e : Fin G.nE) (unit : c e=1)
    (ord : IsOrdinaryEdge G e) (side : Fin G.nV → Bool) (sep : side (G.edge e).1≠side (G.edge e).2)
    (closed : ∀ j,j≠e → IsOrdinaryEdge G j → side (G.edge j).1=side (G.edge j).2)
    (ta tb : Terminal n m) :
    let a := first (masses c e side).value
    let size (g : Bool) (t : Terminal n m) := ordinaryMass (BridgeRepair.child G (gateVertex e g) t)
      (BridgeRepair.capacity c e side (gateVertex e g) t)
    3*budget (size a ta)+budget (size (!a) tb)+localPrice (ordinaryMass G c)≤budget (ordinaryMass G c) := by
  dsimp only
  rw [child_mass,child_mass,←masses_eq c e side closed,←masses_eq c e side closed]
  let w := (masses c e side).value
  have le := first_le w
  have both := BridgeMassOrder.split c nd e ord side sep closed
  rw [unit] at both
  change w.1+w.2+1=ordinaryMass G c at both
  apply step le
  cases h : first w <;> simp only [h,Bool.not_true,Bool.not_false]
  · change w.1+w.2<ordinaryMass G c
    omega
  · change w.2+w.1<ordinaryMass G c
    omega

/-- The public schedule orders by this score. Its credit controls every
active edge, including the many terminal edges of a sparse ordinary shore. -/
theorem physical_score (c : Fin G.nE → ℕ) (nd : NoSleeves.NoDirect c) (e : Fin G.nE) (unit : c e=1)
    (ord : IsOrdinaryEdge G e) (side : Fin G.nV → Bool) (sep : side (G.edge e).1≠side (G.edge e).2)
    (closed : ∀ j,j≠e → IsOrdinaryEdge G j → side (G.edge j).1=side (G.edge j).2)
    (ta tb : Terminal n m) :
    let a := first (scores c e side).value
    let childScore (g : Bool) (t : Terminal n m) := BridgeMassOrder.score (BridgeRepair.child G (gateVertex e g) t)
      (BridgeRepair.capacity c e side (gateVertex e g) t)
    3*budget (childScore a ta)+budget (childScore (!a) tb)+localPrice (BridgeMassOrder.score G c)≤budget (BridgeMassOrder.score G c) := by
  dsimp only
  rw [←scores_eq c e side closed,←scores_eq c e side closed]
  let w := (scores c e side).value
  have le := first_le w
  have both := score_split c nd e unit ord side sep closed ta tb
  rw [←scores_eq c e side closed,←scores_eq c e side closed] at both
  change w.1+w.2+1=BridgeMassOrder.score G c at both
  apply step le
  cases h : first w <;> simp only [h,Bool.not_true,Bool.not_false]
  · change w.1+w.2<BridgeMassOrder.score G c
    omega
  · change w.2+w.1<BridgeMassOrder.score G c
    omega

end Multiflow.DoubleClique.Island.BridgeTreeCredit
