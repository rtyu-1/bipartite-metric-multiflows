import Multiflow.Existence.Bridges.DoubleCliqueBridgeCountCompact
import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeBatchSearch

/-! Choose the retry shore by its actual ordinary mass. The two tagged
children partition the ordinary capacity other than the removed bridge;
their sizes are independent of which terminal the schedule requests. -/
namespace Multiflow.DoubleClique.Island.BridgeMassOrder

open AlgorithmArithmeticSparse OptimizedPricing.SparseNewton.Prepared
open BridgeRepair BridgeSew BridgeRouting BridgePacketRead
open private incident_keep from Multiflow.Algorithm.Bridges.DoubleCliqueBridgeRepair
open private erase_sum from Multiflow.Existence.Splitting.DoubleCliqueSleeveRigidity
variable {n m : ℕ} {G : Network n m}

private abbrev Cache (G : Network n m) := Vector (Option (Terminal n m)) G.nV

private def piece (tab : Cache G) (c : Fin G.nE → ℕ) (e : Fin G.nE) (side : Fin G.nV → Bool)
    (g : Bool) (j : Fin G.nE) :=
  let ab := G.edge j
  if j != e && tab[ab.1.val].isNone && tab[ab.2.val].isNone &&
      (side ab.1 == side (gateVertex e g)) then c j else 0

private theorem ordinary_none (v : Fin G.nV) :
    (owners G)[v.val].isNone = true ↔ CutParity.Ordinary G v := by
  rw [Option.isNone_iff_eq_none,owner_none]
  exact ⟨fun h t eq => h ⟨t,eq.symm⟩,fun h ⟨t,eq⟩ => h t eq.symm⟩

open scoped Classical in
private theorem piece_eq (c : Fin G.nE → ℕ) (e : Fin G.nE) (side : Fin G.nV → Bool)
    (closed : ∀ i,i≠e → IsOrdinaryEdge G i → side (G.edge i).1=side (G.edge i).2)
    (g : Bool) (j : Fin G.nE) :
    piece (owners G) c e side g j = (if IsOrdinaryEdge G j then bankCapacity c e side g j else 0) := by
  classical
  have test : (j != e && (owners G)[(G.edge j).1.val].isNone && (owners G)[(G.edge j).2.val].isNone &&
        (side (G.edge j).1 == side (gateVertex e g))) = true ↔
        j≠e ∧ IsOrdinaryEdge G j ∧ side (G.edge j).1 = side (gateVertex e g) := by
    simp only [Bool.and_eq_true,bne_iff_ne,ordinary_none,beq_iff_eq,IsOrdinaryEdge,CutParity.Ordinary]
    tauto
  by_cases ord : IsOrdinaryEdge G j
  · rw [if_pos ord]
    by_cases eq : j=e
    · subst j; simp [piece,bankCapacity,keep]
    · have same := incident_keep e j eq side closed (side (gateVertex e g)) (G.edge j).1 ord.1 (Or.inl rfl)
      simp only [piece,bankCapacity,test,same,ne_eq,eq,not_false_eq_true,ord,true_and]
  · simp only [piece,test,ord,false_and,and_false,if_false]

/-- Read both shore sizes using one cached terminal-owner table. -/
def masses (c : Fin G.nE → ℕ) (e : Fin G.nE) (side : Fin G.nV → Bool) : Work (Nat × Nat) :=
  let prep := ownerTable G
  let total (g : Bool) := ∑ j : Fin G.nE, piece prep.value c e side g j
  ⟨(total false,total true),prep.ops+20*G.nE+1⟩

def first (w : Nat × Nat) : Bool := decide (w.2<w.1)

private abbrev size (w : Nat × Nat) (g : Bool) := if g then w.2 else w.1

theorem first_le (w : Nat × Nat) : size w (first w) ≤ size w (!(first w)) := by
  by_cases h : w.2<w.1 <;> simp [first,size,h] <;> omega

theorem masses_eq (c : Fin G.nE → ℕ) (e : Fin G.nE) (side : Fin G.nV → Bool)
    (closed : ∀ i,i≠e → IsOrdinaryEdge G i → side (G.edge i).1=side (G.edge i).2) (g : Bool) :
    size (masses c e side).value g = ordinaryMass G (bankCapacity c e side g) := by
  classical
  have eq (b : Bool) : (∑ j, piece (owners G) c e side b j)= ordinaryMass G (bankCapacity c e side b) := by
    unfold ordinaryMass
    exact Finset.sum_congr rfl fun j _ => piece_eq c e side closed b j
  cases g <;> exact eq _

theorem masses_ops (c : Fin G.nE → ℕ) (e : Fin G.nE) (side : Fin G.nV → Bool) :
    (masses c e side).ops ≤ G.nV*(n+m)+20*G.nE+1 :=
  Nat.add_le_add_right (Nat.add_le_add_right (owner_table_ops G) _) _

theorem child_mass (c : Fin G.nE → ℕ) (e : Fin G.nE) (side : Fin G.nV → Bool) (g : Bool) (t : Terminal n m) :
    ordinaryMass (child G (gateVertex e g) t) (capacity c e side (gateVertex e g) t) =
    ordinaryMass G (bankCapacity c e side g) := by
  classical
  let w := gateVertex e g
  unfold ordinaryMass
  change (∑ i : Fin (G.nE+1), _) = _
  rw [Fin.sum_univ_add]
  have eq (j : Fin G.nE) : IsOrdinaryEdge (child G w t) (j.castAdd 1) ↔ IsOrdinaryEdge G j := by
    simp [IsOrdinaryEdge,child,CutParity.Ordinary]
  have no : ¬IsOrdinaryEdge (child G w t) ((0 : Fin 1).natAdd G.nE) := by
    intro h
    exact h.2 t (by simp [child])
  rw [Fin.sum_univ_one, if_neg no, Nat.add_zero]
  apply Finset.sum_congr rfl
  intro j _
  rw [eq,old_capacity,bankCapacity_eq]

/-- The strict descent has an additive partition, even after choosing two
different nontight tags for the two recursive calls. -/
theorem split (c : Fin G.nE → ℕ) (nd : NoSleeves.NoDirect c) (e : Fin G.nE) (ord : IsOrdinaryEdge G e)
    (side : Fin G.nV → Bool) (sep : side (G.edge e).1 ≠ side (G.edge e).2)
    (closed : ∀ j,j≠e → IsOrdinaryEdge G j → side (G.edge j).1=side (G.edge j).2) :
    (masses c e side).value.1 + (masses c e side).value.2 + c e = ordinaryMass G c := by
  classical
  change size (masses c e side).value false + size (masses c e side).value true + c e = _
  rw [masses_eq c e side closed,masses_eq c e side closed,bankCapacity_eq,bankCapacity_eq]
  have sides : side (gateVertex e true) = !(side (gateVertex (G:=G) e false)) := by
    cases h : side (G.edge e).1 <;> cases j : side (G.edge e).2 <;> simp_all [gateVertex]
  let f (j : Fin G.nE) := if IsOrdinaryEdge G j then c j else 0
  change (∑ j,_) + (∑ j,_) + c e = ∑ j,f j
  rw [←Finset.sum_add_distrib,←erase_sum e f, show f e = c e from if_pos ord]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases o : IsOrdinaryEdge G j
  · simp only [if_pos o,f]
    have acc := (shore_edge_account c nd e side closed (SaturatedCenter.pin G) (SaturatedCenter.pin G) j).1
    rw [sides]
    cases side (gateVertex (G:=G) e false) <;> simpa [Nat.add_comm] using acc
  · simp [o,f]

/-- An ordinary bridge costs one unit of total capacity and one unit of
ordinary mass. Tagging both shores adds back two terminal units. -/
noncomputable def score (G : Network n m) (c : Fin G.nE → ℕ) : ℕ :=
  2*ordinaryMass G c + ∑ j,c j

private def cachedBank (tab : Cache G) (c : Fin G.nE → ℕ) (e : Fin G.nE)
    (side : Fin G.nV → Bool) (g : Bool) (j : Fin G.nE) : ℕ :=
  let inside (v : Fin G.nV) := tab[v.val].isNone && (side v == side (gateVertex e g))
  if j != e && (inside (G.edge j).1 || inside (G.edge j).2) then c j else 0

private theorem cachedBank_eq (c : Fin G.nE → ℕ) (e : Fin G.nE)
    (side : Fin G.nV → Bool) (g) (j) : cachedBank (owners G) c e side g j=bankCapacity c e side g j := by
  have test (v : Fin G.nV) : (owners G)[v.val].isNone = decide (∀ t,v≠G.terminal t) :=
    Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using ordinary_none (G:=G) v)
  simp only [cachedBank,bankCapacity,keep,test]

/-- Compute the two child scores from one terminal-owner table. -/
def scores (c : Fin G.nE → ℕ) (e : Fin G.nE) (side : Fin G.nV → Bool) : Work (Nat × Nat) :=
  let prep := ownerTable G
  let total (g : Bool) := (∑ j,(2*piece prep.value c e side g j + cachedBank prep.value c e side g j))+1
  ⟨(total false,total true),prep.ops+48*G.nE+4⟩

theorem child_total (c : Fin G.nE → ℕ) (e : Fin G.nE) (side : Fin G.nV → Bool) (g : Bool) (t : Terminal n m) :
    (∑ j,capacity c e side (gateVertex e g) t j) = (∑ j,bankCapacity c e side g j)+1 := by
  change (∑ j : Fin (G.nE+1),_) = _
  rw [Fin.sum_univ_add,Fin.sum_univ_one]
  simp only [capacity,Fin.addCases_left,Fin.addCases_right,bankCapacity]

theorem scores_eq (c : Fin G.nE → ℕ) (e : Fin G.nE) (side : Fin G.nV → Bool)
    (closed : ∀ i,i≠e → IsOrdinaryEdge G i → side (G.edge i).1=side (G.edge i).2) (g : Bool) (t : Terminal n m) :
    size (scores c e side).value g = score (child G (gateVertex e g) t) (capacity c e side (gateVertex e g) t) := by
  have h := masses_eq c e side closed g
  unfold score
  rw [child_mass,child_total,←h]
  cases g <;> simp only [scores,size,Bool.false_eq_true,if_false,if_true,masses,
    Finset.sum_add_distrib,Finset.mul_sum,cachedBank_eq,Nat.add_assoc]

theorem scores_ops (c : Fin G.nE → ℕ) (e : Fin G.nE) (side : Fin G.nV → Bool) :
    (scores c e side).ops ≤ G.nV*(n+m)+48*G.nE+4 :=
  Nat.add_le_add_right (Nat.add_le_add_right (owner_table_ops G) _) _

theorem compact_score (c : Fin G.nE → ℕ) (T : LiveCore.View G c) :
    score T.graph T.capacity = score G c := by
  unfold score
  rw [BridgeCountCompact.compact_mass,T.sum_live c (fun _ h => h)]

theorem score_split (c : Fin G.nE → ℕ) (nd : NoSleeves.NoDirect c) (e : Fin G.nE) (unit : c e=1)
    (ord : IsOrdinaryEdge G e) (side : Fin G.nV → Bool) (sep : side (G.edge e).1≠side (G.edge e).2)
    (closed : ∀ j,j≠e → IsOrdinaryEdge G j → side (G.edge j).1=side (G.edge j).2)
    (ta tb : Terminal n m) :
    score (child G (gateVertex e false) ta) (capacity c e side (gateVertex e false) ta) +
    score (child G (gateVertex e true) tb) (capacity c e side (gateVertex e true) tb)+1=score G c := by
  classical
  have ordSplit := split c nd e ord side sep closed
  change size (masses c e side).value false + size (masses c e side).value true + c e = _ at ordSplit
  rw [masses_eq c e side closed,masses_eq c e side closed,unit] at ordSplit
  have sides : side (gateVertex e true) = !(side (gateVertex (G:=G) e false)) := by
    cases h : side (G.edge e).1 <;> cases j : side (G.edge e).2 <;> simp_all [gateVertex]
  have capSplit : (∑ j,bankCapacity c e side false j)+(∑ j,bankCapacity c e side true j)+c e=∑ j,c j := by
    rw [bankCapacity_eq,bankCapacity_eq,←Finset.sum_add_distrib,←erase_sum e c]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    have h := (shore_edge_account c nd e side closed (SaturatedCenter.pin G) (SaturatedCenter.pin G) j).1
    rw [sides]
    cases side (gateVertex (G:=G) e false) <;> simpa [Nat.add_comm] using h
  rw [unit] at capSplit
  simp only [score,child_mass,child_total]
  omega

/-- The batched single-deletion scan returns this partition directly. No
new component search is needed to size and open the two shores. -/
def ofCut (hn : 2≤n) (hm : 2≤m) (c : Fin G.nE → ℕ) (normal : UnitFour G c)
    (nd : NoSleeves.NoDirect c) (single : minimizers G c = {SaturatedCenter.pin G})
    (one : ∀ j,c j=1) (conn : NoSleeves.Connected c) (cut : BridgeBatchSearch.Cut G)
    (recur : ∀ (H : Network n m) (d : Fin H.nE → ℕ),UnitFour H d → (∀ j,d j=1) →
      ordinaryMass H d < ordinaryMass G c → Work (Table H d)) : Work (Table G c) :=
  let sizes := scores c cut.edge cut.side
  let ans := BridgeCountCompact.run hn hm c normal nd single one conn cut.edge cut.ordinary
    cut.side cut.separates cut.closed recur (first sizes.value)
  ⟨ans.value,sizes.ops+ans.ops⟩

/-- The detected bridge uses a precomputed side vector and retries only
on the smaller capacity-plus-ordinary score. The true capacities of both tagged children
are used for their normalized recursive solves. -/
def ofHit (hn : 2≤n) (hm : 2≤m) (c : Fin G.nE → ℕ) (normal : UnitFour G c)
    (nd : NoSleeves.NoDirect c) (single : minimizers G c = {SaturatedCenter.pin G})
    (one : ∀ j,c j=1) (conn : NoSleeves.Connected c) (e : Fin G.nE)
    (hit : BridgeSearch.scan G = some e)
    (recur : ∀ (H : Network n m) (d : Fin H.nE → ℕ), UnitFour H d → (∀ j,d j=1) →
      ordinaryMass H d < ordinaryMass G c → Work (Table H d)) : Work (Table G c) := by
  let reached := CutSearch.component G [e] (G.edge e).1
  let cache := Vector.ofFn fun v : Fin G.nV => decide (v ∈ reached)
  let side (v : Fin G.nV) := cache[v.val]
  have same (v : Fin G.nV) : side v=BridgeSearch.side G e v := by simp [side,cache,reached,BridgeSearch.side]
  have ord := (PositiveSweep.mem_ordinaryEdges e).mp (List.mem_of_find?_eq_some hit)
  have sep := BridgeSearch.crosses G e ord (List.find?_some hit)
  have closed := BridgeSearch.closed G e
  exact ofCut hn hm c normal nd single one conn
    ⟨e,side,ord,by simpa only [same] using sep,by simpa only [same] using closed⟩ recur

end Multiflow.DoubleClique.Island.BridgeMassOrder
