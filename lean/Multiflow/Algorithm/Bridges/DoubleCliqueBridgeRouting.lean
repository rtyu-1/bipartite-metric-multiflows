import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeRepair
import Multiflow.Existence.Bridges.DoubleCliqueBridgeCrossPackets

/-! Reassemble the stocks returned on two independent physical shores.
The bridge can be unused, or can carry the two half-packets supplied
by independently chosen tagged calls. -/
namespace Multiflow.DoubleClique.Island.BridgeRouting
open Finset CornerPackets Sewing BridgeSew
open private toll from Multiflow.Center.Matchings.DoubleCliqueCenterRepairSwitch
open private pasted from Multiflow.Existence.Bridges.DoubleCliqueBridgeShoreSewing
variable {n m : ℕ} {G : Network n m}
/-- Ordinary bridge endpoints never contribute to the terminal ceiling.
Even if the same root has arms on both shores, these arms add exactly. -/
theorem shore_ceiling (stock : Fin G.nE → ℕ) (nd : NoSleeves.NoDirect stock) (e : Fin G.nE) (ord : IsOrdinaryEdge G e)
    (side : Fin G.nV → Bool) (closed : ∀ j, j ≠ e → IsOrdinaryEdge G j →
      side (G.edge j).1 = side (G.edge j).2) :
    terminalCeiling G (shoreCapacity G stock e side false) +
    terminalCeiling G (shoreCapacity G stock e side true) = terminalCeiling G stock := by
  let d := shoreCapacity G stock e side
  let f := SaturatedCenter.pin G
  have split (j) : d false j + d true j = if j = e then 0 else stock j :=
    (shore_edge_account stock nd e side closed f f j).1
  have deg (t) : degree G (d false) (G.terminal t) + degree G (d true) (G.terminal t) =
      degree G stock (G.terminal t) := by
    unfold degree
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : j=e
    · subst j; simp [ord.1 t,ord.2 t]
    · have eq := split j; rw [if_neg h] at eq
      split_ifs <;> omega
  unfold terminalCeiling
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun t _ => by exact_mod_cast deg t)

/-- An abstract shore budget sufficient for sewing. Individual walks have
their original physical edge identifiers and are billed in half-units. -/
private theorem grid_of_open_arms (stock : Fin G.nE → ℕ) (nd : NoSleeves.NoDirect stock) (e : Fin G.nE) (unit : stock e = 1) (ord : IsOrdinaryEdge G e)
    (side : Fin G.nV → Bool) (closed : ∀ j, j ≠ e → IsOrdinaryEdge G j →
      side (G.edge j).1 = side (G.edge j).2)
    {u v : Fin G.nV} (link : G.Joins e u v) (b : Bool)
    (P T : List (Route G)) (l r : Bool → Terminal n m)
    (L : ∀ i, Walk G (G.terminal (l i)) u) (R : ∀ i, Walk G (G.terminal (r i)) v)
    (far : ∀ i, dist (l i) (r i) = 2)
    (capL : ∀ j, bill P j + (L false).price (toll (G:=G) j) + (L true).price (toll (G:=G) j) ≤
      2 * shoreCapacity G stock e side b j)
    (capR : ∀ j, bill T j + (R false).price (toll (G:=G) j) + (R true).price (toll (G:=G) j) ≤
      2 * shoreCapacity G stock e side (!b) j)
    (valL : 2 * terminalCeiling G (shoreCapacity G stock e side b) ≤ ((P.map score).sum : ℝ) + 2)
    (valR : 2 * terminalCeiling G (shoreCapacity G stock e side (!b)) ≤ ((T.map score).sum : ℝ) + 2) :
    GridOpt G stock 2 := by
  obtain ⟨X,sc,loads⟩ := cross_packets e link l r L R far
  let f := SaturatedCenter.pin G
  apply gridOpt_of_unitPacket (by decide) stock ((P ++ T) ++ X) (lengthOf f.val) (pinned_admissible f.val f.property)
  · intro j
    change bill ((P ++ T) ++ X) j ≤ _
    have left := capL j
    have right := capR j
    have extra := loads j
    have sum := (shore_edge_account stock nd e side closed f f j).1
    have split : shoreCapacity G stock e side b j + shoreCapacity G stock e side (!b) j =
        if j=e then 0 else stock j := by cases b <;> simpa [Nat.add_comm] using sum
    simp only [bill,List.flatMap_append,List.map_append,List.count_append] at *
    by_cases h : j=e
    · subst j; simp only [if_true] at *; omega
    · simp only [if_neg h] at *; omega
  · have hq := NoSleeves.center_cost stock nd f (fun _ => SaturatedCenter.pin_ordinary)
    change pinnedCost stock f = _ at hq
    change (2:ℝ) * pinnedCost stock f ≤ (((((P ++ T) ++ X).map score).sum : ℕ) : ℝ)
    have c := shore_ceiling stock nd e ord side closed
    have eq : terminalCeiling G (shoreCapacity G stock e side b) +
        terminalCeiling G (shoreCapacity G stock e side (!b)) = terminalCeiling G stock := by
      cases b <;> simpa [add_comm] using c
    have four : (4:ℝ) ≤ ((X.map score).sum : ℕ) := by exact_mod_cast sc
    rw [hq]
    simp only [List.map_append,List.sum_append,Nat.cast_add]
    linarith

/-- Recombine the packets extracted from independently chosen tag
completions. The bridge orientation may start on either shore. -/
theorem link (stock : Fin G.nE → ℕ) (nd : NoSleeves.NoDirect stock) (e : Fin G.nE) (unit : stock e = 1) (ord : IsOrdinaryEdge G e)
    (side : Fin G.nV → Bool) (across : side (G.edge e).1 ≠ side (G.edge e).2)
    (closed : ∀ j, j ≠ e → IsOrdinaryEdge G j → side (G.edge j).1 = side (G.edge j).2)
    (b : Bool) {l r : Terminal n m}
    (L : ShoreData G (shoreCapacity G stock e side (side (gateVertex e b))) (gateVertex e b) l)
    (R : ShoreData G (shoreCapacity G stock e side (side (gateVertex e (!b)))) (gateVertex e (!b)) r)
    (far : ∀ i, dist (L.root i) (R.root i) = 2) : GridOpt G stock 2 := by
  have sides : side (gateVertex e (!b)) = !(side (gateVertex e b)) := by
    cases b <;> cases hl : side (G.edge e).1 <;> cases hr : side (G.edge e).2 <;> simp_all [gateVertex]
  have link : G.Joins e (gateVertex e b) (gateVertex e (!b)) := by
    cases b <;> simp [gateVertex,Network.Joins]
  exact grid_of_open_arms stock nd e unit ord side closed link _ _ _ _ _ L.arm R.arm far L.budget
    (by simpa only [← sides] using R.budget) L.reward (by simpa only [← sides] using R.reward)


/-- Two independently closed shore solutions concatenate on the original
physical graph. The minimizing dual on each shore is pasted with the
other one, so all feasible real competitors are covered. -/
theorem close_both (stock : Fin G.nE → ℕ) (nd : NoSleeves.NoDirect stock) (e : Fin G.nE)
    (ord : IsOrdinaryEdge G e) (side : Fin G.nV → Bool)
    (closed : ∀ i, i ≠ e → IsOrdinaryEdge G i → side (G.edge i).1 = side (G.edge i).2)
    (even : InnerEuler G stock) (unit : stock e = 1)
    (single : minimizers G stock = {SaturatedCenter.pin G})
    (across : side (G.edge e).1 ≠ side (G.edge e).2) (dual : PinnedDuality G)
    (k : ℕ) (L R : Stock G)
    (left : Optimal G (shoreCapacity G stock e side false) L) (lg : OnGrid k L)
    (right : Optimal G (shoreCapacity G stock e side true) R) (rg : OnGrid k R) :
    Optimal G stock (L++R) ∧ OnGrid k (L++R) := by
  let c := shoreCapacity G stock e side
  have exists_min (b : Bool) : (minimizers G (c b)).Nonempty := by
    have h := (all_minimizers_price (c b) dual).1
    unfold cutScale at h
    exact Finset.card_pos.mp (by omega)
  obtain ⟨f,mf⟩ := exists_min false
  obtain ⟨g,mg⟩ := exists_min true
  have lf := tight_at_minimizer (c false) dual left mf
  have rt := tight_at_minimizer (c true) dual right mg
  have cs := erased_price_of_unique stock even nd single e unit ord side across closed (pasted side f g)
  have price : pinnedCost (c false) f + pinnedCost (c true) g =
      pinnedCost (fun j => if j=e then 0 else stock j) (pasted side f g) := by
    unfold pinnedCost dualCost
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => (shore_edge_account stock nd e side closed f g j).2)
  have valid : Feasible G stock (L++R) := by
    refine ⟨fun a ha => (List.mem_append.mp ha).elim (left.1.1 a) (right.1.1 a), fun j => ?_⟩
    have cap : c false j + c true j ≤ stock j := by
      rw [(shore_edge_account stock nd e side closed f g j).1]
      split <;> simp
    have capR : (c false j : ℝ) + c true j ≤ stock j := by exact_mod_cast cap
    simpa [load] using (add_le_add (left.1.2 j) (right.1.2 j)).trans capR
  refine ⟨⟨valid,fun T ht => (value_le_ceiling ht).trans ?_⟩,?_⟩
  · rw [← price,← lf,← rt] at cs
    simpa [value] using cs
  · exact fun a ha => (List.mem_append.mp ha).elim (lg a) (rg a)

end Multiflow.DoubleClique.Island.BridgeRouting
