import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeShoreRead
import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeSchedule

/-! Close or link two open shore packets on the original physical graph, with
path-count output retained in both cases of the bridge schedule. -/
namespace Multiflow.DoubleClique.Island.BridgePacketRead

open CornerPackets Sewing BridgeSew BridgeRouting GeneratorAssembly
open private toll from Multiflow.Center.Matchings.DoubleCliqueCenterRepairSwitch
variable {n m : ℕ} {G : Network n m}

abbrev Table (G : Network n m) (c : Fin G.nE → ℕ) := {ps : Counts G // Optimal G c (interpret 2 ps)}

private def unitTable (c : Fin G.nE → ℕ) (P : List (Route G)) (ok : Optimal G c (unitStock 2 P)) : Table G c := by
  let ps := P.map fun r => (r,1)
  have eq : interpret 2 ps = unitStock 2 P := by simp [interpret,ps,unitStock,List.map_map,Function.comp_def]
  exact ⟨ps,eq.symm ▸ ok⟩

private theorem packet_opt (c : Fin G.nE → ℕ) (P : List (Route G)) (l : Fin G.nE → ℝ) (adm : Admissible G l)
    (cap : ∀ j, bill P j ≤ 2*c j) (gain : (2:ℝ)*dualCost G c l ≤ ((P.map score).sum : ℕ)) :
    Optimal G c (unitStock 2 P) := (unitPacket_tight (by decide : 0<2) c P l adm cap gain).1

def close {c : Fin G.nE → ℕ} {v tag} (S : ShoreData G c v tag)
    (ne : S.root false ≠ S.root true) : Table G c := by
  have far : dist (S.root false) (S.root true) = 2 := by
    have l := S.far false
    have r := S.far true
    generalize S.root false = a at ne l ⊢
    generalize S.root true = b at ne r ⊢
    cases tag <;> cases a <;> cases b <;> simp_all [dist]
  let w := (S.arm false).append (S.arm true).reverse
  let packet := CornerWalkRead.packet w
  let R := packet.val
  have sub := packet.property.1
  have pay := packet.property.2
  let f := SaturatedCenter.pin G
  apply unitTable c (S.plain ++ R)
  apply packet_opt _ _ (lengthOf f.val) (pinned_admissible f.val f.property)
  · intro e
    have eq : bill (S.plain ++ R) e = bill S.plain e + bill R e := by simp [bill,List.count_append]
    change bill (S.plain ++ R) e ≤ _
    rw [eq]
    exact (Nat.add_le_add_left (sub e) _).trans (by simpa [w,Walk.price_append,Walk.price_reverse,Nat.add_assoc] using S.budget e)
  · have up := SaturatedCenter.cost_le_ceiling (G := G) (c := c)
    change pinnedCost c f ≤ _ at up
    change 2 * pinnedCost c f ≤ (((((S.plain ++ R).map score).sum : ℕ)) : ℝ)
    simp only [List.map_append,List.sum_append,Nat.cast_add]
    have rr : (2 : ℝ) ≤ ((R.map score).sum : ℕ) := by exact_mod_cast far.symm.trans_le pay
    linarith [S.reward]


private def cross {u v : Fin G.nV} (e : Fin G.nE) (link : G.Joins e u v)
    (l r : Bool → Terminal n m) (L : ∀ b, Walk G (G.terminal (l b)) u)
    (R : ∀ b, Walk G (G.terminal (r b)) v) (far : ∀ b, dist (l b) (r b) = 2) :
    {P : List (Route G) // 4 ≤ (P.map score).sum ∧ ∀ j, bill P j ≤
      (L false).price (toll (G:=G) j) + (L true).price (toll (G:=G) j) +
      (R false).price (toll (G:=G) j) + (R true).price (toll (G:=G) j) +
      (if j=e then 2 else 0)} := by
  let path (b) := (L b).append (.cons e link (R b).reverse)
  let first := CornerWalkRead.packet (path false)
  let next := CornerWalkRead.packet (path true)
  refine ⟨first.val++next.val,?_,fun j => ?_⟩
  · have a := (far false).symm.trans_le first.property.2
    have b := (far true).symm.trans_le next.property.2
    simpa only [List.map_append,List.sum_append] using Nat.add_le_add a b
  have use := Nat.add_le_add (first.property.1 j) (next.property.1 j)
  have hj : bill (first.val++next.val) j ≤ (path false).price (toll (G:=G) j) +
      (path true).price (toll (G:=G) j) := by simpa [bill,List.count_append,toll] using use
  simp only [path,Walk.price_append,Walk.price,Walk.price_reverse] at hj
  by_cases h : j=e
  · subst j; simp [toll] at hj ⊢; omega
  · simp [toll,h,Ne.symm h] at hj ⊢; omega

private def openTable (stock : Fin G.nE → ℕ) (nd : NoSleeves.NoDirect stock) (e : Fin G.nE) (unit : stock e = 1) (ord : IsOrdinaryEdge G e)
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
    Table G stock := by
  let cx := cross e link l r L R far
  let X := cx.val
  have sc := cx.property.1
  have loads := cx.property.2
  let f := SaturatedCenter.pin G
  apply unitTable stock ((P ++ T) ++ X)
  apply packet_opt _ _ (lengthOf f.val) (pinned_admissible f.val f.property)
  · intro j
    change bill ((P ++ T) ++ X) j ≤ _
    have left := capL j
    have right := capR j
    have extra := loads j
    have sum := (shore_edge_account stock nd e side closed f f j).1
    have split : shoreCapacity G stock e side b j + shoreCapacity G stock e side (!b) j =
        if j=e then 0 else stock j := by cases b <;> simpa [Nat.add_comm] using sum
    dsimp only [X] at *
    simp only [bill,List.flatMap_append,List.map_append,List.count_append] at *
    by_cases h : j=e
    · subst j; simp only [if_true] at *; omega
    · simp only [if_neg h] at *; omega
  · have hq := NoSleeves.center_cost stock nd f (fun _ => SaturatedCenter.pin_ordinary)
    change pinnedCost stock f = _ at hq
    change (2:ℝ) * pinnedCost stock f ≤ (((((P ++ T) ++ X).map score).sum : ℕ) : ℝ)
    have c := BridgeRouting.shore_ceiling stock nd e ord side closed
    have eq : terminalCeiling G (shoreCapacity G stock e side b) +
        terminalCeiling G (shoreCapacity G stock e side (!b)) = terminalCeiling G stock := by
      cases b <;> simpa [add_comm] using c
    have four : (4:ℝ) ≤ ((X.map score).sum : ℕ) := by exact_mod_cast sc
    rw [hq]
    simp only [List.map_append,List.sum_append,Nat.cast_add]
    linarith

/-- Recombine the packets extracted from independently chosen tag
completions. The bridge orientation may start on either shore. -/
def link (stock : Fin G.nE → ℕ) (nd : NoSleeves.NoDirect stock) (e : Fin G.nE) (unit : stock e = 1) (ord : IsOrdinaryEdge G e)
    (side : Fin G.nV → Bool) (across : side (G.edge e).1 ≠ side (G.edge e).2)
    (closed : ∀ j, j ≠ e → IsOrdinaryEdge G j → side (G.edge j).1 = side (G.edge j).2)
    (b : Bool) {l r : Terminal n m}
    (L : ShoreData G (shoreCapacity G stock e side (side (gateVertex e b))) (gateVertex e b) l)
    (R : ShoreData G (shoreCapacity G stock e side (side (gateVertex e (!b)))) (gateVertex e (!b)) r)
    (far : ∀ i, dist (L.root i) (R.root i) = 2) : Table G stock := by
  have sides : side (gateVertex e (!b)) = !(side (gateVertex e b)) := by
    cases b <;> cases hl : side (G.edge e).1 <;> cases hr : side (G.edge e).2 <;> simp_all [gateVertex]
  have link : G.Joins e (gateVertex e b) (gateVertex e (!b)) := by
    cases b <;> simp [gateVertex,Network.Joins]
  exact openTable stock nd e unit ord side closed link _ _ _ _ _ L.arm R.arm far L.budget
    (by simpa only [← sides] using R.budget) L.reward (by simpa only [← sides] using R.reward)


/-- Concatenate the two returned count tables with their submitted route
multiplicities and physical identifiers. -/
def both (stock : Fin G.nE → ℕ) (nd : NoSleeves.NoDirect stock) (e : Fin G.nE)
    (ord : IsOrdinaryEdge G e) (side : Fin G.nV → Bool)
    (closed : ∀ i, i ≠ e → IsOrdinaryEdge G i → side (G.edge i).1 = side (G.edge i).2)
    (even : InnerEuler G stock) (unit : stock e=1) (single : minimizers G stock={SaturatedCenter.pin G})
    (across : side (G.edge e).1 ≠ side (G.edge e).2) (dual : PinnedDuality G)
    (L : Table G (shoreCapacity G stock e side false)) (R : Table G (shoreCapacity G stock e side true)) :
    Table G stock := by
  refine ⟨L.val++R.val,?_⟩
  have h := BridgeRouting.close_both stock nd e ord side closed even unit single across dual 2
    _ _ L.property (grid_interpret 2 (by decide) _) R.property (grid_interpret 2 (by decide) _)
  simpa only [interpret,List.map_append] using h.1

end Multiflow.DoubleClique.Island.BridgePacketRead
