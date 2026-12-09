import Multiflow.Center.Matchings.DoubleCliqueCenterRepairSwitch
import Multiflow.Existence.Bridges.DoubleCliqueBridgeShoreSewing
import Multiflow.Existence.Bridges.DoubleCliqueBridgeShoreData

/-! Two pairs of physical half paths can use the bridge once in each
copy. The two open shore stocks may come from different tagged graphs. -/
namespace Multiflow.DoubleClique.Island.BridgeSew
noncomputable section
open scoped Classical
open Finset CornerPackets Sewing
open private packet_pair toll from Multiflow.Center.Matchings.DoubleCliqueCenterRepairSwitch
open private edge_account from Multiflow.Existence.Bridges.DoubleCliqueBridgeShoreSewing
variable {n m : ℕ} {G : Network n m}

theorem cross_packets {u v : Fin G.nV} (e : Fin G.nE) (link : G.Joins e u v)
    (l r : Bool → Terminal n m) (L : ∀ b, Walk G (G.terminal (l b)) u)
    (R : ∀ b, Walk G (G.terminal (r b)) v) (far : ∀ b, dist (l b) (r b) = 2) :
    ∃ P : List (Route G), 4 ≤ (P.map score).sum ∧ ∀ j, bill P j ≤
      (L false).price (toll (G:=G) j) + (L true).price (toll (G:=G) j) +
      (R false).price (toll (G:=G) j) + (R true).price (toll (G:=G) j) +
      (if j=e then 2 else 0) := by
  let path (b) := (L b).append (.cons e link (R b).reverse)
  obtain ⟨P,sc,loads⟩ := packet_pair (path false) (path true) (by rw [far,far])
  refine ⟨P,sc,fun j => ?_⟩
  have hj := loads j
  simp only [path,Walk.price_append,Walk.price,Walk.price_reverse] at hj
  by_cases h : j=e
  · subst j; simp [toll] at hj ⊢; omega
  · simp [toll,h,Ne.symm h] at hj ⊢; omega

/-- Ordinary bridge endpoints never contribute to the terminal ceiling.
Even if the same root has arms on both shores, these arms add exactly. -/
theorem shore_ceiling (B : UniqueCenterFailure n m) (e : Fin B.G.nE) (ord : IsOrdinaryEdge B.G e)
    (side : Fin B.G.nV → Bool) (closed : ∀ j, j ≠ e → IsOrdinaryEdge B.G j →
      side (B.G.edge j).1 = side (B.G.edge j).2) :
    terminalCeiling B.G (shoreCapacity B.G B.c e side false) +
    terminalCeiling B.G (shoreCapacity B.G B.c e side true) = terminalCeiling B.G B.c := by
  let d := shoreCapacity B.G B.c e side
  let f := SaturatedCenter.pin B.G
  have split (j) : d false j + d true j = if j = e then 0 else B.c j :=
    (edge_account B e side closed f f j).1
  have deg (t) : degree B.G (d false) (B.G.terminal t) + degree B.G (d true) (B.G.terminal t) =
      degree B.G B.c (B.G.terminal t) := by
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
theorem grid_of_open_arms (B : UniqueCenterFailure n m) (e : Fin B.G.nE) (ord : IsOrdinaryEdge B.G e)
    (side : Fin B.G.nV → Bool) (closed : ∀ j, j ≠ e → IsOrdinaryEdge B.G j →
      side (B.G.edge j).1 = side (B.G.edge j).2)
    {u v : Fin B.G.nV} (link : B.G.Joins e u v) (b : Bool)
    (P T : List (Route B.G)) (l r : Bool → Terminal n m)
    (L : ∀ i, Walk B.G (B.G.terminal (l i)) u) (R : ∀ i, Walk B.G (B.G.terminal (r i)) v)
    (far : ∀ i, dist (l i) (r i) = 2)
    (capL : ∀ j, bill P j + (L false).price (toll (G:=B.G) j) + (L true).price (toll (G:=B.G) j) ≤
      2 * shoreCapacity B.G B.c e side b j)
    (capR : ∀ j, bill T j + (R false).price (toll (G:=B.G) j) + (R true).price (toll (G:=B.G) j) ≤
      2 * shoreCapacity B.G B.c e side (!b) j)
    (valL : 2 * terminalCeiling B.G (shoreCapacity B.G B.c e side b) ≤ ((P.map score).sum : ℝ) + 2)
    (valR : 2 * terminalCeiling B.G (shoreCapacity B.G B.c e side (!b)) ≤ ((T.map score).sum : ℝ) + 2) :
    GridOpt B.G B.c 2 := by
  obtain ⟨X,sc,loads⟩ := cross_packets e link l r L R far
  let f := SaturatedCenter.pin B.G
  apply gridOpt_of_unitPacket (by decide) B.c ((P ++ T) ++ X) (lengthOf f.val) (pinned_admissible f.val f.property)
  · intro j
    change bill ((P ++ T) ++ X) j ≤ _
    have left := capL j
    have right := capR j
    have extra := loads j
    have sum := (edge_account B e side closed f f j).1
    have split : shoreCapacity B.G B.c e side b j + shoreCapacity B.G B.c e side (!b) j =
        if j=e then 0 else B.c j := by cases b <;> simpa [Nat.add_comm] using sum
    simp only [bill,List.flatMap_append,List.map_append,List.count_append] at *
    have unit := B.one j
    by_cases h : j=e
    · subst j; simp only [if_true] at *; omega
    · simp only [if_neg h] at *; omega
  · obtain ⟨F,valid,sat⟩ := B.saturated
    have hq := (SaturatedCenter.pin_minimum F valid sat).2
    change pinnedCost B.c f = _ at hq
    change (2:ℝ) * pinnedCost B.c f ≤ (((((P ++ T) ++ X).map score).sum : ℕ) : ℝ)
    have c := shore_ceiling B e ord side closed
    have eq : terminalCeiling B.G (shoreCapacity B.G B.c e side b) +
        terminalCeiling B.G (shoreCapacity B.G B.c e side (!b)) = terminalCeiling B.G B.c := by
      cases b <;> simpa [add_comm] using c
    have four : (4:ℝ) ≤ ((X.map score).sum : ℕ) := by exact_mod_cast sc
    rw [hq]
    simp only [List.map_append,List.sum_append,Nat.cast_add]
    linarith

/-- Recombine the packets extracted from independently chosen tag
completions. The bridge orientation may start on either shore. -/
theorem sew_shores (B : UniqueCenterFailure n m) (e : Fin B.G.nE) (ord : IsOrdinaryEdge B.G e)
    (side : Fin B.G.nV → Bool) (across : side (B.G.edge e).1 ≠ side (B.G.edge e).2)
    (closed : ∀ j, j ≠ e → IsOrdinaryEdge B.G j → side (B.G.edge j).1 = side (B.G.edge j).2)
    (b : Bool) {l r : Terminal n m}
    (L : ShoreData B.G (shoreCapacity B.G B.c e side (side (gateVertex e b))) (gateVertex e b) l)
    (R : ShoreData B.G (shoreCapacity B.G B.c e side (side (gateVertex e (!b)))) (gateVertex e (!b)) r)
    (far : ∀ i, dist (L.root i) (R.root i) = 2) : GridOpt B.G B.c 2 := by
  have sides : side (gateVertex e (!b)) = !(side (gateVertex e b)) := by
    cases b <;> cases hl : side (B.G.edge e).1 <;> cases hr : side (B.G.edge e).2 <;> simp_all [gateVertex]
  have link : B.G.Joins e (gateVertex e b) (gateVertex e (!b)) := by
    cases b <;> simp [gateVertex,Network.Joins]
  exact grid_of_open_arms B e ord side closed link _ _ _ _ _ L.arm R.arm far L.budget
    (by simpa only [← sides] using R.budget) L.reward (by simpa only [← sides] using R.reward)

end
end Multiflow.DoubleClique.Island.BridgeSew
