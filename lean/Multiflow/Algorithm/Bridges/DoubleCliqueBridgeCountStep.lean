import Multiflow.Existence.Bridges.DoubleCliqueBridgeRootSweep
import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeRichRead
import Multiflow.Complexity.Recursion.DoubleCliqueBridgeCountSchedule

/-! Single-bridge dispatch on original path counts. Both gate lists are
built once, and a child is called only at the nontight tag requested by
the sparse-shore schedule. A rich shore uses an independent two-pole solve. -/
namespace Multiflow.DoubleClique.Island.BridgeCountStep

open AlgorithmArithmeticSparse OptimizedPricing BridgeRouting BridgeSew BridgeRepair GateQuery EdgePriceQuery BridgePacketRead
variable {n m : ℕ} {G : Network n m}

private def tagFor (hn : 2≤n) (hm : 2≤m) (l r : List (T n m))
    (sparse : ∀ x∈l, ∀ y∈l, x=y)
    (mono : (∀ i : Fin n, Sum.inl i ∉ r) ∨ (∀ j : Fin m, Sum.inr j ∉ r)) :
    {t : T n m // chooseTag l r = some t} := by
  let out := chooseTag l r
  have good : out.isSome := by
    obtain ⟨t,ht⟩ := chooseTag_some hn hm l r sparse mono
    simp [out,ht]
  exact ⟨out.get good,(Option.some_get good).symm⟩

section Physical

variable (hn : 2≤n) (hm : 2≤m) (stock : Fin G.nE → ℕ) (nd : NoSleeves.NoDirect stock)
    (even : InnerEuler G stock) (single : minimizers G stock = {SaturatedCenter.pin G})
    (one : ∀ j, stock j=1) (conn : NoSleeves.Connected stock)
    (e : Fin G.nE) (ord : IsOrdinaryEdge G e) (side : Fin G.nV → Bool)
    (sep : side (G.edge e).1 ≠ side (G.edge e).2)
    (closed : ∀ j, j≠e → IsOrdinaryEdge G j → side (G.edge j).1=side (G.edge j).2)
    (recur : ∀ (g : Bool) (t : Terminal n m), let w := gateVertex e g
      Work (Table (child G w t) (capacity stock e side w t)))

private def route (list : Bool → List (T n m)) (first : Bool)
    (spec : ∀ g, list g = tightRoots G (gateVertex e g) (bankCapacity stock e side g)
      (BoundedQuery.value (by omega : 0<n) (by omega : 0<m) (bankCapacity stock e side g))
      (fun H => BoundedQuery.value (G:=H) (by omega) (by omega))) : Work (Table G stock) := by
  let dual := pinned_minmax G (by omega : 0<n) (by omega : 0<m)
  let bank := bankCapacity stock e side
  let oracle (H : Network n m) := BoundedQuery.value (G:=H) (by omega : 0<n) (by omega : 0<m)
  have correct (H : Network n m) : ExactValue H (oracle H) := BoundedQuery.exact_value (by omega) (by omega)
  have gate (g : Bool) : CutParity.Ordinary G (gateVertex e g) := by
    cases g <;> simp only [gateVertex, Bool.false_eq_true, if_false, if_true] <;>
      first | exact ord.1 | exact ord.2
  have joins (g : Bool) : G.Joins e (gateVertex e (!g)) (gateVertex e g) := by
    cases g <;> simp [gateVertex,Network.Joins]
  have separated (g : Bool) : side (gateVertex e (!g)) ≠ side (gateVertex e g) := by
    cases g <;> simp [gateVertex,sep,sep.symm]
  have tested (g : Bool) (t : T n m) :
      t ∈ list g ↔ ∃ f ∈ minimizers G (bank g), f.val (gateVertex e g)=natural t := by
    rw [spec]
    exact GateQuery.mem_tightRoots (bank g) _ (gate g) oracle correct t
  have mono (g : Bool) : (∀ a : Fin n, Sum.inl a ∉ list g) ∨ (∀ b : Fin m, Sum.inr b ∉ list g) := by
    by_cases h : ∀ a : Fin n, Sum.inl a ∉ list g
    · exact Or.inl h
    push_neg at h
    obtain ⟨a,ha⟩ := h
    refine Or.inr (fun b hb => ?_)
    have witness (t : T n m) (ht : t ∈ list g) :
        ∃ f : Pinned G, f.val (gateVertex e g) = natural t ∧ pinnedCost (erase stock e) f = terminalCeiling G stock := by
      apply (mem_physical_shore_roots stock nd e _ side closed even single (one e) ord sep
        (gate g) oracle correct t).mp
      rw [spec] at ht
      simpa only [bankCapacity_eq] using ht
    obtain ⟨f,fw,fv⟩ := witness _ ha
    obtain ⟨h,hw,hv⟩ := witness _ hb
    exact physical_roots_monochrome stock nd e _ side closed _ (joins g) (gate (!g))
      (gate g) (separated g) even single (one e) a b f h fw hw fv hv

  let call (g : Bool) (t : T n m) (h : t ∉ list g) : Work (ShoreData G (bank g) (gateVertex e g) t) :=
    let childAns := recur g t
    ⟨by
      rw [show bank g = _ from bankCapacity_eq stock e side g]
      exact BridgeShoreRead.readChild (by omega) (by omega) stock nd even single e (one e) ord side sep closed g t
        (by simpa only [bank,bankCapacity_eq] using (tested g t).not.mp h) childAns.value,childAns.ops⟩
  let rich (g : Bool) (s t : T n m) (hs : pair? (list g) = some (s,t)) : Work (Table G (bank g)) :=
    BridgeRichRead.ofIntervals (by omega) (by omega) (bank g) s t (pair_spec hs).2.2 (by
      obtain ⟨ms,mt,far⟩ := pair_spec hs
      obtain ⟨f,fm,fs⟩ := (tested g s).mp ms
      obtain ⟨h,hh,ht⟩ := (tested g t).mp mt
      simp only [bank,bankCapacity_eq] at fm hh ⊢
      exact rich_intervals stock nd even single one conn dual e _ _ (joins g) (gate (!g))
        (gate g) side (separated g) closed s t far f h fs ht fm hh)
  let finish (g : Bool) (ans : Work (BridgeCountSchedule.Outcome G (bank g) (bank (!g))
      (gateVertex e g) (gateVertex e (!g)))) : Work (Table G stock) :=
    ⟨BridgeCountSchedule.finish stock nd even single dual e (one e) ord side sep closed g ans.value,ans.ops⟩
  cases X : pair? (list first) with
  | none =>
    let s := tagFor hn hm _ _ (sparse_of_no_pair X (mono first)) (mono (!first))
    cases Y : pair? (list (!first)) with
    | none =>
      let t := tagFor hn hm _ _ (sparse_of_no_pair Y (mono (!first))) (mono first)
      exact finish first (BridgeCountSchedule.runSparse _ _ (call first) (call (!first)) s.val t.val s.property t.property)
    | some y =>
      exact finish first (BridgeCountSchedule.runSparseRich _ _ (call first) (call (!first))
        (fun _ => rich (!first) y.1 y.2 Y) s.val s.property)
  | some x =>
    cases Y : pair? (list (!first)) with
    | some y =>
      let L := rich first x.1 x.2 X
      let R := rich (!first) y.1 y.2 Y
      exact finish first ⟨.close L.value R.value,L.ops+R.ops⟩
    | none =>
      let t := tagFor hn hm _ _ (sparse_of_no_pair Y (mono (!first))) (mono first)
      let ans := BridgeCountSchedule.runSparseRich _ _ (call (!first)) (call first)
        (fun _ => rich first x.1 x.2 X) t.val t.property
      apply finish (!first)
      simpa only [Bool.not_not] using ans

/-- Build the gate lists, execute the sparse/rich decision and return certified
path counts on the parent bridge. The callback is only the tagged child solve. -/
def run (first : Bool) : Work (Table G stock) := by
  let roots (g : Bool) := BridgeRootSweep.run (by omega : 0<n) (by omega : 0<m)
    (gateVertex e g) (bankCapacity stock e side g)
  let a := roots false
  let b := roots true
  let list (g : Bool) := if g then b.value else a.value
  have spec (g : Bool) : list g = tightRoots G (gateVertex e g) (bankCapacity stock e side g)
      (BoundedQuery.value (by omega : 0<n) (by omega : 0<m) (bankCapacity stock e side g))
      (fun H => BoundedQuery.value (G:=H) (by omega) (by omega)) := by
    cases g <;> exact BridgeRootSweep.run_value _ _ _ _
  let result := route hn hm stock nd even single one conn e ord side sep closed recur list first spec
  exact ⟨result.value,a.ops+b.ops+result.ops⟩

end Physical
end Multiflow.DoubleClique.Island.BridgeCountStep
