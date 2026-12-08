import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeSchedule
import Multiflow.Existence.Bridges.DoubleCliqueBridgeRichShore
import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeChildData

/-! Single-bridge recursion after the center decision. Each tagged call
uses less ordinary capacity and keeps the inner degrees even. Rich shores
(including any with three or more tight roots) use two tight pins to reduce
to the two-pole routine. Only the first sparse shore can be retried. -/
namespace Multiflow.DoubleClique.Island.BridgeRouting
open BridgeRepair GateQuery EdgePriceQuery BridgeSew
variable {n m : ℕ} {G : Network n m}

/-- Return the first same-color pair of distinct tight roots. -/
def pair? (l : List (T n m)) : Option (T n m × T n m) :=
  (l.flatMap fun s => l.map fun t => (s,t)).find? fun p => dist p.1 p.2 == 2

theorem pair_spec {l : List (T n m)} {s t} (h : pair? l = some (s,t)) :
    s ∈ l ∧ t ∈ l ∧ dist s t=2 := by
  have entry := List.mem_of_find?_eq_some h
  obtain ⟨a,ha,tail⟩ := List.mem_flatMap.mp entry
  obtain ⟨b,hb,eq⟩ := List.mem_map.mp tail
  cases eq
  have far := List.find?_some (p := fun z : T n m × T n m => dist z.1 z.2 == 2) h
  exact ⟨ha,hb,beq_iff_eq.mp far⟩

theorem sparse_of_no_pair {l : List (T n m)} (h : pair? l = none)
    (mono : (∀ a : Fin n, Sum.inl a ∉ l) ∨ (∀ b : Fin m, Sum.inr b ∉ l)) :
    ∀ s∈l, ∀ t∈l, s=t := by
  intro s hs t ht
  have m : (s,t) ∈ l.flatMap (fun a => l.map fun b => (a,b)) :=
    List.mem_flatMap.mpr ⟨s,hs,List.mem_map.mpr ⟨t,ht,rfl⟩⟩
  have miss := List.find?_eq_none.mp h (s,t) m
  change ¬(dist s t == 2) = true at miss
  cases s with
  | inl a =>
    cases t with
    | inl b =>
      by_cases eq : a=b
      · exact congrArg Sum.inl eq
      · simp [dist,eq] at miss
    | inr b => exact (mono.elim (fun h => h a hs) (fun h => h b ht)).elim
  | inr a =>
    cases t with
    | inl b => exact (mono.elim (fun h => h b ht) (fun h => h a hs)).elim
    | inr b =>
      by_cases eq : a=b
      · exact congrArg Sum.inr eq
      · simp [dist,eq] at miss

/-- Executable single-shore capacities for the actual tight-root queries. -/
def bankCapacity (c : Fin G.nE → ℕ) (e : Fin G.nE) (side : Fin G.nV → Bool)
    (g : Bool) (j : Fin G.nE) : ℕ :=
  if keep G e side (side (gateVertex e g)) j then c j else 0

theorem bankCapacity_eq (c : Fin G.nE → ℕ) (e : Fin G.nE) (side : Fin G.nV → Bool)
    (g : Bool) : bankCapacity c e side g = shoreCapacity G c e side (side (gateVertex e g)) := by
  classical
  funext j
  unfold bankCapacity shoreCapacity
  by_cases h : keep G e side (side (gateVertex e g)) j
  · rw [if_pos h, if_pos ((keep_iff e side _ j).mp h)]
  · rw [if_neg h, if_neg ((keep_iff e side _ j).not.mp h)]

/-- The bridge schedule requests optima only on its actual one-tag shore
children. The same child callback serves both sparse-shore calls. -/
theorem recursive_step_tagged (hn : 2≤n) (hm : 2≤m) (stock : Fin G.nE → ℕ) (nd : NoSleeves.NoDirect stock)
    (even : InnerEuler G stock) (single : minimizers G stock = {SaturatedCenter.pin G})
    (one : ∀ j, stock j=1) (conn : NoSleeves.Connected stock)
    (e : Fin G.nE) (ord : IsOrdinaryEdge G e) (side : Fin G.nV → Bool)
    (sep : side (G.edge e).1 ≠ side (G.edge e).2)
    (closed : ∀ j, j≠e → IsOrdinaryEdge G j → side (G.edge j).1=side (G.edge j).2)
    (oracle : (H : Network n m) → (Fin H.nE → ℕ) → ℕ) (correct : ∀ H, ExactValue H (oracle H))
    (red : EulerBound 2 m 1) (blue : EulerBound 2 n 1)
    (recur : ∀ (g : Bool) (t : Terminal n m), let w := gateVertex e g
      GridOpt (child G w t) (capacity stock e side w t) 2)
    (first : Bool) : GridOpt G stock 2 := by
  classical
  let dual := pinned_minmax G (by omega : 0<n) (by omega : 0<m)
  let bank (g : Bool) := shoreCapacity G stock e side (side (gateVertex e g))
  let list (g : Bool) := tightRoots G (gateVertex e g) (bankCapacity stock e side g)
    (oracle G (bankCapacity stock e side g)) oracle
  have gate (g : Bool) : CutParity.Ordinary G (gateVertex e g) := by
    cases g <;> simp only [gateVertex, Bool.false_eq_true, if_false, if_true] <;>
      first | exact ord.1 | exact ord.2
  have joins (g : Bool) : G.Joins e (gateVertex e (!g)) (gateVertex e g) := by
    cases g <;> simp [gateVertex,Network.Joins]
  have separated (g : Bool) : side (gateVertex e (!g)) ≠ side (gateVertex e g) := by
    cases g <;> simp [gateVertex,sep,sep.symm]
  have tested (g : Bool) (t : T n m) :
      t ∈ list g ↔ ∃ f ∈ minimizers G (bank g), f.val (gateVertex e g)=natural t := by
    simpa only [list,bank,bankCapacity_eq] using
      (GateQuery.mem_tightRoots (bank g) _ (gate g) oracle correct t)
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
      simpa only [list,bankCapacity_eq] using ht
    obtain ⟨f,fw,fv⟩ := witness _ ha
    obtain ⟨h,hw,hv⟩ := witness _ hb
    exact physical_roots_monochrome stock nd e _ side closed _ (joins g) (gate (!g))
      (gate g) (separated g) even single (one e) a b f h fw hw fv hv
  have arms (g : Bool) (t : T n m) (legal : t ∉ list g) :
      Nonempty (ShoreData G (bank g) (gateVertex e g) t) := by
    have no := (tested g t).not.mp legal
    obtain ⟨_, _, extract⟩ := BridgeRepair.child_certificate (by omega) (by omega)
      stock nd even single e (one e) ord side sep closed g t no
    obtain ⟨F,opt,grid⟩ := recur g t
    exact extract F opt grid
  let call (g : Bool) (t) (h : t ∉ list g) := (arms g t h).some
  have rich (g : Bool) {s t : T n m} (hs : pair? (list g) = some (s,t)) : GridOpt G (bank g) 2 := by
    obtain ⟨ms,mt,far⟩ := pair_spec hs
    obtain ⟨f,fm,fs⟩ := (tested g s).mp ms
    obtain ⟨h,hh,ht⟩ := (tested g t).mp mt
    exact rich_shore stock nd even single one conn red blue dual e _ _ (joins g) (gate (!g))
      (gate g) side (separated g) closed s t far f h fs ht fm hh
  have run (g : Bool) (ans : Result G (bank g) (bank (!g)) (gateVertex e g) (gateVertex e (!g))) :=
    ans.sound stock nd even single dual e (one e) ord side sep closed g
  cases X : pair? (list first) with
  | none =>
    obtain ⟨s,hs⟩ := chooseTag_some hn hm _ _ (sparse_of_no_pair X (mono first)) (mono (!first))
    cases Y : pair? (list (!first)) with
    | none =>
      obtain ⟨t,ht⟩ := chooseTag_some hn hm _ _ (sparse_of_no_pair Y (mono (!first))) (mono first)
      exact run first (runSparse _ _ (call first) (call (!first)) s t hs ht)
    | some y => exact run first (runSparseRich _ _ (call first) (call (!first))
        (fun _ => rich (!first) (show _ = some (y.1,y.2) from Y)) s hs)
  | some x =>
    have XL := rich first (show _ = some (x.1,x.2) from X)
    cases Y : pair? (list (!first)) with
    | some y => exact run first (.close XL (rich (!first) (show _ = some (y.1,y.2) from Y)))
    | none =>
      obtain ⟨t,ht⟩ := chooseTag_some hn hm _ _ (sparse_of_no_pair Y (mono (!first))) (mono first)
      have ans := runSparseRich _ _ (call (!first)) (call first) (fun _ => XL) t ht
      apply run (!first)
      simpa only [Bool.not_not] using ans

/-- The recursive input is required only on strictly smaller physical
inner-Eulerian graphs of the same terminal sizes. Two-pole inputs are
smaller in terminal arity and are supplied by the separate small solver. -/
theorem recursive_step (hn : 2≤n) (hm : 2≤m) (stock : Fin G.nE → ℕ) (nd : NoSleeves.NoDirect stock)
    (even : InnerEuler G stock) (single : minimizers G stock = {SaturatedCenter.pin G})
    (one : ∀ j, stock j=1) (conn : NoSleeves.Connected stock)
    (e : Fin G.nE) (ord : IsOrdinaryEdge G e) (side : Fin G.nV → Bool)
    (sep : side (G.edge e).1 ≠ side (G.edge e).2)
    (closed : ∀ j, j≠e → IsOrdinaryEdge G j → side (G.edge j).1=side (G.edge j).2)
    (oracle : (H : Network n m) → (Fin H.nE → ℕ) → ℕ) (correct : ∀ H, ExactValue H (oracle H))
    (red : EulerBound 2 m 1) (blue : EulerBound 2 n 1)
    (recur : ∀ (H : Network n m) (d : Fin H.nE → ℕ), InnerEuler H d →
      ordinaryMass H d < ordinaryMass G stock → GridOpt H d 2)
    (first : Bool) : GridOpt G stock 2 := by
  apply recursive_step_tagged hn hm stock nd even single one conn e ord side sep closed oracle correct red blue _ first
  intro g t
  let w := gateVertex e g
  let v := gateVertex e (!g)
  have join : G.Joins e v w := by cases g <;> simp [v,w,gateVertex,Network.Joins]
  have across : side v ≠ side w := by cases g <;> simp [v,w,gateVertex,sep,sep.symm]
  exact recur _ _ (child_euler stock even e v w t join (one e) side across closed)
    (child_smaller stock e w t (one e) ord side)

end Multiflow.DoubleClique.Island.BridgeRouting
