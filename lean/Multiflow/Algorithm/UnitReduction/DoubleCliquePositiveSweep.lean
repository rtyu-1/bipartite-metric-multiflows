import Multiflow.Algorithm.UnitReduction.DoubleCliquePositiveEdgeStep

/-! Scan all ordinary unit edges. Stop as soon as a pure child restores the
parent. If all tests fail, return the physical edges to cut simultaneously. -/
namespace Multiflow.DoubleClique.Island.PositiveSweep

open PositiveEdgeStep EdgePriceQuery

variable {n m : ℕ} {G : Network n m}

private def roots (n m : ℕ) : List (Terminal n m) :=
  (List.ofFn fun i : Fin n => Sum.inl i) ++ (List.ofFn fun j : Fin m => Sum.inr j)

private theorem mem_roots (s : Terminal n m) : s ∈ roots n m := by cases s <;> simp [roots]

def ordinaryEdges (G : Network n m) : List (Fin G.nE) :=
  (List.finRange G.nE).filter fun e => (roots n m).all fun t =>
    decide ((G.edge e).1 ≠ G.terminal t ∧ (G.edge e).2 ≠ G.terminal t)

theorem mem_ordinaryEdges (e : Fin G.nE) : e ∈ ordinaryEdges G ↔ IsOrdinaryEdge G e := by
  simp only [ordinaryEdges,List.mem_filter,List.mem_finRange,true_and,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨fun t => (h t (mem_roots t)).1,fun t => (h t (mem_roots t)).2⟩
  · exact fun h t _ => ⟨h.1 t,h.2 t⟩

/-- A child includes the identity of the deleted edge and all replacement roots. -/
structure Child (G : Network n m) where
  edge : Fin G.nE
  red : Bool → Fin n
  blue : Bool → Fin m
  corner : Bool

inductive Result (G : Network n m) where
  | recurse (child : Child G)
  | frozen (edges : List (Fin G.nE))

private def childAt (e : Fin G.nE) : Step n m → Option (Child G)
  | .pure red blue corner => some ⟨e,red,blue,corner⟩
  | _ => none

/-- The base value is evaluated once. A witness labeling is requested only
for an edge with positive price. The search stops at the first pure child. -/
def run (hn : 2 ≤ n) (hm : 2 ≤ m) (c : Fin G.nE → ℕ) (W : ValueOracle n m) : Result G :=
  let base := W G c
  let priced := (ordinaryEdges G).filter fun e =>
    decide (0 < c e) && decide (0 < readPrice (W G) base c e)
  match priced.findSome? (fun e => childAt e (PositiveEdgeStep.run hn hm c e base W)) with
  | some child => .recurse child
  | none => .frozen priced

def HalfOn (F : Stock G) (edges : List (Fin G.nE)) : Prop :=
  ∀ e ∈ edges, tagColorLoad F e (fun p => terminalBlue p.src) false = 1/2 ∧
    tagColorLoad F e (fun p => terminalBlue p.src) true = 1/2

def Correct (c : Fin G.nE → ℕ) : Result G → Prop
  | .recurse child => IsOrdinaryEdge G child.edge ∧ c child.edge = 1 ∧
    PositiveEdgeStep.Correct c child.edge (.pure child.red child.blue child.corner)
  | .frozen edges =>
    (∀ e, e ∈ edges ↔ IsOrdinaryEdge G e ∧ 0 < c e ∧ 0 < cutLength c e) ∧
    (∀ F, Optimal G c F → HalfOn F edges) ∧
    ∃ F, Optimal G c F ∧ HalfOn F edges ∧
      ∀ e, 0 < c e → cutLength c e = 0 → load F e < (c e : ℝ)

/-- The returned list is exactly the set of ordinary positive-capacity edges
with positive price. A single optimal stock has all of these half shares
and strict slack on every positive-capacity zero-price edge. -/
theorem run_correct (hn : 2 ≤ n) (hm : 2 ≤ m) (c : Fin G.nE → ℕ)
    (normal : UnitFour G c)
    (core : ∀ f ∈ minimizers G c, ∀ v, (∀ s, v ≠ G.terminal s) → CoreSite (f.val v))
    (W : ValueOracle n m) (exactW : ∀ H, ExactValue H (W H))
    (dual : ∀ H : Network n m, PinnedDuality H) : Correct c (run hn hm c W) := by
  let edges := EdgePriceQuery.scan (W G) c (ordinaryEdges G)
  let step := fun e => PositiveEdgeStep.run hn hm c e (W G c) W
  have listSpec (e : Fin G.nE) :
      e ∈ edges ↔ IsOrdinaryEdge G e ∧ 0 < c e ∧ 0 < cutLength c e := by
    rw [show edges = _ from rfl,mem_scan (W G) (exactW G),mem_ordinaryEdges]
  have eu : InnerEuler G c := by
    intro v ordinary
    rw [normal.2 v ordinary]
    exact ⟨2,rfl⟩
  have unit (e) (mem : e ∈ edges) : c e = 1 :=
    Nat.le_antisymm (normal.1 e) (listSpec e |>.1 mem).2.1
  have spec (e) (mem : e ∈ edges) : PositiveEdgeStep.Correct c e (step e) := by
    have ordinary := ((listSpec e).1 mem).1
    exact PositiveEdgeStep.run_correct hn hm c e (unit e mem) ordinary eu
      (fun f hf => ⟨core f hf _ ordinary.1,core f hf _ ordinary.2⟩) W exactW dual
  change Correct c (match edges.findSome? (fun e => childAt e (step e)) with
    | some child => Result.recurse child | none => Result.frozen edges)
  cases answer : edges.findSome? (fun e => childAt e (step e)) with
  | some child =>
    obtain ⟨e,mem,chosen⟩ := List.exists_of_findSome?_eq_some answer
    have ok := spec e mem
    cases h : step e with
    | unpriced => simp [h,childAt] at chosen
    | half => simp [h,childAt] at chosen
    | pure red blue corner =>
      simp only [h,childAt,Option.some.injEq] at chosen
      subst child
      exact ⟨((listSpec e).1 mem).1,unit e mem,h ▸ ok⟩
  | none =>
    have half : ∀ F, Optimal G c F → HalfOn F edges := by
      intro F best e mem
      have ok := spec e mem
      have no := List.findSome?_eq_none_iff.mp answer e mem
      cases h : step e with
      | pure red blue corner => simp [h,childAt] at no
      | unpriced =>
        rw [h] at ok
        exact False.elim (((listSpec e).1 mem).2.2.ne' ok)
      | half =>
        rw [h] at ok
        exact ok.2 F best
    obtain ⟨_,_,F,opt,_,slack⟩ := all_minimizers_price c (dual G)
    exact ⟨listSpec,half,F,opt,half F opt,slack⟩

end Multiflow.DoubleClique.Island.PositiveSweep
