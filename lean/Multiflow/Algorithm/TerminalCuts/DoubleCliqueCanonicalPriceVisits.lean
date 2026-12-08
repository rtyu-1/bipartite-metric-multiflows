import Multiflow.Complexity.Recursion.DoubleCliqueRoadPriceVisits
import Multiflow.Algorithm.TerminalCuts.DoubleCliqueCanonicalPriceInputs

/-! A canonical color bank first determines the price from which to start
its road search. If removing direct terminal edges leaves zero capacity, this
price is twice their reward and the bank issues no initial query. Otherwise
it asks for a rounded price before examining any road pairing. -/
namespace Karzanov.DoubleClique.CanonicalPriceVisits

open Island OptimizedPricing RecursiveInputRegisters GeneratorRootBits RoadPriceVisits
open private baseReport base_exact indexedSquare from Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedCanonicalLeaf
open private smallOverhead from Multiflow.Complexity.Recursion.DoubleCliqueRoadPriceVisits
open private redTag blueTag from Multiflow.Results.Unweighted.DoubleCliqueColorPartition

variable {r : ℕ} [NeZero r]

private def opening (Q : Network 2 r) : List (Query r) :=
  if ∀ i,(DirectPeel.prepare Q (fun _ => 1) 1).value.capacity i=0 then []
  else [⟨Q,fun _ => 1⟩]

/-- Both branches of the same direct-edge test determine the initial price
and its exact charge in the production routine. -/
theorem opening_control (Q : Network 2 r) :
    let direct := (DirectPeel.prepare Q (fun _ => 1) 1).value
    (baseReport Q).value =
      (if ∀i,direct.capacity i=0 then 2*direct.gain else
        (RoundedScalar.report (G:=Q) (by decide) (Nat.pos_of_ne_zero (NeZero.ne r)) (fun _ => 1)).value.2) ∧
    (baseReport Q).ops=((opening Q).map queryCharge).sum := by
  dsimp only
  unfold baseReport opening
  dsimp only
  split <;> simp [*,queryCharge]

private abbrev indexedEuler (Q : Network 2 r) (eu : InnerEuler Q (fun _ => 1)) :
    InnerEuler (RoundedCanonicalLeaf.indexedInput Q) (fun _ => 1) :=
  (RoundedCanonicalLeaf.indexedInput_eq Q).symm ▸ eu

/-- All prices issued by the canonical bank square, in execution order,
on its actual materialized edge table. -/
def calls (Q : Network 2 r) (eu : InnerEuler Q (fun _ => 1)) : List (Query r) :=
  let H := RoundedCanonicalLeaf.indexedInput Q
  opening H ++ squareCalls H (fun _ => 1) (indexedEuler Q eu) (baseReport H).value

private def otherOps (H : Network 2 r) (eu : InnerEuler H (fun _ => 1)) :=
  if MidpointGridLeaf.Four H (fun _ => 1) then smallOverhead H (fun _ => 1) (baseReport H).value else
    let H' := BoundedReduction.child (fun _ => 1) eu
    let d := BoundedReduction.capacity (fun _ => 1) eu
    let seed := RoundedScalar.report (G:=H') (by decide) (Nat.pos_of_ne_zero (NeZero.ne r)) d
    smallOverhead H' d seed.value.2

/-- The original indexed solver returns the roads selected from this exact
starting price. Its work is the sum of the entries of the log and the
road-handling work of that square run. -/
theorem indexed_run (Q : Network 2 r) (eu : InnerEuler Q (fun _ => 1)) :
    let H := RoundedCanonicalLeaf.indexedInput Q
    let ev := indexedEuler Q eu
    let road := RoundedMidpointLeaf.square H (fun _ => 1) (fun _ => le_rfl) ev (baseReport H).value (base_exact H).symm
    (indexedSquare Q eu).value=(RoundedCanonicalLeaf.indexedInput_eq Q) ▸ road.value ∧
    (indexedSquare Q eu).ops=((calls Q eu).map queryCharge).sum + otherOps H ev := by
  dsimp only
  constructor
  · rfl
  · let H := RoundedCanonicalLeaf.indexedInput Q
    let ev := indexedEuler Q eu
    change (baseReport H).ops+(RoundedMidpointLeaf.square H _ _ ev _ _).ops=_
    rw [(opening_control H).2,square_charge]
    simp only [calls,List.map_append,List.sum_append,otherOps,Nat.add_assoc]
    rfl

/-- Each recorded call is either the optional initial price or one of the
actual square-run visits. -/
theorem classified (Q : Network 2 r) (eu : InnerEuler Q (fun _ => 1)) (q : Query r) (seen : q∈calls Q eu) :
    SquareProbe (RoundedCanonicalLeaf.indexedInput Q) (fun _ => 1) (indexedEuler Q eu) q.1 q.2 := by
  rcases List.mem_append.mp seen with first|later
  · unfold opening at first
    split at first
    · contradiction
    · have eq := List.mem_singleton.mp first
      subst q
      exact .base
  · exact square_visits _ _ _ _ _ later

abbrev AnyQuery := (s : ℕ) × Query s

/-- The candidate routine solves its red bank, then its blue bank. Pack the
arity with each query so that both lists have a common element type. -/
def bothCalls {s t : ℕ} [NeZero s] [NeZero t] (R : Network 2 s) (B : Network 2 t)
    (evenR : InnerEuler R (fun _ => 1)) (evenB : InnerEuler B (fun _ => 1)) : List AnyQuery :=
  (calls R evenR).map (Sigma.mk s) ++ (calls B evenB).map (Sigma.mk t)

private theorem positive (x : RootCall) (J : Network x.red x.blue) :
    let T := (ActiveTerminals.prepare J 3 3).value
    0<T.red ∧ 0<T.blue := by
  have lo := ActiveTerminals.part_bounds J 3 3
  rw [Nat.min_eq_left x.largeRed,Nat.min_eq_left x.largeBlue] at lo
  exact ⟨by have := lo.1; omega,by have := lo.2; omega⟩

/-- The complete list uses both capacity vectors actually constructed from
the canonical component's color table. -/
def Banks (x : RootCall) (J : Network x.red x.blue) (W : ℕ) : Prop :=
  let T := (ActiveTerminals.prepare J 3 3).value
  let d := (CanonicalCuts.ColorTable.prepare T.graph).value.capacity
  let R := UnitCopyRead.graph (Pooling.network T.graph redTag) (d false)
  let B := UnitCopyRead.graph (Pooling.network T.graph blueTag) (d true)
  letI : NeZero T.red := ⟨(positive x J).1.ne'⟩
  letI : NeZero T.blue := ⟨(positive x J).2.ne'⟩
  ∀ evenR evenB u, u∈bothCalls R B evenR evenB →
    (∀ v : ℚ, NewtonRead u.2.1 u.2.2 v → v.num.natAbs.size≤W ∧ v.den.size≤W) ∧
    RecursiveScalarInput.SeedRegisters u.2.1 W ∧
      ∃ ha hb, ScalarReadRegisters.Registers (G:=u.2.1) ha hb u.2.2 W

def FromOriginal {n m : ℕ} (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE→ℕ) (W : ℕ) : Prop :=
  ∀ root : RootCall,
    (root∈generalCalls hn hm G c ∨ ∃ even : InnerEuler G c,
      root∈finishCalls hn hm G c even (RoundedOriginalSolver.certificate hn hm c)) →
    ∀ {frame : RootCall}, FrameHistory root frame →
    ∀ {J : Network frame.red frame.blue} {z : Fin J.nE→ℕ} {base : ℕ}, LiveCore.FrozenInput J z base →
      BridgeMassOrder.score J z≤BridgeMassOrder.score frame.graph frame.capacity → Banks frame J W

/-- One polynomial in the original graph and capacities covers the initial
pricing, Newton registers, seed and scalar readout of every recorded call
on both canonical banks. -/
theorem original_lengths :
    ∃ C k : ℕ, ∀ {n m : ℕ} (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE→ℕ),
      FromOriginal hn hm G c (C*(InputPolynomial.input G c)^k) := by
  obtain ⟨C,k,all⟩ := RecursiveScalarInput.original_query_with_seed
  refine ⟨C,k,?_⟩
  intro n m hn hm G c root actual frame history J z base data cheaper
  obtain ⟨red,blue⟩ := canonical_bank_queries data cheaper
  let T := (ActiveTerminals.prepare J 3 3).value
  letI : NeZero T.red := ⟨(positive frame J).1.ne'⟩
  letI : NeZero T.blue := ⟨(positive frame J).2.ne'⟩
  unfold Banks
  dsimp only
  intro evenR evenB u seen
  rcases List.mem_append.mp seen with redCall|blueCall
  · obtain ⟨q,mem,rfl⟩ := List.mem_map.mp redCall
    exact all hn hm G c root actual history (red _ (classified _ evenR q mem))
  · obtain ⟨q,mem,rfl⟩ := List.mem_map.mp blueCall
    exact all hn hm G c root actual history (blue _ (classified _ evenB q mem))

end Karzanov.DoubleClique.CanonicalPriceVisits
