import Multiflow.Complexity.Registers.DoubleCliqueRecursiveInputRegisters
import Multiflow.Complexity.Arithmetic.DoubleCliqueSelectorPriceVisits

/-! Ordered rounded scalar calls of a unit square. A forced single pairing
does not run the oracle. With several alternatives the scan stops on its
first hit and the remaining vertices use exactly the chosen road table. -/
namespace Multiflow.DoubleClique.Island.RoundedMidpointLeaf.Visits
open AlgorithmArithmeticSparse OptimizedPricing RecursiveInputRegisters RecursivePriceScope
open TwoSide.SmallPartDriver
open private tablePrice scan scan_value choose run small scalar from Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedMidpointLeaf
open private nodeFee from Multiflow.Algorithm.TerminalCuts.DoubleCliqueMidpointSquareWork
open SelectorPriceVisits (Query)
variable {r : ℕ} [NeZero r] {G : Network 2 r}

private def charge (a : List (Road G)) := (tablePrice (MidpointSquareWork.indexedTopology G a)).ops

private def trials (base : ℕ) : List (List (Road G)) → List (List (Road G))
  | [] => []
  | a::xs => a :: if (tablePrice (MidpointSquareWork.indexedTopology G a)).value=base then [] else trials base xs

private theorem trials_mem (base : ℕ) (xs : List (List (Road G))) :
    ∀ a∈trials base xs, a∈xs := by
  induction xs with
  | nil => simp [trials]
  | cons y ys ih =>
    intro a ha
    simp only [trials,List.mem_cons] at ha ⊢
    rcases ha with eq|later
    · exact Or.inl eq
    · right
      split at later
      · contradiction
      · exact ih _ later

private theorem trials_cost (base : ℕ) (xs : List (List (Road G))) :
    (scan base xs).ops=((trials base xs).map charge).sum := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp only [scan,trials,List.map_cons,List.sum_cons,charge]
    split <;> simp_all [charge]

private def choices (base : ℕ) : List (List (Road G)) → List (List (Road G))
  | [_] => []
  | xs => trials base xs

private theorem choices_mem (base : ℕ) (xs : List (List (Road G))) : ∀ a∈choices base xs, a∈xs := by
  unfold choices
  split
  · simp
  · exact trials_mem _ _

private theorem choices_cost (base : ℕ) (xs : List (List (Road G))) :
    (choose base xs).ops=((choices base xs).map charge).sum := by
  cases xs with
  | nil => rfl
  | cons a xs =>
    cases xs with
    | nil => rfl
    | cons b xs => exact trials_cost _ _

private def path (base : ℕ) : List (Fin G.nV) → List (Road G) → List (List (Road G)) × ℕ
  | [],rs => ([],(RoadEmit.scan rs).ops)
  | v::vs,rs =>
    if h : Ordinary G v then
      let alts := options rs v h
      let here := choices base alts
      match (choose base alts).value with
      | none => (here,nodeFee rs)
      | some child => let t := path base vs child; (here++t.1,nodeFee rs+t.2)
    else let t := path base vs rs; (t.1,8*(r+3)+t.2)

/-- The road solver's full work is the sum over this precise call list plus
its branch and output costs. -/
theorem road_cost (base : ℕ) (vs : List (Fin G.nV)) (rs : List (Road G)) :
    (run base vs rs).ops=((path base vs rs).1.map charge).sum+(path base vs rs).2 := by
  induction vs generalizing rs with
  | nil => simp [run,path]
  | cons v vs ih =>
    by_cases o : Ordinary G v
    · simp only [run,path,dif_pos o]
      cases h : (choose base (options rs v o)).value with
      | none => simp [choices_cost]
      | some child => simp only [List.map_append,List.sum_append,choices_cost,ih]; omega
    · simp only [run,path,dif_neg o,ih]; omega

private theorem choice_mem (base : ℕ) (xs : List (List (Road G))) {a}
    (hit : (choose base xs).value=some a) : a∈xs := by
  unfold choose at hit
  split at hit
  · simp_all
  · rw [scan_value] at hit
    exact List.mem_of_find?_eq_some hit

private theorem supplied (base : ℕ) (c : Fin G.nE→ℕ) {vs rs}
    (state : RoadState G c vs rs) (a : List (Road G)) (seen : a∈(path base vs rs).1) :
    ∃ ws, RoadState G c ws a := by
  induction vs generalizing rs with
  | nil => simp [path] at seen
  | cons v vs ih =>
    by_cases o : Ordinary G v
    · simp only [path,dif_pos o] at seen
      cases h : (choose base (options rs v o)).value with
      | none =>
        rw [h] at seen
        exact ⟨vs,.candidate o state (choices_mem _ _ a seen)⟩
      | some child =>
        rw [h] at seen
        rcases List.mem_append.mp seen with here|tail
        · exact ⟨vs,.candidate o state (choices_mem _ _ a here)⟩
        · exact ih (.candidate o state (choice_mem _ _ h)) tail
    · simp only [path,dif_neg o] at seen
      exact ih (.skip state) seen

private def roads (G : Network 2 r) (c : Fin G.nE→ℕ) (base : ℕ) : List (Query 2 r) :=
  ((path base (List.finRange G.nV) (initial G c)).1).map fun a =>
    ⟨MidpointSquareWork.indexedTopology G a,fun _ => 1⟩

/-- Scalar calls made inside `square`, including the new baseline only in
the degree-reduced branch. The caller's own baseline is separate. -/
def square (Q : Network 2 r) (c : Fin Q.nE→ℕ) (eu : InnerEuler Q c) (base : ℕ) :=
  if MidpointGridLeaf.Four Q c then roads Q c base else
    let H := BoundedReduction.child c eu
    let b := BoundedReduction.capacity c eu
    let price := RoundedScalar.report (G:=H) (by decide) (Nat.pos_of_ne_zero (NeZero.ne r)) b
    (⟨H,b⟩ : Query 2 r) :: roads H b price.value.2

def price (q : Query 2 r) := (RoundedScalar.report (G:=q.1) (by decide)
  (Nat.pos_of_ne_zero (NeZero.ne r)) q.2).ops

private def localWork (Q : Network 2 r) (c : Fin Q.nE→ℕ) (base : ℕ) :=
  (path base (List.finRange Q.nV) (initial Q c)).2+8*(Q.nE+Q.nV+1)

private theorem small_exact (Q : Network 2 r) (c : Fin Q.nE→ℕ) (unit : ∀e,c e≤1)
    (eu : InnerEuler Q c) (four : MidpointGridLeaf.Four Q c) (base : ℕ) (same : scalar Q c=base) :
    (small Q c unit eu four base same).ops=((roads Q c base).map price).sum+localWork Q c base := by
  have count := road_cost base (List.finRange Q.nV) (initial Q c)
  change (run base (List.finRange Q.nV) (initial Q c)).ops+_=_
  rw [count]
  simp only [roads,List.map_map,Function.comp_def,price,charge,tablePrice,localWork,Nat.add_assoc]
  rfl

/-- The exact full work of the same square call equals the sum of the reported
pricing work at its visits plus the independent local road work. -/
theorem square_exact (Q : Network 2 r) (c : Fin Q.nE→ℕ) (unit : ∀e,c e≤1)
    (eu : InnerEuler Q c) (base : ℕ) (same : scalar Q c=base) :
    (RoundedMidpointLeaf.square Q c unit eu base same).ops=
      ((square Q c eu base).map price).sum+
      (if MidpointGridLeaf.Four Q c then localWork Q c base else
        let H := BoundedReduction.child c eu
        let b := BoundedReduction.capacity c eu
        localWork H b (RoundedScalar.report (G:=H) (by decide) (Nat.pos_of_ne_zero (NeZero.ne r)) b).value.2) := by
  by_cases four : MidpointGridLeaf.Four Q c
  · simp only [RoundedMidpointLeaf.square,square,dif_pos four,if_pos four,small_exact]
  · simp only [RoundedMidpointLeaf.square,square,dif_neg four,if_neg four,List.map_cons,List.sum_cons,
      small_exact,price,Nat.add_assoc,Nat.zero_add]

theorem square_input (Q : Network 2 r) (c : Fin Q.nE→ℕ) (eu : InnerEuler Q c) (base : ℕ)
    (q : Query 2 r) (seen : q∈square Q c eu base) : SquareProbe Q c eu q.1 q.2 := by
  unfold square at seen
  split at seen
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp seen
    obtain ⟨vs,legal⟩ := supplied base c .start a ha
    exact .candidate legal
  · rcases List.mem_cons.mp seen with first|later
    · subst q; exact .normalized
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp later
      obtain ⟨vs,legal⟩ := supplied _ _ .start a ha
      exact .normalizedCandidate legal

private def rowFee (fee : SquareFee r) (a : List (Road G)) :=
  fee (MidpointSquareWork.indexedTopology G a) (fun _ => 1)

private theorem scan_fee (base : ℕ) (xs : List (List (Road G))) (fee : SquareFee r) :
    (scan base xs fee).value=(scan base xs).value ∧
    (scan base xs fee).ops=(scan base xs).ops+((trials base xs).map (rowFee fee)).sum := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons a t ih =>
    simp only [scan,trials,List.map_cons,List.sum_cons,rowFee]
    split <;> simp_all [rowFee] <;> omega

private theorem choice_fee (base : ℕ) (xs : List (List (Road G))) (fee : SquareFee r) :
    (choose base xs fee).value=(choose base xs).value ∧
    (choose base xs fee).ops=(choose base xs).ops+((choices base xs).map (rowFee fee)).sum := by
  cases xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons a t =>
    cases t with
    | nil => exact ⟨rfl,rfl⟩
    | cons b tail => exact scan_fee _ _ _

private theorem run_fee (base : ℕ) (vs : List (Fin G.nV)) (rs : List (Road G)) (fee : SquareFee r) :
    (run base vs rs fee).value=(run base vs rs).value ∧
    (run base vs rs fee).ops=(run base vs rs).ops+((path base vs rs).1.map (rowFee fee)).sum := by
  induction vs generalizing rs with
  | nil => exact ⟨rfl,rfl⟩
  | cons v vs ih =>
    by_cases o : Ordinary G v
    · have choice := choice_fee base (options rs v o) fee
      simp only [run,path,dif_pos o,choice.1,choice.2]
      cases h : (choose base (options rs v o)).value with
      | none => exact ⟨rfl,by dsimp only; omega⟩
      | some child =>
        simp only [List.map_append,List.sum_append]
        exact ⟨(ih child).1,by rw [(ih child).2]; omega⟩
    · simp only [run,path,dif_neg o]
      exact ⟨(ih rs).1,by rw [(ih rs).2]; omega⟩

private theorem small_fee (Q : Network 2 r) (c : Fin Q.nE→ℕ) (unit : ∀e,c e≤1)
    (eu : InnerEuler Q c) (four : MidpointGridLeaf.Four Q c) (base : ℕ) (same : scalar Q c=base)
    (fee : SquareFee r) :
    (small Q c unit eu four base same fee).value=(small Q c unit eu four base same).value ∧
    (small Q c unit eu four base same fee).ops=(small Q c unit eu four base same).ops+
      ((roads Q c base).map (fun q => fee q.1 q.2)).sum := by
  have pay := run_fee base (List.finRange Q.nV) (initial Q c) fee
  refine ⟨Subtype.ext ?_,?_⟩
  · apply Option.some.inj
    change some ((run base (List.finRange Q.nV) (initial Q c) fee).value.get _) =
      some ((run base (List.finRange Q.nV) (initial Q c)).value.get _)
    simpa only [Option.some_get] using pay.1
  · simp only [roads,List.map_map,Function.comp_def]
    change (run base (List.finRange Q.nV) (initial Q c) fee).ops+_=
      (run base (List.finRange Q.nV) (initial Q c)).ops+_+_
    rw [pay.2]
    ac_rfl

set_option maxHeartbeats 1200000 in
/-- Differential of the actual square for any fees on its concrete input
graphs and capacities. No observer can change any returned road, and every
charged call, including each failed trial, contributes exactly once. -/
theorem square_differential (Q : Network 2 r) (c : Fin Q.nE→ℕ) (unit : ∀e,c e≤1)
    (eu : InnerEuler Q c) (base : ℕ) (same : scalar Q c=base) (fee : SquareFee r) :
    let actual := RoundedMidpointLeaf.square Q c unit eu base same
    let metered := RoundedMidpointLeaf.square Q c unit eu base same fee
    metered.value=actual.value ∧ metered.ops=actual.ops+
      ((square Q c eu base).map (fun q => fee q.1 q.2)).sum := by
  by_cases four : MidpointGridLeaf.Four Q c
  · simpa only [RoundedMidpointLeaf.square,square,dif_pos four,if_pos four]
      using small_fee Q c unit eu four base same fee
  · simp only [RoundedMidpointLeaf.square,square,dif_neg four,if_neg four,List.map_cons,List.sum_cons,Nat.add_zero]
    let H := BoundedReduction.child c eu
    let b := BoundedReduction.capacity c eu
    let child := RoundedScalar.report (G:=H) (by decide) (Nat.pos_of_ne_zero (NeZero.ne r)) b
    have norm := BoundedReduction.child_normal eu
    have cEu : InnerEuler H b := fun v o => by rw [norm.2 v o]; decide
    have cFour : MidpointGridLeaf.Four H b := fun v o => (norm.2 v o).le
    have result := small_fee H b norm.1 cEu cFour child.value.2 (RoundedScalar.scalar_value _ _ _).symm fee
    refine ⟨Subtype.ext (congrArg (fun rows => BoundedReduction.project eu rows) (congrArg Subtype.val result.1)),?_⟩
    rw [result.2]
    ac_rfl

end Multiflow.DoubleClique.Island.RoundedMidpointLeaf.Visits
