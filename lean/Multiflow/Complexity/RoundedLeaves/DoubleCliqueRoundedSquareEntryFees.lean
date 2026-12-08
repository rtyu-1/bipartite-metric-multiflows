import Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedSquareVisits
import Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedCanonicalLeaf

/-! The same square subroutine is opened in three ways. A frozen midpoint
always prices its compact graph. A canonical or rich indexed bank prices
its opening only when its direct-edge peel leaves a positive capacity. A
local midpoint carries the parent's previously computed opening price. -/
namespace Karzanov.DoubleClique.Island.RoundedMidpointLeaf.Visits
open AlgorithmArithmeticSparse OptimizedPricing GeneratorAssembly Frozen
open SelectorPriceVisits (Query)
open private baseReport base_exact unitAt onEq indexedSquare from Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedCanonicalLeaf
open private scalar atTable from Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedMidpointLeaf
variable {r : ℕ} [NeZero r]

def bankReads (Q : Network 2 r) (eu : InnerEuler Q (fun _ => 1)) : List (Query 2 r) :=
  let one := fun _ : Fin Q.nE => 1
  let remaining := (DirectPeel.prepare Q one 1).value.capacity
  (if ∀e,remaining e=0 then [] else [⟨Q,one⟩]) ++ square Q one eu (baseReport Q).value

private theorem base_fee (Q : Network 2 r) (fee : SquareFee r) :
    (baseReport Q fee).value=(baseReport Q).value ∧ (baseReport Q fee).ops=(baseReport Q).ops+
      (if ∀e,(DirectPeel.prepare Q (fun _ => 1) 1).value.capacity e=0 then 0 else fee Q (fun _ => 1)) := by
  unfold baseReport
  dsimp only
  split <;> simp_all

private theorem unit_fee (Q : Network 2 r) (eu : InnerEuler Q (fun _ => 1)) (fee : SquareFee r) :
    (unitAt Q eu fee).value=(unitAt Q eu).value ∧ (unitAt Q eu fee).ops=(unitAt Q eu).ops+
      ((bankReads Q eu).map (fun q => fee q.1 q.2)).sum := by
  let one := fun _ : Fin Q.nE => 1
  have first := base_fee Q fee
  have replace (s : ℕ) (same : scalar Q one=s) (h : s=(baseReport Q).value) :
      RoundedMidpointLeaf.square Q one (fun _ => le_rfl) eu s same fee =
      RoundedMidpointLeaf.square Q one (fun _ => le_rfl) eu (baseReport Q).value (base_exact Q).symm fee := by
    cases h; rfl
  have result := square_differential Q one (fun _ => le_rfl) eu (baseReport Q).value (base_exact Q).symm fee
  have old := replace _ (base_exact Q fee).symm first.1
  dsimp only [unitAt]
  constructor
  · rw [old]
    exact result.1
  · rw [old,result.2,first.2]
    simp only [bankReads,List.map_append,List.sum_append]
    split <;> simp_all only [if_pos,if_neg,List.map_nil,List.map_cons,List.sum_nil,List.sum_cons,Nat.zero_add,Nat.add_zero] <;> ac_rfl

/-- The materialized edge order used by canonical and rich readers has
exactly this fee difference, including or skipping its opening accordingly. -/
theorem indexed_fee (Q : Network 2 r) (eu : InnerEuler Q (fun _ => 1)) (fee : SquareFee r) :
    (indexedSquare Q eu fee).value=(indexedSquare Q eu).value ∧ (indexedSquare Q eu fee).ops=(indexedSquare Q eu).ops+
      ((bankReads Q eu).map (fun q => fee q.1 q.2)).sum := by
  have clean (P : Network 2 r) (equal : P=Q) (f : SquareFee r) : onEq P Q equal eu f=unitAt Q eu f := by
    cases equal
    rfl
  simpa only [indexedSquare,clean] using unit_fee Q eu fee

def freshReads (Q : Network 2 2) (c : Fin Q.nE→ℕ) (eu : InnerEuler Q c) : List (Query 2 2) :=
  (⟨Q,c⟩ : Query 2 2) :: square Q c eu (RoundedScalar.report (G:=Q) (by decide) (by decide) c).value.2

/-- The fresh scalar's charge belongs to this actual frozen midpoint even
when its own ensuing road list is empty. -/
theorem fresh_fee (Q : Network 2 2) (c : Fin Q.nE→ℕ) (unit : ∀e,c e≤1) (eu : InnerEuler Q c)
    (fee : SquareFee 2) :
    (unitSmallMeasured Q c unit eu fee).value=(unitSmallMeasured Q c unit eu).value ∧
    (unitSmallMeasured Q c unit eu fee).ops=(unitSmallMeasured Q c unit eu).ops+
      ((freshReads Q c eu).map (fun q => fee q.1 q.2)).sum := by
  let seed := RoundedScalar.report (G:=Q) (by decide) (by decide) c
  have result := square_differential Q c unit eu seed.value.2 (RoundedScalar.scalar_value _ _ _).symm fee
  refine ⟨Subtype.ext ?_,?_⟩
  · let report (rows : ForkGridPhase.Answer Q c 1) : Report Q :=
      let a := BasisAnswer.ofCounts c seed.value.1 1 rows.val
      ⟨a.paths,a.dualDen,a.lengths⟩
    exact congrArg report result.1
  · change (seed.ops+fee Q c)+(RoundedMidpointLeaf.square Q c unit eu seed.value.2 _ fee).ops =
      (seed.ops+0)+(RoundedMidpointLeaf.square Q c unit eu seed.value.2 _).ops+
        (fee Q c+((square Q c eu seed.value.2).map (fun q => fee q.1 q.2)).sum)
    rw [result.2,Nat.add_zero]
    ac_rfl

theorem compact_fee (G : Network 2 2) (c : Fin G.nE→ℕ) (u : ∀e,c e≤1) (eu : InnerEuler G c)
    (fee : SquareFee 2) :
    let Q := CompactEdges.graph G c
    let one := fun _ : Fin Q.nE => 1
    (compactMidpoint G c u eu fee).value=(compactMidpoint G c u eu).value ∧
    (compactMidpoint G c u eu fee).ops=(compactMidpoint G c u eu).ops+
      ((freshReads Q one (UnitCopyRead.innerEuler G c eu)).map (fun q => fee q.1 q.2)).sum := by
  have h := fresh_fee (CompactEdges.graph G c) (fun _ => 1) (fun _ => le_rfl) (UnitCopyRead.innerEuler G c eu) fee
  simp only [compactMidpoint,h.1,h.2,true_and]
  omega

end Karzanov.DoubleClique.Island.RoundedMidpointLeaf.Visits
