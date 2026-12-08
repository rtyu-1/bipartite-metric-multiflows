import Multiflow.Optimization.Pricing.DoubleCliqueIndexedSquare
import Multiflow.Algorithm.TerminalCuts.DoubleCliqueMidpointRoadGrid
import Multiflow.Algorithm.UnitReduction.DoubleCliqueForkTagPhases

/-! The empty-cut decision only reads terminal degrees and the cached scalar.
Keep its selected owners across the accepted branch. The four-bank solve
then shares an indexed endpoint table and reports original-ID row reads. -/
namespace Multiflow.DoubleClique.Island.MidpointLeafWork
open AlgorithmArithmeticSparse GeneratorAssembly OptimizedPricing ForkGridPhase NoSleeves
open private squareTag square_metric from Multiflow.Algorithm.TerminalCuts.DoubleCliqueMidpointSquare
open private snapshot snapshot_eq from Multiflow.Optimization.Pricing.DoubleCliqueIndexedSquare
open private squareSmall scalar rows rows_load rows_value from Multiflow.Algorithm.TerminalCuts.DoubleCliqueMidpointGridLeaf
open private fee_mono from Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenUnitBudget
open private terminals_bound from Multiflow.Algorithm.Certificates.DoubleCliqueRawParseWork
variable {n m : ℕ} {G : Network n m}

structure Selection (G : Network n m) (c : Fin G.nE→ℕ) (a : Fin n) (b : Fin m) (base : ℕ) where
  red : Fin n
  blue : Fin m
  hit : Bool
  selectedRed : red=MidpointQuery.heaviest (MidpointQuery.red G c) a
  selectedBlue : blue=MidpointQuery.heaviest (MidpointQuery.blue G c) b
  same : hit=MidpointQuery.accepts G c a b base

/-- Each root degree is scanned once and all subsequent owner and total
computations read the cached number. -/
def probe (G : Network n m) (c : Fin G.nE→ℕ) (a : Fin n) (b : Fin m) (base : ℕ) :
    Work (Selection G c a b base) := by
  let red := Vector.ofFn (MidpointQuery.red G c)
  let blue := Vector.ofFn (MidpointQuery.blue G c)
  let r := fun i : Fin n => red[i.val]
  let s := fun j : Fin m => blue[j.val]
  let x := MidpointQuery.heaviest r a
  let y := MidpointQuery.heaviest s b
  let hit := base+2*(r x+s y)==3*((∑ i,r i)+∑ j,s j)
  have re : r=MidpointQuery.red G c := by funext i;exact Vector.getElem_ofFn i.isLt
  have be : s=MidpointQuery.blue G c := by funext i;exact Vector.getElem_ofFn i.isLt
  exact ⟨⟨x,y,hit,congrArg (MidpointQuery.heaviest · a) re,congrArg (MidpointQuery.heaviest · b) be,
    by simp only [hit,x,y,re,be,MidpointQuery.accepts,MidpointQuery.arms]⟩,(n+m)*(8*G.nE+12)+8⟩

theorem probe_bound (G : Network n m) (c : Fin G.nE→ℕ) (a : Fin n) (b : Fin m) (base S : ℕ)
    (room : G.nV+G.nE+1≤S) : (probe G c a b base).ops≤32*S^2 := by
  have term := terminals_bound G
  have ve := Nat.mul_le_mul (by omega : n+m≤S) (by omega : G.nE≤S)
  have self : S≤S^2 := by simpa [pow_two] using Nat.le_mul_of_pos_right S (by omega : 0<S)
  change (n+m)*(8*G.nE+12)+8≤32*S^2
  nlinarith

private theorem square_price (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (base : ℕ)
    (cost : ∀F,Optimal G c F → (base:ℝ)=2*value F) (nd : NoDirect c)
    (p : Selection G c ⟨0,hn⟩ ⟨0,hm⟩ base) (ok : p.hit=true) :
    scalar (Pooling.network G (squareTag p.red p.blue)) c=base := by
  let orig := BoundedQuery.value (G:=G) hn hm
  have origEq : orig c=base := by
    obtain ⟨F,opt,h⟩ := (BoundedQuery.physical_optimum (G:=G) hn hm c).1
    exact_mod_cast h.trans (cost F opt).symm
  have h : MidpointQuery.accepts G c ⟨0,hn⟩ ⟨0,hm⟩ (orig c)=true := origEq.symm ▸ p.same ▸ ok
  let tag := MidpointQuery.bankTag G c ⟨0,hn⟩ ⟨0,hm⟩
  have eq : squareTag p.red p.blue=tag := by rw [p.selectedRed,p.selectedBlue];rfl
  rw [eq]
  obtain ⟨J,opt,price⟩ := (BoundedQuery.physical_optimum (G:=Pooling.network G tag) (by decide) (by decide) c).1
  obtain ⟨F,good,v,_,_⟩ := MidpointQuery.lift_pooled_optimum orig (BoundedQuery.exact_value hn hm)
    c nd _ _ h (pinned_minmax G hn hm) J opt
  have same : (scalar (Pooling.network G tag) c:ℝ)=(base:ℝ) := by rw [price,←v,←cost F good]
  exact_mod_cast same

private def atTable (P Q : Network 2 2) (eq : P=Q) (d : Fin Q.nE→ℕ) (u : ∀e,d e≤1)
    (eu : InnerEuler Q d) (base : ℕ) (same : scalar Q d=base) : Work (Answer Q d 1) :=
  match Q,eq with
  | _,rfl => MidpointRoadGrid.square P d u eu base same

private theorem atTable_eq (P Q : Network 2 2) (eq : P=Q) (d : Fin Q.nE→ℕ) (u : ∀e,d e≤1)
    (eu : InnerEuler Q d) (base : ℕ) (same : scalar Q d=base) :
    atTable P Q eq d u eu base same=MidpointRoadGrid.square Q d u eu base same := by cases eq;rfl

private def finish (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (u : ∀e,c e≤1)
    (eu : InnerEuler G c) (base : ℕ) (cost : ∀F,Optimal G c F → (base:ℝ)=2*value F) (nd : NoDirect c)
    (p : Selection G c ⟨0,hn⟩ ⟨0,hm⟩ base) (ok : p.hit=true)
    (Q : Network 2 2) (same : Q=Pooling.network G (squareTag p.red p.blue)) : Work (Answer G c 2) := by
  let tag := squareTag p.red p.blue
  let P := Pooling.network G tag
  let even := Pooling.innerEuler G tag c eu
  let price := square_price hn hm c base cost nd p ok
  let out := atTable Q P same c u even base price
  let back := Pooling.readCountsWithWork G tag 2 out.value.val
  have rowEq : back.value=rows G tag out.value.val := Pooling.readCountsWithWork_eq G tag 2 _
  have weight : value (interpret 2 back.value)=value (interpret 1 out.value.val) := by
    rw [rowEq,rows_value G tag (square_metric p.red p.blue)]
  have bound (J) (feas : Feasible G c J) : 2*value J≤(base:ℝ) := by
    obtain ⟨F,opt,h⟩ := (BoundedQuery.physical_optimum (G:=G) hn hm c).1
    rw [cost F opt];exact mul_le_mul_of_nonneg_left (opt.2 J feas) (by norm_num)
  have tight : (base:ℝ)=2*value (interpret 1 out.value.val) := by
    obtain ⟨F,opt,h⟩ := (BoundedQuery.physical_optimum (G:=P) (by decide) (by decide) c).1
    have v := (opt.2 _ out.value.property.1).antisymm (out.value.property.2 _ opt.1)
    rw [←price];exact h.trans (congrArg (2*·) v.symm)
  refine ⟨⟨back.value,⟨nonneg_interpret _ _,fun e => ?_⟩,fun J feas => ?_⟩,
    out.ops+back.ops+16*(G.nV+G.nE+5)^2⟩
  · rw [rowEq,rows_load];exact out.value.property.1.2 e
  · rw [weight];have h := bound J feas;rw [tight] at h;linarith

/-- After a hit, the tag closes over two root indices. Endpoint numbering
is materialized before the square runs. Reuse the input scalar and decode
the integer output against the original graph. -/
def solveHit (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (u : ∀e,c e≤1)
    (eu : InnerEuler G c) (base : ℕ) (cost : ∀F,Optimal G c F → (base:ℝ)=2*value F) (nd : NoDirect c)
    (p : Selection G c ⟨0,hn⟩ ⟨0,hm⟩ base) (ok : p.hit=true) : Work (Answer G c 2) :=
  let P := Pooling.network G (squareTag p.red p.blue)
  finish hn hm c u eu base cost nd p ok (snapshot P) (snapshot_eq P)

set_option maxHeartbeats 1600000 in
theorem solveHit_bound (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (u : ∀e,c e≤1)
    (eu : InnerEuler G c) (base : ℕ) (cost : ∀F,Optimal G c F → (base:ℝ)=2*value F) (nd : NoDirect c)
    (p : Selection G c ⟨0,hn⟩ ⟨0,hm⟩ base) (ok : p.hit=true)
    (four : ∀v,CutParity.Ordinary G v → degree G c v≤4) (S : ℕ) (room : 1+3*(G.nV+4)+G.nE≤S) :
    (solveHit hn hm c u eu base cost nd p ok).ops≤128*(G.nV+G.nE+5)*ForkTagPhases.rate S := by
  let tag := squareTag p.red p.blue
  let P := Pooling.network G tag
  let even := Pooling.innerEuler G tag c eu
  let price := square_price hn hm c base cost nd p ok
  let ans := MidpointRoadGrid.square P c u even base price
  let old := MidpointGridLeaf.square P c u even base price
  have v : P.nV=G.nV+4 := by simp [P,Pooling.network,Terminal,Nat.add_assoc]
  have small : MidpointGridLeaf.Four P c := Pooling.ordinary_degrees G tag c (·≤4) (by decide) four
  have calls := MidpointSquareWork.scalarOps_bound P c base
  have scale := fee_mono (show 1+3*P.nV+P.nE≤S by rw [v];exact room)
  have run : old.ops≤3*P.nV*ForkTagPhases.rate S := by
    change (MidpointGridLeaf.square P c u even base price).ops≤_
    simp only [MidpointGridLeaf.square,dif_pos small,squareSmall]
    apply calls.trans
    rw [←Nat.mul_assoc,Nat.mul_comm P.nV]
    exact Nat.mul_le_mul_left _ scale
  have read := MidpointGridLeaf.pooled_read_bound G tag c u even base price 2
  rw [←MidpointRoadGrid.square_value] at read
  have overhead := MidpointRoadGrid.four_work P c u even small base price
  have cap : P.nV+P.nE+1≤S := by rw [v];change G.nV+4+G.nE+1≤S;omega
  have arith := (Nat.mul_le_mul_left 256 (Nat.pow_le_pow_left cap 2)).trans (MidpointRoadGrid.reserve_le S)
  have receipt : ans.ops≤3*P.nV*ForkTagPhases.rate S+ForkTagPhases.rate S := overhead.trans (Nat.add_le_add run arith)
  let D := G.nV+G.nE+5
  have square : S^2≤ForkTagPhases.rate S := by
    have h : 0<ForkPhaseSchedule.multiplier S := by unfold ForkPhaseSchedule.multiplier;positivity
    unfold ForkTagPhases.rate PersistentCost.query
    exact (Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ _)).trans (Nat.le_mul_of_pos_right _ h)
  have width : D≤S := by dsimp [D];omega
  have pos : 0<D := by dsimp [D];omega
  have big : D^2≤ForkTagPhases.rate S := (Nat.pow_le_pow_left width 2).trans square
  have smallV : G.nV+1≤D := by dsimp only [D];omega
  have edges : G.nE≤D := by dsimp only [D];omega
  have vert : P.nV≤D := by dsimp only [D];omega
  have readBound := read.trans (Nat.mul_le_mul edges (Nat.add_le_add_right (Nat.mul_le_mul_left 72
    ((Nat.pow_le_pow_left smallV 2).trans big)) 2))
  have callsBound := receipt.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 vert)) _)
  have atLeast := Nat.le_mul_of_pos_left (ForkTagPhases.rate S) pos
  change (atTable _ P _ c u even base price).ops+
    (Pooling.readCountsWithWork G tag 2 (atTable _ P _ c u even base price).value.val).ops+16*D^2≤_
  rw [atTable_eq]
  have leone : 1≤ForkTagPhases.rate S := (by positivity : 0<D^2).trans_le big
  have ratepos : D≤D*ForkTagPhases.rate S := Nat.le_mul_of_pos_right _ leone
  have h := big.trans (Nat.le_mul_of_pos_left _ pos)
  change ans.ops+(Pooling.readCountsWithWork G tag 2 ans.value.val).ops+16*D^2≤128*D*ForkTagPhases.rate S
  nlinarith

end Multiflow.DoubleClique.Island.MidpointLeafWork
