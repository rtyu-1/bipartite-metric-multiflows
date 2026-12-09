import Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedMixedRoot
import Multiflow.Algorithm.TerminalCuts.DoubleCliqueMidpointLeafWork
import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenCompactSolve

/-! A frozen midpoint solves a four-bank problem by joining roads. The
initial label, the degree-reduced child price, and each tested pairing
are obtained by rounded pricing. The emitted rows and the cached dual
are checked on the original physical edges. -/
namespace Multiflow.DoubleClique.Island.RoundedMidpointLeaf

open AlgorithmArithmeticSparse GeneratorAssembly OptimizedPricing EdgePriceQuery
open TwoSide.SmallPartDriver Frozen LocalReports
open private squareSmall from Multiflow.Algorithm.TerminalCuts.DoubleCliqueMidpointGridLeaf
open private some_rows from Multiflow.Algorithm.TerminalCuts.DoubleCliqueMidpointRoadGrid
open private nodeFee from Multiflow.Algorithm.TerminalCuts.DoubleCliqueMidpointSquareWork
variable {r : ℕ} [NeZero r] {G : Network 2 r}

private abbrev scalar (H : Network 2 r) :=
  BoundedQuery.value (G := H) (by decide) (Nat.pos_of_ne_zero (NeZero.ne r))

private def tablePrice (H : Network 2 r) : Work ℕ :=
  let q := RoundedScalar.report (G := H) (by decide) (Nat.pos_of_ne_zero (NeZero.ne r)) (fun _ => 1)
  ⟨q.value.2,q.ops⟩

private theorem tablePrice_value (rows : List (Road G)) :
    (tablePrice (MidpointSquareWork.indexedTopology G rows)).value =
      scalar (topology G rows) (fun _ => 1) := by
  rw [MidpointSquareWork.indexedTopology_eq]
  exact RoundedScalar.scalar_value _ _ _

abbrev SquareFee (r : ℕ) := (H : Network 2 r) → (Fin H.nE→ℕ) → ℕ

abbrev AnySquareFee := ∀ {r : ℕ}, SquareFee r

private def scan (base : ℕ) : List (List (Road G)) → optParam (SquareFee r) (fun _ _ => 0) → Work (Option (List (Road G)))
  | [],_ => ⟨none,0⟩
  | rows::rest,fee =>
    let H := MidpointSquareWork.indexedTopology G rows
    let original := tablePrice H
    let q := {original with ops:=original.ops+fee H (fun _ => 1)}
    if q.value = base then ⟨some rows,q.ops⟩
    else let tail := scan base rest fee
         ⟨tail.value,q.ops+tail.ops⟩

private theorem scan_value (base : ℕ) (alternatives : List (List (Road G))) (fee : SquareFee r := fun _ _ => 0) :
    (scan base alternatives fee).value = alternatives.find? fun ps => scalar (topology G ps) (fun _ => 1) == base := by
  induction alternatives with
  | nil => rfl
  | cons a t ih =>
    by_cases h : scalar (topology G a) (fun _ => 1) = base <;>
      simp [scan,tablePrice_value,List.find?_cons,h,ih]

private def choose (base : ℕ) : List (List (Road G)) → optParam (SquareFee r) (fun _ _ => 0) → Work (Option (List (Road G)))
  | [ps],_ => ⟨some ps,0⟩
  | alternatives,fee => scan base alternatives fee

private def run (base : ℕ) : List (Fin G.nV) → List (Road G) → optParam (SquareFee r) (fun _ _ => 0) → Work (Option (Counts G))
  | [],rows,_ => let out := RoadEmit.scan rows; ⟨out.value,out.ops⟩
  | v::vs,rows,fee =>
    if o : Ordinary G v then
      let q := choose base (options rows v o) fee
      let localFee := nodeFee rows
      match q.value with
      | none => ⟨none,q.ops+localFee⟩
      | some child => let t := run base vs child fee
                      ⟨t.value,q.ops+localFee+t.ops⟩
    else let t := run base vs rows fee
         ⟨t.value,8*(r+3)+t.ops⟩

private theorem run_value (base : ℕ) (vs : List (Fin G.nV)) (rows : List (Road G)) (fee : SquareFee r := fun _ _ => 0) :
    (run base vs rows fee).value = reduce scalar base vs rows := by
  induction vs generalizing rows with
  | nil => exact RoadEmit.scan_value rows
  | cons v vs ih =>
    rw [run,reduce]
    by_cases o : Ordinary G v
    · simp only [dif_pos o]
      generalize options rows v o = qs
      cases qs with
      | nil => rfl
      | cons x xs =>
        cases xs with
        | nil => exact ih x
        | cons y ys =>
          simp only [choose,scan_value]
          cases (x::y::ys).find? (fun rs => scalar (topology G rs) (fun _ => 1) == base) with
          | none => rfl
          | some child => exact ih child
    · simpa only [dif_neg o] using ih rows

private def small (Q : Network 2 r) (c : Fin Q.nE → ℕ) (unit : ∀ e,c e≤1)
    (eu : InnerEuler Q c) (four : MidpointGridLeaf.Four Q c) (base : ℕ) (same : scalar Q c=base)
    (fee : SquareFee r := fun _ _ => 0) :
    Work (ForkGridPhase.Answer Q c 1) := by
  let rows := run base (List.finRange Q.nV) (initial Q c) fee
  have hit : rows.value = some (squareSmall Q c unit eu four base same).value.val := by
    rw [show rows.value = _ from run_value base (List.finRange Q.nV) (initial Q c) fee,
      ← MidpointSquareWork.result, ← MidpointSquareWork.measured_value]
    exact some_rows Q c unit eu four base same
  let paths := rows.value.get (by rw [hit];rfl)
  have eq : paths = (squareSmall Q c unit eu four base same).value.val :=
    Option.some.inj ((Option.some_get _).trans hit)
  exact ⟨⟨paths,eq.symm ▸ (squareSmall Q c unit eu four base same).value.property⟩,
    rows.ops+8*(Q.nE+Q.nV+1)⟩

/-- Computation reads the rounded scalar again on the physical child if
degree reduction changes the graph. At each ordinary vertex the road solver
charges exactly those candidate queries evaluated before the first hit. -/
def square (Q : Network 2 r) (c : Fin Q.nE → ℕ) (unit : ∀ e,c e≤1) (eu : InnerEuler Q c)
    (base : ℕ) (same : scalar Q c=base) (fee : SquareFee r := fun _ _ => 0) : Work (ForkGridPhase.Answer Q c 1) :=
  if h : MidpointGridLeaf.Four Q c then small Q c unit eu h base same fee
  else
    let H := BoundedReduction.child c eu
    let b := BoundedReduction.capacity c eu
    let normal := BoundedReduction.child_normal eu
    let q := RoundedScalar.report (G := H) (by decide) (Nat.pos_of_ne_zero (NeZero.ne r)) b
    let t := small H b normal.1 (fun v o => by rw [normal.2 v o]; decide) (fun v o => (normal.2 v o).le)
      q.value.2 (RoundedScalar.scalar_value _ _ _).symm fee
    ⟨⟨BoundedReduction.project eu t.value.val,BoundedReduction.project_opt eu t.value.val t.value.property⟩,
      (q.ops+fee H b)+t.ops⟩

/-- The roads use the scalar of the initial rounded label, and that very
label is serialized with the checked integral optimum. -/
def unitSmallMeasured (Q : Network 2 2) (c : Fin Q.nE → ℕ) (unit : ∀ e,c e≤1)
    (eu : InnerEuler Q c) (fee : SquareFee 2 := fun _ _ => 0) : Work (Checked Q c) := by
  let seed := RoundedScalar.report (G := Q) (by decide) (by decide) c
  let f := seed.value.1
  have same : BoundedQuery.value (G := Q) (by decide) (by decide) c = seed.value.2 :=
    (RoundedScalar.scalar_value _ _ _).symm
  let roads := square Q c unit eu seed.value.2 same fee
  let ans := BasisAnswer.ofCounts c f 1 roads.value.val
  have opt := roads.value.property
  have attains : value (interpret 1 roads.value.val) = dualCost Q c (lengthOf f.val) := by
    obtain ⟨F,top,price⟩ := (BoundedQuery.physical_optimum (G:=Q) (by decide) (by decide) c).1
    have equal := le_antisymm (opt.2 F top.1) (top.2 _ opt.1)
    have billed := bill_cast c f
    change (seed.value.2 : ℝ) = 2 * dualCost Q c (lengthOf f.val) at billed
    rw [same] at price
    linarith
  have checked := BasisAnswer.ofCounts_check c f 1 roads.value.val (by decide) opt.1 attains
  let report : Frozen.Report Q := ⟨ans.paths,ans.dualDen,ans.lengths⟩
  exact ⟨⟨report,(Bool.and_eq_true_iff.mp checked).1⟩,(seed.ops+fee Q c)+roads.ops⟩

/-- Delete inactive edges before the midpoint solve, then restore the paths
and dual on the supplied graph and charge that restoration. -/
def compactMidpoint (G : Network 2 2) (c : Fin G.nE → ℕ) (unit : ∀ e,c e≤1)
    (eu : InnerEuler G c) (fee : SquareFee 2 := fun _ _ => 0) : Work (Checked G c) :=
  let Q := CompactEdges.graph G c
  let sub := unitSmallMeasured Q (fun _ => 1) (fun _ => le_rfl) (UnitCopyRead.innerEuler G c eu) fee
  let restored := UnitEdgeReport.measured G c unit sub.value
  ⟨restored.value,sub.ops+restored.ops⟩

theorem checked (G : Network 2 2) (c : Fin G.nE → ℕ) (unit : ∀ e,c e≤1)
    (eu : InnerEuler G c) : (compactMidpoint G c unit eu).value.val.check c = true :=
  (compactMidpoint G c unit eu).value.property

open ForkGridPhase NoSleeves MidpointLeafWork
open private square_price from Multiflow.Algorithm.TerminalCuts.DoubleCliqueMidpointLeafWork
open private squareTag square_metric from Multiflow.Algorithm.TerminalCuts.DoubleCliqueMidpointSquare
open private snapshot snapshot_eq from Multiflow.Optimization.Pricing.DoubleCliqueIndexedSquare
open private rows rows_load rows_value from Multiflow.Algorithm.TerminalCuts.DoubleCliqueMidpointGridLeaf

variable {n m : ℕ} {G : Network n m}

private def atTable (P Q : Network 2 2) (eq : P=Q) (d : Fin Q.nE→ℕ) (u : ∀e,d e≤1)
    (eu : InnerEuler Q d) (base : ℕ) (same : scalar Q d=base) (fee : SquareFee 2 := fun _ _ => 0) : Work (Answer Q d 1) :=
  match Q,eq with
  | _,rfl => square P d u eu base same fee

private def finish (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (u : ∀e,c e≤1)
    (eu : InnerEuler G c) (base : ℕ) (cost : ∀F,Optimal G c F → (base:ℝ)=2*value F) (nd : NoDirect c)
    (p : Selection G c ⟨0,hn⟩ ⟨0,hm⟩ base) (ok : p.hit=true)
    (Q : Network 2 2) (same : Q=Pooling.network G (squareTag p.red p.blue)) (fee : SquareFee 2 := fun _ _ => 0) : Work (Answer G c 2) := by
  let tag := squareTag p.red p.blue
  let P := Pooling.network G tag
  let even := Pooling.innerEuler G tag c eu
  let price := square_price hn hm c base cost nd p ok
  let out := atTable Q P same c u even base price fee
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
    (p : Selection G c ⟨0,hn⟩ ⟨0,hm⟩ base) (ok : p.hit=true) (fee : SquareFee 2 := fun _ _ => 0) : Work (Answer G c 2) :=
  let P := Pooling.network G (squareTag p.red p.blue)
  finish hn hm c u eu base cost nd p ok (snapshot P) (snapshot_eq P) fee

end Multiflow.DoubleClique.Island.RoundedMidpointLeaf
