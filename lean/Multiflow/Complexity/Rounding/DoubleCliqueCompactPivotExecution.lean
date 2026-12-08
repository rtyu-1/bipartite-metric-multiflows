import Multiflow.Complexity.Rounding.DoubleCliqueSupportExecution
import Multiflow.Complexity.Registers.DoubleCliqueStreamingPivotInput

/-! Arithmetic executed on the compact support after a nonzero dependence
has been found. The ratio scan runs from the tail of the coordinate list,
retaining divisions and comparisons of losing candidates. -/
namespace Multiflow.DoubleClique.CompactPivotExecution

open Multiflow.AlgorithmArithmetic.InitialBox Multiflow.AlgorithmArithmetic.InitialBox.Physical
open Multiflow.AlgorithmArithmeticCG (coordinates BoundedWork)
open SupportReduction ProjectionArithmeticExecution
open StreamingPivotExecution (Bounded)
open InputPolynomial (numdenWidth pivotValues)
open private SupportReduction.Minimum SupportReduction.minimumWork from Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialRatio
open private SupportReduction.positivePivot from Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialSupport
open private SupportExecution.oriented SupportExecution.scanMinimum
  from Multiflow.Complexity.Rounding.DoubleCliqueSupportExecution
open private ProjectionArithmeticExecution.each ProjectionArithmeticExecution.work_each
  ProjectionArithmeticExecution.work_append from Multiflow.Complexity.Pricing.DoubleCliqueProjectionArithmeticExecution
open private StreamingPivotExecution.cat StreamingPivotExecution.allCells from Multiflow.Complexity.Registers.DoubleCliqueStreamingPivotInput
variable {n : ℕ}

private def record {x v : Vec n} {is : List (Fin n)} : SupportReduction.Minimum x v is → Option ℚ
  | .empty _ => none
  | .found q _ _ => some q

def scan (x v : Vec n) : List (Fin n) → Option ℚ × List Op
  | [] => (none,[])
  | i::is =>
    let tail := scan x v is
    let a := v i
    if 0<a then
      let q := x i/a
      match tail.1 with
      | none => (some q,tail.2++[.less 0 a,.div (x i) a])
      | some b => (some (min q b),tail.2++[.less 0 a,.div (x i) a,.le q b])
    else (tail.1,tail.2++[.less 0 a])

theorem scan_exact (x v : Vec n) (is : List (Fin n)) :
    (scan x v is).1 = SupportExecution.scanMinimum x v is ∧
    work (scan x v is).2 = (SupportReduction.minimumWork x v is).ops := by
  change (scan x v is).1 = record (SupportReduction.minimumWork x v is).value ∧ _
  induction is with
  | nil => simp [scan,SupportReduction.minimumWork,record,work]
  | cons i is ih =>
    obtain ⟨val,cost⟩ := ih
    cases h : (SupportReduction.minimumWork x v is).value <;> by_cases hp : 0<v i <;>
      simp only [h,record] at val <;>
      simp [scan,SupportReduction.minimumWork,hp,h,val,record,ProjectionArithmeticExecution.work_append,cost,work,Op.work] <;> exact cost

private theorem ratio_exact (x v : Vec n) (pos : ∃ i, 0<v i) :
    (scan x v (List.finRange n)).1 = some (ratioWork x v pos).value ∧
    work (scan x v (List.finRange n)).2 = (ratioWork x v pos).ops := by
  obtain ⟨val,cost⟩ := scan_exact x v (List.finRange n)
  cases h : (SupportReduction.minimumWork x v (List.finRange n)).value with
  | empty no =>
    obtain ⟨i,hi⟩ := pos
    exact (no i (List.mem_finRange i) hi).elim
  | found q src least =>
    simpa only [SupportExecution.scanMinimum,h,ratioWork] using And.intro val cost

private def signs (v : Vec n) := ProjectionArithmeticExecution.each fun i => [Op.less 0 (v i)]
private def negations (v : Vec n) := ProjectionArithmeticExecution.each fun i => [Op.negate (v i)]
private def move (x v : Vec n) (q : ℚ) :=
  ProjectionArithmeticExecution.each fun i => [.mul q (v i), .sub (x i) (q*v i)]

def pivot (x w : Vec n) : Vec n × List Op :=
  let v := SupportExecution.oriented w
  let t := scan x v (List.finRange n)
  let q := t.1.getD 0
  let reverse := if ∃ i, 0<w i then [] else negations w
  (fun i => x i-q*v i, signs w ++ reverse ++ t.2 ++ move x v q)

private theorem signs_work (v : Vec n) : work (signs v)=n := by
  simpa only [Nat.mul_one] using ProjectionArithmeticExecution.work_each (fun i => [Op.less 0 (v i)]) (k:=1) (fun _ => rfl)

private theorem negations_work (v : Vec n) : work (negations v)=n := by
  simpa only [Nat.mul_one] using ProjectionArithmeticExecution.work_each (fun i => [Op.negate (v i)]) (k:=1) (fun _ => rfl)

private theorem move_work (x v : Vec n) (q : ℚ) : work (move x v q)=2*n := by
  simpa only [Nat.mul_comm n 2] using ProjectionArithmeticExecution.work_each
    (fun i => [.mul q (v i),.sub (x i) (q*v i)]) (k:=2) (fun _ => rfl)

theorem exact_pivot (S : System n) (x w : Vec n) (hx : S.feasible x) (nn : ∀ i,0≤x i)
    (ker : S.null w) (inc : Included w x) (nz : Nonzero w) :
    let out := supportPivotWithWork S x w hx nn ker inc nz
    (pivot x w).1 = out.value.point ∧ work (pivot x w).2 = out.ops := by
  obtain ⟨pos,point⟩ := SupportExecution.pivot_uses_minimum S x w hx nn ker inc nz
  obtain ⟨scanned,_⟩ := ratio_exact x (SupportExecution.oriented w) pos
  constructor
  · rw [point]
    simp only [pivot,scanned,Option.getD_some]
  · have meter (v : Vec n) (p : ∃ i,0<v i) : (ratioWork x v p).ops=work (scan x v (List.finRange n)).2 := (ratio_exact x v p).2.symm
    unfold supportPivotWithWork
    dsimp only
    split
    · rename_i found
      have hp : ∃ i,0<w i := by simpa using found
      simp only [pivot, SupportExecution.oriented, if_pos hp, List.append_nil, ProjectionArithmeticExecution.work_append,
        signs_work,move_work,meter]
    · rename_i missing
      have hp : ¬∃ i,0<w i := by simpa using missing
      have same : coordinates (Vector.ofFn fun i => -w i) = fun i => -w i := by
        funext i
        simp [coordinates]
      simp only [pivot, SupportExecution.oriented, if_neg hp, ProjectionArithmeticExecution.work_append, signs_work, negations_work,
        move_work,meter,same]
      omega

open private SupportExecution.scanMinimum_attained from Multiflow.Complexity.Rounding.DoubleCliqueSupportExecution

private theorem scan_width (x v : Vec n) {W : ℕ} (zero : numdenWidth 0 ≤ W)
    (point : ∀ i, numdenWidth (x i)≤W) (dir : ∀ i, numdenWidth (v i)≤W)
    (candidate : ∀ i, numdenWidth (x i/v i)≤W) (is : List (Fin n)) :
    Bounded W (scan x v is).2 := by
  induction is with
  | nil => simp [scan,Bounded]
  | cons i is ih =>
    by_cases pos : 0<v i
    · cases h : (scan x v is).1 with
      | none =>
        simp only [scan,if_pos pos,h]
        apply StreamingPivotExecution.cat ih
        simp [Bounded,Op.registers,zero,point,dir,candidate]
      | some best =>
        have kept := (scan_exact x v is).1.symm.trans h
        obtain ⟨j,_,_,eq⟩ := SupportExecution.scanMinimum_attained x v is best kept
        have hb := eq ▸ candidate j
        simp only [scan,if_pos pos,h]
        apply StreamingPivotExecution.cat ih
        simp [Bounded,Op.registers,zero,point,dir,candidate,hb]
    · simp only [scan,if_neg pos]
      apply StreamingPivotExecution.cat ih
      simp [Bounded,Op.registers,zero,dir]

theorem pivot_width (x w : Vec n) {W : ℕ} (zero : numdenWidth 0 ≤ W)
    (point : ∀ i, numdenWidth (x i)≤W)
    (bounded : ∀ p i q, q∈pivotValues x w p i → numdenWidth q≤W) :
    Bounded W (pivot x w).2 := by
  let v := SupportExecution.oriented w
  have dir (i) : numdenWidth (w i)≤W := bounded i i _ (by simp [pivotValues])
  have neg (i) : numdenWidth (-w i)≤W := bounded i i _ (by simp [pivotValues])
  have curr (i) : numdenWidth (v i)≤W := by
    by_cases hp : ∃ j,0<w j
    · simpa only [v,SupportExecution.oriented,if_pos hp] using dir i
    · simpa only [v,SupportExecution.oriented,if_neg hp] using neg i
  have arr (p i : Fin n) : numdenWidth (x p/v p)≤W ∧ numdenWidth ((x p/v p)*v i)≤W ∧
      numdenWidth (x i-(x p/v p)*v i)≤W := by
    by_cases hp : ∃ j,0<w j <;>
      simp only [v,SupportExecution.oriented,hp,if_true,if_false] <;>
      exact ⟨bounded p i _ (by simp [pivotValues]),bounded p i _ (by simp [pivotValues]),
        bounded p i _ (by simp [pivotValues])⟩
  let tape := scan x v (List.finRange n)
  let q := tape.1.getD 0
  have stored : numdenWidth q≤W ∧ ∀ i, numdenWidth (q*v i)≤W ∧ numdenWidth (x i-q*v i)≤W := by
    cases h : tape.1 with
    | none => simpa only [q,h,Option.getD_none,zero_mul,sub_zero] using
        And.intro zero (fun i => And.intro zero (point i))
    | some z =>
      have kept := (scan_exact x v (List.finRange n)).1.symm.trans h
      obtain ⟨p,_,_,found⟩ := SupportExecution.scanMinimum_attained x v _ z kept
      simp only [q,h,Option.getD_some,←found]
      exact ⟨(arr p p).1,fun i => (arr p i).2⟩
  have inputs : Bounded W (signs w) := StreamingPivotExecution.allCells _
    (fun i => by simp [Bounded,Op.registers,zero,dir])
  have flip : Bounded W (if ∃ i,0<w i then [] else negations w) := by
    split
    · simp [Bounded]
    · exact StreamingPivotExecution.allCells _ (fun i => by simp [Bounded,Op.registers,dir,neg])
  have scan := scan_width x v zero point curr (fun i => (arr i i).1) (List.finRange n)
  have update : Bounded W (move x v q) := by
    apply StreamingPivotExecution.allCells
    intro i
    have h := (stored.2 i).1
    have j := (stored.2 i).2
    simp [Bounded,Op.registers,stored.1,curr,point,h,j]
  exact StreamingPivotExecution.cat
    (StreamingPivotExecution.cat (StreamingPivotExecution.cat inputs flip) scan) update

open SupportExecution
open private SupportExecution.calls SupportExecution.table SupportExecution.ready from Multiflow.Complexity.Rounding.DoubleCliqueSupportExecution
open private sys from Multiflow.Optimization.SupportReduction.DoubleCliqueCompactBasisWeights

private theorem calls_head (S : System n) (cap : ℕ) (find : Vec n → BoundedWork (Option (Vec n)) cap)
    (agree : ∀ x, (find x).value=S.find x) (x : Vec n) (hx : S.feasible x) (nn : ∀ i,0≤x i) :
    (SupportExecution.calls S cap find agree x hx nn)[0]? = some ⟨x,(find x).value⟩ := by
  rw [SupportExecution.calls]
  split <;> rename_i h <;> simp [h]

private theorem calls_found (S : System n) (cap : ℕ) (find : Vec n → BoundedWork (Option (Vec n)) cap)
    (agree : ∀ x, (find x).value=S.find x) (x w : Vec n) (hx : S.feasible x) (nn : ∀ i,0≤x i)
    (found : (find x).value=some w) :
    let good := S.some_spec ((agree x).symm.trans found)
    let p := (supportPivotWithWork S x w hx nn good.1 good.2.1 good.2.2).value
    SupportExecution.calls S cap find agree x hx nn =
      ⟨x,some w⟩::SupportExecution.calls S cap find agree p.point p.affine p.nonnegative := by
  dsimp only
  conv_lhs => rw [SupportExecution.calls]
  split
  · rename_i no; cases no.symm.trans found
  · rename_i y hy; obtain rfl := Option.some.inj (hy.symm.trans found); rfl

private theorem calls_none (S : System n) (cap : ℕ) (find : Vec n → BoundedWork (Option (Vec n)) cap)
    (agree : ∀ x, (find x).value=S.find x) (x : Vec n) (hx : S.feasible x) (nn : ∀ i,0≤x i)
    (found : (find x).value=none) :
    SupportExecution.calls S cap find agree x hx nn = [⟨x,none⟩] := by
  rw [SupportExecution.calls]
  split
  · rfl
  · rename_i y hy; cases hy.symm.trans found

def Paid (S : System n) (x w : Vec n) : Prop :=
  ∃ (hx : S.feasible x) (nn : ∀ i,0≤x i) (ker : S.null w) (inc : Included w x) (nz : Nonzero w),
    let out := supportPivotWithWork S x w hx nn ker inc nz
    (pivot x w).1=out.value.point ∧ work (pivot x w).2=out.ops

private theorem at_step (S : System n) (cap : ℕ) (find : Vec n → BoundedWork (Option (Vec n)) cap)
    (agree : ∀ x, (find x).value=S.find x) (x : Vec n) (hx : S.feasible x) (nn : ∀ i,0≤x i)
    (k : ℕ) (a : Search n) (w : Vec n)
    (seen : (SupportExecution.calls S cap find agree x hx nn)[k]?=some a) (live : a.direction=some w) :
    Paid S a.point w ∧ ∃ next : Search n,
      (SupportExecution.calls S cap find agree x hx nn)[k+1]?=some next ∧ next.point=(pivot a.point w).1 := by
  induction k generalizing x with
  | zero =>
    have same := Option.some.inj ((calls_head S cap find agree x hx nn).symm.trans seen)
    subst a
    change (find x).value = some w at live
    let good := S.some_spec ((agree x).symm.trans live)
    let p := (supportPivotWithWork S x w hx nn good.1 good.2.1 good.2.2).value
    have exact := exact_pivot S x w hx nn good.1 good.2.1 good.2.2
    refine ⟨⟨hx,nn,good.1,good.2.1,good.2.2,exact⟩,⟨p.point,(find p.point).value⟩,?_,exact.1.symm⟩
    rw [calls_found S cap find agree x w hx nn live]
    exact calls_head S cap find agree p.point p.affine p.nonnegative
  | succ k ih =>
    cases h : (find x).value with
    | none =>
      rw [calls_none S cap find agree x hx nn h] at seen
      simp at seen
    | some y =>
      let good := S.some_spec ((agree x).symm.trans h)
      let p := (supportPivotWithWork S x y hx nn good.1 good.2.1 good.2.2).value
      rw [calls_found S cap find agree x y hx nn h] at seen ⊢
      exact ih p.point p.affine p.nonnegative seen

/-- A failed search contributes its own charge. A successful search adds
the measured arithmetic of its pivot, including a direction reversal when
the original vector has no positive entry. -/
def charge (searchCost : Vec n → ℕ) (a : Search n) : ℕ :=
  searchCost a.point + match a.direction with
    | none => 0
    | some w => work (pivot a.point w).2

theorem reduce_charge (S : System n) (cap : ℕ) (find : Vec n → BoundedWork (Option (Vec n)) cap)
    (agree : ∀ x, (find x).value=S.find x) (x : Vec n) (hx : S.feasible x) (nn : ∀ i,0≤x i) :
    ((SupportExecution.calls S cap find agree x hx nn).map (charge (fun y => (find y).ops))).sum =
      (reduceWithWork S cap find agree x hx nn).ops := by
  cases found : (find x).value with
  | none =>
    rw [calls_none S cap find agree x hx nn found,reduceWithWork]
    split
    · simp [charge]
    · rename_i w h; cases h.symm.trans found
  | some w =>
    have good := S.some_spec ((agree x).symm.trans found)
    let p := (supportPivotWithWork S x w hx nn good.1 good.2.1 good.2.2).value
    have tail := reduce_charge S cap find agree p.point p.affine p.nonnegative
    rw [calls_found S cap find agree x w hx nn found,reduceWithWork]
    split
    · rename_i h; cases h.symm.trans found
    · rename_i y hy
      have eq : y=w := Option.some.inj (hy.symm.trans found)
      subst y
      simp only [List.map_cons,List.sum_cons,charge]
      have meter := (exact_pivot S x w hx nn good.1 good.2.1 good.2.2).2
      change ((find x).ops+work (pivot x w).2) +
        ((SupportExecution.calls S cap find agree p.point p.affine p.nonnegative).map (charge fun y => (find y).ops)).sum =
        (reduceWithWork S cap find agree p.point p.affine p.nonnegative).ops + (find x).ops +
        (supportPivotWithWork S x w hx nn good.1 good.2.1 good.2.2).ops
      rw [meter,tail]
      omega
termination_by (activeColumns x).card
decreasing_by exact p.drop

open private rows from Multiflow.Optimization.SupportReduction.DoubleCliqueCompactBasisWeights
open private unpackAnd from Multiflow.Complexity.Rounding.DoubleCliqueCompactRecoveryBits
open private SupportExecution.search SupportExecution.feasible from Multiflow.Complexity.Rounding.DoubleCliqueSupportExecution

/-- The accumulated pivot and search charges have precisely the remaining
work charged by the physical compact encoder after the final Gram weights
and coordinate scan have been accounted for. -/
theorem encode_charge {E : ℕ} (C : KernelSnap.ZMatrix E n) (b : Fin E → ℕ) (x : Vec n)
    (ok : (KernelSnap.rational C).mulVec x = fun e => (b e:ℚ)) (nn : ∀ i,0≤x i) :
    let f := SupportExecution.search C
    let short := (reduceWithWork (sys C b) _ f (fun _ => rfl) x (SupportExecution.feasible C b x ok) nn).value
    let active := activeColumns short.point
    let ids := Vector.ofFn (active.orderEmbOfFin rfl)
    let A := fun i (j : Fin active.card) => C i ids[j]
    (CompactBasisWeights.encode C b x ok nn).val.ops =
      ((encoderCalls C b x ok nn).map (charge (fun y => (SupportElimination.findDependencyWork (rows C) y).ops))).sum +
      (GramAnswer.weights A b).ops+n := by
  let f := SupportExecution.search C
  let S := sys C b
  let hx := SupportExecution.feasible C b x ok
  have agg := reduce_charge S _ f (fun _ => rfl) x hx nn
  dsimp only
  change _ = ((SupportExecution.calls S _ f (fun _ => rfl) x hx nn).map
    (charge fun y => (f y).ops)).sum+_+_
  rw [agg]
  unfold CompactBasisWeights.encode
  simp only [unpackAnd]
  rfl

open CompactTightSystem OriginalRecoveryBits
variable {g h : ℕ} {G : Network g h}

/-- Each successful search in the actual compact encoder carries the exact
pivot charge, its returned vector at the next search, and a width bound
on the inputs and output of every operation of the pivot. -/
def Physical (hg : 0<g) (hh : 0<h) (c : Fin G.nE→ℕ) (W : ℕ) : Prop :=
  let S := sys (SupportExecution.table hg hh c).coeff (rhsTable G c)
  let xs := physicalCalls hg hh c
  ∀ (k : ℕ) (a : Search (colCount G)), xs[k]?=some a → ∀ w, a.direction=some w →
    Bounded W (pivot a.point w).2 ∧ Paid S a.point w ∧
    ∃ next : Search (colCount G), xs[k+1]?=some next ∧ next.point=(pivot a.point w).1

theorem physical (hg : 0<g) (hh : 0<h) (c : Fin G.nE→ℕ) {W : ℕ}
    (registers : physicalRegisters hg hh c W) : Physical hg hh c W := by
  intro k a reached w found
  obtain ⟨point,scale,step⟩ := registers.2 k a reached
  have one := scale.2
  have zero : numdenWidth 0≤W := by
    have z : numdenWidth 0=1 := by
      change max (0:ℕ).size (1:ℕ).size = 1
      simp
    rw [z]; omega
  exact ⟨pivot_width _ _ zero point (step w found).2,
    at_step _ _ _ _ _ _ _ k a w reached found⟩

theorem original : ∃ C e : ℕ, ∀ {g h : ℕ} (hg : 0<g) (hh : 0<h) (G : Network g h)
    (c : Fin G.nE→ℕ), let W := C*(InputPolynomial.input G c)^e
    Physical hg hh c W ∧ Physical hg hh (StrongSparseSpectrum.doubledTable (G:=G) c) W := by
  obtain ⟨C,e,reg⟩ := SupportExecution.physical_call_bits
  exact ⟨C,e,fun hg hh G c =>
    ⟨physical hg hh c (reg hg hh G c).1,physical hg hh _ (reg hg hh G c).2.1⟩⟩

end Multiflow.DoubleClique.CompactPivotExecution
