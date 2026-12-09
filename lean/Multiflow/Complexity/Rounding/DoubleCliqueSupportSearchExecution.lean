import Multiflow.Complexity.Registers.DoubleCliqueDenseColumnExecution
import Multiflow.Complexity.Rounding.DoubleCliqueSupportExecution

/-! Replay the dense elimination actually used to select a support direction.
The same table routine is also used to select rows in protected projections. -/
namespace Multiflow.DoubleClique.SupportSearchExecution
open Matrix InputPolynomial DenseColumnExecution
open Multiflow.AlgorithmArithmetic.InitialBox.Physical
open Multiflow.AlgorithmArithmetic.InitialBox.Physical.SupportElimination
open Multiflow.AlgorithmArithmeticCG (Fits)
open private eliminateWork pivot augmented nonzeroRow from Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialDependence
open private rowOps row_length from Multiflow.Complexity.Registers.DoubleCliqueDenseColumnExecution
open private fits_length from Multiflow.Complexity.Registers.DoubleCliqueInputPolynomial
open private Qrow Qrows from Multiflow.Complexity.Registers.DoubleCliqueSupportTableBits
variable {n : ℕ}

private def first (keep : Fin n → Bool) : List (Fin n) → Option (Fin n) × List (Fin n)
  | [] => (none,[])
  | i::rest => if keep i then (some i,[i]) else
      let tail := first keep rest
      (tail.1,i::tail.2)

private theorem first_value (keep : Fin n → Bool) (js : List (Fin n)) :
    (first keep js).1 = js.find? keep := by
  induction js with
  | nil => rfl
  | cons i js ih => cases test : keep i <;> simp [first,test,List.find?_cons,ih]

private def products (order : RowOrder n) (T : Table n) (a : Fin n→ℚ) (i : Fin n) :=
  ((order.indices i).map fun j => T i j*a j).sum

private theorem dot_eq (order : RowOrder n) (T : Table n) (a : Fin n→ℚ) :
    products order T a = T *ᵥ a := by
  funext i
  unfold products
  rw [((order.complete i).map (fun j => T i j * a j)).sum_eq]
  rw [←List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]
  rfl

private def next (T : Table n) (q : Fin n→ℚ) (p : Option (Fin n)) : Table n :=
  match p with
  | none => T
  | some j => fun i k => T i k - q i*( (q j)⁻¹*T j k )

private def after (T : Table n) (q : Fin n→ℚ) : Option (Fin n) → List ℚ
  | none => []
  | some p =>
    let inv := (q p)⁻¹
    [inv] ++ (List.finRange n).map (fun j => inv*T p j) ++
      (List.finRange n).flatMap fun i => (List.finRange n).flatMap fun j =>
        let z := q i*(inv*T p j)
        [z,T i j-z]

private def step (order : RowOrder n) (a : Fin n→ℚ) (T : Table n) : Table n × List ℚ :=
  let q := products order T a
  let key := first (fun i => decide (q i≠0)) (List.finRange n)
  let dots := (List.finRange n).flatMap (fun i => rowOps (fun j => T i j*a j) (order.indices i))
  (next T q key.1,dots ++ key.2.map q ++ after T q key.1)

private theorem step_value (order : RowOrder n) (a : Fin n→ℚ) (T : Table n) :
    (step order a T).1 = (eliminateWork a T).value := by
  unfold step
  dsimp only
  rw [dot_eq,first_value]
  change next T (T *ᵥ a) (pivot (T *ᵥ a)) = _
  simp only [eliminateWork,Vector.getElem_ofFn]
  cases h : pivot (T *ᵥ a) <;> simp only [h,next,Fin.getElem_fin,Vector.getElem_ofFn,
    Pi.smul_apply,smul_eq_mul]

private theorem step_registers (order : RowOrder n) (T : Table n) (a : Fin n→ℤ) {B : ℕ}
    (h : SupportTableBits.StepTrace a T B) :
    ∀ x∈(step order (Qrow a) T).2, numdenWidth x ≤ B+1 := by
  intro x hx
  dsimp only [step] at hx
  rw [dot_eq] at hx
  rcases List.mem_append.mp hx with start|tail
  · rcases List.mem_append.mp start with dots|tested
    · obtain ⟨i,_,hit⟩ := List.mem_flatMap.mp dots
      exact row_bounded (fun j => fits_length (h.product i j))
        (fun js len => fits_length (h.dotPrefix i js len)) _ ((order.complete i).length_eq.trans List.length_finRange).le x hit
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp tested
      exact fits_length (h.projected i)
  · cases key : (first (fun i => decide ((T *ᵥ Qrow a) i≠0)) (List.finRange n)).1 with
    | none => rw [key] at tail; exact False.elim (List.not_mem_nil tail)
    | some p =>
      rw [key] at tail
      rcases List.mem_append.mp tail with before|cells
      · rcases List.mem_append.mp before with inv|row
        · obtain rfl := List.mem_singleton.mp inv
          exact fits_length (h.pivot p p p).1
        · obtain ⟨j,_,rfl⟩ := List.mem_map.mp row
          exact fits_length (h.pivot p j p).2.1
      · obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp cells
        obtain ⟨j,_,out⟩ := List.mem_flatMap.mp hi
        simp only [List.mem_cons,List.not_mem_nil,or_false] at out
        rcases out with rfl|rfl
        · exact fits_length (h.pivot i j p).2.2.1
        · exact fits_length (h.pivot i j p).2.2.2

/-- Suffixes are processed first, as in the production table fold. -/
def tableRun (order : RowOrder n) : List (Fin n→ℚ) → Table n × List ℚ
  | [] => (1,[])
  | a::rs =>
    let prev := tableRun order rs
    let t := step order a prev.1
    (t.1,prev.2++t.2)

theorem table_value (order : RowOrder n) (rows : List (Fin n→ℚ)) :
    (tableRun order rows).1 = (tableWork rows).value := by
  induction rows with
  | nil => rfl
  | cons a rs ih => simp only [tableRun,tableWork,ih,step_value]

theorem table_registers (order : RowOrder n) (rows : List (Fin n→ℤ)) {B : ℕ}
    (h : SupportTableBits.During rows B) :
    ∀ x∈(tableRun order (Qrows rows)).2, numdenWidth x≤B+1 := by
  induction rows with
  | nil => simp [Qrows,tableRun]
  | cons a rs ih =>
    intro q hit
    change q∈(tableRun order (Qrows rs)).2 ++ (step order (Qrow a) (tableRun order (Qrows rs)).1).2 at hit
    rcases List.mem_append.mp hit with rest|last
    · exact ih h.1 q rest
    · rw [table_value] at last
      exact step_registers order _ _ h.2 q last

/-- The zero tests that restrict the support precede the dense solve.
The row test may inspect any coordinate of the rows that it visits. -/
def search (order : RowOrder n) (rows : List (Fin n→ℚ)) (x : Fin n→ℚ) :=
  let out := tableRun order (augmented rows x)
  let matchRow := first (fun i => decide (∃ j, out.1 i j ≠ 0)) (List.finRange n)
  (matchRow.1.map (fun i => out.1 i), ((List.finRange n).map x ++ out.2) ++
    matchRow.2.flatMap (fun i => (List.finRange n).map (fun j => out.1 i j)))

theorem search_value (order : RowOrder n) (rows : List (Fin n→ℚ)) (x : Fin n→ℚ) :
    (search order rows x).1 = (findDependencyWork rows x).value := by
  simp only [search,first_value,table_value,findDependencyWork,nonzeroRow]

private theorem first_length (keep : Fin n → Bool) (js : List (Fin n)) :
    (first keep js).2.length≤js.length := by
  induction js with
  | nil => exact le_rfl
  | cons i js ih =>
    cases h : keep i
    · simpa only [first,h,Bool.false_eq_true,if_false,List.length_cons,Nat.add_le_add_iff_right] using ih
    · simp [first,h]

private theorem blocks {α β : Type} (f : α → List β) (xs : List α) (k : ℕ)
    (lengths : ∀ i,(f i).length=k) : (xs.flatMap f).length = xs.length*k := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.flatMap_cons,List.length_append,lengths,ih,List.length_cons,Nat.succ_mul]; omega

private theorem after_length (T : Table n) (q : Fin n→ℚ) (p : Fin n) :
    (after T q (some p)).length=1+n+2*n^2 := by
  simp only [after,List.length_append,List.length_singleton,List.length_map,List.length_finRange]
  rw [blocks _ _ (n*2) (fun i => by
    rw [blocks _ _ 2 (fun _ => rfl),List.length_finRange]),List.length_finRange]
  ring

private theorem step_charge (order : RowOrder n) (a : Fin n→ℚ) (T : Table n) :
    (step order a T).2.length≤(eliminateWork a T).ops := by
  have dots : ((List.finRange n).flatMap fun i =>
      rowOps (fun j => T i j*a j) (order.indices i)).length=2*n^2 := by
    rw [blocks _ _ (2*n) (fun i => by rw [row_length,(order.complete i).length_eq,List.length_finRange]),
      List.length_finRange]
    ring
  let q := T *ᵥ a
  let key := first (fun i => decide (q i≠0)) (List.finRange n)
  have count : key.2.length≤n := (first_length ..).trans_eq List.length_finRange
  have label : key.1 = pivot q := first_value .. 
  dsimp only [step]
  rw [dot_eq]
  simp only [List.length_append,List.length_map,dots,eliminateWork,Vector.getElem_ofFn]
  change 2*n^2+key.2.length+(after T q key.1).length≤_
  rw [label]
  cases pick : pivot q with
  | none =>
    change 2*n^2+key.2.length+0≤2*n^2+n
    omega
  | some p =>
    change 2*n^2+key.2.length+(after T q (some p)).length≤2*n^2+n+1+n+2*n^2
    rw [after_length]
    omega

theorem table_charge (order : RowOrder n) (rs : List (Fin n→ℚ)) :
    (tableRun order rs).2.length≤(tableWork rs).ops := by
  induction rs with
  | nil => exact le_rfl
  | cons a rs ih =>
    simp only [tableRun,List.length_append,tableWork,table_value]
    exact Nat.add_le_add ih (step_charge ..)

theorem search_charge (order : RowOrder n) (rs : List (Fin n→ℚ)) (x : Fin n→ℚ) :
    (search order rs x).2.length≤(findDependencyWork rs x).ops := by
  let ts := tableRun order (augmented rs x)
  let read := first (fun i => decide (∃ j,ts.1 i j≠0)) (List.finRange n)
  have count : read.2.length≤n := (first_length ..).trans_eq List.length_finRange
  have cells : (read.2.flatMap fun i => (List.finRange n).map (fun j => ts.1 i j)).length≤n^2 := by
    rw [blocks _ _ n (fun _ => by simp),pow_two]
    exact Nat.mul_le_mul_right n count
  simp only [search,findDependencyWork,List.length_append,List.length_map,List.length_finRange]
  exact Nat.add_le_add (Nat.add_le_add_left (table_charge ..) _) cells

open private augZ aug_cast aug_unit aug_size from Multiflow.Complexity.Rounding.DoubleCliqueSupportPivotBits
open private rows from Multiflow.Optimization.SupportReduction.DoubleCliqueCompactBasisWeights
open CompactTightSystem

private theorem find_registers {E : ℕ} (C : KernelSnap.ZMatrix E n) (small : ∀ i j, |C i j|≤1)
    (x : Fin n→ℚ) (order : RowOrder n) {W : ℕ} (point : ∀ i,numdenWidth (x i)≤W)
    (during : SupportTableBits.During (augZ C x) (SupportTableBits.stepBits (E+n) n))
    (room : SupportTableBits.stepBits (E+n) n+1≤W) :
    ∀ q∈(search order (rows C) x).2, numdenWidth q≤W := by
  unfold search
  rw [aug_cast]
  intro q mem
  rcases List.mem_append.mp mem with start|read
  · rcases List.mem_append.mp start with init|ops
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp init
      exact point i
    · exact (table_registers order _ during q ops).trans room
  · obtain ⟨i,_,cell⟩ := List.mem_flatMap.mp read
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp cell
    rw [table_value]
    have ht := SupportTableBits.table_fits (augZ C x) (aug_unit C small x) i j
    apply (fits_length ht).trans
    apply le_trans _ room
    have len := aug_size C x
    have tab : SupportTableBits.tableBits (augZ C x).length n ≤ SupportTableBits.tableBits (E+n) n := by
      unfold SupportTableBits.tableBits CompactRecoveryBits.weightBits
      exact Nat.mul_le_mul_right _ (by omega)
    dsimp only [SupportTableBits.stepBits]
    omega

/-- At the instant a row is eliminated, the left factor in each product
comes from precisely the table of its remaining suffix. -/
def TableOperands (order : RowOrder n) (rs : List (Fin n→ℤ)) (W : ℕ) : Prop :=
  ∀ pre a tail, rs = pre ++ a :: tail → ∀ i j,
    numdenWidth ((tableRun order (Qrows tail)).1 i j) ≤ W ∧ numdenWidth (a j : ℚ) ≤ W

theorem table_operands (order : RowOrder n) (rs : List (Fin n→ℤ))
    (small : ∀ a∈rs, ∀ j, |a j|≤1) {m : ℕ} (len : rs.length≤m) :
    TableOperands order rs (SupportTableBits.stepBits m n+1) := by
  intro pre a tail eq i j
  subst rs
  have coeff : Fits 0 (a j : ℚ) := by
    constructor
    · simpa using small a (List.mem_append_right _ List.mem_cons_self) j
    · simp
  have ht := SupportTableBits.table_fits tail
    (fun z hz => small z (List.mem_append_right _ (List.mem_cons_of_mem _ hz))) i j
  have short : tail.length≤m := by simp only [List.length_append,List.length_cons] at len; omega
  have top : SupportTableBits.tableBits tail.length n ≤ SupportTableBits.tableBits m n := by
    unfold SupportTableBits.tableBits CompactRecoveryBits.weightBits
    exact Nat.mul_le_mul_right _ (by omega)
  rw [table_value]
  refine ⟨(fits_length ht).trans ?_,(fits_length coeff).trans (by omega)⟩
  dsimp only [SupportTableBits.stepBits]
  omega

/-- The dense products and comparisons in every support search performed by
the encoder on this input, including the last unsuccessful search. -/
def AtInput {m : ℕ} {G : Network n m} (hn : 0<n) (hm : 0<m) (t : Fin G.nE→ℕ) (W : ℕ) : Prop :=
  let C := ((SparseCoefficients.compactMeasured hn (OptimizedPricing.RoundedGridReply.original hn hm t).1.val).value).coeff
  ∀ (i : ℕ) (a : SupportExecution.Search (colCount G)), (SupportExecution.physicalCalls hn hm t)[i]? = some a →
    ∀ order, (∀ q∈(search order (rows C) a.point).2, numdenWidth q≤W) ∧
      TableOperands order (augZ C a.point) W

/-- Every support query issued after the rounded sign solver stopped, including
the failed final search, has a uniformly bounded elimination tape. -/
theorem physical :
    ∃ A k : ℕ, ∀ {n m : ℕ} (hn : 0<n) (hm : 0<m) (G : Network n m) (c t : Fin G.nE→ℕ),
      (t=c ∨ t=StrongSparseSpectrum.doubledTable (G:=G) c) →
      AtInput hn hm t (A*(input G c)^k) := by
  obtain ⟨A,k,all⟩ := RoundedRunBounds.original
  refine ⟨A,k,?_⟩
  intro n m hn hm G c t mode
  let T := (SparseCoefficients.compactMeasured hn (OptimizedPricing.RoundedGridReply.original hn hm t).1.val).value
  let p := (OptimizedPricing.RoundedGridReply.original hn hm t).1
  have same : T.coeff = matrix hn p.val := SparseCoefficients.compact_coeff hn p.val
  have small (e j) : |T.coeff e j|≤1 := same ▸ entry_bound hn p.val _ _
  obtain ⟨w,room,physical⟩ := (all hn hm G c).support
  dsimp only [AtInput]
  intro i a atSite order
  have registers := (physical t mode).2 i a atSite
  refine ⟨fun q hit => (find_registers T.coeff small a.point order registers.1 registers.2.1.1
    registers.2.1.2 q hit).trans room,?_⟩
  intro pre z tail eq u v
  have pair := table_operands order _ (aug_unit T.coeff small a.point) (aug_size T.coeff a.point) pre z tail eq u v
  exact ⟨pair.1.trans (registers.2.1.2.trans room),pair.2.trans (registers.2.1.2.trans room)⟩

end Multiflow.DoubleClique.SupportSearchExecution
