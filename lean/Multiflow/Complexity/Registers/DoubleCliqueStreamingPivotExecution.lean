import Multiflow.Complexity.Pricing.DoubleCliqueBasisProjectionExecution

/-! The dependent insertion uses two distinct passes: positive coordinates
are filtered first, then the stable argmin recomputes both keys at each
comparison. Only the retained coordinates are updated. -/
namespace Multiflow.DoubleClique.StreamingPivotExecution

open CapacityRays RawPriceProgress SupportPivot ProjectionArithmeticExecution
open private Position Position.inside Position.outside Packed.basis locate ratioMin pivot extend from Multiflow.Optimization.SupportReduction.DoubleCliqueSupportPivot
open private ConeSupportStreamBits.direction ConeSupportStreamBits.objective ConeSupportStreamBits.oriented from Multiflow.Complexity.Registers.DoubleCliqueConeSupportStreamBits
open private ProjectionArithmeticExecution.each ProjectionArithmeticExecution.work_append
  ProjectionArithmeticExecution.work_cons ProjectionArithmeticExecution.work_each from Multiflow.Complexity.Pricing.DoubleCliqueProjectionArithmeticExecution
open private positive_entry from Multiflow.Optimization.FlowRecovery.DoubleCliqueSupportThinning
open InputPolynomial (numdenWidth)

variable {n m : ℕ} {G : Network n m} {k : ℕ}

private def signed (q : Fin k → ℚ) : Fin (k+1) → ℚ × List Op :=
  Fin.cases (1,[.entry 1]) fun j => (-q j,[.negate (q j)])

private theorem signed_value (q : Fin k → ℚ) :
    (fun i => (signed q i).1) = ConeSupportStreamBits.direction q := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

private def gain (r : Fin k → Ray G) (v : Fin k → ℚ × List Op) :
    List (Fin k) → ℚ × List Op
  | [] => (0,[])
  | i::is =>
    let x := v i
    let a := (r i).reward
    let z := x.1*(2*(a:ℚ))
    let tail := gain r v is
    (z+tail.1,x.2++[.cast a,.mul 2 (a:ℚ),.mul x.1 (2*(a:ℚ))]++tail.2++[.add z tail.1])

private theorem gain_value (r : Fin k → Ray G) (v : Fin k → ℚ × List Op) (is : List (Fin k)) :
    (gain r v is).1 = (is.map fun i => (v i).1*(2*((r i).reward:ℚ))).sum := by
  induction is with
  | nil => rfl
  | cons i is ih => simp only [gain,ih,List.map_cons,List.sum_cons]

private def prepare (r : Fin k → Ray G) (v : Fin k → ℚ × List Op) :
    (Fin k → ℚ) × List Op :=
  let out := gain r v (List.finRange k)
  let down := decide (out.1≤0)
  let ds := Vector.ofFn fun i =>
    let cell := v i
    if down then (cell.1,cell.2) else (-cell.1,cell.2++[.negate cell.1])
  (fun i => ds[i].1,out.2++[.le out.1 0]++ProjectionArithmeticExecution.each (fun i => ds[i].2))

private theorem objective_value (r : Fin k → Ray G) (v : Fin k → ℚ × List Op) :
    (gain r v (List.finRange k)).1 = ConeSupportStreamBits.objective r (fun i => (v i).1) := by
  rw [gain_value,←List.ofFn_eq_map,Fin.sum_ofFn]
  rfl

private theorem prepare_value (r : Fin k → Ray G) (v : Fin k → ℚ × List Op) :
    (prepare r v).1 = ConeSupportStreamBits.oriented r (fun i => (v i).1) := by
  funext i
  simp only [prepare,objective_value,ConeSupportStreamBits.oriented,Fin.getElem_fin,Vector.getElem_ofFn]
  split <;> rfl

private def filter (d : Fin k → ℚ) : List (Fin k) → List (Fin k) × List Op
  | [] => ([],[])
  | i::is =>
    let tail := filter d is
    (if 0<d i then i::tail.1 else tail.1,.less 0 (d i)::tail.2)

private theorem filter_value (d : Fin k → ℚ) (is : List (Fin k)) :
    (filter d is).1 = is.filter (fun i => decide (0<d i)) := by
  induction is with
  | nil => rfl
  | cons i is ih => by_cases h : 0<d i <;> simp [filter,ih,h]

private def best (a d : Fin k → ℚ) : Option (Fin k) → List (Fin k) → Option (Fin k) × List Op
  | j, [] => (j,[])
  | none, i::is => best a d (some i) is
  | some j, i::is =>
    let x := a i/d i
    let y := a j/d j
    let tail := best a d (if x<y then some i else some j) is
    (tail.1,[.div (a i) (d i),.div (a j) (d j),.less x y]++tail.2)

private theorem best_value (a d : Fin k → ℚ) (o : Option (Fin k)) (xs : List (Fin k)) :
    (best a d o xs).1=xs.foldl (List.argAux fun b c => a b/d b < a c/d c) o := by
  induction xs generalizing o with
  | nil => cases o <;> rfl
  | cons i is ih =>
    cases o <;> simp only [best,List.foldl_cons,List.argAux,ih,Option.casesOn]

private def select (a d : Fin k → ℚ) : Option (Fin k) × List Op :=
  let pos := filter d (List.finRange k)
  let win := best a d none pos.1
  (win.1,pos.2++win.2)

private theorem select_value (a d : Fin k → ℚ) (hit : ∃ i,0<d i) :
    (select a d).1 = some (ratioMin a d hit).val := by
  simp only [select,best_value,filter_value]
  unfold ratioMin
  dsimp only
  split
  · rename_i j eqn
    exact eqn
  · rename_i eqn
    obtain ⟨i,hi⟩ := hit
    have mem : i ∈ (List.finRange k).filter (fun i => decide (0<d i)) :=
      List.mem_filter.mpr ⟨List.mem_finRange i,decide_eq_true hi⟩
    rw [List.argmin_eq_none.mp eqn] at mem
    contradiction

private def retain (r : Fin (k+1) → Ray G) (a d : Fin (k+1) → ℚ) (j : Fin (k+1)) :
    Pool G × List Op :=
  let t := a j/d j
  let values (i : Fin k) := a (j.succAbove i)-t*d (j.succAbove i)
  (List.ofFn (fun i => (r (j.succAbove i),values i)),
    [.div (a j) (d j)]++ProjectionArithmeticExecution.each (fun i : Fin k =>
      let p := j.succAbove i
      [.mul t (d p),.sub (a p) (t*d p)]))

private def dependent (r : Fin (k+1) → Ray G) (a : Fin (k+1) → ℚ)
    (v : Fin (k+1) → ℚ × List Op) : Pool G × List Op :=
  let ds := prepare r v
  let win := select a ds.1
  match win.1 with
  | none => ([],ds.2++win.2)
  | some j =>
    let out := retain r a ds.1 j
    (out.1,ds.2++win.2++out.2)

private theorem oriented_positive (r : Fin (k+1) → Ray G) (v : Fin (k+1) → ℚ)
    (nz : v 0 ≠ 0) (rel : ∑ i, v i • column (r i) = 0) :
    ∃ i, 0<ConeSupportStreamBits.oriented r v i := by
  apply positive_entry r _
  · exact ⟨0,by
      unfold ConeSupportStreamBits.oriented
      simp only [Fin.getElem_fin,Vector.getElem_ofFn]
      split <;> simp [nz]⟩
  · unfold ConeSupportStreamBits.oriented
    simp only [Fin.getElem_fin,Vector.getElem_ofFn]
    split
    · exact rel
    · simpa only [neg_smul,Finset.sum_neg_distrib,neg_zero] using congrArg Neg.neg rel

private theorem dependent_value (r : Fin (k+1) → Ray G) (a : Fin (k+1) → ℚ)
    (nn : ∀ i, 0≤a i) (tail : LinearIndependent ℚ (fun i : Fin k => column (r i.succ)))
    (v : Fin (k+1) → ℚ × List Op) (nz : (v 0).1 ≠ 0) (rel : ∑ i, (v i).1 • column (r i) = 0) :
    (dependent r a v).1=(Packed.basis (pivot r a nn tail (fun i => (v i).1) nz rel)).pool := by
  let δ := fun i => (v i).1
  let d := ConeSupportStreamBits.oriented r δ
  let hit := oriented_positive r δ nz rel
  have win := select_value a d hit
  simp only [dependent,prepare_value]
  rw [win]
  simp only [retain,pivot,Basis.pool,ConeSupportStreamBits.oriented,ConeSupportStreamBits.objective,
    Fin.getElem_fin,Vector.getElem_ofFn]
  rfl

private theorem dependent_as (r : Fin (k+1) → Ray G) (a : Fin (k+1) → ℚ)
    (nn : ∀ i,0≤a i) (tail : LinearIndependent ℚ (fun i : Fin k => column (r i.succ)))
    (v : Fin (k+1) → ℚ × List Op) (δ : Fin (k+1) → ℚ) (same : (fun i => (v i).1)=δ)
    (nz : δ 0 ≠ 0) (rel : ∑ i, δ i • column (r i)=0) :
    (dependent r a v).1=(Packed.basis (pivot r a nn tail δ nz rel)).pool := by
  subst δ
  exact dependent_value ..

private def insert (B : Basis G) (z : Ray G × ℚ) : Pool G × List Op :=
  let r := Fin.cons z.1 B.ray
  let w := Fin.cons z.2 B.weight
  let look := BasisProjectionExecution.run B z.1
  match look.1 with
  | none => (List.ofFn fun i => (r i,w i),look.2++ProjectionArithmeticExecution.each (fun i => [.entry (w i)]))
  | some q =>
    let out := dependent r w (signed q)
    (out.1,look.2++out.2)

private theorem insert_value (B : Basis G) (z : Ray G × ℚ) (nn : 0≤z.2) :
    (insert B z).1 = (Packed.basis (extend B z nn (locate B z.1).1)).pool := by
  simp only [insert,BasisProjectionExecution.value]
  cases found : (locate B z.1).1 with
  | outside h =>
    simp only [BasisProjectionExecution.output,extend,Basis.pool,Fin.getElem_fin,Vector.getElem_ofFn]
    rfl
  | inside q eqn =>
    simp only [BasisProjectionExecution.output,extend]
    exact dependent_as _ _ _ _ (signed q) _ (signed_value q) _ _

private def rowAt (B : Basis G) (out : Pool G) (same : out=B.pool) (i : Fin B.size) :=
  out.get ((finCongr (show out.length=B.size by rw [same]; simp [Basis.pool])).symm i)

private theorem at_eq (B : Basis G) (out : Pool G) (same : out=B.pool) (i : Fin B.size) :
    rowAt B out same i = (B.ray i,B.weight i) := by
  subst out
  simp [rowAt,Basis.pool,List.get_eq_getElem]

private def rebuild (B : Basis G) (out : Pool G) (same : out=B.pool) : Basis G :=
  let atI := rowAt B out same
  ⟨B.size,fun i => (atI i).1,fun i => (atI i).2,
    fun i => by simpa only [atI,at_eq] using B.nonnegative i,
    by simpa only [atI,at_eq] using B.independent⟩

private theorem rebuild_value (B : Basis G) (out : Pool G) (same : out=B.pool) :
    rebuild B out same = B := by
  simp only [rebuild,at_eq]

/-- The recorded output of each insertion supplies the next concrete basis. -/
def run : (rows : Pool G) → (∀ z∈rows,0≤z.2) → Basis G × List Op
  | [],nn => ((solve [] nn).basis,[])
  | z::zs,nn =>
    let b := run zs (fun x hx => nn x (List.mem_cons_of_mem _ hx))
    let out := insert b.1 z
    let positive := nn z List.mem_cons_self
    let src := Packed.basis (extend b.1 z positive (locate b.1 z.1).1)
    (rebuild src out.1 (insert_value b.1 z positive),b.2++out.2)

theorem value (rows : Pool G) (nn : ∀ z∈rows,0≤z.2) :
    (run rows nn).1=(solve rows nn).basis := by
  induction rows with
  | nil => rfl
  | cons z zs ih =>
    let ok := fun t (ht : t∈zs) => nn t (List.mem_cons_of_mem _ ht)
    simp only [run,rebuild_value,solve]
    exact congrArg (fun b : Basis G => Packed.basis (extend b z (nn z List.mem_cons_self) (locate b z.1).1)) (ih ok)

private theorem work_each_le {d t : ℕ} (f : Fin d → List Op) (h : ∀ i,work (f i)≤t) :
    work (ProjectionArithmeticExecution.each f)≤d*t := by
  change (((List.ofFn f).flatten.map Op.work).sum)≤_
  rw [List.map_flatten,List.sum_flatten]
  simp only [List.map_ofFn,Function.comp_def,Fin.sum_ofFn]
  simpa using Finset.sum_le_sum (s:=Finset.univ) (g:=fun _ => t) (fun i _ => h i)

private theorem signed_work (q : Fin k → ℚ) (i : Fin (k+1)) : work (signed q i).2≤1 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · change 0≤1
    decide
  · exact le_rfl

private theorem gain_work (r : Fin k → Ray G) (v : Fin k → ℚ × List Op)
    (h : ∀ i,work (v i).2≤1) (xs : List (Fin k)) : work (gain r v xs).2≤4*xs.length := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [gain,ProjectionArithmeticExecution.work_append,List.length_cons]
    change work (v i).2+2+work (gain r v xs).2+1≤4*(xs.length+1)
    have := h i
    omega

private theorem prepare_work (r : Fin k → Ray G) (v : Fin k → ℚ × List Op) (h : ∀ i,work (v i).2≤1) :
    work (prepare r v).2≤6*k+1 := by
  have score := gain_work r v h (List.finRange k)
  rw [List.length_finRange] at score
  simp only [prepare,ProjectionArithmeticExecution.work_append]
  apply (Nat.add_le_add (Nat.add_le_add_right score 1) (work_each_le (t:=2) _ _)).trans (by omega)
  intro i
  simp only [Fin.getElem_fin,Vector.getElem_ofFn]
  split
  · exact (h _).trans (by decide)
  · rw [ProjectionArithmeticExecution.work_append]
    exact Nat.add_le_add_right (h i) 1

private theorem filter_work (d : Fin k → ℚ) (xs : List (Fin k)) :
    work (filter d xs).2=xs.length ∧ (filter d xs).1.length≤xs.length := by
  induction xs with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons i xs ih =>
    simp only [filter,ProjectionArithmeticExecution.work_cons,ih.1,List.length_cons]
    constructor
    · change 1+xs.length=xs.length+1
      omega
    · split
      · exact Nat.succ_le_succ ih.2
      · exact ih.2.trans (Nat.le_succ _)

private theorem best_work (a d : Fin k → ℚ) (o : Option (Fin k)) (xs : List (Fin k)) :
    work (best a d o xs).2≤3*xs.length := by
  induction xs generalizing o with
  | nil => cases o <;> rfl
  | cons i xs ih =>
    cases o with
    | none => exact (ih _).trans (by simp)
    | some j =>
      simp only [best,ProjectionArithmeticExecution.work_append,List.length_cons]
      apply (Nat.add_le_add_left (ih _) 3).trans (by omega)

private theorem select_work (a d : Fin k → ℚ) : work (select a d).2≤4*k := by
  obtain ⟨h,len⟩ := filter_work d (List.finRange k)
  rw [List.length_finRange] at h len
  have next := best_work a d none (filter d (List.finRange k)).1
  simp only [select,ProjectionArithmeticExecution.work_append,h]
  omega

private theorem retain_work (r : Fin (k+1) → Ray G) (a d : Fin (k+1) → ℚ) (j : Fin (k+1)) :
    work (retain r a d j).2≤2*k+1 := by
  simp only [retain,ProjectionArithmeticExecution.work_append]
  rw [ProjectionArithmeticExecution.work_each (k:=2) _ (fun _ => rfl)]
  change 1+k*2≤2*k+1
  omega

private theorem dependent_work (r : Fin (k+1) → Ray G) (a : Fin (k+1) → ℚ) (v : Fin (k+1) → ℚ × List Op)
    (h : ∀ i,work (v i).2≤1) : work (dependent r a v).2≤32*(k+1) := by
  have prep := prepare_work r v h
  have choose := select_work a (prepare r v).1
  unfold dependent
  dsimp only
  split <;> simp only [ProjectionArithmeticExecution.work_append]
  · omega
  · rename_i j _
    have := retain_work r a (prepare r v).1 j
    omega

private theorem insert_work (B : Basis G) (z : Ray G × ℚ) :
    work (insert B z).2≤(locate B z.1).2+32*(B.size+1) := by
  have first := BasisProjectionExecution.charge B z.1
  unfold insert
  dsimp only
  split <;> simp only [ProjectionArithmeticExecution.work_append]
  · rw [ProjectionArithmeticExecution.work_each (k:=0) _ (fun _ => rfl),Nat.mul_zero,Nat.add_zero]
    omega
  · exact Nat.add_le_add first (dependent_work _ _ _ (signed_work _))

theorem charge (rows : Pool G) (nn : ∀ z∈rows,0≤z.2) :
    work (run rows nn).2≤(solve rows nn).ops := by
  induction rows with
  | nil => rfl
  | cons z zs ih =>
    let ok := fun t (ht : t∈zs) => nn t (List.mem_cons_of_mem _ ht)
    have old := ih ok
    have stage := insert_work (solve zs ok).basis z
    simp only [run,solve,ProjectionArithmeticExecution.work_append,value]
    exact (Nat.add_le_add old stage).trans (by omega)

end Multiflow.DoubleClique.StreamingPivotExecution
