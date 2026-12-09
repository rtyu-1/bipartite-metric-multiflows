import Multiflow.Optimization.Pricing.DoubleCliqueSparseQueryBudget

/-! Prepare the sparse row table once per physical graph. Vertex ownership
is searched once per vertex, then every arc row is emitted using the two
cached owners. The same compiled table is passed to all Newton iterations. -/
namespace Multiflow.DoubleClique.OptimizedPricing.SparseNewton.Prepared

open Multiflow.AlgorithmArithmeticSparse
open Barrier.Schedule (Centered)
variable {n m : ℕ}

private def terminals (n m : ℕ) : List (Terminal n m) :=
  (List.finRange n).map Sum.inl ++ (List.finRange m).map Sum.inr

private def lookup (G : Network n m) (v : Fin G.nV) :
    List (Terminal n m) → Work (Option (Terminal n m))
  | [] => ⟨none,0⟩
  | t :: ts =>
    if G.terminal t = v then ⟨some t,1⟩
    else let z := lookup G v ts; ⟨z.value,1+z.ops⟩

private theorem lookup_ops (G : Network n m) (v : Fin G.nV) (xs : List (Terminal n m)) :
    (lookup G v xs).ops ≤ xs.length := by
  induction xs with
  | nil => simp [lookup]
  | cons a xs ih =>
    simp only [lookup,List.length_cons]
    split <;> dsimp <;> omega

private theorem lookup_spec (G : Network n m) (v : Fin G.nV) (xs : List (Terminal n m)) :
    (∀ t, (lookup G v xs).value = some t ↔ t ∈ xs ∧ G.terminal t = v) ∧
    ((lookup G v xs).value = none ↔ ∀ t ∈ xs, G.terminal t ≠ v) := by
  induction xs with
  | nil => simp [lookup]
  | cons a xs ih =>
    by_cases eq : G.terminal a = v
    · refine ⟨fun t => ?_,?_⟩
      · simp only [lookup,if_pos eq,Option.some.injEq]
        constructor
        · rintro rfl; exact ⟨List.mem_cons_self,eq⟩
        · rintro ⟨_,hv⟩; exact G.terminal_injective (eq.trans hv.symm)
      · simp [lookup,eq]
    · simp only [lookup,if_neg eq,ih.1,ih.2,List.mem_cons,List.forall_mem_cons]
      refine ⟨fun t => ?_, by simp [eq]⟩
      constructor
      · rintro ⟨h,hv⟩; exact ⟨Or.inr h,hv⟩
      · rintro ⟨rfl|h,hv⟩
        · contradiction
        · exact ⟨h,hv⟩

private theorem mem_terminals (t : Terminal n m) : t ∈ terminals n m := by
  cases t <;> simp [terminals]

/-- Each active vertex has one slot recording its terminal, if present. -/
def ownerTable (G : Network n m) : Work (Vector (Option (Terminal n m)) G.nV) :=
  let ts := terminals n m
  let scanned := Vector.ofFn fun v : Fin G.nV => lookup G v ts
  ⟨scanned.map Work.value, ∑ v : Fin G.nV, scanned[v.val].ops⟩

abbrev owners (G : Network n m) := (ownerTable G).value

theorem owner_work (G : Network n m) :
    (∑ v : Fin G.nV, (lookup G v (terminals n m)).ops) ≤ G.nV*(n+m) := by
  calc
    _ ≤ ∑ _v : Fin G.nV, (terminals n m).length :=
      Finset.sum_le_sum (fun v _ => lookup_ops G v _)
    _ = _ := by simp [terminals, Nat.mul_comm]

theorem owner_table_ops (G : Network n m) : (ownerTable G).ops ≤ G.nV*(n+m) := by
  simpa [ownerTable] using owner_work G

theorem owner_some (G : Network n m) (v : Fin G.nV) (t : Terminal n m) :
    (owners G)[v.val] = some t ↔ G.terminal t = v := by
  simpa [owners,ownerTable,mem_terminals] using (lookup_spec G v (terminals n m)).1 t

theorem owner_none (G : Network n m) (v : Fin G.nV) :
    (owners G)[v.val] = none ↔ ¬ ∃ t, G.terminal t = v := by
  simpa [owners,ownerTable,mem_terminals] using (lookup_spec G v (terminals n m)).2

private def arc (G : Network n m) (cache : Vector (Option (Terminal n m)) G.nV)
    (i : Coordinate n m) (e : Fin G.nE) (u v : Fin G.nV) : Constraint (dim G) :=
  let endpoint (w : Fin G.nV) (pos : Bool) : Terms (dim G) × ℚ :=
    match cache[w.val] with
    | some t => ([],terminalValue i t)
    | none => ([(index G (.inr (i,w)),pos)],-4)
  let a := endpoint u true
  let b := endpoint v false
  ⟨(index G (.inl e),true) :: a.1 ++ b.1,b.2-a.2⟩

private theorem arc_eq (G : Network n m) (i : Coordinate n m) (e u v) :
    arc G (owners G) i e u v = edgeRow G i e u v := by
  have atPoint (w : Fin G.nV) (s : Bool) :
      (match (owners G)[w.val] with
       | some t => ([],(terminalValue i t : ℚ))
       | none => ([(index G (.inr (i,w)),s)],(-4:ℚ))) =
      (freeTerms G i w s,offset G i w) := by
    cases h : (owners G)[w.val] with
    | none =>
      simp [freeTerms,offset,fixed,(owner_none G w).mp h]
    | some t =>
      obtain rfl := (owner_some G w t).mp h
      have ex : ∃ z, G.terminal z = G.terminal t := ⟨t,rfl⟩
      simp [freeTerms,offset,fixed,ex,start_pin]
  dsimp only [arc]
  rw [atPoint,atPoint]
  rfl

def compile (G : Network n m) : Work (List (Constraint (dim G))) :=
  let search := ownerTable G
  let cache := search.value
  let geometry := (List.finRange (k n m)).flatMap fun j =>
    (List.finRange G.nE).flatMap fun e =>
      let (u,v) := G.edge e
      [arc G cache (number.symm j) e u v,arc G cache (number.symm j) e v u]
  let boxes := (List.finRange (dim G)).flatMap fun j => [lower j,upper j]
  -- Upper charges include creating the terminal list, its owner search,
  -- two cached reads and the RHS subtraction in every oriented row.
  ⟨geometry ++ boxes, (n+m) + G.nV + search.ops + 12*k n m*G.nE + 4*dim G⟩

theorem compile_rows (G : Network n m) : (compile G).value = rows G := by
  simp only [compile,rows,← show owners G = (ownerTable G).value from rfl,arc_eq]
  rfl

theorem compile_ops (G : Network n m) :
    (compile G).ops ≤ 32*((1+k n m)*(1+G.nV+G.nE))^2 := by
  have terminalsLE : n+m ≤ G.nV := by
    simpa [Terminal] using Fintype.card_le_of_injective G.terminal G.terminal_injective
  let D := (1+k n m)*(1+G.nV+G.nE)
  have v : G.nV ≤ D := by dsimp [D]; nlinarith
  have d : dim G ≤ D := by dsimp [dim,D]; nlinarith
  have e : k n m*G.nE ≤ D := by dsimp [D]; nlinarith
  have one : 1 ≤ D := by dsimp [D]; nlinarith
  have D2 : D ≤ D*D := by simpa using Nat.mul_le_mul_left D one
  have mult := Nat.mul_le_mul v (terminalsLE.trans v)
  have attempts := owner_table_ops G
  change n+m+G.nV+(ownerTable G).ops+12*k n m*G.nE+4*dim G ≤ 32*D^2
  nlinarith only [terminalsLE,v,d,e,D2,mult,attempts]

private def gradientStep (cs : List (Constraint d)) (x q : Vec d) : Work (Vec d) :=
  (prepare x cs).bind fun rs =>
    (Newton.rhs rs q).bind fun rhs =>
      let y := AlgorithmArithmeticCG.solve (Newton.realize rs) rhs
      ⟨y.value,y.ops⟩

private def advance (cs : List (Constraint d)) (factor : ℚ) (s : Newton.Schedule.State d) :
    Work (Newton.Schedule.State d) :=
  let q := Newton.scale factor s.2
  let y := gradientStep cs s.1 q
  ⟨(Newton.shift s.1 y.value,q),d+y.ops+d⟩

private def loop (cs : List (Constraint d)) (r : ℚ) (s : Work (Newton.Schedule.State d)) :
    ℕ → Work (Newton.Schedule.State d)
  | 0 => s
  | i+1 => loop cs r (s.bind (advance cs r)) i

private theorem loop_succ (cs : List (Constraint d)) (r : ℚ) (s : Work (Newton.Schedule.State d)) (i) :
    loop cs r s (i+1) = (loop cs r s i).bind (advance cs r) := by
  induction i generalizing s with
  | zero => rfl
  | succ i ih => exact ih (s.bind (advance cs r))

private theorem loop_eq (G : Network n m) (r : ℚ) (s : Newton.Schedule.State (dim G)) (i : ℕ) :
    loop (rows G) r ⟨s,0⟩ i = Barrier.Schedule.run G r s i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [loop_succ,ih]; rfl

/-- Only comparisons, doubling and incrementing are needed to obtain the
ceiling logarithm of a positive ratio. -/
private def logFrom (target current : ℕ) (pos : 0 < current) : Work ℕ :=
  if h : current < target then
    let next := logFrom target (current+current) (by omega)
    ⟨next.value+1,next.ops+3⟩
  else ⟨0,1⟩
termination_by target-current

private theorem logFrom_le (target current : ℕ) (pos : 0 < current) (j : ℕ) :
    (logFrom target current pos).value ≤ j ↔ target ≤ current*2^j := by
  induction j generalizing current with
  | zero =>
    rw [logFrom]
    split <;> simp_all
  | succ j ih =>
    rw [logFrom]
    split
    · simp only [Nat.add_le_add_iff_right]
      rw [ih]
      constructor <;> intro h <;> simpa [pow_succ,add_mul,Nat.mul_two,Nat.mul_assoc,mul_add] using h
    · rename_i stop
      have pw := Nat.one_le_pow j.succ 2 (by decide)
      have h : current ≤ current*2^j.succ := by simpa using Nat.mul_le_mul_left current pw
      have done := (Nat.le_of_not_gt stop).trans h
      simp [done]

private theorem logFrom_ops (target current : ℕ) (pos : 0 < current) :
    (logFrom target current pos).ops = 1+3*(logFrom target current pos).value := by
  rw [logFrom]
  split
  · have ih := logFrom_ops target (current+current) (by omega)
    dsimp; omega
  · rfl
termination_by target-current

private def logCost (v : ℕ) := logFrom v 1 (by decide)
private theorem logCost_value (v : ℕ) : (logCost v).value = Nat.clog 2 v := by
  have h (j) : (logCost v).value ≤ j ↔ Nat.clog 2 v ≤ j := by
    simpa [logCost,Nat.le_pow_iff_clog_le (by decide : 1<2)] using logFrom_le v 1 (by decide) j
  exact le_antisymm ((h _).2 le_rfl) ((h _).1 le_rfl)

/-- This search is performed once per table and takes at most a linear
number of graph-integer operations, independently of capacities. -/
private def rootFrom (r : ℕ) : ℕ → Work ℕ
  | 0 => ⟨0,1⟩
  | i+1 =>
    if (i+1)*(i+1) ≤ r then ⟨i+1,3⟩
    else let f := rootFrom r i; ⟨f.value,3+f.ops⟩

private theorem rootFrom_spec (r i : ℕ) :
    (rootFrom r i).value = min r.sqrt i ∧ (rootFrom r i).ops ≤ 1+3*i := by
  induction i with
  | zero => simp [rootFrom]
  | succ i ih =>
    simp only [rootFrom]
    split
    · rename_i h
      have h' := Nat.le_sqrt.mpr h
      simp only [min_eq_right h',true_and]
      omega
    · rename_i h
      have h' := not_le.mp (fun k => h (Nat.le_sqrt.mp k))
      dsimp
      omega

private structure Plan where
  decay : ℚ
  grow : ℚ
  coldSteps : ℕ
  hotSteps : ℕ

private def preparePlan (d r B : ℕ) : Work Plan :=
  let root := rootFrom r r
  let width := 100*(root.value+1)
  let rate : ℚ := 1/(width:ℚ)
  let a := logCost (256*(1+d*(3*r)^2))
  let h := logCost (4*(r+1)*B)
  ⟨⟨1-rate,1+rate,width*a.value,width*h.value⟩,32+root.ops+a.ops+h.ops⟩

private theorem step_nat (r u : ℕ) :
    Newton.Schedule.steps r (u:ℚ) = Newton.Schedule.block r * Nat.clog 2 u := by
  simp [Newton.Schedule.steps]

private theorem hot_ratio (r B : ℕ) : 4*((r:ℚ)+1)/(1/(B:ℚ)) = ((4*(r+1)*B:ℕ):ℚ) := by
  push_cast
  rw [div_div_eq_mul_div]
  ring

private theorem plan_value (d r B : ℕ) :
    (preparePlan d r B).value =
      ⟨Newton.Schedule.factor .decay r,Newton.Schedule.factor .grow r,
       Newton.Schedule.steps r ((256*(1+d*(3*r)^2):ℕ):ℚ),
       Newton.Schedule.steps r (4*((r:ℚ)+1)/(1/(B:ℚ)))⟩ := by
  rw [hot_ratio,step_nat,step_nat]
  simp [preparePlan,(rootFrom_spec r r).1,Nat.sqrt_le_self,logCost_value,
    Newton.Schedule.factor,Newton.Schedule.change,Newton.Schedule.rate,Newton.Schedule.block,sub_eq_add_neg]

private theorem plan_ops (d r B : ℕ) :
    (preparePlan d r B).ops ≤ 35+3*r+3*(Nat.clog 2 (256*(1+d*(3*r)^2))+Nat.clog 2 (4*(r+1)*B)) := by
  have log (v : ℕ) : (logCost v).ops = 1+3*Nat.clog 2 v := by
    rw [←logCost_value]; exact logFrom_ops v 1 _
  simp only [preparePlan,log]
  have := (rootFrom_spec r r).2
  omega

/-- Both phases share the same compiled rows. All loops return the arithmetic
counter along with the iterate. B is the objective scaling bound. -/
private def execute (d : ℕ) (cs : List (Constraint d)) (p : Vec d) (B : ℕ) : Work (Vec d) :=
  let r := cs.length
  let x₀ := Vector.replicate d (4 : ℚ)
  let a := (prepare x₀ cs).bind fun rs => Newton.rhs rs (Vector.replicate _ 0)
  let plan := preparePlan d r B
  let cold := loop cs plan.value.decay ⟨(x₀,a.value),0⟩ plan.value.coldSteps
  let t₀ := 1/(B:ℚ)
  let q := Newton.scale t₀ p
  let y := gradientStep cs cold.value.1 q
  let x := Newton.shift cold.value.1 y.value
  let warm := loop cs plan.value.grow ⟨(x,q),0⟩ plan.value.hotSteps
  ⟨warm.value.1,a.ops+cold.ops+(1+d+(y.ops+d))+(1+d+warm.ops)+plan.ops⟩

private theorem execute_eq (G : Network n m) (p : Vec (dim G)) (B : ℕ) :
    execute (dim G) (rows G) p B =
      ⟨(Barrier.Schedule.pricePoint G p B).value,(Barrier.Schedule.pricePoint G p B).ops +
        (preparePlan (dim G) (rows G).length B).ops⟩ := by
  simp only [execute,plan_value,loop_eq]
  rfl

def pricePoint (G : Network n m) (p : Vec (dim G)) (B : ℕ) : Work (Vec (dim G)) :=
  (compile G).bind fun cs => execute (dim G) cs p B

theorem pricePoint_value (G : Network n m) (p : Vec (dim G)) (B : ℕ) :
    (pricePoint G p B).value = (Barrier.Schedule.pricePoint G p B).value := by
  simp [pricePoint,Work.bind,compile_rows,execute_eq]

theorem pricePoint_ops (G : Network n m) (p : Vec (dim G)) (B : ℕ) :
    let D := QueryBudget.graphSize G
    let I := QueryBudget.iterations G B
    (pricePoint G p B).ops ≤ (Barrier.Schedule.pricePoint G p B).ops + 80*(2+I)*D^2 := by
  let D := QueryBudget.graphSize G
  let r := (rows G).length
  let d := dim G
  let A := 256*(1+d*(3*r)^2)
  let H := 4*(r+1)*B
  let I := QueryBudget.iterations G B
  have logLE : Nat.clog 2 A + Nat.clog 2 H ≤ I := by
    change _ ≤ Newton.Schedule.steps r (A:ℚ) + Newton.Schedule.steps r (4*((r:ℚ)+1)/(1/(B:ℚ)))
    rw [hot_ratio,step_nat,step_nat]
    have one : 1 ≤ Newton.Schedule.block r := by unfold Newton.Schedule.block; omega
    have oneA := Nat.mul_le_mul_right (Nat.clog 2 A) one
    have oneH := Nat.mul_le_mul_right (Nat.clog 2 H) one
    dsimp only [A,H] at *
    omega
  have pp : (preparePlan d r B).ops ≤ 35+3*r+3*I := (plan_ops d r B).trans (by
    change 35+3*r+3*(Nat.clog 2 A+Nat.clog 2 H) ≤ _
    omega)
  have cp : (compile G).ops ≤ 32*D^2 := compile_ops G
  have dp : 1 ≤ D := by dsimp [D,QueryBudget.graphSize]; nlinarith
  have bd : d ≤ D := by dsimp [d,dim,D,QueryBudget.graphSize]; nlinarith
  have be : k n m * G.nE ≤ D := by dsimp [D,QueryBudget.graphSize]; nlinarith
  have rr : r ≤ 4*D := by dsimp only [r]; rw [row_count]; dsimp only [d] at bd; nlinarith only [bd,be]
  have d2 : D ≤ D^2 := by simpa [pow_two] using Nat.mul_le_mul_left D dp
  have onesq : 1 ≤ D^2 := dp.trans d2
  have it := Nat.mul_le_mul_left I onesq
  simp only [pricePoint,Work.bind,compile_rows,execute_eq]
  change (compile G).ops + ((Barrier.Schedule.pricePoint G p B).ops + (preparePlan d r B).ops) ≤
    (Barrier.Schedule.pricePoint G p B).ops + 80*(2+I)*D^2
  nlinarith only [pp,cp,rr,d2,onesq,it]

theorem pricePoint_bound (G : Network n m) (p : Vec (dim G)) (U B : ℕ)
    (bound : B ≤ 256*(1+dim G*(2*U)^2)) :
    let D := QueryBudget.graphSize G
    (pricePoint G p B).ops ≤ 1300000*D^2*(D.sqrt+1)*QueryBudget.logFactor D U :=
  (pricePoint_ops G p B).trans
    (QueryBudget.pricePoint_with_extra G p U B 80 _ bound le_rfl)

end Multiflow.DoubleClique.OptimizedPricing.SparseNewton.Prepared
