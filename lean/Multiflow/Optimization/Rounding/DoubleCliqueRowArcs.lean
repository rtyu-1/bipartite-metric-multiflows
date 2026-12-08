import Multiflow.Optimization.SupportReduction.DoubleCliqueRowBalance

/-! Read the signed physical edge flows from the directed LP multipliers.
All sums are over actual row indices. Each coordinate cancels counterflow;
a loop contributes zero net flow and retains its two distinct load charges. -/
namespace Multiflow.DoubleClique.OptimizedPricing.SparseNewton.RowDual

open Barrier (RowIndex)
variable {n m : ℕ} {G : Network n m}

private def orientation (G : Network n m) (e : Fin G.nE) (u v : Fin G.nV) : ℚ :=
  if u=v then 0 else if u=(G.edge e).1 then 1 else -1

private def entry (G : Network n m) (i : Coordinate n m) (e : Fin G.nE)
    (w : ℚ) : Kind G → ℚ
  | .arc a b u v => if a=i then if b=e then orientation G b u v*w else 0 else 0
  | _ => 0

/-- Positive flow goes from the first physical endpoint to the second. -/
def net (G : Network n m) (w : RowIndex G → ℚ) (i : Coordinate n m) (e : Fin G.nE) : ℚ :=
  ∑ j, entry G i e (w j) (kind G j)

private theorem gradient (G : Network n m) (g : Fin G.nV → ℚ) {e u v}
    (joined : G.Joins e u v) :
    (g (G.edge e).2-g (G.edge e).1)*orientation G e u v = g v-g u := by
  by_cases eq : u=v
  · simp [orientation,eq]
  rcases joined with f|r
  · simp [orientation,f,eq]
  · simp [orientation,r,eq]

/-- Cancelling opposite orientations within each coordinate only decreases
the load on each physical edge. -/
theorem net_load (G : Network n m) (w : RowIndex G → ℚ) (nn : ∀ j, 0 ≤ w j)
    (e : Fin G.nE) : (∑ i, |net G w i e|) ≤ arcLoad G w e := by
  unfold net
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    Finset.abs_sum_le_sum_abs (fun j => entry G i e (w j) (kind G j)) Finset.univ)).trans
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j _
  cases h : kind G j with
  | lower a => simp [entry,atEdge]
  | upper a => simp [entry,atEdge]
  | arc a b u v =>
    by_cases eq : b=e
    · subst b
      simp only [entry,if_true,atEdge,decide_true]
      simp only [apply_ite abs,abs_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]
      unfold orientation
      split_ifs <;> simp [abs_of_nonneg (nn j),nn j]
    · simp [entry,atEdge,eq]

private theorem gradient_at (G : Network n m) (w : RowIndex G → ℚ)
    (i : Coordinate n m) (g : Fin G.nV → ℚ) :
    (∑ e, (g (G.edge e).2-g (G.edge e).1)*net G w i e) =
      ∑ j, match kind G j with
        | .arc a _ u v => if a=i then (g v-g u)*w j else 0
        | _ => 0 := by
  simp only [net,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  cases h : kind G j with
  | lower a => simp [entry]
  | upper a => simp [entry]
  | arc a b u v =>
    by_cases eq : a=i
    · subst a
      simp [entry,mul_ite,←mul_assoc,gradient G g (arc_joins G h)]
    · simp [entry,eq]

/-- Signed outflow minus inflow at a physical vertex is the imbalance read
from the source and target rows, also when that vertex has loops. -/
theorem net_imbalance (G : Network n m) (w : RowIndex G → ℚ) (i : Coordinate n m)
    (v : Fin G.nV) :
    (∑ e, ((if (G.edge e).1=v then 1 else 0)-(if (G.edge e).2=v then 1 else 0))*net G w i e) =
      imbalance G w i v := by
  let g (u : Fin G.nV) : ℚ := -(if u=v then 1 else 0)
  have sign (a b : Fin G.nV) : g b-g a =
      (if a=v then 1 else 0)-(if b=v then 1 else 0) := by dsimp only [g]; ring
  simp_rw [←sign]
  rw [gradient_at]
  unfold imbalance mass
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  cases kind G j with
  | lower a => simp [atSource,atTarget]
  | upper a => simp [atSource,atTarget]
  | arc a b u z =>
    by_cases h : a=i <;> by_cases hu : u=v <;> by_cases hz : z=v <;>
      simp [atSource,atTarget,h,hu,hz,g]

/-- The private-leaf decomposition uses the opposite divergence convention. -/
theorem net_leak (G : Network n m) (w : RowIndex G → ℚ) (i : Coordinate n m)
    (v : Fin G.nV) :
    (∑ e, ((if (G.edge e).2=v then 1 else 0)-(if (G.edge e).1=v then 1 else 0))*net G w i e) =
      -imbalance G w i v := by
  rw [←net_imbalance, ←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro e _
  ring

/-- Summation against the physical terminal coordinates recovers precisely
the boundary term of the row-dual objective. -/
theorem net_objective (G : Network n m) (w : RowIndex G → ℚ) :
    (∑ i, ∑ e, (terminalPotential (G:=G) i (G.edge e).2 -
      terminalPotential (G:=G) i (G.edge e).1) * net G w i e) =
      ∑ j, boundary G (kind G j)*w j := by
  simp_rw [gradient_at]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  cases kind G j with
  | lower a => simp [boundary]
  | upper a => simp [boundary]
  | arc a b u v =>
    simp [boundary]


open Multiflow.AlgorithmArithmeticSparse (Work)
open private names names_length from Multiflow.Optimization.Pricing.DoubleCliqueRowDualGap

/-- The outer table follows the explicit numbering of the binary coordinates. -/
abbrev NetTable (G : Network n m) := Vector (Vector ℚ G.nE) (k n m)

private def deposit (G : Network n m) (x : NetTable G) (a : Kind G × ℚ) : NetTable G :=
  match a.1 with
  | .arc i e u v =>
    let k := (number i).val
    let line := x[k]
    x.set k (line.set e.val (line[e.val] + orientation G e u v * a.2))
  | _ => x

private theorem deposit_get (G : Network n m) (x : NetTable G) (a : Kind G × ℚ)
    (i : Coordinate n m) (e : Fin G.nE) :
    (deposit G x a)[(number i).val][e.val] =
      x[(number i).val][e.val] + entry G i e a.2 a.1 := by
  rcases a with ⟨a,w⟩
  cases a with
  | lower t => simp [deposit,entry]
  | upper t => simp [deposit,entry]
  | arc b f u v =>
    by_cases same : b=i
    · subst b
      by_cases eq : f=e
      · subst f; simp [deposit,entry]
      · have diff : f.val ≠ e.val := fun h => eq (Fin.ext h)
        simp [deposit,entry,eq,diff]
    · have diff : (number b).val ≠ (number i).val :=
        fun h => same (number.injective (Fin.ext h))
      simp [deposit,entry,same,diff]

/-- One pass over the paired row names and stored weights. Each visit budgets
the tag checks, edge orientation, coordinate addressing, multiply/add, and
the two table writes. -/
private def accumulate (G : Network n m) (xs : List (Kind G × ℚ))
    (x : NetTable G) : Work (NetTable G) :=
  match xs with
  | [] => ⟨x,0⟩
  | a::tail =>
    let next := accumulate G tail (deposit G x a)
    ⟨next.value,12+next.ops⟩

private theorem accumulate_spec (G : Network n m) (xs : List (Kind G × ℚ))
    (x : NetTable G) :
    (∀ (i : Coordinate n m) (e : Fin G.nE),
      (accumulate G xs x).value[(number i).val][e.val] = x[(number i).val][e.val] +
        (xs.map fun a => entry G i e a.2 a.1).sum) ∧
    (accumulate G xs x).ops = 12 * xs.length := by
  induction xs generalizing x with
  | nil => simp [accumulate]
  | cons a tail ih =>
    obtain ⟨val,cost⟩ := ih (deposit G x a)
    constructor
    · intro i e
      simp [accumulate,val,deposit_get,add_assoc]
    · simp [accumulate,cost,Nat.mul_add,Nat.add_comm]

/-- Enumerate actual row names once in construction order. Read each weight
exactly once. Compute the row count from the graph dimensions so that the
executable readout never rebuilds the LP constraints to obtain their length. -/
private def weightedNames (G : Network n m) (w : RowIndex G → ℚ) : List (Kind G × ℚ) :=
  (names G).zip (List.ofFn fun j : Fin (k n m*(2*G.nE)+2*dim G) =>
    w (j.cast (row_count G).symm))

private theorem weightedNames_eq (G : Network n m) (w : RowIndex G → ℚ) :
    weightedNames G w = List.ofFn (fun j : RowIndex G => (kind G j,w j)) := by
  apply List.ext_getElem
  · simp [weightedNames,names_length,row_count]
  · intro j h₁ h₂
    simp only [weightedNames,List.getElem_zip,List.getElem_ofFn,kind]
    rfl

/-- Compile all signed physical flows by a single scatter pass. The setup
charge includes row-name construction, loading the weight vector, zipping
the two lists, and zeroing the output table. The weight argument represents
a table of previously computed multipliers. -/
def netTable (G : Network n m) (w : RowIndex G → ℚ) : Work (NetTable G) :=
  let r := k n m*(2*G.nE)+2*dim G
  let tab := accumulate G (weightedNames G w)
    (Vector.replicate (k n m) (Vector.replicate G.nE 0))
  ⟨tab.value, 8*r + k n m*(1+G.nE) + 8 + tab.ops⟩

theorem netTable_get (G : Network n m) (w : RowIndex G → ℚ)
    (i : Coordinate n m) (e : Fin G.nE) :
    (netTable G w).value[(number i).val][e.val] = net G w i e := by
  simp only [netTable,(accumulate_spec G _ _).1,Vector.getElem_replicate,
    zero_add,weightedNames_eq,List.map_ofFn,Fin.sum_ofFn,Function.comp_def,net]

theorem netTable_ops (G : Network n m) (w : RowIndex G → ℚ) :
    (netTable G w).ops = 20*(rows G).length + k n m*(1+G.nE) + 8 := by
  simp only [netTable,(accumulate_spec G _ _).2,weightedNames_eq,List.length_ofFn,row_count]
  omega

theorem netTable_bound (G : Network n m) (w : RowIndex G → ℚ) :
    (netTable G w).ops ≤ 100*QueryBudget.graphSize G := by
  rw [netTable_ops,row_count]
  dsimp [dim,QueryBudget.graphSize]
  nlinarith

end Multiflow.DoubleClique.OptimizedPricing.SparseNewton.RowDual
