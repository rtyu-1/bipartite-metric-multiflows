import Multiflow.Optimization.SupportReduction.DoubleCliqueSupportExactness
import Multiflow.Optimization.SupportReduction.DoubleCliqueSupportPivot

/-! Recover exact physical multiflows by amplifying the capacity vector, then
reducing the single grid-pricing answer to independent paths and slacks. -/
namespace Multiflow.DoubleClique.GridExactFlow
open CapacityRays RawPriceProgress SupportExactness Island OptimizedPricing GeneratorAssembly
variable {n m : ℕ} {G : Network n m}

/-- The full path lists are read to test edge membership in each slack
load. The remaining terms cover the amplification products, the cached
scaled capacities, rational rescaling of every row and output table reads. -/
def prepCharge (ps : Counts G) : ℕ :=
  let steps := (ps.map (fun z => z.1.steps.length)).sum
  8*(G.nE+1)+4*ps.length+G.nE*(2*steps+2*ps.length+6)

def prepBudget (G : Network n m) : ℕ :=
  let H := PhysicalPricing.allowance G
  8*(G.nE+1)+4*H+G.nE*(2*H*(G.nV+1)+6)

private theorem prepCharge_le (ps : Counts G) (h : ps.length ≤ PhysicalPricing.allowance G) :
    prepCharge ps ≤ prepBudget G := by
  let H := PhysicalPricing.allowance G
  have steps : (ps.map (fun z => z.1.steps.length)).sum ≤ ps.length * G.nV := by
    calc
      _ ≤ (ps.map fun _ => G.nV).sum := List.sum_le_sum fun z _ => by
        have ht := z.1.simple.length_le_card
        simp only [List.length_cons,List.length_map,Fintype.card_fin] at ht
        omega
      _ = _ := by simp [List.map_const']
  have bound : 2*(ps.map (fun z => z.1.steps.length)).sum+2*ps.length+6 ≤ 2*H*(G.nV+1)+6 := by
    have le := steps.trans (Nat.mul_le_mul_right G.nV h)
    change _ ≤ H*G.nV at le
    change ps.length ≤ H at h
    nlinarith only [le,h]
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 4 h) _)
    (Nat.mul_le_mul_left _ bound)

def pricingCharge {b : Fin G.nE → ℕ} (q : GridPricing.Report G b) : ℕ :=
  q.lpOps+q.tableOps+q.gridOps+q.supportOps+q.peelOps+q.assembled.ops+q.auxOps

/-- The returned pool stores rational coefficients. Its `stock` interpreter
drops slack rows and casts these exact coefficients to the real model. -/
structure Report (G : Network n m) (c : Fin G.nE → ℕ) where
  label : Pinned G
  pool : Pool G
  nonnegative : ∀ z ∈ pool, 0 ≤ z.2
  represented : ∀ e, CapacityRays.represented pool e = c e
  positive_tight : ∀ f ∈ minimizers G c, ∀ z ∈ pool, 0 < z.2 → z.1.Tight (lengthOf (G:=G) f.val)
  label_optimal : label ∈ minimizers G c
  row_bound : pool.length ≤ G.nE
  optimal : Optimal G c (stock pool)
  exact_value : value (stock pool) = dualCost G c (lengthOf (G:=G) label.val)
  pricingOps : ℕ
  prepOps : ℕ
  prep_bound : prepOps ≤ prepBudget G
  pivotOps : ℕ
  pivot_bound : pivotOps ≤ PhysicalPricing.allowance G * (64*(G.nE+1)^3)

/-- One scaled physical grid-pricing call followed by one streaming
support reduction. The amplified LP is queried at the actual capacity
magnitudes, so its arithmetic charge is reported separately. -/
def solve (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) : Report G c := by
  let L := precision G.nE
  let caps := Vector.ofFn (fun e => L*c e)
  let b (e : Fin G.nE) := caps[e]
  let query := GridPricing.solve hn hm b
  let a := query.assembled.reply
  let ps := divide L (CapacityRays.pool b a.den a.paths)
  have h := candidates_spec hn hm L (precision_pos _) c
  let pivot := SupportPivot.solve ps h.2.1
  let out := pivot.basis.pool
  have props := pivot.basis.pool_spec
  have ind := props.1
  have nn := props.2.1
  have representedRows := props.2.2.1
  have gain := props.2.2.2
  have rep e := ((representedRows e).trans (pivot.rep e)).trans (h.2.2.1 e)
  have optimal := exact_basic hn hm c out ind nn rep (pivot.gain.trans_eq gain.symm)
  have len : ps.length ≤ PhysicalPricing.allowance G := by
    simpa only [ps,divide,List.length_map,CapacityRays.pool,List.length_append,pathRows,
      List.length_finRange] using a.count
  exact ⟨a.label,out,nn,rep,positive_tight_of_exact c out a.label nn rep optimal.2.2,
    h.1,optimal.1,optimal.2.1,optimal.2.2,pricingCharge query,prepCharge a.paths,
    prepCharge_le a.paths ((Nat.le_add_right ..).trans a.count),
    pivot.ops,(SupportPivot.solve_work ps h.2.1).trans (Nat.mul_le_mul_right _ len)⟩

theorem solve_pricingOps (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) :
    (solve hn hm c).pricingOps = pricingCharge (GridPricing.solve hn hm (scaled (G:=G) (precision G.nE) c)) :=
  rfl

theorem solve_prepOps (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) :
    (solve hn hm c).prepOps = prepCharge (GridPricing.reply hn hm (scaled (G:=G) (precision G.nE) c)).paths :=
  rfl

theorem solve_spec (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) :
    let out := solve hn hm c
    (rationalStock out.pool).length ≤ G.nE ∧ Optimal G c (stock out.pool) ∧
      value (stock out.pool) = dualCost G c (lengthOf (G:=G) out.label.val) ∧
      out.pivotOps ≤ PhysicalPricing.allowance G * (64*(G.nE+1)^3) :=
  ⟨(stock_count _).trans (solve hn hm c).row_bound,(solve hn hm c).optimal,
    (solve hn hm c).exact_value,(solve hn hm c).pivot_bound⟩

end Multiflow.DoubleClique.GridExactFlow
