import Multiflow.Optimization.Pricing.DoubleCliqueRawStepWork
import Multiflow.Algorithm.FlowAssembly.DoubleCliqueGridArcs
import Multiflow.Optimization.Pricing.DoubleCliquePhysicalPricing

/-! Build dyadic thresholds once for the complete integer grid. Each cell
records comparisons and the arithmetic actually used on its descent. -/
namespace Multiflow.DoubleClique.OptimizedPricing.GridQuantWork
open SparseNewton
open private powers descend descend_spec width_eq from Multiflow.Optimization.Pricing.DoubleCliqueRawStepWork
open private logCost logCost_value logFrom_ops from Multiflow.Optimization.Pricing.DoubleCliqueSparseSetup
open RawPriceProgress (floorBits)
variable {n m : ℕ}

private theorem floor_steps (k : ℕ) (x : ℚ) : (floorBits k x).2 = k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => unfold floorBits; dsimp only; split <;> simp [ih,Nat.add_comm]

private def cell (K w : ℕ) (mids : List ℕ) (x : ℚ) : (ℤ × ℕ) × ℕ :=
  if x < 0 then
    let p := descend mids ((K : ℚ)*(-x))
    ((-(p.1 : ℤ),w+1),p.2+4)
  else
    let p := descend mids ((K : ℚ)*x)
    (((p.1 : ℤ),w+1),p.2+2)

private theorem cell_spec (K U : ℕ) (x : ℚ) :
    let w := (K*(U+1)).log2+1
    let p := cell K w (powers w).2 x
    p.1 = GridArcs.quantize K U x ∧ p.2 ≤ 3*w+4 := by
  dsimp only
  by_cases h : x < 0
  · simp only [cell,GridArcs.quantize,if_pos h,(descend_spec _ _).1,floor_steps,true_and]
    exact Nat.add_le_add_right (descend_spec _ _).2 4
  · simp only [cell,GridArcs.quantize,if_neg h,(descend_spec _ _).1,floor_steps,true_and]
    have b := (descend_spec ((K*(U+1)).log2+1) ((K:ℚ)*x)).2
    omega

abbrev Values (G : Network n m) := Vector (Vector (ℤ × ℕ) G.nE) (k n m)

structure Table (G : Network n m) where
  values : Values G
  ops : ℕ

private theorem tab_get {a : Type*} {d : ℕ} (f : Fin d → a) (i : Fin d) :
    (Vector.ofFn f)[i] = f i := Vector.getElem_ofFn i.isLt

/-- Both output projections share the table of computed cells. The fixed
charges include the denominator and range arithmetic, scanning for the
largest edge capacity, and the two terminal-coordinate widths. -/
def build (G : Network n m) (K U : ℕ) (arc : GridArcs.Flow G) : Table G :=
  let top := K*(U+1)
  let bits := logCost (top+1)
  let width := if top=0 then 1 else bits.value
  let mids := (powers width).2
  let tab := Vector.ofFn fun i : Fin (k n m) =>
    Vector.ofFn fun e : Fin G.nE => cell K width mids (arc (number.symm i) e)
  ⟨Vector.ofFn fun i => Vector.ofFn fun e => tab[i][e].1,
    20+n+m+G.nE+bits.ops+width+∑ i : Fin (k n m), ∑ e : Fin G.nE, tab[i][e].2⟩

private theorem width_spec (v : ℕ) : (if v=0 then 1 else (logCost (v+1)).value) = v.log2+1 := by
  by_cases h : v=0
  · simp [h]
  · simpa [h,logCost_value] using width_eq v (Nat.pos_of_ne_zero h)

theorem get (G : Network n m) (K U : ℕ) (arc : GridArcs.Flow G) (i : Fin (k n m)) (e : Fin G.nE) :
    (build G K U arc).values[i][e] = GridArcs.quantize K U (arc (number.symm i) e) := by
  simp only [build,tab_get,width_spec]
  exact (cell_spec _ _ _).1

theorem ops_bound (G : Network n m) (K U : ℕ) (arc : GridArcs.Flow G) :
    let w := (K*(U+1)).log2+1
    (build G K U arc).ops ≤ 21+n+m+G.nE+4*w+k n m*G.nE*(3*w+4) := by
  let v := K*(U+1)
  let w := v.log2+1
  have ops : (logCost (v+1)).ops = 1+3*(logCost (v+1)).value := logFrom_ops _ 1 _
  have size : (logCost (v+1)).value ≤ w := by
    by_cases h : v=0
    · simp [h,w,logCost_value]
    · exact (logCost_value _).le.trans (width_eq v (Nat.pos_of_ne_zero h)).le
  unfold build
  simp only [tab_get,width_spec]
  have inner (i : Fin (k n m)) := Finset.sum_le_sum (s:=Finset.univ) (fun e _ =>
    (cell_spec K U (arc (number.symm i) e)).2)
  have all := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => inner i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,← Nat.mul_assoc] at all
  apply Nat.add_le_add _ all
  change 20+n+m+G.nE+(logCost (v+1)).ops+w ≤ 21+n+m+G.nE+4*w
  omega

end Multiflow.DoubleClique.OptimizedPricing.GridQuantWork
