import Multiflow.Optimization.IntegerArithmetic.AlgorithmArithmeticDivisionResidues
import Init.Data.Vector.OfFn
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Cached inverse-column residues for one containing-cone update. The
quotient of the selected numerator is shared by all p rows of the column.
The entrywise cost counts arithmetic on integers, including the row-index
comparison. -/
namespace Multiflow.Algorithm.ArithmeticDivision
open Finset
variable {p : Nat}

private theorem bits {a : Int} {k : Nat} (lo : -(2^(k:Nat) : Int) < a)
    (hi : a < (2^k : Int)) : a.natAbs < 2^k := by
  have t : (a.natAbs : Int) < (2^k : Int) := by
    by_cases pos : 0≤a
    · simpa [Int.natAbs_of_nonneg pos] using hi
    · rw [Int.ofNat_natAbs_of_nonpos (by omega)];omega
  exact_mod_cast t

private theorem interval {a : Int} {k : Nat} (h : a.natAbs < 2^k) :
    -(2^k : Int)<a ∧ a<(2^k : Int) := by
  have t : (a.natAbs : Int) < (2^k : Int) := by exact_mod_cast h
  by_cases pos : 0≤a
  · rw [Int.natAbs_of_nonneg pos] at t
    omega
  · rw [Int.ofNat_natAbs_of_nonpos (by omega)] at t
    omega

theorem selected_work_large {d g z : Int} (hd : 0<d) {K : Nat} (size : z.natAbs < 2^K) :
    (selected d g z).work ≤ 28+12*K := by
  apply selected_work _ _ _ _ size
  obtain ⟨lo,hi⟩ := interval size
  let B : Int := 2^K
  have bp : 0<B := by exact pow_pos (by decide) _
  have qhigh : z/d<B := (Int.ediv_lt_iff_lt_mul hd).mpr (by nlinarith [mul_nonneg bp.le (show 0≤d-1 by omega)])
  have qlow : -B+1≤z/d := (Int.le_ediv_iff_mul_le hd).mpr (by
    change -B<z at lo
    nlinarith [mul_nonneg (show 0≤B-1 by omega) (show 0≤d-1 by omega)])
  exact bits (by change -B<_;omega) qhigh

private theorem square_cap {d : Int} (hd : 0<d) {L : Nat} (db : d < 2^L) :
    d*d+2*d < (2^(2*L+2):Int) := by
  rw [show 2*L+2=L+L+2 by omega,pow_add,pow_add]
  have bp : 0<(2^L:Int) := pow_pos (by decide) _
  nlinarith [mul_nonneg (show 0≤(2^L:Int)-d by omega) (show 0≤(2^L:Int)+d by omega),
    mul_nonneg (show 0≤(2^L:Int)-1 by omega) (show 0≤(2^L:Int) by omega)]

theorem compact_cell_work {d g w red ri rj : Int} {L : Nat}
    (hd : 0<d) (db : d < 2^L) (hg : 0<g ∧ g≤d)
    (hw : 0≤w ∧ w<d) (hk : 0≤red ∧ red<g) (hi : 0≤ri ∧ ri<d) (hj : 0≤rj ∧ rj<d) :
    (otherEntry d g w red ri rj).work ≤ 33+12*(2*L+2) := by
  have sc := square_cap hd db
  have u := mul_le_mul hg.2 hj.2.le hj.1 hd.le
  have v := mul_le_mul hw.2.le hi.2.le hi.1 hd.le
  have t := mul_le_mul hw.2.le (hk.2.le.trans hg.2) hk.1 hd.le
  have u0 := mul_nonneg hg.1.le hj.1
  have v0 := mul_nonneg hw.1 hi.1
  have t0 := mul_nonneg hw.1 hk.1
  have nb : -(d*d) ≤ g*rj-w*ri ∧ g*rj-w*ri ≤ d*d := by omega
  have ql : -d ≤ (g*rj-w*ri)/d := (Int.le_ediv_iff_mul_le hd).mpr (by simpa using nb.1)
  have qu : (g*rj-w*ri)/d < d+1 := (Int.ediv_lt_iff_lt_mul hd).mpr (by rw [add_mul,one_mul];omega)
  exact otherEntry_work _ _ _ _ _ _ _ (bits (by omega) (by omega)) (bits (by omega) (by omega))

theorem compact_pivot_work {d g red ri : Int} {L : Nat} (hd : 0<d) (db : d < 2^L)
    (hg : 0<g ∧ g≤d) (hk : 0≤red ∧ red<g) (hi : 0≤ri ∧ ri<d) :
    (pivotEntry d g red ri).work ≤ 16+6*(2*L+2) := by
  have sc := square_cap hd db
  have t := mul_le_mul (le_refl d) (hk.2.le.trans hg.2) hk.1 hd.le
  have t0 := mul_nonneg hd.le hk.1
  exact pivotEntry_work _ _ _ _ _ (bits (by omega) (by omega))

def cell (i j : Fin p) (d g : Int) (w ri rj : Int) (q : Value) : Value :=
  let x := if i=j then pivotEntry d g q.value ri else otherEntry d g w q.value ri rj
  {x with work := x.work+1}

/-- Pivot quotient/remainder pair and exact arithmetic receipts for every
entry of a materialized column. -/
structure Column (p : Nat) where
  pivot : Value
  rows : Vector Value p

def column (i : Fin p) (d g z : Int) (W R : Fin p → Int) : Column p :=
  let q := selected d g z
  ⟨q,Vector.ofFn (fun j => cell i j d g (W j) (R i) (R j) q)⟩

@[simp] private theorem vector_get_make {α : Type} (f : Fin p → α) (j : Fin p) :
    (Vector.ofFn f).get j = f j := by
  change (Vector.ofFn f)[j.val] = f j
  simp

def Column.work (c : Column p) := c.pivot.work + ∑ j, (c.rows.get j).work

theorem column_exact (i : Fin p) {d g : Int} (hd : d≠0) (Z W R Z' : Fin p → Int)
    (input : ∀ j,R j=Z j%d) (pivot : Z' i=Z i)
    (outside : ∀ j,j≠i → g*(Z j)-(W j)*(Z i)=d*(Z' j)) (j : Fin p) :
    ((column i d g (Z i) W R).rows.get j).value=Z' j%g := by
  by_cases ij : i=j
  · subst j
    simpa [column,cell,input,pivot] using pivotEntry_eq d g (Z i)
  · simpa [column,cell,ij,input] using otherEntry_eq d g (W j) (Z i) (Z j) (Z' j) hd (outside j (Ne.symm ij))

theorem column_work (i : Fin p) {d g z : Int} {L K : Nat} (hd : 0<d) (db : d < 2^L)
    (hg : 0<g ∧ g≤d) (size : z.natAbs<2^K) (W R : Fin p → Int)
    (weights : ∀ j,0≤W j ∧ W j<d) (residues : ∀ j,0≤R j ∧ R j<d) :
    (column i d g z W R).work ≤ (28+12*K)+p*(34+12*(2*L+2)) := by
  let q := selected d g z
  have qr : 0≤q.value ∧ q.value<g := by
    rw [show q.value=(z/d)%g from selected_eq ..]
    exact ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ hg.1⟩
  have bound (j : Fin p) : (cell i j d g (W j) (R i) (R j) q).work ≤ 34+12*(2*L+2) := by
    by_cases h : i=j
    · have e := compact_pivot_work hd db hg qr (residues i)
      simpa only [cell,if_pos h] using (show (pivotEntry d g q.value (R i)).work+1≤_ by omega)
    · have e := compact_cell_work hd db hg (weights j) qr (residues i) (residues j)
      simp only [cell,if_neg h];omega
  unfold Column.work
  apply Nat.add_le_add (selected_work_large (g:=g) hd size)
  calc
    _ ≤ ∑ _ : Fin p, (34+12*(2*L+2)) := by
      apply Finset.sum_le_sum; intro j _;simpa [column,q] using bound j
    _ = _ := by simp

/-- A complete p by p residue table, built by columns. -/
def table (i : Fin p) (d g : Int) (Z W : Fin p → Int) (R : Fin p → Fin p → Int) :=
  Vector.ofFn (fun k => column i d g (Z k) W (R · k))

/-- All entries of the actual materialized table have their new canonical
residues. The executable reads only row i of the old numerator matrix. -/
theorem table_exact (i : Fin p) {d g : Int} (hd : d≠0)
    (Z R T : Fin p → Fin p → Int) (W : Fin p → Int) (input : ∀ j k,R j k=Z j k%d)
    (pivot : ∀ k,T i k=Z i k) (outside : ∀ j,j≠i → ∀ k,g*Z j k-W j*Z i k=d*T j k)
    (j k : Fin p) : (((table i d g (Z i) W R).get k).rows.get j).value=T j k%g := by
  simpa [table] using column_exact i hd (Z · k) W (R · k) (T · k) (input · k)
    (pivot k) (fun j h=>outside j h k) j

def tableWork (T : Vector (Column p) p) := ∑ k, (T.get k).work

theorem table_work (i : Fin p) {d g : Int} {L K : Nat} (hd : 0<d) (db : d < 2^L)
    (hg : 0<g ∧ g≤d) (Z W : Fin p → Int) (R : Fin p → Fin p → Int)
    (size : ∀ k,(Z k).natAbs<2^K) (weights : ∀ j,0≤W j ∧ W j<d)
    (residues : ∀ j k,0≤R j k ∧ R j k<d) :
    tableWork (table i d g Z W R) ≤ p*((28+12*K)+p*(34+12*(2*L+2))) := by
  unfold tableWork
  calc
    _ ≤ ∑ _ : Fin p, ((28+12*K)+p*(34+12*(2*L+2))) := by
      apply Finset.sum_le_sum; intro k _
      simpa [table] using column_work i hd db hg (size k) W (R · k) weights (residues · k)
    _ = _ := by simp

end Multiflow.Algorithm.ArithmeticDivision
