import Multiflow.Optimization.IntegerArithmetic.AlgorithmArithmeticDivisionSigned
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring

/-! The inverse-table residue update from the quotient-free cone refinement.
The selected row is processed once per column. For all other rows the input
to this procedure consists solely of old residues, the reduced selected
quotient, and graph-bounded cone data. -/
namespace Multiflow.Algorithm.ArithmeticDivision

structure Value where
  value : Int
  work : Nat
  deriving Repr, DecidableEq

/-- Compute the quotient on the pivot row once and keep its residue modulo g. -/
def selected (d g zi : Int) : Value :=
  let k := signed zi d
  let q := signed k.quot g
  ⟨q.rem,k.work+q.work⟩

theorem selected_eq (d g zi : Int) : (selected d g zi).value = (zi/d)%g := by
  simp only [selected,(signed_spec ..).2,(signed_spec ..).1]

/-- The unchanged numerator on the pivot row has a new modulus. -/
def pivotEntry (d g reduced ri : Int) : Value :=
  let r := signed (d*reduced+ri) g
  ⟨r.rem,r.work+2⟩

/-- The nonpivot correction Q is computed using old residues alone. -/
def otherEntry (d g w reduced ri rj : Int) : Value :=
  let q := signed (g*rj-w*ri) d
  let r := signed (q.quot-w*reduced) g
  ⟨r.rem,q.work+r.work+5⟩

private theorem digit_decomp (z d : Int) : z%d = z-d*(z/d) := by
  have h := Int.emod_add_ediv z d
  omega

theorem pivotEntry_eq (d g zi : Int) :
    (pivotEntry d g (selected d g zi).value (zi%d)).value=zi%g := by
  simp only [pivotEntry,(signed_spec ..).2,selected_eq]
  apply (Int.modEq_iff_dvd).mpr
  refine ⟨d*((zi/d)/g),?_⟩
  rw [digit_decomp zi d,digit_decomp (zi/d) g]
  ring

private theorem correction (d g w zi zj out : Int) (hd : d≠0)
    (integral : g*zj-w*zi=d*out) :
    (g*(zj%d)-w*(zi%d))/d=out-g*(zj/d)+w*(zi/d) := by
  apply Int.ediv_eq_of_eq_mul_right hd
  rw [digit_decomp zi d,digit_decomp zj d]
  calc
    _ = g*zj-w*zi + d*(-g*(zj/d)+w*(zi/d)) := by ring
    _ = _ := by rw [integral]; ring

/-- If the new numerator is integral, the cell returns its exact nonnegative
residue at the new modulus. The executable only reads the indicated old
residues, and does not compute the quotient of the nonpivot numerator zj. -/
theorem otherEntry_eq (d g w zi zj out : Int) (hd : d≠0)
    (integral : g*zj-w*zi=d*out) :
    (otherEntry d g w (selected d g zi).value (zi%d) (zj%d)).value = out%g := by
  simp only [otherEntry,(signed_spec ..).2,(signed_spec ..).1,selected_eq,correction d g w zi zj out hd integral]
  apply (Int.modEq_iff_dvd).mpr
  refine ⟨zj/d-w*((zi/d)/g),?_⟩
  rw [digit_decomp (zi/d) g]
  ring

theorem otherEntry_work (d g w red ri rj : Int) (k : Nat)
    (small : (g*rj-w*ri).natAbs<2^k)
    (finalSmall : ((g*rj-w*ri)/d-w*red).natAbs<2^k) :
    (otherEntry d g w red ri rj).work ≤ 33+12*k := by
  have a := signed_work_of_lt_pow (g*rj-w*ri) d k small
  rw [← (signed_spec (g*rj-w*ri) d).1] at finalSmall
  have b := signed_work_of_lt_pow _ g k finalSmall
  dsimp only [otherEntry]
  omega

theorem pivotEntry_work (d g red ri : Int) (k : Nat) (small : (d*red+ri).natAbs<2^k) :
    (pivotEntry d g red ri).work ≤ 16+6*k := by
  have a := signed_work_of_lt_pow _ g k small
  dsimp only [pivotEntry]
  omega

theorem selected_work (d g zi : Int) (k : Nat) (large : zi.natAbs<2^k)
    (quo : (zi/d).natAbs<2^k) : (selected d g zi).work ≤ 28+12*k := by
  have a := signed_work_of_lt_pow zi d k large
  rw [← (signed_spec zi d).1] at quo
  have b := signed_work_of_lt_pow _ g k quo
  dsimp only [selected]
  omega

end Multiflow.Algorithm.ArithmeticDivision
