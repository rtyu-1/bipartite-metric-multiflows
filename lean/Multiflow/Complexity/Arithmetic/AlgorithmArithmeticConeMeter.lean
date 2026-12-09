import Multiflow.Optimization.SupportReduction.AlgorithmArithmeticConePivot

/-! One materialized cone pivot. The counted terms are the direction
search, new generator, inverse numerators and residue table. -/
namespace Multiflow.Algorithm.ArithmeticCone
open Matrix ArithmeticDivision
variable {p : Nat}

theorem Frame.same (x y : Frame p) (a : x.A=y.A) (z : x.Z=y.Z) (r : x.R=y.R)
    (d : x.d=y.d) (s : x.s=y.s) : x=y := by
  cases x;cases y;simp_all

def rayCell (f : Frame p) (w : Direction f) (r : Fin p) : Value :=
  let z := signed (∑ j,f.A r j*(w.W j:ℤ)) f.d
  ⟨z.quot,z.work+2*p⟩

def inverseCell (f : Frame p) (w : Direction f) (i r k : Fin p) : Value :=
  if r=i then ⟨f.Z i k,0⟩ else
    let z := signed ((w.W i:ℤ)*f.Z r k-(w.W r:ℤ)*f.Z i k) f.d
    ⟨z.quot,z.work+3⟩

def localWork (f : Frame p) (w : Direction f) (i : Fin p) : Nat :=
  w.work+(∑ r,(rayCell f w r).work)+(∑ r,∑ k,(inverseCell f w i r k).work)+
    tableWork (table i f.d (w.W i) (f.Z i) (fun j=>(w.W j:ℤ)) f.R)

structure Meter (f : Frame p) (w : Direction f) (i : Fin p) (hi : 0<w.W i) where
  frame : Frame p
  work : Nat
  physical : frame=refine f w i hi
  charged : work=localWork f w i

/-- Project both the value and its scalar bill from the same stored cell.
The adjugate and the uninstrumented update occur only in proof fields. -/
def metered (f : Frame p) (w : Direction f) (i : Fin p) (hi : 0<w.W i) : Meter f w i hi := by
  let ray := Vector.ofFn (rayCell f w)
  let zs := Vector.ofFn (fun r=>Vector.ofFn (inverseCell f w i r))
  let rs := table i f.d (w.W i) (f.Z i) (fun j=>(w.W j:ℤ)) f.R
  let A := f.A.updateCol i (fun r=>(ray[r.val]).value)
  let Z := Matrix.of (fun (r k : Fin p)=>(zs[r.val][k.val]).value)
  let R := Matrix.of (fun (r k : Fin p)=>((rs.get k).rows.get r).value)
  let canonical := refine f w i hi
  have eqA : A=canonical.A := by
    change f.A.updateCol i _ = replace f w i
    simp only [ray,Vector.getElem_ofFn,rayCell,replace]
    rfl
  have eqZ : Z=canonical.Z := by
    ext r k
    change (zs[r.val][k.val]).value=nextNumerators f w i r k
    by_cases eq : r=i <;> simp [zs,inverseCell,nextNumerators,eq]
  have eqR : R=canonical.R := rfl
  let next : Frame p := ⟨A,Z,R,w.W i,hi,f.s,f.unit,eqA ▸ canonical.determinant,
    eqZ ▸ eqA ▸ canonical.left,eqA ▸ eqZ ▸ canonical.right,eqR ▸ eqZ ▸ canonical.residue⟩
  let bill := w.work+(∑ r : Fin p,(ray[r.val]).work)+(∑ r : Fin p,∑ k : Fin p,(zs[r.val][k.val]).work)+tableWork rs
  refine ⟨next,bill,?_,?_⟩
  · exact Frame.same next canonical eqA eqZ eqR rfl rfl
  · simp [bill,ray,zs,localWork,rs]

/-- The receipt follows the actual sequence of refined integer frames. -/
inductive Bills : Frame p → Nat → Nat → Prop
  | stop (f : Frame p) : Bills f 0 1
  | next (f : Frame p) (w : Direction f) (i : Fin p) (hi : 0<w.W i)
      (scan : Nat) (visits : scan≤3*p) {n work : Nat}
      (tail : Bills (refine f w i hi) n work) :
      Bills f (n+1) (localWork f w i+scan+1+3*p+3*p*p+work)

end Multiflow.Algorithm.ArithmeticCone
