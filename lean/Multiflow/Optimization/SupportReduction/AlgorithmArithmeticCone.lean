import Multiflow.Complexity.Arithmetic.AlgorithmArithmeticConeMeter
import Multiflow.Complexity.Arithmetic.AlgorithmArithmeticConeRounds

/-! Complete containing-cone descent from a stored integral basis. Starting
coefficients and their sign promise are the only input about the target.
The returned columns include nonnegative coordinates in the starting rays. -/
namespace Multiflow.Algorithm.ArithmeticCone
open Matrix ArithmeticDivision
variable {p : Nat}

def storeCoords {α : Type} (v : Fin p → α) : Fin p → α :=
  let a := Vector.ofFn v
  fun i=>a[i.val]

@[simp] theorem storeCoords_eq {α : Type} (v : Fin p → α) : storeCoords v=v := by
  funext i;simp [storeCoords]

def storeMatrix (A : Mat p) : Mat p :=
  let a := Vector.ofFn (fun i=>Vector.ofFn (A i))
  Matrix.of fun i j => a[i.val][j.val]

@[simp] theorem storeMatrix_eq (A : Mat p) : storeMatrix A=A := by
  ext i j;simp [storeMatrix]

/-- Fill a square array completely before passing any indexed accessor. -/
@[noinline] def squareValues {α : Type} (v : Fin p → Fin p → α) : Vector (Vector α p) p :=
  Vector.ofFn fun i=>Vector.ofFn (v i)

def squareRead {α : Type} (v : Vector (Vector α p) p) (i j : Fin p) : α := v[i.val][j.val]

@[simp] theorem squareRead_values {α : Type} (v : Fin p → Fin p → α) :
    squareRead (squareValues v)=v := by
  funext i j
  simp [squareValues,squareRead]

def Frame.cache (f : Frame p) : Frame p :=
  let a := squareValues f.A
  let z := squareValues f.Z
  let r := squareValues f.R
  { f with
    A := squareRead a
    Z := squareRead z
    R := squareRead r
    determinant := by simpa [a] using f.determinant
    left := by simpa [a,z] using f.left
    right := by simpa [a,z] using f.right
    residue := by simpa [z,r] using f.residue }

@[simp] theorem Frame.cache_eq (f : Frame p) : f.cache=f :=
  Frame.same _ _ (squareRead_values _) (squareRead_values _) (squareRead_values _) rfl rfl

def Frame.ofStored (A Z : Mat p) (d : Nat) (s : ℤ) (pos : 0<d) (unit : s*s=1)
    (det : s*A.det=(d:ℤ)) (left : Z*A=(d:ℤ) • 1) (right : A*Z=(d:ℤ) • 1) : Frame p :=
  let r := squareValues (fun i j=>(signed (Z i j) d).rem)
  ⟨A,Z,squareRead r,d,pos,s,unit,det,left,right,by intro i j; simp [r,signed_spec]⟩

/-- Lift nonnegative coefficients in a child back to the parent rays. -/
def liftCoords (a : Coords p) (W : Fin p → Nat) (i : Fin p) (d : Nat) : Coords p :=
  fun j=>(if j=i then 0 else a j)+(W j:ℚ)*(a i/(d:ℚ))

theorem lift_nonneg (a : Coords p) (W : Fin p → Nat) (i : Fin p) (d : Nat)
    (nn : ∀j,0≤a j) (j : Fin p) : 0≤liftCoords a W i d j := by
  unfold liftCoords
  exact add_nonneg (by split <;> simp [nn])
    (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (nn i) (Nat.cast_nonneg _)))

theorem lift_rep (f : Frame p) (w : Direction f) (i : Fin p) (a : Coords p) :
    current f.A (liftCoords a w.W i f.d)=current (replace f w i) a := by
  funext k
  let d : ℚ := f.d
  let r : ℚ := newRay f w k
  let t := a i/d
  have hd : (f.d:ℚ)≠0 := by exact_mod_cast f.positive.ne'
  have rate : d*t=a i := by dsimp [t,d];field_simp
  have total : d*r=∑ j,(f.A k j:ℚ)*(w.W j:ℚ) := by dsimp only [d,r];exact_mod_cast newRay_eq f w k
  have old (j : Fin p) : (f.A k j:ℚ)*(liftCoords a w.W i f.d j)=
        (if j=i then 0 else (f.A k j:ℚ)*a j)+(f.A k j:ℚ)*(w.W j:ℚ)*t := by
    by_cases eq : j=i <;> simp [liftCoords,eq,t,d] <;> ring
  have newcol (j : Fin p) : ((replace f w i) k j:ℚ)*a j =
      (if j=i then 0 else (f.A k j:ℚ)*a j)+(if j=i then r*a i else 0) := by
    by_cases eq : j=i <;> simp [eq,replace,r,Matrix.updateCol_ne]
  simp only [current,old,newcol,Finset.sum_add_distrib,←Finset.sum_mul,
    Finset.sum_ite_eq',Finset.mem_univ,if_true,←total]
  rw [mul_right_comm d r t,rate,mul_comm]

structure Output (f : Frame p) (target : Coords p) where
  frame : Frame p
  finish : frame.d=1
  b : Coords p
  nonnegative : ∀j,0≤b j
  preserves : current frame.A b=target
  rayCoords : Fin p → Coords p
  rays_nn : ∀i j,0≤rayCoords i j
  rays : ∀i k,current f.A (rayCoords i) k=(frame.A k i:ℚ)
  pivots : Nat
  trace : Trace (4*p) f.d 1 pivots
  work : Nat
  bills : Bills f pivots work

def descend (f : Frame p) (b : Coords p) (nn : ∀j,0≤b j) : Output f (current f.A b) := by
  by_cases done : f.d=1
  · let basis := fun i j : Fin p=>if i=j then (1:ℚ) else 0
    exact ⟨f,done,b,nn,rfl,basis,
      fun i j=>by dsimp [basis];split <;> norm_num,
      fun i k=>by simp [current,basis,mul_ite],0,by rw [done];exact Trace.nil 1,1,.stop f⟩
  · have large : 1<f.d := by have := f.positive;omega
    let w := makeDirection f large
    let i := scanPivot b w.W w.live
    let g := w.W i.val
    have hg := i.property.1
    have small := w.shrink i.val
    have lt : g<f.d := by
      by_cases le : f.d≤g
      · have lower := Nat.mul_le_mul_left (4*p) le
        change 4*p*g+f.d≤4*p*f.d at small
        omega
      · omega
    let move := metered f w i.val hg
    let child := move.frame.cache
    have same : child=refine f w i.val hg := move.frame.cache_eq.trans move.physical
    let values := Vector.ofFn (nextCoords b w.W i.val f.d)
    let b' := fun j : Fin p=>values[j.val]
    have hnn : ∀j,0≤b' j := by
      simpa only [b',values,Vector.getElem_ofFn] using next_nonneg b w.W i.val f.d nn hg i.property.2
    have exactA : child.A=replace f w i.val := congrArg Frame.A same
    have keeps : current child.A b'=current f.A b := by
      rw [exactA,show b'=nextCoords b w.W i.val f.d from funext (fun j=>by simp [b',values])]
      exact preserve _ _ _ _ _ _ hg (newRay_eq f w)
    let out := descend child b' hnn
    let lifts := squareValues fun j=>liftCoords (out.rayCoords j) w.W i.val f.d
    let coords := squareRead lifts
    refine ⟨out.frame,out.finish,out.b,out.nonnegative,out.preserves.trans keeps,coords,?_,?_,
      out.pivots+1,.step lt small out.trace,move.work+i.work+1+3*p+3*p*p+out.work,?_⟩
    · intro j k
      simpa only [coords,lifts,squareRead_values] using lift_nonneg _ w.W i.val f.d (out.rays_nn j) k
    · intro j k
      simp only [coords,lifts,squareRead_values,lift_rep,←exactA,out.rays]
    · rw [move.charged]
      exact .next f w i.val hg i.work i.bound (same ▸ out.bills)
termination_by f.d

theorem Output.rounds (f : Frame p) (x : Coords p) (out : Output f x) :
    out.pivots ≤ 4*p*Nat.clog 2 f.d := by
  by_cases hp : 0<p
  · exact out.trace.rounds hp
  · have zero : 4*p=0 := by omega
    have bound := out.trace.order.2
    simpa [zero] using bound

/-- At unimodularity the target coordinates are the integer inverse
times the lattice target, even if the target itself has enormous entries. -/
theorem Output.integral {f : Frame p} {x : Coords p} (out : Output f x)
    (v : Fin p → ℤ) (lattice : ∀k,x k=(v k:ℚ)) (i : Fin p) :
    ∃ n : Nat,out.b i=(n:ℚ) := by
  let Z := out.frame.Z
  let A := out.frame.A
  have inv : Z*A=1 := by simpa [Z,A,out.finish] using out.frame.left
  let z : ℤ := ∑ k,Z i k*v k
  have value : (z:ℚ)=out.b i := by
    have coord (k) : (v k:ℚ)=current A out.b k := (lattice k).symm.trans (congrFun out.preserves k).symm
    simp only [z,Int.cast_sum,Int.cast_mul,coord,current,Finset.mul_sum]
    rw [Finset.sum_comm]
    have col (j : Fin p) : (∑ k,(Z i k:ℚ)*((A k j:ℚ)*out.b j)) =
        (if i=j then out.b j else 0) := by
      simp_rw [←mul_assoc,←Finset.sum_mul]
      have h : (∑ k,(Z i k:ℚ)*(A k j:ℚ))=if i=j then 1 else 0 := by
        have e := congrFun (congrFun inv i) j
        simp only [Matrix.mul_apply,Matrix.one_apply] at e
        split <;> rename_i test <;> first | (rw [if_pos test] at e;exact_mod_cast e) | (rw [if_neg test] at e;exact_mod_cast e)
      rw [h];split <;> simp
    simp only [col,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  have nz : 0≤z := by exact_mod_cast (show 0≤(z:ℚ) from value.symm ▸ out.nonnegative i)
  exact ⟨z.toNat,by rw [←value,←Int.cast_natCast,Int.toNat_of_nonneg nz]⟩

end Multiflow.Algorithm.ArithmeticCone
