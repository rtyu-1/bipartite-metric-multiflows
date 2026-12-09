import Multiflow.Optimization.IntegerArithmetic.DoubleCliqueShortConeStep

/-! Complete descending cone refinement with short quotient representatives.
The returned frame, target coefficients and nonnegative initial-ray
coordinates share the computed run. Work is summed across its actual pivots. -/
namespace Multiflow.Algorithm.ArithmeticCone.ShortCone
open Matrix ShortResidues ShortPool
variable {p : ℕ}

private theorem lift_step (f : Frame p) (b : Coords p) (s : Step f b) (a : Coords p) :
    current f.A (liftCoords a s.W s.i f.d)=current (f.A.updateCol s.i s.a) a := by
  funext k
  let d : ℚ := f.d
  let r : ℚ := s.a k
  let t := a s.i/d
  have hd : (f.d:ℚ)≠0 := by exact_mod_cast f.positive.ne'
  have rate : d*t=a s.i := by dsimp [t,d];field_simp
  have total : d*r=∑ j,(f.A k j:ℚ)*(s.W j:ℚ) := by
    have eq := (congrFun s.dir k).symm
    change (f.d:ℤ)*s.a k=∑ j,f.A k j*(s.W j:ℤ) at eq
    dsimp only [d,r];exact_mod_cast eq
  have old (j : Fin p) : (f.A k j:ℚ)*(liftCoords a s.W s.i f.d j)=
        (if j=s.i then 0 else (f.A k j:ℚ)*a j)+(f.A k j:ℚ)*(s.W j:ℚ)*t := by
    by_cases eq : j=s.i <;> simp [liftCoords,eq,t,d] <;> ring
  have newcol (j : Fin p) : ((f.A.updateCol s.i s.a) k j:ℚ)*a j =
      (if j=s.i then 0 else (f.A k j:ℚ)*a j)+(if j=s.i then r*a s.i else 0) := by
    by_cases eq : j=s.i <;> simp [eq,r,Matrix.updateCol_ne]
  simp only [current,old,newcol,Finset.sum_add_distrib,←Finset.sum_mul,
    Finset.sum_ite_eq',Finset.mem_univ,if_true,←total]
  rw [mul_right_comm d r t,rate,mul_comm]

private theorem lift_bound (f : Frame p) (b : Coords p) (s : Step f b) (a : Coords p)
    (j : Fin p) {B : ℚ} (nn : ∀k,0≤a k) (bound : ∀k,a k≤B) :
    liftCoords a s.W s.i f.d j≤2*B := by
  have pos : 0<(f.d:ℚ) := by exact_mod_cast f.positive
  have wt : (s.W j:ℚ)≤(f.d:ℚ) := by exact_mod_cast s.bounded j
  have term : (s.W j:ℚ)*(a s.i/(f.d:ℚ))≤B := by
    calc
      _ ≤ (f.d:ℚ)*(a s.i/(f.d:ℚ)) := mul_le_mul_of_nonneg_right wt (div_nonneg (nn _) pos.le)
      _ = a s.i := by field_simp
      _ ≤ B := bound s.i
  unfold liftCoords
  split <;> linarith [bound j,nn j]

structure Result (f : Frame p) (target : Coords p) where
  frame : Frame p
  finish : frame.d=1
  b : Coords p
  nonnegative : ∀j,0≤b j
  preserves : current frame.A b=target
  rayCoords : Fin p → Coords p
  rays_nn : ∀i j,0≤rayCoords i j
  rays : ∀i k,current f.A (rayCoords i) k=(frame.A k i:ℚ)
  pivots : Nat
  ray_upper : ∀i j,rayCoords i j ≤ (2:ℚ)^pivots
  trace : Trace (4*p) f.d 1 pivots
  work : Nat
  bills : ∀K,f.d<2^K → work ≤ pivots*fixedCost p K + dropCost p K*Nat.log 2 f.d + 3*(p+1)^2

private def descend (f : Frame p) (b : Coords p) (nn : ∀j,0≤b j) (pool : Pool f) : Result f (current f.A b) := by
  by_cases done : f.d=1
  · let basis := fun i j : Fin p => if i=j then (1:ℚ) else 0
    exact ⟨f,done,b,nn,rfl,basis,fun i j => by dsimp [basis];split <;> norm_num,
      fun i k => by simp [current,basis,mul_ite],0,fun i j => by dsimp [basis];split <;> norm_num,
      by rw [done];exact Trace.nil 1,
      3*(p+1)^2,fun _ _ => by omega⟩
  · have large : 1<f.d := by have := f.positive;omega
    let s := step f large pool b
    let values := Vector.ofFn (nextCoords b s.W s.i f.d)
    let next := fun j : Fin p => values[j]
    have nextEq : next=nextCoords b s.W s.i f.d := by funext j;simp [next,values]
    have nonnegative : ∀j,0≤next j := nextEq ▸ next_nonneg b s.W s.i f.d nn s.live s.minimal
    have keeps : current s.frame.A next=current f.A b := by
      rw [s.basis,nextEq]
      exact preserve f.A b s.W s.i f.d s.a s.live (fun j => (congrFun s.dir j).symm)
    let out := descend s.frame next nonnegative s.pool
    let lifts := squareValues fun j => liftCoords (out.rayCoords j) s.W s.i f.d
    let coords := squareRead lifts
    refine ⟨out.frame,out.finish,out.b,out.nonnegative,out.preserves.trans keeps,coords,?_,?_,out.pivots+1,?_,
      .step s.smaller s.shrink out.trace,s.ops+out.work,?_⟩
    · intro j k
      simpa only [coords,lifts,squareRead_values] using lift_nonneg _ s.W s.i f.d (out.rays_nn j) k
    · intro j k
      simp only [coords,lifts,squareRead_values,lift_step f b s,←s.basis,out.rays]
    · intro j k
      simp only [coords,lifts,squareRead_values,pow_succ]
      exact (lift_bound f b s _ k (out.rays_nn j) (out.ray_upper j)).trans_eq (mul_comm _ _)
    · intro K bits
      have pivot := s.bill K bits
      have rest := out.bills K (s.smaller.trans bits)
      have mono := Nat.log_mono_right (b:=2) s.smaller.le
      have split : dropBits f.d s.frame.d+Nat.log 2 s.frame.d=Nat.log 2 f.d := Nat.sub_add_cancel mono
      apply (Nat.add_le_add pivot rest).trans_eq
      rw [←split,Nat.succ_mul,Nat.mul_add];ring
termination_by f.d
decreasing_by exact s.smaller

/-- The initial full residue matrix is read once to seed unit representatives;
all subsequent selection and reduction uses the maintained short pool. -/
def run (f : Frame p) (b : Coords p) (nn : ∀j,0≤b j) : Result f (current f.A b) :=
  descend f b nn (ShortPool.start f)

theorem Result.rounds (f : Frame p) (x : Coords p) (out : Result f x) :
    out.pivots ≤ 4*p*Nat.clog 2 f.d := by
  by_cases hp : 0<p
  · exact out.trace.rounds hp
  · have zero : 4*p=0 := by omega
    have bound := out.trace.order.2
    simpa [zero] using bound

/-- At unimodularity the target coordinates are the integer inverse
times the lattice target, even if the target itself has enormous entries. -/
theorem Result.integral {f : Frame p} {x : Coords p} (out : Result f x)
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

end Multiflow.Algorithm.ArithmeticCone.ShortCone
