import Multiflow.Algorithm.Certificates.DoubleCliqueShortPool
import Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueFrameFastDirection
import Multiflow.Optimization.SupportReduction.AlgorithmArithmeticCone

/-! A measured cone pivot driven by the current pool of short numerators.
The next basis is stored densely, while its scaled inverse and its full
residue matrix are available as unevaluated accessors. Later pivots read
only the pool. -/
namespace Multiflow.Algorithm.ArithmeticCone.ShortCone
open Matrix ShortResidues ShortLattice ArithmeticDivision ShortPool
variable {m : ℕ}

structure Weights {f : Frame m} (e : Entry f) where
  t : ℕ
  W : Fin m → ℕ
  live : ∃j,0<W j
  shrink : ∀j,4*m*W j+f.d≤4*m*f.d
  reduces : ∀j,(W j:ℤ)=(t:ℤ)*e.digits j%(f.d:ℤ)
  ops : ℕ
  paid : ∀K,f.d<2^K → ops≤20200*(m+1)*(K+1)*(1+Nat.clog 2 (3*FastMultiplier.precision m K))^2+2*m

def weights {f : Frame m} (e : Entry f) (live : ∃j,0<e.digits j) : Weights e := by
  let x := fun j => (e.digits j).toNat
  let as := List.ofFn x
  have small (j) : x j<f.d := by have h := e.short j; dsimp [x];omega
  have hsmall : ∀v∈as,v<f.d := by
    simpa only [as,List.mem_ofFn,Set.mem_range,forall_exists_index,forall_apply_eq_imp_iff] using small
  have nonzero : ∃v∈as,v≠0 := by
    obtain ⟨j,h⟩ := live
    exact ⟨x j,List.mem_ofFn.mpr ⟨j,rfl⟩,by dsimp [x];omega⟩
  let out := FastMultiplier.rawDirection f.positive as hsmall nonzero
  have good := FastMultiplier.rawDirection_exact f.positive as hsmall nonzero
  have outW : out.weights=as.map (fun a=>a*out.multiplier%f.d) := good.2.2.2.1
  have len : out.weights.length=m := by simp [outW,as]
  let table := out.weights.toArray
  let W := fun i : Fin m => table[i.val]'(by dsimp [table];simpa only [List.size_toArray,len] using i.isLt)
  have read (i : Fin m) : W i=out.weights[i.val]'(len.symm ▸ i.isLt) := by simp [W,table]
  have vals (i) : W i=x i*out.multiplier%f.d := by simp [read,outW,as]
  refine ⟨out.multiplier,W,?_,?_,?_,out.work+2*m,?_⟩
  · obtain ⟨v,hv,p⟩ := good.2.2.2.2.1
    change v∈out.weights at hv
    obtain ⟨i,hi,iv⟩ := List.mem_iff_getElem.mp hv
    refine ⟨⟨i,len ▸ hi⟩,?_⟩;rw [read];exact iv.symm ▸ p
  · intro i;rw [read]
    simpa only [as,List.length_ofFn] using good.2.2.2.2.2 _ (List.getElem_mem ..)
  · intro i
    rw [vals,Int.natCast_mod,Int.natCast_mul,Int.toNat_of_nonneg (e.short i).1,mul_comm]
  · intro K hk
    apply Nat.add_le_add_right _ _
    simpa only [as,List.length_ofFn] using FastMultiplier.rawDirection_work f.positive hk as hsmall nonzero

private theorem ray_multiple {f : Frame m} {e : Entry f} (w : Weights e) :
    ∃v : IV m, f.A *ᵥ (fun j => (w.W j:ℤ))=(f.d:ℤ) • v := by
  let q : IV m := fun j => -( (w.t:ℤ)*e.digits j/(f.d:ℤ))
  have digits : (fun j => (w.W j:ℤ))=(w.t:ℤ) • e.digits+(f.d:ℤ) • q := by
    funext j;rw [w.reduces,Int.emod_def];simp [q,sub_eq_add_neg]
  refine ⟨(w.t:ℤ) • e.lift+f.A *ᵥ q,?_⟩
  rw [digits,mulVec_add,mulVec_smul,mulVec_smul,e.rep,smul_comm (w.t:ℤ) (f.d:ℤ),smul_add]

/-- These exact field quotients are integral because the short vector is a
valid lattice representative. -/
@[noinline] def rayValues {f : Frame m} {e : Entry f} (w : Weights e) : Vector ℤ m :=
  Vector.ofFn fun row =>
    exactQuot (∑ j,f.A row j*(w.W j:ℤ)) f.d (by
      obtain ⟨v,h⟩ := ray_multiple w
      exact ⟨v row,congrFun h row⟩)

def makeRay {f : Frame m} {e : Entry f} (w : Weights e) : IV m := fun j => (rayValues w)[j]

theorem makeRay_spec {f : Frame m} {e : Entry f} (w : Weights e) :
    f.A *ᵥ (fun j => (w.W j:ℤ))=(f.d:ℤ) • makeRay w := by
  obtain ⟨v,h⟩ := ray_multiple w
  funext j
  have one := congrFun h j
  change ∑k,f.A j k*(w.W k:ℤ)=(f.d:ℤ)*v j at one
  change _ = (f.d:ℤ)*makeRay w j
  simp only [makeRay,rayValues,Fin.getElem_fin,Vector.getElem_ofFn,exactQuot,one,
    Int.mul_ediv_cancel_left _ (by exact_mod_cast f.positive.ne' : (f.d:ℤ)≠0)]
  exact one

/-- Keeping the last two indices as explicit arguments permits a partially
applied accessor without building the adjugate. The descent does not call it. -/
@[noinline] private def inverseAt (A : Mat m) (s : ℤ) (r k : Fin m) := s*A.adjugate r k
@[noinline] private def residueAt (A : Mat m) (s : ℤ) (d : ℕ) (r k : Fin m) := inverseAt A s r k%(d:ℤ)

def child {f : Frame m} {e : Entry f} (w : Weights e) (a : IV m)
    (dir : f.A *ᵥ (fun j => (w.W j:ℤ))=(f.d:ℤ) • a) (i : Fin m) (live : 0<w.W i) : Frame m := by
  let vals := squareValues (f.A.updateCol i a)
  let A : Mat m := squareRead vals
  have basis : A=f.A.updateCol i a := squareRead_values _
  have det := pivot_determinant f.A w.W i f.d a (fun j => (congrFun dir j).symm)
  have dt : f.s*A.det=(w.W i:ℤ) := by
    apply mul_left_cancel₀ (by exact_mod_cast f.positive.ne' : (f.d:ℤ)≠0)
    rw [basis,mul_left_comm,det,mul_left_comm f.s, f.determinant,mul_comm]
  let Z : Mat m := inverseAt A f.s
  have zi : Z=f.s • A.adjugate := rfl
  exact ⟨A,Z,residueAt A f.s (w.W i),w.W i,live,f.s,f.unit,dt,
    by rw [zi,Matrix.smul_mul,A.adjugate_mul,smul_smul,dt],
    by rw [zi,Matrix.mul_smul,A.mul_adjugate,smul_smul,dt],fun _ _ => rfl⟩

theorem child_basis {f : Frame m} {e : Entry f} (w : Weights e) (a : IV m)
    (dir : f.A *ᵥ (fun j => (w.W j:ℤ))=(f.d:ℤ) • a) (i : Fin m) (live : 0<w.W i) :
    (child w a dir i live).A=f.A.updateCol i a := squareRead_values _

theorem index_lt {f : Frame m} {e : Entry f} (w : Weights e) (i : Fin m) : w.W i<f.d := by
  have cut := w.shrink i
  have pos := f.positive
  by_contra! ge
  have le := Nat.mul_le_mul_left (4*m) ge
  omega

/-- Arithmetic overhead per pivot in addition to the determinant loss. -/
def fixedCost (m K : ℕ) :=
  20200*(m+1)*(K+1)*(1+Nat.clog 2 (3*FastMultiplier.precision m K))^2+2*m+
  (m+1)*(m+K+1)+3*m+2*(64*(m+1)*(K+1)+m)+22*m+(2+6*(K+K))+4+(m+K)*m*25+
  12*(m+1)^2

def dropCost (m K : ℕ) := 6*m+6*(m+K)*m

structure Step (f : Frame m) (b : Coords m) where
  W : Fin m → ℕ
  bounded : ∀j,W j≤f.d
  i : Fin m
  live : 0<W i
  minimal : ∀j,0<W j → b i/(W i:ℚ)≤b j/(W j:ℚ)
  a : IV m
  dir : f.A *ᵥ (fun j => (W j:ℤ))=(f.d:ℤ) • a
  frame : Frame m
  basis : frame.A=f.A.updateCol i a
  index : frame.d=W i
  smaller : frame.d<f.d
  shrink : 4*m*frame.d+f.d≤4*m*f.d
  pool : Pool frame
  ops : ℕ
  bill : ∀K,f.d<2^K → ops≤fixedCost m K + dropCost m K*dropBits f.d frame.d

/-- Select, update and prune from the actual pool. All remaining coordinate
updates, including the return to initial rays, are reserved in this bill. -/
def step (f : Frame m) (large : 1<f.d) (P : Pool f) (b : Coords m) : Step f b := by
  let ready := P.select large
  let e := ready.first
  let w := weights e ready.live
  let i := scanPivot b w.W w.live
  let tab := rayValues w
  let a : IV m := fun j => tab[j]
  have dir : f.A *ᵥ (fun j => (w.W j:ℤ))=(f.d:ℤ) • a := makeRay_spec w
  let g := child w a dir i.val i.property.1
  have basis : g.A=f.A.updateCol i.val a := child_basis ..
  have idx : g.d=w.W i.val := rfl
  have ray : ∃t : ℤ,∃q : IV m,a=t • e.lift+f.A *ᵥ q := by
    obtain ⟨q,h⟩ := multiple_ray f.A f.d f.positive a e.lift e.digits (fun j => (w.W j:ℤ))
      (w.t:ℤ) e.rep dir w.reduces
    exact ⟨_,q,h⟩
  let out := advance ready.pool e ready.rest ready.ready a w.W i.val i.property.1 dir ray basis idx
  refine ⟨w.W,fun j => (index_lt w j).le,i.val,i.property.1,i.property.2,a,dir,g,basis,idx,index_lt w i.val,w.shrink i.val,out.1,
    ready.ops+w.ops+i.work+out.2+12*(m+1)^2,?_⟩
  intro K bits
  have small (j) := (index_lt w j).le
  have pool := advance_work ready.pool e ready.rest ready.ready a w.W i.val i.property.1 dir ray basis idx small K bits
  have pick := P.select_work large
  have find := w.paid K bits
  have scan := i.bound
  have log : Nat.log 2 f.d≤K := by
    by_cases z : K=0
    · subst K; simp at bits; omega
    · exact (Nat.log_lt_of_lt_pow f.positive.ne' bits).le
  let d := dropBits f.d (w.W i.val)
  change out.2≤2*(64*(m+1)*(K+1)+m)+m*(22+6*d)+(2+6*(K+K))+4+(m+Nat.log 2 f.d)*m*(25+6*d) at pool
  have p1 := pick.trans (Nat.mul_le_mul_left (m+1) (Nat.add_le_add_right (Nat.add_le_add_left log m) 1))
  have p2 := Nat.mul_le_mul_right (25+6*d) (Nat.mul_le_mul_right m (Nat.add_le_add_left log m))
  apply (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add p1 find) scan) pool) _).trans
  change _≤fixedCost m K+dropCost m K*d
  unfold fixedCost dropCost
  nlinarith only [p2]

end Multiflow.Algorithm.ArithmeticCone.ShortCone
