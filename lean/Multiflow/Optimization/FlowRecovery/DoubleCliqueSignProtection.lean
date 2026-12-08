import Multiflow.Optimization.Pricing.DoubleCliqueHoffmanRepair

/-! Recovery of nonnegative affine coordinates by protecting one strictly
positive coordinate per repair. The rebasing map transfers the active
coefficients into a column basis while retaining the protected coordinates. -/
namespace Multiflow.DoubleClique.SignProtection
open AlgorithmArithmeticCG (BoundedWork)
open Matrix Finset
variable {d m : ℕ}
abbrev Vec (d : ℕ) := Fin d → ℚ

private structure Maximum (f : Vec d) (xs : List (Fin d)) where
  value : ℚ
  index : Option (Fin d)
  comparisons : ℕ
  nonnegative : 0 ≤ value
  bound : ∀ i ∈ xs, f i ≤ value
  attained : match index with
    | none => value=0
    | some j => j∈xs ∧ f j=value
  count : comparisons=xs.length

private def maximum (f : Vec d) : (xs : List (Fin d)) → Maximum f xs
  | [] => ⟨0,none,0,le_rfl,by simp,rfl,rfl⟩
  | i::xs =>
    let rest := maximum f xs
    let y := f i
    if hit : rest.value < y then
      ⟨y,some i,rest.comparisons+1,rest.nonnegative.trans hit.le,
        fun j hj => by rcases List.mem_cons.mp hj with rfl|later
                       · exact le_rfl
                       · exact (rest.bound j later).trans hit.le,
        ⟨List.mem_cons_self,rfl⟩,congrArg (·+1) rest.count⟩
    else
      ⟨rest.value,rest.index,rest.comparisons+1,rest.nonnegative,
        fun j hj => by rcases List.mem_cons.mp hj with rfl|later
                       · exact le_of_not_gt hit
                       · exact rest.bound j later,
        by have h := rest.attained
           cases c : rest.index with
           | none => simpa only [c] using h
           | some j =>
             rw [c] at h
             exact ⟨List.mem_cons_of_mem _ h.1,h.2⟩,
        congrArg (·+1) rest.count⟩

private def activeList (I : Finset (Fin d)) := (List.finRange d).filter (fun i => decide (i∈I))
private theorem active_mem (I : Finset (Fin d)) (j : Fin d) : j∈activeList I ↔ j∈I := by
  simp [activeList]

def peak (I : Finset (Fin d)) (f : Vec d) : ℚ := (maximum f (activeList I)).value

/-- Each maximum scan performs exactly one rational comparison for every
active coordinate. The same pass stores an attaining index. -/
def peakComparisons (I : Finset (Fin d)) (f : Vec d) := (maximum f (activeList I)).comparisons

theorem peakComparisons_le (I : Finset (Fin d)) (f : Vec d) : peakComparisons I f ≤ d :=
  (maximum f (activeList I)).count.le.trans
    ((List.length_filter_le _ _).trans (List.length_finRange (n:=d)).le)

theorem peak_nn (I : Finset (Fin d)) (f : Vec d) : 0 ≤ peak I f :=
  (maximum f (activeList I)).nonnegative

theorem le_peak {I : Finset (Fin d)} (f : Vec d) {j : Fin d} (mem : j ∈ I) : f j ≤ peak I f :=
  (maximum f (activeList I)).bound j ((active_mem ..).mpr mem)

theorem peak_le {I : Finset (Fin d)} {f : Vec d} {t : ℚ} (t0 : 0≤t) (each : ∀ j∈I, f j ≤ t) :
    peak I f ≤ t := by
  let z := maximum f (activeList I)
  change z.value ≤ t
  have hit := z.attained
  cases q : z.index with
  | none => rw [q] at hit; exact hit.le.trans t0
  | some j =>
    rw [q] at hit
    exact hit.2.symm.le.trans (each j ((active_mem ..).mp hit.1))

private def selectPeak (I : Finset (Fin d)) (f : Vec d) (pos : 0 < peak I f) :
    {j : Fin d // j ∈ I ∧ f j = peak I f} :=
  let z := maximum f (activeList I)
  have hit := z.attained
  match q : z.index with
  | none => False.elim (pos.ne' (by rw [q] at hit; exact hit))
  | some j => ⟨j,by rw [q] at hit; exact ⟨(active_mem ..).mp hit.1,hit.2⟩⟩

theorem peak_at {I : Finset (Fin d)} {f : Vec d} (pos : 0 < peak I f) :
    ∃ j ∈ I, f j = peak I f := ⟨(selectPeak I f pos).val,(selectPeak I f pos).property⟩

def error (I : Finset (Fin d)) (x : Vec d) := peak I fun i => -x i
def magnitude (I : Finset (Fin d)) (x : Vec d) := peak I fun i => |x i|
def Protected (I : Finset (Fin d)) (x : Vec d) (L : ℚ) :=
  ∀ i ∉ I, 2*L*error I x ≤ x i

/-- U reads the coordinates in a column basis extending a basis of the
protected span. CU acts as the identity on all columns. In active rows the
readout vanishes on protected columns. H bounds the individual entries. -/
structure Reader (C : Matrix (Fin m) (Fin d) ℚ) (I : Finset (Fin d)) (H : ℚ) where
  apply : Vec m → Vector ℚ d
  certificate : ∃ U : Matrix (Fin d) (Fin m) ℚ, (∀ y, (fun i : Fin d => (apply y)[i]) = U.mulVec y) ∧
    C*(U*C)=C ∧ (∀ i∈I, ∀ j∉I, (U*C) i j=0) ∧ ∀ i j, |(U*C) i j|≤H

private noncomputable def Reader.U {C : Matrix (Fin m) (Fin d) ℚ} {I H} (R : Reader C I H) :=
  R.certificate.choose

private theorem Reader.reconstruct {C : Matrix (Fin m) (Fin d) ℚ} {I H} (R : Reader C I H) :
    C*(R.U*C)=C := R.certificate.choose_spec.2.1

private theorem Reader.vanish {C : Matrix (Fin m) (Fin d) ℚ} {I H} (R : Reader C I H) :
    ∀ i∈I, ∀ j∉I, (R.U*C) i j=0 := R.certificate.choose_spec.2.2.1

private theorem Reader.height {C : Matrix (Fin m) (Fin d) ℚ} {I H} (R : Reader C I H) :
    ∀ i j, |(R.U*C) i j|≤H := R.certificate.choose_spec.2.2.2

def masked (I : Finset (Fin d)) (x : Vec d) (i : Fin d) := if i ∈ I then x i else 0

/-- Materialize the right-hand side, evaluate the basis readout once, and
store the new coordinates before they enter the repair inequalities. -/
def rebaseTable {C : Matrix (Fin m) (Fin d) ℚ} {I H} (R : Reader C I H) (x : Vec d) : Vector ℚ d :=
  let image := Vector.ofFn (C.mulVec (masked I x))
  let result := R.apply (fun e => image[e])
  Vector.ofFn (fun i => x i-masked I x i+result[i])

def rebase {C : Matrix (Fin m) (Fin d) ℚ} {I H} (R : Reader C I H) (x : Vec d) : Vec d :=
  fun i => (rebaseTable R x)[i]

private theorem rebase_eq {C : Matrix (Fin m) (Fin d) ℚ} {I H} (R : Reader C I H) (x : Vec d) :
    rebase R x = x-masked I x + (R.U*C).mulVec (masked I x) := by
  funext i
  simp only [rebase,rebaseTable,Fin.getElem_fin,Vector.getElem_ofFn,Pi.add_apply,Pi.sub_apply]
  let y := C.mulVec (masked I x)
  have cell : (R.apply y)[i] = (R.U.mulVec y) i := congrFun (R.certificate.choose_spec.1 y) i
  change _+(R.apply y)[i] = _+_
  exact congrArg (fun t => x i-masked I x i+t) (cell.trans (congrFun (Matrix.mulVec_mulVec ..) i))

private theorem active_read {C : Matrix (Fin m) (Fin d) ℚ} {I H} (R : Reader C I H)
    (z : Vec d) (i : Fin d) (hi : i ∈ I) :
    ((R.U*C).mulVec (masked I z)) i = ((R.U*C).mulVec z) i := by
  change (∑ j, (R.U*C) i j * masked I z j) = ∑ j, (R.U*C) i j * z j
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j ∈ I
  · simp [masked,hj]
  · simp [masked,hj,R.vanish i hi j hj]

private theorem read_bound {C : Matrix (Fin m) (Fin d) ℚ} {I H} (R : Reader C I H)
    (H0 : 0 ≤ H) (z : Vec d) (i : Fin d) :
    |((R.U*C).mulVec (masked I z)) i| ≤ d*H*magnitude I z := by
  change |∑ j, (R.U*C) i j * masked I z j| ≤ _
  have per (j : Fin d) : |(R.U*C) i j * masked I z j| ≤ H*magnitude I z := by
    rw [abs_mul]
    have w : |masked I z j| ≤ magnitude I z := by
      by_cases h : j∈I
      · simpa [masked,h] using le_peak (fun j => |z j|) h
      · simpa [masked,h] using peak_nn I (fun j => |z j|)
    exact mul_le_mul (R.height i j) w (abs_nonneg _) H0
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((sum_le_sum (s:=univ) fun j _ => per j).trans_eq
    (by simp [mul_assoc]))

theorem rebase_affine {C : Matrix (Fin m) (Fin d) ℚ} {I H} (R : Reader C I H) (x : Vec d) :
    C.mulVec (rebase R x) = C.mulVec x := by
  rw [rebase_eq,mulVec_add,mulVec_sub,mulVec_mulVec,R.reconstruct,sub_add_cancel]

/-- Every other point on the original affine fibre bounds the size of the
rebased active coordinates; protected coordinates of that point can be
arbitrarily large. -/
theorem rebase_magnitude {C : Matrix (Fin m) (Fin d) ℚ} {I H} (R : Reader C I H)
    (H0 : 0 ≤ H) (x z : Vec d) (same : C.mulVec x = C.mulVec z) :
    magnitude I (rebase R x) ≤ d*H*magnitude I z := by
  apply peak_le (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) H0) (peak_nn ..))
  intro i hi
  have eq : ((R.U*C).mulVec x) i = ((R.U*C).mulVec z) i := by
    rw [←mulVec_mulVec,←mulVec_mulVec,same]
  have val : rebase R x i = ((R.U*C).mulVec (masked I z)) i := by
    simp only [rebase_eq,Pi.add_apply,Pi.sub_apply,masked,if_pos hi,sub_self,zero_add]
    exact (active_read R x i hi).trans (eq.trans (active_read R z i hi).symm)
  rw [val]
  exact read_bound R H0 z i

theorem rebase_motion {C : Matrix (Fin m) (Fin d) ℚ} {I H} (R : Reader C I H)
    (H0 : 0 ≤ H) (x : Vec d) (i : Fin d) :
    |rebase R x i - x i| ≤ (1+d*H)*magnitude I x := by
  have shift : |masked I x i| ≤ magnitude I x := by
    by_cases h : i∈I
    · simpa [masked,h] using le_peak (fun i => |x i|) h
    · simpa [masked,h] using peak_nn I (fun i => |x i|)
  have val : rebase R x i-x i = ((R.U*C).mulVec (masked I x)) i - masked I x i := by
    simp only [rebase_eq,Pi.add_apply,Pi.sub_apply]; ring
  rw [val]
  exact (abs_sub ..).trans ((add_le_add (read_bound R H0 x i) shift).trans_eq (by ring))

private theorem err_le_mag (I : Finset (Fin d)) (x : Vec d) : error I x ≤ magnitude I x :=
  peak_le (peak_nn ..) fun i hi => (neg_le_abs (x i)).trans (le_peak _ hi)

private theorem err_mono {I J : Finset (Fin d)} (sub : J ⊆ I) (x : Vec d) :
    error J x ≤ error I x := peak_le (peak_nn ..) fun _ hj => le_peak _ (sub hj)

private theorem feasible_of_zero {I : Finset (Fin d)} {x : Vec d} {L : ℚ}
    (invar : Protected I x L) (zero : error I x = 0) : ∀ i, 0 ≤ x i := by
  intro i
  by_cases h : i∈I
  · have := le_peak (fun i => -x i) h
    change -x i ≤ error I x at this
    linarith
  · simpa [zero] using invar i h

structure Repair (C : Matrix (Fin m) (Fin d) ℚ) (I : Finset (Fin d)) (a : Vec d) (K L : ℚ) where
  point : Vec d
  affine : C.mulVec point = C.mulVec a
  motion : ∀ i, |point i-a i| ≤ 2*K*error I a
  defect : 8*L*K*error I point ≤ error I a

/-- Normalize the error estimate produced by a snapped mesh correction. -/
theorem mesh_defect (K L Q e h : ℚ) (k1 : 1≤K) (l0 : 0≤L) (e0 : 0≤e) (q0 : 0<Q)
    (fine : 8*L*K*(K*(K+2)) ≤ Q) (hbound : h ≤ K*(K+2)*(1/Q)*e) :
    8*L*K*h ≤ e := by
  have scaled :=  mul_le_mul_of_nonneg_left hbound (by positivity : 0≤8*L*K)
  calc
    _ ≤ _ := scaled
    _ = (8*L*K*(K*(K+2)))/Q*e := by ring
    _ ≤ 1*e := mul_le_mul_of_nonneg_right ((div_le_one q0).mpr fine) e0
    _ = _ := one_mul _

def margin (d : ℕ) (K : ℚ) := 32*((d:ℚ)+1)*K^3
def mesh (d : ℕ) (K : ℚ) := 64*((d:ℚ)+1)^2*K^3*(margin d K+1)

theorem mesh_fine (d : ℕ) {K : ℚ} (k1 : 1≤K) : 8*margin d K*K*(K*(K+2)) ≤ mesh d K := by
  have pos : 0 ≤ margin d K := by dsimp [margin]; positivity
  have dk : 1 ≤ ((d:ℚ)+1)^2 := by nlinarith [Nat.cast_nonneg (α:=ℚ) d, sq_nonneg (d:ℚ)]
  have sk : K+2 ≤ 3*K := by linarith
  have lhs := mul_le_mul_of_nonneg_left sk (by positivity : 0≤8*margin d K*K^2)
  have rhs := mul_le_mul_of_nonneg_right dk (by positivity : 0≤64*K^3*(margin d K+1))
  dsimp only [mesh]; nlinarith only [lhs,rhs,mul_nonneg pos (show 0≤K^3 by positivity),
    show 0≤K^3 by positivity]


private theorem next_coordinate {I : Finset (Fin d)} {z : Vec d} {K L e : ℚ}
    (k : 1≤K) (l : 1≤L) (positive : 0<e) (large : e ≤ K*magnitude I z)
    (defect : 8*L*K*error I z ≤ e) :
    let j := selectPeak I (fun i => |z i|) (by
      change 0 < magnitude I z
      by_contra! bad
      have := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0≤K) bad
      linarith)
    0 < z j.val ∧ 2*L*error I z ≤ z j.val := by
  let h := error I z
  have h0 : 0≤h := peak_nn .. 
  have kk : 0<K := by linarith
  let mag := magnitude I z
  have mz : 0<mag := by by_contra! bad; have := mul_nonpos_of_nonneg_of_nonpos kk.le bad; linarith
  let q := selectPeak I (fun i => |z i|) mz
  change 0<z q.val ∧ 2*L*h ≤ z q.val
  have eq : |z q.val| = mag := q.property.2
  have lower := le_peak (fun i => -z i) q.property.1
  change -z q.val ≤ h at lower
  have d : 8*L*h ≤ mag := by
    apply (le_of_mul_le_mul_left (a:=K) _ kk)
    exact (show K*(8*L*h) = 8*L*K*h by ring).le.trans (defect.trans large)
  have mult := mul_le_mul_of_nonneg_right l h0
  have zpos : 0<z q.val := by
    by_contra! bad
    rw [abs_of_nonpos bad] at eq
    nlinarith only [eq,lower,d,mult,mz]
  rw [abs_of_pos zpos] at eq
  exact ⟨zpos,by nlinarith only [eq,d,mul_nonneg (by linarith : 0≤L) h0]⟩

private theorem l_bound (d : ℕ) {K : ℚ} (kp : 1≤K) :
    32*K^3 ≤ margin d K := by
  unfold margin
  nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℚ) d) (show 0≤K^3 by positivity)]

private inductive Progress (C : Matrix (Fin m) (Fin d) ℚ) (I : Finset (Fin d)) (x : Vec d) (L : ℚ) where
  | done (z : Vec d) (same : C.mulVec z = C.mulVec x) (nn : ∀ i, 0≤z i)
  | more (z : Vec d) (j : Fin d) (mem : j∈I) (same : C.mulVec z = C.mulVec x)
      (half : 2*error (I.erase j) z ≤ error I x) (invar : Protected (I.erase j) z L)

/-- The wide branch needs no change of basis. The narrow branch only uses
a reader if the active coordinates are all small. -/
@[inline] private def advanceWork (C : Matrix (Fin m) (Fin d) ℚ) (I : Finset (Fin d)) (x : Vec d)
    (K H : ℚ) (h0 : 0≤H) (k : 1+(d:ℚ)*H ≤ K) (reader : Unit → Reader C I H)
    (RC PC : ℕ) (prep : Unit → BoundedWork (Vector ℚ d) RC)
    (prepared : (prep ()).value = rebaseTable (reader ()) x)
    (repair : (a : Vec d) → C.mulVec a = C.mulVec x → 0<error I a →
      BoundedWork (Repair C I a K (margin d K)) PC)
    (positive : 0<error I x) (protect : Protected I x (margin d K)) :
    BoundedWork (Progress C I x (margin d K)) (RC+PC+12*(d+1)) := by
  let E := error I x
  let L := margin d K
  have k1 : 1≤K := by have := mul_nonneg (Nat.cast_nonneg (α:=ℚ) d) h0; linarith
  have k0 : 0 < K := by linarith
  have dK : (d:ℚ)*H ≤ K := by linarith
  have k2 : K ≤ K^2 := by nlinarith only [mul_le_mul_of_nonneg_right k1 k0.le]
  have k3 : K^2 ≤ K^3 := by nlinarith only [mul_le_mul_of_nonneg_right k1 (sq_nonneg K)]
  have lp := l_bound d k1
  change 32*K^3 ≤ L at lp
  have L1 : 1≤L := by linarith
  let wide := 4*K*E < magnitude I x
  let pre : BoundedWork (Vector ℚ d) RC := if wide then ⟨Vector.ofFn x,0,Nat.zero_le _⟩ else prep ()
  let data := pre.value
  have active : I.card ≤ d := by simpa using Finset.card_le_univ I
  let scan := 8*(I.card+1)
  let a (i : Fin d) := data[i]
  have anchor : a = if wide then x else rebase (reader ()) x := by
    by_cases h : wide
    · funext i; simp only [a,data,pre,if_pos h,Fin.getElem_fin,Vector.getElem_ofFn]
    · rw [if_neg h]; funext i; simp only [a,data,pre,if_neg h,prepared]; rfl
  have affine : C.mulVec a = C.mulVec x := by rw [anchor]; split <;> first | rfl | exact rebase_affine .. 
  have small (no : ¬wide) : magnitude I x ≤ 4*K*E := le_of_not_gt no
  have first (i) : |a i-x i| ≤ 4*K^2*E := by
    rw [anchor]; split
    · simp only [sub_self,abs_zero]; exact mul_nonneg (by positivity) positive.le
    · rename_i no
      exact (rebase_motion _ h0 _ i).trans ((mul_le_mul k (small no) (peak_nn ..) k0.le).trans_eq (by ring))
  let e := error I a
  have eb : e ≤ 4*K^2*E := by
    dsimp only [e]; rw [anchor]; split
    · have four : (1:ℚ) ≤ 4*K^2 := by linarith
      simpa using mul_le_mul_of_nonneg_right four positive.le
    · rename_i no
      exact (err_le_mag ..).trans ((rebase_magnitude (reader ()) h0 x x rfl).trans
        ((mul_le_mul dK (small no) (peak_nn ..) k0.le).trans_eq (by ring)))
  have coefficients : 4*K^2+2*K*(4*K^2) ≤ L := by nlinarith only [k3,lp]
  have finish (z : Vec d) (move : ∀ i, |z i-x i| ≤ L*E)
      (halved : 2*error I z ≤ E) : Protected I z L := by
    intro j hj
    have f := protect j hj
    have m := (abs_le.mp (move j)).1
    have h := mul_le_mul_of_nonneg_left halved (by linarith : 0≤L)
    change 2*L*E ≤ x j at f
    change 2*L*error I z ≤ z j
    linarith
  if flat : e=0 then
    have move (i) : |a i-x i| ≤ L*E :=
      (first i).trans (mul_le_mul_of_nonneg_right (by linarith : 4*K^2≤L) positive.le)
    have half : 2*error I a ≤ E := by change 2*e≤E; rw [flat]; simpa using positive.le
    exact ⟨.done a affine (feasible_of_zero (finish a move half) flat),pre.ops+scan,by
      have h := pre.ops_le
      dsimp only [scan]
      omega⟩
  else
    have ep : 0<e := lt_of_le_of_ne (peak_nn ..) (Ne.symm flat)
    let called := repair a affine ep
    let r := called.value
    let z := r.point
    let h := error I z
    have h0' : 0≤h := peak_nn ..
    have m (i) : |z i-x i| ≤ L*E := by
      calc
        _ ≤ |z i-a i|+|a i-x i| := abs_sub_le .. 
        _ ≤ 2*K*e+4*K^2*E := add_le_add (r.motion i) (first i)
        _ ≤ 2*K*(4*K^2*E)+4*K^2*E := add_le_add_right (mul_le_mul_of_nonneg_left eb (by positivity)) _
        _ = (4*K^2+2*K*(4*K^2))*E := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right coefficients positive.le
    have hsmall : 2*h ≤ E := by
      apply le_of_mul_le_mul_left (a:=4*K^2) _ (by positivity)
      have hl : 8*K^2 ≤ 8*L*K := by
        have t := mul_le_mul_of_nonneg_right (show K ≤ L by linarith) k0.le
        nlinarith only [t]
      have s := (mul_le_mul_of_nonneg_right hl h0').trans (r.defect.trans eb)
      nlinarith only [s]
    have large : e ≤ K*magnitude I z := by
      by_cases yes : wide
      · have apos : 0 < magnitude I x := (mul_pos (by positivity : 0<4*K) positive).trans yes
        let j := selectPeak I (fun i => |x i|) apos
        have top : |x j.val| = magnitude I x := j.property.2
        have lower := le_peak (fun i => -x i) j.property.1
        change -x j.val ≤ E at lower
        have pos : 0 < x j.val := by
          apply lt_of_not_ge
          intro no
          rw [abs_of_nonpos no] at top
          have t := mul_le_mul_of_nonneg_right k1 positive.le
          change 4*K*E < magnitude I x at yes
          nlinarith only [t,top,lower,yes,positive]
        rw [abs_of_pos pos] at top
        have old : a=x := anchor.trans (if_pos yes)
        have eq : e=E := congrArg (error I) old
        have shift := (abs_le.mp (r.motion j.val)).1
        change -(2*K*e) ≤ z j.val-a j.val at shift
        rw [old,eq] at shift
        have grow := mul_le_mul_of_nonneg_right k1 positive.le
        have ez : E ≤ z j.val := by change 4*K*E < magnitude I x at yes; nlinarith only [shift,yes,top,grow,positive]
        rw [eq]
        exact (ez.trans ((le_abs_self _).trans (le_peak (fun i => |z i|) j.property.1))).trans
          (by simpa using mul_le_mul_of_nonneg_right k1 (peak_nn I fun i => |z i|))
      · have old : a = rebase (reader ()) x := anchor.trans (if_neg yes)
        have same := (r.affine.trans affine).symm
        rw [show e = error I (rebase (reader ()) x) from congrArg (error I) old]
        exact (err_le_mag ..).trans ((rebase_magnitude _ h0 x z same).trans
          (mul_le_mul_of_nonneg_right dK (peak_nn ..)))
    have mz : 0<magnitude I z := by
      apply lt_of_not_ge
      intro bad
      have := mul_nonpos_of_nonneg_of_nonpos k0.le bad
      linarith
    let q := selectPeak I (fun i => |z i|) mz
    have fresh : 2*L*h ≤ z q.val := (next_coordinate k1 L1 ep large r.defect).2
    have hold := finish z m hsmall
    have mono := err_mono (erase_subset q.val I) z
    refine ⟨?_,pre.ops+called.ops+scan+4*(I.card+1),by
      have h := pre.ops_le
      have k := called.ops_le
      dsimp only [scan]
      omega⟩
    apply Progress.more z q.val q.property.1 (r.affine.trans affine) (by linarith)
    intro i hi
    have old : 2*L*h ≤ z i := by
      by_cases eq : i=q.val
      · simpa [eq] using fresh
      · exact hold i (fun mem => hi (mem_erase.mpr ⟨eq,mem⟩))
    exact (mul_le_mul_of_nonneg_left mono (by positivity : 0≤2*L)).trans old


private def advance (C : Matrix (Fin m) (Fin d) ℚ) (I : Finset (Fin d)) (x : Vec d)
    (K H : ℚ) (h0 : 0≤H) (k : 1+(d:ℚ)*H ≤ K) (reader : Unit → Reader C I H)
    (repair : (a : Vec d) → C.mulVec a = C.mulVec x → 0<error I a → Repair C I a K (margin d K))
    (positive : 0<error I x) (protect : Protected I x (margin d K)) : Progress C I x (margin d K) :=
  (advanceWork C I x K H h0 k reader 0 0 (fun _ => ⟨rebaseTable (reader ()) x,0,le_rfl⟩) rfl
    (fun a h e => ⟨repair a h e,0,le_rfl⟩) positive protect).value

/-- The returned round count also bounds the number of normalized repair
queries; a round finishing at a nonnegative rebased anchor needs no query. -/
structure Answer (C : Matrix (Fin m) (Fin d) ℚ) (b : Vec m) (limit : ℕ) where
  point : Vec d
  affine : C.mulVec point = b
  nonnegative : ∀ i, 0≤point i
  rounds : ℕ
  rounds_le : rounds ≤ limit

private def drive (C : Matrix (Fin m) (Fin d) ℚ) (b : Vec m) (K H : ℚ)
    (height : 0≤H) (scale : 1+(d:ℚ)*H ≤ K)
    (reader : ∀ I, Reader C I H)
    (repair : ∀ I a, C.mulVec a=b → 0<error I a → Repair C I a K (margin d K))
    : (fuel : ℕ) → (I : Finset (Fin d)) → I.card≤fuel →
      (x : Vec d) → C.mulVec x=b → Protected I x (margin d K) → Answer C b fuel
  | fuel,I,room,x,eq,hold =>
    if zero : error I x = 0 then ⟨x,eq,feasible_of_zero hold zero,0,Nat.zero_le _⟩
    else
      have positive : 0<error I x := lt_of_le_of_ne (peak_nn ..) (Ne.symm zero)
      let round := advance C I x K H height scale (fun _ => reader I)
        (fun a ha h => repair I a (ha.trans eq) h) positive hold
      match round with
      | .done z aff nn =>
        have nonempty : I.Nonempty := by
          obtain ⟨i,hi,_⟩ := peak_at positive
          exact ⟨i,hi⟩
        ⟨z,aff.trans eq,nn,1,(card_pos.mpr nonempty).trans_le room⟩
      | .more z j hj aff _ retained =>
        have dec := card_erase_lt_of_mem hj
        match fuel with
        | 0 => False.elim (by omega)
        | fuel+1 =>
          let next := drive C b K H height scale reader repair fuel (I.erase j) (by omega)
            z (aff.trans eq) retained
          ⟨next.point,next.affine,next.nonnegative,next.rounds+1,Nat.succ_le_succ next.rounds_le⟩

/-- Starting from an arbitrary signed affine solution, one pivot readout
and one small-error repair suffice per protected coordinate. -/
def solve (C : Matrix (Fin m) (Fin d) ℚ) (K H : ℚ) (height : 0≤H)
    (scale : 1+(d:ℚ)*H ≤ K) (reader : ∀ I, Reader C I H) (x : Vec d)
    (repair : ∀ I a, C.mulVec a=C.mulVec x → 0<error I a → Repair C I a K (margin d K)) :
    Answer C (C.mulVec x) d :=
  drive C (C.mulVec x) K H height scale reader repair d univ (by simp) x rfl (by
    intro i hi; exact False.elim (hi (mem_univ i)))

end Multiflow.DoubleClique.SignProtection
