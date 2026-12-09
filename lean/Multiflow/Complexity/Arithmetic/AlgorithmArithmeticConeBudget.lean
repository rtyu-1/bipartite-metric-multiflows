import Multiflow.Complexity.Arithmetic.AlgorithmArithmeticConeMagnitude

/-! Uniform arithmetic budget for the measured cone descent. It charges
the integer direction search, generator products and divisions, inverse
numerators, and the entire updated residue table. -/
namespace Multiflow.Algorithm.ArithmeticCone
open Matrix ArithmeticDivision
variable {p : Nat}

def pivotBudget (p L h A K : Nat) :=
  directionBudget p L+p*(14+6*(L+h+A+1)+2*p)+
    p*(p*(17+6*(L+K+2)))+
    p*((28+12*(K+1))+p*(34+12*(2*L+2)))

private theorem bits {z : ℤ} {k : Nat} (le : |z|≤(2:ℤ)^k) :
    z.natAbs<2^(k+1) := by
  have h : z.natAbs≤2^k := by exact_mod_cast (by simpa [Int.natCast_natAbs] using le :
      (z.natAbs:ℤ) ≤ (2:ℤ)^k)
  exact h.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))

private theorem sum_bound (v : Fin p → Nat) {M : Nat} (h : ∀ j,v j≤M) : (∑ j,v j)≤p*M := by
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] using
    Finset.sum_le_sum (s:=Finset.univ) (fun j _=>h j)

theorem local_bound (f : Frame p) (w : Direction f) (i : Fin p) (hi : 0<w.W i)
    {L h A K : Nat} (hd : f.d<2^L) (np : p≤2^h)
    (ha : Height f.A ((2:ℤ)^A)) (hz : Height f.Z ((2:ℤ)^K)) :
    localWork f w i ≤ pivotBudget p L h A K := by
  have hd' : (f.d:ℤ)≤(2:ℤ)^L := by exact_mod_cast hd.le
  have hp' : (p:ℤ)≤(2:ℤ)^h := by exact_mod_cast np
  have costRay (r : Fin p) : (rayCell f w r).work≤14+6*(L+h+A+1)+2*p := by
    have ray := ray_height f w ha r
    have h : |∑ j,f.A r j*(w.W j:ℤ)|≤(2:ℤ)^(L+h+A) := by
      rw [←newRay_eq,abs_mul,abs_of_nonneg (Int.natCast_nonneg _),pow_add,pow_add,mul_assoc]
      exact mul_le_mul hd' (ray.trans (mul_le_mul_of_nonneg_right hp' (by positivity)))
        (abs_nonneg _) (by positivity)
    exact Nat.add_le_add_right (signed_work_of_lt_pow _ _ _ (bits h)) _
  have costZ (r k : Fin p) : (inverseCell f w i r k).work≤17+6*(L+K+2) := by
    by_cases eq : r=i
    · simp [inverseCell,eq]
    · have pair (a b : Fin p) : |(w.W a:ℤ)*f.Z b k| ≤ (2:ℤ)^(L+K) := by
        rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg _),pow_add]
        exact mul_le_mul ((by exact_mod_cast w.le f a : (w.W a:ℤ)≤f.d).trans hd') (hz b k)
          (abs_nonneg _) (by positivity)
      have h := (abs_sub ((w.W i:ℤ)*f.Z r k) ((w.W r:ℤ)*f.Z i k)).trans
        (add_le_add (pair i r) (pair r i))
      have max : |(w.W i:ℤ)*f.Z r k-(w.W r:ℤ)*f.Z i k|≤(2:ℤ)^(L+K+1) := by
        rw [pow_succ];linarith
      have div := signed_work_of_lt_pow _ (f.d:ℤ) _ (bits max)
      simp only [inverseCell,if_neg eq]
      omega
  have tab := table_work (p:=p) i (d:=(f.d:ℤ)) (g:=(w.W i:ℤ)) (L:=L) (K:=K+1)
    (by exact_mod_cast f.positive) (by exact_mod_cast hd)
    ⟨by exact_mod_cast hi,by exact_mod_cast w.le f i⟩ (f.Z i) (fun j=>(w.W j:ℤ)) f.R
    (fun k=>bits (hz _ _))
    (fun j=>⟨Int.natCast_nonneg _,by
      have s := w.shrink j
      have lt : w.W j<f.d := by
        by_cases le : f.d ≤ w.W j
        · have lb := Nat.mul_le_mul_left (4*p) le
          have := f.positive;omega
        · omega
      change (w.W j:ℤ)<(f.d:ℤ)
      exact_mod_cast lt⟩)
    (fun r k=>by
      rw [f.residue];exact ⟨Int.emod_nonneg _ (by exact_mod_cast f.positive.ne'),
        Int.emod_lt_of_pos _ (by exact_mod_cast f.positive)⟩)
  have sumRay := sum_bound _ costRay
  have sumZ := sum_bound _ (fun r=>sum_bound _ (costZ r))
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (w.budget L hd) sumRay) sumZ) tab

private theorem increase {a b : Nat} (h : a≤b) : (2:ℤ)^a≤2^b :=
  pow_le_pow_right₀ (by norm_num) h

/-- In addition to the numerical tables, one pivot tests the determinant,
scans the ratios, updates p target coordinates (at most 3 operations each)
and lifts the p retained ray coordinate vectors (at most 3 per entry). -/
def fullPivotBudget (p L h A K : Nat) :=
  pivotBudget p L h A K+3*p+1+3*p+3*p*p

theorem Bills.total {f : Frame p} {n work : Nat} (b : Bills f n work)
    {L h A K maxA maxK : Nat} (hd : f.d<2^L) (np : p≤2^h)
    (ha : Height f.A ((2:ℤ)^A)) (hz : Height f.Z ((2:ℤ)^K))
    (rangeA : A+n*h≤maxA) (rangeK : K+n≤maxK) :
    work ≤ 1+n*fullPivotBudget p L h maxA maxK := by
  induction b generalizing A K with
  | stop => simp
  | @next f w i hi scan visits n work tail ih =>
    have charge := local_bound f w i hi hd np
      (fun r c=>(ha r c).trans (increase (show A≤maxA by omega)))
      (fun r c=>(hz r c).trans (increase (show K≤maxK by omega)))
    have rowsA := ray_matrix_height f w i hi (by positivity) ha
    have newA : Height (refine f w i hi).A ((2:ℤ)^(A+h)) := by
      intro r c
      rw [pow_add,mul_comm]
      exact (rowsA r c).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast np) (by positivity))
    have rowsK := inverse_height f w i hi (by positivity) hz
    have newK : Height (refine f w i hi).Z ((2:ℤ)^(K+1)) := by
      intro r c
      simpa only [pow_succ',Nat.succ_eq_add_one] using rowsK r c
    rw [Nat.succ_mul] at rangeA
    rw [Nat.succ_mul n (fullPivotBudget p L h maxA maxK)]
    have child := ih ((w.le f i).trans_lt hd) newA newK (by omega) (by omega)
    unfold fullPivotBudget at child ⊢
    omega

/-- Bound in the initial graph-dependent heights. A and K bound the
binary lengths of the starting basis and inverse numerator, respectively. -/
theorem Output.work_bound (f : Frame p) (target : Coords p) (out : Output f target)
    {L h A K : Nat} (hd : f.d<2^L) (np : p≤2^h)
    (ha : Height f.A ((2:ℤ)^A)) (hz : Height f.Z ((2:ℤ)^K)) :
    let N := 4*p*Nat.clog 2 f.d
    out.work≤1+N*fullPivotBudget p L h (A+N*h) (K+N) := by
  let N := 4*p*Nat.clog 2 f.d
  have rounds : out.pivots≤N := out.rounds _ _
  have cost := out.bills.total hd np ha hz
    (Nat.add_le_add_left (Nat.mul_le_mul_right h rounds) A) (Nat.add_le_add_left rounds K)
  exact cost.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ rounds) 1)

end Multiflow.Algorithm.ArithmeticCone
