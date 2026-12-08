import Multiflow.Optimization.ConjugateGradient.AlgorithmArithmeticCGHeight

/-! Clear the denominators of a rational matrix and right-hand side
together. Integral entries consume no denominator factors. -/
namespace Multiflow.AlgorithmArithmeticCG
open Matrix

def Fits (L : Nat) (q : ℚ) : Prop := |q.num|≤(2:ℤ)^L ∧ q.den≤2^L

/-- Multiply a finite family by one positive scalar so it is integral.
Only entries whose denominator exceeds one need to enter the product. -/
theorem clear_family {ι : Type*} (a : ι→ℚ) (s : Finset ι) (L : Nat)
    (outside : ∀ i,i∉s → (a i).den=1) (size : ∀ i,Fits L (a i)) :
    ∃ D : Nat,0<D ∧ ∃ N : ι→ℤ,
      (∀ i,(D:ℚ)*a i=(N i:ℚ)) ∧ ∀ i,|N i|≤2^(L*(s.card+1)) := by
  classical
  let D := ∏ i∈s,(a i).den
  have pos : 0<D := Finset.prod_pos fun i _=>(a i).den_pos
  have mult (i) : (a i).den∣D := by
    by_cases h : i∈s
    · exact Finset.dvd_prod_of_mem _ h
    · simp [outside i h]
  choose c hc using mult
  refine ⟨D,pos,(fun i=>(c i:ℤ)*(a i).num),?_,?_⟩
  · intro i
    have e : (D:ℚ)=(a i).den*(c i:ℚ) := by exact_mod_cast hc i
    have hn : ((a i).den:ℚ)≠0 := by exact_mod_cast (a i).den_nz
    have m := (div_eq_iff hn).mp (a i).num_div_den
    rw [e,Int.cast_mul,Int.cast_natCast,m]
    ring
  · have big : D ≤ (2^L)^s.card := by
      apply le_trans (Finset.prod_le_prod' (fun i (_ : i∈s)=>(size i).2))
      simp
    intro i
    have cb : c i≤D := Nat.le_of_dvd pos ⟨(a i).den,(hc i).trans (Nat.mul_comm _ _)⟩
    have cb' : (c i:ℤ)≤((2:ℤ)^L)^s.card := by exact_mod_cast cb.trans big
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤(c i:ℤ)),pow_mul,pow_succ]
    exact mul_le_mul cb' (size i).1 (abs_nonneg _) (by positivity)

abbrev Entry (d : Nat) := (Fin d × Fin d) ⊕ Fin d

def systemEntry {d} (R : Matrix (Fin d) (Fin d) ℚ) (v : Vec d) : Entry d → ℚ
  | .inl (i,j) => R i j
  | .inr i => coordinates v i

/-- A directly applicable polynomial bit bound for a rational SPD matrix
and right-hand side. A set s may include just the nonintegral entries.
All recorded coordinates are from the unscaled executable. -/
theorem intermediate_encoding_rational {d} (h : Product d) (A : Operator d) (realizes : Realizes h A)
    (R : Matrix (Fin d) (Fin d) ℚ) (matrix : ∀ y,A y=R.mulVec y) (H : SPD A)
    (v : Vec d) (s : Finset (Entry d)) (k L : Nat) (dim : d≤2^L)
    (outside : ∀ i,i∉s → (systemEntry R v i).den=1)
    (size : ∀ i,Fits L (systemEntry R v i)) (j : Fin d) :
    let z := coordinates (iterate h k (initial v).value).value.x j
    let B := L*(s.card+1)
    z.num.natAbs.size≤B*(10*(k+1)^2)+1 ∧ z.den.size≤B*(10*(k+1)^2)+1 := by
  obtain ⟨D,dp,N,n,e⟩ := clear_family _ s L outside size
  let M : ZMatrix d := fun i j=>N (.inl (i,j))
  let b : ZVec d := fun i=>N (.inr i)
  have clears : IntegralModel ((D:ℚ) • A) M := by
    intro y
    funext t
    change (D:ℚ)*(A (castVec y) t)=_
    rw [matrix]
    simp only [castVec,mulVec,dotProduct,Finset.mul_sum,Int.cast_sum,Int.cast_mul,←mul_assoc]
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun (q:ℚ)=>q*y i) (n (.inl (t,i)))
  have input : (D:ℚ) • coordinates v=castVec b := funext (fun i=>n (.inr i))
  have dim' : (d:ℤ)≤2^(L*(s.card+1)) := by
    have ex : L≤L*(s.card+1) := by nlinarith
    exact_mod_cast dim.trans (Nat.pow_le_pow_right (by decide : 0<2) ex)
  exact intermediate_encoding_scaled h A realizes (D:ℚ) (by exact_mod_cast dp) M clears H v b input
    k _ dim' (fun i j=>e (.inl (i,j))) (fun i=>e (.inr i)) j

end Multiflow.AlgorithmArithmeticCG

