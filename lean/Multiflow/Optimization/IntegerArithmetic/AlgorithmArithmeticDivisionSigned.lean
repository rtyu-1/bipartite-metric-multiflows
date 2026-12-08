import Multiflow.Optimization.IntegerArithmetic.AlgorithmArithmeticDivision

/-! Signed Euclidean quotient and remainder for the strict four-operation
model. Magnitudes are obtained by one sign test and at most one negation.
No quotient or remainder primitive is used in the executable terms. -/
namespace Multiflow.Algorithm.ArithmeticDivision

/-- One comparison and, for negative input, a subtraction from zero. -/
def magnitude (a : Int) : Nat := if 0≤a then a.toNat else (-a).toNat

theorem magnitude_eq (a : Int) : magnitude a = a.natAbs := by
  cases a <;> simp [magnitude]
  rfl

private def restore (a : Int) (d : Nat) (x : Result Nat) : Result Int :=
  let q : Int := x.quot
  let r : Int := x.rem
  if 0≤a then ⟨q,r,x.work+1⟩
  else if r=0 then ⟨-q,0,x.work+3⟩
  else ⟨-q-1,(d : Int)-r,x.work+5⟩

private theorem restore_spec (a : Int) (d : Nat) (x : Result Nat)
    (identity : x.rem+d*x.quot=magnitude a) (small : x.rem<d) :
    let z := restore a d x
    z.rem + (d : Int)*z.quot=a ∧ 0≤z.rem ∧ z.rem<(d:Int) := by
  have eq : (x.rem:Int)+(d:Int)*(x.quot:Int)=(magnitude a:Int) := by exact_mod_cast identity
  have lt : (x.rem:Int)<(d:Int) := by exact_mod_cast small
  have nn : 0≤(x.rem:Int) := Int.natCast_nonneg _
  by_cases pos : 0≤a
  · rw [magnitude_eq,Int.natAbs_of_nonneg pos] at eq
    exact (by simpa only [restore,if_pos pos] using And.intro eq (And.intro nn lt))
  · rw [magnitude_eq,Int.ofNat_natAbs_of_nonpos (by omega)] at eq
    by_cases zr : (x.rem:Int)=0
    · simp only [restore,if_neg pos,if_pos zr,mul_neg]
      rw [zr] at eq lt
      omega
    · simp only [restore,if_neg pos,if_neg zr,mul_sub,mul_neg,mul_one]
      omega

/-- The zero divisor follows Lean's convention. The constant six covers
the comparison with zero, both signed magnitudes, and the divisor-sign test.
Negating the quotient for a negative divisor costs one additional operation.
Together with the signed-dividend adjustment this gives a uniform charge. -/
def signed (a b : Int) : Result Int :=
  if b=0 then ⟨0,a,1⟩
  else
    let d := magnitude b
    let z := restore a d (natural (magnitude a) d)
    if 0≤b then {z with work := z.work+6}
    else ⟨-z.quot,z.rem,z.work+7⟩

theorem signed_spec (a b : Int) :
    (signed a b).quot=a/b ∧ (signed a b).rem=a%b := by
  by_cases zero : b=0
  · subst b; simp [signed]
  have pos : 0<magnitude b := by rw [magnitude_eq]; exact Int.natAbs_pos.mpr zero
  let d := magnitude b
  change 0<d at pos
  let w := natural (magnitude a) d
  have ok : w.rem+d*w.quot=magnitude a ∧ w.rem<d := by
    simpa only [w,natural,dif_pos pos] using positive_spec (magnitude a) d pos
  let z := restore a d w
  obtain ⟨eq,nn,lt⟩ := restore_spec a d w ok.1 ok.2
  change z.rem+(d:Int)*z.quot=a at eq
  change 0≤z.rem at nn
  change z.rem<(d:Int) at lt
  by_cases bpos : 0≤b
  · have hd : (d:Int)=b := by dsimp [d];rw [magnitude_eq,Int.natAbs_of_nonneg bpos]
    rw [hd] at lt eq
    obtain ⟨q,r⟩ := (Int.ediv_emod_unique (by omega : 0<b)).mpr ⟨eq,nn,lt⟩
    simpa only [signed,if_neg zero,if_pos bpos] using And.intro q.symm r.symm
  · have hd : (d:Int) = -b := by dsimp [d];rw [magnitude_eq,Int.ofNat_natAbs_of_nonpos (by omega)]
    rw [hd] at lt eq
    have eq' : z.rem + b*(-z.quot)=a := by simpa only [mul_neg,neg_mul] using eq
    obtain ⟨q,r⟩ := (Int.ediv_emod_unique' (by omega : b<0)).mpr ⟨eq',nn,lt⟩
    simpa only [signed,if_neg zero,if_neg bpos] using And.intro q.symm r.symm

private theorem restore_work (a : Int) (d : Nat) (x : Result Nat) :
    (restore a d x).work ≤ x.work+5 := by
  unfold restore
  by_cases s : 0≤a <;> by_cases z : x.rem=0 <;> simp [s,z]

theorem signed_work_of_lt_pow (a b : Int) (k : Nat) (bound : a.natAbs < 2^k) :
    (signed a b).work ≤ 14+6*k := by
  have cost := natural_work_of_lt_pow (magnitude a) (magnitude b) k (magnitude_eq a ▸ bound)
  by_cases zero : b=0
  · simp [signed,zero]; omega
  · simp only [signed,if_neg zero]
    have c := restore_work a (magnitude b) (natural (magnitude a) (magnitude b))
    split <;> exact (by dsimp only; omega)

theorem signed_work (a b : Int) :
    (signed a b).work ≤ 14+6*(Nat.log 2 a.natAbs+1) :=
  signed_work_of_lt_pow _ _ _ (Nat.lt_pow_succ_log_self (by decide) _)

example : (signed (-17) (-5)).quot=4 ∧ (signed (-17) (-5)).rem=3 := by rw [(signed_spec ..).1,(signed_spec ..).2]; decide
example : (signed (-15) 5).quot = -3 ∧ (signed (-15) 5).rem=0 := by rw [(signed_spec ..).1,(signed_spec ..).2]; decide
example : (signed (-17) 0).quot=0 ∧ (signed (-17) 0).rem = -17 := by decide

end Multiflow.Algorithm.ArithmeticDivision
