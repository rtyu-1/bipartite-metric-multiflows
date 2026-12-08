import Multiflow.Optimization.IntegerArithmetic.AlgorithmArithmeticDivisionMultiplier

/-! Cyclic-order preprocessing uses Euclid only on bounded graph integers. -/
namespace Multiflow.Algorithm.ArithmeticDivision

/-- Euclid with the quotient-free remainder routine. -/
def boundedGCD (a b : Nat) : IntervalCount :=
  if z : b=0 then ⟨a,1⟩ else
    let r := natural a b
    if r.rem=0 then ⟨b,r.work+2⟩ else
      let t := boundedGCD b r.rem
      ⟨t.value,t.work+r.work+2⟩
termination_by b
decreasing_by rw [(natural_spec ..).2];exact Nat.mod_lt _ (by omega)

theorem boundedGCD_exact (a b : Nat) : (boundedGCD a b).value=a.gcd b := by
  rw [boundedGCD]
  dsimp only
  split
  · rename_i z
    simp [z]
  · rw [Nat.gcd_comm a b,Nat.gcd_rec b a]
    split
    · rename_i z
      rw [(natural_spec ..).2] at z
      simp [z]
    · dsimp only
      rw [boundedGCD_exact,(natural_spec ..).2,Nat.gcd_comm]
termination_by b
decreasing_by rw [(natural_spec ..).2];exact Nat.mod_lt _ (by omega)

private theorem gcd_run {a b K k l : Nat} (ab : a<2^K) (bb : b<2^K) (mb : b<2^k)
    (rb : a%b<2^l) : (boundedGCD a b).work≤(1+k+l)*(4+6*K) := by
  rw [boundedGCD]
  dsimp only
  have one : 4+6*K≤(1+k+l)*(4+6*K) := Nat.le_mul_of_pos_left _ (by omega)
  split
  · dsimp only;omega
  · rename_i hb
    have div := natural_work_of_lt_pow a b K ab
    split
    · dsimp only;omega
    · rename_i hr
      dsimp only
      have bp : 0<b := by omega
      have rem := (natural_spec a b).2
      have pos : 0<(natural a b).rem := Nat.pos_of_ne_zero hr
      have less := rem.trans_lt (Nat.mod_lt _ bp)
      have half := euclid_half b _ pos less
      have nz : 0<k := by
        cases k with
        | zero => simp only [pow_zero] at mb;omega
        | succ _ => exact Nat.succ_pos _
      have pw : 2^k=2^(k-1)*2 := by
        conv_lhs => rw [show k=(k-1)+1 by omega,pow_succ]
      rw [pw] at mb
      have c := gcd_run bb (less.trans bb) (rem.trans_lt rb)
        (show b%(natural a b).rem<2^(k-1) by omega)
      have pay : (1+k+l)*(4+6*K)=(1+l+(k-1))*(4+6*K)+(4+6*K) := by
        conv_lhs => rw [show 1+k+l=(1+l+(k-1))+1 by omega,Nat.succ_mul]
      omega
termination_by b
decreasing_by exact less

theorem boundedGCD_work {a b K : Nat} (ab : a<2^K) (bb : b<2^K) :
    (boundedGCD a b).work≤(1+K+K)*(4+6*K) := by
  apply gcd_run ab bb bb
  rcases Nat.eq_zero_or_pos b with eq | pos
  · simpa [eq] using ab
  · exact (Nat.mod_lt _ pos).trans bb

/-- The reference gcd of a common denominator and the entries in its column. -/
def columnGCD (d : Nat) : List Nat → Nat
  | [] => d
  | a::as => (columnGCD d as).gcd a

theorem dvd_columnGCD (x d : Nat) (as : List Nat) :
    x∣columnGCD d as ↔ x∣d ∧ ∀a∈as,x∣a := by
  induction as with
  | nil => simp [columnGCD]
  | cons a as ih =>
    simp only [columnGCD,Nat.dvd_gcd_iff,ih,List.forall_mem_cons]
    tauto

theorem columnGCD_mul (x d : Nat) (as : List Nat) :
    columnGCD (x*d) (as.map (x*·))=x*columnGCD d as := by
  induction as with
  | nil => rfl
  | cons a as ih => simp only [columnGCD,List.map_cons,ih,Nat.gcd_mul_left]

def common (d : Nat) : List Nat → IntervalCount
  | [] => ⟨d,0⟩
  | a::as =>
    let tail := common d as
    let g := boundedGCD tail.value a
    ⟨g.value,tail.work+g.work⟩

theorem common_exact (d : Nat) (as : List Nat) : (common d as).value=columnGCD d as := by
  induction as with
  | nil => rfl
  | cons a as ih => simp only [common,boundedGCD_exact,ih,columnGCD]

theorem common_work {d K : Nat} (pos : 0<d) (bound : d<2^K)
    (as : List Nat) (small : ∀ a∈as,a<2^K) :
    (common d as).work≤as.length*((1+K+K)*(4+6*K)) := by
  induction as with
  | nil => simp [common]
  | cons a as ih =>
    have gcd_d : columnGCD d as∣d := ((dvd_columnGCD ..).mp (dvd_refl _)).1
    have ch := common_exact d as
    have step := boundedGCD_work (show (common d as).value<2^K from ch.trans_lt
      ((Nat.le_of_dvd pos gcd_d).trans_lt bound)) (small a (by simp))
    have cs := ih (fun x hx => small x (by simp [hx]))
    rw [List.length_cons,Nat.succ_mul]
    dsimp only [common];omega

end Multiflow.Algorithm.ArithmeticDivision
