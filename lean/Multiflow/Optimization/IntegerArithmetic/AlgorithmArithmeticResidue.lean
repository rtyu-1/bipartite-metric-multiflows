import Multiflow.Algorithm.Certificates.AlgorithmFlow
import Mathlib.Data.Nat.ModEq

/-! Arithmetic model I. Follow an actual bottleneck trace on small residues
modulo twice the common positive denominator. Quotient parity and the exact
fractional part require a comparison and a subtraction. -/
namespace Multiflow.AlgorithmArithmetic.Residue
open AlgorithmFlow
variable {E : Type} [DecidableEq E]

def subResidue (m x y : Nat) : Nat := if y ≤ x then x-y else x+m-y

theorem sub_correct {m a b x y : Nat} (hm : 0<m) (hb : b≤a)
    (hx : x=a%m) (hy : y=b%m) : subResidue m x y=(a-b)%m := by
  have xm : x<m := hx ▸ Nat.mod_lt _ hm
  have ym : y<m := hy ▸ Nat.mod_lt _ hm
  have xc : x ≡ a [MOD m] := by simp [Nat.ModEq,hx]
  have yc : y ≡ b [MOD m] := by simp [Nat.ModEq,hy]
  have h : subResidue m x y + y ≡ x [MOD m] := by
    by_cases ok : y≤x
    · rw [subResidue,if_pos ok,Nat.sub_add_cancel ok]
    · rw [subResidue,if_neg ok,Nat.sub_add_cancel (by omega : y≤x+m)]
      exact Nat.add_modEq_right
  have h' : subResidue m x y + y ≡ (a-b)+b [MOD m] := by
    rw [Nat.sub_add_cancel hb];exact h.trans xc
  have small : subResidue m x y<m := by unfold subResidue;split <;> omega
  have eq := yc.add_right_cancel h'
  simpa only [Nat.ModEq,Nat.mod_eq_of_lt small] using eq

/-- When the true values tie, either copy carries the same canonical residue. -/
def bottleWith (c rho : E → Nat) (r rr : Nat) : List E → Nat × Nat
  | [] => (r,rr)
  | e::es =>
    let next := bottleWith c rho r rr es
    if c e ≤ next.1 then (c e,rho e) else next

omit [DecidableEq E] in
theorem bottle_correct (c rho : E → Nat) (r rr m : Nat) (es : List E)
    (ha : ∀ e,rho e=c e%m) (hr : rr=r%m) :
    bottleWith c rho r rr es=(bottle c r es,bottle c r es%m) := by
  induction es with
  | nil => simp [bottleWith,bottle,hr]
  | cons e es ih =>
    simp only [bottleWith,bottle,ih]
    split
    · rename_i ok;rw [min_eq_left ok,ha]
    · rename_i no;rw [min_eq_right (by omega)]

/-- One path record per actual bottleneck. State consists only of exact
nonnegative counts and canonical residues; no modulus of a new large count
is taken. -/
def replay (m : Nat) (c rho : E → Nat) (r rr : Nat) : List (List E × Nat) → List Nat
  | [] => []
  | (es,z)::xs =>
    let rz := (bottleWith c rho r rr es).2
    rz :: replay m (fun e=>if e∈es then c e-z else c e)
      (fun e=>if e∈es then subResidue m (rho e) rz else rho e)
      (r-z) (subResidue m rr rz) xs

theorem replay_correct {c : E → Nat} {r : Nat} {xs : List (List E × Nat)}
    (w : Bottlenecks c r xs) (m : Nat) (hm : 0<m) (rho : E → Nat) (rr : Nat)
    (ha : ∀ e,rho e=c e%m) (hr : rr=r%m) :
    replay m c rho r rr xs = xs.map (fun x=>x.2%m) := by
  induction w generalizing rho rr with
  | nil => rfl
  | @cons c r es z xs eq fits _ ih =>
    simp only [replay,bottle_correct c rho r rr m es ha hr,←eq,List.map_cons,List.cons.injEq,true_and]
    apply ih
    · intro e
      by_cases he : e∈es <;> simp only [he,if_true,if_false]
      · exact sub_correct hm (fits.2 e he) (ha e) rfl
      · exact ha e
    · exact sub_correct hm fits.1 hr rfl

def oddBit (d r : Nat) : Nat := if r<d then 0 else 1
def fractionalNumerator (d r : Nat) : Nat := if r<d then r else r-d

theorem split_correct (n d : Nat) (hd : 0<d) (r : Nat) (hr : r=n%(2*d)) :
    oddBit d r = n/d%2 ∧ fractionalNumerator d r = n%d := by
  have small : r<2*d := hr ▸ Nat.mod_lt _ (by omega)
  have div : r/d=n/d%2 := hr ▸ Nat.mod_mul_left_div_self n d 2
  have mod : r%d=n%d := hr ▸ Nat.mod_mul_left_mod n 2 d
  by_cases lt : r<d
  · simpa [oddBit,fractionalNumerator,lt,Nat.div_eq_of_lt lt,Nat.mod_eq_of_lt lt] using And.intro div mod
  · have q : r/d=1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    have h := Nat.mod_add_div r d
    rw [q,Nat.mul_one] at h
    simp only [oddBit,fractionalNumerator,if_neg lt];omega

def integerPart (n d r : Nat) : ℚ := ((n:ℚ) - fractionalNumerator d r)/d
def fraction (d r : Nat) : ℚ := (fractionalNumerator d r : ℚ)/d

theorem parts (n d r : Nat) (hd : 0<d) (hr : r=n%(2*d)) :
    integerPart n d r = (⌊(n:ℚ)/d⌋₊ : ℚ) ∧
    fraction d r = (n:ℚ)/d - (⌊(n:ℚ)/d⌋₊ : ℚ) := by
  have f : ⌊(n:ℚ)/d⌋₊=n/d := by rw [Nat.floor_div_natCast,Nat.floor_natCast]
  have mod := (split_correct n d hd r hr).2
  have decomp := Nat.mod_add_div n d
  have eq : (n%d : Nat) + d*(n/d) = n := decomp
  have cast : ((n%d : Nat):ℚ)+(d:ℚ)*(↑(n/d):ℚ)=n := by exact_mod_cast eq
  have pos : (0:ℚ)<d := by exact_mod_cast hd
  rw [f];unfold integerPart fraction;rw [mod]
  constructor <;> field_simp <;> linarith

end Multiflow.AlgorithmArithmetic.Residue
