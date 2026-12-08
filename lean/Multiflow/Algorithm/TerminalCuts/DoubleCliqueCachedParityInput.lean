import Multiflow.Complexity.Recursion.DoubleCliquePhysicalFrameSetup
import Multiflow.Complexity.Registers.DoubleCliqueInputPolynomial

/-! Integer arithmetic performed before the rational frame solve. The
chart tests physical rows in reverse order. Each selected pivot updates
the stored matrix and encodes the same completed basis column. -/
namespace Multiflow.DoubleClique.CapacityRays.CachedParity
open Matrix Finset Algorithm.ArithmeticDivision
open private divisions hit offset rows_length from Multiflow.Algorithm.TerminalCuts.DoubleCliqueCachedParity
open private dot_bound next_offset matrix_height rem_small from Multiflow.Algorithm.TerminalCuts.DoubleCliqueCachedParityWork
open private encoded from Multiflow.Optimization.IntegerArithmetic.DoubleCliqueParityHeight
open private rayHeight from Multiflow.Complexity.Recursion.DoubleCliquePhysicalFrameBudget
variable {d n m : ℕ} {G : Network n m} {c : Fin G.nE→ℕ} {l : Fin G.nE→ℝ}

private def digit (z : ℤ) (w : ℕ) := z.natAbs.size≤w

private theorem digit_of_abs {z : ℤ} {d v : ℕ} (h : |z| ≤ (2*(d+2)*(d+2)^v:ℕ)) :
    digit z (2+(d+2)*(v+1)) := by
  have nat : z.natAbs≤2*(d+2)*(d+2)^v := by exact_mod_cast (show (z.natAbs:ℤ)≤_ from (Int.natCast_natAbs z).symm ▸ h)
  have base := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=d+2)).le (v+1)
  have mag : 2*(d+2)*(d+2)^v ≤ 2^(1+(d+2)*(v+1)) := by
    rw [pow_add,pow_one,pow_mul]
    calc
      _ = 2*(d+2)^(v+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 2 base
  exact Nat.size_le.mpr ((nat.trans mag).trans_lt (Nat.pow_lt_pow_right (by decide) (by omega)))

private theorem signed_small (z : ℤ) (H : ℕ) (old : |z|≤(H:ℤ)) :
    |(signed z 2).quot|≤(H:ℤ) ∧ |(signed z 2).rem|≤1 := by
  refine ⟨?_,rem_small z⟩
  rw [(signed_spec ..).1,abs_le]
  have h := abs_le.mp old
  omega

/-- The positive-division calls taken by the chart's signed division by two.
The recursive call doubles its divisor exactly when the initial test fails. -/
inductive Level (a : ℕ) : ℕ → Prop where
  | first : Level a 2
  | descend {b} : Level a b → b≤a → Level a (b+b)

def HalfDivision (z : ℤ) (W : ℕ) : Prop :=
  let a := magnitude z
  a.size≤W ∧ ∀ {b : ℕ}, Level a b → ∀ hb : 0<b,
    let result := positive a b hb
    b.size≤W ∧ result.quot.size≤W ∧ result.rem.size≤W ∧
    (b≤a → let next := positive a (b+b) (by omega)
      (b+b).size≤W ∧ (next.quot+next.quot).size≤W ∧
      (next.quot+next.quot+1).size≤W ∧ (next.rem-b).size≤W)

private theorem divider (z : ℤ) {W : ℕ} (old : digit z W) : HalfDivision z (W+2) := by
  let a := magnitude z
  have aWidth : a.size≤W := by simpa only [a,magnitude_eq] using old
  have size (x : ℕ) (bound : x≤2*(a+1)) : x.size≤W+2 := by
    apply Nat.size_le.mpr
    have h := Nat.size_le.mp aWidth
    rw [pow_add]
    norm_num
    omega
  refine ⟨size _ (by omega),?_⟩
  intro b level hb
  have bBound : b≤2*(a+1) := by
    induction level with
    | first => omega
    | descend prev guard ih => omega
  have coords (j : ℕ) (hj : 0<j) :
      (positive a j hj).quot≤a ∧ (positive a j hj).rem≤a := by
    have h := (positive_spec a j hj).1
    have q := Nat.le_mul_of_pos_left (positive a j hj).quot hj
    omega
  obtain ⟨q,r⟩ := coords b hb
  dsimp only [a] at q r
  refine ⟨size _ bBound,size _ (by omega),size _ (by omega),?_⟩
  intro guard
  obtain ⟨bigQ,bigR⟩ := coords (b+b) (by omega)
  dsimp only [a] at bigQ bigR
  exact ⟨size _ (by omega),size _ (by omega),size _ (by omega),size _ (by omega)⟩

/-- Operands retained by the physical criterion and by its selected
pivot. Arbitrary subsets include all prefix, suffix, and singleton
dot products independently of the finite-sum enumeration. -/
def Reads (r : Coordinate d) (rs : List (Coordinate d)) (x : Coordinate d) (W : ℕ) : Prop :=
  let C := (prepare rs).value
  let u := divisions r C.matrix
  let y := (C.encode x).value
  (∀ j, digit (r j) W ∧ digit y[j] W) ∧
  (∀ i j, digit (C.matrix i j) W) ∧
  (∀ j (s : Finset (Fin d)), digit (∑ i∈s,r i*C.matrix i j) W) ∧
  (∀ j : Fin d, digit u[j].quot W ∧ digit u[j].rem W ∧ HalfDivision ((r ᵥ* C.matrix) j) (W+2)) ∧
  ∀ p : Fin d, hit u=some p →
    (∀ i j, digit (offset u p j) W ∧ digit (C.matrix i p*offset u p j) W ∧
      digit (C.matrix i j+C.matrix i p*offset u p j) W) ∧
    (∀ s : Finset (Fin d), digit (∑ j∈s,offset u p j*y[j]) W) ∧
    let z := y[p]-∑ j∈univ.erase p,offset u p j*y[j]
    digit z W ∧ digit (signed z 2).quot W ∧ digit (signed z 2).rem W ∧ HalfDivision z (W+2)

private theorem reads {r : Coordinate d} {rs : List (Coordinate d)} (x : Coordinate d)
    (small : ∀ j, |r j|≤2) (col : ∀ j, |x j|≤2) (v : ℕ) (len : rs.length≤v) :
    Reads r rs x (2+(d+2)*(v+1)) := by
  let C := (prepare rs).value
  let u := divisions r C.matrix
  let y := (C.encode x).value
  let H := (d+2)^v
  let M := 2*(d+2)*H
  have hp : 1≤H := Nat.one_le_pow _ _ (by omega)
  have hM : 2*H≤M := by dsimp only [M]; nlinarith
  have size (z : ℤ) (lim : |z|≤(M:ℤ)) : digit z (2+(d+2)*(v+1)) := digit_of_abs lim
  have mat (i j : Fin d) : |C.matrix i j|≤(H:ℤ) :=
    (matrix_height rs i j).trans (by exact_mod_cast
      (Nat.pow_le_pow_left (by omega : 2≤d+2) rs.length).trans (Nat.pow_le_pow_right (by omega) len))
  have powerCol : (d+1)^rs.length≤H :=
    (Nat.pow_le_pow_left (by omega : d+1≤d+2) rs.length).trans (Nat.pow_le_pow_right (by omega) len)
  have vector (i : Fin d) : |y[i]|≤(2*H:ℕ) := by
    change |((prepare rs).value.encode x).value[i]|≤_
    rw [(equivalent rs).2 x i]
    exact (encoded rs x 2 col i).trans (by exact_mod_cast (Nat.mul_le_mul_left 2 powerCol))
  have dots (j : Fin d) (s : Finset (Fin d)) : |∑ i∈s,r i*C.matrix i j|≤(M:ℤ) :=
    (dot_bound s r (fun i => C.matrix i j) 2 H small (fun i => mat i j)).trans (by dsimp only [M]; push_cast; nlinarith only [Int.natCast_nonneg H])
  have twice : (2:ℤ)≤M := by exact_mod_cast (by omega : 2≤M)
  dsimp only [Reads]
  refine ⟨fun j => ⟨size _ ((small j).trans twice),size _ ((vector j).trans (by exact_mod_cast hM))⟩,
    fun i j => size _ ((mat i j).trans (by exact_mod_cast (by omega : H≤M))),
    fun j s => size _ (dots j s),?_,?_⟩
  · intro j
    let z := (r ᵥ* C.matrix) j
    have h : |z|≤(M:ℤ) := dots j univ
    obtain ⟨q,rem⟩ := signed_small z M h
    simp only [divisions,Fin.getElem_fin,Vector.getElem_ofFn]
    exact ⟨size _ q,size _ (rem.trans (by omega)),divider z (size z h)⟩
  · intro p _
    have off (j : Fin d) : |offset u p j|≤1 := next_offset r C.matrix p j
    have prod (i j : Fin d) : |C.matrix i p*offset u p j|≤(H:ℤ) := by
      simpa only [abs_mul,mul_one] using mul_le_mul (mat i p) (off j) (abs_nonneg _) (Int.natCast_nonneg _)
    have sums (s : Finset (Fin d)) :
        |∑ j∈s,offset u p j*y[j]|≤(d*(2*H):ℕ) := by
      simpa only [mul_one] using dot_bound s (offset u p) (fun j => y[j]) 1 (2*H) off vector
    have bound : (d:ℤ)*(2*H)+2*H ≤ M := by dsimp only [M]; push_cast; nlinarith only [Int.natCast_nonneg H]
    refine ⟨fun i j => ⟨size _ ((off j).trans (by omega)),size _ ((prod i j).trans (by exact_mod_cast (by omega : H≤M))),?_⟩,
      fun s => size _ ((sums s).trans (by push_cast; omega)),?_⟩
    · exact size _ ((abs_add_le ..).trans ((add_le_add (mat i j) (prod i j)).trans (by exact_mod_cast (by omega : H+H≤M))))
    · let z := y[p]-∑ j∈univ.erase p,offset u p j*y[j]
      have lim : |z|≤(M:ℤ) := by
        apply (abs_sub ..).trans
        have a := vector p
        have b := sums (univ.erase p)
        push_cast at a b
        omega
      obtain ⟨q,rem⟩ := signed_small z M lim
      exact ⟨size _ lim,size _ q,size _ (rem.trans (by omega)),divider z (size z lim)⟩

/-- Every recursive row of the actual graph and every column passed by
`measuredStart` meet the same graph-only quadratic width. -/
theorem physical (B : FullBasis G c l) (j : Fin G.nE) (r : Coordinate G.nE)
    (rs : List (Coordinate G.nE)) (visited : r::rs <:+ rows G) :
    Reads r rs (fun e => ((B.ray j).column e:ℤ)) (2+(G.nE+2)*(G.nV+1)) := by
  have len : rs.length≤G.nV := (Nat.le_succ _).trans (visited.length_le.trans (rows_length G))
  have inRows : r∈rows G := visited.sublist.subset List.mem_cons_self
  apply reads _ _ (rayHeight (B.ray j)) _ len
  intro e
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp inRows
  unfold incidence
  split <;> split <;> decide

/-- Every basis-column encoding made by the initializer uses one budget,
including all reached internal division levels. -/
def AtInput (G : Network n m) (W : ℕ) : Prop :=
  ∃ K, K+2≤W ∧ ∀ {c : Fin G.nE → ℕ} {l : Fin G.nE → ℝ} (B : FullBasis G c l)
    (j : Fin G.nE) (r : Coordinate G.nE) (rs : List (Coordinate G.nE)),
    r::rs <:+ rows G → Reads r rs (fun e => ((B.ray j).column e:ℤ)) K

theorem AtInput.mono {G : Network n m} {U W : ℕ} (le : U≤W) (h : AtInput G U) : AtInput G W :=
  let ⟨K,pay,reads⟩ := h
  ⟨K,pay.trans le,reads⟩

theorem input (G : Network n m) (c : Fin G.nE → ℕ) : AtInput G (8*(InputPolynomial.input G c)^3) := by
  let S := InputPolynomial.input G c
  have e : G.nE+2≤S := by unfold S InputPolynomial.input; omega
  have v : G.nV+1≤S := by unfold S InputPolynomial.input; omega
  have sq : (G.nE+2)*(G.nV+1)≤S^2 := by rw [pow_two]; exact Nat.mul_le_mul e v
  have pos : 0<S := by omega
  have cube : S^2≤S^3 := Nat.pow_le_pow_right pos (by decide)
  have one : 1≤S^3 := Nat.pow_pos pos
  exact ⟨_,by change (2+(G.nE+2)*(G.nV+1))+2≤8*S^3; omega,fun B j r rs h => physical B j r rs h⟩

end Multiflow.DoubleClique.CapacityRays.CachedParity
