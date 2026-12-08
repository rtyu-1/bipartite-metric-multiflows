import Multiflow.Algorithm.TerminalCuts.DoubleCliqueCachedParity

/-! Cost of the graph's cached parity chart, including signed remainders in
chart construction and signed division by two while encoding each column. -/
namespace Multiflow.DoubleClique.CapacityRays.CachedParity

open Matrix Finset Algorithm.ArithmeticDivision Algorithm.ArithmeticCone
open private divisions hit next advance offset rows_length from Multiflow.Algorithm.TerminalCuts.DoubleCliqueCachedParity
open private coeff ChartFor ChartFor.encode buildChart from Multiflow.Optimization.IntegerArithmetic.DoubleCliqueParityCoordinates
open private encoded from Multiflow.Optimization.IntegerArithmetic.DoubleCliqueParityHeight
variable {d : ℕ}

private theorem dot_bound (s : Finset (Fin d)) (x y : Coordinate d) (A B : ℕ)
    (hx : ∀ j, |x j|≤(A:ℤ)) (hy : ∀ j, |y j|≤(B:ℤ)) :
    |∑ j ∈ s, x j*y j| ≤ (d*A*B:ℕ) := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _j ∈ s, (A:ℤ)*B := by
      exact Finset.sum_le_sum fun j _ => by rw [abs_mul]; exact mul_le_mul (hx j) (hy j) (abs_nonneg _) (Int.natCast_nonneg _)
    _ ≤ _ := by
      simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_mul,mul_assoc]
      have card : s.card ≤ d := by simpa only [Fintype.card_fin] using Finset.card_le_univ s
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card) (by positivity)

private theorem rem_small (z : ℤ) : |(signed z 2).rem| ≤ 1 := by
  rw [(signed_spec ..).2,abs_of_nonneg (Int.emod_nonneg _ (by decide))]
  omega

private theorem next_offset (r : Coordinate d) (E : Square d) (p j : Fin d) :
    |offset (divisions r E) p j| ≤ 1 := by
  unfold offset
  split
  · simp
  · simpa [divisions] using rem_small ((r ᵥ* E) j)

private theorem matrix_height (rs : List (Coordinate d)) (i j : Fin d) :
    |(prepare rs).value.matrix i j| ≤ (2^rs.length:ℕ) := by
  induction rs generalizing i j with
  | nil => by_cases h : i=j <;> simp [prepare,Matrix.one_apply,h]
  | cons r rs ih =>
    let C := (prepare rs).value
    have small (i j : Fin d) : |C.matrix i j|≤(2^rs.length:ℕ) := ih i j
    unfold prepare
    dsimp only
    split
    · exact (small i j).trans (by exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_succ _)))
    · rename_i p _
      change |(next C (divisions r C.matrix) p).matrix i j| ≤ _
      simp only [next,squareRead_values,Fin.getElem_fin,Vector.getElem_ofFn]
      apply (abs_add_le ..).trans
      rw [abs_mul]
      have product := mul_le_mul (small i p) (next_offset r C.matrix p j) (abs_nonneg _) (Nat.cast_nonneg _)
      simp only [mul_one] at product
      simpa only [List.length_cons,pow_succ,Nat.cast_mul,Nat.cast_ofNat,mul_two] using add_le_add (small i j) product

private def rowBudget (d b v : ℕ) := 7*d*d+2*d+d*(14+6*(2+b+v))
private def encodeBudget (d b v : ℕ) := 3*d+15+6*(2+v*b)

private theorem prepare_cost (rs : List (Coordinate d)) (v b : ℕ) (dv : d≤2^b)
    (lim : rs.length≤v) (small : ∀ r∈rs,∀ j, |r j|≤2) :
    (prepare rs).ops ≤ rs.length*rowBudget d b v := by
  induction rs with
  | nil => simp [prepare]
  | cons r rs ih =>
    let C := (prepare rs).value
    let u := divisions r C.matrix
    have shorter : rs.length≤v := (Nat.le_succ _).trans lim
    have per (j : Fin d) : u[j].work ≤ 14+6*(2+b+v) := by
      simp only [u,divisions,Fin.getElem_fin,Vector.getElem_ofFn]
      apply signed_work_of_lt_pow
      have m := dot_bound univ r (fun i => C.matrix i j) 2 (2^rs.length) (small r (.head _)) (fun i => matrix_height rs i j)
      have z : ((r ᵥ* C.matrix) j).natAbs ≤ d*2*2^rs.length := by
        apply (Nat.cast_le (α:=ℤ)).mp
        simpa only [Int.natCast_natAbs] using m
      apply z.trans_lt
      apply (Nat.mul_le_mul (Nat.mul_le_mul_right 2 dv) (Nat.pow_le_pow_right (by decide : 0<2) shorter)).trans_lt
      rw [←pow_succ,←pow_add]
      exact Nat.pow_lt_pow_right (by decide) (by omega)
    have all : (∑ j : Fin d,u[j].work) ≤ d*(14+6*(2+b+v)) := by
      simpa using Finset.sum_le_sum (s:=univ) (fun i _ => per i)
    have old := ih shorter (fun q h => small q (.tail _ h))
    unfold prepare
    dsimp only
    split
    · change (prepare rs).ops+5*d*d+2*d+(∑ j : Fin d, u[j].work) ≤ _
      simp only [List.length_cons,Nat.succ_mul,rowBudget] at *
      nlinarith only [all,old,Nat.zero_le (d*d)]
    · change (prepare rs).ops+5*d*d+2*d+(∑ j : Fin d, u[j].work)+2*d*d ≤ _
      simp only [List.length_cons,Nat.succ_mul,rowBudget] at *
      nlinarith only [all,old]

private theorem encode_cost (rs : List (Coordinate d)) (v b : ℕ) (db : d+1≤2^b)
    (lim : rs.length≤v) (x : Coordinate d) (small : ∀ j, |x j|≤2) :
    ((prepare rs).value.encode x).ops ≤ rs.length*encodeBudget d b v := by
  induction rs with
  | nil => simp [prepare]
  | cons r rs ih =>
    let C := (prepare rs).value
    let u := divisions r C.matrix
    let y := C.encode x
    let H := 2*(d+1)^rs.length
    have shorter : rs.length≤v := (Nat.le_succ _).trans lim
    have py (j : Fin d) : |y.value[j]| ≤ (H:ℤ) := by
      rw [show y.value[j]=_ from (equivalent rs).2 x j]
      exact encoded rs x 2 small j
    have old := ih shorter
    have one (p : Fin d) : (advance u p y).ops ≤ y.ops+encodeBudget d b v := by
      let z := y.value[p] - ∑ j ∈ univ.erase p, offset u p j*y.value[j]
      have m := dot_bound (univ.erase p) (offset u p) (fun j => y.value[j]) 1 H (next_offset r C.matrix p) py
      have mag : |z| ≤ ((d+1)*H:ℕ) := by
        apply (abs_sub ..).trans
        push_cast at m ⊢
        rw [add_mul,one_mul]
        simpa only [Nat.cast_one,mul_one,add_comm] using add_le_add (py p) m
      have zabs : z.natAbs ≤ (d+1)*H := by
        apply (Nat.cast_le (α:=ℤ)).mp
        simpa only [Int.natCast_natAbs] using mag
      have two : (d+1)*H = 2*(d+1)^(rs.length+1) := by dsimp [H];ring
      have power : z.natAbs < 2^(2+v*b) := by
        apply zabs.trans_lt
        rw [two]
        apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left db _)).trans_lt
        rw [←pow_mul,Nat.mul_comm 2,←pow_succ]
        apply Nat.pow_lt_pow_right (by decide)
        have vbound := Nat.mul_le_mul_right b (show rs.length+1≤v from lim)
        rw [Nat.mul_comm b]
        omega
      have cost := signed_work_of_lt_pow z 2 (2+v*b) power
      change y.ops + (signed z 2).work + 3*d+1 ≤ _
      unfold encodeBudget
      omega
    unfold prepare
    dsimp only
    split
    · exact old.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
    · rename_i p _
      change (advance u p y).ops ≤ _
      exact (one p).trans ((Nat.add_le_add_right old _).trans_eq (Nat.succ_mul _ _).symm)

variable {n m : ℕ} (G : Network n m)

theorem chart_setup_work :
    let s := 1+G.nV+G.nE
    (chart G).ops ≤ 64*s^3 := by
  let s := 1+G.nV+G.nE
  have ep : G.nE≤s := by dsimp [s];omega
  have vp : G.nV≤s := by dsimp [s];omega
  have sp : 0<s := by dsimp [s];omega
  have term : n+m≤s := (show n+m≤G.nV by
    simpa [Terminal] using Fintype.card_le_of_injective G.terminal G.terminal_injective).trans vp
  have bound := prepare_cost (rows G) s s (ep.trans (Nat.lt_two_pow_self.le)) ((rows_length G).trans vp)
    (by intro r hr j
        obtain ⟨v,_,rfl⟩ := List.mem_map.mp hr
        unfold incidence; split <;> split <;> decide)
  have width : rowBudget G.nE s s ≤ 7*s*s+2*s+s*(14+6*(2+s+s)) := by
    unfold rowBudget; gcongr
  change (prepare (rows G)).ops+G.nV*(n+m) ≤ 64*s^3
  apply (Nat.add_le_add (bound.trans (Nat.mul_le_mul ((rows_length G).trans vp) width)) (Nat.mul_le_mul vp term)).trans
  have s2 : s*s ≤ s*s*s := Nat.le_mul_of_pos_right _ sp
  have s1 : s ≤ s*s := Nat.le_mul_of_pos_right _ sp
  nlinarith only [s1,s2]

theorem encode_numbers_work (x : Coordinate G.nE) (small : ∀ j, |x j|≤2) :
    let s := 1+G.nV+G.nE
    ((prepare (rows G)).value.encode x).ops ≤ 40*s^2*(1+Nat.clog 2 s) := by
  let s := 1+G.nV+G.nE
  have ep : G.nE+1≤s := by dsimp [s];omega
  have vp : G.nV≤s := by dsimp [s];omega
  have sp : 0<s := by dsimp [s];omega
  have lim := (rows_length G).trans vp
  have val := encode_cost (rows G) s (Nat.clog 2 s) (ep.trans (Nat.le_pow_clog (by decide) s)) lim x small
  have width : encodeBudget G.nE (Nat.clog 2 s) s ≤ 3*s+15+6*(2+s*Nat.clog 2 s) := by
    unfold encodeBudget
    gcongr
    omega
  apply (val.trans (Nat.mul_le_mul lim width)).trans
  change s*(3*s+15+6*(2+s*Nat.clog 2 s)) ≤ 40*s^2*(1+Nat.clog 2 s)
  have s1 : s ≤ s*s := Nat.le_mul_of_pos_right _ sp
  nlinarith only [s1,Nat.zero_le (s^2*Nat.clog 2 s)]

end Multiflow.DoubleClique.CapacityRays.CachedParity
