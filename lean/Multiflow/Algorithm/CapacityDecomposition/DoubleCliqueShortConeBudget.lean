import Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueShortConeRun
import Mathlib.Tactic.Zify

/-! Original-dimension arithmetic bill for the entire short-pool cone run.
Neither the sizes of the target capacities nor bounds on intermediate inverse
entries occur in the budget. -/
namespace Multiflow.Algorithm.ArithmeticCone.ShortCone
open ArithmeticDivision
variable {p : ℕ}

private theorem precision_bits (p K N L : ℕ) (hp : p+1≤2^L) (k : K+1≤2*N*L)
    (dim : 2*N≤2^L) (lp : 1≤L) :
    1+Nat.clog 2 (3*FastMultiplier.precision p K)≤11*L := by
  have term : K+1≤2^(L+L) := (k.trans (Nat.mul_le_mul dim (show L<2^L from Nat.lt_two_pow_self).le)).trans_eq (pow_add ..).symm
  have size : 3*FastMultiplier.precision p K≤2^(7+L+(L+L)) := calc
    _ = 96*(p+1)*(K+1) := by unfold FastMultiplier.precision;ring
    _ ≤ 2^7*2^L*2^(L+L) := Nat.mul_le_mul (Nat.mul_le_mul (by decide : 96≤2^7) hp) term
    _ = _ := by rw [←pow_add,←pow_add]
  have right := (Nat.le_pow_iff_clog_le (by decide : 1<2)).mp size
  omega

set_option maxHeartbeats 1200000 in
private theorem fixed_le (p K N L : ℕ) (n : 2≤N) (lp : 1≤L) (dim : p≤N)
    (height : K≤2*N*L) (height' : K+1≤2*N*L)
    (prec : 1+Nat.clog 2 (3*FastMultiplier.precision p K)≤11*L) :
    fixedCost p K ≤ 10000000*N^2*L^3 := by
  unfold fixedCost
  calc
    _ ≤ 20200*(N+1)*(2*N*L)*(11*L)^2+2*N+(N+1)*(N+2*N*L+1)+3*N+
        2*(64*(N+1)*(2*N*L)+N)+22*N+(2+6*(2*N*L+2*N*L))+4+
        (N+2*N*L)*N*25+12*(N+1)^2 := by gcongr
    _ ≤ _ := by
      obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le n
      obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le lp
      zify;rw [←sub_nonneg];ring_nf;positivity

/-- A determinant bound for the physical parity basis suffices. This bound
accounts for all directions, pivots, short representative updates, pruning,
coordinate changes and return of the generator coefficient matrix. -/
theorem Result.original_work (f : Frame p) (x : Coords p) (out : Result f x) (N : ℕ)
    (n : 2≤N) (dim : p≤N) (det : f.d≤2^(p*(1+Nat.clog 2 p))) :
    out.work ≤ 41000000*N^4*(1+Nat.clog 2 N)^4 := by
  let L := 1+Nat.clog 2 N
  let E := p*(1+Nat.clog 2 p)
  let K := E+1
  have lp : 1≤L := by dsimp [L];omega
  have e : E≤N*L := Nat.mul_le_mul dim (Nat.add_le_add_left (Nat.clog_mono_right 2 dim) 1)
  have nl : 2≤N*L := (Nat.le_mul_of_pos_right N lp).trans' n
  have k : K+1≤2*N*L := by dsimp [K];rw [Nat.mul_assoc];omega
  have height : K≤2*N*L := by omega
  have expo : 2*N≤2^L := by
    dsimp [L];rw [pow_add,pow_one];exact Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide) N)
  have cells : p+1≤2^L := (show p+1≤2*N by omega).trans expo
  have fixed := fixed_le p K N L n lp dim height k (precision_bits p K N L cells k expo lp)
  have bits : f.d<2^K := det.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self E))
  have lg : Nat.clog 2 f.d≤E := (Nat.le_pow_iff_clog_le (by decide)).1 det
  have log : Nat.log 2 f.d≤N*L := (Nat.log_le_clog ..).trans (lg.trans e)
  have rounds : out.pivots ≤ 4*N*(N*L) :=
    (out.rounds f x).trans (Nat.mul_le_mul (Nat.mul_le_mul_left 4 dim) (lg.trans e))
  have bill := out.bills K bits
  apply bill.trans
  unfold dropCost
  calc
    _ ≤ (4*N*(N*L))*(10000000*N^2*L^3)+(6*N+6*(N+2*N*L)*N)*(N*L)+3*(N+1)^2 := by gcongr
    _ ≤ 41000000*N^4*L^4 := by
      clear_value L
      obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le n
      obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le lp
      zify;rw [←sub_nonneg];ring_nf;positivity

end Multiflow.Algorithm.ArithmeticCone.ShortCone
