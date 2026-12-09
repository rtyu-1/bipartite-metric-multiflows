import Multiflow.Existence.Bridges.DoubleCliqueBridgeRichCompact
import Multiflow.Complexity.Recursion.DoubleCliqueBridgeTreeCredit

/-! The two-pole solver spends its cubic-times-square-root arithmetic rate
at its own active capacity. Original vertex IDs occur only in the linear
number of pooled path readbacks. -/
namespace Multiflow.DoubleClique.Island.BridgeRichCompact

open BridgeTreeCredit
variable {n m : ℕ}

def rateConstant := 1700*564^2*24*1280000000

theorem local_square_price (b : ℕ) :
    (3+3*squareScope b)*ForkTagPhases.rate (squareScope b) ≤
      rateConstant * BridgeTreeCredit.budget b * (1+Nat.clog 2 (squareScope b))^4 := by
  let s := squareScope b
  have size : s≤564*(b+1) := by unfold s squareScope;omega
  have head : 3+3*s≤1700*(b+1) := by omega
  have root : s.sqrt+1≤24*((b+1).sqrt+1) := by
    apply Nat.succ_le_of_lt
    apply Nat.sqrt_lt'.2
    calc s ≤ 564*(b+1) := size
         _ ≤ 576*(b+1) := by omega
         _ < 576*((b+1).sqrt+1)^2 := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_sqrt' (b+1)) (by decide)
         _ = _ := by ring
  let logs := (1+Nat.clog 2 s)^4
  change (3+3*s)*((s^2*(s.sqrt+1))*(1280000000*logs))≤_
  have factor := Nat.mul_le_mul (Nat.pow_le_pow_left size 2) root
  have all := Nat.mul_le_mul head (Nat.mul_le_mul_right (1280000000*logs) factor)
  exact all.trans_eq (by change _=rateConstant*BridgeTreeCredit.budget b*logs; unfold rateConstant BridgeTreeCredit.budget;ring)

/-- A single external size bounds every restored parent row. Even when
the opposite shore is much larger, this term is proportional to the actual
capacity of the solved shore. -/
theorem budget_le (G : Network n m) (b V : ℕ) (vertices : G.nV+1≤V)
    (terminals : n+m+2≤V) (edges : G.nE+1≤V) (within : b+1≤V) :
    budget G b ≤ rateConstant*BridgeTreeCredit.budget b*(1+Nat.clog 2 (squareScope b))^4+
      640*(b+1)*V^2 := by
  have square := local_square_price b
  have vv : 1≤V := by omega
  have line : V≤V^2 := by simpa only [pow_two] using Nat.le_mul_of_pos_right V vv
  have bulk : (b+1)^2≤(b+1)*V := by simpa only [pow_two] using Nat.mul_le_mul_left (b+1) within
  have carry : (b+1)*V≤(b+1)*V^2 := Nat.mul_le_mul_left (b+1) line
  have base : V≤(b+1)*V := Nat.le_mul_of_pos_left _ (by omega)
  have old := Nat.mul_le_mul_left b (Nat.pow_le_pow_left vertices 2)
  have arity := Nat.mul_le_mul_right (b+1) terminals
  unfold budget
  nlinarith only [square,bulk,carry,base,old,arity,edges,within,line,vv,Nat.zero_le b,
    Nat.zero_le (b*V),Nat.zero_le (b*V^2),Nat.zero_le (b*G.nV)]

/-- Small-shore row restoration uses the weighted parent charge, while a
rich large shore can pay the same work from its own terminal budget. -/
theorem restore_pair {small large parent slots C : ℕ} (order : small≤large)
    (split : small+large+1=parent) (width : slots≤C*(parent+1)) :
    (small+1)*slots^2≤C^2*((small+1)*BridgeTreeCredit.localPrice parent) ∧
    (large+1)*slots^2≤4*C^2*BridgeTreeCredit.budget large := by
  have smallSquare := Nat.pow_le_pow_left width 2
  have big : slots≤(2*C)*(large+1) := width.trans (by
    calc C*(parent+1) ≤ C*(2*(large+1)) := Nat.mul_le_mul_left _ (by omega)
         _ = _ := by ring)
  have bigSquare := Nat.pow_le_pow_left big 2
  constructor
  · have le : (parent+1)^2≤BridgeTreeCredit.localPrice parent :=
      Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ _)
    calc
      _ ≤ (small+1)*(C*(parent+1))^2 := Nat.mul_le_mul_left _ smallSquare
      _ = C^2*((small+1)*(parent+1)^2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ le)
  · have le : (large+1)^3≤BridgeTreeCredit.budget large :=
      Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ _)
    calc
      _ ≤ (large+1)*((2*C)*(large+1))^2 := Nat.mul_le_mul_left _ bigSquare
      _ = 4*C^2*(large+1)^3 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ le

end Multiflow.DoubleClique.Island.BridgeRichCompact
