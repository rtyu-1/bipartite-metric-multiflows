import Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedLeafWork
import Multiflow.Complexity.Recursion.DoubleCliqueMixedRichDebit

/-! A rich shore is charged at its own capacity. Route restoration on
the smaller shore is divided between the shore and its parent. -/
namespace Multiflow.DoubleClique.Island.RoundedRichBridge

open BridgeRichCompact (squareScope)
variable {n m : ℕ}

def rateConstant := 1700*564^2*24*(100000000128*2048)

theorem local_square_price (b : ℕ) :
    (3+3*squareScope b)*RoundedLeafWork.rate (squareScope b) ≤
      rateConstant * BridgeTreeCredit.budget b * (1+Nat.clog 2 (squareScope b))^6 := by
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
  let logs := (1+Nat.clog 2 s)^6
  have factor := Nat.mul_le_mul (Nat.pow_le_pow_left size 2) root
  have all := Nat.mul_le_mul head (Nat.mul_le_mul_right ((100000000128*2048)*logs) factor)
  calc
    _ = (3+3*s)*((s^2*(s.sqrt+1))*((100000000128*2048)*logs)) := by unfold RoundedLeafWork.rate logs; ring
    _ ≤ _ := all.trans_eq (by change _=rateConstant*BridgeTreeCredit.budget b*logs; unfold rateConstant BridgeTreeCredit.budget;ring)

/-- A single external size bounds every restored parent row. Even when
the opposite shore is much larger, this term is proportional to the actual
capacity of the solved shore. -/
theorem budget_le (G : Network n m) (b V : ℕ) (vertices : G.nV+1≤V)
    (terminals : n+m+2≤V) (edges : G.nE+1≤V) (within : b+1≤V) :
    roundedBudget G b ≤ rateConstant*BridgeTreeCredit.budget b*(1+Nat.clog 2 (squareScope b))^6+
      640*(b+1)*V^2 := by
  have square := local_square_price b
  have vv : 1≤V := by omega
  have line : V≤V^2 := by simpa only [pow_two] using Nat.le_mul_of_pos_right V vv
  have bulk : (b+1)^2≤(b+1)*V := by simpa only [pow_two] using Nat.mul_le_mul_left (b+1) within
  have carry : (b+1)*V≤(b+1)*V^2 := Nat.mul_le_mul_left (b+1) line
  have base : V≤(b+1)*V := Nat.le_mul_of_pos_left _ (by omega)
  have old := Nat.mul_le_mul_left b (Nat.pow_le_pow_left vertices 2)
  have arity := Nat.mul_le_mul_right (b+1) terminals
  unfold roundedBudget
  nlinarith only [square,bulk,carry,base,old,arity,edges,within,line,vv,Nat.zero_le b,
    Nat.zero_le (b*V),Nat.zero_le (b*V^2),Nat.zero_le (b*G.nV)]


end Multiflow.DoubleClique.Island.RoundedRichBridge

namespace Multiflow.DoubleClique.Island.MixedTreeCredit
open BridgeTreeCredit BridgeMassOrder BridgeRepair BridgeRouting
open private budget_mono from Multiflow.Complexity.Recursion.DoubleCliqueMixedRichDebit
variable {n m : ℕ} {G : Network n m}

def roundedRichFactor (b : ℕ) :=
  RoundedRichBridge.rateConstant*(1+Nat.clog 2 (BridgeRichCompact.squareScope b))^6

theorem rounded_rich_pair (pn : 0<n) (c : Fin G.nE→ℕ) (nd : NoSleeves.NoDirect c)
    (cut : BridgeBatchSearch.Cut G) (one : ∀ j,c j=1) (slots C : ℕ)
    (vertices : G.nV+1≤slots) (terminals : n+m+2≤slots) (edges : G.nE+1≤slots)
    (width : slots≤C*(score G c+1)) :
    let g := first (scores c cut.edge cut.side).value
    let b := score G c
    let s := shoreScore c cut g
    let t := shoreScore c cut (!g)
    RoundedRichBridge.roundedBudget G (bank c cut g)≤roundedRichFactor b*budget s+(640*C^2)*((s+1)*localPrice b) ∧
    RoundedRichBridge.roundedBudget G (bank c cut (!g))≤(roundedRichFactor b+2560*C^2)*budget t := by
  let g := first (scores c cut.edge cut.side).value
  let b := score G c
  let s := shoreScore c cut g
  let t := shoreScore c cut (!g)
  have sorted : s≤t ∧ s+t+1=b := physical_split pn c nd cut (one _)
  have price := BridgeRichCompact.restore_pair sorted.1 sorted.2 width
  have basic (a : Bool) (child : shoreScore c cut a≤b) :
      RoundedRichBridge.roundedBudget G (bank c cut a)≤roundedRichFactor b*budget (shoreScore c cut a)+640*((shoreScore c cut a+1)*slots^2) := by
    let d := bank c cut a
    have fit : d+1≤shoreScore c cut a := bank_score pn c cut a
    have edge (j : Fin G.nE) : bankCapacity c cut.edge cut.side a j≤1 := by
      unfold bankCapacity;split <;> simp [one]
    have total : d≤G.nE := (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => edge j)).trans_eq (by simp)
    have h := RoundedRichBridge.budget_le G d slots vertices terminals edges (by omega)
    have hlog : (1+Nat.clog 2 (BridgeRichCompact.squareScope d))^6≤(1+Nat.clog 2 (BridgeRichCompact.squareScope b))^6 :=
      Nat.pow_le_pow_left (Nat.add_le_add_left (Nat.clog_mono_right 2 (by unfold BridgeRichCompact.squareScope;omega)) 1) 6
    have square := Nat.mul_le_mul (Nat.mul_le_mul_left RoundedRichBridge.rateConstant
      (budget_mono (show d≤shoreScore c cut a by omega))) hlog
    have read := Nat.mul_le_mul_right (slots^2) (show d+1≤shoreScore c cut a+1 by omega)
    exact h.trans (by unfold roundedRichFactor;nlinarith only [square,read])
  have small := basic g (show s≤b by omega)
  have large := basic (!g) (show t≤b by omega)
  change RoundedRichBridge.roundedBudget G (bank c cut g)≤roundedRichFactor b*budget s+(640*C^2)*((s+1)*localPrice b) ∧
    RoundedRichBridge.roundedBudget G (bank c cut (!g))≤(roundedRichFactor b+2560*C^2)*budget t
  change RoundedRichBridge.roundedBudget G (bank c cut g)≤roundedRichFactor b*budget s+640*((s+1)*slots^2) at small
  change RoundedRichBridge.roundedBudget G (bank c cut (!g))≤roundedRichFactor b*budget t+640*((t+1)*slots^2) at large
  exact ⟨by nlinarith only [small,price.1],by nlinarith only [large,price.2]⟩

end Multiflow.DoubleClique.Island.MixedTreeCredit
