import Multiflow.Complexity.Recursion.DoubleCliqueMixedBridgeDebit
import Multiflow.Complexity.Recursion.DoubleCliqueBridgeRichRate

/-! The two-pole branch pays its square at the active shore size.
The sparse shore uses the parent's bridge allowance for restoring rows,
while the large shore can absorb restoration in its own terminal budget. -/
namespace Multiflow.DoubleClique.Island.MixedTreeCredit
open BridgeTreeCredit BridgeMassOrder BridgeRepair BridgeRouting
variable {n m : ℕ} {G : Network n m}

def bank (c : Fin G.nE→ℕ) (cut : BridgeBatchSearch.Cut G) (g : Bool) :=
  ∑j,bankCapacity c cut.edge cut.side g j

theorem bank_score (pn : 0<n) (c : Fin G.nE→ℕ) (cut : BridgeBatchSearch.Cut G) (g : Bool) :
    bank c cut g+1≤shoreScore c cut g := by
  let t : Terminal n m := .inl ⟨0,pn⟩
  rw [shore_score_eq c cut g t]
  unfold score
  rw [child_total]
  exact Nat.le_add_left _ _

def richFactor (b : ℕ) :=
  BridgeRichCompact.rateConstant*(1+Nat.clog 2 (BridgeRichCompact.squareScope b))^4

private theorem budget_mono {a b : ℕ} (h : a≤b) : budget a≤budget b :=
  Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.succ_le_succ h) 3)
    (Nat.add_le_add_right (Nat.sqrt_le_sqrt (Nat.succ_le_succ h)) 1)

theorem rich_pair (pn : 0<n) (c : Fin G.nE→ℕ) (nd : NoSleeves.NoDirect c)
    (cut : BridgeBatchSearch.Cut G) (one : ∀ j,c j=1) (slots C : ℕ)
    (vertices : G.nV+1≤slots) (terminals : n+m+2≤slots) (edges : G.nE+1≤slots)
    (width : slots≤C*(score G c+1)) :
    let g := first (scores c cut.edge cut.side).value
    let b := score G c
    let s := shoreScore c cut g
    let t := shoreScore c cut (!g)
    BridgeRichCompact.budget G (bank c cut g)≤richFactor b*budget s+(640*C^2)*((s+1)*localPrice b) ∧
    BridgeRichCompact.budget G (bank c cut (!g))≤(richFactor b+2560*C^2)*budget t := by
  let g := first (scores c cut.edge cut.side).value
  let b := score G c
  let s := shoreScore c cut g
  let t := shoreScore c cut (!g)
  have sorted : s≤t ∧ s+t+1=b := physical_split pn c nd cut (one _)
  have price := BridgeRichCompact.restore_pair sorted.1 sorted.2 width
  have basic (a : Bool) (child : shoreScore c cut a≤b) :
      BridgeRichCompact.budget G (bank c cut a)≤richFactor b*budget (shoreScore c cut a)+640*((shoreScore c cut a+1)*slots^2) := by
    let d := bank c cut a
    have fit : d+1≤shoreScore c cut a := bank_score pn c cut a
    have edge (j : Fin G.nE) : bankCapacity c cut.edge cut.side a j≤1 := by
      unfold bankCapacity;split <;> simp [one]
    have total : d≤G.nE := (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => edge j)).trans_eq (by simp)
    have h := BridgeRichCompact.budget_le G d slots vertices terminals edges (by omega)
    have hlog : (1+Nat.clog 2 (BridgeRichCompact.squareScope d))^4≤(1+Nat.clog 2 (BridgeRichCompact.squareScope b))^4 :=
      Nat.pow_le_pow_left (Nat.add_le_add_left (Nat.clog_mono_right 2 (by unfold BridgeRichCompact.squareScope;omega)) 1) 4
    have square := Nat.mul_le_mul (Nat.mul_le_mul_left BridgeRichCompact.rateConstant
      (budget_mono (show d≤shoreScore c cut a by omega))) hlog
    have read := Nat.mul_le_mul_right (slots^2) (show d+1≤shoreScore c cut a+1 by omega)
    exact h.trans (by unfold richFactor;nlinarith only [square,read])
  have small := basic g (show s≤b by omega)
  have large := basic (!g) (show t≤b by omega)
  change BridgeRichCompact.budget G (bank c cut g)≤richFactor b*budget s+(640*C^2)*((s+1)*localPrice b) ∧
    BridgeRichCompact.budget G (bank c cut (!g))≤(richFactor b+2560*C^2)*budget t
  change BridgeRichCompact.budget G (bank c cut g)≤richFactor b*budget s+640*((s+1)*slots^2) at small
  change BridgeRichCompact.budget G (bank c cut (!g))≤richFactor b*budget t+640*((t+1)*slots^2) at large
  exact ⟨by nlinarith only [small,price.1],by nlinarith only [large,price.2]⟩

end Multiflow.DoubleClique.Island.MixedTreeCredit
