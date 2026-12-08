import Multiflow.Complexity.Recursion.DoubleCliqueBridgeStepWork
import Multiflow.Complexity.Recursion.DoubleCliqueMixedTreeCredit

/-! Charge the concrete adaptive bridge step at its computed physical
shore scores and inherited queue lengths. Per-shore readbacks can either
use their local allowance or spend the parent's small-shore surplus. -/
namespace Multiflow.DoubleClique.Island.MixedTreeCredit
open AlgorithmArithmeticSparse BridgeTreeCredit BridgeMassOrder BridgeRepair BridgeSew BridgeRouting BridgePacketRead
variable {n m : ℕ} {G : Network n m}

def shoreScore (c : Fin G.nE→ℕ) (cut : BridgeBatchSearch.Cut G) (g : Bool) :=
  let w := (scores c cut.edge cut.side).value
  if g then w.2 else w.1

theorem shore_score_eq (c : Fin G.nE→ℕ) (cut : BridgeBatchSearch.Cut G) (g : Bool) (t : Terminal n m) :
    shoreScore c cut g = score (child G (gateVertex cut.edge g) t) (capacity c cut.edge cut.side (gateVertex cut.edge g) t) :=
  scores_eq c cut.edge cut.side cut.closed g t

theorem physical_split (hn : 0<n) (c : Fin G.nE→ℕ) (nd : NoSleeves.NoDirect c)
    (cut : BridgeBatchSearch.Cut G) (unit : c cut.edge=1) :
    let g := first (scores c cut.edge cut.side).value
    shoreScore c cut g≤shoreScore c cut (!g) ∧ shoreScore c cut g+shoreScore c cut (!g)+1=score G c := by
  let w := (scores c cut.edge cut.side).value
  let t : Terminal n m := .inl ⟨0,hn⟩
  have both := score_split c nd cut.edge unit cut.ordinary cut.side cut.separates cut.closed t t
  rw [←shore_score_eq c cut false t,←shore_score_eq c cut true t] at both
  refine ⟨first_le w,?_⟩
  change shoreScore c cut (first w)+shoreScore c cut (!(first w))+1=score G c
  cases a : first w <;> simp only [Bool.not_false,Bool.not_true]
  · exact both
  · rwa [Nat.add_comm (shoreScore _ _ true)]

theorem bridge_price {K Q b s t q l r f base x y : ℕ} (small : s≤t) (lost : s+t<b)
    (inherited : r≤q+f)
    (paid : base+3*x+y+(Q*(3*l+f))*localPrice b≤(K*(s+1))*localPrice b) :
    base+3*(potential K Q s l+x)+(potential K Q t r+y)≤potential K Q b q := by
  have price {u : ℕ} (h : u≤b) : localPrice u≤localPrice b :=
    Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : u+1≤b+1) 2)
      (Nat.add_le_add_right (Nat.sqrt_le_sqrt (by omega)) 1)
  have A := Nat.mul_le_mul_left K (step_weighted small lost)
  have B := Nat.mul_le_mul_left (Q*l) (price (show s≤b by omega))
  have C := Nat.mul_le_mul (Nat.mul_le_mul_left Q inherited) (price (show t≤b by omega))
  unfold potential
  nlinarith only [A,B,C,paid]

def overhead (G : Network n m) :=
  (G.nV*(n+m)+48*G.nE+4)+(BridgeFastStep.assemblyPrice G+6*BridgeFastStep.scalarPrice G)

/-- The premises for recursive work concern the very tagged table passed
to the arm reader, and include its work counter and the ensuing read.
The large-shore premise counts only the queue entries newly activated at
this bridge. -/
theorem ofCut_price (hn : 2≤n) (hm : 2≤m) (c : Fin G.nE→ℕ) (normal : UnitFour G c)
    (nd : NoSleeves.NoDirect c) (single : minimizers G c={SaturatedCenter.pin G})
    (one : ∀j,c j=1) (conn : NoSleeves.Connected c) (cut : BridgeBatchSearch.Cut G)
    (recur : ∀ (H : Network n m) (d : Fin H.nE→ℕ),UnitFour H d → (∀j,d j=1) →
      ordinaryMass H d<ordinaryMass G c → Work (Table H d))
    (K Q q fresh : ℕ) (pending extra : Bool→ℕ)
    (next : let g := first (scores c cut.edge cut.side).value; pending (!g)≤q+fresh)
    (localCharge : let g := first (scores c cut.edge cut.side).value
      overhead G+3*extra g+extra (!g)+(Q*(3*pending g+fresh))*localPrice (score G c)
        ≤(K*(shoreScore c cut g+1))*localPrice (score G c))
    (tagged : ∀ g t,let ans := BridgeCountCompact.tagged hn hm c normal one cut.edge cut.ordinary cut.side cut.separates cut.closed recur g t
      ans.ops+BridgeFastStep.childRead ans.value.val≤potential K Q (shoreScore c cut g) (pending g)+extra g)
    (rich : ∀ g,BridgeRichCompact.budget G (∑j,bankCapacity c cut.edge cut.side g j)
      ≤potential K Q (shoreScore c cut g) (pending g)+extra g) :
    (ofCut hn hm c normal nd single one conn cut recur).ops≤potential K Q (score G c) q := by
  let g := first (scores c cut.edge cut.side).value
  let lim (a : Bool) := potential K Q (shoreScore c cut a) (pending a)+extra a
  have run := ofCut_work hn hm c normal nd single one conn cut recur lim tagged rich
  have sizes := physical_split (by omega : 0<n) c nd cut (one _)
  have loss : shoreScore c cut g+shoreScore c cut (!g)<score G c := Nat.lt_of_succ_le sizes.2.le
  have sum := bridge_price sizes.1 loss next localCharge
  refine run.trans (le_trans ?_ sum)
  change _≤overhead G+3*lim g+lim (!g)
  dsimp only [overhead,g]
  omega

end Multiflow.DoubleClique.Island.MixedTreeCredit
