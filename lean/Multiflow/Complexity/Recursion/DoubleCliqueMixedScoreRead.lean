import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeMassOrder

/-! A cache of vertex owners gives the additive bridge score of an all-one
connected input without rechecking its terminal names for every edge. -/
namespace Multiflow.DoubleClique.Island.MixedScoreRead
open AlgorithmArithmeticSparse OptimizedPricing.SparseNewton.Prepared
open private ordinary_none from Multiflow.Algorithm.Bridges.DoubleCliqueBridgeMassOrder
variable {n m : ℕ}

def run (G : Network n m) : Work Nat :=
  let tab := ownerTable G
  let count := ∑j : Fin G.nE,
    if tab.value[(G.edge j).1.val].isNone && tab.value[(G.edge j).2.val].isNone then 1 else 0
  ⟨2*count+G.nE,tab.ops+8*G.nE+2⟩

theorem correct (G : Network n m) (c : Fin G.nE→ℕ) (one : ∀j,c j=1) :
    (run G).value=BridgeMassOrder.score G c := by
  classical
  unfold run BridgeMassOrder.score ordinaryMass
  change 2*(∑j : Fin G.nE,if (owners G)[(G.edge j).1.val].isNone && (owners G)[(G.edge j).2.val].isNone then 1 else 0)+G.nE=_
  simp only [one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.mul_one]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  have ok : ((owners G)[(G.edge j).1.val].isNone && (owners G)[(G.edge j).2.val].isNone)=true ↔ IsOrdinaryEdge G j := by
    simp only [Bool.and_eq_true,ordinary_none,IsOrdinaryEdge,CutParity.Ordinary]
  by_cases h : IsOrdinaryEdge G j
  · simp only [if_pos h,if_pos (ok.mpr h)]
  · simp only [if_neg h,if_neg (fun k => h (ok.mp k))]

theorem bound (G : Network n m) (D : ℕ) (room : 1+G.nV+G.nE≤D) : (run G).ops≤12*D^2 := by
  have terms : n+m≤G.nV := by simpa [Terminal] using Fintype.card_le_of_injective G.terminal G.terminal_injective
  have own := (owner_table_ops G).trans (Nat.mul_le_mul (show G.nV≤D by omega) (show n+m≤D by omega))
  have pos : 1≤D := by omega
  have h : D≤D^2 := by simpa using Nat.pow_le_pow_right pos (by decide : 1≤2)
  change (ownerTable G).ops+8*G.nE+2≤12*D^2
  nlinarith only [own,room,pos,h,Nat.zero_le G.nV]

end Multiflow.DoubleClique.Island.MixedScoreRead
