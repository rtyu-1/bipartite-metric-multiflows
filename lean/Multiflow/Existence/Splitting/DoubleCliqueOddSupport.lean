import Multiflow.Algorithm.LineMetrics.DoubleCliqueLineFlow
import Multiflow.Model.Networks.ThreeTerminal

/-! At a zero-divergence vertex, the physical edges carrying an odd
integer flow have even degree. A loop contributes both its endpoints. -/
namespace Multiflow.DoubleClique.LineFlow

open Multiflow.ThreeTerminal
variable {n m : ℕ}

/-- Each physical edge carrying an odd signed flow occurs once, in index order. -/
def oddEdges (G : Network n m) (x : E G → ℤ) : List (E G) :=
  (List.finRange G.nE).filter (fun e => x e % 2 ≠ 0)

@[simp] theorem mem_oddEdges (G : Network n m) (x : E G → ℤ) (e : E G) :
    e ∈ oddEdges G x ↔ x e % 2 ≠ 0 := by simp [oddEdges]

theorem oddEdges_sublist (G : Network n m) (x : E G → ℤ) :
    (oddEdges G x).Sublist (List.finRange G.nE) := List.filter_sublist

theorem oddEdges_nodup (G : Network n m) (x : E G → ℤ) : (oddEdges G x).Nodup :=
  (List.nodup_finRange _).filter _

private theorem endpoint_parity {G : Network n m} (x : E G → ℤ) (v : V G)
    (endpt : E G → V G) (es : List (E G)) :
    ((((es.filter fun e => x e % 2 ≠ 0).map endpt).count v : ℤ) % 2) =
      (es.map fun e => if endpt e = v then x e else 0).sum % 2 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    by_cases h : x e % 2 = 0 <;> by_cases p : endpt e = v <;>
      simp [h,p,List.count_cons] at ih ⊢ <;> omega

/-- Both endpoint counts have the parity of their corresponding signed
flow sums, which agree when the divergence vanishes. -/
theorem oddEdges_even (G : Network n m) (x : E G → ℤ) (v : V G)
    (hb : divergence (fun e => (G.edge e).1) (fun e => (G.edge e).2) x v = 0) :
    Even ((((oddEdges G x).map fun e => (G.edge e).1) ++
      (oddEdges G x).map fun e => (G.edge e).2).count v) := by
  have endpoint (p : E G → V G) := endpoint_parity x v p (List.finRange _)
  simp only [← List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange] at endpoint
  have a := endpoint fun e => (G.edge e).1
  have b := endpoint fun e => (G.edge e).2
  unfold divergence at hb
  rw [Finset.sum_sub_distrib] at hb
  rw [sub_eq_zero.mp hb] at a
  have same := a.trans b.symm
  have eq : ((oddEdges G x).map (fun e => (G.edge e).1)).count v % 2 =
      ((oddEdges G x).map (fun e => (G.edge e).2)).count v % 2 := by
    exact_mod_cast same
  rw [List.count_append,Nat.even_iff,Nat.add_mod,eq,← Nat.two_mul,Nat.mul_mod_right]

end Multiflow.DoubleClique.LineFlow
