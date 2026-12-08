import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeBankLedger

/-! Every tight root on a bank has the same color. The classifier lists
each terminal once, so its first two entries determine the rich case. -/
namespace Multiflow.DoubleClique.Island.BridgeBankLedger
open BridgeRouting EdgePriceQuery
open private roots from Multiflow.Algorithm.Bridges.DoubleCliqueGateQuery
variable {n m : ℕ} {G : Network n m}

def firstPair : List (Terminal n m) → Option (Terminal n m × Terminal n m)
  | x::y::_ => some (x,y)
  | _ => none

theorem distinct (c : Fin G.nE→ℕ) : (measure G c).value.2.Nodup := by
  have h : (roots n m).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨(List.nodup_finRange _).map Sum.inl_injective,(List.nodup_finRange _).map Sum.inr_injective,?_⟩
    intro v hv
    simp only [List.mem_map] at hv ⊢
    obtain ⟨a,_,rfl⟩ := hv
    rintro ⟨b,_,eq⟩
    cases eq
  exact h.filter _

theorem firstPair_eq (l : List (Terminal n m)) (unique : l.Nodup)
    (color : ∀a∈l,∀b∈l,a.isLeft=b.isLeft) : firstPair l=pair? l := by
  match l with
  | [] => rfl
  | [a] =>
    cases a <;> simp [firstPair,pair?,dist]
  | a::b::tail =>
    have diff : a≠b := fun eq => (List.nodup_cons.mp unique).1 (eq ▸ List.mem_cons_self)
    have mono := color a List.mem_cons_self b (by simp)
    have apart : dist a b=2 := by cases a <;> cases b <;> simp_all [dist]
    have zero : dist a a=0 := by cases a <;> simp [dist]
    simp [firstPair,pair?,zero,apart]

end Multiflow.DoubleClique.Island.BridgeBankLedger
