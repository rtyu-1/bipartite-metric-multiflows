import Multiflow.Existence.Bridges.DoubleCliqueBridgeShoreRounding
import Multiflow.Algorithm.PathRecovery.DoubleCliqueCornerPackets
import Multiflow.Center.Configuration.DoubleCliqueSaturatedCenterPrice

/-! A cut shore retains its old terminal routes and the two half-paths
formerly attached to a tag. All three contributions have a single
budget in physical edge traversals. -/
namespace Multiflow.DoubleClique.Island.BridgeSew
noncomputable section
open Sewing CornerPackets
variable {n m : ℕ} {G : Network n m}

structure ShoreData (G : Network n m) (c : Fin G.nE → ℕ) (v : Fin G.nV) (tag : Terminal n m) where
  plain : List (Route G)
  root : Bool → Terminal n m
  far : ∀ b, dist tag (root b) = 2
  arm : ∀ b, Walk G (G.terminal (root b)) v
  budget : ∀ e, bill plain e + (arm false).price (fun j => if j=e then 1 else 0) +
      (arm true).price (fun j => if j=e then 1 else 0) ≤ 2*c e
  reward : 2 * terminalCeiling G c ≤ (((plain.map score).sum : ℕ) : ℝ) + 2

theorem ShoreData.close {c : Fin G.nE → ℕ} {v tag} (S : ShoreData G c v tag)
    (ne : S.root false ≠ S.root true) : GridOpt G c 2 := by
  have far : dist (S.root false) (S.root true) = 2 := by
    have l := S.far false
    have r := S.far true
    generalize S.root false = a at ne l ⊢
    generalize S.root true = b at ne r ⊢
    cases tag <;> cases a <;> cases b <;> simp_all [dist]
  let w := (S.arm false).append (S.arm true).reverse
  obtain ⟨R,sub,pay⟩ := packet_of_walk w (fun e => w.price (fun j => if j=e then 1 else 0)) (fun _ => le_rfl)
  let f := SaturatedCenter.pin G
  apply gridOpt_of_unitPacket (by decide : 0 < 2) c (S.plain ++ R)
    (lengthOf f.val) (pinned_admissible f.val f.property)
  · intro e
    have eq : bill (S.plain ++ R) e = bill S.plain e + bill R e := by simp [bill,List.count_append]
    change bill (S.plain ++ R) e ≤ _
    rw [eq]
    exact (Nat.add_le_add_left (sub e) _).trans (by simpa [w,Walk.price_append,Walk.price_reverse,Nat.add_assoc] using S.budget e)
  · have up := SaturatedCenter.cost_le_ceiling (G := G) (c := c)
    change pinnedCost c f ≤ _ at up
    change 2 * pinnedCost c f ≤ (((((S.plain ++ R).map score).sum : ℕ)) : ℝ)
    simp only [List.map_append,List.sum_append,Nat.cast_add]
    have rr : (2 : ℝ) ≤ ((R.map score).sum : ℕ) := by exact_mod_cast far ▸ pay
    linarith [S.reward]

end
end Multiflow.DoubleClique.Island.BridgeSew
