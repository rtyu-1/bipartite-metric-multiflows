import Multiflow.Existence.Splitting.DoubleCliqueJointCornerBounds
import Multiflow.Center.SplitPrices.DoubleCliquePriceFourPairedGates

variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.PriceFour
noncomputable section
variable {n m : ℕ} {B : CenterCase n m centerOrigin} {e : Fin B.G.nE}

/-- The two choices of the ordinary corner leg are independent across the
physical endpoints. All three half-capacity bounds hold in one stock. -/
theorem PairedGates.joint_half_stock (P : PairedGates B e) (dual : ∀ H : Network n m, PinnedDuality H)
    (oe : IsOrdinaryEdge B.G e) (f : Pinned B.G) (slack : pinnedCost B.c f=terminalCeiling B.G B.c+1)
    (four : price f e=4) (pick : Bool → Bool) :
    ∃ F : Stock B.G, Feasible B.G B.c F ∧ SaturatedPairing B.G B.c F ∧
      load F e ≤ 1/2 ∧ ∀ b, load F (P.leg b (pick b)) ≤ 1/2 := by
  let k (b j : Bool) : Bool := if j then !(pick b) else pick b
  let l (b j : Bool) := P.leg b (k b j)
  have cover b (v : Bool) : ∃ j, k b j = v := by
    by_cases h : pick b = v
    · exact ⟨false,h⟩
    · exact ⟨true,by change (!(pick b)) = v; cases eq : pick b <;> cases v <;> simp_all⟩
  obtain ⟨F,valid,sat,half,h0,h1⟩ := joint_half_of_prefixes B (dual _) e oe l
    (fun b j => P.away b (k b j)) (fun b j => P.ordinary b (k b j))
    (fun g hg pg b j => P.zero dual g hg pg b (k b j)) f slack four
    (fun F g valid sat half loose fg gg => by
      obtain ⟨α,β,sum,left,right⟩ := P.prefix_budget dual f g F slack four valid sat half
        (fun b v => by obtain ⟨j,eq⟩ := cover b v; exact eq ▸ loose b j) fg gg
      exact ⟨α,β,sum,fun j => left (k false j),fun j => right (k true j)⟩)
  exact ⟨F,valid,sat,half,fun b => by cases b; exact h0; exact h1⟩

end
end Multiflow.DoubleClique.Island.PriceFour
