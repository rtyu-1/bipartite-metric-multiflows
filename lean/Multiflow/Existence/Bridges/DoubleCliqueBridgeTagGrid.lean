import Multiflow.Existence.Bridges.DoubleCliqueBridgeTagPrice

/-! One free target of a common color on each bank of a bridge gives
an Eulerian tagged instance of strictly smaller ordinary mass, with an
actual saturated half-integral stock. -/
namespace Multiflow.DoubleClique.Island
noncomputable section
open scoped Classical
open private skipEdge from Multiflow.Center.Matchings.DoubleCliqueCenterTopologyLeafPins
open private price_expand from Multiflow.Existence.Splitting.DoubleCliqueSleeveRigidity
variable {n m : ℕ} (B : UniqueCenterFailure n m)

private theorem corner_formula (e : Fin B.G.nE) (red : Bool → Fin n) (blue : Bool → Fin m)
    (b : Bool) (f : Pinned (tagNetwork e red blue)) :
    pinnedCost (cornerCapacity B.c e b) f = pinnedCost (skipEdge B e) (show Pinned B.G from f) +
      gateFee (f.val (B.G.edge e).1) (tagRoot red blue false (!b)) +
      gateFee (f.val (B.G.edge e).2) (tagRoot red blue true (!b)) := by
  rw [← taggedPrice_corner,price_expand]
  have old : (∑ j, lengthOf (G := B.G) f.val j * (if j=e then 0 else (B.c j : ℝ))) =
      pinnedCost (skipEdge B e) (show Pinned B.G from f) := by
    unfold pinnedCost dualCost
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : j=e <;> simp [h,skipEdge]
  rw [old]
  cases b <;> simp [tagRoot] <;> ring

theorem UniqueCenterFailure.bridge_tag_grid (dual : ∀ H : Network n m, PinnedDuality H) (e : Fin B.G.nE)
    (oe : IsOrdinaryEdge B.G e) (side : Fin B.G.nV → Bool)
    (across : side (B.G.edge e).1 ≠ side (B.G.edge e).2) (closed : ∀ j, j ≠ e → IsOrdinaryEdge B.G j →
      side (B.G.edge j).1=side (B.G.edge j).2) (red : Bool → Fin n) (blue : Bool → Fin m)
    (color : Bool) (free : ∀ b, ¬ GateTight B e (gateVertex e b) (natural (tagRoot red blue b (!color)))) :
    ∃ F : Stock (tagNetwork e red blue), Optimal _ (cornerCapacity B.c e color) F ∧ OnGrid 2 F ∧
      terminalCeiling B.G B.c + 2 ≤ value F := by
  let H := tagNetwork e red blue
  let d := cornerCapacity B.c e color
  have decr := corner_ordinary_mass B.c e oe red blue color
  rw [B.one] at decr
  have lt : ordinaryMass H d < ordinaryMass B.G B.c := by dsimp [H,d]; omega
  obtain ⟨S,opt,grid⟩ := B.smallerMass H d (unitFour_corner B.c e (B.one e) red blue color B.normal) lt
  obtain ⟨J,f,nn,cap,eq⟩ := dual H (fun j => (d j : ℝ)) (fun j => Nat.cast_nonneg _)
  have best := opt.2 J ⟨nn,cap⟩
  change value J = pinnedCost (cornerCapacity B.c e color) f at eq
  rw [corner_formula] at eq
  have cost := B.bridge_two_fees (dual B.G) e oe side across closed (show Pinned B.G from f)
    _ _ (free false) (free true)
  exact ⟨S,opt,grid,cost.trans (eq.symm.le.trans best)⟩

private theorem corner_terminal_degree {G : Network n m} (c : Fin G.nE → ℕ) (e : Fin G.nE)
    (oe : IsOrdinaryEdge G e) (red : Bool → Fin n) (blue : Bool → Fin m) (b : Bool) (t : Terminal n m) :
    degree (tagNetwork e red blue) (cornerCapacity c e b) (G.terminal t) = degree G c (G.terminal t) +
      (if tagRoot red blue false (!b)=t then 1 else 0) + (if tagRoot red blue true (!b)=t then 1 else 0) := by
  have old (j : Fin G.nE) :
      (if (G.edge j).1 = G.terminal t then (if j=e then 0 else c j) else 0) +
      (if (G.edge j).2 = G.terminal t then (if j=e then 0 else c j) else 0) =
      (if (G.edge j).1 = G.terminal t then c j else 0) + (if (G.edge j).2 = G.terminal t then c j else 0) := by
    by_cases hit : j=e
    · simp [hit,oe.1 t,oe.2 t]
    · simp [hit]
  unfold degree
  simp only [tagNetwork]
  rw [Fin.sum_univ_add]
  simp only [cornerCapacity,Fin.addCases_left,Fin.addCases_right]
  simp_rw [old]
  cases b <;> simp [Fin.sum_univ_four,tagPair,tagRoot,oe.1 t,oe.2 t,G.terminal_injective.eq_iff,add_assoc]

theorem corner_terminalCeiling {G : Network n m} (c : Fin G.nE → ℕ) (e : Fin G.nE)
    (oe : IsOrdinaryEdge G e) (red : Bool → Fin n) (blue : Bool → Fin m) (b : Bool) :
    terminalCeiling (tagNetwork e red blue) (cornerCapacity c e b) = terminalCeiling G c + 2 := by
  classical
  unfold terminalCeiling
  change (∑ t : Terminal n m, (degree (tagNetwork e red blue) (cornerCapacity c e b) (G.terminal t) : ℝ)) = _
  simp_rw [corner_terminal_degree c e oe red blue b]
  simp only [Nat.cast_add,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,Finset.sum_add_distrib]
  simp
  <;> ring

theorem UniqueCenterFailure.bridge_tag_saturated (dual : ∀ H : Network n m, PinnedDuality H) (e : Fin B.G.nE)
    (oe : IsOrdinaryEdge B.G e) (side : Fin B.G.nV → Bool)
    (across : side (B.G.edge e).1 ≠ side (B.G.edge e).2) (closed : ∀ j, j ≠ e → IsOrdinaryEdge B.G j →
      side (B.G.edge j).1=side (B.G.edge j).2) (red : Bool → Fin n) (blue : Bool → Fin m)
    (color : Bool) (free : ∀ b, ¬ GateTight B e (gateVertex e b) (natural (tagRoot red blue b (!color)))) :
    ∃ F : Stock (tagNetwork e red blue), Feasible _ (cornerCapacity B.c e color) F ∧ OnGrid 2 F ∧
      SaturatedPairing _ (cornerCapacity B.c e color) F := by
  obtain ⟨F,opt,grid,top⟩ := B.bridge_tag_grid dual e oe side across closed red blue color free
  refine ⟨F,opt.1,grid,(ceiling_iff_saturated opt.1).mp (le_antisymm (value_le_ceiling opt.1) ?_)⟩
  rwa [corner_terminalCeiling B.c e oe]

end
end Multiflow.DoubleClique.Island
