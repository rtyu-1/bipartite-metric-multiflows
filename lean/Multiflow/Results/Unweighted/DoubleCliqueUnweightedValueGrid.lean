import Multiflow.Results.Unweighted.DoubleCliqueHiraiDiscreteDual
import Multiflow.Results.Unweighted.DoubleCliqueHiraiPriceParity

/-! The value of an unweighted optimal packing on two disjoint cliques is a
half integer on inner-Eulerian supplies and a quarter integer on arbitrary
integer supplies. The grid here concerns the total amount of the packing. -/
namespace Multiflow.DoubleClique

namespace HiraiRegions
open private adjacent reaches_center from Multiflow.Results.Unweighted.DoubleCliqueHiraiRegions
open private HiraiGeometry.incident from Multiflow.Results.Unweighted.DoubleCliqueHiraiGeometry
variable {n m : ℕ} {G : Network n m}

/-- The pair midpoints are the odd side of the first complex's leg graph. -/
def oddSide : Node n m → Bool
  | .core (.mid ..) => true
  | _ => false

private theorem adjacent_flip {u v : Node n m} (h : (graph n m).Adj u v) :
    oddSide u = !(oddSide v) := by
  cases u with
  | core u =>
    cases v with
    | core v => cases u <;> cases v <;> simp_all [graph,adjacent,HiraiGeometry.graph,HiraiGeometry.incident,oddSide]
    | tip a b =>
      change u = .mid a b at h
      subst u
      rfl
  | tip a b =>
    cases v with
    | core v =>
      change v = .mid a b at h
      subst v
      rfl
    | tip _ _ => exact False.elim h

private theorem pin_even {s : Terminal n m} {u : Node n m} (pin : region s u) : oddSide u = false := by
  cases u with
  | core u => cases u <;> simp_all [oddSide,region]
  | tip a b => rfl

private theorem walk_parity {u v : Node n m} (w : (graph n m).Walk u v) :
    w.length % 2 = if oddSide u = oddSide v then 0 else 1 := by
  induction w with
  | nil => simp
  | @cons u v z leg w ih =>
    have flip := adjacent_flip leg
    cases a : oddSide u <;> cases b : oddSide v <;> cases d : oddSide z <;>
      simp_all only [Bool.not_false,Bool.not_true,↓reduceIte,Bool.false_eq_true,Bool.true_eq_false,
        SimpleGraph.Walk.length_cons] <;> omega

theorem distance_parity (hn : 0<n) (hm : 0<m) (u v : Node n m) :
    (graph n m).dist u v % 2 = if oddSide u = oddSide v then 0 else 1 := by
  have connected := (reaches_center hn hm u).trans (reaches_center hn hm v).symm
  obtain ⟨w,hw⟩ := connected.exists_walk_length_eq_dist
  simpa [hw] using walk_parity w

theorem price_even (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (eu : InnerEuler G c)
    (ρ : Fin G.nV → Node n m) (pins : ∀ t, region t (ρ (G.terminal t))) :
    ∃ z : ℕ, dualCost G c (legLength G ρ) = 2 * (z : ℝ) := by
  let d (e : Fin G.nE) := (graph n m).dist (ρ (G.edge e).1) (ρ (G.edge e).2)
  obtain ⟨z,eq⟩ := CutParity.even_price_of_cut c eu (oddSide ∘ ρ) (fun t => pin_even (pins t))
      d (fun e => distance_parity hn hm _ _)
  refine ⟨z,?_⟩
  dsimp only [dualCost,legLength]
  exact_mod_cast eq

end HiraiRegions

namespace SameColourPacking
open private padded padded_all padded_mass padded_valid from Multiflow.Results.Unweighted.DoubleCliqueUnweightedPacking
variable {n m : ℕ} {G : Network n m}

/-- An attained global maximum whose total mass is an integer multiple of
the reciprocal of the indicated denominator. -/
def ValueGridMaximum (G : Network n m) (c : Fin G.nE → ℕ) (k : ℕ) : Prop :=
  ∃ F : Packing G, Valid c F ∧ (∀ H : Packing G, Valid c H → mass H ≤ mass F) ∧
    ∃ z : ℕ, (k : ℝ) * mass F = z

private theorem positive_grids (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE → ℕ) :
    ValueGridMaximum G c 4 ∧ (InnerEuler G c → ValueGridMaximum G c 2) := by
  obtain ⟨F,ρ,valid,pins,best,equality⟩ := HiraiStar.first_complex_duality hn hm G c
  constructor
  · let z := ∑ e, (HiraiRegions.graph n m).dist (ρ (G.edge e).1) (ρ (G.edge e).2) * c e
    refine ⟨F,valid,best,z,?_⟩
    have cost : dualCost G c (HiraiRegions.legLength G ρ) = (z : ℝ) := by
      simp [dualCost,HiraiRegions.legLength,z]
    exact equality.trans cost
  · intro eu
    obtain ⟨z,cost⟩ := HiraiRegions.price_even hn hm c eu ρ pins
    refine ⟨F,valid,best,z,?_⟩
    change 2 * mass F = (z : ℝ)
    linarith

private theorem unpad_value {p q k : ℕ} (D : Padding G p q) (c : Fin G.nE → ℕ)
    (on_grid : ValueGridMaximum D.network c k) : ValueGridMaximum G c k := by
  obtain ⟨Q,valid,best,z,eq⟩ := on_grid
  obtain ⟨F,rfl⟩ := padded_all D Q
  refine ⟨F,(padded_valid D c F).1 valid,fun H hv => ?_,z,?_⟩
  · simpa only [padded_mass] using best (padded D H) ((padded_valid D c H).2 hv)
  · simpa only [padded_mass] using eq

/-- For arbitrary part sizes, including an empty clique, isolated padding
gives the same physical packing problem and preserves inner Eulerianity. -/
theorem optimal_value_grids (G : Network n m) (c : Fin G.nE → ℕ) :
    ValueGridMaximum G c 4 ∧ (InnerEuler G c → ValueGridMaximum G c 2) := by
  let A := addLeft G
  let B := swapParts A.network
  let C := addLeft B.network
  have grids := positive_grids (Nat.succ_pos m) (Nat.succ_pos n) C.network c
  have project {k : ℕ} (grid : ValueGridMaximum C.network c k) : ValueGridMaximum G c k :=
    unpad_value A c (unpad_value B c (unpad_value C c grid))
  exact ⟨project grids.1,fun eu => project (grids.2 (C.innerEuler c (B.innerEuler c (A.innerEuler c eu))))⟩

theorem euler_value_halfIntegral (G : Network n m) (c : Fin G.nE → ℕ) (eu : InnerEuler G c) :
    ValueGridMaximum G c 2 := (optimal_value_grids G c).2 eu

theorem general_value_quarterIntegral (G : Network n m) (c : Fin G.nE → ℕ) :
    ValueGridMaximum G c 4 := (optimal_value_grids G c).1

/-- A different optimizer has the same mass and satisfies the same numerical bound. -/
theorem ValueGridMaximum.at_optimum {c : Fin G.nE → ℕ} {k : ℕ} (grid : ValueGridMaximum G c k)
    (F : Packing G) (valid : Valid c F) (best : ∀ H, Valid c H → mass H ≤ mass F) :
    ∃ z : ℕ, (k : ℝ) * mass F = z := by
  obtain ⟨Q,qv,qb,z,qg⟩ := grid
  rw [le_antisymm (qb F valid) (best Q qv)]
  exact ⟨z,qg⟩

end SameColourPacking
end Multiflow.DoubleClique
