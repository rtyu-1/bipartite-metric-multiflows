import Multiflow.Existence.Bridges.DoubleCliqueBridgeShoreData
import Multiflow.Optimization.Pricing.DoubleCliqueEdgePriceQuery

/-! A returned physical pair bounds all tight gate labels of its own
color. Summing one minimizing pin's prices over the two open arms and
the already closed routes spends the same shore budget. -/
namespace Multiflow.DoubleClique.Island.BridgeArmSupport

open Sewing CornerPackets BridgeSew EdgePriceQuery
variable {n m : ℕ} {G : Network n m}

private theorem walk_bound (f : Pinned G) {u v} (p : Walk G u v) :
    siteDist (f.val u) (f.val v) ≤ p.price (edgeLength f) := by
  induction p with
  | nil => exact (siteDist_eq_zero _ _).mpr rfl |>.le
  | @cons u w v e join tail ih =>
    have h : siteDist (f.val u) (f.val w)=edgeLength f e := by
      rcases join with j|j
      · simp [edgeLength,j]
      · simp [edgeLength,j,siteDist_symm (f.val w) (f.val u)]
    exact (siteDist_triangle _ (f.val w) _).trans (h ▸ Nat.add_le_add_left ih _)

private theorem of_steps {u v : Fin G.nV} (xs : PhysicalSteps G) (h : G.WalksTo u xs v) :
    ∃ w : Walk G u v,w.steps=xs := by
  induction xs generalizing u with
  | nil => exact h ▸ ⟨.nil _,rfl⟩
  | cons a xs ih =>
    obtain ⟨w,hw⟩ := ih h.2
    exact ⟨.cons a.1 h.1 w,by simp [Walk.steps,hw]⟩

private theorem plain_bound (f : Pinned G) (P : List (Route G)) :
    2*(P.map score).sum ≤ ∑ j,CornerPackets.bill P j*edgeLength f j := by
  induction P with
  | nil => simp [CornerPackets.bill]
  | cons p P ih =>
    obtain ⟨w,hw⟩ := of_steps p.steps p.walksTo
    have h := walk_bound f w
    rw [f.property,f.property,natural_distance,price_by_edges,hw] at h
    have charge (j : Fin G.nE) : CornerPackets.bill (p::P) j =
        (p.steps.map Prod.fst).count j + CornerPackets.bill P j := by simp [CornerPackets.bill,List.count_append]
    simp only [List.map_cons,List.sum_cons,Nat.mul_add,charge,Nat.add_mul,Finset.sum_add_distrib]
    exact Nat.add_le_add h ih

/-- Measured in the original terminal metric, the two half-arms can spend
at most two units of distance to an arbitrary tight gate root. -/
theorem sum_le_two {c : Fin G.nE → ℕ} {w t} (S : ShoreData G c w t)
    (z : Terminal n m) (tight : ∃ f∈minimizers G c,f.val w=natural z) :
    dist (S.root false) z + dist (S.root true) z ≤ 2 := by
  obtain ⟨f,fm,atRoot⟩ := tight
  let fee := edgeLength f
  let toll (j e : Fin G.nE) := if e=j then 1 else 0
  let A (b : Bool) (j : Fin G.nE) := (S.arm b).price (toll j)
  have arm (b : Bool) : 2*dist (S.root b) z ≤ ∑ j,A b j*fee j := by
    have h := walk_bound f (S.arm b)
    rw [f.property,atRoot,natural_distance,price_by_edges] at h
    simpa only [A,toll,price_indicator,fee] using h
  have paid := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => Nat.mul_le_mul_right (fee j) (S.budget j))
  change ∑ j,(CornerPackets.bill S.plain j+A false j+A true j)*fee j ≤ ∑ j,(2*c j)*fee j at paid
  simp only [Nat.add_mul,Finset.sum_add_distrib,Nat.mul_assoc,←Finset.mul_sum] at paid
  change _ ≤ 2*EdgePriceQuery.bill c f at paid
  have plain := plain_bound f S.plain
  change 2*(S.plain.map score).sum ≤ ∑ j,CornerPackets.bill S.plain j*fee j at plain
  have total := Nat.add_le_add (Nat.add_le_add plain (arm false)) (arm true)
  have localCost := total.trans paid
  have optimalPrice := ((mem_minimizers c f).mp fm (SaturatedCenter.pin G)).trans (SaturatedCenter.cost_le_ceiling (G:=G) (c:=c))
  have feeCast := bill_cast c f
  have flow := S.reward
  have natFee : (S.plain.map score).sum+dist (S.root false) z+dist (S.root true) z ≤ EdgePriceQuery.bill c f := by omega
  have realFee : ((S.plain.map score).sum+dist (S.root false) z+dist (S.root true) z : ℕ) ≤ (EdgePriceQuery.bill c f : ℝ) := by exact_mod_cast natFee
  simp only [Nat.cast_add] at realFee
  exact_mod_cast (show (dist (S.root false) z:ℝ)+(dist (S.root true) z:ℝ)≤2 by linarith)

/-- An unknown tight root in the returned pair's color is one of its
two explicit endpoints. Two singleton tests certify an absent color. -/
theorem covers_color {c : Fin G.nE → ℕ} {w t} (S : ShoreData G c w t)
    (z : Terminal n m) (tight : ∃ f∈minimizers G c,f.val w=natural z) (col : z.isLeft=t.isLeft) :
    z=S.root false ∨ z=S.root true := by
  have h := sum_le_two S z tight
  have l := S.far false
  have r := S.far true
  generalize S.root false = a at h l ⊢
  generalize S.root true = b at h r ⊢
  by_contra! ne
  have na := ne.1.symm
  have nb := ne.2.symm
  cases t <;> cases a <;> cases b <;> cases z <;> simp_all [dist]

end Multiflow.DoubleClique.Island.BridgeArmSupport
