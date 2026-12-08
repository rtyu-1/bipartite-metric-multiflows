import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeRepair

/-! The exact saturation test for one tagged recursive call. If its target
root is not tight on the shore, the tagged optimum strictly increases.
Inner Euler parity turns this strict increase into exactly one. -/
namespace Multiflow.DoubleClique.Island.BridgeRepair
open GateQuery
open private pasted from Multiflow.Existence.Bridges.DoubleCliqueBridgeShoreSewing
variable {n m : ℕ} {G : Network n m}

theorem child_price (c : Fin G.nE → ℕ) (e : Fin G.nE) (side : Fin G.nV → Bool) (w : Fin G.nV)
    (t : Terminal n m) (f : Pinned G) :
    pinnedCost (G := child G w t) (capacity c e side w t) f =
      pinnedCost (shoreCapacity G c e side (side w)) f + gateFee (f.val w) t := by
  unfold pinnedCost dualCost
  change (∑ j : Fin (G.nE + 1), _) = _
  rw [Fin.sum_univ_add,Fin.sum_univ_one]
  have term (j : Fin G.nE) : lengthOf (G := child G w t) f.val (j.castAdd 1) *
      (capacity c e side w t (j.castAdd 1) : ℝ) = lengthOf (G := G) f.val j *
      shoreCapacity G c e side (side w) j := by
    rw [old_capacity]
    simp [lengthOf,child]
  simp_rw [term]
  simp [lengthOf, child, capacity, f.property, gateFee]

private theorem shore_noDirect (c : Fin G.nE → ℕ) (nd : NoSleeves.NoDirect c) (e : Fin G.nE)
    (side : Fin G.nV → Bool) (b : Bool) : NoSleeves.NoDirect (shoreCapacity G c e side b) := by
  intro j s t h
  simp [shoreCapacity, nd j s t h]

/-- The center is actually a minimizing pin on each physical shore before
its parity is repaired. -/
theorem shore_center (c : Fin G.nE → ℕ) (nd : NoSleeves.NoDirect c) (even : InnerEuler G c)
    (single : minimizers G c = {SaturatedCenter.pin G}) (e : Fin G.nE) (unit : c e=1)
    (ord : IsOrdinaryEdge G e) (side : Fin G.nV → Bool)
    (across : side (G.edge e).1 ≠ side (G.edge e).2)
    (closed : ∀ j, j ≠ e → IsOrdinaryEdge G j → side (G.edge j).1 = side (G.edge j).2) (b : Bool) :
    SaturatedCenter.pin G ∈ minimizers G (shoreCapacity G c e side b) := by
  let p := SaturatedCenter.pin G
  let s := shoreCapacity G c e side
  have add (f g : Pinned G) : pinnedCost (s false) f + pinnedCost (s true) g =
      pinnedCost (erase c e) (pasted side f g) := by
    unfold pinnedCost dualCost
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => (shore_edge_account c nd e side closed f g j).2)
  have center := NoSleeves.center_cost c nd p (fun _ => SaturatedCenter.pin_ordinary)
  have del := pinnedCost_restore_unit c e unit p
  change pinnedCost (erase c e) p + _ = _ at del
  have zero : lengthOf p.val e = 0 := by
    simp [lengthOf,p,SaturatedCenter.pin_ordinary ord.1,SaturatedCenter.pin_ordinary ord.2,siteDist]
  rw [zero,add_zero,center] at del
  have base := add p p
  have pp : pasted side p p = p := by apply Subtype.ext; funext x; simp [pasted]
  rw [pp,del] at base
  have low := erased_price_of_unique c even nd single e unit ord side across closed
  refine (mem_minimizers _ _).mpr (fun f => ?_)
  cases b
  · have l := low (pasted side f p)
    change _ ≤ pinnedCost (erase c e) _ at l
    rw [← add] at l
    change pinnedCost (s false) p ≤ pinnedCost (s false) f
    linarith
  · have l := low (pasted side p f)
    change _ ≤ pinnedCost (erase c e) _ at l
    rw [← add] at l
    change pinnedCost (s true) p ≤ pinnedCost (s true) f
    linarith

/-- Any optimal stock returned on the smaller, even child for a nontight root
attains the shore target plus exactly one unit of objective. -/
theorem tagged_value (c : Fin G.nE → ℕ) (nd : NoSleeves.NoDirect c) (e : Fin G.nE)
    (side : Fin G.nV → Bool) (w : Fin G.nV) (ow : CutParity.Ordinary G w) (t : Terminal n m)
    (even : InnerEuler (child G w t) (capacity c e side w t))
    (centerMin : SaturatedCenter.pin G ∈ minimizers G (shoreCapacity G c e side (side w)))
    (free : ¬ ∃ f ∈ minimizers G (shoreCapacity G c e side (side w)), f.val w = natural t)
    (dual : PinnedDuality (child G w t)) (F : Stock (child G w t))
    (opt : Optimal (child G w t) (capacity c e side w t) F) :
    value F = terminalCeiling G (shoreCapacity G c e side (side w)) + 1 := by
  let s := shoreCapacity G c e side (side w)
  let p := SaturatedCenter.pin G
  let d := capacity c e side w t
  have center := NoSleeves.center_cost s (shore_noDirect c nd e side _) p (fun _ => SaturatedCenter.pin_ordinary)
  obtain ⟨P,g,nn,load,tight⟩ := dual (fun i => (d i : ℝ)) (fun _ => Nat.cast_nonneg _)
  have feasible : Feasible (child G w t) d P := ⟨nn,load⟩
  change value P = pinnedCost (G := child G w t) d g at tight
  have gg : value F = pinnedCost (G := child G w t) d g :=
    (weakDuality (pinned_admissible g.val g.property) opt.1).antisymm (tight.symm.trans_le (opt.2 P feasible))
  have least := (mem_minimizers _ _).mp centerMin
  have low (h : Pinned G) : terminalCeiling G s ≤ pinnedCost s h := center ▸ least h
  have childEq := child_price c e side w t g
  change pinnedCost (G := child G w t) d g = pinnedCost s g + gateFee (g.val w) t at childEq
  have nnfee : 0 ≤ gateFee (g.val w) t := by unfold gateFee; positivity
  have strict : terminalCeiling G s < value F := by
    have bound := low g
    apply lt_of_le_of_ne (by linarith)
    intro eq
    have fee : gateFee (g.val w) t=0 := by linarith
    have atRoot : g.val w=natural t := (siteDist_eq_zero _ _).mp (by
      unfold gateFee at fee
      have z : (siteDist (g.val w) (natural t) : ℝ) = 0 := by linarith
      exact_mod_cast z)
    apply free
    exact ⟨g,(mem_minimizers _ _).mpr (fun h => by linarith [low h]),atRoot⟩
  have fee : gateFee (p.val w) t = 1 := by
    change gateFee ((SaturatedCenter.pin G).val w) t = 1
    rw [SaturatedCenter.pin_ordinary ow]
    cases t <;> norm_num [gateFee,natural,siteDist]
  have upper := weakDuality (pinned_admissible (G := child G w t) p.val p.property) opt.1
  change value F ≤ pinnedCost (G := child G w t) d p at upper
  have pp := child_price c e side w t p
  change pinnedCost (G := child G w t) d p = pinnedCost s p + gateFee (p.val w) t at pp
  rw [pp,center,fee] at upper
  have target : terminalCeiling G s = ((∑ r, degree G s (G.terminal r) : ℕ) : ℝ) := by
    simp [terminalCeiling]
  obtain ⟨k,hk⟩ := pinnedCost_integer_of_euler d even g
  have better : (∑ r, degree G s (G.terminal r) : ℕ) < k := by
    rw [gg,hk,target] at strict
    exact_mod_cast strict
  have step : terminalCeiling G s+1 ≤ value F := by
    rw [target,gg,hk]
    exact_mod_cast Nat.succ_le_of_lt better
  exact upper.antisymm step

end Multiflow.DoubleClique.Island.BridgeRepair
