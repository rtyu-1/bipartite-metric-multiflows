import Multiflow.Center.Matchings.DoubleCliqueCenterTopologySubcubic
import Multiflow.Center.Matchings.DoubleCliqueCenterTopologyBridge

/-! An ordinary leaf has three true arms. Splitting off two of them
forces the child minimizer to pin its sole ordinary neighbor to the
root of the third arm, with loss exactly one. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island
noncomputable section
open scoped Classical
variable {n m : ℕ} (B : CenterCase n m centerOrigin)
variable {v : Fin B.G.nV} (D : FourFork B.G B.c v)

private theorem port_value (g : Pinned D.network) (i : FourPorts) :
    (D.asRows.replacement g .center).val (D.neighbor i) = D.asRows.portLabel g i :=
  D.asRows.replacement_off g _ _ (D.away _)

private theorem port_root (g : Pinned D.network) (i : FourPorts) (s : Terminal n m)
    (atRoot : D.neighbor i = B.G.terminal s) : D.asRows.portLabel g i = natural s := by
  rw [← port_value B D,atRoot,(D.asRows.replacement g .center).property]

private theorem center_dist (s : Terminal n m) : siteDist .center (natural s) = 2 := by
  cases s <;> rfl

/-- There are no isolated vertices in the ordinary core. -/
theorem CenterCase.ordinary_neighbor (dual : ∀ H : Network n m, PinnedDuality H) :
    ∃ i, CutParity.Ordinary B.G (D.neighbor i) := by
  classical
  by_contra! h
  have atRoot (i : FourPorts) : ∃ t, D.neighbor i = B.G.terminal t := by
    by_contra! empty
    exact h i empty
  choose s hs using atRoot
  have pair (j : Fin 2) : dist (s (j,false)) (s (j,true)) = 2 := by
    apply B.distinct_same_color_arms dual D.ordinary (D.arm (j,false)) (D.arm (j,true))
      (fun eq => Bool.noConfusion (congrArg Prod.snd (D.arm.injective eq)))
    · simpa only [← hs] using D.joined (j,false)
    · simpa only [← hs] using D.joined (j,true)
  obtain ⟨k,g,S,hk,_,_,_,_,cost⟩ := B.split_certificate D (dual D.network)
  have lab i := port_root B D g i _ (hs i)
  have le := (cost .center).1
  simp only [ForkRows.chordCharge,ForkRows.starCharge,lab,natural_distance,pair,center_dist,
    Fintype.sum_prod_type,Fin.sum_univ_two,Fintype.sum_bool] at le
  omega

/-- All data refer to the physical split in the stated port order.
The minimizer on the child and its exact objective are produced together. -/
theorem CenterCase.pendant_split (dual : PinnedDuality D.network)
    (s t u : Terminal n m) (hs : D.neighbor (0,false) = B.G.terminal s)
    (ht : D.neighbor (0,true) = B.G.terminal t)
    (hu : D.neighbor (1,false) = B.G.terminal u)
    (ord : CutParity.Ordinary B.G (D.neighbor (1,true))) :
    ∃ g : Pinned D.network, g ∈ minimizers D.network D.capacity ∧
      pinnedCost D.capacity g + 1 = terminalCeiling B.G B.c ∧
      D.asRows.portLabel g (1,true) = natural u ∧
      pinnedCost B.c (D.asRows.replacement g .center) = terminalCeiling B.G B.c + 1 ∧
      lengthOf (D.asRows.replacement g .center).val (D.arm (1,true)) = 1 := by
  obtain ⟨k,g,S,hk,_,mg,tight,value,cost⟩ := B.split_certificate D dual
  have pair := B.terminal_arm_pair D hs ht
  let x := D.asRows.portLabel g (1,true)
  have st : D.asRows.starCharge g .center = siteDist .center x + 6 := by
    simp only [ForkRows.starCharge,Fintype.sum_prod_type,Fin.sum_univ_two,Fintype.sum_bool,
      port_root B D g _ _ hs,port_root B D g _ _ ht,port_root B D g _ _ hu,center_dist]
    dsimp only [x]
    omega
  have ch : D.asRows.chordCharge g = 4 + siteDist (natural u) x := by
    simp only [ForkRows.chordCharge,Fin.sum_univ_two,port_root B D g _ _ hs,
      port_root B D g _ _ ht,port_root B D g _ _ hu,natural_distance,pair,x]
  have cost' := cost .center
  rw [st,ch] at cost'
  have diff : D.asRows.replacement g .center ≠ SaturatedCenter.pin B.G := by
    intro same
    have atEnd := congrArg (fun f : Pinned B.G => f.val (D.neighbor (1,true))) same
    change (D.asRows.replacement g .center).val _ = (SaturatedCenter.pin B.G).val _ at atEnd
    rw [port_value B D,SaturatedCenter.pin_ordinary ord] at atEnd
    change x = .center at atEnd
    have bad := cost'.1
    rw [atEnd,siteDist_symm (natural u),center_dist] at bad
    simp [siteDist] at bad
    omega
  have le := cost'.2 diff
  have small : siteDist .center x ≤ 2 := by cases x <;> simp [siteDist]
  have keq : k = 1 := by omega
  have eq : natural u = x := (siteDist_eq_zero _ _).mp (by omega)
  subst k
  have top : pinnedCost D.capacity g + 1 = terminalCeiling B.G B.c := by
    simpa only [tight,Nat.cast_one] using value
  have account := D.asRows.price_replacement g .center
  change 2*pinnedCost B.c (D.asRows.replacement g .center) + _ = 2*pinnedCost D.capacity g + _ at account
  rw [st,ch,← eq,center_dist,natural_self] at account
  refine ⟨g,mg,top,eq.symm,by norm_num at account; linarith,?_⟩
  rw [D.length_arm,D.asRows.replacement_at,port_value B D]
  change (siteDist .center x : ℝ)/2 = 1
  rw [← eq,center_dist]
  norm_num

/-- At a leaf the saturated stock leaves its unique ordinary edge empty. -/
theorem CenterCase.pendant_empty (dual : PinnedDuality B.G)
    (s t u : Terminal n m) (hs : D.neighbor (0,false) = B.G.terminal s)
    (ht : D.neighbor (0,true) = B.G.terminal t)
    (hu : D.neighbor (1,false) = B.G.terminal u)
    (ord : CutParity.Ordinary B.G (D.neighbor (1,true))) :
    ∃ F : Stock B.G, Feasible B.G B.c F ∧ SaturatedPairing B.G B.c F ∧
      load F (D.arm (1,true)) = 0 := by
  let i : FourPorts := (1,true)
  let side (u : Fin B.G.nV) := decide (u = v)
  have touch := D.joined i
  refine B.empty_bridge dual (D.arm i) ?_ side ?_ ?_
  · rcases touch with h|h <;> simp only [IsOrdinaryEdge,h,Prod.fst,Prod.snd]
    · exact ⟨D.ordinary,ord⟩
    · exact ⟨ord,D.ordinary⟩
  · rcases touch with h|h <;> simp [h,side,D.away]
  intro e differ normal
  have no : ¬ ((B.G.edge e).1 = v ∨ (B.G.edge e).2 = v) := by
    intro incident
    obtain ⟨⟨k,b⟩,rfl⟩ := D.cover e (by rw [B.one]; decide) incident
    have other : CutParity.Ordinary B.G (D.neighbor (k,b)) := by
      rcases D.joined (k,b) with h|h
      · simpa only [h,Prod.snd] using normal.2
      · simpa only [h,Prod.fst] using normal.1
    fin_cases k <;> cases b
    · exact other _ hs
    · exact other _ ht
    · exact other _ hu
    · exact differ rfl
  have both := not_or.mp no
  simp [side,both.1,both.2]

end
end Multiflow.DoubleClique.Island
