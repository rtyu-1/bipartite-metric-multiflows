import Multiflow.Center.TerminalArms.DoubleCliqueActiveDoubleArmPin

/-! The third same-bank root can replace the center in a double-arm
blocker without changing its one-unit gap. -/
variable {centerOrigin : Karzanov.DoubleClique.Island.CenterOrigin}

namespace Karzanov.DoubleClique.Island
variable {n m : ℕ}

theorem CenterCase.double_arm_blocker (B : CenterCase n m centerOrigin) {v : Fin B.G.nV}
    (D : FourFork B.G B.c v) (dual : PinnedDuality D.network) (x y : Terminal n m)
    (hx : D.neighbor (0,false) = B.G.terminal x) (hy : D.neighbor (0,true) = B.G.terminal y)
    (ordinary : ∀ q : Bool, CutParity.Ordinary B.G (D.neighbor (1,q))) :
    ∃ (a : Terminal n m) (f : Pinned B.G), f.val v=natural a ∧
      (∀ q : Bool, f.val (D.neighbor (1,q))=natural a) ∧ dist a x=2 ∧ dist a y=2 ∧
      pinnedCost B.c f=terminalCeiling B.G B.c+1 := by
  obtain ⟨a,g,_,pins,ax,ay,cost⟩ := B.double_arm_pin D dual x y hx hy ordinary
  refine ⟨a,D.atSite g (natural a),D.atSite_here ..,?_,ax,ay,?_⟩
  · intro q; simpa only [FourFork.atSite,if_neg (D.away _)] using pins q
  · rw [D.oldPrice_eq,D.exterior_unchanged]
    simp only [FourFork.starScore,D.atSite_arm,Fintype.sum_prod_type,Fin.sum_univ_two,Fintype.sum_bool,
      hx,hy,g.property,pins,natural_distance,ax,ay,Nat.cast_ofNat]
    have zero : dist a a=0 := by cases a <;> simp [dist]
    rw [zero]; norm_num; linarith only [cost]

end Karzanov.DoubleClique.Island
