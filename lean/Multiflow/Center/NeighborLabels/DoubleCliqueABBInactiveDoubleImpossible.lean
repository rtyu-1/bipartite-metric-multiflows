import Multiflow.Center.NeighborLabels.DoubleCliqueABBInactiveDoubleFloor
import Multiflow.Center.NeighborLabels.DoubleCliqueABBInactiveDoubleBill

/-! A double-arm pin tight on the exterior of the receiving star is
constant along the two slack ordinary legs of the source. Its row at
the source violates the ABB floor at either possible blocker label. -/
variable {centerOrigin : Karzanov.DoubleClique.Island.CenterOrigin}

namespace Karzanov.DoubleClique.Island.ExteriorPrice
open CenterSplit SingleArm SplitMetric
open private label_at price_le_at_pin star_neighbor from Multiflow.Center.NeighborLabels.DoubleCliqueAdjacentArmTransport
open private port_inj from Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorGate
open private center_dist from Multiflow.Center.Matchings.DoubleCliqueCenterTopologyLeaf
variable {n m : ℕ} {B : CenterCase n m centerOrigin} {v w : Fin B.G.nV}
  {D : FourFork B.G B.c v} {E : FourFork B.G B.c w} {s : Terminal n m}

private theorem double_pin_transport (S : SingleArm D s) (j : Fin 3)
    (across : D.neighbor (port j)=w) (back : E.neighbor (1,false)=v)
    (F : Stock B.G) (caps : ∀ l, load F (D.arm (port l))≤1/2)
    (a x y : Terminal n m) (first : E.neighbor (0,false)=B.G.terminal x)
    (second : E.neighbor (0,true)=B.G.terminal y) (g : Pinned B.G) (cen : g.val w=.center)
    (pins : ∀ q : Bool, g.val (E.neighbor (1,q))=natural a)
    (gap : E.exteriorScore g+3=terminalCeiling B.G B.c)
    (tight : ∀ e, load F e < B.c e → toll (ports E) g.val e=0) :
    S.price (neighborRow j .center (natural a)) ≤ -(siteDist (natural s) (natural a) : ℤ) := by
  have own : g.val v=natural a := back ▸ pins false
  have vw : v≠w := back ▸ E.away (1,false)
  have collapse (h : Fin 3) (hi : h≠j) : g.val (D.neighbor (port h)) = natural a := by
    have other : D.neighbor (port h) ≠ w := across ▸ S.injective.ne (port_inj.ne hi)
    have out : D.arm (port h) ∉ Set.range (ports E).edge := by
      rintro ⟨z,eq⟩
      have inc := (ports E).joins z
      rw [eq] at inc
      change B.G.Joins (D.arm (port h)) w _ at inc
      rcases inc with e|e <;> rcases D.joined (port h) with f|f <;>
        rw [f] at e <;> obtain ⟨l,r⟩ := Prod.mk.inj e <;>
        first | exact vw l | exact vw r | exact other l | exact other r
    have slack : load F (D.arm (port h)) < B.c (D.arm (port h)) := by
      rw [B.one]
      exact (caps h).trans_lt (by norm_num)
    have zero := tight _ slack
    rw [toll,if_neg out] at zero
    unfold d at zero
    have eq : g.val (B.G.edge (D.arm (port h))).1=g.val (B.G.edge (D.arm (port h))).2 :=
      (siteDist_eq_zero _ _).mp (by exact_mod_cast zero)
    rcases D.joined (port h) with f|f <;> rw [f] at eq
    · exact eq.symm.trans own
    · exact eq.trans own
  have lab := label_at S (neighborRow j .center (natural a)) g (by
    intro h
    by_cases hi : h=j
    · subst h; simp [neighborRow,across,cen]
    · simpa only [neighborRow,if_neg (Ne.symm hi)] using collapse h hi)
  have up := price_le_at_pin S _ g lab
  have named (l : FourPorts) : ∃ u, g.val (E.neighbor l)=natural u := by
    obtain ⟨k,q⟩ := l
    fin_cases k <;> cases q
    · exact ⟨x,(congrArg g.val first).trans (g.property x)⟩
    · exact ⟨y,(congrArg g.val second).trans (g.property y)⟩
    · exact ⟨a,pins false⟩
    · exact ⟨a,pins true⟩
  have unit (l) : lengthOf g.val (E.arm l)=1 := by
    rw [E.length_arm]
    obtain ⟨u,name⟩ := named l
    rw [cen,name,center_dist]
    norm_num
  have four : E.starScore g=4 := by
    simp [FourFork.starScore,unit,Fintype.sum_prod_type,Fin.sum_univ_two,Fintype.sum_bool]
  rw [E.oldPrice_eq,four,own,star_neighbor,natural_self,siteDist_symm (natural a) .center,
    center_dist,siteDist_symm (natural a) (natural s)] at up
  push_cast at up
  exact_mod_cast (show (S.price (neighborRow j .center (natural a)) : ℝ) ≤
    -(siteDist (natural s) (natural a) : ℝ) by linarith only [up,gap])

end Karzanov.DoubleClique.Island.ExteriorPrice

namespace Karzanov.DoubleClique
open Island Island.CenterSplit Island.ExteriorPrice Island.ExteriorPrice.SingleArm
variable {n m : ℕ} {B : CenterCase n m centerOrigin} {v w : Fin B.G.nV}
  {D : FourFork B.G B.c v} {s : Terminal n m} {S : SingleArm D s}

/-- Neither inactive edge of an ABB star leads to a double-arm receiver. -/
theorem NaturalArmWitnesses.abb_inactive_double_arm_impossible (W : NaturalArmWitnesses S)
    (hn : 3≤n) (hm : 3≤m) (dual : ∀ H : Network n m, PinnedDuality H)
    (i j k : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (ci : dist s (W.root i)=2) (bj : dist s (W.root j)=1) (dk : dist s (W.root k)=1)
    (E : FourFork B.G B.c w) (across : D.neighbor (port j)=w)
    (back : E.neighbor (1,false)=v) (edge : E.arm (1,false)=D.arm (port j))
    (x y : Terminal n m) (first : E.neighbor (0,false)=B.G.terminal x) (second : E.neighbor (0,true)=B.G.terminal y)
    (last : CutParity.Ordinary B.G (E.neighbor (1,true))) : False := by
  obtain ⟨F,valid,sat,caps,half,one,two,ends⟩ := W.abb_inactive_receiver (E:=E) hn hm dual i j k 2
    ij ik jk across back edge ci bj dk
  have ordinary (q : Bool) : CutParity.Ordinary B.G (E.neighbor (1,q)) := by
    cases q
    · rw [back]; exact D.ordinary
    · exact last
  obtain ⟨a,g,cen,pins,ax,ay,gap⟩ := B.double_arm_pin E (dual _) x y first second ordinary
  have sym (p q : Terminal n m) : dist p q=dist q p := by exact_mod_cast NeighborBounds.sym p q
  obtain ⟨names,tight⟩ := DoubleReceiver.inactive_pin_tight F valid sat s (W.root i) (W.root j)
    (W.root k) x y a bj ((sym x a).trans ax) ((sym y a).trans ay) first second half ends one two
    g (pins false) (pins true) (by rw [outside_eq]; linarith only [gap])
  have up := double_pin_transport S j across back F caps a x y first second g cen pins gap tight
  have bd : W.root j ≠ W.root k := fun eq => W.table.distinct_opposite j k jk bj rfl (by rw [eq])
  have low := S.abb_inactive_double_floor hn hm dual i j k ij ik jk _ _ _ ci bj dk bd (W.price j) (W.price k)
  rcases names with rfl|rfl
  · rw [natural_self] at up
    omega
  · rw [natural_distance,bj] at up
    omega

end Karzanov.DoubleClique
