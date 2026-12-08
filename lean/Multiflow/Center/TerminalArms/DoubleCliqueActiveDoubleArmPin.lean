import Multiflow.Center.Matchings.DoubleCliqueCenterTopologyLeaf
import Multiflow.Center.Configuration.DoubleCliqueCenterSplitLoss

/-! The split pairing the two true arms of an ordinary degree-two site.
Its other chord has zero cost. Both ordinary neighbors carry one natural
label, different from both true roots on their bank. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island
noncomputable section
open private port_value port_root center_dist from Multiflow.Center.Matchings.DoubleCliqueCenterTopologyLeaf
open private rad_bound rad_two from Multiflow.Center.Configuration.DoubleCliqueCenterSplitLoss
variable {n m : ℕ}

/-- The split child loses exactly one unit. Its two ordinary labels agree
at a third root of the terminal bank, and the center restoration has
exterior price three units below the original terminal ceiling. -/
theorem CenterCase.double_arm_split_pin (B : CenterCase n m centerOrigin) {v : Fin B.G.nV}
    (D : FourFork B.G B.c v) (dual : PinnedDuality D.network) (x y : Terminal n m)
    (hx : D.neighbor (0,false) = B.G.terminal x) (hy : D.neighbor (0,true) = B.G.terminal y)
    (ordinary : ∀ q : Bool, CutParity.Ordinary B.G (D.neighbor (1,q))) :
    ∃ (a : Terminal n m) (g : Pinned D.network), g ∈ minimizers D.network D.capacity ∧
      pinnedCost D.capacity g + 1 = terminalCeiling B.G B.c ∧
      (∀ q : Bool, D.asRows.portLabel g (1,q) = natural a) ∧
      dist a x = 2 ∧ dist a y = 2 ∧ D.exteriorScore (D.asRows.replacement g .center) + 3 = terminalCeiling B.G B.c := by
  obtain ⟨k,g,F,hk,_,mg,tight,value,test⟩ := B.split_certificate D dual
  have xy := B.terminal_arm_pair D hx hy
  let p := D.asRows.portLabel g (1,false)
  let q := D.asRows.portLabel g (1,true)
  have xpin := port_root B D g _ x hx
  have ypin := port_root B D g _ y hy
  have fee : D.asRows.chordCharge g = 4 + siteDist p q := by
    simp only [ForkRows.chordCharge,Fin.sum_univ_two,xpin,ypin,natural_distance,xy,p,q]
  have spoke : D.asRows.starCharge g .center = 4 + siteDist .center p + siteDist .center q := by
    simp only [ForkRows.starCharge,Fintype.sum_prod_type,Fin.sum_univ_two,Fintype.sum_bool,xpin,ypin,center_dist,p,q]
    omega
  have centerTests := test .center
  rw [spoke,fee] at centerTests
  have diff : D.asRows.replacement g .center ≠ SaturatedCenter.pin B.G := by
    intro eq
    have off (r : Bool) : D.asRows.portLabel g (1,r)=.center := by
      rw [← port_value B D,eq,SaturatedCenter.pin_ordinary (ordinary r)]
    have le := centerTests.1
    change 2*k + (4+siteDist (D.asRows.portLabel g (1,false)) (D.asRows.portLabel g (1,true))) ≤
      4 + siteDist .center (D.asRows.portLabel g (1,false)) + siteDist .center (D.asRows.portLabel g (1,true)) at le
    rw [off,off] at le
    change 2*k+(4+0) ≤ 4+0+0 at le
    omega
  have full := centerTests.2 diff
  have rp := rad_bound p
  have rq := rad_bound q
  have one : k=1 := by omega
  obtain ⟨a,pa⟩ := rad_two p (by omega)
  have qa := ((siteDist_eq_zero p q).mp (by omega)).symm.trans pa
  have labels (r : Bool) : D.asRows.portLabel g (1,r) = natural a := by cases r <;> assumption
  have zero := natural_self a
  have total : D.asRows.starCharge g .center = 8 := by omega
  have chords : D.asRows.chordCharge g=4 := by omega
  have moved : D.asRows.replacement g (natural a) ≠ SaturatedCenter.pin B.G := by
    intro e
    have here := congrArg (fun f : Pinned B.G => f.val v) e
    change (D.asRows.replacement g (natural a)).val v = (SaturatedCenter.pin B.G).val v at here
    rw [D.asRows.replacement_at,SaturatedCenter.pin_ordinary D.ordinary] at here
    cases a <;> contradiction
  have far := (test (natural a)).2 moved
  rw [one,chords] at far
  simp only [ForkRows.starCharge,Fintype.sum_prod_type,Fin.sum_univ_two,Fintype.sum_bool,xpin,ypin,labels,zero,
    natural_distance] at far
  have diam (u z : Terminal n m) : dist u z ≤ 2 := by cases u <;> cases z <;> simp [dist] <;> split <;> decide
  have ax : dist a x=2 := by have := diam a y; have := diam a x; omega
  have ay : dist a y=2 := by have := diam a y; omega
  have low : pinnedCost D.capacity g + 1 = terminalCeiling B.G B.c := by simpa [tight,one] using value
  let f := D.asRows.replacement g .center
  have unit (i : FourPorts) : lengthOf f.val (D.arm i)=1 := by
    rw [D.length_arm]
    change (siteDist ((D.asRows.replacement g .center).val v) ((D.asRows.replacement g .center).val (D.neighbor i)) : ℝ)/2=1
    rw [D.asRows.replacement_at,port_value B D]
    have named : ∃ u, D.asRows.portLabel g i = natural u := by
      obtain ⟨j,r⟩ := i
      fin_cases j <;> cases r <;> first | exact ⟨x,xpin⟩ | exact ⟨y,ypin⟩ | exact ⟨a,labels _⟩
    obtain ⟨u,label⟩ := named
    rw [label,center_dist]
    norm_num
  have sum : D.starScore f=4 := by simp [FourFork.starScore,unit,Fintype.sum_prod_type,Fin.sum_univ_two,Fintype.sum_bool]
  have acct := D.asRows.price_replacement g .center
  rw [total,chords] at acct
  change 2*pinnedCost B.c f + _ = _ at acct
  rw [D.oldPrice_eq,sum] at acct
  change 2 * (D.exteriorScore f + 4) + (4 : ℕ) = 2 * pinnedCost D.capacity g + (8 : ℕ) at acct
  push_cast at acct
  exact ⟨a,g,mg,low,labels,ax,ay,by change D.exteriorScore f + 3 = _; linarith only [acct,low]⟩

/-- The original-graph pin associated with the paired split. -/
theorem CenterCase.double_arm_pin (B : CenterCase n m centerOrigin) {v : Fin B.G.nV}
    (D : FourFork B.G B.c v) (dual : PinnedDuality D.network) (x y : Terminal n m)
    (hx : D.neighbor (0,false) = B.G.terminal x) (hy : D.neighbor (0,true) = B.G.terminal y)
    (ordinary : ∀ q : Bool, CutParity.Ordinary B.G (D.neighbor (1,q))) :
    ∃ (a : Terminal n m) (f : Pinned B.G), f.val v=.center ∧
      (∀ q : Bool, f.val (D.neighbor (1,q)) = natural a) ∧ dist a x=2 ∧ dist a y=2 ∧
      D.exteriorScore f + 3 = terminalCeiling B.G B.c := by
  obtain ⟨a,g,_,_,labels,ax,ay,cost⟩ := B.double_arm_split_pin D dual x y hx hy ordinary
  exact ⟨a,D.asRows.replacement g .center,D.asRows.replacement_at ..,fun q => (port_value B D g _).trans (labels q),ax,ay,cost⟩

end
end Multiflow.DoubleClique.Island
