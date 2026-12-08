import Multiflow.Center.TerminalArms.DoubleCliqueDoubleArmBlocker
import Multiflow.Model.Duality.DoubleCliqueWeightedUncrossing

/-! Adjacent double-terminal forks on the same bank. Two distinct
blocker roots give an uncrossing rebate on a terminal edge of each
fork, even when their terminal names do not overlap. -/
variable {centerOrigin : Karzanov.DoubleClique.Island.CenterOrigin}

namespace Karzanov.DoubleClique.Island
open SitePrice
variable {n m : ℕ} {B : CenterCase n m centerOrigin} {v w : Fin B.G.nV}

private theorem floor_price (B : CenterCase n m centerOrigin) (h : Pinned B.G) :
    terminalCeiling B.G B.c ≤ pinnedCost B.c h := by
  obtain ⟨F,valid,sat⟩ := B.saturated
  obtain ⟨minimum,eq⟩ := SaturatedCenter.pin_minimum F valid sat
  exact eq ▸ (mem_minimizers _ _).mp minimum h

private theorem common_bank (a b x u : Terminal n m) (ax : dist a x=2)
    (bu : dist b u=2) (bank : dist x u≠1) (ne : a≠b) : dist a b=2 := by
  cases a <;> cases b <;> cases x <;> cases u <;> simp_all [dist]

private theorem choose_arm (a b x y : Terminal n m) (ab : dist a b=2) (ax : dist a x=2)
    (ay : dist a y=2) (xy : dist x y=2) :
    ∃ t, (t=x ∨ t=y) ∧ dist a t=2 ∧ dist b t=2 := by
  by_cases bx : b=x
  · subst x; exact ⟨y,Or.inr rfl,ay,xy⟩
  refine ⟨x,Or.inl rfl,ax,?_⟩
  cases a <;> cases b <;> cases x <;> simp_all [dist]

private theorem meet_center {a b : Terminal n m} (two : dist a b=2) :
    meet (natural a) (natural b)=.center := by
  cases a <;> cases b <;> simp_all [dist,natural,meet]

private theorem natural_join (a : Terminal n m) (p : Site n m) : join (natural a) p=natural a := by
  cases a <;> rfl

private theorem center_dist (a : Terminal n m) : siteDist .center (natural a)=2 := by
  cases a <;> rfl

private theorem same_missing (D : FourFork B.G B.c v) (E : FourFork B.G B.c w)
    (x y u z a : Terminal n m) (hx : D.neighbor (0,false)=B.G.terminal x)
    (hy : D.neighbor (0,true)=B.G.terminal y) (hu : E.neighbor (0,false)=B.G.terminal u)
    (hz : E.neighbor (0,true)=B.G.terminal z) (across : D.neighbor (1,false)=w)
    (back : E.neighbor (1,false)=v) (ax : dist a x=2) (ay : dist a y=2)
    (au : dist a u=2) (az : dist a z=2) (f : Pinned B.G) (fv : f.val v=natural a)
    (ports : ∀ h, f.val (D.neighbor (1,h))=natural a)
    (cost : pinnedCost B.c f=terminalCeiling B.G B.c+1) : False := by
  let h := D.atSite f .center
  have hc : h.val v=.center := D.atSite_here ..
  have fw : h.val w=natural a := by
    rw [← across]
    simpa only [h,FourFork.atSite,if_neg (D.away _)] using ports false
  have same : pinnedCost B.c h=pinnedCost B.c f := by
    simp only [h,D.oldPrice_eq,D.exterior_unchanged,FourFork.starScore,D.atSite_arm,D.length_arm,
      Fintype.sum_prod_type,Fin.sum_univ_two,Fintype.sum_bool,hx,hy,f.property,ports,fv,
      natural_self,center_dist,natural_distance,ax,ay]
    norm_num
  have change_cost := E.oldPrice_eq (E.atSite h .center)
  rw [E.exterior_unchanged] at change_cost
  have initial := E.oldPrice_eq h
  have towards := siteDist_triangle .center (natural a) (h.val (E.neighbor (1,true)))
  rw [center_dist] at towards
  have meter : (siteDist .center (h.val (E.neighbor (1,true))) : ℝ) ≤
      2 + siteDist (natural a) (h.val (E.neighbor (1,true))) := by exact_mod_cast towards
  simp only [FourFork.starScore,E.atSite_arm,E.length_arm,Fintype.sum_prod_type,Fin.sum_univ_two,
    Fintype.sum_bool,hu,hz,h.property,back,hc,fw,center_dist,natural_distance,au,az,
    siteDist_symm (natural a) .center] at change_cost initial
  norm_num [show siteDist (@Site.center n m) .center=0 by rfl] at change_cost initial
  linarith only [change_cost,initial,meter,same,cost,floor_price B (E.atSite h .center)]

private noncomputable def bill {G : Network n m} (f g : Pinned G) (e : Fin G.nE) : ℝ :=
  2 * lengthOf (pinMeet f g).val e + lengthOf (pinJoin f g).val e + lengthOf (pinJoin g f).val e

private theorem bill_le {G : Network n m} (f g : Pinned G) (e : Fin G.nE) :
    bill f g e ≤ 2*(lengthOf f.val e + lengthOf g.val e) := by
  let x := (G.edge e).1
  let y := (G.edge e).2
  have step := (Nat.cast_le (α := ℝ)).mpr (edge_inequality (f.val x) (f.val y) (g.val x) (g.val y))
  push_cast at step
  change 2*((siteDist _ _ : ℝ)/2) + (siteDist _ _ : ℝ)/2 + (siteDist _ _ : ℝ)/2 ≤
    2*((siteDist _ _ : ℝ)/2 + (siteDist _ _ : ℝ)/2)
  dsimp only [x,y] at step
  simp only [pinMeet,pinJoin,combine]
  linarith only [step]

private theorem terminal_rebate (D : FourFork B.G B.c v) (f g : Pinned B.G) (i : FourPorts)
    (a b t : Terminal n m) (edge : D.neighbor i=B.G.terminal t) (fv : f.val v=natural a)
    (gv : g.val v=natural b) (ab : dist a b=2) (at_ : dist a t=2) (bt : dist b t=2) :
    bill f g (D.arm i) + 2 ≤ 2*(lengthOf f.val (D.arm i)+lengthOf g.val (D.arm i)) := by
  simp only [bill,D.length_arm,edge,(pinMeet f g).property,(pinJoin f g).property,(pinJoin g f).property,
    f.property,g.property]
  change 2*((siteDist (meet (f.val v) (g.val v)) (natural t) : ℝ)/2) +
    (siteDist (join (f.val v) (g.val v)) (natural t) : ℝ)/2 +
    (siteDist (join (g.val v) (f.val v)) (natural t) : ℝ)/2 + 2 ≤ _
  rw [fv,gv,meet_center ab,natural_join,natural_join,center_dist,natural_distance,natural_distance,at_,bt]
  norm_num

private theorem apart (D : FourFork B.G B.c v) (E : FourFork B.G B.c w) (vw : v≠w)
    (i j : FourPorts) (t u : Terminal n m) (hi : D.neighbor i=B.G.terminal t)
    (hj : E.neighbor j=B.G.terminal u) : D.arm i ≠ E.arm j := by
  intro eq
  have hd := D.joined i
  have he := E.joined j
  rw [eq,hi] at hd
  rw [hj] at he
  rcases hd with h|h <;> rcases he with e|e <;> rw [h] at e <;>
    obtain ⟨x,y⟩ := Prod.mk.inj e <;> first | exact vw x | exact vw y | exact D.ordinary u x | exact D.ordinary u y

private theorem rebates (f g : Pinned B.G) (i j : Fin B.G.nE) (ne : i≠j)
    (first : bill f g i+2 ≤ 2*(lengthOf f.val i+lengthOf g.val i))
    (second : bill f g j+2 ≤ 2*(lengthOf f.val j+lengthOf g.val j)) :
    2*pinnedCost B.c (pinMeet f g)+pinnedCost B.c (pinJoin f g)+pinnedCost B.c (pinJoin g f)+4 ≤
      2*(pinnedCost B.c f+pinnedCost B.c g) := by
  have row (e : Fin B.G.nE) : bill f g e+(if e=i then 2 else 0)+(if e=j then 2 else 0) ≤
      2*(lengthOf f.val e + lengthOf g.val e) := by
    by_cases ei : e=i
    · subst e; simpa [ne] using first
    by_cases ej : e=j
    · subst e; simpa [ei] using second
    simpa [ei,ej] using bill_le f g e
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun e _ => row e)
  simp only [bill,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,← Finset.mul_sum] at sum
  simp only [pinnedCost,dualCost,B.one,Nat.cast_one,mul_one]
  linarith only [sum]

theorem CenterCase.no_same_double_neighbors (B : CenterCase n m centerOrigin) {v w : Fin B.G.nV}
    (D : FourFork B.G B.c v) (E : FourFork B.G B.c w) (dual : ∀ G : Network n m, PinnedDuality G)
    (x y u z : Terminal n m) (hx : D.neighbor (0,false)=B.G.terminal x)
    (hy : D.neighbor (0,true)=B.G.terminal y) (hu : E.neighbor (0,false)=B.G.terminal u)
    (hz : E.neighbor (0,true)=B.G.terminal z) (across : D.neighbor (1,false)=w)
    (back : E.neighbor (1,false)=v) (lastD : CutParity.Ordinary B.G (D.neighbor (1,true)))
    (lastE : CutParity.Ordinary B.G (E.neighbor (1,true))) (same : dist x u≠1) : False := by
  have ordD (b : Bool) : CutParity.Ordinary B.G (D.neighbor (1,b)) := by
    cases b
    · rw [across]; exact E.ordinary
    · exact lastD
  have ordE (b : Bool) : CutParity.Ordinary B.G (E.neighbor (1,b)) := by
    cases b
    · rw [back]; exact D.ordinary
    · exact lastE
  obtain ⟨a,f,fv,fp,ax,ay,cf⟩ := B.double_arm_blocker D (dual _) x y hx hy ordD
  obtain ⟨b,g,gw,gp,bu,bz,cg⟩ := B.double_arm_blocker E (dual _) u z hu hz ordE
  by_cases eq : a=b
  · subst b; exact same_missing D E x y u z a hx hy hu hz across back ax ay bu bz f fv fp cf
  have ab := common_bank a b x u ax bu same eq
  obtain ⟨t,hi,at_,bt⟩ := choose_arm a b x y ab ax ay (B.terminal_arm_pair D hx hy)
  have ba : dist b a=2 := by cases a <;> cases b <;> simpa only [dist,eq_comm] using ab
  obtain ⟨l,hj,bl,al⟩ := choose_arm b a u z ba bu bz (B.terminal_arm_pair E hu hz)
  obtain ⟨i,ei⟩ : ∃ i, D.neighbor i=B.G.terminal t := hi.elim
    (fun h => ⟨(0,false),h ▸ hx⟩) (fun h => ⟨(0,true),h ▸ hy⟩)
  obtain ⟨j,ej⟩ : ∃ j, E.neighbor j=B.G.terminal l := hj.elim
    (fun h => ⟨(0,false),h ▸ hu⟩) (fun h => ⟨(0,true),h ▸ hz⟩)
  have fw := across ▸ fp false
  have gv := back ▸ gp false
  have bound := rebates f g (D.arm i) (E.arm j) (apart D E (across ▸ D.away _).symm i j t l ei ej)
    (terminal_rebate D f g i a b t ei fv gv ab at_ bt)
    (terminal_rebate E f g j a b l ej fw gw ab al bl)
  have different : pinJoin f g ≠ SaturatedCenter.pin B.G := by
    intro e
    have ev := congrArg (fun h : Pinned B.G => h.val v) e
    change join (f.val v) (g.val v) = (SaturatedCenter.pin B.G).val v at ev
    rw [fv,natural_join,SaturatedCenter.pin_ordinary D.ordinary] at ev
    cases a <;> contradiction
  linarith only [bound,cf,cg,floor_price B (pinMeet f g),B.price_gap _ different,floor_price B (pinJoin g f)]

end Karzanov.DoubleClique.Island
