import Multiflow.Center.TerminalArms.DoubleCliqueSameDoubleArmAdjacency
import Multiflow.Center.TerminalArms.DoubleCliqueActiveNeighborInventory
import Multiflow.Model.Duality.DoubleCliqueWeightedUncrossing

/-! Opposite-bank double-arm sites cannot share an ordinary edge in a
unique-center obstruction. The meet of their two original blockers is
a common midpoint. Resetting both sites reduces its cost to the floor. -/
variable {centerOrigin : Karzanov.DoubleClique.Island.CenterOrigin}

namespace Karzanov.DoubleClique.Island
open SitePrice
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {v : Fin G.nV}

private theorem change_at (D : FourFork G c v) (f : Pinned G) (z : Site n m) :
    2*pinnedCost c (D.atSite f z) +
        (∑ i : FourPorts, (siteDist (f.val v) (f.val (D.neighbor i)):ℝ)) =
      2*pinnedCost c f + (∑ i : FourPorts, (siteDist z (f.val (D.neighbor i)):ℝ)) := by
  rw [D.oldPrice_eq,D.oldPrice_eq,D.exterior_unchanged]
  simp only [FourFork.starScore,D.atSite_arm,D.length_arm,← Finset.sum_div]
  ring

private theorem one_mid (a b : Terminal n m) (cross : dist a b=1) :
    siteDist .center (meet (natural a) (natural b))=1 := by
  cases a <;> cases b <;> simp_all [dist,natural,meet,siteDist] <;> split_ifs at cross <;> contradiction

private theorem side_mid (a b x : Terminal n m) (cross : dist a b=1) (far : dist a x=2 ∨ dist b x=2) :
    siteDist (meet (natural a) (natural b)) (natural x)=3 := by
  cases a <;> cases b <;> cases x <;> simp_all [dist,natural,meet,siteDist,leftPrice,rightPrice] <;>
    first | (intro e; exact far e.symm) | (split_ifs at *; simp_all)

private theorem meet_price (B : CenterCase n m centerOrigin) (v : Fin B.G.nV) (ord : CutParity.Ordinary B.G v)
    (f g : Pinned B.G) (a b : Terminal n m) (fv : f.val v=natural a) (gv : g.val v=natural b)
    (sf : pinnedCost B.c f=terminalCeiling B.G B.c+1) (sg : pinnedCost B.c g=terminalCeiling B.G B.c+1) :
    pinnedCost B.c (pinMeet f g) ≤ terminalCeiling B.G B.c+1 := by
  have gap (h k : Pinned B.G) (t : Terminal n m) (ht : h.val v=natural t) :
      terminalCeiling B.G B.c+1 ≤ pinnedCost B.c (pinJoin h k) := by
    apply B.price_gap
    intro eq
    have ev := congrArg (fun p : Pinned B.G => p.val v) eq
    change join (h.val v) (k.val v) = (SaturatedCenter.pin B.G).val v at ev
    rw [ht,SaturatedCenter.pin_ordinary ord] at ev
    cases t <;> contradiction
  have bound := fee_uncross (fun e => (B.c e:ℝ)) (fun _ => Nat.cast_nonneg _) f g
  change 2*pinnedCost B.c (pinMeet f g) + pinnedCost B.c (pinJoin f g) + pinnedCost B.c (pinJoin g f) ≤ _ at bound
  change _ ≤ 2*(pinnedCost B.c f+pinnedCost B.c g) at bound
  linarith only [bound,gap f g a fv,gap g f b gv,sf,sg]

private theorem clear (B : CenterCase n m centerOrigin) {v w : Fin B.G.nV}
    (D : FourFork B.G B.c v) (E : FourFork B.G B.c w) (x y u t : Terminal n m)
    (dx : D.neighbor (0,false)=B.G.terminal x) (dy : D.neighbor (0,true)=B.G.terminal y)
    (eu : E.neighbor (0,false)=B.G.terminal u) (et : E.neighbor (0,true)=B.G.terminal t)
    (across : D.neighbor (1,false)=w) (back : E.neighbor (1,false)=v)
    (other : D.neighbor (1,true)≠w) (other' : E.neighbor (1,true)≠v)
    (ordinary : CutParity.Ordinary B.G (D.neighbor (1,true)))
    (f : Pinned B.G) (M : Site n m) (fv : f.val v=M) (fw : f.val w=M)
    (radius : siteDist .center M=1) (mx : siteDist M (natural x)=3) (my : siteDist M (natural y)=3)
    (mu : siteDist M (natural u)=3) (mt : siteDist M (natural t)=3)
    (low : pinnedCost B.c f ≤ terminalCeiling B.G B.c + 1) : False := by
  let g := D.atSite f .center
  let h := E.atSite g .center
  have vw : v≠w := back ▸ E.away (1,false)
  have gw : g.val w=M := by simpa only [g,FourFork.atSite,if_neg vw.symm] using fw
  have gv : g.val v=.center := D.atSite_here .. 
  have free : g.val (E.neighbor (1,true))=f.val (E.neighbor (1,true)) := if_neg other'
  have center (a : Terminal n m) : siteDist .center (natural a)=2 := by cases a <;> rfl
  have self (z : Site n m) : siteDist z z=0 := (siteDist_eq_zero z z).mpr rfl
  have first := change_at D f .center
  have last := change_at E g .center
  change 2 * pinnedCost B.c g + _ = _ at first
  change 2 * pinnedCost B.c h + _ = _ at last
  simp only [Fintype.sum_prod_type,Fin.sum_univ_two,Fintype.sum_bool,dx,dy,f.property,across,fv,fw,
    self,mx,my,center,radius,Nat.cast_ofNat,Nat.cast_zero] at first
  simp only [Fintype.sum_prod_type,Fin.sum_univ_two,Fintype.sum_bool,eu,et,g.property,back,gw,gv,
    self,mu,mt,center,free,siteDist_symm M .center,radius,Nat.cast_ofNat,Nat.cast_zero] at last
  have rise (z : Site n m) : (siteDist .center z : ℝ) ≤ 1 + siteDist M z := by
    have tr := siteDist_triangle .center M z
    rw [radius] at tr
    exact_mod_cast tr
  have equal : h = SaturatedCenter.pin B.G := by
    by_contra diff
    linarith only [B.price_gap h diff,low,first,last,rise (f.val (D.neighbor (1,true))),rise (f.val (E.neighbor (1,true)))]
  have fixed : f.val (D.neighbor (1,true))=.center := by
    have off : h.val (D.neighbor (1,true)) = f.val (D.neighbor (1,true)) := by
      simp only [h,g,FourFork.atSite,if_neg other,if_neg (D.away _)]
    rw [← off,equal,SaturatedCenter.pin_ordinary ordinary]
  rw [fixed,self,siteDist_symm M .center,radius] at first
  obtain ⟨F,valid,sat⟩ := B.saturated
  have floor := (SaturatedCenter.pin_minimum F valid sat).2
  rw [equal] at last
  norm_num at first last
  linarith only [floor,low,first,last,rise (f.val (E.neighbor (1,true)))]

/-- The terminal pairs of two neighboring double-arm sites cannot belong
to opposite banks. Slots 2 and 3 are the shared and exterior ordinary arms. -/
theorem CenterCase.no_opposite_double_neighbors (B : CenterCase n m centerOrigin) {v w : Fin B.G.nV}
    (D : FourFork B.G B.c v) (E : FourFork B.G B.c w) (dual : ∀ H : Network n m, PinnedDuality H)
    (x y u t : Terminal n m)
    (dx : D.neighbor (0,false)=B.G.terminal x) (dy : D.neighbor (0,true)=B.G.terminal y)
    (eu : E.neighbor (0,false)=B.G.terminal u) (et : E.neighbor (0,true)=B.G.terminal t)
    (dord : ∀ j : Bool, CutParity.Ordinary B.G (D.neighbor (1,j)))
    (eord : ∀ j : Bool, CutParity.Ordinary B.G (E.neighbor (1,j)))
    (across : D.neighbor (1,false)=w) (back : E.neighbor (1,false)=v)
    (opp : dist x u=1) : False := by
  obtain ⟨a,f,fv,fn,ax,ay,sf⟩ := B.double_arm_blocker D (dual _) x y dx dy dord
  obtain ⟨b,g,gw,gn,bu,bt,sg⟩ := B.double_arm_blocker E (dual _) u t eu et eord
  have fw := across ▸ fn false
  have gv := back ▸ gn false
  have cross : dist a b=1 := by
    cases a <;> cases x <;> cases u <;> cases b <;> simp_all [dist] <;> split_ifs at * <;> simp_all
  have mf : (pinMeet f g).val v = meet (natural a) (natural b) := congrArg₂ meet fv gv
  have mg : (pinMeet f g).val w = meet (natural a) (natural b) := congrArg₂ meet fw gw
  have other : D.neighbor (1,true)≠w := across ▸ (B.neighbors_injective dual x D).ne (by decide)
  have other' : E.neighbor (1,true)≠v := back ▸ (B.neighbors_injective dual u E).ne (by decide)
  exact clear B D E x y u t dx dy eu et across back other other' (dord true) (pinMeet f g) _ mf mg
    (one_mid a b cross) (side_mid a b x cross (.inl ax)) (side_mid a b y cross (.inl ay))
    (side_mid a b u cross (.inr bu)) (side_mid a b t cross (.inr bt)) (meet_price B v D.ordinary f g a b fv gv sf sg)

/-- Two double-arm sites cannot be adjacent, regardless of the terminal
banks or overlap between their sets of roots. -/
theorem CenterCase.no_double_neighbors (B : CenterCase n m centerOrigin) {v w : Fin B.G.nV}
    (D : FourFork B.G B.c v) (E : FourFork B.G B.c w) (dual : ∀ H : Network n m, PinnedDuality H)
    (x y u t : Terminal n m)
    (dx : D.neighbor (0,false)=B.G.terminal x) (dy : D.neighbor (0,true)=B.G.terminal y)
    (eu : E.neighbor (0,false)=B.G.terminal u) (et : E.neighbor (0,true)=B.G.terminal t)
    (across : D.neighbor (1,false)=w) (back : E.neighbor (1,false)=v)
    (lastD : CutParity.Ordinary B.G (D.neighbor (1,true))) (lastE : CutParity.Ordinary B.G (E.neighbor (1,true))) :
    False := by
  by_cases opp : dist x u=1
  · apply B.no_opposite_double_neighbors D E dual x y u t dx dy eu et _ _ across back opp
    · intro j; cases j <;> first | exact across ▸ E.ordinary | exact lastD
    · intro j; cases j <;> first | exact back ▸ D.ordinary | exact lastE
  · exact B.no_same_double_neighbors D E dual x y u t dx dy eu et across back lastD lastE opp

/-- Both ordinary neighbors of a double-arm vertex have exactly one
terminal arm. The receiving fork identifies the shared physical edge. -/
theorem CenterCase.double_arm_neighbor_single (B : CenterCase n m centerOrigin) {v : Fin B.G.nV}
    (D : FourFork B.G B.c v) (hn : 2≤n) (hm : 2≤m) (dual : ∀ H : Network n m, PinnedDuality H)
    (x y : Terminal n m) (dx : D.neighbor (0,false)=B.G.terminal x) (dy : D.neighbor (0,true)=B.G.terminal y)
    (ord : ∀ j : Bool, CutParity.Ordinary B.G (D.neighbor (1,j))) (j : Bool) :
    ∃ (E : FourFork B.G B.c (D.neighbor (1,j))) (t : Terminal n m), ExteriorPrice.SingleArm E t ∧
      E.neighbor (1,false)=v ∧ E.arm (1,false)=D.arm (1,j) := by
  obtain ⟨E,back,edge,⟨t,T⟩|⟨u,t,eu,et,_,last⟩⟩ := D.receiver_cases_at x hn hm dual (1,j) (ord j)
  · exact ⟨E,t,T,back,edge⟩
  · exfalso
    cases j
    · exact B.no_double_neighbors D E dual x y u t dx dy eu et rfl back (ord true) last
    · let A := D.permuted (Equiv.swap ((1,false) : FourPorts) (1,true))
      exact B.no_double_neighbors A E dual x y u t dx dy eu et rfl back (ord false) last

end Karzanov.DoubleClique.Island
