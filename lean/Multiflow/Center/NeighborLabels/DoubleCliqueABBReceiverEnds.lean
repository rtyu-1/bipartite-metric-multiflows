import Multiflow.Center.NeighborLabels.DoubleCliqueAABReceiverEnds

/-! At an ABB source the two inactive sharp pins label the neighbor of its
active port by distinct opposite roots. Both pins are geodesic on the same
all-half stock, fixing the opposite-bank pair and orienting the shared arm. -/
variable {centerOrigin : Karzanov.DoubleClique.Island.CenterOrigin}

namespace Karzanov.DoubleClique.Island.ExteriorPrice
noncomputable section
open SingleArm CenterSplit SplitMetric PriceFour.Mixed
open private slices four_zero hits slot_ordinary from Multiflow.Center.TerminalArms.DoubleCliqueTwoActiveReceiver
open private opposite_sharp dist_zero from Multiflow.Center.NeighborLabels.DoubleCliqueABBCornerTraffic
open private distance_class from Multiflow.Center.Matchings.DoubleCliqueCenterTopologyLeafColor
open private positive_use from Multiflow.Existence.Reassembly.DoubleCliquePortGeometryArm
open private use_iff from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourLocked
open private d_symm from Multiflow.Model.TerminalMetrics.DoubleCliqueSplitMetric
variable {n m : ℕ} {B : CenterCase n m centerOrigin} {v w : Fin B.G.nV}
  {D : FourFork B.G B.c v} {E : FourFork B.G B.c w} {s t : Terminal n m}

structure ABBDirectedTurnEnds {G : Network n m} (s b d t : Terminal n m) (h : Fin 3)
    (p : Route G) (l r : Fin 4) : Prop where
  sharedIn : l=ordinaryPort h → p.src=s
  sharedOut : r=ordinaryPort h → p.dst=s
  armIn : l=0 → p.src=t
  armOut : r=0 → p.dst=t
  otherBank : dist s p.src=1 → (p.src=b ∧ p.dst=d) ∨ (p.src=d ∧ p.dst=b)

def ABBReceivingEnds (E : FourFork B.G B.c w) (F : Stock B.G) (s b d t : Terminal n m) (h : Fin 3) : Prop :=
  ∀ a∈F, 0<a.2 → ∀ (l r : Fin 4),
    Through (P:=ports E) (s:=B.G.terminal a.1.src) (t:=B.G.terminal a.1.dst) a.1.steps l r →
      ABBDirectedTurnEnds s b d t h a.1 l r

theorem ABBReceivingEnds.shared_rooted {F : Stock B.G} {b d : Terminal n m} {h : Fin 3}
    (ends : ABBReceivingEnds E F s b d t h) :
    ∀ a∈F, 0<a.2 → a.1.uses ((ports E).edge (ordinaryPort h))=true → a.1.src=s ∨ a.1.dst=s := by
  intro a ha pos used
  rcases decompose (ports E) (covers_ports E B.one) a.1.steps a.1.walksTo a.1.simple
    (E.ordinary _).symm (E.ordinary _).symm with off|⟨l,r,_,⟨T⟩⟩
  · exact (off _ (List.contains_iff_mem.mp used) ⟨_,rfl⟩).elim
  · have e := ends a ha pos l r T
    rcases (use_iff (E.arm.injective.comp slot_bijective.1) a.1 T _).mp used with hl|hr
    · exact Or.inl (e.sharedIn hl.symm)
    · exact Or.inr (e.sharedOut hr.symm)

private theorem opposite_transfer (s a z : Terminal n m) (az : dist a z=2) (sz : dist s z=1) :
    dist s a=1 := by
  cases s <;> cases a <;> cases z <;> simp_all [dist] <;> split_ifs at * <;> simp_all

/-- The full receiving arm witnesses a terminal on the designated pair
whenever its actual root lies on the opposite bank. -/
theorem ABBReceivingEnds.receiver_root_cases {F : Stock B.G} {b d : Terminal n m} {h : Fin 3}
    (ends : ABBReceivingEnds E F s b d t h) (R : SingleArm E t)
    (valid : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F) (op : dist s t=1) :
    t=b ∨ t=d := by
  have arm := E.joined (0,false)
  rw [R.root] at arm
  have inc : (B.G.edge ((ports E).edge 0)).1=B.G.terminal t ∨ (B.G.edge ((ports E).edge 0)).2=B.G.terminal t := by
    rcases arm with a|a <;> simp [ports,slot,a]
  have full := incident_full_of_terminalLoad valid t (sat.1 t) _ inc
  obtain ⟨p,q,hq,pos,used⟩ := positive_use F _ (by rw [full,B.one]; norm_num)
  have on := end_of_used_arm p arm used
  have bank : dist s p.src=1 := on.elim (fun eq => eq ▸ op)
    (fun eq => opposite_transfer s p.src p.dst (sat.2 (p,q) hq pos) (eq ▸ op))
  rcases decompose (ports E) (covers_ports E B.one) p.steps p.walksTo p.simple
    (E.ordinary _).symm (E.ordinary _).symm with off|⟨l,r,_,⟨T⟩⟩
  · exact (off _ (List.contains_iff_mem.mp used) ⟨0,rfl⟩).elim
  · rcases (ends (p,q) hq pos l r T).otherBank bank with ⟨left,right⟩|⟨left,right⟩
    · exact on.elim (fun h => Or.inl (h.trans left)) (fun h => Or.inr (h.trans right))
    · exact on.elim (fun h => Or.inr (h.trans left)) (fun h => Or.inl (h.trans right))

/-- Once the receiving root is one of the opposite nominees, every
positive route on its true arm goes to the other one. -/
theorem ABBReceivingEnds.arm_partner {F : Stock B.G} {b d : Terminal n m} {h : Fin 3}
    (ends : ABBReceivingEnds E F s b d t h) (sat : SaturatedPairing B.G B.c F) (op : dist s t=1)
    (bd : b≠d) (u : Terminal n m) (pair : (t=b ∧ u=d) ∨ (t=d ∧ u=b)) : ReceivingArmEnds E F t u := by
  intro a ha pos l r T
  have e := ends a ha pos l r T
  constructor
  · intro hl
    have arm := e.armIn hl
    have bank : dist s a.1.src = 1 := arm ▸ op
    rcases e.otherBank bank with ⟨b₁,d₂⟩|⟨d₁,b₂⟩ <;> rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      first | exact ⟨arm,by assumption⟩ | exact (bd (b₁.symm.trans arm)).elim | exact (bd (arm.symm.trans d₁)).elim
  · intro hr
    have arm := e.armOut hr
    have bank := opposite_transfer s a.1.src a.1.dst (sat.2 a ha pos) (arm ▸ op)
    rcases e.otherBank bank with ⟨b₁,d₂⟩|⟨d₁,b₂⟩ <;> rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      first | exact ⟨by assumption,arm⟩ | exact (bd (b₂.symm.trans arm)).elim | exact (bd (arm.symm.trans d₂)).elim

private theorem opposite_color (u x y : Terminal n m) (ux : dist u x=1) (uy : dist u y=1) : terminalBlue x = terminalBlue y := by
  cases u <;> cases x <;> cases y <;> simp_all [dist,terminalBlue] <;> split_ifs at * <;> simp_all

private theorem shared_source (s b d x y : Terminal n m) (bd : b≠d)
    (first : dist x s + dist b y ≤ 1) (second : dist x s + dist d y ≤ 1) : x=s := by
  by_contra ne
  have pos : dist x s≠0 := fun h => ne (dist_zero h)
  exact bd ((dist_zero (a:=b) (b:=y) (by omega)).trans (dist_zero (a:=d) (b:=y) (by omega)).symm)

/-- On any all-half corner stock, the two restored opposite witnesses
simultaneously determine the receiving-side path restrictions. -/
theorem SingleArm.abb_receiver_ends_of_stock (S : SingleArm D s) (R : SingleArm E t)
    (F : Stock B.G) (valid : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F)
    (caps : ∀ l, load F (D.arm (port l)) ≤ 1/2)
    (i j k h : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (across : D.neighbor (port i)=w) (back : E.neighbor (port h)=v)
    (b d : Terminal n m) (sb : dist s b=1) (sd : dist s d=1) (bd : b≠d)
    (sharp_j : S.price (barrierRow s b j) = -2) (sharp_k : S.price (barrierRow s d k) = -2) :
    load F ((ports E).edge (ordinaryPort h))=1/2 ∧ ABBReceivingEnds E F s b d t h := by
  obtain ⟨full,_,gb⟩ := opposite_sharp S F valid sat caps j i k ij.symm jk ik b sb sharp_j
  obtain ⟨_,_,gd⟩ := opposite_sharp S F valid sat caps k i j ik.symm jk.symm ij d sd sharp_k
  have fullE : load F ((ports E).edge (ordinaryPort h))=1/2 := by
    change load F (E.arm (slot (ordinaryPort h)))=_
    rwa [slot_ordinary,← R.shared_arm_eq i h across back]
  let pin (q : Fin 3) (x : Terminal n m) := restoredPin S (barrierRow s x q) (natural s)
  have receiver (q : Fin 3) (neq : q≠i) (x : Terminal n m) : (pin q x).val (ports E).center = natural x := by
    have e := S.restored_neighbor (barrierRow s x q) (natural s) i
    change (pin q x).val (D.neighbor (slot (ordinaryPort i))) = _ at e
    rw [slot_ordinary,across] at e
    simpa [pin,barrierRow,barrier,neq] using e
  have shared (q : Fin 3) (x : Terminal n m) : (pin q x).val ((ports E).neighbor (ordinaryPort h))=natural s := by
    change (pin q x).val (E.neighbor (slot (ordinaryPort h))) = _
    rw [slot_ordinary,back]
    exact D.atSite_here ..
  refine ⟨fullE,?_⟩
  intro a ha pos l r T
  let p := a.1
  have two : dist p.src p.dst=2 := sat.2 a ha pos
  have side (q : Fin 3) (x : Terminal n m) (neq : q≠i) (opp : dist s x=1)
      (geo : pathLength (lengthOf (pin q x).val) p=dist p.src p.dst) :
      (l=ordinaryPort h → dist p.src s + dist x p.dst ≤ 1) ∧
      (r=ordinaryPort h → dist p.dst s + dist x p.src ≤ 1) ∧
      SplitMetric.d (natural p.src) (natural x) + SplitMetric.d (natural x) (natural p.dst) ≤ 4 := by
    have g := slices (ports E) (pin q x) p T geo
    dsimp only at g
    rw [receiver q neq x,two] at g
    norm_num at g
    have sym (u z : Terminal n m) : dist u z=dist z u := by cases u <;> cases z <;> simp [dist,eq_comm]
    refine ⟨?_,?_,g.2.2⟩
    · rintro rfl
      have u := g.1
      rw [shared] at u
      simp only [SplitMetric.d,natural_distance,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,sym x s,opp] at u
      exact_mod_cast (show (dist p.src s : ℝ) + dist x p.dst ≤ 1 by linarith only [u])
    · rintro rfl
      have u := g.2.1
      rw [shared] at u
      simp only [SplitMetric.d,natural_distance,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,sym x s,opp,sym s p.dst,sym p.src x] at u
      exact_mod_cast (show (dist p.dst s : ℝ) + dist x p.src ≤ 1 by linarith only [u])
  have first := side j b ij.symm sb (gb a ha pos)
  have second := side k d ik.symm sd (gd a ha pos)
  let g := SaturatedCenter.pin B.G
  have central : pathLength (lengthOf g.val) p=dist p.src p.dst :=
    tight_of_positive_weight (pinned_admissible _ g.property) valid
      (((ceiling_iff_saturated valid).mpr sat).trans (SaturatedCenter.pin_minimum F valid sat).2.symm) a ha pos
  have cv : g.val (ports E).center=.center := SaturatedCenter.pin_ordinary E.ordinary
  have root : g.val ((ports E).neighbor 0)=natural t := (congrArg g.val R.root).trans (g.property t)
  have cd (x : Terminal n m) : SplitMetric.d .center (natural x)=2 := by cases x <;> norm_num [SplitMetric.d,natural,siteDist]
  have ctr := slices (ports E) g p T central
  dsimp only at ctr
  rw [cv,two] at ctr
  norm_num at ctr
  refine ⟨fun hl => shared_source s b d p.src p.dst bd (first.1 hl) (second.1 hl),
    fun hr => shared_source s b d p.dst p.src bd (first.2.1 hr) (second.2.1 hr),?_,?_,?_⟩
  · rintro rfl
    have u := ctr.1
    rw [root,cd,cd] at u
    exact four_zero (by linarith only [u])
  · rintro rfl
    have u := ctr.2.1
    rw [root,cd,d_symm (natural p.src) .center,cd] at u
    exact (four_zero (by linarith only [u])).symm
  · intro opposite
    have hb := hits two (opposite_color s p.src b opposite sb) first.2.2
    have hd := hits two (opposite_color s p.src d opposite sd) second.2.2
    rcases hb with h|h <;> rcases hd with q|q
    · exact (bd (h.symm.trans q)).elim
    · exact Or.inl ⟨h,q⟩
    · exact Or.inr ⟨q,h⟩
    · exact (bd (h.symm.trans q)).elim

end
end Karzanov.DoubleClique.Island.ExteriorPrice

namespace Karzanov.DoubleClique
open Island Island.ExteriorPrice Island.ExteriorPrice.SingleArm Island.CenterSplit
variable {n m : ℕ} {B : CenterCase n m centerOrigin} {v w : Fin B.G.nV}
  {D : FourFork B.G B.c v} {E : FourFork B.G B.c w} {s t : Terminal n m} {S : SingleArm D s}

/-- The ABB all-half stock, with the shared load and both actual opposite
endpoint roots exposed at the receiving star. -/
theorem NaturalArmWitnesses.abb_receiver (W : NaturalArmWitnesses S) (R : SingleArm E t)
    (hn : 3≤n) (hm : 3≤m) (dual : ∀ G : Network n m, PinnedDuality G)
    (i j k h : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (across : D.neighbor (port i)=w) (back : E.neighbor (port h)=v)
    (bj : dist s (W.root j)=1) (dk : dist s (W.root k)=1) :
    ∃ F : Stock B.G, Feasible B.G B.c F ∧ SaturatedPairing B.G B.c F ∧
      (∀ l, load F (D.arm (port l)) ≤ 1/2) ∧ load F ((ports E).edge (ordinaryPort h))=1/2 ∧
      ABBReceivingEnds E F s (W.root j) (W.root k) t h := by
  obtain ⟨F,valid,sat,bounds⟩ := (W.half_corner_iff hn hm dual (fun _ => true)).2
    ⟨⟨0,1,by decide,rfl,rfl⟩,fun _ _ _ _ => rfl⟩
  have caps (l) : load F (D.arm (port l)) ≤ 1/2 := by simpa using bounds l
  have distinct : W.root j ≠ W.root k := fun eq => W.table.distinct_opposite j k jk bj rfl (by rw [eq])
  have data := S.abb_receiver_ends_of_stock R F valid sat caps i j k h ij ik jk across back
    _ _ bj dk distinct (W.price _) (W.price _)
  exact ⟨F,valid,sat,caps,data⟩

end Karzanov.DoubleClique
