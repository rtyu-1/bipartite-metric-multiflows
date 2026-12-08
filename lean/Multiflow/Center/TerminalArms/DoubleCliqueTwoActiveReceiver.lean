import Multiflow.Center.TerminalArms.DoubleCliqueActiveCorner
import Multiflow.Existence.Reassembly.DoubleCliquePortGeometryArm

/-! The two sharp same-side pins at a retained pair of ports constrain
every positive path through the opposite endpoint of their shared edge.
The port order identifies the true terminal on each exterior fragment. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.ExteriorPrice
noncomputable section
open SingleArm CenterSplit SplitMetric Rooted PriceFour.Mixed
open private chain framed edge_on from Multiflow.Center.Configuration.DoubleCliqueArmedSplitRootedRoute
open private route_sum from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourSlices
open private d_triangle d_symm d_nonneg from Multiflow.Model.TerminalMetrics.DoubleCliqueSplitMetric
open private positive_use from Multiflow.Existence.Reassembly.DoubleCliquePortGeometryArm
open private distance_class from Multiflow.Center.Matchings.DoubleCliqueCenterTopologyLeafColor
open private neighbor_unique from Multiflow.Existence.Reductions.DoubleCliqueNaturalReductionParallel
open private use_iff from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourLocked
variable {n m : ℕ} {B : CenterCase n m centerOrigin} {v w : Fin B.G.nV}
  {D : FourFork B.G B.c v} {E : FourFork B.G B.c w} {s t : Terminal n m}

/-- Endpoints for a route entering the receiving star through l and leaving
through r. Shared-port statements keep the traversal order. -/
structure DirectedTurnEnds {G : Network n m} (s c t : Terminal n m) (h : Fin 3)
    (p : Route G) (l r : Fin 4) : Prop where
  sharedIn : l=ordinaryPort h → p.src=s ∧ p.dst=c
  sharedOut : r=ordinaryPort h → p.src=c ∧ p.dst=s
  armIn : l=0 → p.src=t
  armOut : r=0 → p.dst=t
  sameBank : terminalBlue p.src = terminalBlue s → (p.src=s ∧ p.dst=c) ∨ (p.src=c ∧ p.dst=s)

def ReceivingTurnEnds (E : FourFork B.G B.c w) (F : Stock B.G) (s c t : Terminal n m) (h : Fin 3) : Prop :=
  ∀ a∈F, 0<a.2 → ∀ l r : Fin 4,
    Through (P:=ports E) (s:=B.G.terminal a.1.src) (t:=B.G.terminal a.1.dst) a.1.steps l r →
      DirectedTurnEnds s c t h a.1 l r

/-- Forgetting orientation gives the rooted-path input of the receiving
star's five-turn polytope. -/
theorem ReceivingTurnEnds.shared_rooted {F : Stock B.G} {c : Terminal n m} {h : Fin 3}
    (ends : ReceivingTurnEnds E F s c t h) :
    ∀ a∈F, 0<a.2 → a.1.uses ((ports E).edge (ordinaryPort h))=true → a.1.src=s ∨ a.1.dst=s := by
  intro a ha pos used
  rcases decompose (ports E) (covers_ports E B.one) a.1.steps a.1.walksTo a.1.simple
    (E.ordinary _).symm (E.ordinary _).symm with off|⟨l,r,_,⟨T⟩⟩
  · exact (off _ (List.contains_iff_mem.mp used) ⟨_,rfl⟩).elim
  · have data := ends a ha pos l r T
    rcases (use_iff (E.arm.injective.comp slot_bijective.1) a.1 T (ordinaryPort h)).mp used with hl|hr
    · exact Or.inl (data.sharedIn hl.symm).1
    · exact Or.inr (data.sharedOut hr.symm).2

/-- A receiving true arm on the near bank can lead only to one of the two
named terminals. Its full unit load supplies an actual positive path. -/
theorem ReceivingTurnEnds.receiver_root_cases {F : Stock B.G} {c : Terminal n m} {h : Fin 3}
    (ends : ReceivingTurnEnds E F s c t h) (R : SingleArm E t)
    (valid : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F) (bank : dist s t ≠ 1) :
    t=s ∨ t=c := by
  have color : terminalBlue t = terminalBlue s := by cases s <;> cases t <;> simp_all [dist,terminalBlue]
  have arm := E.joined (0,false)
  rw [R.root] at arm
  have inc : (B.G.edge ((ports E).edge 0)).1 = B.G.terminal t ∨
      (B.G.edge ((ports E).edge 0)).2 = B.G.terminal t := by
    rcases arm with a|a <;> simp [ports,slot,a]
  have full := incident_full_of_terminalLoad valid t (sat.1 t) _ inc
  obtain ⟨p,q,hq,pos,used⟩ := positive_use F _ (by rw [full,B.one]; norm_num)
  have z := sat.2 (p,q) hq pos
  have on := end_of_used_arm p arm used
  have blue : terminalBlue p.src = terminalBlue s := by
    rcases on with ts|td
    · exact (congrArg terminalBlue ts.symm).trans color
    · exact ((distance_class _ _).1 z).2.trans ((congrArg terminalBlue td.symm).trans color)
  rcases decompose (ports E) (covers_ports E B.one) p.steps p.walksTo p.simple
    (E.ordinary _).symm (E.ordinary _).symm with off|⟨l,r,_,⟨T⟩⟩
  · exact (off _ (List.contains_iff_mem.mp used) ⟨0,rfl⟩).elim
  · rcases (ends (p,q) hq pos l r T).sameBank blue with ⟨hs,hc⟩|⟨hc,hs⟩
    · exact on.elim (fun h => Or.inl (h.trans hs)) (fun h => Or.inr (h.trans hc))
    · exact on.elim (fun h => Or.inr (h.trans hc)) (fun h => Or.inl (h.trans hs))

private theorem four_zero {x y : Terminal n m} (h : d (natural x) (natural y) ≤ 0) : x=y :=
  PriceFour.roots_equal ((siteDist_eq_zero _ _).mp (Nat.le_zero.mp (by unfold d at h; exact_mod_cast h)))

private theorem slices {G : Network n m} (P : Ports G) (f : Pinned G) (p : Route G)
    {l r : Fin 4} (T : Through (P:=P) (s:=G.terminal p.src) (t:=G.terminal p.dst) p.steps l r)
    (geo : pathLength (lengthOf f.val) p=dist p.src p.dst) :
    let a := natural p.src
    let b := natural p.dst
    let x := f.val P.center
    let L := f.val (P.neighbor l)
    let R := f.val (P.neighbor r)
    let m := 2*(dist p.src p.dst : ℝ)
    d a L + d x L + d x b ≤ m ∧ d a x + d x R + d R b ≤ m ∧ d a x + d x b ≤ m := by
  have total := framed f p geo
  rw [route_sum p T,edge_on,edge_on] at total
  have lo := chain f T.head T.left
  have hi := chain f T.tail T.right
  rw [f.property] at lo hi
  have left := d_triangle (natural p.src) (f.val (P.neighbor l)) (f.val P.center)
  have right := d_triangle (f.val P.center) (f.val (P.neighbor r)) (natural p.dst)
  rw [d_symm (f.val (P.neighbor l)) (f.val P.center)] at left
  dsimp only
  exact ⟨by linarith only [lo,hi,total,right],by linarith only [lo,hi,total,left],
    by linarith only [lo,hi,total,left,right]⟩

private theorem slot_ordinary (i : Fin 3) : slot (ordinaryPort i) = port i := by fin_cases i <;> rfl

/-- The two forks identify the same physical edge when their indicated
ordinary neighbors are each other's center. -/
theorem SingleArm.shared_arm_eq (R : SingleArm E t) (i h : Fin 3)
    (across : D.neighbor (port i)=w) (back : E.neighbor (port h)=v) :
    D.arm (port i) = E.arm (port h) := by
  have near := D.joined (port i)
  rw [across] at near
  obtain ⟨l,hl⟩ := covers_ports E B.one _ _ near.symm
  have far := (ports E).joins l
  rw [hl] at far
  have vertex := neighbor_unique far near.symm
  have tags : slot l = port h := R.injective (vertex.trans back.symm)
  change E.arm (slot l) = D.arm (port i) at hl
  rwa [tags,eq_comm] at hl

private theorem hits {a b x : Terminal n m} (ab : dist a b=2) (bank : terminalBlue a = terminalBlue x)
    (via : d (natural a) (natural x) + d (natural x) (natural b) ≤ 4) : a=x ∨ b=x := by
  simp only [d,natural_distance,Nat.cast_mul,Nat.cast_ofNat] at via
  have sum : dist a x + dist x b ≤ 2 := by
    exact_mod_cast (show (dist a x : ℝ) + dist x b ≤ 2 by linarith only [via])
  cases a <;> cases b <;> cases x <;> simp_all [dist,terminalBlue] <;> split_ifs at * <;> simp_all

/-- Choosing the common half-capacity corner produces both a receiving
endpoint certificate and simultaneous near-edge bounds on one stock. -/
theorem SingleArm.two_active_receiver (S : SingleArm D s) (R : SingleArm E t)
    (hn : 3≤n) (hm : 3≤m) (dual : ∀ G : Network n m, PinnedDuality G)
    (i j k h : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (across : D.neighbor (port i)=w) (back : E.neighbor (port h)=v)
    (c : Terminal n m) (same : dist s c=2) (sharp_i : S.price (barrierRow s c i) = -2)
    (sharp_j : S.price (barrierRow s c j) = -2) :
    ∃ F : Stock B.G, Feasible B.G B.c F ∧ SaturatedPairing B.G B.c F ∧
      (∀ l, load F (D.arm (port l)) ≤ 1/2) ∧ load F ((ports E).edge (ordinaryPort h))=1/2 ∧
      ReceivingTurnEnds E F s c t h := by
  obtain ⟨F,valid,sat,empty,active⟩ := S.two_corner_root_pairs (dual B.G) i j k ij ik jk c same sharp_i sharp_j
    (S.two_active_corner_rows hn hm dual c same i j k ij ik jk sharp_i sharp_j)
  have fi := (active i (.inl rfl)).1
  have fj := (active j (.inr rfl)).1
  have caps (l : Fin 3) : load F (D.arm (port l))≤1/2 := by
    have all := (by decide +kernel : ∀ i j k : Fin 3, i≠j → i≠k → j≠k →
      ∀ l : Fin 3, (l=i ∨ l=j) ∨ l=k) i j k ij ik jk l
    rcases all with kept|rfl
    · exact (active l kept).1.le
    · rw [empty]; norm_num
  have shared := R.shared_arm_eq i h across back
  have farHalf : load F ((ports E).edge (ordinaryPort h))=1/2 := by
    change load F (E.arm (slot (ordinaryPort h)))=_
    rwa [slot_ordinary,← shared]
  let f (l : Fin 3) := restoredPin S (barrierRow s c l) (natural s)
  have geodesic (l r : Fin 3) (lr : l≠r) (lk : l≠k) (rk : r≠k)
      (full : load F (D.arm (port r)) = 1/2) (sharp : S.price (barrierRow s c l) = -2)
      (a) (ha : a∈F) (pos : 0<a.2) : pathLength (lengthOf (f l).val) a.1 = dist a.1.src a.1.dst := by
    apply ((S.loaded_star F valid sat (barrierRow s c l) (natural s)).2 ?_).1 a ha pos
    rw [loaded_barrier_star F s c l r k lr lk rk,same,sharp]
    change _ + _ * _ * (load F (D.arm (slot (ordinaryPort r))) + load F (D.arm (slot (ordinaryPort k)))) = _
    rw [slot_ordinary,slot_ordinary,full,empty]; norm_num
  have pin (l) : (f l).val w = barrierRow s c l i := by
    rw [← across]
    have e := S.restored_neighbor (barrierRow s c l) (natural s) i
    change (f l).val (D.neighbor (slot (ordinaryPort i))) = _ at e
    rwa [slot_ordinary] at e
  have fs : (f i).val w = natural s := by simpa [barrierRow,barrier] using pin i
  have fc : (f j).val w = natural c := by simpa [barrierRow,barrier,ij.symm] using pin j
  have sharedS : (f j).val ((ports E).neighbor (ordinaryPort h)) = natural s := by
    change (f j).val (E.neighbor (slot (ordinaryPort h))) = natural s
    rw [slot_ordinary,back]
    exact D.atSite_here ..
  have cs : d (natural c) (natural s) = 4 := by rw [d_symm]; simp [d,natural_distance,same]
  have blue : terminalBlue s = terminalBlue c := by
    cases s <;> cases c <;> simp_all [dist,terminalBlue]
  refine ⟨F,valid,sat,caps,farHalf,?_⟩
  intro a ha pos l r turn
  let p := a.1
  have two : dist p.src p.dst=2 := sat.2 a ha pos
  have geom (u) (geo : pathLength (lengthOf (f u).val) p=dist p.src p.dst) := slices (ports E) (f u) p turn geo
  have first := geom i (geodesic i j ij ik jk fj sharp_i a ha pos)
  have second := geom j (geodesic j i ij.symm jk ik fi sharp_j a ha pos)
  dsimp only at first second
  change (f i).val (ports E).center=natural s at fs
  change (f j).val (ports E).center=natural c at fc
  rw [fs,two] at first
  rw [fc,two] at second
  norm_num at first second
  let g := SaturatedCenter.pin B.G
  have central : pathLength (lengthOf g.val) p=dist p.src p.dst :=
    tight_of_positive_weight (pinned_admissible _ g.property) valid
      (((ceiling_iff_saturated valid).mpr sat).trans (SaturatedCenter.pin_minimum F valid sat).2.symm) a ha pos
  have cv : g.val (ports E).center=.center := SaturatedCenter.pin_ordinary E.ordinary
  have root : g.val ((ports E).neighbor 0)=natural t := (congrArg g.val R.root).trans (g.property t)
  have cd (x : Terminal n m) : d .center (natural x)=2 := by cases x <;> norm_num [d,natural,siteDist]
  have ctr := slices (ports E) g p turn central
  dsimp only at ctr
  rw [cv,two] at ctr
  norm_num at ctr
  constructor
  · rintro rfl
    have u := second.1
    rw [sharedS,cs] at u
    exact ⟨four_zero (by linarith only [u,d_nonneg (natural c) (natural p.dst)]),
      (four_zero (by linarith only [u,d_nonneg (natural p.src) (natural s)])).symm⟩
  · rintro rfl
    have u := second.2.1
    rw [sharedS,cs] at u
    exact ⟨four_zero (by linarith only [u,d_nonneg (natural s) (natural p.dst)]),
      (four_zero (by linarith only [u,d_nonneg (natural p.src) (natural c)])).symm⟩
  · rintro rfl
    have u := ctr.1
    rw [root,cd,cd] at u
    exact four_zero (by linarith only [u])
  · rintro rfl
    have u := ctr.2.1
    rw [root,cd,d_symm (natural p.src) .center,cd] at u
    exact (four_zero (by linarith only [u])).symm
  · intro bank
    have hs := hits two bank first.2.2
    have hc := hits two (bank.trans blue) second.2.2
    have ne : s≠c := by intro eq; subst c; cases s <;> simp [dist] at same
    rcases hs with hs|hs <;> rcases hc with hc|hc
    · exact (ne (hs.symm.trans hc)).elim
    · exact Or.inl ⟨hs,hc⟩
    · exact Or.inr ⟨hc,hs⟩
    · exact (ne (hs.symm.trans hc)).elim

end
end Multiflow.DoubleClique.Island.ExteriorPrice
