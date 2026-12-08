import Multiflow.Center.NeighborLabels.DoubleCliqueABBInactiveSource
import Multiflow.Center.TerminalArms.DoubleCliqueTwoActiveReceiver

/-! At the receiving end of an inactive ABB port the common half consists
of two quarter units, one on each bank. Its direction fixes both terminal
names. The receiving fork can have any number of true terminal arms. -/
variable {centerOrigin : Karzanov.DoubleClique.Island.CenterOrigin}

namespace Karzanov.DoubleClique.Island.ExteriorPrice
noncomputable section
open SingleArm CenterSplit SplitMetric PriceFour.Mixed
open private opposite_sharp edge from Multiflow.Center.NeighborLabels.DoubleCliqueABBCornerTraffic
open private hits slices from Multiflow.Center.TerminalArms.DoubleCliqueTwoActiveReceiver
open private use_iff from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourLocked
open private distance_class from Multiflow.Center.Matchings.DoubleCliqueCenterTopologyLeafColor
variable {n m : ℕ} {B : CenterCase n m centerOrigin} {v w : Fin B.G.nV}
  {D : FourFork B.G B.c v} {E : FourFork B.G B.c w} {s : Terminal n m}

structure ABBInactiveDirectedTurnEnds {G : Network n m} (s c b d : Terminal n m) (h : Fin 4)
    (p : Route G) (l r : Fin 4) : Prop where
  sharedIn : l=h → (p.src=s ∧ p.dst=c) ∨ (p.src=b ∧ p.dst=d)
  sharedOut : r=h → (p.src=c ∧ p.dst=s) ∨ (p.src=d ∧ p.dst=b)
  sourcePair : terminalBlue p.src=terminalBlue s → (p.src=s ∧ p.dst=c) ∨ (p.src=c ∧ p.dst=s)
  otherBank : dist s p.src=1 → p.src=d ∨ p.dst=d

theorem ABBInactiveDirectedTurnEnds.sourceBank {G : Network n m} {s c b d : Terminal n m} {h l r : Fin 4}
    {p : Route G} (e : ABBInactiveDirectedTurnEnds s c b d h p l r) (bank : terminalBlue p.src=terminalBlue s) :
    p.src=s ∨ p.dst=s := (e.sourcePair bank).imp And.left And.right

def ABBInactiveReceivingEnds (E : FourFork B.G B.c w) (F : Stock B.G) (s c b d : Terminal n m) (h : Fin 4) :=
  ∀ a∈F, 0<a.2 → ∀ l r : Fin 4,
    Through (P:=ports E) (s:=B.G.terminal a.1.src) (t:=B.G.terminal a.1.dst) a.1.steps l r →
      ABBInactiveDirectedTurnEnds s c b d h a.1 l r

private theorem other_color (s a : Terminal n m) : dist s a=1 ↔ terminalBlue a≠terminalBlue s := by
  cases s <;> cases a <;> simp [terminalBlue,dist] <;> split <;> decide

private theorem shared_class (S : SingleArm D s) (F : Stock B.G) (valid : Feasible B.G B.c F)
    (sat : SaturatedPairing B.G B.c F) (caps : ∀ z, load F (D.arm (port z))≤1/2)
    (i j k : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k) (b d : Terminal n m)
    (sb : dist s b=1) (sd : dist s d=1) (bj : S.price (barrierRow s b j) = -2)
    (dk : S.price (barrierRow s d k) = -2) (a : Route B.G × ℝ) (ha : a∈F) (pos : 0<a.2)
    (hit : a.1.uses ((ports D).edge (ordinaryPort j))=true) :
    (a.1.uses ((ports D).edge 0)=true ↔ terminalBlue a.1.src=terminalBlue s) ∧
      (terminalBlue a.1.src≠terminalBlue s → (a.1.src=b ∧ a.1.dst=d) ∨ (a.1.src=d ∧ a.1.dst=b)) := by
  have turns := (S.abb_positive_turns F valid sat caps i j k ij ik jk b d sb sd bj dk).2 a ha pos
  have color := ((distance_class _ _).mp (sat.2 a ha pos)).2
  have on (arm : a.1.uses ((ports D).edge 0)=true) : terminalBlue a.1.src=terminalBlue s := by
    rcases end_of_used_arm a.1 (S.root ▸ D.joined (0,false)) arm with e|e
    · exact congrArg terminalBlue e.symm
    · exact color.trans (congrArg terminalBlue e.symm)
  have transit (off : ¬ a.1.uses ((ports D).edge 0)=true) :
      (a.1.src=b ∧ a.1.dst=d) ∨ (a.1.src=d ∧ a.1.dst=b) := by
    rcases decompose (ports D) (covers_ports D B.one) a.1.steps a.1.walksTo a.1.simple
      (D.ordinary _).symm (D.ordinary _).symm with outside|⟨l,r,lr,⟨T⟩⟩
    · exact (outside _ (List.contains_iff_mem.mp hit) ⟨_,rfl⟩).elim
    have used (q) : a.1.uses ((ports D).edge q)=true ↔ q=l ∨ q=r := use_iff (D.arm.injective.comp slot_bijective.1) a.1 T q
    have classes := (by decide +kernel : ∀ (i j k : Fin 3) (l r : Fin 4), i≠j → i≠k → j≠k → l≠r →
      (0=l ∨ 0=r) ∨ (ordinaryPort i=l ∨ ordinaryPort i=r) ∨
      (l=ordinaryPort j ∧ r=ordinaryPort k) ∨ (l=ordinaryPort k ∧ r=ordinaryPort j)) i j k l r ij ik jk lr
    rcases classes with arm|active|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (off ((used 0).mpr arm)).elim
    · exact (off (turns.1 (edge i ▸ (used _).mpr active))).elim
    · exact Or.inr (turns.2.1 T)
    · exact Or.inl (turns.2.2 T)
  refine ⟨⟨on,?_⟩,fun bank => transit (fun arm => bank (on arm))⟩
  intro bank
  by_contra off
  rcases transit off with ⟨u,_⟩|⟨u,_⟩
  · exact ((other_color s b).mp sb) ((congrArg terminalBlue u.symm).trans bank)
  · exact ((other_color s d).mp sd) ((congrArg terminalBlue u.symm).trans bank)

/-- The source and opposite bank each carry one quarter on the physical
inactive edge. Both bills refer to the original, unpartitioned stock. -/
theorem SingleArm.abb_inactive_quarters (S : SingleArm D s) (F : Stock B.G) (valid : Feasible B.G B.c F)
    (sat : SaturatedPairing B.G B.c F) (caps : ∀ z, load F (D.arm (port z))≤1/2)
    (i j k : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k) (b d : Terminal n m)
    (sb : dist s b=1) (sd : dist s d=1) (bj : S.price (barrierRow s b j) = -2)
    (dk : S.price (barrierRow s d k) = -2) :
    let e := D.arm (port j)
    bill F (fun p => if p.uses e && decide (terminalBlue p.src=terminalBlue s) then 1 else 0)=1/4 ∧
    bill F (fun p => if p.uses e && decide (terminalBlue p.src≠terminalBlue s) then 1 else 0)=1/4 := by
  let e := D.arm (port j)
  let same (p : Route B.G) : ℝ := if p.uses e && decide (terminalBlue p.src=terminalBlue s) then 1 else 0
  let other (p : Route B.G) : ℝ := if p.uses e && decide (terminalBlue p.src≠terminalBlue s) then 1 else 0
  let pair (p : Route B.G) := double (mark (ports D) p) 0 (ordinaryPort j)
  have hpair (a) (ha : a∈F) (pos : 0<a.2) : same a.1=pair a.1 := by
    by_cases h : a.1.uses e=true
    · have yes : a.1.uses ((ports D).edge (ordinaryPort j))=true := edge j ▸ h
      have eq := (shared_class S F valid sat caps i j k ij ik jk b d sb sd bj dk a ha pos yes).1
      by_cases bank : terminalBlue a.1.src=terminalBlue s
      · simp [same,pair,mark,double,yes,h,bank,eq.mpr bank]
      · have no : ¬ a.1.uses ((ports D).edge 0)=true := fun u => bank (eq.mp u)
        simp [same,pair,mark,double,yes,h,bank,no]
    · simp [same,pair,mark,double,edge,e] at h ⊢
      simp [h]
  have eq : bill F same = bill F pair :=
    (bill_mono_on F valid.1 _ _ (fun a ha pos => (hpair a ha pos).le)).antisymm
      (bill_mono_on F valid.1 _ _ (fun a ha pos => (hpair a ha pos).ge))
  have quarter := (S.abb_turn_masses F valid sat caps i j k ij ik jk b d sb sd bj dk).2.1
  change bill F pair=1/4 at quarter
  have each : (fun p => same p+other p)=(fun p => if p.uses e then (1:ℝ) else 0) := by
    funext p
    cases h : p.uses e <;> by_cases bank : terminalBlue p.src=terminalBlue s <;> simp [same,other,h,bank]
  have total := congrArg (bill F) each
  rw [bill_add,load_flag] at total
  have half : load F e=1/2 := (S.abb_positive_turns F valid sat caps i j k ij ik jk b d sb sd bj dk).1 j
  exact ⟨eq.trans quarter,by linarith only [eq,quarter,total,half]⟩

/-- On the inactive port j, the two source-bank ends are s and c, while
the opposite-bank route enters with b on its source side and d beyond the
receiving vertex. Every opposite-bank visit to that vertex contains d. -/
theorem SingleArm.abb_inactive_receiver_ends (S : SingleArm D s) (F : Stock B.G) (valid : Feasible B.G B.c F)
    (sat : SaturatedPairing B.G B.c F) (caps : ∀ z, load F (D.arm (port z))≤1/2)
    (i j k : Fin 3) (h : Fin 4) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (across : D.neighbor (port j)=w) (back : (ports E).neighbor h=v) (shared : (ports E).edge h=D.arm (port j))
    (c b d : Terminal n m) (sc : dist s c=2) (sb : dist s b=1) (sd : dist s d=1)
    (ci : S.price (barrierRow s c i) = -2) (bj : S.price (barrierRow s b j) = -2)
    (dk : S.price (barrierRow s d k) = -2) : ABBInactiveReceivingEnds E F s c b d h := by
  let f (q : Fin 3) (z : Terminal n m) := restoredPin S (barrierRow s z q) (natural s)
  have center (q : Fin 3) (z : Terminal n m) :
      (f q z).val (ports E).center = if q=j then natural s else natural z := by
    have e := S.restored_neighbor (barrierRow s z q) (natural s) j
    have tag : slot (ordinaryPort j)=port j := by fin_cases j <;> rfl
    change (f q z).val (D.neighbor (slot (ordinaryPort j))) = _ at e
    simpa only [tag,across,barrierRow,barrier] using e
  have neighbor (q : Fin 3) (z : Terminal n m) : (f q z).val ((ports E).neighbor h)=natural s := by
    rw [back]
    exact D.atSite_here ..
  have gb := (opposite_sharp S F valid sat caps j i k ij.symm jk ik b sb bj).2.2
  have gd := (opposite_sharp S F valid sat caps k i j ik.symm jk.symm ij d sd dk).2.2
  have centerI := (center i c).trans (if_neg ij)
  have centerJ := (center j b).trans (if_pos rfl)
  have centerK := (center k d).trans (if_neg jk.symm)
  have sym (u z : Terminal n m) : dist u z=dist z u := by cases u <;> cases z <;> simp [dist,eq_comm]
  have zero {u z : Terminal n m} (eq : (dist u z:ℝ) ≤ 0) : u=z := by
    have h : dist u z ≤ 0 := by exact_mod_cast eq
    cases u <;> cases z <;> simp_all [dist]
  intro a ha pos l r T
  let p := a.1
  have two : dist p.src p.dst=2 := sat.2 a ha pos
  have bankEnds := ((distance_class _ _).mp two).2
  have geom (q z) (geo : pathLength (lengthOf (f q z).val) p=dist p.src p.dst) :=
    slices (ports E) (f q z) p T geo
  have left := geom j b (gb a ha pos)
  have right := geom k d (gd a ha pos)
  dsimp only at left right
  rw [centerJ,two] at left
  rw [centerK,two] at right
  norm_num at left right
  have get (bank : terminalBlue p.src=terminalBlue s) :
      (p.src=s ∧ p.dst=c) ∨ (p.src=c ∧ p.dst=s) := by
    have geo := S.abb_source_bank_geodesic F valid sat caps i j k ij ik jk c b d sc sb sd ci bj dk a ha pos bank
    have active := geom i c geo
    dsimp only at active
    rw [centerI,two] at active
    norm_num at active
    have contactS := hits two bank left.2.2
    have contactC := hits two (bank.trans ((distance_class _ _).mp sc).2) active.2.2
    rcases contactS with z|z <;> rcases contactC with t|t
    · exact (((distance_class _ _).mp sc).1 (z.symm.trans t)).elim
    · exact Or.inl ⟨z,t⟩
    · exact Or.inr ⟨t,z⟩
    · exact (((distance_class _ _).mp sc).1 (z.symm.trans t)).elim
  have sharedHit (on : h=l ∨ h=r) : p.uses ((ports D).edge (ordinaryPort j))=true := by
    have eq := (use_iff (E.arm.injective.comp slot_bijective.1) p T h).mpr on
    simpa only [mark,shared,edge] using eq
  have other (on : h=l ∨ h=r) (bank : terminalBlue p.src≠terminalBlue s) :
      (p.src=b ∧ p.dst=d) ∨ (p.src=d ∧ p.dst=b) :=
    (shared_class S F valid sat caps i j k ij ik jk b d sb sd bj dk a ha pos (sharedHit on)).2 bank
  have ds := (sym d s).trans sd
  refine ⟨?_,?_,get,?_⟩
  · intro hl
    have g := right.1
    rw [hl,neighbor] at g
    simp only [SplitMetric.d,natural_distance,Nat.cast_mul,Nat.cast_ofNat,ds,Nat.cast_one] at g
    by_cases bank : terminalBlue p.src=terminalBlue s
    · rcases get bank with v|⟨a,b⟩
      · exact Or.inl v
      · rw [a,sym c s,sc] at g
        norm_num at g
        linarith only [g,Nat.cast_nonneg (α:=ℝ) (dist d p.dst)]
    · have os := (sym p.src s).trans ((other_color s p.src).mpr bank)
      rw [os] at g
      have far : d=p.dst := zero (by norm_num at g; linarith only [g])
      exact Or.inr ((other (Or.inl hl.symm) bank).elim id (fun ⟨src,dst⟩ => ⟨src.trans (far.trans dst),far.symm⟩))
  · intro hr
    have g := right.2.1
    rw [hr,neighbor] at g
    simp only [SplitMetric.d,natural_distance,Nat.cast_mul,Nat.cast_ofNat,ds,Nat.cast_one] at g
    by_cases bank : terminalBlue p.src=terminalBlue s
    · rcases get bank with ⟨a,b⟩|v
      · rw [b,sc] at g
        norm_num at g
        linarith only [g,Nat.cast_nonneg (α:=ℝ) (dist p.src d)]
      · exact Or.inl v
    · have os := (other_color s p.dst).mpr (fun eq => bank (bankEnds.trans eq))
      rw [os] at g
      have far : p.src=d := zero (by norm_num at g; linarith only [g])
      exact Or.inr ((other (Or.inr hr.symm) bank).elim (fun ⟨src,dst⟩ => ⟨far,dst.trans (far.symm.trans src)⟩) id)
  · intro opp
    have diff := (other_color s p.src).mp opp
    have de := (other_color s d).mp sd
    have color : ∀ x y z : Bool, x≠z → y≠z → x=y := by decide
    exact hits two (color _ _ _ diff de) right.2.2

end
end Karzanov.DoubleClique.Island.ExteriorPrice

namespace Karzanov.DoubleClique
open Island Island.CenterSplit Island.ExteriorPrice Island.ExteriorPrice.SingleArm
variable {n m : ℕ} {B : CenterCase n m centerOrigin} {v w : Fin B.G.nV}
  {D : FourFork B.G B.c v} {E : FourFork B.G B.c w} {s : Terminal n m} {S : SingleArm D s}

/-- An original saturated stock at an ABB inactive port, with both physical
quarter loads and the directed terminal restrictions at its neighbor. -/
theorem NaturalArmWitnesses.abb_inactive_receiver (W : NaturalArmWitnesses S)
    (hn : 3≤n) (hm : 3≤m) (dual : ∀ G : Network n m, PinnedDuality G)
    (i j k : Fin 3) (h : Fin 4) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (across : D.neighbor (port j)=w) (back : (ports E).neighbor h=v) (shared : (ports E).edge h=D.arm (port j))
    (ci : dist s (W.root i)=2) (bj : dist s (W.root j)=1) (dk : dist s (W.root k)=1) :
    ∃ F : Stock B.G, Feasible B.G B.c F ∧ SaturatedPairing B.G B.c F ∧
      (∀ z, load F (D.arm (port z))≤1/2) ∧ load F ((ports E).edge h)=1/2 ∧
      (bill F (fun p => if p.uses ((ports E).edge h) && decide (terminalBlue p.src=terminalBlue s) then 1 else 0)=1/4) ∧
      (bill F (fun p => if p.uses ((ports E).edge h) && decide (terminalBlue p.src≠terminalBlue s) then 1 else 0)=1/4) ∧
      ABBInactiveReceivingEnds E F s (W.root i) (W.root j) (W.root k) h := by
  obtain ⟨F,valid,sat,bounds⟩ := (W.half_corner_iff hn hm dual (fun _ => true)).2
    ⟨⟨0,1,by decide,rfl,rfl⟩,fun _ _ _ _ => rfl⟩
  have caps (z) : load F (D.arm (port z))≤1/2 := by simpa using bounds z
  have ends := S.abb_inactive_receiver_ends F valid sat caps i j k h ij ik jk across back shared _ _ _
    ci bj dk (W.price i) (W.price j) (W.price k)
  have quarter := S.abb_inactive_quarters F valid sat caps i j k ij ik jk _ _ bj dk (W.price j) (W.price k)
  have half := (S.abb_positive_turns F valid sat caps i j k ij ik jk _ _ bj dk (W.price j) (W.price k)).1 j
  exact ⟨F,valid,sat,caps,shared ▸ half,shared ▸ quarter.1,shared ▸ quarter.2,ends⟩

end Karzanov.DoubleClique
