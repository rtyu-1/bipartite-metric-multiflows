import Multiflow.Center.TerminalArms.DoubleCliqueInactiveQuarterRoot
import Multiflow.Center.NeighborLabels.DoubleCliqueABBInactiveReceiver

/-! A selected inactive half at an ABB source fixes the sharp receiving
row on either bank, and its two entry roots cannot be the receiving root. -/
variable {centerOrigin : Karzanov.DoubleClique.Island.CenterOrigin}

namespace Karzanov.DoubleClique.Island.ExteriorPrice
open SingleArm CenterSplit NeighborBounds
variable {n m : ℕ} {B : CenterCase n m centerOrigin} {w : Fin B.G.nV} {E : FourFork B.G B.c w} {t : Terminal n m}

/-- The two color classes on a half-loaded edge both have mass one quarter. -/
def InactiveQuarters (F : Stock B.G) (e : Fin B.G.nE) (s : Terminal n m) : Prop :=
  bill F (fun p => if p.uses e && decide (terminalBlue p.src=terminalBlue s) then 1 else 0)=1/4 ∧
  bill F (fun p => if p.uses e && decide (terminalBlue p.src≠terminalBlue s) then 1 else 0)=1/4

private def Ordered {G : Network n m} (bank : Route G → Bool) (s c b d : Terminal n m)
    (h : Fin 4) (p : Route G) (l r : Fin 4) :=
  (l=h → (if bank p then p.src=s ∧ p.dst=c else p.src=b ∧ p.dst=d)) ∧
  (r=h → (if bank p then p.src=c ∧ p.dst=s else p.src=d ∧ p.dst=b))

private theorem oriented {G : Network n m} (s c b d : Terminal n m) (sc : dist s c=2)
    (sb : dist s b=1) (sd : dist s d=1) (h l r : Fin 4) (p : Route G)
    (e : ABBInactiveDirectedTurnEnds s c b d h p l r) :
    let bank := fun p : Route G => decide (terminalBlue p.src=terminalBlue s)
    Ordered bank s c b d h p l r ∧ Ordered (fun p => !(bank p)) b d s c h p l r := by
  have eq : terminalBlue c=terminalBlue s := by cases s <;> cases c <;> simp_all [terminalBlue,dist]
  have diff (a : Terminal n m) (sa : dist s a=1) : terminalBlue a≠terminalBlue s := by
    cases s <;> cases a <;> simp_all [terminalBlue,dist] <;> split at sa <;> contradiction
  have bc := diff b sb
  have dc := diff d sd
  constructor <;> constructor
  · intro hl; rcases e.sharedIn hl with ⟨u,v⟩|⟨u,v⟩ <;> simp [u,v,bc,eq]
  · intro hr; rcases e.sharedOut hr with ⟨u,v⟩|⟨u,v⟩ <;> simp [u,v,dc,eq]
  · intro hl; rcases e.sharedIn hl with ⟨u,v⟩|⟨u,v⟩ <;> simp [u,v,bc,eq]
  · intro hr; rcases e.sharedOut hr with ⟨u,v⟩|⟨u,v⟩ <;> simp [u,v,dc,eq]

private theorem symm_nat (a b : Terminal n m) : dist a b=dist b a := by exact_mod_cast sym a b

private theorem cross_nat (a b c : Terminal n m) (ab : dist a b=2) (ac : dist a c=1) : dist b c=1 := by
  exact_mod_cast across a b c ab ac

private theorem two_by_cross (a b c : Terminal n m) (ab : dist a b=1) (ac : dist a c=1) (bc : b≠c) :
    dist b c=2 := by cases a <;> cases b <;> cases c <;> simp_all [dist] <;> split_ifs at * <;> simp_all

private theorem inactive_or_active (T : SingleArm E t) (W : NaturalArmWitnesses T) (k : Fin 3) :
    dist t (W.root k)=1 ∨ dist t (W.root k)=2 := by
  have sep := W.table.barrier_distance k (natural (W.root k)) rfl
  rw [siteDist_symm,natural_distance] at sep
  have top (u v : Terminal n m) : dist u v≤2 := by cases u <;> cases v <;> simp [dist] <;> split <;> decide
  have lim := top t (W.root k)
  omega

/-- If a free nomination is active, the receiving root differs from both
entry roots. On its bank the shared row then nominates the other bank's
far endpoint and has actual deficit two. -/
theorem SingleArm.inactive_receiver_quarters (T : SingleArm E t) (W : NaturalArmWitnesses T)
    (F : Stock B.G) (valid : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F)
    (h j k : Fin 3) (hj : h≠j) (hk : h≠k) (jk : j≠k) (s c b d : Terminal n m)
    (sc : dist s c=2) (sb : dist s b=1) (sd : dist s d=1) (bd : dist b d=2)
    (inactive : dist t (W.root h)=1) (active : dist t (W.root j)=2)
    (quarters : InactiveQuarters F ((ports E).edge (ordinaryPort h)) s)
    (ends : ABBInactiveReceivingEnds E F s c b d (ordinaryPort h)) :
    t≠s ∧ t≠b ∧ (dist s t=2 → W.root h=d ∧ T.deficit F (barrierRow t (W.root h) h)=2) ∧
      (dist b t=2 → W.root h=c ∧ T.deficit F (barrierRow t (W.root h) h)=2) := by
  let bank (p : Route B.G) := decide (terminalBlue p.src=terminalBlue s)
  let e := (ports E).edge (ordinaryPort h)
  have qa : bill F (fun p => if p.uses e && bank p then 1 else 0)=1/4 := quarters.1
  have qb : bill F (fun p => if p.uses e && !(bank p) then 1 else 0)=1/4 := by simpa [bank,e] using quarters.2
  have ord a (mem : a∈F) (pos : 0<a.2) l r (T₀ : Through (P:=ports E) (s:=B.G.terminal a.1.src)
      (t:=B.G.terminal a.1.dst) a.1.steps l r) := oriented s c b d sc sb sd _ _ _ _ (ends a mem pos l r T₀)
  have lo (l : Fin 3) : 2 ≤ T.deficit F (barrierRow t (W.root l) l) := by
    have price := (T.deficit_bound F (barrierRow t (W.root l) l) valid sat).1
    rw [W.price l] at price
    simpa using price
  have fixed (u : Terminal n m) (bound : T.deficit F (barrierRow t (W.root h) h) ≤ 2-rd u (W.root h)/2) :
      W.root h=u ∧ T.deficit F (barrierRow t (W.root h) h)=2 := by
    have nn : 0 ≤ rd u (W.root h) := Nat.cast_nonneg _
    have z : dist u (W.root h)=0 := by exact_mod_cast (show rd u (W.root h)=0 by linarith only [lo h,bound,nn])
    have ze (a b : Terminal n m) (d : dist a b=0) : a=b := by cases a <;> cases b <;> simp_all [dist]
    exact ⟨(ze _ _ z).symm,by linarith only [lo h,bound,nn]⟩
  refine ⟨?_,?_,?_,?_⟩
  · rintro rfl
    have lim := T.matched_quarter_deficits_of_distances F valid sat h j k hj hk jk t c b d (W.root j) (W.root k)
      sc rfl rfl bd ((symm_nat b t).trans sb) active bank qa (fun a m p l r path => (ord a m p l r path).1)
    linarith only [lo j,lo k,lim]
  · rintro rfl
    have lim := T.matched_quarter_deficits_of_distances F valid sat h j k hj hk jk t d s c (W.root j) (W.root k)
      bd rfl rfl sc sb active (fun p => !(bank p)) qb (fun a m p l r path => (ord a m p l r path).2)
    linarith only [lo j,lo k,lim]
  · intro same
    have bt := (symm_nat b t).trans (cross_nat s t b same sb)
    have vy := cross_nat s c (W.root h) sc (cross_nat t s _ ((symm_nat t s).trans same) inactive)
    exact fixed d (T.inactive_quarter_bound F valid sat h _ s c b d same vy bt inactive bank qa qb
      (fun a m p l r path => (ord a m p l r path).1))
  · intro same
    have st := (symm_nat s t).trans (cross_nat b t s same ((symm_nat b s).trans sb))
    have vy := cross_nat b d (W.root h) bd (cross_nat t b _ ((symm_nat t b).trans same) inactive)
    exact fixed c (T.inactive_quarter_bound F valid sat h _ b d s c same vy st inactive
      (fun p => !(bank p)) qb (by simpa only [Bool.not_not] using qa)
      (fun a m p l r path => (ord a m p l r path).2))


/-- If a third opposite-bank root is assumed, a same-bank active row
can only nominate the opposite-bank endpoint common to all its turns. -/
private theorem active_name (T : SingleArm E t) (W : NaturalArmWitnesses T) (F : Stock B.G)
    (valid : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F) (h j : Fin 3)
    (s c b d : Terminal n m) (sc : dist s c=2) (st : dist s t=1) (sd : dist s d=1)
    (dt : dist d t=2) (active : dist t (W.root j)=2)
    (ends : ABBInactiveReceivingEnds E F s c b d (ordinaryPort h)) : W.root j=d := by
  by_contra ne
  let x := W.root j
  have sx : dist s x=1 := (symm_nat s x).trans (cross_nat t x s active ((symm_nat t s).trans st))
  have dx := two_by_cross s d x sd sx (Ne.symm ne)
  have ct := cross_nat s c t sc st
  have cx := cross_nat s c x sc sx
  let U := barrierRow t x j
  have bound := (T.deficit_turn_bound F U valid.1 (fun _ => 0) (fun _ _ _ _ => le_rfl) (by
    intro a mem pos l r _ path
    let p := a.1
    have e := ends a mem pos l r path
    let z (k : Fin 4) := if k=0 ∨ k=ordinaryPort j then t else x
    have labels (k : Fin 4) : fill t U (slot k)=natural (z k) := by fin_cases k <;> fin_cases j <;> rfl
    simp only [labels,natural_distance,Nat.cast_mul,Nat.cast_ofNat]
    have dd (k) : dist d (z k)=2 := by dsimp only [z]; split <;> assumption
    by_cases bank : terminalBlue p.src=terminalBlue s
    · have source (k) : dist s (z k)=1 := by dsimp only [z]; split <;> assumption
      have part (k) : dist c (z k)=1 := by dsimp only [z]; split <;> assumption
      rcases e.sourcePair bank with ⟨u,v⟩|⟨u,v⟩ <;> rw [u,v] <;> norm_num [source,part]
    · have cross : dist s p.src=1 := by
        have color (x y : Terminal n m) (col : terminalBlue y≠terminalBlue x) : dist x y=1 := by
          cases x <;> cases y <;> simp_all [terminalBlue,dist]
        exact color s p.src bank
      rcases e.otherBank cross with u|v
      · rw [u,dd]; norm_num
      · rw [v,dd]; norm_num)).1
  have lower := (T.deficit_bound F (barrierRow t (W.root j) j) valid sat).1
  rw [W.price j] at lower
  change T.deficit F (barrierRow t (W.root j) j) ≤ _ at bound
  rw [bill_const,mul_zero] at bound
  norm_num at lower
  linarith only [lower,bound]

/-- At an opposite-bank single-arm receiver the actual root is the far
endpoint of the opposite quarter, and the shared nomination is the far
endpoint of the source-bank quarter. Its sharp deficit is exactly two. -/
theorem SingleArm.inactive_opposite_root (T : SingleArm E t) (W : NaturalArmWitnesses T)
    (F : Stock B.G) (valid : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F)
    (h j k : Fin 3) (hj : h≠j) (hk : h≠k) (jk : j≠k) (s c b d : Terminal n m)
    (sc : dist s c=2) (sb : dist s b=1) (sd : dist s d=1) (bd : dist b d=2)
    (st : dist s t=1) (inactive : dist t (W.root h)=1) (active : dist t (W.root j)=2)
    (quarters : InactiveQuarters F ((ports E).edge (ordinaryPort h)) s)
    (ends : ABBInactiveReceivingEnds E F s c b d (ordinaryPort h)) :
    t=d ∧ W.root h=c ∧ T.deficit F (barrierRow t (W.root h) h)=2 := by
  obtain ⟨_,nb,_,lock⟩ := T.inactive_receiver_quarters W F valid sat h j k hj hk jk s c b d
    sc sb sd bd inactive active quarters ends
  have bt := two_by_cross s b t sb st nb.symm
  refine ⟨?_,lock bt⟩
  by_contra ne
  have dt := two_by_cross s d t sd st (Ne.symm ne)
  have force (l) (same : dist t (W.root l)=2) := active_name T W F valid sat h l s c b d sc st sd dt same ends
  have same (l) : rd b (W.root l)=rd t (W.root l) := by
    rcases inactive_or_active T W l with op|on
    · have by' := cross_nat t b (W.root l) ((symm_nat t b).trans bt) op
      simp only [rd,by',op]
    · rw [force l on]; simp only [rd,bd,(symm_nat t d).trans dt]
  let bank (p : Route B.G) := decide (terminalBlue p.src=terminalBlue s)
  have qb : bill F (fun p => if p.uses ((ports E).edge (ordinaryPort h)) && !(bank p) then 1 else 0)=1/4 := by
    simpa [bank] using quarters.2
  have lim := T.matched_quarter_deficits_of_distances F valid sat h j k hj hk jk b d s c (W.root j) (W.root k)
    ((symm_nat t d).trans dt) (same j) (same k) sc st active (fun p => !(bank p)) qb
    (fun a m p l r path => (oriented s c b d sc sb sd _ _ _ _ (ends a m p l r path)).2)
  have lo (l : Fin 3) : 2 ≤ T.deficit F (barrierRow t (W.root l) l) := by
    have price := (T.deficit_bound F (barrierRow t (W.root l) l) valid sat).1
    rw [W.price l] at price
    simpa using price
  linarith only [lim,lo j,lo k]

end Karzanov.DoubleClique.Island.ExteriorPrice
