import Multiflow.Center.TerminalArms.DoubleCliqueInactiveQuarterBounds
import Multiflow.Center.NeighborLabels.DoubleCliqueABBNeighborDeficit
import Multiflow.Algorithm.FlowAssembly.DoubleCliqueSameRootTurnBounds

/-! If the actual receiving root is the entry root for one of the two
quarters, the two nonshared rows lose four units on that quarter. Their
combined deficit is at most three. -/
variable {centerOrigin : Karzanov.DoubleClique.Island.CenterOrigin}

namespace Karzanov.DoubleClique.Island.ExteriorPrice
noncomputable section
open SingleArm CenterSplit PriceFour.Mixed NeighborBounds
open private translate_bound from Multiflow.Center.NeighborLabels.DoubleCliqueABBNeighborDeficit
open private slices four_zero from Multiflow.Center.TerminalArms.DoubleCliqueTwoActiveReceiver
open private d_symm from Multiflow.Model.TerminalMetrics.DoubleCliqueSplitMetric
open private use_iff from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourLocked
variable {n m : ℕ} {B : CenterCase n m centerOrigin} {w : Fin B.G.nV} {E : FourFork B.G B.c w} {t : Terminal n m}

/-- Direction of traversal identifies the receiving terminal arm on any
positive route of the saturated stock. -/
theorem SingleArm.terminal_turn_ends (T : SingleArm E t) (F : Stock B.G) (valid : Feasible B.G B.c F)
    (sat : SaturatedPairing B.G B.c F) (a) (ha : a∈F) (pos : 0<a.2) (l r : Fin 4)
    (path : Through (P:=ports E) (s:=B.G.terminal a.1.src) (t:=B.G.terminal a.1.dst) a.1.steps l r) :
    (l=0 → a.1.src=t) ∧ (r=0 → a.1.dst=t) := by
  let g := SaturatedCenter.pin B.G
  have geo := tight_of_positive_weight (pinned_admissible _ g.property) valid
    (((ceiling_iff_saturated valid).mpr sat).trans (SaturatedCenter.pin_minimum F valid sat).2.symm) a ha pos
  have root : g.val ((ports E).neighbor 0)=natural t := (congrArg g.val T.root).trans (g.property t)
  have cv : g.val (ports E).center=.center := SaturatedCenter.pin_ordinary E.ordinary
  have cd (x : Terminal n m) : SplitMetric.d .center (natural x)=2 := by cases x <;> norm_num [SplitMetric.d,natural,siteDist]
  have ends := slices (ports E) g a.1 path geo
  dsimp only at ends
  rw [cv,sat.2 a ha pos] at ends
  norm_num at ends
  constructor
  · rintro rfl
    have z := ends.1
    rw [root,cd,cd] at z
    exact four_zero (by linarith only [z])
  · rintro rfl
    have z := ends.2.1
    rw [root,cd,d_symm (natural a.1.src) .center,cd] at z
    exact (four_zero (by linarith only [z])).symm

private def portPay (q : ℝ) (bank : Bool) (l r : Fin 4) :=
  (if l=0 ∨ r=0 then 2*q else 0) + (if l=3 ∨ r=3 then 4-2*q else 0) +
  (if (l=1 ∨ r=1) ∧ bank=true then -4 else 0)

private theorem charge_ports (q : ℝ) (bank : Bool) (l r : Fin 4) (lr : l≠r)
    (off : ¬ ((l=0 ∨ r=0) ∧ (l=1 ∨ r=1))) :
    (if bank then sameRootWeight 2 q l r else turnWeight 2 q l r)=portPay q bank l r := by
  cases bank <;> fin_cases l <;> fin_cases r <;> simp (config:={decide:=true}) [sameRootWeight,turnWeight,turnTable,portPay] at * <;> ring

private theorem matched_weight (t u v x y a b : Terminal n m) (l r : Fin 4) (lr : l≠r)
    (two : rd a b=2) (tv : dist t v=2) (ux : rd u x=rd t x) (uy : rd u y=rd t y)
    (al : l=0 → a=t) (ar : r=0 → b=t) (sl : l=1 → a=u ∧ b=v) (sr : r=1 → a=v ∧ b=u)
    (off : ¬((l=0 ∨ r=0) ∧ (l=1 ∨ r=1))) :
    reward a b (pinPair t x y l).1 (pinPair t x y l).2 (pinPair t x y r).1 (pinPair t x y r).2 ≤
      sameRootWeight (rd t x) (rd t y) l r := by
  have span : rd t v=2 := by exact_mod_cast tv
  by_cases hl : l=1
  · obtain ⟨ha,hb⟩ := sl hl
    subst a b l
    have z := weighted_same_root t v x y t v 1 r lr span tv (fun _ => rfl)
      (fun h => (off ⟨.inr h,.inl rfl⟩).elim) (fun _ => ⟨rfl,rfl⟩) (fun h => (lr h.symm).elim)
    simpa only [reward,show pinPair t x y 1=(x,y) from rfl,ux,uy] using z
  by_cases hr : r=1
  · obtain ⟨ha,hb⟩ := sr hr
    subst a b r
    have z := weighted_same_root t v x y v t l 1 lr ((sym v t).trans span) tv
      (fun h => (off ⟨.inl h,.inr rfl⟩).elim) (fun _ => rfl) (fun h => (lr h).elim) (fun _ => ⟨rfl,rfl⟩)
    simpa only [reward,show pinPair t x y 1=(x,y) from rfl,ux,uy] using z
  exact weighted_same_root t v x y a b l r lr two tv al ar (fun h => (hl h).elim) (fun h => (hr h).elim)

/-- The matched quarter faces the same actual root as the true arm.
When one free nomination is active, the two free rows cannot both be sharp. -/
theorem SingleArm.matched_quarter_deficits_of_distances (T : SingleArm E t) (F : Stock B.G)
    (valid : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F)
    (h j k : Fin 3) (hj : h≠j) (hk : h≠k) (jk : j≠k) (u v b d x y : Terminal n m)
    (tv : dist t v=2) (ux : rd u x=rd t x) (uy : rd u y=rd t y) (bd : dist b d=2) (bt : dist b t=1) (tx : dist t x=2)
    (bank : Route B.G → Bool)
    (first : bill F (fun p => if p.uses ((ports E).edge (ordinaryPort h)) && bank p then 1 else 0)=1/4)
    (turns : ∀ a∈F, 0<a.2 → ∀ l r : Fin 4,
      Through (P:=ports E) (s:=B.G.terminal a.1.src) (t:=B.G.terminal a.1.dst) a.1.steps l r →
      (l=ordinaryPort h → (if bank a.1 then a.1.src=u ∧ a.1.dst=v else a.1.src=b ∧ a.1.dst=d)) ∧
      (r=ordinaryPort h → (if bank a.1 then a.1.src=v ∧ a.1.dst=u else a.1.src=d ∧ a.1.dst=b))) :
    T.deficit F (barrierRow t x j) + T.deficit F (barrierRow t y k) ≤ 3 := by
  let P := ports E
  let H := ordinaryPort h
  let K := ordinaryPort k
  let q := rd t y
  let hit (i : Fin 4) (p : Route B.G) : ℝ := if p.uses (P.edge i) then 1 else 0
  let A (p : Route B.G) : ℝ := if p.uses (P.edge H) && bank p then 1 else 0
  let pay (p : Route B.G) := hit 0 p*(2*q) + hit K p*(4-2*q) + A p*(-4)
  let U := barrierRow t x j
  let V := barrierRow t y k
  have p2 : rd t x=2 := by exact_mod_cast tx
  have max (u z : Terminal n m) : dist u z≤2 := by cases u <;> cases z <;> simp [dist] <;> split <;> decide
  have qtop : q≤2 := by change (dist t y : ℝ)≤2; exact_mod_cast max t y
  have qlow : 0≤q := Nat.cast_nonneg _
  have collected := bill_mono_on F valid.1 (fun p => T.routeDeficit U p + T.routeDeficit V p) pay (by
    intro w mem pos
    let p := w.1
    rcases decompose P (covers_ports E B.one) p.steps p.walksTo p.simple (E.ordinary _).symm (E.ordinary _).symm with out|⟨l,r,lr,⟨path⟩⟩
    · have off (i : Fin 4) : p.uses (P.edge i)=false := Bool.eq_false_iff.mpr (fun h => out _ (List.contains_iff_mem.mp h) ⟨i,rfl⟩)
      change T.routeDeficit U p + T.routeDeficit V p ≤ pay p
      simpa only [pay,hit,A,off,Bool.false_and,Bool.false_eq_true,if_false,zero_mul,add_zero] using
        add_nonpos (T.routeDeficit_outside U p out) (T.routeDeficit_outside V p out)
    let L := physicalRole h j l
    let R := physicalRole h j r
    have al := physicalRoles h j l r hj
    have ar := physicalRoles h j r l hj
    have diff : L≠R := fun e => lr (al.1 e)
    have arms := T.terminal_turn_ends F valid sat w mem pos l r path
    have ends := turns w mem pos l r path
    have two : rd p.src p.dst=2 := by exact_mod_cast sat.2 w mem pos
    have left (hl : L=1) := ends.1 (al.2.2 hl)
    have right (hr : R=1) := ends.2 (ar.2.2 hr)
    have trueL (hl : L=0) : p.src=t := arms.1 (al.2.1 hl)
    have trueR (hr : R=0) : p.dst=t := arms.2 (ar.2.1 hr)
    have bound : reward p.src p.dst (pinPair t x y L).1 (pinPair t x y L).2
        (pinPair t x y R).1 (pinPair t x y R).2 ≤ portPay q (bank p) L R := by
      have off : ¬((L=0 ∨ R=0) ∧ (L=1 ∨ R=1)) := by
        rintro ⟨hl|hr,sl|sr⟩
        · exact (by decide : (0:Fin 4)≠1) (hl.symm.trans sl)
        · have en := right sr
          have arm := trueL hl
          cases cl : bank p <;> change (bank w.1)=_ at cl <;> simp only [cl,Bool.false_eq_true,if_false,if_true] at en
          · have dt : d=t := en.1.symm.trans arm
            have db := across b d t bd bt
            rw [dt,zero] at db; norm_num at db
          · have vt : v=t := en.1.symm.trans arm
            rw [vt,show dist t t=0 by exact_mod_cast zero t] at tv; contradiction
        · have en := left sl
          have arm := trueR hr
          cases cl : bank p <;> change (bank w.1)=_ at cl <;> simp only [cl,Bool.false_eq_true,if_false,if_true] at en
          · have dt : d=t := en.2.symm.trans arm
            have db := across b d t bd bt
            rw [dt,zero] at db; norm_num at db
          · have vt : v=t := en.2.symm.trans arm
            rw [vt,show dist t t=0 by exact_mod_cast zero t] at tv; contradiction
        · exact (by decide : (0:Fin 4)≠1) (hr.symm.trans sr)
      rw [←charge_ports q (bank p) L R diff off,←p2]
      cases cl : bank p
      · simp only [Bool.false_eq_true,if_false]
        apply weighted_turn b d t x y _ _ _ _ diff two bd bt trueL trueR
        all_goals intro tag; first | (simpa [p,cl] using left tag) | (simpa [p,cl] using right tag)
      · simp only [if_true]
        apply matched_weight t u v x y _ _ _ _ diff two tv ux uy trueL trueR _ _ off
        all_goals intro tag; first | (simpa [p,cl] using left tag) | (simpa [p,cl] using right tag)
    have actual := translate_bound hj hk jk x y p.src p.dst l r bound
    have form := use_iff (E.arm.injective.comp slot_bijective.1) p path
    have roles : ∀ (h j k : Fin 3) (a : Fin 4), h≠j → h≠k → j≠k →
      (physicalRole h j a=0 ↔ a=0) ∧ (physicalRole h j a=1 ↔ a=ordinaryPort h) ∧
      (physicalRole h j a=3 ↔ a=ordinaryPort k) := by decide +kernel
    have flag (a tag : Fin 4) (w : ℝ) (corr : ∀ b, physicalRole h j b=tag ↔ b=a) :
        (if L=tag ∨ R=tag then w else 0)=hit a p*w := by
      have flag := form a
      change p.uses (P.edge a)=true ↔ _ at flag
      by_cases yes : a=l ∨ a=r
      · have hit' := yes.imp Eq.symm Eq.symm
        simp [L,R,corr (l),corr (r),hit'.elim Or.inl Or.inr,hit,flag.mpr yes]
      · have no : ¬ (l=a ∨ r=a) := fun e => yes (e.imp Eq.symm Eq.symm)
        simp [L,R,corr (l),corr (r),no,hit,Bool.eq_false_iff.mpr (fun e => yes (flag.mp e))]
    have point : portPay q (bank p) L R = pay p := by
      cases cl : bank p
      · simp only [portPay,Bool.false_eq_true,and_false,if_false,pay,A,cl,Bool.and_false,zero_mul,
          flag 0 0 _ (fun z => (roles h j k z hj hk jk).1),flag K 3 _ (fun z => (roles h j k z hj hk jk).2.2)]
      · simp only [portPay,and_true,pay,A,cl,Bool.and_true,flag 0 0 _ (fun z => (roles h j k z hj hk jk).1),
          flag K 3 _ (fun z => (roles h j k z hj hk jk).2.2),flag H 1 _ (fun z => (roles h j k z hj hk jk).2.1),hit]
    have dU := T.routeDeficit_through U p path
    have dV := T.routeDeficit_through V p path
    rw [sat.2 w mem pos] at dU dV
    change T.routeDeficit U p + T.routeDeficit V p ≤ pay p
    rw [←point]
    norm_num at dU dV
    dsimp only [U,V] at dU dV ⊢
    linarith only [actual,dU,dV])
  change bill F A=1/4 at first
  simp only [bill_add,←T.deficit_eq_bill,pay,bill_mul,hit,load_flag,first] at collected
  have cap (i : Fin 4) : load F (P.edge i) ≤ 1 := by simpa [B.one] using valid.2 (P.edge i)
  nlinarith only [collected,mul_nonneg (sub_nonneg.mpr (cap 0)) qlow,
    mul_nonneg (sub_nonneg.mpr (cap K)) (sub_nonneg.mpr qtop)]

end
end Karzanov.DoubleClique.Island.ExteriorPrice
