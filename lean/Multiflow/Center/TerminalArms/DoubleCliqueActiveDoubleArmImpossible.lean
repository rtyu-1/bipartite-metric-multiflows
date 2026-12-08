import Multiflow.Center.TerminalArms.DoubleCliqueDoubleReceiverTurns
import Multiflow.Center.TerminalArms.DoubleCliqueActiveDoubleArmBypass
import Multiflow.Center.TerminalArms.DoubleCliqueActiveCorner
import Multiflow.Center.TerminalArms.DoubleCliqueTwoActiveReceiver

/-! Two stars see the same physical edge in opposite positions of their
ordered turns. Near-arm purity therefore orients the shared half at the
receiving star, irrespective of how many terminal arms it has. -/
variable {centerOrigin : Karzanov.DoubleClique.Island.CenterOrigin}

namespace Karzanov.DoubleClique.Island.ExteriorPrice
open SingleArm CenterSplit SplitMetric PriceFour.Mixed
open private use_iff from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourLocked
open private slices four_zero from Multiflow.Center.TerminalArms.DoubleCliqueTwoActiveReceiver
open private d_symm from Multiflow.Model.TerminalMetrics.DoubleCliqueSplitMetric
variable {n m : ℕ} {B : CenterCase n m centerOrigin} {v w : Fin B.G.nV}
  {D : FourFork B.G B.c v} {E : FourFork B.G B.c w} {s : Terminal n m}

private theorem next_equal {α : Type*} [DecidableEq α] {u v h k : List α} {e x y : α}
    (ue : e∉u) (ve : e∉v) (eq : u ++ e::x::h = v ++ e::y::k) : x=y := by
  have len := congrArg (List.idxOf e) eq
  simp only [List.idxOf_append_of_not_mem ue,List.idxOf_append_of_not_mem ve,List.idxOf_cons_self,Nat.add_zero] at len
  exact (List.cons.inj (List.cons.inj (List.append_inj_right eq len)).2).1

private theorem turn_orders {G : Network n m} {P Q : Ports G} {p : Route G} {a b l r : Fin 4}
    (N : Through (P:=P) (s:=G.terminal p.src) (t:=G.terminal p.dst) p.steps a b)
    (T : Through (P:=Q) (s:=G.terminal p.src) (t:=G.terminal p.dst) p.steps l r) :
    (P.edge a=Q.edge l → P.edge b=Q.edge r) ∧ (P.edge b=Q.edge r → P.edge a=Q.edge l) := by
  have cuts := N.list_eq.symm.trans T.list_eq
  constructor
  · intro eq
    apply next_equal (e:=P.edge a) (u:=N.head.map Prod.fst) (v:=T.head.map Prod.fst)
      (h:=N.tail.map Prod.fst) (k:=T.tail.map Prod.fst)
    · exact fun m => N.leftOutside _ m ⟨a,rfl⟩
    · exact fun m => T.leftOutside _ m ⟨l,eq.symm⟩
    · simpa only [List.append_assoc,List.cons_append,List.nil_append,eq] using cuts
  · intro eq
    apply next_equal (e:=P.edge b) (u:=(N.tail.map Prod.fst).reverse) (v:=(T.tail.map Prod.fst).reverse)
      (h:=(N.head.map Prod.fst).reverse) (k:=(T.head.map Prod.fst).reverse)
    · exact fun m => N.rightOutside _ (List.mem_reverse.mp m) ⟨b,rfl⟩
    · exact fun m => T.rightOutside _ (List.mem_reverse.mp m) ⟨r,eq.symm⟩
    · simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
        List.append_assoc,List.cons_append,eq] using congrArg List.reverse cuts

/-- A shared turn entering the receiving star has its source on the near
terminal arm. On a turn leaving the receiving star this is its destination. -/
theorem SingleArm.shared_turn_rooted (S : SingleArm D s) (E : FourFork B.G B.c w)
    (F : Stock B.G) (valid : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F)
    (i : Fin 3) (h : Fin 4) (across : D.neighbor (port i)=w) (edge : (ports E).edge h=D.arm (port i))
    (pure : ∀ a∈F, 0<a.2 → a.1.uses (D.arm (port i))=true → a.1.uses (D.arm (0,false))=true) :
    ∀ z∈F, 0<z.2 → ∀ (l r : Fin 4), Through (P:=ports E) (s:=B.G.terminal z.1.src)
      (t:=B.G.terminal z.1.dst) z.1.steps l r → (l=h → z.1.src=s) ∧ (r=h → z.1.dst=s) := by
  let P := ports D
  let Q := ports E
  let I := ordinaryPort i
  have near : P.edge I=D.arm (port i) := by fin_cases i <;> rfl
  have eq : P.edge I=Q.edge h := near.trans edge.symm
  have ineq : I ≠ 0 := by fin_cases i <;> decide
  have vw : w≠v := across ▸ D.away (port i)
  have separate (k : Fin 4) : P.edge 0≠Q.edge k := by
    intro bad
    have nearRoot := P.joins 0
    have root : P.neighbor 0=B.G.terminal s := S.root
    rw [root,bad] at nearRoot
    have far := Q.joins k
    have inc : (B.G.edge (Q.edge k)).1=w ∨ (B.G.edge (Q.edge k)).2=w := by
      rcases far with e|e
      · exact Or.inl (congrArg Prod.fst e)
      · exact Or.inr (congrArg Prod.snd e)
    rcases nearRoot with e|e <;> rw [e] at inc <;> rcases inc with q|q <;>
      first | exact vw q.symm | exact E.ordinary s q.symm
  intro z mem pos l r T
  by_cases hit : l=h ∨ r=h
  · let p := z.1
    have farUses := use_iff (E.arm.injective.comp slot_bijective.1) p T
    have used : p.uses (P.edge I)=true := by rw [eq]; exact (farUses h).2 (hit.imp Eq.symm Eq.symm)
    have used0 : p.uses (P.edge 0)=true := pure z mem pos (near ▸ used)
    rcases decompose P (covers_ports D B.one) p.steps p.walksTo p.simple (D.ordinary _).symm (D.ordinary _).symm with off|⟨a,b,ab,⟨N⟩⟩
    · exact (off _ (List.contains_iff_mem.mp used0) ⟨0,rfl⟩).elim
    have nearUses := use_iff (D.arm.injective.comp slot_bijective.1) p N
    have arms := (nearUses 0).1 used0
    have shared := (nearUses I).1 used
    let g := SaturatedCenter.pin B.G
    have geo : pathLength (lengthOf g.val) p=dist p.src p.dst :=
      tight_of_positive_weight (pinned_admissible _ g.property) valid
        (((ceiling_iff_saturated valid).mpr sat).trans (SaturatedCenter.pin_minimum F valid sat).2.symm) z mem pos
    have center : g.val P.center=.center := SaturatedCenter.pin_ordinary D.ordinary
    have root : g.val (P.neighbor 0)=natural s := (congrArg g.val S.root).trans (g.property s)
    have cd (x : Terminal n m) : d .center (natural x)=2 := by cases x <;> norm_num [d,natural,siteDist]
    have bounds := slices P g p N geo
    dsimp only at bounds
    rw [center,show dist p.src p.dst=2 from sat.2 z mem pos] at bounds
    have ends : (a=0 → p.src=s) ∧ (b=0 → p.dst=s) := by
      constructor
      · intro aa
        have le := bounds.1
        rw [aa,root,cd,cd] at le
        norm_num at le
        exact four_zero (by linarith only [le])
      · intro bb
        have le := bounds.2.1
        rw [bb,root,cd,d_symm (natural p.src) .center,cd] at le
        norm_num at le
        exact (four_zero (by linarith only [le])).symm
    have order := turn_orders N T
    constructor
    · intro hl
      rcases arms with aa|bb
      · exact ends.1 aa.symm
      rcases shared with sa|sb
      · exact (separate r (bb ▸ order.1 (by rw [←sa,hl,eq]))).elim
      · exact (ineq (sb.trans bb.symm)).elim
    · intro hr
      rcases arms with aa|bb
      · rcases shared with sa|sb
        · exact (ineq (sa.trans aa.symm)).elim
        · exact (separate l (aa ▸ order.2 (by rw [←sb,hr,eq]))).elim
      · exact ends.2 bb.symm
  · exact ⟨fun e => (hit (.inl e)).elim,fun e => (hit (.inr e)).elim⟩

end Karzanov.DoubleClique.Island.ExteriorPrice

namespace Karzanov.DoubleClique
open Island Island.ExteriorPrice Island.ExteriorPrice.SingleArm Island.CenterSplit
variable {n m : ℕ} {B : CenterCase n m centerOrigin} {v w : Fin B.G.nV}
  {D : FourFork B.G B.c v} {s : Terminal n m} {S : SingleArm D s}

/-- An active nomination cannot lead to an ordinary site with two true
terminal arms. The shared ordinary port is (1,false) at the receiver. -/
theorem NaturalArmWitnesses.active_double_arm_impossible (W : NaturalArmWitnesses S)
    (hn : 3≤n) (hm : 3≤m) (dual : ∀ G : Network n m, PinnedDuality G)
    (i : Fin 3) (active : dist s (W.root i)=2) (E : FourFork B.G B.c w)
    (across : D.neighbor (port i)=w) (back : E.neighbor (1,false)=v) (edge : E.arm (1,false)=D.arm (port i))
    (x y : Terminal n m) (first : E.neighbor (0,false)=B.G.terminal x) (second : E.neighbor (0,true)=B.G.terminal y)
    (last : CutParity.Ordinary B.G (E.neighbor (1,true))) : False := by
  obtain ⟨F,valid,sat,_,half,stock⟩ := W.active_corner_pure hn hm dual i active
  have pure := fun a mem pos used => (stock a mem pos used).1
  have oriented := S.shared_turn_rooted E F valid sat i 2 across edge pure
  have ordinary (q : Bool) : CutParity.Ordinary B.G (E.neighbor (1,q)) := by
    cases q
    · rw [back]; exact D.ordinary
    · exact last
  have remote : load F ((ports E).edge 2)=1/2 := by change load F (E.arm (1,false))=_; rwa [edge]
  obtain ⟨sx,sy⟩ := DoubleReceiver.shared_root_distances E (dual _) F valid sat s x y first second ordinary remote oriented
  have near : (ports D).edge (ordinaryPort i)=D.arm (port i) := by fin_cases i <;> rfl
  exact S.active_double_arm_bypass F valid sat i (W.root i) (W.price i) (near ▸ half) (near ▸ pure)
    false across edge.symm x y first second sx sy

end Karzanov.DoubleClique
