import Multiflow.Center.TerminalArms.DoubleCliqueSharedActiveReceiver

/-! Two color classes on an inactive shared half pay different signed
coefficients. The terminal arm and both quarters are charged to a single
corner stock. -/
variable {centerOrigin : Karzanov.DoubleClique.Island.CenterOrigin}

namespace Karzanov.DoubleClique.Island.ExteriorPrice
open SingleArm CenterSplit NeighborBounds PriceFour.Mixed
open private use_iff from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourLocked
variable {n m : ℕ} {G : Network n m}

private theorem quarter_turn (t y : Terminal n m) (h : Fin 3) (p : Route G)
    (l r : Fin 4) (lr : l≠r) (K Q : ℝ) (both : 0≤K+Q) (two : dist p.src p.dst=2)
    (al : l=0 → 4-2*rd p.src t-2*rd p.dst y ≤ K)
    (ar : r=0 → 4-2*rd p.src y-2*rd p.dst t ≤ K)
    (sl : l=ordinaryPort h → 4-2*rd p.src t-2*rd p.dst y ≤ Q)
    (sr : r=ordinaryPort h → 4-2*rd p.src y-2*rd p.dst t ≤ Q) :
    4 - (siteDist (natural p.src) (fill t (barrierRow t y h) (slot l)) : ℝ) -
      siteDist (natural p.dst) (fill t (barrierRow t y h) (slot r)) ≤
      (if l=0 ∨ r=0 then K else 0) + (if l=ordinaryPort h ∨ r=ordinaryPort h then Q else 0) := by
  have tag (k : Fin 4) : fill t (barrierRow t y h) (slot k) =
      natural (if k=0 ∨ k=ordinaryPort h then t else y) := by
    fin_cases h <;> fin_cases k <;> rfl
  have apart : (0:Fin 4) ≠ ordinaryPort h := by fin_cases h <;> decide
  have same (x : Terminal n m) : 4-2*rd p.src x-2*rd p.dst x ≤ 0 := by
    have tr := tri p.src x p.dst
    rw [sym x p.dst] at tr
    change (dist p.src p.dst : ℝ) ≤ _ at tr
    rw [two,Nat.cast_ofNat] at tr
    linarith only [tr]
  have distinct₀ : ¬(l=0 ∧ r=0) := fun q => lr (q.1.trans q.2.symm)
  have distinct₁ : ¬(l=ordinaryPort h ∧ r=ordinaryPort h) := fun q => lr (q.1.trans q.2.symm)
  have disjoint (u : Fin 4) : ¬(u=0 ∧ u=ordinaryPort h) := fun q => apart (q.1.symm.trans q.2)
  simp only [tag,natural_distance,Nat.cast_mul,Nat.cast_ofNat]
  by_cases a : l=0 <;> by_cases b : r=0 <;> by_cases f : l=ordinaryPort h <;> by_cases g : r=ordinaryPort h
  all_goals first
    | exact (distinct₀ ⟨a,b⟩).elim
    | exact (distinct₁ ⟨f,g⟩).elim
    | exact (disjoint l ⟨a,f⟩).elim
    | exact (disjoint r ⟨b,g⟩).elim
    | (simp only [a,b,f,g,apart,apart.symm,lr,lr.symm,eq_self,true_or,or_true,false_or,
        or_false,ite_true,ite_false,zero_add,add_zero,add_neg_cancel]; first
       | exact (same _).trans both | exact same _ | exact al a | exact ar b | exact sl f | exact sr g)

variable {B : CenterCase n m centerOrigin} {w : Fin B.G.nV} {E : FourFork B.G B.c w} {t : Terminal n m}

/-- The quarter whose entry root lies on the receiver's bank charges −2.
The other quarter charges two minus twice its partner's nomination distance. -/
theorem SingleArm.inactive_quarter_bound (T : SingleArm E t) (F : Stock B.G)
    (valid : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F)
    (h : Fin 3) (y u v b d : Terminal n m) (ut : dist u t=2) (vy : dist v y=1)
    (bt : dist b t=1) (ty : dist t y=1) (bank : Route B.G → Bool)
    (first : bill F (fun p => if p.uses ((ports E).edge (ordinaryPort h)) && bank p then 1 else 0)=1/4)
    (other : bill F (fun p => if p.uses ((ports E).edge (ordinaryPort h)) && !(bank p) then 1 else 0)=1/4)
    (turns : ∀ a∈F, 0<a.2 → ∀ l r : Fin 4,
      Through (P:=ports E) (s:=B.G.terminal a.1.src) (t:=B.G.terminal a.1.dst) a.1.steps l r →
      (l=ordinaryPort h → (if bank a.1 then a.1.src=u ∧ a.1.dst=v else a.1.src=b ∧ a.1.dst=d)) ∧
      (r=ordinaryPort h → (if bank a.1 then a.1.src=v ∧ a.1.dst=u else a.1.src=d ∧ a.1.dst=b))) :
    T.deficit F (barrierRow t y h) ≤ 2-rd d y/2 := by
  let P := ports E
  let H := ordinaryPort h
  let hit (k : Fin 4) (p : Route B.G) : ℝ := if p.uses (P.edge k) then 1 else 0
  let A (p : Route B.G) : ℝ := if p.uses (P.edge H) && bank p then 1 else 0
  let C (p : Route B.G) : ℝ := if p.uses (P.edge H) && !(bank p) then 1 else 0
  let Q := 2-2*rd d y
  let upper (p : Route B.G) := hit 0 p * 2 + A p*(-2) + C p*Q
  have nonneg : -2 ≤ Q := by
    have top (a b : Terminal n m) : dist a b≤2 := by cases a <;> cases b <;> simp [dist] <;> split <;> decide
    have limit : rd d y≤2 := by exact_mod_cast top d y
    dsimp only [Q]; linarith
  have pay := (T.deficit_turn_bound F (barrierRow t y h) valid.1 upper (by
    intro a _ _ out
    have off (k : Fin 4) : a.1.uses (P.edge k)=false := Bool.eq_false_iff.mpr
      (fun used => out _ (List.contains_iff_mem.mp used) ⟨k,rfl⟩)
    simp [upper,hit,A,C,off]) (by
    intro a mem pos l r lr T₀
    let p := a.1
    let q := if bank p then -2 else Q
    have posq : 0 ≤ 2+q := by dsimp only [q]; split <;> linarith only [nonneg]
    have base (x z : Terminal n m) (two : dist x z=2) : 4-2*rd x t-2*rd z y ≤ 2 := by
      have a₁ := tri x t z
      have a₂ := tri t y z
      rw [sym y z] at a₂
      have xz : rd x z=2 := by exact_mod_cast two
      have span : rd t y=1 := by exact_mod_cast ty
      linarith only [xz,span,a₁,a₂]
    have shared (x z : Terminal n m)
        (ends : if bank p then x=u ∧ z=v else x=b ∧ z=d) : 4-2*rd x t-2*rd z y ≤ q := by
      cases cl : bank p <;> simp only [cl,Bool.false_eq_true,if_false,if_true] at ends <;>
        rcases ends with ⟨rfl,rfl⟩ <;> norm_num [q,Q,cl,rd,bt,ut,vy]
    have same := sat.2 a mem pos
    have rev : dist p.dst p.src=2 := (show dist p.dst p.src=dist p.src p.dst by exact_mod_cast sym p.dst p.src).trans same
    have ends := turns a mem pos l r T₀
    have left := fun hl => shared p.src p.dst (ends.1 hl)
    have swapped (hr : r=H) : 4-2*rd p.src y-2*rd p.dst t ≤ q := by
      have cond : if bank p then p.dst=u ∧ p.src=v else p.dst=b ∧ p.src=d := by
        have e := ends.2 hr
        change (if bank p then p.src=v ∧ p.dst=u else p.src=d ∧ p.dst=b) at e
        cases flag : bank p <;> simp only [flag,Bool.false_eq_true,if_false,if_true] at e ⊢ <;> exact e.symm
      linarith only [shared p.dst p.src cond]
    have price := quarter_turn t y h p l r lr 2 q posq same (fun _ => base _ _ same)
      (fun _ => by linarith only [base _ _ rev]) left swapped
    have indicator (k : Fin 4) (v : ℝ) : (if l=k ∨ r=k then v else 0) = hit k p*v := by
      have uses := use_iff (E.arm.injective.comp slot_bijective.1) p T₀ k
      change p.uses (P.edge k)=true ↔ _ at uses
      by_cases yes : k=l ∨ k=r
      · rw [if_pos (yes.imp Eq.symm Eq.symm)]; simp [hit,uses.mpr yes]
      · rw [if_neg (fun e => yes (e.imp Eq.symm Eq.symm))]; simp [hit,Bool.eq_false_iff.mpr (fun e => yes (uses.mp e))]
    rw [indicator,indicator] at price
    apply price.trans_eq
    change hit 0 p*2 + hit H p*q=upper p
    cases eq : bank p <;> cases used : p.uses (P.edge H) <;> simp [hit,upper,A,C,q,eq,used])).1
  have lim : load F (P.edge 0) ≤ 1 := by simpa [B.one] using valid.2 (P.edge 0)
  change bill F A=1/4 at first
  change bill F C=1/4 at other
  simp only [upper,bill_add,bill_mul,hit,load_flag,first,other,Q] at pay
  linarith only [pay,lim]

end Karzanov.DoubleClique.Island.ExteriorPrice
