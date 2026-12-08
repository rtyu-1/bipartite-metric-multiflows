import Multiflow.Center.NeighborLabels.DoubleCliqueReciprocalReceiver
import Multiflow.Center.NeighborLabels.DoubleCliqueABBReceiverEnds

/-! A pure shared half arriving at a different root on the same bank rules
out every opposite-bank nomination on the receiver's shared port. -/
variable {centerOrigin : Karzanov.DoubleClique.Island.CenterOrigin}

namespace Karzanov.DoubleClique.Island.ExteriorPrice
open SingleArm CenterSplit NeighborBounds
open private use_iff from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourLocked
variable {n m : ℕ} {G : Network n m}

private theorem across_two (a b c : Terminal n m) (ab : dist a b=2) (ac : dist a c=1) :
    dist b c=1 := by
  cases a <;> cases b <;> cases c <;> simp only [dist] at * <;> split_ifs at * <;> simp_all

private theorem charge (t y : Terminal n m) (h : Fin 3) (p : Route G)
    (l r : Fin 4) (lr : l≠r) (K : ℝ) (two : dist p.src p.dst=2)
    (al : l=0 → 4-2*rd p.src t-2*rd p.dst y ≤ K)
    (ar : r=0 → 4-2*rd p.src y-2*rd p.dst t ≤ K)
    (sl : l=ordinaryPort h → 4-2*rd p.src t-2*rd p.dst y ≤ -K)
    (sr : r=ordinaryPort h → 4-2*rd p.src y-2*rd p.dst t ≤ -K) :
    4 - (siteDist (natural p.src) (fill t (barrierRow t y h) (slot l)) : ℝ) -
      siteDist (natural p.dst) (fill t (barrierRow t y h) (slot r)) ≤
      (if l=0 ∨ r=0 then K else 0) + (if l=ordinaryPort h ∨ r=ordinaryPort h then -K else 0) := by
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
       | exact same _ | exact al a | exact ar b | exact sl f | exact sr g)

variable {B : CenterCase n m centerOrigin} {w : Fin B.G.nV} {E : FourFork B.G B.c w} {t : Terminal n m}

private theorem signed_deficit (T : SingleArm E t) (F : Stock B.G)
    (valid : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F)
    (h : Fin 3) (y : Terminal n m) (K : ℝ)
    (half : load F ((ports E).edge (ordinaryPort h))=1/2)
    (cert : ∀ a∈F, 0<a.2 → ∀ l r : Fin 4,
      Through (P:=ports E) (s:=B.G.terminal a.1.src) (t:=B.G.terminal a.1.dst) a.1.steps l r →
      (l=0 → 4-2*rd a.1.src t-2*rd a.1.dst y ≤ K) ∧
      (r=0 → 4-2*rd a.1.src y-2*rd a.1.dst t ≤ K) ∧
      (l=ordinaryPort h → 4-2*rd a.1.src t-2*rd a.1.dst y ≤ -K) ∧
      (r=ordinaryPort h → 4-2*rd a.1.src y-2*rd a.1.dst t ≤ -K)) :
    T.deficit F (barrierRow t y h) ≤ K/2 := by
  let P := ports E
  let hit (p : Route B.G) (k : Fin 4) : ℝ := if p.uses (P.edge k) then 1 else 0
  let upper (p : Route B.G) := hit p 0*K + hit p (ordinaryPort h)*(-K)
  have pay := (T.deficit_turn_bound F (barrierRow t y h) valid.1 upper (by
    intro a _ _ out
    have off (k : Fin 4) : a.1.uses (P.edge k) = false := Bool.eq_false_iff.mpr
      (fun use => out _ (List.contains_iff_mem.mp use) ⟨k,rfl⟩)
    simp [upper,hit,off]) (by
      intro a mem pos l r ne path
      obtain ⟨al,ar,sl,sr⟩ := cert a mem pos l r path
      have flag (k : Fin 4) (u : ℝ) : (if l=k ∨ r=k then u else 0) = hit a.1 k*u := by
        have used := use_iff (E.arm.injective.comp slot_bijective.1) a.1 path k
        change (a.1.uses (P.edge k)=true) ↔ _ at used
        have test : (l=k ∨ r=k) ↔ (k=l ∨ k=r) := or_congr eq_comm eq_comm
        by_cases yes : k=l ∨ k=r
        · rw [if_pos (test.mpr yes)]; simp [hit,used.mpr yes]
        · rw [if_neg (fun v => yes (test.mp v))]; simp [hit,Bool.eq_false_iff.mpr (fun v => yes (used.mp v))]
      exact (charge t y h a.1 l r ne K (sat.2 a mem pos) al ar sl sr).trans_eq
        (congrArg₂ (·+·) (flag 0 K) (flag (ordinaryPort h) (-K))))).1
  have arm := E.joined (0,false)
  rw [T.root] at arm
  have incident : (B.G.edge (P.edge 0)).1 = B.G.terminal t ∨ (B.G.edge (P.edge 0)).2 = B.G.terminal t := by
    rcases arm with e|e <;> simp [P,ports,slot,e]
  have full : load F (P.edge 0)=1 := by
    simpa only [B.one,Nat.cast_one] using incident_full_of_terminalLoad valid t (sat.1 t) _ incident
  change load F (P.edge (ordinaryPort h))=1/2 at half
  have amount : bill F upper=K/2 := by simp only [upper,hit,bill_add,bill_mul,load_flag,full,half]; ring
  exact pay.trans_eq amount

/-- When every terminal-arm path joins t to s and the shared half is rooted
at s, its half-unit capacity forces the shared nomination back to s. -/
theorem SingleArm.rooted_reciprocal_receiver (T : SingleArm E t) (F : Stock B.G)
    (valid : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F)
    (h : Fin 3) (s y : Terminal n m) (st : dist s t=2)
    (half : load F ((ports E).edge (ordinaryPort h))=1/2)
    (shared : ∀ a∈F, 0<a.2 → ∀ l r : Fin 4,
      Through (P:=ports E) (s:=B.G.terminal a.1.src) (t:=B.G.terminal a.1.dst) a.1.steps l r →
      (l=ordinaryPort h → a.1.src=s) ∧ (r=ordinaryPort h → a.1.dst=s))
    (ends : ReceivingArmEnds E F t s) (sharp : T.price (barrierRow t y h) = -2) : y=s := by
  have span : rd s t=2 := by exact_mod_cast st
  have upper := signed_deficit T F valid sat h y (4-2*rd s y) half (by
    intro a ha pos l r path
    obtain ⟨al,ar⟩ := ends a ha pos l r path
    obtain ⟨sl,sr⟩ := shared a ha pos l r path
    have two : rd a.1.src a.1.dst=2 := by exact_mod_cast sat.2 a ha pos
    have geo := tri a.1.src y a.1.dst
    rw [two,sym y a.1.dst] at geo
    refine ⟨fun e => ?_,fun e => ?_,fun e => ?_,fun e => ?_⟩
    · obtain ⟨p,q⟩ := al e; rw [p,q,zero]; linarith
    · obtain ⟨p,q⟩ := ar e; rw [p,q,zero]; linarith
    · rw [sl e] at geo ⊢; rw [span]; linarith only [geo]
    · rw [sr e] at geo ⊢; rw [span]; linarith only [geo])
  have low := (T.deficit_bound F (barrierRow t y h) valid sat).1
  rw [sharp] at low
  norm_num at low
  have sy : dist s y=0 := by exact_mod_cast (by linarith only [low,upper,Nat.cast_nonneg (α:=ℝ) (dist s y)] : (dist s y:ℝ)=0)
  exact (PriceFour.roots_equal ((siteDist_eq_zero _ _).mp (by rw [natural_distance,sy,Nat.mul_zero]))).symm

/-- Without fixing the second endpoint of the terminal-arm routes, the same
calculation already bounds the deficit of every opposite nomination by one. -/
theorem SingleArm.same_bank_shared_deficit (T : SingleArm E t) (F : Stock B.G)
    (valid : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F)
    (h : Fin 3) (s b d y : Terminal n m) (st : dist s t=2) (opp : dist t y=1)
    (half : load F ((ports E).edge (ordinaryPort h))=1/2)
    (ends : ABBReceivingEnds E F s b d t h) : T.deficit F (barrierRow t y h) ≤ 1 := by
  have sy := across_two t s y (by exact_mod_cast (sym t s).trans (by exact_mod_cast st : rd s t=2)) opp
  apply (signed_deficit T F valid sat h y 2 half ?_).trans_eq (by norm_num)
  intro a ha pos l r path
  have e := ends a ha pos l r path
  have two := sat.2 a ha pos
  have rev : dist a.1.dst a.1.src=2 := by exact_mod_cast (sym a.1.dst a.1.src).trans (by exact_mod_cast two : rd a.1.src a.1.dst=2)
  refine ⟨fun z => ?_,fun z => ?_,fun z => ?_,fun z => ?_⟩
  · rw [e.armIn z,zero]
    have d := across_two t a.1.dst y (e.armIn z ▸ two) opp
    norm_num [rd,d]
  · rw [e.armOut z,zero]
    have d := across_two t a.1.src y (e.armOut z ▸ rev) opp
    norm_num [rd,d]
  · have d := across_two s a.1.dst y (e.sharedIn z ▸ two) sy
    rw [e.sharedIn z]; norm_num [rd,st,d]
  · have d := across_two s a.1.src y (e.sharedOut z ▸ rev) sy
    rw [e.sharedOut z]; norm_num [rd,st,d]

end Karzanov.DoubleClique.Island.ExteriorPrice
