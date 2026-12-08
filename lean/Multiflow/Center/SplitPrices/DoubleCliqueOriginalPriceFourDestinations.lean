import Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourSlices
import Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourCentered

/-! Physical positive turns supply the actual destinations on both
zero legs. The same minimizing child pin satisfies every resulting
centered-label constraint, including when a leg has several
destinations. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.PriceFour.Mixed
noncomputable section
open scoped Classical
open CenterSplit SplitMetric Rooted
open private pairMask ends_at_four from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourTurnBill
open private use_iff from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourLocked
open private on_true_side from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourSlices
open private data_cases from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourCentered
open private d_symm from Multiflow.Model.TerminalMetrics.DoubleCliqueSplitMetric
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {v : Fin G.nV}

def destination (p : Route G) (t : Terminal n m) := if p.src=t then p.dst else p.src

theorem positive_turn (F : Stock G) (P : Ports G) (i j : Fin 4) (nn : ∀ z ∈ F, 0≤z.2)
    (pos : 0<mass F P i j) : ∃ z ∈ F, 0<z.2 ∧ mark P z.1 i=true ∧ mark P z.1 j=true := by
  by_contra! none
  have le := bill_mono_on F nn (fun p => double (mark P p) i j) (fun _ => 0) (by
    intro z mem w
    have h : ¬(mark P z.1 i=true ∧ mark P z.1 j=true) := fun t => by
      have := none z mem w t.1
      simp_all
    simp [double,h])
  change 0 < bill F (fun p => double (mark P p) i j) at pos
  rw [bill_const,mul_zero] at le
  exact (not_lt_of_ge le) pos

private theorem cut_oriented (D : FourFork G c v) (one : ∀ e,c e=1) (p : Route G)
    (i j : Fin 4) (ne : i≠j) (hit : mark (ports D) p i=true) (also : mark (ports D) p j=true) :
    Nonempty (Through (P:=ports D) (s:=G.terminal p.src) (t:=G.terminal p.dst) p.steps i j) ∨
    Nonempty (Through (P:=ports D) (s:=G.terminal p.src) (t:=G.terminal p.dst) p.steps j i) := by
  let P := ports D
  have inj : Function.Injective P.edge := D.arm.injective.comp slot_bijective.1
  rcases decompose P (covers_ports D one) p.steps p.walksTo p.simple (D.ordinary _).symm (D.ordinary _).symm with out|⟨a,b,_,⟨T⟩⟩
  · exact (out _ (List.contains_iff_mem.mp hit) ⟨i,rfl⟩).elim
  · rcases (use_iff inj p T i).mp hit with rfl|rfl <;> rcases (use_iff inj p T j).mp also with rfl|rfl <;>
      first | exact (ne rfl).elim | exact Or.inl ⟨T⟩ | exact Or.inr ⟨T⟩

theorem turn_relation_of_roots (D : FourFork G c v) (one : ∀ e,c e=1) (g : Pinned G)
    (s r t : Terminal n m)
    (arm : (ports D).neighbor 2=G.terminal t) (rs : dist s r=2) (st : dist s t=1)
    (p : Route G)
    (central : pathLength (lengthOf (SaturatedCenter.pin G).val) p=dist p.src p.dst)
    (strong : dist p.src p.dst=2) (legal : crossed (mark (ports D) p))
    (eq : 2*(dist p.src p.dst : ℝ) = exteriorLength (ports D) g.val p +
      bonus (atPorts D g) (natural r) (mark (ports D) p))
    (ends : ∀i j, Through (P:=ports D) (s:=G.terminal p.src) (t:=G.terminal p.dst) p.steps i j →
      (i=0 → natural p.src=natural r ∧ natural p.dst=natural s) ∧ (j=0 → natural p.dst=natural r ∧ natural p.src=natural s))
    (i j : Fin 4) (hi : i=0 ∨ i=2) (hj : j=1 ∨ j=3)
    (useI : mark (ports D) p i=true) (useJ : mark (ports D) p j=true) :
    let L := atPorts D g
    let a := if i=0 then r else t
    let b := if i=0 then s else destination p t
    d (natural a) (L i) + d (natural b) (L j) + bonus L (natural r) (pairMask i j) = 4 := by
  let P := ports D
  let L := atPorts D g
  have ne : i≠j := by rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> decide
  have inj : Function.Injective P.edge := D.arm.injective.comp slot_bijective.1
  have bits {a b : Fin 4} (T : Through (P:=P) (s:=G.terminal p.src) (t:=G.terminal p.dst) p.steps a b) :
      mark P p=pairMask a b := by
    funext k
    apply Bool.eq_iff_iff.mpr
    simpa only [mark,pairMask,decide_eq_true_eq] using use_iff inj p T k
  have forward {a b : Fin 4} (T : Through (P:=P) (s:=G.terminal p.src) (t:=G.terminal p.dst) p.steps a b) (diff : a≠b) :
      d (natural p.src) (L a)+d (natural p.dst) (L b)+bonus L (natural r) (pairMask a b)=4 := by
    have rel := (tight_slices_of_roots D g s r t arm rs st p strong legal eq T diff (ends _ _ T)).2.2
    change _ + _ +bonus L (natural r) (mark P p)=4 at rel
    rwa [bits T] at rel
  rcases cut_oriented D one p i j ne useI useJ with ⟨⟨T⟩⟩|⟨⟨T⟩⟩
  · have rel := forward T ne
    rcases hi with rfl|rfl
    · obtain ⟨src,dst⟩ := (ends _ _ T).1 rfl
      simpa only [if_pos rfl,src,dst,L] using rel
    · have src := (on_true_side D p t arm central strong T).1 rfl
      simpa [src,destination,L] using rel
  · have rel := forward T ne.symm
    have perm : pairMask j i = pairMask i j := by funext k; simp only [pairMask,or_comm]
    rw [perm,add_comm (d (natural p.src) (L j))] at rel
    rcases hi with rfl|rfl
    · obtain ⟨dst,src⟩ := (ends _ _ T).2 rfl
      simpa only [if_pos rfl,src,dst,L] using rel
    · have dst := (on_true_side D p t arm central strong T).2 rfl
      have wrong : p.src≠t := dst ▸ p.distinct
      simpa [dst,destination,wrong,L] using rel

private theorem turn_relation (D : FourFork G c v) (one : ∀ e,c e=1) (f g : Pinned G)
    (s r t : Terminal n m) (center : f.val v=natural s) (far : f.val ((ports D).neighbor 0)=natural r)
    (arm : (ports D).neighbor 2=G.terminal t) (rs : dist s r=2) (st : dist s t=1)
    (p : Route G) (geo : pathLength (lengthOf f.val) p=dist p.src p.dst)
    (central : pathLength (lengthOf (SaturatedCenter.pin G).val) p=dist p.src p.dst)
    (strong : dist p.src p.dst=2) (legal : crossed (mark (ports D) p))
    (eq : 2*(dist p.src p.dst : ℝ) = exteriorLength (ports D) g.val p +
      bonus (atPorts D g) (natural r) (mark (ports D) p))
    (i j : Fin 4) (hi : i=0 ∨ i=2) (hj : j=1 ∨ j=3)
    (useI : mark (ports D) p i=true) (useJ : mark (ports D) p j=true) :
    let L := atPorts D g
    let a := if i=0 then r else t
    let b := if i=0 then s else destination p t
    d (natural a) (L i) + d (natural b) (L j) + bonus L (natural r) (pairMask i j) = 4 := by
  have four : d (natural s) (natural r)=4 := by norm_num [d,natural_distance,rs]
  exact turn_relation_of_roots D one g s r t arm rs st p central strong legal eq
    (fun _ _ T => ends_at_four (ports D) f p T geo _ _ center far four) i j hi hj useI useJ

/-- All four old turns have independently extracted physical path-length
equalities under this particular child pin. Port 2 is the true arm. -/
theorem actual_destinations (B : CenterCase n m centerOrigin) {v : Fin B.G.nV} (D : FourFork B.G B.c v)
    (f : Pinned B.G) (F : Stock B.G) (feas : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F)
    (geo : ∀ z ∈ F, 0<z.2 → pathLength (lengthOf f.val) z.1=dist z.1.src z.1.dst)
    (s r t : Terminal n m) (center : f.val v=natural s) (far : f.val ((ports D).neighbor 0)=natural r)
    (arm : (ports D).neighbor 2=B.G.terminal t) (rs : dist s r=2) (st : dist s t=1)
    (table : Marginals F (ports D)) (w03 : mass F (ports D) 0 3=1/2) (w21 : mass F (ports D) 2 1=1/2)
    (row : Pinned (D.permuted (Equiv.refl _)).network) (loss : pinnedCost (D.permuted (Equiv.refl _)).capacity row+1=terminalCeiling B.G B.c)
    (z w : Route B.G × ℝ) (mz : z∈F) (mw : w∈F) (pz : 0<z.2) (pw : 0<w.2)
    (z2 : mark (ports D) z.1 2=true) (z1 : mark (ports D) z.1 1=true)
    (w2 : mark (ports D) w.1 2=true) (w3 : mark (ports D) w.1 3=true) :
    let L := atPorts D (extension D (Equiv.refl _) row)
    let u := destination z.1 t
    Blocker.Centered s r t u (SitePrice.meet (natural r) (L 0)) (SitePrice.meet (natural s) (L 1))
      (SitePrice.meet (natural s) (L 3)) := by
  let P := ports D
  let g := extension D (Equiv.refl _) row
  let L := atPorts D g
  have bills := (tight_bill B D f F feas sat geo s r t center far arm rs st table w03 w21 row loss).1
  have rel (z) (mem : z∈F) (wt : 0<z.2) := turn_relation D B.one f g s r t center far arm rs st z.1 (geo z mem wt)
    (tight_of_positive_weight (pinned_admissible _ (SaturatedCenter.pin B.G).property) feas
      (((ceiling_iff_saturated feas).mpr sat).trans (SaturatedCenter.pin_minimum F feas sat).2.symm) z mem wt)
    (sat.2 z mem wt) (table.routing z mem wt) (bills z mem wt)
  obtain ⟨u,mu,pu,u0,u1⟩ := positive_turn F P 0 1 feas.1 (by
    change 0<mass F (ports D) 0 1; linarith only [table.row0,w03])
  obtain ⟨v,mv,pv,v0,v3⟩ := positive_turn F P 0 3 feas.1 (by change 0<mass F (ports D) 0 3; linarith only [w03])
  have f01 := rel u mu pu 0 1 (.inl rfl) (.inl rfl) u0 u1
  have f03 := rel v mv pv 0 3 (.inl rfl) (.inr rfl) v0 v3
  have f21 := rel z mz pz 2 1 (.inr rfl) (.inl rfl) z2 z1
  have f23 := rel w mw pw 2 3 (.inr rfl) (.inr rfl) w2 w3
  have atL : L 2=natural t := by change g.val ((ports D).neighbor 2)=natural t; rw [arm,g.property]
  change (atPorts D g) 2 = natural t at atL
  simp [bonus,single,double,pairMask,atL] at f01 f03 f21 f23
  have dest (k) (mem : k∈F) (wt : 0<k.2) (use : mark P k.1 2=true) : dist t (destination k.1 t)=2 := by
    have ends := end_of_used_arm k.1 (arm ▸ P.joins 2) use
    have two := sat.2 k mem wt
    rcases ends with h|h
    · simp [destination,h,two]
    · have diff := k.1.distinct
      simpa only [h,destination,if_neg diff] using (show dist k.1.dst k.1.src=2 by
        cases x : k.1.src <;> cases y : k.1.dst <;> simpa only [x,y,dist,eq_comm] using two)
  have d1 := dest z mz pz z2
  have d3 := dest w mw pw w2
  have ct : dist (destination z.1 t) r=1 := by
    have h := data_cases s r t (destination z.1 t) (destination w.1 t) ⟨rs,st,d1,d3⟩
    rcases h with ⟨_,_,_,_,_,_,_,_,_,hR,_,hC,_⟩|⟨_,_,_,_,_,_,_,_,_,hR,_,hC,_⟩ <;> rw [hC,hR] <;> rfl
  apply Blocker.centered_pattern (a := destination w.1 t) _ _ _ rs ct st d3
  change 4 ≤ Blocker.delta (natural t) (L 0) (L 1) (L 3) - Blocker.excess (natural s) (natural r) (natural t) (natural (destination z.1 t)) (natural (destination w.1 t)) (L 0) (L 1) (L 3)
  unfold Blocker.delta Blocker.excess
  have same : d (natural t) (natural t)=0 := by simp [d,natural_self]
  simp only [same,zero_add] at f21 f23
  simp only [L]
  linarith only [f01,f03,f21,f23,d_symm ((atPorts D g) 0) ((atPorts D g) 1),d_symm ((atPorts D g) 0) ((atPorts D g) 3),
    d_symm ((atPorts D g) 3) (natural (destination w.1 t)),d_symm ((atPorts D g) 1) (natural (destination z.1 t)),d_symm (natural t) ((atPorts D g) 3),d_symm (natural r) ((atPorts D g) 0)]

end
end Multiflow.DoubleClique.Island.PriceFour.Mixed
