import Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourHalfTurns
import Multiflow.Algorithm.FlowAssembly.DoubleCliqueTaggedPartners
import Multiflow.Center.TerminalArms.DoubleCliqueTwoActiveNeighborBounds
import Multiflow.Center.TerminalArms.DoubleCliqueActiveDoubleArmPin

/-! At a two-terminal receiver assign two units to each of the three
unshared ports and minus two to the shared port. Its half load leaves a
budget of five. A split blocker with doubled exterior deficit six can
therefore only have the source root at its two ordinary ports. -/
variable {centerOrigin : Karzanov.DoubleClique.Island.CenterOrigin}

namespace Karzanov.DoubleClique.Island.ExteriorPrice.DoubleReceiver
noncomputable section
open CenterSplit SplitMetric PriceFour.Mixed
open private measure_port from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourMarginals
open private use_iff from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourLocked
open private walk_bound outside_cost from Multiflow.Center.Configuration.DoubleCliqueCenterSplitInvoice
open private bill_reward from Multiflow.Center.Configuration.DoubleCliqueCenterSplitRaw
open private exterior_paid from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourHalfTurns
open private d_nonneg d_triangle d_symm from Multiflow.Model.TerminalMetrics.DoubleCliqueSplitMetric
variable {n m : ℕ} {B : CenterCase n m centerOrigin} {w : Fin B.G.nV} {E : FourFork B.G B.c w}

private def fee (m : Mask) := single m 0 * 2 + single m 1 * 2 + single m 3 * 2 - single m 2 * 2

private theorem fee_turn (m : Mask) (l r : Fin 4) (lr : l≠r)
    (form : ∀ i, m i=true ↔ i=l ∨ i=r) : fee m = if l=2 ∨ r=2 then 0 else 4 := by
  let one (b : Bool) : ℤ := if b then 1 else 0
  have tab : ∀ (z : Mask) (i j : Fin 4), i≠j → (∀ k, z k=true ↔ k=i ∨ k=j) →
      one (z 0)*2 + one (z 1)*2 + one (z 3)*2 - one (z 2)*2 = if i=2 ∨ j=2 then 0 else 4 := by
    unfold one
    decide +kernel
  simpa only [one,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_ite,Int.cast_zero,Int.cast_one,
    Int.cast_ofNat,fee,single] using congrArg (fun k : ℤ => (k:ℝ)) (tab m l r lr form)

private theorem lengths {G : Network n m} (P : Ports G) (g : Pinned G) (p : Route G) {l r : Fin 4}
    (T : Through (P:=P) (s:=G.terminal p.src) (t:=G.terminal p.dst) p.steps l r) :
    d (natural p.src) (g.val (P.neighbor l)) + d (natural p.dst) (g.val (P.neighbor r)) ≤
      exteriorLength P g.val p := by
  have lo := walk_bound g.val T.head T.left
  have hi := walk_bound g.val T.tail T.right
  change d (g.val (G.terminal p.src)) (g.val (P.neighbor l)) ≤ _ at lo
  change d (g.val (P.neighbor r)) (g.val (G.terminal p.dst)) ≤ _ at hi
  rw [g.property] at lo hi
  rw [d_symm (natural p.dst)]
  unfold exteriorLength
  rw [T.list_eq,List.map_append,List.map_append,List.sum_append,List.sum_append,
    outside_cost P g.val _ T.leftOutside,outside_cost P g.val _ T.rightOutside]
  have zero (i) : toll P g.val (P.edge i)=0 := if_pos ⟨i,rfl⟩
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,zero,add_zero]
  linarith only [lo,hi]

private theorem opposite (s a x : Terminal n m) (sa : dist s a≠2) (ne : s≠a) (xa : dist x a=2) : dist s x=1 := by
  cases s <;> cases a <;> cases x <;> simp_all [dist]

private theorem no_arm {G : Network n m} (p : Route G) {s x : Terminal n m} {e v}
    (arm : G.Joins e v (G.terminal x)) (root : p.src=s ∨ p.dst=s) (sx : dist s x=1)
    (two : dist p.src p.dst=2) (used : p.uses e=true) : False := by
  have sym (a b : Terminal n m) : dist a b=dist b a := by exact_mod_cast NeighborBounds.sym a b
  have self (u : Terminal n m) : dist u u=0 := by cases u <;> simp [dist]
  rcases end_of_used_arm p arm used with h|h <;> rcases root with k|k <;>
    rw [←k,h] at sx
  · rw [self] at sx; contradiction
  · rw [sym,two] at sx; contradiction
  · rw [two] at sx; contradiction
  · rw [self] at sx; contradiction

private theorem route_paid (p : Route B.G) (two : dist p.src p.dst=2)
    (x y a : Terminal n m) (xa : dist x a=2) (ya : dist y a=2)
    (tx : (ports E).neighbor 0=B.G.terminal x) (ty : (ports E).neighbor 1=B.G.terminal y)
    (g : Pinned B.G) (pinH : g.val ((ports E).neighbor 2)=natural a)
    (pinO : g.val ((ports E).neighbor 3)=natural a)
    (rooted : ∀ (l r : Fin 4), Through (P:=ports E)
      (s:=B.G.terminal p.src) (t:=B.G.terminal p.dst) p.steps l r → l=2 ∨ r=2 →
      ∃ s, s≠a ∧ (l=2 → p.src=s) ∧ (r=2 → p.dst=s)) :
    2*(dist p.src p.dst : ℝ) ≤ exteriorLength (ports E) g.val p + fee (mark (ports E) p) := by
  let P := ports E
  let pay (p : Route B.G) := fee (mark P p)
  let cost := exteriorLength P g.val
  let reward (p : Route B.G) := 2*(dist p.src p.dst : ℝ)
  have score : reward p=4 := by norm_num [reward,two]
  change reward p ≤ cost p + pay p
  rcases decompose P (covers_ports E B.one) p.steps p.walksTo p.simple (E.ordinary _).symm (E.ordinary _).symm with out|⟨l,r,lr,⟨T⟩⟩
  · have zero (i) : mark P p i=false := by
      cases h : p.uses (P.edge i)
      · exact h
      · exact (out _ (List.contains_iff_mem.mp h) ⟨i,rfl⟩).elim
    have h := walk_bound g.val p.steps p.walksTo
    rw [g.property,g.property] at h
    have free : pay p=0 := by simp [pay,fee,single,zero]
    change reward p ≤ exteriorLength P g.val p + pay p
    rw [free,add_zero,exteriorLength,outside_cost _ _ _ out]
    simpa only [reward,d,natural_distance,Nat.cast_mul,Nat.cast_ofNat] using h
  have uses := use_iff (E.arm.injective.comp slot_bijective.1) p T
  have fe : pay p = if l=2 ∨ r=2 then 0 else 4 := fee_turn _ _ _ lr uses
  have len : _ ≤ cost p := lengths P g p T
  rw [score,fe]
  by_cases sh : l=2 ∨ r=2
  · rw [if_pos sh,add_zero]
    obtain ⟨s,ne,ends⟩ := rooted l r T sh
    have unequal : 4 ≤ d (natural p.src) (natural a) + d (natural p.dst) (natural a) := by
      have tr := d_triangle (natural p.src) (natural a) (natural p.dst)
      rw [d_symm (natural a) (natural p.dst)] at tr
      simpa [d,natural_distance,two] using tr
    by_cases same : dist s a=2
    · have four : d (natural s) (natural a)=4 := by simp [d,natural_distance,same]
      rcases sh with hl|hr
      · rw [hl,pinH,show p.src=s from ends.1 hl,four] at len
        linarith only [len,d_nonneg (natural p.dst) (g.val (P.neighbor r))]
      · rw [hr,pinH,show p.dst=s from ends.2 hr,four] at len
        linarith only [len,d_nonneg (natural p.src) (g.val (P.neighbor l))]
    have hit : p.src=s ∨ p.dst=s := sh.imp ends.1 ends.2
    have noX (used : p.uses (P.edge 0)=true) := no_arm p (tx ▸ P.joins 0) hit (opposite s a x same ne xa) two used
    have noY (used : p.uses (P.edge 1)=true) := no_arm p (ty ▸ P.joins 1) hit (opposite s a y same ne ya) two used
    have notX : ¬(0=l ∨ 0=r) := fun h => noX ((uses 0).2 h)
    have notY : ¬(1=l ∨ 1=r) := fun h => noY ((uses 1).2 h)
    have pin (i : Fin 4) (hi : i=l ∨ i=r) : g.val (P.neighbor i)=natural a := by
      fin_cases i
      · exact (notX hi).elim
      · exact (notY hi).elim
      · exact pinH
      · exact pinO
    rw [pin l (Or.inl rfl),pin r (Or.inr rfl)] at len
    exact unequal.trans len
  · rw [if_neg sh]
    linarith only [len,d_nonneg (natural p.src) (g.val (P.neighbor l)),d_nonneg (natural p.dst) (g.val (P.neighbor r))]

private theorem fee_bill (F : Stock B.G) :
    bill F (fun p => fee (mark (ports E) p)) =
      load F ((ports E).edge 0)*2 + load F ((ports E).edge 1)*2 +
      load F ((ports E).edge 3)*2 - load F ((ports E).edge 2)*2 := by
  let P := ports E
  let pay (p : Route B.G) := fee (mark P p)
  have row (p : Route B.G) : pay p = (single (mark P p) 0*2 + single (mark P p) 1*2 + single (mark P p) 3*2) + single (mark P p) 2*(-2) := by unfold pay fee; ring
  change bill F (fun p => pay p) = _
  simp_rw [row]
  simp only [bill_add,bill_mul,measure_port]; ring

/-- In the physical split order the two true arms are 0,1, the shared
port is 2, and the other ordinary port is 3. The stock remains fixed. -/
theorem shared_pin_eq (F : Stock B.G) (valid : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F)
    (s x y a : Terminal n m) (xa : dist x a=2) (ya : dist y a=2)
    (tx : (ports E).neighbor 0=B.G.terminal x) (ty : (ports E).neighbor 1=B.G.terminal y)
    (half : load F ((ports E).edge 2)=1/2)
    (rooted : ∀ z∈F, 0<z.2 → ∀ (l r : Fin 4), Through (P:=ports E)
      (s:=B.G.terminal z.1.src) (t:=B.G.terminal z.1.dst) z.1.steps l r →
      (l=2 → z.1.src=s) ∧ (r=2 → z.1.dst=s))
    (g : Pinned B.G) (pinH : g.val ((ports E).neighbor 2)=natural a)
    (pinO : g.val ((ports E).neighbor 3)=natural a)
    (gap : outsideCharge E g + 6 ≤ 2*terminalCeiling B.G B.c) : s=a := by
  by_contra ne
  let P := ports E
  let pay (p : Route B.G) := fee (mark P p)
  let cost := exteriorLength P g.val
  let reward (p : Route B.G) := 2*(dist p.src p.dst : ℝ)
  have paid := bill_mono_on F valid.1 reward (fun p => cost p + pay p) (by
    intro z mem pos
    exact route_paid z.1 (sat.2 z mem pos) x y a xa ya tx ty g pinH pinO
      (fun l r T _ => ⟨s,ne,rooted z mem pos l r T⟩))
  have cap (i : Fin 4) : load F (P.edge i) ≤ 1 := by simpa [B.one] using valid.2 (P.edge i)
  have total := fee_bill (E:=E) F
  change bill F pay = _ at total
  have top : bill F reward = 2*terminalCeiling B.G B.c := (bill_reward F).trans (congrArg (2*·) ((ceiling_iff_saturated valid).mpr sat))
  have exterior : bill F cost ≤ outsideCharge E g := exterior_paid E g F valid
  change load F (P.edge 2)=1/2 at half
  rw [bill_add,top,total,half] at paid
  linarith only [paid,exterior,gap,cap 0,cap 1,cap 3]

/-- The canonical two-arm split and the shared half force both true
roots to lie on the source bank and to differ from the source root. -/
theorem shared_root_distances (E : FourFork B.G B.c w) (dual : PinnedDuality E.network)
    (F : Stock B.G) (valid : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F)
    (s x y : Terminal n m) (hx : E.neighbor (0,false)=B.G.terminal x)
    (hy : E.neighbor (0,true)=B.G.terminal y)
    (ordinary : ∀ q : Bool, CutParity.Ordinary B.G (E.neighbor (1,q)))
    (half : load F ((ports E).edge 2)=1/2)
    (rooted : ∀ z∈F, 0<z.2 → ∀ (l r : Fin 4), Through (P:=ports E)
      (s:=B.G.terminal z.1.src) (t:=B.G.terminal z.1.dst) z.1.steps l r →
      (l=2 → z.1.src=s) ∧ (r=2 → z.1.dst=s)) : dist s x=2 ∧ dist s y=2 := by
  obtain ⟨a,f,_,label,ax,ay,price⟩ := B.double_arm_pin E dual x y hx hy ordinary
  have sym (u z : Terminal n m) : dist u z=dist z u := by exact_mod_cast NeighborBounds.sym u z
  have root := shared_pin_eq F valid sat s x y a ((sym x a).trans ax) ((sym y a).trans ay)
    hx hy half rooted f (label false) (label true) (by rw [outside_eq]; linarith only [price])
  simpa only [root] using (show dist a x=2 ∧ dist a y=2 from ⟨ax,ay⟩)

end
end Karzanov.DoubleClique.Island.ExteriorPrice.DoubleReceiver
