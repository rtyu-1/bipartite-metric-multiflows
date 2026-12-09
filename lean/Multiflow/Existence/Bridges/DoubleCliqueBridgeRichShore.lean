import Multiflow.Existence.Bridges.DoubleCliqueBridgeTagOptimum
import Multiflow.Existence.Bridges.DoubleCliqueBridgeRootInterval
import Multiflow.Existence.Bridges.DoubleCliqueBridgeShoreRounding

/-! Two tight gates of one color suffice to pool a rich shore on a
normalized unique-center input. This also handles three or more tight
roots. The small solver operates on the original physical edge IDs. -/
namespace Multiflow.DoubleClique.Island.BridgeRouting
noncomputable section
open LeafMetric
open scoped Classical
open private length_le_two from Multiflow.Algorithm.PathRecovery.DoubleCliqueCornerPackets
open private along from Multiflow.Center.Matchings.DoubleCliqueCenterLeafShore
open private append_walk from Multiflow.Algorithm.FlowAssembly.DoubleCliqueTagCut
open private transfer from Multiflow.Existence.Bridges.DoubleCliqueBridgeRootInterval
open private pasted from Multiflow.Existence.Bridges.DoubleCliqueBridgeShoreSewing
open private first_edge last_edge from Multiflow.Center.Matchings.DoubleCliqueCenterLeafUnused
variable {n m : ℕ} {G : Network n m}
private theorem unique_lengths (c : Fin G.nE → ℕ) (nd : NoSleeves.NoDirect c) (even : InnerEuler G c)
    (single : minimizers G c = {SaturatedCenter.pin G}) (one : ∀ j, c j=1)
    (dual : PinnedDuality G) (l : Fin G.nE → ℝ) (adm : Admissible G l)
    (tight : dualCost G c l = terminalCeiling G c) :
    l = lengthOf (SaturatedCenter.pin G).val := by
  classical
  let p := SaturatedCenter.pin G
  have top : pinnedCost c p = terminalCeiling G c :=
    NoSleeves.center_cost c nd p (fun _ => SaturatedCenter.pin_ordinary)
  have lower (e : Fin G.nE) : lengthOf p.val e ≤ l e := by
    let C (j : Fin G.nE) : ℝ := (c j : ℝ) + if j=e then 1/2 else 0
    have pos (j) : 0 ≤ C j := by
      by_cases h : j=e <;> simp [C,h,one] <;> norm_num
    have add (k : Fin G.nE → ℝ) :
        ∑ j, k j * C j = dualCost G c k + k e / 2 := by
      simp [C,dualCost,mul_add,Finset.sum_add_distrib,mul_ite] <;> ring
    obtain ⟨F,g,nn,cap,eq⟩ := dual C pos
    rw [add] at eq
    have hi := realWeakDuality l adm F nn C cap
    rw [add,tight] at hi
    change value F = pinnedCost c g + lengthOf g.val e / 2 at eq
    by_cases same : g=p
    · rw [same,top] at eq
      linarith
    · have gap := center_price_gap_of_unique c even single g same
      change pinnedCost c p + 1 ≤ _ at gap
      rw [top] at gap
      have gn := (pinned_admissible g.val g.property).1 e
      have pn := length_le_two (H := G) p.val e
      linarith
  have costs : (∑ e, lengthOf p.val e) = ∑ e, l e := by
    change dualCost G c (lengthOf p.val) = _ at top
    simpa only [dualCost,one,Nat.cast_one,mul_one] using top.trans tight.symm
  have all := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (fun e _ => lower e)).mp costs
  exact funext (fun e => (all e (Finset.mem_univ e)).symm)


private theorem intervals_from_pins (c : Fin G.nE → ℕ) (nd : NoSleeves.NoDirect c) (even : InnerEuler G c)
    (single : minimizers G c = {SaturatedCenter.pin G}) (one : ∀ j,c j=1)
    (dual : PinnedDuality G) (e : Fin G.nE) (v w : Fin G.nV) (join : G.Joins e v w)
    (s t : Terminal n m) (apart : dist s t=2) (f g : Pinned G)
    (fc : f.val v=.center) (gc : g.val v=.center) (fs : f.val w=natural s) (gt : g.val w=natural t)
    (ftight : pinnedCost (fun j => if j=e then 0 else c j) f = terminalCeiling G c)
    (gtight : pinnedCost (fun j => if j=e then 0 else c j) g = terminalCeiling G c) :
    ∀ (x : Fin G.nV) (xs : PhysicalSteps G), G.WalksTo w xs x →
      (∀ j ∈ xs.map Prod.fst, j ≠ e ∧ IsOrdinaryEdge G j) → CutParity.Ordinary G x →
      ∀ (j : Fin G.nE) (r : Terminal n m), j ≠ e → G.Joins j x (G.terminal r) →
        dist s r + dist t r = 2 := by
  classical
  have price := pair_cost c e f g
  rw [skip_cost,skip_cost,ftight,gtight] at price
  have unique := unique_lengths c nd even single one dual _ (two_pins_admissible join apart f g fc gc fs gt) (by linarith)
  have flat (j) (ne : j ≠ e) (oj : IsOrdinaryEdge G j) :
      f.val (G.edge j).1 = f.val (G.edge j).2 ∧ g.val (G.edge j).1 = g.val (G.edge j).2 := by
    have H := congrFun unique j
    change (skip e f j + skip e g j)/2 = _ at H
    simp only [skip,if_neg ne] at H
    have zero : lengthOf (SaturatedCenter.pin G).val j = 0 := by
      simp [lengthOf,SaturatedCenter.pin_ordinary oj.1,SaturatedCenter.pin_ordinary oj.2,siteDist]
    rw [zero] at H
    have label (p : Pinned G) (len : lengthOf p.val j=0) : p.val (G.edge j).1 = p.val (G.edge j).2 := by
      apply (siteDist_eq_zero _ _).mp
      unfold lengthOf at len
      exact_mod_cast (show (siteDist (p.val (G.edge j).1) (p.val (G.edge j).2) : ℝ)=0 by linarith)
    have pn := (pinned_admissible f.val f.property).1 j
    have qn := (pinned_admissible g.val g.property).1 j
    exact ⟨label f (by linarith),label g (by linarith)⟩
  intro x xs walk clean xo j r ne arm
  have fx := along (f := f.val) xs walk (fun k hk => (flat k (clean k hk).1 (clean k hk).2).1)
  have gx := along (f := g.val) xs walk (fun k hk => (flat k (clean k hk).1 (clean k hk).2).2)
  have H := congrFun unique j
  change (skip e f j + skip e g j)/2 = _ at H
  simp only [skip,if_neg ne,arm_price arm,← fx,← gx,fs,gt,f.property,g.property,
    SaturatedCenter.pin_ordinary xo,(SaturatedCenter.pin G).property,natural_distance] at H
  have cr : siteDist .center (natural r)=2 := by cases r <;> rfl
  rw [cr] at H
  push_cast at H
  exact_mod_cast (show (dist s r : ℝ) + dist t r=2 by linarith)


private theorem shore_walk (c : Fin G.nE → ℕ) (conn : NoSleeves.Connected c) (e : Fin G.nE) (v w : Fin G.nV)
    (join : G.Joins e v w) (ow : CutParity.Ordinary G w) (side : Fin G.nV → Bool)
    (sep : side v ≠ side w) (closed : ∀ j, j ≠ e → IsOrdinaryEdge G j →
      side (G.edge j).1=side (G.edge j).2)
    (x : Fin G.nV) (ox : CutParity.Ordinary G x) (sx : side x=side w) :
    ∃ xs : PhysicalSteps G, G.WalksTo w xs x ∧ ∀ j ∈ xs.map Prod.fst, j ≠ e ∧ IsOrdinaryEdge G j := by
  let P (z : Fin G.nV) := side z=side w → ∃ xs : PhysicalSteps G, G.WalksTo w xs z ∧
      ∀ j ∈ xs.map Prod.fst, j ≠ e ∧ IsOrdinaryEdge G j
  have init : P w := fun _ => ⟨[],rfl,by simp⟩
  obtain ⟨xs,walk,live⟩ := conn w x ow ox
  apply (transfer P xs walk init ?_) sx
  intro j hj a b edge was now
  by_cases hit : j=e
  · subst j
    have orient : (a=v ∧ b=w) ∨ (a=w ∧ b=v) := by
      rcases join with h|h <;> rcases edge with k|k <;> rw [h] at k <;>
        obtain ⟨k₁,k₂⟩ := Prod.mk.inj k <;> aesop
    rcases orient with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact init rfl
    · exact (sep now).elim
  · have oj : IsOrdinaryEdge G j := (live j hj).2
    have same := closed j hit oj
    have ab : side a=side b := by
      rcases edge with h|h
      · simpa only [h] using same
      · simpa only [h] using same.symm
    obtain ⟨old,go,clean⟩ := was (ab.trans now)
    refine ⟨old++[(j,b)],append_walk old _ go (show G.WalksTo a [(j,b)] b from ⟨edge,rfl⟩),?_⟩
    intro k hk
    simp only [List.map_append,List.map_cons,List.map_nil,List.mem_append,List.mem_cons,List.not_mem_nil,
      or_false] at hk
    rcases hk with prev|rfl
    · exact clean k prev
    · exact ⟨hit,oj⟩



theorem rich_arm_interval (stock : Fin G.nE → ℕ) (nd : NoSleeves.NoDirect stock) (even : InnerEuler G stock)
    (single : minimizers G stock = {SaturatedCenter.pin G}) (one : ∀ j,stock j=1) (conn : NoSleeves.Connected stock)
    (dual : PinnedDuality G)
    (e : Fin G.nE) (v w : Fin G.nV) (join : G.Joins e v w) (ov : CutParity.Ordinary G v)
    (ow : CutParity.Ordinary G w) (side : Fin G.nV → Bool) (sep : side v ≠ side w)
    (closed : ∀ j, j ≠ e → IsOrdinaryEdge G j → side (G.edge j).1=side (G.edge j).2)
    (s t : Terminal n m) (apart : dist s t=2) (f g : Pinned G)
    (fs : f.val w=natural s) (gt : g.val w=natural t)
    (fm : f ∈ minimizers G (shoreCapacity G stock e side (side w)))
    (gm : g ∈ minimizers G (shoreCapacity G stock e side (side w))) :
    ∀ (j : Fin G.nE) (x : Fin G.nV) (r : Terminal n m), G.Joins j x (G.terminal r) →
      0 < shoreCapacity G stock e side (side w) j → dist s r + dist t r = 2 := by
  classical
  let c := shoreCapacity G stock e side (side w)
  let p := SaturatedCenter.pin G
  have dims : IsOrdinaryEdge G e ∧ side (G.edge e).1 ≠ side (G.edge e).2 := by
    rcases join with h|h <;> simp only [IsOrdinaryEdge,h,Prod.fst,Prod.snd]
    · exact ⟨⟨ov,ow⟩,sep⟩
    · exact ⟨⟨ow,ov⟩,sep.symm⟩
  have own := BridgeRepair.shore_center stock nd even single e (one e) dims.1 side dims.2 closed (side w)
  have minCost (h : Pinned G) (mem : h ∈ minimizers G c) : pinnedCost c h = pinnedCost c p :=
    ((mem_minimizers c _).mp mem _).antisymm ((mem_minimizers c _).mp own _)
  have top := NoSleeves.center_cost stock nd p (fun _ => SaturatedCenter.pin_ordinary)
  have zero : lengthOf p.val e = 0 := by
    rw [LeafMetric.arm_price join p,SaturatedCenter.pin_ordinary ov,SaturatedCenter.pin_ordinary ow]
    norm_num [siteDist]
  have cent := pinnedCost_restore_unit stock e (one e) p
  rw [zero,add_zero,top] at cent
  let d := fun j => if j=e then 0 else stock j
  have mix (h : Pinned G) (hm : h ∈ minimizers G c) :
      ∃ k : Pinned G, k.val v=.center ∧ k.val w=h.val w ∧ pinnedCost d k=terminalCeiling G stock := by
    let banks := shoreCapacity G stock e side
    have add (a b : Pinned G) : pinnedCost (banks false) a + pinnedCost (banks true) b =
        pinnedCost d (pasted side a b) := by
      unfold pinnedCost dualCost
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun j _ => (shore_edge_account stock nd e side closed a b j).2)
    have self : pasted side p p = p := by apply Subtype.ext; funext j; simp [pasted]
    have eq := add p p
    rw [self, cent] at eq
    have lower := minCost h hm
    cases hv : side v <;> cases hw : side w
    · exact (sep (hv.trans hw.symm)).elim
    · refine ⟨pasted side p h,by simp [pasted,hv,p,SaturatedCenter.pin_ordinary ov],by simp [pasted,hw],?_⟩
      rw [← add]
      change pinnedCost (banks (side w)) h = pinnedCost (banks (side w)) p at lower
      rw [hw] at lower
      linarith
    · refine ⟨pasted side h p,by simp [pasted,hv,p,SaturatedCenter.pin_ordinary ov],by simp [pasted,hw],?_⟩
      rw [← add]
      change pinnedCost (banks (side w)) h = pinnedCost (banks (side w)) p at lower
      rw [hw] at lower
      linarith
    · exact (sep (hv.trans hw.symm)).elim
  obtain ⟨a,ac,aw,ap⟩ := mix f fm
  obtain ⟨b,bc,bw,bp⟩ := mix g gm
  have on := intervals_from_pins stock nd even single one dual e v w join s t apart a b ac bc
    (aw.trans fs) (bw.trans gt) ap bp
  intro j x r jr live
  change 0 < c j at live
  have ox : CutParity.Ordinary G x := by
    intro z h
    have zero := nd j z r (h ▸ jr)
    rw [one] at zero
    contradiction
  unfold c shoreCapacity at live
  split at live
  next yes =>
    obtain ⟨notEdge,q,oq,bank,incident⟩ := yes
    have qx : q=x := by
      rcases jr with h|h <;> rcases incident with hit|hit <;> simp only [h,Prod.fst,Prod.snd] at hit
      all_goals first | exact hit.symm | exact (oq r hit.symm).elim
    obtain ⟨xs,walk,ok⟩ := shore_walk stock conn e v w join ow side sep closed x ox (qx ▸ bank)
    exact on x xs walk ok ox j r notEdge jr
  next => omega


theorem rich_intervals (stock : Fin G.nE → ℕ) (nd : NoSleeves.NoDirect stock) (even : InnerEuler G stock)
    (single : minimizers G stock = {SaturatedCenter.pin G}) (one : ∀ j,stock j=1) (conn : NoSleeves.Connected stock)
    (dual : PinnedDuality G)
    (e : Fin G.nE) (v w : Fin G.nV) (join : G.Joins e v w) (ov : CutParity.Ordinary G v)
    (ow : CutParity.Ordinary G w) (side : Fin G.nV → Bool) (sep : side v ≠ side w)
    (closed : ∀ j, j ≠ e → IsOrdinaryEdge G j → side (G.edge j).1=side (G.edge j).2)
    (s t : Terminal n m) (apart : dist s t=2) (f g : Pinned G)
    (fs : f.val w=natural s) (gt : g.val w=natural t)
    (fm : f ∈ minimizers G (shoreCapacity G stock e side (side w)))
    (gm : g ∈ minimizers G (shoreCapacity G stock e side (side w))) :
    ∀ (F : Stock G), Feasible G (shoreCapacity G stock e side (side w)) F → ∀ z ∈ F, 0 < z.2 →
      (dist s z.1.src + dist t z.1.src = 2) ∧ (dist s z.1.dst + dist t z.1.dst = 2) := by
  intro F valid a ha pos
  have root (j x r) (jr : G.Joins j x (G.terminal r)) (used : a.1.uses j = true) : dist s r + dist t r=2 :=
    rich_arm_interval stock nd even single one conn dual e v w join ov ow side sep closed
      s t apart f g fs gt fm gm j x r jr (positive_used_capacity valid ha pos used)
  have different := G.terminal_injective.ne a.1.distinct
  obtain ⟨j,x,mem,arm⟩ := first_edge a.1.steps a.1.walksTo different
  obtain ⟨k,y,mem',arm'⟩ := last_edge a.1.steps a.1.walksTo different
  exact ⟨root j x a.1.src arm (List.contains_iff_mem.mpr mem),root k y a.1.dst arm' (List.contains_iff_mem.mpr mem')⟩


theorem rich_shore (stock : Fin G.nE → ℕ) (nd : NoSleeves.NoDirect stock) (even : InnerEuler G stock)
    (single : minimizers G stock = {SaturatedCenter.pin G}) (one : ∀ j,stock j=1) (conn : NoSleeves.Connected stock)
    (red : EulerBound 2 m 1) (blue : EulerBound 2 n 1) (dual : PinnedDuality G)
    (e : Fin G.nE) (v w : Fin G.nV) (join : G.Joins e v w) (ov : CutParity.Ordinary G v)
    (ow : CutParity.Ordinary G w) (side : Fin G.nV → Bool) (sep : side v ≠ side w)
    (closed : ∀ j, j ≠ e → IsOrdinaryEdge G j → side (G.edge j).1=side (G.edge j).2)
    (s t : Terminal n m) (apart : dist s t=2) (f g : Pinned G)
    (fs : f.val w=natural s) (gt : g.val w=natural t)
    (fm : f ∈ minimizers G (shoreCapacity G stock e side (side w)))
    (gm : g ∈ minimizers G (shoreCapacity G stock e side (side w))) :
    GridOpt G (shoreCapacity G stock e side (side w)) 2 :=
  half_of_interval_endpoints red blue dual _ s t apart
    (rich_intervals stock nd even single one conn dual e v w join ov ow side sep closed
      s t apart f g fs gt fm gm)


end
end Multiflow.DoubleClique.Island.BridgeRouting
