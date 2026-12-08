import Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourMarginals
import Multiflow.Algorithm.FlowAssembly.DoubleCliqueTaggedPartners

/-! Price the physical turns in a mixed gate against the child joining
ports 0–1 and 2–3. Corrections for the two bypass turns have a constant
sum, independent of the minimizing child labeling. -/
namespace Multiflow.DoubleClique.Island.PriceFour.Mixed
noncomputable section
open scoped Classical
open CenterSplit SplitMetric Rooted
open private d_symm d_nonneg d_triangle d_le from Multiflow.Model.TerminalMetrics.DoubleCliqueSplitMetric
open private chain framed edge_on shape from Multiflow.Center.Configuration.DoubleCliqueArmedSplitRootedRoute
open private walk_bound outside_cost from Multiflow.Center.Configuration.DoubleCliqueCenterSplitInvoice
open private use_iff from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourLocked
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {v : Fin G.nV}

def bonus (L : Labels n m) (r : Site n m) (x : Mask) :=
  single x 1 * d (L 0) (L 1) + single x 3 * d (L 2) (L 3) +
    double x 0 3 * (2-d r (L 0)) + double x 2 1 * (2+d r (L 0))

private def pairMask (i j : Fin 4) : Mask := fun k => decide (k=i ∨ k=j)

private theorem local_pay (L : Labels n m) (s r a b : Site n m) (tClose : d s (L 2) = 2)
    (i j : Fin 4) (hi : i=0 ∨ i=2) (hj : j=1 ∨ j=3)
    (four : i=0 → a=r ∧ b=s) (two : i=2 → d b r = 2) :
    d a b ≤ d a (L i) + d b (L j) + bonus L r (pairMask i j) := by
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
  · have h := d_triangle a (L 0) b
    have j := d_triangle (L 0) (L 1) b
    rw [d_symm (L 1) b] at j
    simpa [bonus,single,double,pairMask] using (by linarith only [h,j] :
      d a b ≤ d a (L 0) + d b (L 1) + d (L 0) (L 1))
  · obtain ⟨rfl,rfl⟩ := four rfl
    have h := d_triangle b (L 3) (L 2)
    rw [d_symm (L 3) (L 2),tClose] at h
    simp [bonus,single,double,pairMask]
    linarith only [h,d_le a b]
  · have h := d_triangle b (L 1) r
    have j := d_triangle (L 1) (L 0) r
    rw [two rfl] at h
    rw [d_symm (L 1) (L 0),d_symm (L 0) r] at j
    simp [bonus,single,double,pairMask]
    linarith only [h,j,d_le a b,d_nonneg a (L 2)]
  · have h := d_triangle a (L 2) b
    have j := d_triangle (L 2) (L 3) b
    rw [d_symm (L 3) b] at j
    simpa [bonus,single,double,pairMask] using (by linarith only [h,j] :
      d a b ≤ d a (L 2) + d b (L 3) + d (L 2) (L 3))

private theorem ends_at_four (P : Ports G) (f : Pinned G) (p : Route G)
    {i j : Fin 4} (T : Through (P := P) (s := G.terminal p.src) (t := G.terminal p.dst) p.steps i j)
    (geo : pathLength (lengthOf f.val) p = (dist p.src p.dst : ℝ))
    (s r : Site n m) (center : f.val P.center=s) (far : f.val (P.neighbor 0)=r) (four : d s r=4) :
    (i=0 → natural p.src=r ∧ natural p.dst=s) ∧ (j=0 → natural p.dst=r ∧ natural p.src=s) := by
  have total := framed f p geo
  have stages : pathSum (edgeMetric f) p.steps = pathSum (edgeMetric f) T.head +
      edgeMetric f (P.edge i) + edgeMetric f (P.edge j) + pathSum (edgeMetric f) T.tail := by
    unfold pathSum
    rw [T.list_eq]
    simp [List.map_append,add_assoc]
  rw [stages,edge_on,edge_on] at total
  have head := chain f T.head T.left
  have tail := chain f T.tail T.right
  rw [f.property] at head tail
  have left := d_triangle (natural p.src) (f.val (P.neighbor i)) (f.val P.center)
  have right := d_triangle (f.val P.center) (f.val (P.neighbor j)) (natural p.dst)
  rw [d_symm (f.val (P.neighbor i)) (f.val P.center)] at left
  have top := d_le (natural p.src) (natural p.dst)
  simp only [d,natural_distance,Nat.cast_mul,Nat.cast_ofNat] at top
  have zero {x y : Site n m} (h : d x y ≤ 0) : x=y :=
    (siteDist_eq_zero x y).mp (Nat.le_zero.mp (by unfold d at h; exact_mod_cast h))
  rw [center] at total left right
  constructor
  · rintro rfl
    rw [far,four] at total
    rw [far] at head
    exact ⟨zero (by linarith only [total,head,tail,top,d_nonneg s (f.val (P.neighbor j)),d_nonneg (f.val (P.neighbor j)) (natural p.dst)]),
      (zero (by linarith only [total,head,tail,top,right,d_nonneg (natural p.src) r])).symm⟩
  · rintro rfl
    rw [far,four] at total
    rw [far] at tail
    exact ⟨(zero (by linarith only [total,head,tail,top,d_nonneg s (f.val (P.neighbor i)),d_nonneg (natural p.src) (f.val (P.neighbor i))])).symm,
      zero (by linarith only [total,head,tail,top,left,d_nonneg r (natural p.dst)])⟩

private theorem same_part_far (r s t a b : Terminal n m) (rs : dist s r=2) (st : dist s t=1)
    (ab : dist a b=2) (hit : t=a ∨ t=b) : d (natural a) (natural r)=2 ∧ d (natural b) (natural r)=2 := by
  have opp {u w : Terminal n m} (h : dist u w=1) : terminalBlue u ≠ terminalBlue w := by
    cases u <;> cases w <;> simp_all [dist,terminalBlue] <;> split at h <;> contradiction
  have same {u w : Terminal n m} (h : dist u w=2) : terminalBlue u = terminalBlue w := by
    cases u <;> cases w <;> simp_all [dist,terminalBlue]
  have convert {u w : Terminal n m} (h : terminalBlue u ≠ terminalBlue w) : d (natural u) (natural w)=2 := by
    cases u <;> cases w <;> simp_all [d,natural_distance,dist,terminalBlue]
  have sr := same rs
  have diff := opp st
  have pair := same ab
  rcases hit with rfl|rfl <;> constructor <;> apply convert <;> intro eq <;> apply diff <;> solve_by_elim [Eq.trans, Eq.symm]

theorem turn_bill_of_roots (D : FourFork G c v) (one : ∀ e,c e=1) (g : Pinned G)
    (s r t : Terminal n m)
    (arm : (ports D).neighbor 2 = G.terminal t) (rs : dist s r=2) (st : dist s t=1)
    (p : Route G)
    (strong : dist p.src p.dst=2) (legal : crossed (mark (ports D) p))
    (ends : ∀ i j : Fin 4, Through (P:=ports D) (s:=G.terminal p.src) (t:=G.terminal p.dst) p.steps i j →
      (i=0 → natural p.src=natural r ∧ natural p.dst=natural s) ∧ (j=0 → natural p.dst=natural r ∧ natural p.src=natural s)) :
    2*(dist p.src p.dst : ℝ) ≤ exteriorLength (ports D) g.val p + bonus (atPorts D g) (natural r) (mark (ports D) p) := by
  let P := ports D
  let L := atPorts D g
  have inj : Function.Injective P.edge := D.arm.injective.comp slot_bijective.1
  have reward : d (natural p.src) (natural p.dst) = 2*(dist p.src p.dst : ℝ) := by
    simp only [d,natural_distance,Nat.cast_mul,Nat.cast_ofNat]
  rw [← reward]
  rcases decompose P (covers_ports D one) p.steps p.walksTo p.simple (D.ordinary _).symm (D.ordinary _).symm with out|⟨i,j,ne,⟨T⟩⟩
  · have none (k : Fin 4) : mark P p k = false := by
      cases h : p.uses (P.edge k)
      · exact h
      · exact (out _ (List.contains_iff_mem.mp h) ⟨k,rfl⟩).elim
    have h := walk_bound g.val p.steps p.walksTo
    rw [g.property,g.property] at h
    change _ ≤ exteriorLength P g.val p + bonus L (natural r) (mark P p)
    unfold exteriorLength
    rw [outside_cost _ _ _ out]
    simpa only [bonus,single,double,none,Bool.false_eq_true,if_false,Bool.false_and,zero_mul,add_zero] using h
  · have bits : mark P p = pairMask i j := by
      funext k
      apply Bool.eq_iff_iff.mpr
      simpa only [mark,pairMask,decide_eq_true_eq] using use_iff inj p T k
    have classif : ∀ i j : Fin 4, i ≠ j → crossed (pairMask i j) →
        ((i=0 ∨ i=2) ∧ (j=1 ∨ j=3)) ∨ ((j=0 ∨ j=2) ∧ (i=1 ∨ i=3)) := by
      unfold crossed pairMask
      decide +kernel
    change crossed (mark P p) at legal
    rw [bits] at legal
    have close : d (natural s) (L 2)=2 := by
      change d (natural s) (g.val ((ports D).neighbor 2)) = 2
      rw [arm,g.property]
      norm_num [d,natural_distance,st]
    obtain ⟨fi,fj⟩ := ends i j T
    have two (h : 2=i ∨ 2=j) := same_part_far r s t p.src p.dst rs st strong
      (end_of_used_arm p (arm ▸ P.joins 2) ((use_iff inj p T 2).mpr h))
    have exterior : d (natural p.src) (L i) + d (natural p.dst) (L j) ≤ exteriorLength P g.val p := by
      have h := walk_bound g.val T.head T.left
      have k := walk_bound g.val T.tail T.right
      rw [g.property] at h k
      rw [d_symm] at k
      change d (natural p.src) (L i) ≤ _ at h
      change d (natural p.dst) (L j) ≤ _ at k
      unfold exteriorLength
      rw [T.list_eq,List.map_append,List.map_append,List.sum_append,List.sum_append,
        outside_cost P g.val _ T.leftOutside,outside_cost P g.val _ T.rightOutside]
      have zi : toll P g.val (P.edge i) = 0 := if_pos ⟨i,rfl⟩
      have zj : toll P g.val (P.edge j) = 0 := if_pos ⟨j,rfl⟩
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,zi,zj,add_zero]
      linarith only [h,k]
    change _ ≤ exteriorLength P g.val p + bonus L (natural r) (mark P p)
    rw [bits]
    rcases classif i j ne legal with ⟨hi,hj⟩|⟨hj,hi⟩
    · exact (local_pay L _ _ _ _ close i j hi hj fi (fun h => (two (.inl h.symm)).2)).trans
        (add_le_add_right exterior _)
    · have b := local_pay L _ _ _ _ close j i hj hi fj (fun h => (two (.inr h.symm)).1)
      have masks : pairMask j i = pairMask i j := by funext k; simp only [pairMask,or_comm]
      rw [masks,d_symm (natural p.dst) (natural p.src)] at b
      linarith only [b,exterior]


theorem turn_bill (D : FourFork G c v) (one : ∀ e,c e=1) (f g : Pinned G)
    (s r t : Terminal n m) (center : f.val v=natural s) (far : f.val ((ports D).neighbor 0)=natural r)
    (arm : (ports D).neighbor 2 = G.terminal t) (rs : dist s r=2) (st : dist s t=1)
    (p : Route G) (geo : pathLength (lengthOf f.val) p = dist p.src p.dst)
    (strong : dist p.src p.dst=2) (legal : crossed (mark (ports D) p)) :
    2*(dist p.src p.dst : ℝ) ≤ exteriorLength (ports D) g.val p + bonus (atPorts D g) (natural r) (mark (ports D) p) := by
  have four : d (natural s) (natural r)=4 := by norm_num [d,natural_distance,rs]
  exact turn_bill_of_roots D one g s r t arm rs st p strong legal
    (fun i j T => ends_at_four (ports D) f p T geo (natural s) (natural r) center far four)

end
end Multiflow.DoubleClique.Island.PriceFour.Mixed
