import Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourTightBill

/-! Read the actual true endpoints, in order, on both sides of an
oriented physical turn. The prefix and suffix of each positive route
realize their exact metric lengths under the minimizing child pin. -/
namespace Multiflow.DoubleClique.Island.PriceFour.Mixed
noncomputable section
open scoped Classical
open CenterSplit SplitMetric Rooted
open private pairMask local_pay ends_at_four same_part_far from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourTurnBill
open private chain framed edge_on from Multiflow.Center.Configuration.DoubleCliqueArmedSplitRootedRoute
open private use_iff from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourLocked
open private d_triangle d_symm d_nonneg from Multiflow.Model.TerminalMetrics.DoubleCliqueSplitMetric
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {v : Fin G.nV}

private theorem route_sum {P : Ports G} (p : Route G) {i j : Fin 4}
    (T : Through (P:=P) (s:=G.terminal p.src) (t:=G.terminal p.dst) p.steps i j)
    (l : Fin G.nE → ℝ) :
    pathSum l p.steps = pathSum l T.head + l (P.edge i) + l (P.edge j) + pathSum l T.tail := by
  unfold pathSum
  rw [T.list_eq]
  simp [List.map_append,add_assoc]

private theorem off_legs (P : Ports G) (f : Pinned G) (xs : PhysicalSteps G) (out : Outside P xs) :
    pathSum (toll P f.val) xs = pathSum (edgeMetric f) xs := by
  unfold pathSum
  congr 1
  apply List.map_congr_left
  intro e mem
  exact if_neg (out _ mem)

private theorem on_true_side (D : FourFork G c v) (p : Route G) (t : Terminal n m)
    (arm : (ports D).neighbor 2=G.terminal t)
    (h : pathLength (lengthOf (SaturatedCenter.pin G).val) p = (dist p.src p.dst : ℝ))
    (strong : dist p.src p.dst=2) {i j : Fin 4}
    (T : Through (P:=ports D) (s:=G.terminal p.src) (t:=G.terminal p.dst) p.steps i j) :
    (i=2 → p.src=t) ∧ (j=2 → p.dst=t) := by
  let P := ports D
  let g := SaturatedCenter.pin G
  have center : g.val P.center=.center := SaturatedCenter.pin_ordinary D.ordinary
  have trueLabel : g.val (P.neighbor 2) = natural t := arm ▸ g.property t
  have total := framed g p h
  rw [route_sum p T,edge_on,edge_on,center,strong] at total
  norm_num at total
  have head := chain g T.head T.left
  have tail := chain g T.tail T.right
  rw [g.property] at head tail
  have left := d_triangle (natural p.src) (g.val (P.neighbor i)) .center
  have right := d_triangle .center (g.val (P.neighbor j)) (natural p.dst)
  rw [d_symm _ .center] at left
  have cN (u : Terminal n m) : d .center (natural u)=2 := by cases u <;> norm_num [d,natural,siteDist]
  rw [d_symm _ .center,cN] at left
  rw [cN] at right
  have zero {a b : Site n m} (w : d a b ≤ 0) : a=b :=
    (siteDist_eq_zero a b).mp (Nat.le_zero.mp (by unfold d at w; exact_mod_cast w))
  constructor
  · rintro rfl
    rw [trueLabel,cN] at total
    rw [trueLabel] at head
    exact roots_equal (zero (by linarith only [total,head,tail,right]))
  · rintro rfl
    rw [trueLabel,cN] at total
    rw [trueLabel] at tail
    exact roots_equal (zero (by linarith only [total,head,tail,left])).symm

/-- The two inequalities on exterior pieces in a tight signed bill
are exact separately. The local metric inequality is exact as well. -/
theorem tight_slices_of_roots (D : FourFork G c v) (g : Pinned G) (s r t : Terminal n m)
    (arm : (ports D).neighbor 2=G.terminal t) (rs : dist s r=2) (st : dist s t=1)
    (p : Route G)
    (strong : dist p.src p.dst=2) (legal : crossed (mark (ports D) p))
    (eq : 2*(dist p.src p.dst : ℝ) = exteriorLength (ports D) g.val p +
      bonus (atPorts D g) (natural r) (mark (ports D) p))
    {i j : Fin 4} (T : Through (P:=ports D) (s:=G.terminal p.src) (t:=G.terminal p.dst) p.steps i j) (ne : i≠j)
    (ends : (i=0 → natural p.src=natural r ∧ natural p.dst=natural s) ∧
      (j=0 → natural p.dst=natural r ∧ natural p.src=natural s)) :
    pathSum (edgeMetric g) T.head = d (natural p.src) (g.val ((ports D).neighbor i)) ∧
    pathSum (edgeMetric g) T.tail = d (natural p.dst) (g.val ((ports D).neighbor j)) ∧
    d (natural p.src) (g.val ((ports D).neighbor i)) + d (natural p.dst) (g.val ((ports D).neighbor j)) +
      bonus (atPorts D g) (natural r) (mark (ports D) p) = 4 := by
  let P := ports D
  let L := atPorts D g
  have inj : Function.Injective P.edge := D.arm.injective.comp slot_bijective.1
  have bits : mark P p=pairMask i j := by
    funext k
    apply Bool.eq_iff_iff.mpr
    simpa only [mark,pairMask,decide_eq_true_eq] using use_iff inj p T k
  have choices : ∀ i j : Fin 4, i≠j → crossed (pairMask i j) →
    ((i=0 ∨ i=2) ∧ (j=1 ∨ j=3)) ∨ ((j=0 ∨ j=2) ∧ (i=1 ∨ i=3)) := by
    unfold pairMask crossed
    decide +kernel
  change crossed (mark P p) at legal
  rw [bits] at legal
  have close : d (natural s) (L 2)=2 := by
    change d (natural s) (g.val ((ports D).neighbor 2))=2
    rw [arm,g.property]
    norm_num [d,natural_distance,st]
  obtain ⟨fi,fj⟩ := ends
  have two (h : 2=i ∨ 2=j) := same_part_far r s t p.src p.dst rs st strong
    (end_of_used_arm p (arm ▸ P.joins 2) ((use_iff inj p T 2).mpr h))
  have rew : d (natural p.src) (natural p.dst)=4 := by norm_num [d,natural_distance,strong]
  have paid : 4 ≤ d (natural p.src) (L i) + d (natural p.dst) (L j) + bonus L (natural r) (mark P p) := by
    rw [←rew,bits]
    rcases choices i j ne legal with ⟨hi,hj⟩|⟨hj,hi⟩
    · exact local_pay L _ _ _ _ close i j hi hj fi (fun h => (two (.inl h.symm)).2)
    · have cross := local_pay L _ _ _ _ close j i hj hi fj (fun h => (two (.inr h.symm)).1)
      have flip : pairMask j i = pairMask i j := by funext k; simp only [pairMask,or_comm]
      rw [flip,d_symm (natural p.dst) (natural p.src)] at cross
      linarith only [cross]
  have a := chain g T.head T.left
  have b := chain g T.tail T.right
  rw [g.property] at a b
  rw [d_symm] at b
  change d (natural p.src) (L i) ≤ _ at a
  change d (natural p.dst) (L j) ≤ _ at b
  change 2*(dist p.src p.dst : ℝ) = pathSum (toll P g.val) p.steps + bonus L (natural r) (mark P p) at eq
  rw [route_sum p T,off_legs P g T.head T.leftOutside,off_legs P g T.tail T.rightOutside] at eq
  have zi : toll P g.val (P.edge i)=0 := if_pos ⟨i,rfl⟩
  have zj : toll P g.val (P.edge j)=0 := if_pos ⟨j,rfl⟩
  rw [zi,zj,strong] at eq
  norm_num at eq
  change _ = d (natural p.src) (L i) ∧ _ = d (natural p.dst) (L j) ∧
    d (natural p.src) (L i)+d (natural p.dst) (L j)+bonus L (natural r) (mark P p)=4
  exact ⟨by linarith only [a,b,eq,paid],by linarith only [a,b,eq,paid],by linarith only [a,b,eq,paid]⟩

theorem tight_slices (D : FourFork G c v) (f g : Pinned G) (s r t : Terminal n m)
    (center : f.val v=natural s) (far : f.val ((ports D).neighbor 0)=natural r)
    (arm : (ports D).neighbor 2=G.terminal t) (rs : dist s r=2) (st : dist s t=1)
    (p : Route G) (geo : pathLength (lengthOf f.val) p=dist p.src p.dst)
    (strong : dist p.src p.dst=2) (legal : crossed (mark (ports D) p))
    (eq : 2*(dist p.src p.dst : ℝ) = exteriorLength (ports D) g.val p +
      bonus (atPorts D g) (natural r) (mark (ports D) p))
    {i j : Fin 4} (T : Through (P:=ports D) (s:=G.terminal p.src) (t:=G.terminal p.dst) p.steps i j) (ne : i≠j) :
    pathSum (edgeMetric g) T.head = d (natural p.src) (g.val ((ports D).neighbor i)) ∧
    pathSum (edgeMetric g) T.tail = d (natural p.dst) (g.val ((ports D).neighbor j)) ∧
    d (natural p.src) (g.val ((ports D).neighbor i)) + d (natural p.dst) (g.val ((ports D).neighbor j)) +
      bonus (atPorts D g) (natural r) (mark (ports D) p) = 4 := by
  have four : d (natural s) (natural r)=4 := by norm_num [d,natural_distance,rs]
  exact tight_slices_of_roots D g s r t arm rs st p strong legal eq T ne
    (ends_at_four (ports D) f p T geo _ _ center far four)

end
end Multiflow.DoubleClique.Island.PriceFour.Mixed
