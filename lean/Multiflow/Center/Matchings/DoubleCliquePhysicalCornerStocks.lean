import Multiflow.Center.Matchings.DoubleCliquePhysicalCornerPair
import Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourHalfTurns

/-! A crossed original stock pays for every pin on the four-shortcut
physical network using precisely the four measured turn masses.
Pinned duality then realizes a stock on that same shortcut network. -/
namespace Multiflow.DoubleClique.Island.PhysicalCorner
noncomputable section
open scoped Classical
open CenterSplit SplitMetric PriceFour.Mixed
open private d_symm d_nonneg d_triangle from Multiflow.Model.TerminalMetrics.DoubleCliqueSplitMetric
open private use_iff from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourLocked
open private pairMask from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourTurnBill
open private walk_bound outside_cost from Multiflow.Center.Configuration.DoubleCliqueCenterSplitInvoice
open private exterior_paid from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourHalfTurns
open private bill_reward from Multiflow.Center.Configuration.DoubleCliqueCenterSplitRaw
open private old_price exterior from Multiflow.Center.Matchings.DoubleCliquePhysicalCorners
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {v : Fin G.nV}

private def turns (L : Labels n m) (x : Mask) : ℝ :=
  double x 0 1 * d (L 0) (L 1) + double x 2 3 * d (L 2) (L 3) +
  double x 0 3 * d (L 0) (L 3) + double x 2 1 * d (L 2) (L 1)

private theorem shortcut (L : Labels n m) (i j : Fin 4) (ne : i ≠ j) (form : crossed (pairMask i j)) :
    d (L i) (L j) = turns L (pairMask i j) := by
  have classif : ∀ i j : Fin 4, i ≠ j → crossed (pairMask i j) →
      ((i=0 ∨ i=2) ∧ (j=1 ∨ j=3)) ∨ ((j=0 ∨ j=2) ∧ (i=1 ∨ i=3)) := by
    unfold crossed pairMask
    decide +kernel
  rcases classif i j ne form with ⟨h,k⟩|⟨k,h⟩
  · rcases h with rfl|rfl <;> rcases k with rfl|rfl <;> simp [turns,double,pairMask]
  · rcases h with rfl|rfl <;> rcases k with rfl|rfl <;> simp [turns,double,pairMask,d_symm]

private theorem path_cost (D : FourFork G c v) (one : ∀ e, c e = 1) (h : Pinned G)
    (p : Route G) (legal : crossed (mark (ports D) p)) :
    2*(dist p.src p.dst : ℝ) ≤ exteriorLength (ports D) h.val p + turns (atPorts D h) (mark (ports D) p) := by
  let P := ports D
  let L := atPorts D h
  have inj : Function.Injective P.edge := D.arm.injective.comp slot_bijective.1
  have eq : d (natural p.src) (natural p.dst) = 2*(dist p.src p.dst : ℝ) := by
    unfold d; exact_mod_cast natural_distance p.src p.dst
  rw [← eq]
  rcases decompose P (covers_ports D one) p.steps p.walksTo p.simple (D.ordinary _).symm (D.ordinary _).symm
    with empty|⟨i,j,ne,⟨T⟩⟩
  · have off (k : Fin 4) : mark P p k = false := Bool.eq_false_iff.mpr
      (fun used => empty _ (List.contains_iff_mem.mp used) ⟨k,rfl⟩)
    have w := walk_bound h.val p.steps p.walksTo
    rw [h.property,h.property] at w
    change _ ≤ exteriorLength P h.val p + turns L (mark P p)
    unfold exteriorLength
    rw [outside_cost _ _ _ empty]
    simpa [turns,double,off] using w
  · have bits : mark P p = pairMask i j := by
      funext k
      apply Bool.eq_iff_iff.mpr
      simpa only [mark,pairMask,decide_eq_true_eq] using use_iff inj p T k
    change crossed (mark P p) at legal
    rw [bits] at legal
    have head := walk_bound h.val T.head T.left
    have tail := walk_bound h.val T.tail T.right
    rw [h.property] at head tail
    have ext : d (natural p.src) (L i) + d (L j) (natural p.dst) ≤ exteriorLength P h.val p := by
      unfold exteriorLength
      rw [T.list_eq,List.map_append,List.map_append,List.sum_append,List.sum_append,
        outside_cost P _ _ T.leftOutside,outside_cost P _ _ T.rightOutside]
      have zi : toll P h.val (P.edge i) = 0 := if_pos ⟨i,rfl⟩
      have zj : toll P h.val (P.edge j) = 0 := if_pos ⟨j,rfl⟩
      simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,zi,zj,add_zero,zero_add] using add_le_add head tail
    change _ ≤ exteriorLength P h.val p + turns L (mark P p)
    rw [bits,← shortcut L i j ne legal]
    linarith only [ext,d_triangle (natural p.src) (L i) (natural p.dst),d_triangle (L i) (L j) (natural p.dst)]

private theorem total_route_cost (D : FourFork G c v)
    (F : Stock G) (valid : Feasible G c F)
    (ai bj aj bi : ℝ) (h01 : mass F (ports D) 0 1 ≤ ai) (h23 : mass F (ports D) 2 3 ≤ bj)
    (h03 : mass F (ports D) 0 3 ≤ aj) (h21 : mass F (ports D) 2 1 ≤ bi) (g : Pinned D.network) :
    let h := extension D (Equiv.refl _) g
    bill F (fun p => exteriorLength (ports D) h.val p + turns (atPorts D h) (mark (ports D) p)) ≤
      2 * price D g (capacity D ai bj aj bi) := by
  let h := extension D (Equiv.refl _) g
  let L := atPorts D h
  change bill F (fun p => exteriorLength (ports D) h.val p + turns L (mark (ports D) p)) ≤ _
  simp only [turns,bill_add,bill_mul]
  change bill F (exteriorLength (ports D) h.val) +
    (mass F (ports D) 0 1*d (L 0) (L 1) + mass F (ports D) 2 3*d (L 2) (L 3) +
     mass F (ports D) 0 3*d (L 0) (L 3) + mass F (ports D) 2 1*d (L 2) (L 1)) ≤ _
  have pr (k : FourPorts) : h.val (D.neighbor k) = g.val (port D k.1 k.2) := by
    rw [show h = D.asRows.replacement g .center from rfl,D.asRows.replacement_off _ _ _ (D.away _)]
    rfl
  have tag (i j : Fin 4) : d (L i) (L j) =
      siteDist (g.val (port D (slot i).1 (slot i).2)) (g.val (port D (slot j).1 (slot j).2)) := by
    change (siteDist (h.val (D.neighbor (slot i))) (h.val (D.neighbor (slot j))) : ℝ) = _
    rw [pr,pr]
  have d01 : d (L 0) (L 1) = (fee D g 0 0 : ℝ) := tag 0 1
  have d23 : d (L 2) (L 3) = (fee D g 1 1 : ℝ) := tag 2 3
  have d03 : d (L 0) (L 3) = (fee D g 0 1 : ℝ) := tag 0 3
  have d21 : d (L 2) (L 1) = (fee D g 1 0 : ℝ) := tag 2 1
  have total := shortcut_total D g
  change outsideCharge D h + d (L 0) (L 1) + d (L 2) (L 3) = 2 * pinnedCost D.capacity g at total
  rw [d01,d23,old_price] at total
  rw [d01,d23,d03,d21]
  rw [price_account]
  linarith only [total,exterior_paid D h F valid,
    mul_le_mul_of_nonneg_right h01 (Nat.cast_nonneg (fee D g 0 0) (α := ℝ)),
    mul_le_mul_of_nonneg_right h23 (Nat.cast_nonneg (fee D g 1 1) (α := ℝ)),
    mul_le_mul_of_nonneg_right h03 (Nat.cast_nonneg (fee D g 0 1) (α := ℝ)),
    mul_le_mul_of_nonneg_right h21 (Nat.cast_nonneg (fee D g 1 0) (α := ℝ))]

private theorem corner_cost (D : FourFork G c v) (one : ∀ e, c e = 1)
    (F : Stock G) (valid : Feasible G c F) (routing : ∀ z ∈ F, 0<z.2 → crossed (mark (ports D) z.1))
    (ai bj aj bi : ℝ) (h01 : mass F (ports D) 0 1 ≤ ai) (h23 : mass F (ports D) 2 3 ≤ bj)
    (h03 : mass F (ports D) 0 3 ≤ aj) (h21 : mass F (ports D) 2 1 ≤ bi) (g : Pinned D.network) :
    value F ≤ price D g (capacity D ai bj aj bi) := by
  let h := extension D (Equiv.refl _) g
  have cost := total_route_cost D F valid ai bj aj bi h01 h23 h03 h21 g
  have lower := bill_mono_on F valid.1 (fun p => 2*(dist p.src p.dst : ℝ))
    (fun p => exteriorLength (ports D) h.val p + turns (atPorts D h) (mark (ports D) p))
    (fun z mem pos => path_cost D one h z.1 (routing z mem pos))
  rw [bill_reward] at lower
  linarith only [lower.trans cost]

/-- A real stock on the actual four-shortcut network whose value
dominates the original one. The arguments are the capacities of
0–1, 2–3, 0–3 and 2–1 in the order used by `capacity`. -/
theorem stock_of_turn_masses (D : FourFork G c v) (one : ∀ e, c e = 1)
    (dual : PinnedDuality (network D)) (F : Stock G) (feas : Feasible G c F)
    (routing : ∀ z ∈ F, 0 < z.2 → crossed (mark (ports D) z.1))
    (ai bj aj bi : ℝ) (h01 : mass F (ports D) 0 1 ≤ ai) (h23 : mass F (ports D) 2 3 ≤ bj)
    (h03 : mass F (ports D) 0 3 ≤ aj) (h21 : mass F (ports D) 2 1 ≤ bi) :
    ∃ H : Stock (network D), (∀ z ∈ H, 0 ≤ z.2) ∧ (∀ e, load H e ≤ capacity D ai bj aj bi e) ∧
      value F ≤ value H := by
  have nn (i j : Fin 4) : 0 ≤ mass F (ports D) i j := by
    rw [show (0:ℝ) = bill F (fun _ => 0) by simp [bill]]
    apply bill_mono feas.1
    intro p
    unfold double
    split <;> norm_num
  have nonneg (e : Fin (network D).nE) : 0 ≤ capacity D ai bj aj bi e := by
    refine Fin.addCases (fun k => ?_) (fun k => ?_) e
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) k
      · simp [capacity]
      · simp only [capacity,Fin.addCases_left,Fin.addCases_right]
        split <;> first | exact (nn 0 1).trans h01 | exact (nn 2 3).trans h23
    · simp only [capacity,Fin.addCases_right]
      split <;> first | exact (nn 0 3).trans h03 | exact (nn 2 1).trans h21
  obtain ⟨H,g,positive,cap,eq⟩ := dual (capacity D ai bj aj bi) nonneg
  exact ⟨H,positive,cap,(corner_cost D one F feas routing ai bj aj bi h01 h23 h03 h21 g).trans_eq eq.symm⟩

end
end Multiflow.DoubleClique.Island.PhysicalCorner
