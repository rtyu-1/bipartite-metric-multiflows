import Multiflow.Center.Matchings.DoubleCliquePhysicalCornerStocks
import Multiflow.Center.Matchings.DoubleCliqueCenterTwoLeaves

/-! Tight corner pricing preserves the terminal interval at every
surviving vertex on each positive original route. This identifies its
actual terminal labels in two different corner networks using one stock. -/
namespace Multiflow.DoubleClique.Island.PhysicalCorner
noncomputable section
open scoped Classical
open CenterSplit SplitMetric PriceFour.Mixed Rooted
open private turns shortcut path_cost total_route_cost from Multiflow.Center.Matchings.DoubleCliquePhysicalCornerStocks
open private equal_on from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourMarginals
open private bill_reward from Multiflow.Center.Configuration.DoubleCliqueCenterSplitRaw
open private use_iff from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourLocked
open private pairMask from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourTurnBill
open private chain shape from Multiflow.Center.Configuration.DoubleCliqueArmedSplitRootedRoute
open private d_triangle d_symm from Multiflow.Model.TerminalMetrics.DoubleCliqueSplitMetric
open private outside_cost from Multiflow.Center.Configuration.DoubleCliqueCenterSplitInvoice
open private extend_walk from Multiflow.Center.Matchings.DoubleCliqueCenterTwoLeaves
open private neighbor_unique from Multiflow.Existence.Reductions.DoubleCliqueNaturalReductionParallel
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {v : Fin G.nV}

/-- In an undirected physical network a starting point and the ordered
edge identifiers determine the whole walk, including its vertices. -/
private theorem determined (xs ys : PhysicalSteps G) {s t u : Fin G.nV}
    (a : G.WalksTo s xs t) (b : G.WalksTo s ys u) (ids : xs.map Prod.fst = ys.map Prod.fst) : xs = ys := by
  induction xs generalizing s ys with
  | nil => cases ys <;> simp_all
  | cons z xs ih =>
    cases ys with
    | nil => simp at ids
    | cons w ys =>
      obtain ⟨e,y⟩ := z
      obtain ⟨f,x⟩ := w
      obtain ⟨rfl,rest⟩ := List.cons.inj ids
      obtain rfl := neighbor_unique a.1 b.1
      exact congrArg (_ :: ·) (ih ys a.2 b.2 rest)

private theorem visit_bound (h : Pinned G) (xs : PhysicalSteps G) {s t w : Fin G.nV} (walk : G.WalksTo s xs t)
    (atW : w ∈ s :: xs.map Prod.snd) :
    d (h.val s) (h.val w) + d (h.val w) (h.val t) ≤ pathSum (edgeMetric h) xs := by
  induction xs generalizing s with
  | nil =>
    obtain rfl : w = s := by simpa using atW
    obtain rfl : w = t := walk
    simp [d,pathSum,(siteDist_eq_zero _ _).mpr rfl]
  | cons z xs ih =>
    obtain ⟨e,y⟩ := z
    rcases List.mem_cons.mp atW with rfl|mem
    · simpa [d,(siteDist_eq_zero _ _).mpr rfl] using chain h ((e,y)::xs) walk
    · have tail := ih walk.2 mem
      have edge : edgeMetric h e = d (h.val s) (h.val y) := by
        rcases walk.1 with eq|eq <;> simp [edgeMetric,eq,d_symm]
      change _ ≤ edgeMetric h e + pathSum (edgeMetric h) xs
      rw [edge]
      linarith only [tail,d_triangle (h.val s) (h.val y) (h.val w)]

private theorem via_survivor (D : FourFork G c v) (one : ∀ e, c e = 1) (h : Pinned G)
    (p : Route G) (legal : crossed (mark (ports D) p)) {w : Fin G.nV} (survives : w ≠ v)
    (visit : w ∈ G.terminal p.src :: p.steps.map Prod.snd) :
    d (natural p.src) (h.val w) + d (h.val w) (natural p.dst) ≤
      exteriorLength (ports D) h.val p + turns (atPorts D h) (mark (ports D) p) := by
  let P := ports D
  let L := atPorts D h
  have inj : Function.Injective P.edge := D.arm.injective.comp slot_bijective.1
  have outside (xs : PhysicalSteps G) (ok : Outside P xs) :
      pathSum (toll P h.val) xs = pathSum (edgeMetric h) xs := by
    unfold pathSum
    rw [outside_cost P _ _ ok]
    simp [List.map_map,Function.comp_def,edgeMetric]
  change _ ≤ pathSum (toll P h.val) p.steps + turns L (mark P p)
  rcases decompose P (covers_ports D one) p.steps p.walksTo p.simple (D.ordinary _).symm (D.ordinary _).symm
    with off|⟨i,j,ne,⟨T⟩⟩
  · have empty (k : Fin 4) : mark P p k = false := Bool.eq_false_iff.mpr
      (fun used => off _ (List.contains_iff_mem.mp used) ⟨k,rfl⟩)
    have h' := visit_bound h p.steps p.walksTo visit
    rw [outside _ off]
    simpa [turns,double,empty,h.property] using h'
  · have bits : mark P p = pairMask i j := by
      funext k
      apply Bool.eq_iff_iff.mpr
      simpa only [mark,pairMask,decide_eq_true_eq] using use_iff inj p T k
    change crossed (mark P p) at legal
    rw [bits] at legal
    let X : PhysicalSteps G := T.head ++ (P.edge i,v) :: (P.edge j,P.neighbor j) :: T.tail
    have also : G.WalksTo (G.terminal p.src) X (G.terminal p.dst) := extend_walk T.left
      (show G.WalksTo (P.neighbor i) ((P.edge i,v)::(P.edge j,P.neighbor j)::T.tail) _ from
        ⟨(P.joins i).symm,P.joins j,T.right⟩)
    have eq : p.steps = X := determined _ _ p.walksTo also (by simpa [X] using T.list_eq)
    have which : w ∈ G.terminal p.src :: T.head.map Prod.snd ∨ w ∈ P.neighbor j :: T.tail.map Prod.snd := by
      rw [eq] at visit
      simpa only [X,List.map_append,List.map_cons,List.mem_cons,List.mem_append,Prod.snd,survives,false_or,or_assoc] using visit
    rw [shape T,bits,← shortcut L i j ne legal,outside _ T.leftOutside,outside _ T.rightOutside]
    have zi : toll P h.val (P.edge i) = 0 := if_pos ⟨i,rfl⟩
    have zj : toll P h.val (P.edge j) = 0 := if_pos ⟨j,rfl⟩
    simp only [zi,zj,add_zero]
    rcases which with left|right
    · have a := visit_bound h T.head T.left left
      have b := chain h T.tail T.right
      rw [h.property] at a b
      change _ + d (h.val w) (L i) ≤ _ at a
      change d (L j) (natural p.dst) ≤ _ at b
      linarith only [a,b,d_triangle (h.val w) (L i) (natural p.dst),d_triangle (L i) (L j) (natural p.dst)]
    · have a := chain h T.head T.left
      have b := visit_bound h T.tail T.right right
      rw [h.property] at a b
      change d (natural p.src) (L i) ≤ _ at a
      change d (L j) (h.val w) + _ ≤ _ at b
      linarith only [a,b,d_triangle (natural p.src) (L i) (h.val w),d_triangle (L i) (L j) (h.val w)]

/-- The corner pin labels every surviving visit on every positive route
of the *given original stock* by an element of its true terminal
interval. The four turn bounds need only be upper bounds. -/
theorem tight_survivor_visit (D : FourFork G c v) (one : ∀ e, c e = 1) (F : Stock G) (feas : Feasible G c F)
    (routing : ∀ z ∈ F, 0 < z.2 → crossed (mark (ports D) z.1))
    (ai bj aj bi : ℝ) (h01 : mass F (ports D) 0 1 ≤ ai) (h23 : mass F (ports D) 2 3 ≤ bj)
    (h03 : mass F (ports D) 0 3 ≤ aj) (h21 : mass F (ports D) 2 1 ≤ bi)
    (g : Pinned D.network) (tight : price D g (capacity D ai bj aj bi) = value F)
    (z : Route G × ℝ) (member : z ∈ F) (pos : 0 < z.2) (w : Fin G.nV) (survives : w ≠ v)
    (visit : w ∈ G.terminal z.1.src :: z.1.steps.map Prod.snd) :
    let k := g.val (Fintype.equivFin (ForkRows.Survivor v) ⟨w,survives⟩)
    siteDist (natural z.1.src) k + siteDist k (natural z.1.dst) = 2 * dist z.1.src z.1.dst := by
  let h := extension D (Equiv.refl _) g
  let invoice (p : Route G) := exteriorLength (ports D) h.val p + turns (atPorts D h) (mark (ports D) p)
  have limit := total_route_cost D F feas ai bj aj bi h01 h23 h03 h21 g
  change bill F invoice ≤ 2*price D g (capacity D ai bj aj bi) at limit
  rw [tight,← bill_reward] at limit
  have exact := equal_on F feas.1 (fun p => 2*(dist p.src p.dst : ℝ)) invoice
    (fun z mem pz => path_cost D one h z.1 (routing z mem pz)) limit z member pos
  have through := via_survivor D one h z.1 (routing z member pos) survives visit
  change _ ≤ invoice z.1 at through
  rw [← exact] at through
  have lab := D.asRows.replacement_off g .center w survives
  change h.val w = _ at lab
  rw [lab] at through
  unfold d at through
  let k := g.val (Fintype.equivFin (ForkRows.Survivor v) ⟨w,survives⟩)
  change (siteDist (natural z.1.src) k : ℝ) + (siteDist k (natural z.1.dst) : ℝ) ≤ 2 * (dist z.1.src z.1.dst : ℝ) at through
  have high : siteDist (natural z.1.src) k + siteDist k (natural z.1.dst) ≤ 2 * dist z.1.src z.1.dst := by exact_mod_cast through
  refine high.antisymm ?_
  rw [← natural_distance]
  exact siteDist_triangle _ _ _

end
end Multiflow.DoubleClique.Island.PhysicalCorner
