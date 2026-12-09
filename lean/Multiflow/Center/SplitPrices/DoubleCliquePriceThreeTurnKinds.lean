import Multiflow.Center.SplitPrices.DoubleCliquePriceThreeRoutes
import Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourMarginals

/-! The two distinguished ports of a natural price-three gate carry
paths in opposite terminal banks. In particular their edge loads count
disjoint sets of positive path entries in the original stock. -/
namespace Multiflow.DoubleClique.Island.PriceThree

noncomputable section
open CenterSplit PriceFour.Mixed
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {v : Fin G.nV}

private theorem same {a b : Terminal n m} (d : dist a b = 2) : a.isLeft=b.isLeft := by
  cases a <;> cases b <;> simp_all [dist]

private theorem other (a b : Terminal n m) : dist a b = 1 ↔ a.isLeft≠b.isLeft := by
  cases a <;> cases b <;> simp [dist] <;> split <;> decide

/-- A used price-three port fixes both actual terminals, including when
the path traverses the edge from the midpoint towards its natural end. -/
theorem main_turn_ends (D : FourFork G c v) (f : Pinned G) {s t : Terminal n m}
    (pair : RootPair (f.val v) (f.val ((ports D).neighbor 0)) s t)
    (p : Route G) (hit : mark (ports D) p 0=true) (strong : dist p.src p.dst=2)
    (geo : pathLength (lengthOf f.val) p=dist p.src p.dst) :
    (p.src=s ∧ p.dst=t) ∨ (p.src=t ∧ p.dst=s) := by
  rcases rooted_traversal f ((ports D).joins 0) pair p hit strong geo with h|h
  · obtain ⟨_,_,_,_,_,hs,ht,_⟩ := h
    exact .inl ⟨hs,ht⟩
  · obtain ⟨_,_,_,_,_,hs,ht,_⟩ := h
    exact .inr ⟨hs,ht⟩

/-- For a main-edge path and a true-arm path, every terminal of one
is at metric distance one from either terminal of the other. -/
theorem rooted_turn_kinds (D : FourFork G c v) (f : Pinned G) {s t b : Terminal n m}
    (pair : RootPair (f.val v) (f.val ((ports D).neighbor 0)) s t)
    (arm : (ports D).neighbor 2 = G.terminal b) (sb : dist s b=1)
    (p q : Route G) (main : mark (ports D) p 0=true) (hit : mark (ports D) q 2=true)
    (pstrong : dist p.src p.dst=2) (qstrong : dist q.src q.dst=2)
    (geo : pathLength (lengthOf f.val) p=dist p.src p.dst) :
    ∀ a d : Terminal n m, (a=p.src ∨ a=p.dst) → (d=q.src ∨ d=q.dst) → dist a d=1 := by
  have root := end_of_used_arm q (arm ▸ (ports D).joins 2) hit
  have pbank : p.src.isLeft=s.isLeft := by
    rcases main_turn_ends D f pair p main pstrong geo with h|h
    · rw [h.1]
    · rw [h.1,(same pair.root_dist).symm]
  have qbank : q.src.isLeft=b.isLeft := by
    rcases root with rfl|rfl
    · rfl
    · exact same qstrong
  intro a d ha hd
  have pa : a.isLeft=s.isLeft := by
    rcases ha with rfl|rfl
    · exact pbank
    · exact (same pstrong).symm.trans pbank
  have pb : d.isLeft=b.isLeft := by
    rcases hd with rfl|rfl
    · exact qbank
    · exact (same qstrong).symm.trans qbank
  exact (other _ _).mpr (by rwa [pa,pb,←other])

theorem disjoint_turns (D : FourFork G c v) (f : Pinned G) {s t b : Terminal n m}
    (pair : RootPair (f.val v) (f.val ((ports D).neighbor 0)) s t)
    (arm : (ports D).neighbor 2=G.terminal b) (sb : dist s b=1)
    (p : Route G) (strong : dist p.src p.dst=2)
    (geo : pathLength (lengthOf f.val) p=dist p.src p.dst) :
    ¬(mark (ports D) p 0=true ∧ mark (ports D) p 2=true) := by
  rintro ⟨h,k⟩
  have bad := rooted_turn_kinds D f pair arm sb p p h k strong strong geo p.src p.dst (.inl rfl) (.inr rfl)
  omega

/-- Once the side ports together have capacity at most the load of
the main edge plus one true arm, every positive turn crosses between
the two port pairs. The protected arm keeps its original unit capacity. -/
theorem balanced_natural_end (D : FourFork G c v) (one : ∀ e, c e=1) (f : Pinned G)
    {s t b : Terminal n m} (pair : RootPair (f.val v) (f.val ((ports D).neighbor 0)) s t)
    (arm : (ports D).neighbor 2=G.terminal b) (sb : dist s b=1) (F : Stock G)
    (valid : Feasible G c F) (sat : SaturatedPairing G c F)
    (geo : ∀ z ∈ F, 0<z.2 → pathLength (lengthOf f.val) z.1=dist z.1.src z.1.dst)
    (budget : load F ((ports D).edge 1)+load F ((ports D).edge 3)≤1+load F ((ports D).edge 0)) :
    load F ((ports D).edge 2)=1 ∧ BalancedTurns F (ports D) := by
  let P := ports D
  have full : load F (P.edge 2)=1 := by
    have edge : G.Joins (P.edge 2) P.center (G.terminal b) := arm ▸ P.joins 2
    apply (incident_full_of_terminalLoad valid b (sat.1 b) _ (by rcases edge with h|h <;> simp [h])).trans
    simp [one]
  refine ⟨full,balanced_turns_of_disjoint D one F valid ?_ ?_⟩
  · intro z member pos
    exact disjoint_turns D f pair arm sb z.1 (sat.2 z member pos) (geo z member pos)
  · change _ ≤ load F (P.edge 0)+load F (P.edge 2)
    rw [full,add_comm (load F (P.edge 0)) 1]
    exact budget

end
end Multiflow.DoubleClique.Island.PriceThree
