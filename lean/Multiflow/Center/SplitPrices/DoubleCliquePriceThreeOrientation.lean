import Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFour
import Multiflow.Model.TerminalMetrics.DoubleCliqueSiteUncrossing

/-! A geodesic physical route orients its price-three edge for every
tight pin. At that edge only one of the two true root labels can be
displaced, and its replacement is one of its incident midpoints. -/
namespace Multiflow.DoubleClique.Island.PriceThree
open SitePrice (meet)
open private twice_prices from Multiflow.Existence.InternalEdges.DoubleCliqueCutRoutes
variable {n m : ℕ} {G : Network n m}

private theorem near_left {i : Fin n} {p : Site n m} (h : siteDist (.left i) p = 1) :
    ∃ j, p = .midpoint i j := by
  cases p with
  | center | right => simp [siteDist,leftPrice] at h
  | left a => by_cases eq : i = a <;> simp [siteDist,leftPrice,eq] at h
  | midpoint a b =>
    by_cases eq : i = a
    · exact ⟨b,eq ▸ rfl⟩
    · simp [siteDist,leftPrice,eq] at h

private theorem near_right {j : Fin m} {p : Site n m} (h : siteDist (.right j) p = 1) :
    ∃ i, p = .midpoint i j := by
  cases p with
  | center | left => simp [siteDist,rightPrice] at h
  | right b => by_cases eq : j = b <;> simp [siteDist,rightPrice,eq] at h
  | midpoint a b =>
    by_cases eq : j = b
    · exact ⟨a,eq ▸ rfl⟩
    · simp [siteDist,rightPrice,eq] at h

private theorem divide {s t x y : Site n m} (far : siteDist s t = 4)
    (three : siteDist x y = 3) (tails : siteDist s x + siteDist y t ≤ 1) :
    (x = s ∧ siteDist t y = 1) ∨ (siteDist s x = 1 ∧ y = t) := by
  have a := siteDist_triangle s x y
  have b := siteDist_triangle s y t
  by_cases zero : siteDist s x = 0
  · exact .inl ⟨((siteDist_eq_zero _ _).mp zero).symm,by rw [siteDist_symm]; omega⟩
  · exact .inr ⟨by omega,(siteDist_eq_zero _ _).mp (by omega)⟩

private theorem left_shape (i j : Fin n) (ij : i ≠ j) (u v : Site n m)
    (three : siteDist u v = 3) (tails : siteDist (.left i) u + siteDist v (.left j) ≤ 1) :
    (u = .left i ∧ ∃ b, v = .midpoint j b) ∨ ((∃ b, u = .midpoint i b) ∧ v = .left j) := by
  rcases divide (s := .left i) (t := .left j) (by simp [siteDist,leftPrice,ij]) three tails with h|h
  · exact .inl ⟨h.1,near_left h.2⟩
  · exact .inr ⟨near_left h.1,h.2⟩

private theorem right_shape (i j : Fin m) (ij : i ≠ j) (u v : Site n m)
    (three : siteDist u v = 3) (tails : siteDist (.right i) u + siteDist v (.right j) ≤ 1) :
    (u = .right i ∧ ∃ a, v = .midpoint a j) ∨ ((∃ a, u = .midpoint a i) ∧ v = .right j) := by
  rcases divide (s := .right i) (t := .right j) (by simp [siteDist,rightPrice,ij]) three tails with h|h
  · exact .inl ⟨h.1,near_right h.2⟩
  · exact .inr ⟨near_right h.1,h.2⟩

/-- On the same oriented strong interval, different price-three label
pairs have meet distance two, for every red and blue cardinality. -/
theorem meet_of_oriented_edge (s t : Terminal n m) (far : dist s t = 2) (u v x y : Site n m)
    (three : siteDist u v = 3) (also : siteDist x y = 3)
    (first : siteDist (natural s) u + siteDist v (natural t) ≤ 1)
    (second : siteDist (natural s) x + siteDist y (natural t) ≤ 1)
    (diff : (u,v) ≠ (x,y)) : siteDist (meet u x) (meet v y) = 2 := by
  cases s with
  | inl i =>
    cases t with
    | inr => simp [dist] at far
    | inl j =>
      have ij : i ≠ j := by rintro rfl; simp [dist] at far
      rcases left_shape i j ij u v three first with ⟨rfl,b,rfl⟩ | ⟨⟨b,rfl⟩,rfl⟩ <;>
        rcases left_shape i j ij x y also second with ⟨rfl,c,rfl⟩ | ⟨⟨c,rfl⟩,rfl⟩ <;>
        by_cases eq : b = c <;> simp_all [meet,siteDist,leftPrice]
  | inr i =>
    cases t with
    | inl => simp [dist] at far
    | inr j =>
      have ij : i ≠ j := by rintro rfl; simp [dist] at far
      rcases right_shape i j ij u v three first with ⟨rfl,b,rfl⟩ | ⟨⟨b,rfl⟩,rfl⟩ <;>
        rcases right_shape i j ij x y also second with ⟨rfl,c,rfl⟩ | ⟨⟨c,rfl⟩,rfl⟩ <;>
        by_cases eq : b = c <;> simp_all [meet,siteDist,rightPrice]

/-- Both pins use the physical edge in the same traversal of the very
same route. Endpoint order in this conclusion is the network's order. -/
theorem meet_price_of_different_labels (f g : Pinned G) (p : Route G) (e : Fin G.nE)
    (used : p.uses e = true) (strong : dist p.src p.dst = 2)
    (threeF : PriceFour.price f e = 3) (threeG : PriceFour.price g e = 3)
    (geoF : pathLength (lengthOf f.val) p = (dist p.src p.dst : ℝ))
    (geoG : pathLength (lengthOf g.val) p = (dist p.src p.dst : ℝ))
    (ne : (f.val (G.edge e).1,f.val (G.edge e).2) ≠ (g.val (G.edge e).1,g.val (G.edge e).2)) :
    siteDist (meet (f.val (G.edge e).1) (g.val (G.edge e).1))
      (meet (f.val (G.edge e).2) (g.val (G.edge e).2)) = 2 := by
  obtain ⟨before,after,u,v,shape,left,edge,right⟩ := factor_used_edge p.steps p.walksTo (List.contains_iff_mem.mp used)
  have tails (h : Pinned G) (hi : PriceFour.price h e = 3)
      (geodesic : pathLength (lengthOf h.val) p = (dist p.src p.dst : ℝ)) :
      siteDist (natural p.src) (h.val u) + siteDist (h.val v) (natural p.dst) ≤ 1 := by
    rw [pathLength_eq_steps,strong] at geodesic
    have cost := twice_prices h.val p.steps
    rw [geodesic] at cost
    norm_num at cost
    have small : siteCost h.val p.steps = 4 := by exact_mod_cast cost
    have head := distance_le_siteCost h.val before left
    have tail := distance_le_siteCost h.val after right
    rw [h.property] at head tail
    rw [shape,siteCost_append] at small
    change _ + (PriceFour.price h e + siteCost h.val after) = 4 at small
    omega
  have forward (fe : siteDist (f.val u) (f.val v) = 3) (ge : siteDist (g.val u) (g.val v) = 3)
      (neq : (f.val u,f.val v) ≠ (g.val u,g.val v)) :=
    meet_of_oriented_edge p.src p.dst strong _ _ _ _ fe ge (tails f threeF geoF) (tails g threeG geoG) neq
  unfold PriceFour.price at threeF threeG
  rcases edge with h|h
  · simp only [h] at threeF threeG ne ⊢
    exact forward threeF threeG ne
  · simp only [h] at threeF threeG ne ⊢
    rw [siteDist_symm] at threeF threeG ⊢
    exact forward threeF threeG (fun he => ne (congrArg Prod.swap he))

end Multiflow.DoubleClique.Island.PriceThree
