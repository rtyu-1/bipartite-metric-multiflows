import Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourLocked
import Multiflow.Existence.Reassembly.DoubleCliquePortGeometryArm

/-! At a naturally labelled fork with all four arm prices positive, each
arm determines the opposite-bank endpoint of every positive route using
it. This color is read directly from the adjacent site label. -/
namespace Multiflow.DoubleClique.Island.NaturalFork
open CenterSplit
open private positive_use from Multiflow.Existence.Reassembly.DoubleCliquePortGeometryArm
open private use_iff from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourLocked
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {v : Fin G.nV}

private def color : Terminal n m → Site n m → Terminal n m
  | _, .left a => .inl a
  | _, .right b => .inr b
  | .inl _, .midpoint _ b => .inr b
  | .inr _, .midpoint a _ => .inl a
  | s, .center => s

private theorem color_of_leg (s t : Terminal n m) (x : Site n m) (cross : dist s t = 1)
    (pos : 0 < siteDist (natural s) x)
    (geo : siteDist (natural s) x + siteDist x (natural t) = 2) : t = color s x := by
  cases s <;> cases t <;> cases x <;>
    simp [dist,natural,siteDist,color,leftPrice,rightPrice] at * <;>
    (try split_ifs at *) <;> simp_all

/-- A neighbor label on the geodesic from the fork root to a root in
the opposite bank, at positive distance from the fork root. -/
def OppositeLeg (s t : Terminal n m) (x : Site n m) : Prop :=
  dist s t = 1 ∧ 0 < siteDist (natural s) x ∧ siteDist (natural s) x + siteDist x (natural t) = 2

private theorem legs_of_turn (s t u : Terminal n m) (x y : Site n m)
    (px : 0 < siteDist (natural s) x) (py : 0 < siteDist (natural s) y)
    (budget : siteDist (natural t) x + siteDist (natural s) x + siteDist (natural s) y +
      siteDist y (natural u) ≤ 2 * dist t u) :
    OppositeLeg s t x ∧ OppositeLeg s u y := by
  have left := siteDist_triangle (natural s) x (natural t)
  have right := siteDist_triangle (natural s) y (natural u)
  have total := siteDist_triangle (natural t) (natural s) (natural u)
  rw [siteDist_symm (natural t) (natural s)] at total
  rw [siteDist_symm (natural t) x] at budget
  rw [natural_distance] at left right
  simp only [natural_distance] at total
  have maxD : dist t u ≤ 2 := by cases t <;> cases u <;> simp [dist] <;> split <;> decide
  have st : dist s t = 1 := by omega
  have su : dist s u = 1 := by omega
  exact ⟨⟨st,px,by omega⟩,⟨su,py,by omega⟩⟩

/-- A positive route crossing two positive-price arms identifies an
opposite-bank geodesic leg at each of them. -/
theorem positive_turn (D : FourFork G c v) (f : Pinned G) (s : Terminal n m)
    (center : f.val v = natural s)
    (F : Stock G) (feas : Feasible G c F) (tight : value F = pinnedCost c f)
    (z : Route G × ℝ) (mem : z ∈ F) (pos : 0 < z.2) (i j : Fin 4)
    (T : Through (P := ports D) (s := G.terminal z.1.src) (t := G.terminal z.1.dst) z.1.steps i j)
    (pi : 0 < lengthOf f.val ((ports D).edge i)) (pj : 0 < lengthOf f.val ((ports D).edge j)) :
    OppositeLeg s z.1.src (f.val ((ports D).neighbor i)) ∧
    OppositeLeg s z.1.dst (f.val ((ports D).neighbor j)) := by
  let P := ports D
  let fee (e : Fin G.nE) := siteDist (f.val (G.edge e).1) (f.val (G.edge e).2)
  have fee_arm (k : Fin 4) : fee (P.edge k) = siteDist (natural s) (f.val (P.neighbor k)) := by
    have atCenter : f.val P.center = natural s := center
    rcases P.joins k with h|h <;> simp only [fee,h] <;> rw [atCenter]
    exact siteDist_symm ..
  have posArm (k : Fin 4) (h : 0 < lengthOf f.val (P.edge k)) :
      0 < siteDist (natural s) (f.val (P.neighbor k)) := by
    change 0 < (fee (P.edge k) : ℝ) / 2 at h
    rw [fee_arm] at h
    exact_mod_cast (by linarith : 0 < (siteDist (natural s) (f.val (P.neighbor k)) : ℝ))
  have total := siteCost_of_positive_route f.val f.property feas tight (p := z.1) (a := z.2) mem pos
  have cost (xs : PhysicalSteps G) : siteCost f.val xs = ((xs.map Prod.fst).map fee).sum := by
    simp [siteCost,fee,List.map_map,Function.comp_def]
  rw [natural_distance,cost,T.list_eq] at total
  simp only [List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,← cost] at total
  change siteCost f.val T.head + (fee (P.edge i) + fee (P.edge j)) + siteCost f.val T.tail = _ at total
  rw [fee_arm,fee_arm] at total
  have l := distance_le_siteCost f.val T.head T.left
  have r := distance_le_siteCost f.val T.tail T.right
  rw [f.property] at l r
  dsimp only [P] at total
  exact legs_of_turn s _ _ _ _ (posArm i pi) (posArm j pj) (by omega)

/-- All four arm loads are one. The port color identifies the appropriate
endpoint in the orientation of every positive path through the fork. -/
theorem arm_colors (D : FourFork G c v) (one : ∀ e, c e = 1) (f : Pinned G) (s : Terminal n m)
    (center : f.val v = natural s) (positive : ∀ i : Fin 4, 0 < lengthOf f.val ((ports D).edge i))
    (F : Stock G) (feas : Feasible G c F) (tight : value F = pinnedCost c f) :
    ∃ b : Fin 4 → Terminal n m, (∀ i, dist s (b i) = 1) ∧ (∀ i, load F ((ports D).edge i) = 1) ∧
      ∀ z ∈ F, 0 < z.2 → ∀ i j, Through (P := ports D) (s := G.terminal z.1.src)
        (t := G.terminal z.1.dst) z.1.steps i j → z.1.src = b i ∧ z.1.dst = b j := by
  let P := ports D
  let b (i : Fin 4) := color s (f.val (P.neighbor i))
  have full (i : Fin 4) : load F (P.edge i) = 1 := by
    simpa only [one,Nat.cast_one] using
      full_of_positive_price (pinned_admissible f.val f.property) feas tight (positive i)
  have colors (z) (hz : z ∈ F) (wp : 0 < z.2) (i j)
      (T : Through (P := P) (s := G.terminal z.1.src) (t := G.terminal z.1.dst) z.1.steps i j) :
      dist s z.1.src = 1 ∧ dist s z.1.dst = 1 ∧ z.1.src = b i ∧ z.1.dst = b j := by
    obtain ⟨l,r⟩ := positive_turn D f s center F feas tight z hz wp i j T (positive i) (positive j)
    exact ⟨l.1,r.1,color_of_leg _ _ _ l.1 l.2.1 l.2.2,color_of_leg _ _ _ r.1 r.2.1 r.2.2⟩
  refine ⟨b,?_,full,fun z hz wp i j T => (colors z hz wp i j T).2.2⟩
  intro k
  obtain ⟨p,a,mem,pos,used⟩ := positive_use F (P.edge k) (by rw [full]; norm_num)
  rcases decompose P (covers_ports D one) p.steps p.walksTo p.simple (D.ordinary _).symm
    (D.ordinary _).symm with outside | ⟨i,j,_,⟨T⟩⟩
  · exact (outside _ (List.contains_iff_mem.mp used) ⟨k,rfl⟩).elim
  have label := colors (p,a) mem pos i j T
  rcases (use_iff (D.arm.injective.comp slot_bijective.1) p T k).mp used with rfl|rfl
  · rw [← label.2.2.1]
    exact label.1
  · rw [← label.2.2.2]
    exact label.2.1

end Multiflow.DoubleClique.Island.NaturalFork
