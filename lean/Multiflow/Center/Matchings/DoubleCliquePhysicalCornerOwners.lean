import Multiflow.Model.TerminalMetrics.DoubleCliqueSiteUncrossing
import Multiflow.Existence.InternalEdges.DoubleCliqueCutRoutes

/-! A visit to the midpoint of a nominated root and an opposite-color
owner on a same-color geodesic fixes one of its actual endpoints. -/
namespace Multiflow.DoubleClique.Island.PhysicalCorner
open SitePrice
open private twice_prices from Multiflow.Existence.InternalEdges.DoubleCliqueCutRoutes
variable {n m : ℕ} {G : Network n m}

theorem nominated_of_interval (s ξ u v : Terminal n m) (mix : dist s ξ=1) (far : dist u v=2)
    (color : u.isLeft=ξ.isLeft) (eq : siteDist (natural u) (meet (natural s) (natural ξ)) +
      siteDist (meet (natural s) (natural ξ)) (natural v)=siteDist (natural u) (natural v)) : ξ=u ∨ ξ=v := by
  by_contra! miss
  cases s <;> cases ξ <;> cases u <;> cases v <;>
    simp [dist,natural,meet,siteDist,leftPrice,rightPrice] at * <;> split_ifs at * <;> simp_all

private theorem through_visit (f : Pinned G) (xs : PhysicalSteps G) {u v z : Fin G.nV}
    (walk : G.WalksTo u xs v) (seen : z∈u::xs.map Prod.snd) :
    siteDist (f.val u) (f.val z)+siteDist (f.val z) (f.val v)≤siteCost f.val xs := by
  induction xs generalizing u with
  | nil =>
    have e : z=u := by simpa using seen
    have same : u=v := walk
    simp [e,same,(siteDist_eq_zero _ _).mpr rfl,siteCost]
  | cons a xs ih =>
    rcases List.mem_cons.mp seen with start|rest
    · subst z
      simpa [(siteDist_eq_zero _ _).mpr rfl] using distance_le_siteCost f.val (a::xs) walk
    · have after := ih walk.2 rest
      have first : siteDist (f.val u) (f.val a.2) = siteDist (f.val (G.edge a.1).1) (f.val (G.edge a.1).2) := by
        rcases walk.1 with h|h
        · simp [h]
        · simp [h,siteDist_symm]
      have tri := siteDist_triangle (f.val u) (f.val a.2) (f.val z)
      rw [first] at tri
      change _ ≤ siteDist _ _+siteCost f.val xs
      omega

theorem nominated_endpoint (f : Pinned G) (p : Route G) (s ξ : Terminal n m) (mix : dist s ξ=1)
    (v : Fin G.nV) (seen : v∈G.terminal p.src::p.steps.map Prod.snd)
    (label : f.val v=meet (natural s) (natural ξ)) (far : dist p.src p.dst=2) (color : p.src.isLeft=ξ.isLeft)
    (geo : pathLength (lengthOf f.val) p=dist p.src p.dst) : ξ=p.src ∨ ξ=p.dst := by
  apply nominated_of_interval s ξ p.src p.dst mix far color
  have bound := through_visit f p.steps p.walksTo seen
  have sum := twice_prices f.val p.steps
  rw [pathLength_eq_steps] at geo
  rw [geo] at sum
  have cost : siteCost f.val p.steps=2*dist p.src p.dst := by exact_mod_cast sum
  rw [f.property,f.property,label,cost,←natural_distance] at bound
  exact bound.antisymm (siteDist_triangle _ _ _)

theorem two_nominated_ends {ξ η u v : Terminal n m} (ne : ξ≠η) (left : ξ=u ∨ ξ=v) (right : η=u ∨ η=v) :
    (u=ξ ∧ v=η) ∨ (u=η ∧ v=ξ) := by rcases left with l|l <;> rcases right with r|r <;> aesop

end Multiflow.DoubleClique.Island.PhysicalCorner
