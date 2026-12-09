import Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourRemote
import Multiflow.Existence.Reassembly.DoubleCliquePortGeometryLabels
import Multiflow.Existence.Reassembly.DoubleCliquePortGeometryArm

/-! On a route geodesic for two pins, a four-edge for the first pin
fixes the true endpoints in traversal order. The second pin splits the
four units into its actual physical prefix, edge and suffix charges. -/
namespace Multiflow.DoubleClique.Island.PriceFour
noncomputable section
open scoped Classical
open private twice_prices from Multiflow.Existence.InternalEdges.DoubleCliqueCutRoutes
open private dist_le_two from Multiflow.Algorithm.FlowAssembly.DoubleCliqueTagTransport
open private positive_use from Multiflow.Existence.Reassembly.DoubleCliquePortGeometryArm
variable {n m : ℕ} {G : Network n m}

private theorem end_mem {u v : Fin G.nV} (xs : PhysicalSteps G) (walk : G.WalksTo u xs v) :
    v∈u::xs.map Prod.snd := by
  induction xs generalizing u with
  | nil => exact List.mem_cons.mpr (Or.inl (show u=v from walk).symm)
  | cons z xs ih => exact List.mem_cons.mpr (Or.inr (ih walk.2))

private theorem leg_mem {u v x : Fin G.nV} (xs : PhysicalSteps G) (walk : G.WalksTo u xs v)
    (j : Fin G.nE) (mem : j∈xs.map Prod.fst) (incident : (G.edge j).1=x ∨ (G.edge j).2=x) :
    x∈u::xs.map Prod.snd := by
  induction xs generalizing u with
  | nil => simp at mem
  | cons z xs ih =>
    rcases List.mem_cons.mp mem with hit|inside
    · subst j
      rcases walk.1 with edge|edge <;> rcases incident with a|a <;> simpa [edge] using (show x=u ∨ x=z.2 ∨ x∈xs.map Prod.snd by simp_all)
    · exact List.mem_cons.mpr (Or.inr (ih walk.2 inside))

private theorem cost_of_mem (g : Pinned G) (xs : PhysicalSteps G) (j : Fin G.nE) (mem : j∈xs.map Prod.fst) :
    price g j ≤ siteCost g.val xs := by
  induction xs with
  | nil => simp at mem
  | cons z xs ih =>
    change price g j ≤ price g z.1 + siteCost g.val xs
    rcases List.mem_cons.mp mem with hit|remain
    · rw [hit]; omega
    · exact (ih remain).trans (Nat.le_add_left _ _)

private theorem on_join (g : Pinned G) {e : Fin G.nE} {u v : Fin G.nV} (edge : G.Joins e u v) :
    price g e = siteDist (g.val u) (g.val v) := by
  rcases edge with h|h
  · simp [price,h]
  · simp [price,h,siteDist_symm (g.val v) (g.val u)]

private theorem geo_cost (f : Pinned G) (p : Route G)
    (geo : pathLength (lengthOf f.val) p=(dist p.src p.dst : ℝ)) :
    siteCost f.val p.steps = 2*dist p.src p.dst := by
  rw [pathLength_eq_steps] at geo
  have cost := twice_prices f.val p.steps
  rw [geo] at cost
  exact_mod_cast cost

theorem rooted_prefix_prices (g : Pinned G) (p : Route G) (e : Fin G.nE) {a b : Fin G.nV}
    (s t : Terminal n m) (far : dist s t=2) (src : p.src=s) (dst : p.dst=t)
    (left right : PhysicalSteps G) (shape : p.steps=left++(e,b)::right)
    (pre : G.WalksTo (G.terminal p.src) left a) (edge : G.Joins e a b) (post : G.WalksTo b right (G.terminal p.dst))
    (gg : pathLength (lengthOf g.val) p=(dist p.src p.dst : ℝ)) :
    siteDist (natural s) (g.val a)+price g e+siteDist (g.val b) (natural t)=4 ∧
    (∀ j, j≠e → ((G.edge j).1=a ∨ (G.edge j).2=a) → p.uses j=true → price g j≤siteDist (natural s) (g.val a)) ∧
    (∀ j, j≠e → ((G.edge j).1=b ∨ (G.edge j).2=b) → p.uses j=true → price g j≤siteDist (g.val b) (natural t)) := by
  have full (q : Pinned G) : siteCost q.val p.steps=siteCost q.val left + (price q e + siteCost q.val right) := by
    rw [shape,siteCost_append]
    rfl
  have gc := geo_cost g p gg
  rw [full,src,dst,far] at gc
  have head := distance_le_siteCost g.val left pre
  have tail := distance_le_siteCost g.val right post
  rw [g.property,src] at head
  rw [g.property,dst] at tail
  have triangle := siteDist_triangle (natural s) (g.val a) (natural t)
  have more := siteDist_triangle (g.val a) (g.val b) (natural t)
  rw [natural_distance,far] at triangle
  rw [← on_join g edge] at more
  have head_eq : siteCost g.val left = siteDist (natural s) (g.val a) := by omega
  have suffix : siteCost g.val right = siteDist (g.val b) (natural t) := by omega
  have simple : ((G.terminal p.src :: left.map Prod.snd) ++ b :: right.map Prod.snd).Nodup := by
    simpa [shape] using p.simple
  have dis := List.disjoint_of_nodup_append simple
  have occurs (j) (ne : j≠e) (use : p.uses j=true) : j∈left.map Prod.fst ∨ j∈right.map Prod.fst := by
    have mem := List.contains_iff_mem.mp use
    simpa [shape,ne] using mem
  refine ⟨by omega,fun j ne inc hit => ?_,fun j ne inc hit => ?_⟩
  · have h := (occurs j ne hit).resolve_right (fun bad => dis (end_mem left pre) (leg_mem right post j bad inc))
    exact (cost_of_mem g left j h).trans_eq head_eq
  · have h := (occurs j ne hit).resolve_left (fun bad => dis (leg_mem left pre j bad inc) List.mem_cons_self)
    exact (cost_of_mem g right j h).trans_eq suffix

private theorem directed (f g : Pinned G) (p : Route G) (e : Fin G.nE) {a b : Fin G.nV}
    (s t : Terminal n m) (far : dist s t=2) (fa : f.val a=natural s) (fb : f.val b=natural t)
    (left right : PhysicalSteps G) (shape : p.steps=left++(e,b)::right)
    (pre : G.WalksTo (G.terminal p.src) left a) (edge : G.Joins e a b) (post : G.WalksTo b right (G.terminal p.dst))
    (fg : pathLength (lengthOf f.val) p=(dist p.src p.dst : ℝ))
    (gg : pathLength (lengthOf g.val) p=(dist p.src p.dst : ℝ)) :
    siteDist (natural s) (g.val a)+price g e+siteDist (g.val b) (natural t)=4 ∧
    (∀ j, j≠e → ((G.edge j).1=a ∨ (G.edge j).2=a) → p.uses j=true → price g j≤siteDist (natural s) (g.val a)) ∧
    (∀ j, j≠e → ((G.edge j).1=b ∨ (G.edge j).2=b) → p.uses j=true → price g j≤siteDist (g.val b) (natural t)) := by
  have full (q : Pinned G) : siteCost q.val p.steps=siteCost q.val left + (price q e + siteCost q.val right) := by
    rw [shape,siteCost_append]
    rfl
  have four : price f e=4 := by rw [on_join f edge,fa,fb,natural_distance,far]
  have fc := geo_cost f p fg
  rw [full,four] at fc
  have upper := dist_le_two p.src p.dst
  have near := distance_le_siteCost f.val left pre
  have rear := distance_le_siteCost f.val right post
  rw [f.property,fa] at near
  rw [f.property,fb] at rear
  have src := (siteDist_eq_zero _ _).mp (show siteDist (natural p.src) (natural s)=0 by omega)
  have dst := (siteDist_eq_zero _ _).mp (show siteDist (natural t) (natural p.dst)=0 by omega)
  exact rooted_prefix_prices g p e s t far (roots_equal src) (roots_equal dst.symm) left right shape pre edge post gg

/-- All quantities use doubled integer distance units. A common physical
route can charge an edge incident to either gate only to that gate's
part of the geodesic. The route may traverse the four-edge backwards. -/
theorem route_prefix_prices (f g : Pinned G) (p : Route G) (e : Fin G.nE) (u w : Fin G.nV)
    (join : G.Joins e u w) (s t : Terminal n m) (far : dist s t=2)
    (fu : f.val u=natural s) (fw : f.val w=natural t) (used : p.uses e=true)
    (fg : pathLength (lengthOf f.val) p=(dist p.src p.dst : ℝ))
    (gg : pathLength (lengthOf g.val) p=(dist p.src p.dst : ℝ)) :
    siteDist (natural s) (g.val u)+price g e+siteDist (g.val w) (natural t)=4 ∧
    (∀ j, j≠e → ((G.edge j).1=u ∨ (G.edge j).2=u) → p.uses j=true → price g j≤siteDist (natural s) (g.val u)) ∧
    (∀ j, j≠e → ((G.edge j).1=w ∨ (G.edge j).2=w) → p.uses j=true → price g j≤siteDist (g.val w) (natural t)) := by
  obtain ⟨left,right,a,b,shape,pre,edge,post⟩ := factor_used_edge p.steps p.walksTo (List.contains_iff_mem.mp used)
  have orient : (a=u ∧ b=w) ∨ (a=w ∧ b=u) := by
    rcases join with h|h <;> rcases edge with k|k <;> rw [h] at k <;> obtain ⟨h₁,h₂⟩ := Prod.mk.inj k <;> aesop
  rcases orient with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact directed f g p e s t far fu fw left right shape pre edge post fg gg
  · have ts : dist t s=2 := by
      have eq := siteDist_symm (natural s) (natural t)
      rw [natural_distance,natural_distance,far] at eq
      omega
    obtain ⟨sum,chargesR,chargesL⟩ := directed f g p e t s ts fw fu left right shape pre edge post fg gg
    simp only [siteDist_symm (natural t) (g.val a),siteDist_symm (g.val b) (natural s)] at sum chargesR chargesL
    exact ⟨by omega,chargesL,chargesR⟩

/-- The same two gate budgets apply to every positively weighted route
of the common stock. Witnesses for different legs may be different routes. -/
theorem stock_prefix_prices (f g : Pinned G) (F : Stock G) (e : Fin G.nE) (u w : Fin G.nV)
    (join : G.Joins e u w) (s t : Terminal n m) (far : dist s t=2)
    (fu : f.val u=natural s) (fw : f.val w=natural t) (used : 0<load F e)
    (fg : ∀z∈F, 0<z.2 → pathLength (lengthOf f.val) z.1=(dist z.1.src z.1.dst : ℝ))
    (gg : ∀z∈F, 0<z.2 → pathLength (lengthOf g.val) z.1=(dist z.1.src z.1.dst : ℝ)) :
    siteDist (natural s) (g.val u)+price g e+siteDist (g.val w) (natural t)=4 ∧
    ∀ (j : Fin G.nE), j≠e → (∃z∈F, 0<z.2 ∧ z.1.uses e=true ∧ z.1.uses j=true) →
      (((G.edge j).1=u ∨ (G.edge j).2=u) → price g j≤siteDist (natural s) (g.val u)) ∧
      (((G.edge j).1=w ∨ (G.edge j).2=w) → price g j≤siteDist (g.val w) (natural t)) := by
  obtain ⟨p,a,mem,pos,hit⟩ := positive_use F e used
  have data (z : Route G × ℝ) (hz : z∈F) (hp : 0<z.2) (h : z.1.uses e=true) :=
    route_prefix_prices f g z.1 e u w join s t far fu fw h (fg z hz hp) (gg z hz hp)
  refine ⟨(data (p,a) mem pos hit).1,?_⟩
  rintro j ne ⟨z,hz,hp,he,hj⟩
  have h := (data z hz hp he).2
  exact ⟨fun inc => h.1 j ne inc hj,fun inc => h.2 j ne inc hj⟩

end
end Multiflow.DoubleClique.Island.PriceFour
