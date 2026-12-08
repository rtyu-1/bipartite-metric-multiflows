import Multiflow.Existence.Splitting.DoubleCliqueSleeveRigidity
import Multiflow.Model.TerminalMetrics.DoubleCliqueSingleCut
import Multiflow.Existence.Reassembly.DoubleCliqueSewnRoutes

/-! Split a route at its unique use of a physical sleeve, and attach the
two resulting physical walks to the corresponding true terminal tags. -/
namespace Multiflow.DoubleClique.Island

variable {n m : ℕ} {G : Network n m}

def tagIndex (gate isBlue : Bool) : Fin 4 :=
  if gate then (if isBlue then 3 else 2) else (if isBlue then 1 else 0)

def gateVertex (e : Fin G.nE) (gate : Bool) : Fin G.nV :=
  if gate then (G.edge e).2 else (G.edge e).1

def tagRoot (red : Bool → Fin n) (blue : Bool → Fin m) (gate isBlue : Bool) : Terminal n m :=
  if isBlue then .inr (blue gate) else .inl (red gate)

def oldSteps (xs : PhysicalSteps G) : List (Fin (G.nE + 4) × Fin G.nV) :=
  xs.map (fun z => (z.1.castAdd 4,z.2))

private theorem old_walk (e : Fin G.nE) (red : Bool → Fin n) (blue : Bool → Fin m)
    (xs : PhysicalSteps G) {u v} (h : G.WalksTo u xs v) :
    (tagNetwork e red blue).WalksTo u (oldSteps xs) v := by
  induction xs generalizing u with
  | nil => exact h
  | cons z xs ih =>
    refine ⟨?_,ih h.2⟩
    simpa [Network.Joins, tagNetwork, Fin.addCases_left] using h.1

private theorem append_walk {H : Network n m} (xs ys : PhysicalSteps H) {u v z}
    (a : H.WalksTo u xs v) (b : H.WalksTo v ys z) : H.WalksTo u (xs ++ ys) z := by
  induction xs generalizing u with
  | nil =>
    change u = v at a
    subst v
    exact b
  | cons x xs ih => exact ⟨a.1,ih a.2⟩

theorem joins_tag (e : Fin G.nE) (red : Bool → Fin n) (blue : Bool → Fin m)
    (g b : Bool) : (tagNetwork e red blue).Joins ((tagIndex g b).natAdd G.nE)
      (gateVertex (G := G) e g) (G.terminal (tagRoot red blue g b)) := by
  apply Or.inl
  cases g <;> cases b <;> simp [tagNetwork,tagPair,tagIndex,gateVertex,tagRoot,Fin.addCases_right]

private theorem old_ids (xs : PhysicalSteps G) :
    (oldSteps xs).map Prod.fst = (xs.map Prod.fst).map (Fin.castAdd 4) := by
  simp [oldSteps,List.map_map,Function.comp_def]

abbrev packetEdges {H : Network n m} (rs : List (Route H)) := (rs.flatMap Route.steps).map Prod.fst

abbrev cutReward {H : Network n m} (rs : List (Route H)) :=
  (rs.map (fun r => dist r.src r.dst)).sum

/-- The two walks use the original prefix/suffix unchanged, and one new tag
on each side. Normalizing the walks to proper routes preserves a sublist
of these physical edge identifiers and cannot decrease endpoint reward. -/
theorem tag_cut_at (e : Fin G.nE) (red : Bool → Fin n) (blue : Bool → Fin m)
    (s t : Terminal n m) (g b : Bool) (before after : PhysicalSteps G)
    (front : G.WalksTo (G.terminal s) before (gateVertex (G := G) e g))
    (back : G.WalksTo (gateVertex (G := G) e !g) after (G.terminal t)) :
    ∃ rs : List (Route (tagNetwork e red blue)),
      (packetEdges rs).Sublist
        ((before.map Prod.fst).map (Fin.castAdd 4) ++
          [(tagIndex g b).natAdd G.nE,(tagIndex (!g) b).natAdd G.nE] ++
          (after.map Prod.fst).map (Fin.castAdd 4)) ∧
      dist s (tagRoot red blue g b) + dist (tagRoot red blue (!g) b) t ≤ cutReward rs := by
  let tag₁ := (tagIndex g b).natAdd G.nE
  let tag₂ := (tagIndex (!g) b).natAdd G.nE
  let H := tagNetwork e red blue
  let first : PhysicalSteps H := oldSteps before ++ [(tag₁,G.terminal (tagRoot red blue g b))]
  let last : PhysicalSteps H := (tag₂,gateVertex (G := G) e (!g)) :: oldSteps after
  have firstWalk : H.WalksTo (H.terminal s) first (H.terminal (tagRoot red blue g b)) :=
    append_walk _ _ (old_walk e red blue before front) ⟨joins_tag e red blue g b,rfl⟩
  have lastWalk : H.WalksTo (H.terminal (tagRoot red blue (!g) b)) last (H.terminal t) :=
    ⟨(joins_tag e red blue (!g) b).symm,old_walk e red blue after back⟩
  obtain ⟨A,hA,scoreA⟩ := Sewing.routes_of_walk (G := tagNetwork e red blue) s (tagRoot red blue g b) first firstWalk
  obtain ⟨B,hB,scoreB⟩ := Sewing.routes_of_walk (G := tagNetwork e red blue) (tagRoot red blue (!g) b) t last lastWalk
  refine ⟨A ++ B,?_,by simpa [cutReward] using Nat.add_le_add scoreA scoreB⟩
  have sub := (hA.append hB).map Prod.fst
  simpa [packetEdges,first,last,tag₁,tag₂,List.append_assoc,old_ids] using sub

/-- Extract the unique occurrence in an original route, including its physical
orientation and the absence of that edge from both retained lists. -/
theorem tag_cut_used (e : Fin G.nE) (red : Bool → Fin n) (blue : Bool → Fin m)
    (p : Route G) (used : p.uses e = true) (b : Bool) :
    ∃ (g : Bool) (before after : PhysicalSteps G) (rs : List (Route (tagNetwork e red blue))),
      p.steps = before ++ (e,gateVertex (G := G) e (!g)) :: after ∧
      G.WalksTo (G.terminal p.src) before (gateVertex (G := G) e g) ∧
      G.WalksTo (gateVertex (G := G) e (!g)) after (G.terminal p.dst) ∧
      e ∉ before.map Prod.fst ∧ e ∉ after.map Prod.fst ∧
      (packetEdges rs).Sublist ((before.map Prod.fst).map (Fin.castAdd 4) ++
          [(tagIndex g b).natAdd G.nE,(tagIndex (!g) b).natAdd G.nE] ++
          (after.map Prod.fst).map (Fin.castAdd 4)) ∧
      dist p.src (tagRoot red blue g b) + dist (tagRoot red blue (!g) b) p.dst ≤ cutReward rs := by
  obtain ⟨a,z,u,v,split,front,join,back,ha,hz⟩ := split_used_edge p e used
  have gate : ∃ g, u = gateVertex (G := G) e g ∧ v = gateVertex (G := G) e (!g) := by
    rcases join with h|h
    · exact ⟨false,(congrArg Prod.fst h).symm,(congrArg Prod.snd h).symm⟩
    · exact ⟨true,(congrArg Prod.snd h).symm,(congrArg Prod.fst h).symm⟩
  obtain ⟨g,rfl,rfl⟩ := gate
  obtain ⟨rs,sub,val⟩ := tag_cut_at e red blue p.src p.dst g b a z front back
  exact ⟨g,a,z,rs,split,front,back,ha,hz,sub,val⟩

theorem tag_uncut (e : Fin G.nE) (red : Bool → Fin n) (blue : Bool → Fin m) (p : Route G) :
    ∃ rs : List (Route (tagNetwork e red blue)),
      (packetEdges rs).Sublist ((p.steps.map Prod.fst).map (Fin.castAdd 4)) ∧
      dist p.src p.dst ≤ cutReward rs := by
  obtain ⟨rs,sub,reward⟩ := Sewing.routes_of_walk (G := tagNetwork e red blue) p.src p.dst (oldSteps p.steps)
    (old_walk e red blue p.steps p.walksTo)
  exact ⟨rs,old_ids p.steps ▸ sub.map Prod.fst,reward⟩

end Multiflow.DoubleClique.Island
