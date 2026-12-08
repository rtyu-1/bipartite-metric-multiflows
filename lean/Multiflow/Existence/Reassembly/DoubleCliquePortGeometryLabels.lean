import Multiflow.Existence.Reassembly.DoubleCliquePortGeometryCross
import Multiflow.Existence.Reassembly.DoubleCliquePortGeometrySewing
import Multiflow.Algorithm.PathRecovery.DoubleCliqueLocalRestrictionStock

/-! Boundary labels on copies of actual physical edges. Private terminal
arms take their terminal's color on both copies. Sleeves use the copy's
color. -/
namespace Multiflow.DoubleClique.Island.PortGeometry

open CutParity.Restriction
variable {n m : ℕ} {G : Network n m}

noncomputable def pricedSleeve (c : Fin G.nE → ℕ) (e : Fin G.nE) : Bool := by
  classical
  exact decide (0 < cutLength c e ∧ CutParity.Ordinary G (G.edge e).1 ∧ CutParity.Ordinary G (G.edge e).2)

/-- On a crossing edge return the inside endpoint first. -/
def gates (U : Finset (Fin G.nV)) (e : Fin G.nE) : Fin G.nV × Fin G.nV :=
  if (G.edge e).1 ∈ U then G.edge e else (G.edge e).swap

theorem gates_of_crossing (U : Finset (Fin G.nV)) {e u v}
    (adj : G.Joins e u v) (hu : u ∈ U) (hv : v ∉ U) : gates U e = (u,v) := by
  rcases adj with h|h <;> simp [gates,h,hu,hv]

noncomputable def actualColor (G : Network n m) (v : Fin G.nV) (b : Bool) : Bool := by
  classical
  exact if h : ∃ t, v = G.terminal t then terminalBlue h.choose else !b

theorem actualColor_terminal (s : Terminal n m) (b : Bool) :
    actualColor G (G.terminal s) b = terminalBlue s := by
  classical
  unfold actualColor
  split
  next h => rw [← G.terminal_injective h.choose_spec]
  next h => exact (h ⟨s,rfl⟩).elim

theorem actualColor_ordinary {u : Fin G.nV} (h : CutParity.Ordinary G u) (b : Bool) :
    actualColor G u b = !b := by
  classical
  simp [actualColor,show ¬∃ t, u = G.terminal t from fun ⟨t,eq⟩ => h t eq]

private theorem endpoint_mem {u v : Fin G.nV} (xs : PhysicalSteps G) (walk : G.WalksTo u xs v)
    (ne : xs ≠ []) : v ∈ xs.map Prod.snd := by
  induction xs generalizing u with
  | nil => contradiction
  | cons z xs ih =>
    cases xs with
    | nil => exact List.mem_cons.mpr (Or.inl walk.2.symm)
    | cons y ys => exact List.mem_cons.mpr (Or.inr (ih walk.2 (by simp)))

theorem ordinary_interior (r : Route G) {pre post : PhysicalSteps G} {z u}
    (shape : r.steps = pre ++ z::post) (nonempty : pre ≠ [])
    (walk : G.WalksTo (G.terminal r.src) pre u) : CutParity.Ordinary G u := by
  apply r.interior
  rw [shape,List.map_append,List.map_cons,List.dropLast_append_cons]
  exact List.mem_append_left _ (endpoint_mem pre walk nonempty)

private theorem walk_cat {u v w : Fin G.nV} {xs ys : PhysicalSteps G}
    (h : G.WalksTo u xs v) (j : G.WalksTo v ys w) : G.WalksTo u (xs ++ ys) w := by
  induction xs generalizing u with
  | nil => exact h ▸ j
  | cons z zs ih => exact ⟨h.1,ih h.2⟩

theorem visit_outsides (U : Finset (Fin G.nV)) (ordinary : ∀ t, G.terminal t ∉ U)
    (r : Route G) (v : Visit G U) (hv : v ∈ routesVisits U ordinary r) :
    (v.src = G.terminal r.src ∨ CutParity.Ordinary G v.src) ∧
    (v.dst = G.terminal r.dst ∨ CutParity.Ordinary G v.dst) := by
  obtain ⟨pre,post,full,first,last⟩ := visits_occur U ordinary r v hv
  constructor
  · cases pre with
    | nil => exact Or.inl first.symm
    | cons z zs =>
      apply Or.inr
      exact ordinary_interior r (pre := z::zs) (by simpa [Visit.steps,List.append_assoc] using full)
        (by simp) first
  · cases post with
    | nil => exact Or.inl last
    | cons z zs =>
      apply Or.inr
      exact ordinary_interior r full (by simp [Visit.steps]) (walk_cat first v.walks)

private theorem sleeve_of_ordinary {c : Fin G.nE → ℕ} {e u v}
    (adj : G.Joins e u v) (hp : 0 < cutLength c e) (hu : CutParity.Ordinary G u)
    (hv : CutParity.Ordinary G v) : pricedSleeve c e = true := by
  classical
  rcases adj with h|h <;> simp [pricedSleeve,h,hp,hu,hv]

/-- For a same-color visit both effective colors recover the original color,
regardless of the assignment to the two physical copies of a terminal arm. -/
theorem visit_colors (c : Fin G.nE → ℕ) (dual : PinnedDuality G) (base : Fin G.nV)
    (ordinary : ∀ t, G.terminal t ∉ CutParity.zeroComponent G c base)
    (core : ∀ x, CutParity.Ordinary G x → ∀ f ∈ minimizers G c, CoreSite (f.val x))
    (r : Route G) (same : dist r.src r.dst = 2) (v : Visit G (CutParity.zeroComponent G c base))
    (hv : v ∈ routesVisits _ ordinary r) (d : Bool) :
    let copy := assignment (pricedSleeve c) (fun p => !terminalBlue p.src) d r
    actualColor G v.src (copy v.enter) = terminalBlue r.src ∧
    actualColor G v.dst (copy v.leave) = terminalBlue r.src := by
  have oa := CutParity.zeroComponent_ordinary G c v.a.property
  have ob := CutParity.zeroComponent_ordinary G c v.b.property
  have pin := boundary_positive c dual v.entered.symm v.a.property v.src_out (core _ oa)
  have pout := boundary_positive c dual v.left v.b.property v.dst_out (core _ ob)
  obtain ⟨left,right⟩ := visit_outsides _ ordinary r v hv
  have blue : terminalBlue r.dst = terminalBlue r.src := by
    generalize hs : r.src = s at same ⊢
    generalize ht : r.dst = t at same ⊢
    cases s <;> cases t <;> simp_all [dist,terminalBlue]
  constructor
  · rcases left with eq | ord
    · rw [eq,actualColor_terminal]
    · simp [actualColor_ordinary ord,assignment,sleeve_of_ordinary v.entered pin ord oa]
  · rcases right with eq | ord
    · rw [eq,actualColor_terminal,blue]
    · simp [actualColor_ordinary ord,assignment,sleeve_of_ordinary v.left pout ob ord]

def roleRoot {T : Type} (fallback : T) : Option (PortRole T) → T
  | some (.toward s) | some (.away s) | some (.neutral s) => s
  | none => fallback

noncomputable def centerLabel (c : Fin G.nE → ℕ) (U : Finset (Fin G.nV)) (fallback : Terminal n m)
    (e : Fin G.nE) (b : Bool) : Terminal n m :=
  let ends := gates U e
  roleRoot fallback (role c (actualColor G ends.2 b) ends.1 ends.2)

def bankTerminal (blue toward : Bool) : Terminal 2 2 :=
  if blue then .inr (if toward then 0 else 1) else .inl (if toward then 0 else 1)

noncomputable def pooledLabel (c : Fin G.nE → ℕ) (U : Finset (Fin G.nV)) (a : Fin n) (d : Fin m)
    (e : Fin G.nE) (copy : Bool) : Terminal 2 2 := by
  classical
  let ends := gates U e
  let b := actualColor G ends.2 copy
  exact bankTerminal b (decide (towardOwner c (owner b a d) ends.1 ends.2))

noncomputable def pooledSite (c : Fin G.nE → ℕ) (base : Fin G.nV) (a : Fin n) (d : Fin m) :
    Site 2 2 := by
  classical
  exact if ∀ f ∈ minimizers G c, f.val base = .midpoint a d then .midpoint 0 0 else .center

end Multiflow.DoubleClique.Island.PortGeometry
