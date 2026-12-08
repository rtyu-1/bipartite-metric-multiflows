import Multiflow.Algorithm.TightEdgePaths.DoubleCliqueFrozenWalk
import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenRawPorts

/-! Decode actual local path copy IDs once. Internal paid stubs are
removed from each local fragment and inserted exactly once by its seam.
A checked diagram can then be traversed from any private terminal arm. -/
namespace Multiflow.DoubleClique.RawPaths
open private trace from Multiflow.Optimization.SupportReduction.DoubleCliqueRawPaths
private abbrev traceIds {n m : ℕ} (G : Network n m) (u : Fin G.nV) (ids : List ℕ) := trace G u ids
end Multiflow.DoubleClique.RawPaths

namespace Multiflow.DoubleClique.Island.Frozen.WalkTrace

open Sewing
open private trace trace_walk terminalAt terminalAt_root Trace.finish Trace.steps Trace.walks Trace.numbers from Multiflow.Optimization.SupportReduction.DoubleCliqueRawPaths
variable {n m a : ℕ} {G : Network n m}

/-- The rows are the unit-expanded local reports in component order. The
copy dictionary maps local doubled edge IDs to the physical parent edges.
A boundary gate is either a true terminal or its component's side of a
paid sleeve. All supplied gate and seam adjacencies are checked. -/
structure Input (G : Network n m) (a : ℕ) where
  rows : Fin a → RawPaths.Record
  gate : End a → Fin G.nV
  original : ℕ → Option (Fin G.nE)
  paid : ℕ → Bool

namespace Input
variable (A : Input G a)

def id (p : End a) := endpointId (A.rows p.1) p.2

def internalIds (i : Fin a) : List ℕ :=
  let ids := (A.rows i).edges
  let initial := if (A.id (i,false)).any A.paid then ids.tail else ids
  if (A.id (i,true)).any A.paid then initial.dropLast else initial

private def ofSteps {u v : Fin G.nV} (xs : PhysicalSteps G) (h : G.WalksTo u xs v) :
    Walk G u v := by
  cases xs with
  | nil => exact h ▸ .nil u
  | cons x xs => exact .cons x.1 h.1 (ofSteps xs h.2)

private theorem ofSteps_steps {u v : Fin G.nV} (xs : PhysicalSteps G) (h : G.WalksTo u xs v) :
    (ofSteps xs h).steps = xs := by
  induction xs generalizing u with
  | nil => subst v; rfl
  | cons x xs ih => exact congrArg (x :: ·) (ih h.2)

def originalIds (i : Fin a) : Option (List ℕ) :=
  (A.internalIds i).mapM fun j => (A.original j).map Fin.val

def body (i : Fin a) : Option (Walk G (A.gate (i,false)) (A.gate (i,true))) := do
  let es ← A.originalIds i
  let t ← RawPaths.traceIds G (A.gate (i,false)) es
  if h : Trace.finish t = A.gate (i,true) then
    return (ofSteps (Trace.steps t) (Trace.walks t)).castEnd h
  else none

/-- Every decoded fragment has exactly its original internal edge IDs;
in particular the traversal inserts no replacement edge on a parallel pair. -/
theorem body_ids {i : Fin a} {w} (read : A.body i = some w) :
    ∃ es, A.originalIds i = some es ∧ w.steps.map (fun z => z.1.val) = es := by
  cases mapped : A.originalIds i with
  | none => simp [body,mapped] at read
  | some es =>
    refine ⟨es,rfl,?_⟩
    cases traced : RawPaths.traceIds G (A.gate (i,false)) es with
    | none => simp [body,mapped,traced] at read
    | some t =>
      by_cases eq : Trace.finish t = A.gate (i,true)
      · simp [body,mapped,traced,eq] at read
        rw [← read]
        have castSteps {u v z : Fin G.nV} (P : Walk G u v) (h : v = z) : (P.castEnd h).steps = P.steps := by
          subst z; rfl
        rw [castSteps,ofSteps_steps]
        exact Trace.numbers t
      · simp [body,mapped,traced,eq] at read

theorem body_some_of_walk (i : Fin a) (w : Walk G (A.gate (i,false)) (A.gate (i,true)))
    (ids : A.originalIds i = some (w.steps.map (fun z => z.1.val))) :
    (A.body i).isSome = true := by
  obtain ⟨t,h,_,dest⟩ := trace_walk G _ _ w.steps w.validSteps
  simp [body,ids,h,dest,RawPaths.traceIds]

/-- Find the distinct occurrence of the same paid copy in the submitted
rows. Free ends have no continuation. -/
def mate (p : End a) : Option (Fin G.nE × End a) := do
  let k ← A.id p
  if !A.paid k then none else
  let e ← A.original k
  let q ← ((List.finRange a).flatMap fun i => [(i,false),(i,true)]).find? fun q =>
    q != p && A.id q == some k
  return (e,q)

/-- Once a paid copy occurs on the given two opposite ends only, the
table reader returns the prescribed opposite end. -/
theorem mate_of_unique {p q : End a} {k : ℕ} {e : Fin G.nE}
    (atStart : A.id p = some k) (paid : A.paid k = true) (physical : A.original k = some e)
    (other : q ≠ p) (atEnd : A.id q = some k)
    (unique : ∀ v, v ≠ p → A.id v = some k → v = q) : A.mate p = some (e,q) := by
  let candidates := (List.finRange a).flatMap fun i => [(i,false),(i,true)]
  let f := fun v : End a => v != p && A.id v == some k
  have found : candidates.find? f = some q := by
    cases h : candidates.find? f with
    | none =>
      have mem : q ∈ candidates := by rcases q with ⟨i,b⟩; cases b <;> simp [candidates,List.finRange]
      exact False.elim (by simpa [f,other,atEnd] using List.find?_eq_none.mp h q mem)
    | some v =>
      have h' : v ≠ p ∧ A.id v = some k := by simpa [f] using List.find?_some h
      exact congrArg some (unique v h'.1 h'.2)
  simp [mate,atStart,paid,physical,candidates,f] at found ⊢
  rw [found]
  rfl

private def validPort (p : End a) : Bool :=
  match A.id p with
  | none => false
  | some k => if A.paid k then (A.mate p).isSome else
      (terminalAt G (A.gate p).val).isSome

private def validPair (p : End a) : Bool :=
  match A.mate p with
  | none => true
  | some (e,q) =>
    decide ((G.edge e = (A.gate p,A.gate q) ∨ G.edge e = (A.gate q,A.gate p)) ∧
      A.mate q = some (e,p) ∧ p ≠ q)

def valid : Bool :=
  (List.finRange a).all fun i => ((A.rows i).units == 1 && (A.body i).isSome) &&
    ([false,true].all fun b => A.validPort (i,b) && A.validPair (i,b))

theorem valid_of (unit : ∀ i, (A.rows i).units = 1) (body : ∀ i, (A.body i).isSome = true)
    (ports : ∀ p, ∃ k, A.id p = some k ∧
      (A.paid k = true → (A.mate p).isSome = true) ∧
      (A.paid k = false → ∃ s, A.gate p = G.terminal s))
    (pairs : ∀ p e q, A.mate p = some (e,q) →
      G.Joins e (A.gate p) (A.gate q) ∧ A.mate q = some (e,p) ∧ p ≠ q) : A.valid = true := by
  apply List.all_eq_true.mpr
  intro i _
  refine Bool.and_eq_true_iff.mpr ⟨by simp [unit,body], List.all_eq_true.mpr ?_⟩
  intro b _
  obtain ⟨k,visible,live,root⟩ := ports (i,b)
  apply Bool.and_eq_true_iff.mpr
  constructor
  · unfold validPort
    rw [visible]
    cases h : A.paid k with
    | true => simpa [h] using live h
    | false =>
      obtain ⟨s,eq⟩ := root h
      simp only [h,Bool.false_eq_true,if_false]
      rw [eq,terminalAt_root]
      rfl
  · unfold validPair
    cases h : A.mate (i,b) with
    | none => rfl
    | some z => exact decide_eq_true (pairs _ z.1 z.2 h)

private theorem properties (ok : A.valid = true) :
    (∀ i, (A.body i).isSome = true) ∧ ∀ p, A.validPort p = true ∧ A.validPair p = true := by
  have all := List.all_eq_true.mp ok
  refine ⟨fun i => (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (all i (List.mem_finRange i))).1).2,?_⟩
  rintro ⟨i,b⟩
  have h := (Bool.and_eq_true_iff.mp (all i (List.mem_finRange i))).2
  exact Bool.and_eq_true_iff.mp (List.all_eq_true.mp h b (by cases b <;> simp))

def diagram (ok : A.valid = true) : Diagram G a := by
  have checked := A.properties ok
  have atPair (p e q) (h : A.mate p = some (e,q)) :
      G.Joins e (A.gate p) (A.gate q) ∧ A.mate q = some (e,p) ∧ p ≠ q := by
    have s := (checked.2 p).2
    simpa [validPair,h] using s
  exact ⟨A.gate,fun i => (A.body i).get (checked.1 i),A.mate,fun p e q h => (atPair p e q h).1,
    fun p e q h => (atPair p e q h).2.1,fun p e q h => (atPair p e q h).2.2⟩

theorem terminal_of_free (ok : A.valid = true) (p : End a) (free : A.mate p = none) :
    (terminalAt G (A.gate p).val).isSome = true := by
  have h := ((A.properties ok).2 p).1
  unfold validPort at h
  split at h
  · contradiction
  · split at h
    · simp [free] at h
    · exact h

/-- The transcript walked on the original physical graph. Its beginning
and end name genuine parent terminals and the list of atom IDs is simple. -/
structure Journey (ok : A.valid = true) (start : End a) where
  finish : End a
  path : Chain (A.diagram ok) start finish
  first : Terminal n m
  last : Terminal n m
  first_at : A.gate start = G.terminal first
  last_at : A.gate finish = G.terminal last
  distinct : path.atoms.Nodup
  atMost : path.atoms.length ≤ a

def journey (ok : A.valid = true) (start : End a) (free : A.mate start = none) : A.Journey ok start := by
  let z := WalkTrace.trace (A.diagram ok) start free
  let s := (terminalAt G (A.gate start).val).get (A.terminal_of_free ok start free)
  let t := (terminalAt G (A.gate z.1).val).get (A.terminal_of_free ok z.1 z.2.val.free_end)
  exact ⟨z.1,z.2.val,s.val,t.val,(Fin.ext s.property).symm,(Fin.ext t.property).symm,z.2.property.1,z.2.property.2⟩

/-- An open chain whose terminal labels differ and whose interiors are
ordinary contributes one half-unit simple route. Routes retain their
true terminal labels and a sublist of the traversed original edge IDs. -/
def Journey.emit {ok : A.valid = true} {p : End a} (j : A.Journey ok p) : Option (Route G) :=
  if ne : j.first ≠ j.last then
    if proper : ∀ v ∈ (j.path.walk.steps.map Prod.snd).dropLast, ∀ s : Terminal n m, v ≠ G.terminal s then
      some (j.path.route (A.diagram ok) j.first j.last j.first_at j.last_at ne proper).val
    else none
  else none

theorem Journey.emit_spec {ok : A.valid = true} {p : End a} (j : A.Journey ok p) (r : Route G)
    (read : j.emit A = some r) : r.src = j.first ∧ r.dst = j.last ∧ r.steps.Sublist j.path.walk.steps := by
  unfold Journey.emit at read
  split at read <;> try contradiction
  split at read <;> try contradiction
  cases Option.some.inj read
  exact (j.path.route (A.diagram ok) _ _ _ _ _ _).property

/-- Read a single open chain from submitted physical gate and copy tables. -/
def run (p : End a) : Option RawPaths.Record :=
  if ok : A.valid = true then
    if free : A.mate p = none then
      ((A.journey ok p free).emit A).map fun r => RawPaths.render (r,1)
    else none
  else none

theorem run_spec {p : End a} {row : RawPaths.Record} (read : A.run p = some row) :
    ∃ (ok : A.valid = true) (free : A.mate p = none) (r : Route G),
      let j := A.journey ok p free
      r.src = j.first ∧ r.dst = j.last ∧ r.steps.Sublist j.path.walk.steps ∧
      j.path.atoms.Nodup ∧ j.path.atoms.length ≤ a ∧
      RawPaths.parse G [row] = some [(r,1)] := by
  unfold run at read
  split at read <;> try contradiction
  next ok =>
    split at read <;> try contradiction
    next free =>
      let j := A.journey ok p free
      obtain ⟨r,emit,eq⟩ := Option.map_eq_some_iff.mp read
      obtain ⟨hs,ht,sub⟩ := j.emit_spec A r emit
      exact ⟨ok,free,r,hs,ht,sub,j.distinct,j.atMost,eq ▸ RawPaths.parse_singleton_render r 1 (by decide)⟩

end Input
end Multiflow.DoubleClique.Island.Frozen.WalkTrace
