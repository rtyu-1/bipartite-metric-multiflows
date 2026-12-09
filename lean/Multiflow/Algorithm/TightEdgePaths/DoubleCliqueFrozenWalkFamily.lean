import Multiflow.Algorithm.TightEdgePaths.DoubleCliqueFrozenWalkReader

/-! Reversing an open fragment chain visits its other end. Use the order on
submitted row numbers and end bits to emit that chain in one orientation. -/
namespace Multiflow.DoubleClique.Island.Frozen.WalkTrace

variable {n m a : ℕ} {G : Network n m} {D : Diagram G a}

@[simp] private theorem flip_flip (p : End a) : flip (flip p) = p := by cases p; simp [flip]

namespace Chain

/-- Read the same fragments backwards, accumulating the already traversed
part behind the current atom. -/
private def backtrack {p t s : End a} (c : Chain D p t) (seen : Chain D (flip p) s) : Chain D t s :=
  match c with
  | .last _ _ => seen
  | .next (p := u) (q := v) e paired tail =>
    backtrack tail (.next (p := flip v) e (by simpa only [flip_flip] using D.symmetric _ _ _ paired) seen)

def reverse {p t : End a} (c : Chain D p t) (free : D.seam p = none) : Chain D t p :=
  backtrack c (by simpa only [flip_flip] using Chain.last (D := D) (flip p) (by simpa only [flip_flip] using free))

private theorem same_finish {p t : End a} (c : Chain D p t) {s : End a} (other : Chain D p s) : t = s := by
  induction c with
  | last p free =>
    cases other with
    | last => rfl
    | next e paired => rw [free] at paired; contradiction
  | @next p q t e paired tail ih =>
    cases other with
    | last _ free => rw [free] at paired; contradiction
    | next f joined rest =>
      rw [paired] at joined
      have eq := congrArg Prod.snd (Option.some.inj joined)
      subst_vars
      exact ih rest

private theorem finish_mem {p t : End a} (c : Chain D p t) : t.1 ∈ c.atoms := by
  induction c with
  | last => simp [atoms,flip]
  | next _ _ _ ih => exact List.mem_cons_of_mem _ ih

theorem end_ne {p t : End a} (c : Chain D p t) (distinct : c.atoms.Nodup) : t ≠ p := by
  intro h
  cases c with
  | last p _ =>
    rcases p with ⟨i,b⟩
    cases b <;> simp [flip] at h
  | next e paired tail =>
    exact (List.nodup_cons.mp distinct).1 (h ▸ tail.finish_mem)

end Chain

/-- The open ends are paired by a fixed-point-free involution. -/
def partner (D : Diagram G a) (p : {t : End a // D.seam t = none}) : {t : End a // D.seam t = none} :=
  let z := trace D p.val p.property
  ⟨z.1,z.2.val.free_end⟩

theorem partner_reverse (D : Diagram G a) (p : {t : End a // D.seam t = none}) :
    partner D (partner D p) = p := by
  let c := (trace D p.val p.property).2.val
  let d := (trace D (partner D p).val (partner D p).property).2.val
  exact Subtype.ext (d.same_finish (c.reverse p.property))

theorem partner_ne (D : Diagram G a) (p : {t : End a // D.seam t = none}) : (partner D p).val ≠ p.val :=
  (trace D p.val p.property).2.val.end_ne (trace D p.val p.property).2.property.1

def number (p : End a) := 2*p.1.val + p.2.toNat

private theorem number_injective : Function.Injective (number (a := a)) := by
  rintro ⟨i,b⟩ ⟨j,d⟩ h
  cases b <;> cases d <;> simp [number] at h ⊢ <;> omega

/-- Exactly one of the two ends is selected for this itinerary. -/
theorem one_orientation (D : Diagram G a) (p : {t : End a // D.seam t = none}) :
    (number p.val < number (partner D p).val) ↔
      ¬ (number (partner D p).val < number (partner D (partner D p)).val) := by
  rw [partner_reverse]
  have ne : number (partner D p).val ≠ number p.val := fun eq => partner_ne D p (number_injective eq)
  omega

namespace Input
variable (A : Input G a)

def select (ok : A.valid = true) (p : End a) : Option RawPaths.Record :=
  if free : A.mate p = none then
    let j := A.journey ok p free
    if number p < number j.finish then (j.emit A).map fun r => RawPaths.render (r,1) else none
  else none

/-- Read the whole submitted collection. Closed components have no open
end; an open itinerary is emitted only from its smaller end. -/
def runAll : Option (List RawPaths.Record) :=
  if ok : A.valid = true then
    some (((List.finRange a).flatMap fun i => [(i,false),(i,true)]).filterMap (A.select ok))
  else none

theorem all_rows_valid {rows : List RawPaths.Record} (ok : A.runAll = some rows) :
    ∀ row ∈ rows, ∃ p, A.run p = some row := by
  unfold runAll at ok
  split at ok <;> try contradiction
  next valid =>
    cases Option.some.inj ok
    intro row mem
    obtain ⟨p,_,sel⟩ := List.mem_filterMap.mp mem
    refine ⟨p,?_⟩
    unfold select at sel
    split at sel <;> try contradiction
    next free =>
      dsimp only at sel
      split at sel <;> try contradiction
      simpa [run,valid,free] using sel

end Input
end Multiflow.DoubleClique.Island.Frozen.WalkTrace
