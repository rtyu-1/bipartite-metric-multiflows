import Multiflow.Existence.Splitting.DoubleCliqueFourValentWiring

/-! Read a walk through a replacement graph in its input order. A table
indexed by replacement edges identifies each surviving physical edge.
Only edges whose ends project to the same vertex may be discarded. -/
namespace Multiflow.DoubleClique.FourValent.Wiring

variable {n m : ℕ} {G H : Network n m} {c : Fin G.nE → ℕ} {d : Fin H.nE → ℕ}
variable (D : Wiring G H c d)

structure Decoder where
  edge : Fin H.nE → Option (Fin G.nE)
  miss : ∀ f, edge f = none → D.down (H.edge f).1 = D.down (H.edge f).2
  hit : ∀ f e, edge f = some e →
    D.external e = f ∧ G.Joins e (D.down (H.edge f).1) (D.down (H.edge f).2)

private abbrev Table (G H : Network n m) := Vector (Option (Fin G.nE)) H.nE

private abbrev Fits (f : Fin H.nE) (e : Fin G.nE) :=
  G.edge e = (D.down (H.edge f).1,D.down (H.edge f).2) ∨
  G.edge e = (D.down (H.edge f).2,D.down (H.edge f).1)

private def insert (table : Table G H) (e : Fin G.nE) : Table G H :=
  let f := D.external e
  if D.Fits f e then table.set f.val (some e) f.isLt else table

private theorem insert_get (table : Table G H) (e : Fin G.nE) (f : Fin H.nE) :
    (insert D table e)[f.val] =
      if D.external e = f ∧ D.Fits f e then some e else table[f.val] := by
  by_cases eq : D.external e = f
  · subst f
    by_cases good : D.Fits (D.external e) e <;> simp [insert,good]
  · have diff : (D.external e).val ≠ f.val := fun h => eq (Fin.ext h)
    by_cases good : D.Fits (D.external e) e <;> simp [insert,good,eq,Vector.getElem_set_ne _ _ diff]

private theorem indexed (es : List (Fin G.nE)) (table : Table G H) (f : Fin H.nE)
    (ok : ∀ e, table[f.val] = some e → D.external e = f ∧ D.Fits f e) :
    (∀ e, (es.foldl (insert D) table)[f.val] = some e → D.external e = f ∧ D.Fits f e) ∧
    ((es.foldl (insert D) table)[f.val] = none →
      table[f.val] = none ∧ ∀ e ∈ es, ¬ (D.external e = f ∧ D.Fits f e)) := by
  induction es generalizing table with
  | nil => exact ⟨ok,fun clear => ⟨clear,by simp⟩⟩
  | cons head tail ih =>
    have next (e) (h : (insert D table head)[f.val] = some e) : D.external e = f ∧ D.Fits f e := by
      rw [insert_get] at h
      split at h
      · cases Option.some.inj h; assumption
      · exact ok e h
    obtain ⟨valid,absent⟩ := ih (insert D table head) next
    refine ⟨valid,fun missing => ?_⟩
    obtain ⟨first,rest⟩ := absent missing
    rw [insert_get] at first
    split at first
    · contradiction
    · exact ⟨first,fun e mem => (List.mem_cons.mp mem).elim (fun eq => eq ▸ by assumption) (rest e)⟩

/-- Construct one table for an arbitrary wiring in one pass over the old
edges. Several old IDs can have the same external ID: only an edge with
the correct projected endpoints can occupy its table entry. -/
def decoder : Decoder D :=
  let es := List.finRange G.nE
  let empty : Table G H := Vector.replicate H.nE none
  let table := es.foldl (insert D) empty
  have correct (f : Fin H.nE) := indexed D es empty f (by simp [empty])
  ⟨fun f => table[f.val],fun f h => by
    rcases D.collapsed f with collapsed|⟨e,he,link⟩
    · exact collapsed
    · exact ((correct f).2 h |>.2 e (List.mem_finRange e) ⟨he,link⟩).elim,
    fun f => (correct f).1⟩

def downSteps (C : Decoder D) (xs : List (Fin H.nE × Fin H.nV)) : List (Fin G.nE × Fin G.nV) :=
  xs.filterMap fun z => (C.edge z.1).map fun e => (e,D.down z.2)

theorem downSteps_walk (C : Decoder D) {u v : Fin H.nV} {xs : List (Fin H.nE × Fin H.nV)}
    (hw : H.WalksTo u xs v) : G.WalksTo (D.down u) (D.downSteps C xs) (D.down v) := by
  induction xs generalizing u with
  | nil => exact congrArg D.down hw
  | cons z xs ih =>
    obtain ⟨f,w⟩ := z
    obtain ⟨joins,rest⟩ := hw
    have tail := ih rest
    cases h : C.edge f with
    | none =>
      have same := C.miss f h
      have eq : D.down u = D.down w := by
        rcases joins with left|right
        · simpa only [left] using same
        · simpa only [right] using same.symm
      simpa [downSteps,h,eq] using tail
    | some e =>
      have link := (C.hit f e h).2
      have step : G.Joins e (D.down u) (D.down w) := by
        rcases joins with left|right
        · simpa only [left] using link
        · simpa only [right] using link.symm
      simpa [downSteps,h,Network.WalksTo] using And.intro step tail

theorem downSteps_edges (C : Decoder D) (xs : List (Fin H.nE × Fin H.nV)) :
    ((D.downSteps C xs).map (fun z => D.external z.1)).Sublist (xs.map Prod.fst) := by
  induction xs with
  | nil => exact List.Sublist.refl _
  | cons z xs ih =>
    cases h : C.edge z.1 with
    | none => simpa [downSteps,h] using ih.cons z.1
    | some e => simpa [downSteps,h,(C.hit _ _ h).1] using ih.cons₂ z.1

theorem downSteps_vertices (C : Decoder D) (xs : List (Fin H.nE × Fin H.nV)) :
    ((D.downSteps C xs).map Prod.snd).Sublist (xs.map (fun z => D.down z.2)) := by
  induction xs with
  | nil => exact List.Sublist.refl _
  | cons z xs ih =>
    cases h : C.edge z.1 with
    | none => simpa [downSteps,h] using ih.cons (D.down z.2)
    | some e => simpa [downSteps,h] using ih.cons₂ (D.down z.2)

end Multiflow.DoubleClique.FourValent.Wiring
