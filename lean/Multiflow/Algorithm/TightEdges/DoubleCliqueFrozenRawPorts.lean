import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenTranscript

/-! Locate the uniquely matched atom directly in an accepted serialized
local report. Both input and output use ordinary natural-number indices. -/
namespace Multiflow.DoubleClique.Island.Frozen

open CutParity CutParity.Recovery LocalStocks PortGeometry GeneratorAssembly
open private good from Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenSewing
variable {n m : ℕ} {G : Network n m}

def expandRows (rs : List RawPaths.Record) : List RawPaths.Record :=
  rs.flatMap fun r => List.replicate r.units {r with units := 1}

private theorem renderCopies (ps : Counts G) :
    (unitRows ps).map RawPaths.render = expandRows (ps.map RawPaths.render) := by
  induction ps with
  | nil => rfl
  | cons z ps ih =>
    simpa [unitRows,expandRows,RawPaths.render,List.flatMap_cons] using
      congrArg (List.replicate z.2 (RawPaths.render (z.1,1)) ++ ·) ih

/-- An index into the expanded input rows and a bit for its final end. -/
def lookupRows (rows : List RawPaths.Record) (copy : ℕ) : Option (ℕ × Bool) :=
  ((List.range rows.length).flatMap fun i => [(i,false),(i,true)]).find? fun t =>
    (rows[t.1]?.bind fun r => endpointId r t.2) == some copy

private theorem lookupRows_one {rows : List RawPaths.Record} (copy : ℕ) (i : Fin rows.length) (b : Bool)
    (hit : endpointId (rows.get i) b = some copy)
    (unique : ∀ j : Fin rows.length, ∀ d, endpointId (rows.get j) d = some copy → (j.val,d) = (i.val,b)) :
    lookupRows rows copy = some (i.val,b) := by
  unfold lookupRows
  generalize h : List.find? _ _ = result
  cases result with
  | none =>
    have mem : (i.val,b) ∈ ((List.range rows.length).flatMap fun k => [(k,false),(k,true)]) := by
      cases b <;> simp [i.isLt]
    have bad := List.find?_eq_none.mp h _ mem
    rw [List.getElem?_eq_getElem i.isLt] at bad
    simp at bad
    exact (bad hit).elim
  | some t =>
    have found := List.find?_some h
    rcases t with ⟨j,d⟩
    have lt : j < rows.length := by
      have hm := List.mem_of_find?_eq_some h
      obtain ⟨a,ha,pair⟩ := List.mem_flatMap.mp hm
      have eq : j = a := by
        rcases List.mem_cons.mp pair with first | last
        · exact congrArg Prod.fst first
        · exact congrArg Prod.fst (List.mem_singleton.mp last)
      rw [eq]
      exact List.mem_range.mp ha
    rw [List.getElem?_eq_getElem lt] at found
    congr 1
    exact unique ⟨j,lt⟩ d (by simpa using found)

variable (B : Instance n m) {fallback : Terminal n m}
variable (T : (U : Component B.G B.c) → Block B U fallback)
variable (report : (U : Component B.G B.c) → Report (T U).graph)
variable (accepted : ∀ U, (report U).check (T U).caps = true)

private theorem rebaseCopies (U : Component B.G B.c) (t : Block B U fallback) (ps : Counts t.graph) :
    (t.copies ps).map RawPaths.render = (unitRows ps).map RawPaths.render := by
  obtain ⟨s,h⟩ := U
  obtain ⟨v,ord,eq,p,q,labels,site,shape⟩ := t
  dsimp only at eq
  subst s
  rfl

private theorem copies_one (U : Component B.G B.c) (t : Block B U fallback)
    (ps : Counts t.graph) (z) (hz : z ∈ t.copies ps) : z.2 = 1 := by
  obtain ⟨s,hs⟩ := U
  obtain ⟨v,ord,eq,p,q,labels,site,shape⟩ := t
  dsimp only at eq
  subst s
  obtain ⟨r,_,cp⟩ := List.mem_flatMap.mp hz
  exact congrArg Prod.snd (List.mem_replicate.mp cp).2

include accepted

/-- The physical list fed to sewing is exactly the order of the supplied
raw rows, with the specified number of copies of each row. -/
theorem submitted_rows (U : Component B.G B.c) :
    let D := records B T (fun V => (report V).counts)
    ((D.stock U).map fun z => RawPaths.render (z.1,1)) = expandRows (report U).rows := by
  have parsed := ((report U).accepted (T U).caps (accepted U)).1
  rw [← RawPaths.parse_render _ parsed,← renderCopies]
  change (List.map (fun z => RawPaths.render (z.1,1))
    (interpret 1 ((T U).copies (report U).counts))) = _
  apply Eq.trans _ (rebaseCopies B U (T U) _)
  simp only [interpret,List.map_map]
  apply List.map_congr_left
  intro z hz
  exact congrArg RawPaths.render (Prod.ext rfl (copies_one B U (T U) _ z hz).symm)

open private endId_correct from Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenPortLookup

omit accepted in
private theorem physicalLookup (D : LocalStocks B.G B.c) (atom : D.Atomic)
    (sat : D.Saturated (pricedSleeve B.c) (fun _ => 1/2))
    (k : Key (G := B.G) (pricedSleeve B.c)) (s : Bool)
    (a : D.Fiber (pricedSleeve B.c) (good B) k s) :
    let F := D.stock (region (pricedSleeve B.c) (good B) k s)
    lookupRows (F.map fun z => RawPaths.render (z.1,1)) (copyId B.G k.val).val =
      some (a.1.val,a.2.val) := by
  let F := D.stock (region (pricedSleeve B.c) (good B) k s)
  let rows := F.map fun z => RawPaths.render (z.1,1)
  have len : rows.length = F.length := List.length_map _
  have ident (i : Fin rows.length) : rows.get i = RawPaths.render ((F.get (i.cast len)).1,1) := by
    simp [rows,List.get_eq_getElem]
  apply lookupRows_one _ (a.1.cast len.symm) a.2.val
  · rw [ident,endId_correct]
    exact congrArg (fun key => some (copyId B.G key).val) a.2.property
  · intro j b hit
    rw [ident,endId_correct] at hit
    have key := (copyId B.G).injective (Fin.ext (Option.some.inj hit))
    let entry : D.Fiber (pricedSleeve B.c) (good B) k s := ⟨j.cast len,b,key⟩
    have same := (Fintype.card_le_one_iff.mp (fiber_card_one B D atom sat k s).le) entry a
    exact congrArg (fun v : D.Fiber (pricedSleeve B.c) (good B) k s => (v.1.val,v.2.val)) same

/-- Parse-free physical port lookup on only the original submitted numbers.
The answer identifies the same opposite endpoint used by the sewn journey. -/
theorem submitted_mate (dual : PinnedDuality B.G) (k : Key (G := B.G) (pricedSleeve B.c))
    (a : (records B T (fun U => (report U).counts)).Fiber (pricedSleeve B.c) (good B) k false) :
    let D := records B T (fun U => (report U).counts)
    let V := region (pricedSleeve B.c) (good B) k true
    let valid := records_valid B T (fun U => (report U).counts) dual
      (fun U => ((report U).accepted (T U).caps (accepted U)).2)
    let mate := D.atomMates (good := good B) valid.1 valid.2.1 ⟨k,a⟩
    lookupRows (expandRows (report V).rows) (copyId B.G k.val).val = some (mate.2.1.val,mate.2.2.val) := by
  dsimp only
  rw [← submitted_rows B T report accepted]
  let D := records B T (fun U => (report U).counts)
  have facts := records_valid B T (fun U => (report U).counts) dual
    (fun U => ((report U).accepted (T U).caps (accepted U)).2)
  let mate := D.atomMates (good := good B) facts.1 facts.2.1 ⟨k,a⟩
  exact physicalLookup B D facts.1 facts.2.1 k true mate.2

end Multiflow.DoubleClique.Island.Frozen
