import Multiflow.Algorithm.TightEdgePaths.DoubleCliqueFrozenWalkOptimal
import Multiflow.Algorithm.TightEdgePaths.DoubleCliqueFrozenWalkProbes
import Multiflow.Algorithm.TightEdgePaths.DoubleCliqueFrozenWalkEmitWork
import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenFragmentWork

/-! Cache each physical seam search once, join the local rows with those
stored continuations and decode the actual emitted original edge lists. -/
namespace Multiflow.DoubleClique.Island.Frozen.WalkTrace
open CutParity GeneratorAssembly
open private terminalAt from Multiflow.Optimization.SupportReduction.DoubleCliqueRawPaths
open private terms from Multiflow.Algorithm.Certificates.DoubleCliqueRawParseWork
open private ends_length findCount from Multiflow.Algorithm.TightEdgePaths.DoubleCliqueFrozenWalkProbes
variable {n m a : ℕ} {G : Network n m}

private def cachedSeams (D : Diagram G a) (seams : End a → Option (Fin G.nE × End a))
    (eq : seams=D.seam) : Diagram G a :=
  ⟨D.gate,D.inside,seams,eq ▸ D.crosses,eq ▸ D.symmetric,eq ▸ D.separate⟩

private theorem cachedSeams_eq (D : Diagram G a) (seams) (eq : seams=D.seam) :
    cachedSeams D seams eq=D := by subst seams; rfl

private def emit (D : Diagram G a)
    (terminal : ∀ p,D.seam p=none → (terminalAt G (D.gate p).val).isSome=true) :=
  let ts := terms n m
  let outputs := (ends a).map (fun p => (meteredEnd D terminal ts rfl p).val)
  ((outputs.filterMap (·.value)).map (fun r => RawPaths.render (r,1)),
    n+m+(outputs.map (·.ops)).sum)

private theorem emit_eq (A : Input G a) (ok : A.valid=true) (D : Diagram G a)
    (eq : D=A.diagram ok) (terminal) :
    (emit D terminal).1=(A.countedPaths ok).map RawPaths.render := by
  subst D
  have same (p : End a) : (meteredEnd (A.diagram ok) terminal (terms n m) rfl p).val.value=A.selectedRoute ok p :=
    (meteredEnd ..).property
  simp only [emit,List.filterMap_map,Function.comp_def,same,Input.countedPaths,List.map_map]

private theorem emit_ops (D : Diagram G a)
    (terminal : ∀ p,D.seam p=none → (terminalAt G (D.gate p).val).isSome=true) :
    (emit D terminal).2 ≤ n+m+2*a*endLimit G a (WalkMass D) := by
  let per := endLimit G a (WalkMass D)
  let fee (p : End a) := (meteredEnd D terminal (terms n m) rfl p).val.ops
  have cap (p) : fee p ≤ per := (meteredEnd ..).val.ops_le
  have total (ps : List (End a)) : (ps.map fee).sum ≤ ps.length*per := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      exact (Nat.add_le_add (cap p) ih).trans_eq (Nat.add_comm ..)
  have h := total (ends a)
  rw [ends_length] at h
  simpa only [emit,List.map_map,Function.comp_def] using Nat.add_le_add_left h (n+m)

private structure TableResult where
  rows : List RawPaths.Record
  portProbes : ℕ
  walkOps : ℕ
  fragmentOps : ℕ

structure ReaderBill (G : Network n m) where
  paths : Counts G
  portProbes : ℕ
  parseOps : ℕ
  walkOps : ℕ
  fragmentOps : ℕ

private def mateUsing (A : Input G a) (ids : End a → Option ℕ) (allEnds : List (End a)) (p : End a) :=
  match ids p with
  | none => (none,0)
  | some k =>
    if !A.paid k then (none,0) else
    match A.original k with
    | none => (none,0)
    | some e =>
      let run := findCount (fun q => q != p && ids q == some k) allEnds
      (run.1.map (e,·),run.2)

private def mateTable (A : Input G a) :=
  let keys := Vector.ofFn (fun i => (A.id (i,false),A.id (i,true)))
  let ids (p : End a) := if p.2 then keys[p.1.val].2 else keys[p.1.val].1
  let allEnds := ends a
  Vector.ofFn (fun i : Fin a => (mateUsing A ids allEnds (i,false),mateUsing A ids allEnds (i,true)))

private theorem mateTable_get (A : Input G a) (i : Fin a) :
    (mateTable A)[i.val]=(A.mateWithCount (i,false),A.mateWithCount (i,true)) := by
  let keys := Vector.ofFn (fun i => (A.id (i,false),A.id (i,true)))
  let ids (p : End a) := if p.2 then keys[p.1.val].2 else keys[p.1.val].1
  have eq : ids=A.id := by
    funext p
    rcases p with ⟨j,b⟩
    cases b <;> simp [ids,keys]
  change (Vector.ofFn fun j : Fin a => (mateUsing A ids (ends a) (j,false),mateUsing A ids (ends a) (j,true)))[i.val]=_
  simp only [Vector.getElem_ofFn,Fin.eta,eq]
  rfl

private def mapped (A : Input G a) (ok : A.valid=true) : TableResult :=
  let runs := mateTable A
  let links (p : End a) := if p.2 then runs[p.1.val].2.1 else runs[p.1.val].1.1
  have eq : links=(A.diagram ok).seam := by
    funext p
    rcases p with ⟨i,b⟩
    cases b <;> simp only [links,runs,mateTable_get,Fin.eta,Bool.false_eq_true,if_false,if_true]
    all_goals exact (A.mateWithCount_spec _).1
  let bodyTable := cacheFragments A ok
  have linkEq : links=bodyTable.diagram.seam := by rw [bodyTable.same];exact eq
  let D := cachedSeams bodyTable.diagram links linkEq
  have same : D=A.diagram ok := (cachedSeams_eq ..).trans bodyTable.same 
  have terminal p (h : D.seam p=none) : (terminalAt G (D.gate p).val).isSome=true := by
    rw [same] at h ⊢
    exact A.terminal_of_free ok p h
  let out := emit D terminal
  ⟨out.1,∑ i : Fin a, (runs[i.val].1.2+runs[i.val].2.2),out.2,bodyTable.ops⟩

private theorem mapped_rows (A : Input G a) (ok : A.valid=true) :
    (mapped A ok).rows=(A.countedPaths ok).map RawPaths.render :=
  emit_eq A ok _ ((cachedSeams_eq ..).trans (cacheFragments A ok).same) _

private theorem mapped_ops (A : Input G a) (ok : A.valid=true) : (mapped A ok).portProbes ≤ a*(4*a) := by
  simp only [mapped,mateTable_get,Fin.eta]
  have one (i : Fin a) : (A.mateWithCount (i,false)).2+(A.mateWithCount (i,true)).2 ≤ 4*a := by
    have red := (A.mateWithCount_spec (i,false)).2
    have blue := (A.mateWithCount_spec (i,true)).2
    omega
  simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => one i)

private theorem mapped_walk (A : Input G a) (ok : A.valid=true) :
    (mapped A ok).walkOps ≤ n+m+2*a*endLimit G a (WalkMass (A.diagram ok)) := by
  have eq (D : Diagram G a) (same : D=A.diagram ok)
      (term : ∀ p,D.seam p=none → (terminalAt G (D.gate p).val).isSome=true) :
      (emit D term).2 ≤ n+m+2*a*endLimit G a (WalkMass (A.diagram ok)) := by
    subst D;exact emit_ops _ _
  exact eq _ ((cachedSeams_eq ..).trans (cacheFragments A ok).same) _

private def readCached (A : Input G a) (ok : A.valid=true) : ReaderBill G :=
  let table := mapped A ok
  let parsed := RawParseWork.parseWithWork G table.rows
  ⟨parsed.value.getD [],table.portProbes,parsed.ops,table.walkOps,table.fragmentOps⟩

private theorem parsed_rows (A : Input G a) (ok : A.valid=true) :
    RawPaths.parse G (mapped A ok).rows = some (A.countedPaths ok) := by
  rw [mapped_rows]
  have h := A.runAll_parse ok
  simpa only [A.runAll_render ok,Option.bind_some] using h

private theorem readCached_paths (A : Input G a) (ok : A.valid=true) :
    (readCached A ok).paths=A.countedPaths ok := by
  simp only [readCached,(RawParseWork.parse_spec G _).1,parsed_rows,Option.getD_some]

private theorem readCached_work (A : Input G a) (ok : A.valid=true) (rows : a≤2*G.nE) :
    (readCached A ok).portProbes ≤ 16*G.nE^2 ∧
    (readCached A ok).parseOps ≤ 73*(2+G.nV+G.nE)^3 := by
  constructor
  · apply (mapped_ops A ok).trans
    have h := Nat.mul_le_mul rows (Nat.mul_le_mul_left 4 rows)
    nlinarith only [h]
  · have span : (mapped A ok).rows.length ≤ 4*G.nE := by
      rw [mapped_rows,List.length_map]
      unfold Input.countedPaths
      rw [List.length_map]
      have size := List.length_filterMap_le (A.selectedRoute ok) (ends a)
      rw [ends_length] at size
      omega
    exact RawParseWork.parse_on_grid G (K:=4) (parsed_rows A ok) span

private theorem readCached_parseOps (A : Input G a) (ok : A.valid=true) (rows : a≤2*G.nE) :
    (readCached A ok).parseOps≤G.nV+(4*G.nE)*(18*(G.nV+1)^2) := by
  apply (RawParseWork.parse_accepted G (parsed_rows A ok)).trans
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_right
  rw [mapped_rows,List.length_map]
  unfold Input.countedPaths
  rw [List.length_map]
  have size := List.length_filterMap_le (A.selectedRoute ok) (ends a)
  rw [ends_length] at size
  omega

private def cacheInput (A : Input G a) : Input G a :=
  let raw := Vector.ofFn A.rows
  let gates := Vector.ofFn fun i : Fin a => (A.gate (i,false),A.gate (i,true))
  ⟨fun i => raw[i.val],fun p => if p.2 then gates[p.1.val].2 else gates[p.1.val].1,A.original,A.paid⟩

private theorem cacheInput_eq (A : Input G a) : cacheInput A=A := by
  rcases A with ⟨raw,gates,orig,paid⟩
  unfold cacheInput
  dsimp only
  congr 1
  · funext i; simp
  · funext p; rcases p with ⟨i,b⟩; cases b <;> simp

/-- The raw table and gates are indexed once before seam lookup. Every
local endpoint is searched once, all subsequent continuations are vector
accesses, and the path decoder uses the very records returned by the trace. -/
def readMetered (A : Input G a) (ok : A.valid=true) : ReaderBill G :=
  readCached (cacheInput A) (by rw [cacheInput_eq];exact ok)

theorem readMetered_paths (A : Input G a) (ok : A.valid=true) :
    (readMetered A ok).paths=A.countedPaths ok := by
  have identical (C : Input G a) (eq : C=A) (valid : C.valid=true) :
      C.countedPaths valid=A.countedPaths ok := by subst C; rfl
  exact (readCached_paths _ _).trans (identical _ (cacheInput_eq A) _)

theorem readMetered_work (A : Input G a) (ok : A.valid=true) (rows : a≤2*G.nE) :
    (readMetered A ok).portProbes ≤ 16*G.nE^2 ∧
    (readMetered A ok).parseOps ≤ 73*(2+G.nV+G.nE)^3 :=
  readCached_work _ _ rows

theorem readMetered_parseOps (A : Input G a) (ok : A.valid=true) (rows : a≤2*G.nE) :
    (readMetered A ok).parseOps≤G.nV+(4*G.nE)*(18*(G.nV+1)^2) :=
  readCached_parseOps _ _ rows

def fragmentLimit (G : Network n m) := 84*G.nE

private theorem readCached_fragmentOps (A : Input G a) (ok : A.valid=true) (rows : a≤2*G.nE)
    (mass : WalkMass (A.diagram ok)≤4*G.nE) : (readCached A ok).fragmentOps ≤ fragmentLimit G :=
by
  apply (cacheFragments A ok).bound.trans
  unfold fragmentLimit
  omega

theorem readMetered_fragmentOps (A : Input G a) (ok : A.valid=true) (rows : a≤2*G.nE)
    (mass : WalkMass (A.diagram ok)≤4*G.nE) : (readMetered A ok).fragmentOps ≤ fragmentLimit G := by
  have run (C : Input G a) (eq : C=A) (valid : C.valid=true) : (readCached C valid).fragmentOps≤fragmentLimit G := by
    subst C;exact readCached_fragmentOps A _ rows mass
  exact run _ (cacheInput_eq A) _

def walkLimit (G : Network n m) := n+m+4*G.nE*endLimit G (2*G.nE) (4*G.nE)

private theorem readCached_walkOps (A : Input G a) (ok : A.valid=true) (rows : a≤2*G.nE)
    (mass : WalkMass (A.diagram ok)≤4*G.nE) : (readCached A ok).walkOps ≤ walkLimit G := by
  apply (mapped_walk A ok).trans
  apply Nat.add_le_add_left
  exact Nat.mul_le_mul (by omega) (Nat.add_le_add (Nat.add_le_add_left rows _) (Nat.mul_le_mul_left _ mass))

theorem readMetered_walkOps (A : Input G a) (ok : A.valid=true) (rows : a≤2*G.nE)
    (mass : WalkMass (A.diagram ok)≤4*G.nE) : (readMetered A ok).walkOps ≤ walkLimit G := by
  have run (C : Input G a) (eq : C=A) (valid : C.valid=true) : (readCached C valid).walkOps≤walkLimit G := by
    subst C;exact readCached_walkOps A _ rows mass
  exact run _ (cacheInput_eq A) _

end Multiflow.DoubleClique.Island.Frozen.WalkTrace

namespace Multiflow.DoubleClique.Island.Frozen
open WalkTrace
open private packetReport from Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenTranscript
open private acceptedIndex from Multiflow.Algorithm.TightEdgePaths.DoubleCliqueFrozenWalkOptimal
variable {n m : ℕ}

theorem readerFees (B : Instance n m) (dual : PinnedDuality B.G) {fallback : Terminal n m}
    (T : (U : CutParity.Component B.G B.c) → Block B U fallback)
    (reports : (U : CutParity.Component B.G B.c) → Report (T U).graph)
    (accepted : ∀ U,(reports U).check (T U).caps=true) (nd : NoSleeves.NoDirect B.c) :
    let A := rowsInput B fun U => (reports U).rows
    let r := readMetered A (reportInput_valid B dual T reports accepted)
    r.portProbes ≤ 16*B.G.nE^2 ∧ r.parseOps ≤ 73*(2+B.G.nV+B.G.nE)^3 := by
  apply readMetered_work
  let p := packetReport B dual T reports accepted
  have size := expanded_rows_capacity B p.D (acceptedIndex B T reports accepted) p.atoms p.sat nd
  simpa only [B.one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] using size

theorem readerParseFees (B : Instance n m) (dual : PinnedDuality B.G) {fallback : Terminal n m}
    (T : (U : CutParity.Component B.G B.c) → Block B U fallback)
    (reports : (U : CutParity.Component B.G B.c) → Report (T U).graph)
    (accepted : ∀ U,(reports U).check (T U).caps=true) (nd : NoSleeves.NoDirect B.c) :
    let A := rowsInput B fun U => (reports U).rows
    (readMetered A (reportInput_valid B dual T reports accepted)).parseOps≤
      B.G.nV+(4*B.G.nE)*(18*(B.G.nV+1)^2) := by
  apply readMetered_parseOps
  let p := packetReport B dual T reports accepted
  have size := expanded_rows_capacity B p.D (acceptedIndex B T reports accepted) p.atoms p.sat nd
  simpa only [B.one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] using size

theorem readerWalkFees (B : Instance n m) (dual : PinnedDuality B.G) {fallback : Terminal n m}
    (T : (U : CutParity.Component B.G B.c) → Block B U fallback)
    (reports : (U : CutParity.Component B.G B.c) → Report (T U).graph)
    (accepted : ∀ U,(reports U).check (T U).caps=true) (nd : NoSleeves.NoDirect B.c) :
    let A := rowsInput B fun U => (reports U).rows
    (readMetered A (reportInput_valid B dual T reports accepted)).walkOps≤walkLimit B.G := by
  apply readMetered_walkOps _ _ _ (rowsInput_mass B dual T reports accepted nd)
  let p := packetReport B dual T reports accepted
  have size := expanded_rows_capacity B p.D (acceptedIndex B T reports accepted) p.atoms p.sat nd
  simpa only [B.one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] using size

theorem readerFragmentFees (B : Instance n m) (dual : PinnedDuality B.G) {fallback : Terminal n m}
    (T : (U : CutParity.Component B.G B.c) → Block B U fallback)
    (reports : (U : CutParity.Component B.G B.c) → Report (T U).graph)
    (accepted : ∀ U,(reports U).check (T U).caps=true) (nd : NoSleeves.NoDirect B.c) :
    let A := rowsInput B fun U => (reports U).rows
    (readMetered A (reportInput_valid B dual T reports accepted)).fragmentOps≤fragmentLimit B.G := by
  apply readMetered_fragmentOps _ _ _ (rowsInput_mass B dual T reports accepted nd)
  let p := packetReport B dual T reports accepted
  have size := expanded_rows_capacity B p.D (acceptedIndex B T reports accepted) p.atoms p.sat nd
  simpa only [B.one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] using size

end Multiflow.DoubleClique.Island.Frozen
