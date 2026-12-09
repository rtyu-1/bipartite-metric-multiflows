import Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueGeneratorAssembly

/-! Read the original vertex and edge numbers in a double-clique path
certificate. Edge directions are inferred by walking from the reported
source. A path is returned only after checking simplicity, both terminals,
all interior vertices, and the positive grid-unit count. -/
namespace Multiflow.DoubleClique.RawPaths

open GeneratorAssembly
variable {n m : ℕ} {G : Network n m}

@[ext] structure Record where
  src : Nat
  dst : Nat
  units : Nat
  edges : List Nat
  deriving DecidableEq, Repr

def render (p : Route G × ℕ) : Record :=
  ⟨(G.terminal p.1.src).val, (G.terminal p.1.dst).val, p.2,
    p.1.steps.map (fun step => step.1.val)⟩

private def terminalAt (G : Network n m) (id : Nat) :
    Option {t : Terminal n m // (G.terminal t).val = id} :=
  let terminals := (List.finRange n).map Sum.inl ++ (List.finRange m).map Sum.inr
  terminals.findSome? (fun t => if h : (G.terminal t).val = id then some ⟨t,h⟩ else none)

private structure Trace (G : Network n m) (start : Fin G.nV) (ids : List Nat) where
  finish : Fin G.nV
  steps : List (Fin G.nE × Fin G.nV)
  walks : G.WalksTo start steps finish
  numbers : steps.map (fun step => step.1.val) = ids

private def nextVertex (G : Network n m) (u : Fin G.nV) (e : Fin G.nE) :
    Option {v : Fin G.nV // G.Joins e u v} :=
  if hu : (G.edge e).1 = u then
    some ⟨(G.edge e).2, Or.inl (by rw [← hu])⟩
  else if hv : (G.edge e).2 = u then
    some ⟨(G.edge e).1, Or.inr (by rw [← hv])⟩
  else none

private def trace (G : Network n m) (u : Fin G.nV) :
    (ids : List Nat) → Option (Trace G u ids)
  | [] => some ⟨u, [], rfl, rfl⟩
  | i :: ids => do
    if h : i < G.nE then
      let e : Fin G.nE := ⟨i,h⟩
      let v ← nextVertex G u e
      let tail ← trace G v.val ids
      return ⟨tail.finish, (e,v.val)::tail.steps, ⟨v.property, tail.walks⟩, by
        simp only [List.map_cons, tail.numbers, e]⟩
    else none

/-- Each successful row carries the proof that its path renders back to
exactly the same physical vertex IDs, edge IDs and multiplicity. -/
def read (G : Network n m) (row : Record) :
    Option {p : Route G × ℕ // render p = row} := do
  if row.units = 0 then none else
  let s ← terminalAt G row.src
  let t ← terminalAt G row.dst
  if diff : s.val ≠ t.val then
    let path ← trace G (G.terminal s.val) row.edges
    if dest : path.finish = G.terminal t.val then
      if simple : (G.terminal s.val :: path.steps.map Prod.snd).Nodup then
        if inner : ∀ v ∈ (path.steps.map Prod.snd).dropLast, ∀ r : Terminal n m, v ≠ G.terminal r then
          let p : Route G := ⟨s.val,t.val,diff,path.steps,dest ▸ path.walks,simple,inner⟩
          return ⟨(p,row.units), Record.ext s.property t.property rfl path.numbers⟩
        else none
      else none
    else none
  else none

def parse (G : Network n m) : List Record → Option (Counts G)
  | [] => some []
  | row :: rest => do
    let p ← read G row
    let ps ← parse G rest
    return p.val :: ps

theorem parse_render (rows : List Record) {ps : Counts G} (ok : parse G rows = some ps) :
    ps.map render = rows := by
  induction rows generalizing ps with
  | nil =>
    simp [parse] at ok
    subst ps
    rfl
  | cons row rest ih =>
    cases hr : read G row with
    | none => simp [parse, hr] at ok
    | some p =>
      cases hs : parse G rest with
      | none => simp [parse, hr, hs] at ok
      | some qs =>
        simp [parse, hr, hs] at ok
        subst ps
        simp [p.property, ih hs]

private theorem terminalAt_root (G : Network n m) (t : Terminal n m) :
    terminalAt G (G.terminal t).val = some ⟨t,rfl⟩ := by
  cases h : terminalAt G (G.terminal t).val with
  | none =>
    unfold terminalAt at h
    have mem : t ∈ ((List.finRange n).map Sum.inl ++ (List.finRange m).map Sum.inr) := by
      cases t <;> simp [List.finRange]
    have missing := List.findSome?_eq_none_iff.mp h t mem
    simp at missing
  | some r =>
    congr 1
    apply Subtype.ext
    exact G.terminal_injective (Fin.ext r.property)

private theorem nextVertex_walk (G : Network n m) (u v : Fin G.nV) (e : Fin G.nE)
    (join : G.Joins e u v) :
    nextVertex G u e = some ⟨v,join⟩ := by
  rcases join with forward | backward
  · simp [nextVertex, forward]
  · by_cases same : u = v
    · subst v; simp [nextVertex, backward]
    · simp [nextVertex, backward, Ne.symm same]

private theorem trace_walk (G : Network n m) (u v : Fin G.nV)
    (steps : List (Fin G.nE × Fin G.nV)) (walk : G.WalksTo u steps v) :
    ∃ path, trace G u (steps.map fun s => s.1.val) = some path ∧
      path.steps = steps ∧ path.finish = v := by
  induction steps generalizing u with
  | nil =>
    change u = v at walk
    subst u
    exact ⟨_,rfl,rfl,rfl⟩
  | cons s steps ih =>
    obtain ⟨e,w⟩ := s
    obtain ⟨joins,rest⟩ := walk
    obtain ⟨tail,run,hs,hv⟩ := ih w rest
    simp only [List.map_cons, trace, dif_pos e.isLt, nextVertex_walk _ _ _ _ joins, run,
      bind, Option.bind, pure]
    exact ⟨_,rfl,by simp [hs],hv⟩

/-- Any positive grid-unit count on any valid physical route is accepted,
including paths against the edge-storage orientation. -/
theorem parse_singleton_render (p : Route G) (w : ℕ) (hw : 0 < w) :
    parse G [render (p,w)] = some [(p,w)] := by
  obtain ⟨path,run,steps,finish⟩ := trace_walk G _ _ _ p.walksTo
  have simple : (G.terminal p.src :: path.steps.map Prod.snd).Nodup := by
    rw [steps]; exact p.simple
  have inner : ∀ v ∈ (path.steps.map Prod.snd).dropLast, ∀ t, v ≠ G.terminal t := by
    rw [steps]; exact p.interior
  have ident (q : Route G) (src : q.src = p.src) (dst : q.dst = p.dst)
      (same : q.steps = p.steps) : q = p := by
    cases q; cases p; congr
  simp only [parse, read, render, if_neg (Nat.ne_of_gt hw), terminalAt_root,
    bind, Option.bind, pure, dif_pos p.distinct, run, dif_pos finish, dif_pos simple, dif_pos inner]
  congr 3
  apply ident <;> first | rfl | exact steps

theorem parse_of_render (ps : Counts G) (positive : ∀ p ∈ ps, 0 < p.2) :
    parse G (ps.map render) = some ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have hw := positive p (by simp)
    have tail := ih (fun q hq => positive q (List.mem_cons_of_mem p hq))
    have one := parse_singleton_render p.1 p.2 hw
    change parse G [render p] = some [p] at one
    cases h : read G (render p) with
    | none => simp [parse, h] at one
    | some r =>
      have same : r.val = p := by simpa [parse,h] using one
      simp [parse, h, tail, same]

def loadUnits (ps : Counts G) (e : Fin G.nE) : ℕ :=
  (ps.map fun p => if p.1.uses e then p.2 else 0).sum

def rewardUnits (ps : Counts G) : ℕ :=
  (ps.map fun p => dist p.1.src p.1.dst * p.2).sum

def checkCapacity (c : Fin G.nE → ℕ) (k : ℕ) (ps : Counts G) : Bool :=
  decide (0 < k ∧ ∀ e, loadUnits ps e ≤ k * c e)

theorem load_interpret (k : ℕ) (ps : Counts G) (e : Fin G.nE) :
    load (interpret k ps) e = (loadUnits ps e : ℝ) / k := by
  induction ps with
  | nil => simp [interpret, loadUnits, load]
  | cons p ps ih =>
    simp only [interpret, loadUnits, load, List.map_cons, List.sum_cons] at ih ⊢
    rw [Nat.cast_add, add_div, ih]
    split <;> simp

theorem value_interpret (k : ℕ) (ps : Counts G) :
    value (interpret k ps) = (rewardUnits ps : ℝ) / k := by
  induction ps with
  | nil => simp [interpret, rewardUnits, value]
  | cons p ps ih =>
    simp only [interpret, rewardUnits, value, List.map_cons, List.sum_cons] at ih ⊢
    rw [Nat.cast_add, Nat.cast_mul, add_div, ih, mul_div_assoc]

theorem checkCapacity_sound (c : Fin G.nE → ℕ) (k : ℕ) (ps : Counts G)
    (ok : checkCapacity c k ps = true) :
    Feasible G c (interpret k ps) ∧ OnGrid k (interpret k ps) := by
  obtain ⟨positive, budgets⟩ := of_decide_eq_true ok
  refine ⟨⟨nonneg_interpret k ps, fun e => ?_⟩, grid_interpret k positive ps⟩
  rw [load_interpret, div_le_iff₀ (by exact_mod_cast positive : (0:ℝ) < k), mul_comm]
  exact_mod_cast budgets e

end Multiflow.DoubleClique.RawPaths
