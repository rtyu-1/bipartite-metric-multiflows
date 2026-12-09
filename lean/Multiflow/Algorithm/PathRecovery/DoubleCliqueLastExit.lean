import Multiflow.Existence.Reassembly.DoubleCliqueSewnRoutes
import Batteries.Tactic.OpenPrivate

/-! Read a walk backwards. The first time a vertex is reached, save its
simple suffix to the destination. On later visits reuse the saved suffix.
Lists share their tails, and an indexed table remembers the visited vertices. -/
namespace Multiflow.DoubleClique.Sewing

variable {n m : ℕ} {G : Network n m}

private abbrev Steps (G : Network n m) := List (Fin G.nE × Fin G.nV)

private abbrev Valid (u v : Fin G.nV) (ys xs : Steps G) :=
  G.WalksTo u ys v ∧ (u :: ys.map Prod.snd).Nodup ∧ ys.Sublist xs

private structure Scan (G : Network n m) (u v : Fin G.nV) (xs : Steps G) where
  suffix : Steps G
  table : Vector (Option (Steps G)) G.nV
  reads : ℕ
  writes : ℕ
  current : table[u.val] = some suffix
  valid : ∀ w ys, table[w.val] = some ys → Valid w v ys xs
  unseen : ∀ w : Fin G.nV, table[w.val] = none → w ∉ u :: xs.map Prod.snd
  reads_eq : reads = xs.length
  writes_le : writes ≤ xs.length + 1

private theorem valid_cons {u v : Fin G.nV} {ys xs : Steps G} (z : Fin G.nE × Fin G.nV)
    (ok : Valid u v ys xs) : Valid u v ys (z :: xs) := ⟨ok.1,ok.2.1,ok.2.2.cons z⟩

private def scan {u v : Fin G.nV} (xs : Steps G) (hw : G.WalksTo u xs v) : Scan G u v xs :=
  List.rec (motive := fun xs => ∀ s, G.WalksTo s xs v → Scan G s v xs) (fun u hw => by
    let init := (Vector.replicate G.nV (none : Option (Steps G))).set u.val (some []) u.isLt
    refine ⟨[],init,0,1,by simp [init],?_,?_,rfl,by simp⟩
    · intro w ys found
      by_cases eq : w = u
      · subst w
        have nil : ys = [] := by simpa [init] using found.symm
        subst ys
        exact ⟨hw,by simp,.slnil⟩
      · have ne : u.val ≠ w.val := fun h => eq (Fin.ext h.symm)
        simp [init,Vector.getElem_set_ne _ _ ne] at found
    · intro w missing mem
      have eq : w = u := by simpa using mem
      subst w
      simp [init] at missing
  ) (fun z xs ih u hw => by
    let more := ih z.2 hw.2
    have old := more.valid z.2 more.suffix more.current
    cases lookup : more.table[u.val] with
    | some saved =>
      refine ⟨saved,more.table,more.reads+1,more.writes,lookup,
        fun w ys hit => valid_cons z (more.valid w ys hit),?_,?_,?_⟩
      · intro w missing mem
        rcases List.mem_cons.mp mem with rfl | tail
        · rw [lookup] at missing
          contradiction
        · exact more.unseen w missing tail
      · simp [more.reads_eq]
      · have := more.writes_le
        simp only [List.length_cons]
        omega
    | none =>
      let saved := z :: more.suffix
      let table := more.table.set u.val (some saved) u.isLt
      have fresh : u ∉ z.2 :: more.suffix.map Prod.snd := fun mem =>
        more.unseen u lookup (((old.2.2.map Prod.snd).cons₂ z.2).subset mem)
      have good : Valid u v saved (z :: xs) :=
        ⟨⟨hw.1,old.1⟩,List.nodup_cons.mpr ⟨fresh,old.2.1⟩,old.2.2.cons₂ z⟩
      refine ⟨saved,table,more.reads+1,more.writes+1,by simp [table],?_,?_,?_,?_⟩
      · intro w ys hit
        by_cases eq : w = u
        · subst w
          have h : saved = ys := by simpa [table] using hit
          exact h ▸ good
        · have ne : u.val ≠ w.val := fun h => eq (Fin.ext h.symm)
          have h : more.table[w.val] = some ys := by simpa [table,Vector.getElem_set_ne _ _ ne] using hit
          exact valid_cons z (more.valid w ys h)
      · intro w missing mem
        by_cases eq : w = u
        · subst w
          simp [table] at missing
        · have ne : u.val ≠ w.val := fun h => eq (Fin.ext h.symm)
          have h : more.table[w.val] = none := by simpa [table,Vector.getElem_set_ne _ _ ne] using missing
          exact more.unseen w h ((List.mem_cons.mp mem).resolve_left eq)
      · simp [more.reads_eq]
      · have := more.writes_le
        simp only [List.length_cons]
        omega

  ) xs u hw

/-- Simple physical walk with the same endpoints, in the original step order. -/
def lastExitSteps {u v : Fin G.nV} (xs : Steps G) (hw : G.WalksTo u xs v) :
    {ys : Steps G // G.WalksTo u ys v ∧ (u :: ys.map Prod.snd).Nodup ∧ ys.Sublist xs} :=
  let result := scan xs hw
  ⟨result.suffix,result.valid u result.suffix result.current⟩

/-- The loop-erased suffix and its read/write charge, from one table. -/
def lastExitWithWork {u v : Fin G.nV} (xs : Steps G) (hw : G.WalksTo u xs v) :
    Steps G × ℕ :=
  let state := scan xs hw
  (state.suffix,state.reads+state.writes)

theorem lastExitWithWork_spec {u v : Fin G.nV} (xs : Steps G) (hw : G.WalksTo u xs v) :
    (lastExitWithWork xs hw).1 = (lastExitSteps xs hw).val ∧
    (lastExitWithWork xs hw).2 ≤ 2*xs.length+1 := by
  refine ⟨rfl,?_⟩
  have a := (scan xs hw).reads_eq
  have b := (scan xs hw).writes_le
  unfold lastExitWithWork; dsimp only; omega

/-- Table lookups and writes in the same executable pass. The initial write
records the empty suffix at the destination. The table has one slot per vertex. -/
def lastExitCost {u v : Fin G.nV} (xs : Steps G) (hw : G.WalksTo u xs v) : ℕ × ℕ :=
  let result := scan xs hw
  (result.reads,result.writes)

theorem lastExitCost_bound {u v : Fin G.nV} (xs : Steps G) (hw : G.WalksTo u xs v) :
    (lastExitCost xs hw).1 = xs.length ∧ (lastExitCost xs hw).2 ≤ xs.length + 1 :=
  ⟨(scan xs hw).reads_eq,(scan xs hw).writes_le⟩

/-- Including initialization of all vertex slots, the number of table-cell
operations is bounded in terms of graph and walk sizes. -/
theorem lastExit_tableWork {u v : Fin G.nV} (xs : Steps G) (hw : G.WalksTo u xs v) :
    G.nV + (lastExitCost xs hw).1 + (lastExitCost xs hw).2 ≤ G.nV + 2 * xs.length + 1 := by
  obtain ⟨reads,writes⟩ := lastExitCost_bound xs hw
  omega

open private dropLast_sublist from Multiflow.Existence.Reassembly.DoubleCliqueSewnRoutes

/-- Last-exit projection preserves the true terminal endpoints and excludes
transit terminals whenever the original walk excludes them. -/
def lastExitRoute {s t : Terminal n m} (ne : s ≠ t) (xs : Steps G)
    (hw : G.WalksTo (G.terminal s) xs (G.terminal t))
    (proper : ∀ v ∈ (xs.map Prod.snd).dropLast, ∀ a, v ≠ G.terminal a) :
    {r : Route G // r.src = s ∧ r.dst = t ∧ r.steps.Sublist xs} :=
  let r := lastExitSteps xs hw
  ⟨⟨s,t,ne,r.val,r.property.1,r.property.2.1,
    fun v hv => proper v ((dropLast_sublist (r.property.2.2.map Prod.snd)).subset hv)⟩,
    rfl,rfl,r.property.2.2⟩

end Multiflow.DoubleClique.Sewing
