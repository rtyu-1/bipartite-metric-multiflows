import Multiflow.Existence.Reductions.DoubleCliqueSaturatedUnitExpansion
import Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueGeneratorAssembly

/-! A physical edge of capacity `c e` contributes precisely `c e` entries
to the parallel-edge table. Every projected step reads its original edge
ID from this table. The optimality proof reuses the stock lifting theorem
for the unit expansion by proving that both numberings label the same copies. -/
namespace Multiflow.DoubleClique.UnitCopyRead

open GeneratorAssembly
open UnitExpansion (mapSteps)

variable {n m : ℕ} (G : Network n m) (c : Fin G.nE → ℕ)

abbrev Copy := Σ e : Fin G.nE, Fin (c e)

private def copies : List (Copy G c) :=
  (List.finRange G.nE).sigma fun e => List.finRange (c e)

private def ids : Fin (copies G c).length ≃ Copy G c :=
  List.Nodup.getEquivOfForallMemList (copies G c) ((List.nodup_finRange _).sigma fun _ => List.nodup_finRange _)
    (fun ⟨_,_⟩ => by simp [copies, List.mem_sigma])

private abbrev Table := { a : Array (Copy G c) // a.size = (copies G c).length }

private def table : Table G c := ⟨(copies G c).toArray, by simp⟩

private def readParent (a : Table G c) (j : Fin (copies G c).length) : Fin G.nE :=
  (a.val[j.val]'(a.property.symm ▸ j.isLt)).1

/-- Copies are numbered in lexicographic order of (edge, copy). -/
abbrev parent := readParent G c (table G c)

private theorem parent_eq (j) : parent G c j = (ids G c j).1 := by
  simp [parent, readParent, table, ids, List.Nodup.getEquivOfForallMemList]

private def onEdges {a : ℕ} (f : Fin a → Fin G.nE) : Network n m where
  nV := G.nV
  nE := a
  edge j := G.edge (f j)
  terminal := G.terminal
  terminal_injective := G.terminal_injective

def graph : Network n m :=
  let entries := copies G c
  onEdges G (a := entries.length) (readParent G c ⟨entries.toArray, by simp [entries]⟩)

theorem edge_count : (graph G c).nE = ∑ e, c e := by
  have h := Fintype.card_congr (ids G c)
  simpa [Copy, Fintype.card_sigma, graph, onEdges] using h

theorem edge_count_le {B : ℕ} (h : ∀ e, c e ≤ B) : (graph G c).nE ≤ G.nE * B := by
  rw [edge_count]
  calc
    ∑ e, c e ≤ ∑ _ : Fin G.nE, B := Finset.sum_le_sum fun e _ => h e
    _ = _ := by simp

theorem degree_eq (v : Fin G.nV) : degree (graph G c) (fun _ => 1) v = degree G c v := by
  let w (e : Fin G.nE) : ℕ := (if (G.edge e).1 = v then 1 else 0) + (if (G.edge e).2 = v then 1 else 0)
  change (∑ j, w (parent G c j)) = _
  conv_lhs => arg 2; ext j; rw [parent_eq]
  rw [(ids G c).sum_comp (fun i => w i.1), Fintype.sum_sigma]
  unfold degree
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : (G.edge e).1 = v <;> by_cases k : (G.edge e).2 = v <;>
    simp [w,h,k,Nat.mul_two]

theorem innerEuler (h : InnerEuler G c) : InnerEuler (graph G c) (fun _ => 1) := by
  intro v hv
  rw [degree_eq]
  exact h v hv

section Rename

variable {a b : ℕ} {f : Fin a → Fin G.nE} {g : Fin b → Fin G.nE}
variable (s : Fin a → Fin b) (hs : ∀ i, g (s i) = f i)

include hs in
private theorem walk {u v} (xs : List (Fin a × Fin G.nV))
    (h : (onEdges G f).WalksTo u xs v) : (onEdges G g).WalksTo u (mapSteps s xs) v := by
  induction xs generalizing u with
  | nil => exact h
  | cons z xs ih =>
    exact ⟨by simpa [Network.Joins,onEdges,hs] using h.1,ih h.2⟩

@[inline] private def route (p : Route (onEdges G f)) : Route (onEdges G g) where
  src := p.src
  dst := p.dst
  distinct := p.distinct
  steps := mapSteps s p.steps
  walksTo := walk G s hs _ p.walksTo
  simple := by simpa using p.simple
  interior := by simpa using p.interior

end Rename

private def readRoute (a : Table G c) (ha : a = table G c) (p : Route (graph G c)) : Route G :=
  route G (g := id) (readParent G c a) (fun _ => ha ▸ rfl) p

/-- Read a unit route on the original graph, retaining all visited vertices. -/
def project := readRoute G c (table G c) rfl

private def readRows (a : Table G c) (ha : a = table G c) (rows : Counts (graph G c)) : Counts G :=
  rows.map fun z => (readRoute G c a ha z.1,z.2)

/-- Build the parent table once and share it across every step in every row. -/
def mergeCopies (rows : Counts (graph G c)) : Counts G :=
  readRows G c (table G c) rfl rows

theorem mergeCopies_eq (rows : Counts (graph G c)) :
    mergeCopies G c rows = rows.map fun z => (project G c z.1,z.2) := rfl

private noncomputable abbrev oldParent (j : Fin (SaturatedUnitExpansion.graph G c).nE) :=
  UnitExpansion.parent G c (PrunedEdges.original _ _ j)

private abbrev ActiveCopy := {i : UnitExpansion.Copies G c // 0 < c i.1}

private def positiveCopies : ActiveCopy G c ≃ Copy G c where
  toFun i := ⟨i.1.1, ⟨i.1.2.val, by
    have hb : 1 ≤ c i.1.1 := i.2
    have hj := i.1.2.isLt
    change _ < max 1 (c i.1.1) at hj
    exact lt_of_lt_of_le hj (max_le hb le_rfl)⟩⟩
  invFun i := ⟨⟨i.1, ⟨i.2.val, lt_of_lt_of_le i.2.isLt (Nat.le_max_right _ _)⟩⟩,
    Nat.zero_lt_of_lt i.2.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def oldIds : Fin (SaturatedUnitExpansion.graph G c).nE ≃ Copy G c :=
  (Fintype.equivFin (PrunedEdges.Active (UnitExpansion.net G c) (UnitExpansion.cap G c))).symm.trans
    (((Fintype.equivFin (UnitExpansion.Copies G c)).symm.subtypeEquiv
      (q := fun i => 0 < c i.1) (fun i => by
        change (0 < (if c (UnitExpansion.parent G c i) = 0 then 0 else 1)) ↔
          0 < c (UnitExpansion.parent G c i)
        split <;> omega)).trans (positiveCopies G c))

private noncomputable def toOld := (ids G c).trans (oldIds G c).symm

private theorem old_parent (j) : oldParent G c (toOld G c j) = parent G c j := by
  rw [parent_eq]
  change (oldIds G c (toOld G c j)).1 = _
  simp [toOld]

section Transport

variable {a b : ℕ} {f : Fin a → Fin G.nE} {g : Fin b → Fin G.nE}
variable (s : Fin a ≃ Fin b) (hs : ∀ i, g (s i) = f i)

private def stock (F : Stock (onEdges G f)) : Stock (onEdges G g) :=
  F.map fun z => (route G s hs z.1,z.2)

private theorem feasible (F : Stock (onEdges G f)) (h : Feasible _ (fun _ => 1) F) :
    Feasible _ (fun _ => 1) (stock G s hs F) := by
  refine ⟨?_,?_⟩
  · intro z hz
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
    exact h.1 a ha
  · intro j
    have uses (p : Route (onEdges G f)) : (route G s hs p).uses j = p.uses (s.symm j) := by
      apply Bool.eq_iff_iff.mpr
      simp only [Route.uses, route, UnitExpansion.mapSteps_edges, List.contains_iff_mem, List.mem_map]
      constructor
      · rintro ⟨i,hi,rfl⟩
        simpa using hi
      · intro hi
        exact ⟨_,hi,s.apply_symm_apply _⟩
    simpa [load, stock, List.map_map, Function.comp_def, uses] using h.2 (s.symm j)

private theorem score (F : Stock (onEdges G f)) : value (stock G s hs F) = value F := by
  simp [value,stock,route,List.map_map,Function.comp_def]

end Transport

theorem merge_opt {k : ℕ} (rows : Counts (graph G c))
    (opt : Optimal (graph G c) (fun _ => 1) (interpret k rows)) :
    Optimal G c (interpret k (mergeCopies G c rows)) := by
  let s := toOld G c
  have hs := old_parent G c
  have agree (j) : UnitExpansion.parent G c (PrunedEdges.original _ _ (s j)) = parent G c j := hs j
  let F := interpret k rows
  let H := stock G s hs F
  have eq : interpret k (mergeCopies G c rows) = SaturatedUnitExpansion.project G c H := by
    simp only [H,F,stock,interpret,mergeCopies_eq,SaturatedUnitExpansion.project,UnitExpansion.projectStock,
      PrunedEdges.projectStock,List.map_map,Function.comp_def]
    apply List.map_congr_left
    intro z _
    congr 1
    cases z with
    | mk p w =>
      cases p
      simp [project,readRoute,route,PrunedEdges.project,UnitExpansion.project,mapSteps,List.map_map,
        Function.comp_def,agree]
  rw [eq]
  refine ⟨SaturatedUnitExpansion.project_feasible G c _ (feasible G s hs _ opt.1),?_⟩
  intro J feas
  obtain ⟨L,hL,valL⟩ := SaturatedUnitExpansion.lift_feasible G c J feas
  have inv (i) : parent G c (s.symm i) = oldParent G c i := by simpa [s] using (hs (s.symm i)).symm
  rw [← valL,SaturatedUnitExpansion.project_value,score]
  rw [← score G s.symm inv L]
  exact opt.2 _ (feasible G _ inv _ hL)

end Multiflow.DoubleClique.UnitCopyRead
