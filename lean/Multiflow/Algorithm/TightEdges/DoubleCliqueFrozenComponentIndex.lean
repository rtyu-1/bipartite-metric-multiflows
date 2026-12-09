import Multiflow.Existence.InternalEdges.DoubleCliqueCutSearch
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Dedup

/-! Number the components used by a frozen-cut sewing and the individual
rows in a family of component reports. The relabel pass sees each uncut
ordinary edge once. Each pass materializes a vector, so a later lookup cannot
repeat earlier unions. The cell count covers the initialized and rebuilt
label vectors. -/
namespace Multiflow.DoubleClique.Island.FrozenComponentIndex

open CutParity
variable {n m v : ℕ} {G : Network n m}

private abbrev Table (v : ℕ) := Vector (Fin v) v

private def label (t : Table v) (x : Fin v) := t[x.val]

private def merge (t : Table v) (u w : Fin v) : Table v :=
  let a := label t u
  let b := label t w
  Vector.ofFn fun x => if label t x = b then a else label t x

@[simp] private theorem label_merge (t : Table v) (u w x : Fin v) :
    label (merge t u w) x = (if label t x = label t w then label t u else label t x) := by
  simp [label,merge]

private def pass (G : Network n m) : List (Fin G.nE) → Table G.nV × ℕ
  | [] => (Vector.ofFn id,G.nV)
  | e::es =>
    let p := pass G es
    (merge p.1 (G.edge e).1 (G.edge e).2,p.2+G.nV)

private def kept (G : Network n m) (cut : List (Fin G.nE)) :=
  (PositiveSweep.ordinaryEdges G).filter fun e => decide (e ∉ cut)

private theorem pass_cells (G : Network n m) (es : List (Fin G.nE)) :
    (pass G es).2 = (es.length+1)*G.nV := by
  induction es with
  | nil => simp [pass]
  | cons e es ih => simp [pass,ih,Nat.succ_mul,Nat.add_assoc]

def cellWrites (G : Network n m) (cut : List (Fin G.nE)) :=
  (pass G (kept G cut)).2

theorem cellWrites_le (G : Network n m) (cut : List (Fin G.nE)) :
    cellWrites G cut ≤ (G.nE+1)*G.nV := by
  have h := List.length_filter_le (fun e : Fin G.nE => decide (e ∉ cut))
    (PositiveSweep.ordinaryEdges G)
  have g : (PositiveSweep.ordinaryEdges G).length ≤ G.nE := by
    unfold PositiveSweep.ordinaryEdges
    simpa only [List.length_finRange] using List.length_filter_le _ (List.finRange G.nE)
  exact (pass_cells _ _).le.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right (h.trans g) 1))

private theorem links (es : List (Fin G.nE)) (e : Fin G.nE) (mem : e ∈ es) :
    label (pass G es).1 (G.edge e).1 = label (pass G es).1 (G.edge e).2 := by
  induction es with
  | nil => simp at mem
  | cons j es ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · change label (merge _ _ _) _ = label (merge _ _ _) _
      simp [label_merge]
    · change label (merge _ _ _) _ = label (merge _ _ _) _
      simp only [label_merge,ih tail]

private theorem preserves {α : Type*} (f : Fin G.nV → α) (es : List (Fin G.nE))
    (same : ∀ e ∈ es, f (G.edge e).1 = f (G.edge e).2) (x : Fin G.nV) :
    f (label (pass G es).1 x) = f x := by
  induction es generalizing x with
  | nil => simp [pass,label]
  | cons e es ih =>
    have prev := ih (fun j hj => same j (List.mem_cons_of_mem _ hj))
    change f (label (merge (pass G es).1 _ _) x) = _
    rw [label_merge]
    split
    · rename_i h
      calc
        _ = f (G.edge e).1 := prev _
        _ = f (G.edge e).2 := same e (by simp)
        _ = f (label (pass G es).1 (G.edge e).2) := (prev _).symm
        _ = f (label (pass G es).1 x) := congrArg f h.symm
        _ = f x := prev _
    · exact prev _

private def ordinaryVertices (G : Network n m) :=
  (List.finRange G.nV).filter fun x => decide (∀ t, x ≠ G.terminal t)

private def fiber (G : Network n m) (t : Table G.nV) (i : Fin G.nV) :=
  Finset.univ.filter fun x => label t x = i

/-- The label vector and its distinct ordinary labels are the stored data.
All relationships with the mathematical components erase. -/
structure Index (G : Network n m) (c : Fin G.nE → ℕ) where
  table : Vector (Fin G.nV) G.nV
  ids : List (Fin G.nV)
  distinct : ids.Nodup
  covers : ∀ i, i ∈ ids ↔ ∃ x, Ordinary G x ∧ label table x = i
  correct : ∀ x, Ordinary G x → fiber G table (label table x) = zeroComponent G c x

def build (c : Fin G.nE → ℕ) (live : ∀ e, 0 < c e) (cut : List (Fin G.nE))
    (frozen : PositiveSweep.Correct c (.frozen cut)) : Index G c := by
  let es := kept G cut
  let t := (pass G es).1
  let keys := ((ordinaryVertices G).map (label t)).dedup
  refine ⟨t,keys,List.nodup_dedup _,?_,?_⟩
  · intro i
    simp [keys,ordinaryVertices,Ordinary]
  · have used (e : Fin G.nE) : e ∈ es ↔ IsOrdinaryEdge G e ∧ e ∉ cut := by
      simp [es,kept,PositiveSweep.mem_ordinaryEdges]
    have zero (e : Fin G.nE) (oe : IsOrdinaryEdge G e) :
        e ∉ cut ↔ cutLength c e = 0 := by
      constructor
      · intro absent
        exact Nat.eq_zero_of_not_pos (fun p => absent ((frozen.1 e).2 ⟨oe,live e,p⟩))
      · intro h mem
        exact ((frozen.1 e).1 mem).2.2.ne' h
    have same (e : Fin G.nE) (he : e ∈ es) :
        zeroComponent G c (G.edge e).1 = zeroComponent G c (G.edge e).2 := by
      obtain ⟨oe,keep⟩ := (used e).mp he
      exact (zeroComponent_eq_of_mem ((mem_zeroComponent G c).mpr
        (.step (.start oe.1) e (Or.inl rfl) ((zero e oe).mp keep) oe.2))).symm
    have connected {u w : Fin G.nV} (r : ZeroReach G c u w) : label t u = label t w := by
      induction r with
      | start _ => rfl
      | @step a b prev e adj z ob ih =>
        have oa := zeroComponent_ordinary G c ((mem_zeroComponent G c).mpr prev)
        have oe : IsOrdinaryEdge G e := by
          rcases adj with h | h
          · simpa only [IsOrdinaryEdge,h] using And.intro oa ob
          · simpa only [IsOrdinaryEdge,h] using And.intro ob oa
        have link := links (G:=G) es e ((used e).mpr ⟨oe,(zero e oe).mpr z⟩)
        apply ih.trans
        rcases adj with h | h
        · simpa only [h] using link
        · simpa only [h] using link.symm
    intro u ou
    ext x
    change x ∈ Finset.univ.filter _ ↔ _
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨_,equal⟩
      have hu := preserves (zeroComponent G c) es same u
      have hx := preserves (zeroComponent G c) es same x
      have eq := hx.symm.trans ((congrArg (zeroComponent G c) equal).trans hu)
      have back : u ∈ zeroComponent G c x := eq.symm ▸ zeroComponent_self G c ou
      exact (mem_zeroComponent G c).mpr ((mem_zeroComponent G c).mp back).symm
    · intro mem
      exact ⟨Finset.mem_univ _,(connected ((mem_zeroComponent G c).mp mem)).symm⟩

variable {c : Fin G.nE → ℕ}

def Index.block (I : Index G c) (i : Fin I.ids.length) : Component G c :=
  ⟨fiber G I.table (I.ids.get i), by
    obtain ⟨x,ox,h⟩ := (I.covers _).mp (List.get_mem _ _)
    exact ⟨x,ox,h ▸ I.correct x ox⟩⟩

def Index.slot (I : Index G c) (U : Component G c) : Fin I.ids.length :=
  ⟨I.ids.idxOf (label I.table U.minVertex),List.idxOf_lt_length ((I.covers _).mpr
    ⟨U.minVertex,(U.minVertex_spec).1,rfl⟩)⟩

private theorem block_slot (I : Index G c) (U : Component G c) : I.block (I.slot U) = U := by
  apply Subtype.ext
  change fiber G I.table (I.ids.get ⟨_,_⟩) = U.val
  rw [List.idxOf_get]
  exact (I.correct _ (U.minVertex_spec).1).trans (U.minVertex_spec).2

private theorem slot_block (I : Index G c) (i : Fin I.ids.length) : I.slot (I.block i) = i := by
  have h := (I.block i).minVertex_mem
  change (I.block i).minVertex ∈ Finset.univ.filter _ at h
  have equal : label I.table ((I.block i).minVertex) = I.ids.get i := (Finset.mem_filter.mp h).2
  apply Fin.ext
  change I.ids.idxOf (label I.table ((I.block i).minVertex)) = i.val
  rw [equal,List.get_idxOf I.distinct]

/-- Consecutive native slots and the components of the sewing theorem are
in computable bijection, including when the ordinary vertex set is empty. -/
def Index.equiv (I : Index G c) : Fin I.ids.length ≃ Component G c where
  toFun := I.block
  invFun := I.slot
  left_inv := slot_block I
  right_inv := block_slot I

/-- Enumerate an individual row by its component and its position there.
Equal physical paths in different rows retain different indices. -/
def Index.rows (I : Index G c) (count : Component G c → ℕ) :=
  ((List.finRange I.ids.length).map I.block).sigma (fun U => List.finRange (count U))

theorem Index.rows_length (I : Index G c) (count : Component G c → ℕ) :
    (I.rows count).length = (List.ofFn fun i => count (I.block i)).sum := by
  simp [Index.rows,List.sigma,List.length_flatMap,List.map_map,Function.comp_def,
    List.ofFn_eq_map]

private theorem mem_rows (I : Index G c) (count : Component G c → ℕ)
    (r : (U : Component G c) × Fin (count U)) : r ∈ I.rows count := by
  rcases r with ⟨U,j⟩
  apply List.mem_sigma.mpr
  exact ⟨List.mem_map.mpr ⟨I.slot U,List.mem_finRange _,block_slot I U⟩,List.mem_finRange _⟩

private theorem rows_nodup (I : Index G c) (count : Component G c → ℕ) :
    (I.rows count).Nodup := by
  apply List.Nodup.sigma
  · exact (List.nodup_finRange _).map I.equiv.injective
  · intro U
    exact List.nodup_finRange _

def Index.rowsEquiv (I : Index G c) (count : Component G c → ℕ) :
    Fin (I.rows count).length ≃ ((U : Component G c) × Fin (count U)) :=
  let rs := I.rows count
  let entries := rs.toArray
  { toFun := fun i => entries[i.val]'(by simpa [entries,rs] using i.isLt)
    invFun := fun r => ⟨rs.idxOf r,List.idxOf_lt_length (mem_rows I count r)⟩
    left_inv := fun i => by
      apply Fin.ext
      simpa [entries,rs] using List.get_idxOf (rows_nodup I count) i
    right_inv := fun r => by
      simpa [entries,rs] using List.idxOf_get (List.idxOf_lt_length (mem_rows I count r)) }

end Multiflow.DoubleClique.Island.FrozenComponentIndex
