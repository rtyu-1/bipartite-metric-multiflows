import Multiflow.Algorithm.FlowAssembly.DoubleCliqueForkColorPersistence

/-! Stable physical numbers of permanently retired slots. Dead old slots
remain recorded when an edit appends edges. The potential counts each
retired physical ID once and needs no deletion correction. -/
namespace Multiflow.DoubleClique.Island.FrozenEdgeArchive
open FrozenColorCache ForkValueScan EdgePriceQuery
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE→ℕ}

structure Archive (G : Network n m) (c : Fin G.nE→ℕ) where
  ids : Finset ℕ
  inside : ∀ i∈ids,i<G.nE
  sound : ∀ j : Fin G.nE,j.val∈ids → 0<c j → Frozen c j

namespace Archive

def empty (G : Network n m) (c : Fin G.nE→ℕ) : Archive G c := ⟨∅,by simp,by simp⟩

/-- Every stored physical number is a live or dead slot of the current graph. -/
theorem card_le (a : Archive G c) : a.ids.card ≤ G.nE := by
  have sub : a.ids ⊆ Finset.range G.nE := fun i hi => Finset.mem_range.mpr (a.inside i hi)
  simpa using Finset.card_le_card sub

def fork (a : Archive G c) {v} (P : FourFork G c v)
    (W : (H : Network n m) → (Fin H.nE→ℕ) → ℕ) (exactW : ∀ H,ExactValue H (W H))
    (dual : ∀ H : Network n m,PinnedDuality H) (same : W (queryGraph P) (queryCapacity P)=W G c)
    (unit : ∀e,c e≤1) : Archive (queryGraph P) (queryCapacity P) where
  ids := a.ids
  inside i h := Nat.lt_of_lt_of_le (a.inside i h) (Nat.le_add_right _ 2)
  sound j mem live := by
    let old : Fin G.nE := ⟨j.val,a.inside j.val mem⟩
    have eq : j=old.castAdd 2 := Fin.ext rfl
    rw [eq] at live ⊢
    simp only [queryCapacity,Fin.addCases_left] at live
    split at live
    · next keep =>
      exact after_fork P W exactW dual same old keep (unit old) (a.sound old mem live)
    · omega

@[simp] theorem fork_ids (a : Archive G c) {v} (P : FourFork G c v)
    (W : (H : Network n m) → (Fin H.nE→ℕ) → ℕ) (exactW : ∀ H,ExactValue H (W H))
    (dual : ∀ H : Network n m,PinnedDuality H) (same : W (queryGraph P) (queryCapacity P)=W G c)
    (unit : ∀e,c e≤1) : (a.fork P W exactW dual same unit).ids=a.ids := rfl

def tag (a : Archive G c) (e : Fin G.nE) (unit : ∀j,c j≤1)
    (ord : IsOrdinaryEdge G e) (one : c e=1) (red : Bool→Fin n) (blue : Bool→Fin m)
    (f : Pinned G) (priced : 0<lengthOf (G:=G) f.val e)
    (banks : TagRewards.BankShape red blue (f.val (G.edge e).1) (f.val (G.edge e).2))
    (r : Bool) (pass : UnitEdgeDecision.Pass c e red blue f r) :
    Archive (tagNetwork e red blue) (cornerCapacity c e r) where
  ids := a.ids
  inside i h := Nat.lt_of_lt_of_le (a.inside i h) (Nat.le_add_right _ 4)
  sound j mem live := by
    let old : Fin G.nE := ⟨j.val,a.inside j.val mem⟩
    have eq : j=old.castAdd 4 := Fin.ext rfl
    rw [eq] at live ⊢
    simp only [cornerCapacity,Fin.addCases_left] at live
    split at live
    · omega
    · next apart =>
      exact after_tag e old apart (unit old) (a.sound old mem live) ord one red blue f priced banks r pass

@[simp] theorem tag_ids (a : Archive G c) (e : Fin G.nE) (unit : ∀j,c j≤1)
    (ord : IsOrdinaryEdge G e) (one : c e=1) (red : Bool→Fin n) (blue : Bool→Fin m)
    (f : Pinned G) (priced : 0<lengthOf (G:=G) f.val e)
    (banks : TagRewards.BankShape red blue (f.val (G.edge e).1) (f.val (G.edge e).2))
    (r : Bool) (pass : UnitEdgeDecision.Pass c e red blue f r) :
    (a.tag e unit ord one red blue f priced banks r pass).ids=a.ids := rfl

def add (a : Archive G c) (newly : Finset (Fin G.nE))
    (safe : ∀ j∈newly,Frozen c j) : Archive G c where
  ids := a.ids ∪ newly.image Fin.val
  inside i hi := by
    rcases Finset.mem_union.mp hi with old|fresh
    · exact a.inside i old
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp fresh
      exact j.isLt
  sound j mem live := by
    rcases Finset.mem_union.mp mem with old|fresh
    · exact a.sound j old live
    · obtain ⟨i,h,eq⟩ := Finset.mem_image.mp fresh
      exact Fin.ext eq ▸ safe i h

@[simp] theorem add_ids (a : Archive G c) (newly : Finset (Fin G.nE))
    (safe : ∀j∈newly,Frozen c j) :
    (a.add newly safe).ids=a.ids ∪ newly.image Fin.val := rfl

theorem add_card (a : Archive G c) (newly : Finset (Fin G.nE))
    (safe : ∀j∈newly,Frozen c j) (fresh : ∀j∈newly,j.val∉a.ids) :
    (a.add newly safe).ids.card=a.ids.card+newly.card := by
  have disj : Disjoint a.ids (newly.image Fin.val) := by
    refine Finset.disjoint_left.mpr ?_
    intro i ho hn
    obtain ⟨j,mem,rfl⟩ := Finset.mem_image.mp hn
    exact fresh j mem ho
  rw [add_ids,Finset.card_union_of_disjoint disj,Finset.card_image_of_injective _ Fin.val_injective]

end Archive
end Multiflow.DoubleClique.Island.FrozenEdgeArchive
