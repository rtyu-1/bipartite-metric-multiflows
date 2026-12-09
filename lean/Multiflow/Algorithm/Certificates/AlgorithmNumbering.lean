import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.FinRange

/-! Computable ranks for finite dependent graph data. Products use mixed-radix
arithmetic and disjoint sums use consecutive blocks. A filtered index is ranked
by its position in the list of retained original indices. -/
namespace Multiflow
structure Numbering (α : Type) where
  size : Nat
  index : α ≃ Fin size

namespace Numbering
def fin (n : Nat) : Numbering (Fin n) := ⟨n,Equiv.refl _⟩

def bool : Numbering Bool := ⟨2,finTwoEquiv.symm⟩

def prod {α β : Type} (a : Numbering α) (b : Numbering β) : Numbering (α × β) :=
  ⟨_,(Equiv.prodCongr a.index b.index).trans finProdFinEquiv⟩

def sum {α β : Type} (a : Numbering α) (b : Numbering β) : Numbering (α ⊕ β) :=
  ⟨_,(Equiv.sumCongr a.index b.index).trans finSumFinEquiv⟩

def sigma {α : Type} {β : α → Type} (a : Numbering α) (b : ∀ x, Numbering (β x)) :
    Numbering (Σ x, β x) :=
  let move : (Σ x, β x) ≃ (Σ i : Fin a.size, Fin (b (a.index.symm i)).size) :=
    Equiv.sigmaCongr a.index (fun x => (b x).index.trans (finCongr (by rw [a.index.symm_apply_apply])))
  ⟨_,move.trans finSigmaFinEquiv⟩

def subtype {α : Type} (a : Numbering α) (p : α → Prop) [DecidablePred p] : Numbering {x // p x} :=
  let kept := (List.finRange a.size).filter fun i => decide (p (a.index.symm i))
  let transport : {x // p x} ≃ {i // i ∈ kept} := Equiv.subtypeEquiv a.index (fun x => by simp [kept])
  ⟨_, transport.trans ((List.nodup_finRange _).filter _ |>.getEquiv kept).symm⟩

def cardinal {α : Type} [Fintype α] (a : Numbering α) : α ≃ Fin (Fintype.card α) :=
  a.index.trans (finCongr (by simpa using (Fintype.card_congr a.index).symm))

end Numbering
end Multiflow
