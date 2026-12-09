import Multiflow.Existence.Splitting.DegreeFourTransfer
import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! A fixed quadratic-size gadget for existence. Each original incidence has
one private lane. A pair of incidences meets at its own cross-link, so all
traffic on either lane comes from paths using that original incidence. -/

namespace Multiflow.DegreeFour.Switch

abbrev Port (n : Nat) := Fin (n+n)
abbrev Site (n : Nat) := Port n × Fin (n+n+1)
abbrev Cell (n : Nat) := Port n × Port n
abbrev Edge (n : Nat) := (Cell n ⊕ Cell n) ⊕ Fin n

def lane {n} (i j : Port n) : Edge n := .inl (.inl (i,j))
def cross {n} (i j : Port n) : Edge n := .inl (.inr (i,j))

def anchor {n} (i : Port n) : Site n := (i,0)

private def lower {n} (p : Cell n) : Site n := (p.1,p.2.castSucc)
private def upper {n} (p : Cell n) : Site n := (p.1,p.2.succ)
private def mate {n} (p : Cell n) : Site n := (p.2,p.1.castSucc)
private def endAt {n} (i : Port n) : Site n := (i,Fin.last _)

/-- Both directions of a cross-link are distinct physical unit edges.
Diagonal cross-links are loops, with two incidences. At the far end of each
lane, pair its last vertex with the corresponding lane of the other half. -/
def edge {n} : Edge n → Site n × Site n
  | .inl (.inl p) => (lower p,upper p)
  | .inl (.inr p) => (lower p,mate p)
  | .inr k => (endAt (Fin.castAdd n k),endAt (Fin.natAdd n k))

def owner {n} : Edge n → Port n
  | .inl (.inl p) | .inl (.inr p) => p.1
  | .inr k => Fin.castAdd n k

/-- Internal unit-edge degree plus the external unit incidence at each anchor. -/
def degree {n} (x : Site n) : Nat :=
  (∑ e : Edge n, ((if (edge e).1 = x then 1 else 0) + (if (edge e).2 = x then 1 else 0))) +
  ∑ i : Port n, (if anchor i = x then 1 else 0)

private theorem sum_fiber {α β : Type} [Fintype α] [DecidableEq β] (f : α → β)
    (inj : Function.Injective f) (x : β) (P : Prop) [Decidable P]
    (exists_iff : (∃ y, f y = x) ↔ P) :
    (∑ a, (if f a = x then 1 else 0 : Nat)) = if P then 1 else 0 := by
  classical
  by_cases hp : P
  · obtain ⟨w,rfl⟩ := exists_iff.mpr hp
    simp [inj.eq_iff,hp]
  · have no : ∀ y, f y ≠ x := fun y hy => hp (exists_iff.mp ⟨y,hy⟩)
    simp [no,hp]

private theorem lowSum {n} (x : Site n) :
    (∑ p : Cell n, (if lower p = x then 1 else 0 : Nat)) =
      if x.2 ≠ Fin.last _ then 1 else 0 := by
  apply sum_fiber
  · intro ⟨a,b⟩ ⟨c,d⟩ h
    exact Prod.ext (congrArg (fun z : Site n => z.1) h) (Fin.castSucc_injective _ (congrArg Prod.snd h))
  · refine ⟨fun ⟨p,h⟩ => Fin.exists_castSucc_eq.mp ⟨_,congrArg Prod.snd h⟩, ?_⟩
    intro h
    obtain ⟨k,hk⟩ := Fin.exists_castSucc_eq.mpr h
    exact ⟨(x.1,k),Prod.ext rfl hk⟩

private theorem upperSum {n} (x : Site n) :
    (∑ p : Cell n, (if upper p = x then 1 else 0 : Nat)) =
      if x.2 ≠ 0 then 1 else 0 := by
  apply sum_fiber
  · intro ⟨a,b⟩ ⟨c,d⟩ h
    exact Prod.ext (congrArg (fun z : Site n => z.1) h) (Fin.succ_injective _ (congrArg Prod.snd h))
  · refine ⟨fun ⟨p,h⟩ => Fin.exists_succ_eq.mp ⟨_,congrArg Prod.snd h⟩, ?_⟩
    intro h
    obtain ⟨k,hk⟩ := Fin.exists_succ_eq.mpr h
    exact ⟨(x.1,k),Prod.ext rfl hk⟩

private theorem mateSum {n} (x : Site n) :
    (∑ p : Cell n, (if mate p = x then 1 else 0 : Nat)) =
      if x.2 ≠ Fin.last _ then 1 else 0 := by
  apply sum_fiber
  · intro ⟨a,b⟩ ⟨c,d⟩ h
    exact Prod.ext (Fin.castSucc_injective _ (congrArg Prod.snd h)) (congrArg Prod.fst h)
  · refine ⟨fun ⟨p,h⟩ => Fin.exists_castSucc_eq.mp ⟨_,congrArg Prod.snd h⟩, ?_⟩
    intro h
    obtain ⟨k,hk⟩ := Fin.exists_castSucc_eq.mpr h
    exact ⟨(k,x.1),Prod.ext rfl hk⟩

private theorem startSum {n} (x : Site n) :
    (∑ i : Port n, (if anchor i = x then 1 else 0 : Nat)) =
      if x.2 = 0 then 1 else 0 := by
  apply sum_fiber
  · exact fun _ _ h => congrArg Prod.fst h
  · exact ⟨fun ⟨_,h⟩ => (congrArg Prod.snd h).symm,
      fun h => ⟨x.1,Prod.ext rfl h.symm⟩⟩

private theorem endSum {n} (x : Site n) :
    (∑ k : Fin n, (if endAt (Fin.castAdd n k) = x then 1 else 0 : Nat)) +
    (∑ k : Fin n, (if endAt (Fin.natAdd n k) = x then 1 else 0 : Nat)) =
      if x.2 = Fin.last _ then 1 else 0 := by
  rw [← Fin.sum_univ_add (fun i : Port n => (if endAt i = x then 1 else 0 : Nat))]
  apply sum_fiber
  · exact fun _ _ h => congrArg Prod.fst h
  · exact ⟨fun ⟨_,h⟩ => (congrArg Prod.snd h).symm,
      fun h => ⟨x.1,Prod.ext rfl h.symm⟩⟩

/-- The terminal end of a lane has degree two and every other site has degree
four, including its external incidence at the anchor. -/
theorem degree_eq {n} (x : Site n) : degree x = if x.2 = Fin.last _ then 2 else 4 := by
  classical
  unfold degree
  simp only [Fintype.sum_sum_type, edge, Finset.sum_add_distrib, lowSum, upperSum, mateSum, startSum]
  have he := endSum x
  have count (A B : Prop) [Decidable A] [Decidable B] (a b : Nat)
      (hab : a+b = if A then 1 else 0) :
      ((((if ¬ A then 1 else 0) + (if ¬ A then 1 else 0)) + a) +
       (((if ¬ B then 1 else 0) + (if ¬ A then 1 else 0)) + b) +
       (if B then 1 else 0)) = if A then 2 else 4 := by
    by_cases ha : A <;> by_cases hb : B <;> simp [ha,hb] at hab ⊢ <;> omega
  exact count (x.2 = Fin.last _) (x.2 = 0) _ _ he

/-- Walk down one private lane, charging every used edge to its own port. -/
private theorem toColumn {n} (i : Port n) (t : Fin (n+n+1)) :
    Reach edge (fun e => owner e = i) (anchor i) (i,t) := by
  induction t using Fin.induction with
  | zero => exact .refl _
  | succ j ih => exact ih.trans (.edge (lane i j) rfl)

/-- Every pair is connected through its own cross-link. This uses no edge
belonging to any third port and is valid with real or half-unit traffic. -/
theorem connect {n} (i j : Port n) :
    Reach edge (fun e => owner e = i ∨ owner e = j) (anchor i) (anchor j) := by
  have h₁ : Reach edge (fun e => owner e = i ∨ owner e = j) (anchor i) (i,j.castSucc) :=
    (toColumn i j.castSucc).mono (fun _ h => Or.inl h)
  have h₂ : Reach edge (fun e => owner e = i ∨ owner e = j) (anchor j) (j,i.castSucc) :=
    (toColumn j i.castSucc).mono (fun _ h => Or.inr h)
  exact (h₁.trans (.edge (cross i j) (Or.inl rfl))).trans h₂.symm

end Multiflow.DegreeFour.Switch
