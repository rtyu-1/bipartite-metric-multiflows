import Multiflow.Results.Unweighted.DoubleCliquePackingAnticliques
import Mathlib.Combinatorics.SimpleGraph.Metric

/-! The unweighted incidence graph of the two-clique packing metric.
Each cross pair has a midpoint incident to its terminals and to the centre. -/
namespace Multiflow.DoubleClique.HiraiGeometry
open SameColourPacking
variable {n m : ℕ}

/-- Intersecting distinct maximal stable sets have a unique common terminal. -/
theorem intersection_singleton (hn : 0<n) (hm : 0<m) {A B : Set (Terminal n m)}
    (ha : MaximalStable A) (hb : MaximalStable B) (ne : A ≠ B) (hit : (A ∩ B).Nonempty) :
    ∃ t, A ∩ B = {t} := by
  obtain ⟨a,b,rfl⟩ := (maximalStable_iff hn hm _).1 ha
  obtain ⟨c,d,rfl⟩ := (maximalStable_iff hn hm _).1 hb
  obtain ⟨t,ht,kt⟩ := hit
  cases t with
  | inl i =>
    have ea : i=a := by simpa [crossPair] using ht
    have ec : i=c := by simpa [crossPair] using kt
    subst a
    subst c
    have bd : b ≠ d := by rintro rfl; exact ne rfl
    refine ⟨.inl i,?_⟩
    ext x
    cases x <;> simp [crossPair]
    aesop
  | inr j =>
    have eb : j=b := by simpa [crossPair] using ht
    have ed : j=d := by simpa [crossPair] using kt
    subst b
    subst d
    have ac : a ≠ c := by rintro rfl; exact ne rfl
    refine ⟨.inr j,?_⟩
    ext x
    cases x <;> simp [crossPair]
    aesop

/-- Every terminal occurs as one of these intersections if both cliques
contain at least two terminals. -/
theorem terminal_is_intersection (hn : 2≤n) (hm : 2≤m) (s : Terminal n m) :
    ∃ A B : Set (Terminal n m), MaximalStable A ∧ MaximalStable B ∧ A ≠ B ∧ A ∩ B = {s} := by
  have maximal (a : Fin n) (b : Fin m) : MaximalStable (crossPair a b) :=
    (maximalStable_iff (by omega) (by omega) _).2 ⟨a,b,rfl⟩
  cases s with
  | inl a =>
    let b : Fin m := ⟨0,by omega⟩
    let d : Fin m := ⟨1,by omega⟩
    have bd : b ≠ d := by intro e; have := congrArg Fin.val e; simp [b,d] at this
    refine ⟨crossPair a b,crossPair a d,maximal _ _,maximal _ _,?_,?_⟩
    · intro e
      have mem : Sum.inr b ∈ crossPair a d := e ▸ (Or.inr rfl : Sum.inr b ∈ crossPair a b)
      exact bd (by simpa [crossPair] using mem)
    · ext x
      cases x <;> simp [crossPair]
      aesop
  | inr b =>
    let a : Fin n := ⟨0,by omega⟩
    let c : Fin n := ⟨1,by omega⟩
    have ac : a ≠ c := by intro e; have := congrArg Fin.val e; simp [a,c] at this
    refine ⟨crossPair a b,crossPair c b,maximal _ _,maximal _ _,?_,?_⟩
    · intro e
      have mem : Sum.inl a ∈ crossPair c b := e ▸ (Or.inl rfl : Sum.inl a ∈ crossPair a b)
      exact ac (by simpa [crossPair] using mem)
    · ext x
      cases x <;> simp [crossPair]
      aesop

inductive Node (n m : ℕ) where
  | terminal (s : Terminal n m)
  | mid (a : Fin n) (b : Fin m)
  | center
  deriving DecidableEq

private def incident : Node n m → Node n m → Prop
  | .terminal s,.mid a b | .mid a b,.terminal s => s ∈ crossPair a b
  | .mid _ _,.center | .center,.mid _ _ => True
  | _,_ => False

def graph (n m : ℕ) : SimpleGraph (Node n m) where
  Adj := incident
  symm := by intro u v h; cases u <;> cases v <;> exact h
  loopless := by intro u; cases u <;> exact id

private def height (s : Terminal n m) : Node n m → ℕ
  | .terminal t => 2 * dist s t
  | .mid a b => if s = .inl a ∨ s = .inr b then 1 else 3
  | .center => 2

private theorem at_left (s : Terminal n m) (a : Fin n) (b : Fin m) :
    height s (.terminal (.inl a)) ≤ height s (.mid a b) + 1 ∧
    height s (.mid a b) ≤ height s (.terminal (.inl a)) + 1 := by
  cases s with
  | inl i => by_cases h : i=a <;> simp [height,dist,h]
  | inr j => by_cases h : j=b <;> simp [height,dist,h]

private theorem at_right (s : Terminal n m) (a : Fin n) (b : Fin m) :
    height s (.terminal (.inr b)) ≤ height s (.mid a b) + 1 ∧
    height s (.mid a b) ≤ height s (.terminal (.inr b)) + 1 := by
  cases s with
  | inl i => by_cases h : i=a <;> simp [height,dist,h]
  | inr j => by_cases h : j=b <;> simp [height,dist,h]

private theorem height_step (s : Terminal n m) {u v : Node n m} (h : (graph n m).Adj u v) :
    height s v ≤ height s u + 1 := by
  cases u <;> cases v <;> simp only [graph,incident] at h
  case terminal.mid t a b =>
    rcases h with rfl | rfl
    · exact (at_left s a b).2
    · exact (at_right s a b).2
  case mid.terminal a b t =>
    rcases h with rfl | rfl
    · exact (at_left s a b).1
    · exact (at_right s a b).1
  case mid.center a b => simp only [height]; split <;> decide
  case center.mid a b => simp only [height]; split <;> decide

private theorem walk_height (s : Terminal n m) {u v : Node n m} (w : (graph n m).Walk u v) :
    height s v ≤ height s u + w.length := by
  induction w with
  | nil => simp
  | cons h p ih =>
    have step := height_step s h
    simp only [SimpleGraph.Walk.length_cons]
    omega

theorem terminal_walk_lower (s t : Terminal n m)
    (w : (graph n m).Walk (.terminal s) (.terminal t)) : 2 * dist s t ≤ w.length := by
  have zero : dist s s = 0 := by cases s <;> simp [dist]
  simpa [height,zero] using walk_height s w

private def across (a : Fin n) (b : Fin m) :
    (graph n m).Walk (.terminal (.inl a)) (.terminal (.inr b)) :=
  .cons (show (graph n m).Adj (.terminal (.inl a)) (.mid a b) from Or.inl rfl)
    (.cons (show (graph n m).Adj (.mid a b) (.terminal (.inr b)) from Or.inr rfl) .nil)

private theorem across_length (a : Fin n) (b : Fin m) : (across a b).length = 2 := rfl

theorem exists_terminal_walk (hn : 0<n) (hm : 0<m) (s t : Terminal n m) :
    ∃ w : (graph n m).Walk (.terminal s) (.terminal t), w.length = 2*dist s t := by
  cases s with
  | inl a =>
    cases t with
    | inl c =>
      by_cases eq : a=c
      · subst c
        exact ⟨.nil,by simp [dist]⟩
      · let b : Fin m := ⟨0,hm⟩
        exact ⟨(across a b).append (across c b).reverse,by simp [across_length,dist,eq]⟩
    | inr b => exact ⟨across a b,rfl⟩
  | inr b =>
    cases t with
    | inl a => exact ⟨(across a b).reverse,by simp [across_length,dist]⟩
    | inr d =>
      by_cases eq : b=d
      · subst d
        exact ⟨.nil,by simp [dist]⟩
      · let a : Fin n := ⟨0,hn⟩
        exact ⟨(across a b).reverse.append (across a d),by simp [across_length,dist,eq]⟩

/-- The shortest-path distance in the unweighted graph gives exactly twice
the free two-clique metric between the corresponding terminals. -/
theorem terminal_distance (hn : 0<n) (hm : 0<m) (s t : Terminal n m) :
    (graph n m).dist (.terminal s) (.terminal t) = 2 * dist s t := by
  obtain ⟨w,hw⟩ := exists_terminal_walk hn hm s t
  have reach : (graph n m).Reachable (.terminal s) (.terminal t) := ⟨w⟩
  obtain ⟨p,hp⟩ := reach.exists_walk_length_eq_dist
  exact le_antisymm ((SimpleGraph.dist_le w).trans_eq hw)
    ((terminal_walk_lower s t p).trans_eq hp)

end Multiflow.DoubleClique.HiraiGeometry
