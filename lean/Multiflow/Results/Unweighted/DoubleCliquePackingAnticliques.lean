import Multiflow.Model.Networks.DoubleCliqueModel

/-! Property P for the demand graph consisting of two disjoint cliques.
The calculation applies directly to the maximal stable sets in Hirai's
fractionality theorem. -/
namespace Multiflow.DoubleClique.SameColourPacking

variable {n m : ℕ}

def Stable (S : Set (Terminal n m)) : Prop :=
  ∀ s ∈ S, ∀ t ∈ S, dist s t ≠ 2

def MaximalStable (S : Set (Terminal n m)) : Prop :=
  Stable S ∧ ∀ U, Stable U → S ⊆ U → U ⊆ S

def crossPair (i : Fin n) (j : Fin m) : Set (Terminal n m) :=
  {t | t = .inl i ∨ t = .inr j}

private theorem cross_stable (i : Fin n) (j : Fin m) : Stable (crossPair i j) := by
  rintro s (rfl | rfl) t (rfl | rfl) <;> simp [dist]

private theorem equal_left {S : Set (Terminal n m)} (h : Stable S) {i j : Fin n}
    (hi : Sum.inl i ∈ S) (hj : Sum.inl j ∈ S) : i = j := by
  by_contra ne
  exact h _ hi _ hj (by simp [dist,ne])

private theorem equal_right {S : Set (Terminal n m)} (h : Stable S) {i j : Fin m}
    (hi : Sum.inr i ∈ S) (hj : Sum.inr j ∈ S) : i = j := by
  by_contra ne
  exact h _ hi _ hj (by simp [dist,ne])

theorem maximalStable_iff (hn : 0<n) (hm : 0<m) (S : Set (Terminal n m)) :
    MaximalStable S ↔ ∃ i j, S = crossPair i j := by
  constructor
  · intro h
    have left : ∃ i : Fin n, ∀ k, Sum.inl k ∈ S → k = i := by
      by_cases ex : ∃ i, Sum.inl i ∈ S
      · obtain ⟨i,hi⟩ := ex
        exact ⟨i,fun _ hk => equal_left h.1 hk hi⟩
      · exact ⟨⟨0,hn⟩,fun k hk => False.elim (ex ⟨k,hk⟩)⟩
    have right : ∃ j : Fin m, ∀ k, Sum.inr k ∈ S → k = j := by
      by_cases ex : ∃ j, Sum.inr j ∈ S
      · obtain ⟨j,hj⟩ := ex
        exact ⟨j,fun _ hk => equal_right h.1 hk hj⟩
      · exact ⟨⟨0,hm⟩,fun k hk => False.elim (ex ⟨k,hk⟩)⟩
    obtain ⟨i,hi⟩ := left
    obtain ⟨j,hj⟩ := right
    have sub : S ⊆ crossPair i j := by
      rintro (k|k) hk
      · exact Or.inl (congrArg Sum.inl (hi k hk))
      · exact Or.inr (congrArg Sum.inr (hj k hk))
    exact ⟨i,j,Set.Subset.antisymm sub (h.2 _ (cross_stable i j) sub)⟩
  · rintro ⟨i,j,rfl⟩
    refine ⟨cross_stable i j,?_⟩
    intro U stable sub
    rintro (k|k) hk
    · exact Or.inl (congrArg Sum.inl (equal_left stable hk (sub (Or.inl rfl))))
    · exact Or.inr (congrArg Sum.inr (equal_right stable hk (sub (Or.inr rfl))))

private theorem intersect {i u : Fin n} {j v : Fin m}
    (h : (crossPair i j ∩ crossPair u v).Nonempty) : i = u ∨ j = v := by
  rcases h with ⟨t,ht,kt⟩
  rcases ht with h|h <;> rcases kt with k|k <;> cases h <;> cases k <;> simp

/-- For three distinct, pairwise intersecting maximal stable sets, all
three pairwise intersections coincide (Hirai's Property P). -/
theorem propertyP (hn : 0<n) (hm : 0<m) {A B C : Set (Terminal n m)}
    (hA : MaximalStable A) (hB : MaximalStable B) (hC : MaximalStable C)
    (dab : A ≠ B) (dbc : B ≠ C) (dac : A ≠ C)
    (hab : (A ∩ B).Nonempty) (hbc : (B ∩ C).Nonempty) (hac : (A ∩ C).Nonempty) :
    A ∩ B = B ∩ C ∧ B ∩ C = C ∩ A := by
  obtain ⟨a,b,rfl⟩ := (maximalStable_iff hn hm _).1 hA
  obtain ⟨c,d,rfl⟩ := (maximalStable_iff hn hm _).1 hB
  obtain ⟨e,f,rfl⟩ := (maximalStable_iff hn hm _).1 hC
  have nab : ¬(a=c ∧ b=d) := by rintro ⟨rfl,rfl⟩; exact dab rfl
  have nbc : ¬(c=e ∧ d=f) := by rintro ⟨rfl,rfl⟩; exact dbc rfl
  have nac : ¬(a=e ∧ b=f) := by rintro ⟨rfl,rfl⟩; exact dac rfl
  have ab := intersect hab
  have bc := intersect hbc
  have ac := intersect hac
  rcases ab with h|h <;> rcases bc with k|k <;> rcases ac with t|t <;>
    subst_vars <;> try contradiction
  all_goals
    constructor <;> ext x <;> cases x <;>
      simp [crossPair] <;> simp_all <;> aesop
end Multiflow.DoubleClique.SameColourPacking
