import Multiflow.Existence.Splitting.DoubleCliqueForkRows

/-! The non-loop arms at a four-valent vertex carrying a positive loop
form at most one pair. Both ends of every physical loop contribute to its degree. -/
namespace Multiflow.DoubleClique.Island.LoopReduction
noncomputable section
variable {n m : ℕ} {G : Network n m} (c : Fin G.nE → ℕ) (v : Fin G.nV)

def effective (e : Fin G.nE) := if G.edge e = (v,v) then 0 else c e
abbrev spokes := {e : Fin G.nE // 0 < effective c v e ∧ ((G.edge e).1 = v ∨ (G.edge e).2 = v)}
abbrev loops := {e : Fin G.nE // 0 < c e ∧ G.edge e = (v,v)}

theorem degree_decompose (unit : ∀ e, c e ≤ 1) :
    degree G c v = Fintype.card (spokes c v) + 2 * Fintype.card (loops c v) := by
  classical
  unfold degree spokes loops
  rw [Fintype.card_subtype,Fintype.card_subtype,Finset.card_filter,Finset.card_filter,
    Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  have h := unit e
  rcases Nat.eq_zero_or_pos (c e) with zero|pos
  · by_cases hit : G.edge e = (v,v) <;> simp [effective,zero,hit]
  · have one : c e = 1 := by omega
    by_cases x : (G.edge e).1 = v <;> by_cases y : (G.edge e).2 = v <;>
      simp_all [effective,Prod.ext_iff]

theorem effective_le (e : Fin G.nE) : effective c v e ≤ c e := by
  unfold effective
  split <;> omega

theorem degree_other {x : Fin G.nV} (ne : x ≠ v) : degree G (effective c v) x = degree G c x := by
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : G.edge e = (v,v) <;> simp [effective,h,ne.symm]

theorem mass_le : ordinaryMass G (effective c v) ≤ ordinaryMass G c := by
  unfold ordinaryMass
  apply Finset.sum_le_sum
  intro e _
  split
  · exact effective_le c v e
  · rfl

private theorem tip (e : spokes c v) : ∃ u, u ≠ v ∧ G.Joins e.val v u := by
  obtain ⟨pos,inc⟩ := e.property
  have ne : G.edge e.val ≠ (v,v) := fun h => by simp [effective,h] at pos
  rcases inc with left|right
  · exact ⟨_,fun h => ne (Prod.ext left h),Or.inl (Prod.ext left rfl)⟩
  · exact ⟨_,fun h => ne (Prod.ext h right),Or.inr (Prod.ext rfl right)⟩

def rows {r : ℕ} (card : Fintype.card (spokes c v) = 2*r)
    (unit : ∀ e, c e ≤ 1) (ord : ∀ t, v ≠ G.terminal t) (t : Terminal n m) :
    ForkRows r G (effective c v) v := by
  classical
  let E : Fin r × Bool ≃ spokes c v := Fintype.equivOfCardEq (by simp [card,Nat.mul_comm])
  let atArm (i : Fin r × Bool) := tip c v (E i)
  refine ⟨⟨G.terminal t,(ord t).symm⟩,ord,E.toEmbedding.trans (Function.Embedding.subtype _),
    fun i => (atArm i).choose,?_,fun i => (atArm i).choose_spec.1,
    fun i => (atArm i).choose_spec.2,?_⟩
  · intro i
    exact Nat.le_antisymm ((effective_le c v _).trans (unit _)) (E i).property.1
  · intro e pos inc
    obtain ⟨i,hi⟩ := E.surjective ⟨e,pos,inc⟩
    exact ⟨i,congrArg Subtype.val hi⟩

theorem rows_of_loop (normal : UnitFour G c) (ord : ∀ t, v ≠ G.terminal t)
    (t : Terminal n m) (loop : ∃ e, 0 < c e ∧ G.edge e = (v,v)) :
    ∃ r ≤ 1, Nonempty (ForkRows r G (effective c v) v) := by
  classical
  obtain ⟨e,pos,he⟩ := loop
  have live : 0 < Fintype.card (loops c v) := Fintype.card_pos_iff.mpr ⟨⟨e,pos,he⟩⟩
  have eq := degree_decompose c v normal.1
  rw [normal.2 v ord] at eq
  rcases (show Fintype.card (spokes c v) = 0 ∨ Fintype.card (spokes c v) = 2 by omega) with z|two
  · exact ⟨0,by decide,⟨rows c v (r := 0) (by simpa using z) normal.1 ord t⟩⟩
  · exact ⟨1,by decide,⟨rows c v (r := 1) (by simpa using two) normal.1 ord t⟩⟩

end
end Multiflow.DoubleClique.Island.LoopReduction

