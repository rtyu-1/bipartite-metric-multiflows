import Multiflow.Existence.Bridges.DoubleCliqueBridgeTagGrid

/-! Pick a free terminal label on a nonrounded shore and a color in
which every label on the opposite shore is free. The opposite target
can consequently be changed after inspecting the first completion. -/
namespace Multiflow.DoubleClique.Island
noncomputable section
open scoped Classical
variable {n m : ℕ} (B : UniqueCenterFailure n m)

private theorem sparse_free {k : ℕ} (hk : 2 ≤ k) (P : Fin k → Prop)
    (atMostOne : ∀ i j, P i → P j → i = j) : ∃ i, ¬ P i := by
  let i : Fin k := ⟨0,by omega⟩
  let j : Fin k := ⟨1,by omega⟩
  have ne : i ≠ j := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  by_contra! all
  exact ne (atMostOne i j (all i) (all j))

/-- The chosen bank is unrounded. One root of the chosen color is free
there, and every root of that color is free on the other bank. -/
theorem UniqueCenterFailure.bridge_free_targets (red : EulerBound 2 m 1) (blue : EulerBound 2 n 1)
    (dual : PinnedDuality B.G) (hn : 2 ≤ n) (hm : 2 ≤ m)
    (e : Fin B.G.nE) (oe : IsOrdinaryEdge B.G e) (side : Fin B.G.nV → Bool)
    (across : side (B.G.edge e).1 ≠ side (B.G.edge e).2) (closed : ∀ j, j ≠ e → IsOrdinaryEdge B.G j →
      side (B.G.edge j).1 = side (B.G.edge j).2) :
    ∃ b : Bool, ¬ GridOpt B.G (shoreCapacity B.G B.c e side (side (gateVertex e b))) 2 ∧
      ((∃ i : Fin n, ¬ GateTight B e (gateVertex e b) (.left i) ∧
          ∀ j : Fin n, ¬ GateTight B e (gateVertex e (!b)) (.left j)) ∨
       (∃ i : Fin m, ¬ GateTight B e (gateVertex e b) (.right i) ∧
          ∀ j : Fin m, ¬ GateTight B e (gateVertex e (!b)) (.right j))) := by
  classical
  let v := (B.G.edge e).1
  let w := (B.G.edge e).2
  have join : B.G.Joins e v w := .inl (Prod.eta _).symm
  obtain ⟨x,mem,bad,sparse⟩ := B.bridge_sparse_shore red blue dual e v w join oe.1 oe.2 side across closed
  obtain ⟨b,xb⟩ : ∃ b : Bool, gateVertex e b = x := by
    rcases Finset.mem_insert.mp mem with rfl|hm
    · exact ⟨false,rfl⟩
    · obtain rfl := Finset.mem_singleton.mp hm
      exact ⟨true,rfl⟩
  subst x
  refine ⟨b,bad,?_⟩
  have mono : (∀ j, ¬ GateTight B e (gateVertex e (!b)) (.left j)) ∨
      (∀ j, ¬ GateTight B e (gateVertex e (!b)) (.right j)) := by
    cases b
    · exact B.bridge_gate_monochrome dual e v w join oe.1 oe.2 side across closed
    · exact B.bridge_gate_monochrome dual e w v join.symm oe.2 oe.1 side across.symm closed
  rcases mono with left|right
  · obtain ⟨i,hi⟩ := sparse_free hn (fun i => GateTight B e (gateVertex e b) (.left i)) (by
      intro i j hi hj
      by_contra ne
      exact sparse (.inl i) (.inl j) hi hj (by simp [dist,ne]))
    exact .inl ⟨i,hi,left⟩
  · obtain ⟨i,hi⟩ := sparse_free hm (fun i => GateTight B e (gateVertex e b) (.right i)) (by
      intro i j hi hj
      by_contra ne
      exact sparse (.inr i) (.inr j) hi hj (by simp [dist,ne]))
    exact .inr ⟨i,hi,right⟩

/-- One real terminal remains fixed on the unrounded bank. After any
choice of a same-color target on the other bank, both artificial arms
have free root labels. Taking that target equal to the fixed terminal
is a valid first completion. -/
theorem UniqueCenterFailure.bridge_target_family (red : EulerBound 2 m 1) (blue : EulerBound 2 n 1)
    (dual : PinnedDuality B.G) (hn : 2 ≤ n) (hm : 2 ≤ m)
    (e : Fin B.G.nE) (oe : IsOrdinaryEdge B.G e) (side : Fin B.G.nV → Bool)
    (across : side (B.G.edge e).1 ≠ side (B.G.edge e).2) (closed : ∀ j, j ≠ e → IsOrdinaryEdge B.G j →
      side (B.G.edge j).1 = side (B.G.edge j).2) :
    ∃ (b : Bool) (s : Terminal n m), ¬ GridOpt B.G (shoreCapacity B.G B.c e side (side (gateVertex e b))) 2 ∧
      ∀ t : Terminal n m, t.isLeft = s.isLeft →
        ∃ (r : Bool → Fin n) (q : Bool → Fin m),
          tagRoot r q b (!s.isLeft) = s ∧ tagRoot r q (!b) (!s.isLeft) = t ∧
          ∀ k, ¬ GateTight B e (gateVertex e k) (natural (tagRoot r q k (!s.isLeft))) := by
  obtain ⟨b,bad,left|right⟩ := B.bridge_free_targets red blue dual hn hm e oe side across closed
  · obtain ⟨i,free,far⟩ := left
    refine ⟨b,.inl i,bad,?_⟩
    intro t eq
    cases t with
    | inr j => simp at eq
    | inl j =>
      let r (k : Bool) : Fin n := if k = b then i else j
      let q (_ : Bool) : Fin m := ⟨0,by omega⟩
      refine ⟨r,q,by simp [tagRoot,r],by cases b <;> simp [tagRoot,r],?_⟩
      intro k
      by_cases same : k = b
      · simpa [tagRoot,r,same,natural] using free
      · have elsewhere : k = !b := by cases k <;> cases b <;> simp_all
        simpa [tagRoot,r,same,natural,← elsewhere] using far j
  · obtain ⟨i,free,far⟩ := right
    refine ⟨b,.inr i,bad,?_⟩
    intro t eq
    cases t with
    | inl j => simp at eq
    | inr j =>
      let q (k : Bool) : Fin m := if k = b then i else j
      let r (_ : Bool) : Fin n := ⟨0,by omega⟩
      refine ⟨r,q,by simp [tagRoot,q],by cases b <;> simp [tagRoot,q],?_⟩
      intro k
      by_cases same : k = b
      · simpa [tagRoot,q,same,natural] using free
      · have elsewhere : k = !b := by cases k <;> cases b <;> simp_all
        simpa [tagRoot,q,same,natural,← elsewhere] using far j

end
end Multiflow.DoubleClique.Island
