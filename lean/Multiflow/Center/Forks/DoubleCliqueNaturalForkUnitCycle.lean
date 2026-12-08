import Multiflow.Center.Forks.DoubleCliqueNaturalForkIntervals

/-! One side of every unit restoring link identifies the adjacent true
endpoint of each crossing. The same root cannot traverse a nonzero
second link in both directions as the first endpoint of a geodesic. -/
namespace Multiflow.DoubleClique.Island.NaturalFork
open private reverse_path from Multiflow.Center.Forks.DoubleCliqueNaturalForkIntervals
variable {n m : ℕ}

theorem LinkInterval.reverse {x y : Site n m} {a b : Terminal n m}
    (h : LinkInterval x y a b) : LinkInterval y x b a := reverse_path h

/-- If the same source sees two sites in both orders on terminal
geodesics, the sites coincide. The two destinations may differ. -/
theorem same_start_reversed_link {x y : Site n m} {u a b : Terminal n m}
    (h : LinkInterval x y u a) (k : LinkInterval y x u b) : x = y := by
  have legBound {z w : Site n m} {v : Terminal n m} (p : LinkInterval z w u v) :
      siteDist (natural u) z + siteDist z w ≤ siteDist (natural u) w := by
    have bound := siteDist_triangle (natural u) w (natural v)
    rw [natural_distance] at bound
    unfold LinkInterval at p
    omega
  have first := legBound h
  have second := legBound k
  rw [siteDist_symm y x] at second
  exact (siteDist_eq_zero x y).mp (by omega)

/-- At least one side of a unit critical link fixes a single true root
for every geodesic crossing. The statement respects either orientation. -/
theorem CriticalLink.named_unit_end {G : Network n m} {c : Fin G.nE → ℕ} {v : Fin G.nV}
    {D : FourFork G c v} {f : Pinned G} {s : Terminal n m} (E : CriticalLink D f s)
    (unit : E.capacity = 1) : ∃ (side : Fin 2) (u : Terminal n m),
      ∀ (i j : Fin 2), i ≠ j → ∀ a b, LinkInterval (E.sites i) (E.sites j) a b →
        (i = side → a = u) ∧ (j = side → b = u) := by
  have forward : ∃ (side : Fin 2) (u : Terminal n m), ∀ a b,
      LinkInterval (E.sites 0) (E.sites 1) a b → (0 = side → a = u) ∧ (1 = side → b = u) := by
    rcases unit_interval_cases s _ _ (E.link 0) (E.link 1) (E.unit_span unit) with
      ⟨_,_,start⟩ | ⟨_,_,finish⟩ | ⟨u,_,_,_,_,_,_,ends⟩
    · exact ⟨0,s,fun a b h => ⟨fun _ => (start a b h).1,by intro eq; omega⟩⟩
    · exact ⟨1,s,fun a b h => ⟨by intro eq; omega,fun _ => (finish a b h).1⟩⟩
    · exact ⟨0,u,fun a b h => ⟨fun _ => (ends a b h).1,by intro eq; omega⟩⟩
  obtain ⟨side,u,atSide⟩ := forward
  refine ⟨side,u,?_⟩
  intro i j ij a b h
  fin_cases i <;> fin_cases j
  · exact (ij rfl).elim
  · exact atSide a b h
  · exact (atSide b a h.reverse).symm
  · exact (ij rfl).elim

end Multiflow.DoubleClique.Island.NaturalFork
