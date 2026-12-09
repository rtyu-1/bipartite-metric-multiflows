import Multiflow.Center.Forks.DoubleCliqueNaturalForkPositive
import Multiflow.Center.Forks.DoubleCliqueNaturalForkLocked

/-! Residual shape of an unsplittable naturally labeled four-fork. -/
namespace Multiflow.DoubleClique.Island.NaturalFork
open CenterSplit
open private color_of_leg from Multiflow.Center.Forks.DoubleCliqueNaturalForkColors
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {v : Fin G.nV}

/-- Possible arrangements of the four labels adjacent to a residual
naturally labeled site. -/
def ResidualShape (D : FourFork G c v) (f : Pinned G) (s : Terminal n m) : Prop :=
  (∃ i j : Fin 4, i ≠ j ∧ f.val ((ports D).neighbor i) = natural s ∧
      f.val ((ports D).neighbor j) = natural s) ∨
    ∃ spare : Fin 4, f.val ((ports D).neighbor spare) = natural s ∧
      ∀ i, i≠spare → ∃! t, OppositeLeg s t (f.val ((ports D).neighbor i))

/-- Every unsplittable natural site has a zero-price arm. If that arm
is unique, each of the other three neighbor labels lies strictly along
the geodesic to a unique opposite-bank terminal. -/
theorem residual_of_no_split (D : FourFork G c v) (one : ∀ e, c e=1)
    (dual : ∀ H : Network n m, PinnedDuality H) (f : Pinned G) (minim : f∈minimizers G c)
    (s : Terminal n m) (here : f.val v=natural s) (unsplit : ¬ SingleSplittableFork G c v) :
    ResidualShape D f s := by
  classical
  let P := ports D
  have edge (i : Fin 4) : lengthOf f.val (P.edge i) =
      (siteDist (natural s) (f.val (P.neighbor i)) : ℝ) / 2 := by
    have h : f.val P.center = natural s := here
    rcases P.joins i with e|e <;> simp only [lengthOf,e,h]
    rw [siteDist_symm]
  have priced (i : Fin 4) (h : f.val (P.neighbor i) ≠ natural s) :
      0 < lengthOf f.val (P.edge i) := by
    rw [edge]
    have pos := Nat.pos_of_ne_zero fun hz => h ((siteDist_eq_zero _ _).mp hz).symm
    positivity
  by_cases zero : ∃ i : Fin 4, f.val (P.neighbor i) = natural s
  · obtain ⟨spare,hsp⟩ := zero
    by_cases second : ∃ i : Fin 4, i≠spare ∧ f.val (P.neighbor i) = natural s
    · obtain ⟨i,ne,h⟩ := second
      exact Or.inl ⟨i,spare,ne,h,hsp⟩
    · refine Or.inr ⟨spare,hsp,?_⟩
      have pos (i : Fin 4) (ne : i≠spare) := priced i (fun eq => second ⟨i,ne,eq⟩)
      intro i ne
      have exists_leg : ∃ t, OppositeLeg s t (f.val (P.neighbor i)) := by
        by_contra none
        exact unsplit (singleSplittableFork_of_exceptional D one dual f minim s here i spare ne pos none)
      obtain ⟨t,ht⟩ := exists_leg
      refine ⟨t,ht,fun u hu => ?_⟩
      obtain ⟨a,x,y⟩ := ht
      obtain ⟨a',x',y'⟩ := hu
      exact (color_of_leg s u _ a' x' y').trans (color_of_leg s t _ a x y).symm
  · exact (unsplit (singleSplittableFork_of_positive D one dual f minim s here
      (fun i => priced i (fun eq => zero ⟨i,eq⟩)))).elim

end Multiflow.DoubleClique.Island.NaturalFork
