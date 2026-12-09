import Multiflow.Center.ExteriorLabels.DoubleCliqueExteriorNominationSelection
import Multiflow.Center.ExteriorLabels.DoubleCliqueExteriorMidpointColumn
import Multiflow.Center.ExteriorLabels.DoubleCliqueExteriorMidpointRoutes

/-! Three sharp midpoint nominations would make the sum of the exterior
prices a valid bound on every original path, yet an optimal stock would
strictly underspend it. The physical minimizing pins can therefore be
chosen with natural nominations on all three split children. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.ExteriorPrice
open SingleArm
variable {n m : ℕ} {B : CenterCase n m centerOrigin} {v : Fin B.G.nV}
  {D : FourFork B.G B.c v} {s : Terminal n m}

theorem SingleArm.no_midpoint_triple (S : SingleArm D s) (hn : 2 ≤ n) (hm : 2 ≤ m)
    (dual : ∀ H : Network n m, PinnedDuality H) (x : Fin 3 → Site n m)
    (a : Fin 3 → Fin n) (b : Fin 3 → Fin m)
    (names : ∀ i, x i = .midpoint (a i) (b i) ∧ siteDist (x i) (natural s) = 3)
    (pairs : ∀ i j, i ≠ j → match s with
      | .inl _ => a i = a j ∧ b i ≠ b j
      | .inr _ => b i = b j ∧ a i ≠ a j)
    (prices : ∀ i, S.price (barrier s (x i) i) = -2) : False := by
  have far (i) : x i ≠ natural s := by
    intro eq
    have h := (names i).2
    rw [eq,natural_self] at h
    contradiction
  obtain ⟨f,R,pins,opt,_,_,under⟩ := S.barrier_bills hn hm dual x far prices
  have columns (t : Terminal n m) (j : Fin 3) :
      6 ≤ ∑ k : Fin 3, siteDist (natural t) ((f k).val (D.neighbor (port j))) := by
    simpa only [pins] using midpoint_columns x a b names pairs t j
  exact (not_lt_of_ge (midpointBill_lower D f (midpointBill_route D B.one f columns) R opt.1.1)) under

/-- The three sharp rows are attained at the three actual split children.
The selected roots include a same-side root distinct from the arm, and
opposite-side nominations on different ports are distinct. -/
theorem SingleArm.natural_split_minimizers (S : SingleArm D s) (hn : 3 ≤ n) (hm : 3 ≤ m)
    (dual : ∀ H : Network n m, PinnedDuality H) :
    ∃ (t : Fin 3 → Terminal n m) (g : ∀ i : Fin 3, Pinned (D.permuted (pairing i)).network),
      (∀ i, t i ≠ s) ∧ (∃ i, dist s (t i) = 2) ∧
      (∀ i j, i ≠ j → dist s (t i) = 1 → t i ≠ t j) ∧
      Table s (fun i => barrierRow s (t i) i) S.price ∧
      ∀ i, g i ∈ minimizers _ (D.permuted (pairing i)).capacity ∧
        S.profileOf (barrierRow s (t i) i) = profile D (CenterSplit.extension D (pairing i) (g i)) ∧
        S.price (barrierRow s (t i) i) = -2 := by
  obtain ⟨x,g,family,T,physical⟩ := S.homogeneous_split_minimizers hn hm dual
  rcases family with ⟨t,identity,off,same,unique⟩ | ⟨a,b,names,pairs⟩
  · refine ⟨t,g,off,same,unique,?_,?_⟩
    · simpa only [identity] using T
    · simpa only [identity] using physical
  · exact (S.no_midpoint_triple (by omega) (by omega) dual x a b names
      (fun i j ij => by cases s <;> exact pairs i j ij) (fun i => (physical i).2.2)).elim

end Multiflow.DoubleClique.Island.ExteriorPrice
