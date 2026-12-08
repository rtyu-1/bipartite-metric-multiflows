import Multiflow.Center.ExteriorLabels.DoubleCliqueExteriorMidpointRoutes

/-! Two sharp barriers at different ports cannot nominate distinct roots
on the true arm's side. At every port their labels would be four units
apart. The constant center row supplies two more units from every root. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.ExteriorPrice
open SingleArm
variable {n m : ℕ}

private theorem separated_barriers {s a b : Terminal n m} {i j : Fin 3} (ij : i ≠ j)
    (sa : dist s a = 2) (sb : dist s b = 2) (ne : a ≠ b) (k : Fin 3) :
    siteDist (barrierRow s a i k) (barrierRow s b j k) = 4 := by
  have ab : dist a b = 2 := by cases s <;> cases a <;> cases b <;> simp_all [dist]
  have as' : dist a s = 2 := by
    have h := siteDist_symm (natural a) (natural s)
    rw [natural_distance,natural_distance,sa] at h
    omega
  by_cases h : i = k
  · subst k
    simp [barrierRow,barrier,Ne.symm ij,natural_distance,sb]
  · by_cases g : j = k <;> simp [barrierRow,barrier,h,g,natural_distance,as',ab]

variable {B : CenterCase n m centerOrigin} {v : Fin B.G.nV} {D : FourFork B.G B.c v} {s : Terminal n m}

/-- At different ports of a single-arm fork, any two same-side roots
nominated by sharp exterior barriers agree. -/
theorem SingleArm.same_side_nominees_eq (S : SingleArm D s) (hn : 2 ≤ n) (hm : 2 ≤ m)
    (dual : ∀ H : Network n m, PinnedDuality H) (i j : Fin 3) (ij : i ≠ j)
    (a b : Terminal n m) (sa : dist s a = 2) (sb : dist s b = 2)
    (pa : S.price (barrierRow s a i) = -2) (pb : S.price (barrierRow s b j) = -2) : a = b := by
  by_contra ne
  let U : Fin 3 → Row n m := ![barrierRow s a i, barrierRow s b j, fun _ => .center]
  obtain ⟨_,_,_,T,_⟩ := S.finite_table dual
  have fees (k : Fin 3) : S.price (U k) = -2 := by
    fin_cases k
    · exact pa
    · exact pb
    · exact T.center
  have off : natural a ≠ natural s := by
    intro eq
    have h := natural_distance s a
    rw [eq,natural_self,sa] at h
    contradiction
  obtain ⟨f,R,pins,opt,_,_,under⟩ := S.sharp_row_bills hn hm dual U fees ⟨0,i,natural a,rfl,off⟩
  have columns (t : Terminal n m) (k : Fin 3) :
      6 ≤ ∑ l : Fin 3, siteDist (natural t) ((f l).val (D.neighbor (port k))) := by
    have sep := separated_barriers ij sa sb ne k
    have bound := siteDist_triangle (barrierRow s a i k) (natural t) (barrierRow s b j k)
    rw [sep,siteDist_symm (barrierRow s a i k) (natural t)] at bound
    have center : siteDist (natural t) .center = 2 := by cases t <;> rfl
    simp only [pins,Fin.sum_univ_three]
    change 6 ≤ siteDist (natural t) (barrierRow s a i k) +
      siteDist (natural t) (barrierRow s b j k) + siteDist (natural t) .center
    omega
  exact (not_lt_of_ge (midpointBill_lower D f (midpointBill_route D B.one f columns) R opt.1.1)) under

end Multiflow.DoubleClique.Island.ExteriorPrice
