import Multiflow.Center.Matchings.DoubleCliqueSaturatedCenterShaving

/-! Extremal four-port stars in arbitrary complete bipartite terminal
metrics. At a star minimum of eight, the four actual neighbors are
natural labels. A perfect matching of the four physical ports pairs
distinct terminals on the same side, including four distinct labels
of one color. -/
namespace Multiflow.DoubleClique.Island

abbrev FourPorts := Fin 2 × Bool

namespace FourPorts

variable {n m : ℕ}

private theorem small (a b : Terminal n m) : dist a b ≤ 2 := by
  cases a <;> cases b <;> simp [dist] <;> split <;> decide

private theorem triangle_bad (a b c : Terminal n m)
    (ab : dist a b ≠ 2) (bc : dist b c ≠ 2) (ac : dist a c ≠ 2) :
    dist a b = 0 ∨ dist b c = 0 ∨ dist a c = 0 := by
  cases a <;> cases b <;> cases c <;> simp_all [dist]

private theorem symm (a b : Terminal n m) : dist a b = dist b a := by
  cases a <;> cases b <;> simp [dist,eq_comm]

private theorem self (a : Terminal n m) : dist a a = 0 := by cases a <;> simp [dist]

private theorem quartet (a b c d : Terminal n m)
    (ha : 4 ≤ dist a b + dist a c + dist a d)
    (hb : 4 ≤ dist a b + dist b c + dist b d)
    (hc : 4 ≤ dist a c + dist b c + dist c d)
    (hd : 4 ≤ dist a d + dist b d + dist c d) :
    (dist a b = 2 ∧ dist c d = 2) ∨ (dist a c = 2 ∧ dist b d = 2) ∨
      (dist a d = 2 ∧ dist b c = 2) := by
  have H₁ := triangle_bad a b c
  have H₂ := triangle_bad a b d
  have H₃ := triangle_bad a c d
  have H₄ := triangle_bad b c d
  have := small a b
  have := small a c
  have := small a d
  have := small b c
  have := small b d
  have := small c d
  omega

/-- Arbitrary names may appear in all four positions. The finite
case distinction concerns only the three matchings of a physical star. -/
theorem matching (y : FourPorts → Site n m)
    (extreme : ∀ s, 8 ≤ ∑ i, siteDist s (y i)) :
    ∃ t : FourPorts → Terminal n m, (∀ i, y i = natural (t i)) ∧
      ∃ σ : Equiv.Perm FourPorts, ∀ j : Fin 2,
        dist (t (σ (j,false))) (t (σ (j,true))) = 2 := by
  classical
  let d (i : FourPorts) := siteDist .center (y i)
  have bound (i : FourPorts) : d i ≤ 2 := by cases h : y i <;> simp [d,h,siteDist]
  have each : ∀ i, d i = 2 := by
    intro i
    have total : (∑ j, d j) = ∑ _j : FourPorts, 2 :=
      le_antisymm (Finset.sum_le_sum (fun j _ => bound j))
        (by simpa using extreme .center)
    exact (Finset.sum_eq_sum_iff_of_le (fun j _ => bound j)).mp total i (Finset.mem_univ _)
  have nat (i : FourPorts) : ∃ t : Terminal n m, y i = natural t := by
    have h := each i
    cases eq : y i with
    | left a => exact ⟨.inl a,rfl⟩
    | right b => exact ⟨.inr b,rfl⟩
    | center => simp [d,eq,siteDist] at h
    | midpoint a b => simp [d,eq,siteDist] at h
  choose t labels using nat
  refine ⟨t,labels,?_⟩
  let a := t (0,false)
  let b := t (0,true)
  let c := t (1,false)
  let d := t (1,true)
  have root (r : Terminal n m) : 4 ≤ dist r a + dist r b + dist r c + dist r d := by
    have h := extreme (natural r)
    simp only [Fintype.sum_prod_type,Fin.sum_univ_two,Fintype.sum_bool,labels,natural_distance] at h
    dsimp only [a,b,c,d]
    omega
  have ea := root a
  have eb := root b
  have ec := root c
  have ed := root d
  rw [self a] at ea
  rw [self b,symm b a] at eb
  rw [self c,symm c a,symm c b] at ec
  rw [self d,symm d a,symm d b,symm d c] at ed
  rcases quartet a b c d (by omega) (by omega) (by omega) (by omega) with h|h|h
  · exact ⟨Equiv.refl _,fun j => by fin_cases j <;> first | exact h.1 | exact h.2⟩
  · let σ := Equiv.swap ((0,true) : FourPorts) (1,false)
    refine ⟨σ,?_⟩
    intro j
    fin_cases j <;> simpa [σ,Equiv.swap_apply_def,a,b,c,d] using (by first | exact h.1 | exact h.2)
  · let σ := Equiv.swap ((0,true) : FourPorts) (1,true)
    refine ⟨σ,?_⟩
    intro j
    fin_cases j
    · simpa [σ,Equiv.swap_apply_def,a,b,c,d] using h.1
    · simpa [σ,Equiv.swap_apply_def,a,b,c,d,symm c b] using h.2

end FourPorts
end Multiflow.DoubleClique.Island
