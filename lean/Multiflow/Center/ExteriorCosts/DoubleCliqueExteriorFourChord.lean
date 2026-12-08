import Multiflow.Center.ExteriorLabels.DoubleCliqueExteriorSeedShape

/-! At the lowest possible one-witness exterior price all four labels are
natural. The star and spare tests determine precisely their equality pattern. -/
namespace Multiflow.DoubleClique.Island.ExteriorPrice
open SingleArm
variable {n m : ℕ}

private theorem natural_le (p q : Terminal n m) : siteDist (natural p) (natural q) ≤ 4 := by
  cases p <;> cases q <;> simp [natural,siteDist,leftPrice,rightPrice] <;> split <;> decide

private theorem mid_trial {s t : Terminal n m} (op : dist s t = 1) :
    ∃ z : Site n m, siteDist z (natural s) = 1 ∧ siteDist z (natural t) = 1 ∧
      ∀ p : Terminal n m, siteDist z (natural p) ≤ 3 := by
  have cap (a : Fin n) (b : Fin m) (p : Terminal n m) : siteDist (.midpoint a b) (natural p) ≤ 3 := by
    cases p <;> simp [natural,siteDist,leftPrice,rightPrice] <;> split <;> decide
  have imposs {k} (i j : Fin k) : (if i=j then 0 else 2) ≠ (1:ℕ) := by split <;> decide
  cases s with
  | inl a =>
    cases t with
    | inl c => simp [dist,imposs] at op
    | inr b => exact ⟨.midpoint a b,by simp [natural,siteDist,leftPrice],by simp [natural,siteDist,rightPrice],cap a b⟩
  | inr b =>
    cases t with
    | inr d => simp [dist,imposs] at op
    | inl a => exact ⟨.midpoint a b,by simp [natural,siteDist,rightPrice],by simp [natural,siteDist,leftPrice],cap a b⟩

private theorem terminal_cases (s p : Terminal n m) : s=p ∨ dist s p=1 ∨ dist s p=2 := by
  cases s <;> cases p <;> simp [dist] <;> split <;> simp_all

private theorem scalar (s p q r : Terminal n m)
    (chord : siteDist (natural s) (natural p) + siteDist (natural q) (natural r) = 4)
    (star : ∀ z : Site n m, 8 ≤ siteDist z (natural s) + siteDist z (natural p) + siteDist z (natural q) + siteDist z (natural r))
    (spare : ∀ z : Site n m, 6 < siteDist z (natural p) + siteDist z (natural q) + siteDist z (natural r) →
      10 ≤ siteDist z (natural s) + siteDist z (natural p) + siteDist z (natural q) + siteDist z (natural r)) :
    dist s p=2 ∧ q=r ∧ dist s q=2 ∧ dist p q=2 := by
  have own : dist s p=2 := by
    rcases terminal_cases s p with e|op|same
    · subst p
      have a := natural_le s q
      have b := natural_le s r
      have h := star (natural s)
      rw [natural_self] at h
      have g := spare (natural s) (by rw [natural_self]; omega)
      rw [natural_self] at g
      omega
    · obtain ⟨z,zs,zp,lim⟩ := mid_trial op
      have h := star z
      rw [zs,zp] at h
      have g := spare z (by rw [zp]; omega)
      have aq := lim q
      have ar := lim r
      omega
    · exact same
  have same : q=r := by
    rw [natural_distance,own] at chord
    have d : siteDist (natural q) (natural r) = 0 := by omega
    have eq := (siteDist_eq_zero ..).mp d
    cases q <;> cases r <;> simp_all [natural]
  subst r
  have h := star (natural q)
  rw [natural_self,siteDist_symm (natural q) (natural s),siteDist_symm (natural q) (natural p)] at h
  have qs := natural_le s q
  have qp := natural_le p q
  rw [natural_distance,natural_distance] at h
  rw [natural_distance] at qs qp
  exact ⟨own,rfl,by omega,by omega⟩

private theorem chord_cyclic (s : Terminal n m) (U : Row n m) (i : Fin 3) :
    chords (pairing i) (fill s U) = siteDist (natural s) (U i) + siteDist (U (i+1)) (U (i+2)) := by
  fin_cases i <;> simp [chords,fill,pairing,CenterSplit.uncross,CenterSplit.outsidePair,
    Equiv.swap_apply_def,Fin.sum_univ_two,siteDist_symm]

private theorem star_cyclic (s : Terminal n m) (U : Row n m) (i : Fin 3) (z : Site n m) :
    star (fill s U) z = siteDist z (natural s) + siteDist z (U i) + siteDist z (U (i+1)) + siteDist z (U (i+2)) := by
  fin_cases i <;> simp [star,fill,Fintype.sum_prod_type,Fin.sum_univ_two,Fintype.sum_bool] <;> omega

private theorem ports_cyclic (s : Terminal n m) (U : Row n m) (i : Fin 3) (z : Site n m) :
    portSum (0,false) (fill s U) z = siteDist z (U i) + siteDist z (U (i+1)) + siteDist z (U (i+2)) := by
  have h := Finset.sum_erase_add (s:=Finset.univ) (f:=fun k => siteDist z (fill s U k)) (Finset.mem_univ (0,false))
  change portSum (0,false) (fill s U) z + siteDist z (natural s) = star (fill s U) z at h
  rw [star_cyclic s U i z] at h
  omega

/-- A chord-four witness consists of three distinct same-color terminals.
The true port is paired with one, and both other ports name the third. -/
theorem Table.four_chord_shape {s : Terminal n m} {W : Fin 3 → Row n m} {F : Row n m → ℤ}
    (T : Table s W F) (i : Fin 3) (four : chords (pairing i) (fill s (W i)) = 4) :
    ∃ p q : Terminal n m, dist s p=2 ∧ dist s q=2 ∧ dist p q=2 ∧
      W i i = natural p ∧ W i (i+1) = natural q ∧ W i (i+2) = natural q := by
  choose t ht using T.chord_four_natural i four
  have starAll := (T.seed_filter i).2.2
  rw [four] at starAll
  rw [chord_cyclic] at four
  simp only [star_cyclic s (W i) i,ports_cyclic s (W i) i,ht] at starAll
  simp only [ht] at four
  obtain ⟨a,e,b,c⟩ := scalar s (t i) (t (i+1)) (t (i+2)) four starAll.1 starAll.2
  exact ⟨_,_,a,b,c,ht i,ht (i+1),(ht (i+2)).trans (congrArg natural e.symm)⟩

end Multiflow.DoubleClique.Island.ExteriorPrice
