import Multiflow.Center.Forks.DoubleCliqueNaturalForkUnitEnvelope

/-! Convert the port counts for three ordered links into a distance
bound on each terminal route through the first left root. -/
namespace Multiflow.DoubleClique.Island.NaturalFork
variable {w : Fin 3 → UnitPattern} {P Q : Fin 4}

private def fare (w : Fin 3 → UnitPattern) (i : Fin 4) (a : Terminal 3 8) :=
  ∑ k : Fin 3, siteDist (natural a) ((w k).site (pairSide k i))

private theorem to_root (u : UnitPattern) (h : Fin 2) :
    siteDist (natural (.inl 0 : Terminal 3 8)) (u.site h) = u.radius h := by
  cases u <;> fin_cases h <;> rfl

private theorem to_other (u : UnitPattern) (h : Fin 2) {a : Fin 3} (ne : a≠0) :
    siteDist (natural (.inl a : Terminal 3 8)) (u.site h) + u.radius h = 4 := by
  cases u <;> fin_cases h <;> simp [natural,UnitPattern.site,UnitPattern.radius,siteDist,leftPrice,ne]

private theorem to_right (u : UnitPattern) (h : Fin 2) (a : Fin 8) :
    siteDist (natural (.inr a : Terminal 3 8)) (u.site h) + 2*u.hit h a = 2+u.mid := by
  cases u <;> fin_cases h <;> simp [natural,UnitPattern.site,UnitPattern.hit,UnitPattern.mid,siteDist,rightPrice]
  all_goals split_ifs at * <;> simp_all

private theorem radius_fare (i : Fin 4) : fare w i (.inl 0) = unitRadius w i := by
  simp only [fare,unitRadius,to_root]

private theorem other_fare (i : Fin 4) {a : Fin 3} (ne : a≠0) :
    fare w i (.inl a) + unitRadius w i = 12 := by
  unfold fare unitRadius
  rw [← Finset.sum_add_distrib]
  simp [to_other _ _ ne,Fin.sum_univ_three]

private theorem right_fare (i : Fin 4) (a : Fin 8) :
    fare w i (.inr a) + 2*unitHits w i a = 6+unitMidCount w := by
  unfold fare unitHits unitMidCount
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  simp [to_right,Finset.sum_add_distrib]

private theorem mid_radius (i : Fin 4) : unitMidCount w ≤ unitRadius w i := by
  apply Finset.sum_le_sum
  intro k _
  generalize w k = a
  generalize pairSide k i = h
  cases a <;> fin_cases h <;> simp [UnitPattern.mid,UnitPattern.radius]

private theorem hits_mid (i : Fin 4) (a : Fin 8) : unitHits w i a ≤ unitMidCount w := by
  apply Finset.sum_le_sum
  intro k _
  generalize w k = u
  generalize pairSide k i = h
  cases u <;> fin_cases h <;> simp [UnitPattern.hit,UnitPattern.mid] <;> split <;> decide

private theorem fare_cover (cover : UnitEnvelope w P Q) (i j : Fin 4) (ij : i≠j)
    (a b : Terminal 3 8) (ab : a≠b) (via : dist a (.inl 0) + dist (.inl 0) b = dist a b) :
    6*dist a b ≤ fare w i a + fare w j b + unitToll P Q i j := by
  have rev := (cover j i ij.symm).1
  have symmetric : unitToll P Q j i = unitToll P Q i j := by simp only [unitToll,or_comm]
  rw [symmetric] at rev
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      have ne : a≠b := fun h => ab (congrArg Sum.inl h)
      simp only [dist,if_neg ne] at via ⊢
      by_cases az : a=0
      · subst a
        have hb := other_fare (w:=w) j ne.symm
        rw [radius_fare]; omega
      · have bz : b=0 := by by_contra e; simp [az,e,Ne.symm e] at via
        subst b
        have ha := other_fare (w:=w) i az
        have bound := (cover i j ij).1
        rw [radius_fare]; omega
    | inr b =>
      have az : a=0 := by by_contra e; simp [dist,e] at via
      subst a
      rw [radius_fare]
      change 6*1 ≤ _
      have hb := right_fare (w:=w) j b
      have r := mid_radius (w:=w) i
      have h := hits_mid (w:=w) j b
      omega
  | inr a =>
    cases b with
    | inl b =>
      have bz : b=0 := by by_contra e; simp [dist,Ne.symm e] at via
      subst b
      rw [radius_fare]
      change 6*1 ≤ _
      have ha := right_fare (w:=w) i a
      have r := mid_radius (w:=w) j
      have h := hits_mid (w:=w) i a
      omega
    | inr b =>
      have ne : a≠b := fun h => ab (congrArg Sum.inr h)
      simp only [dist,if_neg ne]
      have hb := right_fare (w:=w) j b
      have ha := right_fare (w:=w) i a
      have bound := (cover i j ij).2 a b ne
      omega

/-- Every physical endpoint test follows from the radius and named
midpoint counts of the three links. -/
theorem UnitEnvelope.certificate (cover : UnitEnvelope w P Q) :
    UnitLinkCertificate (.inl 0) (fun k => (w k).site) := by
  refine ⟨P,Q,?_⟩
  intro i j ij a b ab via
  have bound := fare_cover cover i j ij a b ab via
  simp only [Finset.sum_add_distrib,siteDist_symm _ (natural b)]
  simpa only [fare,unitToll,Nat.add_assoc] using bound

end Multiflow.DoubleClique.Island.NaturalFork
