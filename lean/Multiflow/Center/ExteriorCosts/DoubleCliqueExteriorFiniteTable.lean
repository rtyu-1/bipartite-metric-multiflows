import Multiflow.Center.ExteriorLabels.DoubleCliqueExteriorRenaming

/-! The finite table assumptions are consequences of an actual star and its
three physical split minimizers. Pullback restricts its exterior function
to rows on the small root sets; extra labels require no extrapolation. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.ExteriorPrice
open SitePrice SingleArm CenterSplit
variable {n m a b : ℕ}

structure Table (s : Terminal n m) (W : Fin 3 → Row n m) (F : Row n m → ℤ) : Prop where
  center : F (fun _ => .center) = -2
  parity : ∀ U, F U % 2 = rowParity U % 2
  star : ∀ U z, roundUp (rowParity U) (localLower s U z) ≤ F U
  split : ∀ U i, roundUp (rowParity U) (-2 - (chords (pairing i) (fill s U) : ℤ)) ≤ F U
  seed : ∀ i, F (W i) = -2 - (chords (pairing i) (fill s (W i)) : ℤ)
  uncross : ∀ U V, 2 * F (pairRows meet U V) + F (pairRows join U V) + F (pairRows join V U) ≤ 2 * (F U + F V)

/-- Restrict a table to any sets of labels containing the arm root and all
three witness rows. Each test center on the restricted sets remains valid. -/
theorem Table.restrict {s : Terminal a b} {W : Fin 3 → Row a b} {F : Row a b → ℤ}
    (T : Table s W F) (f : Fin n ↪ Fin a) (g : Fin m ↪ Fin b) (s' : Terminal n m)
    (W' : Fin 3 → Row n m) (own : renameTerminal f g s' = s) (seeds : ∀ i, renameRow f g (W' i) = W i) :
    Table s' W' (F ∘ renameRow f g) := by
  subst s
  refine ⟨T.center,?_,?_,?_,?_,?_⟩
  · intro U
    simpa only [rowParity_relabel,Function.comp_apply] using T.parity (renameRow f g U)
  · intro U z
    simpa only [rowParity_relabel,localLower_relabel,Function.comp_apply] using T.star (renameRow f g U) (relabel f g z)
  · intro U i
    simpa only [rowParity_relabel,chords_relabel,Function.comp_apply] using T.split (renameRow f g U) i
  · intro i
    have h := T.seed i
    rw [← seeds i,chords_relabel] at h
    exact h
  · intro U V
    simpa only [Function.comp_apply,join_rows_relabel,meet_rows_relabel] using T.uncross (renameRow f g U) (renameRow f g V)

private theorem below_roundUp (p c : ℤ) : c ≤ roundUp p c := by unfold roundUp; omega

private theorem center_iff (x : Site n m) : central x = true ↔ x = .center := by cases x <;> simp [central]

/-- Numerical filters on a proposed row for split i. They mention neither
the prices of other rows nor an unknown external function. -/
theorem Table.seed_filter {s : Terminal n m} {W : Fin 3 → Row n m} {F : Row n m → ℤ}
    (T : Table s W F) (i : Fin 3) :
    W i ≠ (fun _ => .center) ∧
    (∀ j, chords (pairing i) (fill s (W i)) ≤ chords (pairing j) (fill s (W i))) ∧
    (∀ z, chords (pairing i) (fill s (W i)) + 4 ≤ ExteriorPrice.star (fill s (W i)) z) ∧
    ∀ z, 6 < portSum (0,false) (fill s (W i)) z →
      chords (pairing i) (fill s (W i)) + 6 ≤ ExteriorPrice.star (fill s (W i)) z := by
  have seed := T.seed i
  have noncentral : W i ≠ (fun _ => .center) := by
    intro allCenter
    rw [allCenter,T.center] at seed
    have chord : chords (pairing i) (fill s (fun _ => .center)) = 2 := by
      fin_cases i <;> cases s <;> simp [chords,pairing,fill,natural,siteDist,leftPrice,rightPrice,
        CenterSplit.uncross,outsidePair,Equiv.swap_apply_def,Fin.sum_univ_two]
    rw [chord] at seed; omega
  have off (z) : centralExtension (W i) z ≠ true := by
    intro h
    simp only [centralExtension,Bool.and_eq_true,center_iff] at h
    apply noncentral
    funext j
    fin_cases j
    · exact h.1.1.2
    · exact h.1.2
    · exact h.2
  have lower (z) := (below_roundUp _ _).trans (T.star (W i) z)
  refine ⟨noncentral,fun j => ?_,fun z => ?_,fun z large => ?_⟩
  · have h := (below_roundUp _ _).trans (T.split (W i) j)
    rw [seed] at h; omega
  · have h := lower z
    by_cases large : 6 < portSum (0,false) (fill s (W i)) z <;>
      simp [localLower,large,off z,seed] at h <;> omega
  · have h := lower z
    simp only [localLower,large,if_true,seed] at h
    omega

variable {B : CenterCase n m centerOrigin} {v : Fin B.G.nV} {D : FourFork B.G B.c v} {s : Terminal n m}

/-- Choose the three child minimizers once. For any additionally nominated
center the resulting witness instance has at most eleven root coordinates
on either side and obeys the table bounds on every small row. -/
theorem SingleArm.finite_table (S : SingleArm D s) (dual : ∀ H : Network n m, PinnedDuality H) :
    ∃ (W : Fin 3 → Row n m) (g : ∀ i : Fin 3, Pinned (D.permuted (pairing i)).network),
      (∀ i, g i ∈ minimizers _ (D.permuted (pairing i)).capacity ∧
        S.profileOf (W i) = profile D (extension D (pairing i) (g i))) ∧
      Table s W S.price ∧ ∀ z : Site n m,
      ∃ k l : ℕ, k ≤ 11 ∧ l ≤ 11 ∧ ∃ (f : Fin k ↪ Fin n) (g : Fin l ↪ Fin m)
        (s' : Terminal k l) (W' : Fin 3 → Row k l) (z' : Site k l),
        renameTerminal f g s' = s ∧ (∀ i, renameRow f g (W' i) = W i) ∧ relabel f g z' = z ∧
        Table s' W' (S.price ∘ renameRow f g) := by
  obtain ⟨W,g,h⟩ := S.sharp_rows dual
  have T : Table s W S.price := ⟨S.center_price,S.price_parity,fun U => (S.lower_rows dual U).1,
    fun U => (S.lower_rows dual U).2,fun i => (h i).2.2,S.uncross⟩
  refine ⟨W,g,fun i => ⟨(h i).1,(h i).2.1⟩,T,?_⟩
  intro z
  obtain ⟨k,l,hk,hl,f,g',s',W',z',own,seed,center⟩ := three_rows_support s W z
  exact ⟨k,l,hk,hl,f,g',s',W',z',own,seed,center,T.restrict f g' s' W' own seed⟩

end Multiflow.DoubleClique.Island.ExteriorPrice
