import Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorPrice

/-! The two centers of a separated fork can carry independent labels.
Equal labels give the original star cost. Minimizing over the two labels
for fixed exterior data gives exactly the two physical child chords. -/
namespace Multiflow.DoubleClique.Island.NaturalFork
open CenterSplit ExteriorPrice
open private restrictPin extension_chords from Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorPrice
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {v : Fin G.nV}

noncomputable def splitCost (D : FourFork G c v) (h : Pinned G) (q : Fin 2 → Site n m) : ℝ :=
  D.exteriorScore h + ∑ i : Fin 2 × Bool, (siteDist (q i.1) (h.val (D.neighbor i)) : ℝ) / 2

theorem splitCost_diag (D : FourFork G c v) (h : Pinned G) (z : Site n m) :
    splitCost D h (fun _ => z) = pinnedCost c (D.atSite h z) := by
  simp only [splitCost,D.oldPrice_eq,D.exterior_unchanged,FourFork.starScore,D.atSite_arm]

private theorem splitCost_ends (D : FourFork G c v) (h : Pinned G) :
    2 * splitCost D h (fun k => h.val (D.neighbor (k,false))) =
      2 * D.exteriorScore h + (chords (Equiv.refl _) (labels D h) : ℝ) := by
  have self (u : Site n m) := (siteDist_eq_zero u u).mpr rfl
  simp [splitCost,chords,labels,Fintype.sum_prod_type,Fintype.sum_bool,Fin.sum_univ_two,self]
  ring

/-- Extend a child labeling and place each separated center at the first
endpoint of its child chord. -/
theorem splitCost_realizes (D : FourFork G c v) (g : Pinned D.network) :
    ∃ (h : Pinned G) (q : Fin 2 → Site n m), splitCost D h q = pinnedCost D.capacity g := by
  let σ := Equiv.refl (Fin 2 × Bool)
  let h := extension D σ g
  refine ⟨h,fun k => h.val (D.neighbor (k,false)),?_⟩
  have price := charge_eq D σ g
  rw [outside_eq,← extension_chords] at price
  change 2*D.exteriorScore h + (chords σ (labels D h) : ℝ) = 2*pinnedCost D.capacity g at price
  linarith only [splitCost_ends D h,price]

/-- Restrict an exterior labeling to the child. Triangle inequalities
across each separated center dominate the two shortcut lengths. -/
theorem child_le_splitCost (D : FourFork G c v) (h : Pinned G) (q : Fin 2 → Site n m) :
    ∃ g : Pinned D.network, pinnedCost D.capacity g ≤ splitCost D h q := by
  let σ := Equiv.refl (Fin 2 × Bool)
  let g := restrictPin (D.permuted σ) h
  refine ⟨g,?_⟩
  have price := split_price D σ h
  change 2*D.exteriorScore h + (chords σ (labels D h) : ℝ) = 2*pinnedCost D.capacity g at price
  have leg (i : Fin 2) : (siteDist (h.val (D.neighbor (i,false))) (h.val (D.neighbor (i,true))) : ℝ) ≤
      siteDist (q i) (h.val (D.neighbor (i,false))) + (siteDist (q i) (h.val (D.neighbor (i,true))) : ℝ) := by
    have h := siteDist_triangle (h.val (D.neighbor (i,false))) (q i) (h.val (D.neighbor (i,true)))
    rw [siteDist_symm _ (q i)] at h
    exact_mod_cast h
  simp only [splitCost,Fintype.sum_prod_type,Fintype.sum_bool,Fin.sum_univ_two]
  simp [σ,chords,labels,Fin.sum_univ_two] at price
  linarith only [price,leg 0,leg 1]

open private isMid site_parity from Multiflow.Existence.Splitting.DoubleCliqueSleeveRigidity

private theorem pair_delta (x y a b : Site n m) :
    ∃ j : ℤ, (siteDist y a : ℤ) + siteDist y b - siteDist x a - siteDist x b = 2*j := by
  have ya := site_parity y a
  have yb := site_parity y b
  have xa := site_parity x a
  have xb := site_parity x b
  refine ⟨((siteDist y a : ℤ) + siteDist y b - siteDist x a - siteDist x b) / 2,?_⟩
  cases hx : isMid x <;> cases hy : isMid y <;> cases ha : isMid a <;> cases hb : isMid b <;>
    simp [hx,hy,ha,hb] at ya yb xa xb <;> omega

/-- Changing the site of one paired center preserves integrality: its
two incident doubled distances change by an even total. -/
theorem splitCost_integer (D : FourFork G c v) (eu : InnerEuler G c) (h : Pinned G)
    (q : Fin 2 → Site n m) : ∃ k : ℕ, splitCost D h q = (k : ℝ) := by
  obtain ⟨b,atDiag⟩ := pinnedCost_integer_of_euler c eu (D.atSite h (q 0))
  rw [← splitCost_diag] at atDiag
  obtain ⟨j,delta⟩ := pair_delta (q 0) (q 1) (h.val (D.neighbor (1,false))) (h.val (D.neighbor (1,true)))
  have cast := congrArg ((↑) : ℤ → ℝ) delta
  push_cast at cast
  have bill : splitCost D h q = (((b : ℤ)+j : ℤ) : ℝ) := by
    simp only [splitCost,Fintype.sum_prod_type,Fin.sum_univ_two,Fintype.sum_bool] at atDiag ⊢
    push_cast
    linarith only [atDiag,cast]
  have nonneg : 0 ≤ splitCost D h q := by
    unfold splitCost FourFork.exteriorScore lengthOf
    positivity
  rw [bill] at nonneg
  have zpos : (0:ℤ) ≤ (b:ℤ)+j := by exact_mod_cast nonneg
  refine ⟨((b:ℤ)+j).toNat,?_⟩
  simpa only [← Int.cast_natCast (R := ℝ),Int.toNat_of_nonneg zpos] using bill

end Multiflow.DoubleClique.Island.NaturalFork
