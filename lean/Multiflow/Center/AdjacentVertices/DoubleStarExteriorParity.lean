import Multiflow.Center.AdjacentVertices.DoubleStarExteriorLayout

/-! Midpoint parity for the genuine two-center exterior, including distinct
leaves meeting the same outside vertex. -/
namespace Multiflow.DoubleClique.DoubleStarExterior

open Island Island.EdgePriceQuery Island.ExteriorPrice
variable {n m a d : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {v w : Fin G.nV}

private theorem edge_parity (x y : Site n m) :
    (siteDist x y + midIndicator y) % 2 = (siteDist .center x) % 2 := by
  cases x <;> cases y <;> simp [siteDist,midIndicator,leftPrice,rightPrice] <;>
    split_ifs <;> decide

private theorem sum_parity {ι : Type*} [Fintype ι] (f g : ι → ℕ) (h : ∀ i, f i % 2 = g i % 2) :
    (∑ i, f i) % 2 = (∑ i, g i) % 2 := by
  classical
  suffices step : ∀ s : Finset ι, (∑ i ∈ s, f i) % 2 = (∑ i ∈ s, g i) % 2 from step _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp only [Finset.sum_insert hi]; rw [Nat.add_mod, h i, ih, ←Nat.add_mod]

def reference (G : Network n m) (c : Fin G.nE → ℕ) : ℤ :=
  2 * ((∑ t, degree G c (G.terminal t) : ℕ) : ℤ)

theorem Layout.parity (L : Layout G c v w a d) (even : InnerEuler G c) (U : Fin d → Site n m) :
    (price c v w L.portVertex (reference G c) U) % 2 = ((∑ i, midIndicator (U i) : ℕ) : ℤ) % 2 := by
  let f := minimizingPin c v w L.portVertex U
  let D := baseCost c v w f
  let rad := ∑ i, siteDist .center (f.val (L.portVertex i))
  let seams := ∑ i, siteDist (f.val (L.portVertex i)) (U i)
  let mid := ∑ i, midIndicator (U i)
  have arms (i : Fin a) : siteDist (.center : Site n m) (natural (L.armRoot i)) = 2 := by
    cases h : L.armRoot i <;> rfl
  have decomp : bill c (L.fill f .center .center) = D + 2*a + rad := by
    rw [L.fill_bill]
    simp [D,rad,Layout.localBill,arms,show siteDist (.center : Site n m) .center = 0 by rfl,mul_comm,Nat.add_assoc]
  obtain ⟨k,hk⟩ := pinnedCost_integer_of_euler c even (L.fill f .center .center)
  have dbl := bill_cast c (L.fill f .center .center)
  rw [hk, decomp] at dbl
  have eq : D + 2*a + rad = 2*k := by exact_mod_cast dbl
  have leaf : (seams + mid) % 2 = rad % 2 := by
    unfold seams mid rad
    rw [← Finset.sum_add_distrib]
    exact sum_parity _ _ (fun i => edge_parity (f.val (L.portVertex i)) (U i))
  change (↑(D + seams) - 2 * ((∑ t, degree G c (G.terminal t) : ℕ) : ℤ)) % 2 = (mid : ℤ) % 2
  omega

end Multiflow.DoubleClique.DoubleStarExterior
