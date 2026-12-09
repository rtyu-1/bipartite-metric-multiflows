import Multiflow.Center.AdjacentVertices.DoubleStarExteriorParity
import Multiflow.Center.Configuration.DoubleCliqueNoPriceFour

/-! The unmodified two-star extension and each permitted one-third
capacity extension, charged on the physical graph before gluing. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.DoubleStarExterior

open Island Island.EdgePriceQuery
open scoped Classical
variable {n m a d : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {v w : Fin G.nV}

inductive Modification (d : ℕ)
  | full
  | common
  | port (i : Fin d)
deriving DecidableEq

namespace Layout
open private joined_length fill_side from Multiflow.Center.AdjacentVertices.DoubleStarExteriorLayout

variable (L : Layout G c v w a d)

def keptBill (s : Modification d) (u z : Site n m) (U : Fin d → Site n m) : ℕ :=
  3 * (∑ i, siteDist (if L.armSide i then z else u) (natural (L.armRoot i))) +
  (if s = .common then 1 else 3) * siteDist u z +
    ∑ i, (if s = .port i then 1 else 3) * siteDist (if L.portSide i then z else u) (U i)

private def discount (s : Modification d) (u z : Site n m) (U : Fin d → Site n m) : ℕ :=
  match s with
  | .full => 0
  | .common => siteDist u z
  | .port i => siteDist (if L.portSide i then z else u) (U i)

private theorem triple (s : Modification d) (u z : Site n m) (U : Fin d → Site n m) :
    3 * L.localBill u z U = L.keptBill s u z U + 2 * L.discount s u z U := by
  cases s with
  | full => simp [localBill,keptBill,discount,mul_add,Finset.mul_sum]; omega
  | common => simp [localBill,keptBill,discount,mul_add,Finset.mul_sum]; omega
  | port i =>
    let f (j : Fin d) := siteDist (if L.portSide j then z else u) (U j)
    have ports : (∑ j, 3 * f j) = (∑ j, (if i=j then 1 else 3) * f j) + 2*f i := by
      have t (j) : 3*f j = (if i=j then 1 else 3)*f j + (if j=i then 2*f i else 0) := by
        by_cases h : i=j
        · subst j; simp; omega
        · simp [h,Ne.symm h]
      rw [Finset.sum_congr rfl (fun j _ => t j),Finset.sum_add_distrib]
      simp
    simp only [localBill,keptBill,discount,Modification.noConfusion,reduceCtorEq,if_false,
      Modification.port.injEq,mul_add,Finset.mul_sum]
    dsimp only [f] at ports
    omega

private theorem unchanged (u z : Site n m) (X U : Fin d → Site n m) (s : Modification d) :
    L.keptBill s u z X ≤ L.keptBill s u z U + 3 * ∑ i, siteDist (X i) (U i) := by
  have step (i : Fin d) :
      (if s=.port i then 1 else 3) * siteDist (if L.portSide i then z else u) (X i) ≤
      (if s=.port i then 1 else 3) * siteDist (if L.portSide i then z else u) (U i) +
      3 * siteDist (X i) (U i) := by
    have h := siteDist_triangle (if L.portSide i then z else u) (U i) (X i)
    rw [siteDist_symm (U i) (X i)] at h
    split <;> omega
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => step i)
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at total
  unfold keptBill
  omega

private theorem common_ord : IsOrdinaryEdge G (L.edge (.inl ())) := by
  rcases L.common with h|h <;> simp only [IsOrdinaryEdge,h] <;> exact ⟨by first | exact L.leftOrd | exact L.rightOrd,by first | exact L.leftOrd | exact L.rightOrd⟩

private theorem port_ord (far : ∀ i t, L.portVertex i ≠ G.terminal t) (i) :
    IsOrdinaryEdge G (L.edge (.inr (.inr i))) := by
  have side : ∀ t, (if L.portSide i then w else v) ≠ G.terminal t := by
    cases L.portSide i <;> first | exact L.leftOrd | exact L.rightOrd
  rcases L.port i with h|h <;> simp only [IsOrdinaryEdge,h] <;>
    exact ⟨by first | exact side | exact far i,by first | exact side | exact far i⟩

private theorem discounted_lower {B : CenterCase n m centerOrigin}
    (dual : ∀ H : Network n m, PinnedDuality H) (j : Fin B.G.nE) (ordinary : IsOrdinaryEdge B.G j)
    (f : Pinned B.G) : 3 * reference B.G B.c + 2 * (edgeLength f j : ℤ) ≤ 3 * (bill B.c f : ℤ) := by
  have h := PriceThree.lower B j ordinary (fun g hg => B.no_price_four dual g hg j ordinary) f
  rw [PriceThree.fee_eq] at h
  have eq := bill_cast B.c f
  change terminalCeiling B.G B.c ≤ pinnedCost B.c f - (edgeLength f j : ℝ) / 3 at h
  let K := ∑ t, degree B.G B.c (B.G.terminal t)
  have cap : terminalCeiling B.G B.c = (K : ℝ) := by simp [terminalCeiling,K]
  rw [cap] at h
  change 3*(2*(K:ℤ))+2*↑(edgeLength f j) ≤ _
  exact_mod_cast (show (3:ℝ)*(2*(K:ℝ))+2*↑(edgeLength f j) ≤ 3*↑(bill B.c f) by linarith only [h,eq])

theorem keep_lower {B : CenterCase n m centerOrigin} {v w : Fin B.G.nV} (L : Layout B.G B.c v w a d)
    (dual : ∀ H : Network n m, PinnedDuality H) (far : ∀ i t, L.portVertex i ≠ B.G.terminal t)
    (s : Modification d) (U : Fin d → Site n m) (u z : Site n m) :
    -(L.keptBill s u z U : ℤ) ≤ 3 * price B.c v w L.portVertex (reference B.G B.c) U := by
  let f := minimizingPin B.c v w L.portVertex U
  let X := fun i => f.val (L.portVertex i)
  let g := L.fill f u z
  have base : 3*reference B.G B.c + 2*(L.discount s u z X : ℤ) ≤ 3*(bill B.c g : ℤ) := by
    cases s with
    | full => simpa [discount] using (show 3*reference B.G B.c ≤ 3*(bill B.c g : ℤ) by
                have h := discounted_lower dual _ L.common_ord g
                have nn := Int.ofNat_zero_le (edgeLength g (L.edge (.inl ())))
                omega)
    | common =>
      have h := discounted_lower dual _ L.common_ord g
      simpa only [joined_length _ L.common,g,fill_left,fill_right,discount] using h
    | port i =>
      have h := discounted_lower dual _ (L.port_ord far i) g
      simpa only [joined_length _ (L.port i),g,fill_side,fill_port,discount,X] using h
  have rejoin := L.fill_bill f u z
  change bill B.c g = baseCost B.c v w f + L.localBill u z X at rejoin
  rw [rejoin] at base
  have identity := congrArg (fun k : ℕ => (k : ℤ)) (L.triple s u z X)
  have short := Int.ofNat_le.mpr (L.unchanged u z X U s)
  change _ ≤ 3*((rowCost B.c v w L.portVertex U f : ℤ)-_)
  unfold rowCost
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at identity short base ⊢
  dsimp only [X] at short
  linarith only [identity,short,base]

end Layout
end Multiflow.DoubleClique.DoubleStarExterior
