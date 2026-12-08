import Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorFourChord
import Multiflow.Center.SplitPrices.DoubleCliquePriceFourOriginalGate

/-! A physical four-price gate strengthens the finite row lower bound.
At doubled slack two the true arm has price two and both ordinary side
legs have price zero. This excludes the extremal four-chord seed. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.ExteriorPrice.SingleArm
open CutParity
open private price_arm from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourMatching
open private star_cyclic from Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorFourChord
variable {n m : ℕ} {B : CenterCase n m centerOrigin} {v : Fin B.G.nV} {D : FourFork B.G B.c v} {s : Terminal n m}

def port : Fin 3 → FourPorts := ![(0,true),(1,false),(1,true)]

private theorem other (i : Fin 3) : port i ≠ (0,false) := by fin_cases i <;> decide
private theorem port_inj : Function.Injective port := by decide +kernel
private theorem filled (U : Row n m) (i : Fin 3) : fill s U (port i) = U i := by fin_cases i <;> rfl

theorem gate_at_two (S : SingleArm D s) (dual : ∀ H : Network n m, PinnedDuality H)
    (U : Row n m) (z : Site n m) (i : Fin 3) (four : siteDist z (U i) = 4)
    (two : S.price U + (star (fill s U) z : ℤ) = 2) :
    siteDist z (natural s) = 2 ∧ ∀ j, j≠i → siteDist z (U j) = 0 := by
  let P := S.profileOf U
  let f := D.atSite (minimizingPin D P) z
  have ext := extension_price D P z
  have cast := S.cast_price U
  have two' : (S.price U : ℝ) + (star (fill s U) z : ℝ) = 2 := by exact_mod_cast two
  have slack : pinnedCost B.c f = terminalCeiling B.G B.c + 1 := by
    change cost D (S.profileOf U) + (star (fill s U) z : ℝ) = 2*(pinnedCost B.c f - terminalCeiling B.G B.c) at ext
    linarith
  have mid : f.val v = z := D.atSite_here _ _
  have label (j : Fin 3) : f.val (D.neighbor (port j)) = U j := by
    have h := congrFun (minimizing_labels D P) (port j)
    change (minimizingPin D P).val (D.neighbor (port j)) = fill s U (port j) at h
    simpa [f,FourFork.atSite,D.away,filled] using h
  have fee (j : Fin 3) : PriceFour.price f (D.arm (port j)) = siteDist z (U j) := by
    rw [price_arm,mid,label]
  obtain ⟨a,b,t,h,root,_,_,own,opp,_,_,zero⟩ := PriceFour.original_gate B dual D f slack (port i)
    ((fee i).trans four) (S.ordinary _ (other i))
  have only : h=(0,false) := by by_contra ne; exact S.ordinary h ne t own
  subst h
  have ts : s=t := B.G.terminal_injective (S.root.symm.trans own)
  have za := mid.symm.trans root
  refine ⟨?_,?_⟩
  · rw [za,ts,natural_distance,opp]
  · intro j ne
    exact (fee j).symm.trans (zero (port j) (other j) (port_inj.ne ne)).1

/-- A failed gate forces at least four units of doubled restoration slack. -/
theorem gate_lower (S : SingleArm D s) (dual : ∀ H : Network n m, PinnedDuality H)
    (U : Row n m) (z : Site n m) (i : Fin 3) (four : siteDist z (U i) = 4)
    (bad : siteDist z (natural s) ≠ 2 ∨ ∃ j, j≠i ∧ siteDist z (U j) ≠ 0) :
    4 ≤ S.price U + (star (fill s U) z : ℤ) := by
  let P := S.profileOf U
  have cast := S.cast_price U
  obtain ⟨k,even⟩ := integral_slack D P z
  change cost D (S.profileOf U) + (star (fill s U) z : ℝ) = 2*(k:ℝ) at even
  rw [← cast] at even
  have even' : S.price U + (star (fill s U) z : ℤ) = 2*k := by exact_mod_cast even
  have notCenter : z ≠ .center := by
    intro eq
    rw [eq] at four
    cases h : U i <;> simp [h,siteDist] at four
  have base := noncentral_lower D P z (Or.inl notCenter)
  change 2 ≤ cost D (S.profileOf U) + (star (fill s U) z : ℝ) at base
  rw [← cast] at base
  have ge : 2 ≤ S.price U + (star (fill s U) z : ℤ) := by exact_mod_cast base
  have noTwo : S.price U + (star (fill s U) z : ℤ) ≠ 2 := by
    intro two
    have gate := S.gate_at_two dual U z i four two
    rcases bad with h|⟨j,ne,h⟩
    · exact h gate.1
    · exact h (gate.2 j ne)
  omega

/-- Physical split seeds have price at least minus five, even before the
general exclusion of ordinary edges of price four. -/
theorem seed_floor_five (S : SingleArm D s) (dual : ∀ H : Network n m, PinnedDuality H)
    {W : Fin 3 → Row n m} (T : Table s W S.price) (i : Fin 3) :
    -5 ≤ S.price (W i) := by
  have seed := T.seed i
  have range := T.seed_range i
  by_contra! low
  have four : chords (pairing i) (fill s (W i))=4 := by omega
  obtain ⟨p,q,sp,sq,pq,hi,hj,hk⟩ := T.four_chord_shape i four
  have qs : siteDist (natural q) (natural s) = 4 := by rw [siteDist_symm,natural_distance,sq]
  have qp : siteDist (natural q) (natural p) = 4 := by rw [siteDist_symm,natural_distance,pq]
  have geo : star (fill s (W i)) (natural q) = 8 := by
    rw [star_cyclic s (W i) i,hi,hj,hk,qs,qp,natural_self]
  have strong := S.gate_lower dual (W i) (natural q) i (hi ▸ qp) (Or.inl (by omega))
  rw [geo] at strong
  omega

end Multiflow.DoubleClique.Island.ExteriorPrice.SingleArm
