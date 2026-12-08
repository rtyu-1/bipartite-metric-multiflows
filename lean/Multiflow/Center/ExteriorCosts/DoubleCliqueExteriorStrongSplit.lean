import Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorThreeFloor
import Multiflow.Center.ExteriorLabels.DoubleCliqueExteriorTailTests

/-! Strengthened split lower bounds on arbitrary rows of a physical star.
The parity of a chord sum is exactly the parity of the three labels. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.ExteriorPrice.JointCheck
open SingleArm SitePrice
open private chord_cyclic from Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorFourChord
open private orders flip test_flip from Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorSplitPair
variable {n m : ℕ}

private theorem site_parity (x y : Site n m) :
    (siteDist x y : ℤ) % 2 = ((midIndicator x : ℤ) + midIndicator y) % 2 := by
  cases x <;> cases y <;> simp [siteDist,leftPrice,rightPrice,midIndicator] <;> split_ifs <;> decide

private theorem chord_parity (s : Terminal n m) (U : Row n m) (i : Fin 3) :
    (chords (pairing i) (fill s U) : ℤ) % 2 = rowParity U % 2 := by
  rw [chord_cyclic, Nat.cast_add]
  have own : midIndicator (natural s) = 0 := by cases s <;> rfl
  have a := site_parity (natural s) (U i)
  have b := site_parity (U (i+1)) (U (i+2))
  rw [own] at a
  have reorder : rowParity U = (midIndicator (U i) : ℤ) + midIndicator (U (i+1)) + midIndicator (U (i+2)) := by
    let g (j : Fin 3) : ℤ := midIndicator (U j)
    change g 0 + g 1 + g 2 = g i + g (i+1) + g (i+2)
    fin_cases i
    · rfl
    · change g 0 + g 1 + g 2 = g 1 + g 2 + g 0
      omega
    · change g 0 + g 1 + g 2 = g 2 + g 0 + g 1
      omega
  rw [reorder]
  omega

variable {B : CenterCase n m centerOrigin} {v : Fin B.G.nV} {D : FourFork B.G B.c v}
  {s : Terminal n m}

private theorem strong_fee (S : SingleArm D s) (hn : 3≤n) (hm : 3≤m)
    (dual : ∀ H : Network n m, PinnedDuality H) (U : Row n m) (i : Fin 3) :
    strengthen (-2 - (chords (pairing i) (fill s U) : ℤ)) ≤ S.price U := by
  obtain ⟨W,_,_,T,_⟩ := S.finite_table dual
  have base := T.split U i
  unfold roundUp at base
  unfold strengthen
  split
  next long =>
    have h := S.strict_split_lower hn hm dual U i (by omega)
    have p := chord_parity s U i
    unfold roundUp at h
    omega
  next => omega

theorem strongLow_at_ports (S : SingleArm D s) (hn : 3≤n) (hm : 3≤m)
    (dual : ∀ H : Network n m, PinnedDuality H)
    (i j k : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k) (U : Row n m) :
    strongLow s (U i,U j,U k) ≤ S.price U := by
  have law := PriceThree.exterior_three_owner B dual
  have center : test s (U i,U j,U k) .center ≤ S.price U := by
    rcases orders i j k ij ik jk with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact test_sound S dual law i U _
    · have eq : (U i,U (i+2),U (i+1)) = flip (entries (i+1) U) := by fin_cases i <;> rfl
      rw [eq,test_flip]
      exact test_sound S dual law _ U _
  have fee (x y z : Fin 3) (xy : x≠y) (xz : x≠z) (yz : y≠z) :
      strengthen (-2 - (siteDist (natural s) (U x) + siteDist (U y) (U z) : ℕ)) ≤ S.price U := by
    have h := strong_fee S hn hm dual U x
    rw [chord_cyclic] at h
    rcases orders x y z xy xz yz with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h
    · simpa only [siteDist_symm (U (x+2)) (U (x+1))] using h
  exact max_le (max_le (low_at_ports S dual law i j k ij ik jk U) center)
    (max_le (fee i j k ij ik jk) (max_le (fee j k i jk ij.symm ik.symm) (fee k i j ik.symm jk.symm ij)))

theorem strongPair_at_ports (S : SingleArm D s) (hn : 3≤n) (hm : 3≤m)
    (dual : ∀ H : Network n m, PinnedDuality H) {W : Fin 3 → Row n m} (T : Table s W S.price)
    (i j k : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k) (U V : Row n m) :
    strongPair s (U i,U j,U k) (V i,V j,V k) (S.price U) (S.price V) := by
  let read (Z : Row n m) : Triple n m := (Z i,Z j,Z k)
  have bound := strongLow_at_ports S hn hm dual i j k ij ik jk
  have a := bound (pairRows meet U V)
  have b := bound (pairRows join U V)
  have c := bound (pairRows join V U)
  have joint := T.uncross U V
  change 2 * strongLow s (read (pairRows meet U V)) + strongLow s (read (pairRows join U V)) +
    strongLow s (read (pairRows join V U)) ≤ 2 * (S.price U + S.price V)
  dsimp only [read]
  omega

end Multiflow.DoubleClique.Island.ExteriorPrice.JointCheck
