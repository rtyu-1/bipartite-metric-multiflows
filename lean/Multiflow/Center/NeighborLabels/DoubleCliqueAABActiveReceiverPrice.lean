import Multiflow.Center.NeighborLabels.DoubleCliqueAdjacentArmTransport
import Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorBarrier

/-! Transport the inactive blocker of an AAB vertex across one of its
active edges, retaining both unknown neighboring labels at the receiver. -/
variable {centerOrigin : Karzanov.DoubleClique.Island.CenterOrigin}

namespace Karzanov.DoubleClique.Island.ExteriorPrice
open SingleArm
open private filled from Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorGate
open private label_at price_le_at_pin from Multiflow.Center.NeighborLabels.DoubleCliqueAdjacentArmTransport
variable {n m : ℕ} {B : CenterCase n m centerOrigin} {v w : Fin B.G.nV}
  {D : FourFork B.G B.c v} {E : FourFork B.G B.c w} {s t : Terminal n m}

private theorem reordered_star (U : Row n m) (z : Site n m) (h p q : Fin 3)
    (hp : h≠p) (hq : h≠q) (pq : p≠q) :
    star (fill t U) z = siteDist z (natural t) + siteDist z (U h) + siteDist z (U p) + siteDist z (U q) := by
  fin_cases h <;> fin_cases p <;> fin_cases q <;>
    simp_all [star,fill,Fintype.sum_prod_type,Fin.sum_univ_two,Fintype.sum_bool] <;> omega

/-- Reinsertion at the source's terminal label costs four doubled units.
At the receiving star the shared port and its terminal arm each cost two,
besides the distances to the two as-yet unrestricted labels. -/
theorem SingleArm.aab_active_receiver_price (S : SingleArm D s) (T : SingleArm E t)
    (i k h p q : Fin 3) (ik : i≠k) (hp : h≠p) (hq : h≠q) (pq : p≠q)
    (across : D.neighbor (port i)=w) (back : E.neighbor (port h)=v)
    (b : Terminal n m) (st : dist s t=2) (sb : dist s b=1)
    (sharp : S.price (barrierRow s b k) = -2) :
    ∃ U : Row n m, U h=natural s ∧
      T.price U ≤ -2 - (siteDist (natural b) (U p) : ℤ) - siteDist (natural b) (U q) := by
  let V := barrierRow s b k
  let f := minimizingPin D (S.profileOf V)
  let g := D.atSite f (natural s)
  let U (j : Fin 3) := g.val (E.neighbor (port j))
  have shared : U h=natural s := by change g.val (E.neighbor (port h))=_; rw [back]; exact D.atSite_here ..
  have pin := congrFun (minimizing_labels D (S.profileOf V)) (port i)
  change f.val (D.neighbor (port i))=fill s V (port i) at pin
  rw [filled] at pin
  have gw : g.val w=natural b := by
    rw [← across]
    simpa only [g,FourFork.atSite,if_neg (D.away _),V,barrierRow,barrier,if_neg ik.symm] using pin
  have charge : star (fill s V) (natural s)=4 := by
    fin_cases k <;>
      simp [star,fill,V,barrierRow,barrier,Fintype.sum_prod_type,Fintype.sum_bool,Fin.sum_univ_two,natural_self,natural_distance,sb]
  have send := extension_price D (S.profileOf V) (natural s)
  change cost D (S.profileOf V) + (star (fill s V) (natural s) : ℝ) =
      2*(pinnedCost B.c g-terminalCeiling B.G B.c) at send
  rw [← S.cast_price,show S.price V = -2 from sharp,charge] at send
  have recv := price_le_at_pin T U g (label_at T U g (fun _ => rfl))
  have bs : dist b s=1 := by
    have h := siteDist_symm (natural b) (natural s)
    rw [natural_distance,natural_distance,sb] at h
    omega
  have bt : dist b t=1 := by
    cases s <;> cases b <;> cases t <;> simp_all [dist] <;> split at sb <;> contradiction
  rw [gw,reordered_star U _ h p q hp hq pq,shared,natural_distance b t,bt,natural_distance b s,bs] at recv
  norm_num at send recv
  refine ⟨U,shared,?_⟩
  exact_mod_cast (show (T.price U : ℝ) ≤ -2 - (siteDist (natural b) (U p) : ℝ) - siteDist (natural b) (U q) by
    linarith only [send,recv])

end Karzanov.DoubleClique.Island.ExteriorPrice
