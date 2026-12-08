import Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorTwoCornerBounds
import Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorStrongSplit

/-! Interpret each uncrossing round in the same physical exterior table
at the two kept ports and the remaining port. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.ExteriorPrice
open SingleArm SitePrice JointCheck
open private natural_join from Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorBarrier
variable {n m : ℕ} {B : CenterCase n m centerOrigin} {v : Fin B.G.nV}
  {D : FourFork B.G B.c v} {s : Terminal n m}

private theorem ordered_sum (g : Fin 3 → ℤ) (i j k : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    g i + g j + g k = g 0 + g 1 + g 2 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> first | contradiction | (dsimp <;> omega)

theorem SingleArm.cornerBound_sound (S : SingleArm D s) (hn : 3≤n) (hm : 3≤m)
    (dual : ∀ H : Network n m, PinnedDuality H) (c : Terminal n m) (i j k : Fin 3)
    (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (pi : S.price (barrierRow s c i) = -2) (pj : S.price (barrierRow s c j) = -2) :
    ∀ l (U : Row n m), cornerBound s c l (U i,U j,U k) ≤ S.price U := by
  obtain ⟨W,_,_,T,_⟩ := S.finite_table dual
  let read (U : Row n m) : Triple n m := (U i,U j,U k)
  have inj : Function.Injective read := by
    intro U V eq
    have a := congrArg Prod.fst eq
    have b := congrArg (fun z : Triple n m => z.2.1) eq
    have c := congrArg (fun z : Triple n m => z.2.2) eq
    have cover := (by decide +kernel : ∀ i j k r : Fin 3, i≠j → i≠k → j≠k → r=i ∨ r=j ∨ r=k) i j k
    funext r
    rcases cover r ij ik jk with rfl | rfl | rfl
    · exact a
    · exact b
    · exact c
  intro l
  induction l with
  | zero => exact strongLow_at_ports S hn hm dual i j k ij ik jk
  | succ l ih =>
    intro U
    have step (r : Fin 3) (hr : S.price (barrierRow s c r) = -2) :
        cornerStep (cornerBound s c l) (read (barrierRow s c r)) (read U) ≤ S.price U := by
      let R := barrierRow s c r
      let M := pairRows meet U R
      let J := pairRows join U R
      have exactR : S.price R = -2 := hr
      have first : pairRows join R U = R := by
        funext h
        by_cases e : r = h <;> simp [R,pairRows,barrierRow,barrier,e,natural_join]
      have unc := T.uncross U R
      rw [first,exactR] at unc
      change 2*S.price M + S.price J + -2 ≤ 2*(S.price U + -2) at unc
      have m := ih M
      have j' := ih J
      let g := cornerBound s c l
      change g (read M) ≤ S.price M at m
      change g (read J) ≤ S.price J at j'
      change roundUp ((midIndicator (U i) : ℤ) + midIndicator (U j) + midIndicator (U k))
        (if read U = read J then 2*(g (read M)+1) else (2*(g (read M)+1) + g (read J)+1)/2) ≤ S.price U
      rw [ordered_sum (fun h => (midIndicator (U h) : ℤ)) i j k ij ik jk]
      apply S.lower_grid
      split
      next eq =>
        rw [← inj eq] at unc
        omega
      next => omega
    have first : read (barrierRow s c i) = (natural s,natural c,natural c) := by simp [read,barrierRow,barrier,ij,ik]
    have second : read (barrierRow s c j) = (natural c,natural s,natural c) := by simp [read,barrierRow,barrier,ij.symm,jk]
    apply max_le (ih U)
    exact max_le (first ▸ step i pi) (second ▸ step j pj)

end Multiflow.DoubleClique.Island.ExteriorPrice
