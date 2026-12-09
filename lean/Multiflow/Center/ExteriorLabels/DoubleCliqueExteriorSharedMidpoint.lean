import Multiflow.Center.ExteriorLabels.DoubleCliqueExteriorMidpointReverseScan
import Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorUnitChordPair

/-! When a price minus-three row repeats a midpoint, the reverse join
determines the common pin of each other row. Uncrossing those two rows
violates the star bound in every possible choice of their selected pins. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.ExteriorPrice
open SingleArm SitePrice JointCheck
open private chord_cyclic from Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorFourChord
open private orders from Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorSplitPair
variable {n m : ℕ}

private def pairTest (s : Terminal n m) (Y Z : Triple n m) (y z : ℤ) : Prop :=
  2 * low s (pair meet Y Z) + low s (pair join Y Z) + low s (pair join Z Y) ≤ 2 * (y+z)

set_option maxHeartbeats 800000 in
private theorem incompatible (s : Terminal n m) (M : Site n m) (a : Fin n) (b : Fin m)
    (p q u v : Site n m) (adj : siteDist (natural s) M = 1)
    (far : 3 ≤ siteDist (natural s) (.midpoint a b))
    (yNear : siteDist (natural s) q ≤ 1) (zNear : siteDist (natural s) v ≤ 1)
    (yFits : low s (p,q,p) ≤ secondFee s (p,q,p))
    (zFits : low s (u,v,u) ≤ secondFee s (u,v,u))
    (yPair : reverseTest s (M,.midpoint a b,.midpoint a b) (p,q,p))
    (zPair : reverseTest s (M,.midpoint a b,.midpoint a b) (u,v,u))
    (together : pairTest s (p,q,p) (u,u,v) (secondFee s (p,q,p)) (secondFee s (u,v,u))) :
    False := by
  cases s with
  | inl t =>
    have sep : t ≠ a := by intro e; simp [natural,siteDist,leftPrice,e] at far
    cases M <;> simp [natural,siteDist,leftPrice] at adj
    case left x => split at adj <;> contradiction
    case midpoint x d =>
      subst x
      obtain ⟨ne,rfl,hq⟩ := midpoint_left t a d b p q sep yNear yFits yPair
      obtain ⟨_,rfl,hv⟩ := midpoint_left t a d b u v sep zNear zFits zPair
      rcases hq with rfl|rfl <;> rcases hv with rfl|rfl <;>
        simp [pairTest,low,test,misturn,owned,central,secondFee,pair,meet,join,natural,
          siteDist,leftPrice,rightPrice,sep,Ne.symm sep,ne,Ne.symm ne,max_def] at together
  | inr t =>
    have sep : t ≠ b := by intro e; simp [natural,siteDist,rightPrice,e] at far
    cases M <;> simp [natural,siteDist,rightPrice] at adj
    case right x => split at adj <;> contradiction
    case midpoint d x =>
      subst x
      obtain ⟨ne,rfl,hq⟩ := midpoint_right t b d a p q sep yNear yFits yPair
      obtain ⟨_,rfl,hv⟩ := midpoint_right t b d a u v sep zNear zFits zPair
      rcases hq with rfl|rfl <;> rcases hv with rfl|rfl <;>
        simp [pairTest,low,test,misturn,owned,central,secondFee,pair,meet,join,natural,
          siteDist,leftPrice,rightPrice,sep,Ne.symm sep,ne,Ne.symm ne,max_def] at together

variable {B : CenterCase n m centerOrigin} {w : Fin B.G.nV} {D : FourFork B.G B.c w} {s : Terminal n m}

/-- Compare the first witness with the witness at an arbitrary second
port. The reverse join is a row of the same exterior function. -/
private theorem other_row (S : SingleArm D s) (hn : 3 ≤ n) (hm : 3 ≤ m)
    (dual : ∀ H : Network n m, PinnedDuality H) {W : Fin 3 → Row n m}
    (T : Table s W S.price) (i j k : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (price : S.price (W i) = -3) :
    let X := (W i i,W i j,W i k)
    let Y := (W j i,W j j,W j i)
    W j k = W j i ∧ S.price (W j) = secondFee s Y ∧ siteDist (natural s) (W j j) ≤ 1 ∧
      low s Y ≤ secondFee s Y ∧ reverseTest s X Y := by
  let read (U : Row n m) : Triple n m := (U i,U j,U k)
  let U := W i
  let V := W j
  let J := pairRows join V U
  have bound (A : Row n m) : low s (read A) ≤ S.price A :=
    low_at_ports S dual (PriceThree.exterior_three_owner B dual) i j k ij ik jk A
  obtain ⟨tie,shape⟩ := S.sharp_rows_repeated hn hm dual T j
  have eq : W j k = W j i := by
    rcases orders j i k ij.symm jk ik with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact tie.symm
    · exact tie
  have near : siteDist (natural s) (W j j) ≤ 1 := by
    rcases shape with ⟨_,own⟩|⟨_,one,_⟩
    · rw [own,natural_self]; decide
    · exact one.le
  have fee : S.price V = secondFee s (read V) := by
    change S.price (W j) = _
    rw [T.seed j,chord_cyclic]
    rcases orders j i k ij.symm jk ik with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp [secondFee,read,V,siteDist_symm]
  have first := T.uncross U V
  have second := T.uncross U J
  have hM := bound (pairRows meet U V)
  have hL := bound (pairRows join U V)
  have hN := bound (pairRows meet U J)
  have hP := bound (pairRows join U J)
  have hQ := bound (pairRows join J U)
  change S.price U = -3 at price
  let budget := 2 * (-3 + secondFee s (read V)) - 2 * low s (read (pairRows meet U V)) -
    low s (read (pairRows join U V))
  have current : 2 * S.price (pairRows meet U V) + S.price (pairRows join U V) + S.price J ≤
      2 * (S.price U + S.price V) := first
  have upper : S.price J ≤ budget := by dsimp only [budget]; omega
  have joint : reverseTest s (read U) (read V) := ⟨(bound J).trans upper,by
    change 2 * low s (read (pairRows meet U J)) + low s (read (pairRows join U J)) +
      low s (read (pairRows join J U)) ≤ 2 * (-3 + budget)
    omega⟩
  have fit := (bound V).trans_eq fee
  refine ⟨eq,?_⟩
  have result : S.price V = secondFee s (read V) ∧ siteDist (natural s) (W j j) ≤ 1 ∧
      low s (read V) ≤ secondFee s (read V) ∧ reverseTest s (read U) (read V) :=
    ⟨fee,near,fit,joint⟩
  simpa only [U,V,read,eq] using result

/-- A sharp row of price minus three cannot have a midpoint as its
common remote label. Both opposite-side coordinates may coincide. -/
theorem SingleArm.minus_three_no_midpoint_tail (S : SingleArm D s) (hn : 3≤n) (hm : 3≤m)
    (dual : ∀ H : Network n m, PinnedDuality H) {W : Fin 3 → Row n m}
    (T : Table s W S.price) (i : Fin 3) (price : S.price (W i) = -3)
    (a : Fin n) (b : Fin m) : W i (i+1) ≠ .midpoint a b := by
  intro hit
  let j := i+1
  let k := i+2
  obtain ⟨adj,tie,far⟩ := S.minus_three_repeated dual (PriceThree.exterior_three_owner B dual) T i price
  have ij : i≠j := by fin_cases i <;> decide
  have ik : i≠k := by fin_cases i <;> decide
  have jk : j≠k := by fin_cases i <;> decide
  obtain ⟨ye,yv,yn,yl,yJ⟩ := other_row S hn hm dual T i j k ij ik jk price
  obtain ⟨ze,zv,zn,zl,zJ⟩ := other_row S hn hm dual T i k j ik ij jk.symm price
  have h₁ : W i j = .midpoint a b := hit
  have h₂ : W i k = .midpoint a b := tie.symm.trans hit
  rw [h₁,h₂] at yJ zJ
  apply incompatible s (W i i) a b (W j i) (W j j) (W k i) (W k k)
    adj (hit ▸ far) yn zn yl zl yJ zJ
  let read (U : Row n m) : Triple n m := (U i,U j,U k)
  have bound (A : Row n m) : low s (read A) ≤ S.price A :=
    low_at_ports S dual (PriceThree.exterior_three_owner B dual) i j k ij ik jk A
  have m := bound (pairRows meet (W j) (W k))
  have l := bound (pairRows join (W j) (W k))
  have r := bound (pairRows join (W k) (W j))
  have joint := T.uncross (W j) (W k)
  have together : pairTest s (read (W j)) (read (W k)) (S.price (W j)) (S.price (W k)) := by
    change 2 * low s (read (pairRows meet (W j) (W k))) + low s (read (pairRows join (W j) (W k))) +
      low s (read (pairRows join (W k) (W j))) ≤ 2 * (S.price (W j) + S.price (W k))
    omega
  simpa only [read,ye,ze,yv,zv] using together

end Multiflow.DoubleClique.Island.ExteriorPrice
