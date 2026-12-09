import Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorFiniteTable

/-! A minus-four row with an opposite selected natural root is incompatible
with two canonical same-companion witnesses. Two uncrossings use only the
common exterior function, with no price-three or price-four hypothesis. -/
namespace Multiflow.DoubleClique.Island.ExteriorPrice
open SingleArm SitePrice
variable {n m : ℕ}

def arrange (i : Fin 3) (p q r : Site n m) : Row n m :=
  fun j => if j=i then p else if j=i+1 then q else r

private theorem pair_arrange (op : Site n m → Site n m → Site n m) (i : Fin 3) (a b c x y z : Site n m) :
    pairRows op (arrange i a b c) (arrange i x y z) = arrange i (op a x) (op b y) (op c z) := by
  funext j; by_cases h : j=i <;> by_cases g : j=i+1 <;> simp [pairRows,arrange,h,g]

private theorem star_arrange (s : Terminal n m) (i : Fin 3) (a b c z : Site n m) :
    star (fill s (arrange i a b c)) z = siteDist z (natural s) + siteDist z a + siteDist z b + siteDist z c := by
  fin_cases i <;> simp [star,fill,arrange,Fintype.sum_prod_type,Fin.sum_univ_two,Fintype.sum_bool] <;> omega

private theorem noncentral_arrange (i : Fin 3) (a b c z : Site n m) (off : central a=false) :
    centralExtension (arrange i a b c) z=false := by fin_cases i <;> simp [centralExtension,arrange,off]

private theorem lower_off {s : Terminal n m} {W F} (T : Table s W F) (U : Row n m) (z : Site n m)
    (off : centralExtension U z=false) : 2 - (star (fill s U) z : ℤ) ≤ F U := by
  have rounded := T.star U z
  have le : localLower s U z ≤ roundUp (rowParity U) (localLower s U z) := by unfold roundUp; omega
  have low := le.trans rounded
  by_cases h : 6 < portSum (0,false) (fill s U) z <;> simp [localLower,h,off] at low <;> omega

private theorem geometry {s c b : Terminal n m} (same : dist s c=2) (cross : dist s b=1) :
    let A := natural s; let C := natural c; let B := natural b
    let M := meet B C
    meet C A = .center ∧ meet A C = .center ∧ meet C M = M ∧ join M C = C ∧
    central M=false ∧ siteDist .center M=1 ∧ siteDist C A=4 := by
  have imp {k} (i j : Fin k) : (if i=j then 0 else 2) ≠ (1:ℕ) := by split <;> decide
  dsimp only
  cases s <;> cases c <;> cases b <;>
    first
    | (solve | simp [dist] at same)
    | (solve | simp [dist,imp] at cross)
    | (simp only [dist] at same; split at same
       next _ => contradiction
       next ne => simp [natural,meet,join,central,siteDist,leftPrice,rightPrice,ne,Ne.symm ne])

private theorem natural_join (s : Terminal n m) (z : Site n m) : join (natural s) z=natural s := by cases s <;> rfl

/-- The three rows put (b,c,c), (c,s,c), (c,c,s) on cyclically ordered
ports. No ordering of the terminal roots is used. -/
theorem Table.no_opposite_two_companions {s : Terminal n m} {W F} (T : Table s W F)
    (i : Fin 3) (b c : Terminal n m) (same : dist s c=2) (cross : dist s b=1)
    (h₀ : F (arrange i (natural b) (natural c) (natural c)) ≤ -4)
    (h₁ : F (arrange i (natural c) (natural s) (natural c)) ≤ -2)
    (h₂ : F (arrange i (natural c) (natural c) (natural s)) ≤ -2) : False := by
  let A := natural s
  let C := natural c
  let B := natural b
  let M := meet B C
  obtain ⟨ca,ac,cm,mc,moff,mrad,far⟩ := geometry same cross
  have J (t : Terminal n m) (z : Site n m) : join (natural t) z = natural t := natural_join t z
  have jo (z : Site n m) : join .center z = z := rfl
  have mo (z : Site n m) : meet z .center = .center := by cases z <;> rfl
  have first := T.uncross (arrange i B C C) (arrange i C C A)
  simp only [pair_arrange,A,C,B,meet_self,ca,J] at first
  have mupper : F (arrange i M C .center) ≤ -3 := by dsimp only [A,C,B,M] at *; omega
  have second := T.uncross (arrange i C A C) (arrange i M C .center)
  simp only [pair_arrange,A,B,C,M,ac,cm,mo,J,mc,jo] at second
  have lo₁ := lower_off T (arrange i M .center .center) .center
    (noncentral_arrange i M .center .center .center moff)
  have lo₂ := lower_off T (arrange i C C C) C
    (noncentral_arrange i C C C C (by cases c <;> rfl))
  have ownRad : siteDist .center (natural s)=2 := by cases s <;> rfl
  have oo : siteDist (.center : Site n m) .center=0 := rfl
  dsimp only [A,B,C,M] at *
  rw [star_arrange,ownRad,mrad,oo] at lo₁
  rw [star_arrange,far,natural_self] at lo₂
  omega

end Multiflow.DoubleClique.Island.ExteriorPrice
