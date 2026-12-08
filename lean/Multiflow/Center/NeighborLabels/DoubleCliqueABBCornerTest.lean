import Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorMeetCheck

/-! A lower bound for the all-half corner. Two copies of the true root and
the three exterior labels give five ends. Any two disjoint pairs give a
lower bound on the cost of attaching those ends to a common center. -/
namespace Multiflow.DoubleClique.Island.ExteriorPrice.ABBCorner
open SingleArm SitePrice JointCheck
variable {n m : ℕ}

def matching (s : Terminal n m) (U : Triple n m) : ℕ :=
  let a := siteDist (natural s) U.1
  let b := siteDist (natural s) U.2.1
  let c := siteDist (natural s) U.2.2
  max (max (a+b) (max (a+c) (b+c)))
    (max (a+siteDist U.2.1 U.2.2) (max (b+siteDist U.2.2 U.1) (c+siteDist U.1 U.2.1)))

theorem matching_le (s : Terminal n m) (U : Triple n m) (z : Site n m) :
    matching s U ≤ 2*siteDist z (natural s)+siteDist z U.1+siteDist z U.2.1+siteDist z U.2.2 := by
  have a := siteDist_triangle (natural s) z U.1
  have b := siteDist_triangle (natural s) z U.2.1
  have c := siteDist_triangle (natural s) z U.2.2
  have d := siteDist_triangle U.1 z U.2.1
  have e := siteDist_triangle U.2.1 z U.2.2
  have f := siteDist_triangle U.2.2 z U.1
  rw [siteDist_symm (natural s) z] at a b c
  rw [siteDist_symm U.1 z] at d
  rw [siteDist_symm U.2.1 z] at e
  rw [siteDist_symm U.2.2 z] at f
  simp only [matching,max_le_iff]
  omega

def gap (k : ℕ) : ℤ := if k=0 then -2 else -(k:ℤ)

def base (s : Terminal n m) (U : Triple n m) : ℤ :=
  let a := siteDist (natural s) U.1 + siteDist U.2.1 U.2.2
  let b := siteDist (natural s) U.2.1 + siteDist U.2.2 U.1
  let c := siteDist (natural s) U.2.2 + siteDist U.1 U.2.1
  max (max (gap a) (max (gap b) (gap c)))
    (max (starBound s U .center) (starBound s U (natural s)))

def costTest (s : Terminal n m) (U V : Triple n m) : ℤ :=
  2*base s (pair meet U V) + base s (pair join U V) + base s (pair join V U)

def check (s c b d : Terminal n m) (U : Triple n m) : Prop :=
  let X : Triple n m := (natural s,natural c,natural c)
  let Y : Triple n m := (natural b,natural s,natural b)
  let Z : Triple n m := (natural d,natural d,natural s)
  let v := (-(matching s U:ℤ)-1)/2
  let test := fun V => 2*(v-2) < costTest s U V
  v < base s U ∨ test X ∨ test Y ∨ test Z ∨ test (pair meet X Y) ∨
    test (pair meet X Z) ∨ test (pair meet Y Z)

instance (s c b d : Terminal n m) (U : Triple n m) : Decidable (check s c b d U) := by
  unfold check
  infer_instance

end Multiflow.DoubleClique.Island.ExteriorPrice.ABBCorner
