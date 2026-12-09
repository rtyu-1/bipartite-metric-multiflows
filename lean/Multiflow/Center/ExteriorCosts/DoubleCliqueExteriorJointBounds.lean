import Multiflow.Center.ExteriorLabels.DoubleCliqueExteriorTwoShape

/-! One uncrossing compares the two rows (O,c,c) and (p,q,r), with q on
the specified port of the second split. A repeated output has the known
price of that witness. The four lower tests on each output use only the
true root and its three labels. -/
namespace Multiflow.DoubleClique.Island.ExteriorPrice.JointCheck
open SitePrice
variable {n m : ℕ}

abbrev Triple (n m : ℕ) := Site n m × Site n m × Site n m

def misturn (own : Bool) (a b c : ℕ) : Bool :=
  a==3 && (b>1 || c>1 || !own)

def owned (s : Terminal n m) : Site n m → Bool
  | .left i => decide (Sum.inl i=s)
  | .right j => decide (Sum.inr j=s)
  | _ => true

def test (s : Terminal n m) (X : Triple n m) (z : Site n m) : ℤ :=
  let a := siteDist z X.1
  let b := siteDist z X.2.1
  let c := siteDist z X.2.2
  let t := owned s z
  let h : ℤ := if a==4 || b==4 || c==4 || misturn t a b c || misturn t b a c || misturn t c a b then 4
    else if SingleArm.central z && SingleArm.central X.1 && SingleArm.central X.2.1 && SingleArm.central X.2.2 then 0 else 2
  h - (siteDist z (natural s) + a + b + c : ℕ)

def low (s : Terminal n m) (X : Triple n m) : ℤ :=
  max (max (test s X (natural s)) (test s X X.1)) (max (test s X X.2.1) (test s X X.2.2))

def pair (op : Site n m → Site n m → Site n m) (X Y : Triple n m) : Triple n m :=
  (op X.1 Y.1,op X.2.1 Y.2.1,op X.2.2 Y.2.2)

def known (s : Terminal n m) (X Y : Triple n m) (v : ℤ) (Z : Triple n m) : ℤ :=
  if Z=Y then v else if Z=X then -4 else low s Z

def secondFee (s : Terminal n m) (Y : Triple n m) : ℤ :=
  -2 - (siteDist (natural s) Y.2.1 + siteDist Y.1 Y.2.2 : ℕ)

def consistent (s : Terminal n m) (X Y : Triple n m) : Prop :=
  let v := secondFee s Y
  2 * known s X Y v (pair meet X Y) + known s X Y v (pair join X Y) + known s X Y v (pair join Y X) ≤ 2*(-4+v)

end Multiflow.DoubleClique.Island.ExteriorPrice.JointCheck
