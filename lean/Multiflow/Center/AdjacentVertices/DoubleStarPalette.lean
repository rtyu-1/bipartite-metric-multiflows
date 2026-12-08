import Multiflow.Center.ExteriorLabels.DoubleCliqueExteriorRenaming
import Multiflow.Model.Duality.DoubleCliquePinnedPadding

/-! A trace for two adjacent stars mentions only the roots in its witness
profiles. Unused names may be identified when a terminal group has fewer
than five elements. On the named coordinates the operations used in the
trace have exactly their original values. -/

namespace Multiflow.DoubleClique.DoubleStar.Palette

open Island SitePrice
variable {a b n m : ℕ}

/-- A palette records which of its root names occur in the pattern. -/
structure Names (a b : ℕ) where
  red : Set (Fin a)
  blue : Set (Fin b)

def Names.Supports (P : Names a b) : Site a b → Prop
  | .center => True
  | .left i => i ∈ P.red
  | .right j => j ∈ P.blue
  | .midpoint i j => i ∈ P.red ∧ j ∈ P.blue

/-- A name unused by the trace may take any value in the appropriate part. -/
structure Realization (P : Names a b) (n m : ℕ) where
  red : Fin a → Fin n
  blue : Fin b → Fin m
  red_inj : Set.InjOn red P.red
  blue_inj : Set.InjOn blue P.blue

variable {P : Names a b} (f : Realization P n m)

abbrev Realization.site (f : Realization P n m) : Site a b → Site n m := mapRoots f.red f.blue

private theorem red_eq (x y : Fin a) (hx : x∈P.red) (hy : y∈P.red) :
    f.red x = f.red y ↔ x = y := ⟨f.red_inj hx hy,congrArg _⟩
private theorem blue_eq (x y : Fin b) (hx : x∈P.blue) (hy : y∈P.blue) :
    f.blue x = f.blue y ↔ x = y := ⟨f.blue_inj hx hy,congrArg _⟩

theorem distance (x y : Site a b) (hx : P.Supports x) (hy : P.Supports y) :
    siteDist (f.site x) (f.site y) = siteDist x y := by
  cases x <;> cases y <;>
    simp_all [Realization.site, Names.Supports,mapRoots,siteDist,leftPrice,rightPrice, red_eq f,blue_eq f]

theorem meet_site (x y : Site a b) (hx : P.Supports x) (hy : P.Supports y) :
    meet (f.site x) (f.site y) = f.site (meet x y) := by
  cases x <;> cases y <;> simp_all [Realization.site, Names.Supports,mapRoots,meet,red_eq f,blue_eq f] <;>
    split_ifs <;> rfl

theorem join_site (x y : Site a b) (hx : P.Supports x) (hy : P.Supports y) :
    join (f.site x) (f.site y) = f.site (join x y) := by
  cases x <;> cases y <;> simp_all [Realization.site, Names.Supports,mapRoots,join,red_eq f,blue_eq f] <;>
    split_ifs <;> rfl

theorem meet_supported (P : Names a b) (x y : Site a b) (hx : P.Supports x) (hy : P.Supports y) :
    P.Supports (meet x y) := by
  cases x <;> cases y <;> simp_all [Names.Supports,meet] <;> split_ifs <;> simp_all [Names.Supports]

theorem join_supported (P : Names a b) (x y : Site a b) (hx : P.Supports x) (hy : P.Supports y) :
    P.Supports (join x y) := by
  cases x <;> cases y <;> simp_all [Names.Supports,join] <;> split_ifs <;> simp_all [Names.Supports]

end Multiflow.DoubleClique.DoubleStar.Palette
