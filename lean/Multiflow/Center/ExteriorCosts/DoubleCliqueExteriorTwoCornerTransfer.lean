import Multiflow.Center.ExteriorLabels.DoubleCliqueExteriorTwoCornerRelabel
import Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorTwoCornerCompact

/-! The two-half corner test holds for any size of either terminal bank. -/
namespace Multiflow.DoubleClique.Island.ExteriorPrice.JointCheck
open CornerCheck
variable {n m : ℕ}

theorem two_corner_check (_hn : 3 ≤ n) (_hm : 3 ≤ m) (s c : Terminal n m)
    (sc : dist s c = 2) (U : Triple n m) : TwoCornerCheck s c U := by
  exact transfer_two TwoCornerCheck mapped_corner_check
    (fun ⟨p,q,r⟩ => twoCorner_compact p q r) s c sc U

end Multiflow.DoubleClique.Island.ExteriorPrice.JointCheck
