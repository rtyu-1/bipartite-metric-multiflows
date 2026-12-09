import Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorParity
import Multiflow.Model.TerminalMetrics.DoubleCliqueSiteUncrossing

/-! The minimum exterior cost satisfies the same meet and directional
join inequality as the physical edge price, for arbitrary bank sizes. -/
namespace Multiflow.DoubleClique.Island.ExteriorPrice
noncomputable section
open scoped Classical
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {v : Fin G.nV} (D : FourFork G c v)

private def combine (op : Site n m → Site n m → Site n m) (idem : ∀ z, op z z = z)
    (f g : Pinned G) : Pinned G :=
  ⟨fun w => op (f.val w) (g.val w),fun t => by change op (f.val _) (g.val _) = _; rw [f.property,g.property,idem]⟩

def combineProfile (op : Site n m → Site n m → Site n m) (idem : ∀ z, op z z = z)
    (U V : Profile D) : Profile D :=
  profile D (combine op idem (minimizingPin D U) (minimizingPin D V))

theorem combination_at (op : Site n m → Site n m → Site n m) (idem : ∀ z, op z z = z)
    (U V : Profile D) (i : FourPorts) :
    (combineProfile D op idem U V).val i = op (U.val i) (V.val i) :=
  congrArg₂ op (congrFun (minimizing_labels D U) i) (congrFun (minimizing_labels D V) i)

private theorem exterior_inequality (f g : Pinned G) :
    2 * D.exteriorScore (combine SitePrice.meet SitePrice.meet_self f g) +
      D.exteriorScore (combine SitePrice.join SitePrice.join_self f g) +
      D.exteriorScore (combine SitePrice.join SitePrice.join_self g f) ≤
      2 * (D.exteriorScore f + D.exteriorScore g) := by
  let a := combine SitePrice.meet SitePrice.meet_self f g
  let b := combine SitePrice.join SitePrice.join_self f g
  let d := combine SitePrice.join SitePrice.join_self g f
  have edge (e : Fin G.nE) :
      2 * lengthOf a.val e + lengthOf b.val e + lengthOf d.val e ≤
        2 * (lengthOf f.val e + lengthOf g.val e) := by
    let u := (G.edge e).1
    let w := (G.edge e).2
    have h := SitePrice.edge_inequality (f.val u) (f.val w) (g.val u) (g.val w)
    have h' := (Nat.cast_le (α := ℝ)).mpr h
    push_cast at h'
    unfold lengthOf
    dsimp only [a,b,d,combine,u,w] at *
    linarith
  change 2 * D.exteriorScore a + D.exteriorScore b + D.exteriorScore d ≤ _
  unfold FourFork.exteriorScore
  rw [mul_add,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e _
  simpa only [← mul_assoc,← add_mul,mul_add] using
    mul_le_mul_of_nonneg_right (edge e) (Nat.cast_nonneg (α := ℝ) (c e))

theorem submodular (U V : Profile D) :
    2 * cost D (combineProfile D SitePrice.meet SitePrice.meet_self U V) +
      cost D (combineProfile D SitePrice.join SitePrice.join_self U V) +
      cost D (combineProfile D SitePrice.join SitePrice.join_self V U) ≤ 2 * (cost D U + cost D V) := by
  let f := minimizingPin D U
  let g := minimizingPin D V
  have m := cost_le D (combine SitePrice.meet SitePrice.meet_self f g)
  have l := cost_le D (combine SitePrice.join SitePrice.join_self f g)
  have r := cost_le D (combine SitePrice.join SitePrice.join_self g f)
  have both := exterior_inequality D f g
  change 2 * cost D (profile D _) + cost D (profile D _) + cost D (profile D _) ≤
    2 * ((2 * D.exteriorScore f - _) + (2 * D.exteriorScore g - _))
  linarith

end
end Multiflow.DoubleClique.Island.ExteriorPrice
