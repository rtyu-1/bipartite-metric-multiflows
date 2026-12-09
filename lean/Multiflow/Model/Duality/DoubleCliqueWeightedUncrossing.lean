import Multiflow.Model.TerminalMetrics.DoubleCliqueSiteUncrossing
import Multiflow.Model.Duality.DoubleCliqueFreeDuality

/-! Meet and the two directional joins preserve simultaneous tightness
for an arbitrary nonnegative real physical capacity vector. -/
namespace Multiflow.DoubleClique.Island.SitePrice
noncomputable section
open scoped Classical
variable {n m : ℕ} {G : Network n m}

def combine (op : Site n m → Site n m → Site n m) (idem : ∀ z, op z z = z)
    (f g : Pinned G) : Pinned G :=
  ⟨fun v => op (f.val v) (g.val v),fun t => by change op (f.val _) (g.val _) = _; rw [f.property,g.property,idem]⟩

abbrev pinMeet (f g : Pinned G) := combine meet meet_self f g
abbrev pinJoin (f g : Pinned G) := combine join join_self f g

def fee (cap : Fin G.nE → ℝ) (f : Pinned G) : ℝ := ∑ e, lengthOf f.val e * cap e

theorem fee_uncross (cap : Fin G.nE → ℝ) (nonneg : ∀ e, 0 ≤ cap e) (f g : Pinned G) :
    2 * fee cap (pinMeet f g) + fee cap (pinJoin f g) + fee cap (pinJoin g f) ≤
      2 * (fee cap f + fee cap g) := by
  have term (e : Fin G.nE) :
      2 * lengthOf (pinMeet f g).val e + lengthOf (pinJoin f g).val e + lengthOf (pinJoin g f).val e ≤
        2 * (lengthOf f.val e + lengthOf g.val e) := by
    obtain ⟨u,v,eq⟩ : ∃ u v, G.edge e = (u,v) := ⟨_,_,(Prod.eta _).symm⟩
    have h := (Nat.cast_le (α := ℝ)).mpr (edge_inequality (f.val u) (f.val v) (g.val u) (g.val v))
    push_cast at h
    simp only [lengthOf,eq,pinMeet,pinJoin,combine] 
    linarith
  have all := Finset.sum_le_sum (s := Finset.univ)
    (fun e _ => mul_le_mul_of_nonneg_right (term e) (nonneg e))
  simpa only [add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum,fee,mul_add] using all

theorem tight_uncross (cap : Fin G.nE → ℝ) (nonneg : ∀ e, 0 ≤ cap e) (f g : Pinned G) (Q : ℝ)
    (bound : ∀ h : Pinned G, Q ≤ fee cap h) (hf : fee cap f = Q) (hg : fee cap g = Q) :
    fee cap (pinMeet f g) = Q ∧ fee cap (pinJoin f g) = Q ∧ fee cap (pinJoin g f) = Q := by
  have pay := fee_uncross cap nonneg f g
  have m := bound (pinMeet f g)
  have a := bound (pinJoin f g)
  have b := bound (pinJoin g f)
  constructor
  · linarith
  · constructor <;> linarith

end
end Multiflow.DoubleClique.Island.SitePrice
