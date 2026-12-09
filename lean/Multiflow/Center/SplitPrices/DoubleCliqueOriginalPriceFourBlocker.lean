import Multiflow.Model.TerminalMetrics.DoubleCliqueSplitMetric
import Multiflow.Model.TerminalMetrics.DoubleCliqueSiteUncrossing

/-! The two unit-split orientations have gap at most four against
the four physical path excesses. Equality forces four shortest metric
chains, and constrains the actual blocker at the far four-edge endpoint.
All coordinates may come from arbitrary terminal sets. -/
namespace Multiflow.DoubleClique.Island.PriceFour.Blocker
noncomputable section
open SplitMetric SitePrice
open private d_symm d_triangle d_nonneg from Multiflow.Model.TerminalMetrics.DoubleCliqueSplitMetric
variable {n m : ℕ}
local notation "Pt" => Site n m

def delta (b q x y : Pt) := d q y + d b x - d q x - d b y

def excess (s t b c a q x y : Pt) :=
  (d s x + d x q + d q t - 4) + (d s y + d y q + d q t - 4) +
  (d b x + d x c - 4) + (d b y + d y a - 4)

def defect (a x y b : Pt) := d a x + d x y + d y b - d a b

private theorem defect_nn (a x y b : Pt) : 0 ≤ defect a x y b := by
  unfold defect
  linarith only [d_triangle a x b,d_triangle x y b]

private theorem balance (s t b c a q x y : Pt) (st : d s t=4) (ct : d c t=2)
    (sb : d s b=2) (ba : d b a=4) :
    4 - (delta b q x y - excess s t b c a q x y) =
      defect s x q t + defect c x q t +
        (d s y + d y b - d s b) + (d b y + d y a - d b a) := by
  unfold delta excess defect
  rw [st,ct,sb,ba,d_symm c x,d_symm q x,d_symm q y,d_symm y b]
  ring

theorem signed_bound (s t b c a q x y : Pt) (st : d s t=4) (ct : d c t=2)
    (sb : d s b=2) (ba : d b a=4) :
    delta b q x y - excess s t b c a q x y ≤ 4 := by
  linarith only [balance s t b c a q x y st ct sb ba,defect_nn s x q t,defect_nn c x q t,
    d_triangle s y b,d_triangle b y a]

theorem signed_equality (s t b c a q x y : Pt) (st : d s t=4) (ct : d c t=2)
    (sb : d s b=2) (ba : d b a=4) (eq : 4 ≤ delta b q x y - excess s t b c a q x y) :
    d s x + d x q + d q t = 4 ∧ d c x + d x q + d q t = 2 ∧
    d s y + d y b = 2 ∧ d b y + d y a = 4 := by
  have all := balance s t b c a q x y st ct sb ba
  have l := defect_nn s x q t
  have r := defect_nn c x q t
  unfold defect at all l r
  constructor
  · linarith only [all,l,r,eq,st,ct,sb,ba,d_triangle s y b,d_triangle b y a]
  constructor
  · linarith only [all,l,r,eq,st,ct,sb,ba,d_triangle s y b,d_triangle b y a]
  constructor <;> linarith only [all,l,r,eq,st,ct,sb,ba,d_triangle s y b,d_triangle b y a]

/-- Points on an interval between opposite-color natural labels. -/
theorem opposite_interval {s t : Terminal n m} (mixed : dist s t=1) (q : Site n m)
    (path : d (natural s) q + d q (natural t)=2) :
    q=natural s ∨ q=meet (natural s) (natural t) ∨ q=natural t := by
  have eq : siteDist (natural s) q + siteDist q (natural t)=2 := by
    unfold d at path
    exact_mod_cast path
  cases s <;> cases t <;> simp only [dist] at mixed <;> (try (split at mixed <;> contradiction))
  all_goals cases q <;> simp [natural,meet,siteDist,leftPrice,rightPrice] at eq ⊢ <;> (try split_ifs at eq) <;> simp_all [eq_comm]

private theorem absorb {s t : Terminal n m} (mixed : dist s t=1) :
    meet (natural t) (natural s) = meet (natural s) (natural t) ∧
    meet (natural t) (meet (natural s) (natural t))=meet (natural s) (natural t) := by
  cases s <;> cases t <;> simp_all [dist,natural,meet] <;> split at mixed <;> contradiction

theorem centered_far {s t b c a : Terminal n m} (q x y : Site n m)
    (st : dist s t=2) (ct : dist c t=1) (sb : dist s b=1) (ba : dist b a=2)
    (tight : 4 ≤ delta (natural b) q x y - excess (natural s) (natural t) (natural b) (natural c) (natural a) q x y) :
    meet (natural t) q = natural t ∨ meet (natural t) q = meet (natural t) (natural c) := by
  have ⟨_,along,_,_⟩ := signed_equality _ _ _ _ _ q x y (by norm_num [d,natural_distance,st])
    (by norm_num [d,natural_distance,ct]) (by norm_num [d,natural_distance,sb])
    (by norm_num [d,natural_distance,ba]) tight
  have h := opposite_interval ct q (by
    have direct : d (natural c) (natural t)=2 := by norm_num [d,natural_distance,ct]
    linarith only [along,d_triangle (natural c) x q,d_triangle (natural c) q (natural t),direct])
  obtain hc|hc|hc := h
  · exact Or.inr (hc ▸ rfl)
  · simp only [hc,(absorb ct).2,(absorb ct).1,or_true]
  · exact Or.inl (hc ▸ meet_self _)

end
end Multiflow.DoubleClique.Island.PriceFour.Blocker
