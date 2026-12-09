import Multiflow.Existence.Splitting.DoubleCliqueSleeveRigidity

/-! Terminal rewards when a positive ordinary sleeve is cut. -/
namespace Multiflow.DoubleClique.Island.TagRewards

variable {n m : ℕ}

def rewardAt (red : Bool → Fin n) (blue : Bool → Fin m) (gate : Bool) :
    Terminal n m → Terminal n m
  | .inl _ => .inl (red gate)
  | .inr _ => .inr (blue gate)

/-- A center gate receives the owner roots of the neighboring midpoint.
Each midpoint gate receives nonowners of the two colors. -/
inductive BankShape (red : Bool → Fin n) (blue : Bool → Fin m) :
    Site n m → Site n m → Prop where
  | centerLeft (a : Fin n) (b : Fin m) (ra : red false = a) (bb : blue false = b)
      (rn : red true ≠ a) (bn : blue true ≠ b) : BankShape red blue .center (.midpoint a b)
  | centerRight (a : Fin n) (b : Fin m) (ra : red true = a) (bb : blue true = b)
      (rn : red false ≠ a) (bn : blue false ≠ b) : BankShape red blue (.midpoint a b) .center
  | twoMidpoints (a d : Fin n) (b k : Fin m) (diff : ¬(a = d ∧ b = k))
      (ar : red false ≠ a) (dr : red true ≠ d) (bb : blue false ≠ b) (kb : blue true ≠ k) :
      BankShape red blue (.midpoint a b) (.midpoint d k)

private theorem distance_two_same {s t : Terminal n m} (d : dist s t = 2)
    (red : Bool → Fin n) (blue : Bool → Fin m) (gate : Bool) :
    rewardAt red blue gate s = rewardAt red blue gate t := by
  cases s <;> cases t <;> simp_all [dist,rewardAt]

set_option maxHeartbeats 1000000 in
/-- Given the four sites traversed in physical order, the retained endpoint
and the new tag on each side form a same-color pair of distinct terminals.
Thus cutting one crossing creates two routes of reward two. -/
theorem forward_rewards (red : Bool → Fin n) (blue : Bool → Fin m) (s t : Terminal n m)
    {l r : Site n m} (banks : BankShape red blue l r)
    (interval : siteDist (natural s) l + siteDist l r + siteDist r (natural t) =
      siteDist (natural s) (natural t)) :
    dist s t = 2 ∧ dist s (rewardAt red blue false s) = 2 ∧
      dist (rewardAt red blue true t) t = 2 := by
  cases banks <;> cases s <;> cases t <;>
    simp_all [siteDist,natural,leftPrice,rightPrice,dist,rewardAt] <;>
    split_ifs at * <;> simp_all <;> omega

theorem same_tag_color (red : Bool → Fin n) (blue : Bool → Fin m) (s t : Terminal n m)
    {l r : Site n m} (banks : BankShape red blue l r)
    (interval : siteDist (natural s) l + siteDist l r + siteDist r (natural t) =
      siteDist (natural s) (natural t)) (gate : Bool) :
    rewardAt red blue gate s = rewardAt red blue gate t :=
  distance_two_same (forward_rewards red blue s t banks interval).1 red blue gate

def owner (a : Fin n) (b : Fin m) : Terminal n m → Terminal n m
  | .inl _ => .inl a
  | .inr _ => .inr b

/-- The outer root at a midpoint gate is its owner in that color. The outer
root at a center gate differs from the owner of the adjacent midpoint. -/
def admitsOuter (s : Terminal n m) : Site n m → Site n m → Prop
  | .midpoint a b, _ => s = owner a b s
  | .center, .midpoint a b => s ≠ owner a b s
  | _, _ => False

set_option maxHeartbeats 1000000 in
theorem endpoint_owners (red : Bool → Fin n) (blue : Bool → Fin m) (s t : Terminal n m)
    {l r : Site n m} (banks : BankShape red blue l r)
    (interval : siteDist (natural s) l + siteDist l r + siteDist r (natural t) =
      siteDist (natural s) (natural t)) : admitsOuter s l r ∧ admitsOuter t r l := by
  cases banks <;> cases s <;> cases t <;>
    simp_all [siteDist,natural,leftPrice,rightPrice,admitsOuter,owner] <;>
    split_ifs at * <;> simp_all <;> omega

end Multiflow.DoubleClique.Island.TagRewards
