import Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorJointBounds
import Multiflow.Model.Duality.DoubleCliquePinnedPadding
import Multiflow.Center.ExteriorLabels.DoubleCliqueExteriorNameSupport

/-! Compare a minus-four witness with the sharp witness on the next port.
In addition to restoring the star, each output of uncrossing can be split
on that same next port. The selected root, its companion and the two
variable sites in a sharp row use at most four names of each color. -/
namespace Multiflow.DoubleClique.Island.ExteriorPrice
open SitePrice SingleArm

namespace JointCheck
variable {n m : ℕ}

/-- Uncrossing can use the exact input prices when it reproduces an input.
For every other output both the star tests and the second split apply. -/
def splitKnown (s : Terminal n m) (X Y Z : Triple n m) : ℤ :=
  if Z = Y then secondFee s Y else if Z = X then -4
  else max (low s Z) (secondFee s Z)

def splitConsistent (s : Terminal n m) (X Y : Triple n m) : Prop :=
  2 * splitKnown s X Y (pair meet X Y) + splitKnown s X Y (pair join X Y) +
    splitKnown s X Y (pair join Y X) ≤ 2 * (-4 + secondFee s Y)

def companionRow (s b : Terminal n m) (C : Site n m) (Y : Triple n m) : Prop :=
  (Y.1 = C ∧ Y.2.2 = C ∧ Y.2.1 ≠ .center ∧ Y.2.1 ≠ natural b ∧
    siteDist (natural s) Y.2.1 ≤ 2) ∨ Y = (natural b,natural s,natural b)

private def shapeRow (s : Terminal n m) (p q : Site n m) (tied : Bool) : Triple n m :=
  if tied then (p,q,p) else (p,natural s,q)

private def checkPair (s b : Terminal n m) (C : Site n m) (Y : Triple n m) (mid : Bool) : Prop :=
  -4 ≤ secondFee s Y → low s Y ≤ secondFee s Y →
    splitConsistent s (natural b,C,C) Y → mid = false ∧ companionRow s b C Y

private def candidate (s c : Fin n) (b d : Fin m) (p q : Site n m) (tied mid : Bool) : Prop :=
  checkPair (.inl s) (.inr b) (if mid then .midpoint c d else .left c) (shapeRow (.inl s) p q tied) mid

private instance decideSiteForall {P : Site n m → Prop} [DecidablePred P] : Decidable (∀ x, P x) :=
  decidable_of_iff (P .center ∧ (∀ i, P (.left i)) ∧ (∀ j, P (.right j)) ∧ (∀ i j, P (.midpoint i j))) (by
    constructor
    · rintro ⟨a,b,c,d⟩ x; cases x <;> first | exact a | apply b | apply c | apply d
    · exact fun h => ⟨h _,fun _ => h _,fun _ => h _,fun _ _ => h _⟩)

private noncomputable instance (s c : Fin n) (b d : Fin m) (p q : Site n m) (tied mid : Bool) :
    Decidable (candidate s c b d p q tied mid) := by
  unfold candidate checkPair splitConsistent companionRow
  infer_instance

-- The center, the eight natural sites and the sixteen midpoints give
-- 25 choices for each variable. The two booleans specify the sharp-row
-- shape and whether the first witness repeats a midpoint or a root.
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem compact_check : ∀ (p q : Site 4 4) (tied mid : Bool),
    candidate 0 1 0 1 p q tied mid := by decide +kernel

private def mapPair (f : Site n m → Site a b) (U : Triple n m) : Triple a b :=
  (f U.1,f U.2.1,f U.2.2)

private theorem map_checkPair {a b : ℕ} {s u : Terminal n m} {t v : Terminal a b}
    (f : Site n m → Site a b) (inj : Function.Injective f) (root : natural t=f (natural s))
    (opp : natural v=f (natural u)) (cen : (.center : Site a b)=f .center)
    (cf : ∀ x, central (f x) = central x) (of' : ∀ x, owned t (f x) = owned s x)
    (df : ∀ x y, siteDist (f x) (f y) = siteDist x y)
    (mf : ∀ x y, meet (f x) (f y) = f (meet x y))
    (jf : ∀ x y, join (f x) (f y) = f (join x y))
    (C : Site n m) (Y : Triple n m) (mid : Bool) :
    checkPair t v (f C) (mapPair f Y) mid ↔ checkPair s u C Y mid := by
  have inj3 (U V : Triple n m) : mapPair f U = mapPair f V ↔ U = V := by
    rcases U with ⟨i,j,k⟩; rcases V with ⟨l,m,n⟩
    simp [mapPair,inj.eq_iff]
  have meet3 (U V : Triple n m) : pair meet (mapPair f U) (mapPair f V) = mapPair f (pair meet U V) := by
    simp [pair,mapPair,mf]
  have join3 (U V : Triple n m) : pair join (mapPair f U) (mapPair f V) = mapPair f (pair join U V) := by
    simp [pair,mapPair,jf]
  have test3 (U : Triple n m) (z : Site n m) : test t (mapPair f U) (f z) = test s U z := by
    simp [test,mapPair,df,root,cf,of']
  have low3 (U : Triple n m) : low t (mapPair f U) = low s U := by
    simp only [low,root,test3]
    exact congrArg₂ _ (congrArg₂ _ rfl (test3 U _)) (congrArg₂ _ (test3 U _) (test3 U _))
  have fee (U : Triple n m) : secondFee t (mapPair f U) = secondFee s U := by simp [secondFee,mapPair,root,df]
  have known (X Y Z : Triple n m) : splitKnown t (mapPair f X) (mapPair f Y) (mapPair f Z) =
      splitKnown s X Y Z := by simp only [splitKnown,inj3,fee,low3]
  have consistent (X Y : Triple n m) : splitConsistent t (mapPair f X) (mapPair f Y) ↔ splitConsistent s X Y := by
    simp only [splitConsistent,meet3,join3,known,fee]
  have comp : companionRow t v (f C) (mapPair f Y) ↔ companionRow s u C Y := by
    rcases Y with ⟨x,y,z⟩
    simp [companionRow,mapPair,root,opp,cen,df,inj.eq_iff]
  have one : (natural v,f C,f C) = mapPair f (natural u,C,C) := by rw [opp]; rfl
  simp only [checkPair,one,fee,low3,consistent,comp]

private theorem relabel_inj {a b : ℕ} (f : Fin n ↪ Fin a) (g : Fin m ↪ Fin b) :
    Function.Injective (relabel f g) := by
  intro x y h
  cases x <;> cases y <;> simp_all [relabel]

private theorem renamedCheck {a b : ℕ} (f : Fin n ↪ Fin a) (g : Fin m ↪ Fin b)
    (s u : Terminal n m) (C : Site n m) (Y : Triple n m) (mid : Bool) :
    checkPair (renameTerminal f g s) (renameTerminal f g u) (relabel f g C) (mapPair (relabel f g) Y) mid ↔
    checkPair s u C Y mid :=
  map_checkPair (relabel f g) (relabel_inj f g) (natural_relabel f g s) (natural_relabel f g u)
    rfl (by intro x; cases x <;> rfl)
    (by intro x; cases s <;> cases x <;> simp [owned,renameTerminal,relabel])
    (dist_relabel f g) (meet_relabel f g) (join_relabel f g) C Y mid

private theorem relabelCandidate {a b : ℕ} (f : Fin n ↪ Fin a) (g : Fin m ↪ Fin b)
    (s c : Fin n) (r d : Fin m) (p q : Site n m) (tied mid : Bool) :
    candidate (f s) (f c) (g r) (g d) (relabel f g p) (relabel f g q) tied mid ↔
    candidate s c r d p q tied mid := by
  have h := renamedCheck f g (.inl s) (.inr r) (if mid then .midpoint c d else .left c)
    (shapeRow (.inl s) p q tied) mid
  cases tied <;> cases mid <;> exact h

private def leftCoord (u : Fin n) : Site n m → Fin n
  | .left i | .midpoint i _ => i
  | _ => u
private def rightCoord (u : Fin m) : Site n m → Fin m
  | .right j | .midpoint _ j => j
  | _ => u

private theorem preimage (f : Fin 4 ↪ Fin n) (g : Fin 4 ↪ Fin m) (s : Fin n) (b : Fin m)
    (z : Site n m) (h : leftCoord s z ∈ Set.range f) (k : rightCoord b z ∈ Set.range g) :
    ∃ r, relabel f g r = z := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := k
  cases z with
  | center => exact ⟨.center,rfl⟩
  | left a => exact ⟨.left i,congrArg Site.left hi⟩
  | right a => exact ⟨.right j,congrArg Site.right hj⟩
  | midpoint a b => exact ⟨.midpoint i j,congrArg₂ Site.midpoint hi hj⟩

private theorem big_left (hn : 4≤n) (hm : 4≤m) (s c : Fin n) (b d : Fin m)
    (sc : s≠c) (bd : b≠d) (p q : Site n m) (tied mid : Bool) :
    candidate s c b d p q tied mid := by
  obtain ⟨f,fs,fc,fp,fq⟩ := four_cover hn s c (leftCoord s p) (leftCoord s q) sc
  obtain ⟨g,gb,gd,gp,gq⟩ := four_cover hm b d (rightCoord b p) (rightCoord b q) bd
  obtain ⟨x,hx⟩ := preimage f g s b p fp gp
  obtain ⟨y,hy⟩ := preimage f g s b q fq gq
  have h := (relabelCandidate f g 0 1 0 1 x y tied mid).mpr (compact_check x y tied mid)
  simpa only [fs,fc,gb,gd,hx,hy] using h

/-- Padding supplies a fourth name even if the original side is smaller. -/
private theorem any_left (s c : Fin n) (b d : Fin m) (sc : s≠c) (p q : Site n m)
    (tied mid : Bool) (bd : mid=true → b≠d) : candidate s c b d p q tied mid := by
  let f := Fin.castLEEmb (show n≤n+4 by omega)
  let g := Fin.castLEEmb (show m≤m+4 by omega)
  apply (relabelCandidate f g s c b d p q tied mid).mp
  have ne : f s ≠ f c := f.injective.ne sc
  cases mid with
  | true =>
    exact big_left (by omega) (by omega) (f s) (f c) (g b) (g d) ne (g.injective.ne (bd rfl)) _ _ _ true
  | false =>
    let fresh : Fin (m+4) := ⟨m,by omega⟩
    have off : g b ≠ fresh := by
      intro eq
      have h := congrArg Fin.val eq
      change b.val = m at h
      exact (Nat.ne_of_lt b.isLt) h
    exact big_left (by omega) (by omega) (f s) (f c) (g b) fresh ne off _ _ _ false

private theorem left_check (s c : Fin n) (b d : Fin m) (sc : s≠c) (mid : Bool)
    (bd : mid=true → b≠d) (p q r : Site n m) (shape : p=r ∨ q=natural (.inl s)) :
    checkPair (.inl s) (.inr b) (if mid then .midpoint c d else .left c) (p,q,r) mid := by
  rcases shape with rfl|rfl
  · exact any_left s c b d sc p q true mid bd
  · exact any_left s c b d sc p r false mid bd

open private swapRoots swapRoots_dist from Multiflow.Model.Duality.DoubleCliquePinnedPadding
private theorem swap_check (s b : Terminal n m) (C : Site n m) (Y : Triple n m) (mid : Bool) :
    checkPair s.swap b.swap (swapRoots C) (mapPair swapRoots Y) mid ↔ checkPair s b C Y mid := by
  have inv (x : Site n m) : swapRoots (swapRoots x) = x := by cases x <;> rfl
  apply map_checkPair swapRoots (fun x y h => by simpa only [inv] using congrArg swapRoots h)
    (by cases s <;> rfl) (by cases b <;> rfl) rfl (by intro x; cases x <;> rfl)
    (by intro x; cases s <;> cases x <;> simp [Sum.swap,owned,swapRoots]) swapRoots_dist
  · intro x y; cases x <;> cases y <;> simp only [swapRoots,meet,and_comm] <;> split_ifs <;> rfl
  · intro x y; cases x <;> cases y <;> simp only [swapRoots,join] <;> split_ifs <;> simp_all [swapRoots]

theorem filter_midpoint (s b : Terminal n m) (a : Fin n) (d : Fin m) (p q r : Site n m)
    (op : dist s b = 1) (fs : siteDist (.midpoint a d) (natural s) = 3)
    (fb : siteDist (.midpoint a d) (natural b) = 3)
    (shape : p=r ∨ q=natural s) (floorBound : -4 ≤ secondFee s (p,q,r))
    (fits : low s (p,q,r) ≤ secondFee s (p,q,r))
    (joint : splitConsistent s (natural b,.midpoint a d,.midpoint a d) (p,q,r)) : False := by
  have imp {k} (i j : Fin k) : (if i=j then 0 else 2) ≠ (1:ℕ) := by split <;> decide
  suffices h : checkPair s b (.midpoint a d) (p,q,r) true by
    exact Bool.noConfusion (h floorBound fits joint).1
  cases s <;> cases b <;> first | (solve | simp [dist,imp] at op) | skip
  case inl.inr s b =>
    have sc : s≠a := by rintro rfl; simp [natural,siteDist,leftPrice] at fs
    have bd : b≠d := by rintro rfl; simp [natural,siteDist,rightPrice] at fb
    exact left_check s a b d sc true (fun _ => bd) p q r shape
  case inr.inl s b =>
    have sc : s≠d := by rintro rfl; simp [natural,siteDist,rightPrice] at fs
    have bd : b≠a := by rintro rfl; simp [natural,siteDist,leftPrice] at fb
    apply (swap_check (.inr s) (.inl b) (.midpoint a d) (p,q,r) true).mp
    exact left_check s d b a sc true (fun _ => bd) (swapRoots p) (swapRoots q) (swapRoots r)
      (shape.imp (congrArg swapRoots) (congrArg swapRoots))

theorem filter_natural (s b c : Terminal n m) (p q r : Site n m)
    (op : dist s b = 1) (same : dist s c = 2)
    (shape : p=r ∨ q=natural s) (floorBound : -4 ≤ secondFee s (p,q,r))
    (fits : low s (p,q,r) ≤ secondFee s (p,q,r))
    (joint : splitConsistent s (natural b,natural c,natural c) (p,q,r)) :
    companionRow s b (natural c) (p,q,r) := by
  have imp {k} (i j : Fin k) : (if i=j then 0 else 2) ≠ (1:ℕ) := by split <;> decide
  suffices h : checkPair s b (natural c) (p,q,r) false from (h floorBound fits joint).2
  cases s <;> cases b <;> cases c <;> first | (solve | simp [dist,imp] at op) | (solve | simp [dist] at same) | skip
  case inl.inr.inl s b c =>
    have sc : s≠c := by rintro rfl; simp [dist] at same
    exact left_check s c b b sc false (by simp) p q r shape
  case inr.inl.inr s b c =>
    have sc : s≠c := by rintro rfl; simp [dist] at same
    apply (swap_check (.inr s) (.inl b) (.right c) (p,q,r) false).mp
    exact left_check s c b b sc false (by simp) (swapRoots p) (swapRoots q) (swapRoots r)
      (shape.imp (congrArg swapRoots) (congrArg swapRoots))

end JointCheck
end Multiflow.DoubleClique.Island.ExteriorPrice
