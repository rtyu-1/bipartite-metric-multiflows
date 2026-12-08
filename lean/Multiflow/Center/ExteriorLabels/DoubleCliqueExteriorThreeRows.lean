import Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorMeetCheck
import Multiflow.Model.Duality.DoubleCliquePinnedPadding

/-! The four remaining choices at either port next to a price minus-four
row have incompatible exterior bounds. Only the true root, its companion,
and at most three opposite-side names are needed in either orientation. -/
namespace Multiflow.DoubleClique.Island.ExteriorPrice.JointCheck
open SingleArm SitePrice
variable {n m : ℕ}

private def mapTriple (f : Site n m → Site a b) (U : Triple n m) : Triple a b :=
  (f U.1, f U.2.1, f U.2.2)

private theorem map_valid {a b : ℕ} (f : Site n m → Site a b)
    {s : Terminal n m} {t : Terminal a b}
    (root : natural t = f (natural s)) (cen : (.center : Site a b) = f .center)
    (central_f : ∀ x, central (f x) = central x)
    (dist_f : ∀ x y, siteDist (f x) (f y) = siteDist x y)
    (meet_f : ∀ x y, meet (f x) (f y) = f (meet x y))
    (join_f : ∀ x y, join (f x) (f y) = f (join x y))
    (B C : Site n m) (X Y Z : Triple n m) :
    valid t (f B) (f C) (mapTriple f X) (mapTriple f Y) (mapTriple f Z) ↔
    valid s B C X Y Z := by
  have mf (U V : Triple n m) : pair meet (mapTriple f U) (mapTriple f V) =
      mapTriple f (pair meet U V) := by simp [pair,mapTriple,meet_f]
  have jf (U V : Triple n m) : pair join (mapTriple f U) (mapTriple f V) =
      mapTriple f (pair join U V) := by simp [pair,mapTriple,join_f]
  have costs (U : Triple n m) : fee₀ t (mapTriple f U) = fee₀ s U ∧
      fee₁ t (mapTriple f U) = fee₁ s U ∧ fee₂ t (mapTriple f U) = fee₂ s U := by
    simp [fee₀,fee₁,fee₂,mapTriple,root,dist_f]
  have star_f (U : Triple n m) (z) : starBound t (mapTriple f U) (f z) = starBound s U z := by
    simp [starBound,mapTriple,root,central_f,dist_f]
  have bound (U : Triple n m) : rowBound t (f B) (f C) (mapTriple f U) = rowBound s B C U := by
    simp only [rowBound,(costs U).1,(costs U).2.1,(costs U).2.2,root,cen,meet_f,
      show (mapTriple f U).1 = f U.1 from rfl,
      show (mapTriple f U).2.1 = f U.2.1 from rfl,
      show (mapTriple f U).2.2 = f U.2.2 from rfl,star_f]
  simp only [valid, validOrder,mf,jf,bound,(costs X).1,(costs Y).2.1,(costs Z).2.2]

private def entry {a b : ℕ} (s : Fin a) (j : Fin b) (k : Fin 4) : Site a b :=
  if k=0 then .left s else if k=1 then .right j else .midpoint s j

private def second {a b : ℕ} (s c : Fin a) (d j : Fin b) (k : Fin 4) : Triple a b :=
  if k=3 then (.right d,.left s,.right d) else (.left c,entry s j k,.left c)

private def third {a b : ℕ} (s c : Fin a) (d j : Fin b) (k : Fin 4) : Triple a b :=
  if k=3 then (.right d,.right d,.left s) else (.left c,.left c,entry s j k)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem small_check : ∀ (d j h : Fin 3) (k l : Fin 4),
    ¬ valid (.inl (0 : Fin 2)) (.right d) (.left 1) (.right d,.left 1,.left 1)
        (second 0 1 d j k) (third 0 1 d h l) := by
  decide +kernel

private theorem cover_three {m : ℕ} (hm : 3 ≤ m) (x y z : Fin m) :
    ∃ (g : Fin 3 ↪ Fin m) (i j k : Fin 3), g i=x ∧ g j=y ∧ g k=z := by
  classical
  let src : Finset (Fin m) := {x,y,z}
  have size : src.card ≤ 3 := Finset.card_le_three
  obtain ⟨t,inc,_,card⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ src) size (by simpa using hm)
  let e := t.equivFin.trans (finCongr card)
  let g : Fin 3 ↪ Fin m := e.symm.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  have hit (v : Fin m) (hv : v ∈ src) : ∃ a, g a=v :=
    ⟨e ⟨v,inc hv⟩, congrArg Subtype.val (e.symm_apply_apply _)⟩
  obtain ⟨i,hi⟩ := hit x (by simp [src])
  obtain ⟨j,hj⟩ := hit y (by simp [src])
  obtain ⟨k,hk⟩ := hit z (by simp [src])
  exact ⟨g,i,j,k,hi,hj,hk⟩

private def twoRoots (s c : Fin n) (ne : s ≠ c) : Fin 2 ↪ Fin n :=
  ⟨![s,c], by intro i j h; fin_cases i <;> fin_cases j <;> simp_all⟩

private theorem reject_left (hm : 3 ≤ m) (s c : Fin n) (sc : s ≠ c) (b j h : Fin m) (k l : Fin 4) :
    ¬ valid (.inl s) (.right b) (.left c) (.right b,.left c,.left c)
        (second s c b j k) (third s c b h l) := by
  obtain ⟨g,d,u,v,hd,hu,hv⟩ := cover_three hm b j h
  let f := twoRoots s c sc
  have map := map_valid (relabel f g) (s:=.inl 0) (t:=.inl s) rfl rfl
    (by intro p; cases p <;> rfl) (dist_relabel f g) (meet_relabel f g) (join_relabel f g)
    (.right d) (.left 1) (.right d,.left 1,.left 1) (second 0 1 d u k) (third 0 1 d v l)
  have left0 : f 0=s := rfl
  have left1 : f 1=c := rfl
  have reject := mt map.mp (small_check d u v k l)
  have sy : mapTriple (relabel f g) (second 0 1 d u k) = second s c b j k := by
    fin_cases k <;> simp [mapTriple,second,entry,relabel,left0,left1,hd,hu]
  have sz : mapTriple (relabel f g) (third 0 1 d v l) = third s c b h l := by
    fin_cases l <;> simp [mapTriple,third,entry,relabel,left0,left1,hd,hv]
  rw [sy,sz] at reject
  simpa only [mapTriple,relabel,left0,left1,hd] using reject

open private swapRoots swapRoots_dist from Multiflow.Model.Duality.DoubleCliquePinnedPadding

private theorem flip_meet (x y : Site n m) : meet (swapRoots x) (swapRoots y) = swapRoots (meet x y) := by
  cases x <;> cases y <;> simp only [swapRoots,meet,and_comm] <;> split_ifs <;> rfl

private theorem flip_join (x y : Site n m) : join (swapRoots x) (swapRoots y) = swapRoots (join x y) := by
  cases x <;> cases y <;> simp only [swapRoots,join] <;> split_ifs <;> simp_all [swapRoots]

private theorem encode {s : Fin n} (b : Fin m) {w : Site n m}
    (off : w ≠ .center) (near : siteDist (natural (.inl s)) w ≤ 2) :
    ∃ (j : Fin m) (k : Fin 4), k≠3 ∧ entry s j k=w := by
  cases w with
  | center => contradiction
  | left i =>
    by_cases e : s=i
    · exact ⟨b,0,by decide,by simp [entry,e]⟩
    · simp [natural,siteDist,leftPrice,e] at near
  | right j => exact ⟨j,1,by decide,rfl⟩
  | midpoint i j =>
    by_cases e : s=i
    · exact ⟨j,2,by decide,by simp [entry,e]⟩
    · simp [natural,siteDist,leftPrice,e] at near

/-- Options for the next two sharp rows, in cyclic order relative to the
minus-four row. The same proof permits the opposite root to be reused. -/
def SideRows (s b c : Terminal n m) (Y Z : Triple n m) : Prop :=
  (Y = (natural b,natural s,natural b) ∨
    ∃ w, w≠.center ∧ siteDist (natural s) w≤2 ∧ Y=(natural c,w,natural c)) ∧
  (Z = (natural b,natural b,natural s) ∨
    ∃ w, w≠.center ∧ siteDist (natural s) w≤2 ∧ Z=(natural c,natural c,w))

private theorem reject_left_rows (hm : 3≤m) (s c : Fin n) (sc : s≠c) (b : Fin m)
    (Y Z : Triple n m) (H : SideRows (.inl s) (.inr b) (.inl c) Y Z) :
    ¬ valid (.inl s) (.right b) (.left c) (.right b,.left c,.left c) Y Z := by
  obtain ⟨hy,hz⟩ := H
  obtain ⟨j,k,rfl⟩ : ∃ j k, Y=second s c b j k := by
    rcases hy with rfl|⟨w,off,near,rfl⟩
    · exact ⟨b,3,rfl⟩
    · obtain ⟨j,k,ne,e⟩ := encode b off near
      exact ⟨j,k,by simp [second,ne,e,natural]⟩
  obtain ⟨h,l,rfl⟩ : ∃ h l, Z=third s c b h l := by
    rcases hz with rfl|⟨w,off,near,rfl⟩
    · exact ⟨b,3,rfl⟩
    · obtain ⟨h,l,ne,e⟩ := encode b off near
      exact ⟨h,l,by simp [third,ne,e,natural]⟩
  exact reject_left hm s c sc b j h k l

private theorem flip_flip (w : Site n m) : swapRoots (swapRoots w) = w := by cases w <;> rfl

theorem incompatible_side_rows (hn : 3≤n) (hm : 3≤m) (s b c : Terminal n m)
    (cross : dist s b=1) (same : dist s c=2) (Y Z : Triple n m) (H : SideRows s b c Y Z) :
    ¬ valid s (natural b) (natural c) (natural b,natural c,natural c) Y Z := by
  have imp {k} (i j : Fin k) : (if i=j then 0 else 2) ≠ (1:ℕ) := by split <;> decide
  cases s <;> cases b <;> cases c <;> first
    | (solve | simp [dist,imp] at cross)
    | (solve | simp [dist] at same)
    | skip
  case inl.inr.inl s b c =>
    have ne : s≠c := by intro e; simp [dist,e] at same
    exact reject_left_rows hm s c ne b Y Z H
  case inr.inl.inr s b c =>
    have ne : s≠c := by intro e; simp [dist,e] at same
    let Y' := mapTriple swapRoots Y
    let Z' := mapTriple swapRoots Z
    have side : SideRows (.inl s) (.inr b) (.inl c) Y' Z' := by
      obtain ⟨hy,hz⟩ := H
      constructor
      · rcases hy with e|⟨w,off,near,e⟩
        · exact Or.inl (by simp [Y',e,mapTriple,swapRoots,natural])
        · right
          refine ⟨swapRoots w,fun eq => off (by simpa [flip_flip] using congrArg swapRoots eq),?_,?_⟩
          · exact (swapRoots_dist (.right s) w).trans_le near
          · simp [Y',e,mapTriple,swapRoots,natural]
      · rcases hz with e|⟨w,off,near,e⟩
        · exact Or.inl (by simp [Z',e,mapTriple,swapRoots,natural])
        · right
          refine ⟨swapRoots w,fun eq => off (by simpa [flip_flip] using congrArg swapRoots eq),?_,?_⟩
          · exact (swapRoots_dist (.right s) w).trans_le near
          · simp [Z',e,mapTriple,swapRoots,natural]
    have map := map_valid (@swapRoots m n) (s:=.inr s) (t:=.inl s) rfl rfl
      (by intro p; cases p <;> rfl) swapRoots_dist flip_meet flip_join
      (.left b) (.right c) (.left b,.right c,.right c) Y Z
    exact mt map.mpr (reject_left_rows hn s c ne b Y' Z' side)

end Multiflow.DoubleClique.Island.ExteriorPrice.JointCheck
