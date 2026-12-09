import Multiflow.Center.ExteriorLabels.DoubleCliqueExteriorThreeRows
import Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorStrongSplit
import Multiflow.Center.ExteriorLabels.DoubleCliqueExteriorNameSupport

/-! Transport local corner tests by injective changes of terminal names.
Only the names occurring in the tested row and its distinguished roots
need to be preserved. Both orientations of the bipartition are included. -/
namespace Multiflow.DoubleClique.Island.ExteriorPrice.CornerCheck
open SingleArm JointCheck SitePrice
open private swapRoots swapRoots_dist from Multiflow.Model.Duality.DoubleCliquePinnedPadding
open private flip_meet flip_join from Multiflow.Center.ExteriorLabels.DoubleCliqueExteriorThreeRows
open private perm_pair from Multiflow.Center.ExteriorLabels.DoubleCliqueExteriorNameSupport

structure LabelMap (n m a b : ℕ) where
  site : Site n m → Site a b
  term : Terminal n m → Terminal a b
  injective : Function.Injective site
  root (s) : natural (term s) = site (natural s)
  center : site .center = .center
  central_eq (x) : central (site x) = central x
  mid (x) : midIndicator (site x) = midIndicator x
  owner (s x) : owned (term s) (site x) = owned s x
  distance (x y) : siteDist (site x) (site y) = siteDist x y
  meet_eq (x y) : meet (site x) (site y) = site (meet x y)
  join_eq (x y) : join (site x) (site y) = site (join x y)

variable {n m a b : ℕ}

def LabelMap.rename (f : Fin n ↪ Fin a) (g : Fin m ↪ Fin b) : LabelMap n m a b where
  site := relabel f g
  term := renameTerminal f g
  injective := by intro x y h; cases x <;> cases y <;> simp_all [relabel]
  root := natural_relabel f g
  center := rfl
  central_eq := by intro x; cases x <;> rfl
  mid := by intro x; cases x <;> rfl
  owner := by intro s x; cases s <;> cases x <;> simp [owned,renameTerminal,relabel]
  distance := dist_relabel f g
  meet_eq := meet_relabel f g
  join_eq := join_relabel f g

def LabelMap.swap : LabelMap n m m n where
  site := swapRoots
  term := Sum.swap
  injective := by
    have inv (x : Site n m) : swapRoots (swapRoots x) = x := by cases x <;> rfl
    intro x y h
    simpa only [inv] using congrArg swapRoots h
  root := by intro s; cases s <;> rfl
  center := rfl
  central_eq := by intro x; cases x <;> rfl
  mid := by intro x; cases x <;> rfl
  owner := by intro s x; cases s <;> cases x <;> simp [Sum.swap,owned,swapRoots]
  distance := swapRoots_dist
  meet_eq := flip_meet
  join_eq := flip_join

def LabelMap.triple (e : LabelMap n m a b) (U : Triple n m) : Triple a b :=
  (e.site U.1,e.site U.2.1,e.site U.2.2)

variable (e : LabelMap n m a b)

theorem LabelMap.triple_injective : Function.Injective e.triple := by
  rintro ⟨x,y,z⟩ ⟨p,q,r⟩ h
  simpa [triple,e.injective.eq_iff] using h

@[simp] theorem LabelMap.triple_meet (U V : Triple n m) :
    pair meet (e.triple U) (e.triple V) = e.triple (pair meet U V) := by
  simp [pair,triple,e.meet_eq]

@[simp] theorem LabelMap.triple_join (U V : Triple n m) :
    pair join (e.triple U) (e.triple V) = e.triple (pair join U V) := by
  simp [pair,triple,e.join_eq]

@[simp] theorem LabelMap.test_eq (s : Terminal n m) (U : Triple n m) (z : Site n m) :
    test (e.term s) (e.triple U) (e.site z) = test s U z := by
  simp [test,triple,e.distance,e.root,e.central_eq,e.owner]

@[simp] theorem LabelMap.strongLow_eq (s : Terminal n m) (U : Triple n m) :
    strongLow (e.term s) (e.triple U) = strongLow s U := by
  have base : low (e.term s) (e.triple U) = low s U := by
    simp only [low,e.root,e.test_eq]
    exact congrArg₂ _ (congrArg₂ _ rfl (e.test_eq s U U.1))
      (congrArg₂ _ (e.test_eq s U U.2.1) (e.test_eq s U U.2.2))
  have cen := e.test_eq s U .center
  rw [e.center] at cen
  unfold strongLow
  rw [base,cen]
  simp [fee₀,fee₁,fee₂,triple,e.distance,e.root]

/-- The support of a list of at most k names embeds into a k-name alphabet
inside the ambient bank, including when the listed names repeat. -/
private theorem name_cover {N k : ℕ} (xs : List (Fin N)) (len : xs.length ≤ k) (le : k ≤ N) :
    ∃ f : Fin k ↪ Fin N, ∀ u ∈ xs, u ∈ Set.range f := by
  classical
  let L := xs.toFinset
  obtain ⟨A,inc,_,size⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ L)
    ((List.toFinset_card_le xs).trans len) (by simpa using le)
  let e := A.equivFin.trans (finCongr size)
  let f := e.symm.toEmbedding.trans (⟨Subtype.val,Subtype.val_injective⟩ : ↥A ↪ Fin N)
  exact ⟨f,fun u hu => ⟨e ⟨u,inc (List.mem_toFinset.mpr hu)⟩,
    congrArg Subtype.val (e.symm_apply_apply _)⟩⟩

private theorem pair_cover {N k : ℕ} (s c : Fin N) (ne : s≠c) (xs : List (Fin N))
    (len : (s::c::xs).length ≤ k) (le : k ≤ N) (a b : Fin k) (ab : a ≠ b) :
    ∃ f : Fin k ↪ Fin N, f a=s ∧ f b=c ∧ ∀ u ∈ xs, u ∈ Set.range f := by
  obtain ⟨f,hit⟩ := name_cover _ len le
  obtain ⟨p,hp⟩ := hit s (by simp)
  obtain ⟨q,hq⟩ := hit c (by simp)
  obtain ⟨σ,ha,hb⟩ := perm_pair a b p q ab (fun h => ne (hp.symm.trans ((congrArg f h).trans hq)))
  refine ⟨σ.toEmbedding.trans f,(congrArg f ha).trans hp,(congrArg f hb).trans hq,?_⟩
  intro u hu
  obtain ⟨t,ht⟩ := hit u (by simp [hu])
  exact ⟨σ.symm t,(congrArg f (σ.apply_symm_apply t)).trans ht⟩

open private leftCoord rightCoord from Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorSplitPairBounds

private theorem cover_sites {k l : ℕ} (s : Fin n) (d : Fin m) (xs : List (Site n m))
    (f : Fin k ↪ Fin n) (g : Fin l ↪ Fin m)
    (lf : ∀ x ∈ xs.map (leftCoord s), x ∈ Set.range f)
    (rt : ∀ x ∈ xs.map (rightCoord d), x ∈ Set.range g) :
    ∀ z ∈ xs, ∃ w, relabel f g w=z := by
  intro z h
  obtain ⟨i,hi⟩ := lf _ (List.mem_map_of_mem h)
  obtain ⟨j,hj⟩ := rt _ (List.mem_map_of_mem h)
  cases z with
  | center => exact ⟨.center,rfl⟩
  | left _ => exact ⟨.left i,congrArg Site.left hi⟩
  | right _ => exact ⟨.right j,congrArg Site.right hj⟩
  | midpoint _ _ => exact ⟨.midpoint i j,congrArg₂ Site.midpoint hi hj⟩

/-- Transport a two-root row check from the smallest alphabets covering
the two fixed roots and the three arbitrary tested labels. -/
theorem transfer_two
    (P : ∀ {n m}, Terminal n m → Terminal n m → Triple n m → Prop)
    (maps : ∀ {n m a b} (e : LabelMap n m a b) s c U,
      P (e.term s) (e.term c) (e.triple U) ↔ P s c U)
    (small : ∀ U : Triple 5 3, P (.inl 0) (.inl 1) U)
    (s c : Terminal n m) (same : dist s c=2) (U : Triple n m) : P s c U := by
  have big {k l : ℕ} (hk : 5≤k) (hl : 3≤l) (x y : Fin k) (ne : x≠y) (U : Triple k l) :
      P (.inl x) (.inl y) U := by
    obtain ⟨p,q,r⟩ := U
    let d : Fin l := ⟨0,by omega⟩
    let xs := [p,q,r]
    obtain ⟨f,fs,fc,lf⟩ := pair_cover x y ne (xs.map (leftCoord x)) (by simp [xs]) hk 0 1 (by decide)
    obtain ⟨g,rt⟩ := name_cover (xs.map (rightCoord d)) (by simp [xs]) hl
    have hit := cover_sites x d xs f g lf rt
    obtain ⟨p',hp⟩ := hit p (by simp [xs])
    obtain ⟨q',hq⟩ := hit q (by simp [xs])
    obtain ⟨r',hr⟩ := hit r (by simp [xs])
    have h := (maps (LabelMap.rename f g) (.inl 0) (.inl 1) (p',q',r')).mpr (small _)
    change P (.inl (f 0)) (.inl (f 1)) (relabel f g p',relabel f g q',relabel f g r') at h
    simpa only [fs,fc,hp,hq,hr] using h
  have left {k l : ℕ} (x y : Fin k) (ne : x≠y) (U : Triple k l) : P (.inl x) (.inl y) U := by
    let f := Fin.castLEEmb (show k≤k+5 by omega)
    let g := Fin.castLEEmb (show l≤l+3 by omega)
    apply (maps (LabelMap.rename f g) _ _ _).mp
    exact big (by omega) (by omega) (f x) (f y) (f.injective.ne ne) _
  cases s with
  | inl x =>
    cases c with
    | inr y => simp [dist] at same
    | inl y => exact left x y (by intro e; simp [dist,e] at same) U
  | inr x =>
    cases c with
    | inl y => simp [dist] at same
    | inr y =>
      apply (maps LabelMap.swap _ _ _).mp
      exact left x y (by intro e; simp [dist,e] at same) _

/-- A four-root check has two fixed names on each bank. Three further
names suffice even when all three trial labels are midpoints. -/
theorem transfer_four
    (P : ∀ {n m}, Terminal n m → Terminal n m → Terminal n m → Terminal n m → Triple n m → Prop)
    (maps : ∀ {n m a b} (e : LabelMap n m a b) s c t u U,
      P (e.term s) (e.term c) (e.term t) (e.term u) (e.triple U) ↔ P s c t u U)
    (small : ∀ U : Triple 5 5, P (.inl 0) (.inl 1) (.inr 0) (.inr 1) U)
    (s c t u : Terminal n m) (same : dist s c=2) (st : dist s t=1) (su : dist s u=1)
    (tu : t≠u) (U : Triple n m) : P s c t u U := by
  have big {k l : ℕ} (hk : 5≤k) (hl : 5≤l) (x y : Fin k) (v w : Fin l)
      (xy : x≠y) (vw : v≠w) (U : Triple k l) :
      P (.inl x) (.inl y) (.inr v) (.inr w) U := by
    obtain ⟨p,q,r⟩ := U
    let xs := [p,q,r]
    obtain ⟨f,fx,fy,lf⟩ := pair_cover x y xy (xs.map (leftCoord x)) (by simp [xs]) hk 0 1 (by decide)
    obtain ⟨g,gv,gw,rt⟩ := pair_cover v w vw (xs.map (rightCoord v)) (by simp [xs]) hl 0 1 (by decide)
    have hit := cover_sites x v xs f g lf rt
    obtain ⟨p',hp⟩ := hit p (by simp [xs])
    obtain ⟨q',hq⟩ := hit q (by simp [xs])
    obtain ⟨r',hr⟩ := hit r (by simp [xs])
    have h := (maps (LabelMap.rename f g) (.inl 0) (.inl 1) (.inr 0) (.inr 1) (p',q',r')).mpr (small _)
    change P (.inl (f 0)) (.inl (f 1)) (.inr (g 0)) (.inr (g 1))
      (relabel f g p',relabel f g q',relabel f g r') at h
    simpa only [fx,fy,gv,gw,hp,hq,hr] using h
  have left {k l : ℕ} (x y : Fin k) (v w : Fin l) (xy : x≠y) (vw : v≠w) (U : Triple k l) :
      P (.inl x) (.inl y) (.inr v) (.inr w) U := by
    let f := Fin.castLEEmb (show k≤k+5 by omega)
    let g := Fin.castLEEmb (show l≤l+5 by omega)
    apply (maps (LabelMap.rename f g) _ _ _ _ _).mp
    exact big (by omega) (by omega) (f x) (f y) (g v) (g w) (f.injective.ne xy) (g.injective.ne vw) _
  cases s <;> cases c <;> cases t <;> cases u <;> simp [dist] at same st su tu
  all_goals first
    | (split at st <;> contradiction)
    | (split at su <;> contradiction)
    | (exact left _ _ _ _ same tu U)
    | (apply (maps LabelMap.swap _ _ _ _ _).mp; exact left _ _ _ _ same tu _)

end Multiflow.DoubleClique.Island.ExteriorPrice.CornerCheck
