import Multiflow.Center.AdjacentVertices.DoubleStarPalette
import Multiflow.Center.AdjacentVertices.DoubleStarBounds

/-! Interpret signed canonical names in the original terminal groups, allowing
the arm at the first center to belong to either group. -/
namespace Multiflow.DoubleClique.DoubleStar
open Island SitePrice

namespace Palette
variable {n m : ℕ}

def positiveName (i : Fin 5) : ℤ := i.val + 1

def namesOf (p : List ℤ) : Names 5 5 :=
  ⟨{i | positiveName i ∈ p}, {i | -positiveName i ∈ p}⟩

def flip : Site n m → Site m n
  | .center => .center
  | .left i => .right i
  | .right i => .left i
  | .midpoint i j => .midpoint j i

theorem flip_dist (x y : Site n m) : siteDist (flip x) (flip y) = siteDist x y := by
  cases x <;> cases y <;> simp [flip,siteDist,leftPrice,rightPrice,and_comm]

theorem flip_meet (x y : Site n m) : meet (flip x) (flip y) = flip (meet x y) := by
  cases x <;> cases y <;> simp only [flip,meet] <;> split_ifs <;> simp_all [flip]

theorem flip_join (x y : Site n m) : join (flip x) (flip y) = flip (join x y) := by
  cases x <;> cases y <;> simp only [flip,join] <;> split_ifs <;> simp_all [flip]

structure Interpretation (p : List ℤ) (decode : ℤ → Terminal n m) where
  site : Site 5 5 → Site n m
  center : site .center = .center
  root : ∀ j ∈ p, site (rootSite j) = natural (decode j)
  dist : ∀ x y, (namesOf p).Supports x → (namesOf p).Supports y →
    siteDist (site x) (site y) = siteDist x y
  meet : ∀ x y, (namesOf p).Supports x → (namesOf p).Supports y →
    SitePrice.meet (site x) (site y) = site (SitePrice.meet x y)
  join : ∀ x y, (namesOf p).Supports x → (namesOf p).Supports y →
    SitePrice.join (site x) (site y) = site (SitePrice.join x y)
  parity : ∀ x, ExteriorPrice.midIndicator (site x) = ExteriorPrice.midIndicator x

private def pickLeft (i : Fin n) : Terminal n m → Fin n
  | .inl a => a
  | .inr _ => i

private def pickRight (j : Fin m) : Terminal n m → Fin m
  | .inl _ => j
  | .inr b => b

private theorem left_spec (i : Fin n) (t : Terminal n m) (h : t.isLeft=true) :
    Sum.inl (pickLeft i t) = t := by cases t <;> simp_all [pickLeft,Sum.isLeft]

private theorem right_spec (j : Fin m) (t : Terminal n m) (h : t.isLeft=false) :
    Sum.inr (pickRight j t) = t := by cases t <;> simp_all [pickRight,Sum.isLeft]

private theorem signed_index (j : ℤ) (bounds : 0<j.natAbs ∧ j.natAbs≤5) :
    let i : Fin 5 := ⟨(j.natAbs-1)%5,Nat.mod_lt _ (by decide)⟩
    (if 0<j then positiveName i else -positiveName i) = j := by
  have small : j.natAbs-1<5 := by omega
  simp only [positiveName,Nat.mod_eq_of_lt small,Fin.val_mk]
  cases j <;> simp_all
  all_goals omega

theorem root_supported {p : List ℤ} {j : ℤ} (hj : j∈p) (bounds : 0<j.natAbs ∧ j.natAbs≤5) :
    (namesOf p).Supports (rootSite j) := by
  let k : Fin 5 := ⟨(j.natAbs-1)%5,Nat.mod_lt _ (by decide)⟩
  have h : (if 0<j then positiveName k else -positiveName k) = j := signed_index j bounds
  by_cases pos : 0<j
  · rw [if_pos pos] at h
    change (namesOf p).Supports (ite _ _ _)
    rw [if_pos pos]
    change positiveName k ∈ p
    rwa [h]
  · rw [if_neg pos] at h
    change (namesOf p).Supports (ite _ _ _)
    rw [if_neg pos]
    change -positiveName k ∈ p
    rwa [h]

/-- Every cost label admitted by the checker is supported by the signed profile. -/
theorem named_support {p : List ℤ} (bounds : ∀ z∈p, 0<z.natAbs ∧ z.natAbs≤5)
    {x : Site 5 5} (hx : named p x=true) : (namesOf p).Supports x := by
  have member {s : Site 5 5} (h : s∈p.map rootSite) : (namesOf p).Supports s := by
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
    exact root_supported hz (bounds z hz)
  cases x with
  | center => trivial
  | left i => exact member (by simpa [named] using hx)
  | right j => exact member (by simpa [named] using hx)
  | midpoint i j =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp hx
    exact ⟨member (s:=.left i) (by simpa using l),member (s:=.right j) (by simpa using r)⟩

private theorem red_realization {p : List ℤ} (decode : ℤ → Terminal n m) (i : Fin n) (j : Fin m)
    (color : ∀ t∈p, (decode t).isLeft = decide (0<t))
    (inj : Set.InjOn decode {z | z∈p}) (bounds : ∀ t∈p, 0<t.natAbs ∧ t.natAbs≤5) :
    Nonempty (Interpretation p decode) := by
  let l := fun k => pickLeft i (decode (positiveName k))
  let r := fun k => pickRight j (decode (-positiveName k))
  have L (k : Fin 5) (hk : (namesOf p).red k) : Sum.inl (l k) = decode (positiveName k) := by
    apply left_spec
    rw [color _ hk,decide_eq_true_eq]
    unfold positiveName; omega
  have R (k : Fin 5) (hk : (namesOf p).blue k) : Sum.inr (r k) = decode (-positiveName k) := by
    apply right_spec
    rw [color _ hk,decide_eq_false_iff_not]
    unfold positiveName; omega
  let phi : Realization (namesOf p) n m := ⟨l,r,by
    intro a ha b hb eq
    have key := inj ha hb ((L _ ha).symm.trans ((congrArg Sum.inl eq).trans (L _ hb)))
    apply Fin.ext; unfold positiveName at key; omega,by
    intro a ha b hb eq
    have key := inj ha hb ((R _ ha).symm.trans ((congrArg Sum.inr eq).trans (R _ hb)))
    apply Fin.ext; unfold positiveName at key; omega⟩
  refine ⟨⟨phi.site,rfl,?_,distance phi,meet_site phi,join_site phi,?_⟩⟩
  · intro z hz
    have key := signed_index z (bounds z hz)
    let k : Fin 5 := ⟨(z.natAbs - 1)%5,Nat.mod_lt _ (by decide)⟩
    by_cases pos : 0<z
    · have eq : positiveName k = z := by simpa only [if_pos pos] using key
      have h := congrArg natural (L k (show positiveName k∈p from eq ▸ hz))
      simpa [phi,rootSite,pos,k,Realization.site,mapRoots,natural,eq] using h
    · have eq : -positiveName k = z := by simpa only [if_neg pos] using key
      have h := congrArg natural (R k (show -positiveName k∈p from eq ▸ hz))
      simpa [phi,rootSite,pos,k,Realization.site,mapRoots,natural,eq] using h
  · intro x; cases x <;> rfl

/-- Colors in a canonical pattern are relative to the arm at its first
center. Distinct names need to be distinct only where they occur. -/
theorem interpret {p : List ℤ} (decode : ℤ → Terminal n m) (i : Fin n) (j : Fin m)
    (origin : Bool) (color : ∀ t∈p, ((decode t).isLeft == origin) = decide (0<t))
    (inj : Set.InjOn decode {z | z∈p}) (bounds : ∀ t∈p, 0<t.natAbs ∧ t.natAbs≤5) :
    Nonempty (Interpretation p decode) := by
  cases origin with
  | true => exact red_realization decode i j (by simpa using color) inj bounds
  | false =>
    let d := fun z => (decode z).swap
    have c t (ht : t∈p) : (d t).isLeft = decide (0<t) := by
      have h := color t ht
      cases k : decode t <;> simpa [d,k,Sum.swap,Sum.isLeft] using h
    have injd : Set.InjOn d {z | z∈p} := by
      intro u hu v hv eq
      apply inj hu hv
      have eq' := congrArg Sum.swap eq
      simpa [d] using eq'
    obtain ⟨F⟩ := red_realization d j i c injd bounds
    refine ⟨⟨flip ∘ F.site, by simp [F.center,flip],?_,?_,?_,?_,?_⟩⟩
    · intro z hz
      simp only [Function.comp_apply,F.root z hz]
      cases k : decode z <;> simp [d,k,natural,flip,Sum.swap]
    · intro x y hx hy; exact (flip_dist _ _).trans (F.dist _ _ hx hy)
    · intro x y hx hy; exact (flip_meet _ _).trans (congrArg flip (F.meet _ _ hx hy))
    · intro x y hx hy; exact (flip_join _ _).trans (congrArg flip (F.join _ _ hx hy))
    · intro x
      change ExteriorPrice.midIndicator (flip (F.site x)) = _
      have h (z : Site m n) : ExteriorPrice.midIndicator (flip z) = ExteriorPrice.midIndicator z := by cases z <;> rfl
      exact (h _).trans (F.parity x)

end Palette
end Multiflow.DoubleClique.DoubleStar
